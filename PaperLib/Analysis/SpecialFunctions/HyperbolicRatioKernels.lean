module

public import PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace

import PaperLib.Analysis.LaplaceTransform.SectorialHankel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Ratio Inverse Laplace Kernels and Sectorial Integrability

Develops the inverse Laplace kernels for fractional hyperbolic ratios $\sinh(l_1 s^\alpha) /
\sinh(l_2 s^\alpha)$ and $\cosh(l_1 s^\alpha) / \cosh(l_2 s^\alpha)$ ($0 < \alpha < 1$,
$0 \le l_1 < l_2$):

1. **Hyperbolic ratio kernels (`Real.sinhRatioKernel`, `Real.coshRatioKernel`)**: constructed via
   `ProbabilityTheory.stretchedExpGeomKernel`, continuous on $\mathbb{R}$, supported on
   $(0, \infty)$, with explicit real/complex Laplace transforms and Bromwich inversions.
2. **Sectorial Hankel decay and $L^1(0, \infty)$ integrability**: Cauchy deformation from
   Bromwich lines to the imaginary axis and a log-polar Hankel ray yields $O(t^{-(1 + 2\alpha)})$
   decay on $(0, \infty)$, global $L^1(0, \infty)$ integrability, and complex Laplace evaluations
   on the closed right half-plane $\mathrm{Re}\,s \ge 0$.

## Main declarations

* `Real.sinhRatioKernel`, `Real.sinhRatioKernel_def`, `Real.sinhRatioKernel_of_nonpos`,
  `Real.sinhRatioKernel_zero_left`, `Real.continuous_sinhRatioKernel`
* `Real.coshRatioKernel`, `Real.coshRatioKernel_def`, `Real.coshRatioKernel_of_nonpos`,
  `Real.continuous_coshRatioKernel`
* `Real.cexp_laplace_sinhRatioKernel_of_re_pos`, `Real.cexp_laplace_coshRatioKernel_of_re_pos`,
  `Real.verticalLineIntegral_sinhRatioKernel`, `Real.verticalLineIntegral_coshRatioKernel`
* `Real.integrableOn_sinhRatioKernel_Ioi`, `Real.integrableOn_coshRatioKernel_Ioi`,
  `Real.cexp_laplace_sinhRatioKernel`, `Real.cexp_laplace_coshRatioKernel`,
  `Real.laplace_sinhRatioKernel`, `Real.laplace_coshRatioKernel`,
  `Real.integral_sinhRatioKernel_Ioi`, `Real.integral_coshRatioKernel_Ioi`

## References

* Soura Sana, Bankim C. Mandal, *Dirichlet-Neumann Waveform Relaxation Algorithm for Time
  Fractional Diffusion Equation in Heterogeneous Media*, arXiv:2301.12909 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set ProbabilityTheory
open scoped ContDiff NNReal Real Topology

namespace Real

/-! ### Section 1: Hyperbolic Ratio Kernels, Continuity, and Right-Half-Plane Laplace Transforms -/

private lemma ccosh_eq_div_two (z : ℂ) :
    Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := by
  have h : 2 * Complex.cosh z = Complex.exp z + Complex.exp (-z) := Complex.two_cosh z
  exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact h)

private lemma csinh_eq_div_two (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := by
  have h : 2 * Complex.sinh z = Complex.exp z - Complex.exp (-z) := Complex.two_sinh z
  exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact h)

/-- Inverse Laplace kernel of `s ↦ sinh (l₁ * s ^ α) / sinh (l₂ * s ^ α)` for `0 < α < 1` and
`0 ≤ l₁ < l₂`, expressed as a difference of geometric stretched-exponential series. -/
def sinhRatioKernel (α l₁ l₂ t : ℝ) : ℝ :=
  stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) 1 t -
    stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) 1 t

/-- Unfolding formula for `Real.sinhRatioKernel`. -/
lemma sinhRatioKernel_def (α l₁ l₂ t : ℝ) :
    sinhRatioKernel α l₁ l₂ t =
      stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) 1 t -
        stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) 1 t := rfl

/-- Inverse Laplace kernel of `s ↦ cosh (l₁ * s ^ α) / cosh (l₂ * s ^ α)` for `0 < α < 1` and
`0 ≤ l₁ < l₂`, expressed as a sum of alternating geometric stretched-exponential series. -/
def coshRatioKernel (α l₁ l₂ t : ℝ) : ℝ :=
  stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) (-1) t +
    stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) (-1) t

/-- Unfolding formula for `Real.coshRatioKernel`. -/
lemma coshRatioKernel_def (α l₁ l₂ t : ℝ) :
    coshRatioKernel α l₁ l₂ t =
      stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) (-1) t +
        stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) (-1) t := rfl

/-- Vanishing on `(-∞, 0]` of `Real.sinhRatioKernel`. -/
@[simp]
theorem sinhRatioKernel_of_nonpos {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : t ≤ 0) :
    sinhRatioKernel α l₁ l₂ t = 0 := by
  simp [sinhRatioKernel_def, stretchedExpGeomKernel_of_nonpos hα₀ hα₁ ht]

/-- Vanishing on `(-∞, 0]` of `Real.coshRatioKernel`. -/
@[simp]
theorem coshRatioKernel_of_nonpos {α l₁ l₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : t ≤ 0) :
    coshRatioKernel α l₁ l₂ t = 0 := by
  simp [coshRatioKernel_def, stretchedExpGeomKernel_of_nonpos hα₀ hα₁ ht]

/-- Vanishing at `l₁ = 0` of `Real.sinhRatioKernel`. -/
@[simp]
theorem sinhRatioKernel_zero_left (α l₂ t : ℝ) : sinhRatioKernel α 0 l₂ t = 0 := by
  simp [sinhRatioKernel_def]

/-- Continuity on `ℝ` of `Real.sinhRatioKernel` for `0 < α < 1` and `0 ≤ l₁ < l₂`. -/
theorem continuous_sinhRatioKernel {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    Continuous (sinhRatioKernel α l₁ l₂) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  exact (continuous_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith)
    (by norm_num)).sub (continuous_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith)
    (by norm_num))

/-- Continuity on `ℝ` of `Real.coshRatioKernel` for `0 < α < 1` and `0 ≤ l₁ < l₂`. -/
theorem continuous_coshRatioKernel {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    Continuous (coshRatioKernel α l₁ l₂) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  exact (continuous_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith)
    (by norm_num)).add (continuous_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith)
    (by norm_num))

private lemma cexp_sinh_ratio_alg {l₁ l₂ : ℝ} (w : ℂ) (hden : 1 - Complex.exp (-2 * l₂ * w) ≠ 0) :
    Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * w) /
        (1 - ((1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) -
      Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * w) /
        (1 - ((1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) =
      Complex.sinh ((l₁ : ℂ) * w) / Complex.sinh ((l₂ : ℂ) * w) := by
  have h1 : Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * w) =
      Complex.exp (-((l₂ : ℂ) * w)) * Complex.exp ((l₁ : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * w) =
      Complex.exp (-((l₂ : ℂ) * w)) * Complex.exp (-((l₁ : ℂ) * w)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2l : -((2 * l₂ : ℝ) : ℂ) * w = -((l₂ : ℂ) * w + (l₂ : ℂ) * w) := by push_cast; ring
  have hsinh₂ : Complex.sinh ((l₂ : ℂ) * w) =
      Complex.exp ((l₂ : ℂ) * w) * (1 - Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) / 2 := by
    rw [csinh_eq_div_two, mul_sub, mul_one, ← Complex.exp_add]
    congr 2; congr 1; rw [h2l]; ring
  have hden' : 1 - Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w) ≠ 0 := by
    rwa [show -((2 * l₂ : ℝ) : ℂ) * w = -2 * (l₂ : ℂ) * w by push_cast; ring]
  have hene := Complex.exp_ne_zero ((l₂ : ℂ) * w)
  have hprod : Complex.exp ((l₂ : ℂ) * w) * Complex.exp (-((l₂ : ℂ) * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.ofReal_one, one_mul, csinh_eq_div_two, hsinh₂, ← sub_div, h1, h2]
  set a₁ := Complex.exp ((l₁ : ℂ) * w)
  set b₁ := Complex.exp (-((l₁ : ℂ) * w))
  set a₂ := Complex.exp ((l₂ : ℂ) * w)
  set b₂ := Complex.exp (-((l₂ : ℂ) * w))
  set d := 1 - Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)
  field_simp [hene, hden']
  linear_combination (a₁ - b₁) * hprod

private lemma cexp_cosh_ratio_alg {l₁ l₂ : ℝ} (w : ℂ) (hden : 1 + Complex.exp (-2 * l₂ * w) ≠ 0) :
    Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * w) /
        (1 - ((-1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) +
      Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * w) /
        (1 - ((-1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) =
      Complex.cosh ((l₁ : ℂ) * w) / Complex.cosh ((l₂ : ℂ) * w) := by
  have h1 : Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * w) =
      Complex.exp (-((l₂ : ℂ) * w)) * Complex.exp ((l₁ : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * w) =
      Complex.exp (-((l₂ : ℂ) * w)) * Complex.exp (-((l₁ : ℂ) * w)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2l : -((2 * l₂ : ℝ) : ℂ) * w = -((l₂ : ℂ) * w + (l₂ : ℂ) * w) := by push_cast; ring
  have hcosh₂ : Complex.cosh ((l₂ : ℂ) * w) =
      Complex.exp ((l₂ : ℂ) * w) * (1 + Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)) / 2 := by
    rw [ccosh_eq_div_two, mul_add, mul_one, ← Complex.exp_add]
    congr 2; congr 1; rw [h2l]; ring
  have hden' : 1 + Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w) ≠ 0 := by
    rwa [show -((2 * l₂ : ℝ) : ℂ) * w = -2 * (l₂ : ℂ) * w by push_cast; ring]
  have hsimp : ∀ a : ℂ, 1 - ((-1 : ℝ) : ℂ) * a = 1 + a := fun a ↦ by push_cast; ring
  have hene := Complex.exp_ne_zero ((l₂ : ℂ) * w)
  have hprod : Complex.exp ((l₂ : ℂ) * w) * Complex.exp (-((l₂ : ℂ) * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp_rw [hsimp]
  rw [ccosh_eq_div_two, hcosh₂, ← add_div, h1, h2]
  set a₁ := Complex.exp ((l₁ : ℂ) * w)
  set b₁ := Complex.exp (-((l₁ : ℂ) * w))
  set a₂ := Complex.exp ((l₂ : ℂ) * w)
  set b₂ := Complex.exp (-((l₂ : ℂ) * w))
  set d := 1 + Complex.exp (-((2 * l₂ : ℝ) : ℂ) * w)
  field_simp [hene, hden']
  linear_combination (a₁ + b₁) * hprod

private lemma one_sub_exp_ne_zero_of_re_pos {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : 0 < w.re)
    (σ : ℝ) (hσ : |σ| ≤ 1) :
    1 - (σ : ℂ) * Complex.exp (-((2 * l : ℝ) : ℂ) * w) ≠ 0 := by
  intro h
  have h1 : 1 = ‖(σ : ℂ) * Complex.exp (-((2 * l : ℝ) : ℂ) * w)‖ := by
    rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (-((2 * l : ℝ) : ℂ) * w).re = -(2 * l * w.re) by simp] at h1
  have hlt : |σ| * Real.exp (-(2 * l * w.re)) < 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le hσ).trans_lt
      (Real.exp_lt_one_iff.mpr (by nlinarith))
  linarith

/-- Complex Laplace transform on `{s : ℂ | 0 < s.re}` for `Real.sinhRatioKernel`. -/
theorem cexp_laplace_sinhRatioKernel_of_re_pos {α l₁ l₂ : ℝ} {s : ℂ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * (sinhRatioKernel α l₁ l₂ t : ℂ) =
      Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  have hi1 := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ (l₁ := l₂ - l₁)
    (l₂ := 2 * l₂) (σ := 1) (by linarith) (by linarith) (by norm_num) hs
  have hi2 := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ (l₁ := l₂ + l₁)
    (l₂ := 2 * l₂) (σ := 1) (by linarith) (by linarith) (by norm_num) hs
  have h_eq : (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * (sinhRatioKernel α l₁ l₂ t : ℂ)) =
      fun t : ℝ ↦
        Complex.exp (-(s * (t : ℂ))) * (stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) 1 t : ℂ) -
        Complex.exp (-(s * (t : ℂ))) * (stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) 1 t : ℂ) := by
    ext t; simp [sinhRatioKernel_def, mul_sub]
  rw [h_eq, integral_sub hi1 hi2,
    cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith) (by norm_num) hs,
    cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith) (by norm_num) hs]
  have hden := one_sub_exp_ne_zero_of_re_pos hl₂ (Complex.re_cpow_pos_of_re_pos hα₀ hα₁ hs) 1
    (by norm_num)
  have hden' : 1 - Complex.exp (-2 * (l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := by
    simpa [mul_assoc] using hden
  simpa [neg_mul] using cexp_sinh_ratio_alg (s ^ (α : ℂ)) hden'

/-- Complex Laplace transform on `{s : ℂ | 0 < s.re}` for `Real.coshRatioKernel`. -/
theorem cexp_laplace_coshRatioKernel_of_re_pos {α l₁ l₂ : ℝ} {s : ℂ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * (coshRatioKernel α l₁ l₂ t : ℂ) =
      Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  have hi1 := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ (l₁ := l₂ - l₁)
    (l₂ := 2 * l₂) (σ := -1) (by linarith) (by linarith) (by norm_num) hs
  have hi2 := integrableOn_cexp_neg_mul_stretchedExpGeomKernel hα₀ hα₁ (l₁ := l₂ + l₁)
    (l₂ := 2 * l₂) (σ := -1) (by linarith) (by linarith) (by norm_num) hs
  have h_eq : (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * (coshRatioKernel α l₁ l₂ t : ℂ)) =
      fun t : ℝ ↦
        Complex.exp (-(s * (t : ℂ))) *
          (stretchedExpGeomKernel α (l₂ - l₁) (2 * l₂) (-1) t : ℂ) +
        Complex.exp (-(s * (t : ℂ))) *
          (stretchedExpGeomKernel α (l₂ + l₁) (2 * l₂) (-1) t : ℂ) := by
    ext t; simp [coshRatioKernel_def, mul_add]
  rw [h_eq, integral_add hi1 hi2,
    cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith) (by norm_num) hs,
    cexp_laplace_stretchedExpGeomKernel hα₀ hα₁ (by linarith) (by linarith) (by norm_num) hs]
  have hden := one_sub_exp_ne_zero_of_re_pos hl₂ (Complex.re_cpow_pos_of_re_pos hα₀ hα₁ hs) (-1)
    (by norm_num)
  have hden' : 1 + Complex.exp (-2 * (l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := by
    simpa [mul_assoc, sub_neg_eq_add] using hden
  simpa [neg_mul] using cexp_cosh_ratio_alg (s ^ (α : ℂ)) hden'

/-- Bromwich vertical-line inversion for `Real.sinhRatioKernel` along `Re s = a > 0`. -/
theorem verticalLineIntegral_sinhRatioKernel {α l₁ l₂ t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (ha : 0 < a) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
        (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)))) =
      (sinhRatioKernel α l₁ l₂ t : ℂ) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  have hi1 := verticalIntegrable_stretchedExpGeomKernel (t := t) hα₀ hα₁ (l₁ := l₂ - l₁)
    (l₂ := 2 * l₂) (σ := 1) (by linarith) (by linarith) (by norm_num) ha
  have hi2 := verticalIntegrable_stretchedExpGeomKernel (t := t) hα₀ hα₁ (l₁ := l₂ + l₁)
    (l₂ := 2 * l₂) (σ := 1) (by linarith) (by linarith) (by norm_num) ha
  have hcongr : verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
        (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)))) =
      verticalLineIntegral a (fun s : ℂ ↦
        Complex.exp (s * (t : ℂ)) * (Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * s ^ (α : ℂ)) /
          (1 - ((1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * s ^ (α : ℂ)))) -
        Complex.exp (s * (t : ℂ)) * (Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * s ^ (α : ℂ)) /
          (1 - ((1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * s ^ (α : ℂ))))) := by
    refine verticalLineIntegral_congr fun y ↦ ?_
    let s : ℂ := (a : ℂ) + (y : ℂ) * I
    have hs : 0 < s.re := by simp [s, ha]
    have hden := one_sub_exp_ne_zero_of_re_pos hl₂ (Complex.re_cpow_pos_of_re_pos hα₀ hα₁ hs) 1
      (by norm_num)
    have hden' : 1 - Complex.exp (-2 * (l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := by
      simpa [mul_assoc] using hden
    have halg := cexp_sinh_ratio_alg (l₁ := l₁) (l₂ := l₂) (s ^ (α : ℂ)) hden'
    change Complex.exp (s * (t : ℂ)) * _ = _
    rw [← mul_sub, ← halg]
  rw [hcongr, verticalLineIntegral_sub hi1 hi2,
    verticalLineIntegral_stretchedExpGeomKernel
      hα₀ hα₁ (by linarith) (by linarith) (by norm_num) ha,
    verticalLineIntegral_stretchedExpGeomKernel
      hα₀ hα₁ (by linarith) (by linarith) (by norm_num) ha,
    sinhRatioKernel_def, Complex.ofReal_sub]

/-- Bromwich vertical-line inversion for `Real.coshRatioKernel` along `Re s = a > 0`. -/
theorem verticalLineIntegral_coshRatioKernel {α l₁ l₂ t a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (ha : 0 < a) :
    verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
        (Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)))) =
      (coshRatioKernel α l₁ l₂ t : ℂ) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  have hi1 := verticalIntegrable_stretchedExpGeomKernel (t := t) hα₀ hα₁ (l₁ := l₂ - l₁)
    (l₂ := 2 * l₂) (σ := -1) (by linarith) (by linarith) (by norm_num) ha
  have hi2 := verticalIntegrable_stretchedExpGeomKernel (t := t) hα₀ hα₁ (l₁ := l₂ + l₁)
    (l₂ := 2 * l₂) (σ := -1) (by linarith) (by linarith) (by norm_num) ha
  have hcongr : verticalLineIntegral a (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) *
        (Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)))) =
      verticalLineIntegral a (fun s : ℂ ↦
        Complex.exp (s * (t : ℂ)) * (Complex.exp (-((l₂ - l₁ : ℝ) : ℂ) * s ^ (α : ℂ)) /
          (1 - ((-1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * s ^ (α : ℂ)))) +
        Complex.exp (s * (t : ℂ)) * (Complex.exp (-((l₂ + l₁ : ℝ) : ℂ) * s ^ (α : ℂ)) /
          (1 - ((-1 : ℝ) : ℂ) * Complex.exp (-((2 * l₂ : ℝ) : ℂ) * s ^ (α : ℂ))))) := by
    refine verticalLineIntegral_congr fun y ↦ ?_
    let s : ℂ := (a : ℂ) + (y : ℂ) * I
    have hs : 0 < s.re := by simp [s, ha]
    have hden := one_sub_exp_ne_zero_of_re_pos hl₂ (Complex.re_cpow_pos_of_re_pos hα₀ hα₁ hs) (-1)
      (by norm_num)
    have hden' : 1 + Complex.exp (-2 * (l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := by
      simpa [mul_assoc, sub_neg_eq_add] using hden
    have halg := cexp_cosh_ratio_alg (l₁ := l₁) (l₂ := l₂) (s ^ (α : ℂ)) hden'
    change Complex.exp (s * (t : ℂ)) * _ = _
    rw [← mul_add, ← halg]
  rw [hcongr, verticalLineIntegral_add hi1 hi2,
    verticalLineIntegral_stretchedExpGeomKernel
      hα₀ hα₁ (by linarith) (by linarith) (by norm_num) ha,
    verticalLineIntegral_stretchedExpGeomKernel
      hα₀ hα₁ (by linarith) (by linarith) (by norm_num) ha,
    coshRatioKernel_def, Complex.ofReal_add]

/-! ### Section 2: Sectorial Hankel Decay and $L^1(0, \infty)$ Integrability -/

private lemma norm_cosh_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cosh w - 1‖ ≤ (3 / 4) * ‖w‖ ^ 2 := by
  have hb1 := Complex.exp_bound hw (n := 2) (by norm_num)
  have hb2 := Complex.exp_bound (by simpa using hw : ‖-w‖ ≤ 1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one, Nat.factorial_two] at hb1 hb2
  have hb1' : ‖Complex.exp w - (1 + w)‖ ≤ (3 / 4) * ‖w‖ ^ 2 := by norm_num at hb1; linarith
  have hb2' : ‖Complex.exp (-w) - (1 + -w)‖ ≤ (3 / 4) * ‖w‖ ^ 2 := by
    norm_num at hb2; linarith
  have hdiff : Complex.cosh w - 1 =
      ((Complex.exp w - (1 + w)) + (Complex.exp (-w) - (1 + -w))) / 2 := by
    rw [ccosh_eq_div_two]; ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp w - (1 + w)) (Complex.exp (-w) - (1 + -w))]

private lemma norm_sinh_sub_id_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w - w‖ ≤ (2 / 9) * ‖w‖ ^ 3 := by
  have hb1 := Complex.exp_bound hw (n := 3) (by norm_num)
  have hb2 := Complex.exp_bound (by simpa using hw : ‖-w‖ ≤ 1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one] at hb1 hb2
  have hb1' : ‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ ≤ (2 / 9) * ‖w‖ ^ 3 := by
    norm_num at hb1 ⊢; linarith
  have hb2' : ‖Complex.exp (-w) - (1 + -w + w ^ 2 / 2)‖ ≤ (2 / 9) * ‖w‖ ^ 3 := by
    norm_num at hb2 ⊢; linarith
  have hdiff : Complex.sinh w - w =
      ((Complex.exp w - (1 + w + w ^ 2 / 2)) -
        (Complex.exp (-w) - (1 + -w + w ^ 2 / 2))) / 2 := by
    rw [csinh_eq_div_two]; ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp w - (1 + w + w ^ 2 / 2))
    (Complex.exp (-w) - (1 + -w + w ^ 2 / 2))]

private lemma norm_exp_neg_two_mul_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw_re : δ * ‖w‖ ≤ w.re)
    (hw_norm : 1 / 2 ≤ ‖w‖) : ‖Complex.exp (-2 * w)‖ ≤ Real.exp (-δ) := by
  rw [Complex.norm_exp, show (-2 * w).re = -(2 * w.re) by simp]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_cosh_ge_of_sector {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw_re : δ * ‖w‖ ≤ w.re) :
    (‖w‖ ≤ 1 / 2 → 5 / 8 ≤ ‖Complex.cosh w‖) ∧
      (1 / 2 ≤ ‖w‖ → ((1 - Real.exp (-δ)) / 2) * Real.exp w.re ≤ ‖Complex.cosh w‖) := by
  constructor
  · intro hw_small
    have hsub : ‖Complex.cosh w - 1‖ ≤ 3 / 16 := by
      refine (norm_cosh_sub_one_le (by linarith)).trans ?_
      have : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
      linarith
    have hrev := norm_sub_norm_le (1 : ℂ) (Complex.cosh w)
    rw [norm_one, show (1 : ℂ) - Complex.cosh w = -(Complex.cosh w - 1) by ring, norm_neg] at hrev
    linarith
  · intro hw_big
    have h1 : Complex.cosh w = Complex.exp w * (1 + Complex.exp (-2 * w)) / 2 := by
      rw [ccosh_eq_div_two, mul_add, mul_one, ← Complex.exp_add]
      congr 2; congr 1; ring
    have h2 : 1 - Real.exp (-δ) ≤ ‖1 + Complex.exp (-2 * w)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-Complex.exp (-2 * w))
      rw [norm_one, sub_neg_eq_add, norm_neg] at hrev
      linarith [norm_exp_neg_two_mul_le hδ hw_re hw_big]
    rw [h1, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_exp]
    have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos w.re).le
    linarith

private lemma norm_sinh_ge_of_sector {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw_re : δ * ‖w‖ ≤ w.re) :
    (‖w‖ ≤ 1 / 2 → (11 / 12) * ‖w‖ ≤ ‖Complex.sinh w‖) ∧
      (1 / 2 ≤ ‖w‖ → ((1 - Real.exp (-δ)) / 2) * Real.exp w.re ≤ ‖Complex.sinh w‖) := by
  constructor
  · intro hw_small
    have hsub : ‖Complex.sinh w - w‖ ≤ (1 / 12) * ‖w‖ := by
      refine (norm_sinh_sub_id_le (by linarith)).trans ?_
      have hsq : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
      calc (2 / 9 : ℝ) * ‖w‖ ^ 3 = (2 / 9) * ‖w‖ ^ 2 * ‖w‖ := by ring
        _ ≤ (1 / 12) * ‖w‖ := by nlinarith [norm_nonneg w]
    have hrev := norm_sub_norm_le w (Complex.sinh w)
    rw [show w - Complex.sinh w = -(Complex.sinh w - w) by ring, norm_neg] at hrev
    linarith
  · intro hw_big
    have h1 : Complex.sinh w = Complex.exp w * (1 - Complex.exp (-2 * w)) / 2 := by
      rw [csinh_eq_div_two, mul_sub, mul_one, ← Complex.exp_add]
      congr 2; congr 1; ring
    have h2 : 1 - Real.exp (-δ) ≤ ‖1 - Complex.exp (-2 * w)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * w))
      rw [norm_one] at hrev
      linarith [norm_exp_neg_two_mul_le hδ hw_re hw_big]
    rw [h1, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_exp]
    have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos w.re).le
    linarith

private lemma norm_sinh_cosh_le_exp_re {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.sinh w‖ ≤ Real.exp w.re ∧ ‖Complex.cosh w‖ ≤ Real.exp w.re := by
  have he : ‖Complex.exp (-w)‖ ≤ Real.exp w.re := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (by linarith)
  have he0 : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  refine ⟨?_, ?_⟩
  · rw [csinh_eq_div_two, norm_div, Complex.norm_ofNat]
    linarith [norm_sub_le (Complex.exp w) (Complex.exp (-w))]
  · rw [ccosh_eq_div_two, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.exp w) (Complex.exp (-w))]

private lemma sector_decay_and_zero_bounds {α l₁ l₂ φ : ℝ} (hα₀ : 0 < α) (hαφ : α * φ < π / 2)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hφ₀ : 0 ≤ φ) (hφ_lt : φ < π) :
    let Fsinh : ℂ → ℂ := fun s ↦
      Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))
    let Fcosh : ℂ → ℂ := fun s ↦
      Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))
    DifferentiableOn ℂ Fsinh {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re} ∧
    DifferentiableOn ℂ Fcosh {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re} ∧
    (∃ C₁ > 0, ∃ κ > 0, ∃ r₀ > 0, ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → r₀ ≤ ‖s‖ →
      ‖Fsinh s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α) ∧ ‖Fcosh s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α)) ∧
    (∃ M > 0, ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖Fsinh s‖ ≤ M ∧ ‖Fcosh s‖ ≤ M) ∧
    (∃ C₂ > 0, ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ →
      ‖Fsinh s - ((l₁ / l₂ : ℝ) : ℂ)‖ ≤ C₂ * ‖s‖ ^ (2 * α) ∧
      ‖Fcosh s - (1 : ℂ)‖ ≤ C₂ * ‖s‖ ^ (2 * α)) := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  let δ : ℝ := Real.cos (α * φ)
  have hδ : 0 < δ := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hα₀, hφ₀, Real.pi_pos], hαφ⟩
  let U : Set ℂ := {s : ℂ | s ∈ Complex.slitPlane ∧ 0 < (s ^ (α : ℂ)).re}
  let Fsinh : ℂ → ℂ := fun s ↦
    Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))
  let Fcosh : ℂ → ℂ := fun s ↦
    Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))
  have hU_open : IsOpen U := isOpen_sector_slitPlane α
  have hsinh_ne : ∀ s ∈ U, Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := fun s hs h0 ↦ by
    have hre : 0 < ((l₂ : ℂ) * s ^ (α : ℂ)).re := by simpa using mul_pos hl₂ hs.2
    have h1 : Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) =
        Complex.exp ((l₂ : ℂ) * s ^ (α : ℂ)) *
          (1 - Complex.exp (-2 * ((l₂ : ℂ) * s ^ (α : ℂ)))) / 2 := by
      rw [csinh_eq_div_two, mul_sub, mul_one, ← Complex.exp_add]
      congr 2; congr 1; ring
    rw [h1, div_eq_zero_iff] at h0
    rcases h0 with hmul | h2
    · rcases mul_eq_zero.mp hmul with hexp | hsub
      · exact Complex.exp_ne_zero _ hexp
      · have hn : ‖Complex.exp (-2 * ((l₂ : ℂ) * s ^ (α : ℂ)))‖ < 1 := by
          rw [Complex.norm_exp, show (-2 * ((l₂ : ℂ) * s ^ (α : ℂ))).re =
            -(2 * ((l₂ : ℂ) * s ^ (α : ℂ)).re) by simp]
          exact Real.exp_lt_one_iff.mpr (by linarith)
        rw [sub_eq_zero] at hsub; rw [← hsub, norm_one] at hn; exact lt_irrefl 1 hn
    · norm_num at h2
  have hcosh_ne : ∀ s ∈ U, Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := fun s hs h0 ↦ by
    have hre : 0 < ((l₂ : ℂ) * s ^ (α : ℂ)).re := by simpa using mul_pos hl₂ hs.2
    have h1 : Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) =
        Complex.exp ((l₂ : ℂ) * s ^ (α : ℂ)) *
          (1 + Complex.exp (-2 * ((l₂ : ℂ) * s ^ (α : ℂ)))) / 2 := by
      rw [ccosh_eq_div_two, mul_add, mul_one, ← Complex.exp_add]
      congr 2; congr 1; ring
    rw [h1, div_eq_zero_iff] at h0
    rcases h0 with hmul | h2
    · rcases mul_eq_zero.mp hmul with hexp | hadd
      · exact Complex.exp_ne_zero _ hexp
      · have hn : ‖Complex.exp (-2 * ((l₂ : ℂ) * s ^ (α : ℂ)))‖ < 1 := by
          rw [Complex.norm_exp, show (-2 * ((l₂ : ℂ) * s ^ (α : ℂ))).re =
            -(2 * ((l₂ : ℂ) * s ^ (α : ℂ)).re) by simp]
          exact Real.exp_lt_one_iff.mpr (by linarith)
        have : Complex.exp (-2 * ((l₂ : ℂ) * s ^ (α : ℂ))) = -1 :=
          eq_neg_of_add_eq_zero_right hadd
        rw [this, norm_neg, norm_one] at hn; exact lt_irrefl 1 hn
    · norm_num at h2
  have hFsinh_diff : DifferentiableOn ℂ Fsinh U := fun s hs ↦
    let hd := ((differentiableAt_id (𝕜 := ℂ)).cpow_const hs.1).const_mul
    ((hd (l₁ : ℂ)).csinh.div (hd (l₂ : ℂ)).csinh (hsinh_ne s hs)).differentiableWithinAt
  have hFcosh_diff : DifferentiableOn ℂ Fcosh U := fun s hs ↦
    let hd := ((differentiableAt_id (𝕜 := ℂ)).cpow_const hs.1).const_mul
    ((hd (l₁ : ℂ)).ccosh.div (hd (l₂ : ℂ)).ccosh (hcosh_ne s hs)).differentiableWithinAt
  have hsector_w : ∀ {s : ℂ}, s ≠ 0 → |s.arg| ≤ φ →
      let w₂ := (l₂ : ℂ) * s ^ (α : ℂ)
      let w₁ := (l₁ : ℂ) * s ^ (α : ℂ)
      δ * ‖w₂‖ ≤ w₂.re ∧ 0 ≤ w₁.re ∧ ‖w₂‖ = l₂ * ‖s‖ ^ α ∧ ‖w₁‖ = l₁ * ‖s‖ ^ α :=
    fun {s} hs0 hsφ ↦ by
      obtain ⟨hre, _, hnorm⟩ := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 hsφ
      have hre_nn : 0 ≤ (s ^ (α : ℂ)).re :=
        (mul_nonneg hδ.le (Real.rpow_nonneg (norm_nonneg s) α)).trans hre
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₂.le, hnorm]
        nlinarith
      · rw [Complex.re_ofReal_mul]; exact mul_nonneg hl₁ hre_nn
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₂.le, hnorm]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₁, hnorm]
  let C₁ : ℝ := 2 / (1 - Real.exp (-δ))
  have h1ed : 0 < 1 - Real.exp (-δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr hδ))
  have hC₁ : 0 < C₁ := by positivity
  let κ : ℝ := (l₂ - l₁) * δ
  have hκ : 0 < κ := mul_pos (sub_pos.mpr hl₁₂) hδ
  let r₀ : ℝ := (1 / (2 * l₂)) ^ (1 / α)
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have htail : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → r₀ ≤ ‖s‖ →
      ‖Fsinh s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α) ∧ ‖Fcosh s‖ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α) := by
    intro s hs0 hsφ hrs
    obtain ⟨hw₂_re, hw₁_re, hw₂_n, _⟩ := hsector_w hs0 hsφ
    have hw₂_big : 1 / 2 ≤ ‖(l₂ : ℂ) * s ^ (α : ℂ)‖ := by
      have hpow : 1 / (2 * l₂) ≤ ‖s‖ ^ α := by
        have := Real.rpow_le_rpow hr₀.le hrs hα₀.le
        dsimp only [r₀] at this
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at this
      rw [hw₂_n, ← div_div] at *; exact (div_le_iff₀' hl₂).mp hpow
    have hre_diff : ((l₁ : ℂ) * s ^ (α : ℂ)).re - ((l₂ : ℂ) * s ^ (α : ℂ)).re ≤
        -κ * ‖s‖ ^ α := by
      have hsub : ((l₁ : ℂ) * s ^ (α : ℂ)).re - ((l₂ : ℂ) * s ^ (α : ℂ)).re =
          -(l₂ - l₁) * (s ^ (α : ℂ)).re := by simp; ring
      obtain ⟨hre_ge, _, _⟩ := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 hsφ
      rw [hsub, show -κ * ‖s‖ ^ α = -(l₂ - l₁) * (δ * ‖s‖ ^ α) by dsimp [κ]; ring]
      exact mul_le_mul_of_nonpos_left hre_ge (by linarith)
    have h_quot : ∀ num den : ℝ, 0 ≤ num → num ≤ Real.exp ((l₁ : ℂ) * s ^ (α : ℂ)).re →
        ((1 - Real.exp (-δ)) / 2) * Real.exp ((l₂ : ℂ) * s ^ (α : ℂ)).re ≤ den →
        num / den ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α) := fun num den _ hnum_le hden_ge ↦ by
      have hden_pos : 0 < ((1 - Real.exp (-δ)) / 2) * Real.exp ((l₂ : ℂ) * s ^ (α : ℂ)).re :=
        mul_pos (by positivity) (Real.exp_pos _)
      calc num / den
          ≤ Real.exp ((l₁ : ℂ) * s ^ (α : ℂ)).re /
              (((1 - Real.exp (-δ)) / 2) * Real.exp ((l₂ : ℂ) * s ^ (α : ℂ)).re) :=
            div_le_div₀ (Real.exp_pos _).le hnum_le hden_pos hden_ge
        _ = C₁ * Real.exp (((l₁ : ℂ) * s ^ (α : ℂ)).re - ((l₂ : ℂ) * s ^ (α : ℂ)).re) := by
            rw [Real.exp_sub]; dsimp only [C₁]; field_simp [h1ed.ne', (Real.exp_pos _).ne']
        _ ≤ C₁ * Real.exp (-κ * ‖s‖ ^ α) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_diff) hC₁.le
    refine ⟨?_, ?_⟩
    · rw [show ‖Fsinh s‖ = ‖Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ))‖ /
          ‖Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))‖ from norm_div _ _]
      exact h_quot _ _ (norm_nonneg _) (norm_sinh_cosh_le_exp_re hw₁_re).1
        ((norm_sinh_ge_of_sector hδ hw₂_re).2 hw₂_big)
    · rw [show ‖Fcosh s‖ = ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))‖ /
          ‖Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))‖ from norm_div _ _]
      exact h_quot _ _ (norm_nonneg _) (norm_sinh_cosh_le_exp_re hw₁_re).2
        ((norm_cosh_ge_of_sector hδ hw₂_re).2 hw₂_big)
  let M : ℝ := max C₁ (max (12 / 11 * (l₁ / l₂ + 1)) (16 / 5))
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hsmall_w : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖s‖ < r₀ →
      ‖(l₂ : ℂ) * s ^ (α : ℂ)‖ ≤ 1 / 2 ∧ ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ≤ 1 / 2 := fun s hs0 hsφ hrs ↦ by
    obtain ⟨_, _, hw₂_n, hw₁_n⟩ := hsector_w hs0 hsφ
    have hpow : ‖s‖ ^ α ≤ 1 / (2 * l₂) := by
      have := Real.rpow_le_rpow (norm_nonneg s) hrs.le hα₀.le
      dsimp only [r₀] at this
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one] at this
    have hw₂_s : ‖(l₂ : ℂ) * s ^ (α : ℂ)‖ ≤ 1 / 2 := by
      rw [hw₂_n, ← div_div] at *; exact (le_div_iff₀' hl₂).mp hpow
    have hw₁_s : ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ≤ 1 / 2 := by
      rw [hw₁_n]; rw [hw₂_n] at hw₂_s
      exact (mul_le_mul_of_nonneg_right hl₁₂.le (Real.rpow_nonneg (norm_nonneg s) α)).trans hw₂_s
    exact ⟨hw₂_s, hw₁_s⟩
  have hbd : ∀ s : ℂ, s ≠ 0 → |s.arg| ≤ φ → ‖Fsinh s‖ ≤ M ∧ ‖Fcosh s‖ ≤ M := fun s hs0 hsφ ↦ by
    by_cases hbig : r₀ ≤ ‖s‖
    · obtain ⟨hs1, hs2⟩ := htail s hs0 hsφ hbig
      have hC₁_le : C₁ * Real.exp (-κ * ‖s‖ ^ α) ≤ M :=
        (mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
            (Real.rpow_nonneg (norm_nonneg _) _)))).trans (le_max_left _ _)
      exact ⟨hs1.trans hC₁_le, hs2.trans hC₁_le⟩
    · have hrs : ‖s‖ < r₀ := not_le.mp hbig
      obtain ⟨hw₂_re, _, hw₂_n, hw₁_n⟩ := hsector_w hs0 hsφ
      obtain ⟨hw₂_small, hw₁_small⟩ := hsmall_w s hs0 hsφ hrs
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
      have hw₂_pos : 0 < ‖(l₂ : ℂ) * s ^ (α : ℂ)‖ := by
        rw [hw₂_n]; exact mul_pos hl₂ (Real.rpow_pos_of_pos hs_pos α)
      refine ⟨?_, ?_⟩
      · have hnum : ‖Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ))‖ ≤
            (l₁ / l₂ + 1) * ‖(l₂ : ℂ) * s ^ (α : ℂ)‖ := by
          have h1 := norm_sinh_sub_id_le (hw₁_small.trans (by norm_num))
          have h2 : ‖Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ))‖ ≤
              ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ + (2 / 9) * ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ^ 3 := by
            linarith [norm_sub_norm_le (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)))
              ((l₁ : ℂ) * s ^ (α : ℂ))]
          have h3 : (2 / 9 : ℝ) * ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ^ 3 ≤ ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ := by
            have : ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg ((l₁ : ℂ) * s ^ (α : ℂ))]
            nlinarith [norm_nonneg ((l₁ : ℂ) * s ^ (α : ℂ))]
          have heq : 2 * (l₁ * ‖s‖ ^ α) ≤ (l₁ / l₂ + 1) * (l₂ * ‖s‖ ^ α) := by
            have : 2 * l₁ ≤ (l₁ / l₂ + 1) * l₂ := by
              rw [add_mul, div_mul_cancel₀ _ hl₂.ne', one_mul]; linarith
            nlinarith [Real.rpow_nonneg (norm_nonneg s) α]
          rw [hw₁_n] at h2 h3; rw [hw₂_n]; linarith
        rw [show ‖Fsinh s‖ = ‖Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ))‖ /
            ‖Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))‖ from norm_div _ _]
        calc ‖Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ))‖ / ‖Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))‖
            ≤ ((l₁ / l₂ + 1) * ‖(l₂ : ℂ) * s ^ (α : ℂ)‖) /
                ((11 / 12) * ‖(l₂ : ℂ) * s ^ (α : ℂ)‖) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                ((norm_sinh_ge_of_sector hδ hw₂_re).1 hw₂_small)
          _ = 12 / 11 * (l₁ / l₂ + 1) := by field_simp [hw₂_pos.ne']
          _ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      · have hnum : ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))‖ ≤ 2 := by
          have h1 := norm_cosh_sub_one_le (hw₁_small.trans (by norm_num))
          have h2 : ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))‖ - 1 ≤
              ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) - 1‖ := by
            simpa using norm_sub_norm_le (Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))) 1
          have hsq : ‖(l₁ : ℂ) * s ^ (α : ℂ)‖ ^ 2 ≤ 1 / 4 := by
            nlinarith [norm_nonneg ((l₁ : ℂ) * s ^ (α : ℂ))]
          linarith
        rw [show ‖Fcosh s‖ = ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))‖ /
            ‖Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))‖ from norm_div _ _]
        calc ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ))‖ / ‖Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))‖
            ≤ 2 / (5 / 8) := div_le_div₀ (by norm_num) hnum (by norm_num)
              ((norm_cosh_ge_of_sector hδ hw₂_re).1 hw₂_small)
          _ = 16 / 5 := by norm_num
          _ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  let K0 : ℝ := max ((8 / 33) * (l₁ * (l₁ ^ 2 + l₂ ^ 2) / l₂))
    (max ((6 / 5) * (l₁ ^ 2 + l₂ ^ 2)) ((M + max (l₁ / l₂) 1) * (2 * l₂) ^ 2))
  have hK0 : 0 < K0 := by
    have hM1 : 0 < (M + max (l₁ / l₂) 1) * (2 * l₂) ^ 2 := by positivity
    exact lt_of_lt_of_le hM1 (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨hFsinh_diff, hFcosh_diff, ⟨C₁, hC₁, κ, hκ, r₀, hr₀, htail⟩, ⟨M, hM, hbd⟩, K0, hK0, ?_⟩
  intro s hs0 hsφ
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrpow2 : (‖s‖ ^ α) ^ 2 = ‖s‖ ^ (2 * α) := by
    rw [sq, ← Real.rpow_add hs_pos, two_mul]
  by_cases hbig : r₀ ≤ ‖s‖
  · obtain ⟨hs1, hs2⟩ := hbd s hs0 hsφ
    have hpow : 1 ≤ (2 * l₂) * ‖s‖ ^ α := by
      have := Real.rpow_le_rpow hr₀.le hbig hα₀.le
      dsimp only [r₀] at this
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one,
        div_le_iff₀' (by positivity : 0 < 2 * l₂)] at this
    have hpow2 : 1 ≤ (2 * l₂) ^ 2 * ‖s‖ ^ (2 * α) := by
      calc (1 : ℝ) ≤ ((2 * l₂) * ‖s‖ ^ α) ^ 2 := one_le_pow₀ hpow
        _ = (2 * l₂) ^ 2 * ‖s‖ ^ (2 * α) := by rw [mul_pow, hrpow2]
    have hM1 : M + max (l₁ / l₂) 1 ≤ K0 / (2 * l₂) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    refine ⟨?_, ?_⟩
    · have h1 : ‖Fsinh s - ((l₁ / l₂ : ℝ) : ℂ)‖ ≤ M + max (l₁ / l₂) 1 :=
        (norm_sub_le _ _).trans (by
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hl₁ hl₂.le)]
          linarith [le_max_left (l₁ / l₂) 1])
      calc ‖Fsinh s - ((l₁ / l₂ : ℝ) : ℂ)‖ ≤ M + max (l₁ / l₂) 1 := h1
        _ ≤ (K0 / (2 * l₂) ^ 2) * ((2 * l₂) ^ 2 * ‖s‖ ^ (2 * α)) := by
            have := mul_le_mul hM1 hpow2 zero_le_one (by positivity); simpa using this
        _ = K0 * ‖s‖ ^ (2 * α) := by field_simp [hl₂.ne']
    · have h1 : ‖Fcosh s - (1 : ℂ)‖ ≤ M + max (l₁ / l₂) 1 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [le_max_right (l₁ / l₂) 1])
      calc ‖Fcosh s - (1 : ℂ)‖ ≤ M + max (l₁ / l₂) 1 := h1
        _ ≤ (K0 / (2 * l₂) ^ 2) * ((2 * l₂) ^ 2 * ‖s‖ ^ (2 * α)) := by
            have := mul_le_mul hM1 hpow2 zero_le_one (by positivity); simpa using this
        _ = K0 * ‖s‖ ^ (2 * α) := by field_simp [hl₂.ne']
  · have hrs : ‖s‖ < r₀ := not_le.mp hbig
    obtain ⟨hw₂_re, _, hw₂_n, hw₁_n⟩ := hsector_w hs0 hsφ
    obtain ⟨hw₂_small, hw₁_small⟩ := hsmall_w s hs0 hsφ hrs
    have hs_u : s ∈ U := ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨fun harg ↦ by
      rw [harg, abs_of_pos Real.pi_pos] at hsφ
      linarith [hφ_lt], hs0⟩, (mul_pos hδ (Real.rpow_pos_of_pos hs_pos α)).trans_le
        (cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 hsφ).1⟩
    refine ⟨?_, ?_⟩
    · have hne : Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := hsinh_ne s hs_u
      have halg : Fsinh s - ((l₁ / l₂ : ℝ) : ℂ) =
          (((l₂ : ℂ) * (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) - (l₁ : ℂ) * s ^ (α : ℂ)) -
            (l₁ : ℂ) * (Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) - (l₂ : ℂ) * s ^ (α : ℂ))) /
            ((l₂ : ℂ) * Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)))) := by
        dsimp only [Fsinh]; push_cast
        rw [div_sub_div _ _ hne (Complex.ofReal_ne_zero.mpr hl₂.ne')]
        congr 1 <;> ring
      have hb1 := norm_sinh_sub_id_le (hw₁_small.trans (by norm_num))
      have hb2 := norm_sinh_sub_id_le (hw₂_small.trans (by norm_num))
      rw [hw₁_n] at hb1; rw [hw₂_n] at hb2
      have hnum : ‖(l₂ : ℂ) * (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) - (l₁ : ℂ) * s ^ (α : ℂ)) -
            (l₁ : ℂ) * (Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) - (l₂ : ℂ) * s ^ (α : ℂ))‖ ≤
          (2 / 9) * l₁ * l₂ * (l₁ ^ 2 + l₂ ^ 2) * (‖s‖ ^ α * ‖s‖ ^ (2 * α)) := by
        have h1 : ‖(l₂ : ℂ) * (Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) - (l₁ : ℂ) * s ^ (α : ℂ))‖ ≤
            l₂ * ((2 / 9) * (l₁ * ‖s‖ ^ α) ^ 3) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₂.le]
          exact mul_le_mul_of_nonneg_left hb1 hl₂.le
        have h2 : ‖(l₁ : ℂ) * (Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) - (l₂ : ℂ) * s ^ (α : ℂ))‖ ≤
            l₁ * ((2 / 9) * (l₂ * ‖s‖ ^ α) ^ 3) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₁]
          exact mul_le_mul_of_nonneg_left hb2 hl₁
        have hpow3 : (‖s‖ ^ α) ^ 3 = ‖s‖ ^ α * ‖s‖ ^ (2 * α) := by
          rw [pow_succ', hrpow2]
        calc ‖_‖ ≤ ‖(l₂ : ℂ) * _‖ + ‖(l₁ : ℂ) * _‖ := norm_sub_le _ _
          _ ≤ l₂ * ((2 / 9) * (l₁ * ‖s‖ ^ α) ^ 3) + l₁ * ((2 / 9) * (l₂ * ‖s‖ ^ α) ^ 3) :=
              add_le_add h1 h2
          _ = (2 / 9) * l₁ * l₂ * (l₁ ^ 2 + l₂ ^ 2) * (‖s‖ ^ α) ^ 3 := by ring
          _ = _ := by rw [hpow3]
      have hden_ge : l₂ * ((11 / 12) * (l₂ * ‖s‖ ^ α)) ≤
          ‖(l₂ : ℂ) * Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₂.le, ← hw₂_n]
        exact mul_le_mul_of_nonneg_left ((norm_sinh_ge_of_sector hδ hw₂_re).1 hw₂_small) hl₂.le
      have hden_pos : 0 < l₂ * ((11 / 12) * (l₂ * ‖s‖ ^ α)) :=
        mul_pos hl₂ (mul_pos (by norm_num) (mul_pos hl₂ (Real.rpow_pos_of_pos hs_pos α)))
      rw [halg, norm_div]
      calc ‖_‖ / ‖(l₂ : ℂ) * Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ))‖
          ≤ ((2 / 9) * l₁ * l₂ * (l₁ ^ 2 + l₂ ^ 2) * (‖s‖ ^ α * ‖s‖ ^ (2 * α))) /
              (l₂ * ((11 / 12) * (l₂ * ‖s‖ ^ α))) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_ge
        _ = (8 / 33) * (l₁ * (l₁ ^ 2 + l₂ ^ 2) / l₂) * ‖s‖ ^ (2 * α) := by
            have hr_ne : ‖s‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
            field_simp [hl₂.ne', hr_ne]; ring
        _ ≤ K0 * ‖s‖ ^ (2 * α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hne : Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) ≠ 0 := hcosh_ne s hs_u
      have halg : Fcosh s - (1 : ℂ) =
          ((Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) - 1) -
            (Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) - 1)) /
            Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) := by
        dsimp only [Fcosh]; rw [div_sub_one hne]; ring
      have hb1 := norm_cosh_sub_one_le (hw₁_small.trans (by norm_num))
      have hb2 := norm_cosh_sub_one_le (hw₂_small.trans (by norm_num))
      rw [hw₁_n] at hb1; rw [hw₂_n] at hb2
      have hnum : ‖(Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) - 1) -
            (Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) - 1)‖ ≤
          (3 / 4) * (l₁ ^ 2 + l₂ ^ 2) * ‖s‖ ^ (2 * α) := by
        calc ‖_‖ ≤ ‖Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) - 1‖ +
                ‖Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) - 1‖ := norm_sub_le _ _
          _ ≤ (3 / 4) * (l₁ * ‖s‖ ^ α) ^ 2 + (3 / 4) * (l₂ * ‖s‖ ^ α) ^ 2 := add_le_add hb1 hb2
          _ = (3 / 4) * (l₁ ^ 2 + l₂ ^ 2) * ‖s‖ ^ (2 * α) := by
              rw [mul_pow, mul_pow, hrpow2]; ring
      rw [halg, norm_div]
      calc ‖_‖ / ‖Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ))‖
          ≤ ((3 / 4) * (l₁ ^ 2 + l₂ ^ 2) * ‖s‖ ^ (2 * α)) / (5 / 8) :=
            div_le_div₀ (by positivity) hnum (by norm_num)
              ((norm_cosh_ge_of_sector hδ hw₂_re).1 hw₂_small)
        _ = (6 / 5) * (l₁ ^ 2 + l₂ ^ 2) * ‖s‖ ^ (2 * α) := by ring
        _ ≤ K0 * ‖s‖ ^ (2 * α) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (Real.rpow_nonneg (norm_nonneg _) _)

private lemma integrableOn_sinh_and_cosh_ratio {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    IntegrableOn (sinhRatioKernel α l₁ l₂) (Ioi 0) volume ∧
      IntegrableOn (coshRatioKernel α l₁ l₂) (Ioi 0) volume := by
  let φ : ℝ := (π / 2 + min π (π / (2 * α))) / 2
  have hpi2 : π / 2 < min π (π / (2 * α)) := lt_min (by linarith [Real.pi_pos])
    ((lt_div_iff₀ (mul_pos two_pos hα₀)).mpr (by nlinarith [Real.pi_pos]))
  have hφ1 : π / 2 < φ := by dsimp [φ]; linarith
  have hφ2 : φ < π := by dsimp [φ]; linarith [min_le_left π (π / (2 * α))]
  have hαφ : α * φ < π / 2 := (mul_lt_mul_of_pos_left
    (show φ < π / (2 * α) by dsimp [φ]; linarith [min_le_right π (π / (2 * α))]) hα₀).trans_eq
    (by field_simp [hα₀.ne'])
  obtain ⟨hFd1, hFd2, ⟨C₁, hC₁, κ, hκ, r₀, hr₀, htail⟩, ⟨M, hM, hbd⟩, ⟨C₂, hC₂, hzero⟩⟩ :=
    sector_decay_and_zero_bounds (α := α) (l₁ := l₁) (l₂ := l₂) hα₀ hαφ hl₁ hl₁₂
      (by linarith [Real.pi_pos]) hφ2
  let B : ℝ := C₂ * Real.Gamma (2 * α + 1) / (π * (-Real.cos φ) ^ (2 * α + 1))
  have hI_of_dec : ∀ {K : ℝ → ℝ}, Continuous K →
      (∀ t ∈ Ioi (0 : ℝ), |K t| ≤ B * t ^ (-(1 + 2 * α))) → IntegrableOn K (Ioi 0) volume :=
    fun {K} hKc hKd ↦ by
      have h1 : IntegrableOn K (Ioc 0 1) volume :=
        hKc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h2 : IntegrableOn K (Ioi 1) volume :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + 2 * α) < -1) zero_lt_one).const_mul B
          ).mono' hKc.aestronglyMeasurable.restrict
            (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
              simpa [Real.norm_eq_abs] using hKd t (lt_trans zero_lt_one ht))
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2
  have hcpow_conj : ∀ {s : ℂ}, s ∈ Complex.slitPlane →
      (starRingEnd ℂ s) ^ (α : ℂ) = starRingEnd ℂ (s ^ (α : ℂ)) := fun {s} hs ↦ by
    simpa [Complex.conj_ofReal] using
      (congrArg (starRingEnd ℂ)
        (Complex.cpow_conj s (α : ℂ) (Complex.mem_slitPlane_iff_arg.mp hs).1)).symm
  refine ⟨hI_of_dec (continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂) fun t ht ↦ ?_,
    hI_of_dec (continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂) fun t ht ↦ ?_⟩
  · have hre := congrArg Complex.re
      (verticalLineIntegral_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂ one_pos (t := t)).symm
    rw [Complex.ofReal_re] at hre; rw [hre]
    exact hankel_decay_of_sector hα₀ hα₁ hC₁ hκ hr₀ hM hC₂ ht one_pos hφ1 hφ2 hαφ hFd1
      (fun s hs0 harg hrs ↦ (htail s hs0 harg hrs).1) (fun s hs0 harg ↦ (hbd s hs0 harg).1)
      (fun s hs0 harg ↦ (hzero s hs0 harg).1) fun s hs ↦ by
        simp only [map_div₀, ← Complex.sinh_conj, map_mul, Complex.conj_ofReal, ← hcpow_conj hs]
  · have hre := congrArg Complex.re
      (verticalLineIntegral_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂ one_pos (t := t)).symm
    rw [Complex.ofReal_re] at hre; rw [hre]
    exact hankel_decay_of_sector hα₀ hα₁ hC₁ hκ hr₀ hM hC₂ ht one_pos hφ1 hφ2 hαφ hFd2
      (fun s hs0 harg hrs ↦ (htail s hs0 harg hrs).2) (fun s hs0 harg ↦ (hbd s hs0 harg).2)
      (fun s hs0 harg ↦ (hzero s hs0 harg).2) fun s hs ↦ by
        simp only [map_div₀, ← Complex.cosh_conj, map_mul, Complex.conj_ofReal, ← hcpow_conj hs]

/-- Global $L^1(0, \infty)$ integrability of `Real.sinhRatioKernel`. -/
theorem integrableOn_sinhRatioKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    IntegrableOn (sinhRatioKernel α l₁ l₂) (Ioi 0) volume :=
  (integrableOn_sinh_and_cosh_ratio hα₀ hα₁ hl₁ hl₁₂).1

/-- Global $L^1(0, \infty)$ integrability of `Real.coshRatioKernel`. -/
theorem integrableOn_coshRatioKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    IntegrableOn (coshRatioKernel α l₁ l₂) (Ioi 0) volume :=
  (integrableOn_sinh_and_cosh_ratio hα₀ hα₁ hl₁ hl₁₂).2

/-- Closed right-half-plane complex Laplace transform for `Real.sinhRatioKernel` (`0 ≤ s.re`,
`s ≠ 0`). -/
theorem cexp_laplace_sinhRatioKernel {α l₁ l₂ : ℝ} {s : ℂ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * (sinhRatioKernel α l₁ l₂ t : ℂ) =
      Complex.sinh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.sinh ((l₂ : ℂ) * s ^ (α : ℂ)) := by
  rcases hs.eq_or_lt with hsre0 | hspos
  · have h_l1 := integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂
    have _ := continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂
    let seq : ℕ → ℂ := fun n ↦ s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_pos : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
      simp only [seq, Complex.add_re, Complex.ofReal_re, ← hsre0, zero_add]; positivity
    have hseq_lim : Tendsto seq atTop (𝓝 s) := by
      simpa [seq] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have hL : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(seq n * (t : ℂ))) *
        (sinhRatioKernel α l₁ l₂ t : ℂ)) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) *
          (sinhRatioKernel α l₁ l₂ t : ℂ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun t ↦ |sinhRatioKernel α l₁ l₂ t|)
        (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
            show (-(seq n * (t : ℂ))).re = -((seq n).re * t) by simp]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (hseq_pos n).le (mem_Ioi.mp ht).le))))
        h_l1.norm (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          ((Complex.continuous_exp.continuousAt.comp
            (continuousAt_id.mul continuousAt_const).neg).mul continuousAt_const).tendsto.comp
              hseq_lim)
    let φ : ℝ := (π / 2 + min π (π / (2 * α))) / 2
    have hpi2 : π / 2 < min π (π / (2 * α)) := lt_min (by linarith [Real.pi_pos])
      ((lt_div_iff₀ (mul_pos two_pos hα₀)).mpr (by nlinarith [Real.pi_pos]))
    have hαφ : α * φ < π / 2 := (mul_lt_mul_of_pos_left
      (show φ < π / (2 * α) by dsimp [φ]; linarith [min_le_right π (π / (2 * α))]) hα₀).trans_eq
      (by field_simp [hα₀.ne'])
    have hs_slit : s ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ hs0 ?_)
      exact Complex.ext (by simp [← hsre0]) him
    have harg : |s.arg| ≤ φ :=
      (Complex.abs_arg_le_pi_div_two_iff.mpr hs).trans (by dsimp [φ]; linarith)
    have hcp := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 harg
    have hsU : s ∈ {z : ℂ | z ∈ Complex.slitPlane ∧ 0 < (z ^ (α : ℂ)).re} :=
      ⟨hs_slit, (mul_pos hcp.2.1 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α)).trans_le hcp.1⟩
    have hφ2 : φ < π := by dsimp [φ]; linarith [min_le_left π (π / (2 * α))]
    have hFd := (sector_decay_and_zero_bounds hα₀ hαφ hl₁ hl₁₂ (by dsimp [φ]; positivity) hφ2).1
    have hR := ((hFd _ hsU).differentiableAt ((isOpen_sector_slitPlane α).mem_nhds
      hsU)).continuousAt.tendsto.comp hseq_lim
    exact tendsto_nhds_unique hL (hR.congr fun n ↦
      (cexp_laplace_sinhRatioKernel_of_re_pos hα₀ hα₁ hl₁ hl₁₂ (hseq_pos n)).symm)
  · exact cexp_laplace_sinhRatioKernel_of_re_pos hα₀ hα₁ hl₁ hl₁₂ hspos

/-- Closed right-half-plane complex Laplace transform for `Real.coshRatioKernel` (`0 ≤ s.re`). -/
theorem cexp_laplace_coshRatioKernel {α l₁ l₂ : ℝ} {s : ℂ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 ≤ s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * (coshRatioKernel α l₁ l₂ t : ℂ) =
      Complex.cosh ((l₁ : ℂ) * s ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * s ^ (α : ℂ)) := by
  rcases hs.eq_or_lt with hsre0 | hspos
  · have h_l1 := integrableOn_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂
    have _ := continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂
    let seq : ℕ → ℂ := fun n ↦ s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_pos : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
      simp only [seq, Complex.add_re, Complex.ofReal_re, ← hsre0, zero_add]; positivity
    have hseq_lim : Tendsto seq atTop (𝓝 s) := by
      simpa [seq] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have hL : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(seq n * (t : ℂ))) *
        (coshRatioKernel α l₁ l₂ t : ℂ)) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) *
          (coshRatioKernel α l₁ l₂ t : ℂ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun t ↦ |coshRatioKernel α l₁ l₂ t|)
        (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
            show (-(seq n * (t : ℂ))).re = -((seq n).re * t) by simp]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (hseq_pos n).le (mem_Ioi.mp ht).le))))
        h_l1.norm (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          ((Complex.continuous_exp.continuousAt.comp
            (continuousAt_id.mul continuousAt_const).neg).mul continuousAt_const).tendsto.comp
              hseq_lim)
    have hcont_F : ContinuousAt (fun z : ℂ ↦
        Complex.cosh ((l₁ : ℂ) * z ^ (α : ℂ)) / Complex.cosh ((l₂ : ℂ) * z ^ (α : ℂ))) s := by
      by_cases hs0 : s = 0
      · subst hs0
        have hc : ContinuousAt (fun z : ℂ ↦ z ^ (α : ℂ)) 0 :=
          Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by simpa using hα₀)
        refine ((Complex.continuous_cosh.continuousAt.comp (continuousAt_const.mul hc)).div
          (Complex.continuous_cosh.continuousAt.comp (continuousAt_const.mul hc)) ?_)
        rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), mul_zero, Complex.cosh_zero]
        exact one_ne_zero
      · let φ : ℝ := (π / 2 + min π (π / (2 * α))) / 2
        have hpi2 : π / 2 < min π (π / (2 * α)) := lt_min (by linarith [Real.pi_pos])
          ((lt_div_iff₀ (mul_pos two_pos hα₀)).mpr (by nlinarith [Real.pi_pos]))
        have hαφ : α * φ < π / 2 := (mul_lt_mul_of_pos_left
          (show φ < π / (2 * α) by dsimp [φ]; linarith [min_le_right π (π / (2 * α))])
          hα₀).trans_eq (by field_simp [hα₀.ne'])
        have hs_slit : s ∈ Complex.slitPlane := by
          refine Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ hs0 ?_)
          exact Complex.ext (by simp [← hsre0]) him
        have harg : |s.arg| ≤ φ :=
          (Complex.abs_arg_le_pi_div_two_iff.mpr hs).trans (by dsimp [φ]; linarith)
        have hcp := cpow_re_ge_cos_of_abs_arg_le hα₀ hαφ hs0 harg
        have hsU : s ∈ {z : ℂ | z ∈ Complex.slitPlane ∧ 0 < (z ^ (α : ℂ)).re} :=
          ⟨hs_slit, (mul_pos hcp.2.1 (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs0) α)).trans_le
            hcp.1⟩
        have hφ2 : φ < π := by dsimp [φ]; linarith [min_le_left π (π / (2 * α))]
        have hFd := (sector_decay_and_zero_bounds hα₀ hαφ hl₁ hl₁₂ (by dsimp [φ]; positivity)
          hφ2).2.1
        exact ((hFd _ hsU).differentiableAt ((isOpen_sector_slitPlane α).mem_nhds
          hsU)).continuousAt
    exact tendsto_nhds_unique hL ((hcont_F.tendsto.comp hseq_lim).congr fun n ↦
      (cexp_laplace_coshRatioKernel_of_re_pos hα₀ hα₁ hl₁ hl₁₂ (hseq_pos n)).symm)
  · exact cexp_laplace_coshRatioKernel_of_re_pos hα₀ hα₁ hl₁ hl₁₂ hspos

/-- Real Laplace transform evaluation on `0 < s` for `Real.sinhRatioKernel`. -/
theorem laplace_sinhRatioKernel {α l₁ l₂ s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * sinhRatioKernel α l₁ l₂ t =
      Real.sinh (l₁ * s ^ α) / Real.sinh (l₂ * s ^ α) := by
  have hint_r : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * sinhRatioKernel α l₁ l₂ t)
      (Ioi 0) volume := by
    have _ := continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂
    refine (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (mem_Ioi.mp ht).le))))
  have hc := congrArg Complex.re (cexp_laplace_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂
    (s := (s : ℂ)) (by simpa using hs.le) (Complex.ofReal_ne_zero.mpr hs.ne'))
  have heq_l : (∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * (t : ℂ))) *
      (sinhRatioKernel α l₁ l₂ t : ℂ)) =
      ∫ t in Ioi (0 : ℝ),
        Complex.ofRealCLM (Real.exp (-(s * t)) * sinhRatioKernel α l₁ l₂ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [Complex.ofRealCLM_apply]
  rw [heq_l, Complex.ofRealCLM.integral_comp_comm hint_r, Complex.ofRealCLM_apply,
    Complex.ofReal_re, ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sinh, ← Complex.ofReal_sinh, ← Complex.ofReal_div, Complex.ofReal_re] at hc
  exact hc

/-- Real Laplace transform evaluation on `0 ≤ s` for `Real.coshRatioKernel`. -/
theorem laplace_coshRatioKernel {α l₁ l₂ s : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * coshRatioKernel α l₁ l₂ t =
      Real.cosh (l₁ * s ^ α) / Real.cosh (l₂ * s ^ α) := by
  have hint_r : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * coshRatioKernel α l₁ l₂ t)
      (Ioi 0) volume := by
    have _ := continuous_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂
    refine (integrableOn_coshRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (mem_Ioi.mp ht).le))))
  have hc := congrArg Complex.re (cexp_laplace_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂
    (s := (s : ℂ)) (by simpa using hs))
  have heq_l : (∫ t in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * (t : ℂ))) *
      (coshRatioKernel α l₁ l₂ t : ℂ)) =
      ∫ t in Ioi (0 : ℝ),
        Complex.ofRealCLM (Real.exp (-(s * t)) * coshRatioKernel α l₁ l₂ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [Complex.ofRealCLM_apply]
  rw [heq_l, Complex.ofRealCLM.integral_comp_comm hint_r, Complex.ofRealCLM_apply,
    Complex.ofReal_re, ← Complex.ofReal_cpow hs, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cosh, ← Complex.ofReal_div, Complex.ofReal_re] at hc
  exact hc

/-- Global integral `∫ t in Ioi 0, Real.sinhRatioKernel α l₁ l₂ t = l₁ / l₂`. -/
theorem integral_sinhRatioKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    ∫ t in Ioi (0 : ℝ), sinhRatioKernel α l₁ l₂ t = l₁ / l₂ := by
  have hl₂ : 0 < l₂ := hl₁.trans_lt hl₁₂
  rcases hl₁.eq_or_lt with rfl | hl₁_pos
  · simp [sinhRatioKernel_zero_left]
  · let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun _ ↦ by positivity
    have hseq_lim : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have _ := continuous_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂
    have hL' : Tendsto (fun n : ℕ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-(seq n * t)) * sinhRatioKernel α l₁ l₂ t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(0 * t)) * sinhRatioKernel α l₁ l₂ t)) :=
      tendsto_integral_filter_of_dominated_convergence (fun t ↦ |sinhRatioKernel α l₁ l₂ t|)
        (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (hseq_pos n).le (mem_Ioi.mp ht).le))))
        (integrableOn_sinhRatioKernel_Ioi hα₀ hα₁ hl₁ hl₁₂).norm
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          ((Real.continuous_exp.continuousAt.comp
            (continuousAt_id.mul continuousAt_const).neg).mul continuousAt_const).tendsto.comp
              hseq_lim)
    have hL : Tendsto (fun n : ℕ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-(seq n * t)) * sinhRatioKernel α l₁ l₂ t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), sinhRatioKernel α l₁ l₂ t)) := by
      simpa using hL'
    have h_slope : ∀ {c : ℝ}, 0 < c →
        Tendsto (fun n : ℕ ↦ Real.sinh (c * (seq n) ^ α) / (c * (seq n) ^ α)) atTop (𝓝 1) := by
      intro c hc
      have hderiv : Tendsto (slope Real.sinh 0) (𝓝[≠] 0) (𝓝 1) := by
        simpa [Real.cosh_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
      have hlim_u : Tendsto (fun n : ℕ ↦ c * (seq n) ^ α) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          simpa [Real.zero_rpow hα₀.ne'] using tendsto_const_nhds.mul
            (((Real.continuous_rpow_const hα₀.le).continuousAt.tendsto).comp hseq_lim)) ?_
        exact Eventually.of_forall fun n ↦ (mul_pos hc (Real.rpow_pos_of_pos (hseq_pos n) α)).ne'
      exact (hderiv.comp hlim_u).congr fun n ↦ by simp [Function.comp, slope_def_field]
    have hR : Tendsto (fun n : ℕ ↦
        Real.sinh (l₁ * (seq n) ^ α) / Real.sinh (l₂ * (seq n) ^ α)) atTop (𝓝 (l₁ / l₂)) := by
      have hratio : Tendsto (fun n : ℕ ↦
          (Real.sinh (l₁ * (seq n) ^ α) / (l₁ * (seq n) ^ α) /
            (Real.sinh (l₂ * (seq n) ^ α) / (l₂ * (seq n) ^ α))) * (l₁ / l₂))
          atTop (𝓝 ((1 / 1) * (l₁ / l₂))) :=
        ((h_slope hl₁_pos).div (h_slope hl₂) one_ne_zero).mul_const (l₁ / l₂)
      have hratio' : Tendsto (fun n : ℕ ↦
          (Real.sinh (l₁ * (seq n) ^ α) / (l₁ * (seq n) ^ α) /
            (Real.sinh (l₂ * (seq n) ^ α) / (l₂ * (seq n) ^ α))) * (l₁ / l₂))
          atTop (𝓝 (l₁ / l₂)) := by simpa using hratio
      refine hratio'.congr fun n ↦ ?_
      have hne : (seq n) ^ α ≠ 0 := (Real.rpow_pos_of_pos (hseq_pos n) α).ne'
      field_simp [hl₁_pos.ne', hl₂.ne', hne]
    exact tendsto_nhds_unique hL (hR.congr fun n ↦
      (laplace_sinhRatioKernel hα₀ hα₁ hl₁ hl₁₂ (hseq_pos n)).symm)

/-- Global integral `∫ t in Ioi 0, Real.coshRatioKernel α l₁ l₂ t = 1`. -/
theorem integral_coshRatioKernel_Ioi {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 ≤ l₁) (hl₁₂ : l₁ < l₂) :
    ∫ t in Ioi (0 : ℝ), coshRatioKernel α l₁ l₂ t = 1 := by
  simpa [Real.zero_rpow hα₀.ne'] using laplace_coshRatioKernel hα₀ hα₁ hl₁ hl₁₂ le_rfl

end Real
