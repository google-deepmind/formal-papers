module

public import PaperLib.NumericalAnalysis.BoundaryElement.BoundarySobolev
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametrized Planar Single-Layer Potentials, Circle Capacity, and Slit Crack Identities

Analytic theory for the two-dimensional Laplace single-layer boundary integral operator and energy
bilinear form on parametrized planar curves in `EuclideanSpace ℝ (Fin 2)`:

1. **Parametrized single-layer operator and energy form**:
   `singleLayerPotentialParam`, `singleLayerFormParam`, and `logKernelEntry`, together with their
   bridge to `BoundaryElement.boundaryL2Inner`, linearity, Fubini symmetry
   `singleLayerFormParam_comm`, the logarithmic sign identity
   `singleLayerFormParam_eq_neg_logKernelEntry`, small-diameter nonnegativity
   `singleLayerFormParam_nonneg_of_diam_le_one`, and strict positivity for nonnegative continuous
   nontrivial densities on curves of diameter strictly less than `1`.
2. **Exact single-layer potential on circles and capacity witnesses**:
   `circleCurve` and `circleCurveDeriv`, exact evaluation
   `singleLayerPotentialParam_circleCurve_const_one` via
   `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`, constant interior/boundary
   potential `-R * Real.log R`, the unit-circle (`R = 1`) capacity degeneracy witness
   (`singleLayerPotentialParam_unitCircle_const_one`, `singleLayerFormParam_unitCircle_const_one`),
   and negativity witnesses for `R > 1` (including `R = 2`).
3. **Exact slit crack Chebyshev density and energy identity ($\Gamma = [-1, 1] \times \{0\}$)**:
   Cauchy-integral and dominated-convergence evaluation `integral_log_norm_circleMap_sub_mul_cos`,
   the Chebyshev-measure singular integral `integral_log_abs_sub_mul_div_sqrt_one_sub_sq`, exact
   potential `singleLayerPotentialParam_slitCrackDensity` (`= -x / 2`), and exact energy
   `singleLayerFormParam_slitCrackDensity` (`= π / 4`).
4. **Two-panel `[0, 1/2]` Galerkin matrix SPD and negativity witness**:
   exact piecewise-constant two-panel logarithmic matrix `twoPanelLogMatrix` and single-layer
   Galerkin matrix `twoPanelSingleLayerMatrix`, proving `twoPanelSingleLayerMatrix.PosDef` while
   `∀ c ≠ 0, c ⬝ᵥ (twoPanelLogMatrix *ᵥ c) < 0` (so `¬ twoPanelLogMatrix.PosSemidef`).

## Main declarations

* `BoundaryElement.singleLayerPotentialParam`, `BoundaryElement.singleLayerFormParam`,
  `BoundaryElement.logKernelEntry`, `BoundaryElement.singleLayerFormParam_eq_boundaryL2Inner`,
  `BoundaryElement.singleLayerFormParam_eq_neg_logKernelEntry`,
  `BoundaryElement.singleLayerFormParam_comm`,
  `BoundaryElement.singleLayerFormParam_nonneg_of_diam_le_one`,
  `BoundaryElement.singleLayerFormParam_pos_of_diam_lt_one`,
  `BoundaryElement.logKernelEntry_neg_of_diam_lt_one`.
* `BoundaryElement.circleCurve`, `BoundaryElement.circleCurveDeriv`,
  `BoundaryElement.hasDerivAt_circleCurve`, `BoundaryElement.curveSpeed_circleCurveDeriv_eq`,
  `BoundaryElement.toComplex_circleCurve_eq_circleMap`,
  `BoundaryElement.singleLayerPotentialParam_circleCurve_const_one`,
  `BoundaryElement.singleLayerPotentialParam_unitCircle_const_one`,
  `BoundaryElement.singleLayerFormParam_unitCircle_const_one`,
  `BoundaryElement.singleLayerFormParam_circleCurve_const_one`,
  `BoundaryElement.singleLayerFormParam_circleCurve_two_const_one`.
* `BoundaryElement.slitSegmentCurve`, `BoundaryElement.slitCrackDensity`,
  `BoundaryElement.integral_log_norm_circleMap_sub_mul_cos`,
  `BoundaryElement.integral_log_abs_sub_mul_div_sqrt_one_sub_sq`,
  `BoundaryElement.singleLayerPotentialParam_slitCrackDensity`,
  `BoundaryElement.singleLayerFormParam_slitCrackDensity`.
* `BoundaryElement.twoPanelIndicator`, `BoundaryElement.twoPanelLogMatrix`,
  `BoundaryElement.twoPanelSingleLayerMatrix`, `BoundaryElement.twoPanelSingleLayerMatrix_posDef`,
  `BoundaryElement.dotProduct_mulVec_twoPanelLogMatrix_neg`,
  `BoundaryElement.not_posSemidef_twoPanelLogMatrix`.

## References

* Antonella Falini, Carlotta Giannelli, Tadej Kanduc, Maria Lucia Sampoli, Alessandra Sestini,
  *An adaptive IGA-BEM with hierarchical B-splines based on quasi-interpolation quadrature
  schemes*, arXiv:1807.03563 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Metric Set

open scoped Interval Real ComplexConjugate Topology Matrix

namespace BoundaryElement

/-! ### Section 1: Parametrized Single-Layer Operator and Energy Form -/

section ParametrizedSingleLayer

/-- Parametrized 2D Laplace single-layer potential
$(V\varphi)(x) = \int_a^b G(x, \gamma(t))\,\varphi(t)\,\|\gamma'(t)\|\,\mathrm{d}t$. -/
noncomputable def singleLayerPotentialParam
    (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in a..b, singleLayerKernel x (γ t) * φ t * curveSpeed γDeriv t

section Linearity

variable (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)

theorem singleLayerPotentialParam_def (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam γ γDeriv a b φ x =
      ∫ t in a..b, singleLayerKernel x (γ t) * φ t * curveSpeed γDeriv t := rfl

theorem singleLayerPotentialParam_apply (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam γ γDeriv a b φ x =
      ∫ t in a..b, singleLayerKernel x (γ t) * φ t * curveSpeed γDeriv t := rfl

theorem singleLayerPotentialParam_zero (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam γ γDeriv a b (fun _ ↦ 0) x = 0 := by
  simp [singleLayerPotentialParam_def]

theorem singleLayerPotentialParam_smul (c : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam γ γDeriv a b (fun t ↦ c * φ t) x =
      c * singleLayerPotentialParam γ γDeriv a b φ x := by
  simp only [singleLayerPotentialParam_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem singleLayerPotentialParam_neg (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam γ γDeriv a b (fun t ↦ -φ t) x =
      -singleLayerPotentialParam γ γDeriv a b φ x := by
  rw [show (fun t ↦ -φ t) = (fun t ↦ (-1) * φ t) by funext t; ring,
    singleLayerPotentialParam_smul]; ring

theorem singleLayerPotentialParam_add (φ₁ φ₂ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (h₁ : IntervalIntegrable
      (fun t ↦ singleLayerKernel x (γ t) * φ₁ t * curveSpeed γDeriv t) volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ singleLayerKernel x (γ t) * φ₂ t * curveSpeed γDeriv t) volume a b) :
    singleLayerPotentialParam γ γDeriv a b (fun t ↦ φ₁ t + φ₂ t) x =
      singleLayerPotentialParam γ γDeriv a b φ₁ x +
        singleLayerPotentialParam γ γDeriv a b φ₂ x := by
  simp only [singleLayerPotentialParam_def, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem singleLayerPotentialParam_sub (φ₁ φ₂ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (h₁ : IntervalIntegrable
      (fun t ↦ singleLayerKernel x (γ t) * φ₁ t * curveSpeed γDeriv t) volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ singleLayerKernel x (γ t) * φ₂ t * curveSpeed γDeriv t) volume a b) :
    singleLayerPotentialParam γ γDeriv a b (fun t ↦ φ₁ t - φ₂ t) x =
      singleLayerPotentialParam γ γDeriv a b φ₁ x -
        singleLayerPotentialParam γ γDeriv a b φ₂ x := by
  simp only [singleLayerPotentialParam_def, ← intervalIntegral.integral_sub h₁ h₂]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

end Linearity

/-- Parametrized 2D Laplace single-layer bilinear energy form
$\langle V\varphi, \psi \rangle_\Gamma =
\int_a^b \psi(s)\,(V\varphi)(\gamma(s))\,\|\gamma'(s)\|\,\mathrm{d}s$. -/
noncomputable def singleLayerFormParam (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (φ ψ : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, ψ s * singleLayerPotentialParam γ γDeriv a b φ (γ s) * curveSpeed γDeriv s

/-- Parametrized unscaled logarithmic kernel bilinear pairing
$\int_a^b \psi(s)\left(\int_a^b \log\|\gamma(s) - \gamma(t)\|\,\varphi(t)\,
\|\gamma'(t)\|\,\mathrm{d}t\right)\|\gamma'(s)\|\,\mathrm{d}s$. -/
noncomputable def logKernelEntry (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (φ ψ : ℝ → ℝ) : ℝ :=
  ∫ s in a..b,
    ψ s * (∫ t in a..b, Real.log ‖γ s - γ t‖ * φ t * curveSpeed γDeriv t) * curveSpeed γDeriv s

section FormLinearity

variable (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)

theorem singleLayerFormParam_def (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ ψ =
      ∫ s in a..b, ψ s * singleLayerPotentialParam γ γDeriv a b φ (γ s) *
        curveSpeed γDeriv s := rfl

theorem singleLayerFormParam_apply (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ ψ =
      ∫ s in a..b, ψ s * singleLayerPotentialParam γ γDeriv a b φ (γ s) *
        curveSpeed γDeriv s := rfl

/-- Identification of `singleLayerFormParam` with `boundaryL2Inner`. -/
theorem singleLayerFormParam_eq_boundaryL2Inner (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ ψ =
      boundaryL2Inner γDeriv a b ψ (fun s ↦ singleLayerPotentialParam γ γDeriv a b φ (γ s)) := by
  simp only [singleLayerFormParam_def, boundaryL2Inner_def, curveSpeed_def]

theorem logKernelEntry_def (φ ψ : ℝ → ℝ) :
    logKernelEntry γ γDeriv a b φ ψ =
      ∫ s in a..b,
        ψ s * (∫ t in a..b, Real.log ‖γ s - γ t‖ * φ t * curveSpeed γDeriv t) *
          curveSpeed γDeriv s := rfl

theorem logKernelEntry_apply (φ ψ : ℝ → ℝ) :
    logKernelEntry γ γDeriv a b φ ψ =
      ∫ s in a..b,
        ψ s * (∫ t in a..b, Real.log ‖γ s - γ t‖ * φ t * curveSpeed γDeriv t) *
          curveSpeed γDeriv s := rfl

/-- Exact scaling relation $\langle V\varphi, \psi \rangle_\Gamma =
-\frac{1}{2\pi}\,\mathrm{logKernelEntry}(\varphi, \psi)$. -/
theorem singleLayerFormParam_eq_neg_logKernelEntry (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ ψ =
      -(1 / (2 * Real.pi)) * logKernelEntry γ γDeriv a b φ ψ := by
  rw [singleLayerFormParam_def, logKernelEntry_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [singleLayerPotentialParam_def]
  have hinner : ∫ t in a..b, singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv t =
      -(1 / (2 * Real.pi)) * ∫ t in a..b, Real.log ‖γ s - γ t‖ * φ t * curveSpeed γDeriv t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [singleLayerKernel_def]; ring
  rw [hinner]; ring

theorem singleLayerFormParam_zero_left (ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b (fun _ ↦ 0) ψ = 0 := by
  simp [singleLayerFormParam_def, singleLayerPotentialParam_zero]

theorem singleLayerFormParam_zero_right (φ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ (fun _ ↦ 0) = 0 := by
  simp [singleLayerFormParam_def]

theorem singleLayerFormParam_smul_left (c : ℝ) (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b (fun t ↦ c * φ t) ψ =
      c * singleLayerFormParam γ γDeriv a b φ ψ := by
  simp only [singleLayerFormParam_def, singleLayerPotentialParam_smul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem singleLayerFormParam_smul_right (c : ℝ) (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ (fun s ↦ c * ψ s) =
      c * singleLayerFormParam γ γDeriv a b φ ψ := by
  simp only [singleLayerFormParam_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem singleLayerFormParam_neg_left (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b (fun t ↦ -φ t) ψ =
      -singleLayerFormParam γ γDeriv a b φ ψ := by
  rw [show (fun t ↦ -φ t) = (fun t ↦ (-1) * φ t) by funext t; ring,
    singleLayerFormParam_smul_left]; ring

theorem singleLayerFormParam_neg_right (φ ψ : ℝ → ℝ) :
    singleLayerFormParam γ γDeriv a b φ (fun s ↦ -ψ s) =
      -singleLayerFormParam γ γDeriv a b φ ψ := by
  rw [show (fun s ↦ -ψ s) = (fun s ↦ (-1) * ψ s) by funext s; ring,
    singleLayerFormParam_smul_right]; ring

theorem singleLayerFormParam_add_right (φ ψ₁ ψ₂ : ℝ → ℝ)
    (h₁ : IntervalIntegrable
      (fun s ↦ ψ₁ s * singleLayerPotentialParam γ γDeriv a b φ (γ s) * curveSpeed γDeriv s)
      volume a b)
    (h₂ : IntervalIntegrable
      (fun s ↦ ψ₂ s * singleLayerPotentialParam γ γDeriv a b φ (γ s) * curveSpeed γDeriv s)
      volume a b) :
    singleLayerFormParam γ γDeriv a b φ (fun s ↦ ψ₁ s + ψ₂ s) =
      singleLayerFormParam γ γDeriv a b φ ψ₁ + singleLayerFormParam γ γDeriv a b φ ψ₂ := by
  simp only [singleLayerFormParam_def, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

theorem singleLayerFormParam_add_left (φ₁ φ₂ ψ : ℝ → ℝ)
    (hin₁ : ∀ s ∈ Set.uIcc a b, IntervalIntegrable
      (fun t ↦ singleLayerKernel (γ s) (γ t) * φ₁ t * curveSpeed γDeriv t) volume a b)
    (hin₂ : ∀ s ∈ Set.uIcc a b, IntervalIntegrable
      (fun t ↦ singleLayerKernel (γ s) (γ t) * φ₂ t * curveSpeed γDeriv t) volume a b)
    (hout₁ : IntervalIntegrable
      (fun s ↦ ψ s * singleLayerPotentialParam γ γDeriv a b φ₁ (γ s) * curveSpeed γDeriv s)
      volume a b)
    (hout₂ : IntervalIntegrable
      (fun s ↦ ψ s * singleLayerPotentialParam γ γDeriv a b φ₂ (γ s) * curveSpeed γDeriv s)
      volume a b) :
    singleLayerFormParam γ γDeriv a b (fun t ↦ φ₁ t + φ₂ t) ψ =
      singleLayerFormParam γ γDeriv a b φ₁ ψ + singleLayerFormParam γ γDeriv a b φ₂ ψ := by
  simp only [singleLayerFormParam_def, ← intervalIntegral.integral_add hout₁ hout₂]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [singleLayerPotentialParam_add γ γDeriv a b φ₁ φ₂ (γ s) (hin₁ s hs) (hin₂ s hs)]; ring

theorem logKernelEntry_smul_left (c : ℝ) (φ ψ : ℝ → ℝ) :
    logKernelEntry γ γDeriv a b (fun t ↦ c * φ t) ψ = c * logKernelEntry γ γDeriv a b φ ψ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (1 / (2 * Real.pi)) ≠ 0))
  rw [← singleLayerFormParam_eq_neg_logKernelEntry, singleLayerFormParam_smul_left,
    singleLayerFormParam_eq_neg_logKernelEntry]; ring

theorem logKernelEntry_smul_right (c : ℝ) (φ ψ : ℝ → ℝ) :
    logKernelEntry γ γDeriv a b φ (fun s ↦ c * ψ s) = c * logKernelEntry γ γDeriv a b φ ψ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (1 / (2 * Real.pi)) ≠ 0))
  rw [← singleLayerFormParam_eq_neg_logKernelEntry, singleLayerFormParam_smul_right,
    singleLayerFormParam_eq_neg_logKernelEntry]; ring

end FormLinearity

private noncomputable def singleLayerFormIntegrand
    (γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (φ ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ψ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 * curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2

section FormPositivity

variable {γ γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}

/-- Symmetry of `singleLayerFormParam` on $a \le b$ under product integrability on
$(a, b] \times (a, b]$, proved by Fubini's theorem. -/
theorem singleLayerFormParam_comm {φ ψ : ℝ → ℝ} (hab : a ≤ b)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 *
        curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    singleLayerFormParam γ γDeriv a b φ ψ = singleLayerFormParam γ γDeriv a b ψ φ := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    ψ s * singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv s * curveSpeed γDeriv t
  have hF : IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc a b) := by
    simpa only [Set.uIoc_of_le hab, Function.uncurry_def, Measure.volume_eq_prod] using hint
  have h1 : singleLayerFormParam γ γDeriv a b φ ψ = ∫ s in a..b, ∫ t in a..b, F s t := by
    rw [singleLayerFormParam_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [singleLayerPotentialParam_def,
      show ψ s * (∫ t in a..b, singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv t) *
          curveSpeed γDeriv s = (ψ s * curveSpeed γDeriv s) *
          (∫ t in a..b, singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv t) by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; ring
  have h2 : singleLayerFormParam γ γDeriv a b ψ φ = ∫ t in a..b, ∫ s in a..b, F s t := by
    rw [singleLayerFormParam_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [singleLayerPotentialParam_def,
      show φ t * (∫ s in a..b, singleLayerKernel (γ t) (γ s) * ψ s * curveSpeed γDeriv s) *
          curveSpeed γDeriv t = (φ t * curveSpeed γDeriv t) *
          (∫ s in a..b, singleLayerKernel (γ t) (γ s) * ψ s * curveSpeed γDeriv s) by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [F]; rw [singleLayerKernel_comm (γ t) (γ s)]; ring
  rw [h1, MeasureTheory.intervalIntegral_intervalIntegral_swap hF, ← h2]

/-- Symmetry of `logKernelEntry` under product integrability on $(a, b] \times (a, b]$. -/
theorem logKernelEntry_comm {φ ψ : ℝ → ℝ} (hab : a ≤ b)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 *
        curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    logKernelEntry γ γDeriv a b φ ψ = logKernelEntry γ γDeriv a b ψ φ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (1 / (2 * Real.pi)) ≠ 0))
  rw [← singleLayerFormParam_eq_neg_logKernelEntry, singleLayerFormParam_comm hab hint,
    singleLayerFormParam_eq_neg_logKernelEntry]

private theorem singleLayerKernel_nonneg_of_norm_sub_le_one
    {x y : EuclideanSpace ℝ (Fin 2)} (hle : ‖x - y‖ ≤ 1) : 0 ≤ singleLayerKernel x y := by
  by_cases hxy : x = y
  · rw [hxy, singleLayerKernel_self]
  · rw [singleLayerKernel_def]
    have hlog : Real.log ‖x - y‖ ≤ 0 := Real.log_nonpos (norm_sub_pos_iff.mpr hxy).le hle
    have hc : 0 ≤ 1 / (2 * Real.pi) := by positivity
    nlinarith

/-- Nonnegativity of `singleLayerFormParam` for nonnegative densities on a curve of diameter
$\le 1$. -/
theorem singleLayerFormParam_nonneg_of_diam_le_one {φ ψ : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hψ : ∀ s ∈ Set.Icc a b, 0 ≤ ψ s)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ ≤ 1) :
    0 ≤ singleLayerFormParam γ γDeriv a b φ ψ := by
  rw [singleLayerFormParam_def]
  refine intervalIntegral.integral_nonneg hab fun s hs ↦ mul_nonneg (mul_nonneg (hψ s hs) ?_)
    (curveSpeed_nonneg γDeriv s)
  rw [singleLayerPotentialParam_def]
  exact intervalIntegral.integral_nonneg hab fun t ht ↦ mul_nonneg
    (mul_nonneg (singleLayerKernel_nonneg_of_norm_sub_le_one (hdiam s hs t ht)) (hφ t ht))
    (curveSpeed_nonneg γDeriv t)

/-- Nonpositivity of `logKernelEntry` for nonnegative densities on a curve of diameter $\le 1$.
-/
theorem logKernelEntry_nonpos_of_diam_le_one {φ ψ : ℝ → ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hψ : ∀ s ∈ Set.Icc a b, 0 ≤ ψ s)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ ≤ 1) :
    logKernelEntry γ γDeriv a b φ ψ ≤ 0 := by
  have hnonneg := singleLayerFormParam_nonneg_of_diam_le_one (γDeriv := γDeriv) hab hφ hψ hdiam
  rw [singleLayerFormParam_eq_neg_logKernelEntry] at hnonneg
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  nlinarith

private lemma exists_subinterval_pos_of_continuousOn
    {g : ℝ → ℝ} {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hg : ContinuousOn g (Set.Icc a b)) (hpos : 0 < g t₀) :
    ∃ c d : ℝ, c < d ∧ Set.Ioo c d ⊆ Set.Ioo a b ∧ ∀ t ∈ Set.Ioo c d, 0 < g t := by
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Icc a b → 0 < g t :=
    eventually_nhdsWithin_iff.mp ((hg t₀ ht₀).eventually (Ioi_mem_nhds hpos))
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨max a (t₀ - δ), min b (t₀ + δ), ?_, ?_, fun t ht ↦ ?_⟩
  · simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  · exact fun t ht ↦ ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  · refine hδ (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact
      ⟨by linarith [le_max_right a (t₀ - δ), ht.1], by linarith [min_le_right b (t₀ + δ), ht.2]⟩))
      (Set.Ioo_subset_Icc_self ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
        lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)

private lemma exists_disjoint_subintervals {c₁ d₁ c₂ d₂ : ℝ} (h₁ : c₁ < d₁) (h₂ : c₂ < d₂) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
      Set.Ioo a₁ b₁ ⊆ Set.Ioo c₁ d₁ ∧ Set.Ioo a₂ b₂ ⊆ Set.Ioo c₂ d₂ ∧
      Disjoint (Set.Ioo a₁ b₁) (Set.Ioo a₂ b₂) := by
  let s : ℝ := (c₁ + d₁) / 2
  have hs : s ∈ Set.Ioo c₁ d₁ := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  let t : ℝ := if s = (c₂ + d₂) / 2 then (c₂ + 3 * d₂) / 4 else (c₂ + d₂) / 2
  have ht : t ∈ Set.Ioo c₂ d₂ := by dsimp [t]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hst : s ≠ t := by
    dsimp [t]; split_ifs with h
    · rw [h]; linarith
    · exact h
  let r : ℝ := |s - t| / 2
  have hr : 0 < r := by dsimp [r]; have := abs_pos.mpr (sub_ne_zero.mpr hst); positivity
  refine ⟨max c₁ (s - r), min d₁ (s + r), max c₂ (t - r), min d₂ (t + r), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨h₁, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
  · simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨h₂, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  · exact fun x hx ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
  · exact fun x hx ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
  · rw [Set.disjoint_left]; intro x hx₁ hx₂
    have hxs : |x - s| < r := abs_lt.mpr
      ⟨by linarith [le_max_right c₁ (s - r), hx₁.1], by linarith [min_le_right d₁ (s + r), hx₁.2]⟩
    have hxt : |x - t| < r := abs_lt.mpr
      ⟨by linarith [le_max_right c₂ (t - r), hx₂.1], by linarith [min_le_right d₂ (t + r), hx₂.2]⟩
    have h2r : 2 * r = |s - t| := by dsimp [r]; ring
    have htri : |s - t| ≤ |x - s| + |x - t| :=
      (abs_sub_le s x t).trans_eq (by rw [abs_sub_comm s x])
    linarith

/-- Strict positivity of `singleLayerFormParam` for nonnegative continuous nontrivial densities
along a curve of diameter strictly less than `1`. -/
theorem singleLayerFormParam_pos_of_diam_lt_one {φ ψ : ℝ → ℝ}
    (hab : a < b) (hγ_inj : Set.InjOn γ (Set.Ioo a b))
    (hγD_cont : ContinuousOn γDeriv (Set.Icc a b))
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hψ_cont : ContinuousOn ψ (Set.Icc a b))
    (hφ_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hψ_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ ψ s)
    (hφ_pos : ∃ t₀ ∈ Set.Icc a b, 0 < φ t₀ * curveSpeed γDeriv t₀)
    (hψ_pos : ∃ s₀ ∈ Set.Icc a b, 0 < ψ s₀ * curveSpeed γDeriv s₀)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ < 1)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 *
        curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    0 < singleLayerFormParam γ γDeriv a b φ ψ := by
  have hspeed_cont : ContinuousOn (fun t ↦ curveSpeed γDeriv t) (Set.Icc a b) := by
    simpa only [curveSpeed_def] using hγD_cont.norm
  obtain ⟨s₀, hs₀_mem, hs₀_pos⟩ := hψ_pos
  obtain ⟨t₀, ht₀_mem, ht₀_pos⟩ := hφ_pos
  obtain ⟨c₁, d₁, hc₁d₁, hsub₁, hg₁⟩ :=
    exists_subinterval_pos_of_continuousOn hab hs₀_mem (hψ_cont.mul hspeed_cont) hs₀_pos
  obtain ⟨c₂, d₂, hc₂d₂, hsub₂, hg₂⟩ :=
    exists_subinterval_pos_of_continuousOn hab ht₀_mem (hφ_cont.mul hspeed_cont) ht₀_pos
  obtain ⟨a₁, b₁, a₂, b₂, ha₁b₁, ha₂b₂, hU₁, hU₂, hdisj⟩ :=
    exists_disjoint_subintervals hc₁d₁ hc₂d₂
  let F := singleLayerFormIntegrand γ γDeriv φ ψ
  have hF_nonneg : ∀ p ∈ Set.Ioc a b ×ˢ Set.Ioc a b, 0 ≤ F p := fun p hp ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hψ_nonneg p.1 (Set.Ioc_subset_Icc_self hp.1))
      (singleLayerKernel_nonneg_of_norm_sub_le_one
        (hdiam p.1 (Set.Ioc_subset_Icc_self hp.1) p.2 (Set.Ioc_subset_Icc_self hp.2)).le))
      (hφ_nonneg p.2 (Set.Ioc_subset_Icc_self hp.2)))
      (curveSpeed_nonneg γDeriv p.1)) (curveSpeed_nonneg γDeriv p.2)
  have hU_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ Set.Ioc a b ×ˢ Set.Ioc a b :=
    Set.prod_mono (fun _ hx ↦ Set.Ioo_subset_Ioc_self (hsub₁ (hU₁ hx)))
      (fun _ hx ↦ Set.Ioo_subset_Ioc_self (hsub₂ (hU₂ hx)))
  have hF_pos_U : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, 0 < F p := fun p hp ↦ by
    have hne_pt : p.1 ≠ p.2 := fun h ↦ Set.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)
    have hγ_ne : γ p.1 ≠ γ p.2 := fun h ↦ hne_pt (hγ_inj (hsub₁ (hU₁ hp.1)) (hsub₂ (hU₂ hp.2)) h)
    have hker_pos := singleLayerKernel_pos_of_norm_sub_lt_one hγ_ne
      (hdiam p.1 (Set.Ioo_subset_Icc_self (hsub₁ (hU₁ hp.1)))
        p.2 (Set.Ioo_subset_Icc_self (hsub₂ (hU₂ hp.2))))
    have hmul := mul_pos (mul_pos hker_pos (hg₁ p.1 (hU₁ hp.1))) (hg₂ p.2 (hU₂ hp.2))
    have heq : F p = singleLayerKernel (γ p.1) (γ p.2) *
        (ψ p.1 * curveSpeed γDeriv p.1) * (φ p.2 * curveSpeed γDeriv p.2) := by
      dsimp only [F, singleLayerFormIntegrand]; ring
    exact heq ▸ hmul
  have hvol_U : 0 < (volume.prod volume) (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.measure_Ioo_pos _).mpr ha₁b₁).ne'
      ((Measure.measure_Ioo_pos _).mpr ha₂b₂).ne'
  have hform_eq : singleLayerFormParam γ γDeriv a b φ ψ =
      ∫ p in Set.Ioc a b ×ˢ Set.Ioc a b, F p ∂(volume.prod volume) := by
    rw [setIntegral_prod F hint, singleLayerFormParam_def, intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [singleLayerPotentialParam_def, intervalIntegral.integral_of_le hab.le,
      show ψ s * (∫ t in Set.Ioc a b, singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv t) *
          curveSpeed γDeriv s = (ψ s * curveSpeed γDeriv s) *
          (∫ t in Set.Ioc a b, singleLayerKernel (γ s) (γ t) * φ t * curveSpeed γDeriv t) by ring,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only [F, singleLayerFormIntegrand]; ring)
  rw [hform_eq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr
    (lt_of_lt_of_le hvol_U (measure_mono fun p hp ↦
      ⟨Function.mem_support.mpr (hF_pos_U p hp).ne', hU_sub hp⟩))
  rw [EventuallyLE, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
  exact ae_of_all _ hF_nonneg

/-- Regular-curve diagonal specialization of `singleLayerFormParam_pos_of_diam_lt_one`. -/
theorem singleLayerFormParam_pos_of_diam_lt_one_self {φ : ℝ → ℝ}
    (hab : a < b) (hγ_inj : Set.InjOn γ (Set.Ioo a b))
    (hγD_cont : ContinuousOn γDeriv (Set.Icc a b))
    (hγD_ne : ∀ t ∈ Set.Icc a b, γDeriv t ≠ 0)
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hφ_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t)
    (hφ_nontriv : ∃ t₀ ∈ Set.Icc a b, φ t₀ ≠ 0)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ < 1)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ φ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 *
        curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    0 < singleLayerFormParam γ γDeriv a b φ φ := by
  obtain ⟨t₀, ht₀, hφt₀⟩ := hφ_nontriv
  have hpos : ∃ t ∈ Set.Icc a b, 0 < φ t * curveSpeed γDeriv t :=
    ⟨t₀, ht₀, mul_pos (lt_of_le_of_ne (hφ_nonneg t₀ ht₀) hφt₀.symm)
      ((curveSpeed_pos_iff γDeriv t₀).mpr (hγD_ne t₀ ht₀))⟩
  exact singleLayerFormParam_pos_of_diam_lt_one hab hγ_inj hγD_cont hφ_cont hφ_cont
    hφ_nonneg hφ_nonneg hpos hpos hdiam hint

/-- Opposite-sign companion to `singleLayerFormParam_pos_of_diam_lt_one`: under the same hypotheses,
`logKernelEntry γ γDeriv a b φ ψ < 0`. -/
theorem logKernelEntry_neg_of_diam_lt_one {φ ψ : ℝ → ℝ}
    (hab : a < b) (hγ_inj : Set.InjOn γ (Set.Ioo a b))
    (hγD_cont : ContinuousOn γDeriv (Set.Icc a b))
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hψ_cont : ContinuousOn ψ (Set.Icc a b))
    (hφ_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hψ_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ ψ s)
    (hφ_pos : ∃ t₀ ∈ Set.Icc a b, 0 < φ t₀ * curveSpeed γDeriv t₀)
    (hψ_pos : ∃ s₀ ∈ Set.Icc a b, 0 < ψ s₀ * curveSpeed γDeriv s₀)
    (hdiam : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖γ s - γ t‖ < 1)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p.1 * singleLayerKernel (γ p.1) (γ p.2) * φ p.2 *
        curveSpeed γDeriv p.1 * curveSpeed γDeriv p.2)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    logKernelEntry γ γDeriv a b φ ψ < 0 := by
  have hpos := singleLayerFormParam_pos_of_diam_lt_one hab hγ_inj hγD_cont hφ_cont hψ_cont
    hφ_nonneg hψ_nonneg hφ_pos hψ_pos hdiam hint
  rw [singleLayerFormParam_eq_neg_logKernelEntry] at hpos
  have hc : 0 < 1 / (2 * Real.pi) := by positivity
  nlinarith

end FormPositivity

end ParametrizedSingleLayer

/-! ### Section 2: Exact Single-Layer Potential on Circles and Capacity Witnesses -/

section CirclePotential

/-- Counterclockwise circle parametrization $\theta \mapsto c + (R\cos\theta, R\sin\theta)$
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c + !₂[R * Real.cos θ, R * Real.sin θ]

theorem circleCurve_def (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    circleCurve c R θ = c + !₂[R * Real.cos θ, R * Real.sin θ] := rfl

@[simp, grind =] theorem circleCurve_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    circleCurve c R θ 0 = c 0 + R * Real.cos θ := rfl

@[simp, grind =] theorem circleCurve_apply_one (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    circleCurve c R θ 1 = c 1 + R * Real.sin θ := rfl

/-- Velocity vector $\theta \mapsto (-R\sin\theta, R\cos\theta)$ of `circleCurve c R`. -/
noncomputable def circleCurveDeriv (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-R * Real.sin θ, R * Real.cos θ]

theorem circleCurveDeriv_def (R θ : ℝ) :
    circleCurveDeriv R θ = !₂[-R * Real.sin θ, R * Real.cos θ] := rfl

@[simp, grind =] theorem circleCurveDeriv_apply_zero (R θ : ℝ) :
    circleCurveDeriv R θ 0 = -R * Real.sin θ := rfl

@[simp, grind =] theorem circleCurveDeriv_apply_one (R θ : ℝ) :
    circleCurveDeriv R θ 1 = R * Real.cos θ := rfl

/-- Derivative of `circleCurve c R` at `θ` equals `circleCurveDeriv R θ`. -/
theorem hasDerivAt_circleCurve (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    HasDerivAt (circleCurve c R) (circleCurveDeriv R θ) θ := by
  have hfun : circleCurve c R =
      fun t ↦ c + (R * Real.cos t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (R * Real.sin t) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext t; ext i; fin_cases i <;> simp [circleCurve_def]
  have hderiv : circleCurveDeriv R θ =
      (R * (-Real.sin θ)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (R * Real.cos θ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [circleCurveDeriv_def]
  rw [hfun, hderiv]
  have h1 : HasDerivAt (fun t ↦ c + (R * Real.cos t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
      ((R * (-Real.sin θ)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) θ := by
    simpa using (((Real.hasDerivAt_cos θ).const_mul R).smul_const
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).const_add c
  have h2 : HasDerivAt (fun t ↦ (R * Real.sin t) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
      ((R * Real.cos θ) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) θ :=
    ((Real.hasDerivAt_sin θ).const_mul R).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
  exact h1.add h2

/-- Constant speed `curveSpeed (circleCurveDeriv R) θ = R` for `0 ≤ R`. -/
theorem curveSpeed_circleCurveDeriv_eq {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    curveSpeed (circleCurveDeriv R) θ = R := by
  have hsq : curveSpeed (circleCurveDeriv R) θ ^ 2 = R ^ 2 := by
    rw [curveSpeed_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      circleCurveDeriv_apply_zero, circleCurveDeriv_apply_one]
    calc (-R * Real.sin θ) ^ 2 + (R * Real.cos θ) ^ 2
        = R ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [curveSpeed_nonneg (circleCurveDeriv R) θ]

/-- Isometric complex identification `toComplex (circleCurve c R θ) = circleMap (toComplex c) R θ`.
-/
theorem toComplex_circleCurve_eq_circleMap (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    toComplex (circleCurve c R θ) = circleMap (toComplex c) R θ := by
  apply Complex.ext <;> simp [circleCurve_def, circleMap]

/-- `circleCurve c R` on $[0, 2\pi]$ is a closed curve whenever $R > 0$. -/
theorem isClosedCurve_circleCurve (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    IsClosedCurve (circleCurve c R) 0 (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, (continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_circleCurve c R θ).continuousAt).continuousOn,
    by ext i; fin_cases i <;> simp [circleCurve_def], fun θ₁ h₁ θ₂ h₂ hθ ↦ ?_⟩
  exact injOn_circleMap_of_abs_sub_le' (a := 0) (b := 2 * Real.pi) (c := toComplex c)
    hR.ne' (by linarith) h₁ h₂
    (by simpa only [← toComplex_circleCurve_eq_circleMap] using congrArg toComplex hθ)

/-- Exact single-layer potential of the constant density `1` on a circle of center `c` and
radius `R > 0`:
$V 1(x) = -R \bigl(\log R + \log^+(R^{-1}\|c - x\|)\bigr)$. -/
theorem singleLayerPotentialParam_circleCurve_const_one
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    singleLayerPotentialParam (circleCurve c R) (circleCurveDeriv R) 0 (2 * Real.pi)
        (fun _ ↦ 1) x =
      -R * (Real.log R + log⁺ (R⁻¹ * ‖c - x‖)) := by
  rw [singleLayerPotentialParam_def]
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        singleLayerKernel x (circleCurve c R θ) * 1 * curveSpeed (circleCurveDeriv R) θ =
      -(R / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖circleMap (toComplex c) R θ - toComplex x‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [singleLayerKernel_def, curveSpeed_circleCurveDeriv_eq hR.le,
        ← toComplex_circleCurve_eq_circleMap, ← norm_toComplex_sub, norm_sub_rev]; ring
  have hposLog := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := toComplex x)
    (c := toComplex c) hR.ne'
  simp only [Real.circleAverage_def, smul_eq_mul, norm_toComplex_sub] at hposLog
  rw [hcongr, show -(R / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖circleMap (toComplex c) R θ - toComplex x‖ = -R * ((2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap (toComplex c) R θ - toComplex x‖) by ring,
    hposLog]

/-- On `‖x - c‖ ≤ R` ($R > 0$), the circle single-layer potential of `1` equals `-R * Real.log R`.
-/
theorem singleLayerPotentialParam_circleCurve_const_one_of_norm_sub_le
    {c x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ ≤ R) :
    singleLayerPotentialParam (circleCurve c R) (circleCurveDeriv R) 0 (2 * Real.pi)
        (fun _ ↦ 1) x =
      -R * Real.log R := by
  rw [singleLayerPotentialParam_circleCurve_const_one c hR x]
  have hle : R⁻¹ * ‖c - x‖ ≤ 1 := by rw [norm_sub_rev, inv_mul_le_iff₀ hR, mul_one]; exact hx
  rw [(Real.posLog_eq_zero_iff (R⁻¹ * ‖c - x‖)).mpr
    (by rw [abs_of_nonneg (by positivity)]; exact hle), add_zero]

/-- Unit-circle capacity degeneracy (potential): for `R = 1` centered at `0`, the single-layer
potential of constant density `1` vanishes on `Metric.closedBall 0 1`. -/
theorem singleLayerPotentialParam_unitCircle_const_one
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    singleLayerPotentialParam (circleCurve 0 1) (circleCurveDeriv 1) 0 (2 * Real.pi)
        (fun _ ↦ 1) x = 0 := by
  rw [singleLayerPotentialParam_circleCurve_const_one_of_norm_sub_le one_pos
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx), Real.log_one, mul_zero]

/-- Boundary $L^2$ norm squared of `1` on `circleCurve c R` equals $2\pi R$ for $0 \le R$. -/
theorem boundaryL2Inner_circleCurve_const_one {R : ℝ} (hR : 0 ≤ R) :
    boundaryL2Inner (circleCurveDeriv R) 0 (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) =
      2 * Real.pi * R := by
  rw [boundaryL2Inner_def, intervalIntegral.integral_congr fun θ _ ↦ by
      rw [one_mul, one_mul, ← curveSpeed_def, curveSpeed_circleCurveDeriv_eq hR θ],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Exact single-layer energy of `1` on a circle of radius $R > 0$:
$\langle V 1, 1 \rangle_{S_R} = -2\pi R^2 \log R$. -/
theorem singleLayerFormParam_circleCurve_const_one (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) :
    singleLayerFormParam (circleCurve c R) (circleCurveDeriv R) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) =
      -2 * Real.pi * R ^ 2 * Real.log R := by
  rw [singleLayerFormParam_def, intervalIntegral.integral_congr (fun s _ ↦ by
      have hs : ‖circleCurve c R s - c‖ ≤ R := by
        rw [← norm_toComplex_sub, toComplex_circleCurve_eq_circleMap, circleMap_sub_center,
          norm_circleMap_zero, abs_of_pos hR]
      rw [one_mul, singleLayerPotentialParam_circleCurve_const_one_of_norm_sub_le hR hs,
        curveSpeed_circleCurveDeriv_eq hR.le s] :
      ∀ s ∈ [[(0 : ℝ), 2 * Real.pi]], 1 * singleLayerPotentialParam (circleCurve c R)
        (circleCurveDeriv R) 0 (2 * Real.pi) (fun _ ↦ 1) (circleCurve c R s) *
        curveSpeed (circleCurveDeriv R) s = (-R * Real.log R) * R),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Unit-circle capacity degeneracy (energy): constant density `1` has zero single-layer energy on
the unit circle `R = 1` despite having strictly positive $L^2$ squared norm $2\pi$. -/
theorem singleLayerFormParam_unitCircle_const_one :
    singleLayerFormParam (circleCurve 0 1) (circleCurveDeriv 1) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) = 0 ∧
      boundaryL2Inner (circleCurveDeriv 1) 0 (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) =
        2 * Real.pi ∧
      0 < boundaryL2Inner (circleCurveDeriv 1) 0 (2 * Real.pi) (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨by rw [singleLayerFormParam_circleCurve_const_one 0 one_pos, Real.log_one, mul_zero],
   by rw [boundaryL2Inner_circleCurve_const_one zero_le_one, mul_one],
   by rw [boundaryL2Inner_circleCurve_const_one zero_le_one, mul_one]; positivity⟩

/-- Large-circle negativity witness: for $R > 1$, $\langle V 1, 1 \rangle_{S_R} < 0$. -/
theorem singleLayerFormParam_circleCurve_const_one_neg
    (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 1 < R) :
    singleLayerFormParam (circleCurve c R) (circleCurveDeriv R) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) < 0 := by
  rw [singleLayerFormParam_circleCurve_const_one c (zero_lt_one.trans hR)]
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hlog : 0 < Real.log R := Real.log_pos hR
  have hpos : 0 < 2 * Real.pi * R ^ 2 * Real.log R := by positivity
  linarith

/-- Explicit $R = 2$ circle negativity witness:
$\langle V 1, 1 \rangle_{S_2} = -8\pi \log 2 < 0$. -/
theorem singleLayerFormParam_circleCurve_two_const_one :
    singleLayerFormParam (circleCurve 0 2) (circleCurveDeriv 2) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) = -8 * Real.pi * Real.log 2 ∧
      singleLayerFormParam (circleCurve 0 2) (circleCurveDeriv 2) 0 (2 * Real.pi)
        (fun _ ↦ 1) (fun _ ↦ 1) < 0 :=
  ⟨by rw [singleLayerFormParam_circleCurve_const_one 0 (by norm_num)]; ring,
   singleLayerFormParam_circleCurve_const_one_neg 0 (by norm_num)⟩

end CirclePotential

/-! ### Section 3: Exact Slit Crack Chebyshev Density and Energy Identity -/

section SlitCrack

/-- Parametrization $t \mapsto (t, 0)$ of the horizontal slit crack $[-1, 1] \times \{0\}$. -/
def slitSegmentCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]

theorem slitSegmentCurve_def (t : ℝ) : slitSegmentCurve t = !₂[t, 0] := rfl

@[simp, grind =] theorem slitSegmentCurve_apply_zero (t : ℝ) : slitSegmentCurve t 0 = t := rfl

@[simp, grind =] theorem slitSegmentCurve_apply_one (t : ℝ) : slitSegmentCurve t 1 = 0 := rfl

theorem curveSpeed_const_one_zero (t : ℝ) :
    curveSpeed (fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) t = 1 := by
  rw [curveSpeed_def]
  have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

theorem norm_slitSegmentCurve_sub (x t : ℝ) :
    ‖slitSegmentCurve x - slitSegmentCurve t‖ = |x - t| := by
  have hsq : ‖slitSegmentCurve x - slitSegmentCurve t‖ ^ 2 = |x - t| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, slitSegmentCurve_def]; simp [sq_abs]
  nlinarith [norm_nonneg (slitSegmentCurve x - slitSegmentCurve t), abs_nonneg (x - t)]

/-- Equilibrium Chebyshev slit-crack density $\varphi(t) = -t / \sqrt{1 - t^2}$ on $[-1, 1]$. -/
noncomputable def slitCrackDensity (t : ℝ) : ℝ := -t / Real.sqrt (1 - t ^ 2)

theorem slitCrackDensity_def (t : ℝ) : slitCrackDensity t = -t / Real.sqrt (1 - t ^ 2) := rfl

@[simp, grind =]
theorem slitCrackDensity_apply (t : ℝ) : slitCrackDensity t = -t / Real.sqrt (1 - t ^ 2) := rfl

private lemma one_sub_mul_mem_slitPlane {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - a * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hnorm : ‖a * z‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hz) ha
  linarith [Complex.re_le_norm (a * z), show (1 - a * z).re = 1 - (a * z).re by simp]

private lemma differentiableAt_log_one_sub_mul {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (fun w ↦ Complex.log (1 - a * w)) z :=
  ((differentiableAt_id.const_mul a).const_sub 1).clog (one_sub_mul_mem_slitPlane ha hz)

private lemma integral_log_one_sub_mul_exp_pos {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.log (1 - a * circleMap 0 1 θ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
  let g : ℂ → ℂ := fun w ↦ Complex.log (1 - a * w)
  have hcont : ContinuousOn g (Metric.closedBall 0 1) := fun z hz ↦
    (differentiableAt_log_one_sub_mul ha
      (by simpa [Metric.mem_closedBall] using hz)).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ (∅ : Set ℂ), DifferentiableAt ℂ g z := fun z hz ↦
    differentiableAt_log_one_sub_mul ha
      (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz.1).le)
  have hcauchy := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (R := 1) zero_le_one Set.countable_empty hcont hdiff
  have hcircle : ∮ z in C(0, 1), g z = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g (circleMap 0 1 θ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [circleMap_zero]; simp only [Complex.ofReal_one, one_mul]; ring
  rw [hcircle] at hcauchy
  exact (mul_eq_zero.mp hcauchy).resolve_left Complex.I_ne_zero

private lemma integral_log_one_sub_mul_exp_neg {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.log (1 - a * circleMap 0 1 θ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      -(2 * Real.pi : ℂ) * a := by
  let g : ℂ → ℂ := fun w ↦ Complex.log (1 - a * w)
  have hg0 : g 0 = 0 := by simp [g]
  have hcont_g : ContinuousOn g (Metric.closedBall 0 1) := fun z hz ↦
    (differentiableAt_log_one_sub_mul ha
      (by simpa [Metric.mem_closedBall] using hz)).continuousAt.continuousWithinAt
  have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (R := 1)
    (c := 0) (w := 0) (s := {0}) (Set.countable_singleton 0) (Metric.mem_ball_self one_pos)
    ((continuousOn_dslope (Metric.closedBall_mem_nhds 0 one_pos)).mpr
      ⟨hcont_g, differentiableAt_log_one_sub_mul ha (by simp)⟩)
    fun z hz ↦ (differentiableAt_dslope_of_ne (by simpa using hz.2)).mpr
      (differentiableAt_log_one_sub_mul ha
        (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hz.1).le))
  have hlin0 : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).const_sub 1
  have hd0 : HasDerivAt g (-a) 0 := by
    simpa using hlin0.clog (by rw [mul_zero, sub_zero]; exact Complex.one_mem_slitPlane)
  rw [show dslope g 0 0 = -a by rw [dslope_same]; exact hd0.deriv] at hcauchy
  have hcircle : ∮ z in C(0, 1), (z - 0)⁻¹ • dslope g 0 z =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (circleMap 0 1 θ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, sub_zero,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [dslope_of_ne _ (circleMap_ne_center one_ne_zero), slope_def_field, sub_zero, hg0,
      sub_zero, div_eq_inv_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero _]
  rw [hcircle, smul_eq_mul] at hcauchy
  exact mul_left_cancel₀ Complex.I_ne_zero (by rw [hcauchy]; ring)

private lemma ofReal_cos_eq_exp_add (θ : ℝ) :
    (Real.cos θ : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by
  rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma intervalIntegrable_log_one_sub_mul_circleMap {a : ℂ} (ha : ‖a‖ < 1)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    IntervalIntegrable (fun θ ↦ Complex.log (1 - a * circleMap 0 1 θ) * φ θ) volume 0
      (2 * Real.pi) :=
  ContinuousOn.intervalIntegrable fun θ _ ↦
    (((DifferentiableAt.continuousAt (differentiableAt_log_one_sub_mul ha (by simp))).comp
      (continuous_circleMap 0 1).continuousAt).mul hφ.continuousAt).continuousWithinAt

private lemma integral_log_norm_one_sub_mul_circleMap_mul_cos {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖1 - a * circleMap 0 1 θ‖ * Real.cos θ = -Real.pi * a.re := by
  have hint_pos := intervalIntegrable_log_one_sub_mul_circleMap ha
    (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
  have hint_neg := intervalIntegrable_log_one_sub_mul_circleMap ha
    (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-(θ : ℂ) * Complex.I))
  have hint_cos := intervalIntegrable_log_one_sub_mul_circleMap ha
    (by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ))
  have hsum : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.log (1 - a * circleMap 0 1 θ) * (Real.cos θ : ℂ) = -(Real.pi : ℂ) * a := by
    rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.log (1 - a * circleMap 0 1 θ) *
          (Real.cos θ : ℂ) = (1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.log (1 - a * circleMap 0 1 θ) * Complex.exp ((θ : ℂ) * Complex.I) +
            Complex.log (1 - a * circleMap 0 1 θ) * Complex.exp (-(θ : ℂ) * Complex.I)) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by rw [ofReal_cos_eq_exp_add]; ring,
      intervalIntegral.integral_add hint_pos hint_neg,
      integral_log_one_sub_mul_exp_pos ha, integral_log_one_sub_mul_exp_neg ha, zero_add]; ring
  have hre := congrArg Complex.re hsum
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        RCLike.re (Complex.log (1 - a * circleMap 0 1 θ) * (Real.cos θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖1 - a * circleMap 0 1 θ‖ * Real.cos θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.log_re]
  rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hint_cos, hcongr] at hre
  simpa using hre

private lemma norm_circleMap_sub_eq_norm_one_sub_conj (ζ : ℂ) (θ : ℝ) :
    ‖circleMap 0 1 θ - ζ‖ = ‖1 - star ζ * circleMap 0 1 θ‖ := by
  have hcm : star (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ := by
    rw [RCLike.star_def, conj_circleMap_zero, circleMap_zero_inv, inv_one]
  calc ‖circleMap 0 1 θ - ζ‖ = ‖star (circleMap 0 1 θ - ζ)‖ := (norm_star _).symm
    _ = ‖star (circleMap 0 1 θ) * (1 - star ζ * circleMap 0 1 θ)‖ := by
        congr 1; rw [star_sub, mul_sub, mul_one, hcm]; field_simp [circleMap_ne_center one_ne_zero]
    _ = ‖1 - star ζ * circleMap 0 1 θ‖ := by
        rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, one_mul]

private lemma norm_sub_smul_sq_eq {z ζ : ℂ} (hz : ‖z‖ = 1) (hζ : ‖ζ‖ = 1) (r : ℝ) :
    ‖z - (r : ℂ) * ζ‖ ^ 2 = (1 - r) ^ 2 + r * ‖z - ζ‖ ^ 2 := by
  have hz_sq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hζ_sq : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, hz_sq, hζ_sq]
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private lemma ae_circleMap_ne_of_sphere (ζ : ℂ) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))), circleMap 0 1 θ ≠ ζ := by
  have hsub : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 1 θ = ζ}.Subsingleton := by
    intro θ₁ h₁ θ₂ h₂
    have hinj := injOn_circleMap_of_abs_sub_le (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 0)
      one_ne_zero (by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring_nf; linarith)
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hinj
    exact hinj h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  have hnull : volume {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 1 θ = ζ} = 0 :=
    hsub.countable.measure_zero _
  rw [ae_restrict_iff' measurableSet_Ioc]
  change {θ | θ ∈ Set.Ioc 0 (2 * Real.pi) → circleMap 0 1 θ ≠ ζ} ∈ ae volume
  rw [mem_ae_iff]
  convert hnull using 2
  ext θ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, exists_prop]

/-- Angular Fourier cosine moment of $\log\|e^{i\theta} - \zeta\|$ on $[0, 2\pi]$ for every
complex point $\zeta$ in the closed unit disk $\|\zeta\| \le 1$:
$\int_0^{2\pi} \log\|e^{i\theta} - \zeta\| \cos\theta\,\mathrm{d}\theta = -\pi\,\mathrm{Re}(\zeta)$.
-/
theorem integral_log_norm_circleMap_sub_mul_cos {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - ζ‖ * Real.cos θ =
      -Real.pi * ζ.re := by
  have hlt : ∀ {w : ℂ}, ‖w‖ < 1 →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - w‖ * Real.cos θ =
        -Real.pi * w.re := fun {w} hw ↦ by
    have hstar : ‖star w‖ < 1 := by simpa only [norm_star] using hw
    simp_rw [norm_circleMap_sub_eq_norm_one_sub_conj]
    simpa using integral_log_norm_one_sub_mul_circleMap_mul_cos hstar
  rcases lt_or_eq_of_le hζ with hlt_ζ | heq
  · exact hlt hlt_ζ
  · let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_half (n : ℕ) : (1 / 2 : ℝ) ≤ r n := by
      dsimp [r]; linarith [one_div_le_one_div_of_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ (n : ℝ) + 2)]
    have hr_lt (n : ℕ) : r n < 1 := by
      dsimp [r]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hr_nonneg (n : ℕ) : 0 ≤ r n := le_trans (by norm_num) (hr_half n)
    have hr_tendsto : Tendsto r atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [r] using tendsto_const_nhds.sub hdiv
    let F : ℕ → ℝ → ℝ := fun n θ ↦ Real.log ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ * Real.cos θ
    let f : ℝ → ℝ := fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ‖ * Real.cos θ
    let bound : ℝ → ℝ := fun θ ↦ Real.log 2 + |Real.log ‖circleMap 0 1 θ - ζ‖|
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
      have hne (θ : ℝ) (h0 : ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ = 0) : False := by
        have hnorm : ‖circleMap 0 1 θ‖ = ‖(r n : ℂ) * ζ‖ := by
          rw [sub_eq_zero.mp (norm_eq_zero.mp h0)]
        rw [norm_circleMap_zero, abs_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_nonneg n), heq, mul_one] at hnorm
        linarith [hr_lt n]
      exact ((Continuous.log (by fun_prop) fun θ h0 ↦ hne θ h0).mul
        Real.continuous_cos).aestronglyMeasurable
    have hbound_int : Integrable bound μ := (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        ((circleIntegrable_def _ _ _).mp
          (by fun_prop : CircleIntegrable (fun x ↦ Real.log ‖x - ζ‖) 0 1)).abs)
    have hae_ne := ae_circleMap_ne_of_sphere ζ
    have h_bound (n : ℕ) : ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ bound θ := by
      filter_upwards [hae_ne] with θ hne
      have hcm_norm : ‖circleMap 0 1 θ‖ = 1 := by simp
      have hdiff_pos : 0 < ‖circleMap 0 1 θ - ζ‖ := norm_sub_pos_iff.mpr hne
      have hrn_norm : ‖(r n : ℂ) * ζ‖ = r n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg n), heq, mul_one]
      have hup : ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [hcm_norm, hrn_norm]; linarith [hr_lt n])
      have hrn_pos : 0 < ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ := norm_sub_pos_iff.mpr fun h0 ↦ by
        have := congrArg norm h0; rw [hcm_norm, hrn_norm] at this; linarith [hr_lt n]
      have hlo_sq : (1 / 2 : ℝ) * ‖circleMap 0 1 θ - ζ‖ ^ 2 ≤
          ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ ^ 2 := by
        rw [norm_sub_smul_sq_eq hcm_norm heq (r n)]
        linarith [mul_le_mul_of_nonneg_right (hr_half n) (sq_nonneg ‖circleMap 0 1 θ - ζ‖),
          sq_nonneg (1 - r n)]
      have hlog_up := le_add_of_le_of_nonneg (Real.log_le_log hrn_pos hup)
        (abs_nonneg (Real.log ‖circleMap 0 1 θ - ζ‖))
      have hlog_lo : -bound θ ≤ Real.log ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖ := by
        have h2log := Real.log_le_log (mul_pos (by norm_num) (sq_pos_of_pos hdiff_pos)) hlo_sq
        rw [Real.log_mul (by norm_num) (sq_pos_of_pos hdiff_pos).ne', Real.log_pow,
          Real.log_pow, one_div, Real.log_inv] at h2log
        have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        norm_num at h2log
        linarith [neg_abs_le (Real.log ‖circleMap 0 1 θ - ζ‖),
          abs_nonneg (Real.log ‖circleMap 0 1 θ - ζ‖)]
      calc ‖F n θ‖ = |Real.log ‖circleMap 0 1 θ - (r n : ℂ) * ζ‖| * |Real.cos θ| := by
            simp only [F, Real.norm_eq_abs, abs_mul]
        _ ≤ bound θ * 1 := mul_le_mul (abs_le.mpr ⟨hlog_lo, hlog_up⟩)
            (Real.abs_cos_le_one θ) (abs_nonneg _)
            (by have := (Real.log_pos one_lt_two).le; positivity)
        _ = bound θ := mul_one _
    have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ F n θ) atTop (𝓝 (f θ)) := by
      filter_upwards [hae_ne] with θ hne
      have hdiff_ne : ‖circleMap 0 1 θ - ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      have ht_c : Tendsto (fun n : ℕ ↦ circleMap 0 1 θ - (r n : ℂ) * ζ) atTop
          (𝓝 (circleMap 0 1 θ - (1 : ℂ) * ζ)) := tendsto_const_nhds.sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto).mul tendsto_const_nhds)
      exact ((Real.continuousAt_log hdiff_ne).tendsto.comp (by simpa using ht_c.norm)).mul
        tendsto_const_nhds
    have h_eq (n : ℕ) : ∫ θ, F n θ ∂μ = -Real.pi * (r n * ζ.re) := by
      have hn_norm : ‖(r n : ℂ) * ζ‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg n), heq, mul_one]
        exact hr_lt n
      have hev := hlt hn_norm
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at hev
      simpa [μ, F] using hev
    have ht_int := MeasureTheory.tendsto_integral_of_dominated_convergence bound
      hF_meas hbound_int h_bound h_lim
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact tendsto_nhds_unique (by simpa [h_eq] using ht_int)
      (by simpa using tendsto_const_nhds.mul (hr_tendsto.mul tendsto_const_nhds))

private lemma mul_circleMap_sub_cos_identity (α θ : ℝ) :
    (circleMap 0 1 θ - Complex.exp ((α : ℂ) * Complex.I)) *
        (circleMap 0 1 θ - Complex.exp (-(α : ℂ) * Complex.I)) =
      (2 * (Real.cos θ - Real.cos α) : ℂ) * circleMap 0 1 θ := by
  have h1 : Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I) =
      2 * (Real.cos α : ℂ) := by
    have hneg : -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.exp_mul_I, hneg, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹ = 2 * (Real.cos θ : ℂ) := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_neg, Complex.exp_mul_I,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hprod : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc (circleMap 0 1 θ - Complex.exp ((α : ℂ) * Complex.I)) *
          (circleMap 0 1 θ - Complex.exp (-(α : ℂ) * Complex.I))
      = circleMap 0 1 θ * ((circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) -
          (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I))) := by
        have hcm_ne : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
        calc _ = circleMap 0 1 θ ^ 2 -
                (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) *
                  circleMap 0 1 θ +
                Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) := by ring
          _ = circleMap 0 1 θ ^ 2 -
                (Complex.exp ((α : ℂ) * Complex.I) + Complex.exp (-(α : ℂ) * Complex.I)) *
                  circleMap 0 1 θ + 1 := by rw [hprod]
          _ = _ := by field_simp [hcm_ne]; ring
    _ = (2 * (Real.cos θ - Real.cos α) : ℂ) * circleMap 0 1 θ := by rw [h1, h2]; push_cast; ring

private lemma norm_circleMap_sub_mul_conj_eq (α θ : ℝ) :
    ‖circleMap 0 1 θ - Complex.exp ((α : ℂ) * Complex.I)‖ *
        ‖circleMap 0 1 θ - Complex.exp (-(α : ℂ) * Complex.I)‖ =
      2 * |Real.cos θ - Real.cos α| := by
  rw [← norm_mul, mul_circleMap_sub_cos_identity, norm_mul,
    show ‖circleMap 0 1 θ‖ = 1 by simp, mul_one,
    show (2 * (Real.cos θ - Real.cos α) : ℂ) = ((2 * (Real.cos θ - Real.cos α) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

private lemma cos_sub_mem_codiscrete (x : ℝ) :
    (fun θ ↦ Real.cos θ - x) ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
  have han : AnalyticOnNhd ℝ (fun θ ↦ Real.cos θ - x) Set.univ :=
    Real.analyticOnNhd_cos.sub analyticOnNhd_const
  by_cases h0 : Real.cos 0 - x = 0
  · exact han.preimage_zero_mem_codiscrete (x := Real.pi) (by simp [sub_eq_zero] at h0 ⊢; linarith)
  · exact han.preimage_zero_mem_codiscrete (x := 0) h0

/-- Exact Chebyshev-weighted singular logarithmic integral on $[-1, 1]$: for all
$x \in [-1, 1]$,
$\int_{-1}^1 \log|x - t| \frac{t}{\sqrt{1 - t^2}}\,\mathrm{d}t = -\pi x$. -/
theorem integral_log_abs_sub_mul_div_sqrt_one_sub_sq
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ t in (-1 : ℝ)..1, Real.log |x - t| * (t / Real.sqrt (1 - t ^ 2)) = -Real.pi * x := by
  let α : ℝ := Real.arccos x
  have hcosα : Real.cos α = x := Real.cos_arccos hx.1 hx.2
  let ζ₁ : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let ζ₂ : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
  have hζ₁_norm : ‖ζ₁‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hζ₂_norm : ‖ζ₂‖ = 1 := by
    rw [show ζ₂ = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) by push_cast; rfl]
    exact Complex.norm_exp_ofReal_mul_I (-α)
  have hζ₁_re : ζ₁.re = x := by simp [ζ₁, hcosα]
  have hζ₂_re : ζ₂.re = x := by
    rw [show ζ₂ = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) by push_cast; rfl,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcosα]
  have heq_cod : (fun θ ↦ Real.log |Real.cos θ - x| * Real.cos θ) =ᶠ[codiscreteWithin
      (Ι 0 (2 * Real.pi))] (fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ₁‖ * Real.cos θ +
      Real.log ‖circleMap 0 1 θ - ζ₂‖ * Real.cos θ - Real.log 2 * Real.cos θ) := by
    filter_upwards [Filter.codiscreteWithin_mono (Set.subset_univ _)
      (cos_sub_mem_codiscrete x)] with θ hθ
    have hne : Real.cos θ - x ≠ 0 := by simpa using hθ
    have hprod := norm_circleMap_sub_mul_conj_eq α θ
    rw [hcosα] at hprod
    have hpos_rhs : 0 < 2 * |Real.cos θ - x| := mul_pos two_pos (abs_pos.mpr hne)
    have hn₁ : ‖circleMap 0 1 θ - ζ₁‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; linarith
    have hn₂ : ‖circleMap 0 1 θ - ζ₂‖ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod; linarith
    have hlog := congrArg Real.log hprod
    rw [Real.log_mul hn₁ hn₂, Real.log_mul two_ne_zero (abs_pos.mpr hne).ne'] at hlog
    linarith [congrArg (· * Real.cos θ) hlog]
  have hi₁ : IntervalIntegrable (fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ₁‖ * Real.cos θ)
      volume 0 (2 * Real.pi) := ((circleIntegrable_def _ _ _).mp
    (by fun_prop : CircleIntegrable (fun x ↦ Real.log ‖x - ζ₁‖) 0 1)).mul_continuousOn
      Real.continuous_cos.continuousOn
  have hi₂ : IntervalIntegrable (fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ₂‖ * Real.cos θ)
      volume 0 (2 * Real.pi) := ((circleIntegrable_def _ _ _).mp
    (by fun_prop : CircleIntegrable (fun x ↦ Real.log ‖x - ζ₂‖) 0 1)).mul_continuousOn
      Real.continuous_cos.continuousOn
  have hi₃ : IntervalIntegrable (fun θ ↦ Real.log 2 * Real.cos θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hi_cos := ((hi₁.add hi₂).sub hi₃).congr_codiscreteWithin heq_cod.symm
  have h2pi_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log |Real.cos θ - x| * Real.cos θ = -2 * Real.pi * x := by
    rw [intervalIntegral.integral_congr_codiscreteWithin heq_cod,
      intervalIntegral.integral_sub (hi₁.add hi₂) hi₃, intervalIntegral.integral_add hi₁ hi₂,
      integral_log_norm_circleMap_sub_mul_cos hζ₁_norm.le,
      integral_log_norm_circleMap_sub_mul_cos hζ₂_norm.le,
      intervalIntegral.integral_const_mul, integral_cos,
      Real.sin_two_pi, Real.sin_zero, sub_self, mul_zero, sub_zero, hζ₁_re, hζ₂_re]; ring
  have hpi_mem : Real.pi ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hsym_pi : ∫ θ in Real.pi..(2 * Real.pi), Real.log |Real.cos θ - x| * Real.cos θ =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos θ - x| * Real.cos θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ Real.log |Real.cos θ - x| * Real.cos θ) (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Real.cos_two_pi_sub]
  have hpi_eval : ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos θ - x| * Real.cos θ =
      -Real.pi * x := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi_cos.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hpi_mem))
      (hi_cos.mono_set (Set.uIcc_subset_uIcc hpi_mem Set.right_mem_uIcc))
    rw [h2pi_eval, hsym_pi] at hsplit; linarith
  have hcheb := Polynomial.Chebyshev.integral_measureT_eq_integral_cos
    (f := fun t ↦ Real.log |x - t| * t)
  rw [Polynomial.Chebyshev.integral_measureT] at hcheb
  rw [← intervalIntegral.integral_congr (fun t _ ↦ by
      rw [Real.sqrt_inv (1 - t ^ 2), div_eq_mul_inv, mul_assoc] :
      ∀ t ∈ [[(-1 : ℝ), 1]], (Real.log |x - t| * t) * Real.sqrt (1 - t ^ 2)⁻¹ =
        Real.log |x - t| * (t / Real.sqrt (1 - t ^ 2))),
    hcheb, intervalIntegral.integral_congr (fun θ _ ↦ by rw [abs_sub_comm] :
      ∀ θ ∈ [[(0 : ℝ), Real.pi]], Real.log |x - Real.cos θ| * Real.cos θ =
        Real.log |Real.cos θ - x| * Real.cos θ), hpi_eval]

/-- Exact single-layer potential of `slitCrackDensity` on $[-1, 1] \times \{0\}$:
for every $x \in [-1, 1]$, $(V\varphi_{\mathrm{crack}})(x, 0) = -x / 2$. -/
theorem singleLayerPotentialParam_slitCrackDensity {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    singleLayerPotentialParam slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1
        slitCrackDensity !₂[x, 0] = -x / 2 := by
  rw [singleLayerPotentialParam_def]
  have hcongr : ∫ t in (-1 : ℝ)..1,
        singleLayerKernel !₂[x, 0] (slitSegmentCurve t) * slitCrackDensity t *
          curveSpeed (fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) t =
      (1 / (2 * Real.pi)) * ∫ t in (-1 : ℝ)..1, Real.log |x - t| * (t / Real.sqrt (1 - t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm : ‖!₂[x, 0] - slitSegmentCurve t‖ = |x - t| := by
      simpa [slitSegmentCurve_def] using norm_slitSegmentCurve_sub x t
    rw [singleLayerKernel_def, hnorm, slitCrackDensity_def, curveSpeed_const_one_zero]; ring
  rw [hcongr, integral_log_abs_sub_mul_div_sqrt_one_sub_sq hx]
  field_simp [Real.pi_ne_zero]

/-- Exact single-layer energy of `slitCrackDensity` on $[-1, 1] \times \{0\}$:
$\langle V\varphi_{\mathrm{crack}}, \varphi_{\mathrm{crack}} \rangle_\Gamma = \frac{\pi}{4}$. -/
theorem singleLayerFormParam_slitCrackDensity :
    singleLayerFormParam slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1
        slitCrackDensity slitCrackDensity = Real.pi / 4 := by
  rw [singleLayerFormParam_def]
  have hcongr : ∫ s in (-1 : ℝ)..1, slitCrackDensity s *
        singleLayerPotentialParam slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) (-1) 1
          slitCrackDensity (slitSegmentCurve s) *
        curveSpeed (fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) s =
      (1 / 2) * ∫ s in (-1 : ℝ)..1, (s * s) * Real.sqrt (1 - s ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hslit : slitSegmentCurve s = !₂[s, 0] := rfl
    rw [hslit, singleLayerPotentialParam_slitCrackDensity hs, slitCrackDensity_def,
      curveSpeed_const_one_zero, Real.sqrt_inv (1 - s ^ 2), div_eq_mul_inv]; ring
  have hcheb := Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero (n := 1)
    one_ne_zero
  simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X,
    Polynomial.Chebyshev.integral_measureT] at hcheb
  rw [hcongr, hcheb]; ring

end SlitCrack

/-! ### Section 4: Two-Panel `[0, 1/2]` Galerkin Matrix SPD and Negativity Witness -/

section TwoPanelWitness

/-- Left parameter endpoint of the $i$-th uniform panel on $[0, 1/2]$. -/
noncomputable def twoPanelLeft (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 4

/-- Right parameter endpoint of the $i$-th uniform panel on $[0, 1/2]$. -/
noncomputable def twoPanelRight (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 1 / 2

/-- Piecewise-constant panel indicator basis function $\chi_{(a_i, b_i]}$ on $[0, 1/2]$. -/
noncomputable def twoPanelIndicator (i : Fin 2) : ℝ → ℝ :=
  Set.indicator (Set.Ioc (twoPanelLeft i) (twoPanelRight i)) (fun _ ↦ 1)

theorem twoPanelIndicator_def (i : Fin 2) :
    twoPanelIndicator i =
      Set.indicator (Set.Ioc (twoPanelLeft i) (twoPanelRight i)) (fun _ ↦ 1) := rfl

/-- Two-panel logarithmic interaction matrix
$A_{ij} = \int_{P_i} \int_{P_j} \log|x - y|\,\mathrm{d}y\,\mathrm{d}x$ on $[0, 1/2] \times \{0\}$.
-/
noncomputable def twoPanelLogMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in twoPanelLeft i..twoPanelRight i,
      ∫ y in twoPanelLeft j..twoPanelRight j, Real.log |x - y|

theorem twoPanelLogMatrix_apply (i j : Fin 2) :
    twoPanelLogMatrix i j =
      ∫ x in twoPanelLeft i..twoPanelRight i,
        ∫ y in twoPanelLeft j..twoPanelRight j, Real.log |x - y| := rfl

/-- Two-panel single-layer Galerkin stiffness matrix $M = -\frac{1}{2\pi} A$ on
$[0, 1/2] \times \{0\}$. -/
noncomputable def twoPanelSingleLayerMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 / (2 * Real.pi)) • twoPanelLogMatrix

theorem twoPanelSingleLayerMatrix_def :
    twoPanelSingleLayerMatrix = -(1 / (2 * Real.pi)) • twoPanelLogMatrix := rfl

private lemma intervalIntegrable_log_abs_sub (x a b : ℝ) :
    IntervalIntegrable (fun y ↦ Real.log |x - y|) volume a b := by
  have hm : MeromorphicOn (fun y : ℝ ↦ x - y) [[a, b]] := by fun_prop
  simpa only [Real.norm_eq_abs] using hm.intervalIntegrable_log_norm

private lemma integral_mul_log_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, u * Real.log u =
      (b ^ 2 * Real.log b / 2 - b ^ 2 / 4) - (a ^ 2 * Real.log a / 2 - a ^ 2 / 4) := by
  let F : ℝ → ℝ := fun u ↦ (u * (u * Real.log u)) / 2 - u ^ 2 / 4
  have hcont : ContinuousOn F (Set.Icc a b) :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2 |>.sub
      ((continuous_pow 2).div_const 4)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt F (u * Real.log u) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_le_of_lt ha hu.1
    have hmul : HasDerivAt (fun t ↦ t ^ 2 * Real.log t / 2)
        ((2 * u * Real.log u + u ^ 2 * u⁻¹) / 2) u := by
      simpa [pow_one] using ((hasDerivAt_pow 2 u).mul (Real.hasDerivAt_log hu_pos.ne')).div_const 2
    have hsub := hmul.sub ((hasDerivAt_pow 2 u).div_const 4)
    rw [show ((fun t : ℝ ↦ t ^ 2 * Real.log t / 2) - fun t : ℝ ↦ t ^ 2 / 4) = F by
      funext t; simp only [Pi.sub_apply, F, sq]; ring] at hsub
    exact hsub.congr_deriv (by field_simp [hu_pos.ne']; ring)
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (Real.continuous_mul_log.intervalIntegrable a b)
  simp only [F] at hres; convert hres using 1; ring

private lemma integral_log_abs_sub_on_zero_right {x h : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ h) :
    ∫ y in (0 : ℝ)..h, Real.log |x - y| = x * Real.log x + (h - x) * Real.log (h - x) - h := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_sub x 0 x) (intervalIntegrable_log_abs_sub x x h)]
  have hI1 : ∫ y in (0 : ℝ)..x, Real.log |x - y| = x * Real.log x - x := by
    rw [intervalIntegral.integral_congr (fun y hy ↦ by
        rw [Set.uIcc_of_le hx0] at hy; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)] :
        ∀ y ∈ [[(0 : ℝ), x]], Real.log |x - y| = Real.log (x - y)),
      intervalIntegral.integral_comp_sub_left Real.log x, sub_self, sub_zero, integral_log]; simp
  have hI2 : ∫ y in x..h, Real.log |x - y| = (h - x) * Real.log (h - x) - (h - x) := by
    rw [intervalIntegral.integral_congr (fun y hy ↦ by
        rw [Set.uIcc_of_le hxh] at hy; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)] :
        ∀ y ∈ [[x, h]], Real.log |x - y| = Real.log (y - x)),
      intervalIntegral.integral_comp_sub_right Real.log x, sub_self, integral_log]; simp
  rw [hI1, hI2]; ring

private lemma integral_log_abs_sub_diag_block {h : ℝ} (hh : 0 < h) :
    ∫ x in (0 : ℝ)..h, ∫ y in (0 : ℝ)..h, Real.log |x - y| = h ^ 2 * (Real.log h - 3 / 2) := by
  have hi1 : IntervalIntegrable (fun x ↦ x * Real.log x) volume 0 h :=
    Real.continuous_mul_log.intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun x ↦ (h - x) * Real.log (h - x)) volume 0 h :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  have heval1 := integral_mul_log_of_nonneg le_rfl hh.le
  have heval2 : ∫ x in (0 : ℝ)..h, (h - x) * Real.log (h - x) =
      h ^ 2 * Real.log h / 2 - h ^ 2 / 4 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u * Real.log u) h, sub_self, sub_zero,
      heval1]; simp
  rw [intervalIntegral.integral_congr (fun x hx ↦ by
      rw [Set.uIcc_of_le hh.le] at hx; exact integral_log_abs_sub_on_zero_right hx.1 hx.2 :
      ∀ x ∈ [[(0 : ℝ), h]], ∫ y in (0 : ℝ)..h, Real.log |x - y| =
        x * Real.log x + (h - x) * Real.log (h - x) - h),
    intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, heval1, heval2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
    sub_zero]; ring

private lemma integral_log_abs_sub_offdiag_block {h : ℝ} (hh : 0 < h) :
    ∫ x in (0 : ℝ)..h, ∫ y in h..(2 * h), Real.log |x - y| =
      h ^ 2 * (Real.log h + 2 * Real.log 2 - 3 / 2) := by
  have hi1 : IntervalIntegrable (fun x ↦ (2 * h - x) * Real.log (2 * h - x)) volume 0 h :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  have hi2 : IntervalIntegrable (fun x ↦ (h - x) * Real.log (h - x)) volume 0 h :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
  have heval1 : ∫ x in (0 : ℝ)..h, (2 * h - x) * Real.log (2 * h - x) =
      ((2 * h) ^ 2 * Real.log (2 * h) / 2 - (2 * h) ^ 2 / 4) -
        (h ^ 2 * Real.log h / 2 - h ^ 2 / 4) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u * Real.log u) (2 * h),
      show 2 * h - h = h by ring, sub_zero]
    exact integral_mul_log_of_nonneg hh.le (by linarith)
  have heval2 : ∫ x in (0 : ℝ)..h, (h - x) * Real.log (h - x) =
      h ^ 2 * Real.log h / 2 - h ^ 2 / 4 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u * Real.log u) h, sub_self, sub_zero,
      integral_mul_log_of_nonneg le_rfl hh.le]; simp
  rw [intervalIntegral.integral_congr (fun x hx ↦ by
      rw [Set.uIcc_of_le hh.le] at hx
      rw [intervalIntegral.integral_congr (fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2, hy.1])] :
          ∀ y ∈ [[h, 2 * h]], Real.log |x - y| = Real.log (y - x)),
        intervalIntegral.integral_comp_sub_right Real.log x, integral_log]; ring :
      ∀ x ∈ [[(0 : ℝ), h]], ∫ y in h..(2 * h), Real.log |x - y| =
        (2 * h - x) * Real.log (2 * h - x) - (h - x) * Real.log (h - x) - h),
    intervalIntegral.integral_sub (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, heval1, heval2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, Real.log_mul two_ne_zero hh.ne']; ring

private lemma integral_Ioc_subinterval_indicator {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 2) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..(1 / 2), Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) t * f t =
      ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc (fun t _ ↦ by simp [Set.indicator_apply] :
      ∀ t ∈ Set.Ioc 0 (1 / 2), Set.indicator (Set.Ioc a b) (fun _ ↦ (1 : ℝ)) t * f t =
        Set.indicator (Set.Ioc a b) f t),
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc ha hb)]

/-- Bridge identifying `twoPanelLogMatrix i j` with `logKernelEntry` for `twoPanelIndicator`. -/
theorem twoPanelLogMatrix_eq_logKernelEntry (i j : Fin 2) :
    twoPanelLogMatrix i j =
      logKernelEntry slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
        (twoPanelIndicator j) (twoPanelIndicator i) := by
  have h0 (k : Fin 2) : 0 ≤ twoPanelLeft k := by fin_cases k <;> norm_num [twoPanelLeft]
  have hle (k : Fin 2) : twoPanelLeft k ≤ twoPanelRight k := by
    fin_cases k <;> norm_num [twoPanelLeft, twoPanelRight]
  have hhalf (k : Fin 2) : twoPanelRight k ≤ 1 / 2 := by fin_cases k <;> norm_num [twoPanelRight]
  rw [twoPanelLogMatrix_apply, logKernelEntry_def]
  have hinner_eq (s : ℝ) : ∫ t in (0 : ℝ)..(1 / 2), Real.log ‖slitSegmentCurve s -
        slitSegmentCurve t‖ * twoPanelIndicator j t *
        curveSpeed (fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) t =
      ∫ t in twoPanelLeft j..twoPanelRight j, Real.log |s - t| := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / 2), Real.log ‖slitSegmentCurve s - slitSegmentCurve t‖ *
          twoPanelIndicator j t *
          curveSpeed (fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) t =
        ∫ t in (0 : ℝ)..(1 / 2), twoPanelIndicator j t * Real.log |s - t| :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [norm_slitSegmentCurve_sub s t, curveSpeed_const_one_zero]; ring
    rw [hcongr, twoPanelIndicator_def]
    exact integral_Ioc_subinterval_indicator (h0 j) (hle j) (hhalf j) (fun t ↦ Real.log |s - t|)
  simp_rw [hinner_eq, curveSpeed_const_one_zero, mul_one]
  rw [twoPanelIndicator_def]
  exact (integral_Ioc_subinterval_indicator (h0 i) (hle i) (hhalf i) _).symm

/-- Bridge identifying `twoPanelSingleLayerMatrix i j` with `singleLayerFormParam` for
`twoPanelIndicator`. -/
theorem twoPanelSingleLayerMatrix_eq_singleLayerFormParam (i j : Fin 2) :
    twoPanelSingleLayerMatrix i j =
      singleLayerFormParam slitSegmentCurve (fun _ ↦ !₂[(1 : ℝ), 0]) 0 (1 / 2)
        (twoPanelIndicator j) (twoPanelIndicator i) := by
  rw [twoPanelSingleLayerMatrix_def, Matrix.smul_apply, smul_eq_mul,
    twoPanelLogMatrix_eq_logKernelEntry, ← singleLayerFormParam_eq_neg_logKernelEntry]

/-- Exact `(0, 0)` entry of `twoPanelLogMatrix`: $-3/32 - (\log 2)/8$. -/
theorem twoPanelLogMatrix_zero_zero : twoPanelLogMatrix 0 0 = -3 / 32 - Real.log 2 / 8 := by
  rw [twoPanelLogMatrix_apply]; simp only [twoPanelLeft, twoPanelRight, ↓reduceIte]
  rw [integral_log_abs_sub_diag_block (h := 1 / 4) (by norm_num),
    show Real.log (1 / 4 : ℝ) = -2 * Real.log 2 by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]; ring

/-- Exact `(0, 1)` entry of `twoPanelLogMatrix`: $-3/32$. -/
theorem twoPanelLogMatrix_zero_one : twoPanelLogMatrix 0 1 = -3 / 32 := by
  rw [twoPanelLogMatrix_apply]
  simp only [twoPanelLeft, twoPanelRight, ↓reduceIte, Fin.isValue, one_ne_zero]
  rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num,
    integral_log_abs_sub_offdiag_block (h := 1 / 4) (by norm_num),
    show Real.log (1 / 4 : ℝ) = -2 * Real.log 2 by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]; ring

/-- Exact `(1, 1)` entry of `twoPanelLogMatrix`: $-3/32 - (\log 2)/8$. -/
theorem twoPanelLogMatrix_one_one : twoPanelLogMatrix 1 1 = -3 / 32 - Real.log 2 / 8 := by
  rw [twoPanelLogMatrix_apply]
  simp only [twoPanelLeft, twoPanelRight, Fin.isValue, one_ne_zero, ↓reduceIte]
  have hc := intervalIntegral.integral_comp_add_right
    (fun x ↦ ∫ y in (1 / 4 : ℝ)..(1 / 2), Real.log |x - y|) (1 / 4) (a := 0) (b := 1 / 4)
  rw [zero_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by ring] at hc
  have hshift : ∫ x in (1 / 4 : ℝ)..(1 / 2), ∫ y in (1 / 4 : ℝ)..(1 / 2), Real.log |x - y| =
      ∫ x in (0 : ℝ)..(1 / 4), ∫ y in (0 : ℝ)..(1 / 4), Real.log |x - y| := by
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hc2 := intervalIntegral.integral_comp_add_right
      (fun y ↦ Real.log |(x + 1 / 4) - y|) (1 / 4) (a := 0) (b := 1 / 4)
    rw [zero_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by ring] at hc2
    rw [← hc2]; exact intervalIntegral.integral_congr fun y _ ↦ by ring_nf
  have h0 := twoPanelLogMatrix_zero_zero
  simp only [twoPanelLogMatrix_apply, twoPanelLeft, twoPanelRight, ↓reduceIte] at h0
  rw [hshift, h0]

/-- Exact `(1, 0)` entry of `twoPanelLogMatrix`: $-3/32$. -/
theorem twoPanelLogMatrix_one_zero : twoPanelLogMatrix 1 0 = -3 / 32 := by
  rw [twoPanelLogMatrix_apply]
  simp only [twoPanelLeft, twoPanelRight, Fin.isValue, one_ne_zero, ↓reduceIte]
  have hc := intervalIntegral.integral_comp_sub_left
    (fun x ↦ ∫ y in (0 : ℝ)..(1 / 4), Real.log |x - y|) (1 / 2) (a := 0) (b := 1 / 4)
  rw [sub_zero, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring] at hc
  have hsym : ∫ x in (1 / 4 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..(1 / 4), Real.log |x - y| =
      ∫ x in (0 : ℝ)..(1 / 4), ∫ y in (1 / 4 : ℝ)..(1 / 2), Real.log |x - y| := by
    rw [← hc]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hc2 := intervalIntegral.integral_comp_sub_left
      (fun u ↦ Real.log |(1 / 2 - x) - u|) (1 / 2) (a := 1 / 4) (b := 1 / 2)
    rw [sub_self, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by ring] at hc2
    rw [← hc2]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [show (1 / 2 - x) - (1 / 2 - y) = -(x - y) by ring, abs_neg]
  have h01 := twoPanelLogMatrix_zero_one
  simp only [twoPanelLogMatrix_apply, twoPanelLeft, twoPanelRight, ↓reduceIte, Fin.isValue,
    one_ne_zero] at h01
  rw [hsym, h01]

theorem twoPanelLogMatrix_isSymm : twoPanelLogMatrix.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact twoPanelLogMatrix_one_zero.trans twoPanelLogMatrix_zero_one.symm
    · exact twoPanelLogMatrix_zero_one.trans twoPanelLogMatrix_one_zero.symm
    · rfl

theorem twoPanelSingleLayerMatrix_isSymm : twoPanelSingleLayerMatrix.IsSymm := by
  rw [twoPanelSingleLayerMatrix_def]; exact twoPanelLogMatrix_isSymm.smul _

/-- Exact quadratic-form identity for the two-panel logarithmic interaction matrix:
$c^\top A c = -\bigl(\frac{3}{32}(c_0 + c_1)^2 + \frac{\log 2}{8}(c_0^2 + c_1^2)\bigr)$. -/
theorem dotProduct_mulVec_twoPanelLogMatrix (c : Fin 2 → ℝ) :
    c ⬝ᵥ (twoPanelLogMatrix *ᵥ c) =
      -((3 / 32 : ℝ) * (c 0 + c 1) ^ 2 + (Real.log 2 / 8) * (c 0 ^ 2 + c 1 ^ 2)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue]
  rw [twoPanelLogMatrix_zero_zero, twoPanelLogMatrix_zero_one,
    twoPanelLogMatrix_one_zero, twoPanelLogMatrix_one_one]; ring

/-- Exact quadratic-form identity for the two-panel single-layer Galerkin matrix:
$c^\top M c = \frac{1}{2\pi}\bigl(\frac{3}{32}(c_0 + c_1)^2 + \frac{\log 2}{8}(c_0^2 + c_1^2)
\bigr)$. -/
theorem dotProduct_mulVec_twoPanelSingleLayerMatrix (c : Fin 2 → ℝ) :
    c ⬝ᵥ (twoPanelSingleLayerMatrix *ᵥ c) =
      (1 / (2 * Real.pi)) *
        ((3 / 32 : ℝ) * (c 0 + c 1) ^ 2 + (Real.log 2 / 8) * (c 0 ^ 2 + c 1 ^ 2)) := by
  rw [twoPanelSingleLayerMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec_twoPanelLogMatrix]; ring

/-- Strict negativity of the two-panel logarithmic quadratic form for every nonzero coefficient
vector $c \in \mathbb{R}^2 \setminus \{0\}$. -/
theorem dotProduct_mulVec_twoPanelLogMatrix_neg {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    c ⬝ᵥ (twoPanelLogMatrix *ᵥ c) < 0 := by
  rw [dotProduct_mulVec_twoPanelLogMatrix]
  have hsum_pos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
    by_contra hle
    have h0 : c 0 ^ 2 + c 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 1)])
    have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 0)])
    exact hc (funext fun i ↦ by fin_cases i <;> assumption)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : 0 < (Real.log 2 / 8) * (c 0 ^ 2 + c 1 ^ 2) := mul_pos (by positivity) hsum_pos
  nlinarith [sq_nonneg (c 0 + c 1)]

/-- Negative witness: `twoPanelLogMatrix` is not positive semidefinite. -/
theorem not_posSemidef_twoPanelLogMatrix : ¬ twoPanelLogMatrix.PosSemidef := by
  intro hpsd
  have hnonneg : 0 ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (twoPanelLogMatrix *ᵥ ![1, 0]) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg ![1, 0]
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  linarith [dotProduct_mulVec_twoPanelLogMatrix_neg hne]

/-- Symmetric positive definiteness (`Matrix.PosDef`) of the two-panel `[0, 1/2]` single-layer
Galerkin matrix `twoPanelSingleLayerMatrix`. -/
theorem twoPanelSingleLayerMatrix_posDef : twoPanelSingleLayerMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr twoPanelSingleLayerMatrix_isSymm) fun c hc ↦ ?_
  rw [star_trivial, twoPanelSingleLayerMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    (dotProduct_mulVec_twoPanelLogMatrix_neg hc)

end TwoPanelWitness

end BoundaryElement
