/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.MeasureTheory.Measure.Glue

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Geometry.Manifold.MFDeriv.Det
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.Flux
import TauCeti.LinearAlgebra.Matrix.Trace.NonsingularInverse
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Pseudo-Riemannian Volume Density, Volume Measure, and Divergence Theorem

This file develops the orientation-free volume density `ρ = √|det(gᵢⱼ)|`, global Borel volume
measure `g.volume`, and boundaryless divergence theorem `∫ div X ∂g.volume = 0` for a smooth
nondegenerate symmetric metric `g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary
signature, without `[RiemannianBundle]`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.chartGramMatrix`, `chartGramMatrix_apply`,
  `chartGramMatrix_symm`, `chartGramMatrix_eq_toMatrix`, `chartGramMatrix_det_ne_zero`,
  `contMDiffOn_chartGramMatrix_entry`, `contMDiffOn_chartGramMatrix_det`,
  `mvfderiv_chartGramMatrix_apply`, `mvfderiv_det_chartGramMatrix`:
  chart Gram matrix of `g`, nonvanishing determinant, smoothness, and Jacobi derivative.
- `chartVolumeDensity`, `chartVolumeDensity_def`, `chartVolumeDensity_nonneg`,
  `chartVolumeDensity_pos`, `chartVolumeDensity_sq`, `contMDiffOn_chartVolumeDensity`,
  `chartVolumeDensity_changeFrame`, `chartVolumeDensity_changeChart`,
  `chartVolumeDensity_symm_apply_changeChart_fderivWithin`,
  `mvfderiv_chartVolumeDensity`, `mvfderiv_chartVolumeDensity_chartLocalFrame`:
  the density `√|det G|`, its smoothness, Jacobian transformation law, and derivative `dρ = ρ tr P`.
- `divVec_eq_sum_christoffelSymbol`, `chartVolumeDensity_mul_divVec`, `contMDiff_divVec`,
  `divVec_finsetSum`, `divVec_eq_zero_of_notMem_tsupport`, `hasCompactSupport_divVec`:
  coordinate divergence formula `ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)` for `TauCeti.Manifold.divVec`.
- `chartVolume`, `setLIntegral_chartVolume`, `setIntegral_chartVolume`, `chartVolume_apply`,
  `chartVolume_pos_of_isOpen_subset_source`, `chartVolume_restrict_source`,
  `chartVolume_finiteAtFilter_nhds`, `chartVolume_restrict_overlap`, `volume`,
  `volume_restrict_source`, `eq_volume_iff`, `volume_apply_of_subset`,
  `setLIntegral_volume_of_subset`, `setIntegral_volume_of_subset`,
  `isLocallyFiniteMeasure_volume`, `isOpenPosMeasure_volume`,
  `lintegral_volume_pos`, `eq_zero_of_le_zero_of_integral_eq_zero`:
  glued pseudo-Riemannian Borel measure, local finiteness, and strict positivity on open sets.
- `integrable_divVec`, `integral_divVec_eq_zero`, `integral_divVec_eq_zero_of_compactSpace`:
  the boundaryless pseudo-Riemannian divergence theorem.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle MeasureTheory Riemannian.Tensor Set
open scoped ContDiff ENNReal Manifold Matrix Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Elementary calculus of `t ↦ √|t|` away from zero -/

private theorem contDiffAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt |t|) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hneg' : -u ≠ 0 := by linarith
    have hd : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt (-t)) u :=
      (Real.contDiffAt_sqrt hneg').comp u contDiffAt_id.neg
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [abs_of_neg ht]
  · refine (Real.contDiffAt_sqrt hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    rw [abs_of_pos ht]

private theorem hasDerivAt_sqrt_abs {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt |t|) (Real.sqrt |u| / (2 * u)) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hneg_pos : 0 < -u := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (1 / (2 * Real.sqrt (-u)) * (-1)) u :=
      (Real.hasDerivAt_sqrt hneg_pos.ne').comp u (hasDerivAt_id u).neg
    have hval : 1 / (2 * Real.sqrt (-u)) * (-1) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_neg hneg]
      have hs : Real.sqrt (-u) ≠ 0 := (Real.sqrt_pos.2 hneg_pos).ne'
      have hsq : Real.sqrt (-u) ^ 2 = -u := Real.sq_sqrt hneg_pos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [abs_of_neg ht]
  · have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hpos.ne'
    have hval : 1 / (2 * Real.sqrt u) = Real.sqrt |u| / (2 * u) := by
      rw [abs_of_pos hpos]
      have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hpos.le
      field_simp
      nlinarith
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t ht
    rw [abs_of_pos ht]

/-! ### 2. Chart Gram matrix and volume density `√|det G|` -/

section ChartDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **chart Gram matrix** of a smooth nondegenerate metric `g` in the chart frame
`chartLocalFrame (I := I) α` centred at `α`: `G_{ij}(x) = g_x(e_i(x), e_j(x))`. -/
def chartGramMatrix (α x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ g x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x)

@[simp] theorem chartGramMatrix_apply (α x : M) (i j : Fin (Module.finrank ℝ E)) :
    g.chartGramMatrix α x i j =
      g x (chartLocalFrame (I := I) α i x) (chartLocalFrame (I := I) α j x) := rfl

/-- The chart Gram matrix of a symmetric metric is symmetric. -/
theorem chartGramMatrix_symm (α x : M) : (g.chartGramMatrix α x).IsSymm := by
  ext i j
  exact g.apply_comm x (chartLocalFrame (I := I) α j x) (chartLocalFrame (I := I) α i x)

/-- On the trivialization base set, the chart Gram matrix equals the matrix of `(g x).toBilinForm`
in the chart basis `basisAt (Module.finBasis ℝ E) hx`. -/
theorem chartGramMatrix_eq_toMatrix (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    g.chartGramMatrix α x =
      LinearMap.BilinForm.toMatrix
        ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx)
        (g x).toBilinForm := by
  ext i j
  rw [chartGramMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    ContinuousLinearMap.toBilinForm_apply,
    chartLocalFrame_apply_of_mem_chart_source α (by simpa using hx),
    chartLocalFrame_apply_of_mem_chart_source α (by simpa using hx)]

/-- **Nondegeneracy in coordinates.** On the chart domain, the determinant of `g.chartGramMatrix`
is nonzero. -/
theorem chartGramMatrix_det_ne_zero (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (g.chartGramMatrix α x).det ≠ 0 := by
  rw [g.chartGramMatrix_eq_toMatrix α hx]
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx)).1
    (g.nondegenerate x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffOn_matrix_det_of_entries {n : ℕ∞ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) n (fun x ↦ A x i j) s) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (A x).det) s := by
  classical
  have hexp : (fun x : M ↦ (A x).det) =
      fun x : M ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine contMDiffOn_finsetSum fun σ _ ↦ ?_
  exact (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).mul
    (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

/-- Every entry of `g.chartGramMatrix α` is smooth on the chart trivialization base set. -/
theorem contMDiffOn_chartGramMatrix_entry (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (fun x ↦ g.chartGramMatrix α x i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x hx
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx
  have hi := (contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α i).contMDiffAt hU
  have hj := (contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) α j).contMDiffAt hU
  have h := ((g.contMDiff.contMDiffAt.clm_bundle_apply hi).clm_bundle_apply hj)
  exact (contMDiffAt_totalSpace_iff.1 h).2.contMDiffWithinAt

/-- The determinant of `g.chartGramMatrix α` is smooth on the chart trivialization base set. -/
theorem contMDiffOn_chartGramMatrix_det (α : M) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (fun x ↦ (g.chartGramMatrix α x).det)
      (trivializationAt E (TangentSpace I) α).baseSet :=
  contMDiffOn_matrix_det_of_entries (g.contMDiffOn_chartGramMatrix_entry α)

/-- **Derivative of a chart Gram entry** for any `g`-compatible connection `cov`:
`d(gᵢⱼ)(v) = g(∇ᵥ eᵢ, eⱼ) + g(eᵢ, ∇ᵥ eⱼ)`. -/
theorem mvfderiv_chartGramMatrix_apply
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y)
    (i j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (fun z ↦ g.chartGramMatrix α z i j) y v =
      g y (cov (chartLocalFrame (I := I) α i) y v) (chartLocalFrame (I := I) α j y) +
        g y (chartLocalFrame (I := I) α i y) (cov (chartLocalFrame (I := I) α j) y v) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hframe (k : Fin (Module.finrank ℝ E)) : MDiffAt (T% (chartLocalFrame (I := I) α k)) y :=
    ((contMDiffOn_chartLocalFrame (I := I) (n := 1) α k).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  simpa only [chartGramMatrix_apply] using hcov.mvfderiv_eq (hframe i) (hframe j) v

/-- **Jacobi derivative of the chart Gram determinant.** For any `g`-compatible connection `cov`,
`d(det G)(v) = 2 det G * ∑ₖ (∇ᵥ eₖ)ᵏ`. -/
theorem mvfderiv_det_chartGramMatrix
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ (g.chartGramMatrix α z).det) y v =
      2 * (g.chartGramMatrix α y).det *
        ∑ k, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (cov (chartLocalFrame (I := I) α k) y v) := by
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  let G := g.chartGramMatrix α y
  let P : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun k i ↦ e.localFrameCoeff I b k y (cov (chartLocalFrame (I := I) α i) y v)
  have hexp (i : Fin (Module.finrank ℝ E)) :
      cov (chartLocalFrame (I := I) α i) y v = ∑ k, P k i • chartLocalFrame (I := I) α k y := by
    simpa [P, chartLocalFrame_def] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b)
        (s := fun _ ↦ cov (chartLocalFrame (I := I) α i) y v) hy
  have hdG : (Matrix.of fun i j ↦ mvfderiv I (fun z ↦ g.chartGramMatrix α z i j) y v) =
      Pᵀ * G + G * P := by
    ext i j
    rw [Matrix.of_apply, g.mvfderiv_chartGramMatrix_apply hcov α hy v i j, hexp i, hexp j,
      map_sum, FunLike.coe_sum, Finset.sum_apply, map_sum]
    simp [Matrix.mul_apply, G, map_smul, smul_eq_mul, mul_comm]
  have hGdet : IsUnit G.det := (g.chartGramMatrix_det_ne_zero α hy).isUnit
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ) (fun z ↦ g.chartGramMatrix α z i j) y :=
    (((g.contMDiffOn_chartGramMatrix_entry α i j).of_le (by simp)).contMDiffAt
      (e.open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  rw [TauCeti.mvfderiv_det_apply hentry hGdet, hdG,
    Matrix.trace_nonsing_inv_mul_transpose_mul_add_mul hGdet]
  simp [P, Matrix.trace, e, b, mul_assoc, mul_left_comm]

/-- The **pseudo-Riemannian volume density** in the chart frame centred at `α`:
`ρ_α(x) = √|det(gᵢⱼ(x))|`. -/
def chartVolumeDensity (α x : M) : ℝ :=
  Real.sqrt |(g.chartGramMatrix α x).det|

theorem chartVolumeDensity_def (α x : M) :
    g.chartVolumeDensity α x = Real.sqrt |(g.chartGramMatrix α x).det| := rfl

theorem chartVolumeDensity_nonneg (α x : M) : 0 ≤ g.chartVolumeDensity α x :=
  Real.sqrt_nonneg _

theorem chartVolumeDensity_pos (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    0 < g.chartVolumeDensity α x :=
  Real.sqrt_pos.2 (abs_pos.2 (g.chartGramMatrix_det_ne_zero α hx))

@[simp] theorem chartVolumeDensity_sq (α x : M) :
    g.chartVolumeDensity α x ^ 2 = |(g.chartGramMatrix α x).det| := by
  rw [chartVolumeDensity_def]
  exact Real.sq_sqrt (abs_nonneg _)

/-- The chart volume density `√|det G|` is smooth on the chart trivialization base set. -/
theorem contMDiffOn_chartVolumeDensity (α : M) :
    ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (g.chartVolumeDensity α)
      (trivializationAt E (TangentSpace I) α).baseSet := fun x hx ↦
  (contDiffAt_sqrt_abs (g.chartGramMatrix_det_ne_zero α hx)).comp_contMDiffWithinAt
    (f := fun y : M ↦ (g.chartGramMatrix α y).det)
    (g.contMDiffOn_chartGramMatrix_det α x hx)

/-- **Frame-change law for pseudo-Riemannian volume density.** Changing from the frame at `β` to
the frame at `α` multiplies `ρ` by `|det A|`, where `A` is the change-of-basis matrix. -/
theorem chartVolumeDensity_changeFrame (α β : M) {x : M}
    (hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hβ : x ∈ (trivializationAt E (TangentSpace I) β).baseSet) :
    g.chartVolumeDensity α x =
      |(((trivializationAt E (TangentSpace I) β).basisAt (Module.finBasis ℝ E) hβ).toMatrix
        ((trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hα)).det| *
        g.chartVolumeDensity β x := by
  let bα := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hα
  let bβ := (trivializationAt E (TangentSpace I) β).basisAt (Module.finBasis ℝ E) hβ
  have hdet : (g.chartGramMatrix α x).det =
      (bβ.toMatrix bα).det ^ 2 * (g.chartGramMatrix β x).det := by
    rw [g.chartGramMatrix_eq_toMatrix α hα, g.chartGramMatrix_eq_toMatrix β hβ,
      ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix bβ bα (g x).toBilinForm]
    simp only [Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [chartVolumeDensity_def, hdet, abs_mul, abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, chartVolumeDensity_def]

/-- **Chart-change law for pseudo-Riemannian volume density.** On the overlap of two chart
domains, `ρ_α = |det(tangentCoordChange α β)| * ρ_β`. -/
theorem chartVolumeDensity_changeChart (α β : M) {x : M}
    (hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hβ : x ∈ (trivializationAt E (TangentSpace I) β).baseSet) :
    g.chartVolumeDensity α x =
      |(tangentCoordChange I α β x).det| * g.chartVolumeDensity β x := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.finBasis ℝ E),
    Manifold.tangentCoordChange_toMatrix α β (Module.finBasis ℝ E) hα hβ]
  exact g.chartVolumeDensity_changeFrame α β hα hβ

/-- Coordinate-domain form of the Jacobian transformation law for `g.chartVolumeDensity`. -/
theorem chartVolumeDensity_symm_apply_changeChart_fderivWithin (α β : M) {y : E}
    (hy : y ∈ ((extChartAt I α).symm ≫ extChartAt I β).source) :
    g.chartVolumeDensity α ((extChartAt I α).symm y) =
      |(fderivWithin ℝ (extChartAt I β ∘ (extChartAt I α).symm) (Set.range I) y).det| *
        g.chartVolumeDensity β ((extChartAt I α).symm y) := by
  rw [PartialEquiv.trans_source] at hy
  have hyα : y ∈ (extChartAt I α).target := by simpa only [PartialEquiv.symm_source] using hy.1
  have hxα : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).symm.map_source hyα
  have hxβ : (extChartAt I α).symm y ∈ (extChartAt I β).source := hy.2
  have hα : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hxα
  have hβ : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hxβ
  simpa only [tangentCoordChange_def, (extChartAt I α).right_inv hyα] using
    g.chartVolumeDensity_changeChart α β hα hβ

/-- **Derivative of the pseudo-Riemannian volume density.** For any `g`-compatible connection
`cov`, `dρ(v) = ρ * ∑ₖ (∇ᵥ eₖ)ᵏ`, independently of the sign of `det G`. -/
theorem mvfderiv_chartVolumeDensity
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : g.IsMetricCompatible cov) (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (v : TangentSpace I y) :
    mvfderiv I (g.chartVolumeDensity α) y v =
      g.chartVolumeDensity α y *
        ∑ k, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
          (cov (chartLocalFrame (I := I) α k) y v) := by
  have hdet : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ (g.chartGramMatrix α z).det) y :=
    (((g.contMDiffOn_chartGramMatrix_det α).of_le (by simp)).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  have hne : (g.chartGramMatrix α y).det ≠ 0 := g.chartGramMatrix_det_ne_zero α hy
  have hsqrt := hasDerivAt_sqrt_abs hne
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := fun t : ℝ ↦ Real.sqrt |t|)
    (g := fun z ↦ (g.chartGramMatrix α z).det) hsqrt.differentiableAt hdet v
  rw [Function.comp_def, hsqrt.hasFDerivAt.fderiv, g.mvfderiv_det_chartGramMatrix hcov α hy v,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    show (fun z ↦ Real.sqrt |(g.chartGramMatrix α z).det|) = g.chartVolumeDensity α from rfl,
    ← g.chartVolumeDensity_def α y] at hcomp
  rw [hcomp]
  field_simp [hne]

/-- **Contracted Christoffel formula for the volume density.** Along the chart frame vector `eⱼ`,
`∂ⱼ ρ = ρ ∑ₖ Γᵏₖⱼ` for the Levi-Civita connection of `g`. -/
theorem mvfderiv_chartVolumeDensity_chartLocalFrame (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) (j : Fin (Module.finrank ℝ E)) :
    mvfderiv I (g.chartVolumeDensity α) y (chartLocalFrame (I := I) α j y) =
      g.chartVolumeDensity α y *
        ∑ k, christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
          g.leviCivitaConnection k j k y := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  rw [g.mvfderiv_chartVolumeDensity
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible α hy]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [christoffelSymbol_comm ht _ α (by simpa using hy) k j k, christoffelSymbol_apply,
    chartLocalFrame_def]

/-! ### 3. Coordinate formula and regularity for `TauCeti.Manifold.divVec` -/

/-- **Chart-frame formula for `divVec`.** In the chart frame at `α`,
`div X = ∑ₖ (∂ₖ Xᵏ + ∑ⱼ Xʲ Γᵏₖⱼ)`. -/
theorem divVec_eq_sum_christoffelSymbol (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    divVec g.leviCivitaConnection X y = ∑ k,
      (mvfderiv I (fun z ↦ (trivializationAt E (TangentSpace I) α).localFrameCoeff I
          (Module.finBasis ℝ E) k z (X z)) y (chartLocalFrame (I := I) α k y) +
        ∑ j, (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) j y
            (X y) *
          christoffelSymbol I (Module.finBasis ℝ E) (trivializationAt E (TangentSpace I) α)
            g.leviCivitaConnection k j k y) := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  rw [divVec_def, trace_eq_sum_localFrameCoeff I b hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, covariantDerivative_apply_localFrame_eq_sum b
      (g.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet)) hy hX k, map_sum]
  simp [localFrameCoeff_localFrame b hy, chartLocalFrame_def, e, b]

/-- **The pseudo-Riemannian divergence in a chart.** At every point `y` of the chart domain where
`X` is differentiable, `ρ div X = ∑ₖ ∂ₖ (ρ Xᵏ)`. -/
theorem chartVolumeDensity_mul_divVec (α : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) α).baseSet) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) y) :
    g.chartVolumeDensity α y * divVec g.leviCivitaConnection X y =
      ∑ k, mvfderiv I (fun z ↦ g.chartVolumeDensity α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y (chartLocalFrame (I := I) α k y) := by
  have hρ : MDiffAt (g.chartVolumeDensity α) y :=
    (((g.contMDiffOn_chartVolumeDensity α).of_le (by simp)).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hy)).mdifferentiableAt
        one_ne_zero
  have hprod (k : Fin (Module.finrank ℝ E)) (w : TangentSpace I y) :
      mvfderiv I (fun z ↦ g.chartVolumeDensity α z *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z (X z))
          y w =
        g.chartVolumeDensity α y * mvfderiv I (fun z ↦
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k z
            (X z)) y w +
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
            (X y) * mvfderiv I (g.chartVolumeDensity α) y w :=
    congrArg (fun L ↦ L w)
      (mvfderiv_mul hρ (mdifferentiableAt_localFrameCoeff (Module.finBasis ℝ E) hy hX k))
  simp only [g.divVec_eq_sum_christoffelSymbol α hy hX, hprod,
    g.mvfderiv_chartVolumeDensity_chartLocalFrame α hy, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The divergence `divVec g.leviCivitaConnection X` of a `C^(n + 1)` vector field is `C^n` for
every `n ≤ ∞`. -/
theorem contMDiff_divVec {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {X : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent (n + 1) (T% X)) :
    ContMDiff I 𝓘(ℝ) n (divVec g.leviCivitaConnection X) := by
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) (by simpa using hn)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hA := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn hn isOpen_univ hX.contMDiffOn
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (eh ⟨y, g.leviCivitaConnection X y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact hA.mono (by simp)
  have ht : ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ TauCeti.traceCLM ℝ E ((eh ⟨y, g.leviCivitaConnection X y⟩).2)) e.baseSet :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq (y : M) (hy : y ∈ e.baseSet) :
      TauCeti.traceCLM ℝ E ((eh ⟨y, g.leviCivitaConnection X y⟩).2) =
        divVec g.leviCivitaConnection X y := by
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, g.leviCivitaConnection X y⟩).2 =
        L.toContinuousLinearMap.comp
          ((g.leviCivitaConnection X y).comp L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, divVec_def]
    have hcomp : (L.toContinuousLinearMap.comp
          ((g.leviCivitaConnection X y).comp L.symm.toContinuousLinearMap)).toLinearMap =
        L.toLinearEquiv.conj (g.leviCivitaConnection X y).toLinearMap := by
      ext v; rfl
    rw [hcomp, LinearMap.trace_conj']
  refine (ht.congr (fun y hy ↦ (hEq y hy).symm)).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

/-- `divVec` distributes over finite sums of differentiable vector fields. -/
theorem divVec_finsetSum {ι : Type*} (s : Finset ι) (Y : ι → Π x : M, TangentSpace I x) (x : M)
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) x) :
    divVec g.leviCivitaConnection (fun y ↦ ∑ i ∈ s, Y i y) x =
      ∑ i ∈ s, divVec g.leviCivitaConnection (Y i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact divVec_zero g.leviCivitaConnection x
  | insert a s ha ih =>
    have hY_a : MDiffAt (T% (Y a)) x := hY a (Finset.mem_insert_self a s)
    have hY_s : ∀ i ∈ s, MDiffAt (T% (Y i)) x := fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    have hsum_diff : MDiffAt (T% (fun y ↦ ∑ i ∈ s, Y i y)) x :=
      MDifferentiableAt.sum_section hY_s
    have hfun : (fun y ↦ ∑ i ∈ insert a s, Y i y) = Y a + fun y ↦ ∑ i ∈ s, Y i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, divVec_def,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hY_a hsum_diff,
      ContinuousLinearMap.toLinearMap_add, map_add, ← divVec_def, ← divVec_def, ih hY_s]

/-- Outside the topological support of `X`, `divVec g.leviCivitaConnection X` vanishes. -/
theorem divVec_eq_zero_of_notMem_tsupport {X : Π x : M, TangentSpace I x} {x : M}
    (hx : x ∉ tsupport (α := E) X) : divVec g.leviCivitaConnection X x = 0 := by
  have h : (fun y ↦ (X y : E)) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hT : (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      fun y ↦ (⟨y, (0 : Π z : M, TangentSpace I z) y⟩ : TangentBundle I M) :=
    h.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
  have h0 : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, (0 : Π z : M, TangentSpace I z) y⟩ : TangentBundle I M)) x :=
    mdifferentiableAt_zeroSection ..
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv
  rw [divVec_def, hcov.congr_of_eventuallyEq (h0.congr_of_eventuallyEq hT) h0 Filter.univ_mem h,
    hcov.zero]
  simp

/-- The divergence of a compactly supported vector field has compact support. -/
theorem hasCompactSupport_divVec {X : Π x : M, TangentSpace I x}
    (hX : HasCompactSupport (β := E) X) :
    HasCompactSupport (divVec g.leviCivitaConnection X) :=
  hX.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      exact hx (g.divVec_eq_zero_of_notMem_tsupport hnot)) (isClosed_tsupport (α := E) X)

end ChartDensity

/-! ### 4. Chart volume measure and global pseudo-Riemannian Borel measure -/

section VolumeMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

omit [MeasurableSpace M] [BorelSpace M] in
private theorem continuousOn_chartVolumeDensity_extChartAt_symm (α : M) :
    ContinuousOn (fun y ↦ g.chartVolumeDensity α ((extChartAt I α).symm y))
      (extChartAt I α).target := by
  apply (g.contMDiffOn_chartVolumeDensity α).continuousOn.comp (continuousOn_extChartAt_symm α)
  intro y hy
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source,
    PartialEquiv.symm_target] using (extChartAt I α).symm.map_source hy

/-- The extended coordinate volume density in the chart at `α`, equal to
`ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y))` on `(extChartAt I α).target`
and `0` outside. -/
def chartVolumeDensityExt (α : M) : E → ℝ≥0∞ :=
  (extChartAt I α).target.indicator
    (fun y ↦ ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y)))

private theorem measurable_chartVolumeDensityExt (α : M) :
    Measurable (g.chartVolumeDensityExt α) := by
  have htarget : MeasurableSet (extChartAt I α).target := by
    simpa only [Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (measurableEmbedding_extChartAt_restrict (I := I) α).measurableSet_range
  have hdensity : ContinuousOn
      (fun y ↦ ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y)))
      (extChartAt I α).target :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_chartVolumeDensity_extChartAt_symm g α)
  classical
  have hpiece : g.chartVolumeDensityExt α =
      (extChartAt I α).target.piecewise
        (fun y ↦ ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y))) 0 := by
    ext y
    simp [chartVolumeDensityExt, Set.indicator, Set.piecewise]
  rw [hpiece]
  exact hdensity.measurable_piecewise continuousOn_const htarget

omit [MeasurableSpace M] [BorelSpace M] in
private theorem chartVolumeDensityExt_eq_on_target (α : M) :
    Set.EqOn (g.chartVolumeDensityExt α)
      (fun y ↦ ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y)))
      (extChartAt I α).target := fun _ hy ↦
  Set.indicator_of_mem hy _

/-- The local pseudo-Riemannian volume measure supplied by the preferred chart at `α`. -/
def chartVolume (α : M) : Measure M :=
  (((Module.finBasis ℝ E).addHaar.withDensity (g.chartVolumeDensityExt α)).comap
        ((extChartAt I α).source.domRestrict (extChartAt I α))).map Subtype.val

/-- **Integration in coordinates** against `g.chartVolume α` for lower Lebesgue integrals. -/
theorem setLIntegral_chartVolume (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → ℝ≥0∞) :
    ∫⁻ x in s, φ x ∂g.chartVolume α =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y)) *
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  have hφ (μ : Measure e.source) : ∫⁻ z, φ z ∂μ =
      ∫⁻ z, (fun y ↦ φ (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    lintegral_congr fun z ↦ by simp only [Set.domRestrict_apply, e.left_inv z.property]
  rw [chartVolume, hval.restrict_map, hval.lintegral_map, hR.restrict_comap, himage, hφ]
  refine (hR.lintegral_map (fun y ↦ φ (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
      (measurable_chartVolumeDensityExt g α) _ hA
      ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))]
  · refine setLIntegral_congr_fun hA fun y hy ↦ ?_
    rw [Pi.mul_apply, chartVolumeDensityExt_eq_on_target g α (htarget hy)]
  · rw [chartVolumeDensityExt_eq_on_target g α (htarget hy)]
    exact ENNReal.ofReal_lt_top

/-- **Integration in coordinates** against `g.chartVolume α` for Bochner integrals. -/
theorem setIntegral_chartVolume {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → F) :
    ∫ x in s, φ x ∂g.chartVolume α =
      ∫ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        g.chartVolumeDensity α ((extChartAt I α).symm y) • φ ((extChartAt I α).symm y)
          ∂(Module.finBasis ℝ E).addHaar := by
  set e := extChartAt I α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtypeVal (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtypeVal)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  have hφ (μ : Measure e.source) : ∫ z, φ z ∂μ =
      ∫ z, (fun y ↦ φ (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp only [Set.domRestrict_apply, e.left_inv z.property])
  rw [chartVolume, hval.restrict_map, hval.integral_map, hR.restrict_comap, himage, hφ]
  refine (hR.integral_map (fun y ↦ φ (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_chartVolumeDensityExt g α)
      ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun y hy ↦ ?_)) _ hA]
  · refine setIntegral_congr_fun hA fun y hy ↦ ?_
    rw [chartVolumeDensityExt_eq_on_target g α (htarget hy),
      ENNReal.toReal_ofReal (g.chartVolumeDensity_nonneg _ _)]
  · rw [chartVolumeDensityExt_eq_on_target g α (htarget hy)]
    exact ENNReal.ofReal_lt_top

theorem chartVolume_apply (α : M) {s : Set M} (hs : MeasurableSet s) :
    g.chartVolume α s =
      ∫⁻ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  simpa only [mul_one, setLIntegral_one] using g.setLIntegral_chartVolume α hs (fun _ ↦ 1)

/-- Every nonempty open subset of a chart source has strictly positive chart volume. -/
theorem chartVolume_pos_of_isOpen_subset_source (α : M) {s : Set M} (hs : IsOpen s)
    (hsub : s ⊆ (chartAt H α).source) (hne : s.Nonempty) : 0 < g.chartVolume α s := by
  let e := extChartAt I α
  have hsub' : s ⊆ e.source := by simpa only [e, extChartAt_source] using hsub
  have hmeasure : 0 < (Module.finBasis ℝ E).addHaar (e '' s) := by
    rw [e.image_eq_target_inter_inv_preimage hsub']
    apply Measure.measure_pos_of_nonempty_interior
    obtain ⟨z, hz⟩ := hne
    refine Set.Nonempty.of_closure ⟨e z, ?_⟩
    simpa only [inter_comm] using
      (extChartAt_mem_closure_interior (I := I) (x₀ := α)
        (subset_closure (mem_interior_iff_mem_nhds.mpr (hs.mem_nhds hz))) (hsub' hz))
  rw [g.chartVolume_apply α hs.measurableSet]
  have himage : e '' (s ∩ e.source) = e '' s := by rw [inter_eq_left.mpr hsub']
  rw [himage]
  have himage_measurable : MeasurableSet (e '' s) := by
    rw [← himage]
    simpa only [e, inter_comm] using hs.measurableSet_image_extChartAt_source_inter α
  have heq :
      (∫⁻ y in e '' s, ENNReal.ofReal (g.chartVolumeDensity α (e.symm y))
          ∂(Module.finBasis ℝ E).addHaar) =
        ∫⁻ y in e '' s, g.chartVolumeDensityExt α y ∂(Module.finBasis ℝ E).addHaar := by
    apply setLIntegral_congr_fun himage_measurable
    rintro y ⟨z, hz, rfl⟩
    exact (chartVolumeDensityExt_eq_on_target g α (e.map_source (hsub' hz))).symm
  rw [heq, setLIntegral_pos_iff (measurable_chartVolumeDensityExt g α)]
  have hsupport : e '' s ⊆ Function.support (g.chartVolumeDensityExt α) := by
    rintro y ⟨z, hz, rfl⟩
    apply Function.mem_support.mpr
    rw [chartVolumeDensityExt_eq_on_target g α (e.map_source (hsub' hz))]
    have hinv : (extChartAt I α).symm (e z) = z := e.left_inv (hsub' hz)
    exact (ENNReal.ofReal_pos.mpr (g.chartVolumeDensity_pos α (by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I α, hinv]
      exact hsub' hz))).ne'
  rw [inter_eq_right.mpr hsupport]
  exact hmeasure

@[simp] theorem chartVolume_restrict_source (α : M) :
    (g.chartVolume α).restrict (chartAt H α).source = g.chartVolume α := by
  ext s hs
  rw [Measure.restrict_apply hs, g.chartVolume_apply α
    (hs.inter (chartAt H α).open_source.measurableSet), g.chartVolume_apply α hs]
  congr 2
  simp only [extChartAt_source, inter_assoc, inter_self]

theorem chartVolume_finiteAtFilter_nhds (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    (g.chartVolume α).FiniteAtFilter (𝓝 x) := by
  let e := extChartAt I α
  let ρ := fun y ↦ g.chartVolumeDensity α (e.symm y)
  have hxe : x ∈ e.source := by rwa [extChartAt_source]
  have hbound : {y | ρ y < ρ (e x) + 1} ∈ 𝓝[range I] (e x) := by
    rw [← nhdsWithin_extChartAt_target_eq' hxe]
    exact ((continuousOn_chartVolumeDensity_extChartAt_symm g α) (e x)
      (e.map_source hxe)).eventually_lt_const (lt_add_one _)
  let t := {y | ρ y < ρ (e x) + 1} ∩ Metric.ball (e x) 1
  have ht : t ∈ 𝓝[range I] (e x) :=
    Filter.inter_mem hbound (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))
  have hs : e.source ∩ e ⁻¹' t ∈ 𝓝 x :=
    Filter.inter_mem (extChartAt_source_mem_nhds' hxe)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin hxe ht)
  refine ⟨interior (e.source ∩ e ⁻¹' t), interior_mem_nhds.2 hs, ?_⟩
  rw [g.chartVolume_apply α isOpen_interior.measurableSet]
  have himage : e '' (interior (e.source ∩ e ⁻¹' t) ∩ e.source) ⊆ t := by
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    exact (interior_subset hz).2
  refine setLIntegral_lt_top_of_le_nnreal ?_ ⟨(ρ (e x) + 1).toNNReal, fun y hy ↦ ?_⟩
  · exact ((measure_mono (himage.trans inter_subset_right)).trans_lt measure_ball_lt_top).ne
  · exact ENNReal.ofReal_le_ofReal (himage hy).1.le

omit [MeasurableSpace M] [BorelSpace M] in
private theorem ofReal_chartVolumeDensity_eq_mul_abs_det (α β : M) {x : M}
    (hxα : x ∈ (extChartAt I α).source) (hxβ : x ∈ (extChartAt I β).source) :
    ENNReal.ofReal (g.chartVolumeDensity α x) =
      ENNReal.ofReal
          |(fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I)
              ((extChartAt I α) x)).det| *
        ENNReal.ofReal (g.chartVolumeDensity β x) := by
  have hy : extChartAt I α x ∈ ((extChartAt I α).symm ≫ extChartAt I β).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv hxα]
    exact ⟨(extChartAt I α).map_source hxα, hxβ⟩
  have h := g.chartVolumeDensity_symm_apply_changeChart_fderivWithin α β hy
  rw [(extChartAt I α).left_inv hxα] at h
  rw [h, ENNReal.ofReal_mul (abs_nonneg _)]

private theorem setLIntegral_chartVolumeDensity_image_eq (α β : M) {t : Set M}
    (ht : MeasurableSet t)
    (htα : t ⊆ (extChartAt I α).source) (htβ : t ⊆ (extChartAt I β).source) :
    ∫⁻ y in (extChartAt I α) '' t,
        ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y))
          ∂(Module.finBasis ℝ E).addHaar =
      ∫⁻ y in (extChartAt I β) '' t,
        ENNReal.ofReal (g.chartVolumeDensity β ((extChartAt I β).symm y))
          ∂(Module.finBasis ℝ E).addHaar := by
  let A := (extChartAt I α) '' t
  let e := (extChartAt I α).symm ≫ extChartAt I β
  have hA : MeasurableSet A := ht.image_extChartAt α htα
  have hA_target : A ⊆ (extChartAt I α).target :=
    image_mono htα |>.trans (extChartAt I α).image_source_eq_target.subset
  have hA_range : A ⊆ Set.range I := hA_target.trans (extChartAt_target_subset_range α)
  have hA_source : A ⊆ e.source := by
    rintro y ⟨x, hx, rfl⟩
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      (extChartAt I α).left_inv (htα hx)]
    exact ⟨(extChartAt I α).map_source (htα hx), htβ hx⟩
  have himage : e '' A = (extChartAt I β) '' t := by
    simp only [A, image_image]
    refine image_congr fun x hx ↦ ?_
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  have hderiv : ∀ y ∈ A,
      HasFDerivWithinAt e
        (fderivWithin ℝ ((extChartAt I β) ∘ (extChartAt I α).symm) (Set.range I) y) A y := by
    rintro y ⟨x, hx, rfl⟩
    exact (hasFDerivWithinAt_tangentCoordChange (I := I)
      (mem_inter (htα hx) (htβ hx))).mono hA_range
  rw [← himage, lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (Module.finBasis ℝ E).addHaar hA hderiv (e.injOn.mono hA_source)]
  refine setLIntegral_congr_fun hA ?_
  rintro y ⟨x, hx, rfl⟩
  have he_apply : e ((extChartAt I α) x) = (extChartAt I β) x := by
    simp only [e, PartialEquiv.trans_apply, (extChartAt I α).left_inv (htα hx)]
  beta_reduce
  rw [he_apply, (extChartAt I α).left_inv (htα hx), (extChartAt I β).left_inv (htβ hx)]
  exact ofReal_chartVolumeDensity_eq_mul_abs_det g α β (htα hx) (htβ hx)

/-- **Overlap cocycle condition.** The local pseudo-Riemannian volume measures in two preferred
charts agree on their overlap. -/
theorem chartVolume_restrict_overlap (α β : M) :
    (g.chartVolume α).restrict ((extChartAt I α).source ∩ (extChartAt I β).source) =
      (g.chartVolume β).restrict ((extChartAt I α).source ∩ (extChartAt I β).source) := by
  let U := (extChartAt I α).source ∩ (extChartAt I β).source
  have hU : MeasurableSet U :=
    (isOpen_extChartAt_source α).measurableSet.inter (isOpen_extChartAt_source β).measurableSet
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    g.chartVolume_apply α (hs.inter hU), g.chartVolume_apply β (hs.inter hU)]
  have hsα : (s ∩ U) ∩ (extChartAt I α).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_left)
  have hsβ : (s ∩ U) ∩ (extChartAt I β).source = s ∩ U :=
    inter_eq_left.mpr (inter_subset_right.trans inter_subset_right)
  rw [hsα, hsβ]
  exact setLIntegral_chartVolumeDensity_image_eq g α β (hs.inter hU)
    (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_right)

variable [LindelofSpace M]

/-- The local chart volumes `g.chartVolume α` glue to a unique global Borel measure on `M`. -/
theorem existsUnique_restrict_eq_chartVolume :
    ∃! ν : Measure M, ∀ α : M, ν.restrict (chartAt H α).source = g.chartVolume α := by
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x : M ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  simpa only [chartVolume_restrict_source] using
    existsUnique_restrict_eq (μ := g.chartVolume)
      (fun α : M ↦ (chartAt H α).open_source.measurableSet) ht hcover fun α _ β ↦ by
        simpa only [extChartAt_source] using g.chartVolume_restrict_overlap α β

/-- The **pseudo-Riemannian volume measure** `g.volume` on `M`: the unique Borel measure whose
restriction to every chart source `(chartAt H α).source` is `g.chartVolume α`. -/
def volume : Measure M :=
  g.existsUnique_restrict_eq_chartVolume.exists.choose

@[simp] theorem volume_restrict_source (α : M) :
    g.volume.restrict (chartAt H α).source = g.chartVolume α :=
  g.existsUnique_restrict_eq_chartVolume.exists.choose_spec α

theorem eq_volume_iff {ν : Measure M} :
    ν = g.volume ↔ ∀ α : M, ν.restrict (chartAt H α).source = g.chartVolume α :=
  ⟨fun h ↦ h ▸ g.volume_restrict_source, fun h ↦
    g.existsUnique_restrict_eq_chartVolume.unique h g.volume_restrict_source⟩

theorem volume_apply_of_subset {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) :
    g.volume s = g.chartVolume α s := by
  rw [← g.volume_restrict_source α, Measure.restrict_eq_self _ hs]

theorem setLIntegral_volume_of_subset {α : M} {s : Set M}
    (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s) (φ : M → ℝ≥0∞) :
    ∫⁻ x in s, φ x ∂g.volume =
      ∫⁻ y in (extChartAt I α) '' s,
        ENNReal.ofReal (g.chartVolumeDensity α ((extChartAt I α).symm y)) *
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  rw [← Measure.restrict_restrict_of_subset hs, g.volume_restrict_source,
    g.setLIntegral_chartVolume α hs', inter_eq_left.2 (by rwa [extChartAt_source])]

theorem setIntegral_volume_of_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s) (φ : M → F) :
    ∫ x in s, φ x ∂g.volume =
      ∫ y in (extChartAt I α) '' s,
        g.chartVolumeDensity α ((extChartAt I α).symm y) • φ ((extChartAt I α).symm y)
          ∂(Module.finBasis ℝ E).addHaar := by
  rw [← Measure.restrict_restrict_of_subset hs, g.volume_restrict_source,
    g.setIntegral_chartVolume α hs', inter_eq_left.2 (by rwa [extChartAt_source])]

/-- The pseudo-Riemannian volume measure is locally finite (hence finite on compact manifolds). -/
instance isLocallyFiniteMeasure_volume : IsLocallyFiniteMeasure g.volume := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨s, hs, hfin⟩ := g.chartVolume_finiteAtFilter_nhds x (mem_chart_source H x)
  refine ⟨s ∩ (chartAt H x).source, Filter.inter_mem hs (chart_source_mem_nhds H x), ?_⟩
  rw [g.volume_apply_of_subset inter_subset_right]
  exact (measure_mono inter_subset_left).trans_lt hfin

/-- The pseudo-Riemannian volume measure is strictly positive on every nonempty open set. -/
instance isOpenPosMeasure_volume : Measure.IsOpenPosMeasure g.volume where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    let s := U ∩ (chartAt H x).source
    have hpos : 0 < g.volume s := by
      rw [g.volume_apply_of_subset inter_subset_right]
      exact g.chartVolume_pos_of_isOpen_subset_source x (hU.inter (chartAt H x).open_source)
        inter_subset_right ⟨x, hx, mem_chart_source H x⟩
    exact (lt_of_lt_of_le hpos (measure_mono inter_subset_left)).ne'

/-- A continuous function that is strictly positive somewhere has strictly positive lower
Lebesgue integral against `g.volume`. -/
theorem lintegral_volume_pos {f : M → ℝ} (hf : Continuous f) (hpos : ∃ x, 0 < f x) :
    0 < ∫⁻ x, ENNReal.ofReal (f x) ∂g.volume := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  rw [lintegral_pos_iff_support hmeas]
  obtain ⟨x, hx⟩ := hpos
  have hUpos : 0 < g.volume {y | 0 < f y} :=
    (isOpen_lt continuous_const hf).measure_pos g.volume ⟨x, hx⟩
  exact hUpos.trans_le (measure_mono fun y hy ↦ (ENNReal.ofReal_pos.mpr hy).ne')

/-- A continuous nonpositive integrable function with zero integral against `g.volume` vanishes
identically. -/
theorem eq_zero_of_le_zero_of_integral_eq_zero {f : M → ℝ} (hf : Continuous f)
    (hle : ∀ x, f x ≤ 0) (hint : Integrable f g.volume) (hzero : ∫ x, f x ∂g.volume = 0) :
    ∀ x, f x = 0 := by
  intro x
  by_contra hne
  have hneg : 0 < -f x := neg_pos.2 (lt_of_le_of_ne (hle x) hne)
  have hlint : 0 < ∫⁻ y, ENNReal.ofReal (-f y) ∂g.volume :=
    g.lintegral_volume_pos hf.neg ⟨x, hneg⟩
  have hof : ENNReal.ofReal (∫ y, -f y ∂g.volume) = ∫⁻ y, ENNReal.ofReal (-f y) ∂g.volume :=
    ofReal_integral_eq_lintegral_ofReal hint.neg (ae_of_all _ fun y ↦ neg_nonneg.2 (hle y))
  rw [integral_neg, hzero, neg_zero, ENNReal.ofReal_zero] at hof
  exact hlint.ne hof

end VolumeMeasure

/-! ### 5. The boundaryless pseudo-Riemannian divergence theorem -/

section DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem sum_fderiv_chartFlux [I.Boundaryless] (α : M) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X)) {z : E} (hz : z ∈ (extChartAt I α).target) :
    ∑ k, fderiv ℝ ((Module.finBasis ℝ E).chartFlux (g.chartVolumeDensity α) α X k) z
        (Module.finBasis ℝ E k) =
      g.chartVolumeDensity α ((extChartAt I α).symm z) *
        divVec g.leviCivitaConnection X ((extChartAt I α).symm z) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I α).map_target hz
  rw [g.chartVolumeDensity_mul_divVec α (by simpa using hy) ((hX _).mdifferentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [I.range_eq_univ, fderivWithin_univ, chartLocalFrame_def] using
    (Module.finBasis ℝ E).fderivWithin_chartFlux_apply_eq_mvfderiv (g.chartVolumeDensity α) k hz

variable [MeasurableSpace M] [BorelSpace M]

/-- The divergence of a compactly supported `C¹` vector field is integrable against `g.volume`. -/
theorem integrable_divVec [LindelofSpace M] {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (T% X)) (hc : HasCompactSupport (β := E) X) :
    Integrable (divVec g.leviCivitaConnection X) g.volume :=
  (g.contMDiff_divVec (n := 0) (by simp) (by simpa using hX)).continuous
    |>.integrable_of_hasCompactSupport (g.hasCompactSupport_divVec hc)

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private theorem integral_divVec_eq_zero_of_tsupport_subset [I.Boundaryless] [LindelofSpace M]
    (α : M) {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hK : IsCompact (tsupport (α := E) X)) (hKs : tsupport (α := E) X ⊆ (chartAt H α).source) :
    ∫ x, divVec g.leviCivitaConnection X x ∂g.volume = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hKs' : tsupport (α := E) X ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hKc := hK.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
  have himage := ((extChartAt I α).mapsTo.mono_left hKs').image_subset
  have hρ : ContMDiffOn I 𝓘(ℝ) 1 (g.chartVolumeDensity α) (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      (g.contMDiffOn_chartVolumeDensity α).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hflux (k : Fin (Module.finrank ℝ E)) :
      ContDiff ℝ 1 ((Module.finBasis ℝ E).chartFlux (g.chartVolumeDensity α) α X k) := by
    have h := ((Module.finBasis ℝ E).contDiffOn_hasCompactSupport_chartFlux hρ hX.contMDiffOn
      hK hKs k).1
    rwa [I.range_eq_univ, contDiffOn_univ] at h
  have hfluxc (k : Fin (Module.finrank ℝ E)) :
      HasCompactSupport ((Module.finBasis ℝ E).chartFlux (g.chartVolumeDensity α) α X k) :=
    (Module.finBasis ℝ E).hasCompactSupport_chartFlux (g.chartVolumeDensity α) hKc k
  have hint (k : Fin (Module.finrank ℝ E)) :
      Integrable
        (fun z ↦ fderiv ℝ ((Module.finBasis ℝ E).chartFlux (g.chartVolumeDensity α) α X k) z
          (Module.finBasis ℝ E k))
        (Module.finBasis ℝ E).addHaar :=
    ((hflux k).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hfluxc k).fderiv_apply ℝ _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (chartAt H α).source) fun x hx ↦
      g.divVec_eq_zero_of_notMem_tsupport fun h ↦ hx (hKs h),
    g.setIntegral_volume_of_subset subset_rfl (chartAt H α).open_source.measurableSet,
    ← extChartAt_source (I := I), (extChartAt I α).image_source_eq_target]
  simp_rw [smul_eq_mul]
  rw [setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet fun z hz ↦
      (sum_fderiv_chartFlux g α hX hz).symm,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [((Module.finBasis ℝ E).chartFlux_eventuallyEq_zero (g.chartVolumeDensity α) hKc k
        fun h ↦ hz (himage h)).fderiv_eq]
      simp,
    integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_eq_zero fun k _ ↦ integral_apply_eq_zero_of_hasFDerivAt_off_countable
    countable_empty (hflux k).continuous (hfluxc k)
    (fun z _ ↦ ((hflux k).differentiable one_ne_zero z).hasFDerivAt) _

/-- **The pseudo-Riemannian divergence theorem** on a boundaryless manifold: for any compactly
supported `C¹` vector field `X`, `∫ div X ∂g.volume = 0`. -/
theorem integral_divVec_eq_zero [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X))
    (hc : HasCompactSupport (β := E) X) :
    ∫ x, divVec g.leviCivitaConnection X x ∂g.volume = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  set s := hfin.toFinset
  have hmem (i x : M) (hρx : ρ i x ≠ 0) (hXx : X x ≠ 0) : i ∈ s :=
    hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i) hρx, subset_tsupport (α := E) X hXx⟩
  have hsum (x : M) : X x = ∑ i ∈ s, ρ i x • X x := by
    by_cases hx : X x = 0
    · simp [hx]
    · have hs : ρ.finsupport x ⊆ s := fun i hi ↦
        hmem i x (by simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support]
          using hi) hx
      rw [← Finset.sum_smul, ρ.sum_finsupport' x (mem_univ x) hs, one_smul]
  have hY (i : M) : ContMDiff I I.tangent 1 (T% (fun x ↦ ρ i x • X x)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have hK (i : M) : IsCompact (tsupport (α := E) (fun x ↦ ρ i x • X x)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hdiv (x : M) :
      divVec g.leviCivitaConnection X x =
        ∑ i ∈ s, divVec g.leviCivitaConnection (fun x ↦ ρ i x • X x) x := by
    rw [← g.divVec_finsetSum s _ x fun i _ ↦ (hY i x).mdifferentiableAt one_ne_zero]
    exact congrArg (divVec g.leviCivitaConnection · x) (funext hsum)
  rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),
    integral_finsetSum _ fun i _ ↦ g.integrable_divVec (hY i) (hK i)]
  exact Finset.sum_eq_zero fun i _ ↦ integral_divVec_eq_zero_of_tsupport_subset g i (hY i)
    (hK i) ((tsupport_smul_subset_left _ _).trans (hρ i))

/-- **The pseudo-Riemannian divergence theorem on a closed (compact boundaryless) manifold**:
for every `C¹` vector field `X`, `∫ div X ∂g.volume = 0`. -/
theorem integral_divVec_eq_zero_of_compactSpace [I.Boundaryless] [T2Space M] [CompactSpace M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent 1 (T% X)) :
    ∫ x, divVec g.leviCivitaConnection X x ∂g.volume = 0 :=
  g.integral_divVec_eq_zero hX (IsCompact.of_isClosed_subset isCompact_univ
    (isClosed_tsupport (α := E) X) (subset_univ _))

end DivergenceTheorem

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
