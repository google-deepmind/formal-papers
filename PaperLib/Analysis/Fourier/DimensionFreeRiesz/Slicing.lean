/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.DimensionFreeRiesz.Directional

import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Orthogonal Slicing and Dimension-Free $L^p$ Bounds for Directional Hilbert Multipliers

For $1 < p < \infty$, the $1$-dimensional Hilbert transform $H_1 = R_1$ on $L^p(\mathbb{R},
\mathbb{C})$ has finite operator norm $h_p > 0$ depending only on $p$. By equivariance under linear
isometries (`LinearIsometryEquiv`), scale invariance $H_{c y} = H_y$ ($c > 0$), and orthogonal
slicing along $E \simeq \mathbb{R} \times \mathbb{R}^{n - 1}$ (`WithLp 2 (ℝ × E')`), this file
proves that the directional Hilbert transform $H_y$ (`TauCeti.dirHilbertTransform`) satisfies
$\lVert H_y f \rVert_{L^p(E)} \le h_p \lVert f \rVert_{L^p(E)}$ for every finite-dimensional real
inner product space $E$, every direction $y \in E$, and every $f \in L^2(E, \mathbb{C})$, with
constant $h_p > 0$ completely independent of both $\dim_{\mathbb{R}} E$ and $y$.

## Main declarations

* `TauCeti.fourier_compMeasurePreserving_linearIsometry`: equivariance of the $L^2$ Fourier
  transform under a real linear isometry equivalence.
* `TauCeti.rieszTransform_compMeasurePreserving_linearIsometry`: equivariance of `rieszTransform`
  under a real linear isometry equivalence.
* `TauCeti.exists_dimFree_eLpNorm_dirHilbertTransform_le`: dimension-free and direction-free $L^p$
  bound ($1 < p < \infty$, `p : ℝ≥0∞`) for `dirHilbertTransform` across all finite-dimensional real
  inner product spaces $E$ and directions $y \in E$.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory ProbabilityTheory Real Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap

namespace TauCeti

section SlicingAux

/-- Equivariance of the $L^2$ Fourier transform under a real linear isometry equivalence. -/
theorem fourier_compMeasurePreserving_linearIsometry
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Φ : E₁ ≃ₗᵢ[ℝ] E₂) (f : Lp F 2 (volume : Measure E₂)) :
    𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving f) =
      Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 f) := by
  let L₁ : Lp F 2 (volume : Measure E₂) →L[ℂ] Lp F 2 (volume : Measure E₁) :=
    (FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure E₁))).comp
      (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) Φ Φ.measurePreserving).toContinuousLinearMap
  let L₂ : Lp F 2 (volume : Measure E₂) →L[ℂ] Lp F 2 (volume : Measure E₁) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) Φ Φ.measurePreserving).toContinuousLinearMap.comp
      (FourierTransform.fourierCLM ℂ (Lp F 2 (volume : Measure E₂)))
  change L₁ f = L₂ f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E₂) (F := F) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  let ψ : 𝓢(E₁, F) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Φ.toContinuousLinearEquiv φ
  have hψ_toLp : Lp.compMeasurePreserving Φ Φ.measurePreserving (φ.toLp 2 volume) =
      ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) Φ.measurePreserving,
      Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume),
      ψ.coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  change 𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving (φ.toLp 2 volume)) =
    Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 (φ.toLp 2 volume))
  rw [hψ_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 ψ).coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume,
    Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) Φ.measurePreserving,
    Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume)]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, Function.comp_apply, SchwartzMap.fourier_coe]
  exact Real.fourier_comp_linearIsometry Φ φ ξ

/-- Equivariance of `rieszTransform` under a real linear isometry equivalence. -/
theorem rieszTransform_compMeasurePreserving_linearIsometry
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Φ : E₁ ≃ₗᵢ[ℝ] E₂) (v : E₁) (f : Lp F 2 (volume : Measure E₂)) :
    rieszTransform F v (Lp.compMeasurePreserving Φ Φ.measurePreserving f) =
      Lp.compMeasurePreserving Φ Φ.measurePreserving (rieszTransform F (Φ v) f) := by
  apply (Lp.fourierTransformₗᵢ E₁ F).injective
  have hLHS : 𝓕 (rieszTransform F v (Lp.compMeasurePreserving Φ Φ.measurePreserving f)) =
      (rieszSymbolLp v •
        Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 f) : Lp F 2 (volume : Measure E₁)) := by
    rw [fourier_rieszTransform, fourier_compMeasurePreserving_linearIsometry]
  have hRHS : 𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving (rieszTransform F (Φ v) f)) =
      Lp.compMeasurePreserving Φ Φ.measurePreserving
        (rieszSymbolLp (Φ v) • 𝓕 f : Lp F 2 (volume : Measure E₂)) := by
    rw [fourier_compMeasurePreserving_linearIsometry, fourier_rieszTransform]
  change 𝓕 (rieszTransform F v (Lp.compMeasurePreserving Φ Φ.measurePreserving f)) =
    𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving (rieszTransform F (Φ v) f))
  rw [hLHS, hRHS]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp v)
      (Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 f)),
    coeFn_rieszSymbolLp v,
    Lp.coeFn_compMeasurePreserving (𝓕 f) Φ.measurePreserving,
    Lp.coeFn_compMeasurePreserving
      (rieszSymbolLp (Φ v) • 𝓕 f : Lp F 2 (volume : Measure E₂)) Φ.measurePreserving,
    Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp (Φ v)) (𝓕 f)),
    Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_rieszSymbolLp (Φ v))] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  have h₆' : (rieszSymbolLp (Φ v) : E₂ → ℂ) (Φ ξ) = rieszSymbol (Φ v) (Φ ξ) := h₆
  rw [h₁, h₄, Pi.smul_apply', h₂, h₃, Function.comp_apply, h₅, Function.comp_apply,
    Pi.smul_apply', h₆', rieszSymbol_apply, rieszSymbol_apply, Φ.inner_map_map, Φ.norm_map]

/-- Equivariance of `dirHilbertTransform` under a real linear isometry equivalence. -/
private theorem dirHilbertTransform_compMeasurePreserving_linearIsometry
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (Φ : E₁ ≃ₗᵢ[ℝ] E₂) (y : E₁) (f : Lp ℂ 2 (volume : Measure E₂)) :
    dirHilbertTransform ℂ y (Lp.compMeasurePreserving Φ Φ.measurePreserving f) =
      Lp.compMeasurePreserving Φ Φ.measurePreserving (dirHilbertTransform ℂ (Φ y) f) := by
  apply (Lp.fourierTransformₗᵢ E₁ ℂ).injective
  have hLHS : 𝓕 (dirHilbertTransform ℂ y (Lp.compMeasurePreserving Φ Φ.measurePreserving f)) =
      (dirHilbertSymbolLp y •
        Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 f) : Lp ℂ 2 (volume : Measure E₁)) := by
    rw [fourier_dirHilbertTransform, fourier_compMeasurePreserving_linearIsometry]
  have hRHS : 𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving (dirHilbertTransform ℂ (Φ y) f)) =
      Lp.compMeasurePreserving Φ Φ.measurePreserving
        (dirHilbertSymbolLp (Φ y) • 𝓕 f : Lp ℂ 2 (volume : Measure E₂)) := by
    rw [fourier_compMeasurePreserving_linearIsometry, fourier_dirHilbertTransform]
  change 𝓕 (dirHilbertTransform ℂ y (Lp.compMeasurePreserving Φ Φ.measurePreserving f)) =
    𝓕 (Lp.compMeasurePreserving Φ Φ.measurePreserving (dirHilbertTransform ℂ (Φ y) f))
  rw [hLHS, hRHS]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (dirHilbertSymbolLp y)
      (Lp.compMeasurePreserving Φ Φ.measurePreserving (𝓕 f)),
    coeFn_dirHilbertSymbolLp y,
    Lp.coeFn_compMeasurePreserving (𝓕 f) Φ.measurePreserving,
    Lp.coeFn_compMeasurePreserving
      (dirHilbertSymbolLp (Φ y) • 𝓕 f : Lp ℂ 2 (volume : Measure E₂)) Φ.measurePreserving,
    Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) (dirHilbertSymbolLp (Φ y)) (𝓕 f)),
    Φ.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_dirHilbertSymbolLp (Φ y))] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  have h₆' : (dirHilbertSymbolLp (Φ y) : E₂ → ℂ) (Φ ξ) = dirHilbertSymbol (Φ y) (Φ ξ) := h₆
  rw [h₁, h₄, Pi.smul_apply', h₂, h₃, Function.comp_apply, h₅, Function.comp_apply,
    Pi.smul_apply', h₆', dirHilbertSymbol_def, dirHilbertSymbol_def, Φ.inner_map_map]

/-- Tensor product of two $L^2$ functions on `WithLp 2 (ℝ × E')`. -/
private def prodTensorL2 {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure E')) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
  (show MemLp (fun w : WithLp 2 (ℝ × E') ↦ u w.ofLp.1 * v w.ofLp.2) 2 volume by
    have hprod : MemLp (fun z : ℝ × E' ↦ u z.1 * v z.2) 2
        ((volume : Measure ℝ).prod (volume : Measure E')) := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by positivity)]
      change eLpNorm (fun z : ℝ × E' ↦ u z.1 • v z.2) 2 _ < ∞
      rw [TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)]
      exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top u) (Lp.eLpNorm_lt_top v)
    exact hprod.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ E')).toLp _

private theorem coeFn_prodTensorL2 {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure E')) :
    (prodTensorL2 u v : WithLp 2 (ℝ × E') → ℂ) =ᵐ[volume]
      fun w : WithLp 2 (ℝ × E') ↦ u w.ofLp.1 * v w.ofLp.2 :=
  MemLp.coeFn_toLp _

private theorem norm_prodTensorL2_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure E')) :
    ‖prodTensorL2 u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (Lp.eLpNorm_ne_top v)) ?_
  rw [eLpNorm_congr_ae (coeFn_prodTensorL2 u v)]
  have hsm : AEStronglyMeasurable (fun z : ℝ × E' ↦ u z.1 * v z.2)
      ((volume : Measure ℝ).prod (volume : Measure E')) :=
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd
  have heq : eLpNorm (fun w : WithLp 2 (ℝ × E') ↦ u w.ofLp.1 * v w.ofLp.2) 2 volume =
      eLpNorm (fun z : ℝ × E' ↦ u z.1 • v z.2) 2
        ((volume : Measure ℝ).prod (volume : Measure E')) :=
    eLpNorm_comp_measurePreserving hsm (WithLp.volume_preserving_ofLp ℝ E')
  rw [heq, TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)]

/-- Continuous linear map `u ↦ prodTensorL2 u v` for fixed `v ∈ L²(E')`. -/
private def prodTensorL2LeftCLM {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (v : Lp ℂ 2 (volume : Measure E')) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ prodTensorL2 u v
      map_add' := fun u₁ u₂ ↦ by
        have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
        apply Lp.ext
        filter_upwards [coeFn_prodTensorL2 (u₁ + u₂) v,
          Lp.coeFn_add (prodTensorL2 u₁ v) (prodTensorL2 u₂ v),
          coeFn_prodTensorL2 u₁ v, coeFn_prodTensorL2 u₂ v,
          qfst.ae_eq_comp (Lp.coeFn_add u₁ u₂)] with w h₁ h₂ h₃ h₄ h₅
        have h₅' : (u₁ + u₂ : Lp ℂ 2 (volume : Measure ℝ)) w.ofLp.1 =
            u₁ w.ofLp.1 + u₂ w.ofLp.1 := h₅
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅', add_mul]
      map_smul' := fun c u ↦ by
        have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
        apply Lp.ext
        filter_upwards [coeFn_prodTensorL2 (c • u) v,
          Lp.coeFn_smul c (prodTensorL2 u v),
          coeFn_prodTensorL2 u v,
          qfst.ae_eq_comp (Lp.coeFn_smul c u)] with w h₁ h₂ h₃ h₄
        have h₄' : (c • u : Lp ℂ 2 (volume : Measure ℝ)) w.ofLp.1 = c * u w.ofLp.1 := h₄
        change (prodTensorL2 (c • u) v : WithLp 2 (ℝ × E') → ℂ) w =
          (c • prodTensorL2 u v : Lp ℂ 2 _) w
        rw [h₁, h₂, Pi.smul_apply, h₃, h₄', smul_eq_mul, mul_assoc] }
    ‖v‖ (fun u ↦ by rw [mul_comm]; exact norm_prodTensorL2_le u v)

/-- Continuous linear map `v ↦ prodTensorL2 u v` for fixed `u ∈ L²(ℝ)`. -/
private def prodTensorL2RightCLM {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure E') →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ prodTensorL2 u v
      map_add' := fun v₁ v₂ ↦ by
        have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
        apply Lp.ext
        filter_upwards [coeFn_prodTensorL2 u (v₁ + v₂),
          Lp.coeFn_add (prodTensorL2 u v₁) (prodTensorL2 u v₂),
          coeFn_prodTensorL2 u v₁, coeFn_prodTensorL2 u v₂,
          qsnd.ae_eq_comp (Lp.coeFn_add v₁ v₂)] with w h₁ h₂ h₃ h₄ h₅
        have h₅' : (v₁ + v₂ : Lp ℂ 2 (volume : Measure E')) w.ofLp.2 =
            v₁ w.ofLp.2 + v₂ w.ofLp.2 := h₅
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅', mul_add]
      map_smul' := fun c v ↦ by
        have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
        apply Lp.ext
        filter_upwards [coeFn_prodTensorL2 u (c • v),
          Lp.coeFn_smul c (prodTensorL2 u v),
          coeFn_prodTensorL2 u v,
          qsnd.ae_eq_comp (Lp.coeFn_smul c v)] with w h₁ h₂ h₃ h₄
        have h₄' : (c • v : Lp ℂ 2 (volume : Measure E')) w.ofLp.2 = c * v w.ofLp.2 := h₄
        change (prodTensorL2 u (c • v) : WithLp 2 (ℝ × E') → ℂ) w =
          (c • prodTensorL2 u v : Lp ℂ 2 _) w
        rw [h₁, h₂, Pi.smul_apply, h₃, h₄', smul_eq_mul, mul_left_comm] }
    ‖u‖ (fun v ↦ norm_prodTensorL2_le u v)

/-- The $L^2$ Fourier transform of `prodTensorL2 u v` is `prodTensorL2 (𝓕 u) (𝓕 v)`. -/
private theorem fourier_prodTensorL2 {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure E')) :
    𝓕 (prodTensorL2 u v) = prodTensorL2 (𝓕 u) (𝓕 v) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))))).comp
      (prodTensorL2LeftCLM v)
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
    (prodTensorL2LeftCLM (𝓕 v)).comp
      (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))
  change L₁ u = L₂ u
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  let R₁ : Lp ℂ 2 (volume : Measure E') →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))))).comp
      (prodTensorL2RightCLM (φ.toLp 2 volume))
  let R₂ : Lp ℂ 2 (volume : Measure E') →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E'))) :=
    (prodTensorL2RightCLM (𝓕 (φ.toLp 2 volume))).comp
      (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure E')))
  change R₁ v = R₂ v
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E') (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) v
    (isClosed_eq R₁.continuous R₂.continuous) fun ψ ↦ ?_
  change 𝓕 (prodTensorL2 (φ.toLp 2 volume) (ψ.toLp 2 volume)) =
    prodTensorL2 (𝓕 (φ.toLp 2 volume)) (𝓕 (ψ.toLp 2 volume))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  let F_raw : WithLp 2 (ℝ × E') → ℂ := fun w ↦ φ w.ofLp.1 * ψ w.ofLp.2
  have hF_int : Integrable F_raw volume := by
    have hprod : Integrable (fun z : ℝ × E' ↦ φ z.1 * ψ z.2)
        ((volume : Measure ℝ).prod (volume : Measure E')) :=
      (φ.integrable (μ := volume)).mul_prod (ψ.integrable (μ := volume))
    exact (WithLp.volume_preserving_ofLp ℝ E').integrable_comp_of_integrable hprod
  have hF_mem2 : MemLp F_raw 2 volume := by
    have hprod : MemLp (fun z : ℝ × E' ↦ φ z.1 * ψ z.2) 2
        ((volume : Measure ℝ).prod (volume : Measure E')) := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by positivity)]
      change eLpNorm (fun z : ℝ × E' ↦ φ z.1 • ψ z.2) 2 _ < ∞
      rw [TauCeti.eLpNorm_prod_smul φ.continuous.aestronglyMeasurable
        ψ.continuous.aestronglyMeasurable]
      exact ENNReal.mul_lt_top (φ.memLp 2 (by positivity) volume).eLpNorm_lt_top
        (ψ.memLp 2 (by positivity) volume).eLpNorm_lt_top
    exact hprod.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ E')
  have hF_toLp : prodTensorL2 (φ.toLp 2 volume) (ψ.toLp 2 volume) = hF_mem2.toLp F_raw := by
    apply Lp.ext
    have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
    have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
    filter_upwards [coeFn_prodTensorL2 (φ.toLp 2 volume) (ψ.toLp 2 volume),
      hF_mem2.coeFn_toLp,
      qfst.ae_eq_comp (φ.coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume),
      qsnd.ae_eq_comp (ψ.coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume)] with w h₁ h₂ h₃ h₄
    have h₃' : (φ.toLp 2 volume : ℝ → ℂ) w.ofLp.1 = φ w.ofLp.1 := h₃
    have h₄' : (ψ.toLp 2 volume : E' → ℂ) w.ofLp.2 = ψ w.ofLp.2 := h₄
    rw [h₁, h₂, h₃', h₄']
  rw [hF_toLp]
  have hF_four : ∀ ζ : WithLp 2 (ℝ × E'), 𝓕 F_raw ζ = (𝓕 φ) ζ.ofLp.1 * (𝓕 ψ) ζ.ofLp.2 := by
    intro ζ
    rw [Real.fourier_eq]
    have hcov := (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ E').symm.integral_comp'
      (g := fun v : WithLp 2 (ℝ × E') ↦ 𝐞 (-⟪v, ζ⟫_ℝ) • F_raw v)
    rw [← hcov, Measure.volume_eq_prod]
    simp only [MeasurableEquiv.symm_symm]
    have hsplit :
        (fun z : ℝ × E' ↦ 𝐞 (-⟪MeasurableEquiv.toLp 2 (ℝ × E') z, ζ⟫_ℝ) •
          F_raw (MeasurableEquiv.toLp 2 (ℝ × E') z)) =
        fun z : ℝ × E' ↦
          (𝐞 (-⟪z.1, ζ.ofLp.1⟫_ℝ) • φ z.1) * (𝐞 (-⟪z.2, ζ.ofLp.2⟫_ℝ) • ψ z.2) := by
      ext z
      simp only [MeasurableEquiv.toLp_apply, F_raw]
      rw [WithLp.prod_inner_apply, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
        Circle.smul_def, Circle.smul_def, Circle.coe_mul]
      ring
    rw [hsplit, integral_prod_mul (f := fun t : ℝ ↦ 𝐞 (-⟪t, ζ.ofLp.1⟫_ℝ) • φ t)
      (g := fun x' : E' ↦ 𝐞 (-⟪x', ζ.ofLp.2⟫_ℝ) • ψ x'),
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  apply Lp.ext
  have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
  have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
  filter_upwards [hF_int.coeFn_fourier_toLp hF_mem2,
    coeFn_prodTensorL2 ((𝓕 φ).toLp 2 volume) ((𝓕 ψ).toLp 2 volume),
    qfst.ae_eq_comp ((𝓕 φ).coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume),
    qsnd.ae_eq_comp ((𝓕 ψ).coeFn_toLp (by positivity : (2 : ℝ≥0∞) ≠ 0) volume)] with ζ h₁ h₂ h₃ h₄
  have h₃' : ((𝓕 φ).toLp 2 volume : ℝ → ℂ) ζ.ofLp.1 = (𝓕 φ) ζ.ofLp.1 := h₃
  have h₄' : ((𝓕 ψ).toLp 2 volume : E' → ℂ) ζ.ofLp.2 = (𝓕 ψ) ζ.ofLp.2 := h₄
  rw [h₁, hF_four ζ, h₂, h₃', h₄']

/-- In direction `(1, 0)` on `WithLp 2 (ℝ × E')`, `dirHilbertTransform` acts on tensor products as
`rieszTransform ℂ (1 : ℝ)` on the first factor. -/
private theorem dirHilbertTransform_prodTensorL2 {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (u : Lp ℂ 2 (volume : Measure ℝ)) (v : Lp ℂ 2 (volume : Measure E')) :
    dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) (prodTensorL2 u v) =
      prodTensorL2 (rieszTransform ℂ (1 : ℝ) u) v := by
  apply (Lp.fourierTransformₗᵢ (WithLp 2 (ℝ × E')) ℂ).injective
  change 𝓕 (dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) (prodTensorL2 u v)) =
    𝓕 (prodTensorL2 (rieszTransform ℂ (1 : ℝ) u) v)
  rw [fourier_dirHilbertTransform, fourier_prodTensorL2, fourier_prodTensorL2,
    fourier_rieszTransform]
  apply Lp.ext
  let e₁₀ : WithLp 2 (ℝ × E') := WithLp.toLp 2 ((1 : ℝ), (0 : E'))
  have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (dirHilbertSymbolLp e₁₀) (prodTensorL2 (𝓕 u) (𝓕 v)),
    coeFn_dirHilbertSymbolLp e₁₀,
    coeFn_prodTensorL2 (𝓕 u) (𝓕 v),
    coeFn_prodTensorL2 (rieszSymbolLp (1 : ℝ) • 𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) (𝓕 v),
    qfst.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) (rieszSymbolLp (1 : ℝ)) (𝓕 u)),
    qfst.ae_eq_comp (coeFn_rieszSymbolLp (1 : ℝ))] with ζ h₁ h₂ h₃ h₄ h₅ h₆
  have h₅' : (rieszSymbolLp (1 : ℝ) • 𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ζ.ofLp.1 =
      (rieszSymbolLp (1 : ℝ) : ℝ → ℂ) ζ.ofLp.1 * (𝓕 u) ζ.ofLp.1 := h₅
  have h₆' : (rieszSymbolLp (1 : ℝ) : ℝ → ℂ) ζ.ofLp.1 = rieszSymbol (1 : ℝ) ζ.ofLp.1 := h₆
  rw [h₁, h₄, Pi.smul_apply', h₂, h₃, h₅', h₆', smul_eq_mul, mul_assoc]
  congr 1
  rw [← dirHilbertSymbol_real_one, dirHilbertSymbol_def, dirHilbertSymbol_def,
    WithLp.prod_inner_apply]
  simp [e₁₀]

/-- Convergence in `eLpNorm` of differences implies convergence of `eLpNorm`s when `1 ≤ p`. -/
private theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {g_seq : ℕ → α → ℂ} {g : α → ℂ}
    (hg_fin : eLpNorm g p μ ≠ ∞)
    (hdiff : Tendsto (fun k : ℕ ↦ eLpNorm (g_seq k - g) p μ) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ eLpNorm (g_seq k) p μ) atTop (𝓝 (eLpNorm g p μ)) := by
  refine (ENNReal.tendsto_nhds hg_fin).mpr fun ε hε ↦ ?_
  filter_upwards [hdiff.eventually (gt_mem_nhds hε)] with k hk
  constructor
  · have htri : eLpNorm g p μ ≤ eLpNorm (g_seq k) p μ + eLpNorm (g_seq k - g) p μ := by
      have hsub : g = g_seq k - (g_seq k - g) := (sub_sub_cancel (g_seq k) g).symm
      conv_lhs => rw [hsub]
      exact eLpNorm_sub_le hp1
    exact tsub_le_iff_right.mpr (htri.trans (add_le_add_right hk.le _))
  · have htri : eLpNorm (g_seq k) p μ ≤ eLpNorm g p μ + eLpNorm (g_seq k - g) p μ := by
      have hadd : g_seq k = g + (g_seq k - g) := (add_sub_cancel g (g_seq k)).symm
      conv_lhs => rw [hadd]
      exact eLpNorm_add_le hp1
    exact htri.trans (add_le_add_right hk.le _)

/-- Box-supported product-tensor indicator generators on `WithLp 2 (ℝ × E')` inside
`[-R, R] × B(0, R)`. -/
private def prodBoxGenSet (E' : Type*) [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] (R : ℝ) :
    Set (Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E')))) :=
  {g | ∃ (A : Set ℝ) (hA : MeasurableSet A) (hA_sub : A ⊆ Icc (-R) R)
         (B : Set E') (hB : MeasurableSet B) (hB_sub : B ⊆ Metric.ball (0 : E') R),
    g = prodTensorL2
      (indicatorConstLp 2 hA
        ((measure_mono hA_sub).trans_lt (by simp : (volume : Measure ℝ) (Icc (-R) R) < ∞)).ne 1)
      (indicatorConstLp 2 hB
        ((measure_mono hB_sub).trans_lt (MeasureTheory.measure_ball_lt_top (x := (0 : E'))
          (r := R))).ne 1)}

/-- Support and slicing $L^p$ bound on the $\mathbb{C}$-linear span of `prodBoxGenSet E' R`. -/
private theorem eLpNorm_dirHilbertTransform_fst_mem_span_box {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} {C : ℝ≥0}
    (h1D : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform ℂ (1 : ℝ) g) p volume ≤ C * eLpNorm g p volume)
    (R : ℝ)
    {φ : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E')))}
    (hφ : φ ∈ Submodule.span ℂ (prodBoxGenSet E' R)) :
    let W := WithLp 2 (ℝ × E')
    let Q : Set W := WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Metric.ball (0 : E') R)
    (∀ᵐ w ∂(volume : Measure W), w ∉ Q → φ w = 0) ∧
      eLpNorm (dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) φ : W → ℂ) p volume ≤
        C * eLpNorm (φ : W → ℂ) p volume := by
  let W := WithLp 2 (ℝ × E')
  let A_box : Set ℝ := Icc (-R) R
  let B_box : Set E' := Metric.ball (0 : E') R
  let Q : Set W := WithLp.ofLp ⁻¹' (A_box ×ˢ B_box)
  let e₁₀ : W := WithLp.toLp 2 ((1 : ℝ), (0 : E'))
  let H₀ : Lp ℂ 2 (volume : Measure W) →L[ℂ] Lp ℂ 2 (volume : Measure W) :=
    dirHilbertTransform ℂ e₁₀
  have hA_fin : (volume : Measure ℝ) A_box < ∞ := by simp [A_box]
  have hB_fin : (volume : Measure E') B_box < ∞ := MeasureTheory.measure_ball_lt_top
  obtain ⟨s, c_fn, g_fn, hg_mem, rfl⟩ :
      ∃ (ι : ℕ) (c_fn : Fin ι → ℂ) (g_fn : Fin ι → Lp ℂ 2 (volume : Measure W)),
        (∀ k, g_fn k ∈ prodBoxGenSet E' R) ∧ ∑ k : Fin ι, c_fn k • g_fn k = φ := by
    refine Submodule.span_induction (p := fun x _ ↦
      ∃ (ι : ℕ) (c_fn : Fin ι → ℂ) (g_fn : Fin ι → Lp ℂ 2 (volume : Measure W)),
        (∀ k, g_fn k ∈ prodBoxGenSet E' R) ∧ ∑ k : Fin ι, c_fn k • g_fn k = x) ?_ ?_ ?_ ?_ hφ
    · intro x hx
      exact ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ hx, by simp⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
    · rintro x y - - ⟨m₁, c₁, g₁, hg₁, rfl⟩ ⟨m₂, c₂, g₂, hg₂, rfl⟩
      refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append g₁ g₂, fun k ↦ ?_, ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa using hg₁ i
        · simpa using hg₂ j
      · rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right]
    · rintro a x - ⟨m, c₁, g₁, hg₁, rfl⟩
      refine ⟨m, fun k ↦ a * c₁ k, g₁, hg₁, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul]
  choose A hA hA_sub B hB hB_sub hg_eq using hg_mem
  let u_k : Fin s → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦
    indicatorConstLp 2 (hA k) ((measure_mono (hA_sub k)).trans_lt hA_fin).ne 1
  let v_k : Fin s → Lp ℂ 2 (volume : Measure E') := fun k ↦
    indicatorConstLp 2 (hB k) ((measure_mono (hB_sub k)).trans_lt hB_fin).ne 1
  have hu_ae : ∀ k : Fin s, (u_k k : ℝ → ℂ) =ᵐ[volume] (A k).indicator (fun _ ↦ (1 : ℂ)) :=
    fun k ↦ indicatorConstLp_coeFn
  have hv_ae : ∀ k : Fin s, (v_k k : E' → ℂ) =ᵐ[volume] (B k).indicator (fun _ ↦ (1 : ℂ)) :=
    fun k ↦ indicatorConstLp_coeFn
  have hg_uv : ∀ k : Fin s, g_fn k = prodTensorL2 (u_k k) (v_k k) := hg_eq
  have hsupp : ∀ᵐ w ∂(volume : Measure W),
      w ∉ Q → (∑ k : Fin s, c_fn k • g_fn k : Lp ℂ 2 (volume : Measure W)) w = 0 := by
    have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
    have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin s ↦ c_fn k • g_fn k),
      ae_all_iff.mpr fun k : Fin s ↦ Lp.coeFn_smul (c_fn k) (g_fn k),
      ae_all_iff.mpr fun k : Fin s ↦ coeFn_prodTensorL2 (u_k k) (v_k k),
      ae_all_iff.mpr fun k : Fin s ↦ qfst.ae_eq_comp (hu_ae k),
      ae_all_iff.mpr fun k : Fin s ↦ qsnd.ae_eq_comp (hv_ae k)]
      with w hsum hsm hten hu hv hwQ
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hsm k, Pi.smul_apply, hg_uv k, hten k]
    have hnotAB : w.ofLp.1 ∉ A k ∨ w.ofLp.2 ∉ B k := by
      by_contra! hmem
      exact hwQ ⟨hA_sub k hmem.1, hB_sub k hmem.2⟩
    rcases hnotAB with h1 | h2
    · have huw : u_k k w.ofLp.1 = (A k).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.1 := hu k
      rw [huw, indicator_of_notMem h1, zero_mul, smul_zero]
    · have hvw : v_k k w.ofLp.2 = (B k).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.2 := hv k
      rw [hvw, indicator_of_notMem h2, mul_zero, smul_zero]
  refine ⟨hsupp, ?_⟩
  have hH₀_eq : H₀ (∑ k : Fin s, c_fn k • g_fn k) =
      ∑ k : Fin s, c_fn k • prodTensorL2 (rieszTransform ℂ (1 : ℝ) (u_k k)) (v_k k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hg_uv k, dirHilbertTransform_prodTensorL2]
  change eLpNorm (H₀ (∑ k : Fin s, c_fn k • g_fn k) : W → ℂ) p volume ≤ _
  rw [hH₀_eq]
  let Φ_in : ℝ × E' → ℂ := fun z ↦
    ∑ k : Fin s, c_fn k * ((A k).indicator (fun _ ↦ (1 : ℂ)) z.1 *
      (B k).indicator (fun _ ↦ (1 : ℂ)) z.2)
  let Φ_out : ℝ × E' → ℂ := fun z ↦
    ∑ k : Fin s, c_fn k * (rieszTransform ℂ (1 : ℝ) (u_k k) z.1 *
      (B k).indicator (fun _ ↦ (1 : ℂ)) z.2)
  have hΦ_in_meas :
      AEStronglyMeasurable Φ_in ((volume : Measure ℝ).prod (volume : Measure E')) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    exact aestronglyMeasurable_const.mul
      (((aestronglyMeasurable_const.indicator (hA k)).comp_fst).mul
        ((aestronglyMeasurable_const.indicator (hB k)).comp_snd))
  have hΦ_out_meas :
      AEStronglyMeasurable Φ_out ((volume : Measure ℝ).prod (volume : Measure E')) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    exact aestronglyMeasurable_const.mul
      (((Lp.aestronglyMeasurable _).comp_fst).mul
        ((aestronglyMeasurable_const.indicator (hB k)).comp_snd))
  have hae_in : (∑ k : Fin s, c_fn k • g_fn k : Lp ℂ 2 (volume : Measure W)) =ᵐ[volume]
      Φ_in ∘ (@WithLp.ofLp 2 (ℝ × E')) := by
    have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
    have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin s ↦ c_fn k • g_fn k),
      ae_all_iff.mpr fun k : Fin s ↦ Lp.coeFn_smul (c_fn k) (g_fn k),
      ae_all_iff.mpr fun k : Fin s ↦ coeFn_prodTensorL2 (u_k k) (v_k k),
      ae_all_iff.mpr fun k : Fin s ↦ qfst.ae_eq_comp (hu_ae k),
      ae_all_iff.mpr fun k : Fin s ↦ qsnd.ae_eq_comp (hv_ae k)]
      with w hsum hsm hten hu hv
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsm k, Pi.smul_apply, hg_uv k, hten k, smul_eq_mul]
    have huw : u_k k w.ofLp.1 = (A k).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.1 := hu k
    have hvw : v_k k w.ofLp.2 = (B k).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.2 := hv k
    rw [huw, hvw]
  have hae_out : (∑ k : Fin s,
        c_fn k • prodTensorL2 (rieszTransform ℂ (1 : ℝ) (u_k k)) (v_k k) :
        Lp ℂ 2 (volume : Measure W)) =ᵐ[volume]
      Φ_out ∘ (@WithLp.ofLp 2 (ℝ × E')) := by
    have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin s ↦
        c_fn k • prodTensorL2 (rieszTransform ℂ (1 : ℝ) (u_k k)) (v_k k)),
      ae_all_iff.mpr fun k : Fin s ↦ Lp.coeFn_smul (c_fn k)
        (prodTensorL2 (rieszTransform ℂ (1 : ℝ) (u_k k)) (v_k k)),
      ae_all_iff.mpr fun k : Fin s ↦
        coeFn_prodTensorL2 (rieszTransform ℂ (1 : ℝ) (u_k k)) (v_k k),
      ae_all_iff.mpr fun k : Fin s ↦ qsnd.ae_eq_comp (hv_ae k)]
      with w hsum hsm hten hv
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsm k, Pi.smul_apply, hten k, smul_eq_mul]
    have hvw : v_k k w.ofLp.2 = (B k).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.2 := hv k
    rw [hvw]
  have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (ℝ × E')) volume
      ((volume : Measure ℝ).prod (volume : Measure E')) := by
    simpa [Measure.volume_eq_prod] using WithLp.volume_preserving_ofLp ℝ E'
  rw [eLpNorm_congr_ae hae_out, eLpNorm_congr_ae hae_in,
    eLpNorm_comp_measurePreserving hΦ_out_meas hmp_ofLp,
    eLpNorm_comp_measurePreserving hΦ_in_meas hmp_ofLp]
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure E'))
    (ν := (volume : Measure ℝ))
  rw [← eLpNorm_comp_measurePreserving hΦ_out_meas hswap,
    ← eLpNorm_comp_measurePreserving hΦ_in_meas hswap,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hΦ_out_meas.comp_measurePreserving hswap),
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hΦ_in_meas.comp_measurePreserving hswap)]
  have hslice : ∀ x' : E',
      eLpNorm (fun t : ℝ ↦ Φ_out (t, x')) p volume ≤
        C * eLpNorm (fun t : ℝ ↦ Φ_in (t, x')) p volume := by
    intro x'
    let g_slice : Lp ℂ 2 (volume : Measure ℝ) :=
      ∑ k : Fin s, (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x') • u_k k
    have hg_in : (g_slice : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ Φ_in (t, x') := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin s ↦
          (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x') • u_k k),
        ae_all_iff.mpr fun k : Fin s ↦
          Lp.coeFn_smul (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x') (u_k k),
        ae_all_iff.mpr hu_ae]
        with t hsum hsm hu
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsm k, Pi.smul_apply, hu k, smul_eq_mul]
      ring
    have hg_out : (rieszTransform ℂ (1 : ℝ) g_slice : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦ Φ_out (t, x') := by
      have hlin : rieszTransform ℂ (1 : ℝ) g_slice =
          ∑ k : Fin s, (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x') •
            rieszTransform ℂ (1 : ℝ) (u_k k) := by
        simp only [g_slice, map_sum, map_smul]
      rw [hlin]
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin s ↦
          (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x') •
            rieszTransform ℂ (1 : ℝ) (u_k k)),
        ae_all_iff.mpr fun k : Fin s ↦
          Lp.coeFn_smul (c_fn k * (B k).indicator (fun _ ↦ (1 : ℂ)) x')
            (rieszTransform ℂ (1 : ℝ) (u_k k))] with t hsum hsm
      rw [hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsm k, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← eLpNorm_congr_ae hg_out, ← eLpNorm_congr_ae hg_in]
    exact h1D g_slice
  have hout_sec_meas : AEStronglyMeasurable
      (fun x' : E' ↦ eLpNorm (fun t : ℝ ↦ (Φ_out ∘ Prod.swap) (x', t)) p volume) volume :=
    (hΦ_out_meas.comp_measurePreserving hswap).eLpNorm_prod_right
  have hin_sec_meas : AEStronglyMeasurable
      (fun x' : E' ↦ eLpNorm (fun t : ℝ ↦ (Φ_in ∘ Prod.swap) (x', t)) p volume) volume :=
    (hΦ_in_meas.comp_measurePreserving hswap).eLpNorm_prod_right
  calc eLpNorm (fun x' : E' ↦ eLpNorm (fun t : ℝ ↦ (Φ_out ∘ Prod.swap) (x', t)) p volume)
        p volume
      ≤ eLpNorm (fun x' : E' ↦
          (C : ℝ≥0∞) * eLpNorm (fun t : ℝ ↦ (Φ_in ∘ Prod.swap) (x', t)) p volume)
          p volume :=
        eLpNorm_mono_eNorm hout_sec_meas fun x' ↦ by
          simp only [eNorm_eq_self, Function.comp_apply, Prod.swap_prod_mk]
          exact hslice x'
    _ = C * eLpNorm (fun x' : E' ↦
          eLpNorm (fun t : ℝ ↦ (Φ_in ∘ Prod.swap) (x', t)) p volume) p volume :=
        eLpNorm_const_mul_ennreal hin_sec_meas

/-- Extension of the slicing $L^p$ bound ($1 < p \le 2$) to the $L^2$-closure of
`Submodule.span ℂ (prodBoxGenSet E' R)`. -/
private theorem eLpNorm_dirHilbertTransform_fst_mem_closure_box {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) {C : ℝ≥0}
    (h1D : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform ℂ (1 : ℝ) g) p volume ≤ C * eLpNorm g p volume)
    (R : ℝ) (hQ_fin : (volume : Measure (WithLp 2 (ℝ × E')))
      (WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Metric.ball (0 : E') R)) < ∞)
    {g : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E')))}
    (hg : g ∈ (Submodule.span ℂ (prodBoxGenSet E' R)).topologicalClosure) :
    eLpNorm (dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) g :
      WithLp 2 (ℝ × E') → ℂ) p volume ≤
        C * eLpNorm (g : WithLp 2 (ℝ × E') → ℂ) p volume := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let W := WithLp 2 (ℝ × E')
  let Q : Set W := WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Metric.ball (0 : E') R)
  have hQ_meas : MeasurableSet Q :=
    (isClosed_Icc.measurableSet.prod Metric.isOpen_ball.measurableSet).preimage
      (WithLp.measurable_ofLp 2 _)
  let H₀ : Lp ℂ 2 (volume : Measure W) →L[ℂ] Lp ℂ 2 (volume : Measure W) :=
    dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E')))
  let M : Submodule ℂ (Lp ℂ 2 (volume : Measure W)) := Submodule.span ℂ (prodBoxGenSet E' R)
  have hg_cl : g ∈ closure (M : Set (Lp ℂ 2 (volume : Measure W))) := hg
  rw [Metric.mem_closure_iff] at hg_cl
  choose φ hφ_M hφ_dist using fun k : ℕ ↦ hg_cl (1 / ((k : ℝ) + 1)) (by positivity)
  have hφ_tendsto : Tendsto φ atTop (𝓝 g) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ by rw [dist_comm]; exact (hφ_dist k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hM_sb : ∀ k : ℕ, (∀ᵐ w ∂(volume : Measure W), w ∉ Q → φ k w = 0) ∧
      eLpNorm (H₀ (φ k) : W → ℂ) p volume ≤ C * eLpNorm (φ k : W → ℂ) p volume :=
    fun k ↦ eLpNorm_dirHilbertTransform_fst_mem_span_box h1D R (hφ_M k)
  have hsupp_g : ∀ᵐ w ∂(volume : Measure W), w ∉ Q → g w = 0 := by
    obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hφ_tendsto).exists_seq_tendsto_ae
    filter_upwards [hns_ae, ae_all_iff.mpr fun k : ℕ ↦ (hM_sb (ns k)).1]
      with w hw_lim hw_zero hwQ
    exact tendsto_nhds_unique hw_lim
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hw_zero k hwQ).symm))
  obtain ⟨ms, hms_mono, hms_H₀_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((H₀.continuous.tendsto g).comp hφ_tendsto)).exists_seq_tendsto_ae
  have h_rpow_fin : (volume Q) ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hQ_fin.ne
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 hp_top)
      (ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2))
  have h_diff_p : Tendsto (fun k : ℕ ↦ eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) p volume)
      atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) p volume ≤
        eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) 2 volume *
          (volume Q) ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) := by
      intro k
      have hae_ind : ((φ (ms k) : W → ℂ) - (g : W → ℂ)) =ᵐ[volume]
          Q.indicator ((φ (ms k) : W → ℂ) - (g : W → ℂ)) := by
        filter_upwards [(hM_sb (ms k)).1, hsupp_g] with w h1 h2
        by_cases hw : w ∈ Q
        · simp [hw]
        · simp [hw, h1 hw, h2 hw]
      rw [eLpNorm_congr_ae hae_ind, eLpNorm_indicator_eq_eLpNorm_restrict hQ_meas.nullMeasurableSet]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2
        (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).restrict)).trans ?_
      rw [Measure.restrict_apply_univ,
        ← eLpNorm_indicator_eq_eLpNorm_restrict hQ_meas.nullMeasurableSet,
        ← eLpNorm_congr_ae hae_ind]
    have h2_zero : Tendsto (fun k : ℕ ↦
        eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) 2 volume) atTop (𝓝 0) := by
      have hnorm_zero : Tendsto (fun k : ℕ ↦ ‖φ (ms k) - g‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp
          (hφ_tendsto.comp hms_mono.tendsto_atTop)
      have heq_norm : ∀ k : ℕ, eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) 2 volume =
          ENNReal.ofReal ‖φ (ms k) - g‖ := fun k ↦ by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        exact (eLpNorm_congr_ae (Lp.coeFn_sub (φ (ms k)) g)).symm
      simp_rw [heq_norm]
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm_zero
      rwa [ENNReal.ofReal_zero] at hcomp
    have hmul_zero : Tendsto (fun k : ℕ ↦
        eLpNorm ((φ (ms k) : W → ℂ) - (g : W → ℂ)) 2 volume *
          (volume Q) ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      simpa [zero_mul] using ENNReal.Tendsto.mul_const h2_zero (Or.inr h_rpow_fin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul_zero
      (fun _ ↦ zero_le) hle
  have hg_p_fin : eLpNorm (g : W → ℂ) p volume ≠ ∞ := by
    have hae_ind : (g : W → ℂ) =ᵐ[volume] Q.indicator (g : W → ℂ) := by
      filter_upwards [hsupp_g] with w hw
      by_cases hwQ : w ∈ Q
      · simp [hwQ]
      · simp [hwQ, hw hwQ]
    rw [eLpNorm_congr_ae hae_ind, eLpNorm_indicator_eq_eLpNorm_restrict hQ_meas.nullMeasurableSet]
    refine ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp2
      (Lp.aestronglyMeasurable g).restrict).trans_lt ?_).ne
    rw [Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top
      ((eLpNorm_restrict_le (g : W → ℂ) 2 volume Q).trans_lt (Lp.eLpNorm_lt_top g))
      h_rpow_fin.lt_top
  have h_norm_tendsto := tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp1.le hg_p_fin h_diff_p
  have hfatou : eLpNorm (H₀ g : W → ℂ) p volume ≤
      liminf (fun k : ℕ ↦ eLpNorm (H₀ (φ (ms k)) : W → ℂ) p volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable (H₀ g)) hms_H₀_ae
  have hrhs_tendsto : Tendsto (fun k : ℕ ↦ (C : ℝ≥0∞) * eLpNorm (φ (ms k) : W → ℂ) p volume)
      atTop (𝓝 ((C : ℝ≥0∞) * eLpNorm (g : W → ℂ) p volume)) :=
    ENNReal.Tendsto.const_mul h_norm_tendsto (Or.inr ENNReal.coe_ne_top)
  refine hfatou.trans ((liminf_le_liminf
    (Eventually.of_forall fun k ↦ (hM_sb (ms k)).2)).trans ?_)
  rw [hrhs_tendsto.liminf_eq]

/-- Dynkin $\pi$-$\lambda$ density: for every measurable $T \subseteq \mathbb{R} \times E'$,
the indicator `indicatorConstLp 2 ((WithLp.ofLp ⁻¹' T) ∩ Q) _ 1` lies in the $L^2$-closure of
`Submodule.span ℂ (prodBoxGenSet E' R)`. -/
private theorem indicatorConstLp_inter_box_mem_closure {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (R : ℝ) (hQ_fin : (volume : Measure (WithLp 2 (ℝ × E')))
      (WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Metric.ball (0 : E') R)) < ∞)
    (T : Set (ℝ × E')) (hT : MeasurableSet T)
    (hUQ : MeasurableSet
      ((WithLp.ofLp ⁻¹' T) ∩ (WithLp.ofLp ⁻¹' (Icc (-R) R ×ˢ Metric.ball (0 : E') R)))) :
    indicatorConstLp 2 hUQ (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) ∈
      (Submodule.span ℂ (prodBoxGenSet E' R)).topologicalClosure := by
  let W := WithLp 2 (ℝ × E')
  let A_box : Set ℝ := Icc (-R) R
  let B_box : Set E' := Metric.ball (0 : E') R
  let Q : Set W := WithLp.ofLp ⁻¹' (A_box ×ˢ B_box)
  have hA_meas : MeasurableSet A_box := isClosed_Icc.measurableSet
  have hB_meas : MeasurableSet B_box := Metric.isOpen_ball.measurableSet
  have hQ_meas : MeasurableSet Q :=
    (hA_meas.prod hB_meas).preimage (WithLp.measurable_ofLp 2 _)
  have hA_fin : (volume : Measure ℝ) A_box < ∞ := by simp [A_box]
  have hB_fin : (volume : Measure E') B_box < ∞ := MeasureTheory.measure_ball_lt_top
  let M : Submodule ℂ (Lp ℂ 2 (volume : Measure W)) := Submodule.span ℂ (prodBoxGenSet E' R)
  have hrect_mem : ∀ (A₀ : Set ℝ) (hA₀ : MeasurableSet A₀)
      (B₀ : Set E') (hB₀ : MeasurableSet B₀)
      (hR_meas : MeasurableSet ((WithLp.ofLp ⁻¹' (A₀ ×ˢ B₀)) ∩ Q)),
      indicatorConstLp 2 hR_meas (((measure_mono inter_subset_right).trans_lt hQ_fin).ne)
        (1 : ℂ) ∈ M := by
    intro A₀ hA₀ B₀ hB₀ hR_meas
    refine Submodule.subset_span
      ⟨A₀ ∩ A_box, hA₀.inter hA_meas, inter_subset_right,
       B₀ ∩ B_box, hB₀.inter hB_meas, inter_subset_right, ?_⟩
    apply Lp.ext
    have qfst := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.fst
    have qsnd := (WithLp.volume_preserving_ofLp ℝ E').quasiMeasurePreserving.snd
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hR_meas)
        (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ)),
      coeFn_prodTensorL2
        (indicatorConstLp 2 (hA₀.inter hA_meas)
          ((measure_mono inter_subset_right).trans_lt hA_fin).ne 1)
        (indicatorConstLp 2 (hB₀.inter hB_meas)
          ((measure_mono inter_subset_right).trans_lt hB_fin).ne 1),
      qfst.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hA₀.inter hA_meas)
        (hμs := ((measure_mono inter_subset_right).trans_lt hA_fin).ne) (c := (1 : ℂ))),
      qsnd.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hB₀.inter hB_meas)
        (hμs := ((measure_mono inter_subset_right).trans_lt hB_fin).ne) (c := (1 : ℂ)))]
      with w h₁ h₂ h₃ h₄
    rw [h₁, h₂]
    have huw : (indicatorConstLp 2 (hA₀.inter hA_meas)
        ((measure_mono inter_subset_right).trans_lt hA_fin).ne (1 : ℂ) : ℝ → ℂ) w.ofLp.1 =
        (A₀ ∩ A_box).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.1 := h₃
    have hvw : (indicatorConstLp 2 (hB₀.inter hB_meas)
        ((measure_mono inter_subset_right).trans_lt hB_fin).ne (1 : ℂ) : E' → ℂ) w.ofLp.2 =
        (B₀ ∩ B_box).indicator (fun _ ↦ (1 : ℂ)) w.ofLp.2 := h₄
    rw [huw, hvw]
    have hmem_iff : w ∈ (WithLp.ofLp ⁻¹' (A₀ ×ˢ B₀)) ∩ Q ↔
        w.ofLp.1 ∈ A₀ ∩ A_box ∧ w.ofLp.2 ∈ B₀ ∩ B_box := by
      change (w.ofLp.1 ∈ A₀ ∧ w.ofLp.2 ∈ B₀) ∧ (w.ofLp.1 ∈ A_box ∧ w.ofLp.2 ∈ B_box) ↔
        (w.ofLp.1 ∈ A₀ ∧ w.ofLp.1 ∈ A_box) ∧ (w.ofLp.2 ∈ B₀ ∧ w.ofLp.2 ∈ B_box)
      tauto
    by_cases hL : w ∈ (WithLp.ofLp ⁻¹' (A₀ ×ˢ B₀)) ∩ Q
    · obtain ⟨h1, h2⟩ := hmem_iff.mp hL
      rw [indicator_of_mem hL, indicator_of_mem h1, indicator_of_mem h2, mul_one]
    · rw [indicator_of_notMem hL]
      by_cases h1 : w.ofLp.1 ∈ A₀ ∩ A_box
      · have h2 : w.ofLp.2 ∉ B₀ ∩ B_box := fun h2 ↦ hL (hmem_iff.mpr ⟨h1, h2⟩)
        rw [indicator_of_notMem h2, mul_zero]
      · rw [indicator_of_notMem h1, zero_mul]
  have hQ_mem_M : indicatorConstLp 2 hQ_meas hQ_fin.ne (1 : ℂ) ∈ M := by
    have hU_univ : MeasurableSet ((WithLp.ofLp ⁻¹' (univ ×ˢ univ)) ∩ Q) :=
      ((MeasurableSet.univ.prod MeasurableSet.univ).preimage
        (WithLp.measurable_ofLp 2 _)).inter hQ_meas
    have heqQ : indicatorConstLp 2 hQ_meas hQ_fin.ne (1 : ℂ) =
        indicatorConstLp 2 hU_univ (((measure_mono inter_subset_right).trans_lt hQ_fin).ne)
          (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hQ_meas) (hμs := hQ_fin.ne)
          (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hU_univ)
          (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne)
          (c := (1 : ℂ))] with w h₁ h₂
      rw [h₁, h₂]
      simp only [univ_prod_univ, preimage_univ, univ_inter]
      rfl
    rw [heqQ]
    exact hrect_mem univ MeasurableSet.univ univ MeasurableSet.univ hU_univ
  revert hUQ
  refine MeasurableSpace.induction_on_inter
    (C := fun U _ ↦ ∀ (hUQ : MeasurableSet ((WithLp.ofLp ⁻¹' U) ∩ Q)),
      indicatorConstLp 2 hUQ (((measure_mono inter_subset_right).trans_lt hQ_fin).ne)
        (1 : ℂ) ∈ M.topologicalClosure)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ T hT
  · intro hUQ_empty
    have hzero : indicatorConstLp 2 hUQ_empty
        (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) = 0 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hUQ_empty)
          (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ)),
        Lp.coeFn_zero ℂ 2 (volume : Measure W)] with w h1 h2
      rw [h1, h2]; simp
    rw [hzero]
    exact M.topologicalClosure.zero_mem
  · rintro U ⟨A₀, hA₀, B₀, hB₀, rfl⟩ hUQ_rect
    exact M.le_topologicalClosure (hrect_mem A₀ hA₀ B₀ hB₀ hUQ_rect)
  · intro U hU ih hUQ_compl
    have hUQ_U : MeasurableSet ((WithLp.ofLp ⁻¹' U) ∩ Q) :=
      (hU.preimage (WithLp.measurable_ofLp 2 _)).inter hQ_meas
    have hsub_eq : indicatorConstLp 2 hUQ_compl
        (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) =
        indicatorConstLp 2 hQ_meas hQ_fin.ne (1 : ℂ) -
          indicatorConstLp 2 hUQ_U (((measure_mono inter_subset_right).trans_lt hQ_fin).ne)
            (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hUQ_compl)
          (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ)),
        Lp.coeFn_sub (indicatorConstLp 2 hQ_meas hQ_fin.ne (1 : ℂ))
          (indicatorConstLp 2 hUQ_U
            (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hQ_meas) (hμs := hQ_fin.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hUQ_U)
          (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ))]
        with w h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.sub_apply, h₃, h₄]
      by_cases hwU : w.ofLp ∈ U <;> by_cases hwQ : w ∈ Q <;> simp [hwU, hwQ]
    rw [hsub_eq]
    exact M.topologicalClosure.sub_mem (M.le_topologicalClosure hQ_mem_M) (ih hUQ_U)
  · intro U hdisj hU ih hUQ_union
    let V_set : ℕ → Set W := fun k ↦ (WithLp.ofLp ⁻¹' U k) ∩ Q
    have hV_meas : ∀ k, MeasurableSet (V_set k) :=
      fun k ↦ ((hU k).preimage (WithLp.measurable_ofLp 2 _)).inter hQ_meas
    let g_part : ℕ → Lp ℂ 2 (volume : Measure W) := fun K ↦
      ∑ k ∈ Finset.range K, indicatorConstLp 2 (hV_meas k)
        (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ)
    let g_lim : Lp ℂ 2 (volume : Measure W) :=
      indicatorConstLp 2 hUQ_union
        (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ)
    have hg_tend : Tendsto g_part atTop (𝓝 g_lim) := by
      rw [tendsto_iff_dist_tendsto_zero]
      let R_set : ℕ → Set W := fun K ↦ (⋃ k, V_set k) \ ⋃ j ∈ Finset.range K, V_set j
      have hpw_disj : Pairwise (Function.onFun Disjoint V_set) := fun i j hij ↦
        Disjoint.mono inter_subset_left inter_subset_left ((hdisj hij).preimage _)
      have hdist : ∀ K : ℕ, dist (g_part K) g_lim =
          (eLpNorm ((R_set K).indicator (fun _ : W ↦ (1 : ℂ))) 2 volume).toReal := by
        intro K
        rw [dist_eq_norm, Lp.norm_def]
        congr 1
        rw [← eLpNorm_neg ((R_set K).indicator (fun _ : W ↦ (1 : ℂ)))]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (g_part K) g_lim,
          Lp.coeFn_fun_finsetSum (Finset.range K) (fun k ↦
            indicatorConstLp 2 (hV_meas k)
              (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ)),
          ae_all_iff.mpr fun k : ℕ ↦ indicatorConstLp_coeFn (p := 2) (hs := hV_meas k)
            (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (hs := hUQ_union)
            (hμs := ((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (c := (1 : ℂ))]
          with w hsub hsum hind hind_all
        rw [hsub, Pi.sub_apply, Pi.neg_apply, hsum, hind_all]
        have hunion_eq : w ∈ (WithLp.ofLp ⁻¹' ⋃ k, U k) ∩ Q ↔ ∃ k, w ∈ V_set k := by
          simp [V_set, mem_iUnion, exists_and_right]
        by_cases hw_ex : ∃ k, w ∈ V_set k
        · have hw_all : w ∈ (WithLp.ofLp ⁻¹' ⋃ k, U k) ∩ Q := hunion_eq.mpr hw_ex
          obtain ⟨k₀, hwV⟩ := hw_ex
          by_cases hk₀_lt : k₀ < K
          · have hsum_one : (∑ k ∈ Finset.range K,
                indicatorConstLp 2 (hV_meas k)
                  (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) w) = 1 := by
              rw [Finset.sum_eq_single k₀]
              · rw [hind k₀, indicator_of_mem hwV]
              · intro j _ hj
                rw [hind j, indicator_of_notMem (Set.disjoint_left.mp (hpw_disj hj.symm) hwV)]
              · exact fun hnot ↦ absurd (Finset.mem_range.mpr hk₀_lt) hnot
            have hnot_R : w ∉ R_set K := fun ⟨_, hnot⟩ ↦
              hnot (mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr hk₀_lt, hwV⟩)
            rw [hsum_one, indicator_of_mem hw_all, sub_self, indicator_of_notMem hnot_R, neg_zero]
          · have hsum_zero : (∑ k ∈ Finset.range K,
                indicatorConstLp 2 (hV_meas k)
                  (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) w) = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hj_ne : j ≠ k₀ := fun h ↦ hk₀_lt (h ▸ Finset.mem_range.mp hj)
              rw [hind j, indicator_of_notMem (Set.disjoint_left.mp (hpw_disj hj_ne.symm) hwV)]
            have hmem_R : w ∈ R_set K := ⟨mem_iUnion.mpr ⟨k₀, hwV⟩, fun hmem ↦ by
              obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.mp hmem
              have hj_ne : j ≠ k₀ := fun h ↦ hk₀_lt (h ▸ Finset.mem_range.mp hj)
              exact Set.disjoint_left.mp (hpw_disj hj_ne) hwj hwV⟩
            rw [hsum_zero, indicator_of_mem hw_all, zero_sub, indicator_of_mem hmem_R]
        · have hw_not_all : w ∉ (WithLp.ofLp ⁻¹' ⋃ k, U k) ∩ Q :=
            fun h ↦ hw_ex (hunion_eq.mp h)
          have hsum_zero : (∑ k ∈ Finset.range K,
              indicatorConstLp 2 (hV_meas k)
                (((measure_mono inter_subset_right).trans_lt hQ_fin).ne) (1 : ℂ) w) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [hind j, indicator_of_notMem (fun hwj ↦ hw_ex ⟨j, hwj⟩)]
          have hnot_R : w ∉ R_set K := fun ⟨hmem, _⟩ ↦ hw_ex (mem_iUnion.mp hmem)
          rw [hsum_zero, indicator_of_notMem hw_not_all, sub_zero, indicator_of_notMem hnot_R,
            neg_zero]
      simp_rw [hdist]
      have hdom : Tendsto (fun K : ℕ ↦
          eLpNorm ((R_set K).indicator (fun _ : W ↦ (1 : ℂ)) - (0 : W → ℂ)) 2 volume)
          atTop (𝓝 0) := by
        refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
          (Eventually.of_forall fun K ↦ aestronglyMeasurable_const.indicator <|
            (MeasurableSet.iUnion hV_meas).diff
              ((Finset.range K).measurableSet_biUnion fun j _ ↦ hV_meas j))
          (memLp_indicator_const 2 hQ_meas.nullMeasurableSet (1 : ℂ) (.inr hQ_fin.ne))
          (Eventually.of_forall fun K ↦ Eventually.of_forall fun w ↦ ?_)
          (Eventually.of_forall fun w ↦ ?_)
        · rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul]
          by_cases hw : w ∈ R_set K
          · obtain ⟨k, hwk⟩ := mem_iUnion.mp hw.1
            simp [hw, hwk.2]
          · simp [hw]
        · by_cases hw : ∃ k, w ∈ V_set k
          · obtain ⟨k₀, hwk₀⟩ := hw
            have hev : ∀ᶠ K : ℕ in atTop, w ∉ R_set K := by
              filter_upwards [Filter.Ioi_mem_atTop k₀] with K hK ⟨_, hnot⟩
              exact hnot (mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr hK, hwk₀⟩)
            exact tendsto_const_nhds.congr'
              (hev.mono fun K hK ↦ (indicator_of_notMem hK _).symm)
          · exact tendsto_const_nhds.congr' (Eventually.of_forall fun K ↦
              (indicator_of_notMem (s := R_set K) (fun ⟨h, _⟩ ↦ hw (mem_iUnion.mp h)) _).symm)
      simpa only [sub_zero, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdom
    exact M.isClosed_topologicalClosure.mem_of_tendsto hg_tend
      (Eventually.of_forall fun K ↦ M.topologicalClosure.sum_mem fun k _ ↦ ih k (hV_meas k))

/-- Slicing $L^p$ bound ($1 < p \le 2$) for `dirHilbertTransform` in direction `(1, 0)` on
`WithLp 2 (ℝ × E')`. -/
private theorem eLpNorm_dirHilbertTransform_fst_le_of_le_two {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) {C : ℝ≥0}
    (h1D : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform ℂ (1 : ℝ) g) p volume ≤ C * eLpNorm g p volume)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × E')))) :
    eLpNorm (dirHilbertTransform ℂ (WithLp.toLp 2 ((1 : ℝ), (0 : E'))) f) p volume ≤
      C * eLpNorm f p volume := by
  let W := WithLp 2 (ℝ × E')
  let e₁₀ : W := WithLp.toLp 2 ((1 : ℝ), (0 : E'))
  let H₀ : Lp ℂ 2 (volume : Measure W) →L[ℂ] Lp ℂ 2 (volume : Measure W) :=
    dirHilbertTransform ℂ e₁₀
  refine H₀.continuous.eLpNorm_apply_le_of_forall_simpleFunc (p := p) (q := p)
    ENNReal.ofNat_ne_top (fun s hs2 ↦ ?_) f
  -- Exhaust `W` by boxes `Q_seq N = [-N - 1, N + 1] × B(0, N + 1)`: any `L²` simple function
  -- intersected with `Q_seq N` is a finite linear combination of indicators `1_{S ∩ Q_seq N}`,
  -- each lying in `(Submodule.span ℂ (prodBoxGenSet E' (N + 1))).topologicalClosure`.
  let Q_seq : ℕ → Set W := fun N ↦
    WithLp.ofLp ⁻¹' (Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ
      Metric.ball (0 : E') ((N : ℝ) + 1))
  have hQN_meas : ∀ N, MeasurableSet (Q_seq N) := fun N ↦
    (isClosed_Icc.measurableSet.prod Metric.isOpen_ball.measurableSet).preimage
      (WithLp.measurable_ofLp 2 _)
  have hQN_fin : ∀ N, (volume : Measure W) (Q_seq N) < ∞ := fun N ↦ by
    have hmp : MeasurePreserving (@WithLp.ofLp 2 (ℝ × E')) volume
        ((volume : Measure ℝ).prod (volume : Measure E')) := by
      simpa [Measure.volume_eq_prod] using WithLp.volume_preserving_ofLp ℝ E'
    change (volume : Measure W) (WithLp.ofLp ⁻¹' _) < ∞
    rw [hmp.measure_preimage
      (isClosed_Icc.measurableSet.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) MeasureTheory.measure_ball_lt_top
  have hsN_mem2 : ∀ N : ℕ, MemLp ((Q_seq N).indicator (s : W → ℂ)) 2 volume := fun N ↦
    MemLp.indicator (hQN_meas N).nullMeasurableSet hs2
  let s_N : ℕ → Lp ℂ 2 (volume : Measure W) := fun N ↦
    (hsN_mem2 N).toLp ((Q_seq N).indicator (s : W → ℂ))
  have hsN_closure : ∀ N : ℕ,
      s_N N ∈ (Submodule.span ℂ (prodBoxGenSet E' ((N : ℝ) + 1))).topologicalClosure := by
    intro N
    let Q := Q_seq N
    let M_cl := (Submodule.span ℂ (prodBoxGenSet E' ((N : ℝ) + 1))).topologicalClosure
    -- Decompose the simple function `s` into `∑ c ∈ s.range, c • (s ⁻¹' {c}).indicator 1`
    have hsum_eq : s_N N = ∑ c ∈ s.range,
        c • indicatorConstLp 2 ((s.measurableSet_fiber c).inter (hQN_meas N))
          (((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [(hsN_mem2 N).coeFn_toLp,
        Lp.coeFn_fun_finsetSum s.range (fun c ↦
          c • indicatorConstLp 2 ((s.measurableSet_fiber c).inter (hQN_meas N))
            (((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (1 : ℂ)),
        ae_all_iff.mpr fun c : s.range ↦ Lp.coeFn_smul (c : ℂ)
          (indicatorConstLp 2 ((s.measurableSet_fiber c.val).inter (hQN_meas N))
            (((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (1 : ℂ)),
        ae_all_iff.mpr fun c : s.range ↦ indicatorConstLp_coeFn (p := 2)
          (hs := (s.measurableSet_fiber c.val).inter (hQN_meas N))
          (hμs := ((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (c := (1 : ℂ))]
        with w hsN hsum hsm hind
      change (s_N N : W → ℂ) w = _
      rw [hsN, hsum]
      by_cases hwQ : w ∈ Q
      · rw [indicator_of_mem hwQ, Finset.sum_eq_single (s w)]
        · have hmem : w ∈ s ⁻¹' {s w} ∩ Q := ⟨rfl, hwQ⟩
          have hsw : s w ∈ s.range := s.mem_range_self w
          rw [hsm ⟨s w, hsw⟩, Pi.smul_apply, hind ⟨s w, hsw⟩, indicator_of_mem hmem,
            smul_eq_mul, mul_one]
        · intro c hc_mem hc
          have hnot : w ∉ s ⁻¹' {c} ∩ Q := fun h ↦ hc h.1.symm
          rw [hsm ⟨c, hc_mem⟩, Pi.smul_apply, hind ⟨c, hc_mem⟩, indicator_of_notMem hnot,
            smul_zero]
        · exact fun hnot ↦ absurd (s.mem_range_self w) hnot
      · rw [indicator_of_notMem hwQ]
        symm
        refine Finset.sum_eq_zero fun c hc_mem ↦ ?_
        have hnot : w ∉ s ⁻¹' {c} ∩ Q := fun h ↦ hwQ h.2
        rw [hsm ⟨c, hc_mem⟩, Pi.smul_apply, hind ⟨c, hc_mem⟩, indicator_of_notMem hnot, smul_zero]
    rw [hsum_eq]
    refine M_cl.sum_mem fun c _ ↦ M_cl.smul_mem c ?_
    let T : Set (ℝ × E') := WithLp.toLp 2 ⁻¹' (s ⁻¹' {c})
    have hT_meas : MeasurableSet T :=
      (s.measurableSet_fiber c).preimage (WithLp.measurable_toLp 2 _)
    have hTQ_meas : MeasurableSet ((WithLp.ofLp ⁻¹' T) ∩ Q) :=
      (hT_meas.preimage (WithLp.measurable_ofLp 2 _)).inter (hQN_meas N)
    have heq_ind : indicatorConstLp 2 ((s.measurableSet_fiber c).inter (hQN_meas N))
        (((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (1 : ℂ) =
        indicatorConstLp 2 hTQ_meas
          (((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2)
          (hs := (s.measurableSet_fiber c).inter (hQN_meas N))
          (hμs := ((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hTQ_meas)
          (hμs := ((measure_mono inter_subset_right).trans_lt (hQN_fin N)).ne) (c := (1 : ℂ))]
        with w h1 h2
      exact h1.trans h2.symm
    rw [heq_ind]
    exact indicatorConstLp_inter_box_mem_closure ((N : ℝ) + 1) (hQN_fin N) T hT_meas hTQ_meas
  -- Now let `N → ∞`: `s_N N → hs2.toLp s` in `L²(W)` and `eLpNorm (s_N N) p ≤ eLpNorm s p`.
  have hs_L2 : Tendsto s_N atTop (𝓝 (hs2.toLp s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdom : Tendsto (fun N : ℕ ↦
        eLpNorm ((Q_seq N).indicator (s : W → ℂ) - (s : W → ℂ)) 2 volume) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun N ↦ hs2.aestronglyMeasurable.indicator (hQN_meas N))
        hs2
        (Eventually.of_forall fun N ↦ Eventually.of_forall fun w ↦ ?_)
        (Eventually.of_forall fun w ↦ ?_)
      · rw [ENNReal.coe_one, one_mul]
        by_cases hw : w ∈ Q_seq N <;> simp [hw]
      · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max |w.ofLp.1| ‖w.ofLp.2‖)
        have hev : ∀ᶠ N : ℕ in atTop, w ∈ Q_seq N := by
          filter_upwards [Filter.Ici_mem_atTop N₀] with N hN
          have hN_cast : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
          have h1 : |w.ofLp.1| < (N : ℝ) + 1 :=
            (le_max_left _ _).trans_lt (hN₀.trans_le (by linarith))
          have h2 : ‖w.ofLp.2‖ < (N : ℝ) + 1 :=
            (le_max_right _ _).trans_lt (hN₀.trans_le (by linarith))
          exact ⟨abs_le.mp h1.le, by simpa using h2⟩
        exact tendsto_const_nhds.congr'
          (hev.mono fun N hN ↦ (indicator_of_mem hN (s : W → ℂ)).symm)
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdom
    rw [ENNReal.toReal_zero] at h
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hsN_mem2 N).coeFn_toLp, hs2.coeFn_toLp, Lp.coeFn_sub (s_N N) (hs2.toLp s)]
      with w h1 h2 h3
    have h1' : (s_N N : W → ℂ) w = (Q_seq N).indicator (s : W → ℂ) w := h1
    rw [Pi.sub_apply, ← h1', ← h2, ← Pi.sub_apply, ← h3]
  obtain ⟨ms, _, hms_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((H₀.continuous.tendsto _).comp hs_L2)).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ Lp.aestronglyMeasurable _) _
    (Lp.aestronglyMeasurable _) hms_ae).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently
  refine (eLpNorm_dirHilbertTransform_fst_mem_closure_box hp1 hp2 h1D
    ((ms k : ℝ) + 1) (hQN_fin (ms k)) (hsN_closure (ms k))).trans ?_
  gcongr
  rw [eLpNorm_congr_ae (hsN_mem2 (ms k)).coeFn_toLp]
  exact eLpNorm_indicator_le (s : W → ℂ) (hQN_meas (ms k)).nullMeasurableSet

/-- Isometric splitting `ℝ × EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))`. -/
private def prodConsLinearIsometryEquiv (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m))).trans
      (EuclideanSpace.consEquivL ℝ m).toLinearEquiv
  norm_map' w := by
    change ‖EuclideanSpace.consEquivL ℝ m w.ofLp‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, EuclideanSpace.consEquivL_apply_zero,
      WithLp.prod_norm_sq_eq_of_L2]
    congr 1
    simp only [EuclideanSpace.consEquivL_apply_succ]
    rw [← EuclideanSpace.norm_sq_eq]
    rfl

/-- Transport from `WithLp 2 (ℝ × ℝ^{n-1})` to an arbitrary finite-dimensional real inner product
space `E` along a unit vector `u ∈ E`, giving the dimension-free $L^p$ bound for $1 < p \le 2$. -/
private theorem eLpNorm_dirHilbertTransform_le_of_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) {C : ℝ≥0}
    (h1D : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (rieszTransform ℂ (1 : ℝ) g) p volume ≤ C * eLpNorm g p volume)
    (y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (dirHilbertTransform ℂ y f) p volume ≤ C * eLpNorm f p volume := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [dirHilbertTransform_zero, zero_apply,
      eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 (volume : Measure E)), eLpNorm_zero]
    exact zero_le
  let u : E := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hy_u : y = ‖y‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  rw [hy_u, dirHilbertTransform_smul_pos (norm_pos_iff.mpr hy)]
  have hn_pos : 0 < Module.finrank ℝ E := Module.finrank_pos_iff.mpr ⟨⟨y, 0, hy⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank ℝ E = m + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have hortho : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
      fun _ : Fin (m + 1) ↦ u) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val = 0 := a.property
    have hb : b.val = 0 := b.property
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp [hu_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hm])
  have hb₀ : b 0 = u := hb 0 (mem_singleton 0)
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E :=
    (prodConsLinearIsometryEquiv m).trans b.repr.symm
  let e₁₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 ((1 : ℝ), 0)
  have hΦ_e₁₀ : Φ e₁₀ = u := by
    rw [← hb₀]
    apply b.repr.injective
    ext i
    simp only [Φ, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      OrthonormalBasis.repr_self]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change EuclideanSpace.consEquivL ℝ m e₁₀.ofLp 0 = EuclideanSpace.single 0 (1 : ℝ) 0
      simp [e₁₀]
    · change EuclideanSpace.consEquivL ℝ m e₁₀.ofLp j.succ =
        EuclideanSpace.single 0 (1 : ℝ) j.succ
      simp [e₁₀]
  let f_W : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) :=
    Lp.compMeasurePreserving Φ Φ.measurePreserving f
  have hinter : dirHilbertTransform ℂ e₁₀ f_W =
      Lp.compMeasurePreserving Φ Φ.measurePreserving (dirHilbertTransform ℂ u f) := by
    rw [dirHilbertTransform_compMeasurePreserving_linearIsometry Φ e₁₀ f, hΦ_e₁₀]
  have hf_norm : eLpNorm (f_W : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℂ) p volume =
      eLpNorm (f : E → ℂ) p volume := by
    rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f Φ.measurePreserving),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) Φ.measurePreserving]
  have hHf_norm : eLpNorm (dirHilbertTransform ℂ e₁₀ f_W :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℂ) p volume =
      eLpNorm (dirHilbertTransform ℂ u f : E → ℂ) p volume := by
    rw [hinter, eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ Φ.measurePreserving),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) Φ.measurePreserving]
  rw [← hHf_norm, ← hf_norm]
  exact eLpNorm_dirHilbertTransform_fst_le_of_le_two hp1 hp2 h1D f_W

end SlicingAux

/-- **Dimension-free and direction-free $L^p$ bound ($1 < p < \infty$) for directional Hilbert
transforms**: for every exponent $1 < p < \infty$, there exists $h_p > 0$ depending **only on $p$**
such that for **every** finite-dimensional real inner product space $E$, every direction $y \in E$,
and every $f \in L^2(E, \mathbb{C})$,
$$\lVert H_y f \rVert_{L^p(E)} \le h_p \lVert f \rVert_{L^p(E)}.$$ -/
theorem exists_dimFree_eLpNorm_dirHilbertTransform_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ h_p : ℝ≥0, 0 < h_p ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (y : E) (f : Lp ℂ 2 (volume : Measure E)),
        eLpNorm (dirHilbertTransform ℂ y f) p volume ≤ h_p * eLpNorm f p volume := by
  let p' : ℝ≥0∞ := p.conjExponent
  have hpp' : p.HolderConjugate p' := .conjExponent hp1.le
  have hp'1 : 1 < p' := (ENNReal.HolderConjugate.lt_top_iff_one_lt p p').mp hp_top.lt_top
  have hp'_top : p' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt p' p).mpr hp1).ne
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp1 hp_top
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_rieszTransform_le (E := ℝ) (F := ℂ) hp'1 hp'_top
  let h_p : ℝ≥0 := max (max C₁ C₂) 1
  have hhp_pos : 0 < h_p := zero_lt_one.trans_le (le_max_right _ 1)
  have hhp_C₁ : (C₁ : ℝ≥0∞) ≤ h_p :=
    ENNReal.coe_le_coe.mpr ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  have hhp_C₂ : (C₂ : ℝ≥0∞) ≤ h_p :=
    ENNReal.coe_le_coe.mpr ((le_max_right C₁ C₂).trans (le_max_left _ 1))
  refine ⟨h_p, hhp_pos, fun {E} _ _ _ _ _ y f ↦ ?_⟩
  rcases le_or_gt p 2 with hp_le | hp_gt
  · refine eLpNorm_dirHilbertTransform_le_of_le_two hp1 hp_le (fun g ↦ ?_) y f
    have h1 := hC₁ (1 : ℝ) g
    simp only [nnNorm_one, ENNReal.coe_one, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hhp_C₁ bot_le)
  · -- For `2 < p < ∞`, conjugate exponent `1 < p' < 2` and `H_y† = -H_y` give the bound via
    -- `ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le`.
    have hp'_le : p' ≤ 2 := by
      have hp_r : 2 < p.toReal := by
        rw [← ENNReal.toReal_ofNat 2]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp_top).mpr hp_gt
      have hconj_r : p.toReal.HolderConjugate p'.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hp'_top
      have hp'_lt : p'.toReal < 2 := by
        have hinv := hconj_r.inv_add_inv_eq_one
        have hp_inv : (p.toReal)⁻¹ < 2⁻¹ := inv_strictAnti₀ two_pos hp_r
        have hp'_inv : 2⁻¹ < (p'.toReal)⁻¹ := by linarith
        exact (inv_lt_inv₀ two_pos hconj_r.symm.pos).mp hp'_inv
      rw [← ENNReal.ofReal_toReal hp'_top]
      exact (ENNReal.ofReal_le_ofReal hp'_lt.le).trans_eq (by norm_num)
    refine ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le (dirHilbertTransform ℂ y)
      (p := p) (p' := p') (q := p) (q' := p') (fun g ↦ ?_) f
    rw [adjoint_dirHilbertTransform, neg_apply,
      eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
    refine eLpNorm_dirHilbertTransform_le_of_le_two hp'1 hp'_le (fun h ↦ ?_) y g
    have h2 := hC₂ (1 : ℝ) h
    simp only [nnNorm_one, ENNReal.coe_one, mul_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hhp_C₂ bot_le)

end TauCeti

end
