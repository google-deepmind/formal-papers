/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.MeasureTheory.Integral.CompactlySupported
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Harmonic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Poisson Solver and Chart Divergence Infrastructure on Closed Riemannian Manifolds

This module provides (under standard Lean axioms) chart coordinate complements and unique classical
Poisson solvability on closed connected smooth Riemannian manifolds `(M, g)` without boundary,
built over `TauCeti`'s canonical Euclidean chart coordinates (`TauCeti.Manifold.chartInvMap`,
`TauCeti.Manifold.chartSet`, `TauCeti.Manifold.SobolevH1.chartMatrix`) and smooth Poisson existence
(`TauCeti.Manifold.SobolevH1.exists_neg_laplaceBeltrami_eq`):

1. **Chart divergence-form bridge**: lower Lebesgue volume coordinate change
   (`setLIntegral_riemannianVolume_eq_coord`), test-function lifting
   (`exists_smooth_lift_testFunction`), and gradient Dirichlet-form matching
   (`integral_inner_mgradient_eq_energyFormH1`).
2. **Unique classical smooth Poisson solver** (`existsUnique_smooth_laplaceBeltrami_eq`): given any
   smooth zero-mean function `f : C^∞⟮I, M; ℝ⟯`, there exists a unique smooth zero-mean function
   `w : C^∞⟮I, M; ℝ⟯` solving `laplaceBeltrami I w = f`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Metric Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions Gradient Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.Manifold

section LocalChartBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Lower Lebesgue integral version of
`TauCeti.setIntegral_chartSet_riemannianVolume_eq_setIntegral_chartWeighted`. -/
lemma setLIntegral_riemannianVolume_eq_coord [LindelofSpace M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩ : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    (g : M → ENNReal) :
    ∫⁻ x in chartSet (I := I) p Ω, g x ∂riemannianVolume I M =
      ∫⁻ y in Ω, ENNReal.ofReal (chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) *
        g (chartInvMap (I := I) p y) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  let ΩE : Set E := (finBasis ℝ E).euclideanEquivL.symm '' (Ω : Set _)
  have hΩEo : IsOpen ΩE :=
    (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hΩEt : ΩE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩ hy
  have hchartSet : chartSet (I := I) p Ω = (extChartAt I p).source ∩ extChartAt I p ⁻¹' ΩE := by
    ext x
    simp only [mem_chartSet_iff, mem_inter_iff, mem_preimage, ΩE, mem_image]
    constructor
    · rintro ⟨hxs, hxΩ⟩
      exact ⟨hxs, _, hxΩ, (finBasis ℝ E).euclideanEquivL.symm_apply_apply _⟩
    · rintro ⟨hxs, y, hyΩ, hyx⟩
      exact ⟨hxs, by rwa [← hyx, (finBasis ℝ E).euclideanEquivL.apply_symm_apply]⟩
  rw [hchartSet, setLIntegral_riemannianVolume_inter_preimage p hΩEo hΩEt]
  have hpre : (finBasis ℝ E).euclideanEquivL.symm ⁻¹' ΩE = (Ω : Set _) :=
    (finBasis ℝ E).euclideanEquivL.symm.injective.preimage_image _
  have hemb := (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.measurableEmbedding
  have hmp := (finBasis ℝ E).measurePreserving_euclideanEquivL_symm.restrict_preimage_emb hemb ΩE
  rw [← hpre]
  simpa only [chartInvMap_apply] using (hmp.lintegral_comp_emb hemb fun z ↦
    ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm z)) *
      g ((extChartAt I p).symm z)).symm

/-- Lifting a Euclidean test function `φ : 𝓓(Ω, ℝ)` on a coordinate open set `Ω` to a smooth
function on `M` whose closed support lies inside `chartSet p Ω`. -/
lemma exists_smooth_lift_testFunction [IsManifold I ∞ M] [T2Space M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩ : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    (φ : 𝓓(Ω, ℝ)) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯,
      tsupport (ψ : M → ℝ) ⊆ chartSet (I := I) p Ω ∧
      (∀ y ∈ Ω, ψ (chartInvMap (I := I) p y) = φ y) ∧
      (∀ y ∈ Ω, ∇ (ψ ∘ chartInvMap (I := I) p) y = ∇ (φ : _ → ℝ) y) := by
  let L := (finBasis ℝ E).euclideanEquivL
  set w : E → ℝ := fun z ↦ φ (L z)
  have hw_smooth : ContDiff ℝ ∞ w := φ.contDiff.comp L.contDiff
  have hw_tsupp : tsupport w ⊆ L.symm '' tsupport (φ : _ → ℝ) := by
    have hsupp : Function.support w = L.symm '' Function.support (φ : _ → ℝ) := by
      ext z
      simp only [Function.mem_support, w, mem_image]
      constructor
      · intro hz
        exact ⟨L z, hz, L.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    have hL : (L.symm : _ → E) = L.symm.toHomeomorph := rfl
    rw [tsupport, hsupp, hL, ← L.symm.toHomeomorph.image_closure]
    rfl
  have hw_comp : HasCompactSupport w := by
    rw [hasCompactSupport_def]
    exact (φ.hasCompactSupport.isCompact.image L.symm.continuous).of_isClosed_subset
      (isClosed_tsupport w) hw_tsupp
  have hw_sub : tsupport w ⊆ (extChartAt I p).target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz
    exact hΩ (φ.tsupport_subset hy)
  obtain ⟨u, hu_smooth, _, hu_tsupp, hu_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := ∞) hw_smooth hw_comp hw_sub
  refine ⟨⟨u, hu_smooth⟩, ?_, ?_, ?_⟩
  · intro x hxt
    obtain ⟨z, hz, rfl⟩ := hu_tsupp hxt
    obtain ⟨y, hy, rfl⟩ := hw_tsupp hz
    simpa only [chartInvMap_apply] using chartInvMap_mem_chartSet hΩ (φ.tsupport_subset hy)
  · intro y hy
    change u (chartInvMap (I := I) p y) = φ y
    rw [chartInvMap_apply, hu_eq (L.symm y) (hΩ hy)]
    simp [w, L]
  · intro y hy
    have hev : (fun z ↦ u (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] (φ : _ → ℝ) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      rw [chartInvMap_apply, hu_eq (L.symm z) (hΩ hz)]
      simp [w, L]
    exact hev.gradient_eq

/-- For a function `u : M → ℝ` whose coordinate gradient agrees a.e. with the weak gradient of
`U ∈ H¹(Ω)` and a function `ψ : M → ℝ` supported inside `chartSet p Ω` whose coordinate gradient
agrees with `∇ φ` for `φ : 𝓓(Ω, ℝ)`, `∫ ⟪∇u, ∇ψ⟫ dV` equals the coordinate energy form
`energyFormH1 (SobolevH1.chartMatrix p) 0 0 U φ`. -/
lemma integral_inner_mgradient_eq_energyFormH1 [I.Boundaryless] [LindelofSpace M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩ : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {u : M → ℝ} (U : TauCeti.W1p volume Ω 2)
    (hUg : TauCeti.W1p.gradient U =ᵐ[volume.restrict (Ω : Set _)]
      ∇ (u ∘ chartInvMap (I := I) p))
    (φ : 𝓓(Ω, ℝ)) (ψ : M → ℝ)
    (hψ_tsupp : tsupport ψ ⊆ chartSet (I := I) p Ω)
    (hψ_grad : ∀ y ∈ Ω, ∇ (ψ ∘ chartInvMap (I := I) p) y = ∇ (φ : _ → ℝ) y) :
    ∫ x, inner ℝ (mgradient I u x) (mgradient I ψ x) ∂riemannianVolume I M =
      TauCeti.PDE.energyFormH1 (SobolevH1.chartMatrix (I := I) p) 0 0 U
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hsupp : ∀ x, x ∉ chartSet (I := I) p Ω →
      inner ℝ (mgradient I u x) (mgradient I ψ x) = 0 := fun x hx ↦ by
    have hnt : x ∉ tsupport ψ := fun h ↦ hx (hψ_tsupp h)
    have hgrad0 : mgradient I ψ x = 0 :=
      mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1 hnt).mvfderiv_eq.trans
        mvfderiv_zero)
    simp [hgrad0]
  rw [integral_riemannianVolume_eq_setIntegral_chartWeighted p hΩ hsupp,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hUg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    ae_restrict_mem Ω.isOpen.measurableSet] with y hUy hφy hy
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hUy, hφy, ← hψ_grad y hy, chartWeighted_apply,
    inner_mgradient_eq_matrixBilinearForm p (hΩ hy)]
  simp only [SobolevH1.chartMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Function.comp_def]

end LocalChartBridge

section SmoothPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **Smooth classical Poisson solver on a closed connected Riemannian manifold.** For every smooth
function `f : C^∞⟮I, M; ℝ⟯` of integral zero, there is a unique smooth function `w : C^∞⟮I, M; ℝ⟯`
of integral zero solving `laplaceBeltrami I w = f`. -/
theorem existsUnique_smooth_laplaceBeltrami_eq
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∫ x, f x ∂riemannianVolume I M = 0) :
    ∃! w : C^∞⟮I, M; ℝ⟯,
      (∫ x, w x ∂riemannianVolume I M = 0) ∧ ∀ x : M, laplaceBeltrami I w x = f x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hneg_int : ∫ x, (-f : M → ℝ) x ∂riemannianVolume I M = 0 := by
    change ∫ x, -(f x) ∂riemannianVolume I M = 0
    rw [integral_neg, hf, neg_zero]
  obtain ⟨W, hW_int, hW_neg⟩ :=
    SobolevH1.exists_neg_laplaceBeltrami_eq (I := I) f.contMDiff.neg hneg_int
  have hW_pde : ∀ x : M, laplaceBeltrami I W x = f x := fun x ↦ neg_inj.1 (hW_neg x)
  refine ⟨W, ⟨hW_int, hW_pde⟩, fun W' ⟨hW'_int, hW'_pde⟩ ↦ ?_⟩
  ext x
  have hΔdiff : ∀ y, laplaceBeltrami I (fun z ↦ W' z - W z) y = 0 := fun y ↦ by
    change laplaceBeltrami I (⇑W' - ⇑W) y = 0
    rw [laplaceBeltrami_sub I (W'.contMDiff.of_le (WithTop.coe_le_coe.2 le_top))
        (W.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)),
      hW'_pde y, hW_pde y, sub_self]
  have hconst : ∀ y, W' y - W y = W' x - W x := fun y ↦
    apply_eq_of_laplaceBeltrami_eq_zero
      ((W'.contMDiff.sub W.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))
      hΔdiff y x
  have hint_diff : ∫ y, (W' y - W y) ∂riemannianVolume I M = 0 := by
    rw [integral_sub
        (W'.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (W.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      hW'_int, hW_int, sub_self]
  have hvol_pos : 0 < (riemannianVolume I M).real univ := by
    have hpos : (0 : ENNReal) < riemannianVolume I M univ :=
      isOpen_univ.measure_pos _ ⟨x, mem_univ x⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmul : (riemannianVolume I M).real univ * (W' x - W x) = 0 := by
    simpa [hconst, smul_eq_mul] using hint_diff
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hvol_pos.ne')

end SmoothPoisson

end TauCeti.Manifold
