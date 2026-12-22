/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import TauCeti.Analysis.Sobolev.Trace.HalfSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# Manifold Sobolev `W^{1,p}` Space, Algebra, and Zero-Energy Constancy

This module builds the foundational manifold Sobolev space `W^{1,p}(M)` (`1 < p`) on compact
Riemannian `(n + 1)`-manifolds with (possibly empty) smooth boundary, together with coordinate
measure bridges, vector-space closure of `HasWeakMGradientLp`, `p`-Laplace pairing integrability,
and zero-energy constancy on connected compact manifolds:

1. **Coordinate-measure bridge**: nullity of chart subsets mapping into proper subspaces,
   transport of `TauCeti.setLIntegral_riemannianVolume_inter_preimage` across linear equivalences,
   and uniform half-ball gradient/volume-density bounds at both interior and boundary points.
2. **Half-space coordinate splitting**: linear isometry equivalence `halfSpaceSplitEquiv` between
   `EuclideanSpace ℝ (Fin (n + 1))` and `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`.
3. **Global Borel orthonormal frame and closed Sobolev subspace**: finite Gram–Schmidt cover
   producing a global pointwise linear isometry `borelFrame`, ambient Bochner jet space
   `AmbientJet`, closed Sobolev subspace `sobolevSubmodule`, equivalence with `HasWeakMGradientLp`,
   algebraic closure (`congr_ae`, `add`, `neg`, `sub`), and `integrable_inner_pLaplaceVec_add_smul`.
4. **Zero-energy constancy**: on connected compact `M`, `HasWeakMGradientLp (𝓡∂ (n + 1)) p u g`
   with `∫ ‖g‖ ^ p dV = 0` implies `u` is a.e. constant.

## Main declarations

* `TauCeti.Manifold.riemannianVolume_eq_zero_of_image_subset_submodule`
* `TauCeti.Manifold.exists_haar_factor_setLIntegral_riemannianVolume`
* `TauCeti.Manifold.exists_chart_halfBall_bounds`
* `TauCeti.Manifold.halfSpaceSplitEquiv`
* `TauCeti.Manifold.fact_one_le_ofReal`
* `TauCeti.Manifold.HasWeakMGradientLp.congr_ae`
* `TauCeti.Manifold.HasWeakMGradientLp.add`
* `TauCeti.Manifold.HasWeakMGradientLp.neg`
* `TauCeti.Manifold.HasWeakMGradientLp.sub`
* `TauCeti.Manifold.integrable_inner_pLaplaceVec_add_smul`
* `TauCeti.Manifold.exists_ae_eq_const_of_hasWeakMGradientLp_zero_energy`
-/

public section

noncomputable section

open Bornology Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

/-! ### 1. Coordinate-measure bridge on abstract model spaces -/

section AbstractCoordinateBridgeNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A measurable subset of a chart source whose coordinate image lies in a proper linear subspace
of the model space has zero Riemannian volume. -/
theorem riemannianVolume_eq_zero_of_image_subset_submodule (α : M)
    {s : Set M} (hs : s ⊆ (extChartAt I α).source) (hsm : MeasurableSet s)
    {S : Submodule ℝ E} (hS : S ≠ ⊤) (him : extChartAt I α '' s ⊆ (S : Set E)) :
    TauCeti.riemannianVolume I M s = 0 := by
  have hs' : s ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have h1 : TauCeti.riemannianVolume I M s =
      ∫⁻ x in s, (1 : ℝ≥0∞) ∂(TauCeti.riemannianVolume I M) := by
    simp
  rw [h1, TauCeti.setLIntegral_riemannianVolume_of_subset hs' hsm]
  have hzero : (Module.finBasis ℝ E).addHaar (extChartAt I α '' s) = 0 :=
    measure_mono_null him (Measure.addHaar_submodule _ _ hS)
  rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]

end AbstractCoordinateBridgeNull

section AbstractCoordinateBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Transporting `TauCeti.setLIntegral_riemannianVolume_inter_preimage` through a continuous linear
equivalence `L : E ≃L[ℝ] F` into a Haar-measured Euclidean space `F`. -/
theorem exists_haar_factor_setLIntegral_riemannianVolume
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] (L : E ≃L[ℝ] F) :
    ∃ κ : ℝ≥0, 0 < κ ∧
      ∀ (α : M) {Ω : Set F}, IsOpen Ω → L.symm '' Ω ⊆ (extChartAt I α).target →
        ∀ φ : M → ℝ≥0∞,
          ∫⁻ x in (extChartAt I α).source ∩ (L ∘ extChartAt I α) ⁻¹' Ω,
            φ x ∂(TauCeti.riemannianVolume I M) =
          (κ : ℝ≥0∞)⁻¹ * ∫⁻ z in Ω,
            ENNReal.ofReal
              (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm (L.symm z))) *
              φ ((extChartAt I α).symm (L.symm z)) ∂volume := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  have : ((volume : Measure F).map L.symm).IsAddHaarMeasure :=
    L.symm.isAddHaarMeasure_map volume
  obtain ⟨κ, hκeq⟩ :
      ∃ κ : ℝ≥0, (volume : Measure F).map L.symm = κ • (Module.finBasis ℝ E).addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hκpos : 0 < κ := by
    by_contra h
    have hκ0 : κ = 0 := le_antisymm (not_lt.mp h) bot_le
    rw [hκ0, zero_smul] at hκeq
    have hne : ((volume : Measure F).map L.symm) univ ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos univ isOpen_univ univ_nonempty
    exact hne (by simp [hκeq])
  refine ⟨κ, hκpos, fun α Ω hΩ hΩt φ ↦ ?_⟩
  have hΩE : IsOpen (L.symm '' Ω) := L.symm.toHomeomorph.isOpenMap Ω hΩ
  have hpre : (L ∘ extChartAt I α) ⁻¹' Ω = extChartAt I α ⁻¹' (L.symm '' Ω) := by
    ext x
    simp only [mem_preimage, Function.comp_apply, mem_image]
    exact ⟨fun hx ↦ ⟨L (extChartAt I α x), hx, L.symm_apply_apply _⟩,
      fun ⟨z, hz, hzx⟩ ↦ by rw [← hzx, L.apply_symm_apply]; exact hz⟩
  rw [hpre, TauCeti.setLIntegral_riemannianVolume_inter_preimage α hΩE hΩt φ]
  have hemb : MeasurableEmbedding (L.symm : F → E) :=
    L.symm.toHomeomorph.measurableEmbedding
  have hres : ((volume : Measure F).restrict Ω).map L.symm =
      ((volume : Measure F).map L.symm).restrict (L.symm '' Ω) := by
    rw [Measure.restrict_map L.symm.continuous.measurable hΩE.measurableSet,
      Set.preimage_image_eq Ω L.symm.injective]
  have hlhs : ∫⁻ z in Ω,
      ENNReal.ofReal
        (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm (L.symm z))) *
        φ ((extChartAt I α).symm (L.symm z)) ∂volume =
      (κ : ℝ≥0∞) * ∫⁻ y in L.symm '' Ω,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
    calc ∫⁻ z in Ω,
          ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm (L.symm z))) *
            φ ((extChartAt I α).symm (L.symm z)) ∂volume
        = ∫⁻ y, ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
            φ ((extChartAt I α).symm y) ∂(((volume : Measure F).restrict Ω).map L.symm) :=
          (hemb.lintegral_map fun y ↦
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
              φ ((extChartAt I α).symm y)).symm
      _ = ∫⁻ y in L.symm '' Ω,
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
              φ ((extChartAt I α).symm y) ∂((volume : Measure F).map L.symm) := by rw [hres]
      _ = (κ : ℝ≥0∞) * ∫⁻ y in L.symm '' Ω,
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm y)) *
              φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
          rw [hκeq, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rw [hlhs, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hκpos.ne')
    ENNReal.coe_ne_top, one_mul]

end AbstractCoordinateBridge

section ChartHalfBallBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Local chart neighborhood (valid at both interior and boundary points): on a coordinate ball
intersected with `range I`, the coordinate differential is controlled by `mgradient` and the chart
volume density stays within `(ρ(c)/2, 2 ρ(c))`. -/
theorem exists_chart_halfBall_bounds (c : M) :
    ∃ C₁ > 0, ∃ r > 0,
      ball (extChartAt I c c) (2 * r) ∩ range I ⊆ (extChartAt I c).target ∧
      ∀ y ∈ ball (extChartAt I c c) (2 * r) ∩ range I,
        (∀ f : M → ℝ,
          ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤
            C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖) ∧
        TauCeti.chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ∈
          Ioo (TauCeti.chartVolumeDensity (I := I) c c / 2)
            (2 * TauCeti.chartVolumeDensity (I := I) c c) := by
  obtain ⟨C₁, hC₁, hcmp⟩ :=
    eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) (M := M) c
  set φ := extChartAt I c
  set ρ := TauCeti.chartVolumeDensity (I := I) c
  have hρc : 0 < ρ c :=
    TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  have hρcont : ContinuousAt ρ c := by
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    exact ((TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) c).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) c).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' c)))
  have hρev : ∀ᶠ x in 𝓝 c, ρ x ∈ Ioo (ρ c / 2) (2 * ρ c) :=
    hρcont.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hsymm : Tendsto φ.symm (𝓝[range I] (φ c)) (𝓝 c) := by
    have hcont : ContinuousWithinAt φ.symm φ.target (φ c) :=
      continuousOn_extChartAt_symm c (φ c) (mem_extChartAt_target c)
    have hnhds : 𝓝[range I] (φ c) ≤ 𝓝[φ.target] (φ c) :=
      nhdsWithin_le_iff.mpr (extChartAt_target_mem_nhdsWithin c)
    simpa [φ.left_inv (mem_extChartAt_source c)] using hcont.tendsto.mono_left hnhds
  have hmem : {y | y ∈ φ.target ∧
      (∀ f : M → ℝ, ‖fderiv ℝ (f ∘ φ.symm) (φ (φ.symm y))‖ ≤ C₁ * ‖mgradient I f (φ.symm y)‖) ∧
      ρ (φ.symm y) ∈ Ioo (ρ c / 2) (2 * ρ c)} ∈ 𝓝[range I] (φ c) :=
    Filter.inter_mem (extChartAt_target_mem_nhdsWithin (I := I) c)
      (hsymm.eventually (hcmp.and hρev))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  have h2r : 2 * (R / 2) = R := by ring
  refine ⟨C₁, hC₁, R / 2, half_pos hR, fun y hy ↦ (hball (h2r ▸ hy)).1, fun y hy ↦ ?_⟩
  have hspec := hball (h2r ▸ hy)
  exact ⟨fun f ↦ by have hf := hspec.2.1 f; rwa [φ.right_inv hspec.1] at hf, hspec.2.2⟩

end ChartHalfBallBounds

/-! ### 2. Coordinate-splitting linear isometry for `EuclideanHalfSpace (n + 1)` -/

section HalfSpaceSplit

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` into its zeroth normal
coordinate and remaining `n` tangential coordinates in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`. -/
def halfSpaceSplitEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun y := WithLp.toLp 2 (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)
  invFun z := WithLp.toLp 2 (Fin.cons z.fst fun i : Fin n ↦ z.snd i)
  map_add' x y := (WithLp.ext_iff _).2 <| Prod.ext (by simp) (by ext i; simp)
  map_smul' c x := (WithLp.ext_iff _).2 <| Prod.ext (by simp) (by ext i; simp)
  left_inv y := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv z := (WithLp.ext_iff _).2 <| Prod.ext (by simp) (by ext i; simp)
  norm_map' y := by
    change ‖WithLp.toLp 2 (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ)),
      norm_nonneg y]

/-- The first (normal) coordinate of `halfSpaceSplitEquiv n y` is `y 0`. -/
@[simp]
theorem halfSpaceSplitEquiv_fst (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (halfSpaceSplitEquiv n y).fst = y 0 := by rfl

/-- The zeroth coordinate of `(halfSpaceSplitEquiv n).symm z` is `z.fst`. -/
@[simp]
theorem halfSpaceSplitEquiv_symm_zero (n : ℕ)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (halfSpaceSplitEquiv n).symm z 0 = z.fst := by
  change (WithLp.toLp 2 (Fin.cons z.fst fun i : Fin n ↦ z.snd i) :
    EuclideanSpace ℝ (Fin (n + 1))) 0 = z.fst
  simp

/-- `halfSpaceSplitEquiv n y` lies in `TauCeti.normalHalfSpace 0` iff `0 < y 0`. -/
theorem halfSpaceSplitEquiv_mem_normalHalfSpace (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    halfSpaceSplitEquiv n y ∈ (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) ↔ 0 < y 0 := by
  change halfSpaceSplitEquiv n y ∈ TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 ↔ _
  rw [TauCeti.mem_normalHalfSpace]; rfl

end HalfSpaceSplit

/-! ### 3. Global Borel orthonormal frame and reflexive manifold Sobolev space `W^{1,p}(M)` -/

section C1SubmoduleSection

/-- The real vector space of `C^1` functions on `M`. -/
def c1Submodule (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    Submodule ℝ (M → ℝ) where
  carrier := {u : M → ℝ | ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u}
  zero_mem' := contMDiff_const
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := (contMDiff_const (c := c)).mul hu

/-- Membership in `c1Submodule n M` is equivalent to `C^1` smoothness on `M`. -/
@[simp]
theorem mem_c1Submodule_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {u : M → ℝ} :
    u ∈ c1Submodule n M ↔ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u := by rfl

end C1SubmoduleSection

section ManifoldSobolevSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev SplitF (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- Existence of a global pointwise linear isometry trivialization of the tangent bundle over a
compact manifold `M` that sends the gradient of every `C^1` function to an `AEStronglyMeasurable`
function into `EuclideanSpace ℝ (Fin (n + 1))`. -/
private lemma exists_borel_orthonormal_frame :
    ∃ Φ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x ≃ₗᵢ[ℝ] ModelE n,
      ∀ {u : M → ℝ}, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u →
        AEStronglyMeasurable
          (fun x ↦ Φ x (mgradient (𝓡∂ (n + 1)) u x))
          (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  classical
  let cB : OrthonormalBasis (Fin (n + 1)) ℝ (ModelE n) :=
    EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let tr (x : M) : Trivialization (ModelE n) (π (ModelE n) (TangentSpace (𝓡∂ (n + 1)))) :=
    (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).orthonormal cB
  have htr_mem (x : M) : x ∈ (tr x).baseSet := by
    simpa only [tr, Trivialization.orthonormal_baseSet] using
      FiberBundle.mem_baseSet_trivializationAt' (F := ModelE n)
        (E := TangentSpace (𝓡∂ (n + 1))) x
  have htr_norm (x : M) {b : M} (hb : b ∈ (tr x).baseSet)
      (v : TangentSpace (𝓡∂ (n + 1)) b) :
      ‖((tr x) ⟨b, v⟩).2‖ = ‖v‖ := by
    have hb' : b ∈ (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).baseSet := by
      simpa only [tr, Trivialization.orthonormal_baseSet] using hb
    have heq := Trivialization.orthonormal_apply
      (trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x) cB hb' v
    change ‖((trivializationAt (ModelE n) (TangentSpace (𝓡∂ (n + 1))) x).orthonormal cB
      ⟨b, v⟩).2‖ = ‖v‖
    rw [heq]
    simp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (tr x).baseSet)
    (fun x ↦ (tr x).open_baseSet) (fun x _ ↦ mem_iUnion.mpr ⟨x, htr_mem x⟩)
  let pts : Fin s.card → M := fun i ↦ (s.equivFin.symm i).val
  have hcover (b : M) : ∃ i : ℕ, ∃ hi : i < s.card, b ∈ (tr (pts ⟨i, hi⟩)).baseSet := by
    have hb : b ∈ ⋃ x ∈ s, (tr x).baseSet := hs (mem_univ b)
    rcases mem_iUnion₂.mp hb with ⟨x, hxs, hbx⟩
    let i := s.equivFin ⟨x, hxs⟩
    refine ⟨i.val, i.isLt, ?_⟩
    simpa [pts, i] using hbx
  let idxNat (b : M) : ℕ := Nat.find (hcover b)
  have hidx_lt (b : M) : idxNat b < s.card := (Nat.find_spec (hcover b)).1
  let idx (b : M) : Fin s.card := ⟨idxNat b, hidx_lt b⟩
  have hidx_mem (b : M) : b ∈ (tr (pts (idx b))).baseSet := (Nat.find_spec (hcover b)).2
  let Φ (b : M) : TangentSpace (𝓡∂ (n + 1)) b ≃ₗᵢ[ℝ] ModelE n :=
    { toLinearEquiv := (tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b)
      norm_map' v := by
        change ‖(tr (pts (idx b))).linearEquivAt ℝ b (hidx_mem b) v‖ = ‖v‖
        rw [Trivialization.linearEquivAt_apply]
        exact htr_norm (pts (idx b)) (hidx_mem b) v }
  refine ⟨Φ, fun {u} hu ↦ ?_⟩
  have : IsManifold (𝓡∂ (n + 1)) ((0 : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ (n + 1)) 1 M)
  have : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 0 (ModelE n)
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hgrad_cont : Continuous (fun x : M ↦
      (⟨x, mgradient (𝓡∂ (n + 1)) u x⟩ : TangentBundle (𝓡∂ (n + 1)) M)) :=
    (contMDiff_mgradient (I := 𝓡∂ (n + 1)) (n := 0) (by simpa using hu)).continuous
  let piece (i : Fin s.card) : Set M :=
    (tr (pts i)).baseSet \ ⋃ (j : Fin s.card) (_ : j.val < i.val), (tr (pts j)).baseSet
  have hpiece_meas (i : Fin s.card) : MeasurableSet (piece i) :=
    (tr (pts i)).open_baseSet.measurableSet.diff <|
      MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
        (tr (pts j)).open_baseSet.measurableSet
  have hmem_piece_iff (b : M) (i : Fin s.card) : b ∈ piece i ↔ idx b = i := by
    constructor
    · intro ⟨hbi, hnot⟩
      apply Fin.ext
      change idxNat b = i.val
      rw [Nat.find_eq_iff]
      refine ⟨⟨i.isLt, hbi⟩, fun k hki ⟨hklt, hbk⟩ ↦ hnot ?_⟩
      exact mem_iUnion₂.mpr ⟨⟨k, hklt⟩, hki, hbk⟩
    · rintro rfl
      refine ⟨hidx_mem b, fun hmem ↦ ?_⟩
      rcases mem_iUnion₂.mp hmem with ⟨j, hjlt, hbj⟩
      exact Nat.find_min (hcover b) hjlt ⟨j.isLt, hbj⟩
  let locFun (i : Fin s.card) (b : M) : ModelE n :=
    ((tr (pts i)) ⟨b, mgradient (𝓡∂ (n + 1)) u b⟩).2
  have hloc_cont (i : Fin s.card) : ContinuousOn (locFun i) (tr (pts i)).baseSet := by
    have hcomp : ContinuousOn
        (fun b : M ↦ (tr (pts i)) ⟨b, mgradient (𝓡∂ (n + 1)) u b⟩)
        (tr (pts i)).baseSet :=
      (tr (pts i)).continuousOn_toFun.comp hgrad_cont.continuousOn fun b hb ↦ by
        rw [(tr (pts i)).source_eq]
        exact hb
    exact continuous_snd.comp_continuousOn hcomp
  have hsum_eq : (fun x ↦ Φ x (mgradient (𝓡∂ (n + 1)) u x)) =
      fun x ↦ ∑ i : Fin s.card, (piece i).indicator (locFun i) x := by
    funext x
    rw [Finset.sum_eq_single (idx x)]
    · rw [Set.indicator_of_mem ((hmem_piece_iff x (idx x)).mpr rfl)]
      change (tr (pts (idx x))).linearEquivAt ℝ x (hidx_mem x)
          (mgradient (𝓡∂ (n + 1)) u x) = locFun (idx x) x
      rw [Trivialization.linearEquivAt_apply]
    · intro i _ hne
      exact Set.indicator_of_notMem (fun hi ↦ hne ((hmem_piece_iff x i).mp hi).symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum_eq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  exact (aestronglyMeasurable_indicator_iff (hpiece_meas i)).mpr
    (((hloc_cont i).mono sdiff_subset).aestronglyMeasurable (hpiece_meas i))

/-- The canonical chosen global Borel orthonormal frame on compact `M`. -/
def borelFrame : (x : M) → TangentSpace (𝓡∂ (n + 1)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (exists_borel_orthonormal_frame (n := n) (M := M)).choose

/-- Trivializing the gradient of a `C^1` function via `borelFrame` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_borelFrame_mgradient {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) :
    AEStronglyMeasurable
      (fun x ↦ borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (exists_borel_orthonormal_frame (n := n) (M := M)).choose_spec hu

/-- Ambient reflexive Bochner space `L^p(M; ℝ × ℝ^{n+1})` for manifold Sobolev jets. -/
abbrev AmbientJet (p : ℝ) :=
  Lp (TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin (n + 1)))) (ENNReal.ofReal p)
    (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)

/-- Helper instance `Fact (1 ≤ ENNReal.ofReal p)` for `1 < p`. -/
theorem fact_one_le_ofReal {p : ℝ} (hp : 1 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩

/-- Continuous linear value projection from ambient jets to `L^p(M, dV)`. -/
def jetValL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    AmbientJet (n := n) (M := M) p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (WithLp.fstL 2 ℝ ℝ (ModelE n)).compLpL (ENNReal.ofReal p)
    (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)

/-- Continuous linear gradient projection from ambient jets to `L^p(M; ℝ^{n+1}, dV)`. -/
def jetGradL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    AmbientJet (n := n) (M := M) p →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal p)
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  (WithLp.sndL 2 ℝ ℝ (ModelE n)).compLpL (ENNReal.ofReal p)
    (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)

/-- Almost everywhere, `jetValL w` agrees with the first component `(w ·).fst`. -/
theorem jetValL_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w : AmbientJet (n := n) (M := M) p) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M),
      jetValL (n := n) (M := M) w x = (w x).fst := by
  filter_upwards [(WithLp.fstL 2 ℝ ℝ (ModelE n)).coeFn_compLpL w] with x hx
  simpa only [jetValL, WithLp.fstL_apply] using hx

/-- Almost everywhere, `jetGradL w` agrees with the second component `(w ·).snd`. -/
theorem jetGradL_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w : AmbientJet (n := n) (M := M) p) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M),
      jetGradL (n := n) (M := M) w x = (w x).snd := by
  filter_upwards [(WithLp.sndL 2 ℝ ℝ (ModelE n)).coeFn_compLpL w] with x hx
  simpa only [jetGradL, WithLp.sndL_apply] using hx

/-- The value projection `jetValL` is contractive: `‖jetValL w‖ ≤ ‖w‖`. -/
theorem norm_jetValL_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (w : AmbientJet (n := n) (M := M) p) :
    ‖jetValL (n := n) (M := M) w‖ ≤ ‖w‖ :=
  Lp.norm_le_norm_of_ae_le <| (jetValL_ae w).mono fun x hx ↦ by
    rw [hx]; exact WithLp.norm_fst_le ℝ (w x)

/-- The gradient projection `jetGradL` is contractive: `‖jetGradL w‖ ≤ ‖w‖`. -/
theorem norm_jetGradL_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : AmbientJet (n := n) (M := M) p) :
    ‖jetGradL (n := n) (M := M) w‖ ≤ ‖w‖ :=
  Lp.norm_le_norm_of_ae_le <| (jetGradL_ae w).mono fun x hx ↦ by
    rw [hx]; exact WithLp.norm_snd_le ℝ (w x)

/-- The ambient jet norm is bounded by `‖jetValL w‖ + ‖jetGradL w‖`. -/
theorem norm_le_norm_jetValL_add_norm_jetGradL {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : AmbientJet (n := n) (M := M) p) :
    ‖w‖ ≤ ‖jetValL (n := n) (M := M) w‖ + ‖jetGradL (n := n) (M := M) w‖ := by
  have hle : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M),
      ‖w x‖ ≤ 1 * ‖jetValL (n := n) (M := M) w x‖ + 1 * ‖jetGradL (n := n) (M := M) w x‖ := by
    filter_upwards [jetValL_ae w, jetGradL_ae w] with x hv hg
    rw [one_mul, one_mul, hv, hg]
    have hsq : ‖w x‖ ^ 2 = ‖(w x).fst‖ ^ 2 + ‖(w x).snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (w x)
    nlinarith [norm_nonneg (w x), norm_nonneg (w x).fst, norm_nonneg (w x).snd]
  simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hle

private lemma memLp_assembleJet {p : ℝ} {u : M → ℝ} {G : M → ModelE n}
    (hu : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (hG : MemLp G (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) :
    MemLp (fun x ↦ (WithLp.toLp 2 (u x, G x) : TauCeti.Sobolev1Jet (ModelE n)))
      (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
  MemLp.of_fst_of_snd_prodLp ⟨by simpa using hu, by simpa using hG⟩

private lemma ofC1Jet_memLp {p : ℝ} (u : c1Submodule n M) :
    MemLp
      (fun x ↦ (WithLp.toLp 2 (u.val x, borelFrame (n := n) (M := M) x
        (mgradient (𝓡∂ (n + 1)) u.val x)) : TauCeti.Sobolev1Jet (ModelE n)))
      (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  have hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u.val := mem_c1Submodule_iff.mp u.property
  refine memLp_assembleJet
    (hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u.val)) ?_
  have hnorm : MemLp (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.val x‖) (ENNReal.ofReal p)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (continuous_norm_mgradient hu).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine hnorm.of_le (aestronglyMeasurable_borelFrame_mgradient hu)
    (Eventually.of_forall fun x ↦ ?_)
  rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]

/-- Embed a `C^1` function on `M` into the ambient jet space `L^p(M; ℝ × ℝ^{n+1})`. -/
def ofC1Jet {p : ℝ} :
    c1Submodule n M →ₗ[ℝ] AmbientJet (n := n) (M := M) p where
  toFun u :=
    (ofC1Jet_memLp (p := p) u).toLp
      (fun x ↦ WithLp.toLp 2 (u.val x, borelFrame (n := n) (M := M) x
        (mgradient (𝓡∂ (n + 1)) u.val x)))
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(ofC1Jet_memLp (p := p) (u + v)).coeFn_toLp,
      (ofC1Jet_memLp (p := p) u).coeFn_toLp,
      (ofC1Jet_memLp (p := p) v).coeFn_toLp,
      Lp.coeFn_add ((ofC1Jet_memLp (p := p) u).toLp _) ((ofC1Jet_memLp (p := p) v).toLp _)]
      with x h1 h2 h3 hadd
    rw [hadd, Pi.add_apply, h1, h2, h3]
    apply (WithLp.ext_iff _).2
    refine Prod.ext (by simp) ?_
    have hu1 := (mem_c1Submodule_iff.mp u.property).mdifferentiable one_ne_zero
    have hv1 := (mem_c1Submodule_iff.mp v.property).mdifferentiable one_ne_zero
    change borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (u.val + v.val) x) =
      borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u.val x) +
      borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) v.val x)
    rw [mgradient_add hu1 hv1, Pi.add_apply, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(ofC1Jet_memLp (p := p) (c • u)).coeFn_toLp,
      (ofC1Jet_memLp (p := p) u).coeFn_toLp,
      Lp.coeFn_smul c ((ofC1Jet_memLp (p := p) u).toLp _)] with x h1 h2 hs
    rw [RingHom.id_apply, hs, Pi.smul_apply, h1, h2]
    apply (WithLp.ext_iff _).2
    refine Prod.ext (by simp) ?_
    change borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (c • u.val) x) =
      c • borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u.val x)
    rw [mgradient_smul, Pi.smul_apply, map_smul]

/-- Almost everywhere, `ofC1Jet u` equals `(u, borelFrame · (mgradient u ·))`. -/
theorem ofC1Jet_ae {p : ℝ} (u : c1Submodule n M) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M),
      ofC1Jet (n := n) (M := M) (p := p) u x =
        WithLp.toLp 2 (u.val x, borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u.val x)) :=
  (ofC1Jet_memLp (p := p) u).coeFn_toLp

/-- Almost everywhere, the value projection of `ofC1Jet u` agrees with `u`. -/
theorem jetValL_ofC1Jet_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : c1Submodule n M) :
    jetValL (n := n) (M := M) (ofC1Jet (n := n) (M := M) (p := p) u) =ᵐ[TauCeti.riemannianVolume
      (𝓡∂ (n + 1)) M] u.val := by
  filter_upwards [jetValL_ae (ofC1Jet (p := p) u), ofC1Jet_ae (p := p) u] with x h1 h2
  rw [h1, h2]; rfl

/-- Almost everywhere, `jetGradL (ofC1Jet u)` equals `borelFrame · (mgradient u ·)`. -/
theorem jetGradL_ofC1Jet_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : c1Submodule n M) :
    jetGradL (n := n) (M := M) (ofC1Jet (n := n) (M := M) (p := p) u) =ᵐ[TauCeti.riemannianVolume
      (𝓡∂ (n + 1)) M]
      fun x ↦ borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) u.val x) := by
  filter_upwards [jetGradL_ae (ofC1Jet (p := p) u), ofC1Jet_ae (p := p) u] with x h1 h2
  rw [h1, h2]; rfl

/-- The closed manifold Sobolev subspace `W^{1,p}(M)` inside the ambient jet space. -/
def sobolevSubmodule (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Submodule ℝ (AmbientJet (n := n) (M := M) p) :=
  (LinearMap.range (ofC1Jet (n := n) (M := M) (p := p))).topologicalClosure

/-- `sobolevSubmodule p` is a closed subspace of `AmbientJet p`. -/
theorem isClosed_sobolevSubmodule {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    IsClosed (sobolevSubmodule (n := n) (M := M) p : Set (AmbientJet (n := n) (M := M) p)) :=
  (LinearMap.range (ofC1Jet (n := n) (M := M) (p := p))).isClosed_topologicalClosure

/-- The dense linear embedding of `C^1(M)` into `sobolevSubmodule p`. -/
def ofC1ToW {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    c1Submodule n M →ₗ[ℝ] sobolevSubmodule (n := n) (M := M) p where
  toFun u := ⟨ofC1Jet (p := p) u, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)⟩
  map_add' u v := Subtype.ext (map_add (ofC1Jet (p := p)) u v)
  map_smul' c u := Subtype.ext (map_smul (ofC1Jet (p := p)) c u)

/-- Coercing `ofC1ToW u` back into `AmbientJet p` recovers `ofC1Jet u`. -/
@[simp]
theorem ofC1ToW_coe {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (u : c1Submodule n M) :
    ((ofC1ToW (n := n) (M := M) (p := p) u : sobolevSubmodule (n := n) (M := M) p) :
      AmbientJet (n := n) (M := M) p) = ofC1Jet (n := n) (M := M) (p := p) u := by rfl

/-- The `C^1` embedding `ofC1ToW` has dense range in `sobolevSubmodule p`. -/
theorem denseRange_ofC1ToW {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (ofC1ToW (n := n) (M := M) (p := p)) := by
  intro ⟨w, hw⟩
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨_, ⟨u, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hw ε hε
  exact ⟨u, hy⟩

/-- Any weak `W^{1,p}` gradient `g` has `AEStronglyMeasurable` trivialization
`borelFrame · (g ·)`. -/
private lemma aestronglyMeasurable_borelFrame_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g) :
    AEStronglyMeasurable
      (fun x ↦ borelFrame (n := n) (M := M) x (g x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  obtain ⟨_, _, uSeq, huSeq, _, hint_g, _, hconv_g⟩ := (hasWeakMGradientLp_iff ..).mp hg
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hex : ∀ j : ℕ, ∃ k : ℕ,
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV < (1 / 2 : ℝ) ^ j := by
    intro j
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hconv_g ((1 / 2) ^ j) hpos
    refine ⟨k, ?_⟩
    have hnn : 0 ≤ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hk k le_rfl
  choose ψ hψ using hex
  let F (j : ℕ) (x : M) : ModelE n :=
    borelFrame (n := n) (M := M) x (mgradient (𝓡∂ (n + 1)) (uSeq (ψ j)) x)
  let G (x : M) : ModelE n := borelFrame (n := n) (M := M) x (g x)
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) dV :=
    aestronglyMeasurable_borelFrame_mgradient (huSeq (ψ j))
  have hnorm_eq (j : ℕ) (x : M) :
      ‖F j x - G x‖ ^ p = ‖mgradient (𝓡∂ (n + 1)) (uSeq (ψ j)) x - g x‖ ^ p := by
    simp only [F, G, ← map_sub, LinearIsometryEquiv.norm_map]
  have hterm_meas (j : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖F j x - G x‖ ^ p)) dV := by
    simp_rw [hnorm_eq j]
    exact (hint_g (ψ j)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint_lt (j : ℕ) :
      ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂dV ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    simp_rw [hnorm_eq j]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_g (ψ j))
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact ENNReal.ofReal_le_ofReal (hψ j).le
  have hsum_lt_top : ∫⁻ x, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂dV < ⊤ := by
    rw [lintegral_tsum hterm_meas]
    calc ∑' j, ∫⁻ x, ENNReal.ofReal (‖F j x - G x‖ ^ p) ∂dV
        ≤ ∑' j, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
          CompleteLattice.summable.tsum_le_tsum hlint_lt CompleteLattice.summable
      _ = ∑' j : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ j := by
          congr 1; ext j; exact ENNReal.ofReal_pow (by positivity) j
      _ = (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_of_lt (by norm_num)
  have hae_fin : ∀ᵐ x ∂dV, ∑' j, ENNReal.ofReal (‖F j x - G x‖ ^ p) ≠ ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hterm_meas) hsum_lt_top.ne |>.mono fun _ hx ↦ hx.ne
  have hae_tendsto : ∀ᵐ x ∂dV, Tendsto (fun j ↦ F j x) atTop (𝓝 (G x)) := by
    filter_upwards [hae_fin] with x hx
    have h0 : Tendsto (fun j ↦ ENNReal.ofReal (‖F j x - G x‖ ^ p)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
    have hreal : Tendsto (fun j ↦ ‖F j x - G x‖ ^ p) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
      refine h1.congr fun j ↦ ?_
      simp [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) p)]
    have hnorm0 : Tendsto (fun j ↦ ‖F j x - G x‖) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity))
      have h2 := hcont.tendsto.comp hreal
      rw [Real.zero_rpow (by positivity)] at h2
      refine h2.congr fun j ↦ ?_
      simp only [Function.comp_apply, one_div]
      exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  exact aestronglyMeasurable_of_tendsto_ae atTop hF_meas hae_tendsto

/-- Map a weak `W^{1,p}` pair `(u, g)` to its element in `sobolevSubmodule p`. -/
theorem exists_mem_sobolevSubmodule_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g) :
    ∃ w : sobolevSubmodule (n := n) (M := M) p,
      jetValL (n := n) (M := M) w.val =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u ∧
      jetGradL (n := n) (M := M) w.val =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
        fun x ↦ borelFrame (n := n) (M := M) x (g x) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨hu_lp, hgnorm_lp, uSeq, huSeq, _, _, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp hg
  have hG_meas := aestronglyMeasurable_borelFrame_of_hasWeakMGradientLp hp hg
  have hG_lp : MemLp (fun x ↦ borelFrame (n := n) (M := M) x (g x)) (ENNReal.ofReal p) dV := by
    refine hgnorm_lp.of_le hG_meas (Eventually.of_forall fun x ↦ ?_)
    rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
  let w0 : AmbientJet (n := n) (M := M) p :=
    (memLp_assembleJet hu_lp hG_lp).toLp
      (fun x ↦ WithLp.toLp 2 (u x, borelFrame (n := n) (M := M) x (g x)))
  have hw0_val : jetValL (n := n) (M := M) w0 =ᵐ[dV] u := by
    filter_upwards [jetValL_ae w0, (memLp_assembleJet hu_lp hG_lp).coeFn_toLp] with x h1 h2
    rw [h1, h2]; rfl
  have hw0_grad : jetGradL (n := n) (M := M) w0 =ᵐ[dV]
      fun x ↦ borelFrame (n := n) (M := M) x (g x) := by
    filter_upwards [jetGradL_ae w0, (memLp_assembleJet hu_lp hG_lp).coeFn_toLp] with x h1 h2
    rw [h1, h2]; rfl
  have hw0_mem : w0 ∈ sobolevSubmodule (n := n) (M := M) p := by
    change w0 ∈ closure (LinearMap.range (ofC1Jet (n := n) (M := M) (p := p)) :
      Set (AmbientJet (n := n) (M := M) p))
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hconv_val : Tendsto (fun k ↦ ‖jetValL (n := n) (M := M)
        (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0)‖) atTop (𝓝 0) := by
      have hpow : ∀ k, ‖jetValL (n := n) (M := M)
          (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0)‖ ^ p =
          ∫ x, |uSeq k x - u x| ^ p ∂dV := fun k ↦ by
        have hr := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
          (jetValL (n := n) (M := M)
            (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0))
        rw [ENNReal.toReal_ofReal hp0.le] at hr
        rw [← hr]
        refine integral_congr_ae ?_
        rw [map_sub]
        filter_upwards [Lp.coeFn_sub
            (jetValL (n := n) (M := M)
              (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩))
            (jetValL (n := n) (M := M) w0),
          jetValL_ofC1Jet_ae (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩, hw0_val]
          with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
      have hlim :=
        (continuousAt_id.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))).tendsto.comp hconv_u
      rw [id_eq, Real.zero_rpow (by positivity)] at hlim
      refine hlim.congr fun k ↦ by
        simp only [Function.comp_apply, id_eq, one_div]; rw [← hpow k]
        exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    have hconv_grad : Tendsto (fun k ↦ ‖jetGradL (n := n) (M := M)
        (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0)‖) atTop (𝓝 0) := by
      have hpow : ∀ k, ‖jetGradL (n := n) (M := M)
          (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0)‖ ^ p =
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV := fun k ↦ by
        have hr := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
          (jetGradL (n := n) (M := M)
            (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩ - w0))
        rw [ENNReal.toReal_ofReal hp0.le] at hr
        rw [← hr]
        refine integral_congr_ae ?_
        rw [map_sub]
        filter_upwards [Lp.coeFn_sub
            (jetGradL (n := n) (M := M)
              (ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩))
            (jetGradL (n := n) (M := M) w0),
          jetGradL_ofC1Jet_ae (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩, hw0_grad]
          with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, ← map_sub, LinearIsometryEquiv.norm_map]
      have hlim :=
        (continuousAt_id.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))).tendsto.comp hconv_g
      rw [id_eq, Real.zero_rpow (by positivity)] at hlim
      refine hlim.congr fun k ↦ by
        simp only [Function.comp_apply, id_eq, one_div]; rw [← hpow k]
        exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    have hsum := hconv_val.add hconv_grad
    rw [add_zero] at hsum
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hsum ε hε
    refine ⟨ofC1Jet (p := p) ⟨uSeq k, mem_c1Submodule_iff.mpr (huSeq k)⟩,
      LinearMap.mem_range_self _ _, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hk0 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk0
    exact (norm_le_norm_jetValL_add_norm_jetGradL _).trans_lt hk0
  exact ⟨⟨w0, hw0_mem⟩, hw0_val, hw0_grad⟩

/-- Any pair `(u, g)` representing an element of `sobolevSubmodule p` satisfies
`HasWeakMGradientLp (𝓡∂ (n + 1)) p u g`. -/
theorem hasWeakMGradientLp_of_mem_sobolevSubmodule {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (w : sobolevSubmodule (n := n) (M := M) p)
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hu : jetValL (n := n) (M := M) w.val =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u)
    (hg : jetGradL (n := n) (M := M) w.val =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M]
      fun x ↦ borelFrame (n := n) (M := M) x (g x)) :
    HasWeakMGradientLp (𝓡∂ (n + 1)) p u g := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hu_lp : MemLp u (ENNReal.ofReal p) dV := (Lp.memLp _).ae_eq hu
  have hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) dV := by
    have h1 : MemLp (fun x ↦ ‖jetGradL (n := n) (M := M) w.val x‖) (ENNReal.ofReal p) dV :=
      (Lp.memLp _).norm
    refine h1.ae_eq ?_
    filter_upwards [hg] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  have hw2 : w.val ∈ closure (LinearMap.range (ofC1Jet (n := n) (M := M) (p := p)) :
      Set (AmbientJet (n := n) (M := M) p)) := w.property
  have hex : ∀ k : ℕ, ∃ v : c1Submodule n M,
      dist (ofC1Jet (p := p) v) w.val < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hw2 (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨v, by rwa [dist_comm]⟩
  choose vSeq hvSeq using hex
  have htend : Tendsto (fun k ↦ ofC1Jet (n := n) (M := M) (p := p) (vSeq k)) atTop (𝓝 w.val) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hvSeq k).trans_le
      ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hk 1) |>.trans hN.le)⟩
  have hdiff_u (k : ℕ) :
      Integrable (fun x ↦ |(vSeq k).val x - u x| ^ p) dV ∧
      ∫ x, |(vSeq k).val x - u x| ^ p ∂dV =
        ‖jetValL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val)‖ ^ p := by
    have hlp := Lp.memLp (jetValL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val))
    have hint0 : Integrable
        (fun x ↦ ‖jetValL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val) x‖ ^ p) dV := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hlp.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
    have hae : (fun x ↦ ‖jetValL (n := n) (M := M) (ofC1Jet (p :=
        p) (vSeq k) - w.val) x‖ ^ p) =ᵐ[dV]
        fun x ↦ |(vSeq k).val x - u x| ^ p := by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (jetValL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k)))
          (jetValL (n := n) (M := M) w.val), jetValL_ofC1Jet_ae (p :=
              p) (vSeq k), hu] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    refine ⟨hint0.congr hae, ?_⟩
    rw [← integral_congr_ae hae]
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
        (jetValL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val))
  have hdiff_g (k : ℕ) :
      Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq k).val x - g x‖ ^ p) dV ∧
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq k).val x - g x‖ ^ p ∂dV =
        ‖jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val)‖ ^ p := by
    have hlp := Lp.memLp (jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val))
    have hint0 : Integrable
        (fun x ↦ ‖jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val) x‖ ^ p) dV := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hlp.integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
    have hae :
        (fun x ↦ ‖jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val) x‖ ^ p) =ᵐ[dV]
        fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (vSeq k).val x - g x‖ ^ p := by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k)))
          (jetGradL (n := n) (M := M) w.val), jetGradL_ofC1Jet_ae (p := p) (vSeq k), hg]
        with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, ← map_sub, LinearIsometryEquiv.norm_map]
    refine ⟨hint0.congr hae, ?_⟩
    rw [← integral_congr_ae hae]
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
        (jetGradL (n := n) (M := M) (ofC1Jet (p := p) (vSeq k) - w.val))
  have hsub0 : Tendsto (fun k ↦ ofC1Jet (n := n) (M := M) (p :=
      p) (vSeq k) - w.val) atTop (𝓝 0) := by
    simpa only [sub_self] using htend.sub (tendsto_const_nhds (x := w.val))
  rw [hasWeakMGradientLp_iff]
  refine ⟨hu_lp, hg_lp, fun k ↦ (vSeq k).val, fun k ↦ mem_c1Submodule_iff.mp (vSeq k).property,
    fun k ↦ (hdiff_u k).1, fun k ↦ (hdiff_g k).1, ?_, ?_⟩
  · change Tendsto (fun k ↦ ∫ x, |(vSeq k).val x - u x| ^ p ∂dV) atTop (𝓝 0)
    simp_rw [(hdiff_u _).2]
    have h1 := ((jetValL (n := n) (M := M)).continuous.tendsto 0).comp hsub0
    rw [map_zero] at h1
    simpa [Real.zero_rpow hp0.ne'] using
      ((continuous_norm.tendsto 0).comp h1).rpow_const (Or.inr hp0.le)
  · change Tendsto (fun k ↦ ∫ x, ‖mgradient (𝓡∂ (n + 1)) (vSeq k).val x - g x‖ ^ p ∂dV) atTop (𝓝 0)
    simp_rw [(hdiff_g _).2]
    have h1 := ((jetGradL (n := n) (M := M)).continuous.tendsto 0).comp hsub0
    rw [map_zero] at h1
    simpa [Real.zero_rpow hp0.ne'] using
      ((continuous_norm.tendsto 0).comp h1).rpow_const (Or.inr hp0.le)

/-- Congruence of `HasWeakMGradientLp` under almost-everywhere equality (`1 < p`). -/
theorem HasWeakMGradientLp.congr_ae {p : ℝ} (hp : 1 < p)
    {u u' : M → ℝ} {g g' : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hu : u =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] u')
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M), g x = g' x) :
    HasWeakMGradientLp (𝓡∂ (n + 1)) p u' g' := by
  let _ := fact_one_le_ofReal hp
  obtain ⟨w, hwv, hwg⟩ := exists_mem_sobolevSubmodule_of_hasWeakMGradientLp hp h
  refine hasWeakMGradientLp_of_mem_sobolevSubmodule hp w (hwv.trans hu) ?_
  filter_upwards [hwg, hg] with x h1 h2
  rw [h1, h2]

/-- Additivity of `HasWeakMGradientLp` on compact manifolds with boundary (`1 < p`). -/
theorem HasWeakMGradientLp.add {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientLp (𝓡∂ (n + 1)) p u₁ g₁)
    (h₂ : HasWeakMGradientLp (𝓡∂ (n + 1)) p u₂ g₂) :
    HasWeakMGradientLp (𝓡∂ (n + 1)) p (u₁ + u₂) (g₁ + g₂) := by
  let _ := fact_one_le_ofReal hp
  obtain ⟨w₁, hv₁, hg₁⟩ := exists_mem_sobolevSubmodule_of_hasWeakMGradientLp hp h₁
  obtain ⟨w₂, hv₂, hg₂⟩ := exists_mem_sobolevSubmodule_of_hasWeakMGradientLp hp h₂
  refine hasWeakMGradientLp_of_mem_sobolevSubmodule hp (w₁ + w₂) ?_ ?_
  · rw [Submodule.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (jetValL (n := n) (M := M) w₁.val) (jetValL (n := n) (M :=
        M) w₂.val),
      hv₁, hv₂] with x ha h1 h2
    rw [ha, Pi.add_apply, Pi.add_apply, h1, h2]
  · rw [Submodule.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (jetGradL (n := n) (M := M) w₁.val)
        (jetGradL (n := n) (M := M) w₂.val), hg₁, hg₂] with x ha h1 h2
    rw [ha, Pi.add_apply, Pi.add_apply, h1, h2, map_add]

/-- Negation preserves `HasWeakMGradientLp`. -/
theorem HasWeakMGradientLp.neg {p : ℝ}
    {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g) :
    HasWeakMGradientLp (𝓡∂ (n + 1)) p (-u) (-g) := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Subtraction preserves `HasWeakMGradientLp` on compact manifolds with boundary (`1 < p`). -/
theorem HasWeakMGradientLp.sub {p : ℝ} (hp : 1 < p)
    {u₁ u₂ : M → ℝ} {g₁ g₂ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (h₁ : HasWeakMGradientLp (𝓡∂ (n + 1)) p u₁ g₁)
    (h₂ : HasWeakMGradientLp (𝓡∂ (n + 1)) p u₂ g₂) :
    HasWeakMGradientLp (𝓡∂ (n + 1)) p (u₁ - u₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hp h₂.neg

/-- Elementary Young bound `a ^ (p - 1) * b ≤ a ^ p + b ^ p` for `a, b ≥ 0` and `1 < p`. -/
theorem rpow_sub_one_mul_le_rpow_add_rpow {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  rcases le_total a b with hab | hba
  · calc a ^ (p - 1) * b ≤ b ^ (p - 1) * b :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hp1) hb
      _ = b ^ p := by
          rcases eq_or_lt_of_le hb with rfl | hbpos
          · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
          · rw [← Real.rpow_add_one hbpos.ne' (p - 1)]; congr 1; ring
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · calc a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
          mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg ha _)
      _ = a ^ p := by
          rcases eq_or_lt_of_le ha with rfl | hapos
          · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
          · rw [← Real.rpow_add_one hapos.ne' (p - 1)]; congr 1; ring
      _ ≤ a ^ p + b ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hb p)

/-- Integrability of the `p`-Laplace pairing `x ↦ ⟪pLaplaceVec p (g x + t • gφ x), gφ x⟫` for
any weak `W^{1,p}` pairs `(u, g)`, `(φ, gφ)` and scalar `t : ℝ`. -/
theorem integrable_inner_pLaplaceVec_add_smul {p : ℝ} (hp : 1 < p)
    {u φ : M → ℝ} {g gφ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hφ : HasWeakMGradientLp (𝓡∂ (n + 1)) p φ gφ) (t : ℝ) :
    Integrable
      (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hsum : HasWeakMGradientLp (𝓡∂ (n + 1)) p (u + t • φ) (g + t • gφ) :=
    hg.add hp (hφ.smul t)
  have hmeas_sum := aestronglyMeasurable_borelFrame_of_hasWeakMGradientLp hp hsum
  have hmeas_φ := aestronglyMeasurable_borelFrame_of_hasWeakMGradientLp hp hφ
  have hmeas : AEStronglyMeasurable
      (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x)) dV := by
    have heq : (fun x ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) (gφ x)) =
        fun x ↦ inner ℝ
          (TauCeti.PDE.pLaplaceVec p (borelFrame (n := n) (M := M) x ((g + t • gφ) x)))
          (borelFrame (n := n) (M := M) x (gφ x)) := by
      ext x
      have hJ : borelFrame (n := n) (M := M) x (TauCeti.PDE.pLaplaceVec p (g x + t • gφ x)) =
          TauCeti.PDE.pLaplaceVec p (borelFrame (n := n) (M := M) x ((g + t • gφ) x)) := by
        rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.pLaplaceVec_def, map_smul,
          LinearIsometryEquiv.norm_map]
        rfl
      rw [← hJ, LinearIsometryEquiv.inner_map_map]
    rw [heq]
    have hcont : Continuous (fun q : ModelE n × ModelE n ↦
        inner ℝ (TauCeti.PDE.pLaplaceVec p q.1) q.2) :=
      ((TauCeti.PDE.continuous_pLaplaceVec hp).comp continuous_fst).inner continuous_snd
    exact hcont.comp_aestronglyMeasurable (hmeas_sum.prodMk hmeas_φ)
  have hdom : Integrable (fun x ↦ ‖(g + t • gφ) x‖ ^ p + ‖gφ x‖ ^ p) dV :=
    (hsum.integrable_norm_rpow (zero_lt_one.trans hp)).add
      (hφ.integrable_norm_rpow (zero_lt_one.trans hp))
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (TauCeti.PDE.abs_inner_pLaplaceVec_le hp _ _).trans
    (rpow_sub_one_mul_le_rpow_add_rpow hp (norm_nonneg _) (norm_nonneg _))

/-! ### 4. Zero-energy constancy on connected compact manifolds with boundary -/

/-- **Zero-energy constancy**: on a compact connected Riemannian `(n + 1)`-manifold with (possibly
empty) smooth boundary, any weak `W^{1,p}` pair (`1 < p`) with `∫ ‖g‖ ^ p dV = 0` has `u` almost
everywhere equal to a constant. -/
theorem exists_ae_eq_const_of_hasWeakMGradientLp_zero_energy [ConnectedSpace M] {p : ℝ}
    (hp : 1 < p) {u : M → ℝ} {g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hg : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g)
    (hzero : ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0) :
    ∃ a : ℝ, u =ᵐ[TauCeti.riemannianVolume (𝓡∂ (n + 1)) M] fun _ ↦ a := by
  classical
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  have hlocal : ∀ c ∈ (univ : Set M),
      ∃ a : ℝ, ∃ U ∈ 𝓝 c, ∀ᵐ x ∂dV.restrict U, u x = a := fun c _ ↦ by
    set φ := extChartAt (𝓡∂ (n + 1)) c
    set L := halfSpaceSplitEquiv n
    set y₀ := φ c
    obtain ⟨C₁, hC₁, r, hr, hball_sub, hbounds⟩ :=
      exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) (M := M) c
    obtain ⟨κ, hκpos, hhaar⟩ :=
      exists_haar_factor_setLIntegral_riemannianVolume (I := 𝓡∂ (n + 1)) (M := M)
        L.toContinuousLinearEquiv
    set ρc := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c
    have hρc : 0 < ρc :=
      TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
    let H_open : Set (ModelE n) := {y | 0 < y 0}
    have hH_open : IsOpen H_open :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
    have hH_conv : Convex ℝ H_open := fun x hx y hy a b ha hb hab ↦ by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simpa [H_open, show b = 1 by linarith] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hapos hx) (mul_nonneg hb (le_of_lt hy))
    let U_c : Set (ModelE n) := ball y₀ r ∩ H_open
    have hU_open : IsOpen U_c := isOpen_ball.inter hH_open
    have hU_conv : Convex ℝ U_c := (convex_ball y₀ r).inter hH_conv
    have hU_sub_range : U_c ⊆ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) := by
      intro y ⟨hyb, hy0⟩
      change 0 < y 0 at hy0
      refine ⟨ball_subset_ball (by linarith) hyb, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt hy0
    have hU_sub_target : U_c ⊆ φ.target := hU_sub_range.trans hball_sub
    have hU_ne : U_c.Nonempty := by
      let y₁ : ModelE n := y₀ + (r / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
      refine ⟨y₁, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have hsub : y₁ - y₀ = (r / 2) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
          simp [y₁]
        have hsingle : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hsingle, mul_one]
        linarith
      · change 0 < y₁ 0
        have hy0_nn : 0 ≤ y₀ 0 := by
          have hm : y₀ ∈ range (𝓡∂ (n + 1)) :=
            extChartAt_target_subset_range c (mem_extChartAt_target c)
          rwa [range_modelWithCornersEuclideanHalfSpace] at hm
        have hy10 : y₁ 0 = y₀ 0 + r / 2 := by simp [y₁]
        linarith
    let Ω_c : Set (SplitF n) := L '' U_c
    have hΩ_open : IsOpen Ω_c := L.toHomeomorph.isOpenMap U_c hU_open
    have hΩ_conv : Convex ℝ Ω_c := hU_conv.linear_image L.toLinearMap
    have hΩ_bdd : IsBounded Ω_c := by
      refine (isBounded_ball (x := L y₀) (r := r)).subset ?_
      rintro _ ⟨y, ⟨hyb, _⟩, rfl⟩
      simpa [L.dist_map] using hyb
    have hΩ_ne : Ω_c.Nonempty := hU_ne.image L
    have hΩ_pos : (volume : Measure (SplitF n)) Ω_c ≠ 0 :=
      Measure.IsOpenPosMeasure.open_pos Ω_c hΩ_open hΩ_ne
    have hΩ_fin : (volume : Measure (SplitF n)) Ω_c < ⊤ := hΩ_bdd.measure_lt_top
    have hΩ_symm : L.toContinuousLinearEquiv.symm '' Ω_c = U_c := by
      ext y; simp only [Ω_c, mem_image]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
        fun hy ↦ ⟨L y, ⟨y, hy, rfl⟩, L.toContinuousLinearEquiv.symm_apply_apply y⟩⟩
    let V_c : Set M := φ.source ∩ φ ⁻¹' ball y₀ r
    let V_c0 : Set M := φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' Ω_c
    have hV_open : IsOpen V_c := isOpen_extChartAt_preimage' c isOpen_ball
    have hcV : c ∈ V_c := ⟨mem_extChartAt_source c, mem_ball_self hr⟩
    have hV0_eq : V_c0 = φ.source ∩ φ ⁻¹' U_c := by
      ext x
      simp only [V_c0, mem_inter_iff, mem_preimage, Function.comp_apply, Ω_c,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, mem_image]
      constructor
      · rintro ⟨hx, y, hy, hLy⟩; exact ⟨hx, (L.injective hLy) ▸ hy⟩
      · rintro ⟨hx, hxU⟩; exact ⟨hx, φ x, hxU, rfl⟩
    have hV0_open : IsOpen V_c0 := hV0_eq ▸ isOpen_extChartAt_preimage' c hU_open
    have hV0_sub_V : V_c0 ⊆ V_c :=
      hV0_eq ▸ inter_subset_inter_right _ (preimage_mono inter_subset_left)
    have hdiff_null : dV (V_c \ V_c0) = 0 := by
      have hS_ne : TauCeti.euclideanHalfSpaceBoundary n ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈
            TauCeti.euclideanHalfSpaceBoundary n := htop.symm ▸ Submodule.mem_top
        have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 :=
          TauCeti.mem_euclideanHalfSpaceBoundary.mp hmem
        simp at h0
      refine riemannianVolume_eq_zero_of_image_subset_submodule (I := 𝓡∂ (n + 1)) c
        (sdiff_subset.trans inter_subset_left)
        (hV_open.measurableSet.diff hV0_open.measurableSet) hS_ne ?_
      rintro _ ⟨x, ⟨⟨hxsrc, hxb⟩, hxn0⟩, rfl⟩
      rw [SetLike.mem_coe, TauCeti.mem_euclideanHalfSpaceBoundary]
      have hge : 0 ≤ (φ x) 0 := by
        have hm : φ x ∈ range (𝓡∂ (n + 1)) := extChartAt_target_subset_range c (φ.map_source hxsrc)
        rwa [range_modelWithCornersEuclideanHalfSpace] at hm
      have hnotgt : ¬ 0 < (φ x) 0 := fun hgt ↦ hxn0 (hV0_eq.symm ▸ ⟨hxsrc, hxb, hgt⟩)
      linarith
    have hdV_res_eq : dV.restrict V_c = dV.restrict V_c0 := by
      refine le_antisymm ?_ (Measure.restrict_mono hV0_sub_V le_rfl)
      have hcov : V_c ⊆ V_c0 ∪ (V_c \ V_c0) := fun x hx ↦
        if h : x ∈ V_c0 then Or.inl h else Or.inr ⟨hx, h⟩
      calc dV.restrict V_c ≤ dV.restrict (V_c0 ∪ (V_c \ V_c0)) := Measure.restrict_mono hcov le_rfl
        _ ≤ dV.restrict V_c0 + dV.restrict (V_c \ V_c0) := Measure.restrict_union_le _ _
        _ = dV.restrict V_c0 := by rw [Measure.restrict_eq_zero.mpr hdiff_null, add_zero]
    set Kρ : ℝ≥0∞ := (κ : ℝ≥0∞) * ENNReal.ofReal (ρc / 2)⁻¹
    have hKρ_ne_top : Kρ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hdom_lint (ψ : M → ℝ≥0∞) :
        ∫⁻ z in Ω_c, ψ (φ.symm (L.symm z)) ∂volume ≤ Kρ * ∫⁻ x, ψ x ∂dV := by
      have h1 : ∫⁻ z in Ω_c, ψ (φ.symm (L.symm z)) ∂volume ≤
          ENNReal.ofReal (ρc / 2)⁻¹ * ∫⁻ z in Ω_c,
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
              ψ (φ.symm (L.symm z)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_
        rw [← mul_assoc]
        refine le_mul_of_one_le_left bot_le ?_
        have hyU : L.symm z ∈ U_c := hΩ_symm ▸ mem_image_of_mem _ hz
        calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ρc / 2)⁻¹ * (ρc / 2)) := by
                rw [inv_mul_cancel₀ (half_pos hρc).ne', ENNReal.ofReal_one]
          _ = ENNReal.ofReal (ρc / 2)⁻¹ * ENNReal.ofReal (ρc / 2) :=
                ENNReal.ofReal_mul (by positivity)
          _ ≤ ENNReal.ofReal (ρc / 2)⁻¹ *
                ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
                  (φ.symm (L.symm z))) :=
                mul_le_mul_of_nonneg_left
                  (ENNReal.ofReal_le_ofReal (hbounds _ (hU_sub_range hyU)).2.1.le) bot_le
      have h2 := hhaar c hΩ_open (hΩ_symm.symm ▸ hU_sub_target) ψ
      have h3 : ∫⁻ z in Ω_c,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
            ψ (φ.symm (L.symm z)) ∂volume =
          (κ : ℝ≥0∞) * ∫⁻ x in V_c0, ψ x ∂dV := by
        rw [h2, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hκpos.ne')
          ENNReal.coe_ne_top, one_mul]
        rfl
      calc ∫⁻ z in Ω_c, ψ (φ.symm (L.symm z)) ∂volume
          ≤ ENNReal.ofReal (ρc / 2)⁻¹ * ((κ : ℝ≥0∞) * ∫⁻ x in V_c0, ψ x ∂dV) := h3 ▸ h1
        _ = Kρ * ∫⁻ x in V_c0, ψ x ∂dV := by
            simp only [Kρ]; rw [← mul_assoc, mul_comm (ENNReal.ofReal (ρc / 2)⁻¹)]
        _ ≤ Kρ * ∫⁻ x, ψ x ∂dV := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le
    have hg_ae0 : ∀ᵐ x ∂dV, g x = 0 := by
      have h0 : (fun x ↦ ‖g x‖ ^ p) =ᵐ[dV] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (hg.integrable_norm_rpow hp0)).mp hzero
      filter_upwards [h0] with x hx
      have hnp : ‖g x‖ ^ p = 0 := hx
      have hn0 : ‖g x‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hnp
      exact norm_eq_zero.mp hn0
    obtain ⟨hu_lp, _, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ :=
      (hasWeakMGradientLp_iff ..).mp hg
    let v : SplitF n → ℝ := fun z ↦ u (φ.symm (L.symm z))
    let vSeq (k : ℕ) : SplitF n → ℝ := fun z ↦ uSeq k (φ.symm (L.symm z))
    have hvSeq_c1 (k : ℕ) : ContDiffOn ℝ 1 (vSeq k) Ω_c := by
      have h1 : ContDiffOn ℝ 1 (uSeq k ∘ φ.symm) U_c :=
        (((huSeq k).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).mono hU_sub_target
      exact h1.comp L.symm.toContinuousLinearMap.contDiff.contDiffOn
        (fun z hz ↦ hΩ_symm ▸ mem_image_of_mem _ hz)
    have hv_err (k : ℕ) :
        ∫⁻ z in Ω_c, ‖vSeq k z - v z‖ₑ ^ p ∂volume ≤
          Kρ * ENNReal.ofReal (∫ x, |uSeq k x - u x| ^ p ∂dV) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_u k)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      have heq : (fun x ↦ ENNReal.ofReal (|uSeq k x - u x| ^ p)) =
          fun x ↦ ‖uSeq k x - u x‖ₑ ^ p := by
        ext x
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, Real.eNorm_eq_ofReal_abs]
      rw [heq]
      exact hdom_lint (fun x ↦ ‖uSeq k x - u x‖ₑ ^ p)
    have hdv_err (k : ℕ) :
        ∫⁻ z in Ω_c, ‖fderiv ℝ (vSeq k) z‖ₑ ^ p ∂volume ≤
          ENNReal.ofReal C₁ ^ p * Kρ *
            ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV) := by
      have hgrad_int_eq :
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ ^ p ∂dV =
            ∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV := by
        refine integral_congr_ae ?_
        filter_upwards [hg_ae0] with x hx
        rw [hx, sub_zero]
      have hgrad_int : Integrable (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ ^ p) dV := by
        refine (hint_g k).congr ?_
        filter_upwards [hg_ae0] with x hx
        rw [hx, sub_zero]
      rw [← hgrad_int_eq, ofReal_integral_eq_lintegral_ofReal hgrad_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      have heq : (fun x ↦ ENNReal.ofReal (‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ ^ p)) =
          fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ₑ ^ p := by
        ext x
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
      rw [heq, mul_assoc]
      calc ∫⁻ z in Ω_c, ‖fderiv ℝ (vSeq k) z‖ₑ ^ p ∂volume
          ≤ ∫⁻ z in Ω_c, ENNReal.ofReal C₁ ^ p *
              ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (L.symm z))‖ₑ ^ p ∂volume := by
            refine setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_
            have hyU : L.symm z ∈ U_c := hΩ_symm ▸ mem_image_of_mem _ hz
            have hcomp_fd : fderiv ℝ (vSeq k) z =
                (fderiv ℝ (uSeq k ∘ φ.symm) (L.symm z)).comp L.symm.toContinuousLinearMap :=
              L.symm.toContinuousLinearEquiv.comp_right_fderiv (f := uSeq k ∘ φ.symm) (x := z)
            have hle : ‖fderiv ℝ (vSeq k) z‖ ≤
                C₁ * ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (L.symm z))‖ := by
              rw [hcomp_fd]
              calc ‖(fderiv ℝ (uSeq k ∘ φ.symm) (L.symm z)).comp L.symm.toContinuousLinearMap‖
                  ≤ ‖fderiv ℝ (uSeq k ∘ φ.symm) (L.symm z)‖ *
                      ‖(L.symm.toContinuousLinearMap : SplitF n →L[ℝ] ModelE n)‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ ‖fderiv ℝ (uSeq k ∘ φ.symm) (L.symm z)‖ * 1 :=
                    mul_le_mul_of_nonneg_left L.symm.toLinearIsometry.norm_toContinuousLinearMap_le
                      (norm_nonneg _)
                _ = ‖fderiv ℝ (uSeq k ∘ φ.symm) (L.symm z)‖ := mul_one _
                _ ≤ C₁ * ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (L.symm z))‖ :=
                    (hbounds _ (hU_sub_range hyU)).1 (uSeq k)
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            refine ENNReal.rpow_le_rpow ?_ hp0.le
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC₁.le]
            exact ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal C₁ ^ p *
              ∫⁻ z in Ω_c, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) (φ.symm (L.symm z))‖ₑ ^ p ∂volume :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal C₁ ^ p *
              (Kρ * ∫⁻ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ₑ ^ p ∂dV) :=
            mul_le_mul_of_nonneg_left
              (hdom_lint (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x‖ₑ ^ p)) bot_le
    let aSeq (k : ℕ) : ℝ := ⨍ z in Ω_c, vSeq k z ∂volume
    set C_PW : ℝ≥0∞ := ENNReal.ofReal
      (((volume : Measure (SplitF n)).real (ball (0 : SplitF n) 1) *
        diam Ω_c ^ (finrank ℝ (SplitF n) + 1) / (volume : Measure (SplitF n)).real Ω_c) ^ p)
    have hPW (k : ℕ) :
        ∫⁻ z in Ω_c, ‖vSeq k z - aSeq k‖ₑ ^ p ∂volume ≤
          C_PW * ∫⁻ z in Ω_c, ‖fderiv ℝ (vSeq k) z‖ₑ ^ p ∂volume :=
      TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex hΩ_conv hΩ_bdd
        (hvSeq_c1 k) subset_rfl hΩ_pos hp1
    let chartInv : SplitF n → M := Ω_c.piecewise (φ.symm ∘ L.symm) (fun _ ↦ c)
    have hchartInv_meas : Measurable chartInv := by
      have hcont : ContinuousOn (φ.symm ∘ L.symm) Ω_c :=
        (continuousOn_extChartAt_symm c).comp L.symm.continuous.continuousOn
          (fun z hz ↦ hU_sub_target (hΩ_symm ▸ mem_image_of_mem _ hz))
      exact hcont.measurable_piecewise continuousOn_const hΩ_open.measurableSet
    have hmap_inv : ((volume : Measure (SplitF n)).restrict Ω_c).map chartInv ≤ Kρ • dV := by
      refine Measure.le_iff.2 fun s hs ↦ ?_
      rw [Measure.map_apply hchartInv_meas hs, smul_apply, smul_eq_mul,
        ← lintegral_indicator_one (hchartInv_meas hs), ← lintegral_indicator_one hs]
      have hcongr : ∫⁻ z in Ω_c, (chartInv ⁻¹' s).indicator 1 z ∂volume =
          ∫⁻ z in Ω_c, s.indicator 1 (φ.symm (L.symm z)) ∂volume := by
        refine setLIntegral_congr_fun hΩ_open.measurableSet fun z hz ↦ ?_
        simp only [chartInv, Set.indicator_apply, mem_preimage, Set.piecewise_eq_of_mem _ _ _ hz,
          Function.comp_apply, Pi.one_apply]
      rw [hcongr]
      exact hdom_lint (s.indicator 1)
    have hv_meas : AEStronglyMeasurable v ((volume : Measure (SplitF n)).restrict Ω_c) := by
      have hqmp := QuasiMeasurePreserving.of_map_le_smul hchartInv_meas.aemeasurable hmap_inv
      have h1 : AEStronglyMeasurable (u ∘ chartInv) ((volume : Measure (SplitF n)).restrict Ω_c) :=
        hu_lp.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
      simp only [Function.comp_apply, chartInv, Set.piecewise_eq_of_mem _ _ _ hz, v]
    have hvSeq_meas (k : ℕ) :
        AEStronglyMeasurable (vSeq k) ((volume : Measure (SplitF n)).restrict Ω_c) :=
      (hvSeq_c1 k).continuousOn.aestronglyMeasurable hΩ_open.measurableSet
    let J (k : ℕ) : ℝ≥0∞ := ∫⁻ z in Ω_c, ‖vSeq k z - v z‖ₑ ^ p ∂volume
    let I (k : ℕ) : ℝ≥0∞ := ∫⁻ z in Ω_c, ‖vSeq k z - aSeq k‖ₑ ^ p ∂volume
    have hJ0 : Tendsto J atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun k ↦ Kρ * ENNReal.ofReal (∫ x, |uSeq k x - u x| ^ p ∂dV)) ?_
        (fun _ ↦ bot_le) hv_err
      have hof := ENNReal.continuous_ofReal.tendsto 0 |>.comp hconv_u
      rw [ENNReal.ofReal_zero] at hof
      simpa using (ENNReal.Tendsto.const_mul hof (Or.inr hKρ_ne_top))
    have hI0 : Tendsto I atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun k ↦ C_PW * (ENNReal.ofReal C₁ ^ p * Kρ *
          ENNReal.ofReal (∫ x, ‖mgradient (𝓡∂ (n + 1)) (uSeq k) x - g x‖ ^ p ∂dV))) ?_
        (fun _ ↦ bot_le) (fun k ↦ (hPW k).trans (mul_le_mul_of_nonneg_left (hdv_err k) bot_le))
      have hof := ENNReal.continuous_ofReal.tendsto 0 |>.comp hconv_g
      rw [ENNReal.ofReal_zero] at hof
      have hCfin : ENNReal.ofReal C₁ ^ p * Kρ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) hKρ_ne_top
      have h1 := ENNReal.Tendsto.const_mul hof (Or.inr hCfin)
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top : C_PW ≠ ⊤))
      simpa using h2
    have hpow4 (t₁ t₂ t₃ t₄ : ℝ) :
        ENNReal.ofReal (|t₁ + t₂ + t₃ + t₄| ^ p) ≤
          ENNReal.ofReal ((4 : ℝ) ^ p) *
            (‖t₁‖ₑ ^ p + ‖t₂‖ₑ ^ p + ‖t₃‖ₑ ^ p + ‖t₄‖ₑ ^ p) := by
      set m := max (max |t₁| |t₂|) (max |t₃| |t₄|)
      have hm0 : 0 ≤ m := le_trans (abs_nonneg t₁) ((le_max_left _ _).trans (le_max_left _ _))
      have htri : |t₁ + t₂ + t₃ + t₄| ≤ 4 * m := by
        have h1 : |t₁| ≤ m := (le_max_left _ _).trans (le_max_left _ _)
        have h2 : |t₂| ≤ m := (le_max_right _ _).trans (le_max_left _ _)
        have h3 : |t₃| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
        have h4 : |t₄| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
        linarith [abs_add_le (t₁ + t₂ + t₃) t₄, abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
      have hm_pow : m ^ p ≤ |t₁| ^ p + |t₂| ^ p + |t₃| ^ p + |t₄| ^ p := by
        have hnn (t : ℝ) : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg _) p
        have h4 : ∀ t, t = |t₁| ∨ t = |t₂| ∨ t = |t₃| ∨ t = |t₄| →
            t ^ p ≤ |t₁| ^ p + |t₂| ^ p + |t₃| ^ p + |t₄| ^ p := by
          rintro _ (rfl | rfl | rfl | rfl) <;> linarith [hnn t₁, hnn t₂, hnn t₃, hnn t₄]
        refine h4 m ?_
        rcases max_choice (max |t₁| |t₂|) (max |t₃| |t₄|) with h | h
        · rcases max_choice |t₁| |t₂| with h' | h' <;> simp [m, h, h']
        · rcases max_choice |t₃| |t₄| with h' | h' <;> simp [m, h, h']
      have hreal : |t₁ + t₂ + t₃ + t₄| ^ p ≤
          (4 : ℝ) ^ p * (|t₁| ^ p + |t₂| ^ p + |t₃| ^ p + |t₄| ^ p) :=
        (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
          ((Real.mul_rpow (by positivity) hm0).le.trans
            (mul_le_mul_of_nonneg_left hm_pow (by positivity)))
      have hof := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t₁) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t₂) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t₃) hp0.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t₄) hp0.le] at hof
      simpa only [Real.eNorm_eq_ofReal_abs] using hof
    have hconst_diff (k l : ℕ) :
        ENNReal.ofReal (|aSeq k - aSeq l| ^ p) * (volume : Measure (SplitF n)) Ω_c ≤
          ENNReal.ofReal ((4 : ℝ) ^ p) * (I k + J k + J l + I l) := by
      have hm1 : AEMeasurable (fun z ↦ ‖vSeq k z - aSeq k‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) :=
        ((hvSeq_meas k).sub aestronglyMeasurable_const).eNorm.pow_const p
      have hm2 : AEMeasurable (fun z ↦ ‖vSeq k z - v z‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) :=
        ((hvSeq_meas k).sub hv_meas).eNorm.pow_const p
      have hm3 : AEMeasurable (fun z ↦ ‖vSeq l z - v z‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) :=
        ((hvSeq_meas l).sub hv_meas).eNorm.pow_const p
      have hm12 : AEMeasurable (fun z ↦ ‖vSeq k z - aSeq k‖ₑ ^ p + ‖vSeq k z - v z‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) := hm1.add hm2
      have hm123 : AEMeasurable
          (fun z ↦ ‖vSeq k z - aSeq k‖ₑ ^ p + ‖vSeq k z - v z‖ₑ ^ p + ‖vSeq l z - v z‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) := hm12.add hm3
      calc ENNReal.ofReal (|aSeq k - aSeq l| ^ p) * (volume : Measure (SplitF n)) Ω_c
          = ∫⁻ _z in Ω_c, ENNReal.ofReal (|aSeq k - aSeq l| ^ p) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Ω_c, ENNReal.ofReal ((4 : ℝ) ^ p) *
              (‖vSeq k z - aSeq k‖ₑ ^ p + ‖vSeq k z - v z‖ₑ ^ p +
                ‖vSeq l z - v z‖ₑ ^ p + ‖vSeq l z - aSeq l‖ₑ ^ p) ∂volume := by
            refine setLIntegral_mono' hΩ_open.measurableSet fun z _ ↦ ?_
            have hid : aSeq k - aSeq l =
                -(vSeq k z - aSeq k) + (vSeq k z - v z) + -(vSeq l z - v z) +
                  (vSeq l z - aSeq l) := by ring
            have hstep := hpow4 (-(vSeq k z - aSeq k)) (vSeq k z - v z)
              (-(vSeq l z - v z)) (vSeq l z - aSeq l)
            simpa only [← hid, eNorm_neg] using hstep
        _ = ENNReal.ofReal ((4 : ℝ) ^ p) * (I k + J k + J l + I l) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left' hm123, lintegral_add_left' hm12, lintegral_add_left' hm1]
    have ha_cauchy : CauchySeq aSeq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hthr_pos : (0 : ℝ≥0∞) <
          ENNReal.ofReal (ε ^ p) * (volume : Measure (SplitF n)) Ω_c /
            (ENNReal.ofReal ((4 : ℝ) ^ p) * 4) := by
        refine ENNReal.div_pos ?_ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε p)).ne' hΩ_pos).ne'
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI0.eventually (Iio_mem_nhds hthr_pos))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hJ0.eventually (Iio_mem_nhds hthr_pos))
      refine ⟨max N₁ N₂, fun k hk l hl ↦ ?_⟩
      have hIk := hN₁ k (le_of_max_le_left hk)
      have hIl := hN₁ l (le_of_max_le_left hl)
      have hJk := hN₂ k (le_of_max_le_right hk)
      have hJl := hN₂ l (le_of_max_le_right hl)
      have h4pos : (ENNReal.ofReal ((4 : ℝ) ^ p)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hlt_enn :
          ENNReal.ofReal (|aSeq k - aSeq l| ^ p) * (volume : Measure (SplitF n)) Ω_c <
            ENNReal.ofReal (ε ^ p) * (volume : Measure (SplitF n)) Ω_c := by
        set T := ENNReal.ofReal (ε ^ p) * (volume : Measure (SplitF n)) Ω_c /
          (ENNReal.ofReal ((4 : ℝ) ^ p) * 4)
        have hsum_lt : I k + J k + J l + I l < 4 * T := by
          have h1 : I k + J k + J l + I l < T + T + T + T :=
            ENNReal.add_lt_add (ENNReal.add_lt_add (ENNReal.add_lt_add hIk hJk) hJl) hIl
          have h4T : T + T + T + T = 4 * T := by
            rw [show (4 : ℝ≥0∞) = 1 + 1 + 1 + 1 by norm_num, add_mul, add_mul, add_mul, one_mul]
          exact h1.trans_eq h4T
        calc ENNReal.ofReal (|aSeq k - aSeq l| ^ p) * (volume : Measure (SplitF n)) Ω_c
            ≤ ENNReal.ofReal ((4 : ℝ) ^ p) * (I k + J k + J l + I l) := hconst_diff k l
          _ < ENNReal.ofReal ((4 : ℝ) ^ p) * (4 * T) :=
              (ENNReal.mul_lt_mul_iff_right h4pos ENNReal.ofReal_ne_top).mpr hsum_lt
          _ = (ENNReal.ofReal ((4 : ℝ) ^ p) * 4) * T := (mul_assoc _ _ _).symm
          _ = ENNReal.ofReal (ε ^ p) * (volume : Measure (SplitF n)) Ω_c :=
              ENNReal.mul_div_cancel (mul_ne_zero h4pos (by simp))
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
      have hlt_pow : |aSeq k - aSeq l| ^ p < ε ^ p :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε p)).mp
          ((ENNReal.mul_lt_mul_iff_left hΩ_pos hΩ_fin.ne).mp hlt_enn)
      have hlt_abs : |aSeq k - aSeq l| < ε := by
        have := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) p) hlt_pow (inv_pos.mpr hp0)
        rwa [Real.rpow_rpow_inv (abs_nonneg _) hp0.ne',
          Real.rpow_rpow_inv hε.le hp0.ne'] at this
      simpa only [Real.dist_eq] using hlt_abs
    obtain ⟨a, ha_lim⟩ := cauchySeq_tendsto_of_complete ha_cauchy
    have hv_eq_a_lint : ∫⁻ z in Ω_c, ‖v z - a‖ₑ ^ p ∂volume = 0 := by
      have hbound (k : ℕ) :
          ∫⁻ z in Ω_c, ‖v z - a‖ₑ ^ p ∂volume ≤
            ENNReal.ofReal ((4 : ℝ) ^ p) *
              (J k + I k +
                ENNReal.ofReal (|aSeq k - a| ^ p) * (volume : Measure (SplitF n)) Ω_c) := by
        have hm1 : AEMeasurable (fun z ↦ ‖vSeq k z - v z‖ₑ ^ p)
            ((volume : Measure (SplitF n)).restrict Ω_c) :=
          ((hvSeq_meas k).sub hv_meas).eNorm.pow_const p
        have hm2 : AEMeasurable (fun z ↦ ‖vSeq k z - aSeq k‖ₑ ^ p)
            ((volume : Measure (SplitF n)).restrict Ω_c) :=
          ((hvSeq_meas k).sub aestronglyMeasurable_const).eNorm.pow_const p
        have hm12 : AEMeasurable (fun z ↦ ‖vSeq k z - v z‖ₑ ^ p + ‖vSeq k z - aSeq k‖ₑ ^ p)
            ((volume : Measure (SplitF n)).restrict Ω_c) := hm1.add hm2
        calc ∫⁻ z in Ω_c, ‖v z - a‖ₑ ^ p ∂volume
            ≤ ∫⁻ z in Ω_c, ENNReal.ofReal ((4 : ℝ) ^ p) *
                (‖vSeq k z - v z‖ₑ ^ p + ‖vSeq k z - aSeq k‖ₑ ^ p +
                  ENNReal.ofReal (|aSeq k - a| ^ p) + 0) ∂volume := by
              refine setLIntegral_mono' hΩ_open.measurableSet fun z _ ↦ ?_
              have hid : v z - a = -(vSeq k z - v z) + (vSeq k z - aSeq k) + (aSeq k - a) + 0 := by
                ring
              have hstep := hpow4 (-(vSeq k z - v z)) (vSeq k z - aSeq k) (aSeq k - a) 0
              rw [← hid, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (v z - a)) hp0.le,
                ← Real.eNorm_eq_ofReal_abs, eNorm_neg, eNorm_zero, ENNReal.zero_rpow_of_pos hp0,
                Real.eNorm_eq_ofReal_abs (aSeq k - a),
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (aSeq k - a)) hp0.le] at hstep
              exact hstep
          _ = ENNReal.ofReal ((4 : ℝ) ^ p) *
                (J k + I k + ENNReal.ofReal (|aSeq k - a| ^ p) *
                  (volume : Measure (SplitF n)) Ω_c) := by
              simp_rw [add_zero]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left' hm12, lintegral_add_left' hm1, setLIntegral_const]
      have hrhs0 : Tendsto (fun k ↦ ENNReal.ofReal ((4 : ℝ) ^ p) *
          (J k + I k + ENNReal.ofReal (|aSeq k - a| ^ p) * (volume : Measure (SplitF n)) Ω_c))
          atTop (𝓝 0) := by
        have ha_diff : Tendsto (fun k ↦ |aSeq k - a| ^ p) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k ↦ |aSeq k - a|) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp
              (by simpa using ha_lim.sub (tendsto_const_nhds (x := a)))
          simpa [Real.zero_rpow hp0.ne'] using h1.rpow_const (Or.inr hp0.le)
        have ha_enn : Tendsto (fun k ↦ ENNReal.ofReal (|aSeq k - a| ^ p) *
            (volume : Measure (SplitF n)) Ω_c) atTop (𝓝 0) := by
          have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp ha_diff
          rw [ENNReal.ofReal_zero] at h1
          simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hΩ_fin.ne)
        have hsum := (hJ0.add hI0).add ha_enn
        rw [add_zero, add_zero] at hsum
        simpa using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
      exact le_antisymm
        (ge_of_tendsto' hrhs0 hbound |> fun h ↦ by simpa using h) bot_le
    have hv_ae_a : ∀ᵐ z ∂(volume : Measure (SplitF n)).restrict Ω_c, v z = a := by
      have hm : AEMeasurable (fun z ↦ ‖v z - a‖ₑ ^ p)
          ((volume : Measure (SplitF n)).restrict Ω_c) :=
        (hv_meas.sub aestronglyMeasurable_const).eNorm.pow_const p
      have h0 := (lintegral_eq_zero_iff' hm).mp hv_eq_a_lint
      filter_upwards [h0] with z hz
      have hnp : ‖v z - a‖ₑ ^ p = 0 := hz
      have hn0 : ‖v z - a‖ₑ = 0 := by
        by_contra hne
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (eNorm_ne_top)).ne' hnp
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hn0)
    have hu_lint0 : ∫⁻ x in V_c0, ‖u x - a‖ₑ ∂dV = 0 := by
      rw [hhaar c hΩ_open (hΩ_symm.symm ▸ hU_sub_target)]
      have hzero_rhs : ∫⁻ z in Ω_c,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
              (φ.symm (L.toContinuousLinearEquiv.symm z))) *
            ‖u (φ.symm (L.toContinuousLinearEquiv.symm z)) - a‖ₑ ∂volume = 0 := by
        rw [← lintegral_zero (μ := (volume : Measure (SplitF n)).restrict Ω_c)]
        refine lintegral_congr_ae (hv_ae_a.mono fun z hz ↦ ?_)
        simp only [v] at hz
        change ENNReal.ofReal _ * ‖u (φ.symm (L.symm z)) - a‖ₑ = 0
        simp [hz]
      rw [hzero_rhs, mul_zero]
    have hu_ae0 : ∀ᵐ x ∂dV.restrict V_c0, u x = a := by
      have hm : AEMeasurable (fun x ↦ ‖u x - a‖ₑ) (dV.restrict V_c0) :=
        ((hu_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub
          aestronglyMeasurable_const).eNorm
      have h0 := (lintegral_eq_zero_iff' hm).mp hu_lint0
      filter_upwards [h0] with x hx
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)
    refine ⟨a, V_c, hV_open.mem_nhds hcV, ?_⟩
    rwa [hdV_res_eq]
  obtain ⟨a, ha⟩ := isPreconnected_univ.exists_ae_eq_const_of_forall_nhds
    isCompact_univ.isLindelof hlocal
  rw [Measure.restrict_univ] at ha
  exact ⟨a, ha⟩

end ManifoldSobolevSpace

end TauCeti.Manifold
