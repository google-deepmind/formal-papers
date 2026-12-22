/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSobolev
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Localized Rellich–Kondrachov Compactness on Riemannian Domains

This module establishes coordinate measure-comparison bounds, `L²` gradient bounds on
`DomainSmoothCompact I Ω`, and localized Rellich–Kondrachov compactness of
`DomainH10.toLpRestrict I Ω` on precompact open subsets `Ω : Opens M` of a smooth boundaryless
Riemannian manifold `(M, g)`, under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

private abbrev ModelEuclid (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def modelEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] ModelEuclid E :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

section RellichCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- Pushforward of `volume` on a coordinate open set under `(extChartAt I c).symm ∘ L.symm` is
dominated by a finite multiple of `riemannianVolume I M`. -/
theorem map_ball_symm_le_smul_riemannianVolume
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (L : E ≃L[ℝ] F) (c : M) {U : Opens F}
    (hU : ∀ y ∈ (U : Set F), L.symm y ∈ (extChartAt I c).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ (U : Set F),
      m ≤ chartVolumeDensity (I := I) c ((extChartAt I c).symm (L.symm y))) :
    ∃ (f : F → M) (C : ℝ≥0∞), Measurable f ∧ C ≠ (∞ : ℝ≥0∞) ∧
      (∀ y ∈ (U : Set F), f y = (extChartAt I c).symm (L.symm y)) ∧
      ((volume : Measure F).restrict (U : Set F)).map f ≤ C • riemannianVolume I M := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let φ := extChartAt I c
  let V : Set E := L.symm '' (U : Set F)
  have hV_open : IsOpen V := L.symm.toHomeomorph.isOpenMap _ U.isOpen
  have hV_sub : V ⊆ φ.target := by rintro _ ⟨y, hy, rfl⟩; exact hU y hy
  have hV_ρ : ∀ z ∈ V, m ≤ chartVolumeDensity (I := I) c (φ.symm z) := by
    rintro _ ⟨y, hy, rfl⟩; exact hρ y hy
  let fE : E → M := V.piecewise φ.symm (fun _ ↦ c)
  have hfE_meas : Measurable fE :=
    ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm c).mono hV_sub)
      continuousOn_const hV_open.measurableSet
  have hf_meas : Measurable (fE ∘ L.symm) := hfE_meas.comp L.symm.continuous.measurable
  have _ : ((volume : Measure F).map L.symm).IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ≥0, (volume : Measure F).map L.symm =
      cH • (Module.finBasis ℝ E).addHaar :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hU_pre : (U : Set F) = L.symm ⁻¹' V := by
    ext y; simp [V]
  have hres : ((volume : Measure F).restrict (U : Set F)).map L.symm =
      ((volume : Measure F).map L.symm).restrict V := by
    rw [hU_pre]
    exact (L.symm.toHomeomorph.toMeasurableEquiv.restrict_map volume V).symm
  have hmapE : ((Module.finBasis ℝ E).addHaar.restrict V).map fE ≤
      ENNReal.ofReal m⁻¹ • riemannianVolume I M := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hfE_meas hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hfE_meas hs)]
    calc ∫⁻ z, (fE ⁻¹' s).indicator 1 z ∂(Module.finBasis ℝ E).addHaar.restrict V
        = ∫⁻ z in V, s.indicator 1 (φ.symm z) ∂(Module.finBasis ℝ E).addHaar := by
          refine setLIntegral_congr_fun hV_open.measurableSet fun z hz ↦ ?_
          rw [← piecewise_eq_of_mem V φ.symm (fun _ ↦ c) hz, ← indicator_comp_right, Pi.one_comp]
      _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x, s.indicator 1 x ∂riemannianVolume I M :=
          setLIntegral_comp_extChartAt_symm_le_mul_lintegral c hV_open hV_sub hm hV_ρ _
  have hmap : ((volume : Measure F).restrict (U : Set F)).map (fE ∘ L.symm) ≤
      ((cH : ℝ≥0∞) * ENNReal.ofReal m⁻¹) • riemannianVolume I M := by
    rw [← Measure.map_map hfE_meas L.symm.continuous.measurable, hres, hcH, Measure.restrict_smul,
      Measure.map_smul _ hfE_meas.aemeasurable, ENNReal.smul_def, mul_smul]
    exact smul_le_smul_left _ hmapE
  refine ⟨fE ∘ L.symm, (cH : ℝ≥0∞) * ENNReal.ofReal m⁻¹, hf_meas,
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, fun y hy ↦ ?_, hmap⟩
  exact piecewise_eq_of_mem V φ.symm (fun _ ↦ c) ⟨y, hy, rfl⟩

omit [I.Boundaryless] [T2Space M] in
/-- Pushforward of `riemannianVolume I M` restricted to a chart preimage `φ.source ∩ φ ⁻¹' V`
under `L ∘ φ` is dominated by a finite multiple of `volume` on `U`. -/
private lemma map_chart_le_smul_volume
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (L : E ≃L[ℝ] F) (c : M) {U : Opens F}
    (hU : ∀ y ∈ (U : Set F), L.symm y ∈ (extChartAt I c).target)
    {Mρ : ℝ}
    (hρ : ∀ y ∈ (U : Set F),
      chartVolumeDensity (I := I) c ((extChartAt I c).symm (L.symm y)) ≤ Mρ) :
    let W : Set M := (extChartAt I c).source ∩ extChartAt I c ⁻¹' (L.symm '' (U : Set F))
    ∃ (g : M → F) (C : ℝ≥0∞), Measurable g ∧ C ≠ (∞ : ℝ≥0∞) ∧
      (∀ x ∈ W, g x = L (extChartAt I c x)) ∧
      ((riemannianVolume I M).restrict W).map g ≤
        C • (volume : Measure F).restrict (U : Set F) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let φ := extChartAt I c
  let V : Set E := L.symm '' (U : Set F)
  let W : Set M := φ.source ∩ φ ⁻¹' V
  have hV_open : IsOpen V := L.symm.toHomeomorph.isOpenMap _ U.isOpen
  have hV_sub : V ⊆ φ.target := by rintro _ ⟨y, hy, rfl⟩; exact hU y hy
  have hW_open : IsOpen W := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) hV_open
  let g : M → F := W.piecewise (fun x ↦ L (φ x)) (fun _ ↦ 0)
  have hg_meas : Measurable g :=
    ContinuousOn.measurable_piecewise
      (L.continuous.comp_continuousOn ((continuousOn_extChartAt c).mono inter_subset_left))
      continuousOn_const hW_open.measurableSet
  have _ : ((Module.finBasis ℝ E).addHaar.map L).IsAddHaarMeasure :=
    L.isAddHaarMeasure_map (Module.finBasis ℝ E).addHaar
  obtain ⟨cL, hcL⟩ : ∃ cL : ℝ≥0, (Module.finBasis ℝ E).addHaar.map L =
      cL • (volume : Measure F) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨g, ENNReal.ofReal Mρ * (cL : ℝ≥0∞), hg_meas,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top,
    fun x hx ↦ piecewise_eq_of_mem W _ _ hx, ?_⟩
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hg_meas hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hg_meas hs)]
  have h1 : ∫⁻ x in W, (g ⁻¹' s).indicator 1 x ∂riemannianVolume I M =
      ∫⁻ x in W, s.indicator 1 (L (φ x)) ∂riemannianVolume I M := by
    refine setLIntegral_congr_fun hW_open.measurableSet fun x hx ↦ ?_
    rw [← piecewise_eq_of_mem W (fun x ↦ L (φ x)) (fun _ ↦ 0) hx, ← indicator_comp_right,
      Pi.one_comp]
  rw [h1, setLIntegral_riemannianVolume_inter_preimage c hV_open hV_sub]
  have h2 : ∫⁻ z in V, ENNReal.ofReal (chartVolumeDensity (I := I) c (φ.symm z)) *
        s.indicator 1 (L (φ (φ.symm z))) ∂(Module.finBasis ℝ E).addHaar ≤
      ENNReal.ofReal Mρ * ∫⁻ z in V, s.indicator 1 (L z) ∂(Module.finBasis ℝ E).addHaar := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hV_open.measurableSet fun z hz ↦ ?_
    rw [φ.right_inv (hV_sub hz)]
    rcases hz with ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ y hy)) zero_le
  refine h2.trans ?_
  have hV_pre : V = L ⁻¹' (U : Set F) := by
    ext z; simp only [V, mem_image, mem_preimage]
    exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hz ↦ ⟨L z, hz, L.symm_apply_apply z⟩⟩
  have hres : ((Module.finBasis ℝ E).addHaar.restrict V).map L =
      ((Module.finBasis ℝ E).addHaar.map L).restrict (U : Set F) := by
    rw [hV_pre]
    exact (L.toHomeomorph.toMeasurableEquiv.restrict_map _ (U : Set F)).symm
  have h3 : ∫⁻ z in V, s.indicator 1 (L z) ∂(Module.finBasis ℝ E).addHaar =
      (cL : ℝ≥0∞) * ∫⁻ y in (U : Set F), s.indicator 1 y ∂volume := by
    rw [← lintegral_map (measurable_one.indicator hs) L.continuous.measurable, hres, hcL,
      Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rw [h3, ← mul_assoc]

omit [I.Boundaryless] [T2Space M] in
private lemma exists_toLp_abs_le {Ω : Opens M} (u : DomainSmoothCompact I Ω) :
    ∃ g : Lp ℝ 2 (riemannianVolume I M),
      (g =ᵐ[riemannianVolume I M] fun x ↦ |u x|) ∧ ‖g‖ ≤ ‖DomainH10.ofSmoothCompact u‖ := by
  have hm : MemLp (fun x ↦ |u x|) 2 (riemannianVolume I M) :=
    u.continuous.abs.memLp_of_hasCompactSupport u.hasCompactSupport.abs
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_toLp,
    DomainH10.norm_ofSmoothCompact_sq]
  have h1 : ∫ x, inner ℝ (hm.toLp _ x) |u x| ∂riemannianVolume I M =
      ∫ x, u x * u x ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, abs_mul_abs_self]
  rw [h1]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)

omit [I.Boundaryless] in
/-- For any `u : DomainSmoothCompact I Ω`, the pointwise norm `x ↦ ‖mgradient I u x‖` defines an
element of `L²(M, vol_g)` whose norm is bounded by `‖DomainH10.ofSmoothCompact u‖`. -/
theorem exists_toLp_norm_mgradient_le {Ω : Opens M} (u : DomainSmoothCompact I Ω) :
    ∃ g : Lp ℝ 2 (riemannianVolume I M),
      (g =ᵐ[riemannianVolume I M] fun x ↦ ‖mgradient I (u : M → ℝ) x‖) ∧
      ‖g‖ ≤ ‖DomainH10.ofSmoothCompact u‖ := by
  have hm : MemLp (fun x ↦ ‖mgradient I (u : M → ℝ) x‖) 2 (riemannianVolume I M) :=
    (continuous_norm_mgradient (u.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact fun x hx ↦ by
        by_contra hnot
        have h0 : mgradient I (u : M → ℝ) x = 0 :=
          mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
            mvfderiv_zero)
        exact hx (by simp [h0]))
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_toLp,
    DomainH10.norm_ofSmoothCompact_sq]
  have h1 : ∫ x, inner ℝ (hm.toLp _ x) ‖mgradient I (u : M → ℝ) x‖ ∂riemannianVolume I M =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, ← sq, real_inner_self_eq_norm_sq]
  rw [h1]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ mul_self_nonneg _)

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Transplant `χ · u` into a Euclidean test function `𝓓(B, ℝ)` on the coordinate ball `B`. -/
private def chartCutoffToTestFun (Ω : Opens M) (c : M) {r : ℝ} (hr : 0 < r)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target)
    (χ : C^∞⟮I, M; ℝ⟯)
    (hχ_tsupp : tsupport (χ : M → ℝ) ⊆
      (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (r / 2)) :
    DomainSmoothCompact I Ω →ₗ[ℝ]
      𝓓(⟨(modelEquiv E).symm ⁻¹' ball (extChartAt I c c) r,
        isOpen_ball.preimage (modelEquiv E).symm.continuous⟩, ℝ) := by
  classical
  let φ := extChartAt I c
  let L := modelEquiv E
  let B : Opens (ModelEuclid E) :=
    ⟨L.symm ⁻¹' ball (φ c) r, isOpen_ball.preimage L.symm.continuous⟩
  have hsr : ball (φ c) (r / 2) ⊆ ball (φ c) r := ball_subset_ball (by linarith)
  have hcb_sub : closedBall (φ c) (r / 2) ⊆ ball (φ c) r :=
    closedBall_subset_ball (half_lt_self hr)
  have hKcl : IsCompact (φ.symm '' closedBall (φ c) (r / 2)) :=
    (isCompact_closedBall (φ c) (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (hcb_sub.trans hrt))
  have hχ_comp : HasCompactSupport (χ : M → ℝ) :=
    hKcl.of_isClosed_subset (isClosed_tsupport _) (hχ_tsupp.trans fun x hx ↦
      ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩)
  have hK_tsupp : IsCompact (L '' (φ '' tsupport (χ : M → ℝ))) :=
    (hχ_comp.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt c).mono (hχ_tsupp.trans inter_subset_left))).image L.continuous
  have hK_sub_B : L '' (φ '' tsupport (χ : M → ℝ)) ⊆ (B : Set (ModelEuclid E)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change L.symm (L (φ x)) ∈ ball (φ c) r
    rw [L.symm_apply_apply]
    exact hsr (hχ_tsupp hx).2
  let mkFun : DomainSmoothCompact I Ω → 𝓓(B, ℝ) := fun u ↦ by
    let w : ModelEuclid E → ℝ := fun y ↦
      if y ∈ (B : Set (ModelEuclid E)) then
        χ (φ.symm (L.symm y)) * u (φ.symm (L.symm y))
      else 0
    have htsupp_w : tsupport w ⊆ L '' (φ '' tsupport (χ : M → ℝ)) := by
      refine closure_minimal (fun y hy ↦ ?_) hK_tsupp.isClosed
      change (if y ∈ (B : Set (ModelEuclid E)) then
        χ (φ.symm (L.symm y)) * u (φ.symm (L.symm y)) else 0) ≠ 0 at hy
      split_ifs at hy with hyB
      · exact ⟨L.symm y, ⟨φ.symm (L.symm y), subset_tsupport _ (left_ne_zero_of_mul hy),
          φ.right_inv (hrt hyB)⟩, L.apply_symm_apply y⟩
      · exact absurd rfl hy
    have hw_contDiff : ContDiff ℝ ∞ w := by
      refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
      by_cases hyB : y ∈ (B : Set (ModelEuclid E))
      · have hχu : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ χ x * u x) := χ.contMDiff.mul u.contMDiff
        have hcomp : ContDiffOn ℝ ∞ (fun z : ModelEuclid E ↦
            χ (φ.symm (L.symm z)) * u (φ.symm (L.symm z))) (B : Set (ModelEuclid E)) := by
          have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z : E ↦ χ (φ.symm z) * u (φ.symm z))
              (ball (φ c) r) :=
            hχu.comp_contMDiffOn ((contMDiffOn_extChartAt_symm c).mono hrt)
          exact (contMDiffOn_iff_contDiffOn.mp h1).comp L.symm.contDiff.contDiffOn
            (fun z hz ↦ hz)
        refine (hcomp.contDiffAt (B.isOpen.mem_nhds hyB)).congr_of_eventuallyEq ?_
        filter_upwards [B.isOpen.mem_nhds hyB] with z hz
        change (if z ∈ (B : Set (ModelEuclid E)) then _ else 0) = _
        split_ifs; rfl
      · have hy_not : y ∉ L '' (φ '' tsupport (χ : M → ℝ)) := fun h ↦ hyB (hK_sub_B h)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hK_tsupp.isClosed.isOpen_compl.mem_nhds hy_not] with z hz
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hz (htsupp_w h)
    exact ⟨w, hw_contDiff, hK_tsupp.of_isClosed_subset (isClosed_tsupport w) htsupp_w,
      htsupp_w.trans hK_sub_B⟩
  exact
    { toFun := mkFun
      map_add' := fun u v ↦ by
        ext y
        change (if y ∈ (B : Set (ModelEuclid E)) then
            χ (φ.symm (L.symm y)) * (u + v) (φ.symm (L.symm y)) else 0) =
          (mkFun u + mkFun v) y
        rw [DomainSmoothCompact.coe_add, Pi.add_apply, FunLike.coe_add (mkFun u) (mkFun v),
          Pi.add_apply]
        change _ = (if y ∈ (B : Set (ModelEuclid E)) then
            χ (φ.symm (L.symm y)) * u (φ.symm (L.symm y)) else 0) +
          (if y ∈ (B : Set (ModelEuclid E)) then
            χ (φ.symm (L.symm y)) * v (φ.symm (L.symm y)) else 0)
        split_ifs <;> ring
      map_smul' := fun a u ↦ by
        ext y
        change (if y ∈ (B : Set (ModelEuclid E)) then
            χ (φ.symm (L.symm y)) * (a • u) (φ.symm (L.symm y)) else 0) =
          (a • mkFun u) y
        rw [DomainSmoothCompact.coe_smul, Pi.smul_apply, FunLike.coe_smul a (mkFun u),
          Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        change _ = a * (if y ∈ (B : Set (ModelEuclid E)) then
            χ (φ.symm (L.symm y)) * u (φ.symm (L.symm y)) else 0)
        split_ifs <;> ring }

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma chartCutoffToTestFun_apply_of_mem (Ω : Opens M) (c : M) {r : ℝ} (hr : 0 < r)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target)
    (χ : C^∞⟮I, M; ℝ⟯)
    (hχ_tsupp : tsupport (χ : M → ℝ) ⊆
      (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (r / 2))
    (u : DomainSmoothCompact I Ω) {y : ModelEuclid E}
    (hy : (modelEquiv E).symm y ∈ ball (extChartAt I c c) r) :
    chartCutoffToTestFun (I := I) Ω c hr hrt χ hχ_tsupp u y =
      χ ((extChartAt I c).symm ((modelEquiv E).symm y)) *
        u ((extChartAt I c).symm ((modelEquiv E).symm y)) := by
  classical
  dsimp only [chartCutoffToTestFun]
  change (if (modelEquiv E).symm y ∈ ball (extChartAt I c c) r then _ else 0) = _
  split_ifs; rfl

omit [I.Boundaryless] in
/-- `W^{1,2}(B)` norm estimate for `chartCutoffToTestFun` via precomposition `P : L²(M) → L²(B)`. -/
private lemma norm_w1p_chartCutoffToTestFun_le (Ω : Opens M) (c : M)
    {C₁ r Mχ : ℝ} (hC₁ : 0 < C₁) (hr : 0 < r) (hMχ_nonneg : 0 ≤ Mχ)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target)
    (hball : ∀ y ∈ ball (extChartAt I c c) r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤ C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖)
    (χ : C^∞⟮I, M; ℝ⟯)
    (hχ_tsupp : tsupport (χ : M → ℝ) ⊆
      (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (r / 2))
    (hχ_le : ∀ x, |χ x| ≤ Mχ)
    (hgradχ_le : ∀ x, ‖mgradient I (χ : M → ℝ) x‖ ≤ Mχ)
    (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ]
      Lp ℝ 2 (volume.restrict
        ((⟨(modelEquiv E).symm ⁻¹' ball (extChartAt I c c) r,
          isOpen_ball.preimage (modelEquiv E).symm.continuous⟩ :
            Opens (ModelEuclid E)) : Set (ModelEuclid E))))
    (hP_ae : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ},
      g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict ((modelEquiv E).symm ⁻¹' ball (extChartAt I c c) r)]
        fun y ↦ G ((extChartAt I c).symm ((modelEquiv E).symm y)))
    (u : DomainSmoothCompact I Ω) :
    let B : Opens (ModelEuclid E) :=
      ⟨(modelEquiv E).symm ⁻¹' ball (extChartAt I c c) r,
        isOpen_ball.preimage (modelEquiv E).symm.continuous⟩
    ‖W1p.ofTestFunctionₗ (volume : Measure (ModelEuclid E)) B 2
        (chartCutoffToTestFun (I := I) Ω c hr hrt χ hχ_tsupp u)‖ ≤
      ‖P‖ * Mχ * (1 + 2 * (‖((modelEquiv E).symm : ModelEuclid E →L[ℝ] E)‖ * C₁)) *
        ‖DomainH10.ofSmoothCompact u‖ := by
  classical
  let φ := extChartAt I c
  let L := modelEquiv E
  let B : Opens (ModelEuclid E) :=
    ⟨L.symm ⁻¹' ball (φ c) r, isOpen_ball.preimage L.symm.continuous⟩
  let toTestFun := chartCutoffToTestFun (I := I) Ω c hr hrt χ hχ_tsupp
  let cG : ℝ := ‖(L.symm : ModelEuclid E →L[ℝ] E)‖ * C₁
  obtain ⟨gu, hgu_ae, hnorm_u_le⟩ := exists_toLp_abs_le (I := I) u
  obtain ⟨ggu, hggu_ae, hnorm_gu_le⟩ := exists_toLp_norm_mgradient_le (I := I) u
  have hval_le : ‖W1p.value (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ ≤
      ‖P‖ * Mχ * ‖DomainH10.ofSmoothCompact u‖ := by
    have h1 : ‖W1p.value (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ ≤ ‖P (Mχ • gu)‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      have hsm : ⇑(Mχ • gu) =ᵐ[riemannianVolume I M] fun x ↦ Mχ * |u x| := by
        filter_upwards [Lp.coeFn_smul Mχ gu, hgu_ae] with x h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2)
          (toTestFun u), hP_ae hsm, ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
      rw [h1, h2, chartCutoffToTestFun_apply_of_mem _ _ _ _ _ _ _ hy, Real.norm_eq_abs, abs_mul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hχ_le _) (abs_nonneg _)
    calc ‖W1p.value (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖
        ≤ ‖P‖ * ‖Mχ • gu‖ := h1.trans (P.le_opNorm _)
      _ = ‖P‖ * (Mχ * ‖gu‖) := by rw [norm_smul, Real.norm_of_nonneg hMχ_nonneg]
      _ ≤ ‖P‖ * (Mχ * ‖DomainH10.ofSmoothCompact u‖) := by gcongr
      _ = ‖P‖ * Mχ * ‖DomainH10.ofSmoothCompact u‖ := by ring
  have hgrad_le : ‖W1p.gradient (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ ≤
      ‖P‖ * Mχ * (2 * cG) * ‖DomainH10.ofSmoothCompact u‖ := by
    have h1 : ‖W1p.gradient (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ ≤
        ‖P ((cG * Mχ) • (gu + ggu))‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      have hsm : ⇑((cG * Mχ) • (gu + ggu)) =ᵐ[riemannianVolume I M]
          fun x ↦ cG * Mχ * (|u x| + ‖mgradient I (u : M → ℝ) x‖) := by
        filter_upwards [Lp.coeFn_smul (cG * Mχ) (gu + ggu), Lp.coeFn_add gu ggu, hgu_ae,
          hggu_ae] with x h1 h2 h3 h4
        rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, smul_eq_mul]
      have hga : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 (toTestFun u)) =ᵐ[volume.restrict B]
          ∇ (toTestFun u : ModelEuclid E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 (toTestFun u)
      filter_upwards [hga, hP_ae hsm, ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
      rw [h1, h2, Real.norm_of_nonneg (by positivity)]
      have heq_nhds : (toTestFun u : ModelEuclid E → ℝ) =ᶠ[𝓝 y]
          ((fun x ↦ χ x * u x) ∘ φ.symm) ∘ L.symm := by
        filter_upwards [B.isOpen.mem_nhds hy] with z hz
        exact chartCutoffToTestFun_apply_of_mem Ω c hr hrt χ hχ_tsupp u hz
      rw [gradient, LinearIsometryEquiv.norm_map, heq_nhds.fderiv_eq, L.symm.comp_right_fderiv]
      have hfd : ‖(fderiv ℝ ((fun x ↦ χ x * u x) ∘ φ.symm) (L.symm y)).comp
            (L.symm : ModelEuclid E →L[ℝ] E)‖ ≤
          cG * ‖mgradient I (fun x ↦ χ x * u x) (φ.symm (L.symm y))‖ := by
        calc _ ≤ ‖fderiv ℝ ((fun x ↦ χ x * u x) ∘ φ.symm) (L.symm y)‖ *
              ‖(L.symm : ModelEuclid E →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C₁ * ‖mgradient I (fun x ↦ χ x * u x) (φ.symm (L.symm y))‖ *
              ‖(L.symm : ModelEuclid E →L[ℝ] E)‖ := by gcongr; exact hball (L.symm y) hy _
          _ = _ := by dsimp [cG]; ring
      refine hfd.trans ?_
      have hmul : mgradient I (fun x ↦ χ x * u x) (φ.symm (L.symm y)) =
          χ (φ.symm (L.symm y)) • mgradient I (u : M → ℝ) (φ.symm (L.symm y)) +
            u (φ.symm (L.symm y)) • mgradient I (χ : M → ℝ) (φ.symm (L.symm y)) :=
        congrFun (mgradient_mul
          ((χ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)) _
      rw [hmul]
      have htri : ‖χ (φ.symm (L.symm y)) • mgradient I (u : M → ℝ) (φ.symm (L.symm y)) +
            u (φ.symm (L.symm y)) • mgradient I (χ : M → ℝ) (φ.symm (L.symm y))‖ ≤
          Mχ * (|u (φ.symm (L.symm y))| + ‖mgradient I (u : M → ℝ) (φ.symm (L.symm y))‖) := by
        calc _ ≤ ‖χ (φ.symm (L.symm y)) • mgradient I (u : M → ℝ) (φ.symm (L.symm y))‖ +
              ‖u (φ.symm (L.symm y)) • mgradient I (χ : M → ℝ) (φ.symm (L.symm y))‖ :=
            norm_add_le _ _
          _ = |χ (φ.symm (L.symm y))| * ‖mgradient I (u : M → ℝ) (φ.symm (L.symm y))‖ +
              |u (φ.symm (L.symm y))| * ‖mgradient I (χ : M → ℝ) (φ.symm (L.symm y))‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ Mχ * ‖mgradient I (u : M → ℝ) (φ.symm (L.symm y))‖ +
              |u (φ.symm (L.symm y))| * Mχ :=
            add_le_add (mul_le_mul_of_nonneg_right (hχ_le _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hgradχ_le _) (abs_nonneg _))
          _ = _ := by ring
      have hcG_nonneg : 0 ≤ cG := by positivity
      calc cG * ‖_‖ ≤ cG * (Mχ * (|u (φ.symm (L.symm y))| +
            ‖mgradient I (u : M → ℝ) (φ.symm (L.symm y))‖)) :=
          mul_le_mul_of_nonneg_left htri hcG_nonneg
        _ = _ := by ring
    calc ‖W1p.gradient (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖
        ≤ ‖P‖ * ‖(cG * Mχ) • (gu + ggu)‖ := h1.trans (P.le_opNorm _)
      _ = ‖P‖ * ((cG * Mχ) * ‖gu + ggu‖) := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖P‖ * ((cG * Mχ) * (‖gu‖ + ‖ggu‖)) := by gcongr; exact norm_add_le _ _
      _ ≤ ‖P‖ * ((cG * Mχ) * (‖DomainH10.ofSmoothCompact u‖ + ‖DomainH10.ofSmoothCompact u‖)) := by
          gcongr
      _ = ‖P‖ * Mχ * (2 * cG) * ‖DomainH10.ofSmoothCompact u‖ := by ring
  calc ‖W1p.ofTestFunctionₗ volume B 2 (toTestFun u)‖
      ≤ ‖W1p.value (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ +
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume B 2 (toTestFun u))‖ :=
        W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ ‖P‖ * Mχ * ‖DomainH10.ofSmoothCompact u‖ +
          ‖P‖ * Mχ * (2 * cG) * ‖DomainH10.ofSmoothCompact u‖ := add_le_add hval_le hgrad_le
    _ = ‖P‖ * Mχ * (1 + 2 * cG) * ‖DomainH10.ofSmoothCompact u‖ := by ring

omit [I.Boundaryless] [T2Space M] in
/-- Extend a bounded linear map from `DomainSmoothCompact I Ω` into a complete normed space `G`
to a continuous linear map on `DomainH10 I Ω`. -/
theorem DomainH10.exists_fromCompletion {Ω : Opens M}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (f : DomainSmoothCompact I Ω →ₗ[ℝ] G)
    {A : ℝ} (hbound : ∀ u : DomainSmoothCompact I Ω, ‖f u‖ ≤ A * ‖DomainH10.ofSmoothCompact u‖) :
    ∃ T : DomainH10 I Ω →L[ℝ] G,
      ∀ u : DomainSmoothCompact I Ω, T (DomainH10.ofSmoothCompact u) = f u := by
  let T0 : PreDomainH10 I Ω →ₗ[ℝ] G := f.comp PreDomainH10.ofPre.toLinearMap
  have hT0_apply : ∀ u : DomainSmoothCompact I Ω, T0 (PreDomainH10.toPre u) = f u := fun u ↦
    congrArg f (PreDomainH10.ofPre_toPre u)
  have hT0_bound : ∀ v : PreDomainH10 I Ω, ‖T0 v‖ ≤ A * ‖v‖ := fun v ↦ by
    obtain ⟨u, rfl⟩ := PreDomainH10.toPre.surjective v
    rw [hT0_apply u, ← UniformSpace.Completion.norm_coe (PreDomainH10.toPre u),
      ← DomainH10.ofSmoothCompact_apply u]
    exact hbound u
  refine ⟨(T0.mkContinuous A hT0_bound).fromCompletion, fun u ↦ ?_⟩
  rw [DomainH10.ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, hT0_apply u]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma extendByZero_castUniv_restrict_ae
    {μ : Measure M} {W : Set M} (hW : IsOpen W) (Ω : Opens M)
    (f : Lp ℝ 2 (μ.restrict W)) {g : M → ℝ}
    (hf : f =ᵐ[μ.restrict W] g) (hzero : ∀ x, x ∉ W → g x = 0) :
    LpToLpRestrictCLM M ℝ ℝ μ 2 (Ω : Set M)
        (castLpₗᵢ (𝕜 := ℝ) (μ := μ.restrict univ) (ν := μ) Measure.restrict_univ
          (extendByZeroLpₗᵢ ℝ μ hW.measurableSet.nullMeasurableSet (subset_univ W) f))
      =ᵐ[μ.restrict (Ω : Set M)] g := by
  let e := extendByZeroLpₗᵢ ℝ μ hW.measurableSet.nullMeasurableSet (subset_univ W) f
  let c := castLpₗᵢ (𝕜 := ℝ) (μ := μ.restrict univ) (ν := μ) Measure.restrict_univ e
  have h1 := ae_restrict_of_ae_restrict_of_subset (subset_univ (Ω : Set M))
    (coeFn_extendByZeroLpₗᵢ ℝ hW.measurableSet.nullMeasurableSet (subset_univ W) f)
  have h2 : ∀ᵐ x ∂μ.restrict (Ω : Set M), x ∈ W → f x = g x :=
    ae_restrict_of_ae ((ae_restrict_iff' hW.measurableSet).mp hf)
  have hcast : (c : M → ℝ) = (e : M → ℝ) := funext fun _ ↦ by simp [c]
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ω : Set M) c, h1, h2] with x hx1 hx2 hx3
  rw [hx1, hcast, hx2]
  by_cases hxW : x ∈ W
  · rw [indicator_of_mem hxW, hx3 hxW]
  · rw [indicator_of_notMem hxW, hzero x hxW]

omit [I.Boundaryless] in
/-- Single-chart compact localization: given a good coordinate ball around `c` and a smooth
cutoff `χ` supported inside the half-radius ball, multiplication `u ↦ χ · u` extends to a compact
operator `DomainH10 I Ω →L[ℝ] L²(Ω)`. -/
private theorem exists_compact_chart_multiplier (Ω : Opens M) (c : M)
    {C₁ r : ℝ} (hC₁ : 0 < C₁) (hr : 0 < r)
    (hrt : ball (extChartAt I c c) r ⊆ (extChartAt I c).target)
    (hball : ∀ y ∈ ball (extChartAt I c c) r,
      (∀ f : M → ℝ, ‖fderiv ℝ (f ∘ (extChartAt I c).symm) y‖ ≤
        C₁ * ‖mgradient I f ((extChartAt I c).symm y)‖) ∧
      chartVolumeDensity (I := I) c ((extChartAt I c).symm y) ∈
        Ioo (chartVolumeDensity (I := I) c c / 2) (2 * chartVolumeDensity (I := I) c c))
    (χ : C^∞⟮I, M; ℝ⟯)
    (hχ_tsupp : tsupport (χ : M → ℝ) ⊆
      (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (r / 2)) :
    ∃ S : DomainH10 I Ω →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)),
      IsCompactOperator S ∧
      ∀ u : DomainSmoothCompact I Ω,
        S (DomainH10.ofSmoothCompact u) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
          fun x ↦ χ x * u x := by
  classical
  let φ := extChartAt I c
  let L := modelEquiv E
  let B : Opens (ModelEuclid E) :=
    ⟨L.symm ⁻¹' ball (φ c) r, isOpen_ball.preimage L.symm.continuous⟩
  have hB_bdd : Bornology.IsBounded (B : Set (ModelEuclid E)) := by
    have hEq : (B : Set (ModelEuclid E)) = L '' ball (φ c) r := by
      ext y; simp only [B, Opens.coe_mk, mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨L.symm y, hy, L.apply_symm_apply y⟩,
        by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
    rw [hEq]; exact L.toContinuousLinearMap.lipschitzWith.isBounded_image isBounded_ball
  have hsr : ball (φ c) (r / 2) ⊆ ball (φ c) r := ball_subset_ball (by linarith)
  have hKcl : IsCompact (φ.symm '' closedBall (φ c) (r / 2)) :=
    (isCompact_closedBall (φ c) (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono ((closedBall_subset_ball (half_lt_self hr)).trans hrt))
  have hχ_comp : HasCompactSupport (χ : M → ℝ) :=
    hKcl.of_isClosed_subset (isClosed_tsupport _) (hχ_tsupp.trans fun x hx ↦
      ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩)
  have hρc : 0 < chartVolumeDensity (I := I) c c :=
    chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  obtain ⟨M₀, hM₀⟩ := χ.contMDiff.continuous.bounded_above_of_compact_support hχ_comp
  obtain ⟨M₁, hM₁⟩ := (continuous_norm_mgradient (χ.contMDiff.of_le (by simp))
    ).bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact hχ_comp.isCompact fun x hx ↦ by
        by_contra hnot
        have h0 : mgradient I (χ : M → ℝ) x = 0 :=
          mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
            mvfderiv_zero)
        exact hx (by simp [h0]))
  set Mχ : ℝ := max (max M₀ M₁) 0
  have hMχ_nonneg : 0 ≤ Mχ := le_max_right _ _
  have hχ_le : ∀ x, |χ x| ≤ Mχ := fun x ↦ by
    have h0 : |χ x| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ x
    exact h0.trans ((le_max_left M₀ M₁).trans (le_max_left _ _))
  have hgradχ_le : ∀ x, ‖mgradient I (χ : M → ℝ) x‖ ≤ Mχ := fun x ↦ by
    have h1 : ‖mgradient I (χ : M → ℝ) x‖ ≤ M₁ := by
      simpa [Real.norm_eq_abs, abs_norm] using hM₁ x
    exact h1.trans ((le_max_right M₀ M₁).trans (le_max_left _ _))
  obtain ⟨fInv, CInv, hfInv_meas, hCInv_ne, hfInv_eq, hfInv_map⟩ :=
    map_ball_symm_le_smul_riemannianVolume (I := I) L c (U := B)
      (fun y hy ↦ hrt hy) (half_pos hρc) (fun y hy ↦ (hball (L.symm y) hy).2.1.le)
  let P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set (ModelEuclid E))) :=
    Lp.compOfMapLeSmul ℝ hfInv_meas.aemeasurable hCInv_ne hfInv_map
  have hP_ae : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ},
      g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (B : Set (ModelEuclid E))] fun y ↦ G (φ.symm (L.symm y)) := by
    intro g G hg
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hfInv_meas.aemeasurable hCInv_ne
        hfInv_map g,
      (QuasiMeasurePreserving.of_map_le_smul hfInv_meas.aemeasurable hfInv_map).ae_eq_comp hg,
      ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, hfInv_eq y hy]
  let toTestFun := chartCutoffToTestFun (I := I) Ω c hr hrt χ hχ_tsupp
  let fW : DomainSmoothCompact I Ω →ₗ[ℝ] W1p0 (volume : Measure (ModelEuclid E)) B 2 :=
    (W1p.ofTestFunctionₗ volume B 2 ∘ₗ toTestFun).codRestrict
      (w1p0Submodule volume B 2) fun u ↦ W1p.ofTestFunctionₗ_mem_w1p0Submodule _
  obtain ⟨T, hT_apply⟩ := DomainH10.exists_fromCompletion fW fun u ↦
    norm_w1p_chartCutoffToTestFun_le Ω c hC₁ hr hMχ_nonneg hrt
      (fun y hy ↦ (hball y hy).1) χ hχ_tsupp hχ_le hgradχ_le P hP_ae u
  obtain ⟨gChart, CChart, hgChart_meas, hCChart_ne, hgChart_eq, hgChart_map⟩ :=
    map_chart_le_smul_volume (I := I) L c (U := B) (fun y hy ↦ hrt hy)
      (fun y hy ↦ (hball (L.symm y) hy).2.2.le)
  let W : Set M := φ.source ∩ φ ⁻¹' (L.symm '' (B : Set (ModelEuclid E)))
  have hW_eq : W = φ.source ∩ φ ⁻¹' ball (φ c) r := by
    ext x; simp only [W, B, mem_inter_iff, mem_preimage, mem_image, Opens.coe_mk]
    constructor
    · rintro ⟨hx1, y, hy, hxy⟩; exact ⟨hx1, hxy ▸ hy⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, L (φ x), by simpa using hx2, L.symm_apply_apply (φ x)⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (continuousOn_extChartAt c).isOpen_inter_preimage
      (isOpen_extChartAt_source c) isOpen_ball
  let Q0 : Lp ℝ 2 (volume.restrict (B : Set (ModelEuclid E))) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict W) :=
    Lp.compOfMapLeSmul ℝ hgChart_meas.aemeasurable hCChart_ne hgChart_map
  let castUniv : Lp ℝ 2 ((riemannianVolume I M).restrict univ) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    castLpₗᵢ (𝕜 := ℝ) Measure.restrict_univ
  let R : Lp ℝ 2 (volume.restrict (B : Set (ModelEuclid E))) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
    (LpToLpRestrictCLM M ℝ ℝ (riemannianVolume I M) 2 (Ω : Set M)).comp
      (castUniv.toLinearIsometry.toContinuousLinearMap.comp
        ((extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hW_open.measurableSet.nullMeasurableSet
          (subset_univ W)).toContinuousLinearMap.comp Q0))
  let S : DomainH10 I Ω →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
    R.comp (W1p0.valueL.comp T)
  have hval_comp : IsCompactOperator (W1p0.valueL (mu := volume) (Omega := B) (p := 2)) :=
    W1p0.isCompactOperator_valueL (p := 2) ENNReal.ofNat_ne_top hB_bdd
  refine ⟨S, (hval_comp.comp_clm T).clm_comp R, fun u ↦ ?_⟩
  have hTu : (T (DomainH10.ofSmoothCompact u) : W1p volume B 2) =
      W1p.ofTestFunctionₗ volume B 2 (toTestFun u) :=
    congrArg Subtype.val (hT_apply u)
  have hval : W1p0.valueL (T (DomainH10.ofSmoothCompact u)) =ᵐ[volume.restrict B]
      (toTestFun u : ModelEuclid E → ℝ) := by
    rw [W1p0.valueL_apply, hTu]
    exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) (toTestFun u)
  have hQ0 :
      Q0 (W1p0.valueL (T (DomainH10.ofSmoothCompact u))) =ᵐ[(riemannianVolume I M).restrict W]
        fun x ↦ χ x * u x := by
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hgChart_meas.aemeasurable hCChart_ne
        hgChart_map (W1p0.valueL (T (DomainH10.ofSmoothCompact u))),
      (QuasiMeasurePreserving.of_map_le_smul hgChart_meas.aemeasurable hgChart_map).ae_eq_comp
        hval,
      ae_restrict_mem hW_open.measurableSet] with x h1 h2 hx
    simp only [Function.comp_apply] at h1 h2
    have hxB : L.symm (L (φ x)) ∈ ball (φ c) r := by
      rw [hW_eq] at hx
      rw [L.symm_apply_apply]; exact hx.2
    rw [h1, h2, hgChart_eq x hx, chartCutoffToTestFun_apply_of_mem _ _ _ _ _ _ _ hxB,
      L.symm_apply_apply, φ.left_inv hx.1]
  refine extendByZero_castUniv_restrict_ae hW_open Ω
    (Q0 (W1p0.valueL (T (DomainH10.ofSmoothCompact u)))) hQ0 fun x hxW ↦ ?_
  have hx_not : x ∉ tsupport (χ : M → ℝ) := fun ht ↦ hxW (by
    rw [hW_eq]; exact ⟨(hχ_tsupp ht).1, hsr (hχ_tsupp ht).2⟩)
  rw [image_eq_zero_of_notMem_tsupport hx_not, zero_mul]

/-- **Localized Rellich–Kondrachov compactness**: on any open set `Ω : Opens M` with compact
closure in a boundaryless smooth Riemannian manifold `(M, g)`, `DomainH10.toLpRestrict I Ω` is a
compact operator. -/
theorem isCompactOperator_toLpRestrict_of_isCompact_closure
    {Ω : Opens M} (hΩ : IsCompact (closure (Ω : Set M))) :
    IsCompactOperator (DomainH10.toLpRestrict I Ω) := by
  classical
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose C₁ hC₁ r hr hrt hball using
    fun c : M ↦ exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
  let U : M → Set M := fun c ↦
    (extChartAt I c).source ∩ extChartAt I c ⁻¹' ball (extChartAt I c c) (r c / 2)
  have hU_open : ∀ c, IsOpen (U c) := fun c ↦
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) isOpen_ball
  have hU_cov : Set.univ ⊆ ⋃ c : M, U c := fun x _ ↦
    mem_iUnion.mpr ⟨x, mem_extChartAt_source x, mem_ball_self (half_pos (hr x))⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU_open hU_cov
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hΩ
  let s : Finset M := hfin.toFinset
  choose S hS_comp hS_ae using fun c : M ↦
    exists_compact_chart_multiplier (I := I) Ω c (hC₁ c) (hr c) (hrt c) (hball c) (ρ c) (hρ c)
  have hsum_comp : IsCompactOperator (∑ c ∈ s, ⇑(S c)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isCompactOperator_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hS_comp a).add ih
  have hsum_eq : (∑ c ∈ s, S c) = DomainH10.toLpRestrict I Ω := by
    ext1 w
    refine DomainH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    apply Lp.ext
    have hfin_ae :
        (∑ c ∈ s, S c) (DomainH10.ofSmoothCompact u) =ᵐ[(riemannianVolume I M).restrict Ω]
          fun x ↦ ∑ c ∈ s, ρ c x * u x := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      have h1 : ∀ t : Finset M,
          (∑ c ∈ t, S c (DomainH10.ofSmoothCompact u)) =ᵐ[(riemannianVolume I M).restrict Ω]
            fun x ↦ ∑ c ∈ t, ρ c x * u x := fun t ↦ by
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 _
        | insert a t' ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (S a (DomainH10.ofSmoothCompact u))
              (∑ c ∈ t', S c (DomainH10.ofSmoothCompact u)), hS_ae a u, ih] with x hx1 hx2 hx3
          rw [hx1, Pi.add_apply, hx2, hx3]
      exact h1 s
    filter_upwards [hfin_ae, DomainH10.toLpRestrict_ofSmoothCompact_ae_eq u,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
    rw [hx1, hx2, ← Finset.sum_mul]
    have hsub : ρ.finsupport x ⊆ s := fun c hc ↦
      hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ c) (by
        simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support] using hc),
        subset_closure hxΩ⟩
    rw [ρ.sum_finsupport' x (mem_univ x) hsub, one_mul]
  rw [← hsum_eq, FunLike.coe_sum]
  exact hsum_comp

end RellichCompactness

end PaperLib.RiemannianGeometry
