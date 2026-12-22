/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# BV Zero-Extension for Sobolev Functions on Product-Space Lipschitz Domains

Under standard Lean axioms, let `Ω ⊆ WithLp 2 (ℝ × E)` be a bounded Lipschitz domain, where `E`
is a finite-dimensional real inner product space, and let `1 ≤ p < ∞`. This module establishes:

* Frontier Lebesgue nullity (`BoundedVariation.volume_frontier_eq_zero_of_lipschitz`) and finiteness
  of the `(dim E)`-dimensional normalized Euclidean Hausdorff measure of `frontier Ω`
  (`BoundedVariation.euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz`).
* The Gauss–Green divergence estimate on Lipschitz epigraphs
  (`BoundedVariation.norm_integral_normalEpigraph_divergenceCLM_le`) via smooth mollification,
  volume-preserving graph flattening, the half-space divergence theorem, Rademacher's theorem, and
  the area formula for normal graphs.
* Partition-of-unity patching on `Ω` for smooth test functions
  (`BoundedVariation.norm_integral_divergenceCLM_add_inner_gradient_le`) and density passage to
  `W^{1,p}(Ω)` (`BoundedVariation.norm_integral_value_mul_divergenceCLM_add_inner_gradient_le`).
* The BV zero-extension theorem for `W^{1,p}(Ω)`: extending `u` by `0` outside `Ω` produces a
  function in `BV(ℝ × E)` (`BoundedVariation.memBV_indicator_w1p_lipschitz`) with total variation
  bounded by `∫_Ω ‖∇u‖ + ∫_{∂Ω} |Tr u| dμHE`
  (`BoundedVariation.totalVariationOn_indicator_w1p_lipschitz_le`).
* An explicit sharpness witness for the constant function `1` on the unit disc in `WithLp 2 (ℝ × ℝ)`
  (`BoundedVariation.exists_memBV_w1p_lipschitz_zero_extension_unitBall_witness`).

## References

* Vincenzo Amato, Andrea Gentile, Alba Lia Masiello, *Comparison results for solutions to
  p-Laplace equations with Robin boundary conditions*, arXiv:2101.08099 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace Filter TauCeti TestFunction
open scoped ENNReal NNReal ContDiff Convolution Gradient Distributions InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace BoundedVariation

/-! ### Frontier nullity and finite surface measure -/

section FrontierMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Finite surface measure of the frontier of a bounded Lipschitz domain.** Covering the compact
frontier by finitely many Lipschitz boundary charts bounds its `dim E`-dimensional normalized
Euclidean Hausdorff measure by a finite sum of tangential ball volumes. -/
theorem euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    μHE[finrank ℝ E] (frontier (Ω : Set (WithLp 2 (ℝ × E)))) < (∞ : ℝ≥0∞) := by
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) :=
    fun y hy ↦ let ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy); mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le t _).trans_lt
    (ENNReal.sum_lt_top.2 fun x hx ↦ ?_))
  refine (hchart x hx).2.2.euclideanHausdorffMeasure_frontier_inter_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_)
  have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆ ball (0 : E) (b x) := by
    intro y hy; rw [mem_preimage, mem_normalCylinder] at hy
    simpa [mem_ball, dist_zero_right] using hy.2.2
  exact (measure_mono hball).trans_lt measure_ball_lt_top

/-- **Lebesgue nullity of the frontier of a bounded Lipschitz domain.** Because its
`(dim E)`-dimensional Hausdorff measure is finite and `dim E < dim (ℝ × E)`, the ambient Lebesgue
measure of `frontier Ω` vanishes. -/
theorem volume_frontier_eq_zero_of_lipschitz
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    volume (frontier (Ω : Set (WithLp 2 (ℝ × E)))) = 0 := by
  have hlt : finrank ℝ E < finrank ℝ (WithLp 2 (ℝ × E)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, finrank_prod, finrank_self]; omega
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top hlt
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))).resolve_right
    (euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz hΩ hb).ne

end FrontierMeasure

/-! ### Epigraph divergence estimate -/

section EpigraphDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product basis `(1, 0)` and `(0, bᵢ)` of `WithLp 2 (ℝ × E)` built from a basis `b` of `E`. -/
private def prodBasis (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) :
    Module.Basis (Unit ⊕ Fin (finrank ℝ E)) ℝ (WithLp 2 (ℝ × E)) :=
  ((Module.Basis.singleton Unit ℝ).prod b).map (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm

@[simp] private lemma prodBasis_inl (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) :
    prodBasis b (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by simp [prodBasis]

@[simp] private lemma prodBasis_inr (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (i : Fin (finrank ℝ E)) :
    prodBasis b (Sum.inr i) = WithLp.toLp 2 ((0 : ℝ), b i) := by simp [prodBasis]

@[simp] private lemma prodBasis_repr_inl (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (x : WithLp 2 (ℝ × E)) :
    (prodBasis b).repr x (Sum.inl ()) = x.fst := by simp [prodBasis]

@[simp] private lemma prodBasis_repr_inr (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (x : WithLp 2 (ℝ × E)) (i : Fin (finrank ℝ E)) :
    (prodBasis b).repr x (Sum.inr i) = b.repr x.snd i := by simp [prodBasis]

variable [FiniteDimensional ℝ E]

/-- For a smooth height function `φ`, shearing the test vector field `V` by the inverse graph
flattening produces a test field `W` whose divergence along `z` equals `div V (S z)`. -/
private lemma divergenceCLM_shear_exists {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    let S := (graphFlattening φ hφ.continuous).symm
    ∃ W : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)),
      (∀ z, W z = WithLp.toLp 2
        ((V (S z)).fst - fderiv ℝ φ z.snd (V (S z)).snd, (V (S z)).snd)) ∧
      (∀ z, divergenceCLM W z = divergenceCLM V (S z)) := by
  intro S
  let Wfun : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    WithLp.toLp 2 ((V (S z)).fst - fderiv ℝ φ z.snd (V (S z)).snd, (V (S z)).snd)
  have hVS : ContDiff ℝ ∞ (fun z ↦ V (S z)) := V.contDiff.comp (contDiff_graphFlattening_symm hφ)
  have hfst : ContDiff ℝ ∞ (fun z ↦ (V (S z)).fst) := (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hVS
  have hsnd : ContDiff ℝ ∞ (fun z ↦ (V (S z)).snd) := (WithLp.sndL 2 ℝ ℝ E).contDiff.comp hVS
  have hDf_raw : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hDf : ContDiff ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ fderiv ℝ φ z.snd) :=
    hDf_raw.comp (WithLp.sndL 2 ℝ ℝ E).contDiff
  have hWcd : ContDiff ℝ ∞ Wfun :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      ((hfst.sub (hDf.clm_apply hsnd)).prodMk hsnd)
  have hWsupp : HasCompactSupport Wfun :=
    HasCompactSupport.intro (S.isCompact_preimage.2 V.hasCompactSupport.isCompact) fun z hz ↦ by
      simp [Wfun, image_eq_zero_of_notMem_tsupport (fun h ↦ hz h : S z ∉ tsupport V)]
  let W : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) :=
    ⟨Wfun, hWcd, hWsupp, fun _ _ ↦ trivial⟩
  refine ⟨W, fun _ ↦ rfl, fun z ↦ ?_⟩
  let bE := (stdOrthonormalBasis ℝ E).toBasis
  let b := prodBasis bE
  rw [divergenceCLM_apply_eq_sum b W z, divergenceCLM_apply_eq_sum b V (S z),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton]
  have hVd : DifferentiableAt ℝ (V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (S z) :=
    V.contDiff.differentiable (by simp) (S z)
  have hφd : DifferentiableAt ℝ φ z.snd := hφ.differentiable (by simp) z.snd
  have hSd : HasFDerivAt (⇑S) (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap z := by
    simpa [S, graphFlattening_symm] using
      hasFDerivAt_graphFlattening hφ.continuous.neg hφd.hasFDerivAt.neg
  have hVSd : HasFDerivAt (fun w ↦ V (S w))
      ((fderiv ℝ (V : _ → _) (S z)).comp
        (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap) z :=
    hVd.hasFDerivAt.comp z hSd
  have hV_fst : HasFDerivAt (fun y ↦ (V (S y)).fst)
      ((WithLp.fstL 2 ℝ ℝ E).comp
        ((fderiv ℝ (V : _ → _) (S z)).comp
          (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap)) z :=
    (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp z hVSd
  have hV_snd : HasFDerivAt (fun y ↦ (V (S y)).snd)
      ((WithLp.sndL 2 ℝ ℝ E).comp
        ((fderiv ℝ (V : _ → _) (S z)).comp
          (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap)) z :=
    (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp z hVSd
  have hDf_d : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ fderiv ℝ φ y.snd)
      ((fderiv ℝ (fderiv ℝ φ) z.snd).comp (WithLp.sndL 2 ℝ ℝ E)) z :=
    ((hDf_raw.differentiable (by simp) z.snd).hasFDerivAt).comp z (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
  have h_inl : lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) =
      lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inl ())) (S z) (b (Sum.inl ())) -
        fderiv ℝ φ z.snd ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) := by
    have hfun : (fun y ↦ b.repr (W y) (Sum.inl ())) =
        (fun y ↦ (V (S y)).fst) - fun y ↦ fderiv ℝ φ y.snd (V (S y)).snd := by
      ext y; simp only [b, prodBasis_repr_inl]; rfl
    have hW_inl := (hV_fst.sub (hDf_d.clm_apply hV_snd)).hasLineDerivAt (b (Sum.inl ()))
    have hVf : HasFDerivAt (fun y ↦ b.repr (V y) (Sum.inl ()))
        ((LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))).comp
          (fderiv ℝ (V : _ → _) (S z))) (S z) :=
      (LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))).hasFDerivAt.comp (S z)
        hVd.hasFDerivAt
    rw [hfun, hW_inl.lineDeriv, (hVf.hasLineDerivAt (b (Sum.inl ()))).lineDeriv]
    simp only [b, prodBasis_inl, sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_snd, map_zero,
      zero_apply, add_zero, ContinuousLinearEquiv.coe_coe, graphFlatteningL_apply, sub_zero,
      prodBasis_repr_inl, WithLp.toLp_fst]
  have h_inr (i : Fin (finrank ℝ E)) :
      lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) =
        lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inr i)) (S z) (b (Sum.inr i)) +
          fderiv ℝ φ z.snd (bE i) *
            bE.repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) i := by
    have hWf : HasFDerivAt (fun y ↦ b.repr (W y) (Sum.inr i))
        ((LinearMap.toContinuousLinearMap (bE.coord i)).comp
          ((WithLp.sndL 2 ℝ ℝ E).comp
            ((fderiv ℝ (V : _ → _) (S z)).comp
              (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap))) z := by
      have hfun : (fun y ↦ b.repr (W y) (Sum.inr i)) = fun y ↦ bE.repr (V (S y)).snd i := by
        ext y; simp only [b, prodBasis_repr_inr]; rfl
      rw [hfun]
      exact (LinearMap.toContinuousLinearMap (bE.coord i)).hasFDerivAt.comp z
        ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp z hVSd)
    have hVf : HasFDerivAt (fun y ↦ b.repr (V y) (Sum.inr i))
        ((LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))).comp
          (fderiv ℝ (V : _ → _) (S z))) (S z) :=
      (LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))).hasFDerivAt.comp (S z)
        hVd.hasFDerivAt
    rw [(hWf.hasLineDerivAt (b (Sum.inr i))).lineDeriv,
      (hVf.hasLineDerivAt (b (Sum.inr i))).lineDeriv]
    simp only [b, prodBasis_inr, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, WithLp.sndL_apply,
      ContinuousLinearEquiv.coe_coe, graphFlatteningL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      neg_apply, sub_neg_eq_add, zero_add]
    have harg : WithLp.toLp 2 (fderiv ℝ φ z.snd (bE i), bE i) =
        WithLp.toLp 2 ((0 : ℝ), bE i) + fderiv ℝ φ z.snd (bE i) • WithLp.toLp 2 ((1 : ℝ), 0) :=
      (WithLp.ext_iff 2).2 (by simp)
    rw [harg, map_add, map_smul, WithLp.add_snd, WithLp.smul_snd, map_add, FunLike.coe_add,
      Pi.add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, prodBasis_repr_inr]
  rw [h_inl]
  simp_rw [h_inr, Finset.sum_add_distrib]
  have hcancel : ∑ i : Fin (finrank ℝ E),
      fderiv ℝ φ z.snd (bE i) *
        bE.repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) i =
      fderiv ℝ φ z.snd ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) := by
    have hrep := bE.sum_repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd)
    conv_rhs => rw [← hrep, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hcancel]
  ring

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_normalGraphEmbedding {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) :=
    funext fun y ↦ (WithLp.ext_iff 2).2
      (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
    (hφ.prodMk continuous_id)

/-- **Gauss–Green divergence bound on the epigraph of a smooth function.** -/
private lemma norm_integral_normalEpigraph_divergenceCLM_le_of_contDiff {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ‖∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x‖ ≤
      ∫ y : E, Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) * ‖V (normalGraphEmbedding φ y)‖ := by
  let S := (graphFlattening φ hφ.continuous).symm
  obtain ⟨W, hW_apply, hWdiv⟩ := divergenceCLM_shear_exists hφ V
  have hpre : S ⁻¹' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext z; simp [S, mem_normalHalfSpace, mem_normalEpigraph]
  have hmp := measurePreserving_graphFlattening_symm φ hφ.continuous
  have hint_eq : ∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x =
      ∫ z in normalHalfSpace (E := E) 0, divergenceCLM W z := by
    rw [← hmp.setIntegral_preimage_emb S.measurableEmbedding _
        (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))), hpre]
    exact setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet fun z _ ↦
      (hWdiv z).symm
  let bE := (stdOrthonormalBasis ℝ E).toBasis
  let b := prodBasis bE
  have hW_div_sum : ∫ z in normalHalfSpace (E := E) 0, divergenceCLM W z =
      - ∫ y : E, (W (WithLp.toLp 2 (0, y))).fst := by
    have hsum : (fun z ↦ divergenceCLM W z) = fun z ↦
        lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) +
          ∑ i : Fin (finrank ℝ E),
            lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) := by
      ext z
      rw [divergenceCLM_apply_eq_sum b W z, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton]
    have hcomp_int (g : WithLp 2 (ℝ × E) → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
        (v : WithLp 2 (ℝ × E)) :
        IntegrableOn (fun z ↦ lineDeriv ℝ g z v) (normalHalfSpace (E := E) 0) := by
      have hld : (fun z ↦ lineDeriv ℝ g z v) = fun z ↦ fderiv ℝ g z v :=
        funext fun z ↦ (hg.differentiable one_ne_zero z).lineDeriv_eq_fderiv
      rw [hld]
      exact (((hg.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        ((hgc.fderiv ℝ).comp_left (g := fun A : WithLp 2 (ℝ × E) →L[ℝ] ℝ ↦ A v) rfl)).integrableOn
    have hcd_inl : ContDiff ℝ 1 (fun y ↦ b.repr (W y) (Sum.inl ())) :=
      ((LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))).contDiff.comp W.contDiff).of_le
        (by simp)
    have hcs_inl : HasCompactSupport (fun y ↦ b.repr (W y) (Sum.inl ())) :=
      W.hasCompactSupport.comp_left (g := fun y : WithLp 2 (ℝ × E) ↦ b.repr y (Sum.inl ()))
        (by rw [map_zero, FunLike.coe_zero, Pi.zero_apply])
    have hcd_inr (i : Fin (finrank ℝ E)) : ContDiff ℝ 1 (fun y ↦ b.repr (W y) (Sum.inr i)) :=
      ((LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))).contDiff.comp W.contDiff).of_le
        (by simp)
    have hcs_inr (i : Fin (finrank ℝ E)) : HasCompactSupport (fun y ↦ b.repr (W y) (Sum.inr i)) :=
      W.hasCompactSupport.comp_left (g := fun y : WithLp 2 (ℝ × E) ↦ b.repr y (Sum.inr i))
        (by rw [map_zero, FunLike.coe_zero, Pi.zero_apply])
    rw [integral_congr_ae (ae_of_all _ fun z ↦ congrFun hsum z),
      integral_add (hcomp_int _ hcd_inl hcs_inl _)
        (integrable_finsetSum _ fun i _ ↦ hcomp_int _ (hcd_inr i) (hcs_inr i) _),
      integral_finsetSum _ fun i _ ↦ hcomp_int _ (hcd_inr i) (hcs_inr i) _]
    have h1 : ∫ z in normalHalfSpace (E := E) 0,
          lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) =
        - ∫ y : E, (W (WithLp.toLp 2 (0, y))).fst := by
      have hld : ∀ z, lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) =
          fderiv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) := fun z ↦
        (hcd_inl.differentiable one_ne_zero z).lineDeriv_eq_fderiv
      simp_rw [hld]
      rw [setIntegral_normalHalfSpace_fderiv_apply hcd_inl hcs_inl 0 (b (Sum.inl ())),
        show b (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) from prodBasis_inl bE,
        WithLp.toLp_fst, one_mul]
      simp_rw [b, prodBasis_repr_inl]
    have h2 (i : Fin (finrank ℝ E)) : ∫ z in normalHalfSpace (E := E) 0,
          lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) = 0 := by
      have hld : ∀ z, lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) =
          fderiv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) := fun z ↦
        ((hcd_inr i).differentiable one_ne_zero z).lineDeriv_eq_fderiv
      simp_rw [hld]
      rw [setIntegral_normalHalfSpace_fderiv_apply (hcd_inr i) (hcs_inr i) 0 (b (Sum.inr i)),
        show b (Sum.inr i) = WithLp.toLp 2 ((0 : ℝ), bE i) from prodBasis_inr bE i,
        WithLp.toLp_fst, zero_mul, neg_zero]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
  rw [hint_eq, hW_div_sum, norm_neg]
  have hint_W : Integrable (fun y : E ↦ (W (WithLp.toLp 2 (0, y))).fst) := by
    have he : Topology.IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 ((0 : ℝ), y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight 0) (isClosedMap_prodMk_left 0))
    exact ((WithLp.fstL 2 ℝ ℝ E).continuous.comp
      (W.continuous.comp he.continuous)).integrable_of_hasCompactSupport
      ((W.hasCompactSupport.comp_isClosedEmbedding he).comp_left
        (g := fun z : WithLp 2 (ℝ × E) ↦ z.fst) WithLp.zero_fst)
  have hnge : Continuous (normalGraphEmbedding φ) := continuous_normalGraphEmbedding hφ.continuous
  have hint_rhs : Integrable (fun y : E ↦ Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) *
      ‖V (normalGraphEmbedding φ y)‖) := by
    obtain ⟨R, hRV⟩ := V.hasCompactSupport.isBounded.subset_ball 0
    have hsupp : HasCompactSupport fun y : E ↦ ‖V (normalGraphEmbedding φ y)‖ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ ?_
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hnot : normalGraphEmbedding φ y ∉ tsupport V := fun h ↦ hgt.not_ge <| by
        have hb := (WithLp.norm_snd_le (x := normalGraphEmbedding φ y)).trans_lt
          (mem_ball_zero_iff.1 (hRV h))
        rw [normalGraphEmbedding_snd] at hb
        exact hb.le
      simp [image_eq_zero_of_notMem_tsupport hnot] at hy
    exact (((continuous_const.add ((hφ.continuous_fderiv (by simp)).norm.pow 2)).sqrt).mul
      (V.continuous.comp hnge).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hsupp)
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint_W.norm hint_rhs fun y ↦ ?_)
  have hS0 : S (WithLp.toLp 2 (0, y)) = normalGraphEmbedding φ y := by
    apply (WithLp.ext_iff 2).2
    refine Prod.ext ?_ ?_
    · change (S (WithLp.toLp 2 (0, y))).fst = (normalGraphEmbedding φ y).fst
      simp [S, normalGraphEmbedding_fst]
    · change (S (WithLp.toLp 2 (0, y))).snd = (normalGraphEmbedding φ y).snd
      simp [S, normalGraphEmbedding_snd]
  have hinner : (W (WithLp.toLp 2 (0, y))).fst =
      ⟪WithLp.toLp 2 (1, -∇ φ y), V (normalGraphEmbedding φ y)⟫_ℝ := by
    rw [hW_apply, WithLp.toLp_fst, WithLp.toLp_snd, hS0, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      mul_one, inner_neg_left, inner_gradient_left]
    change (V (normalGraphEmbedding φ y)).fst -
        fderiv ℝ φ y (V (normalGraphEmbedding φ y)).snd =
      (V (normalGraphEmbedding φ y)).fst + -fderiv ℝ φ y (V (normalGraphEmbedding φ y)).snd
    ring
  rw [hinner, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_one, one_pow,
    norm_neg, norm_gradient_eq_norm_fderiv]

/-- **Gauss–Green divergence bound on the epigraph of a Lipschitz function.** Passing from smooth
mollifications `ρₙ ⋆ φ` to `φ` via Rademacher's theorem and the area formula for normal graphs. -/
theorem norm_integral_normalEpigraph_divergenceCLM_le {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ‖∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x‖ ≤
      ∫ x in normalGraphEmbedding φ '' univ, ‖V x‖ ∂μHE[finrank ℝ E] := by
  let ρ := fun n : ℕ ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  let φn : ℕ → E → ℝ := fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφn_cd (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  have hφn_lip (n : ℕ) : LipschitzWith K (φn n) := hφ.normed_convolution (ρ n)
  have hbound (n : ℕ) :
      ‖∫ x in normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩, divergenceCLM V x‖ ≤
        ∫ y : E, Real.sqrt (1 + ‖fderiv ℝ (φn n) y‖ ^ 2) *
          ‖V (normalGraphEmbedding (φn n) y)‖ :=
    norm_integral_normalEpigraph_divergenceCLM_le_of_contDiff (hφn_cd n) V
  have hunif : TendstoUniformly φn φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      hφ.uniformContinuous
  have hgraph_null : volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
    have hmp := measurePreserving_graphFlattening φ hφ.continuous
    have hs : NullMeasurableSet {x : WithLp 2 (ℝ × E) | x.fst = 0} volume :=
      (isClosed_eq (WithLp.fstL 2 ℝ ℝ E).continuous continuous_const).nullMeasurableSet
    have hpre : (graphFlattening φ hφ.continuous) ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} =
        {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} := by
      ext x; simp [sub_eq_zero]
    rw [← hpre, hmp.measure_preimage hs,
      ← (WithLp.volume_preserving_toLp ℝ E).measure_preimage hs,
      show WithLp.toLp 2 ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} = {0} ×ˢ (univ : Set E) by
        ext ⟨a, y⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hLHS : Tendsto (fun n ↦ ‖∫ x in normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩,
        divergenceCLM V x‖)
      atTop (𝓝 ‖∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x‖) := by
    refine Tendsto.norm ?_
    simp_rw [← integral_indicator (normalEpigraph _).isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divergenceCLM V x‖)
      (fun n ↦ ((divergenceCLM V).continuous.aestronglyMeasurable.indicator
        (normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩).isOpen.measurableSet))
      ((divergenceCLM V).continuous.integrable_of_hasCompactSupport
        (divergenceCLM V).hasCompactSupport).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · by_cases hx : x ∈ normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩ <;> simp [hx]
    · filter_upwards [compl_mem_ae_iff.2 hgraph_null] with x hx
      have hne : x.fst ≠ φ x.snd := hx
      have hlim := hunif.tendsto_at x.snd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ n in atTop, x.fst < φn n x.snd :=
          hlim.eventually (eventually_gt_nhds hlt)
        rw [indicator_of_notMem fun h ↦ hlt.not_gt ((mem_normalEpigraph _ _).1 h)]
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_notMem fun h ↦ hn.not_gt ((mem_normalEpigraph _ _).1 h)]
      · have hev : ∀ᶠ n in atTop, φn n x.snd < x.fst :=
          hlim.eventually (eventually_lt_nhds hgt)
        rw [indicator_of_mem ((mem_normalEpigraph _ _).2 hgt)]
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_mem ((mem_normalEpigraph _ _).2 hn)]
  obtain ⟨R, _, hRV⟩ : ∃ R > 0, tsupport V ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := V.hasCompactSupport.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨M, hM⟩ := V.hasCompactSupport.norm.exists_bound_of_continuous V.continuous.norm
  have hRHS_dom : Integrable (fun y : E ↦
      (ball (0 : E) R).indicator (fun _ ↦ Real.sqrt (1 + (K : ℝ) ^ 2) * M) y) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  let bE := stdOrthonormalBasis ℝ E
  have h_ae_fderiv : ∀ᵐ y ∂(volume : Measure E),
      Tendsto (fun n ↦ ‖fderiv ℝ (φn n) y‖) atTop (𝓝 ‖fderiv ℝ φ y‖) := by
    have hratio : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
      Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le
    have hcomp := ae_all_iff.2 fun i : Fin (finrank ℝ E) ↦
      hφ.ae_tendsto_fderiv_normed_convolution_apply (μ := (volume : Measure E))
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hratio (bE i)
    filter_upwards [hcomp, hφ.ae_differentiableAt (μ := volume)] with y hy hdiff
    have hnorm_eq (g : E → ℝ) :
        ‖fderiv ℝ g y‖ = Real.sqrt (∑ i : Fin (finrank ℝ E), (fderiv ℝ g y (bE i)) ^ 2) := by
      rw [← norm_gradient_eq_norm_fderiv, ← Real.sqrt_sq (norm_nonneg _),
        ← bE.sum_sq_norm_inner_right (∇ g y)]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [inner_gradient_right, starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    have hsum_t (s : Finset (Fin (finrank ℝ E))) :
        Tendsto (fun n ↦ ∑ i ∈ s, (fderiv ℝ (φn n) y (bE i)) ^ 2) atTop
          (𝓝 (∑ i ∈ s, (fderiv ℝ φ y (bE i)) ^ 2)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hlim : Tendsto (fun n ↦ fderiv ℝ (φn n) y (bE a)) atTop (𝓝 (fderiv ℝ φ y (bE a))) := by
          simpa [(hdiff.hasFDerivAt.hasLineDerivAt (bE a)).lineDeriv] using hy a
        exact (hlim.pow 2).add ih
    exact (Real.continuous_sqrt.tendsto _).comp (hsum_t Finset.univ)
  have hRHS : Tendsto (fun n ↦ ∫ y : E, Real.sqrt (1 + ‖fderiv ℝ (φn n) y‖ ^ 2) *
        ‖V (normalGraphEmbedding (φn n) y)‖)
      atTop (𝓝 (∫ y : E, Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) * ‖V (normalGraphEmbedding φ y)‖)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : E ↦ (ball (0 : E) R).indicator (fun _ ↦ Real.sqrt (1 + (K : ℝ) ^ 2) * M) y)
      (fun n ↦ (((continuous_const.add
          (((hφn_cd n).continuous_fderiv (by simp)).norm.pow 2)).sqrt).mul
        (V.continuous.comp
          (continuous_normalGraphEmbedding (hφn_cd n).continuous)).norm).aestronglyMeasurable)
      hRHS_dom (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · by_cases hy : y ∈ ball (0 : E) R
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (by positivity)]
        have hK : ‖fderiv ℝ (φn n) y‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hφn_lip n)
        exact mul_le_mul (Real.sqrt_le_sqrt (by gcongr)) (by simpa using hM _)
          (norm_nonneg _) (by positivity)
      · have hnot : normalGraphEmbedding (φn n) y ∉ tsupport V := fun h ↦ hy <| by
          have hb := (WithLp.norm_snd_le (x := normalGraphEmbedding (φn n) y)).trans_lt
            (mem_ball_zero_iff.1 (hRV h))
          rw [normalGraphEmbedding_snd] at hb
          exact mem_ball_zero_iff.2 hb
        rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hnot]; simp
    · filter_upwards [h_ae_fderiv] with y hy
      have hVlim : Tendsto (fun n ↦ ‖V (normalGraphEmbedding (φn n) y)‖) atTop
          (𝓝 ‖V (normalGraphEmbedding φ y)‖) := by
        refine (V.continuous.norm.tendsto _).comp ?_
        have heq1 : (fun n ↦ normalGraphEmbedding (φn n) y) =
            fun n ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φn n y, y) :=
          funext fun n ↦ (WithLp.ext_iff 2).2
            (Prod.ext (normalGraphEmbedding_fst _ _) (normalGraphEmbedding_snd _ _))
        have heq2 : normalGraphEmbedding φ y =
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) :=
          (WithLp.ext_iff 2).2
            (Prod.ext (normalGraphEmbedding_fst _ _) (normalGraphEmbedding_snd _ _))
        rw [heq1, heq2]
        exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
          ((hunif.tendsto_at y).prodMk_nhds tendsto_const_nhds)
      exact (((tendsto_const_nhds.add (hy.pow 2)).sqrt).mul hVlim)
  have hle_y : ‖∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x‖ ≤
      ∫ y : E, Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) * ‖V (normalGraphEmbedding φ y)‖ :=
    le_of_tendsto_of_tendsto' hLHS hRHS hbound
  obtain ⟨N, hNd, hNmeas, hNnull⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hφ.ae_differentiableAt (μ := volume)))
  let s₀ : Set E := Nᶜ
  have hs₀ : MeasurableSet s₀ := hNmeas.compl
  have hs₀_diff : ∀ y ∈ s₀, DifferentiableAt ℝ φ y := fun y hy ↦ by
    by_contra hnd; exact hy (hNd hnd)
  have himg_null : μHE[finrank ℝ E] (normalGraphEmbedding φ '' N) = 0 :=
    (hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff N).2 hNnull
  have himg_union : normalGraphEmbedding φ '' univ =
      normalGraphEmbedding φ '' s₀ ∪ normalGraphEmbedding φ '' N := by
    rw [← image_union, compl_union_self]
  have hSurf : ∫ x in normalGraphEmbedding φ '' univ, ‖V x‖ ∂μHE[finrank ℝ E] =
      ∫ y : E, Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) * ‖V (normalGraphEmbedding φ y)‖ := by
    rw [himg_union,
      Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 himg_null)),
      integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul hs₀ hs₀_diff]
    simp only [smul_eq_mul]
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [compl_mem_ae_iff.2 hNnull] with y hy hy'
      exact absurd hy hy')]
  exact hle_y.trans_eq hSurf.symm

end EpigraphDivergence

/-! ### Gauss–Green divergence bound on bounded Lipschitz domains -/

section LpAbsHelpers

private lemma lp_posPart_add_posPart_neg_ae {α : Type*} [MeasurableSpace α]
    {σ : Measure α} {p : ℝ≥0∞} (f : Lp ℝ p σ) :
    (Lp.posPart f + Lp.posPart (-f) : Lp ℝ p σ) =ᵐ[σ] fun x ↦ |f x| := by
  filter_upwards [Lp.coeFn_add (Lp.posPart f) (Lp.posPart (-f)),
    Lp.coeFn_posPart f, Lp.coeFn_posPart (-f), Lp.coeFn_neg f] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, Pi.neg_apply]
  rcases le_total (f x) 0 with hx | hx <;> simp [abs_of_nonpos, abs_of_nonneg, hx]

end LpAbsHelpers

section DomainGaussGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise product `f • V` of a scalar test function and a vector test field on `⊤`. -/
private def smulTestField (f : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) where
  toFun x := f x • V x
  contDiff' := f.contDiff.smul V.contDiff
  hasCompactSupport' := f.hasCompactSupport.smul_right (f' := ⇑V)
  tsupport_subset' _ _ := trivial

/-- Pointwise product `χ • U` of a smooth function and a vector test field on `⊤`. -/
private def smulFunTestField (χ : WithLp 2 (ℝ × E) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (U : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) where
  toFun x := χ x • U x
  contDiff' := hχ.smul U.contDiff
  hasCompactSupport' := U.hasCompactSupport.smul_left (f := χ)
  tsupport_subset' _ _ := trivial

omit [MeasurableSpace E] [BorelSpace E] in
private lemma tsupport_divergenceCLM_subset {Ω : Opens (WithLp 2 (ℝ × E))}
    (U : 𝓓(Ω, WithLp 2 (ℝ × E))) : tsupport (divergenceCLM U) ⊆ tsupport U := by
  have hcoe : (divergenceCLM U : WithLp 2 (ℝ × E) → ℝ) =
      fun x ↦ TauCeti.traceCLM ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ (U : _ → _) x) := by
    ext x; simp [divergenceCLM_apply]
  rw [hcoe]
  exact (tsupport_comp_subset (map_zero _) _).trans (tsupport_fderiv_subset ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma divergenceCLM_smulTestField (f : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) (x : WithLp 2 (ℝ × E)) :
    divergenceCLM (smulTestField f V) x = f x * divergenceCLM V x + ⟪∇ f x, V x⟫_ℝ := by
  have hf : DifferentiableAt ℝ (f : WithLp 2 (ℝ × E) → ℝ) x :=
    f.contDiff.differentiable (by simp) x
  have hV : DifferentiableAt ℝ (V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) x :=
    V.contDiff.differentiable (by simp) x
  rw [divergenceCLM_apply]
  change LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ (fun y ↦ f y • V y) x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) = _
  rw [trace_fderiv_smul hf hV, divergenceCLM_apply, inner_gradient_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma testFunction_sum_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset (WithLp 2 (ℝ × E)))
    (g : WithLp 2 (ℝ × E) → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), F))
    (z : WithLp 2 (ℝ × E)) : (∑ x ∈ s, g x) z = ∑ x ∈ s, g x z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- **Smooth Gauss–Green divergence bound on a bounded Lipschitz domain.** For every
`f : 𝓓(⊤, ℝ)` and `V : 𝓓(⊤, WithLp 2 (ℝ × E))`,
`‖∫_Ω (f div V + ⟪∇f, V⟫)‖ ≤ ∫_{∂Ω} |f| ‖V‖ dμHE[dim E]`. -/
theorem norm_integral_divergenceCLM_add_inner_gradient_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (f : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ))
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ‖∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (f x * divergenceCLM V x + ⟪∇ f x, V x⟫_ℝ)‖ ≤
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))), |f x| * ‖V x‖ ∂μHE[finrank ℝ E] := by
  classical
  let U : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) := smulTestField f V
  have hU_eq : ∀ x, f x * divergenceCLM V x + ⟪∇ f x, V x⟫_ℝ = divergenceCLM U x :=
    fun x ↦ (divergenceCLM_smulTestField f V x).symm
  simp_rw [hU_eq]
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀, -, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  let U₀ := smulFunTestField ψ₀ hψ₀ U
  let Ux : WithLp 2 (ℝ × E) → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) :=
    fun x ↦ if hx : x ∈ t then smulFunTestField (ψ x) (hψ x hx).1 U else 0
  have hUx_apply (x : WithLp 2 (ℝ × E)) (hx : x ∈ t) (y : WithLp 2 (ℝ × E)) :
      Ux x y = ψ x y • U y := by
    simp [Ux, hx]; rfl
  have hsum_Ω : ∀ y ∈ (Ω : Set (WithLp 2 (ℝ × E))),
      divergenceCLM U y = divergenceCLM U₀ y + ∑ x ∈ t, divergenceCLM (Ux x) y := by
    intro y hy
    have heq : (U : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᶠ[𝓝 y]
        ⇑(U₀ + ∑ x ∈ t, Ux x) := by
      filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
      have hz1 : ψ₀ z + ∑ x ∈ t, ψ x z = 1 := hsum z (subset_closure hz)
      have hzsum : (∑ x ∈ t, Ux x) z = (∑ x ∈ t, ψ x z) • U z := by
        rw [testFunction_sum_apply, Finset.sum_smul]
        exact Finset.sum_congr rfl fun x hx ↦ hUx_apply x hx z
      rw [FunLike.coe_add, Pi.add_apply, hzsum, show U₀ z = ψ₀ z • U z from rfl,
        ← add_smul, hz1, one_smul]
    rw [divergenceCLM_apply, heq.fderiv_eq, ← divergenceCLM_apply (U₀ + ∑ x ∈ t, Ux x) y,
      map_add, map_sum, FunLike.coe_add, Pi.add_apply,
      testFunction_sum_apply (g := fun x ↦ divergenceCLM (Ux x))]
  have hU₀_int : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM U₀ y = 0 := by
    have hsupp : tsupport (divergenceCLM U₀) ⊆ Ω := by
      have hts : tsupport U₀ ⊆ tsupport ψ₀ := tsupport_smul_subset_left _ _
      exact ((tsupport_divergenceCLM_subset U₀).trans hts).trans hψ₀Ω
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp h),
      TestFunction.integral_divergenceCLM_eq_zero]
  have hsplit_Ω : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM U y =
      ∑ x ∈ t, ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM (Ux x) y := by
    rw [setIntegral_congr_fun Ω.isOpen.measurableSet hsum_Ω,
      integral_add ((divergenceCLM U₀).continuous.integrable_of_hasCompactSupport
        (divergenceCLM U₀).hasCompactSupport).integrableOn
        (integrable_finsetSum _ fun x _ ↦
          ((divergenceCLM (Ux x)).continuous.integrable_of_hasCompactSupport
            (divergenceCLM (Ux x)).hasCompactSupport).integrableOn),
      hU₀_int, zero_add,
      integral_finsetSum _ fun x _ ↦
        ((divergenceCLM (Ux x)).continuous.integrable_of_hasCompactSupport
          (divergenceCLM (Ux x)).hasCompactSupport).integrableOn]
  have hchart_bound (x : WithLp 2 (ℝ × E)) (hx : x ∈ t) :
      ‖∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM (Ux x) y‖ ≤
        ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))), ψ x y * ‖U y‖ ∂μHE[finrank ℝ E] := by
    obtain ⟨-, -, hc, -⟩ := hchart x hx
    obtain ⟨-, hψ_range, -, hψ_ts⟩ := hψ x hx
    have hc_cyl : normalCylinder (E := E) (a x - 2 * L * b x) (b x) ⊆
        normalCylinder (E := E) (a x) (b x) :=
      normalCylinder_mono (by nlinarith [L.coe_nonneg, hc.toIsLipschitzChart.radius_pos]) le_rfl
    have hts : tsupport (Ux x) ⊆ e x ⁻¹' normalCylinder (a x) (b x) := by
      have hcoe : (Ux x : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) = fun y ↦ ψ x y • U y :=
        funext fun y ↦ hUx_apply x hx y
      rw [hcoe]
      exact (tsupport_smul_subset_left (ψ x) ⇑U).trans (hψ_ts.trans (preimage_mono hc_cyl))
    have hts_div : tsupport (divergenceCLM (Ux x)) ⊆ e x ⁻¹' normalCylinder (a x) (b x) :=
      (tsupport_divergenceCLM_subset (Ux x)).trans hts
    have hφ_lip := hc.lipschitzWith
    have hset_eq : (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) =
        (e x ⁻¹' (normalEpigraph ⟨φ x, hφ_lip.continuous⟩ : Set (WithLp 2 (ℝ × E)))) ∩
          e x ⁻¹' normalCylinder (a x) (b x) := by
      ext y
      have hchart_mem := hc.toIsLipschitzChart.image_inter_normalCylinder
      constructor
      · rintro ⟨hyΩ, hyC⟩
        have hey : e x y ∈ e x '' (Ω : Set (WithLp 2 (ℝ × E))) ∩ normalCylinder (a x) (b x) :=
          ⟨⟨y, hyΩ, rfl⟩, hyC⟩
        rw [hchart_mem] at hey
        exact ⟨(mem_normalEpigraph _ _).2 hey.1, hyC⟩
      · rintro ⟨hyE, hyC⟩
        have hey : e x y ∈ {z : WithLp 2 (ℝ × E) | φ x z.snd < z.fst} ∩
            normalCylinder (a x) (b x) := ⟨(mem_normalEpigraph _ _).1 hyE, hyC⟩
        rw [← hchart_mem] at hey
        obtain ⟨⟨z, hzΩ, hze⟩, -⟩ := hey
        exact ⟨(e x).injective hze ▸ hzΩ, hyC⟩
    have hUx_zero : ∀ y ∉ e x ⁻¹' normalCylinder (a x) (b x),
        divergenceCLM (Ux x) y = 0 := fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (hts_div h)
    let L_symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
      (e x).linearIsometryEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap
    have hsym_eq : ⇑(e x).symm = fun z ↦ L_symm z + (e x).symm 0 :=
      funext fun z ↦ (e x).injective <| by
        change (e x) ((e x).symm z) = (e x) ((e x).linearIsometryEquiv.symm z +ᵥ (e x).symm 0)
        rw [AffineIsometryEquiv.map_vadd, (e x).apply_symm_apply, (e x).apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply, vadd_eq_add, add_zero]
    have hsym_cd : ContDiff ℝ ∞ (⇑(e x).symm) := by
      rw [hsym_eq]
      exact L_symm.contDiff.add contDiff_const
    let Vx : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) :=
      ⟨fun z ↦ (e x).linearIsometryEquiv (Ux x ((e x).symm z)),
        (e x).linearIsometryEquiv.contDiff.comp ((Ux x).contDiff.comp hsym_cd),
        ((Ux x).hasCompactSupport.comp_isClosedEmbedding
          (e x).symm.isometry.isClosedEmbedding).comp_left (map_zero _),
        fun _ _ ↦ trivial⟩
    have hVx_div (y : WithLp 2 (ℝ × E)) : divergenceCLM Vx (e x y) = divergenceCLM (Ux x) y := by
      have hfd : fderiv ℝ (⇑Vx) (e x y) =
          (e x).linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            fderiv ℝ (⇑(Ux x)) y ∘L L_symm := by
        have hsym := L_symm.hasFDerivAt.add_const ((e x).symm 0) (x := (e x y))
        rw [← hsym_eq] at hsym
        have hux := ((Ux x).contDiff.differentiable (by simp) y).hasFDerivAt
        rw [← (e x).symm_apply_apply y] at hux
        have h1 := hux.comp (e x y) hsym
        rw [(e x).symm_apply_apply y] at h1
        exact ((e x).linearIsometryEquiv.hasFDerivAt.comp (e x y) h1).fderiv
      rw [divergenceCLM_apply, divergenceCLM_apply, hfd]
      simpa only [traceCLM_apply] using
        (e x).linearIsometryEquiv.toContinuousLinearEquiv.traceCLM_comp_comp_symm
          (fderiv ℝ (⇑(Ux x)) y)
    have hemb_e : MeasurableEmbedding (⇑(e x)) :=
      (e x).toIsometryEquiv.toHomeomorph.measurableEmbedding
    have hmp := (e x).measurePreserving
    have hrest (s : Set (WithLp 2 (ℝ × E))) (hs : MeasurableSet s) :
        ∫ y in s, divergenceCLM (Ux x) y =
          ∫ y in s ∩ e x ⁻¹' normalCylinder (a x) (b x), divergenceCLM (Ux x) y :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet
        (inter_subset_left (t := e x ⁻¹' normalCylinder (a x) (b x)))
        (Eventually.of_forall fun y hy ↦ hUx_zero y fun hc' ↦ hy.2 ⟨hy.1, hc'⟩)
    have hint_trans : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM (Ux x) y =
        ∫ z in normalEpigraph ⟨φ x, hφ_lip.continuous⟩, divergenceCLM Vx z := by
      rw [hrest _ Ω.isOpen.measurableSet, hset_eq,
        ← hrest _ ((normalEpigraph ⟨φ x, hφ_lip.continuous⟩).isOpen.preimage
          (e x).continuous).measurableSet,
        ← hmp.setIntegral_preimage_emb hemb_e _
          (normalEpigraph ⟨φ x, hφ_lip.continuous⟩ : Set (WithLp 2 (ℝ × E)))]
      exact setIntegral_congr_fun
        ((normalEpigraph _).isOpen.preimage (e x).continuous).measurableSet
        fun y _ ↦ (hVx_div y).symm
    rw [hint_trans]
    refine (norm_integral_normalEpigraph_divergenceCLM_le hφ_lip Vx).trans_eq ?_
    have hVx_zero : ∀ z ∉ normalCylinder (a x) (b x), Vx z = 0 := fun z hz ↦ by
      have hnt : (e x).symm z ∉ tsupport (Ux x) := fun h ↦ hz (by simpa using hts h)
      rw [show Vx z = (e x).linearIsometryEquiv (Ux x ((e x).symm z)) from rfl,
        image_eq_zero_of_notMem_tsupport hnt, map_zero]
    have hinter_eq : normalGraphEmbedding (φ x) '' univ ∩ normalCylinder (a x) (b x) =
        e x '' (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
          e x ⁻¹' normalCylinder (a x) (b x)) := by
      rw [← hc.image_boundaryParametrization, image_image]
      simp only [(e x).apply_symm_apply]
      ext z
      constructor
      · rintro ⟨⟨y, -, rfl⟩, hzC⟩; exact ⟨y, by simpa using hzC, rfl⟩
      · rintro ⟨y, hyC, rfl⟩; exact ⟨⟨y, trivial, rfl⟩, by simpa using hyC⟩
    have hind_eq : (normalGraphEmbedding (φ x) '' univ).indicator (fun z ↦ ‖Vx z‖) =
        (e x '' (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
          e x ⁻¹' normalCylinder (a x) (b x))).indicator (fun z ↦ ‖Vx z‖) := by
      ext z
      by_cases hz : z ∈ e x '' (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
          e x ⁻¹' normalCylinder (a x) (b x))
      · have hzA : z ∈ normalGraphEmbedding (φ x) '' univ := by
          rw [← hinter_eq] at hz; exact hz.1
        rw [indicator_of_mem hzA, indicator_of_mem hz]
      · rw [indicator_of_notMem hz]
        by_cases hzA : z ∈ normalGraphEmbedding (φ x) '' univ
        · have hzC : z ∉ normalCylinder (a x) (b x) := fun hc' ↦ hz (hinter_eq ▸ ⟨hzA, hc'⟩)
          rw [indicator_of_mem hzA, hVx_zero z hzC, norm_zero]
        · rw [indicator_of_notMem hzA]
    have hmeas_img : MeasurableSet (normalGraphEmbedding (φ x) '' univ) := by
      rw [image_univ]; exact hφ_lip.continuous.isClosed_range_normalGraphEmbedding.measurableSet
    have hmeas_B : MeasurableSet (e x '' (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
        e x ⁻¹' normalCylinder (a x) (b x))) :=
      hemb_e.measurableSet_image.2
        (measurableSet_frontier_inter_preimage_normalCylinder _ (e x) (a x) (b x))
    rw [← integral_indicator hmeas_img, hind_eq, integral_indicator hmeas_B]
    have hmpH := (e x).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
    have hpre_B : (e x).toIsometryEquiv ⁻¹' (e x '' (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
        e x ⁻¹' normalCylinder (a x) (b x))) =
        frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) :=
      preimage_image_eq _ (e x).injective
    have hemb_iso : MeasurableEmbedding (⇑(e x).toIsometryEquiv) :=
      (e x).toIsometryEquiv.toHomeomorph.measurableEmbedding
    rw [← hmpH.setIntegral_preimage_emb hemb_iso (fun z ↦ ‖Vx z‖) _, hpre_B]
    have hnorm_eq (y : WithLp 2 (ℝ × E)) : ‖Vx (e x y)‖ = ψ x y * ‖U y‖ := by
      have h1 : Vx (e x y) = (e x).linearIsometryEquiv (Ux x y) := by
        dsimp [Vx]; change (e x).linearIsometryEquiv (Ux x ((e x).symm (e x y))) = _
        rw [(e x).symm_apply_apply]
      rw [h1, LinearIsometryEquiv.norm_map, hUx_apply x hx y, norm_smul,
        Real.norm_of_nonneg (hψ_range (mem_range_self y)).1]
    have hmeas_F : MeasurableSet (frontier (Ω : Set (WithLp 2 (ℝ × E)))) :=
      isClosed_frontier.measurableSet
    rw [← integral_indicator (measurableSet_frontier_inter_preimage_normalCylinder _ (e x) _ _),
      ← integral_indicator hmeas_F]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyC : y ∈ e x ⁻¹' normalCylinder (a x) (b x)
    · by_cases hyF : y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E)))
      · rw [indicator_of_mem (And.intro hyF hyC), indicator_of_mem hyF,
          AffineIsometryEquiv.coe_toIsometryEquiv, hnorm_eq y]
      · simp [hyF, hyC]
    · have hnot : y ∉ tsupport (ψ x) := fun h ↦ hyC (hc_cyl (hψ_ts h))
      by_cases hyF : y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) <;>
        simp [hyF, hyC, image_eq_zero_of_notMem_tsupport hnot]
  have hfin_frontier : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    isFiniteMeasure_restrict.2
      (euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz hΩ hb).ne
  have hint_frontier (x : WithLp 2 (ℝ × E)) (hx : x ∈ t) :
      Integrable (fun y ↦ ψ x y * ‖U y‖)
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))) := by
    obtain ⟨M, hM⟩ := (U.hasCompactSupport.norm.mul_left (f := ψ x)).exists_bound_of_continuous
      ((hψ x hx).1.continuous.mul U.continuous.norm)
    exact Integrable.of_bound
      ((hψ x hx).1.continuous.mul U.continuous.norm).aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).symm ▸ hM y)
  rw [hsplit_Ω]
  calc ‖∑ x ∈ t, ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM (Ux x) y‖
      ≤ ∑ x ∈ t, ‖∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM (Ux x) y‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ t, ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          ψ x y * ‖U y‖ ∂μHE[finrank ℝ E] := Finset.sum_le_sum hchart_bound
    _ = ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          (∑ x ∈ t, ψ x y) * ‖U y‖ ∂μHE[finrank ℝ E] := by
        rw [← integral_finsetSum _ hint_frontier]
        simp_rw [Finset.sum_mul]
    _ = ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))), |f y| * ‖V y‖ ∂μHE[finrank ℝ E] := by
        refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
        have hy0 : ψ₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          (Ω.isOpen.frontier_eq ▸ hy).2 (hψ₀Ω h)
        have hsum1 : ∑ x ∈ t, ψ x y = 1 := by
          have := hsum y (frontier_subset_closure hy)
          linarith
        rw [hsum1, one_mul]
        rw [show U y = f y • V y from rfl, norm_smul, Real.norm_eq_abs]

/-- **Gauss–Green divergence bound for `W^{1,p}(Ω)` functions.** Passing from whole-space test
functions by density (`TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top`) and continuity of the
frontier trace. -/
theorem norm_integral_value_mul_divergenceCLM_add_inner_gradient_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω p)
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ‖∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.value u x * divergenceCLM V x + ⟪W1p.gradient u x, V x⟫_ℝ)‖ ≤
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        |W1p.frontierTrace hp hΩ hb u x| * ‖V x‖ ∂μHE[finrank ℝ E] := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let μΩ := (volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set (WithLp 2 (ℝ × E)))
  let σ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hD : MemLp (fun x ↦ divergenceCLM V x) p.conjExponent μΩ :=
    ((divergenceCLM V).continuous.memLp_of_hasCompactSupport
      (divergenceCLM V).hasCompactSupport).restrict _
  have hV : MemLp (fun x ↦ (V x : WithLp 2 (ℝ × E))) p.conjExponent μΩ :=
    (V.continuous.memLp_of_hasCompactSupport V.hasCompactSupport).restrict _
  let D := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μΩ p.conjExponent p (hD.toLp _)
  let G := (innerSL ℝ).lpPairing μΩ p.conjExponent p (hV.toLp _)
  have hcLHS : Continuous fun w : W1p volume Ω p ↦
      ‖∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.value w x * divergenceCLM V x + ⟪W1p.gradient w x, V x⟫_ℝ)‖ := by
    have hL (w : W1p volume Ω p) :
        ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
            (W1p.value w x * divergenceCLM V x + ⟪W1p.gradient w x, V x⟫_ℝ) =
          D (W1p.value w) + G (W1p.gradient w) := by
      simp only [D, G, ContinuousLinearMap.lpPairing_eq_integral]
      rw [← integral_add
        (memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
          (Lp.memLp (hD.toLp _)) (Lp.memLp (W1p.value w)))
        (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1
          (Lp.memLp (hV.toLp _)) (Lp.memLp (W1p.gradient w)))]
      refine integral_congr_ae ?_
      filter_upwards [hD.coeFn_toLp, hV.coeFn_toLp] with x h1 h2
      simp only [ContinuousLinearMap.mul_apply', h1, h2]
      rw [innerSL_apply_apply (𝕜 := ℝ), mul_comm, real_inner_comm]
    simp_rw [hL]
    exact ((D.comp (W1p.value (p := p))) + (G.comp (W1p.gradient (p := p)))).continuous.norm
      |>.congr fun w ↦ by
        rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hσfin : IsFiniteMeasure σ := isFiniteMeasure_restrict.2
    (euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz hΩ hb).ne
  obtain ⟨M, hM⟩ := V.hasCompactSupport.norm.exists_bound_of_continuous V.continuous.norm
  have hVn : MemLp (fun x ↦ ‖V x‖) p.conjExponent σ :=
    MemLp.of_bound V.continuous.norm.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa using hM x)
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing σ p.conjExponent p (hVn.toLp _)
  have hcRHS : Continuous fun w : W1p volume Ω p ↦
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        |W1p.frontierTrace hp hΩ hb w x| * ‖V x‖ ∂μHE[finrank ℝ E] := by
    have hR (w : W1p volume Ω p) :
        ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
            |W1p.frontierTrace hp hΩ hb w x| * ‖V x‖ ∂μHE[finrank ℝ E] =
          B (Lp.posPart (W1p.frontierTrace hp hΩ hb w) +
            Lp.posPart (-(W1p.frontierTrace hp hΩ hb w))) := by
      simp only [B, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
      refine integral_congr_ae ?_
      filter_upwards [hVn.coeFn_toLp,
        lp_posPart_add_posPart_neg_ae (W1p.frontierTrace hp hΩ hb w)] with x h1 h2
      rw [h1, h2, mul_comm]
    simp_rw [hR]
    exact B.continuous.comp
      ((Lp.continuous_posPart.add (Lp.continuous_posPart.comp continuous_neg)).comp
        (W1p.frontierTrace hp hΩ hb).continuous)
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).induction_on u
    (isClosed_le hcLHS hcRHS) fun f ↦ ?_
  let uf := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p f)
  have hval : W1p.value uf =ᵐ[μΩ] f := W1p.value_restrictL_ofTestFunctionₗ_ae le_top f
  have hgrad : W1p.gradient uf =ᵐ[μΩ] ∇ (f : WithLp 2 (ℝ × E) → ℝ) := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    refine ae_restrict_of_ae_restrict_of_subset (subset_univ _) ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae p f
  have htr : W1p.frontierTrace hp hΩ hb uf =ᵐ[σ] f :=
    W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb f.continuous.continuousOn hval
  have hLHS_eq : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.value uf x * divergenceCLM V x + ⟪W1p.gradient uf x, V x⟫_ℝ) =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), (f x * divergenceCLM V x + ⟪∇ f x, V x⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hval, hgrad] with x hv hg
    rw [hv, hg]
  have hRHS_eq : ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        |W1p.frontierTrace hp hΩ hb uf x| * ‖V x‖ ∂μHE[finrank ℝ E] =
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))), |f x| * ‖V x‖ ∂μHE[finrank ℝ E] := by
    refine integral_congr_ae ?_
    filter_upwards [htr] with x hx
    rw [hx]
  rw [hLHS_eq, hRHS_eq]
  exact norm_integral_divergenceCLM_add_inner_gradient_le hΩ hb f V

end DomainGaussGreen

/-! ### BV zero-extension theorem for `W^{1,p}(Ω)` -/

section ZeroExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Total variation bound for the zero extension of a Sobolev function.** Extending
`u ∈ W^{1,p}(Ω)` by `0` outside a bounded Lipschitz domain `Ω` gives total variation on `ℝ × E`
at most `∫_Ω ‖∇u‖ + ∫_{∂Ω} |Tr u| dμHE[dim E]`. -/
theorem totalVariationOn_indicator_w1p_lipschitz_le (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    totalVariationOn volume ⊤ ((Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)) ≤
      (∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient u x‖ₑ) +
        ∫⁻ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          ‖W1p.frontierTrace hp hΩ hb u x‖ₑ ∂μHE[finrank ℝ E] := by
  let val := W1p.value u
  let grad := W1p.gradient u
  let tr := W1p.frontierTrace hp hΩ hb u
  have hΩfin : IsFiniteMeasure ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hσfin : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    isFiniteMeasure_restrict.2
      (euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz hΩ hb).ne
  have hgrad_int : Integrable (fun x ↦ ‖grad x‖)
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) :=
    ((Lp.memLp grad).integrable Fact.out).norm
  have htr_int : Integrable (fun x ↦ |tr x|)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    ((Lp.memLp tr).integrable Fact.out).norm
  refine totalVariationOn_le_iff.2 fun V hV ↦ ?_
  have hGG : ‖∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (val x * divergenceCLM V x + ⟪grad x, V x⟫_ℝ)‖ ≤
      ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))), |tr x| * ‖V x‖ ∂μHE[finrank ℝ E] :=
    norm_integral_value_mul_divergenceCLM_add_inner_gradient_le hp hΩ hb u V
  have hbulk1 : Integrable (fun x ↦ val x * divergenceCLM V x)
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) := by
    obtain ⟨M, hM⟩ := (divergenceCLM V).hasCompactSupport.exists_bound_of_continuous
      (divergenceCLM V).continuous
    exact (((Lp.memLp val).integrable Fact.out).bdd_mul
      (divergenceCLM V).continuous.aestronglyMeasurable
      (Eventually.of_forall hM)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hbulk2 : Integrable (fun x ↦ ⟪grad x, V x⟫_ℝ)
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) :=
    hgrad_int.mono' ((Lp.aestronglyMeasurable _).inner V.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hV x)))
  have hpair : ∫ x, divergenceCLM V x * (Ω : Set _).indicator val x =
      ∫ x in (Ω : Set _), val x * divergenceCLM V x := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ (Ω : Set _)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hnorm_inner : ‖∫ x in (Ω : Set _), ⟪grad x, V x⟫_ℝ‖ ≤
      ∫ x in (Ω : Set _), ‖grad x‖ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono hbulk2.norm hgrad_int fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hV x))
  have hnorm_tr : ∫ x in frontier (Ω : Set _),
        |tr x| * ‖V x‖ ∂μHE[finrank ℝ E] ≤
      ∫ x in frontier (Ω : Set _), |tr x| ∂μHE[finrank ℝ E] :=
    integral_mono (htr_int.mono'
      (htr_int.aestronglyMeasurable.mul V.continuous.norm.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
        exact mul_le_of_le_one_right (abs_nonneg _) (hV x)))
      htr_int fun x ↦ mul_le_of_le_one_right (abs_nonneg _) (hV x)
  have hreal_le : ∫ x, divergenceCLM V x * (Ω : Set _).indicator val x ≤
      (∫ x in (Ω : Set _), ‖grad x‖) +
        ∫ x in frontier (Ω : Set _), |tr x| ∂μHE[finrank ℝ E] := by
    rw [hpair]
    have h1 := norm_le_norm_add_norm_sub' (∫ x in (Ω : Set _), val x * divergenceCLM V x)
      (-(∫ x in (Ω : Set _), ⟪grad x, V x⟫_ℝ))
    have h2 : ∫ x in (Ω : Set _), val x * divergenceCLM V x ≤
        ‖∫ x in (Ω : Set _), val x * divergenceCLM V x‖ := Real.le_norm_self _
    have hsub : (∫ x in (Ω : Set _), val x * divergenceCLM V x) -
        (-(∫ x in (Ω : Set _), ⟪grad x, V x⟫_ℝ)) =
        ∫ x in (Ω : Set _), (val x * divergenceCLM V x + ⟪grad x, V x⟫_ℝ) := by
      rw [sub_neg_eq_add, integral_add hbulk1 hbulk2]
    rw [hsub, norm_neg] at h1
    linarith [hGG]
  refine (ENNReal.ofReal_le_ofReal hreal_le).trans_eq ?_
  have hL2 : ENNReal.ofReal (∫ x in frontier (Ω : Set _), |tr x| ∂μHE[finrank ℝ E]) =
      ∫⁻ x in frontier (Ω : Set _), ‖tr x‖ₑ ∂μHE[finrank ℝ E] := by
    simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm
      ((Lp.memLp tr).integrable Fact.out)
  rw [ENNReal.ofReal_add (integral_nonneg fun _ ↦ norm_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _),
    ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp grad).integrable Fact.out), hL2]

/-- **BV zero-extension theorem for `W^{1,p}(Ω)`.** Extending `u ∈ W^{1,p}(Ω)` by zero outside a
bounded Lipschitz domain `Ω` yields a function in `BV(ℝ × E)`. -/
theorem memBV_indicator_w1p_lipschitz (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    MemBV volume ⊤ ((Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u)) := by
  have hΩfin : IsFiniteMeasure ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hσfin : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    isFiniteMeasure_restrict.2
      (euclideanHausdorffMeasure_frontier_lt_top_of_lipschitz hΩ hb).ne
  have hu1 : IntegrableOn (W1p.value u) (Ω : Set (WithLp 2 (ℝ × E))) volume :=
    (Lp.memLp (W1p.value u)).integrable Fact.out
  have hint : IntegrableOn ((Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u))
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) volume := by
    rw [Opens.coe_top, integrableOn_univ]
    exact (integrable_indicator_iff Ω.isOpen.measurableSet).2 hu1
  have hgrad_lt : ∫⁻ x in (Ω : Set (WithLp 2 (ℝ × E))), ‖W1p.gradient u x‖ₑ < (∞ : ℝ≥0∞) :=
    ((Lp.memLp (W1p.gradient u)).integrable Fact.out).2
  have htr_lt : ∫⁻ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
      ‖W1p.frontierTrace hp hΩ hb u x‖ₑ ∂μHE[finrank ℝ E] < (∞ : ℝ≥0∞) :=
    ((Lp.memLp (W1p.frontierTrace hp hΩ hb u)).integrable Fact.out).2
  exact memBV_iff.2 ⟨hint, (totalVariationOn_indicator_w1p_lipschitz_le hp hΩ hb u).trans_lt
    (ENNReal.add_lt_top.2 ⟨hgrad_lt, htr_lt⟩)⟩

end ZeroExtension

/-! ### Non-vacuity witness on the unit disc -/

section Witness

/-- **Non-vacuity witness on the unit ball in `WithLp 2 (ℝ × ℝ)`.** The constant function `1` in
`W^{1,2}(B(0, 1))` extends by zero to `BV(ℝ × ℝ)`, with zero bulk gradient integral and total
variation matching `perimeter volume ⊤ (ball 0 1)` and `μHE[1] (sphere 0 1)` exactly. -/
theorem exists_memBV_w1p_lipschitz_zero_extension_unitBall_witness :
    let B : Opens (WithLp 2 (ℝ × ℝ)) := ⟨ball 0 1, isOpen_ball⟩
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    let _ : IsFiniteMeasure ((volume : Measure (WithLp 2 (ℝ × ℝ))).restrict (B : Set _)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    let hB : (B : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith 1 :=
      isLipschitzDomainWith_ball 0 one_pos one_pos
    let u : W1p volume B 2 := W1p.const 1
    MemBV volume ⊤ ((B : Set (WithLp 2 (ℝ × ℝ))).indicator (W1p.value u)) ∧
      totalVariationOn volume ⊤ ((B : Set (WithLp 2 (ℝ × ℝ))).indicator (W1p.value u)) =
        perimeter volume ⊤ (ball (0 : WithLp 2 (ℝ × ℝ)) 1) ∧
      (∫⁻ x in (B : Set (WithLp 2 (ℝ × ℝ))), ‖W1p.gradient u x‖ₑ) +
        (∫⁻ x in frontier (B : Set (WithLp 2 (ℝ × ℝ))),
          ‖W1p.frontierTrace ENNReal.ofNat_ne_top hB isBounded_ball u x‖ₑ ∂μHE[finrank ℝ ℝ]) =
        μHE[1] (sphere (0 : WithLp 2 (ℝ × ℝ)) 1) ∧
      perimeter volume ⊤ (ball (0 : WithLp 2 (ℝ × ℝ)) 1) =
        μHE[1] (sphere (0 : WithLp 2 (ℝ × ℝ)) 1) := by
  intro B _ _ hB u
  have hu_ae : W1p.value u =ᵐ[volume.restrict (B : Set (WithLp 2 (ℝ × ℝ)))] fun _ ↦ (1 : ℝ) := by
    rw [W1p.value_const]; exact Lp.coeFn_const _ _ _
  have hu_ind : (B : Set (WithLp 2 (ℝ × ℝ))).indicator (W1p.value u) =ᵐ[volume]
      (ball (0 : WithLp 2 (ℝ × ℝ)) 1).indicator 1 :=
    (ae_eq_restrict_iff_indicator_ae_eq isOpen_ball.measurableSet).1 hu_ae
  have htr_ae : W1p.frontierTrace ENNReal.ofNat_ne_top hB isBounded_ball u =ᵐ[
      (μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (B : Set (WithLp 2 (ℝ × ℝ))))] fun _ ↦ (1 : ℝ) :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hB isBounded_ball
      continuousOn_const hu_ae
  have hgrad_zero : ∫⁻ x in (B : Set (WithLp 2 (ℝ × ℝ))), ‖W1p.gradient u x‖ₑ = 0 := by
    have h0 : ⇑(W1p.gradient u) =ᵐ[volume.restrict (B : Set _)] 0 := by
      rw [W1p.gradient_const]; exact Lp.coeFn_zero _ _ _
    have h0e : (fun x ↦ ‖W1p.gradient u x‖ₑ) =ᵐ[volume.restrict (B : Set _)] fun _ ↦ 0 :=
      h0.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae h0e, lintegral_zero]
  have htr_eq : ∫⁻ x in frontier (B : Set (WithLp 2 (ℝ × ℝ))),
        ‖W1p.frontierTrace ENNReal.ofNat_ne_top hB isBounded_ball u x‖ₑ ∂μHE[finrank ℝ ℝ] =
      μHE[1] (sphere (0 : WithLp 2 (ℝ × ℝ)) 1) := by
    have h1e : (fun x ↦ ‖W1p.frontierTrace ENNReal.ofNat_ne_top hB isBounded_ball u x‖ₑ) =ᵐ[
        (μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
          (frontier (B : Set (WithLp 2 (ℝ × ℝ))))] fun _ ↦ 1 :=
      htr_ae.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae h1e]
    simp [B, frontier_ball _ one_ne_zero]
  have hperim_eq : perimeter volume ⊤ (ball (0 : WithLp 2 (ℝ × ℝ)) 1) =
      μHE[1] (sphere (0 : WithLp 2 (ℝ × ℝ)) 1) := by
    have hrank : finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, finrank_prod, finrank_self]
    have hs := euclideanHausdorffMeasure_sphere (0 : WithLp 2 (ℝ × ℝ)) one_pos
    rw [hrank] at hs
    rw [perimeter_ball one_pos, hrank, hs]; simp
  refine ⟨memBV_indicator_w1p_lipschitz ENNReal.ofNat_ne_top hB isBounded_ball u, ?_, ?_, hperim_eq⟩
  · rw [totalVariationOn_congr_ae (ae_restrict_of_ae hu_ind), ← perimeter_def]
  · rw [hgrad_zero, zero_add, htr_eq]

end Witness

end BoundedVariation

end
