module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.MyersSteenrod
public import PaperLib.Geometry.RiemannianMetric.DpRigidity

import PaperLib.Geometry.RiemannianMetric.DpEuclideanLocalization
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Blow-Up Asymptotic and Riemannian Isometry Rigidity of the `d_p` Distance

For a `C^k` Riemannian metric `g` on a compact, connected, boundaryless `T₃` manifold `M` of
positive dimension `n = dim M < p`, this module proves that the Lee–Naber–Neumayer `p`-distance
`g.dpDist p` recovers the intrinsic Riemannian distance `g.edist` at infinitesimal scales with exact
universal Euclidean leading constant `euclideanDpConst n p`:
`g.dpDist p x y / (g.edist x y).toReal ^ ((p - n) / p) → euclideanDpConst n p` uniformly as
`(g.edist x y).toReal → 0⁺`.

Consequently, any bijection `Φ : M ≃ N` between compact, connected, boundaryless `T₃` Riemannian
manifolds of equal dimension `n < p` that preserves `dpDist p` preserves the intrinsic Riemannian
extended distance `edist`; when the manifolds and metrics are smooth, Myers–Steenrod rigidity
upgrades `Φ` to a smooth Riemannian isometry.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.exists_abs_dpDist_div_rpow_sub_euclideanDpConst_le`:
  uniform small-scale blow-up asymptotic of `g.dpDist p x y / (g.edist x y).toReal ^ ((p - n) / p)`
  towards `euclideanDpConst n p`.
* `Bundle.ContMDiffRiemannianMetric.edist_eq_of_dpDist_equiv`: a `dpDist p`-preserving bijection
  between equal-dimensional compact connected boundaryless manifolds preserves `edist`.
* `Bundle.ContMDiffRiemannianMetric.nonempty_riemannianIsometry_of_dpDist_equiv`: smooth
  Riemannian isometry rigidity for `dpDist p`-preserving bijections.
* `Bundle.ContMDiffRiemannianMetric.flatTorusThree_dpDist_rigidity_witness`: non-degenerate
  witness on the flat 3-torus `UnitAddTorus (Fin 3)` at `p = 4`.

## Formalization notes

None.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Pointwise Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

/-! ### 1. Orthonormal coordinates and small-scale blow-up asymptotic of `dpDist` -/

section BlowUpAsymptotic

attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]

/-- Local orthonormal chart around `z : M` with `(r⁻¹, r)` control on gradients, volume measure,
and distances for any distortion `r > 1`. -/
private lemma exists_orthonormal_chart_bounds [T3Space M] [PreconnectedSpace M] [LindelofSpace M]
    [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) (z : M)
    {r : ℝ} (hr1 : 1 < r) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (ρ ρ_d : ℝ),
      0 < ρ ∧ 0 < ρ_d ∧ ball (L (extChartAt I z z)) ρ ⊆ L '' (extChartAt I z).target ∧
      (∀ u ∈ ball (L (extChartAt I z z)) ρ, ∀ f : M → ℝ,
        DifferentiableAt ℝ (f ∘ (extChartAt I z).symm ∘ L.symm) u →
        g.cotangentNorm ((extChartAt I z).symm (L.symm u))
          (mvfderiv I f ((extChartAt I z).symm (L.symm u))) ≤
            r * ‖fderiv ℝ (f ∘ (extChartAt I z).symm ∘ L.symm) u‖ ∧
        ‖fderiv ℝ (f ∘ (extChartAt I z).symm ∘ L.symm) u‖ ≤
          r * g.cotangentNorm ((extChartAt I z).symm (L.symm u))
            (mvfderiv I f ((extChartAt I z).symm (L.symm u)))) ∧
      (∀ {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))},
        IsOpen Ω → Ω ⊆ ball (L (extChartAt I z z)) ρ → ∀ (F : M → ℝ≥0∞),
        ∫⁻ u in Ω, F ((extChartAt I z).symm (L.symm u)) ∂MeasureTheory.volume ≤
          ENNReal.ofReal r * ∫⁻ w in (extChartAt I z).source ∩
            (fun w ↦ L (extChartAt I z w)) ⁻¹' Ω, F w ∂g.volume ∧
        ∫⁻ w in (extChartAt I z).source ∩ (fun w ↦ L (extChartAt I z w)) ⁻¹' Ω, F w ∂g.volume ≤
          ENNReal.ofReal r * ∫⁻ u in Ω,
            F ((extChartAt I z).symm (L.symm u)) ∂MeasureTheory.volume) ∧
      (∀ a ∈ Metric.ball z (ρ_d / 4), ∀ b ∈ Metric.ball z (ρ_d / 4),
        ‖L (extChartAt I z a) - L (extChartAt I z b)‖ ≤ r * (g.edist a b).toReal) ∧
      (∀ a ∈ (extChartAt I z).source ∩
          (fun w ↦ L (extChartAt I z w)) ⁻¹' ball (L (extChartAt I z z)) ρ,
       ∀ b ∈ (extChartAt I z).source ∩
          (fun w ↦ L (extChartAt I z w)) ⁻¹' ball (L (extChartAt I z z)) ρ,
        (g.edist a b).toReal ≤ r * ‖L (extChartAt I z a) - L (extChartAt I z b)‖) := by
  classical
  intro _ _ _
  let _ : IsRiemannianManifold I M := inferInstance
  let _ : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set n := Module.finrank ℝ E; set e := trivializationAt E (fun x : M ↦ TangentSpace I x) z
  have hz_base : z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z
  let U : TangentSpace I z ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I z)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) z))).repr
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (e.continuousLinearEquivAt ℝ z hz_base).symm.trans U.toContinuousLinearEquiv
  have hL_apply : ∀ v : E, L v = U (e.symmL ℝ z v) := fun v ↦
    congrArg U (e.symmL_apply hz_base v).symm
  have hL_inner : ∀ v w : E, ⟪L v, L w⟫_ℝ = ⟪e.symmL ℝ z v, e.symmL ℝ z w⟫_ℝ := fun v w ↦ by
    rw [hL_apply, hL_apply, U.inner_map_map]
  have hL_e : ∀ v : TangentSpace I z, L (e.continuousLinearMapAt ℝ z v) = U v := fun v ↦ by
    rw [hL_apply, e.symmL_continuousLinearMapAt hz_base]
  have he_Lsymm : ∀ u : EuclideanSpace ℝ (Fin n), e.symmL ℝ z (L.symm u) = U.symm u := fun u ↦ by
    have h1 : L.symm u = e.continuousLinearMapAt ℝ z (U.symm u) :=
      L.injective (by rw [L.apply_symm_apply, hL_e, U.apply_symm_apply])
    rw [h1, e.symmL_continuousLinearMapAt hz_base]
  set φ := extChartAt I z
  let ψ : M → EuclideanSpace ℝ (Fin n) := fun w ↦ L (φ w)
  let ψinv : EuclideanSpace ℝ (Fin n) → M := fun u ↦ φ.symm (L.symm u)
  set μE : Measure E := (Module.finBasis ℝ E).addHaar
  set μn : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  set ρ₀ : ℝ := chartVolumeDensity (I := I) z z
  have hρ₀_pos : 0 < ρ₀ := TauCeti.chartVolumeDensity_pos z hz_base
  have hmap_μ : Measure.map L μE = ρ₀⁻¹.toNNReal • μn :=
    TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume z L hL_inner
  have htriv1 := eventually_norm_symmL_trivializationAt_self_comp_lt E
    (fun x : M ↦ TangentSpace I x) z hr1
  have htriv2 := eventually_norm_symmL_trivializationAt_comp_self_lt E
    (fun x : M ↦ TangentSpace I x) z hr1
  have hdens_cont : ContinuousAt (chartVolumeDensity (I := I) z) z :=
    (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) z).continuousOn.continuousAt
      (e.open_baseSet.mem_nhds hz_base)
  let good : Set M := {y : M | y ∈ (chartAt H z).source ∧
    ‖e.symmL ℝ z ∘L e.continuousLinearMapAt ℝ y‖ < r ∧
    ‖e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ z‖ < r ∧
    r⁻¹ * ρ₀ ≤ chartVolumeDensity (I := I) z y ∧ chartVolumeDensity (I := I) z y ≤ r * ρ₀}
  have hgood_nhds : good ∈ 𝓝 z := Filter.inter_mem (chart_source_mem_nhds H z) (Filter.inter_mem
    htriv1 (Filter.inter_mem htriv2 (Filter.inter_mem
      (hdens_cont.eventually (le_mem_nhds (by nlinarith [inv_lt_one_of_one_lt₀ hr1])))
      (hdens_cont.eventually (ge_mem_nhds (by nlinarith))))))
  have hL_tgt : L '' φ.target ∈ 𝓝 (ψ z) := by
    rw [show L '' φ.target = L.symm ⁻¹' φ.target by
      ext u
      exact ⟨fun ⟨v, hv, h⟩ ↦ by simpa [← h] using hv, fun h ↦ ⟨L.symm u, h, L.apply_symm_apply u⟩⟩]
    have htgt : φ.target ∈ 𝓝 (φ z) := mem_interior_iff_mem_nhds.mp
      ((I.isInteriorPoint_iff).1 (BoundarylessManifold.isInteriorPoint (I := I) (x := z)))
    exact L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [ψ] using htgt)
  have hψinv_good : ψinv ⁻¹' good ∈ 𝓝 (ψ z) := by
    have h1 : ContinuousAt φ.symm (L.symm (ψ z)) := by
      simpa [φ, ψ, extChartAt_to_inv, φ.left_inv (mem_extChartAt_source z)] using
        continuousAt_extChartAt_symm (I := I) z
    have hc : ContinuousAt ψinv (ψ z) := h1.comp L.symm.continuous.continuousAt
    rw [ContinuousAt, show ψinv (ψ z) = z by
      dsimp only [ψinv, ψ]; rw [L.symm_apply_apply, φ.left_inv (mem_extChartAt_source z)]] at hc
    exact hc hgood_nhds
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hL_tgt hψinv_good)
  obtain ⟨ρ_d, hρ_d, hρ_d_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (chart_source_mem_nhds H z) htriv1)
  have hLu_tgt : ∀ u ∈ ball (ψ z) ρ, L.symm u ∈ φ.target := fun u hu ↦ by
    obtain ⟨v, hv, hvu⟩ := (hρ_sub hu).1; rwa [← hvu, L.symm_apply_apply]
  refine ⟨L, ρ, ρ_d, hρ, hρ_d, fun u hu ↦ (hρ_sub hu).1, ?_, ?_, ?_, ?_⟩
  · -- Gradient comparison
    intro u hu f hd
    set y := ψinv u; have hy : y ∈ good := (hρ_sub hu).2
    have hφy : φ y = L.symm u := φ.right_inv (hLu_tgt u hu)
    change DifferentiableAt ℝ (f ∘ ψinv) u at hd
    have hd_comp : DifferentiableAt ℝ (f ∘ ψinv) (L (φ y)) := by
      simpa only [hφy, L.apply_symm_apply] using hd
    have hcomp_eq : f ∘ φ.symm = (f ∘ ψinv) ∘ L := by ext v; simp [ψinv]
    have hdφ : DifferentiableAt ℝ (f ∘ φ.symm) (φ y) := by
      rw [hcomp_eq]; exact hd_comp.comp (φ y) L.toContinuousLinearMap.differentiableAt
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (by rw [extChartAt_source]; exact hy.1) hdφ
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy.1] at hmf
    have hfd_comp : fderiv ℝ (f ∘ φ.symm) (φ y) =
        (fderiv ℝ (f ∘ ψinv) u).comp L.toContinuousLinearMap := by
      rw [hcomp_eq]; simpa only [hφy, L.apply_symm_apply] using
        (hd_comp.hasFDerivAt.comp (φ y) L.toContinuousLinearMap.hasFDerivAt).fderiv
    constructor
    · have hfac : mvfderiv I f y = ((fderiv ℝ (f ∘ ψinv) u).comp
          (U : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
          (e.symmL ℝ z ∘L e.continuousLinearMapAt ℝ y) := by
        ext v; rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf,
          NormedSpace.fromTangentSpace_apply]
        change fderiv ℝ (f ∘ φ.symm) (φ y) (e.continuousLinearMapAt ℝ y v) =
          fderiv ℝ (f ∘ ψinv) u (U (e.symmL ℝ z (e.continuousLinearMapAt ℝ y v)))
        rw [hfd_comp, ContinuousLinearMap.comp_apply, ← hL_apply]; rfl
      rw [g.cotangentNorm_def, hfac]
      calc _ ≤ ‖(fderiv ℝ (f ∘ ψinv) u).comp
              (U : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
              ‖e.symmL ℝ z ∘L e.continuousLinearMapAt ℝ y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖fderiv ℝ (f ∘ ψinv) u‖ * ‖e.symmL ℝ z ∘L e.continuousLinearMapAt ℝ y‖ := by
            rw [(fderiv ℝ (f ∘ ψinv) u).opNorm_comp_linearIsometryEquiv U]
        _ ≤ r * ‖fderiv ℝ (f ∘ ψinv) u‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy.2.1.le (norm_nonneg _)
    · have hfac : fderiv ℝ (f ∘ ψinv) u = (mvfderiv I f y).comp
          ((e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ z).comp
            (U.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I z)) := by
        ext ξ
        have h1 : fderiv ℝ (f ∘ ψinv) u ξ = fderiv ℝ (f ∘ φ.symm) (φ y) (L.symm ξ) := by
          rw [hfd_comp, ContinuousLinearMap.comp_apply]
          change _ = fderiv ℝ (f ∘ ψinv) u (L (L.symm ξ)); rw [L.apply_symm_apply]
        rw [h1]; change _ = mvfderiv I f y (e.symmL ℝ y (e.continuousLinearMapAt ℝ z (U.symm ξ)))
        rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf,
          NormedSpace.fromTangentSpace_apply]
        change _ = fderiv ℝ (f ∘ φ.symm) (φ y)
          (e.continuousLinearMapAt ℝ y (e.symmL ℝ y (e.continuousLinearMapAt ℝ z (U.symm ξ))))
        rw [e.continuousLinearMapAt_symmL hy.1, ← he_Lsymm ξ, e.continuousLinearMapAt_symmL hz_base]
      change ‖fderiv ℝ (f ∘ ψinv) u‖ ≤ r * g.cotangentNorm y (mvfderiv I f y)
      rw [hfac, g.cotangentNorm_def]
      calc _ ≤ ‖mvfderiv I f y‖ * ‖(e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ z).comp
              (U.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I z)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖mvfderiv I f y‖ * ‖e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ z‖ := by
            rw [(e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ z).opNorm_comp_linearIsometryEquiv U.symm]
        _ ≤ r * ‖mvfderiv I f y‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy.2.2.1.le (norm_nonneg _)
  · -- Volume comparison
    intro Ω hΩ hΩρ F
    have hΩtgt : L.symm '' Ω ⊆ φ.target := fun v ⟨u, hu, huv⟩ ↦ huv ▸ hLu_tgt u (hΩρ hu)
    have hLsymm_open : IsOpen (L.symm '' Ω) := L.symm.toHomeomorph.isOpenMap Ω hΩ
    have hpre_eq : φ.source ∩ ψ ⁻¹' Ω = φ.source ∩ φ ⁻¹' (L.symm '' Ω) := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_image, ψ]; constructor
      · rintro ⟨hw, hLw⟩; exact ⟨hw, L (φ w), hLw, L.symm_apply_apply _⟩
      · rintro ⟨hw, u, hu, hLu⟩
        exact ⟨hw, by have := congrArg L hLu; rw [L.apply_symm_apply] at this; rwa [← this]⟩
    have hchg : ∫⁻ y in L.symm '' Ω, F (φ.symm y) ∂μE =
        ENNReal.ofReal ρ₀⁻¹ * ∫⁻ u in Ω, F (ψinv u) ∂μn := by
      rw [← lintegral_indicator hLsymm_open.measurableSet, ← lintegral_indicator hΩ.measurableSet]
      have hmb := MeasureTheory.lintegral_map_equiv (μ := μE)
        (Ω.indicator fun u ↦ F (ψinv u)) L.toHomeomorph.toMeasurableEquiv
      rw [show Measure.map L.toHomeomorph.toMeasurableEquiv μE = ρ₀⁻¹.toNNReal • μn from hmap_μ,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        show (ρ₀⁻¹.toNNReal : ℝ≥0∞) = ENNReal.ofReal ρ₀⁻¹ from rfl] at hmb
      rw [hmb]; refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ L.symm '' Ω
      · have hLy : L y ∈ Ω := by rcases hy with ⟨u, hu, rfl⟩; simpa using hu
        simp [hy, hLy, ψinv]
      · have hLy : L y ∉ Ω := fun h ↦ hy ⟨L y, h, L.symm_apply_apply y⟩
        simp [hy, hLy]
    rw [hpre_eq, g.volume_eq_riemannianVolume,
      TauCeti.setLIntegral_riemannianVolume_inter_preimage z hLsymm_open hΩtgt F]
    constructor
    · have h1 : ENNReal.ofReal (r⁻¹ * ρ₀) * ∫⁻ y in L.symm '' Ω, F (φ.symm y) ∂μE ≤
          ∫⁻ y in L.symm '' Ω, ENNReal.ofReal (chartVolumeDensity (I := I) z (φ.symm y)) *
            F (φ.symm y) ∂μE := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hLsymm_open.measurableSet fun y ⟨u, hu, huy⟩ ↦ ?_
        rw [← huy]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρ_sub (hΩρ hu)).2.2.2.2.1) _
      rw [hchg] at h1
      have hcancel : ENNReal.ofReal r * (ENNReal.ofReal (r⁻¹ * ρ₀) * ENNReal.ofReal ρ₀⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le,
          show r * (r⁻¹ * ρ₀ * ρ₀⁻¹) = 1 by field_simp [hr0.ne', hρ₀_pos.ne'], ENNReal.ofReal_one]
      calc ∫⁻ u in Ω, F (ψinv u) ∂μn
          = ENNReal.ofReal r * (ENNReal.ofReal (r⁻¹ * ρ₀) * ENNReal.ofReal ρ₀⁻¹) *
              ∫⁻ u in Ω, F (ψinv u) ∂μn := by rw [hcancel, one_mul]
        _ = ENNReal.ofReal r * (ENNReal.ofReal (r⁻¹ * ρ₀) *
              (ENNReal.ofReal ρ₀⁻¹ * ∫⁻ u in Ω, F (ψinv u) ∂μn)) := by simp only [mul_assoc]
        _ ≤ _ := mul_le_mul_right h1 _
    · have h1 : ∫⁻ y in L.symm '' Ω, ENNReal.ofReal (chartVolumeDensity (I := I) z (φ.symm y)) *
            F (φ.symm y) ∂μE ≤ ENNReal.ofReal (r * ρ₀) * ∫⁻ y in L.symm '' Ω, F (φ.symm y) ∂μE := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' hLsymm_open.measurableSet fun y ⟨u, hu, huy⟩ ↦ ?_
        rw [← huy]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hρ_sub (hΩρ hu)).2.2.2.2.2) _
      rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show r * ρ₀ * ρ₀⁻¹ = r by field_simp [hρ₀_pos.ne']] at h1
      exact h1
  · -- Distance comparison 1: `‖ψ a - ψ b‖ ≤ r * (g.edist a b).toReal`
    intro a ha b hb
    have hdist_ab : dist a b < ρ_d / 2 := calc
      dist a b ≤ dist a z + dist z b := dist_triangle a z b
      _ < ρ_d / 2 := by rw [dist_comm z b]; linarith [mem_ball.mp ha, mem_ball.mp hb]
    set εd : ℝ := min (ρ_d / 2 - dist a b) (dist a b + 1)
    have hεd : 0 < εd := lt_min (sub_pos.mpr hdist_ab) (by positivity)
    have hle_eps : ∀ ε' > (0 : ℝ), ‖ψ a - ψ b‖ ≤ r * (dist a b + ε') := fun ε' hε' ↦ by
      set δ' : ℝ := min ε' εd; have hδ' : 0 < δ' := lt_min hε' hεd
      obtain ⟨γ, hγ0, hγ1, hγc, hγlen⟩ :=
        TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt
          I (lt_add_of_le_of_pos (le_refl (dist a b)) hδ')
      have hγmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (chartAt H z).source ∧
          ‖e.symmL ℝ z ∘SL e.continuousLinearMapAt ℝ (γ s)‖ ≤ r := fun s hs ↦ by
        have hed := (TauCeti.IsRiemannianManifold.edist_le_pathELength
          (hγc.mono (Icc_subset_Icc_right hs.2)) hs.1).trans
          (Manifold.pathELength_mono (le_refl 0) hs.2)
        have hreal : (EDist.edist (γ 0) (γ s)).toReal < ρ_d / 2 := by
          have := ENNReal.toReal_lt_of_lt_ofReal (hed.trans_lt hγlen)
          linarith [min_le_right ε' εd, min_le_left (ρ_d / 2 - dist a b) (dist a b + 1)]
        have has' : dist (γ 0) (γ s) = (EDist.edist (γ 0) (γ s)).toReal := by
          rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
            IsRiemannianManifold.out (I := I)]
        have hzs : dist (γ s) z < ρ_d := by
          linarith [dist_triangle (γ s) a z, dist_comm (γ s) a, hγ0 ▸ has'.symm ▸ hreal,
            mem_ball.mp ha]
        exact ⟨(hρ_d_sub (mem_ball.mpr hzs)).1, (hρ_d_sub (mem_ball.mpr hzs)).2.le⟩
      have hℓ := ContinuousLinearMap.enorm_apply_extChartAt_sub_le_mul_pathELength
        (U : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin n)) (zero_le_one' ℝ) hγc hγmem
      have hU_eq : ∀ v : E,
          (U : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin n)) v = L v := fun v ↦ by
        have h1 := hL_e (v : TangentSpace I z)
        rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self z v] at h1; exact h1.symm
      have hUnorm : ‖(U : TangentSpace I z →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
      have hed : ‖ψ b - ψ a‖ₑ ≤ ENNReal.ofReal (r * (dist a b + δ')) := by
        rw [hγ0, hγ1] at hℓ
        calc ‖ψ b - ψ a‖ₑ ≤ ENNReal.ofReal r * ‖(U : TangentSpace I z →L[ℝ]
                EuclideanSpace ℝ (Fin n))‖ₑ * pathELength I γ 0 1 := by
              simpa only [ψ, ← map_sub, hU_eq] using hℓ
          _ ≤ ENNReal.ofReal r * 1 * ENNReal.ofReal (dist a b + δ') := by
              rw [← ofReal_norm]
              exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_one.mpr hUnorm) _) hγlen.le
          _ = ENNReal.ofReal (r * (dist a b + δ')) := by rw [mul_one, ← ENNReal.ofReal_mul hr0.le]
      have hR : ‖ψ a - ψ b‖ ≤ r * (dist a b + δ') := by
        rw [norm_sub_rev, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]; exact hed
      exact hR.trans (by gcongr; exact min_le_left ε' εd)
    have hlim : ‖ψ a - ψ b‖ ≤ r * dist a b := le_of_forall_pos_le_add fun ε' hε' ↦ by
      calc ‖ψ a - ψ b‖ ≤ r * (dist a b + ε' / r) := hle_eps _ (div_pos hε' hr0)
        _ = r * dist a b + ε' := by field_simp [hr0.ne']
    rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
      ← g.edist_def] at hlim
  · -- Distance comparison 2: `(g.edist a b).toReal ≤ r * ‖ψ a - ψ b‖`
    intro a ha b hb
    have hseg_sub : segment ℝ (ψ a) (ψ b) ⊆ ball (ψ z) ρ :=
      (convex_ball (ψ z) ρ).segment_subset ha.2 hb.2
    have hψinv_cd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I 1 ψinv (ball (ψ z) ρ) :=
      (contMDiffOn_extChartAt_symm z).comp
        L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun u hu ↦ hLu_tgt u hu
    have hmf_bound : ∀ u ∈ segment ℝ (ψ a) (ψ b),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψinv u (ψ b - ψ a)‖ ≤ r * ‖ψ b - ψ a‖ := by
      intro u hu; have huρ := hseg_sub hu; have huy : ψinv u ∈ good := (hρ_sub huρ).2
      have hmd_ψinv : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψinv u :=
        (hψinv_cd.mdifferentiableOn one_ne_zero).mdifferentiableAt (isOpen_ball.mem_nhds huρ)
      have hmdφ : MDifferentiableAt I 𝓘(ℝ, E) φ (ψinv u) :=
        ((contMDiffOn_extChartAt (I := I) (x := z)).mdifferentiableOn one_ne_zero).mdifferentiableAt
          ((chartAt H z).open_source.mem_nhds huy.1)
      have h1 : HasMFDerivAt I 𝓘(ℝ, E) φ (ψinv u) (e.continuousLinearMapAt ℝ (ψinv u)) := by
        rw [TangentBundle.continuousLinearMapAt_trivializationAt huy.1]; exact hmdφ.hasMFDerivAt
      have h2 := h1.comp u hmd_ψinv.hasMFDerivAt
      have hev : (φ ∘ ψinv) =ᶠ[𝓝 u] L.symm := by
        filter_upwards [isOpen_ball.mem_nhds huρ] with v hv
        exact φ.right_inv (hLu_tgt v hv)
      have h3 := (L.symm.toContinuousLinearMap.hasFDerivAt (x := u)).hasMFDerivAt
        |>.congr_of_eventuallyEq hev
      have hcomp_eq : e.continuousLinearMapAt ℝ (ψinv u) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          ψinv u (ψ b - ψ a)) = L.symm (ψ b - ψ a) := by
        have hleft : e.continuousLinearMapAt ℝ (ψinv u) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
            ψinv u (ψ b - ψ a)) =
            tangentSpaceCast 𝓘(ℝ, E) (L.symm u) ((φ ∘ ψinv) u) (L.symm (ψ b - ψ a)) :=
          congrArg (fun T ↦ T (ψ b - ψ a)) (h2.mfderiv.symm.trans h3.mfderiv)
        have hcast : tangentSpaceCast 𝓘(ℝ, E) (L.symm u) ((φ ∘ ψinv) u) (L.symm (ψ b - ψ a)) =
            L.symm (ψ b - ψ a) :=
          eq_of_heq (TauCeti.heq_tangentSpaceCast (φ.right_inv (hLu_tgt u huρ)).symm _)
        exact hleft.trans hcast
      have hvec : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψinv u (ψ b - ψ a) =
          ((e.symmL ℝ (ψinv u) ∘L e.continuousLinearMapAt ℝ z).comp
            (U.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I z)) (ψ b - ψ a) := by
        calc mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψinv u (ψ b - ψ a)
            = e.symmL ℝ (ψinv u) (e.continuousLinearMapAt ℝ (ψinv u)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ψinv u (ψ b - ψ a))) :=
              (e.symmL_continuousLinearMapAt huy.1 _).symm
          _ = e.symmL ℝ (ψinv u) (L.symm (ψ b - ψ a)) := by rw [hcomp_eq]
          _ = _ := by
              change e.symmL ℝ (ψinv u) (L.symm (ψ b - ψ a)) =
                e.symmL ℝ (ψinv u) (e.continuousLinearMapAt ℝ z (U.symm (ψ b - ψ a)))
              rw [← he_Lsymm (ψ b - ψ a), e.continuousLinearMapAt_symmL hz_base]
      rw [hvec]
      calc _ ≤ ‖(e.symmL ℝ (ψinv u) ∘L e.continuousLinearMapAt ℝ z).comp
              (U.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I z)‖ * ‖ψ b - ψ a‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖e.symmL ℝ (ψinv u) ∘L e.continuousLinearMapAt ℝ z‖ * ‖ψ b - ψ a‖ := by
            rw [(e.symmL ℝ (ψinv u) ∘L e.continuousLinearMapAt ℝ z).opNorm_comp_linearIsometryEquiv
              U.symm]
        _ ≤ r * ‖ψ b - ψ a‖ := mul_le_mul_of_nonneg_right huy.2.2.1.le (norm_nonneg _)
    have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I)
      (f := ψinv) (a := ψ a) (b := ψ b) (C := r * ‖ψ b - ψ a‖)
      (fun u hu ↦ hψinv_cd.contMDiffAt (isOpen_ball.mem_nhds (hseg_sub hu))) hmf_bound
    rw [show ψinv (ψ a) = a by dsimp only [ψinv, ψ]; rw [L.symm_apply_apply, φ.left_inv ha.1],
      show ψinv (ψ b) = b by dsimp only [ψinv, ψ]; rw [L.symm_apply_apply, φ.left_inv hb.1],
      IsRiemannianManifold.out (I := I), ← g.edist_def] at hed
    rw [norm_sub_rev]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hed

/-- Local two-sided blow-up bounds around `z : M`. -/
private lemma exists_nhds_dpDist_bounds [CompactSpace M] [T3Space M] [PreconnectedSpace M]
    [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    {ε : ℝ} (hε : 0 < ε) (z : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
    ∃ δz > (0 : ℝ), ∀ x ∈ Metric.ball z δz, ∀ y ∈ Metric.ball z δz,
      (euclideanDpConst (Module.finrank ℝ E) p - ε) *
          (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) ≤ g.dpDist p x y ∧
      g.dpDist p x y ≤ (euclideanDpConst (Module.finrank ℝ E) p + ε) *
          (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) := by
  classical
  intro _ _ _
  set n := Module.finrank ℝ E; set c := euclideanDpConst n p
  have hc : 0 < c := euclideanDpConst_pos hn hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hp1 : 1 < p := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  set α : ℝ := (p - (n : ℝ)) / p; have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hα_lt1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one hp0]; linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn]
  set r : ℝ := (1 + ε / (4 * (c + ε))) ^ (1 / 3 : ℝ)
  have hr1 : 1 < r := Real.one_lt_rpow (by linarith [show 0 < ε / (4 * (c + ε)) by positivity])
    (by norm_num)
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr3 : r ^ (3 : ℕ) = 1 + ε / (4 * (c + ε)) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  obtain ⟨L, ρ, ρ_d, hρ, hρ_d, hρ_tgt, hgrad, hvol, hdist_ψ_le, hdist_g_le⟩ :=
    exists_orthonormal_chart_bounds g z hr1
  set φ := extChartAt I z
  let ψ : M → EuclideanSpace ℝ (Fin n) := fun w ↦ L (φ w)
  let ψinv : EuclideanSpace ℝ (Fin n) → M := fun u ↦ φ.symm (L.symm u)
  set μn : Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  set η_u : ℝ := ε / (4 * (c + 1)); have hη_u : 0 < η_u := by positivity
  have hupper_const : (1 + η_u) * c * r ^ (3 : ℕ) ≤ c + ε := by
    have h1 : η_u * c ≤ ε / 4 := by
      rw [show η_u * c = (ε / 4) * (c / (c + 1)) by dsimp only [η_u]; field_simp]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    have h2 : (c + ε / 4) * (ε / (4 * (c + ε))) ≤ ε / 4 := by
      rw [show (c + ε / 4) * (ε / (4 * (c + ε))) = (ε / 4) * ((c + ε / 4) / (c + ε)) by field_simp]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    rw [hr3]; nlinarith [show 0 < ε / (4 * (c + ε)) by positivity]
  obtain ⟨Λ, hΛ1, hdyad⟩ := abs_sub_le_euclideanDpConst_mul_dyadic hn hp hη_u
  set η_l : ℝ := min (ε / 4) (c / 4); have hη_l : 0 < η_l := lt_min (by positivity) (by positivity)
  have hlower_const : c - ε ≤ r⁻¹ ^ (3 : ℕ) * (c - η_l) := by
    have h2 : (c - ε) * (ε / (4 * (c + ε))) ≤ ε / 4 := by
      rw [show (c - ε) * (ε / (4 * (c + ε))) = (ε / 4) * ((c - ε) / (c + ε)) by field_simp]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    rw [inv_pow]; refine (le_inv_mul_iff₀ (pow_pos hr0 3)).mpr ?_
    rw [hr3]; linarith [min_le_left (ε / 4) (c / 4)]
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h; simp [e₀] at this
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨u₀, hu₀_smooth, hu₀_cpt, hu₀_E, hu₀_val⟩ :=
    exists_contDiff_hasCompactSupport_abs_sub_gt hn hp hη_l he₀_ne
  have hu₀_cd : ContDiff ℝ 1 u₀ := hu₀_smooth.of_le (by simp)
  rw [sub_zero, he₀_norm, Real.one_rpow, mul_one] at hu₀_val
  obtain ⟨R₀, hR₀_sub⟩ := hu₀_cpt.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  set R₀' : ℝ := max R₀ 1; have hR₀'_pos : 0 < R₀' := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hR₀'_sub : tsupport u₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R₀' :=
    hR₀_sub.trans (ball_subset_ball (le_max_left R₀ 1))
  set ρ_s : ℝ := min (ρ / (4 * Λ)) (ρ / (4 * (R₀' + 1)))
  have hρ_s : 0 < ρ_s := lt_min (by positivity) (by positivity)
  have hsmall_nhds : φ.source ∩ ψ ⁻¹' ball (ψ z) ρ_s ∈ 𝓝 z :=
    Filter.inter_mem (by rw [extChartAt_source]; exact chart_source_mem_nhds H z)
      ((L.continuous.continuousAt.comp (continuousAt_extChartAt z)).preimage_mem_nhds
        (ball_mem_nhds (ψ z) hρ_s))
  obtain ⟨δz, hδz, hδz_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds z (by positivity : (0 : ℝ) < ρ_d / 4)) hsmall_nhds)
  refine ⟨δz, hδz, fun x hx y hy ↦ ?_⟩
  have hx_s := hδz_sub hx; have hy_s := hδz_sub hy
  set s : ℝ := ‖ψ x - ψ y‖; set d : ℝ := (g.edist x y).toReal
  have hs_lt : s < 2 * ρ_s := calc
    s = dist (ψ x) (ψ y) := (dist_eq_norm _ _).symm
    _ ≤ dist (ψ x) (ψ z) + dist (ψ z) (ψ y) := dist_triangle _ _ _
    _ < 2 * ρ_s := by rw [dist_comm (ψ z)]; linarith [mem_ball.mp hx_s.2.2, mem_ball.mp hy_s.2.2]
  have hρ_s_le : ρ_s ≤ ρ / 4 := (min_le_left _ _).trans
    (div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith))
  have hy_dist : dist (ψ y) (ψ z) < ρ / 4 := (mem_ball.mp hy_s.2.2).trans_le hρ_s_le
  constructor
  · -- Lower bound
    rcases eq_or_ne x y with rfl | hxy_ne
    · simp [Real.zero_rpow hα_pos.ne', d]
    have hx_ρ : x ∈ φ.source ∩ ψ ⁻¹' ball (ψ z) ρ :=
      ⟨hx_s.2.1, ball_subset_ball (hρ_s_le.trans (by linarith)) hx_s.2.2⟩
    have hy_ρ : y ∈ φ.source ∩ ψ ⁻¹' ball (ψ z) ρ :=
      ⟨hy_s.2.1, ball_subset_ball (hρ_s_le.trans (by linarith)) hy_s.2.2⟩
    have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      hxy_ne (φ.injOn hx_s.2.1 hy_s.2.1 (L.injective h)))
    have hd_le_rs : d ≤ r * s := hdist_g_le x hx_ρ y hy_ρ
    set u_dir : EuclideanSpace ℝ (Fin n) := s⁻¹ • (ψ x - ψ y)
    have hu_dir : ‖u_dir‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
    let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      Submodule.reflection (ℝ ∙ (u_dir - e₀))ᗮ
    have hTu : T u_dir = e₀ := Submodule.reflection_sub (hu_dir.trans he₀_norm.symm)
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ s ^ α * u₀ (T (s⁻¹ • (w - ψ y)))
    have hu_cd : ContDiff ℝ 1 u := contDiff_const.mul (hu₀_cd.comp
      (T.toContinuousLinearEquiv.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)))
    let HΦ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      ((Homeomorph.subRight (ψ y)).trans
        (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs_pos.ne'))).trans T.toHomeomorph
    have hu_cpt : HasCompactSupport u := (hu₀_cpt.comp_homeomorph HΦ).mul_left
    have hu_tsupp : tsupport u ⊆ ball (ψ z) ρ := fun w hw ↦ by
      have hsub_s : Function.support u ⊆ HΦ ⁻¹' Function.support u₀ :=
        fun t ht h0 ↦ ht (by change s ^ α * u₀ (HΦ t) = 0; rw [h0, mul_zero])
      have hw0 : T (s⁻¹ • (w - ψ y)) ∈ tsupport u₀ := by
        have hcl := closure_mono hsub_s hw; rwa [← HΦ.preimage_closure] at hcl
      have hw_norm : ‖w - ψ y‖ < R₀' * s := by
        have h1 : ‖T (s⁻¹ • (w - ψ y))‖ < R₀' := by
          simpa [mem_ball, dist_zero_right] using hR₀'_sub hw0
        rw [T.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)] at h1
        linarith [(inv_mul_lt_iff₀ hs_pos).mp h1]
      have hs_lt_R : s < 2 * (ρ / (4 * (R₀' + 1))) :=
        hs_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
      have hRs : R₀' * s < ρ / 2 := calc
        R₀' * s < R₀' * (2 * (ρ / (4 * (R₀' + 1)))) := mul_lt_mul_of_pos_left hs_lt_R hR₀'_pos
        _ = (ρ / 2) * (R₀' / (R₀' + 1)) := by field_simp; ring
        _ ≤ ρ / 2 := (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            (by positivity)).trans_eq (mul_one _)
      exact mem_ball.mpr (by
        linarith [dist_triangle w (ψ y) (ψ z), (dist_eq_norm w (ψ y)).symm ▸ hw_norm])
    have hu_fd : ∀ w, ‖fderiv ℝ u w‖ =
        s ^ α * s⁻¹ * ‖fderiv ℝ u₀ (T (s⁻¹ • (w - ψ y)))‖ := fun w ↦ by
      have h1 : HasFDerivAt (fun t ↦ T (s⁻¹ • (t - ψ y))) (s⁻¹ • T.toContinuousLinearMap) w :=
        (T.toContinuousLinearMap.hasFDerivAt.comp w
          (((hasFDerivAt_id w).sub_const (ψ y)).const_smul s⁻¹)).congr_fderiv (by ext v; simp)
      have h2 : HasFDerivAt u ((s ^ α * s⁻¹) • ((fderiv ℝ u₀ (T (s⁻¹ • (w - ψ y)))).comp
          (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) w :=
        (((hu₀_cd.differentiable one_ne_zero _).hasFDerivAt.comp w h1).const_smul
          (s ^ α)).congr_fderiv (by ext v; simp [mul_smul])
      rw [h2.fderiv, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs_pos α) (inv_pos.mpr hs_pos)),
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    have hu_E : ∫ w, ‖fderiv ℝ u w‖ ^ p ∂μn ≤ 1 := by
      simp_rw [hu_fd, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hs_pos.le α)
        (inv_nonneg.mpr hs_pos.le)) (norm_nonneg _), integral_const_mul]
      have htr : ∫ w, ‖fderiv ℝ u₀ (T (s⁻¹ • (w - ψ y)))‖ ^ p ∂μn =
          s ^ n * ∫ w, ‖fderiv ℝ u₀ w‖ ^ p ∂μn := by
        rw [integral_sub_right_eq_self (μ := μn) (fun w ↦ ‖fderiv ℝ u₀ (T (s⁻¹ • w))‖ ^ p) (ψ y),
          Measure.integral_comp_smul_of_nonneg μn (fun w ↦ ‖fderiv ℝ u₀ (T w)‖ ^ p) s⁻¹
            (hR := inv_nonneg.mpr hs_pos.le)]
        simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
        congr 1; exact T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
          (fun w ↦ ‖fderiv ℝ u₀ w‖ ^ p)
      rw [htr, ← mul_assoc, show (s ^ α * s⁻¹) ^ p * s ^ n = 1 by
        rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le α) (inv_nonneg.mpr hs_pos.le),
          Real.inv_rpow hs_pos.le, ← Real.rpow_mul hs_pos.le,
          show α * p = p - (n : ℝ) by dsimp only [α]; field_simp [hp0.ne'],
          ← Real.rpow_neg hs_pos.le, ← Real.rpow_natCast s n, ← Real.rpow_add hs_pos,
          ← Real.rpow_add hs_pos, show (p - (n : ℝ)) + -p + (n : ℝ) = 0 by ring, Real.rpow_zero],
        one_mul]
      exact hu₀_E
    have hts_uL : ∀ v ∈ tsupport (u ∘ L), L v ∈ tsupport u := fun v hv ↦ by
      have h1 : v ∈ closure (L.toHomeomorph ⁻¹' Function.support u) := hv
      rw [← L.toHomeomorph.preimage_closure] at h1; exact h1
    have hts_E : tsupport (u ∘ L) ⊆ φ.target := fun v hv ↦ by
      obtain ⟨v', hv', hv'eq⟩ := hρ_tgt (hu_tsupp (hts_uL v hv)); rwa [← L.injective hv'eq]
    obtain ⟨F, hF_cd, _, hF_tsupp, hF_eq⟩ :=
      TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (n := (1 : ℕ∞ω))
        (hu_cd.comp L.toContinuousLinearEquiv.contDiff)
        (hu_cpt.comp_homeomorph L.toHomeomorph) hts_E
    have hF_comp : ∀ w ∈ ball (ψ z) ρ, F (ψinv w) = u w := fun w hw ↦ by
      obtain ⟨v, hv, hvu⟩ := hρ_tgt hw
      dsimp only [ψinv]; rw [← hvu, L.symm_apply_apply]; exact hF_eq v hv
    have hF_x : F x = u (ψ x) := by
      have := hF_comp (ψ x) hx_ρ.2; dsimp only [ψinv, ψ] at this
      rwa [L.symm_apply_apply, φ.left_inv hx_s.2.1] at this
    have hF_y : F y = u (ψ y) := by
      have := hF_comp (ψ y) hy_ρ.2; dsimp only [ψinv, ψ] at this
      rwa [L.symm_apply_apply, φ.left_inv hy_s.2.1] at this
    have hF_supp_sub : Function.support (fun w ↦ (g.cotangentNorm w (mvfderiv I F w)) ^ p) ⊆
        φ.source ∩ ψ ⁻¹' ball (ψ z) ρ := fun w hw ↦ by
      have hw_ts : w ∈ tsupport F := by
        by_contra hnt; apply hw
        have hev : F =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
        have hmv : mvfderiv I F w = 0 := by
          ext ξ; rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) (0 : ℝ) w).congr_of_eventuallyEq
              hev).mfderiv]; rfl
        simp [hmv, g.cotangentNorm_zero, Real.zero_rpow hp0.ne']
      obtain ⟨v, hv_ts, hvw⟩ := hF_tsupp hw_ts
      have hvt : v ∈ φ.target := hts_E hv_ts
      rw [← hvw]; refine ⟨φ.map_target hvt, ?_⟩
      change L (φ (φ.symm v)) ∈ ball (ψ z) ρ; rw [φ.right_inv hvt]
      exact hu_tsupp (hts_uL v hv_ts)
    have hF_int : Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I F w)) ^ p) g.volume :=
      ((g.continuous_cotangentNorm_mvfderiv hF_cd).rpow_const fun _ ↦ Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_E : ∫ w, (g.cotangentNorm w (mvfderiv I F w)) ^ p ∂g.volume ≤ r ^ (p + 1) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hF_int
        (ae_of_all _ fun w ↦ Real.rpow_nonneg (g.cotangentNorm_nonneg _ _) p)]
      have hopen : IsOpen (φ.source ∩ ψ ⁻¹' ball (ψ z) ρ) := by
        have hpre : φ.source ∩ ψ ⁻¹' ball (ψ z) ρ = φ.source ∩ φ ⁻¹' (L.symm '' ball (ψ z) ρ) := by
          ext w; simp only [mem_inter_iff, mem_preimage, mem_image, ψ]; constructor
          · rintro ⟨hw, hLw⟩; exact ⟨hw, L (φ w), hLw, L.symm_apply_apply _⟩
          · rintro ⟨hw, v, hv, hLv⟩
            exact ⟨hw, by have := congrArg L hLv; rw [L.apply_symm_apply] at this; rwa [← this]⟩
        rw [hpre]; exact isOpen_extChartAt_preimage' z (L.symm.toHomeomorph.isOpenMap _ isOpen_ball)
      have hsupp_eq : ∫⁻ w, ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I F w)) ^ p) ∂g.volume =
          ∫⁻ w in φ.source ∩ ψ ⁻¹' ball (ψ z) ρ,
            ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I F w)) ^ p) ∂g.volume := by
        rw [← lintegral_indicator hopen.measurableSet]; refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ φ.source ∩ ψ ⁻¹' ball (ψ z) ρ
        · simp [hw]
        · simp [hw, Function.notMem_support.mp fun hm ↦ hw (hF_supp_sub hm)]
      have hu_int_all : Integrable (fun w ↦ ‖fderiv ℝ u w‖ ^ p) μn :=
        ((hu_cd.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le)
          |>.integrable_of_hasCompactSupport
            ((hu_cpt.fderiv ℝ).comp_left (g := fun S : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ ‖S‖ ^ p)
              (by simp [Real.zero_rpow hp0.ne']))
      rw [hsupp_eq]
      calc _ ≤ ENNReal.ofReal r * ∫⁻ w in ball (ψ z) ρ,
              ENNReal.ofReal ((g.cotangentNorm (ψinv w) (mvfderiv I F (ψinv w))) ^ p) ∂μn :=
            (hvol isOpen_ball subset_rfl _).2
        _ ≤ ENNReal.ofReal r * ∫⁻ w in ball (ψ z) ρ,
              ENNReal.ofReal (r ^ p) * ENNReal.ofReal (‖fderiv ℝ u w‖ ^ p) ∂μn := by
            refine mul_le_mul_right (setLIntegral_mono' isOpen_ball.measurableSet fun w hw ↦ ?_) _
            have hev : (F ∘ ψinv) =ᶠ[𝓝 w] u := by
              filter_upwards [isOpen_ball.mem_nhds hw] with t ht; exact hF_comp t ht
            have hgh := (hgrad w hw F
              ((hu_cd.differentiable one_ne_zero w).congr_of_eventuallyEq hev)).1
            change g.cotangentNorm (ψinv w) (mvfderiv I F (ψinv w)) ≤
              r * ‖fderiv ℝ (F ∘ ψinv) w‖ at hgh
            rw [hev.fderiv_eq] at hgh
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le p),
              ← Real.mul_rpow hr0.le (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (g.cotangentNorm_nonneg _ _) hgh hp0.le)
        _ = ENNReal.ofReal (r ^ (p + 1)) * ∫⁻ w in ball (ψ z) ρ,
              ENNReal.ofReal (‖fderiv ℝ u w‖ ^ p) ∂μn := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul hr0.le, mul_comm r, ← Real.rpow_add_one hr0.ne']
        _ ≤ ENNReal.ofReal (r ^ (p + 1)) * ENNReal.ofReal (∫ w, ‖fderiv ℝ u w‖ ^ p ∂μn) := by
            rw [ofReal_integral_eq_lintegral_ofReal hu_int_all
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
            exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
        _ ≤ ENNReal.ofReal (r ^ (p + 1)) := by
            simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr hu_E)
              (ENNReal.ofReal (r ^ (p + 1)))
    set γ_s : ℝ := r ^ (-((p + 1) / p)); have hγ_pos : 0 < γ_s := Real.rpow_pos_of_pos hr0 _
    let f : M → ℝ := fun w ↦ γ_s * F w
    have hf_cd : ContMDiff I 𝓘(ℝ) 1 f := contMDiff_const.mul hF_cd
    have hf_int : Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I f w)) ^ p) g.volume :=
      ((g.continuous_cotangentNorm_mvfderiv hf_cd).rpow_const fun _ ↦ Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf_E : ∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume ≤ 1 := by
      have hmv : ∀ w, mvfderiv I f w = γ_s • mvfderiv I F w := fun w ↦
        ((hF_cd.mdifferentiable one_ne_zero w).hasMFDerivAt.const_smul γ_s).mfderiv
      simp_rw [hmv, g.cotangentNorm_smul, abs_of_pos hγ_pos,
        Real.mul_rpow hγ_pos.le (g.cotangentNorm_nonneg _ _), integral_const_mul]
      calc γ_s ^ p * ∫ w, (g.cotangentNorm w (mvfderiv I F w)) ^ p ∂g.volume
          ≤ γ_s ^ p * r ^ (p + 1) := mul_le_mul_of_nonneg_left hF_E (Real.rpow_nonneg hγ_pos.le p)
        _ = 1 := by
            dsimp only [γ_s]; rw [← Real.rpow_mul hr0.le, neg_mul, div_mul_cancel₀ _ hp0.ne',
              ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    have hf_val : |f x - f y| = γ_s * |u₀ e₀ - u₀ 0| * s ^ α := by
      dsimp only [f]; rw [hF_x, hF_y, show u (ψ x) = s ^ α * u₀ e₀ by dsimp only [u]; rw [hTu],
        show u (ψ y) = s ^ α * u₀ 0 by simp [u], ← mul_sub, ← mul_sub, abs_mul, abs_mul,
        abs_of_pos hγ_pos, abs_of_pos (Real.rpow_pos_of_pos hs_pos α)]; ring
    have hγ_ge : r⁻¹ ^ (2 : ℕ) ≤ γ_s := by
      dsimp only [γ_s]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le]
      exact Real.rpow_le_rpow_of_exponent_le hr1.le
        (by rw [Nat.cast_ofNat, neg_le_neg_iff, div_le_iff₀ hp0]; linarith)
    have hs_ge : r⁻¹ * d ^ α ≤ s ^ α := calc
      r⁻¹ * d ^ α = r ^ (-1 : ℝ) * d ^ α := by rw [Real.rpow_neg_one]
      _ ≤ r ^ (-α) * d ^ α := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith))
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = (r⁻¹ * d) ^ α := by
          rw [Real.mul_rpow (inv_nonneg.mpr hr0.le) ENNReal.toReal_nonneg, Real.inv_rpow hr0.le,
            ← Real.rpow_neg hr0.le]
      _ ≤ s ^ α := Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hr0).mpr hd_le_rs) hα_pos.le
    have hc_sub_pos : 0 ≤ c - η_l := by linarith [min_le_right (ε / 4) (c / 4)]
    calc (c - ε) * d ^ α ≤ (r⁻¹ ^ (3 : ℕ) * (c - η_l)) * d ^ α := by gcongr
      _ = r⁻¹ ^ (2 : ℕ) * (c - η_l) * (r⁻¹ * d ^ α) := by ring
      _ ≤ γ_s * |u₀ e₀ - u₀ 0| * s ^ α := by gcongr
      _ = |f x - f y| := hf_val.symm
      _ ≤ g.dpDist p x y :=
          g.abs_sub_le_dpDist (g.dpDist_bddAbove hn hp x y) hf_cd hf_int hf_E
  · -- Upper bound
    have hs_le_rd : s ≤ r * d := hdist_ψ_le x hx_s.1 y hy_s.1
    have hs_lt_Λ : s < 2 * (ρ / (4 * Λ)) :=
      hs_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
    have hΛs : Λ * s < ρ / 2 := calc
      Λ * s < Λ * (2 * (ρ / (4 * Λ))) := mul_lt_mul_of_pos_left hs_lt_Λ (zero_lt_one.trans hΛ1)
      _ = ρ / 2 := by field_simp [(zero_lt_one.trans hΛ1).ne']; ring
    have hcb_y_sub : closedBall (ψ y) (ρ / 2) ⊆ ball (ψ z) ρ := fun u hu ↦
      mem_ball.mpr (by linarith [dist_triangle u (ψ y) (ψ z), mem_closedBall.mp hu])
    have hball_y_sub : ball (ψ y) (ρ / 2) ⊆ ball (ψ z) ρ := ball_subset_closedBall.trans hcb_y_sub
    have hz0_int : Integrable (fun w ↦
        (g.cotangentNorm w (mvfderiv I (fun _ : M ↦ (0 : ℝ)) w)) ^ p) g.volume := by
      have hz0 : ∀ w : M,
          (g.cotangentNorm w (mvfderiv I (fun _ : M ↦ (0 : ℝ)) w)) ^ p = 0 := fun w ↦ by
        have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) w = 0 := by
          ext v; rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_const]; rfl
        rw [h0, g.cotangentNorm_zero, Real.zero_rpow hp0.ne']
      simp_rw [hz0]; exact integrable_zero M ℝ g.volume
    rw [dpDist_def]
    refine csSup_le ⟨0, ⟨fun _ ↦ 0, contMDiff_const, hz0_int, by
      have hz0 : ∀ w : M,
          (g.cotangentNorm w (mvfderiv I (fun _ : M ↦ (0 : ℝ)) w)) ^ p = 0 := fun w ↦ by
        have h0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) w = 0 := by
          ext v; rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_const]; rfl
        rw [h0, g.cotangentNorm_zero, Real.zero_rpow hp0.ne']
      simp_rw [hz0, integral_zero]; exact zero_le_one, by simp⟩⟩ ?_
    rintro t ⟨f, hf, _, hE, rfl⟩
    have hu_cd_ρ : ContDiffOn ℝ 1 (f ∘ ψinv) (ball (ψ z) ρ) :=
      (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm z).comp
        L.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun u hu ↦ by
          obtain ⟨v, hv, hvu⟩ := hρ_tgt hu; change L.symm u ∈ φ.target
          rwa [← hvu, L.symm_apply_apply])).contDiffOn
    have hu_int : IntegrableOn (fun u ↦ ‖fderiv ℝ (f ∘ ψinv) u‖ ^ p) (ball (ψ y) (ρ / 2)) μn :=
      ((((hu_cd_ρ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcb_y_sub).norm.rpow_const
        fun _ _ ↦ Or.inr hp0.le).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have hdy := hdyad (f ∘ ψinv) (ψ y) (ψ x) hΛs (half_pos hρ) (hu_cd_ρ.mono hball_y_sub) hu_int
    rw [show (f ∘ ψinv) (ψ x) = f x by
        dsimp only [Function.comp_apply, ψinv, ψ]; rw [L.symm_apply_apply, φ.left_inv hx_s.2.1],
      show (f ∘ ψinv) (ψ y) = f y by
        dsimp only [Function.comp_apply, ψinv, ψ]; rw [L.symm_apply_apply, φ.left_inv hy_s.2.1]]
      at hdy
    have hint_g : Integrable (fun w ↦ (g.cotangentNorm w (mvfderiv I f w)) ^ p) g.volume :=
      ((g.continuous_cotangentNorm_mvfderiv hf).rpow_const fun _ ↦ Or.inr hp0.le)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hE_u_le : ∫ u in ball (ψ y) (ρ / 2), ‖fderiv ℝ (f ∘ ψinv) u‖ ^ p ∂μn ≤ r ^ (p + 1) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hu_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      have hvol1 := (hvol isOpen_ball hball_y_sub
        (fun w ↦ ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I f w)) ^ p))).1
      calc _ ≤ ∫⁻ u in ball (ψ y) (ρ / 2), ENNReal.ofReal (r ^ p) *
              ENNReal.ofReal ((g.cotangentNorm (ψinv u) (mvfderiv I f (ψinv u))) ^ p) ∂μn := by
            refine setLIntegral_mono' isOpen_ball.measurableSet fun u hu ↦ ?_
            have hgl := (hgrad u (hball_y_sub hu) f ((hu_cd_ρ.differentiableOn one_ne_zero
              ).differentiableAt (isOpen_ball.mem_nhds (hball_y_sub hu)))).2
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le p),
              ← Real.mul_rpow hr0.le (g.cotangentNorm_nonneg _ _)]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hgl hp0.le)
        _ = ENNReal.ofReal (r ^ p) * ∫⁻ u in ball (ψ y) (ρ / 2),
              ENNReal.ofReal ((g.cotangentNorm (ψinv u) (mvfderiv I f (ψinv u))) ^ p) ∂μn :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (r ^ p) * (ENNReal.ofReal r * ∫⁻ w,
              ENNReal.ofReal ((g.cotangentNorm w (mvfderiv I f w)) ^ p) ∂g.volume) :=
            mul_le_mul_right (hvol1.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)) _
        _ = ENNReal.ofReal (r ^ (p + 1)) * ENNReal.ofReal
              (∫ w, (g.cotangentNorm w (mvfderiv I f w)) ^ p ∂g.volume) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun w ↦
              Real.rpow_nonneg (g.cotangentNorm_nonneg _ _) p), ← mul_assoc,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le p), ← Real.rpow_add_one hr0.ne']
        _ ≤ ENNReal.ofReal (r ^ (p + 1)) := by
            simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr hE)
              (ENNReal.ofReal (r ^ (p + 1)))
    have hE_rpow : (∫ u in ball (ψ y) (ρ / 2), ‖fderiv ℝ (f ∘ ψinv) u‖ ^ p ∂μn) ^ (1 / p) ≤
        r ^ (2 : ℕ) := by
      refine (Real.rpow_le_rpow (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) p) hE_u_le (by positivity)).trans ?_
      rw [← Real.rpow_mul hr0.le, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr1.le
        (by rw [Nat.cast_ofNat, mul_one_div, div_le_iff₀ hp0]; linarith)
    have hs_rpow : s ^ α ≤ r * d ^ α := calc
      s ^ α ≤ (r * d) ^ α := Real.rpow_le_rpow (norm_nonneg _) hs_le_rd hα_pos.le
      _ = r ^ α * d ^ α := Real.mul_rpow hr0.le ENNReal.toReal_nonneg
      _ ≤ r ^ (1 : ℝ) * d ^ α := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hr1.le hα_lt1.le)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = r * d ^ α := by rw [Real.rpow_one]
    calc |f x - f y| ≤ (1 + η_u) * c * r ^ (2 : ℕ) * (r * d ^ α) := hdy.trans (by gcongr)
      _ = (1 + η_u) * c * r ^ (3 : ℕ) * d ^ α := by ring
      _ ≤ (c + ε) * d ^ α := by gcongr

/-- **Small-scale blow-up asymptotic of `dpDist`.** On a compact, connected, boundaryless `T₃`
`C^1` manifold `M` with `0 < dim M < p` and a `C^k` Riemannian metric `g`, the normalized
`p`-distance `g.dpDist p x y / (g.edist x y).toReal ^ ((p - dim M) / p)` converges uniformly to
the universal Euclidean constant `euclideanDpConst (dim M) p` as `(g.edist x y).toReal → 0⁺`. -/
theorem exists_abs_dpDist_div_rpow_sub_euclideanDpConst_le
    [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E) (hp : (Module.finrank ℝ E : ℝ) < p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y : M, 0 < (g.edist x y).toReal → (g.edist x y).toReal < δ →
      |g.dpDist p x y / (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) -
        euclideanDpConst (Module.finrank ℝ E) p| ≤ ε := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := inferInstance
  rcases isEmpty_or_nonempty M with hM_empty | hM_ne
  · exact ⟨1, one_pos, fun x ↦ (hM_empty.false x).elim⟩
  choose δz hδz hbd using fun z ↦ exists_nhds_dpDist_bounds g hn hp hε z
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : M ↦ Metric.ball z (δz z))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hδz x)⟩)
  obtain ⟨δ, hδ, hleb⟩ := CompactSpace.lebesgue_number_lemma
    (fun z : {z : M // z ∈ t} ↦ Metric.ball z.val (δz z.val)) (fun _ ↦ isOpen_ball) (by
      ext x; simp only [mem_iUnion, mem_univ, iff_true, Subtype.exists]
      simpa using ht (mem_univ x))
  refine ⟨δ, hδ, fun x y hpos hlt ↦ ?_⟩
  have hdiam : diam ({x, y} : Set M) ≤ δ := diam_le_of_forall_dist_le hδ.le fun a ha b hb ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [hδ.le]
    · rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I),
        ← g.edist_def]; exact hlt.le
    · rw [dist_comm, TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
        (M := M) (I := I), ← g.edist_def]; exact hlt.le
    · simp [hδ.le]
  obtain ⟨⟨z, _⟩, hzsub⟩ := hleb {x, y} (insert_nonempty x {y}) hdiam
  have ⟨hlo, hup⟩ := hbd z x (hzsub (by simp)) y (hzsub (by simp))
  have hdα : 0 < (g.edist x y).toReal ^ ((p - (Module.finrank ℝ E : ℝ)) / p) :=
    Real.rpow_pos_of_pos hpos _
  exact abs_le.mpr ⟨by
      rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, le_div_iff₀ hdα]; exact hlo,
    by rw [sub_le_iff_le_add', div_le_iff₀ hdα]; exact hup⟩

end BlowUpAsymptotic

/-! ### 2. Riemannian distance and smooth isometry rigidity -/

section DistanceRigidity

variable {E₁ H₁ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {k₁ : ℕ∞ω}
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ 1 M]
  [MeasurableSpace M] [BorelSpace M]
  {E₂ H₂ N : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {k₂ : ℕ∞ω}
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]
  [MeasurableSpace N] [BorelSpace N]

/-- One-sided distance contraction for a `dpDist p`-preserving bijection. -/
private lemma edist_le_of_dpDist_equiv
    [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I₁.Boundaryless]
    [CompactSpace N] [T3Space N] [PreconnectedSpace N] [I₂.Boundaryless]
    (g : ContMDiffRiemannianMetric I₁ k₁ E₁ (fun x : M ↦ TangentSpace I₁ x))
    (h : ContMDiffRiemannianMetric I₂ k₂ E₂ (fun y : N ↦ TangentSpace I₂ y))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E₁) (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    (hp : (Module.finrank ℝ E₁ : ℝ) < p)
    (Φ : M ≃ N) (hΦ : ∀ x y : M, h.dpDist p (Φ x) (Φ y) = g.dpDist p x y) :
    ∀ x y : M, h.edist (Φ x) (Φ y) ≤ g.edist x y := by
  classical
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₁ (fun x : M ↦ TangentSpace I₁ x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I₁ M
  let _ : IsRiemannianManifold I₁ M := inferInstance
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I₂ y) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₂ (fun y : N ↦ TangentSpace I₂ y) :=
    Bundle.instIsContinuousRiemannianBundle h.toContinuousRiemannianMetric
  let _ : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric I₂ N
  let _ : IsRiemannianManifold I₂ N := inferInstance
  set n := Module.finrank ℝ E₁
  have hn₂ : 0 < Module.finrank ℝ E₂ := hdim ▸ hn
  have hp₂ : (Module.finrank ℝ E₂ : ℝ) < p := hdim ▸ hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  set c : ℝ := euclideanDpConst n p; have hc : 0 < c := euclideanDpConst_pos hn hp
  set α : ℝ := (p - (n : ℝ)) / p; have hα : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hcont_h : Continuous fun q : N × N ↦ (h.edist q.1 q.2).toReal :=
    continuousOn_univ.mp <| h.continuousOn_toReal_edist.mono fun q _ ↦ by
      rw [mem_ofPred_eq, h.edist_def]
      exact (TauCeti.Manifold.riemannianEDist_ne_top I₂ q.1 q.2).lt_top
  have huc : ∀ δN > (0 : ℝ), ∃ δM > (0 : ℝ), ∀ a b : M,
      (g.edist a b).toReal < δM → (h.edist (Φ a) (Φ b)).toReal < δN := fun δN hδN ↦ by
    set K : Set (N × N) := {q : N × N | δN ≤ (h.edist q.1 q.2).toReal}
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun a b _ ↦ by_contra fun hge ↦ ?_⟩
      have : (Φ a, Φ b) ∈ K := not_lt.mp hge; rw [hKe] at this; exact this
    · obtain ⟨q₀, hq₀K, hq₀min⟩ := (isClosed_le continuous_const hcont_h).isCompact.exists_isMinOn
        hKne (h.continuous_dpDist hn₂ hp₂).continuousOn
      have hq₀_ne : q₀.1 ≠ q₀.2 := fun heq ↦ by
        have : δN ≤ (h.edist q₀.1 q₀.2).toReal := hq₀K; rw [heq] at this; simp at this; linarith
      set m : ℝ := h.dpDist p q₀.1 q₀.2; have hm : 0 < m := h.dpDist_pos_of_ne hn₂ hp₂ hq₀_ne
      obtain ⟨δ₁, hδ₁, hbd₁⟩ := g.exists_abs_dpDist_div_rpow_sub_euclideanDpConst_le hn hp one_pos
      set δM : ℝ := min δ₁ ((m / (c + 2)) ^ α⁻¹)
      refine ⟨δM, lt_min hδ₁ (Real.rpow_pos_of_pos (by positivity) _), fun a b hab ↦ ?_⟩
      by_cases hab_eq : a = b
      · subst hab_eq; simp [hδN]
      have hdg_pos : 0 < (g.edist a b).toReal := by
        rw [g.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
        exact dist_pos.mpr hab_eq
      have hdp_le : g.dpDist p a b ≤ (c + 1) * (g.edist a b).toReal ^ α :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hdg_pos α)).mp (by
          linarith [(abs_le.mp (hbd₁ a b hdg_pos (hab.trans_le (min_le_left _ _)))).2])
      have hrpow : (g.edist a b).toReal ^ α < m / (c + 2) := by
        have h2 := Real.rpow_lt_rpow hdg_pos.le (hab.trans_le (min_le_right _ _)) hα
        rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h2
      have hdp_lt : g.dpDist p a b < m := by
        have := mul_lt_mul_of_pos_left hrpow (by linarith : (0 : ℝ) < c + 1)
        have hmul : (c + 2) * (m / (c + 2)) = m := mul_div_cancel₀ m (by linarith)
        nlinarith [div_pos hm (by linarith : (0 : ℝ) < c + 2)]
      by_contra hge
      have hle_m : m ≤ h.dpDist p (Φ a) (Φ b) := hq₀min (show (Φ a, Φ b) ∈ K from not_lt.mp hge)
      rw [hΦ] at hle_m; linarith
  have hlip : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a b : M,
      (g.edist a b).toReal < δ → (h.edist (Φ a) (Φ b)).toReal ≤ (1 + ε) * (g.edist a b).toReal := by
    intro ε hε
    set κ : ℝ := (1 + ε) ^ α; have hκ1 : 1 < κ := Real.one_lt_rpow (by linarith) hα
    set η : ℝ := min (c * (κ - 1) / (κ + 1)) (c / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hη_lt_c : η < c := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hc)
    have hrat : (c + η) / (c - η) ≤ κ := (div_le_iff₀ (sub_pos.mpr hη_lt_c)).mpr (by
      have h1 : η * (κ + 1) ≤ c * (κ - 1) :=
        (le_div_iff₀ (by linarith : (0 : ℝ) < κ + 1)).mp (min_le_left _ _)
      linarith)
    obtain ⟨δg, hδg, hbdg⟩ := g.exists_abs_dpDist_div_rpow_sub_euclideanDpConst_le hn hp hη
    obtain ⟨δh, hδh, hbdh⟩ := h.exists_abs_dpDist_div_rpow_sub_euclideanDpConst_le hn₂ hp₂ hη
    obtain ⟨δM, hδM, hucM⟩ := huc δh hδh
    refine ⟨min δg δM, lt_min hδg hδM, fun a b hab ↦ ?_⟩
    rcases eq_or_ne a b with rfl | hne
    · simp
    have hdg_pos : 0 < (g.edist a b).toReal := by
      rw [g.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
      exact dist_pos.mpr hne
    have hdh_pos : 0 < (h.edist (Φ a) (Φ b)).toReal := by
      rw [h.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
      exact dist_pos.mpr fun heq ↦ hne (Φ.injective heq)
    have h1 := (abs_le.mp (hbdg a b hdg_pos (hab.trans_le (min_le_left _ _)))).2
    have h2 := (abs_le.mp (hbdh (Φ a) (Φ b) hdh_pos
      (hucM a b (hab.trans_le (min_le_right _ _))))).1
    rw [← hdim] at h2
    have hup : g.dpDist p a b ≤ (c + η) * (g.edist a b).toReal ^ α :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hdg_pos α)).mp (by linarith)
    have hlo : (c - η) * (h.edist (Φ a) (Φ b)).toReal ^ α ≤ g.dpDist p a b := by
      rw [← hΦ]; exact (le_div_iff₀ (Real.rpow_pos_of_pos hdh_pos α)).mp (by linarith)
    have hpow_le : (h.edist (Φ a) (Φ b)).toReal ^ α ≤ κ * (g.edist a b).toReal ^ α :=
      (by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hη_lt_c), mul_comm]
        exact hlo.trans hup :
        _ ≤ ((c + η) / (c - η)) * (g.edist a b).toReal ^ α).trans
        (mul_le_mul_of_nonneg_right hrat (Real.rpow_nonneg hdg_pos.le α))
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hdh_pos.le α) hpow_le (inv_nonneg.mpr hα.le)
    rw [← Real.rpow_mul hdh_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hdg_pos.le α), ← Real.rpow_mul hdg_pos.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one, show κ ^ α⁻¹ = 1 + ε by
        dsimp only [κ]; rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hα.ne', Real.rpow_one]]
      at hfin
    exact hfin
  intro x y
  have hfin_h : h.edist (Φ x) (Φ y) ≠ ⊤ := by
    rw [h.edist_def]; exact TauCeti.Manifold.riemannianEDist_ne_top I₂ _ _
  have hfin_g : g.edist x y ≠ ⊤ := by
    rw [g.edist_def]; exact TauCeti.Manifold.riemannianEDist_ne_top I₁ _ _
  rw [← ENNReal.ofReal_toReal hfin_h, ← ENNReal.ofReal_toReal hfin_g]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_)
  set d_xy : ℝ := (g.edist x y).toReal
  set ε : ℝ := ε₀ / (2 * (d_xy + 1)); have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hlip_δ⟩ := hlip ε hε
  set r : ℝ := d_xy + min (ε₀ / (2 * (1 + ε))) 1
  have hr_nonneg : 0 ≤ r := add_nonneg ENNReal.toReal_nonneg (le_min (by positivity) zero_le_one)
  have hr_gt : dist x y < r := by
    rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (M := M) (I := I₁),
      ← g.edist_def]
    have : 0 < min (ε₀ / (2 * (1 + ε))) 1 := lt_min (by positivity) one_pos
    dsimp only [r, d_xy]; linarith
  obtain ⟨γ, hγ0, hγ1, hγc, hγlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt I₁ hr_gt
  obtain ⟨η₀, hη₀, hη₀_bd⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγc.continuousOn)) δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt η₀⁻¹
  set K' : ℕ := max K 1
  have hK'_R : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_right K 1))
  have hinv_lt : (1 : ℝ) / (K' : ℝ) < η₀ := by
    rw [one_div]; exact inv_lt_of_inv_lt₀ hη₀ (hK.trans_le (Nat.cast_le.mpr (le_max_left K 1)))
  have htri : ∀ m ≤ K', (h.edist (Φ (γ 0)) (Φ (γ ((m : ℝ) / (K' : ℝ))))).toReal ≤
      ∑ i ∈ Finset.range m,
        (h.edist (Φ (γ ((i : ℝ) / (K' : ℝ))))
          (Φ (γ (((i + 1 : ℕ) : ℝ) / (K' : ℝ))))).toReal := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ]
      have hstep : (h.edist (Φ (γ 0)) (Φ (γ (((m + 1 : ℕ) : ℝ) / (K' : ℝ))))).toReal ≤
          (h.edist (Φ (γ 0)) (Φ (γ ((m : ℝ) / (K' : ℝ))))).toReal +
          (h.edist (Φ (γ ((m : ℝ) / (K' : ℝ))))
            (Φ (γ (((m + 1 : ℕ) : ℝ) / (K' : ℝ))))).toReal := by
        simp_rw [h.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
        exact dist_triangle _ _ _
      exact hstep.trans (add_le_add_left (ih (Nat.le_of_succ_le hm)) _)
  have hlen_sum : ∀ m ≤ K', ∑ i ∈ Finset.range m,
      pathELength I₁ γ ((i : ℝ) / (K' : ℝ)) (((i + 1 : ℕ) : ℝ) / (K' : ℝ)) =
      pathELength I₁ γ 0 ((m : ℝ) / (K' : ℝ)) := by
    intro m; induction m with
    | zero => intro _; simp [Manifold.pathELength_self]
    | succ m ih =>
      intro hm; rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
      exact Manifold.pathELength_add (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hK'_R.le)
  have hγ_fin : pathELength I₁ γ 0 1 ≠ ⊤ := ne_top_of_lt (hγlen.trans ENNReal.ofReal_lt_top)
  have hstep_le : ∀ i ∈ Finset.range K',
      (h.edist (Φ (γ ((i : ℝ) / (K' : ℝ)))) (Φ (γ (((i + 1 : ℕ) : ℝ) / (K' : ℝ))))).toReal ≤
        (1 + ε) * (pathELength I₁ γ ((i : ℝ) / (K' : ℝ))
          (((i + 1 : ℕ) : ℝ) / (K' : ℝ))).toReal := by
    intro i hi; rw [Finset.mem_range] at hi
    set t₁ : ℝ := (i : ℝ) / (K' : ℝ); set t₂ : ℝ := ((i + 1 : ℕ) : ℝ) / (K' : ℝ)
    have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hK'_R).mpr (by exact_mod_cast hi.le)⟩
    have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hK'_R).mpr (by exact_mod_cast hi)⟩
    have hdg_lt : (g.edist (γ t₁) (γ t₂)).toReal < δ := by
      rw [g.edist_def, ← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist]
      refine hη₀_bd t₁ ht₁ t₂ ht₂ ?_
      rw [Real.dist_eq, show t₁ - t₂ = -(1 / (K' : ℝ)) by dsimp only [t₁, t₂]; push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hinv_lt
    have hed_le : g.edist (γ t₁) (γ t₂) ≤ pathELength I₁ γ t₁ t₂ := by
      rw [g.edist_def]
      exact Manifold.riemannianEDist_le_pathELength (hγc.mono (Icc_subset_Icc ht₁.1 ht₂.2)) rfl rfl
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hK'_R.le)
    exact (hlip_δ (γ t₁) (γ t₂) hdg_lt).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ne_top_of_le_ne_top hγ_fin
        (Manifold.pathELength_mono ht₁.1 ht₂.2)) hed_le) (by linarith))
  have hsum_toReal : ∑ i ∈ Finset.range K',
      (pathELength I₁ γ ((i : ℝ) / (K' : ℝ)) (((i + 1 : ℕ) : ℝ) / (K' : ℝ))).toReal =
      (pathELength I₁ γ 0 1).toReal := by
    rw [← ENNReal.toReal_sum fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact ne_top_of_le_ne_top hγ_fin (Manifold.pathELength_mono (by positivity)
        ((div_le_one hK'_R).mpr (by exact_mod_cast hi))),
      hlen_sum K' le_rfl, div_self hK'_R.ne']
  have hmain : (h.edist (Φ x) (Φ y)).toReal ≤ (1 + ε) * r := by
    have h1 := htri K' le_rfl; rw [div_self hK'_R.ne', hγ0, hγ1] at h1
    calc _ ≤ ∑ i ∈ Finset.range K', (1 + ε) *
            (pathELength I₁ γ ((i : ℝ) / (K' : ℝ))
              (((i + 1 : ℕ) : ℝ) / (K' : ℝ))).toReal :=
          h1.trans (Finset.sum_le_sum hstep_le)
      _ = (1 + ε) * (pathELength I₁ γ 0 1).toReal := by rw [← Finset.mul_sum, hsum_toReal]
      _ ≤ (1 + ε) * r := mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal hr_nonneg hγlen.le) (by linarith)
  have herr : (1 + ε) * r ≤ d_xy + ε₀ := by
    have hd0 : 0 ≤ d_xy := ENNReal.toReal_nonneg
    have h1 : ε * d_xy ≤ ε₀ / 2 := by
      rw [show ε * d_xy = (ε₀ / 2) * (d_xy / (d_xy + 1)) by dsimp only [ε]; field_simp]
      exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
        (by positivity)).trans_eq (mul_one _)
    have h2 : (1 + ε) * min (ε₀ / (2 * (1 + ε))) 1 ≤ ε₀ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans_eq
        (by field_simp [(by linarith : (0 : ℝ) < 1 + ε).ne'])
    dsimp only [r]; linarith
  exact hmain.trans herr

/-- **Riemannian distance rigidity from `dpDist`.** If `Φ : M ≃ N` is a bijection between compact,
connected, boundaryless `T₃` `C^1` manifolds of equal positive dimension `n < p` that preserves
`dpDist p`, then `Φ` preserves the intrinsic Riemannian extended distance `edist`. -/
theorem edist_eq_of_dpDist_equiv
    [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I₁.Boundaryless]
    [CompactSpace N] [T3Space N] [PreconnectedSpace N] [I₂.Boundaryless]
    (g : ContMDiffRiemannianMetric I₁ k₁ E₁ (fun x : M ↦ TangentSpace I₁ x))
    (h : ContMDiffRiemannianMetric I₂ k₂ E₂ (fun y : N ↦ TangentSpace I₂ y))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E₁) (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    (hp : (Module.finrank ℝ E₁ : ℝ) < p)
    (Φ : M ≃ N) (hΦ : ∀ x y : M, h.dpDist p (Φ x) (Φ y) = g.dpDist p x y) :
    ∀ x y : M, h.edist (Φ x) (Φ y) = g.edist x y := fun x y ↦
  le_antisymm (edist_le_of_dpDist_equiv g h hn hdim hp Φ hΦ x y) (by
    have hΦ_symm : ∀ u v : N, g.dpDist p (Φ.symm u) (Φ.symm v) = h.dpDist p u v := fun u v ↦ by
      simpa using (hΦ (Φ.symm u) (Φ.symm v)).symm
    simpa using edist_le_of_dpDist_equiv h g (hdim ▸ hn) hdim.symm (hdim ▸ hp) Φ.symm hΦ_symm
      (Φ x) (Φ y))

end DistanceRigidity

section SmoothRigidity

variable {E₁ H₁ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {E₂ H₂ N : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- **Smooth Riemannian isometry rigidity from `dpDist`.** If `Φ : M ≃ N` is a bijection between
smooth, compact, connected, boundaryless `T₃` Riemannian manifolds of equal positive dimension
`n < p` preserving `dpDist p`, then `Φ` is induced by a smooth Riemannian isometry
`WithMetric g ≃ᵢᵣ WithMetric h`. -/
theorem nonempty_riemannianIsometry_of_dpDist_equiv
    [CompactSpace M] [T3Space M] [PreconnectedSpace M] [I₁.Boundaryless]
    [CompactSpace N] [T3Space N] [PreconnectedSpace N] [I₂.Boundaryless]
    (g : ContMDiffRiemannianMetric I₁ ∞ E₁ (fun x : M ↦ TangentSpace I₁ x))
    (h : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun y : N ↦ TangentSpace I₂ y))
    {p : ℝ} (hn : 0 < Module.finrank ℝ E₁) (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    (hp : (Module.finrank ℝ E₁ : ℝ) < p)
    (Φ : M ≃ N) (hΦ : ∀ x y : M, h.dpDist p (Φ x) (Φ y) = g.dpDist p x y) :
    ∃ Ψ : TauCeti.RiemannianIsometry I₁ I₂ (WithMetric g) (WithMetric h),
      ∀ x : M, (Ψ (WithMetric.toWithMetric g x)).ofWithMetric = Φ x := by
  let _ : IsManifold I₁ 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I₂ 1 N := IsManifold.of_le (n := ∞) (by simp)
  exact g.nonempty_riemannianIsometry_of_edist_equiv h Φ
    (g.edist_eq_of_dpDist_equiv h hn hdim hp Φ hΦ)

end SmoothRigidity

/-! ### 3. Concrete witness on the flat 3-torus -/

section FlatTorusWitness

/-- Concrete non-degenerate witness on the flat 3-torus `UnitAddTorus (Fin 3)` at `p = 4`:
`dpDist 4` strictly separates `0` from every nonzero point, and
`nonempty_riemannianIsometry_of_dpDist_equiv` upgrades the identity `dpDist 4`-preserving
bijection to a smooth Riemannian isometry on `WithMetric (UnitAddTorus.flatMetric 3)`. -/
theorem flatTorusThree_dpDist_rigidity_witness :
    (∀ x : UnitAddTorus (Fin 3), x ≠ 0 → 0 < (UnitAddTorus.flatMetric 3).dpDist 4 0 x) ∧
    (∃ Ψ : TauCeti.RiemannianIsometry
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
        (WithMetric (UnitAddTorus.flatMetric 3))
        (WithMetric (UnitAddTorus.flatMetric 3)),
      ∀ x : UnitAddTorus (Fin 3),
        (Ψ (WithMetric.toWithMetric (UnitAddTorus.flatMetric 3) x)).ofWithMetric = x) := by
  let IT3 := ModelWithCorners.pi (fun _ : Fin 3 ↦ 𝓘(ℝ))
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hn : 0 < Module.finrank ℝ (Fin 3 → ℝ) := by rw [hfin]; norm_num
  have hp : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < 4 := by rw [hfin]; norm_num
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · let _ : IsManifold IT3 1 (UnitAddTorus (Fin 3)) := IsManifold.of_le (n := ∞) (by simp)
    exact (UnitAddTorus.flatMetric 3).dpDist_pos_of_ne hn hp hx.symm
  · exact (UnitAddTorus.flatMetric 3).nonempty_riemannianIsometry_of_dpDist_equiv
      (UnitAddTorus.flatMetric 3) hn rfl hp (Equiv.refl _) (fun _ _ ↦ rfl)

end FlatTorusWitness

end Bundle.ContMDiffRiemannianMetric

end
