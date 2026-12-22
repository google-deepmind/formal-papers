module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Parallel Transport Along Geodesics and Orthogonal-Group Fixed-Point Infrastructure

Smooth parallel sections, linear-isometric parallel transport, normal-complement restriction, and
orientation preservation along smooth geodesic segments on boundaryless Riemannian manifolds, plus
Synge's orthogonal-group fixed-point lemma and Euclidean sharpness witnesses.

## Main declarations
* `TauCeti.Manifold.exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo`,
  `TauCeti.Manifold.IsGeodesicCurveOn.exists_parallelSection_Icc`,
  `TauCeti.Manifold.IsGeodesicCurve.exists_parallelSection_univ`,
  `TauCeti.Manifold.geodesicParallelSection`, `TauCeti.Manifold.geodesicParallelTransport`,
  `TauCeti.Manifold.geodesicNormalParallelTransport`,
  `TauCeti.Manifold.orientation_map_geodesicParallelTransport`: smooth parallel sections,
  isometric parallel transport, normal-complement restriction, and orientation preservation.
* `LinearIsometry.abs_det_eq_one`, `LinearIsometryEquiv.abs_det_eq_one`,
  `LinearIsometryEquiv.det_eq_one_or_eq_neg_one`,
  `LinearIsometryEquiv.det_sub_id_eq_zero_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_odd_finrank_of_det_eq_one`,
  `LinearIsometryEquiv.exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometryEquiv.hasEigenvalue_one_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one`,
  `LinearIsometry.exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one`,
  `LinearIsometryEquiv.orthogonalComplementSingletonEquiv`,
  `LinearIsometryEquiv.det_orthogonalComplementSingletonEquiv`,
  `LinearIsometryEquiv.orientation_map_eq_self_iff_det_eq_one`,
  `LinearIsometryEquiv.orientation_map_eq_neg_self_iff_det_eq_neg_one`,
  `TauCeti.exists_linearIsometryEquiv_fin_three_det_eq_one_fixed`,
  `TauCeti.exists_linearIsometryEquiv_fin_two_det_eq_neg_one_fixed`,
  `TauCeti.exists_linearIsometryEquiv_fin_two_det_eq_one_no_fixed`: Synge's orthogonal-group
  fixed-point infrastructure, orthogonal-complement determinant, orientation signs, and witnesses.

## References

* Taha Shafa, Melkior Ornik, *Guaranteed Reachability on Riemannian Manifolds for Unknown
  Nonlinear Systems*, arXiv:2404.09850 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### Parallel transport along smooth geodesic segments and all-time geodesics -/

namespace TauCeti.Manifold

section ParallelTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
omit [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem alongCurveWithin_tangentSpaceCast_eq_zero
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {s : Set ℝ} {t : ℝ}
    (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s) (hzero : alongCurveWithin cov γ₁ V₁ s t = 0) :
    alongCurveWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev_sec : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t)) s :=
    fun u hu ↦ by
      have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
          TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
        TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.snd) htot
  have hinchart : alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s
        (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev_sec (hev_sec ht), hev_sec ht,
      derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]; rw [alongCurveWithin_apply] at hzero
  have h1 : alongCurveInChartWithin cov γ₁ V₁ s (γ₁ t) t =
      alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t := by rw [hpt]
  rw [h1] at hzero
  have hsymm : ∀ (q : M), q = γ₂ t → ∀ x : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q x)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) x) := by
    intro q hq x; subst hq; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem diffWithin_sectionCoord_of_contMDiffOn
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t :=
  differentiableWithinAt_sectionCoord γ W ((hW t ht).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem diffAt_sectionCoord_of_contMDiffOn_open
    {γ : ℝ → M} {W : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : IsOpen s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t :=
  differentiableAt_sectionCoord γ W
    (((hW t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)

private theorem exists_local_parallelLinearMap_Ioo
    {δ : ℝ → M} {c d : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d)) {r : ℝ} (hr : r ∈ Ioo c d) :
    ∃ ε > 0, Ioo (r - ε) (r + ε) ⊆ Ioo c d ∧
      ∃ P : ∀ t, TangentSpace I (δ r) →ₗ[ℝ] TangentSpace I (δ t),
        (∀ v, P r v = v) ∧ (∀ t ∈ Ioo (r - ε) (r + ε), Function.Surjective (P t)) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (δ t) (P t v)) (Ioo (r - ε) (r + ε))) ∧
        ∀ v, ∀ t ∈ Ioo (r - ε) (r + ε),
          alongCurve (leviCivitaConnection I M) δ (P · v) t = 0 := by
  obtain ⟨R, hR, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) (δ r)
  set w : TangentSpace I (δ r) := curveVelocity I δ r
  have hmem0 : (0 : ℝ) • w ∈ Metric.ball (0 : TangentSpace I (δ r)) R := by simp [hR]
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)) 0 hmem0
  set ε : ℝ := min (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))
  have hε : 0 < ε := lt_min (half_pos hδ₁) (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
  have hsubIcc : Icc (r - ε) (r + ε) ⊆ Ioo c d := fun t ht ↦ by
    have h1 : ε ≤ (r - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε ≤ (d - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
  have hseg : ∀ u ∈ Icc (-ε) ε, u • w ∈ Metric.ball (0 : TangentSpace I (δ r)) R := fun u hu ↦ by
    apply hball; rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by linarith [hu.1, min_le_left (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))],
      by linarith [hu.2, min_le_left (δ₁ / 2) (min ((r - c) / 2) ((d - r) / 2))]⟩
  have hneg_lt : -ε < ε := by linarith
  have h0seg : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I (δ r))
  have hexp_eq : ∀ s ∈ Ioo c d, riemannianExp I M (δ r) ((s - r) • w) = δ s := fun s hs ↦ by
    rw [riemannianExp_smul]; have hfrom := hδ.isGeodesicCurveOnFrom_comp_add_const hr
    exact (hfrom.eqOn_maximalGeodesic_of_isPreconnected isPreconnected_Ioo
      ⟨sub_lt_sub_right hs.1 r, sub_lt_sub_right hs.2 r⟩).trans (by simp [Function.comp_apply])
  let P : ∀ s : ℝ, TangentSpace I (δ r) →ₗ[ℝ] TangentSpace I (δ s) := fun s ↦
    (tangentSpaceCast I (riemannianExp I M (δ r) ((s - r) • w)) (δ s)).toLinearMap.comp
      (hU.radialParallelLinearMap b w hneg_lt.le hseg (s - r))
  refine ⟨ε, hε, Ioo_subset_Icc_self.trans hsubIcc, P, fun v ↦ ?_, fun t ht y ↦ ?_,
    fun v t ht ↦ ?_, fun v t ht ↦ ?_⟩
  · change tangentSpaceCast I _ (δ r) (hU.radialParallelLinearMap b w hneg_lt.le hseg (r - r) v) = v
    rw [sub_self, hU.radialParallelLinearMap_apply_zero b w hneg_lt.le hseg v]
    exact eq_of_heq (TauCeti.heq_tangentSpaceCast (by simp) v)
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨z, hz⟩ :=
      (tangentSpaceCast I (riemannianExp I M (δ r) ((t - r) • w)) (δ t)).surjective y
    obtain ⟨x, hx⟩ := (hU.radialParallelIsometry b w hneg_lt hseg h0seg htIcc).surjective z
    refine ⟨x, ?_⟩
    change tangentSpaceCast I _ (δ t) (hU.radialParallelLinearMap b w hneg_lt.le hseg (t - r) x) = y
    rw [← hU.radialParallelIsometry_apply b w hneg_lt hseg h0seg htIcc x, hx, hz]
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let Wrad (u : ℝ) := hU.radialParallelLinearMap b w hneg_lt.le hseg u v
    have hrad := (hU.contMDiffAt_radialParallelLinearMap_apply b w hneg_lt.le hseg v
      (hseg _ htIcc)).comp t (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
    refine (hrad.congr_of_eventuallyEq (Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds (Ioo_subset_Icc_self.trans hsubIcc ht)) fun s hs ↦ ?_)).contMDiffWithinAt
    exact (TotalSpace.ext (hexp_eq s hs)
      (TauCeti.heq_tangentSpaceCast (hexp_eq s hs) (Wrad (s - r))).symm).symm
  · have htIcc : t - r ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let γrad (u : ℝ) := riemannianExp I M (δ r) (u • w)
    let Wrad : ∀ u : ℝ, TangentSpace I (γrad u) :=
      fun u ↦ hU.radialParallelLinearMap b w hneg_lt.le hseg u v
    have hrad_zero : alongCurve (leviCivitaConnection I M) γrad Wrad (t - r) = 0 := by
      rw [show Wrad = fun u ↦ b.normalFrameExpansion (U := Metric.ball 0 R) (γrad u)
        (hU.radialParallelCoefficients b w hneg_lt.le hseg u v) from
        funext fun u ↦ hU.radialParallelLinearMap_apply b w hneg_lt.le hseg u v]
      exact hU.alongCurve_radialParallel_eq_zero b w hneg_lt.le hseg v htIcc
    have hshift : HasDerivAt (fun s : ℝ ↦ s - r) 1 t := (hasDerivAt_id t).sub_const r
    have hWrad_lift :=
      hU.contMDiffAt_radialParallelLinearMap_apply b w hneg_lt.le hseg v (hseg _ htIcc)
    have hγrad_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γrad (t - r) :=
      (Bundle.contMDiff_proj (TangentSpace I : M → Type _) (IB := I) (n := ∞)).contMDiffAt.comp
        (t - r) hWrad_lift
    have hcomp := alongCurve_comp (leviCivitaConnection I M) γrad Wrad (fun s : ℝ ↦ s - r)
      hshift.differentiableAt
      (((contMDiffAt_extChartAt' (mem_chart_source H (γrad (t - r)))).comp (t - r)
        hγrad_smooth).contDiffAt.differentiableAt (by simp))
      (differentiableAt_sectionCoord γrad Wrad (hWrad_lift.mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
    have hnhds := isOpen_Ioo.mem_nhds (Ioo_subset_Icc_self.trans hsubIcc ht)
    rw [hshift.deriv, one_smul, hrad_zero, ← alongCurveWithin_univ,
      ← alongCurveWithin_inter _ _ _ hnhds, univ_inter] at hcomp
    rw [← alongCurveWithin_univ, ← alongCurveWithin_inter _ _ _ hnhds, univ_inter]
    exact alongCurveWithin_tangentSpaceCast_eq_zero _ (γ₁ := γrad ∘ fun s ↦ s - r) (γ₂ := δ)
      (V₁ := fun s ↦ Wrad (s - r)) hexp_eq (Ioo_subset_Icc_self.trans hsubIcc ht) hcomp

omit [I.Boundaryless] [T2Space M] in
private theorem glue_parallelSection_Ioo
    {δ : ℝ → M} {c d α β α' β' y : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d))
    (hJ : Ioo α β ⊆ Ioo c d) (hy₁ : y ∈ Ioo α β) (hy₂ : y ∈ Ioo α' β')
    {V₁ V₂ : ∀ t, TangentSpace I (δ t)}
    (hV₁_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (δ t) (V₁ t)) (Ioo α β))
    (hV₁_par : ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V₁ t = 0)
    (hV₂_y : V₂ y = V₁ y)
    (hV₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (δ t) (V₂ t)) (Ioo α' β'))
    (hV₂_par : ∀ t ∈ Ioo α' β', alongCurve (leviCivitaConnection I M) δ V₂ t = 0) :
    ∃ V : ∀ t, TangentSpace I (δ t), EqOn V V₁ (Ioo α β) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α (max β β')) ∧
      ∀ t ∈ Ioo α (max β β'), alongCurve (leviCivitaConnection I M) δ V t = 0 := by
  set L := max α α'
  have hover_eq : Ioo α β ∩ Ioo α' β' = Ioo L (min β β') := Ioo_inter_Ioo
  have heq_over : EqOn V₁ V₂ (Ioo L (min β β')) := fun t ht ↦
    (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero isPreconnected_Ioo
      (fun _ hs ↦ ((hδ.contMDiffOn.contMDiffAt
        (isOpen_Ioo.mem_nhds (hJ (hover_eq ▸ hs).1)))).mdifferentiableAt (by norm_num))
      (fun _ hs ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hV₁_smooth (hover_eq ▸ hs).1)
      (fun _ hs ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hV₂_smooth (hover_eq ▸ hs).2)
      (fun s hs ↦ hV₁_par s (hover_eq ▸ hs).1) (fun s hs ↦ hV₂_par s (hover_eq ▸ hs).2)
      ⟨max_lt hy₁.1 hy₂.1, lt_min hy₁.2 hy₂.2⟩ ht hV₂_y.symm
  rcases le_or_gt β' β with hβ'β | hββ'
  · exact ⟨V₁, eqOn_refl _ _, by rwa [max_eq_left hβ'β], by rwa [max_eq_left hβ'β]⟩
  · classical
    let V : ∀ t, TangentSpace I (δ t) := fun t ↦ if t < β then V₁ t else V₂ t
    have hV_eq₁ : EqOn V V₁ (Ioo α β) := fun _ ht ↦ ite_eq_left ht.2
    have hV_eq₂ : EqOn V V₂ (Ioo L β') := fun _ ht ↦ by
      dsimp only [V]; split_ifs with hlt
      · exact heq_over ⟨ht.1, lt_min hlt ht.2⟩
      · rfl
    have hunion : Ioo α (max β β') = Ioo α β ∪ Ioo L β' := by
      rw [max_eq_right hββ'.le]; ext t; simp only [mem_Ioo, mem_union, L]
      exact ⟨fun ⟨h1, h2⟩ ↦ if htb : t < β then Or.inl ⟨h1, htb⟩
          else Or.inr ⟨max_lt h1 (by linarith [hy₁.2, hy₂.1]), h2⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hββ'⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨(le_max_left _ _).trans_lt h1, h2⟩)⟩
    refine ⟨V, hV_eq₁, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> rw [hunion] at ht <;>
      rcases ht with ht1 | ht2
    · exact (((hV₁_smooth t ht1).contMDiffAt (isOpen_Ioo.mem_nhds ht1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht1)
          fun s hs ↦ congrArg (TotalSpace.mk' E (δ s)) (hV_eq₁ hs))).contMDiffWithinAt
    · have ht2' : t ∈ Ioo α' β' := ⟨(le_max_right _ _).trans_lt ht2.1, ht2.2⟩
      exact (((hV₂_smooth t ht2').contMDiffAt (isOpen_Ioo.mem_nhds ht2')).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht2)
          fun s hs ↦ congrArg (TotalSpace.mk' E (δ s)) (hV_eq₂ hs))).contMDiffWithinAt
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht1) hV_eq₁)]
      exact hV₁_par t ht1
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht2) hV_eq₂)]
      exact hV₂_par t ⟨(le_max_right _ _).trans_lt ht2.1, ht2.2⟩

/-- **Existence of smooth parallel sections on an open neighborhood `(α, β)` of `[a, b]`** inside an
open-interval geodesic `δ` on `(c, d)`. -/
theorem exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo
    {δ : ℝ → M} {c d a b : ℝ} (hδ : IsGeodesicCurveOn I δ (Ioo c d))
    (hab : a ≤ b) (hsub : Icc a b ⊆ Ioo c d) (v : TangentSpace I (δ a)) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ Ioo c d ∧ ∃ V : ∀ t, TangentSpace I (δ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α β) ∧
      ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V t = 0 := by
  let S : Set ℝ := {y ∈ Icc a b | ∃ α β : ℝ, α < a ∧ y < β ∧ Ioo α β ⊆ Ioo c d ∧
    ∃ V : ∀ t, TangentSpace I (δ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Ioo α β) ∧
      ∀ t ∈ Ioo α β, alongCurve (leviCivitaConnection I M) δ V t = 0}
  obtain ⟨ε₀, hε₀_pos, hε₀_sub, P₀, hP₀_a, -, hP₀_smooth, hP₀_par⟩ :=
    exists_local_parallelLinearMap_Ioo hδ (hsub ⟨le_rfl, hab⟩)
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, a - ε₀, a + ε₀, by linarith, by linarith, hε₀_sub,
    (P₀ · v), hP₀_a v, hP₀_smooth v, hP₀_par v⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hy ↦ hy.1.2⟩
  set y₀ := sSup S
  have ha_le_y₀ : a ≤ y₀ := le_csSup hS_bdd haS
  have hy₀_le_b : y₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ hy ↦ hy.1.2
  obtain ⟨ε₁, hε₁_pos, hε₁_sub, P₁, -, hP₁_surj, hP₁_smooth, hP₁_par⟩ :=
    exists_local_parallelLinearMap_Ioo hδ (hsub ⟨ha_le_y₀, hy₀_le_b⟩)
  obtain ⟨y, hyS, hy_gt⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp (by linarith : y₀ - ε₁ / 2 < y₀)
  have hy_le_y₀ : y ≤ y₀ := le_csSup hS_bdd hyS
  obtain ⟨hy_Icc, α, β, hα_lt_a, hy_lt_β, hαβ_sub, V₁, hV₁_a, hV₁_smooth, hV₁_par⟩ := hyS
  have hy_in_1 : y ∈ Ioo α β := ⟨hα_lt_a.trans_le hy_Icc.1, hy_lt_β⟩
  have hy_in_2 : y ∈ Ioo (y₀ - ε₁) (y₀ + ε₁) := ⟨by linarith, by linarith⟩
  obtain ⟨w₀, hw₀⟩ := hP₁_surj y hy_in_2 (V₁ y)
  obtain ⟨V, hV_eq₁, hV_smooth, hV_par⟩ := glue_parallelSection_Ioo hδ hαβ_sub hy_in_1 hy_in_2
    hV₁_smooth hV₁_par hw₀ (hP₁_smooth w₀) (hP₁_par w₀)
  have hsub_glued : Ioo α (max β (y₀ + ε₁)) ⊆ Ioo c d := fun t ht ↦ by
    rcases lt_or_ge t β with htb | hbt
    · exact hαβ_sub ⟨ht.1, htb⟩
    · have hmax := ht.2
      have ht_lt : t < y₀ + ε₁ := by
        rcases le_or_gt β (y₀ + ε₁) with hle | hgt
        · rwa [max_eq_right hle] at hmax
        · exact absurd (hmax.trans_le (max_eq_left hgt.le).le) (not_lt.mpr hbt)
      exact hε₁_sub ⟨by linarith [hy_in_1.2, hy_in_2.1], ht_lt⟩
  have hV_a : V a = v := (hV_eq₁ ⟨hα_lt_a, hy_Icc.1.trans_lt hy_lt_β⟩).trans hV₁_a
  have hy₀_eq_b : y₀ = b := by
    by_contra hne
    have hy'_gt : y₀ < min b (y₀ + ε₁ / 2) := lt_min (lt_of_le_of_ne hy₀_le_b hne) (by linarith)
    exact not_le_of_gt hy'_gt <| le_csSup hS_bdd
      ⟨⟨ha_le_y₀.trans hy'_gt.le, min_le_left _ _⟩, α, max β (y₀ + ε₁), hα_lt_a,
        (min_le_right _ _).trans_lt
          ((by linarith : y₀ + ε₁ / 2 < y₀ + ε₁).trans_le (le_max_right _ _)),
        hsub_glued, V, hV_a, hV_smooth, hV_par⟩
  exact ⟨α, max β (y₀ + ε₁), hα_lt_a,
    by rw [← hy₀_eq_b]; exact (by linarith : y₀ < y₀ + ε₁).trans_le (le_max_right _ _),
    hsub_glued, V, hV_a, hV_smooth, hV_par⟩

/-- **Existence of smooth parallel sections along a geodesic segment** `γ` on `[a, b]` (`a ≤ b`). -/
theorem IsGeodesicCurveOn.exists_parallelSection_Icc
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ V (Icc a b) t = 0 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun t ↦ tangentSpaceCast I (γ a) (γ t) v,
      eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v), ?_, fun t ht ↦ ?_⟩
    · rw [Icc_self]; exact (contMDiffOn_const (c := TotalSpace.mk' E (γ a) v)).congr fun t ht ↦ by
        rw [mem_singleton_iff] at ht; subst ht
        exact TotalSpace.ext rfl (TauCeti.heq_tangentSpaceCast rfl v)
    · rw [Icc_self, mem_singleton_iff] at ht; subst ht
      refine alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ fun hu ↦ ?_
      rw [Icc_self] at hu
      exact one_ne_zero (hu.eq_deriv _ (hasDerivWithinAt_id t {t})
        ((hasDerivWithinAt_const t {t} t).congr (fun _ hx ↦ mem_singleton_iff.mp hx) rfl))
  · obtain ⟨c, hc, d, hd, δ, hδ, heq⟩ :=
      (hγ.mono isOpen_Ioo.uniqueDiffOn Ioo_subset_Icc_self)
        |>.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab_lt hγ.continuousOn
    have hsub : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
    let vδ : TangentSpace I (δ a) := tangentSpaceCast I (γ a) (δ a) v
    obtain ⟨α, β, hα, hβ, -, Vδ, hVδ_a, hVδ_smooth, hVδ_par⟩ :=
      exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo hδ hab hsub vδ
    have hIcc_sub : Icc a b ⊆ Ioo α β := fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
    refine ⟨fun t ↦ tangentSpaceCast I (δ t) (γ t) (Vδ t), ?_,
      (hVδ_smooth.mono hIcc_sub).congr fun t ht ↦
        TotalSpace.ext (heq ht).symm (TauCeti.heq_tangentSpaceCast (heq ht) (Vδ t)),
      fun t ht ↦ ?_⟩
    · dsimp only; rw [hVδ_a]
      exact eq_of_heq ((TauCeti.heq_tangentSpaceCast (heq ⟨le_rfl, hab⟩) vδ).trans
        (TauCeti.heq_tangentSpaceCast (heq ⟨le_rfl, hab⟩).symm v))
    · have ht_in : t ∈ Ioo α β := hIcc_sub ht
      have hcoord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) δ Vδ (δ t)) univ t :=
        (diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hVδ_smooth ht_in).differentiableWithinAt
      have hwithin_δ : alongCurveWithin (leviCivitaConnection I M) δ Vδ (Icc a b) t = 0 := by
        rw [alongCurveWithin_subset _ δ Vδ (subset_univ _) (uniqueDiffOn_Icc hab_lt t ht) hcoord
          (((contMDiffAt_extChartAt' (mem_chart_source H (δ t))).comp t
            (hδ.contMDiffOn_infty.contMDiffAt (isOpen_Ioo.mem_nhds (hsub ht)))).contDiffAt
            |>.differentiableAt (by simp)).differentiableWithinAt,
          alongCurveWithin_univ, hVδ_par t ht_in]
      exact alongCurveWithin_tangentSpaceCast_eq_zero _ heq ht hwithin_δ

/-- Canonical smooth parallel section along a geodesic `γ` on `[a, b]` (`a ≤ b`) from `v`. -/
def geodesicParallelSection {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hab : a ≤ b) (v : TangentSpace I (γ a)) (t : ℝ) : TangentSpace I (γ t) :=
  (hγ.exists_parallelSection_Icc hab v).choose t

/-- Unfolding identity for `geodesicParallelSection`. -/
theorem geodesicParallelSection_def {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) (t : ℝ) :
    geodesicParallelSection hγ hab v t = (hγ.exists_parallelSection_Icc hab v).choose t := by rfl

/-- At the initial endpoint `a`, `geodesicParallelSection` equals the initial vector `v`. -/
@[simp, grind =] theorem geodesicParallelSection_apply_left {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    geodesicParallelSection hγ hab v a = v := (hγ.exists_parallelSection_Icc hab v).choose_spec.1

/-- `geodesicParallelSection` lifts to a `C^∞` curve into the tangent bundle on `[a, b]`. -/
theorem contMDiffOn_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (geodesicParallelSection hγ hab v t)) (Icc a b) :=
  (hγ.exists_parallelSection_Icc hab v).choose_spec.2.1

/-- `geodesicParallelSection` is Levi–Civita parallel along `γ` on `[a, b]`. -/
theorem alongCurveWithin_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    alongCurveWithin (leviCivitaConnection I M) γ (geodesicParallelSection hγ hab v)
      (Icc a b) t = 0 := (hγ.exists_parallelSection_Icc hab v).choose_spec.2.2 t ht

/-- Uniqueness of parallel sections along a geodesic segment `[a, b]` (`a ≤ b`). -/
theorem eq_geodesicParallelSection_of_alongCurveWithin_eq_zero {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) {v : TangentSpace I (γ a)}
    {W : ∀ t, TangentSpace I (γ t)}
    (hW_coord : ∀ t ∈ Icc a b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc a b) t)
    (hW_par : ∀ t ∈ Icc a b, alongCurveWithin (leviCivitaConnection I M) γ W (Icc a b) t = 0)
    (hWa : W a = v) {t : ℝ} (ht : t ∈ Icc a b) : W t = geodesicParallelSection hγ hab v t :=
  (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurveWithin_eq_zero
    isPreconnected_Icc hγ.mdifferentiableOn hW_coord
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab v) hs)
    hW_par (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab v hs)
    ⟨le_rfl, hab⟩ ht (hWa.trans (geodesicParallelSection_apply_left hγ hab v).symm)

/-- Parallel sections along a geodesic segment preserve pointwise inner products on `[a, b]`. -/
theorem inner_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v w : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪geodesicParallelSection hγ hab v t, geodesicParallelSection hγ hab w t⟫_ℝ = ⟪v, w⟫_ℝ := by
  have hconst := (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
    isPreconnected_Icc hγ.mdifferentiableOn
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab v) hs)
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn
      (contMDiffOn_geodesicParallelSection hγ hab w) hs)
    (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab v hs)
    (fun _ hs ↦ alongCurveWithin_geodesicParallelSection hγ hab w hs) ht ⟨le_rfl, hab⟩
  rwa [geodesicParallelSection_apply_left, geodesicParallelSection_apply_left] at hconst

/-- Parallel sections along a geodesic segment preserve norms pointwise on `[a, b]`. -/
@[simp, grind =] theorem norm_geodesicParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) : ‖geodesicParallelSection hγ hab v t‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using inner_geodesicParallelSection hγ hab v v ht

/-- Additivity of `geodesicParallelSection` in the initial tangent vector on `[a, b]`. -/
theorem geodesicParallelSection_add {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v w : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) : geodesicParallelSection hγ hab (v + w) t =
      geodesicParallelSection hγ hab v t + geodesicParallelSection hγ hab w t := by
  have hcoord (u : TangentSpace I (γ a)) (s : ℝ) (hs : s ∈ Icc a b) :=
    diffWithin_sectionCoord_of_contMDiffOn (contMDiffOn_geodesicParallelSection hγ hab u) hs
  exact (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    (fun s hs ↦ by rw [sectionCoord_fun_add]; exact (hcoord v s hs).add (hcoord w s hs))
    (fun s hs ↦ by
      rw [alongCurveWithin_add _ γ _ _ _ (hcoord v s hs) (hcoord w s hs),
        alongCurveWithin_geodesicParallelSection hγ hab v hs,
        alongCurveWithin_geodesicParallelSection hγ hab w hs, add_zero])
    (by rw [geodesicParallelSection_apply_left, geodesicParallelSection_apply_left]) ht).symm

/-- Scalar homogeneity of `geodesicParallelSection` in the initial tangent vector on `[a, b]`. -/
theorem geodesicParallelSection_smul {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (c : ℝ) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab (c • v) t = c • geodesicParallelSection hγ hab v t := by
  have hcoord (s : ℝ) (hs : s ∈ Icc a b) :=
    diffWithin_sectionCoord_of_contMDiffOn (contMDiffOn_geodesicParallelSection hγ hab v) hs
  exact (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    (fun s hs ↦ by
      rw [sectionCoord_fun_smul γ _ (fun _ ↦ c) (γ s)]
      exact (differentiableWithinAt_const c).smul (hcoord s hs))
    (fun s hs ↦ by
      rw [alongCurveWithin_const_smul, alongCurveWithin_geodesicParallelSection hγ hab v hs,
        smul_zero])
    (by rw [geodesicParallelSection_apply_left]) ht).symm

/-- Parallel transport of the zero initial vector vanishes identically on `[a, b]`. -/
@[simp, grind =] theorem geodesicParallelSection_zero {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab 0 t = 0 := by
  simpa using geodesicParallelSection_smul hγ hab 0 0 ht

/-- Along a geodesic `γ` on `[a, b]`, parallel transport carries `γ'(a)` to `γ'(t)` on `[a, b]`. -/
theorem geodesicParallelSection_curveVelocityWithin {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    geodesicParallelSection hγ hab (curveVelocityWithin I γ (Icc a b) a) t =
      curveVelocityWithin I γ (Icc a b) t := by
  have hvel_lift : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocityWithin I γ (Icc a b) r)) (Icc a b) := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ (Icc a b))] using
      hγ.contMDiffOn_curveVelocityLiftWithin_infty
  exact (eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ hab
    (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn hvel_lift hs)
    (fun s hs ↦ by simpa only [accelerationWithin_def] using hγ.accelerationWithin_eq_zero s hs)
    rfl ht).symm

/-- Parallel transport preserves the inner product with the geodesic velocity along `[a, b]`. -/
theorem inner_geodesicParallelSection_curveVelocityWithin {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪geodesicParallelSection hγ hab v t, curveVelocityWithin I γ (Icc a b) t⟫_ℝ =
      ⟪v, curveVelocityWithin I γ (Icc a b) a⟫_ℝ := by
  rw [← geodesicParallelSection_curveVelocityWithin hγ hab ht,
    inner_geodesicParallelSection hγ hab _ _ ht]

/-- **Parallel transport along a smooth geodesic segment** `γ` on `[a, b]` (`a ≤ b`). -/
def geodesicParallelTransport {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ b) :=
  let P : TangentSpace I (γ a) →ₗᵢ[ℝ] TangentSpace I (γ b) :=
    { toFun := fun v ↦ geodesicParallelSection hγ hab v b
      map_add' := fun v w ↦ geodesicParallelSection_add hγ hab v w ⟨hab, le_rfl⟩
      map_smul' := fun c v ↦ geodesicParallelSection_smul hγ hab c v ⟨hab, le_rfl⟩
      norm_map' := fun v ↦ norm_geodesicParallelSection hγ hab v ⟨hab, le_rfl⟩ }
  LinearIsometryEquiv.ofSurjective P
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P.toLinearMap)
      ((TauCeti.finrank_tangentSpace (I := I) (γ a)).trans
        (TauCeti.finrank_tangentSpace (I := I) (γ b)).symm)).mp P.injective)

/-- Unfolding identity for the underlying map of `geodesicParallelTransport`. -/
theorem geodesicParallelTransport_def {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    (geodesicParallelTransport hγ hab : TangentSpace I (γ a) → TangentSpace I (γ b)) =
      fun v ↦ geodesicParallelSection hγ hab v b := by rfl

/-- Evaluation of `geodesicParallelTransport` at `v` equals `geodesicParallelSection` at `b`. -/
@[simp, grind =] theorem geodesicParallelTransport_apply {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    geodesicParallelTransport hγ hab v = geodesicParallelSection hγ hab v b := by rfl

/-- Parallel transport along a degenerate geodesic segment `[a, a]` is the identity isometry. -/
@[simp, grind =] theorem geodesicParallelTransport_refl {γ : ℝ → M} {a : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a a)) :
    geodesicParallelTransport hγ le_rfl = LinearIsometryEquiv.refl ℝ (TangentSpace I (γ a)) := by
  ext v; simp

/-- Parallel transport along a geodesic segment `[a, b]` maps `γ'(a)` to `γ'(b)`. -/
theorem geodesicParallelTransport_curveVelocityWithin {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    geodesicParallelTransport hγ hab (curveVelocityWithin I γ (Icc a b) a) =
      curveVelocityWithin I γ (Icc a b) b :=
  geodesicParallelSection_curveVelocityWithin hγ hab ⟨hab, le_rfl⟩

/-- Parallel transport along `[a, b]` preserves the inner product with the endpoint velocities. -/
theorem inner_geodesicParallelTransport_curveVelocityWithin {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ⟪geodesicParallelTransport hγ hab v, curveVelocityWithin I γ (Icc a b) b⟫_ℝ =
      ⟪v, curveVelocityWithin I γ (Icc a b) a⟫_ℝ :=
  inner_geodesicParallelSection_curveVelocityWithin hγ hab v ⟨hab, le_rfl⟩

/-- Normal parallel transport between `(ℝ ∙ γ'(a))ᗮ` and `(ℝ ∙ γ'(b))ᗮ` along `γ` on `[a, b]`. -/
def geodesicNormalParallelTransport {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b) :
    (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ ≃ₗᵢ[ℝ]
      (ℝ ∙ curveVelocityWithin I γ (Icc a b) b)ᗮ :=
  let e := geodesicParallelTransport hγ hab
  have hmap : (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ.map (e.toLinearEquiv : _ →ₗ[ℝ] _) =
      (ℝ ∙ curveVelocityWithin I γ (Icc a b) b)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv,
      e, geodesicParallelTransport_curveVelocityWithin]
  (LinearIsometryEquiv.submoduleMap _ e).trans (LinearIsometryEquiv.ofEq _ _ hmap)

/-- Coercion formula for `geodesicNormalParallelTransport`. -/
@[simp, grind =] theorem coe_geodesicNormalParallelTransport_apply {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : (ℝ ∙ curveVelocityWithin I γ (Icc a b) a)ᗮ) :
    (geodesicNormalParallelTransport hγ hab v : TangentSpace I (γ b)) =
      geodesicParallelTransport hγ hab v := by rfl

/-- Coercion formula for the inverse of `geodesicNormalParallelTransport`. -/
@[simp, grind =] theorem coe_geodesicNormalParallelTransport_symm_apply {γ : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    (v : (ℝ ∙ curveVelocityWithin I γ (Icc a b) b)ᗮ) :
    ((geodesicNormalParallelTransport hγ hab).symm v : TangentSpace I (γ a)) =
      (geodesicParallelTransport hγ hab).symm v := by
  apply (geodesicParallelTransport hγ hab).injective
  rw [← coe_geodesicNormalParallelTransport_apply hγ hab,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- **Global smooth parallel sections along an all-time geodesic** `γ : ℝ → M` from `v` at `t₀`,
agreeing with `geodesicParallelSection` on every `[t₀, b]` (`t₀ < b`). -/
theorem IsGeodesicCurve.exists_parallelSection_univ
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t₀ : ℝ) (v : TangentSpace I (γ t₀)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V t₀ = v ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      ∀ {b : ℝ} (hb : t₀ < b) {t : ℝ}, t ∈ Icc t₀ b → V t = geodesicParallelSection
        ((isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Icc hb) (subset_univ _)) hb.le v t := by
  have hγ_univ : IsGeodesicCurveOn I γ univ := isGeodesicCurveOn_univ.mpr hγ
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ.contMDiff_infty
  have hγ_chart (s : ℝ) : DifferentiableAt ℝ (extChartAt I (γ s) ∘ γ) s :=
    ((contMDiffAt_extChartAt' (mem_chart_source H (γ s))).comp s
      hγ_smooth.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hex_R : ∀ R : ℝ, 0 < R → ∃ W : ∀ t, TangentSpace I (γ t), W t₀ = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Ioo (t₀ - R) (t₀ + R)) ∧
      ∀ t ∈ Ioo (t₀ - R) (t₀ + R), alongCurve (leviCivitaConnection I M) γ W t = 0 := fun R hR ↦ by
    have hδ : IsGeodesicCurveOn I γ (Ioo (t₀ - R - 1) (t₀ + R + 1)) :=
      hγ_univ.mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
    have hseg_left : IsGeodesicCurveOn I γ (Icc (t₀ - R) t₀) :=
      hγ_univ.mono (uniqueDiffOn_Icc (by linarith)) (subset_univ _)
    have hsub : Icc (t₀ - R) (t₀ + R) ⊆ Ioo (t₀ - R - 1) (t₀ + R + 1) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨α, β, hα, hβ, -, W, hW_left, hW_smooth, hW_par⟩ :=
      exists_parallelSection_openNhds_of_isGeodesicCurveOn_Ioo hδ (by linarith : t₀ - R ≤ t₀ + R)
        hsub ((geodesicParallelTransport hseg_left (by linarith)).symm v)
    have hIoo_sub : Ioo (t₀ - R) (t₀ + R) ⊆ Ioo α β := fun s hs ↦ ⟨hα.trans hs.1, hs.2.trans hβ⟩
    have hIcc_left : Icc (t₀ - R) t₀ ⊆ Ioo α β :=
      fun s hs ↦ ⟨hα.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
    have hW_t₀ : W t₀ = v := by
      have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hseg_left (by linarith)
        (fun _ hs ↦ diffWithin_sectionCoord_of_contMDiffOn (hW_smooth.mono hIcc_left) hs)
        (fun s hs ↦ by
          rw [alongCurveWithin_subset _ γ W (subset_univ _) (uniqueDiffOn_Icc (by linarith) s hs)
            ((diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hW_smooth
              (hIcc_left hs)).differentiableWithinAt)
            (hγ_chart s).differentiableWithinAt, alongCurveWithin_univ, hW_par s (hIcc_left hs)])
        hW_left ⟨by linarith, le_rfl⟩
      rw [heq, ← geodesicParallelTransport_apply]
      exact (geodesicParallelTransport hseg_left (by linarith)).apply_symm_apply v
    exact ⟨W, hW_t₀, hW_smooth.mono hIoo_sub, fun s hs ↦ hW_par s (hIoo_sub hs)⟩
  let radius (t : ℝ) : ℝ := |t - t₀| + 1
  have hrad_pos (t : ℝ) : 0 < radius t := by positivity
  let W_at (R : ℝ) (hR : 0 < R) : ∀ t, TangentSpace I (γ t) := (hex_R R hR).choose
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ W_at (radius t) (hrad_pos t) t
  have hV_eq_on : ∀ (R : ℝ) (hR : 0 < R) {s : ℝ}, s ∈ Ioo (t₀ - R) (t₀ + R) →
      V s = W_at R hR s := fun R hR {s} hs ↦ by
    set Rm := min (radius s) R
    have hsub₁ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - radius s) (t₀ + radius s) := fun u hu ↦
      ⟨by linarith [hu.1, min_le_left (radius s) R], by linarith [hu.2, min_le_left (radius s) R]⟩
    have hsub₂ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - R) (t₀ + R) := fun u hu ↦
      ⟨by linarith [hu.1, min_le_right (radius s) R], by linarith [hu.2, min_le_right (radius s) R]⟩
    have hs_rad : |s - t₀| < radius s := lt_add_one _; rw [abs_lt] at hs_rad
    have hs_mem : s ∈ Ioo (t₀ - Rm) (t₀ + Rm) := by
      rcases le_total (radius s) R with hle | hle
      · rw [show Rm = radius s from min_eq_left hle]; exact ⟨by linarith, by linarith⟩
      · rw [show Rm = R from min_eq_right hle]; exact hs
    have hW₁ := (hex_R (radius s) (hrad_pos s)).choose_spec
    have hW₂ := (hex_R R hR).choose_spec
    exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero isPreconnected_Ioo
      (fun _ _ ↦ hγ_smooth.contMDiffAt.mdifferentiableAt (by simp))
      (fun _ hu ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hW₁.2.1 (hsub₁ hu))
      (fun _ hu ↦ diffAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hW₂.2.1 (hsub₂ hu))
      (fun u hu ↦ hW₁.2.2 u (hsub₁ hu)) (fun u hu ↦ hW₂.2.2 u (hsub₂ hu))
      ⟨by linarith [lt_min (hrad_pos s) hR], by linarith [lt_min (hrad_pos s) hR]⟩ hs_mem
      (hW₁.1.trans hW₂.1.symm)
  have ht_mem (t : ℝ) : t ∈ Ioo (t₀ - radius t) (t₀ + radius t) := by
    have habs : |t - t₀| < radius t := lt_add_one _
    rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
  have hV_t₀ : V t₀ = v :=
    (hV_eq_on 1 zero_lt_one ⟨by linarith, by linarith⟩).trans (hex_R 1 zero_lt_one).choose_spec.1
  have hV_smooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) :=
    fun t ↦ (((hex_R (radius t) (hrad_pos t)).choose_spec.2.1 t (ht_mem t)).contMDiffAt
      (isOpen_Ioo.mem_nhds (ht_mem t))).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t))
        fun s hs ↦ congrArg (TotalSpace.mk' E (γ s)) (hV_eq_on _ (hrad_pos t) hs))
  have hV_par : ∀ t : ℝ, alongCurve (leviCivitaConnection I M) γ V t = 0 := fun t ↦ by
    rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t))
      fun s hs ↦ hV_eq_on _ (hrad_pos t) hs)]
    exact (hex_R (radius t) (hrad_pos t)).choose_spec.2.2 t (ht_mem t)
  refine ⟨V, hV_t₀, hV_smooth, hV_par, fun {b} hb {t} ht ↦ ?_⟩
  have hcoord (s : ℝ) := differentiableAt_sectionCoord γ V
    ((hV_smooth s).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (hγ_univ.mono (uniqueDiffOn_Icc hb) (subset_univ _)) hb.le
    (fun s _ ↦ (hcoord s).differentiableWithinAt) (fun s hs ↦ ?_) hV_t₀ ht
  rw [alongCurveWithin_subset _ γ V (subset_univ _) (uniqueDiffOn_Icc hb s hs)
    (hcoord s).differentiableWithinAt (hγ_chart s).differentiableWithinAt,
    alongCurveWithin_univ, hV_par s]

/-- **Orientation preservation of parallel transport along a geodesic segment** `γ` on `[a, b]`. -/
theorem orientation_map_geodesicParallelTransport
    {γ : ℝ → M} {a b : ℝ} (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hab : a ≤ b)
    {ι : Type*} [Fintype ι] (o : TauCeti.Manifold.Orientation I M ι) :
    _root_.Orientation.map ι (geodesicParallelTransport hγ hab).toLinearEquiv
      (o.orientationAt (γ a)) = o.orientationAt (γ b) := by
  classical
  set m := Fintype.card ι; let eι : ι ≃ Fin m := Fintype.equivFin ι
  let o' : TauCeti.Manifold.Orientation I M (Fin m) := o.reindex eι
  suffices hfin : _root_.Orientation.map (Fin m) (geodesicParallelTransport hγ hab).toLinearEquiv
      (o'.orientationAt (γ a)) = o'.orientationAt (γ b) by
    have hre := (_root_.Orientation.map_reindex (geodesicParallelTransport hγ hab).toLinearEquiv eι
      (o.orientationAt (γ a))).symm
    rw [← o.orientationAt_reindex eι (γ a), hfin, o.orientationAt_reindex eι (γ b)] at hre
    exact (_root_.Orientation.reindex ℝ (TangentSpace I (γ b)) eι).injective hre
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hE0 : Module.finrank ℝ E = 0 := o.card_eq.symm.trans hm0
    have : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hE0
    have : DiscreteTopology M := discreteTopology_iff_forall_isOpen.mpr fun s ↦
      isOpen_iff_mem_nhds.mpr fun x hx ↦
        Filter.mem_of_superset (extChartAt_source_mem_nhds (I := I) x) fun y hy ↦
          ((extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _)) ▸ hx
    have hγba : γ b = γ a := (isPreconnected_Icc.image γ hγ.continuousOn).subsingleton
      (mem_image_of_mem γ ⟨hab, le_rfl⟩) (mem_image_of_mem γ ⟨le_rfl, hab⟩)
    have hsub_zero : ∀ (x y : M), y = x → ∀ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
        _root_.Orientation.map (Fin m) L (o'.orientationAt x) = o'.orientationAt y := by
      intro x y hyx L; subst hyx
      have : Subsingleton (TangentSpace I y) := (Module.finrank_zero_iff (R := ℝ)).mp
        ((TauCeti.finrank_tangentSpace (I := I) y).trans hE0)
      rw [show L = LinearEquiv.refl ℝ (TangentSpace I y) from
        LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _]; simp
    exact hsub_zero (γ a) (γ b) hγba (geodesicParallelTransport hγ hab).toLinearEquiv
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
    let hfact_a : Fact (Module.finrank ℝ (TangentSpace I (γ a)) = m) :=
      o'.fact_finrank_tangentSpace (γ a)
    let b₀ : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ a)) :=
      ((stdOrthonormalBasis ℝ (TangentSpace I (γ a))).reindex
        (finCongr hfact_a.out)).adjustToOrientation (o'.orientationAt (γ a))
    have hb₀_or : b₀.toBasis.orientation = o'.orientationAt (γ a) :=
      OrthonormalBasis.orientation_adjustToOrientation _ _
    let f (t : ℝ) := riemannianVolumeForm o' (γ t) (fun i ↦ geodesicParallelSection hγ hab (b₀ i) t)
    have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hf_cont : ContinuousOn f (Icc a b) := by
      have hvol :=
        (isSmoothForm_riemannianVolumeForm (n := (∞ : ℕ∞ω)) o').contMDiff.comp_contMDiffOn
          (hγ.contMDiffOn_infty.of_le (by simp))
      have heval := ContMDiffOn.continuousAlternatingMap_bundle_apply
        (F₁ := E) (F₂ := ℝ) (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ)
        (b := γ) (v := fun i t ↦ geodesicParallelSection hγ hab (b₀ i) t) hvol
        (fun i ↦ (contMDiffOn_geodesicParallelSection hγ hab (b₀ i)).of_le (by simp))
      exact fun t ht ↦ ((contMDiffWithinAt_totalSpace_iff.mp (heval t ht)).2).continuousWithinAt
    have hf_abs : ∀ t ∈ Icc a b, |f t| = 1 := fun t ht ↦ by
      have horth_t : Orthonormal ℝ (fun i : Fin m ↦ geodesicParallelSection hγ hab (b₀ i) t) := by
        rw [orthonormal_iff_ite]; intro i j
        rw [inner_geodesicParallelSection hγ hab (b₀ i) (b₀ j) ht]
        exact orthonormal_iff_ite.mp b₀.orthonormal i j
      let bt : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ t)) := OrthonormalBasis.mk horth_t
        (horth_t.linearIndependent.span_eq_top_of_card_eq_finrank
          (o'.finrank_tangentSpace_eq (γ t)).symm).ge
      have hbt_coe : (bt : Fin m → TangentSpace I (γ t)) =
          fun i ↦ geodesicParallelSection hγ hab (b₀ i) t := by ext i; simp [bt]
      simpa only [f, ← hbt_coe] using abs_riemannianVolumeForm_apply_orthonormal o' (γ t) bt
    have hfa : f a = 1 := by
      have heq_a : (fun i : Fin m ↦ geodesicParallelSection hγ hab (b₀ i) a) = b₀ :=
        funext fun i ↦ geodesicParallelSection_apply_left hγ hab (b₀ i)
      simpa only [f, heq_a] using riemannianVolumeForm_apply_orthonormal o' (γ a) b₀ hb₀_or
    have hfb : f b = 1 := by
      by_contra hfb_ne
      have hfb_neg : f b = -1 :=
        ((abs_eq (zero_le_one' ℝ)).mp (hf_abs b ⟨hab, le_rfl⟩)).resolve_left hfb_ne
      have hzero_mem : (0 : ℝ) ∈ Icc (f b) (f a) := ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hf_cont hzero_mem
      have habs_zero := hf_abs t ht; rw [hft, abs_zero] at habs_zero; norm_num at habs_zero
    let b₁ : OrthonormalBasis (Fin m) ℝ (TangentSpace I (γ b)) :=
      b₀.map (geodesicParallelTransport hγ hab)
    have hb₁_vol : riemannianVolumeForm o' (γ b) b₁ = 1 := by
      simpa only [f, show (b₁ : Fin m → TangentSpace I (γ b)) =
        fun i ↦ geodesicParallelSection hγ hab (b₀ i) b from funext fun i ↦ by simp [b₁]] using hfb
    have hb₁_or : b₁.toBasis.orientation = o'.orientationAt (γ b) := by
      by_contra hne; linarith [riemannianVolumeForm_apply_orthonormal_of_opposite o' (γ b) b₁ hne]
    rw [← hb₀_or, ← Module.Basis.orientation_map,
      ← (Module.Basis.eq_of_apply_eq fun i ↦ by simp [b₁] :
        b₁.toBasis = b₀.toBasis.map (geodesicParallelTransport hγ hab).toLinearEquiv), hb₁_or]

end ParallelTransport
end TauCeti.Manifold

/-! ### Orthogonal-group fixed points, orthogonal-complement determinants, and orientation signs -/

section OrthogonalFixedPoint

namespace LinearIsometry
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A linear isometry endomorphism on finite-dimensional `W` has `|det| = 1`. -/
@[simp, grind =] theorem abs_det_eq_one (T : W →ₗᵢ[ℝ] W) : |LinearMap.det T.toLinearMap| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det, T.normDet_eq_one]

/-- A linear isometry endomorphism on finite-dimensional `W` has determinant `1` or `-1`. -/
theorem det_eq_one_or_eq_neg_one (T : W →ₗᵢ[ℝ] W) :
    LinearMap.det T.toLinearMap = 1 ∨ LinearMap.det T.toLinearMap = -1 :=
  (abs_eq (zero_le_one' ℝ)).mp T.abs_det_eq_one
end LinearIsometry

namespace LinearIsometryEquiv
section ArbitraryInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restriction of `L : V ≃ₗᵢ[ℝ] V` fixing `u` (`L u = u`) to `(ℝ ∙ u)ᗮ`. -/
def orthogonalComplementSingletonEquiv (L : V ≃ₗᵢ[ℝ] V) {u : V} (hLu : L u = u) :
    (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ :=
  have hmap : (ℝ ∙ u)ᗮ.map (L.toLinearEquiv : V →ₗ[ℝ] V) = (ℝ ∙ u)ᗮ := by
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span]
    simp only [Set.image_singleton, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, hLu]
  (LinearIsometryEquiv.submoduleMap (ℝ ∙ u)ᗮ L).trans (LinearIsometryEquiv.ofEq _ _ hmap)

/-- Coercion formula for `orthogonalComplementSingletonEquiv`. -/
@[simp, grind =] theorem coe_orthogonalComplementSingletonEquiv_apply
    (L : V ≃ₗᵢ[ℝ] V) {u : V} (hLu : L u = u) (v : (ℝ ∙ u)ᗮ) :
    (L.orthogonalComplementSingletonEquiv hLu v : V) = L v := by rfl

/-- Coercion formula for the inverse of `orthogonalComplementSingletonEquiv`. -/
@[simp, grind =] theorem coe_orthogonalComplementSingletonEquiv_symm_apply
    (L : V ≃ₗᵢ[ℝ] V) {u : V} (hLu : L u = u) (v : (ℝ ∙ u)ᗮ) :
    ((L.orthogonalComplementSingletonEquiv hLu).symm v : V) = L.symm v := by
  apply L.injective; rw [← coe_orthogonalComplementSingletonEquiv_apply L hLu,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
end ArbitraryInnerProductSpace

section FiniteDimensional
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A linear isometric equivalence on finite-dimensional `W` has `|det| = 1`. -/
@[simp, grind =] theorem abs_det_eq_one (T : W ≃ₗᵢ[ℝ] W) : |LinearMap.det T.toLinearMap| = 1 :=
  T.toLinearIsometry.abs_det_eq_one

/-- A linear isometric equivalence on finite-dimensional `W` has determinant `1` or `-1`. -/
theorem det_eq_one_or_eq_neg_one (T : W ≃ₗᵢ[ℝ] W) :
    LinearMap.det T.toLinearMap = 1 ∨ LinearMap.det T.toLinearMap = -1 :=
  (abs_eq (zero_le_one' ℝ)).mp T.abs_det_eq_one

/-- **Determinant identity in Synge's lemma**: `(-1)^m det(T) = -1` implies `det(T - id) = 0`. -/
theorem det_sub_id_eq_zero_of_neg_one_pow_finrank_mul_det
    (T : W ≃ₗᵢ[ℝ] W) (h : (-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap = -1) :
    LinearMap.det (T.toLinearMap - LinearMap.id) = 0 := by
  have hadj : LinearMap.adjoint (T.toLinearMap - LinearMap.id) =
      LinearMap.adjoint T.toLinearMap ∘ₗ ((-1 : ℝ) • (T.toLinearMap - LinearMap.id)) := by
    rw [_root_.map_sub LinearMap.adjoint, LinearMap.adjoint_id,
      LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]; ext x; simp [sub_eq_add_neg, add_comm]
  have hdet : LinearMap.det (T.toLinearMap - LinearMap.id) =
      -LinearMap.det (T.toLinearMap - LinearMap.id) := by
    conv_lhs =>
      rw [← star_trivial (LinearMap.det _), ← LinearMap.det_adjoint, hadj, LinearMap.det_comp,
        LinearMap.det_adjoint, star_trivial, LinearMap.det_smul]
    rw [show LinearMap.det T.toLinearMap * ((-1 : ℝ) ^ finrank ℝ W *
          LinearMap.det (T.toLinearMap - LinearMap.id)) =
        ((-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap) *
          LinearMap.det (T.toLinearMap - LinearMap.id) by ring, h, neg_one_mul]
  linarith

/-- **Synge's linear-algebraic fixed-point lemma.** If `(-1)^m det(T) = -1`, then `T` fixes a
nonzero vector `v ∈ W`. -/
theorem exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (T : W ≃ₗᵢ[ℝ] W) (h : (-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap = -1) :
    ∃ v : W, v ≠ 0 ∧ T v = v := by
  set A : W →ₗ[ℝ] W := T.toLinearMap - LinearMap.id
  have hker : LinearMap.ker A ≠ ⊥ := fun hbot ↦ by
    have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp hbot
    exact (LinearEquiv.ofBijective A ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).isUnit_det'
      |>.ne_zero (T.det_sub_id_eq_zero_of_neg_one_pow_finrank_mul_det h)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv_mem
  exact ⟨v, hv_ne, hv_mem⟩

/-- Eigenvalue form of Synge's lemma: `(-1)^m det(T) = -1` implies `HasEigenvalue T 1`. -/
theorem hasEigenvalue_one_of_neg_one_pow_finrank_mul_det
    (T : W ≃ₗᵢ[ℝ] W) (h : (-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap = -1) :
    Module.End.HasEigenvalue T.toLinearMap 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff, one_smul]; exact hv_eq, hv_ne⟩

/-- Odd-dimension special-orthogonal fixed-point corollary (`Odd (finrank ℝ W)`, `det(T) = 1`). -/
theorem exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one
    (T : W ≃ₗᵢ[ℝ] W) (hodd : Odd (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = 1) :
    ∃ v : W, v ≠ 0 ∧ T v = v :=
  T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (by rw [hodd.neg_one_pow, hdet, mul_one])

/-- Odd-dimension eigenvalue-`1` corollary for special-orthogonal transformations. -/
theorem hasEigenvalue_one_of_odd_finrank_of_det_eq_one
    (T : W ≃ₗᵢ[ℝ] W) (hodd : Odd (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = 1) :
    Module.End.HasEigenvalue T.toLinearMap 1 :=
  T.hasEigenvalue_one_of_neg_one_pow_finrank_mul_det (by rw [hodd.neg_one_pow, hdet, mul_one])

/-- Even-dimension orientation-reversing fixed-point corollary (`Even (finrank ℝ W)`). -/
theorem exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one
    (T : W ≃ₗᵢ[ℝ] W) (heven : Even (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = -1) :
    ∃ v : W, v ≠ 0 ∧ T v = v :=
  T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (by rw [heven.neg_one_pow, hdet, one_mul])

/-- Even-dimension eigenvalue-`1` corollary for orientation-reversing orthogonal transformations. -/
theorem hasEigenvalue_one_of_even_finrank_of_det_eq_neg_one
    (T : W ≃ₗᵢ[ℝ] W) (heven : Even (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = -1) :
    Module.End.HasEigenvalue T.toLinearMap 1 :=
  T.hasEigenvalue_one_of_neg_one_pow_finrank_mul_det (by rw [heven.neg_one_pow, hdet, one_mul])

/-- **Determinant of orthogonal-complement restriction** for `L : W ≃ₗᵢ[ℝ] W` fixing `u ≠ 0`. -/
theorem det_orthogonalComplementSingletonEquiv
    (L : W ≃ₗᵢ[ℝ] W) {u : W} (hu : u ≠ 0) (hLu : L u = u) :
    LinearMap.det (L.orthogonalComplementSingletonEquiv hLu).toLinearMap =
      LinearMap.det L.toLinearMap := by
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  set e₀ : W := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hu_norm]
  have hLe₀ : L e₀ = e₀ := by simp [e₀, hLu]
  let e : ((ℝ ∙ e₀)ᗮ × ℝ) ≃ₗ[ℝ] W := (TauCeti.orthogonalLineEquiv e₀ he₀_norm).toLinearEquiv
  let eqSub : (ℝ ∙ e₀)ᗮ ≃ₗ[ℝ] (ℝ ∙ u)ᗮ := LinearEquiv.ofEq _ _
    (congrArg Submodule.orthogonal
      (Submodule.span_singleton_smul_eq (Ne.isUnit (inv_ne_zero hu_norm)) u))
  let L₂ : (ℝ ∙ u)ᗮ →ₗ[ℝ] (ℝ ∙ u)ᗮ := (L.orthogonalComplementSingletonEquiv hLu).toLinearMap
  let e' : ((ℝ ∙ u)ᗮ × ℝ) ≃ₗ[ℝ] W := (eqSub.symm.prodCongr (LinearEquiv.refl ℝ ℝ)).trans e
  have he'_apply (v : (ℝ ∙ u)ᗮ) (t : ℝ) : e' (v, t) = (v : W) + t • e₀ := by simp [e', e, eqSub]
  have hconj :
      L.toLinearMap = e'.toLinearMap ∘ₗ (L₂.prodMap LinearMap.id) ∘ₗ e'.symm.toLinearMap := by
    ext x; obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective x
    change L (e' (v, t)) = e' ((L₂.prodMap LinearMap.id) (e'.symm (e' (v, t))))
    rw [e'.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply, he'_apply, he'_apply,
      _root_.map_add, _root_.map_smul, hLe₀]; rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- `L : W ≃ₗᵢ[ℝ] W` preserves an orientation `o` of `W` if and only if `det(L) = 1`. -/
@[simp] theorem orientation_map_eq_self_iff_det_eq_one
    {ι : Type*} [Fintype ι] (o : _root_.Orientation ℝ W ι)
    (hι : Fintype.card ι = finrank ℝ W) (L : W ≃ₗᵢ[ℝ] W) :
    _root_.Orientation.map ι L.toLinearEquiv o = o ↔ LinearMap.det L.toLinearMap = 1 := by
  rw [_root_.Orientation.map_eq_iff_det_pos o L.toLinearEquiv hι]
  rcases L.det_eq_one_or_eq_neg_one with h | h <;> rw [h] <;> norm_num

/-- `L : W ≃ₗᵢ[ℝ] W` reverses an orientation `o` of `W` if and only if `det(L) = -1`. -/
@[simp] theorem orientation_map_eq_neg_self_iff_det_eq_neg_one
    {ι : Type*} [Fintype ι] (o : _root_.Orientation ℝ W ι)
    (hι : Fintype.card ι = finrank ℝ W) (L : W ≃ₗᵢ[ℝ] W) :
    _root_.Orientation.map ι L.toLinearEquiv o = -o ↔ LinearMap.det L.toLinearMap = -1 := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg o L.toLinearEquiv hι]
  rcases L.det_eq_one_or_eq_neg_one with h | h <;> rw [h] <;> norm_num
end FiniteDimensional
end LinearIsometryEquiv

namespace LinearIsometry
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Synge's fixed-point lemma for linear isometry endomorphisms `T : W →ₗᵢ[ℝ] W`. -/
theorem exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (T : W →ₗᵢ[ℝ] W) (h : (-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap = -1) :
    ∃ v : W, v ≠ 0 ∧ T v = v := by
  let Teq : W ≃ₗᵢ[ℝ] W :=
    LinearIsometryEquiv.ofSurjective T (LinearMap.injective_iff_surjective.mp T.injective)
  exact Teq.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (by rwa [show Teq.toLinearMap = T.toLinearMap from LinearMap.ext fun _ ↦ rfl])

/-- Eigenvalue-`1` form of Synge's orthogonal-group lemma for `T : W →ₗᵢ[ℝ] W`. -/
theorem hasEigenvalue_one_of_neg_one_pow_finrank_mul_det
    (T : W →ₗᵢ[ℝ] W) (h : (-1 : ℝ) ^ finrank ℝ W * LinearMap.det T.toLinearMap = -1) :
    Module.End.HasEigenvalue T.toLinearMap 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff, one_smul]; exact hv_eq, hv_ne⟩

/-- Odd-dimension special-orthogonal fixed-point corollary for `T : W →ₗᵢ[ℝ] W`. -/
theorem exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one
    (T : W →ₗᵢ[ℝ] W) (hodd : Odd (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = 1) :
    ∃ v : W, v ≠ 0 ∧ T v = v :=
  T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (by rw [hodd.neg_one_pow, hdet, mul_one])

/-- Even-dimension orientation-reversing fixed-point corollary for `T : W →ₗᵢ[ℝ] W`. -/
theorem exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one
    (T : W →ₗᵢ[ℝ] W) (heven : Even (finrank ℝ W)) (hdet : LinearMap.det T.toLinearMap = -1) :
    ∃ v : W, v ≠ 0 ∧ T v = v :=
  T.exists_ne_zero_apply_eq_self_of_neg_one_pow_finrank_mul_det
    (by rw [heven.neg_one_pow, hdet, one_mul])
end LinearIsometry
end OrthogonalFixedPoint

/-! ### Domain-authentic Euclidean witnesses and parity sharpness -/

namespace TauCeti
section EuclideanWitnesses

/-- **Non-vacuity witness in odd dimension (`m = 3`, `det = 1`)** on `ℝ³`. -/
theorem exists_linearIsometryEquiv_fin_three_det_eq_one_fixed :
    Odd (finrank ℝ (EuclideanSpace ℝ (Fin 3))) ∧
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      T ≠ LinearIsometryEquiv.refl ℝ _ ∧ LinearMap.det T.toLinearMap = 1 ∧
      ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ T v = v := by
  have hodd : Odd (finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [finrank_euclideanSpace_fin]; exact ⟨1, rfl⟩
  have he₀ : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
  have he₁ : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by simp
  let r₀ := Submodule.reflection (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ
  let r₁ := Submodule.reflection (ℝ ∙ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ
  let T := r₀.trans r₁
  have hdet : LinearMap.det T.toLinearMap = 1 := by
    rw [← LinearEquiv.coe_det, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans,
      Units.val_mul, TauCeti.linearEquiv_det_reflection_orthogonal_singleton he₀,
      TauCeti.linearEquiv_det_reflection_orthogonal_singleton he₁]; norm_num
  have hne : T ≠ LinearIsometryEquiv.refl ℝ _ := fun h ↦ by
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      L (EuclideanSpace.single 0 1) 0) h
    have hr₀ : r₀ (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 :=
      Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    have horth : (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈
        (ℝ ∙ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [EuclideanSpace.inner_single_right]
    have hT0 : T (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := by
      change r₁ (r₀ (EuclideanSpace.single 0 1)) = -EuclideanSpace.single 0 1
      rw [hr₀, Submodule.reflection_mem_subspace_eq_self horth]
    rw [hT0, LinearIsometryEquiv.coe_refl, id_eq] at h0; simp at h0; norm_num at h0
  exact ⟨hodd, T, hne, hdet,
    T.exists_ne_zero_apply_eq_self_of_odd_finrank_of_det_eq_one hodd hdet⟩

/-- **Non-vacuity witness in even dimension (`m = 2`, `det = -1`)** on `ℝ²`. -/
theorem exists_linearIsometryEquiv_fin_two_det_eq_neg_one_fixed :
    Even (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det T.toLinearMap = -1 ∧ ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ T v = v := by
  have heven : Even (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [finrank_euclideanSpace_fin]; exact even_two
  have he₀ : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
  let T := Submodule.reflection (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))ᗮ
  have hdet : LinearMap.det T.toLinearMap = -1 :=
    (LinearEquiv.coe_det _).symm.trans
      (TauCeti.linearEquiv_det_reflection_orthogonal_singleton he₀)
  exact ⟨heven, T, hdet,
    T.exists_ne_zero_apply_eq_self_of_even_finrank_of_det_eq_neg_one heven hdet⟩

/-- **Sharpness of the parity hypothesis (`(-1)^m det(T) = -1`)**: on `EuclideanSpace ℝ (Fin 2)`
(`m = 2` even), `Orientation.rightAngleRotation` has `det = 1` and fixes no nonzero vector. -/
theorem exists_linearIsometryEquiv_fin_two_det_eq_one_no_fixed :
    Even (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det T.toLinearMap = 1 ∧ ¬ Module.End.HasEigenvalue T.toLinearMap 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), T v = v → v = 0 := by
  have heven : Even (finrank ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [finrank_euclideanSpace_fin]; exact even_two
  let hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := b.toBasis.orientation
  let T := o.rightAngleRotation
  have hdet : LinearMap.det T.toLinearMap = 1 := by
    apply (T.orientation_map_eq_self_iff_det_eq_one o (by simp)).mp
    have hmap : b.toBasis.map T.toLinearEquiv = (b.map T).toBasis :=
      Module.Basis.eq_of_apply_eq fun _ ↦ rfl
    have hv : (![b 0, b 1] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = b := by ext i; fin_cases i <;> rfl
    have hpair : (b.map T : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ![T (b 0), T (b 1)] := by
      ext i; fin_cases i <;> simp
    rw [← Module.Basis.orientation_map, hmap, ← o.volumeForm_apply_pos_iff,
      OrthonormalBasis.coe_toBasis, hpair, ← o.areaForm_to_volumeForm,
      o.areaForm_comp_rightAngleRotation, o.areaForm_to_volumeForm, hv,
      show o.volumeForm b = 1 from
        (o.volumeFormL_apply b).symm.trans (o.volumeFormL_apply_orthonormal b rfl)]
    exact zero_lt_one
  have hnofix : ∀ v : EuclideanSpace ℝ (Fin 2), T v = v → v = 0 := fun v hv ↦ by
    have hinner : ⟪T v, v⟫_ℝ = 0 := o.inner_rightAngleRotation_self v
    rwa [hv, inner_self_eq_zero] at hinner
  have hnoeig : ¬ Module.End.HasEigenvalue T.toLinearMap 1 := fun hne ↦ by
    obtain ⟨v, hv_mem, hv_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hne)
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem; exact hv_ne (hnofix v hv_mem)
  exact ⟨heven, T, hdet, hnoeig, hnofix⟩

end EuclideanWitnesses
end TauCeti
end
