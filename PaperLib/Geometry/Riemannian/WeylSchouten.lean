/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Isometry.ConformalCurvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.WeylSchouten
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Solvability

/-!
# The Weyl–Schouten Theorem on Smooth Manifolds

This module lifts the model-space Weyl–Schouten conformal flatness characterizations of
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.ModelSpace`
to arbitrary smooth finite-dimensional boundaryless manifolds.

Given a smooth Riemannian metric `g` on a Hausdorff smooth manifold `M` modelled on a boundaryless
`I : ModelWithCorners ℝ E H` (in particular `I = 𝓘(ℝ, E)`):
- For `3 ≤ Module.finrank ℝ E`, `g` is locally conformally flat if and only if both its Weyl
  tensor and its Cotton tensor vanish identically.
- For `4 ≤ Module.finrank ℝ E`, `g` is locally conformally flat if and only if its Weyl tensor
  vanishes identically (since `div W = (n - 3) C` forces `C = 0`).
- For `Module.finrank ℝ E = 3`, `g` is locally conformally flat if and only if its Cotton tensor
  vanishes identically (since `W = 0` automatically in dimension `3`).

The backward direction transports `g` into a chart neighbourhood on `E`, glues the local chart
pushforward metric with a Euclidean background metric via a smooth cutoff equal to `1` near the
chart image `extChartAt I x₀ x₀`, invokes the model-space local flattening solution
`exists_eventually_curvatureTensor_rescale_exp_eq_zero_model_space`, transplants the local
conformal factor back to `M`, and transfers flatness via local Riemannian isometries.

## Main declarations

- `isLocallyConformallyFlat_iff_weylTensor_and_cottonTensor_eq_zero_of_boundaryless`:
  characterization in dimension `n ≥ 3` by vanishing Weyl and Cotton tensors.
- `isLocallyConformallyFlat_iff_weylTensor_eq_zero_of_boundaryless`:
  Weyl–Schouten theorem in dimension `n ≥ 4`.
- `isLocallyConformallyFlat_iff_cottonTensor_eq_zero_of_boundaryless`:
  Weyl–Schouten theorem in dimension `n = 3`.

## References

* Punam Gupta, *On Cosymplectic Conformal Connections*, arXiv:2105.09231 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle Filter Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

private theorem isCoercive_of_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ) (hpos : ∀ v : E, v ≠ 0 → 0 < b v v) :
    IsCoercive b := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  · obtain ⟨a, c, hac⟩ := not_subsingleton_iff_nontrivial.mp hsub
    have hv₀ : a - c ≠ 0 := sub_ne_zero.mpr hac
    have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖a - c‖⁻¹ • (a - c), ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have hcont : Continuous (fun v : E ↦ b v v) :=
      (continuous_const.clm_apply continuous_id).clm_apply continuous_id
    obtain ⟨w₀, hw₀, hmin⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hsphere_ne hcont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀
    refine ⟨b w₀ w₀, hpos w₀ hw₀_ne, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hu_mem : (‖u‖⁻¹ • u) ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hle : b w₀ w₀ ≤ b (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) := hmin hu_mem
      have hsq : b (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * b u u := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        field_simp [norm_ne_zero_iff.mpr hu]
      rw [hsq, le_inv_mul_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))] at hle
      nlinarith

private theorem exists_isCoercive_bgBilin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ g₀ : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ u v : E, g₀ u v = g₀ v u) ∧ IsCoercive g₀ := by
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let g₀ : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp T.toContinuousLinearMap T.toContinuousLinearMap
  have hg₀_symm : ∀ u v : E, g₀ u v = g₀ v u := fun u v ↦ by
    simp [g₀, real_inner_comm]
  have hg₀_pos : ∀ u : E, u ≠ 0 → 0 < g₀ u u := fun u hu ↦ by
    have hTu : T u ≠ 0 := by simpa using hu
    simpa [g₀, real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hTu)
  exact ⟨g₀, hg₀_symm, isCoercive_of_pos E g₀ hg₀_pos⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem isLocalRiemannianIsometry_extChart_of_subset
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (gE : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z))
    (x₀ : M) {W : Set E} (hW_open : IsOpen W)
    (h_eq : ∀ z ∈ W, ∀ u v : E,
      gE.inner z (tangentSpaceCastModel 𝓘(ℝ, E) z |>.symm u)
          ((tangentSpaceCastModel 𝓘(ℝ, E) z).symm v) =
        g.inner ((extChartAt I x₀).symm z)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z u)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z v)) :
    let V : Opens M :=
      ⟨(extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' W,
        isOpen_extChartAt_preimage' x₀ hW_open⟩
    let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) := ⟨gE.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I 𝓘(ℝ, E)
      (fun p : V ↦ extChartAt I x₀ p.val) := by
  set e := extChartAt I x₀
  let V : Opens M := ⟨e.source ∩ e ⁻¹' W, isOpen_extChartAt_preimage' x₀ hW_open⟩
  let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) := ⟨gE.toRiemannianMetric⟩
  have hV_cont : ContMDiff I 𝓘(ℝ, E) ∞ (fun p : V ↦ e p.val) := by
    refine contMDiffOn_extChartAt.comp_contMDiff (contMDiff_subtypeVal (n := ∞)) ?_
    intro p
    simpa [e, extChartAt_source] using p.property.1
  refine
    { contMDiff := hV_cont
      isInvertible_mfderiv := fun p ↦ ?_
      inner_mfderiv := fun p u v ↦ ?_ }
  · have hp_src : (p : M) ∈ e.source := p.property.1
    have hp_chart : (p : M) ∈ (chartAt H x₀).source := by
      simpa [e, extChartAt_source] using hp_src
    have hm := mfderiv_comp p (mdifferentiableAt_extChartAt hp_chart)
      ((contMDiff_subtypeVal (I := I) (n := ∞)).mdifferentiableAt (by simp))
    have hm_eq : mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p =
        (mfderiv I 𝓘(ℝ, E) e p.val).comp (mfderiv I I (Subtype.val : V → M) p) :=
      hm
    rw [hm_eq]
    have hinv1 := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := p.val) hp_src
    have hinv2 : (mfderiv I I (Subtype.val : V → M) p).IsInvertible :=
      ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p,
        (TauCeti.Manifold.mfderiv_subtype_val p).symm⟩
    exact hinv1.comp hinv2
  · have hp_src : (p : M) ∈ e.source := p.property.1
    have hp_chart : (p : M) ∈ (chartAt H x₀).source := by
      simpa [e, extChartAt_source] using hp_src
    have hm := mfderiv_comp_apply p (mdifferentiableAt_extChartAt hp_chart)
      ((contMDiff_subtypeVal (I := I) (n := ∞)).mdifferentiableAt (by simp))
    rw [inner_riemannianBundle gE, inner_riemannianBundle (g.restrictOpenTangentSpace V),
      g.restrictOpenTangentSpace_inner V p u v]
    change _ = g.inner p.val ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p : _ →L[ℝ] _) u)
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p : _ →L[ℝ] _) v)
    rw [← TauCeti.Manifold.mfderiv_subtype_val (I := I) p]
    have hcomp_deriv : mfderiv 𝓘(ℝ, E) I e.symm (e p.val) ∘L mfderiv I 𝓘(ℝ, E) e p.val =
        ContinuousLinearMap.id ℝ (TangentSpace I p.val) := by
      have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hp_src
      rwa [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h1
    have h_eq' := h_eq (e p.val) p.property.2
      (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p u)
      (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p v)
    have hinner_lhs : gE.inner (e p.val)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (e p.val)).symm
          (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p u))
        ((tangentSpaceCastModel 𝓘(ℝ, E) (e p.val)).symm
          (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p v)) =
        gE.inner (e p.val) (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p u)
          (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p v) := rfl
    have he_inv : e.symm (e p.val) = p.val := e.left_inv hp_src
    have hm_u : mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p u =
        mfderiv I 𝓘(ℝ, E) e p.val (mfderiv I I (Subtype.val : V → M) p u) := hm u
    have hm_v : mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p v =
        mfderiv I 𝓘(ℝ, E) e p.val (mfderiv I I (Subtype.val : V → M) p v) := hm v
    have hinner_rhs : g.inner (e.symm (e p.val))
        (mfderiv 𝓘(ℝ, E) I e.symm (e p.val)
          (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p u))
        (mfderiv 𝓘(ℝ, E) I e.symm (e p.val)
          (mfderiv I 𝓘(ℝ, E) (fun q : V ↦ e q.val) p v)) =
        g.inner p.val (mfderiv I I (Subtype.val : V → M) p u)
          (mfderiv I I (Subtype.val : V → M) p v) := by
      rw [hm_u, hm_v]
      set u0 := mfderiv I I (Subtype.val : V → M) p u
      set v0 := mfderiv I I (Subtype.val : V → M) p v
      have hcomp_u : mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val u0) =
          cast (congrArg (TangentSpace I) he_inv.symm) u0 := by
        have h1 : mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val u0) =
            (ContinuousLinearMap.id ℝ (TangentSpace I p.val)) u0 :=
          congrArg (fun L : TangentSpace I p.val →L[ℝ] TangentSpace I p.val ↦ L u0) hcomp_deriv
        change mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val u0) = u0 at h1
        exact eq_of_heq ((heq_of_eq h1).trans (cast_heq _ _).symm)
      have hcomp_v : mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val v0) =
          cast (congrArg (TangentSpace I) he_inv.symm) v0 := by
        have h1 : mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val v0) =
            (ContinuousLinearMap.id ℝ (TangentSpace I p.val)) v0 :=
          congrArg (fun L : TangentSpace I p.val →L[ℝ] TangentSpace I p.val ↦ L v0) hcomp_deriv
        change mfderiv 𝓘(ℝ, E) I e.symm (e p.val) (mfderiv I 𝓘(ℝ, E) e p.val v0) = v0 at h1
        exact eq_of_heq ((heq_of_eq h1).trans (cast_heq _ _).symm)
      rw [hcomp_u, hcomp_v]
      have h_inner_cast : ∀ (y : M) (hy : y = p.val),
          g.inner y (cast (congrArg (TangentSpace I) hy.symm) u0)
            (cast (congrArg (TangentSpace I) hy.symm) v0) = g.inner p.val u0 v0 := by
        rintro y rfl
        rfl
      exact h_inner_cast (e.symm (e p.val)) he_inv
    exact hinner_lhs.symm.trans (h_eq'.trans hinner_rhs)

/-- On a boundaryless smooth manifold of dimension at least `3`, a smooth Riemannian metric is
locally conformally flat if and only if both its Weyl tensor and its Cotton tensor vanish
identically. -/
theorem isLocallyConformallyFlat_iff_weylTensor_and_cottonTensor_eq_zero_of_boundaryless
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 3 ≤ Module.finrank ℝ E) :
    g.IsLocallyConformallyFlat ↔
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        ∀ x, (CovariantDerivative.leviCivitaConnection I M).weylTensor x = 0) ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        ∀ x, (CovariantDerivative.leviCivitaConnection I M).cottonTensor x = 0) := by
  refine ⟨fun hg ↦ ⟨hg.weylTensor_eq_zero (by omega), hg.cottonTensor_eq_zero⟩, ?_⟩
  rintro ⟨hW, hC⟩
  rw [g.isLocallyConformallyFlat_iff]
  intro x₀
  set e := extChartAt I x₀
  set z₀ : E := e x₀
  have hU_open : IsOpen e.target := isOpen_extChartAt_target x₀
  have hz₀_U : z₀ ∈ e.target := mem_extChartAt_target x₀
  -- Step 1: Smooth cutoff `χ : E → ℝ` equal to `1` near `z₀` and supported in `e.target`.
  obtain ⟨χ, hχ_diff, hχ_range, hχ_int, hχ_cpt, hχ_supp⟩ :=
    (isCompact_singleton (x := z₀)).exists_contDiff_cutoff hU_open
      (singleton_subset_iff.2 hz₀_U)
  -- Step 2: Coercive Euclidean background bilinear form `g₀` on `E` and glued metric `gE`.
  obtain ⟨g₀, hg₀_symm, hg₀_coercive⟩ := exists_isCoercive_bgBilin E
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have he_symm_cont : ContMDiffOn 𝓘(ℝ, E) I (∞ + 1) e.symm e.target :=
    contMDiffOn_extChartAt_symm x₀
  let locBilin : E → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦
    (ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, E) I e.symm z)).comp
      ((g.inner (e.symm z)).comp (mfderiv 𝓘(ℝ, E) I e.symm z))
  have h_loc_diff : ContDiffOn ℝ ∞ locBilin e.target := by
    refine contDiffOn_clm_apply.2 fun u ↦ contDiffOn_clm_apply.2 fun v ↦ ?_
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    have hinner := ContMDiffOn.contDiffOn_inner_mfderiv (I := I) (f := e.symm)
      (U := e.target) (m := ∞) (n := ∞ + 1) he_symm_cont (by simp) hU_open u v
    refine hinner.congr fun z _ ↦ ?_
    simp only [locBilin, inner_riemannianBundle g]
    rfl
  let b : E → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ χ z • locBilin z + (1 - χ z) • g₀
  have hb_diff : ContDiff ℝ ∞ b := by
    have h1 : ContDiff ℝ ∞ (fun z ↦ χ z • locBilin z) :=
      h_loc_diff.contDiff_smul_of_tsupport_subset hU_open hχ_diff.contDiffOn hχ_supp
    have h2 : ContDiff ℝ ∞ (fun z ↦ (1 - χ z) • g₀) :=
      (contDiff_const.sub hχ_diff).smul contDiff_const
    exact h1.add h2
  have hb_symm : ∀ z u v : E, b z u v = b z v u := fun z u v ↦ by
    have hloc : locBilin z u v = locBilin z v u :=
      g.symm (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z u) (mfderiv 𝓘(ℝ, E) I e.symm z v)
    simp only [b, add_apply, smul_apply, smul_eq_mul, hloc, hg₀_symm u v]
  have hb_coercive : ∀ z : E, IsCoercive (b z) := by
    intro z
    have hχz := hχ_range (Set.mem_range_self z)
    have hχ_ge : 0 ≤ χ z := hχz.1
    have hχ_le : χ z ≤ 1 := hχz.2
    have hloc_nonneg (v : E) : 0 ≤ locBilin z v v := by
      rcases eq_or_ne (mfderiv 𝓘(ℝ, E) I e.symm z v) 0 with hv0 | hv0
      · change 0 ≤ g.inner (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z v)
          (mfderiv 𝓘(ℝ, E) I e.symm z v)
        rw [hv0]
        simp
      · exact (g.pos (e.symm z) _ hv0).le
    by_cases hhalf : χ z ≤ 1 / 2
    · obtain ⟨c, hc, hgc⟩ := hg₀_coercive
      refine ⟨c / 2, half_pos hc, fun v ↦ ?_⟩
      have h1 : 0 ≤ χ z * locBilin z v v := mul_nonneg hχ_ge (hloc_nonneg v)
      have h2 : 1 / 2 ≤ 1 - χ z := by linarith
      have h3 : c / 2 * ‖v‖ * ‖v‖ ≤ (1 - χ z) * g₀ v v := by
        have hv0 := hgc v
        have hg0_nonneg : 0 ≤ g₀ v v := by
          have : 0 ≤ c * ‖v‖ * ‖v‖ := by positivity
          linarith
        calc c / 2 * ‖v‖ * ‖v‖ = (1 / 2 : ℝ) * (c * ‖v‖ * ‖v‖) := by ring
          _ ≤ (1 - χ z) * (c * ‖v‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ (1 - χ z) * g₀ v v :=
            mul_le_mul_of_nonneg_left hv0 (by linarith)
      simp only [b, add_apply, smul_apply, smul_eq_mul]
      linarith
    · have hχ_gt : 1 / 2 < χ z := lt_of_not_ge hhalf
      have hz_target : z ∈ e.target := by
        refine hχ_supp (subset_tsupport _ ?_)
        change χ z ≠ 0
        linarith
      have hloc_pos : ∀ v : E, v ≠ 0 → 0 < locBilin z v v := fun v hv ↦ by
        apply g.pos (e.symm z)
        have h_inv : (mfderiv 𝓘(ℝ, E) I e.symm z).IsInvertible := by
          obtain ⟨A, hA⟩ :=
            isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀) hz_target
          rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at hA
          exact ⟨A, hA⟩
        exact (map_ne_zero_iff _ h_inv.injective).2 hv
      obtain ⟨c, hc, hlocc⟩ := isCoercive_of_pos E (locBilin z) hloc_pos
      refine ⟨c / 2, half_pos hc, fun v ↦ ?_⟩
      have h1 : 0 ≤ (1 - χ z) * g₀ v v := by
        obtain ⟨c₀, hc₀, hgc₀⟩ := hg₀_coercive
        have hg0_nonneg : 0 ≤ g₀ v v := by
          have : 0 ≤ c₀ * ‖v‖ * ‖v‖ := by positivity
          linarith [hgc₀ v]
        exact mul_nonneg (by linarith) hg0_nonneg
      have h3 : c / 2 * ‖v‖ * ‖v‖ ≤ χ z * locBilin z v v := by
        have hv0 := hlocc v
        calc c / 2 * ‖v‖ * ‖v‖ = (1 / 2 : ℝ) * (c * ‖v‖ * ‖v‖) := by ring
          _ ≤ χ z * (c * ‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_right hχ_gt.le (by positivity)
          _ ≤ χ z * locBilin z v v := mul_le_mul_of_nonneg_left hv0 hχ_ge
      simp only [b, add_apply, smul_apply, smul_eq_mul]
      linarith
  let gE : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    TauCeti.coerciveRiemannianMetric b hb_diff hb_symm hb_coercive
  -- Step 3: Restrict `M` to `V := e.source ∩ e ⁻¹' W` where `e` is a local Riemannian isometry.
  let W : Set E := interior (χ ⁻¹' {1}) ∩ e.target
  have hW_open : IsOpen W := isOpen_interior.inter hU_open
  have hz₀_W : z₀ ∈ W := ⟨hχ_int (Set.mem_singleton z₀), hz₀_U⟩
  let V : Opens M := ⟨e.source ∩ e ⁻¹' W, isOpen_extChartAt_preimage' x₀ hW_open⟩
  have h_gE_eq : ∀ z ∈ W, ∀ u v : E,
      gE.inner z ((tangentSpaceCastModel 𝓘(ℝ, E) z).symm u)
          ((tangentSpaceCastModel 𝓘(ℝ, E) z).symm v) =
        g.inner (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z u) (mfderiv 𝓘(ℝ, E) I e.symm z v) := by
    intro z hz u v
    have hχ1 : χ z = 1 := by
      have : z ∈ χ ⁻¹' {1} := interior_subset hz.1
      simpa using this
    rw [TauCeti.coerciveRiemannianMetric_inner]
    change (b z) u v = _
    simp only [b, hχ1, sub_self, zero_smul, add_zero, smul_apply, smul_eq_mul, one_mul]
    rfl
  have h_eV_iso :
      let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
        ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
      let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) := ⟨gE.toRiemannianMetric⟩
      TauCeti.IsLocalRiemannianIsometry I 𝓘(ℝ, E) (fun p : V ↦ e p.val) :=
    isLocalRiemannianIsometry_extChart_of_subset g gE x₀ hW_open h_gE_eq
  -- Step 4: Transport vanishing of Weyl and Cotton tensors from `M` to `(E, gE)` near `z₀`.
  have hgV_iso := g.isLocalRiemannianIsometry_restrictOpenTangentSpace V
  have hW_gE : ∀ z ∈ W,
      (let _ : RiemannianBundle (fun w : E ↦ TangentSpace 𝓘(ℝ, E) w) := ⟨gE.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).weylTensor z) = 0 := by
    intro z hz
    have hzs : e.symm z ∈ V := ⟨e.map_target hz.2, by simpa [e.right_inv hz.2] using hz⟩
    let q : V := ⟨e.symm z, hzs⟩
    have hq_eq : e q.val = z := e.right_inv hz.2
    have hW_V :
        (let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
          ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I V).weylTensor q) = 0 := by
      let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
        ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      exact (hgV_iso.weylTensor_eq_zero_iff q).1 (hW q.val)
    let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun w : E ↦ TangentSpace 𝓘(ℝ, E) w) := ⟨gE.toRiemannianMetric⟩
    rw [← hq_eq]
    exact (h_eV_iso.weylTensor_eq_zero_iff q).2 hW_V
  have hC_gE : ∀ z ∈ W,
      (let _ : RiemannianBundle (fun w : E ↦ TangentSpace 𝓘(ℝ, E) w) := ⟨gE.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).cottonTensor z) = 0 := by
    intro z hz
    have hzs : e.symm z ∈ V := ⟨e.map_target hz.2, by simpa [e.right_inv hz.2] using hz⟩
    let q : V := ⟨e.symm z, hzs⟩
    have hq_eq : e q.val = z := e.right_inv hz.2
    have hC_V :
        (let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
          ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I V).cottonTensor q) = 0 := by
      let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
        ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      exact (hgV_iso.cottonTensor_eq_zero_iff q).1 (hC q.val)
    let _ : RiemannianBundle (fun x : V ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace V).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun w : E ↦ TangentSpace 𝓘(ℝ, E) w) := ⟨gE.toRiemannianMetric⟩
    rw [← hq_eq]
    exact (h_eV_iso.cottonTensor_eq_zero_iff q).2 hC_V
  -- Step 5: Solve the conformal flattening equation on `(E, gE)` near `z₀` and transplant to `M`.
  obtain ⟨φ_E, hφ_E_diff, -, -, h_flat_E⟩ :=
    gE.exists_eventually_curvatureTensor_rescale_exp_eq_zero
      (eventually_of_mem (hW_open.mem_nhds hz₀_W) hW_gE)
      (eventually_of_mem (hW_open.mem_nhds hz₀_W) hC_gE) 0 0
  obtain ⟨η, hη_diff, -, hη_int, hη_cpt, hη_supp⟩ :=
    (isCompact_singleton (x := z₀)).exists_contDiff_cutoff hU_open
      (singleton_subset_iff.2 hz₀_U)
  let w : E → ℝ := fun z ↦ η z * φ_E z
  have hw_diff : ContDiff ℝ ∞ w := hη_diff.mul hφ_E_diff.contDiff
  have hw_cpt : HasCompactSupport w := hη_cpt.mul_right
  have hw_supp : tsupport w ⊆ e.target :=
    (tsupport_mul_subset_left (f := η) (g := φ_E)).trans hη_supp
  obtain ⟨φ_M, hφ_M_diff, -, -, hφ_M_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := x₀) hw_diff hw_cpt hw_supp
  let f_M : M → ℝ := fun x ↦ Real.exp (2 * φ_M x)
  have hf_M_diff : ContMDiff I 𝓘(ℝ) ∞ f_M :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ_M_diff)
  have hf_M_pos : ∀ x : M, 0 < f_M x := fun x ↦ Real.exp_pos _
  let f_E : E → ℝ := fun z ↦ Real.exp (2 * φ_E z)
  have hf_E_diff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f_E :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ_E_diff)
  have hf_E_pos : ∀ z : E, 0 < f_E z := fun z ↦ Real.exp_pos _
  -- Step 6: Restrict to an open neighborhood `V₁ ⊆ V` of `x₀` where `φ_M = φ_E ∘ e` and
  -- `gE.rescale f_E` is flat, and transfer vanishing curvature back to `g.rescale f_M`.
  obtain ⟨U_E, hU_E_sub, hU_E_open, hz₀_U_E⟩ := eventually_nhds_iff.1 h_flat_E
  let W₁ : Set E := W ∩ interior (η ⁻¹' {1}) ∩ U_E
  have hW₁_open : IsOpen W₁ := (hW_open.inter isOpen_interior).inter hU_E_open
  have hz₀_W₁ : z₀ ∈ W₁ := ⟨⟨hz₀_W, hη_int (Set.mem_singleton z₀)⟩, hz₀_U_E⟩
  let V₁ : Opens M := ⟨e.source ∩ e ⁻¹' W₁, isOpen_extChartAt_preimage' x₀ hW₁_open⟩
  have hx₀_V₁ : x₀ ∈ V₁ := ⟨mem_extChartAt_source x₀, hz₀_W₁⟩
  let g_flat_M := g.rescale f_M hf_M_diff hf_M_pos
  let g_flat_E := gE.rescale f_E hf_E_diff hf_E_pos
  have h_flat_eq : ∀ z ∈ W₁, ∀ u v : E,
      g_flat_E.inner z ((tangentSpaceCastModel 𝓘(ℝ, E) z).symm u)
          ((tangentSpaceCastModel 𝓘(ℝ, E) z).symm v) =
        g_flat_M.inner (e.symm z) (mfderiv 𝓘(ℝ, E) I e.symm z u)
          (mfderiv 𝓘(ℝ, E) I e.symm z v) := by
    intro z hz u v
    have hz_η : η z = 1 := by
      have : z ∈ η ⁻¹' {1} := interior_subset hz.1.2
      simpa using this
    have hz_φ : φ_M (e.symm z) = φ_E z := by
      have h1 := hφ_M_eq z hz.1.1.2
      change φ_M (e.symm z) = w z at h1
      simpa [w, hz_η] using h1
    have hf_eq : f_E z = f_M (e.symm z) := by simp [f_M, f_E, hz_φ]
    simpa [g_flat_E, g_flat_M, rescale_inner, hf_eq] using
      congrArg (f_E z * ·) (h_gE_eq z hz.1.1 u v)
  have h_eV₁_iso :
      let _ : RiemannianBundle (fun x : V₁ ↦ TangentSpace I x) :=
        ⟨(g_flat_M.restrictOpenTangentSpace V₁).toRiemannianMetric⟩
      let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
        ⟨g_flat_E.toRiemannianMetric⟩
      TauCeti.IsLocalRiemannianIsometry I 𝓘(ℝ, E) (fun p : V₁ ↦ e p.val) :=
    isLocalRiemannianIsometry_extChart_of_subset g_flat_M g_flat_E x₀ hW₁_open h_flat_eq
  refine ⟨f_M, hf_M_diff, hf_M_pos, eventually_of_mem (V₁.isOpen.mem_nhds hx₀_V₁) fun x hx ↦ ?_⟩
  let q₁ : V₁ := ⟨x, hx⟩
  have hcurv_E :
      (let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
        ⟨g_flat_E.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) E).curvatureTensor (e q₁.val)) = 0 :=
    hU_E_sub (e q₁.val) hx.2.2
  have hcurv_V₁ :
      (let _ : RiemannianBundle (fun y : V₁ ↦ TangentSpace I y) :=
        ⟨(g_flat_M.restrictOpenTangentSpace V₁).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I V₁).curvatureTensor q₁) = 0 := by
    let _ : RiemannianBundle (fun y : V₁ ↦ TangentSpace I y) :=
      ⟨(g_flat_M.restrictOpenTangentSpace V₁).toRiemannianMetric⟩
    let _ : RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨g_flat_E.toRiemannianMetric⟩
    ext u v w
    apply (h_eV₁_iso.mfderiv_injective q₁)
    rw [h_eV₁_iso.mfderiv_curvatureTensor, hcurv_E]
    simp
  have hgV₁_iso := g_flat_M.isLocalRiemannianIsometry_restrictOpenTangentSpace V₁
  let _ : RiemannianBundle (fun y : V₁ ↦ TangentSpace I y) :=
    ⟨(g_flat_M.restrictOpenTangentSpace V₁).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_flat_M.toRiemannianMetric⟩
  ext u v w
  obtain ⟨u', rfl⟩ := hgV₁_iso.mfderiv_surjective q₁ u
  obtain ⟨v', rfl⟩ := hgV₁_iso.mfderiv_surjective q₁ v
  obtain ⟨w', rfl⟩ := hgV₁_iso.mfderiv_surjective q₁ w
  have hnat :
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor (Subtype.val q₁)
          (mfderiv I I (Subtype.val : V₁ → M) q₁ u')
          (mfderiv I I (Subtype.val : V₁ → M) q₁ v')
          (mfderiv I I (Subtype.val : V₁ → M) q₁ w') =
        mfderiv I I (Subtype.val : V₁ → M) q₁
          ((CovariantDerivative.leviCivitaConnection I V₁).curvatureTensor q₁ u' v' w') :=
    (hgV₁_iso.mfderiv_curvatureTensor q₁ u' v' w').symm
  change (CovariantDerivative.leviCivitaConnection I M).curvatureTensor (Subtype.val q₁)
      (mfderiv I I (Subtype.val : V₁ → M) q₁ u')
      (mfderiv I I (Subtype.val : V₁ → M) q₁ v')
      (mfderiv I I (Subtype.val : V₁ → M) q₁ w') =
    (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) _ _ _
  rw [hnat, hcurv_V₁]
  simp only [LinearMap.zero_apply, map_zero]

/-- **The Weyl–Schouten theorem in dimension at least `4`.** On a boundaryless smooth manifold of
dimension at least `4`, a smooth Riemannian metric is locally conformally flat if and only if its
Weyl tensor vanishes identically. -/
theorem isLocallyConformallyFlat_iff_weylTensor_eq_zero_of_boundaryless
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : 4 ≤ Module.finrank ℝ E) :
    g.IsLocallyConformallyFlat ↔
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      ∀ x, (CovariantDerivative.leviCivitaConnection I M).weylTensor x = 0 := by
  rw [g.isLocallyConformallyFlat_iff_weylTensor_and_cottonTensor_eq_zero_of_boundaryless (by omega)]
  refine and_iff_left_of_imp fun hW x ↦ ?_
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hfin : Module.finrank ℝ (TangentSpace I x) ≠ 3 := by
    rw [TauCeti.finrank_tangentSpace]
    omega
  exact hcov.cottonTensor_eq_zero_of_eventually_weylTensor_eq_zero
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) (by omega) hfin
    (Filter.Eventually.of_forall hW)

/-- **The Weyl–Schouten theorem in dimension `3`.** On a boundaryless smooth `3`-manifold, a
smooth Riemannian metric is locally conformally flat if and only if its Cotton tensor vanishes
identically. -/
theorem isLocallyConformallyFlat_iff_cottonTensor_eq_zero_of_boundaryless
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hn : Module.finrank ℝ E = 3) :
    g.IsLocallyConformallyFlat ↔
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      ∀ x, (CovariantDerivative.leviCivitaConnection I M).cottonTensor x = 0 := by
  rw [g.isLocallyConformallyFlat_iff_weylTensor_and_cottonTensor_eq_zero_of_boundaryless hn.ge]
  refine and_iff_right ?_
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  refine fun x ↦ ?_
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hdim3 : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, hn]
  exact CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three
    (cov := CovariantDerivative.leviCivitaConnection I M) hcov x hdim3

end

end Bundle.ContMDiffRiemannianMetric

end
