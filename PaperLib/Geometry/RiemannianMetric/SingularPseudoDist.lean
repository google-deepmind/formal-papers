/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RiemannianMetric.SingularMetric
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Singular Riemannian Pseudodistance and the Kolmogorov Metric Quotient

This module develops the intrinsic pseudodistance $d_g(x, y)$ induced by a $C^n$ singular
Riemannian metric $g$ on a $C^1$ manifold $M$ by minimizing piecewise $C^1$ pseudolength, together
with the resulting pseudometric space structure on connected manifolds and its Kolmogorov metric
quotient $M / {\sim_g}$.

## Main declarations

* `Manifold.exists_isPiecewiseContMDiffOn_of_connectedSpace`: on any connected $C^1$ manifold
  modelled on a real normed space (including manifolds with boundary or corners), any two points
  are joined by a piecewise $C^1$ curve on $[0, 1]$.
* `Manifold.SingularRiemannianMetric.pseudoDistSet`, `pseudoDist`, `pseudoDist_nonneg`,
  `pseudoDist_le_pseudoLength`, `pseudoDist_self`, `pseudoDist_comm`, `pseudoDist_triangle`:
  infimal piecewise $C^1$ pseudodistance and its pseudometric axioms.
* `Manifold.SingularRiemannianMetric.le_pseudoDist_pullback`,
  `pseudoDist_pullback_eq_of_diffeomorph`: pullback contraction ($1$-Lipschitz property) and
  isometric invariance under $C^{n+1}$ diffeomorphisms.
* `Manifold.SingularRiemannianMetric.pseudoDist_le_of_chart_segment`,
  `tendsto_pseudoDist_self_nhds`, `continuous_pseudoDist`: local Euclidean Lipschitz bound in
  coordinate charts and joint continuity of $d_g$ on $M \times M$.
* `Manifold.SingularRiemannianMetric.pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist`,
  `pseudoDist_ofRiemannianMetric_eq_zero_iff`: compatibility with `Manifold.riemannianEDist` for
  non-degenerate Riemannian metrics.
* `Manifold.SingularRiemannianMetric.pseudoMetricSpace`, `indistinguishableSetoid`,
  `MetricQuotient`, `metricQuotientMk`, `surjective_metricQuotientMk`,
  `instMetricSpaceMetricQuotient`, `separationQuotientIsometryEquiv`: pseudometric structure on $M$
  (kept as an explicit definition to avoid topological diamonds), Kolmogorov metric quotient, and
  canonical isometric equivalence with Mathlib's `SeparationQuotient`.
* `Manifold.SingularRiemannianMetric.continuous_metricQuotientMk`,
  `instConnectedSpaceMetricQuotient`, `instPathConnectedSpaceMetricQuotient`,
  `instSecondCountableTopologyMetricQuotient`, `isOpenMap_metricQuotientMk_pseudoMetric`:
  topological properties of the Kolmogorov metric quotient.

## References

* Alessandro Benfenati, Alessio Marta, *A singular Riemannian geometry approach to Deep Neural
  Networks I. Theoretical foundations*, arXiv:2201.09656 (2021) (source licensed under CC BY
  4.0).
-/

public noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Manifold

/-! ### Piecewise $C^1$ path-connectedness of connected manifolds -/

section Connectedness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem exists_segment_nhds [IsManifold I 1 M] (z₀ : M) :
    ∀ᶠ z in 𝓝 z₀,
      ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = z₀ ∧ γ 1 = z := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) z₀)
  refine Filter.eventually_of_mem
    (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) z₀)
      (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (I := I) (mem_extChartAt_source (I := I) z₀)
        (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (extChartAt I z₀ z₀) hr))
          (self_mem_nhdsWithin (s := range I)))))
    fun z hz ↦ ?_
  let u₀ := extChartAt I z₀ z₀
  let u₁ := extChartAt I z₀ z
  let η : ℝ → E := fun t ↦ (1 - t) • u₀ + t • u₁
  have hmaps : MapsTo η (Icc 0 1) (extChartAt I z₀).target := fun t ht ↦ hball <|
    ((convex_ball u₀ r).inter I.convex_range).segment_subset
      ⟨Metric.mem_ball_self hr,
        extChartAt_target_subset_range (I := I) z₀ (mem_extChartAt_target (I := I) z₀)⟩ hz.2
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  exact ⟨(extChartAt I z₀).symm ∘ η, .of_contMDiffOn zero_lt_one
    ((contMDiffOn_extChartAt_symm (n := 1) z₀).comp (contMDiffOn_iff_contDiffOn.mpr
      ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
        (contDiff_id.smul contDiff_const)).contDiffOn) hmaps),
    by have h0 : η 0 = u₀ := by simp [η]
       dsimp only [u₀] at h0
       simp only [Function.comp_apply, h0]
       exact (extChartAt I z₀).left_inv (mem_extChartAt_source (I := I) z₀),
    by have h1 : η 1 = u₁ := by simp [η]
       dsimp only [u₁] at h1
       simp only [Function.comp_apply, h1]
       exact (extChartAt I z₀).left_inv hz.1⟩

/-- On any connected $C^1$ manifold modelled on a real normed space (possibly with boundary or
corners), any two points `x y : M` are joined by a piecewise $C^1$ curve on `[0, 1]`. -/
theorem exists_isPiecewiseContMDiffOn_of_connectedSpace
    [IsManifold I 1 M] [ConnectedSpace M] (x y : M) :
    ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = x ∧ γ 1 = y := by
  let S : Set M := {z | ∃ γ : ℝ → M,
    TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧ γ 0 = x ∧ γ 1 = z}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z₀ ⟨γ₁, hγ₁, h10, h11⟩
    filter_upwards [exists_segment_nhds I z₀] with z ⟨γ₂, hγ₂, h20, h21⟩
    exact ⟨SingularRiemannianMetric.concatPath γ₁ γ₂,
      SingularRiemannianMetric.isPiecewiseContMDiffOn_concatPath hγ₁ hγ₂ (h11.trans h20.symm),
      by simp [h10], by simp [h21]⟩
  have hopen_compl : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z₀ hz₀
    filter_upwards [exists_segment_nhds I z₀] with z ⟨γ₂, hγ₂, h20, h21⟩ ⟨γ₁, hγ₁, h10, h11⟩
    exact hz₀ ⟨SingularRiemannianMetric.concatPath γ₁ (fun t ↦ γ₂ (0 + 1 - t)),
      SingularRiemannianMetric.isPiecewiseContMDiffOn_concatPath hγ₁
        (SingularRiemannianMetric.isPiecewiseContMDiffOn_rev hγ₂) (by simp [h11, h21]),
      by simp [h10], by simpa using h20⟩
  exact (Set.ext_iff.mp (IsClopen.eq_univ ⟨isOpen_compl_iff.mp hopen_compl, hopen⟩
    ⟨x, ⟨fun _ ↦ x, .of_contMDiffOn zero_lt_one contMDiffOn_const, rfl, rfl⟩⟩) y).mpr trivial

end Connectedness

/-! ### Pseudodistance, pseudometric structure, and Kolmogorov metric quotient -/

namespace SingularRiemannianMetric

section PseudoDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The set of pseudolengths of piecewise $C^1$ curves on `[0, 1]` joining `x` to `y`. -/
def pseudoDistSet (g : SingularRiemannianMetric I n M) (x y : M) : Set ℝ :=
  { L : ℝ | ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧
    γ 0 = x ∧ γ 1 = y ∧ L = g.pseudoLength γ 0 1 }

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.pseudoDistSet`. -/
theorem pseudoDistSet_def (g : SingularRiemannianMetric I n M) (x y : M) :
    g.pseudoDistSet x y =
      { L : ℝ | ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧
        γ 0 = x ∧ γ 1 = y ∧ L = g.pseudoLength γ 0 1 } := by
  rfl

private theorem pseudoDistSet_bddBelow (g : SingularRiemannianMetric I n M) (x y : M) :
    BddBelow (g.pseudoDistSet x y) :=
  ⟨0, fun L hL ↦ by obtain ⟨γ, _, _, _, hL⟩ := hL; rw [hL]; exact g.pseudoLength_nonneg γ 0 1⟩

/-- The pseudodistance $d_g(x, y)$ induced by a singular Riemannian metric `g`, defined as the
infimum of the pseudolengths of piecewise $C^1$ paths on `[0, 1]` from `x` to `y`. -/
def pseudoDist (g : SingularRiemannianMetric I n M) (x y : M) : ℝ :=
  sInf (g.pseudoDistSet x y)

/-- Unfolding formula for `Manifold.SingularRiemannianMetric.pseudoDist`. -/
theorem pseudoDist_def (g : SingularRiemannianMetric I n M) (x y : M) :
    g.pseudoDist x y =
      sInf { L : ℝ | ∃ γ : ℝ → M, TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1 ∧
        γ 0 = x ∧ γ 1 = y ∧ L = g.pseudoLength γ 0 1 } := by
  rfl

@[simp]
theorem pseudoDist_nonneg (g : SingularRiemannianMetric I n M) (x y : M) :
    0 ≤ g.pseudoDist x y := by
  rw [pseudoDist_def]
  exact Real.sInf_nonneg fun L hL ↦ by
    obtain ⟨γ, _, _, _, hL⟩ := hL
    rw [hL]
    exact g.pseudoLength_nonneg γ 0 1

/-- The pseudodistance between `x` and `y` is bounded above by the pseudolength of any piecewise
$C^1$ path on `[0, 1]` from `x` to `y`. -/
theorem pseudoDist_le_pseudoLength (g : SingularRiemannianMetric I n M) {γ : ℝ → M} {x y : M}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ 0 1) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    g.pseudoDist x y ≤ g.pseudoLength γ 0 1 := by
  exact csInf_le (g.pseudoDistSet_bddBelow x y) ⟨γ, hγ, h0, h1, rfl⟩

@[simp]
theorem pseudoDist_self (g : SingularRiemannianMetric I n M) (x : M) :
    g.pseudoDist x x = 0 := by
  refine le_antisymm ((g.pseudoDist_le_pseudoLength
    (.of_contMDiffOn zero_lt_one contMDiffOn_const) rfl rfl).trans_eq ?_)
    (g.pseudoDist_nonneg x x)
  rw [pseudoLength_def]
  have h0 : ∀ t : ℝ, g.seminorm x (mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ x) t 1) = 0 := fun t ↦ by
    rw [mfderiv_const, zero_apply, seminorm_zero]
  simp_rw [h0, integral_zero]

/-- Symmetry of the pseudodistance induced by a singular Riemannian metric. -/
theorem pseudoDist_comm (g : SingularRiemannianMetric I n M) (x y : M) :
    g.pseudoDist x y = g.pseudoDist y x := by
  rw [pseudoDist_def, pseudoDist_def]
  congr 1
  ext L
  constructor <;>
    (rintro ⟨γ, hγ, h0, h1, rfl⟩
     exact ⟨fun t ↦ γ (0 + 1 - t), isPiecewiseContMDiffOn_rev hγ,
       by simpa using h1, by simpa using h0, (g.pseudoLength_rev γ 0 1).symm⟩)

/-- Local chart-segment upper bound on `pseudoDist`: near any `x₀ : M`, `g.pseudoDist x₀ y` is
bounded by a constant multiple of the norm distance in the extended chart at `x₀`. -/
theorem pseudoDist_le_of_chart_segment (g : SingularRiemannianMetric I n M) (x₀ : M) :
    ∃ r > 0, ∃ C ≥ 0, ∀ y ∈ (extChartAt I x₀).source,
      dist (extChartAt I x₀ x₀) (extChartAt I x₀ y) < r →
      g.pseudoDist x₀ y ≤ C * dist (extChartAt I x₀ x₀) (extChartAt I x₀ y) := by
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun z ↦ (e ⟨z, g.form z⟩).2
  have hB_cont : ContinuousAt B x₀ := continuousAt_snd.comp ((e.continuousOn.continuousAt
    (e.open_source.mem_nhds (by
      rw [e.mem_source]
      exact mem_baseSet_trivializationAt _ _ x₀))).comp
    g.contMDiff.continuous.continuousAt)
  let u₀ := extChartAt I x₀ x₀
  have hsymm_u₀ : (extChartAt I x₀).symm u₀ = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)
  have hnhds : {z | ‖B z‖ ≤ ‖B x₀‖ + 1} ∩ (chartAt H x₀).source ∈
      𝓝 ((extChartAt I x₀).symm u₀) := by
    rw [hsymm_u₀]
    exact Filter.inter_mem
      ((hB_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖B x₀‖))).mono fun _ hz ↦ hz.le)
      (chart_source_mem_nhds H x₀)
  have hpre : (extChartAt I x₀).symm ⁻¹' ({z | ‖B z‖ ≤ ‖B x₀‖ + 1} ∩ (chartAt H x₀).source) ∈
      𝓝[range I] u₀ :=
    nhdsWithin_le_nhds ((continuousAt_extChartAt_symm (I := I) x₀).preimage_mem_nhds hnhds)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hpre (extChartAt_target_mem_nhdsWithin (I := I) x₀))
  refine ⟨r, hr, Real.sqrt (‖B x₀‖ + 1), Real.sqrt_nonneg _, fun y hy_src hy_dist ↦ ?_⟩
  let u₁ := extChartAt I x₀ y
  let η : ℝ → E := fun t ↦ (1 - t) • u₀ + t • u₁
  let γ : ℝ → M := (extChartAt I x₀).symm ∘ η
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ Metric.ball u₀ r ∩ range I := fun t ht ↦
    ((convex_ball u₀ r).inter I.convex_range).segment_subset
      ⟨Metric.mem_ball_self hr,
        extChartAt_target_subset_range (I := I) x₀ (mem_extChartAt_target (I := I) x₀)⟩
      ⟨Metric.mem_ball.mpr (by dsimp only [u₀, u₁]; rwa [dist_comm]),
        extChartAt_target_subset_range (I := I) x₀ ((extChartAt I x₀).map_source hy_src)⟩
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hmaps : MapsTo η (Icc 0 1) (extChartAt I x₀).target := fun t ht ↦ (hball (hseg t ht)).2
  have hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) := (contMDiffOn_extChartAt_symm (n := 1) x₀).comp
    (contMDiffOn_iff_contDiffOn.mpr ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
      (contDiff_id.smul contDiff_const)).contDiffOn) hmaps
  refine (g.pseudoDist_le_pseudoLength (.of_contMDiffOn zero_lt_one hγ)
    (by have h0 : η 0 = u₀ := by simp [η]
        change (extChartAt I x₀).symm (η 0) = x₀
        rw [h0, hsymm_u₀])
    (by have h1 : η 1 = u₁ := by simp [η]
        change (extChartAt I x₀).symm (η 1) = y
        rw [h1]
        exact (extChartAt I x₀).left_inv hy_src)).trans ?_
  rw [pseudoLength_def, ← setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume)),
    ← show ∫ _ in Ioo (0 : ℝ) 1, Real.sqrt (‖B x₀‖ + 1) * dist u₀ u₁ =
        Real.sqrt (‖B x₀‖ + 1) * dist u₀ u₁ by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]]
  refine setIntegral_mono_on
    ((g.integrableOn_seminorm_of_isPiecewiseContMDiffOn
      (.of_contMDiffOn zero_lt_one hγ)).congr_set_ae (Ioo_ae_eq_Icc (μ := volume)))
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun t ht ↦ ?_
  have ht_icc := Ioo_subset_Icc_self ht
  have hz_mem := (hball (hseg t ht_icc)).1
  have hz_chart : γ t ∈ (chartAt H x₀).source := hz_mem.2
  let eT := trivializationAt E (TangentSpace I) x₀
  have hz_base : γ t ∈ eT.baseSet := by simpa [eT] using hz_chart
  have hev : extChartAt I x₀ ∘ γ =ᶠ[𝓝 t] η :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦
      (extChartAt I x₀).right_inv (hmaps hs)
  have hd : HasDerivAt η (u₁ - u₀) t :=
    ((((hasDerivAt_id' t).const_sub (1 : ℝ)).smul_const u₀).add
      ((hasDerivAt_id' t).smul_const u₁)).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp_one : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (extChartAt I x₀ ∘ γ) t 1 : E) = u₁ - u₀ := by
    have hfd : fderiv ℝ (extChartAt I x₀ ∘ γ) t 1 = u₁ - u₀ := by
      rw [hev.fderiv_eq, hd.hasFDerivAt.fderiv]
      simp
    exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) mfderiv_eq_fderiv).trans hfd
  have hmf : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t) (mfderiv 𝓘(ℝ) I γ t 1) : E) =
      u₁ - u₀ :=
    (congrArg (fun L ↦ (L (1 : TangentSpace 𝓘(ℝ) t) : E))
      (mfderiv_comp (I := 𝓘(ℝ)) (I' := I) (I'' := 𝓘(ℝ, E)) t
        (mdifferentiableAt_extChartAt hz_chart)
        ((hγ.mdifferentiableOn one_ne_zero t ht_icc).mdifferentiableAt
          (Icc_mem_nhds ht.1 ht.2))).symm).trans hcomp_one
  have hclm : eT.continuousLinearMapAt ℝ (γ t) (mfderiv 𝓘(ℝ) I γ t 1) = u₁ - u₀ :=
    (congrArg (fun L : TangentSpace I (γ t) →L[ℝ] E ↦ L (mfderiv 𝓘(ℝ) I γ t 1))
      (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) hz_chart)).trans hmf
  have htc_inv : tangentCoordChange I x₀ (γ t) (γ t) (u₁ - u₀) = mfderiv 𝓘(ℝ) I γ t 1 :=
    (congrArg (fun L : E →L[ℝ] TangentSpace I (γ t) ↦ L (u₁ - u₀))
      (TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) hz_chart).symm).trans <|
      hclm ▸ eT.symmL_continuousLinearMapAt hz_base (mfderiv 𝓘(ℝ) I γ t 1)
  have hform_eq : g.form (γ t) (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1) =
      B (γ t) (u₁ - u₀) (u₁ - u₀) := by
    dsimp only [B, e]
    rw [Bundle.trivializationAt_bilinearForm_apply hz_chart (g.form (γ t)) (u₁ - u₀) (u₁ - u₀),
      htc_inv]
  rw [seminorm_def, hform_eq]
  have hsq_le : B (γ t) (u₁ - u₀) (u₁ - u₀) ≤ (‖B x₀‖ + 1) * dist u₀ u₁ ^ 2 := by
    have hnorm : B (γ t) (u₁ - u₀) (u₁ - u₀) ≤ ‖B (γ t)‖ * ‖u₁ - u₀‖ * ‖u₁ - u₀‖ :=
      (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using (B (γ t)).le_opNorm₂ (u₁ - u₀) (u₁ - u₀))
    have hB_le : ‖B (γ t)‖ ≤ ‖B x₀‖ + 1 := hz_mem.1
    refine hnorm.trans ?_
    rw [show ‖u₁ - u₀‖ = dist u₀ u₁ by rw [dist_eq_norm, norm_sub_rev]]
    nlinarith [hB_le, dist_nonneg (x := u₀) (y := u₁)]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg])

/-- As `y → x` in `M`'s manifold topology, `g.pseudoDist x y → 0`. -/
theorem tendsto_pseudoDist_self_nhds (g : SingularRiemannianMetric I n M) (x : M) :
    Tendsto (fun y ↦ g.pseudoDist x y) (𝓝 x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, C, hC, hbound⟩ := g.pseudoDist_le_of_chart_segment x
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually
      (Metric.ball_mem_nhds _ (lt_min hr (div_pos hε hC1))),
    extChartAt_source_mem_nhds (I := I) x] with y hy hy_src
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (g.pseudoDist_nonneg x y)]
  rw [dist_comm] at hy
  exact (hbound y hy_src (lt_of_lt_of_le hy (min_le_left _ _))).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt
      ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) hC1).trans_eq
        (mul_div_cancel₀ ε hC1.ne')))

section ConnectedManifold

private theorem pseudoDistSet_nonempty [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) (x y : M) : (g.pseudoDistSet x y).Nonempty := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_isPiecewiseContMDiffOn_of_connectedSpace I x y
  exact ⟨_, γ, hγ, h0, h1, rfl⟩

/-- Triangle inequality for the pseudodistance on a connected $C^1$ manifold. -/
theorem pseudoDist_triangle [ConnectedSpace M] (g : SingularRiemannianMetric I n M)
    (x y z : M) : g.pseudoDist x z ≤ g.pseudoDist x y + g.pseudoDist y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L₁, hL₁_mem, hL₁⟩ :=
    exists_lt_of_csInf_lt (g.pseudoDistSet_nonempty x y) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨L₂, hL₂_mem, hL₂⟩ :=
    exists_lt_of_csInf_lt (g.pseudoDistSet_nonempty y z) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨γ₁, hγ₁, h10, h11, hL₁_eq⟩ := hL₁_mem
  obtain ⟨γ₂, hγ₂, h20, h21, hL₂_eq⟩ := hL₂_mem
  rw [hL₁_eq] at hL₁
  rw [hL₂_eq] at hL₂
  have hjoin : γ₁ 1 = γ₂ 0 := h11.trans h20.symm
  have hle : g.pseudoDist x z ≤ g.pseudoLength (concatPath γ₁ γ₂) 0 1 :=
    g.pseudoDist_le_pseudoLength (isPiecewiseContMDiffOn_concatPath hγ₁ hγ₂ hjoin)
      (by simp [h10]) (by simp [h21])
  rw [g.pseudoLength_concatPath hγ₁ hγ₂ hjoin] at hle
  change _ < g.pseudoDist x y + _ at hL₁
  change _ < g.pseudoDist y z + _ at hL₂
  linarith

/-- Pullback of a singular Riemannian metric does not increase pseudodistance:
$d_g(f(x), f(y)) \le d_{f^* g}(x, y)$. -/
theorem le_pseudoDist_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace M]
    (g : SingularRiemannianMetric J n N) (f : M → N) (hf : ContMDiff I J (n + 1) f)
    (x y : M) : g.pseudoDist (f x) (f y) ≤ (g.pullback f hf).pseudoDist x y := by
  rw [pseudoDist_def (g := g.pullback f hf)]
  refine le_csInf ((g.pullback f hf).pseudoDistSet_nonempty x y) ?_
  rintro L ⟨γ, hγ, h0, h1, hL⟩
  rw [hL, g.pseudoLength_pullback f hf hγ]
  exact g.pseudoDist_le_pseudoLength
    (isPiecewiseContMDiffOn_comp_contMDiff hγ (hf.of_le (by simp)))
    (congrArg f h0) (congrArg f h1)

/-- Pulling back a singular Riemannian metric along a $C^{n+1}$ diffeomorphism preserves
pseudodistance: $d_{\Phi^* g}(x, y) = d_g(\Phi(x), \Phi(y))$. -/
theorem pseudoDist_pullback_eq_of_diffeomorph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace M]
    (g : SingularRiemannianMetric J n N) (Φ : M ≃ₘ^(n + 1)⟮I, J⟯ N) (x y : M) :
    (g.pullback Φ Φ.contMDiff).pseudoDist x y = g.pseudoDist (Φ x) (Φ y) := by
  have _ : ConnectedSpace N := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  refine le_antisymm ?_ (g.le_pseudoDist_pullback Φ Φ.contMDiff x y)
  have hle :=
    (g.pullback Φ Φ.contMDiff).le_pseudoDist_pullback Φ.symm Φ.symm.contMDiff (Φ x) (Φ y)
  have hcomp : (g.pullback Φ Φ.contMDiff).pullback Φ.symm Φ.symm.contMDiff = g := by
    rw [← g.pullback_comp Φ Φ.symm Φ.contMDiff Φ.symm.contMDiff]
    have hid : (Φ : M → N) ∘ (Φ.symm : N → M) = id := funext Φ.apply_symm_apply
    ext z v w
    rw [pullback_form]
    change g.form ((Φ ∘ Φ.symm) z) (mfderiv J J (Φ ∘ Φ.symm) z v)
      (mfderiv J J (Φ ∘ Φ.symm) z w) = g.form z v w
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, id_eq]
  simpa only [Φ.symm_apply_apply, hcomp] using hle

/-- Joint continuity of `(x, y) ↦ g.pseudoDist x y` in `M × M`'s product manifold topology. -/
theorem continuous_pseudoDist [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    Continuous (fun p : M × M ↦ g.pseudoDist p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod
    ((g.tendsto_pseudoDist_self_nhds x₀).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    ((g.tendsto_pseudoDist_self_nhds y₀).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))]
    with ⟨x, y⟩ ⟨hx', hy'⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (g.pseudoDist_nonneg _ _)] at hx' hy' ⊢
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 := g.pseudoDist_triangle x₀ x y
    have h2 := g.pseudoDist_triangle x₀ y y₀
    rw [g.pseudoDist_comm y y₀] at h2
    linarith
  · have h1 := g.pseudoDist_triangle x x₀ y₀
    have h2 := g.pseudoDist_triangle x y₀ y
    rw [g.pseudoDist_comm x x₀] at h1
    linarith

private theorem riemannianEDist_ne_top_of_contMDiff [ConnectedSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
     Manifold.riemannianEDist I x y) ≠ ⊤ := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  exact TauCeti.Manifold.riemannianEDist_ne_top I x y

/-- For a Riemannian metric `g`, the pseudodistance agrees with the real part of
`Manifold.riemannianEDist`. -/
theorem pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist [ConnectedSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    (ofRiemannianMetric g).pseudoDist x y =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
       Manifold.riemannianEDist I x y).toReal := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hfin := riemannianEDist_ne_top_of_contMDiff g x y
  have hpath_fin : ∀ {γ : ℝ → M} {a b : ℝ},
      TauCeti.Manifold.IsPiecewiseContMDiffOn I 1 γ a b → Manifold.pathELength I γ a b ≠ ⊤ := by
    intro γ a b hγ
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    refine ne_top_of_lt (lt_of_le_of_lt (c := ⊤) (setLIntegral_mono_ae' measurableSet_Icc
      (Filter.Eventually.of_forall fun t _ ↦ by
        change ‖mfderiv 𝓘(ℝ) I γ t 1‖ₑ ≤
          ENNReal.ofReal √(inner ℝ (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1))
        rw [← norm_eq_sqrt_real_inner, ofReal_norm]))
      (by have hfi : ∫⁻ t in Icc a b,
              ‖(ofRiemannianMetric g).seminorm (γ t) (mfderiv 𝓘(ℝ) I γ t 1)‖ₑ < ⊤ :=
            ((ofRiemannianMetric g).integrableOn_seminorm_of_isPiecewiseContMDiffOn hγ).2
          simp only [Real.eNorm_of_nonneg ((ofRiemannianMetric g).seminorm_nonneg _ _)] at hfi
          simp_rw [seminorm_def, ofRiemannianMetric_form] at hfi
          exact hfi))
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hpw := TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ
    exact (ENNReal.ofReal_le_ofReal
      (((ofRiemannianMetric g).pseudoDist_le_pseudoLength hpw h0 h1).trans_eq
        (pseudoLength_ofRiemannianMetric_eq_toReal_pathELength g hpw))).trans_eq
      (ENNReal.ofReal_toReal (hpath_fin hpw))
  · rw [pseudoDist_def]
    refine le_csInf ((ofRiemannianMetric g).pseudoDistSet_nonempty x y) ?_
    rintro L ⟨γ, hγ, h0, h1, hL⟩
    rw [hL, pseudoLength_ofRiemannianMetric_eq_toReal_pathELength g hγ]
    refine ENNReal.toReal_mono (hpath_fin hγ) ?_
    have hedist : (0 : ℝ) ≤ 0 → (1 : ℝ) ≤ 1 →
        Manifold.riemannianEDist I (γ 0) (γ 1) ≤ Manifold.pathELength I γ 0 1 :=
      hγ.induction_on (P := fun u v ↦ 0 ≤ u → v ≤ 1 →
        Manifold.riemannianEDist I (γ u) (γ v) ≤ Manifold.pathELength I γ u v)
        (fun _ _ huv hpiece _ _ ↦ Manifold.riemannianEDist_le_pathELength hpiece rfl rfl huv.le)
        fun u m v hum hmv ih₁ ih₂ hu hv ↦
          (Manifold.riemannianEDist_triangle (I := I) (y := γ m)).trans <| by
            rw [← Manifold.pathELength_add hum.le hmv.le]
            exact add_le_add (ih₁ hu (hmv.le.trans hv)) (ih₂ (hu.trans hum.le) hv)
    simpa [h0, h1] using hedist le_rfl le_rfl

/-- For a Riemannian metric `g` on a connected $T_3$ manifold, `pseudoDist x y = 0` holds if and
only if `x = y`. -/
theorem pseudoDist_ofRiemannianMetric_eq_zero_iff [T3Space M] [ConnectedSpace M]
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x y : M) :
    (ofRiemannianMetric g).pseudoDist x y = 0 ↔ x = y := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  rw [pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist g x y, ENNReal.toReal_eq_zero_iff]
  simp only [riemannianEDist_ne_top_of_contMDiff g x y, or_false]
  change edist x y = 0 ↔ x = y
  exact edist_eq_zero

/-! ### Pseudometric space structure, Kolmogorov metric quotient, and `SeparationQuotient` -/

/-- The pseudometric space structure $(M, d_g)$ induced by a singular Riemannian metric on a
connected $C^1$ manifold. Kept as an explicit definition rather than a global instance so it
never creates a `TopologicalSpace M` diamond with `M`'s ambient manifold topology. -/
@[instance_reducible]
def pseudoMetricSpace [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    PseudoMetricSpace M where
  dist := g.pseudoDist
  dist_self := g.pseudoDist_self
  dist_comm := g.pseudoDist_comm
  dist_triangle := g.pseudoDist_triangle

@[simp]
theorem pseudoMetricSpace_dist [ConnectedSpace M] (g : SingularRiemannianMetric I n M)
    (x y : M) : @dist M g.pseudoMetricSpace.toDist x y = g.pseudoDist x y := by
  rfl

/-- The metric-indistinguishability equivalence relation $x \sim_g y \iff d_g(x, y) = 0$. -/
def indistinguishableSetoid [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    Setoid M where
  r x y := g.pseudoDist x y = 0
  iseqv :=
    { refl := g.pseudoDist_self
      symm := fun h ↦ (g.pseudoDist_comm _ _).trans h
      trans := fun {x y z} hxy hyz ↦ le_antisymm
        ((g.pseudoDist_triangle x y z).trans_eq (by rw [hxy, hyz, add_zero]))
        (g.pseudoDist_nonneg x z) }

@[simp]
theorem indistinguishableSetoid_rel [ConnectedSpace M] (g : SingularRiemannianMetric I n M)
    (x y : M) : g.indistinguishableSetoid x y ↔ g.pseudoDist x y = 0 := by
  rfl

/-- The Kolmogorov metric quotient $M / {\sim_g}$ identifying points at zero pseudodistance. -/
@[expose]
def MetricQuotient [ConnectedSpace M] (g : SingularRiemannianMetric I n M) : Type _ :=
  Quotient g.indistinguishableSetoid

/-- The canonical projection $\pi_g : M \to M / {\sim_g}$ to the Kolmogorov metric quotient. -/
def metricQuotientMk [ConnectedSpace M] (g : SingularRiemannianMetric I n M) (x : M) :
    g.MetricQuotient :=
  Quotient.mk g.indistinguishableSetoid x

/-- Surjectivity of the canonical projection $\pi_g : M \to M / {\sim_g}$. -/
theorem surjective_metricQuotientMk [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    Function.Surjective g.metricQuotientMk :=
  Quotient.mk_surjective

/-- `MetricSpace` structure on the Kolmogorov metric quotient $M / {\sim_g}$. -/
instance instMetricSpaceMetricQuotient [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    MetricSpace g.MetricQuotient where
  dist := Quotient.lift₂ (s₁ := g.indistinguishableSetoid) (s₂ := g.indistinguishableSetoid)
    g.pseudoDist <| by
      intro x₁ y₁ x₂ y₂ hx hy
      have hx0 : g.pseudoDist x₁ x₂ = 0 := (g.indistinguishableSetoid_rel x₁ x₂).mp hx
      have hy0 : g.pseudoDist y₁ y₂ = 0 := (g.indistinguishableSetoid_rel y₁ y₂).mp hy
      have h1 := g.pseudoDist_triangle x₁ x₂ y₁
      have h2 := g.pseudoDist_triangle x₂ y₂ y₁
      have h3 := g.pseudoDist_triangle x₂ x₁ y₂
      have h4 := g.pseudoDist_triangle x₁ y₁ y₂
      rw [g.pseudoDist_comm y₂ y₁] at h2
      rw [g.pseudoDist_comm x₂ x₁] at h3
      linarith
  dist_self := Quotient.ind (s := g.indistinguishableSetoid) g.pseudoDist_self
  dist_comm := Quotient.ind₂ (s₁ := g.indistinguishableSetoid) (s₂ := g.indistinguishableSetoid)
    g.pseudoDist_comm
  dist_triangle := Quotient.ind₂ (s₁ := g.indistinguishableSetoid)
    (s₂ := g.indistinguishableSetoid) fun x y ↦
      Quotient.ind (s := g.indistinguishableSetoid) fun z ↦ g.pseudoDist_triangle x y z
  eq_of_dist_eq_zero := by
    intro p q
    refine Quotient.ind₂ (s₁ := g.indistinguishableSetoid) (s₂ := g.indistinguishableSetoid)
      (fun x y h ↦ ?_) p q
    exact Quotient.sound ((g.indistinguishableSetoid_rel x y).mpr h)

@[simp]
theorem dist_metricQuotientMk [ConnectedSpace M] (g : SingularRiemannianMetric I n M)
    (x y : M) : dist (g.metricQuotientMk x) (g.metricQuotientMk y) = g.pseudoDist x y := by
  rfl

@[simp]
theorem metricQuotientMk_eq_iff [ConnectedSpace M] (g : SingularRiemannianMetric I n M)
    (x y : M) : g.metricQuotientMk x = g.metricQuotientMk y ↔ g.pseudoDist x y = 0 := by
  exact (Quotient.eq (r := g.indistinguishableSetoid)).trans (g.indistinguishableSetoid_rel x y)

/-- Canonical isometric equivalence between Mathlib's `SeparationQuotient` of
$(M, g.\mathrm{pseudoMetricSpace})$ and `g.MetricQuotient`. -/
def separationQuotientIsometryEquiv [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    @IsometryEquiv
      (@SeparationQuotient M g.pseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      g.MetricQuotient
      (@SeparationQuotient.instMetricSpace M g.pseudoMetricSpace).toPseudoEMetricSpace
      inferInstance :=
  let Q := g.MetricQuotient
  let mkQ : M → Q := g.metricQuotientMk
  let s : Setoid M := g.indistinguishableSetoid
  have hmk_eq : ∀ x y : M,
      mkQ x = mkQ y ↔ @dist M g.pseudoMetricSpace.toDist x y = 0 := fun x y ↦ by
    rw [g.metricQuotientMk_eq_iff x y, g.pseudoMetricSpace_dist x y]
  have hs_eq : ∀ x y : M,
      s x y ↔ @dist M g.pseudoMetricSpace.toDist x y = 0 := fun x y ↦ by
    rw [g.indistinguishableSetoid_rel x y, g.pseudoMetricSpace_dist x y]
  have hdist_mk : ∀ x y : M,
      dist (mkQ x) (mkQ y) = @dist M g.pseudoMetricSpace.toDist x y := fun x y ↦ by
    rw [g.dist_metricQuotientMk x y, g.pseudoMetricSpace_dist x y]
  let pm : PseudoMetricSpace M := g.pseudoMetricSpace
  let tM : TopologicalSpace M := pm.toUniformSpace.toTopologicalSpace
  let msS : MetricSpace (@SeparationQuotient M tM) := @SeparationQuotient.instMetricSpace M pm
  @IsometryEquiv.mk (@SeparationQuotient M tM) Q msS.toPseudoEMetricSpace inferInstance
    { toFun := @SeparationQuotient.lift M Q tM mkQ fun x y hxy ↦
        (hmk_eq x y).mpr (@Inseparable.dist_eq_zero M pm x y hxy)
      invFun := Quotient.lift (s := s) (@SeparationQuotient.mk M tM) fun x y hxy ↦
        (@SeparationQuotient.mk_eq_mk M tM x y).mpr
          (@Metric.inseparable_iff M pm x y |>.mpr ((hs_eq x y).mp hxy))
      left_inv := (@SeparationQuotient.surjective_mk M tM).forall.mpr fun _ ↦ rfl
      right_inv := Quotient.ind (s := s) fun _ ↦ rfl }
    (@Isometry.of_dist_eq (@SeparationQuotient M tM) Q msS.toPseudoMetricSpace inferInstance _ <|
      (@SeparationQuotient.surjective_mk M tM).forall₂.mpr fun x y ↦
        (hdist_mk x y).trans (@SeparationQuotient.dist_mk M pm x y).symm)

@[simp]
theorem separationQuotientIsometryEquiv_mk [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) (x : M) :
    g.separationQuotientIsometryEquiv
      (@SeparationQuotient.mk M g.pseudoMetricSpace.toUniformSpace.toTopologicalSpace x) =
      g.metricQuotientMk x := by
  rfl

@[simp]
theorem separationQuotientIsometryEquiv_symm_mk [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) (x : M) :
    g.separationQuotientIsometryEquiv.symm (g.metricQuotientMk x) =
      @SeparationQuotient.mk M g.pseudoMetricSpace.toUniformSpace.toTopologicalSpace x := by
  rfl

/-- Continuity of $\pi_g : M \to M / {\sim_g}$ from `M`'s ambient manifold topology to
`g.MetricQuotient`'s metric topology. -/
theorem continuous_metricQuotientMk [ConnectedSpace M] (g : SingularRiemannianMetric I n M) :
    Continuous g.metricQuotientMk :=
  continuous_iff_continuousAt.mpr fun x₀ ↦ tendsto_iff_dist_tendsto_zero.mpr <| by
    simpa [dist_metricQuotientMk, g.pseudoDist_comm] using g.tendsto_pseudoDist_self_nhds x₀

/-- The Kolmogorov metric quotient of a connected manifold is connected. -/
instance instConnectedSpaceMetricQuotient [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) : ConnectedSpace g.MetricQuotient :=
  g.surjective_metricQuotientMk.connectedSpace g.continuous_metricQuotientMk

/-- The Kolmogorov metric quotient of a connected manifold is path-connected. -/
instance instPathConnectedSpaceMetricQuotient [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) : PathConnectedSpace g.MetricQuotient := by
  have _ : PathConnectedSpace M :=
    { nonempty := inferInstance
      joined x y := by
        obtain ⟨γ, hγ, h0, h1⟩ := exists_isPiecewiseContMDiffOn_of_connectedSpace I x y
        exact ⟨{ toFun := fun t ↦ γ t.val
                 continuous_toFun := hγ.continuousOn.comp_continuous continuous_subtypeVal
                   fun t ↦ t.property
                 source' := h0
                 target' := h1 }⟩ }
  exact g.surjective_metricQuotientMk.pathConnectedSpace g.continuous_metricQuotientMk

/-- If the ambient manifold `M` has a second-countable topology, then `g.MetricQuotient` is
second-countable. -/
instance instSecondCountableTopologyMetricQuotient [ConnectedSpace M]
    [SecondCountableTopology M] (g : SingularRiemannianMetric I n M) :
    SecondCountableTopology g.MetricQuotient := by
  have hsep : TopologicalSpace.SeparableSpace g.MetricQuotient := by
    obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense M
    exact ⟨g.metricQuotientMk '' s, hsc.image _,
      g.surjective_metricQuotientMk.denseRange.dense_image g.continuous_metricQuotientMk hsd⟩
  exact UniformSpace.secondCountable_of_separable g.MetricQuotient

/-- With respect to the pseudometric topology on `M` induced by `g.pseudoMetricSpace`, the
canonical projection `g.metricQuotientMk` is an open map onto `g.MetricQuotient`. -/
theorem isOpenMap_metricQuotientMk_pseudoMetric [ConnectedSpace M]
    (g : SingularRiemannianMetric I n M) :
    @IsOpenMap M g.MetricQuotient
      g.pseudoMetricSpace.toUniformSpace.toTopologicalSpace _ g.metricQuotientMk := by
  let Q := g.MetricQuotient
  let mkQ : M → Q := g.metricQuotientMk
  let eIso := g.separationQuotientIsometryEquiv
  have hfactor : mkQ =
      eIso ∘ @SeparationQuotient.mk M g.pseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    funext fun x ↦ (g.separationQuotientIsometryEquiv_mk x).symm
  let pm : PseudoMetricSpace M := g.pseudoMetricSpace
  let tM : TopologicalSpace M := pm.toUniformSpace.toTopologicalSpace
  let msS : MetricSpace (@SeparationQuotient M tM) := @SeparationQuotient.instMetricSpace M pm
  change @IsOpenMap M Q tM _ mkQ
  rw [hfactor]
  exact (@IsometryEquiv.toHomeomorph (@SeparationQuotient M tM) Q
    msS.toPseudoEMetricSpace inferInstance eIso).isOpenMap.comp
    (@SeparationQuotient.isOpenMap_mk M tM)

end ConnectedManifold

end PseudoDistance

/-! ### Concrete pseudodistance and Kolmogorov quotient benchmarks on $\mathbb{R}$ and
$\mathbb{R}^2$ -/

section Benchmarks

/-- On $\mathbb{R}$, `euclideanReal.pseudoDist x y` equals $|x - y|$. -/
theorem euclideanReal_pseudoDist_eq (x y : ℝ) :
    euclideanReal.pseudoDist x y = |x - y| := by
  let gR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun z : ℝ ↦ TangentSpace 𝓘(ℝ) z) :=
    (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
  have heq : euclideanReal = ofRiemannianMetric gR := by
    ext z
    have h1 : euclideanReal.form z (1 : ℝ) (1 : ℝ) = 1 * 1 := euclideanReal_form z 1 1
    have h2 : (ofRiemannianMetric gR).form z
        (1 : TangentSpace 𝓘(ℝ) z) (1 : TangentSpace 𝓘(ℝ) z) = 1 * 1 := by
      rw [ofRiemannianMetric_form, Bundle.ContMDiffRiemannianMetric.ofLE_inner]
      change inner ℝ (1 : ℝ) (1 : ℝ) = 1 * 1
      simp
    exact h1.trans h2.symm
  rw [heq, pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist]
  have htoR : gR.toRiemannianMetric = (riemannianMetricVectorSpace ℝ).toRiemannianMetric :=
    Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ le_top
  have hed : (let _ : RiemannianBundle (fun z : ℝ ↦ TangentSpace 𝓘(ℝ) z) := ⟨gR.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y) = Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y := by
    rw [htoR]
  rw [hed, ← IsRiemannianManifold.out x y, edist_dist, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- On $\mathbb{R} \times \mathbb{R}$, the degenerate pullback metric `fstPullbackMetric` has
pseudodistance $d(p, q) = |p_1 - q_1|$. -/
theorem fstPullbackMetric_pseudoDist_eq (p q : ℝ × ℝ) :
    fstPullbackMetric.pseudoDist p q = |p.1 - q.1| := by
  have hdef : fstPullbackMetric =
      euclideanReal.pullback Prod.fst (contMDiff_iff_contDiff.mpr contDiff_fst) := by
    ext z v w
    let vz : ℝ × ℝ := v
    let wz : ℝ × ℝ := w
    have h1 : fstPullbackMetric.form z v w = vz.1 * wz.1 := fstPullbackMetric_form z vz wz
    have h2 : (euclideanReal.pullback Prod.fst
        (contMDiff_iff_contDiff.mpr contDiff_fst)).form z v w = vz.1 * wz.1 := by
      rw [pullback_form, mfderiv_eq_fderiv, fderiv_fst]
      exact euclideanReal_form z.1 vz.1 wz.1
    exact h1.trans h2.symm
  refine le_antisymm ?_ ?_
  · let γ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
    have hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × ℝ) 1 γ 0 1 :=
      .of_contMDiffOn zero_lt_one (contMDiff_iff_contDiff.mpr <|
        (((contDiff_const.sub contDiff_id).mul contDiff_const).add
          (contDiff_id.mul contDiff_const)).prodMk
        (((contDiff_const.sub contDiff_id).mul contDiff_const).add
          (contDiff_id.mul contDiff_const))).contMDiffOn
    have h0 : γ 0 = p := by ext <;> simp [γ]
    have h1 : γ 1 = q := by ext <;> simp [γ]
    refine (fstPullbackMetric.pseudoDist_le_pseudoLength hγ h0 h1).trans_eq ?_
    rw [hdef,
      euclideanReal.pseudoLength_pullback Prod.fst (contMDiff_iff_contDiff.mpr contDiff_fst) hγ,
      pseudoLength_def]
    have hpt : ∀ t : ℝ, euclideanReal.seminorm ((Prod.fst ∘ γ) t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Prod.fst ∘ γ) t 1) = |p.1 - q.1| := fun t ↦ by
      have hd : HasDerivAt (Prod.fst ∘ γ) (q.1 - p.1) t := by
        have hfn : Prod.fst ∘ γ = fun s : ℝ ↦ (1 - s) * p.1 + s * q.1 := rfl
        rw [hfn]
        exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const p.1).add
          ((hasDerivAt_id t).mul_const q.1)).congr_deriv (by ring)
      rw [mfderiv_eq_fderiv]
      change euclideanReal.seminorm ((Prod.fst ∘ γ) t) (fderiv ℝ (Prod.fst ∘ γ) t 1) = |p.1 - q.1|
      rw [hd.hasFDerivAt.fderiv]
      change euclideanReal.seminorm ((Prod.fst ∘ γ) t) ((1 : ℝ) • (q.1 - p.1 : ℝ)) = |p.1 - q.1|
      rw [one_smul, euclideanReal_seminorm, abs_sub_comm]
    simp_rw [hpt]
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  · rw [hdef, ← euclideanReal_pseudoDist_eq p.1 q.1]
    exact euclideanReal.le_pseudoDist_pullback Prod.fst
      (contMDiff_iff_contDiff.mpr contDiff_fst) p q

/-- Two points in $\mathbb{R} \times \mathbb{R}$ map to the same class in
`fstPullbackMetric.MetricQuotient` if and only if their first coordinates agree. -/
theorem fstPullbackMetric_metricQuotientMk_eq_iff (p q : ℝ × ℝ) :
    fstPullbackMetric.metricQuotientMk p = fstPullbackMetric.metricQuotientMk q ↔ p.1 = q.1 := by
  rw [metricQuotientMk_eq_iff, fstPullbackMetric_pseudoDist_eq, abs_eq_zero, sub_eq_zero]

/-- Non-trivial fiber witness: `(0, 0)` and `(0, 1)` are distinct in $\mathbb{R} \times
\mathbb{R}$ yet collapse to the same point in `fstPullbackMetric.MetricQuotient`. -/
theorem fstPullbackMetric_metricQuotientMk_vertical_eq :
    ((0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (1 : ℝ)) ∧
      fstPullbackMetric.metricQuotientMk (0, 0) = fstPullbackMetric.metricQuotientMk (0, 1) := by
  refine ⟨fun h ↦ by have h2 := congrArg Prod.snd h; norm_num at h2, ?_⟩
  rw [fstPullbackMetric_metricQuotientMk_eq_iff]

/-- Non-trivial quotient separation witness: `(0, 0)` and `(1, 0)` project to distinct points in
`fstPullbackMetric.MetricQuotient`. -/
theorem fstPullbackMetric_metricQuotientMk_horizontal_ne :
    fstPullbackMetric.metricQuotientMk (0, 0) ≠ fstPullbackMetric.metricQuotientMk (1, 0) := by
  rw [Ne, fstPullbackMetric_metricQuotientMk_eq_iff]
  norm_num

end Benchmarks

end SingularRiemannianMetric

end Manifold
