module

public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.DualCurvature.Measure

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Variational Formulas, Weak Continuity, and Scaling for Dual Curvature Measures

This module bridges `PaperLib.Geometry.Convex.DualCurvature.Aleksandrov` and
`PaperLib.Geometry.Convex.DualCurvature.Measure` inside `namespace Convex`:

- **Group invariance of Wulff shapes**: `Convex.isGroupInvariantSet_wulffShape`,
  `Convex.isGroupInvariantSet_wulffPerturb`.
- **Integrated variational formulas**: `Convex.hasDerivAt_dualMixedVolume_wulffPerturb`,
  `Convex.hasDerivAt_dualMixedEntropy_wulffPerturb`.
- **Weak continuity**: `Convex.tendsto_integral_lpDualCurvatureMeasure_of_tendsto`,
  `Convex.tendsto_integral_dualCurvatureMeasure_of_tendsto`.
- **Special measure scaling & $G$-invariance**: `Convex.lpSurfaceAreaMeasure_smul`,
  `Convex.lpIntegralCurvatureMeasure_smul`, `Convex.lpIntegralCurvatureMeasure_zero_univ`,
  `Convex.dualQuermassMeasure_smul`, and $G$-invariance of dual curvature measures.
- **Witnesses**: variational, weak-continuity, and negative witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.isGroupInvariantSet_wulffShape`, `Convex.isGroupInvariantSet_wulffPerturb`
- `Convex.hasDerivAt_dualMixedVolume_wulffPerturb`,
  `Convex.hasDerivAt_dualMixedEntropy_wulffPerturb`
- `Convex.tendsto_integral_lpDualCurvatureMeasure_of_tendsto`,
  `Convex.tendsto_integral_dualCurvatureMeasure_of_tendsto`
- `Convex.lpSurfaceAreaMeasure_smul`, `Convex.lpIntegralCurvatureMeasure_smul`,
  `Convex.lpIntegralCurvatureMeasure_zero_univ`, `Convex.dualQuermassMeasure_smul`,
  `Convex.isGroupInvariantMeasure_dualCurvatureMeasure`,
  `Convex.isGroupInvariantMeasure_lpDualCurvatureMeasure`,
  `Convex.isGroupInvariantMeasure_lpSurfaceAreaMeasure`,
  `Convex.isGroupInvariantMeasure_lpIntegralCurvatureMeasure`,
  `Convex.isGroupInvariantMeasure_dualQuermassMeasure`
- `Convex.hasDerivAt_dualMixedVolume_wulffPerturb_closedBall_finTwo`,
  `Convex.hasDerivAt_dualMixedEntropy_wulffPerturb_closedBall_finTwo`,
  `Convex.tendsto_integral_lpDualCurvatureMeasure_closedBall_finTwo`,
  `Convex.not_differentiableAt_dualMixedVolume_wulffPerturb_singleton_finTwo`,
  `Convex.not_isGroupInvariantSet_shifted_closedBall_finTwo`
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u

private lemma isEmpty_sphere_of_not_nontrivial {E : Type*} [NormedAddCommGroup E]
    (hnt : ¬ Nontrivial E) : IsEmpty (sphere (0 : E) 1) :=
  ⟨fun u ↦ ne_zero_of_sphere u ((not_nontrivial_iff_subsingleton.mp hnt).elim u.val 0)⟩

private lemma zero_mem_interior_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {c : ℝ} (hc : 0 < c) :
    (0 : E) ∈ interior (c • K) ↔ (0 : E) ∈ interior K := by
  let hsmul : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have himg : c • K = hsmul '' K := by ext x; simp [hsmul, mem_smul_set]
  rw [himg, ← hsmul.image_interior K]
  refine ⟨fun ⟨x, hx, hx0⟩ ↦ ?_, fun h0 ↦ ⟨0, h0, smul_zero c⟩⟩
  have h0 : x = 0 := smul_right_injective E hc.ne' (by simpa [hsmul] using hx0)
  rwa [← h0]

private lemma innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (u : sphere (0 : E) 1) : 0 < K.innerSupportFun u.val := by
  obtain ⟨r, hr, hrK⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : r • u.val ∈ (K : Set E) := hrK <| by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, norm_sphere_one u, mul_one]
  calc 0 < r := hr
    _ = ⟪r • u.val, u.val⟫ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, norm_sphere_one u,
          mul_one, mul_one]
    _ ≤ K.innerSupportFun u.val := K.inner_le_innerSupportFun u.val hmem

private lemma continuous_div_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    Continuous (fun v : sphere (0 : E) 1 ↦ f v / K.innerSupportFun v.val) :=
  hf.div (continuous_innerSupportFun_sphere K) fun v ↦
    (innerSupportFun_pos_of_zero_mem_interior K h0 v).ne'

private lemma radialFun_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Set E} (hL : IsCompact L) (h0 : (0 : E) ∈ L) {R : ℝ}
    (hLR : L ⊆ closedBall (0 : E) R) (u : sphere (0 : E) 1) : radialFun L u.val ≤ R := by
  simpa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (radialFun_nonneg L _),
    norm_sphere_one u] using hLR (radialFun_smul_mem hL h0 (ne_zero_of_sphere u))

private lemma le_radialFun_of_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Set E} (hL : IsCompact L) {r : ℝ} (hr : 0 ≤ r)
    (hrL : closedBall (0 : E) r ⊆ L) (u : sphere (0 : E) 1) : r ≤ radialFun L u.val :=
  le_csSup (bddAbove_radialSet hL (ne_zero_of_sphere u)) ⟨hr, hrL <| by
    simp [norm_smul, Real.norm_of_nonneg hr, norm_sphere_one u]⟩

private lemma rpow_le_max_of_mem_Icc {r R x : ℝ} (hr : 0 < r) (hx : x ∈ Icc r R) (a : ℝ) :
    x ^ a ≤ max (r ^ a) (R ^ a) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (rpow_le_rpow (hr.le.trans hx.1) hx.2 ha).trans (le_max_right _ _)
  · exact (rpow_le_rpow_of_nonpos hr hx.1 ha.le).trans (le_max_left _ _)

private lemma abs_rpow_sub_rpow_le_of_mem_Icc {r R : ℝ} (hr : 0 < r) (q : ℝ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |y₁ ^ q - y₂ ^ q| ≤ (|q| * max (r ^ (q - 1)) (R ^ (q - 1))) * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hr hx.1).ne')).hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (rpow_pos_of_pos (lt_of_lt_of_le hr hx.1) (q - 1))]
      exact mul_le_mul_of_nonneg_left (rpow_le_max_of_mem_Icc hr hx (q - 1)) (abs_nonneg q))
    hy₂ hy₁

private lemma abs_log_sub_log_le_of_mem_Icc {r R : ℝ} (hr : 0 < r)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc r R) (hy₂ : y₂ ∈ Icc r R) :
    |Real.log y₁ - Real.log y₂| ≤ r⁻¹ * |y₁ - y₂| := by
  simpa [Real.norm_eq_abs] using (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦
      (Real.hasDerivAt_log (lt_of_lt_of_le hr hx.1).ne').hasDerivWithinAt)
    (fun (x : ℝ) (hx : x ∈ Icc r R) ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hr hx.1))]
      exact (inv_le_inv₀ (lt_of_lt_of_le hr hx.1) hr).mpr hx.1) hy₂ hy₁

private lemma exists_bound_sphere_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Q : Set E} (hQ : IsStarBody Q) (a : ℝ) :
    ∃ M ≥ 0, ∀ u : sphere (0 : E) 1, radialFun Q u.val ^ a ≤ M := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with hemp | hne
  · exact ⟨0, le_rfl, fun u ↦ hemp.elim u⟩
  · have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let ⟨u₀⟩ := hne
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, mem_univ u₀⟩
      (continuous_radialFun_rpow hQ a).continuousOn
    exact ⟨radialFun Q w.val ^ a, rpow_nonneg (radialFun_nonneg Q w.val) a, fun u ↦ hw (mem_univ u)⟩

private lemma inner_radialBoundaryMap_radialGaussMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (u : sphere (0 : E) 1) :
    ⟪radialBoundaryMap (K : Set E) u, (radialGaussMap K u).val⟫ =
      supportFun (K : Set E) (radialGaussMap K u).val := by
  have hnor := isOuterNormal_radialGaussMap K h0 u; rw [supportFun_eq_innerSupportFun]
  refine le_antisymm (K.inner_le_innerSupportFun _ hnor.mem) ?_
  obtain ⟨y, hy, hy_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (radialGaussMap K u).val
  rw [← hy_eq, real_inner_comm]; nth_rw 2 [real_inner_comm]; exact hnor.inner_le hy

private lemma inner_radialBoundaryMap_eq_supportFun_iff_radialGaussMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E)) {u : sphere (0 : E) 1}
    (hu : DifferentiableAt ℝ (radialExt (K : Set E)) u.val) (v : sphere (0 : E) 1) :
    ⟪radialBoundaryMap (K : Set E) u, v.val⟫ = supportFun (K : Set E) v.val ↔
      v = radialGaussMap K u := by
  have hfront : radialBoundaryMap (K : Set E) u ∈ frontier (K : Set E) :=
    range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u
  constructor
  · intro heq
    have hnor : K.IsOuterNormal (radialBoundaryMap (K : Set E) u) v.val := by
      rw [ConvexBody.isOuterNormal_iff]
      refine ⟨hfront, norm_sphere_one v, fun y hy ↦ ?_⟩
      rw [real_inner_comm]; nth_rw 2 [real_inner_comm]
      rw [heq, supportFun_eq_innerSupportFun]
      exact K.inner_le_innerSupportFun v.val hy
    exact (radialGaussMap_eq_of_isOuterNormal K h0 hu hnor).symm
  · rintro rfl; exact inner_radialBoundaryMap_radialGaussMap K h0 u

private lemma radialFun_wulffPerturb_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {f : sphere (0 : E) 1 → ℝ} {r R t : ℝ} (hr : 0 < r)
    (hW : IsOriginConvexBody (wulffPerturb K f t)) (hlo : closedBall 0 r ⊆ wulffPerturb K f t)
    (hhi : wulffPerturb K f t ⊆ closedBall 0 R) (u : sphere (0 : E) 1) :
    radialFun (wulffPerturb K f t) u.val ∈ Icc r R :=
  ⟨le_radialFun_of_closedBall_subset hW.isCompact hr.le hlo u,
    radialFun_le_of_subset_closedBall hW.isCompact hW.zero_mem hhi u⟩

/-! ### Section 1: Group invariance of Wulff shapes and Wulff perturbations -/

section GroupInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f : sphere (0 : E) 1 → ℝ` is $G$-invariant for a subgroup $G \le O(E)$, then its Wulff
shape `wulffShape f` is a $G$-invariant set. -/
theorem isGroupInvariantSet_wulffShape {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    {f : sphere (0 : E) 1 → ℝ} (hf : IsGroupInvariantSphereFun G f) :
    IsGroupInvariantSet G (wulffShape f) := by
  rw [isGroupInvariantSet_iff_mem_iff]
  intro g hg x; simp only [mem_wulffShape_iff]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hgu := h (toHomeomorphSphere g u)
    rwa [toHomeomorphSphere_apply, g.inner_map_map, hf.apply_eq hg u] at hgu
  · have hgu := h (toHomeomorphSphere g⁻¹ u); rw [toHomeomorphSphere_apply] at hgu
    calc ⟪g x, u.val⟫ = ⟪g x, g (g.symm u.val)⟫ := by rw [g.apply_symm_apply]
      _ = ⟪x, g.symm u.val⟫ := g.inner_map_map x (g.symm u.val)
      _ ≤ f (toHomeomorphSphere g⁻¹ u) := hgu
      _ = f u := hf.apply_eq (G.inv_mem hg) u

/-- If `K : Set E` and `f : sphere (0 : E) 1 → ℝ` are $G$-invariant for $G \le O(E)$, then
`wulffPerturb K f t` is $G$-invariant for every `t : ℝ`. -/
theorem isGroupInvariantSet_wulffPerturb {G : Subgroup (E ≃ₗᵢ[ℝ] E)} {K : Set E}
    (hK : IsGroupInvariantSet G K) {f : sphere (0 : E) 1 → ℝ}
    (hf : IsGroupInvariantSphereFun G f) (t : ℝ) :
    IsGroupInvariantSet G (wulffPerturb K f t) := by
  rw [wulffPerturb_def]
  refine isGroupInvariantSet_wulffShape fun g hg u ↦ ?_
  have hsupp : supportFun K (toHomeomorphSphere g u).val = supportFun K u.val := by
    nth_rw 1 [← hK.image_eq hg]
    rw [supportFun_def, supportFun_def, toHomeomorphSphere_apply]
    congr 1; ext r; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [g.inner_map_map] using hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, by simpa [g.inner_map_map] using hr⟩⟩
  rw [hsupp, hf.apply_eq hg u]

end GroupInvariance

/-! ### Section 2: Integrated variational formulas for dual mixed volume and entropy -/

section IntegratedVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **First Variational Formula for Dual Mixed Volume**: for a convex body $K$ with
$0 \in \mathrm{int}(K)$, a star body $Q$, a continuous $f : S_E \to \mathbb{R}$, and
$q \in \mathbb{R}$, writing $K_t = [h_K + t f]$,
$$\left.\frac{d}{dt}\right|_{t=0} \widetilde{V}_q(K_t, Q) =
  q \int_{S_E} \frac{f(v)}{h_K(v)}\,d\widetilde{C}_q(K, Q; v).$$ -/
theorem hasDerivAt_dualMixedVolume_wulffPerturb (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) (q : ℝ) :
    HasDerivAt (fun t ↦ dualMixedVolume q (wulffPerturb (K : Set E) f t) Q)
      (q * ∫ v, f v / K.innerSupportFun v.val ∂(dualCurvatureMeasure q K Q)) 0 := by
  by_cases hnt : Nontrivial E
  · have hK : IsOriginConvexBody (K : Set E) := (isOriginConvexBody_toConvexBody_iff K).mpr h0
    obtain ⟨δ₁, hδ₁, r, hr, R, _, hbounds⟩ := exists_bounds_wulffPerturb hK hf
    obtain ⟨C, _, δ₂, hδ₂, hlip⟩ := exists_lipschitz_two_radialFun_wulffPerturb hK hf
    let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨MQ, hMQ_nn, hMQ⟩ := exists_bound_sphere_rpow hQ ((Module.finrank ℝ E : ℝ) - q)
    let Lq := |q| * max (r ^ (q - 1)) (R ^ (q - 1)); let B := MQ * Lq * C
    let F : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦
      radialFun (wulffPerturb (K : Set E) f t) u.val ^ q *
        radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
    let F' : sphere (0 : E) 1 → ℝ := fun u ↦ q * radialFun (K : Set E) u.val ^ q *
      (f (radialGaussMap K u) / K.innerSupportFun (radialGaussMap K u).val) *
      radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q)
    have hIoo : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (F t) (volume : Measure E).toSphere :=
      Eventually.mono hIoo fun t ht ↦ ((continuous_radialFun_rpow (hbounds t
        ((abs_lt.mpr ht).trans_le (min_le_left _ _))).1.isStarBody q).mul
        (continuous_radialFun_rpow hQ _)).aestronglyMeasurable
    have hF_int : Integrable (F 0) (volume : Measure E).toSphere :=
      integrable_radialFun_rpow_mul (hbounds 0 (by simpa using hδ₁)).1.isStarBody hQ q
    have hg_cont := continuous_div_innerSupportFun K h0 hf
    have hF'_meas : AEStronglyMeasurable F' (volume : Measure E).toSphere :=
      (((continuous_const.mul (continuous_radialFun_rpow hK.isStarBody q)).aemeasurable.mul
        (hg_cont.measurable.comp_aemeasurable (aemeasurable_radialGaussMap K h0))).mul
        (continuous_radialFun_rpow hQ _).aemeasurable).aestronglyMeasurable
    have hF_lip : ∀ᵐ u ∂(volume : Measure E).toSphere,
        LipschitzOnWith (Real.nnabs B) (F · u) (Ioo (-δ) δ) := by
      refine ae_of_all _ fun u ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun t ht s hs ↦ ?_
      have hWt := hbounds t ((abs_lt.mpr ht).trans_le (min_le_left _ _))
      have hWs := hbounds s ((abs_lt.mpr hs).trans_le (min_le_left _ _))
      have hQ_nn : 0 ≤ radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q) :=
        rpow_nonneg (radialFun_nonneg Q _) _
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq]
      calc |F t u - F s u|
          = |radialFun (wulffPerturb (K : Set E) f t) u.val ^ q -
              radialFun (wulffPerturb (K : Set E) f s) u.val ^ q| *
              radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q) := by
            dsimp [F]; rw [← sub_mul, abs_mul, abs_of_nonneg hQ_nn]
        _ ≤ (Lq * |radialFun (wulffPerturb (K : Set E) f t) u.val -
              radialFun (wulffPerturb (K : Set E) f s) u.val|) * MQ := mul_le_mul
            (abs_rpow_sub_rpow_le_of_mem_Icc hr q
              (radialFun_wulffPerturb_mem_Icc hr hWt.1 hWt.2.1 hWt.2.2 u)
              (radialFun_wulffPerturb_mem_Icc hr hWs.1 hWs.2.1 hWs.2.2 u))
            (hMQ u) hQ_nn (by positivity)
        _ ≤ (Lq * (C * |t - s|)) * MQ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlip t s ((abs_lt.mpr ht).trans_le (min_le_right _ _))
              ((abs_lt.mpr hs).trans_le (min_le_right _ _)) u) (by positivity)) hMQ_nn
        _ = B * |t - s| := by dsimp [B]; ring
    have hF_diff : ∀ᵐ u ∂(volume : Measure E).toSphere, HasDerivAt (F · u) (F' u) 0 := by
      filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
      have hv₀ := inner_radialBoundaryMap_eq_supportFun_iff_radialGaussMap K h0 hu
      simpa only [F, F', supportFun_eq_innerSupportFun] using
        (hasDerivAt_rpow_radialFun_wulffPerturb hK hf hv₀ q).mul_const
          (radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hIoo hF_meas hF_int
      hF'_meas hF_lip (integrable_const B) hF_diff
    have hvol : HasDerivAt (fun t ↦ dualMixedVolume q (wulffPerturb (K : Set E) f t) Q)
        ((Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, F' u ∂(volume : Measure E).toSphere) 0 := by
      simpa only [dualMixedVolume_def, F] using hderiv.const_mul (Module.finrank ℝ E : ℝ)⁻¹
    refine hvol.congr_deriv ?_
    rw [integral_dualCurvatureMeasure q K h0 hQ hg_cont.aestronglyMeasurable,
      ← mul_assoc, mul_comm q (Module.finrank ℝ E : ℝ)⁻¹, mul_assoc, ← integral_const_mul q]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only [F']; ring
  · have := isEmpty_sphere_of_not_nontrivial hnt
    have hconst : (fun t ↦ dualMixedVolume q (wulffPerturb (K : Set E) f t) Q) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [dualMixedVolume_def, integral_of_isEmpty, mul_zero]
    rw [hconst, integral_of_isEmpty, mul_zero]; exact hasDerivAt_const 0 0

/-- **First Variational Formula for Dual Mixed Entropy**: for a convex body $K$ with
$0 \in \mathrm{int}(K)$, a star body $Q$, and a continuous $f : S_E \to \mathbb{R}$,
writing $K_t = [h_K + t f]$,
$$\left.\frac{d}{dt}\right|_{t=0} \widetilde{E}(K_t, Q) =
  \int_{S_E} \frac{f(v)}{h_K(v)}\,d\widetilde{C}_0(K, Q; v).$$ -/
theorem hasDerivAt_dualMixedEntropy_wulffPerturb (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {Q : Set E} (hQ : IsStarBody Q)
    {f : sphere (0 : E) 1 → ℝ} (hf : Continuous f) :
    HasDerivAt (fun t ↦ dualMixedEntropy (wulffPerturb (K : Set E) f t) Q)
      (∫ v, f v / K.innerSupportFun v.val ∂(dualCurvatureMeasure 0 K Q)) 0 := by
  by_cases hnt : Nontrivial E
  · have hK : IsOriginConvexBody (K : Set E) := (isOriginConvexBody_toConvexBody_iff K).mpr h0
    obtain ⟨δ₁, hδ₁, r, hr, R, _, hbounds⟩ := exists_bounds_wulffPerturb hK hf
    obtain ⟨C, _, δ₂, hδ₂, hlip⟩ := exists_lipschitz_two_radialFun_wulffPerturb hK hf
    let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨MQ, hMQ_nn, hMQ⟩ := exists_bound_sphere_rpow hQ (Module.finrank ℝ E : ℝ)
    let B := MQ * r⁻¹ * C
    let G : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦
      Real.log (radialFun (wulffPerturb (K : Set E) f t) u.val / radialFun Q u.val) *
        radialFun Q u.val ^ Module.finrank ℝ E
    let G' : sphere (0 : E) 1 → ℝ := fun u ↦
      (f (radialGaussMap K u) / K.innerSupportFun (radialGaussMap K u).val) *
        radialFun Q u.val ^ Module.finrank ℝ E
    have hIoo : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    have hG_cont : ∀ t : ℝ, |t| < δ₁ → Continuous (G t) := fun t ht ↦ by
      have hWt := (hbounds t ht).1
      exact ((hWt.isStarBody.continuous_radialFun.div hQ.continuous_radialFun fun u ↦
        (hQ.radialFun_pos (ne_zero_of_sphere u)).ne').log fun u ↦
        (div_pos (hWt.isStarBody.radialFun_pos (ne_zero_of_sphere u))
          (hQ.radialFun_pos (ne_zero_of_sphere u))).ne').mul (hQ.continuous_radialFun.pow _)
    have hG_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (G t) (volume : Measure E).toSphere :=
      Eventually.mono hIoo fun t ht ↦
        (hG_cont t ((abs_lt.mpr ht).trans_le (min_le_left _ _))).aestronglyMeasurable
    have hG_int : Integrable (G 0) (volume : Measure E).toSphere :=
      (hG_cont 0 (by simpa using hδ₁)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_cont := continuous_div_innerSupportFun K h0 hf
    have hG'_meas : AEStronglyMeasurable G' (volume : Measure E).toSphere :=
      ((hg_cont.measurable.comp_aemeasurable (aemeasurable_radialGaussMap K h0)).mul
        (hQ.continuous_radialFun.pow _).aemeasurable).aestronglyMeasurable
    have hG_lip : ∀ᵐ u ∂(volume : Measure E).toSphere,
        LipschitzOnWith (Real.nnabs B) (G · u) (Ioo (-δ) δ) := by
      refine ae_of_all _ fun u ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun t ht s hs ↦ ?_
      have hWt := hbounds t ((abs_lt.mpr ht).trans_le (min_le_left _ _))
      have hWs := hbounds s ((abs_lt.mpr hs).trans_le (min_le_left _ _))
      have hmem_t := radialFun_wulffPerturb_mem_Icc hr hWt.1 hWt.2.1 hWt.2.2 u
      have hmem_s := radialFun_wulffPerturb_mem_Icc hr hWs.1 hWs.2.1 hWs.2.2 u
      have hQ_pos : 0 < radialFun Q u.val := hQ.radialFun_pos (ne_zero_of_sphere u)
      have hQ_nn : 0 ≤ radialFun Q u.val ^ Module.finrank ℝ E := pow_nonneg hQ_pos.le _
      have hlog_eq : Real.log (radialFun (wulffPerturb (K : Set E) f t) u.val / radialFun Q u.val) -
          Real.log (radialFun (wulffPerturb (K : Set E) f s) u.val / radialFun Q u.val) =
          Real.log (radialFun (wulffPerturb (K : Set E) f t) u.val) -
            Real.log (radialFun (wulffPerturb (K : Set E) f s) u.val) := by
        rw [Real.log_div (lt_of_lt_of_le hr hmem_t.1).ne' hQ_pos.ne',
          Real.log_div (lt_of_lt_of_le hr hmem_s.1).ne' hQ_pos.ne']; ring
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq]
      calc |G t u - G s u|
          = |Real.log (radialFun (wulffPerturb (K : Set E) f t) u.val) -
              Real.log (radialFun (wulffPerturb (K : Set E) f s) u.val)| *
              radialFun Q u.val ^ Module.finrank ℝ E := by
            dsimp [G]; rw [← sub_mul, abs_mul, abs_of_nonneg hQ_nn, hlog_eq]
        _ ≤ (r⁻¹ * |radialFun (wulffPerturb (K : Set E) f t) u.val -
              radialFun (wulffPerturb (K : Set E) f s) u.val|) * MQ := mul_le_mul
            (abs_log_sub_log_le_of_mem_Icc hr hmem_t hmem_s)
            (by simpa [rpow_natCast] using hMQ u) hQ_nn (by positivity)
        _ ≤ (r⁻¹ * (C * |t - s|)) * MQ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlip t s ((abs_lt.mpr ht).trans_le (min_le_right _ _))
              ((abs_lt.mpr hs).trans_le (min_le_right _ _)) u) (inv_nonneg.mpr hr.le)) hMQ_nn
        _ = B * |t - s| := by dsimp [B]; ring
    have hG_diff : ∀ᵐ u ∂(volume : Measure E).toSphere, HasDerivAt (G · u) (G' u) 0 := by
      filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
      have hv₀ := inner_radialBoundaryMap_eq_supportFun_iff_radialGaussMap K h0 hu
      have hlog := ((hasDerivAt_log_radialFun_wulffPerturb hK hf hv₀).sub_const
        (Real.log (radialFun Q u.val))).mul_const (radialFun Q u.val ^ Module.finrank ℝ E)
      have hev : (fun t ↦ (Real.log (radialFun (wulffPerturb (K : Set E) f t) u.val) -
          Real.log (radialFun Q u.val)) * radialFun Q u.val ^ Module.finrank ℝ E) =ᶠ[𝓝 0]
          (G · u) := by
        filter_upwards [hIoo] with t ht
        have hWt := (hbounds t ((abs_lt.mpr ht).trans_le (min_le_left _ _))).1
        dsimp only [G]
        rw [Real.log_div (hWt.isStarBody.radialFun_pos (ne_zero_of_sphere u)).ne'
          (hQ.radialFun_pos (ne_zero_of_sphere u)).ne']
      simpa only [G', supportFun_eq_innerSupportFun] using hlog.congr_of_eventuallyEq hev.symm
    obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hIoo hG_meas hG_int
      hG'_meas hG_lip (integrable_const B) hG_diff
    have hent : HasDerivAt (fun t ↦ dualMixedEntropy (wulffPerturb (K : Set E) f t) Q)
        ((Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, G' u ∂(volume : Measure E).toSphere) 0 := by
      simpa only [dualMixedEntropy_def, G] using hderiv.const_mul (Module.finrank ℝ E : ℝ)⁻¹
    refine hent.congr_deriv ?_
    rw [integral_dualCurvatureMeasure 0 K h0 hQ hg_cont.aestronglyMeasurable]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [G']; rw [rpow_zero, one_mul, sub_zero, rpow_natCast]
  · have := isEmpty_sphere_of_not_nontrivial hnt
    have hconst : (fun t ↦ dualMixedEntropy (wulffPerturb (K : Set E) f t) Q) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [dualMixedEntropy_def, integral_of_isEmpty, mul_zero]
    rw [hconst, integral_of_isEmpty]; exact hasDerivAt_const 0 0

end IntegratedVariation

/-! ### Section 3: Weak continuity of $L_p$ dual curvature measures -/

section WeakContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tendsto_sphere_of_tendsto_supportFun_sub_inner {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) {u v₀ : sphere (0 : E) 1}
    (hv₀ : ∀ v : sphere (0 : E) 1, ⟪radialBoundaryMap (K : Set E) u, v.val⟫ =
      supportFun (K : Set E) v.val ↔ v = v₀) {v : ℕ → sphere (0 : E) 1}
    (htend : Tendsto (fun m ↦ supportFun (K : Set E) (v m).val -
      ⟪radialBoundaryMap (K : Set E) u, (v m).val⟫) atTop (𝓝 0)) : Tendsto v atTop (𝓝 v₀) := by
  have hK : IsOriginConvexBody (K : Set E) := (isOriginConvexBody_toConvexBody_iff K).mpr h0
  rw [Metric.tendsto_nhds]; intro ε hε
  let Φ : sphere (0 : E) 1 → ℝ := fun w ↦
    supportFun (K : Set E) w.val - ⟪radialBoundaryMap (K : Set E) u, w.val⟫
  have hΦ_cont : Continuous Φ := (continuous_supportFun_sphere K.nonempty K.isBounded).sub
    (continuous_const.inner continuous_subtypeVal)
  have hΦ_pos : ∀ w : sphere (0 : E) 1, w ≠ v₀ → 0 < Φ w := fun w hw ↦
    sub_pos.mpr (lt_of_le_of_ne (inner_le_supportFun K.isBounded
      (radialFun_smul_mem K.isCompact hK.zero_mem (ne_zero_of_sphere u)) w.val)
      fun heq ↦ hw ((hv₀ w).mp heq))
  rcases ({w : sphere (0 : E) 1 | ε ≤ dist w v₀}).eq_empty_or_nonempty with hemp | hne
  · exact Eventually.of_forall fun m ↦ lt_of_not_ge fun hge ↦
      by have hm : v m ∈ {w | ε ≤ dist w v₀} := hge; rw [hemp] at hm; exact notMem_empty _ hm
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.exists_isMinOn
        hne hΦ_cont.continuousOn
    have hw₀_ne : w₀ ≠ v₀ := fun h ↦ by subst h; exact not_lt_of_ge hw₀_mem (by simpa using hε)
    exact (htend.eventually (gt_mem_nhds (hΦ_pos w₀ hw₀_ne))).mono fun m hm ↦
      lt_of_not_ge fun hge ↦ not_lt_of_ge (hw₀_min hge) hm

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Weak Continuity of $L_p$ Dual Curvature Measures**: if $K_m \to K$ in `ConvexBody E`
with $0 \in \mathrm{int}(K)$, $Q$ is a star body, and $p, q \in \mathbb{R}$, then
$\widetilde{C}_{p, q}(K_m, Q; \cdot) \to \widetilde{C}_{p, q}(K, Q; \cdot)$ weakly; i.e.
$$\lim_{m \to \infty} \int_{S_E} \varphi(v)\,d\widetilde{C}_{p, q}(K_m, Q; v) =
  \int_{S_E} \varphi(v)\,d\widetilde{C}_{p, q}(K, Q; v)$$
for every continuous $\varphi : S_E \to \mathbb{R}$. -/
theorem tendsto_integral_lpDualCurvatureMeasure_of_tendsto
    {Kseq : ℕ → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq atTop (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E))
    {Q : Set E} (hQ : IsStarBody Q) (p q : ℝ) {φ : sphere (0 : E) 1 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun m ↦ ∫ v, φ v ∂(lpDualCurvatureMeasure p q (Kseq m) Q)) atTop
      (𝓝 (∫ v, φ v ∂(lpDualCurvatureMeasure p q K Q))) := by
  by_cases hnt : Nontrivial E
  · have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨r, hr, R, hR_ge, hev⟩ :=
      eventually_closedBall_subset_and_subset_closedBall_of_tendsto htend h0
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
    have hm0 : ∀ m ≥ M₀, (0 : E) ∈ interior (Kseq m : Set E) := fun m hm ↦
      interior_mono (hM₀ m hm).1 (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr))
    obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
    let u₀ : sphere (0 : E) 1 := ⟨‖x_ne‖⁻¹ • x_ne, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]⟩
    obtain ⟨wφ, _, hwφ⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, mem_univ u₀⟩ hφ.abs.continuousOn
    obtain ⟨MQ, _, hMQ⟩ := exists_bound_sphere_rpow hQ ((Module.finrank ℝ E : ℝ) - q)
    let B := |φ wφ| * max (r ^ (-p)) (R ^ (-p)) * (max (r ^ q) (R ^ q) * MQ)
    let F : ℕ → sphere (0 : E) 1 → ℝ := fun m u ↦ φ (radialGaussMap (Kseq m) u) *
      (Kseq m).innerSupportFun (radialGaussMap (Kseq m) u).val ^ (-p) *
      (radialFun (Kseq m : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
    let F₀ : sphere (0 : E) 1 → ℝ := fun u ↦ φ (radialGaussMap K u) *
      K.innerSupportFun (radialGaussMap K u).val ^ (-p) *
      (radialFun (K : Set E) u.val ^ q * radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q))
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F (n + M₀)) (volume : Measure E).toSphere :=
      fun n ↦ by
        have hmn := hm0 (n + M₀) (Nat.le_add_left M₀ n)
        have hKm := isStarBody_of_isCompact_convex (Kseq (n + M₀)).isCompact
          (Kseq (n + M₀)).convex hmn
        have hgm := aemeasurable_radialGaussMap (Kseq (n + M₀)) hmn
        have hsupp_cont : Continuous (fun v : sphere (0 : E) 1 ↦
            (Kseq (n + M₀)).innerSupportFun v.val ^ (-p)) :=
          (continuous_innerSupportFun_sphere (Kseq (n + M₀))).rpow_const fun v ↦
            Or.inl (innerSupportFun_pos_of_zero_mem_interior (Kseq (n + M₀)) hmn v).ne'
        exact ((((hφ.measurable.comp_aemeasurable hgm).mul
          (hsupp_cont.measurable.comp_aemeasurable hgm)).mul
          ((continuous_radialFun_rpow hKm q).mul
            (continuous_radialFun_rpow hQ _)).aemeasurable)).aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ u ∂(volume : Measure E).toSphere, ‖F (n + M₀) u‖ ≤ B :=
      fun n ↦ ae_of_all _ fun u ↦ by
        have hm_sub := hM₀ (n + M₀) (Nat.le_add_left M₀ n)
        have hmn := hm0 (n + M₀) (Nat.le_add_left M₀ n)
        have hsupp_lo : r ≤ (Kseq (n + M₀)).innerSupportFun
            (radialGaussMap (Kseq (n + M₀)) u).val := by
          rw [← supportFun_eq_innerSupportFun]
          simpa [norm_sphere_one] using le_supportFun_of_closedBall_subset
            (Kseq (n + M₀)).isBounded hr.le hm_sub.1 (radialGaussMap (Kseq (n + M₀)) u).val
        have hsupp_hi : (Kseq (n + M₀)).innerSupportFun
            (radialGaussMap (Kseq (n + M₀)) u).val ≤ R := by
          rw [← supportFun_eq_innerSupportFun]
          simpa [norm_sphere_one] using supportFun_le_of_subset_closedBall
            (Kseq (n + M₀)).nonempty (hr.le.trans hR_ge) hm_sub.2
            (radialGaussMap (Kseq (n + M₀)) u).val
        have hrad_mem : radialFun (Kseq (n + M₀) : Set E) u.val ∈ Icc r R :=
          ⟨le_radialFun_of_closedBall_subset (Kseq (n + M₀)).isCompact hr.le hm_sub.1 u,
            radialFun_le_of_subset_closedBall (Kseq (n + M₀)).isCompact (interior_subset hmn)
              hm_sub.2 u⟩
        have hp_nn : 0 ≤ (Kseq (n + M₀)).innerSupportFun
            (radialGaussMap (Kseq (n + M₀)) u).val ^ (-p) :=
          rpow_nonneg (innerSupportFun_pos_of_zero_mem_interior (Kseq (n + M₀)) hmn _).le _
        have hq_nn : 0 ≤ radialFun (Kseq (n + M₀) : Set E) u.val ^ q *
            radialFun Q u.val ^ ((Module.finrank ℝ E : ℝ) - q) :=
          mul_nonneg (rpow_nonneg (radialFun_nonneg _ _) _) (rpow_nonneg (radialFun_nonneg _ _) _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hq_nn]
        exact mul_le_mul (mul_le_mul (hwφ (mem_univ _))
            (rpow_le_max_of_mem_Icc hr ⟨hsupp_lo, hsupp_hi⟩ (-p)) hp_nn (abs_nonneg _))
          (mul_le_mul (rpow_le_max_of_mem_Icc hr hrad_mem q) (hMQ u)
            (rpow_nonneg (radialFun_nonneg _ _) _) (by positivity)) hq_nn (by positivity)
    have hrad_tend :=
      Metric.tendstoUniformly_iff.mp (tendstoUniformly_radialFun_of_tendsto htend h0)
    have hdist_tend : Tendsto (fun m ↦ dist (Kseq m) K) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp htend
    have hF_tend : ∀ᵐ u ∂(volume : Measure E).toSphere,
        Tendsto (fun n ↦ F (n + M₀) u) atTop (𝓝 (F₀ u)) := by
      filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K h0] with u hu
      have hv₀ := inner_radialBoundaryMap_eq_supportFun_iff_radialGaussMap K h0 hu
      have hrad_u : Tendsto (fun m ↦ radialFun (Kseq m : Set E) u.val) atTop
          (𝓝 (radialFun (K : Set E) u.val)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [hrad_tend ε hε] with m hm
        simpa [Real.dist_eq, abs_sub_comm] using hm u
      have hrgm_tend : Tendsto (fun m ↦ radialGaussMap (Kseq m) u) atTop
          (𝓝 (radialGaussMap K u)) := by
        refine tendsto_sphere_of_tendsto_supportFun_sub_inner h0 hv₀ ?_
        have h_rhs : Tendsto (fun m ↦ dist (Kseq m) K +
            |radialFun (Kseq m : Set E) u.val - radialFun (K : Set E) u.val|) atTop (𝓝 0) := by
          simpa using hdist_tend.add (tendsto_sub_nhds_zero_iff.mpr hrad_u).abs
        refine squeeze_zero_norm' ?_ h_rhs
        filter_upwards [eventually_ge_atTop M₀] with m hm
        have hsupp_m := inner_radialBoundaryMap_radialGaussMap (Kseq m) (hm0 m hm) u
        have hdiff_eq : supportFun (K : Set E) (radialGaussMap (Kseq m) u).val -
            ⟪radialBoundaryMap (K : Set E) u, (radialGaussMap (Kseq m) u).val⟫ =
            (supportFun (K : Set E) (radialGaussMap (Kseq m) u).val -
              supportFun (Kseq m : Set E) (radialGaussMap (Kseq m) u).val) +
            ⟪radialBoundaryMap (Kseq m : Set E) u - radialBoundaryMap (K : Set E) u,
              (radialGaussMap (Kseq m) u).val⟫ := by rw [← hsupp_m, inner_sub_left]; ring
        have h1 : |supportFun (K : Set E) (radialGaussMap (Kseq m) u).val -
            supportFun (Kseq m : Set E) (radialGaussMap (Kseq m) u).val| ≤ dist (Kseq m) K := by
          rw [abs_sub_comm]; exact abs_supportFun_sub_le_dist (Kseq m) K _
        have h2 : |⟪radialBoundaryMap (Kseq m : Set E) u - radialBoundaryMap (K : Set E) u,
            (radialGaussMap (Kseq m) u).val⟫| ≤
            |radialFun (Kseq m : Set E) u.val - radialFun (K : Set E) u.val| :=
          (abs_real_inner_le_norm _ _).trans_eq <| by
            rw [norm_sphere_one, mul_one, radialBoundaryMap_def, radialBoundaryMap_def,
              ← sub_smul, norm_smul, Real.norm_eq_abs, norm_sphere_one, mul_one]
        rw [Real.norm_eq_abs, hdiff_eq]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hrgm_s := hrgm_tend.comp (tendsto_add_atTop_nat M₀)
      have hrad_s := hrad_u.comp (tendsto_add_atTop_nat M₀)
      have hsupp_s : Tendsto (fun n ↦
          (Kseq (n + M₀)).innerSupportFun (radialGaussMap (Kseq (n + M₀)) u).val) atTop
          (𝓝 (K.innerSupportFun (radialGaussMap K u).val)) := by
        have hdiff_s : Tendsto (fun n ↦
            (Kseq (n + M₀)).innerSupportFun (radialGaussMap (Kseq (n + M₀)) u).val -
              K.innerSupportFun (radialGaussMap (Kseq (n + M₀)) u).val) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
            (hdist_tend.comp (tendsto_add_atTop_nat M₀))
          rw [Real.norm_eq_abs, ← supportFun_eq_innerSupportFun, ← supportFun_eq_innerSupportFun]
          exact abs_supportFun_sub_le_dist (Kseq (n + M₀)) K _
        simpa using hdiff_s.add (((continuous_innerSupportFun_sphere K).tendsto _).comp hrgm_s)
      have hK_star := isStarBody_of_isCompact_convex K.isCompact K.convex h0
      exact (((hφ.tendsto _).comp hrgm_s).mul (hsupp_s.rpow_const
        (Or.inl (innerSupportFun_pos_of_zero_mem_interior K h0 _).ne'))).mul
        ((hrad_s.rpow_const (Or.inl (hK_star.radialFun_pos (ne_zero_of_sphere u)).ne')).mul
          tendsto_const_nhds)
    have htend_shift := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas
      (integrable_const B) hF_bound hF_tend
    have htend_int : Tendsto (fun m ↦ (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u, F m u ∂(volume : Measure E).toSphere) atTop
        (𝓝 ((Module.finrank ℝ E : ℝ)⁻¹ * ∫ u, F₀ u ∂(volume : Measure E).toSphere)) :=
      (tendsto_add_atTop_iff_nat M₀).mp (htend_shift.const_mul _)
    rw [integral_lpDualCurvatureMeasure p q K h0 hQ hφ.aestronglyMeasurable]
    refine htend_int.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    exact (integral_lpDualCurvatureMeasure p q (Kseq m) (hm0 m hm) hQ
      hφ.aestronglyMeasurable).symm
  · have := isEmpty_sphere_of_not_nontrivial hnt; simp [integral_of_isEmpty]

/-- **Weak Continuity of Dual Curvature Measures**: if $K_m \to K$ in `ConvexBody E` with
$0 \in \mathrm{int}(K)$, $Q$ is a star body, and $q \in \mathbb{R}$, then
$\widetilde{C}_q(K_m, Q; \cdot) \to \widetilde{C}_q(K, Q; \cdot)$ weakly. -/
theorem tendsto_integral_dualCurvatureMeasure_of_tendsto
    {Kseq : ℕ → ConvexBody E} {K : ConvexBody E}
    (htend : Tendsto Kseq atTop (𝓝 K)) (h0 : (0 : E) ∈ interior (K : Set E))
    {Q : Set E} (hQ : IsStarBody Q) (q : ℝ) {φ : sphere (0 : E) 1 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun m ↦ ∫ v, φ v ∂(dualCurvatureMeasure q (Kseq m) Q)) atTop
      (𝓝 (∫ v, φ v ∂(dualCurvatureMeasure q K Q))) := by
  simpa only [lpDualCurvatureMeasure_zero_left] using
    tendsto_integral_lpDualCurvatureMeasure_of_tendsto htend h0 hQ 0 q hφ

end WeakContinuity

/-! ### Section 4: Special measure scaling, total mass, and $G$-invariance -/

section SpecialMeasures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Positive scaling of the $L_p$ surface area measure:
$S_p(c K, \cdot) = c^{\dim E - p}\,S_p(K, \cdot)$ for $c > 0$. -/
theorem lpSurfaceAreaMeasure_smul (p : ℝ) (K : ConvexBody E) {c : ℝ} (hc : 0 < c) :
    lpSurfaceAreaMeasure p (c • K) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) - p)) • lpSurfaceAreaMeasure p K := by
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · rw [lpSurfaceAreaMeasure_def, lpSurfaceAreaMeasure_def,
      lpDualCurvatureMeasure_smul_left p (Module.finrank ℝ E : ℝ) K h0 _ hc, smul_comm]
  · have hc0 : (0 : E) ∉ interior ((c • K : ConvexBody E) : Set E) := by
      rwa [ConvexBody.coe_smul, zero_mem_interior_smul hc]
    simp [lpSurfaceAreaMeasure_def, lpDualCurvatureMeasure_def,
      dualCurvatureMeasure_of_notMem _ (c • K) hc0,
      dualCurvatureMeasure_of_notMem _ K h0]

/-- Positive scaling of the $L_p$ integral curvature measure:
$J_p(c K, \cdot) = c^p\,J_p(K, \cdot)$ for $c > 0$ and $0 \in \mathrm{int}(K)$. -/
theorem lpIntegralCurvatureMeasure_smul (p : ℝ) (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) {c : ℝ} (hc : 0 < c)
    (hc0 : (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E)) :
    lpIntegralCurvatureMeasure p (c • K) hc0 =
      ENNReal.ofReal (c ^ p) • lpIntegralCurvatureMeasure p K h0 := by
  have hpolar : (c • K).polarBody hc0 = c⁻¹ • K.polarBody h0 := ConvexBody.ext <| by
    rw [ConvexBody.coe_polarBody, ConvexBody.coe_smul, ConvexBody.coe_smul,
      ConvexBody.coe_polarBody, InnerProductSpace.oneSidedPolar_smul hc (K : Set E)]
  have hpow : (c⁻¹) ^ ((0 : ℝ) - p) = c ^ p := by
    rw [zero_sub, inv_rpow hc.le (-p), rpow_neg hc.le p, inv_inv]
  rw [lpIntegralCurvatureMeasure_def, lpIntegralCurvatureMeasure_def, hpolar,
    lpDualCurvatureMeasure_smul_left p 0 (K.polarBody h0) (K.zero_mem_interior_polarBody h0)
      (closedBall (0 : E) 1) (inv_pos.mpr hc), hpow, smul_comm]

/-- Total mass of the $L_0$ integral curvature measure:
$J_0(K, S_E) = (\dim E)\,\mathrm{vol}(\overline{B}(0, 1))$. -/
theorem lpIntegralCurvatureMeasure_zero_univ (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    (lpIntegralCurvatureMeasure 0 K h0).real univ =
      (Module.finrank ℝ E : ℝ) * volume.real (closedBall (0 : E) 1) := by
  by_cases hnt : Nontrivial E
  · rw [lpIntegralCurvatureMeasure_def, lpDualCurvatureMeasure_zero_left, Measure.real,
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def,
      dualCurvatureMeasure_zero_univ (K.polarBody h0) (K.zero_mem_interior_polarBody h0)
        (isStarBody_closedBall zero_lt_one)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hrank : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    simp [lpIntegralCurvatureMeasure_def, hrank, Measure.real]

/-- Positive scaling of the $q$-th dual quermass measure:
$\widetilde{C}_q(c K, \cdot) = c^q\,\widetilde{C}_q(K, \cdot)$ for $c > 0$. -/
theorem dualQuermassMeasure_smul (q : ℝ) (K : ConvexBody E) {c : ℝ} (hc : 0 < c) :
    dualQuermassMeasure q (c • K) = ENNReal.ofReal (c ^ q) • dualQuermassMeasure q K := by
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · rw [dualQuermassMeasure_def, dualQuermassMeasure_def,
      lpDualCurvatureMeasure_smul_left 0 q K h0 _ hc, sub_zero]
  · have hc0 : (0 : E) ∉ interior ((c • K : ConvexBody E) : Set E) := by
      rwa [ConvexBody.coe_smul, zero_mem_interior_smul hc]
    simp [dualQuermassMeasure_def, lpDualCurvatureMeasure_def,
      dualCurvatureMeasure_of_notMem _ (c • K) hc0,
      dualCurvatureMeasure_of_notMem _ K h0]

/-- If `K` and `Q` are $G$-invariant for $G \le O(E)$, then `lpDualCurvatureMeasure p q K Q` is
$G$-invariant on the unit sphere. -/
theorem isGroupInvariantMeasure_lpDualCurvatureMeasure {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (p q : ℝ) (K : ConvexBody E) (hK : IsGroupInvariantSet G (K : Set E)) {Q : Set E}
    (hQ : IsGroupInvariantSet G Q) :
    IsGroupInvariantMeasure G (lpDualCurvatureMeasure p q K Q) := by
  by_cases h0 : (0 : E) ∈ interior (K : Set E)
  · intro g hg
    have hKg : K.map g.toContinuousLinearMap = K :=
      ConvexBody.ext (by rw [ConvexBody.coe_map]; exact hK.image_eq hg)
    rw [← lpDualCurvatureMeasure_map_linearIsometryEquiv p q K h0 Q g, hKg, hQ.image_eq hg]
  · rw [lpDualCurvatureMeasure_def, dualCurvatureMeasure_of_notMem q K h0,
      withDensity_zero_left]
    exact isGroupInvariantMeasure_zero G

/-- If `K` and `Q` are $G$-invariant for $G \le O(E)$, then `dualCurvatureMeasure q K Q` is
$G$-invariant on the unit sphere. -/
theorem isGroupInvariantMeasure_dualCurvatureMeasure {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (q : ℝ) (K : ConvexBody E) (hK : IsGroupInvariantSet G (K : Set E)) {Q : Set E}
    (hQ : IsGroupInvariantSet G Q) : IsGroupInvariantMeasure G (dualCurvatureMeasure q K Q) := by
  simpa only [lpDualCurvatureMeasure_zero_left] using
    isGroupInvariantMeasure_lpDualCurvatureMeasure 0 q K hK hQ

/-- If `K` is $G$-invariant for $G \le O(E)$, then `lpSurfaceAreaMeasure p K` is $G$-invariant. -/
theorem isGroupInvariantMeasure_lpSurfaceAreaMeasure {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (p : ℝ) (K : ConvexBody E) (hK : IsGroupInvariantSet G (K : Set E)) :
    IsGroupInvariantMeasure G (lpSurfaceAreaMeasure p K) := fun g hg ↦ by
  rw [lpSurfaceAreaMeasure_def,
    Measure.map_smul _ (measurable_toHomeomorphSphere g).aemeasurable,
    (isGroupInvariantMeasure_lpDualCurvatureMeasure p (Module.finrank ℝ E : ℝ) K hK
      (isGroupInvariantSet_closedBall_zero G 1)).map_eq hg]

/-- If `K` is $G$-invariant with $0 \in \mathrm{int}(K)$, then `lpIntegralCurvatureMeasure p K h0`
is $G$-invariant. -/
theorem isGroupInvariantMeasure_lpIntegralCurvatureMeasure {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (p : ℝ) (K : ConvexBody E) (hK : IsGroupInvariantSet G (K : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    IsGroupInvariantMeasure G (lpIntegralCurvatureMeasure p K h0) := by
  have hpolar : IsGroupInvariantSet G (K.polarBody h0 : Set E) := fun g hg ↦ by
    rw [ConvexBody.coe_polarBody, ← InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv,
      hK.image_eq hg]
  intro g hg
  rw [lpIntegralCurvatureMeasure_def,
    Measure.map_smul _ (measurable_toHomeomorphSphere g).aemeasurable,
    (isGroupInvariantMeasure_lpDualCurvatureMeasure p 0 (K.polarBody h0) hpolar
      (isGroupInvariantSet_closedBall_zero G 1)).map_eq hg]

/-- If `K` is $G$-invariant for $G \le O(E)$, then `dualQuermassMeasure q K` is $G$-invariant. -/
theorem isGroupInvariantMeasure_dualQuermassMeasure {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (q : ℝ) (K : ConvexBody E) (hK : IsGroupInvariantSet G (K : Set E)) :
    IsGroupInvariantMeasure G (dualQuermassMeasure q K) :=
  isGroupInvariantMeasure_lpDualCurvatureMeasure 0 q K hK (isGroupInvariantSet_closedBall_zero G 1)

end SpecialMeasures

/-! ### Section 5: Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma integral_inv_innerSupportFun_closedBall_finTwo (q : ℝ) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
    ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (K.innerSupportFun v.val)⁻¹
      ∂(dualCurvatureMeasure q K (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro K
  have hsupp : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, K.innerSupportFun v.val = 1 :=
    fun v ↦ by
      rw [← supportFun_eq_innerSupportFun, ConvexBody.coe_closedBall,
        supportFun_closedBall zero_le_one v.val, norm_sphere_one v, mul_one]
  rw [show (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (K.innerSupportFun v.val)⁻¹) =
      fun _ ↦ (1 : ℝ) from funext fun v ↦ by rw [hsupp v, inv_one],
    integral_const, smul_eq_mul, mul_one,
    dualCurvatureMeasure_closedBall_finTwo_univ zero_lt_one zero_le_one q]
  norm_num

/-- Variational witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `closedBall 0 1` by the constant
function `1` gives derivative `q * volume.real (closedBall 0 1)` for `dualMixedVolume q · B`. -/
theorem hasDerivAt_dualMixedVolume_wulffPerturb_closedBall_finTwo (q : ℝ) :
    HasDerivAt (fun t ↦ dualMixedVolume q
        (wulffPerturb (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)) t)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (q * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 0 := by
  simpa [one_div, integral_inv_innerSupportFun_closedBall_finTwo q] using
    hasDerivAt_dualMixedVolume_wulffPerturb (ConvexBody.closedBall 0 1 zero_le_one)
      (ConvexBody.zero_mem_interior_closedBall zero_lt_one) (isStarBody_closedBall zero_lt_one)
      (continuous_const : Continuous (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ))) q

/-- Entropy variational witness on `EuclideanSpace ℝ (Fin 2)`: perturbing `closedBall 0 1` by
the constant function `1` gives derivative `volume.real (closedBall 0 1)` for
`dualMixedEntropy · B`. -/
theorem hasDerivAt_dualMixedEntropy_wulffPerturb_closedBall_finTwo :
    HasDerivAt (fun t ↦ dualMixedEntropy
        (wulffPerturb (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)) t)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 0 := by
  simpa [one_div, integral_inv_innerSupportFun_closedBall_finTwo 0] using
    hasDerivAt_dualMixedEntropy_wulffPerturb (ConvexBody.closedBall 0 1 zero_le_one)
      (ConvexBody.zero_mem_interior_closedBall zero_lt_one) (isStarBody_closedBall zero_lt_one)
      (continuous_const : Continuous (fun _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (1 : ℝ)))

/-- Weak-continuity witness on `EuclideanSpace ℝ (Fin 2)`: `(1 + 1 / (m + 1)) • closedBall 0 1`
converges to `closedBall 0 1`, so its `lpDualCurvatureMeasure` integrals converge weakly for every
continuous test function `φ`. -/
theorem tendsto_integral_lpDualCurvatureMeasure_closedBall_finTwo (p q : ℝ)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hφ : Continuous φ) :
    let K₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
    Tendsto (fun m : ℕ ↦ ∫ v, φ v ∂(lpDualCurvatureMeasure p q
        ((1 + (m + 1 : ℝ)⁻¹) • K₀) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)))
      atTop (𝓝 (∫ v, φ v ∂(lpDualCurvatureMeasure p q K₀
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)))) := by
  let K₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
  have hc_tend : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m + 1 : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa [one_div] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) _ _)
  have htend : Tendsto (fun m : ℕ ↦ (1 + (m + 1 : ℝ)⁻¹) • K₀) atTop (𝓝 K₀) := by
    simpa using hc_tend.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ K₀) atTop (𝓝 K₀))
  exact tendsto_integral_lpDualCurvatureMeasure_of_tendsto htend
    (ConvexBody.zero_mem_interior_closedBall zero_lt_one) (isStarBody_closedBall zero_lt_one) p q hφ

/-- Negative variational witness on `EuclideanSpace ℝ (Fin 2)`: when $0 \notin \mathrm{int}(K)$
(taking $K = \{0\}$), `t ↦ dualMixedVolume 1 (wulffPerturb {0} 1 t) B` vanishes for `t < 0` and
equals `t * volume.real B` for `t ≥ 0`, hence is not differentiable at `t = 0`. -/
theorem not_differentiableAt_dualMixedVolume_wulffPerturb_singleton_finTwo :
    ¬ DifferentiableAt ℝ (fun t ↦ dualMixedVolume 1
      (wulffPerturb {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ ↦ (1 : ℝ)) t)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 0 := by
  intro hd
  let g : ℝ → ℝ := fun t ↦ dualMixedVolume 1
    (wulffPerturb {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ ↦ (1 : ℝ)) t)
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hsupp0 : ∀ v : EuclideanSpace ℝ (Fin 2),
      supportFun {(0 : EuclideanSpace ℝ (Fin 2))} v = 0 := fun v ↦ by simp [supportFun_def]
  have hunit : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx0 ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hneg : ∀ t < (0 : ℝ),
      wulffPerturb {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ ↦ (1 : ℝ)) t = ∅ := fun t ht ↦ by
    ext x
    simp only [mem_wulffPerturb_iff, hsupp0, zero_add, mul_one, mem_empty_iff_false, iff_false]
    intro h
    by_cases hx0 : x = 0
    · have := h ⟨EuclideanSpace.single 0 1, by simp⟩; simp [hx0] at this; linarith
    · have hle := h ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (hunit x hx0)⟩
      change ⟪x, ‖x‖⁻¹ • x⟫ ≤ t at hle
      rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), one_mul] at hle
      linarith [norm_nonneg x]
  have hpos : ∀ t : ℝ, 0 ≤ t →
      wulffPerturb {(0 : EuclideanSpace ℝ (Fin 2))} (fun _ ↦ (1 : ℝ)) t = closedBall 0 t :=
    fun t ht ↦ by
      ext x; rw [mem_wulffPerturb_iff, mem_closedBall_zero_iff]
      simp only [hsupp0, zero_add, mul_one]
      refine ⟨fun h ↦ ?_, fun hx v ↦ (real_inner_le_norm x v.val).trans <|
        by simpa [norm_sphere_one v] using hx⟩
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using ht
      · have hxv := h ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (hunit x hx0)⟩
        rwa [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), one_mul] at hxv
  have hg0 : g 0 = 0 := by
    change dualMixedVolume 1 _ _ = 0
    rw [hpos 0 le_rfl, dualMixedVolume_closedBall 1 le_rfl zero_le_one]; simp
  have hsl_neg : Tendsto (slope g 0) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
      rw [slope_def_field, hg0]; dsimp only [g]
      rw [sub_zero, sub_zero, hneg t ht, dualMixedVolume_empty_left one_ne_zero, zero_div]
  have hsl_pos : Tendsto (slope g 0) (𝓝[>] 0)
      (𝓝 (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      rw [slope_def_field, hg0]; dsimp only [g]
      rw [sub_zero, sub_zero, hpos t ht.le, dualMixedVolume_closedBall 1 ht.le zero_le_one,
        finrank_euclideanSpace_fin, rpow_one, one_rpow, mul_one, mul_div_cancel_left₀ _ ht.ne']
  have hsl_0 := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hc0 : deriv g 0 = 0 := tendsto_nhds_unique
    (hsl_0.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)) hsl_neg
  have hc1 : deriv g 0 = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    tendsto_nhds_unique (hsl_0.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)) hsl_pos
  have hvol_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_ball.measure_pos _ (nonempty_ball.mpr zero_lt_one))
        (measure_mono ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
  linarith

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `closedBall (single 0 2) 1` is not invariant
under the full orthogonal group `⊤`. -/
theorem not_isGroupInvariantSet_shifted_closedBall_finTwo :
    ¬ IsGroupInvariantSet (⊤ : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 2)))
      (closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1) := by
  intro hinv
  let g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearIsometryEquiv.neg ℝ
  have hmem : g (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) ∈
      closedBall (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) 1 :=
    hinv.apply_mem (Subgroup.mem_top g) (mem_closedBall_self zero_le_one)
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hsub : g (EuclideanSpace.single (0 : Fin 2) (2 : ℝ)) -
      EuclideanSpace.single (0 : Fin 2) (2 : ℝ) =
      (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (2 : ℝ) := by
    simp [g, sub_eq_add_neg, two_smul]
  rw [hsub, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg, PiLp.norm_single] at hmem
  norm_num at hmem

end Witnesses

end Convex

end
