/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion

/-!
# Smooth Lipschitz Cutoff Functions on Geodesic Balls

Constructs compactly supported $C^\infty$ cutoff functions on geodesic balls $B(z, r) \subset
B(z, R)$ of arbitrary complete boundaryless smooth Riemannian manifolds $(M, g)$ (without curvature
hypotheses), equal to $1$ on $B(z, r)$, supported in $B(z, R)$, and satisfying the quantitative
gradient bound $\|\nabla \varphi\| \le 5 / (R - r)$ for any $r < R$.

## Main declarations

- `TauCeti.Manifold.exists_smooth_cutoff_ball`:
  existence of compactly supported $C^\infty$ cutoffs on geodesic balls $B(z, r) \subset B(z, R)$
  ($r < R$) with $|\nabla \varphi| \le 5 / (R - r)$ on any complete boundaryless smooth Riemannian
  manifold.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff Convolution InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

section SmoothCutoffBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Smooth Lipschitz cutoff on geodesic balls**: on any complete boundaryless smooth Riemannian
manifold `(M, g)` (without curvature hypotheses), for every `z : M` and `r < R`, there exists a
compactly supported `C^∞` function `φ : M → ℝ` supported in `B(z, R)` taking values in `[0, 1]`,
identically `1` on `B(z, r)`, and satisfying `‖mgradient I φ x‖ ≤ 5 / (R - r)` everywhere. -/
theorem exists_smooth_cutoff_ball (z : M) {r R : ℝ} (hrR : r < R) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball z R ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ Metric.ball z r, φ x = 1) ∧
      (∀ x, ‖mgradient I φ x‖ ≤ 5 / (R - r)) := by
  classical
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
  set D : ℝ := R - r; set d₀ : ℝ := D / 10; set Δ : ℝ := D - 2 * d₀
  have hD : 0 < D := sub_pos.mpr hrR; have hd₀ : 0 < d₀ := by positivity
  have hΔ_eq : Δ = 4 / 5 * D := by dsimp [Δ, d₀]; ring
  have hΔ : 0 < Δ := by linarith
  let f₀ : M → ℝ := fun x ↦ max 0 (min 1 ((R - d₀ - dist z x) / Δ))
  have hf₀_cont : Continuous f₀ := by fun_prop
  have hf₀_bounds : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hf₀_one : ∀ x, dist z x ≤ r + d₀ → f₀ x = 1 := fun x hx ↦ by
    have h1 : 1 ≤ (R - d₀ - dist z x) / Δ := (one_le_div hΔ).mpr (by dsimp [Δ, D] at *; linarith)
    simp [f₀, min_eq_left h1]
  have hf₀_zero : ∀ x, R - d₀ ≤ dist z x → f₀ x = 0 := fun x hx ↦
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le))
  have hf₀_lip : ∀ x y, |f₀ x - f₀ y| ≤ Δ⁻¹ * dist x y := fun x y ↦ by
    have h1 := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
      (min 1 ((R - d₀ - dist z x) / Δ)) (min 1 ((R - d₀ - dist z y) / Δ))
    have h2 := (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul
      ((R - d₀ - dist z x) / Δ) ((R - d₀ - dist z y) / Δ)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1 h2
    refine (h1.trans h2).trans ?_
    rw [show (R - d₀ - dist z x) / Δ - (R - d₀ - dist z y) / Δ = (dist z y - dist z x) / Δ
        by ring, abs_div, abs_of_pos hΔ, div_eq_mul_inv, mul_comm, abs_sub_comm,
      dist_comm z x, dist_comm z y]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y z) (inv_nonneg.mpr hΔ.le)
  have hnorm_data : ∀ c : M, ∃ rc > 0, IsNormalDomain I M c (Metric.ball 0 rc) ∧
      (∀ a ∈ Metric.ball (0 : TangentSpace I c) rc, ∀ b ∈ Metric.ball (0 : TangentSpace I c) rc,
        dist (riemannianExp I M c a) (riemannianExp I M c b) ≤ (4 / 3 : ℝ) * ‖a - b‖) ∧
      (∀ q ∈ riemannianExp I M c '' Metric.ball 0 rc, ∀ w : TangentSpace I q,
        ‖mfderiv I 𝓘(ℝ, TangentSpace I c) (riemannianLog I M c (Metric.ball 0 rc)) q w‖ ≤
          (4 / 3 : ℝ) * ‖w‖) := fun c ↦ by
    obtain ⟨rc, hrc, hn, hexp, hlog⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds
      (I := I) c (show (1 : ℝ) < 4 / 3 by norm_num)
    refine ⟨rc, hrc, hn, fun a ha b hb ↦ ?_, fun q hq w ↦ (hlog q hq w).2⟩
    have hseg := (convex_ball (0 : TangentSpace I c) rc).segment_subset ha hb
    have hle := IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I) (f := riemannianExp I M c)
      (fun u hu ↦ (contMDiffAt_riemannianExp (hn.subset_expDomain (hseg hu))).of_le (by simp))
      (fun u hu ↦ (hexp u (hseg hu) (b - a)).2)
    have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hle
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (by positivity), norm_sub_rev] at hreal
  choose rc hrc hnorm hexp_lip hlog_bd using hnorm_data
  let W : M → Set M := fun c ↦
    (riemannianExp I M c '' Metric.ball 0 (rc c / 2)) ∩ Metric.ball z (R - d₀ / 4)
  have hW_open : ∀ c, IsOpen (W c) := fun c ↦
    ((hnorm c).ball (Metric.ball_subset_ball (half_le_self (hrc c).le))
      (half_pos (hrc c))).isOpen_image.inter Metric.isOpen_ball
  let Kset : Set M := Metric.closedBall z (R - d₀ / 2)
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall z (R - d₀ / 2)).elim_finite_subcover W hW_open
    fun c hc ↦ mem_iUnion.mpr
      ⟨c, ⟨⟨0, Metric.mem_ball_self (half_pos (hrc c)), riemannianExp_zero c⟩,
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hc).trans_lt (by linarith))⟩⟩
  let U : Option ↥t → Set M := Option.elim' Ksetᶜ fun c ↦ W c.val
  obtain ⟨ρ, hρU⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (Option.rec isClosed_closedBall.isOpen_compl fun c ↦ hW_open c.val)
    (fun x _ ↦ by
      by_cases hx : x ∈ Kset
      · obtain ⟨c, hct, hcx⟩ := mem_iUnion₂.mp (ht_cov hx)
        exact mem_iUnion.mpr ⟨some ⟨c, hct⟩, hcx⟩
      · exact mem_iUnion.mpr ⟨none, hx⟩)
  have hρ_sum : ∀ x, ∑ i : Option ↥t, ρ i x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)
  have hgrad_cont : Continuous (fun x ↦ ∑ c : ↥t, ‖mgradient I (ρ (some c)) x‖) := by
    have := fun c : ↥t ↦ continuous_norm_mgradient ((ρ (some c)).contMDiff.of_le (by simp))
    fun_prop
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_closedBall z R).exists_bound_of_continuousOn hgrad_cont.continuousOn
  let Btot : ℝ := max 0 B₀; have hBtot_nn : 0 ≤ Btot := le_max_left 0 B₀
  have hBtot : ∀ x, ∑ c : ↥t, ‖mgradient I (ρ (some c)) x‖ ≤ Btot := fun x ↦ by
    by_cases hxR : x ∈ Metric.closedBall z R
    · have hxB := hB₀ x hxR; rw [Real.norm_eq_abs] at hxB
      exact (le_abs_self _).trans (hxB.trans (le_max_right 0 B₀))
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun c _ ↦ ?_)) hBtot_nn
      have hxts : x ∉ tsupport (ρ (some c)) := fun hts ↦ hxR <| Metric.ball_subset_closedBall <|
        Metric.ball_subset_ball (by linarith : R - d₀ / 4 ≤ R) ((hρU (some c) hts).2)
      rw [norm_eq_zero, mgradient_eq_zero_iff]
      exact (notMem_tsupport_iff_eventuallyEq.mp hxts).mvfderiv_eq.trans mvfderiv_zero
  set ε₀ : ℝ := 1 / (D * (Btot + 1)); have hε₀ : 0 < ε₀ := by positivity
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let δ : ↥t → ℝ := fun c ↦ min (rc c / 4) (min (3 / 8 * d₀) (3 / 4 * Δ * ε₀))
  have hδ_pos : ∀ c : ↥t, 0 < δ c := fun c ↦
    lt_min (by linarith [hrc c.val]) (lt_min (by positivity) (by positivity))
  let b : ↥t → ContDiffBump (0 : F) := fun c ↦
    ⟨δ c / 2, δ c, half_pos (hδ_pos c), half_lt_self (hδ_pos c)⟩
  let ec : ∀ c : ↥t, TangentSpace I c.val ≃ₗᵢ[ℝ] F := fun c ↦
    ((stdOrthonormalBasis ℝ (TangentSpace I c.val)).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) c.val))).repr
  let ψ : ↥t → F → ℝ := fun c u ↦ f₀ (riemannianExp I M c.val ((ec c).symm u))
  let g : ↥t → F → ℝ := fun c ↦
    ((b c).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ψ c)
  let hloc : ↥t → M → ℝ := fun c x ↦
    g c (ec c (riemannianLog I M c.val (Metric.ball 0 (rc c)) x))
  have hψ_cont : ∀ c : ↥t, Continuous (ψ c) := fun c ↦
    hf₀_cont.comp ((contMDiffOn_univ.mp (expDomain_eq_univ_of_completeSpace (I := I) c.val ▸
      contMDiffOn_riemannianExp c.val)).continuous.comp (ec c).symm.continuous)
  have hg_smooth : ∀ c : ↥t, ContDiff ℝ ∞ (g c) := fun c ↦
    (b c).hasCompactSupport_normed.contDiff_convolution_left _ (b c).contDiff_normed
      (hψ_cont c).locallyIntegrable
  have hψ_lip : ∀ (c : ↥t) {u₁ u₂ : F}, ‖u₁‖ < rc c → ‖u₂‖ < rc c →
      |ψ c u₁ - ψ c u₂| ≤ (4 / 3 * Δ⁻¹) * ‖u₁ - u₂‖ := fun c {u₁ u₂} hu₁ hu₂ ↦ by
    refine (hf₀_lip _ _).trans ?_
    have hd := hexp_lip c.val
      ((ec c).symm u₁) (by simpa using hu₁) ((ec c).symm u₂) (by simpa using hu₂)
    rw [← map_sub, LinearIsometryEquiv.norm_map] at hd
    exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hΔ.le)).trans_eq (by ring)
  have hg_props : ∀ (c : ↥t) (u : F), ‖u‖ < rc c / 2 →
      (0 ≤ g c u ∧ g c u ≤ 1) ∧ |g c u - ψ c u| ≤ ε₀ ∧
      (dist z (riemannianExp I M c.val ((ec c).symm u)) < r → g c u = 1) ∧
      ‖fderiv ℝ (g c) u‖ ≤ 4 / 3 * Δ⁻¹ := fun c u hu ↦ by
    have hδ_rc : δ c ≤ rc c / 4 := min_le_left _ _
    have hint : ∀ u', Integrable (fun w ↦ (b c).normed volume w * ψ c (u' - w)) volume :=
      fun u' ↦ ((b c).hasCompactSupport_normed.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (b c).continuous_normed
        (hψ_cont c).locallyIntegrable u').integrable
    have h01 : 0 ≤ g c u ∧ g c u ≤ 1 :=
      ⟨integral_nonneg fun w ↦ mul_nonneg ((b c).nonneg_normed w) (hf₀_bounds _).1,
        (integral_mono (hint u) (b c).integrable_normed fun w ↦
          mul_le_of_le_one_right ((b c).nonneg_normed w) (hf₀_bounds _).2).trans_eq
          (b c).integral_normed⟩
    have hclose : |g c u - ψ c u| ≤ ε₀ := by
      rw [← Real.dist_eq]
      refine (b c).dist_normed_convolution_le (hψ_cont c).aestronglyMeasurable fun v hv ↦ ?_
      have hvu : ‖v - u‖ < δ c := by simpa [dist_eq_norm] using hv
      have hv_rc : ‖v‖ < rc c :=
        (norm_le_insert' v u).trans_lt ((add_lt_add hu (hvu.trans_le hδ_rc)).trans
          (by linarith [hrc c.val]))
      rw [Real.dist_eq]
      refine (hψ_lip c hv_rc (hu.trans (half_lt_self (hrc c.val)))).trans ?_
      have hδ_ε : δ c ≤ 3 / 4 * Δ * ε₀ := (min_le_right _ _).trans (min_le_right _ _)
      calc 4 / 3 * Δ⁻¹ * ‖v - u‖
          ≤ 4 / 3 * Δ⁻¹ * (3 / 4 * Δ * ε₀) := by gcongr; exact hvu.le.trans hδ_ε
        _ = ε₀ := by field_simp [hΔ.ne']
    have hone : dist z (riemannianExp I M c.val ((ec c).symm u)) < r → g c u = 1 := fun hdist ↦ by
      have hu1 : ψ c u = 1 := hf₀_one _ (hdist.le.trans (by linarith))
      rw [← hu1]
      refine (b c).normed_convolution_eq_right fun v hv ↦ ?_
      have hvu : ‖v - u‖ < δ c := by simpa [dist_eq_norm] using hv
      have hv_rc : ‖v‖ < rc c := (norm_le_insert' v u).trans_lt
        ((add_lt_add hu (hvu.trans_le hδ_rc)).trans (by linarith [hrc c.val]))
      have hd_le := hexp_lip c.val ((ec c).symm v) (by simpa using hv_rc)
        ((ec c).symm u) (by simpa using hu.trans (half_lt_self (hrc c.val)))
      rw [← map_sub, LinearIsometryEquiv.norm_map] at hd_le
      have hδ_d : δ c ≤ 3 / 8 * d₀ := (min_le_right _ _).trans (min_le_left _ _)
      rw [hu1]
      exact hf₀_one _ ((dist_triangle z (riemannianExp I M c.val ((ec c).symm u))
        (riemannianExp I M c.val ((ec c).symm v))).trans
        (by rw [dist_comm (riemannianExp I M c.val ((ec c).symm u))]; linarith [hvu.le.trans hδ_d]))
    have hderiv : ‖fderiv ℝ (g c) u‖ ≤ 4 / 3 * Δ⁻¹ := by
      refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
      filter_upwards [(Metric.isOpen_ball : IsOpen (Metric.ball (0 : F) (rc c / 2))).mem_nhds
        (by simpa using hu)] with u' hu'
      have hu'_n : ‖u'‖ < rc c / 2 := by simpa using hu'
      change ‖(∫ w, (b c).normed volume w * ψ c (u' - w)) -
        ∫ w, (b c).normed volume w * ψ c (u - w)‖ ≤ _
      rw [← integral_sub (hint u') (hint u)]
      refine (norm_integral_le_of_norm_le ((b c).integrable_normed.mul_const
        ((4 / 3 * Δ⁻¹) * ‖u' - u‖)) (Eventually.of_forall fun w ↦ ?_)).trans ?_
      · by_cases hw : w ∈ Function.support ((b c).normed volume)
        · have hw_n : ‖w‖ < δ c := by simpa [ContDiffBump.support_normed_eq] using hw
          have h1 : ‖u' - w‖ < rc c := (norm_sub_le u' w).trans_lt
            ((add_lt_add hu'_n (hw_n.trans_le hδ_rc)).trans (by linarith [hrc c.val]))
          have h2 : ‖u - w‖ < rc c := (norm_sub_le u w).trans_lt
            ((add_lt_add hu (hw_n.trans_le hδ_rc)).trans (by linarith [hrc c.val]))
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b c).nonneg_normed w)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [sub_sub_sub_cancel_right] using hψ_lip c h1 h2) ((b c).nonneg_normed w)
        · simp [Function.notMem_support.mp hw]
      · rw [integral_mul_const, (b c).integral_normed, one_mul]
    exact ⟨h01, hclose, hone, hderiv⟩
  have hhloc_W : ∀ (c : ↥t) {x : M}, x ∈ W c.val →
      ContMDiffAt I 𝓘(ℝ) ∞ (hloc c) x ∧ (0 ≤ hloc c x ∧ hloc c x ≤ 1) ∧
      |hloc c x - f₀ x| ≤ ε₀ ∧ (x ∈ Metric.ball z r → hloc c x = 1) ∧
      ‖mgradient I (hloc c) x‖ ≤ (20 / 9) / D := fun c {x} hx ↦ by
    obtain ⟨v, hv, rfl⟩ := hx.1
    have hv_full : v ∈ Metric.ball (0 : TangentSpace I c.val) (rc c) :=
      Metric.ball_subset_ball (half_le_self (hrc c.val).le) hv
    have hq_mem : riemannianExp I M c.val v ∈ riemannianExp I M c.val '' Metric.ball 0 (rc c) :=
      ⟨v, hv_full, rfl⟩
    have hlog_eq : riemannianLog I M c.val (Metric.ball 0 (rc c)) (riemannianExp I M c.val v) = v :=
      (hnorm c.val).riemannianLog_riemannianExp hv_full
    obtain ⟨h01, hclose, hone, hderiv⟩ := hg_props c (ec c v) (by simpa using hv)
    have hψ_eq : ψ c (ec c v) = f₀ (riemannianExp I M c.val v) := by simp [ψ]
    have hsmooth_ec : ContDiff ℝ ∞ (g c ∘ ec c) := (hg_smooth c).comp (ec c).contDiff
    have hcmd : ContMDiffAt I 𝓘(ℝ) ∞ (hloc c) (riemannianExp I M c.val v) :=
      (contMDiffAt_iff_contDiffAt.mpr hsmooth_ec.contDiffAt).comp _
        (((hnorm c.val).contMDiffOn_riemannianLog).contMDiffAt
          ((hnorm c.val).isOpen_image.mem_nhds hq_mem))
    refine ⟨hcmd, ?_, ?_, ?_, ?_⟩
    · simpa [hloc, hlog_eq] using h01
    · simpa [hloc, hlog_eq, hψ_eq] using hclose
    · intro hxr; simp only [hloc, hlog_eq]
      exact hone (by simpa [Metric.mem_ball, dist_comm] using hxr)
    · rw [norm_mgradient_eq_norm_mvfderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change |(mvfderiv I ((g c ∘ ec c) ∘ riemannianLog I M c.val (Metric.ball 0 (rc c)))
        (riemannianExp I M c.val v)) w| ≤ _
      rw [mvfderiv_comp_apply _
        ((contMDiffAt_iff_contDiffAt.mpr hsmooth_ec.contDiffAt).mdifferentiableAt (by simp))
        ((hnorm c.val).mdifferentiableAt_riemannianLog hq_mem), hlog_eq, mvfderiv_eq_fderiv]
      let w' : TangentSpace 𝓘(ℝ, TangentSpace I c.val) v :=
        mfderiv I 𝓘(ℝ, TangentSpace I c.val) (riemannianLog I M c.val (Metric.ball 0 (rc c)))
          (riemannianExp I M c.val v) w
      have hw' : ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := TangentSpace I c.val) v w'‖ ≤
          (4 / 3 : ℝ) * ‖w‖ := by
        rw [NormedSpace.fromTangentSpace_apply]; exact hlog_bd c.val _ hq_mem w
      have hf_ec : fderiv ℝ (g c ∘ ec c) v =
          (fderiv ℝ (g c) (ec c v)).comp (ec c).toContinuousLinearMap :=
        ((hg_smooth c).differentiable (by simp) (ec c v)).hasFDerivAt.comp v
          (ec c).toContinuousLinearMap.hasFDerivAt |>.fderiv
      change |((fderiv ℝ (g c ∘ ec c) v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := TangentSpace I c.val) v w'))| ≤ _
      rw [hf_ec, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
      refine ((fderiv ℝ (g c) (ec c v)).le_opNorm _).trans ?_
      change ‖fderiv ℝ (g c) (ec c v)‖ * ‖ec c _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      refine (mul_le_mul hderiv hw' (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hΔ_eq, mul_comm (4 / 5 : ℝ) D, mul_inv]; ring
  let φ : M → ℝ := fun x ↦ ∑ c : ↥t, ρ (some c) x * hloc c x
  have hφ_smooth : ContMDiff I 𝓘(ℝ) ∞ φ := by
    simpa [φ, smul_eq_mul] using ContMDiff.sum fun c (_ : c ∈ Finset.univ) ↦
      ρ.contMDiff_smul fun x hx ↦ (hhloc_W c (hρU (some c) hx)).1
  have htsupp_sub : tsupport φ ⊆ Metric.closedBall z (R - d₀ / 4) :=
    closure_minimal (fun x hx ↦ by
      obtain ⟨c, -, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact Metric.ball_subset_closedBall
        ((hρU (some c) (subset_tsupport _ (left_ne_zero_of_mul hc0))).2)) isClosed_closedBall
  refine ⟨φ, hφ_smooth, IsCompact.of_isClosed_subset (isCompact_closedBall z (R - d₀ / 4))
    isClosed_closure htsupp_sub, htsupp_sub.trans (Metric.closedBall_subset_ball (by linarith)),
    fun x ↦ ⟨Finset.sum_nonneg fun c _ ↦ if hx : ρ (some c) x = 0 then by simp [hx] else
        mul_nonneg (ρ.nonneg _ x) (hhloc_W c (hρU (some c) (subset_tsupport _ hx))).2.1.1,
      (Finset.sum_le_sum (g := fun c ↦ ρ (some c) x) fun c _ ↦
        if hx : ρ (some c) x = 0 then by simp [hx] else
          mul_le_of_le_one_right (ρ.nonneg _ x)
            (hhloc_W c (hρU (some c) (subset_tsupport _ hx))).2.1.2).trans
        ((le_add_of_nonneg_left (ρ.nonneg none x)).trans_eq
          (by simpa [Fintype.sum_option] using hρ_sum x))⟩,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hxK : x ∈ Kset :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx)
    have hnone0 : ρ none x = 0 := by_contra fun hne ↦ (hρU none (subset_tsupport _ hne)) hxK
    have hsum1 : ∑ c : ↥t, ρ (some c) x = 1 := by
      have hs := hρ_sum x; rw [Fintype.sum_option, hnone0, zero_add] at hs; exact hs
    calc φ x = ∑ c : ↥t, ρ (some c) x * 1 := Finset.sum_congr rfl fun c _ ↦
          if h0 : ρ (some c) x = 0 then by simp [h0]
          else by rw [(hhloc_W c (hρU (some c) (subset_tsupport _ h0))).2.2.2.1 hx]
      _ = 1 := by simp only [mul_one]; exact hsum1
  · let H : Option ↥t → M → ℝ := Option.elim' 0 hloc
    let ψ_i : Option ↥t → M → ℝ := fun i y ↦ ρ i y * (H i y - f₀ x)
    have hψ_smooth : ∀ i : Option ↥t, ContMDiff I 𝓘(ℝ) ∞ (ψ_i i) := fun i ↦ by
      simp only [ψ_i, ← smul_eq_mul]
      exact ρ.contMDiff_smul (i := i) fun y hy ↦ by
        cases i with
        | none => exact contMDiffAt_const.sub contMDiffAt_const
        | some c => exact (hhloc_W c (hρU (some c) hy)).1.sub contMDiffAt_const
    have hsum_eq : (fun y ↦ ∑ i : Option ↥t, ψ_i i y) = fun y ↦ φ y - f₀ x := funext fun y ↦ by
      rw [Fintype.sum_option]; simp only [ψ_i, H, Option.elim'_none, Option.elim'_some,
        Pi.zero_apply, mul_sub, mul_zero, zero_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hs := hρ_sum y; rw [Fintype.sum_option] at hs
      change -(ρ none y * f₀ x) + (φ y - (∑ c : ↥t, ρ (some c) y) * f₀ x) = φ y - f₀ x
      linear_combination -f₀ x * hs
    have hgrad_sum : mgradient I φ x = ∑ i : Option ↥t, mgradient I (ψ_i i) x := by
      have h1 : mgradient I (fun y ↦ φ y - f₀ x) x = mgradient I φ x := by
        rw [show (fun y ↦ φ y - f₀ x) = φ + fun _ ↦ -f₀ x from funext fun _ ↦ sub_eq_add_neg _ _,
          mgradient_add (hφ_smooth.mdifferentiable (by simp))
            ((contMDiff_const (c := -f₀ x)).mdifferentiable (n := ∞) (by simp))]
        simp
      rw [← h1, ← hsum_eq]
      have hfin : ∀ s : Finset (Option ↥t),
          mgradient I (fun y ↦ ∑ i ∈ s, ψ_i i y) x = ∑ i ∈ s, mgradient I (ψ_i i) x := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [mgradient_const]
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hadd := congrFun (mgradient_add (I := I) ((hψ_smooth a).mdifferentiable (by simp))
            ((ContMDiff.sum fun i (_ : i ∈ s) ↦ hψ_smooth i).mdifferentiable (n := ∞)
              (by simp))) x
          exact hadd.trans (congrArg _ ih)
      exact hfin Finset.univ
    have hnone_grad : mgradient I (ψ_i none) x = 0 := by
      by_cases hx : x ∈ tsupport (ρ none)
      · have hx_not : x ∉ Kset := hρU none hx
        rw [Metric.mem_closedBall, dist_comm, not_le] at hx_not
        simp [show ψ_i none = 0 from funext fun y ↦ by simp [ψ_i, H, hf₀_zero x (by linarith)]]
      · have hev : ψ_i none =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [ψ_i, hy]
        exact mgradient_eq_zero_iff.mpr (hev.mvfderiv_eq.trans mvfderiv_zero)
    have hsome_grad : ∀ c : ↥t, ‖mgradient I (ψ_i (some c)) x‖ ≤
        ρ (some c) x * ((20 / 9) / D) + ε₀ * ‖mgradient I (ρ (some c)) x‖ := fun c ↦ by
      by_cases hx : x ∈ tsupport (ρ (some c))
      · obtain ⟨hcmd, -, hclose, -, hgrad_le⟩ := hhloc_W c (hρU (some c) hx)
        rw [norm_mgradient_eq_norm_mvfderiv]
        have hm := mvfderiv_mul (x := x)
          ((ρ (some c)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          ((hcmd.sub (contMDiffAt_const (c := f₀ x))).mdifferentiableAt (by simp))
        have hd_sub : mvfderiv I (fun y ↦ hloc c y - f₀ x) x = mvfderiv I (hloc c) x := by
          change mvfderiv I (hloc c - fun _ ↦ f₀ x) x = mvfderiv I (hloc c) x
          rw [mvfderiv_sub (hcmd.mdifferentiableAt (by simp))
            (mdifferentiableAt_const (I := I) (c := f₀ x)), mvfderiv_const, sub_zero]
        change ‖mvfderiv I (⇑(ρ (some c)) * fun y ↦ hloc c y - f₀ x) x‖ ≤ _
        rw [hm, hd_sub]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg _ x),
            ← norm_mgradient_eq_norm_mvfderiv]
          exact mul_le_mul_of_nonneg_left hgrad_le (ρ.nonneg _ x)
        · rw [norm_smul, Real.norm_eq_abs, ← norm_mgradient_eq_norm_mvfderiv]
          exact mul_le_mul_of_nonneg_right hclose (norm_nonneg _)
      · have hev : ψ_i (some c) =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy ↦ by simp [ψ_i, hy]
        rw [mgradient_eq_zero_iff.mpr (hev.mvfderiv_eq.trans mvfderiv_zero), norm_zero]
        exact add_nonneg (mul_nonneg (ρ.nonneg _ x) (by positivity)) (by positivity)
    rw [hgrad_sum, Fintype.sum_option, hnone_grad, zero_add]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hsome_grad c).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_le1 : ∑ c : ↥t, ρ (some c) x ≤ 1 := (le_add_of_nonneg_left (ρ.nonneg none x)).trans_eq
      (by simpa [Fintype.sum_option] using hρ_sum x)
    have hεB : ε₀ * ∑ c : ↥t, ‖mgradient I (ρ (some c)) x‖ ≤ 1 / D := by
      refine (mul_le_mul_of_nonneg_left (hBtot x) hε₀.le).trans ?_
      rw [show ε₀ * Btot = (1 / D) * (Btot / (Btot + 1)) by
        dsimp [ε₀]; field_simp [hD.ne', show Btot + 1 ≠ 0 by linarith]]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    calc (∑ c : ↥t, ρ (some c) x) * ((20 / 9) / D) + ε₀ * ∑ c : ↥t, ‖mgradient I (ρ (some c)) x‖
        ≤ 1 * ((20 / 9) / D) + 1 / D := add_le_add
          (mul_le_mul_of_nonneg_right hsum_le1 (by positivity)) hεB
      _ ≤ 5 / D := by rw [one_mul, ← add_div]; gcongr; norm_num

end SmoothCutoffBall

end TauCeti.Manifold
