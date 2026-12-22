module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Study's Convexity Criterion and Miller–Mocanu Differential Subordination

Develops the geometric foundations of first-order differential subordinations on
`Metric.ball (0 : ℂ) 1`:

1. **Study's sub-disc convexity, supporting half-plane, and converse criterion**: concentric
   sub-disc convexity (`Complex.convex_image_ball_of_convex_image_ball`), boundary supporting
   half-plane inequalities (`Complex.re_conj_mul_deriv_mul_sub_nonpos_of_convex_image`), the
   converse of Study's criterion (`Complex.re_one_add_mul_deriv_div_pos_of_convex_image`), and
   equivalence of `Complex.IsConvexAnalytic` with `Complex.IsPrestarlikeOfOrder 0`.
2. **Miller–Mocanu Fundamental Lemma**: boundary-contact derivative relation when subordination
   fails (`Complex.exists_mem_ball_sphere_mul_deriv_eq_of_not_isSubordinate`).
3. **General convex-image ODE subordination**: if `h` is convex univalent on `Metric.ball (0 : ℂ) 1`
   with `0 < (F (h z)).re` and `q` is a univalent holomorphic solution of
   `q z + z * deriv q z / F (q z) = h z`, then `φ z + z * deriv φ z / F (φ z) ≺ h` implies
   `φ ≺ q` and `q ≺ h` (`Complex.isSubordinate_of_ode_convex_image`).

## Main declarations

- `Complex.convex_image_ball_of_convex_image_ball`,
  `Complex.re_conj_mul_deriv_mul_sub_nonpos_of_convex_image`,
  `Complex.re_conj_mul_deriv_mul_sub_nonpos_of_convex_image_closedBall`,
  `Complex.re_one_add_mul_deriv_div_pos_of_convex_image`,
  `Complex.isConvexAnalytic_normalized_of_convex_image`,
  `Complex.isConvexAnalytic_iff_isPrestarlikeOfOrder_zero`,
  `Complex.isPrestarlikeOfOrder_zero_normalized_of_convex_image`.
- `Complex.exists_mem_ball_sphere_mul_deriv_eq_of_not_isSubordinate`,
  `Complex.isSubordinate_of_ode_convex_image`.
- `Complex.not_re_one_add_mul_deriv_div_pos_one_add_sq`: sharpness witness for non-convex images.

## References

* Asena Cetinkaya, Sahsene Altinkaya, *Briot-Bouquet differential subordinations of analytic
  functions involving the Mittag-Leffler function defined in Cardioid domain*, arXiv:2510.23560
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private analytic and geometric helpers -/

private lemma combo_mem_open_convex_of_mem_closure {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {u w : ℂ} (hu : u ∈ closure U) (hw : w ∈ U)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • u + t • w ∈ U := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w hw
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
  obtain ⟨v, hvU, hvu⟩ := Metric.mem_closure_iff.mp hu _ (by positivity : 0 < t / (1 - t) * δ)
  let w' : ℂ := w + ((1 - t) / t) • (u - v)
  have hw'_mem : w' ∈ U := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show w' - w = ((1 - t) / t) • (u - v) by simp [w'],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖u - v‖ < t / (1 - t) * δ := by rwa [dist_eq_norm] at hvu
    calc (1 - t) / t * ‖u - v‖ < (1 - t) / t * (t / (1 - t) * δ) :=
          mul_lt_mul_of_pos_left hnorm (by positivity)
      _ = δ := by field_simp [ht0.ne', h1t.ne']
  have hcomb : (1 - t) • v + t • w' = (1 - t) • u + t • w := by
    simp only [w', Complex.real_smul]; push_cast; field_simp [ht0.ne']; ring
  exact hcomb ▸ hU_conv hvU hw'_mem h1t.le ht0.le (by ring)

private lemma mem_closure_image_of_continuousAt {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hz : z ∈ closure S) : f z ∈ closure (f '' S) := by
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz
  exact mem_closure_of_tendsto (hf.tendsto.comp hu_lim)
    (Eventually.of_forall fun n ↦ mem_image_of_mem f (hu_mem n))

private lemma hasDerivAt_normSq_real {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma second_deriv_nonpos_of_isLocalMax {ψ ψ' : ℝ → ℝ} {t₀ c : ℝ}
    (hmax : IsLocalMax ψ t₀) (hψ : ∀ᶠ t in 𝓝 t₀, HasDerivAt ψ (ψ' t) t)
    (hψ'0 : ψ' t₀ = 0) (hψ'' : HasDerivAt ψ' c t₀) : c ≤ 0 := by
  by_contra hc; push Not at hc
  have hnhds := hmax.and (hψ.and (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc))))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hnhds
  have ht1 : t₀ < t₀ + δ / 2 := by linarith
  have hsub : ∀ s ∈ Icc t₀ (t₀ + δ / 2), dist s t₀ < δ := fun s hs ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht1
    (fun s hs ↦ (hδ_spec (hsub s hs)).2.1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hδ_spec (hsub s (Ioo_subset_Icc_self hs))).2.1)
  have hpos := (hδ_spec (hsub s (Ioo_subset_Icc_self hs))).2.2 hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hpos
  have hle : ψ (t₀ + δ / 2) ≤ ψ t₀ := (hδ_spec (hsub _ (right_mem_Icc.mpr ht1.le))).1
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr ht1.le)]

private lemma exists_ball_subset_open_of_closedBall_subset {r : ℝ} (hr : 0 ≤ r) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Metric.closedBall (0 : ℂ) r ⊆ U) :
    ∃ ε > 0, Metric.ball (0 : ℂ) (r + ε) ⊆ U := by
  by_cases hUc : Uᶜ = ∅
  · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
    by_contra hz; exact (Set.eq_empty_iff_forall_notMem.mp hUc z) hz
  obtain ⟨z, hz_cb, hz_min⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
    ⟨0, mem_closedBall_self hr⟩ (Metric.continuous_infDist_pt Uᶜ).continuousOn
  have hd_pos : 0 < Metric.infDist z Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos (Set.ne_empty_iff_nonempty.mp hUc)).mp
      (not_not.mpr (hsub hz_cb))
  refine ⟨Metric.infDist z Uᶜ / 2, half_pos hd_pos, fun w hw ↦ ?_⟩
  by_cases hwr : ‖w‖ ≤ r
  · exact hsub (mem_closedBall_zero_iff.mpr hwr)
  push Not at hwr
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hr.trans_lt hwr)
  let v : ℂ := ((r / ‖w‖ : ℝ) : ℂ) * w
  have hv_cb : v ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real,
      Real.norm_of_nonneg (div_nonneg hr (norm_nonneg w)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne']
  have hmin : Metric.infDist z Uᶜ ≤ Metric.infDist v Uᶜ := hz_min hv_cb
  have hdist : dist w v < Metric.infDist v Uᶜ := by
    have hvw : w - v = ((1 - r / ‖w‖ : ℝ) : ℂ) * w := by simp [v]; ring
    rw [dist_eq_norm, hvw, norm_mul, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hw0)).mpr hwr.le)),
      sub_mul, one_mul, div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne']
    linarith [hmin, mem_ball_zero_iff.mp hw, hd_pos]
  by_contra hw_not
  have hle := Metric.infDist_le_dist_of_mem (x := v) (y := w) (Set.mem_compl hw_not)
  rw [dist_comm] at hle; linarith

/-! ### Section 1: Study's Sub-Disc Convexity, Supporting Half-Plane, and Converse Criterion -/

section StudyConverse

/-- **Study's sub-disc convexity theorem (1913).** If `h` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1` with real-convex image, then `h '' Metric.ball 0 r` is real-convex for
every `r ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem convex_image_ball_of_convex_image_ball {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Convex ℝ (h '' Metric.ball 0 r) := by
  have hstep : ∀ {z₁ z₂ : ℂ}, z₁ ∈ Metric.ball (0 : ℂ) r → z₂ ∈ Metric.ball (0 : ℂ) r →
      ‖z₁‖ ≤ ‖z₂‖ → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • h z₁ + b • h z₂ ∈ h '' Metric.ball 0 r := by
    intro z₁ z₂ hz₁ hz₂ hle a b ha hb hab
    by_cases hz₂0 : z₂ = 0
    · have hz₁0 : z₁ = 0 :=
        norm_eq_zero.mp (le_antisymm (by simpa [hz₂0] using hle) (norm_nonneg _))
      rw [hz₁0, hz₂0, ← add_smul, hab, one_smul]; exact mem_image_of_mem h (mem_ball_self hr.1)
    let ζ : ℂ := z₁ / z₂
    have hζ_le : ‖ζ‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz₂0)).mpr hle
    have hζ_maps : Set.MapsTo (fun z : ℂ ↦ ζ * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg z) hζ_le).trans_lt (mem_ball_zero_iff.mp hz)
    let f : ℂ → ℂ := fun z ↦ a • h (ζ * z) + b • h z
    have hf_maps : Set.MapsTo f (Metric.ball 0 1) (h '' Metric.ball 0 1) := fun z hz ↦
      hconv (mem_image_of_mem h (hζ_maps hz)) (mem_image_of_mem h hz) ha hb hab
    have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
      have hfeq : f = fun z ↦ (a : ℂ) * h (ζ * z) + (b : ℂ) * h z := funext fun z ↦ by
        simp [f, Complex.real_smul]
      rw [hfeq]
      exact ((differentiableOn_const (a : ℂ)).mul
        (hh.comp ((differentiableOn_const ζ).mul differentiableOn_id) hζ_maps)).add
        ((differentiableOn_const (b : ℂ)).mul hh)
    let g : ℂ → ℂ := Function.invFunOn h (Metric.ball 0 1) ∘ f
    have hg_schwarz : IsSchwarzMap g := isSchwarzMap_iff.mpr
      ⟨(DifferentiableOn.invFunOn hh isOpen_ball hinj).comp hf_diff hf_maps,
        fun z hz ↦ Function.invFunOn_mem (hf_maps hz), by
          simp only [g, Function.comp_apply, f, mul_zero, ← add_smul, hab, one_smul]
          exact hinj.leftInvOn_invFunOn (mem_ball_self one_pos)⟩
    have hz₂_ball : z₂ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr.2.le hz₂
    refine ⟨g z₂, mem_ball_zero_iff.mpr
      ((hg_schwarz.norm_le_norm hz₂_ball).trans_lt (mem_ball_zero_iff.mp hz₂)), ?_⟩
    simpa [g, f, ζ, div_mul_cancel₀ _ hz₂0] using Function.invFunOn_eq (hf_maps hz₂_ball)
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  rcases le_total ‖z₁‖ ‖z₂‖ with hle | hle
  · exact hstep hz₁ hz₂ hle ha hb hab
  · rw [add_comm]; exact hstep hz₂ hz₁ hle hb ha (by linarith)

/-- **Supporting half-plane inequality on concentric convex sub-discs.** If `h` is holomorphic and
injective on `Metric.ball (0 : ℂ) 1` with real-convex image, `r ∈ Set.Ioo (0 : ℝ) 1`, `‖ζ‖ = r`,
and `w ∈ h '' Metric.ball 0 r`, then `(starRingEnd ℂ (ζ * deriv h ζ) * (w - h ζ)).re ≤ 0`. -/
theorem re_conj_mul_deriv_mul_sub_nonpos_of_convex_image {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ζ w : ℂ} (hζ : ‖ζ‖ = r) (hw : w ∈ h '' Metric.ball 0 r) :
    (starRingEnd ℂ (ζ * deriv h ζ) * (w - h ζ)).re ≤ 0 := by
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; exact hr.2
  have hUr_conv := convex_image_ball_of_convex_image_ball hh hinj hconv hr
  have hUr_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hh.mono (Metric.ball_subset_ball hr.2.le)) (hinj.mono (Metric.ball_subset_ball hr.2.le))
  have hhζ_cl : h ζ ∈ closure (h '' Metric.ball 0 r) :=
    mem_closure_image_of_continuousAt (hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ_ball))
      (by rw [closure_ball (0 : ℂ) hr.1.ne', mem_closedBall_zero_iff, hζ])
  let γ : ℝ → ℂ := fun t ↦ h ζ + (t : ℂ) * (w - h ζ)
  let g : ℂ → ℂ := Function.invFunOn h (Metric.ball 0 1)
  let ψ : ℝ → ℝ := fun t ↦ normSq (g (γ t))
  have hg0 : g (γ 0) = ζ := by
    simpa [γ, g] using hinj.leftInvOn_invFunOn hζ_ball
  have hψ_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ψ t ≤ ψ 0 := fun t ht ↦ by
    have hcombo : (1 - t) • h ζ + t • w = γ t := by
      simp only [γ, Complex.real_smul]; push_cast; ring
    obtain ⟨z, hz_r, hhz⟩ := hcombo ▸
      combo_mem_open_convex_of_mem_closure hUr_open hUr_conv hhζ_cl hw ht.1 ht.2.le
    have hgz : g (γ t) = z := by
      rw [← hhz]; exact hinj.leftInvOn_invFunOn (Metric.ball_subset_ball hr.2.le hz_r)
    rw [show ψ t = normSq z by simp [ψ, hgz], show ψ 0 = normSq ζ by simp [ψ, hg0],
      normSq_eq_norm_sq, normSq_eq_norm_sq, hζ]
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz_r).le 2
  have hγ_d : HasDerivAt γ (w - h ζ) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (w - h ζ)).const_add (h ζ)
  have hg_d : HasDerivAt g (deriv h ζ)⁻¹ (γ 0) := by
    simpa [γ, g] using TauCeti.hasDerivAt_invFunOn hh isOpen_ball hinj hζ_ball
  have hψ_d : HasDerivAt ψ (2 * (starRingEnd ℂ ζ * ((w - h ζ) * (deriv h ζ)⁻¹)).re) 0 := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ g (γ s)) ((w - h ζ) * (deriv h ζ)⁻¹) 0 :=
      (hg_d.scomp (0 : ℝ) hγ_d).congr_deriv (by simp [smul_eq_mul])
    simpa [ψ, hg0] using hasDerivAt_normSq_real hcomp
  have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')
  have hslope_nonpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope ψ 0 t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hψ_le t ht)) ht.1.le
  have hd_nonpos : (starRingEnd ℂ ζ * ((w - h ζ) * (deriv h ζ)⁻¹)).re ≤ 0 := by
    linarith [le_of_tendsto hslope_tendsto hslope_nonpos]
  have hdf_ne : deriv h ζ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj hζ_ball
  have hmul_id : starRingEnd ℂ (ζ * deriv h ζ) * (w - h ζ) =
      (normSq (deriv h ζ) : ℂ) * (starRingEnd ℂ ζ * ((w - h ζ) * (deriv h ζ)⁻¹)) := by
    have hconj : deriv h ζ * starRingEnd ℂ (deriv h ζ) = (normSq (deriv h ζ) : ℂ) := mul_conj _
    rw [map_mul, ← hconj]; field_simp [hdf_ne]
  rw [hmul_id, re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg _) hd_nonpos

/-- Closed-subdisc form of the supporting half-plane inequality: under the hypotheses of
`Complex.re_conj_mul_deriv_mul_sub_nonpos_of_convex_image`, the inequality holds for all
`w ∈ h '' Metric.closedBall 0 r`. -/
theorem re_conj_mul_deriv_mul_sub_nonpos_of_convex_image_closedBall {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {ζ w : ℂ} (hζ : ‖ζ‖ = r) (hw : w ∈ h '' Metric.closedBall 0 r) :
    (starRingEnd ℂ (ζ * deriv h ζ) * (w - h ζ)).re ≤ 0 := by
  obtain ⟨z, hz_cb, rfl⟩ := hw
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (by rwa [closure_ball (0 : ℂ) hr.1.ne'] : z ∈ closure (Metric.ball (0 : ℂ) r))
  have hcont : ContinuousAt (fun v : ℂ ↦ (starRingEnd ℂ (ζ * deriv h ζ) * (h v - h ζ)).re) z :=
    Complex.continuous_re.continuousAt.comp <| continuousAt_const.mul <|
      (hh.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr.2 hz_cb))).sub continuousAt_const
  exact le_of_tendsto (hcont.tendsto.comp hu_lim) <| Eventually.of_forall fun n ↦
    re_conj_mul_deriv_mul_sub_nonpos_of_convex_image hh hinj hconv hr hζ
      (mem_image_of_mem h (hu_mem n))

/-- **Converse of Study's convexity criterion.** If `h` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1` with real-convex image, then
`0 < (1 + z * deriv (deriv h) z / deriv h z).re` for every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_one_add_mul_deriv_div_pos_of_convex_image {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z * deriv (deriv h) z / deriv h z).re := by
  let P : ℂ → ℂ := fun w ↦ 1 + w * deriv (deriv h) w / deriv h w
  have hP_nonneg : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (P w).re := fun w hw ↦ by
    by_cases hw0 : w = 0
    · simp [P, hw0]
    have hr : ‖w‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hw0, mem_ball_zero_iff.mp hw⟩
    let c : ℂ := starRingEnd ℂ (w * deriv h w)
    let u : ℝ → ℂ := fun θ ↦ w * Complex.exp ((θ : ℂ) * I)
    let ψ : ℝ → ℝ := fun θ ↦ (c * (h (u θ) - h w)).re
    let ψ' : ℝ → ℝ := fun θ ↦ (c * (I * u θ * deriv h (u θ))).re
    have hu_mem : ∀ θ : ℝ, u θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hu_d : ∀ θ : ℝ, HasDerivAt u (I * u θ) θ := fun θ ↦
      ((((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).const_mul w).congr_deriv
        (by simp [u]; ring)
    have hψ_d : ∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ := fun θ ↦ by
      have hh_at := (hh.differentiableAt (isOpen_ball.mem_nhds (hu_mem θ))).hasDerivAt
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (((hh_at.scomp θ (hu_d θ)).sub_const (h w)).const_mul c)).congr_deriv ?_
      simp only [ψ', reCLM_apply, smul_eq_mul]
    have hψ0 : ψ 0 = 0 := by simp [ψ, u]
    have hψ_max : IsLocalMax ψ 0 := Filter.Eventually.of_forall fun θ ↦ by
      rw [hψ0]
      exact re_conj_mul_deriv_mul_sub_nonpos_of_convex_image_closedBall hh hinj hconv hr rfl
        (mem_image_of_mem h (by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]))
    have hcz : c * (w * deriv h w) = (normSq (w * deriv h w) : ℂ) := by rw [mul_comm, mul_conj]
    have hψ'0 : ψ' 0 = 0 := by
      have halg : c * (I * u 0 * deriv h (u 0)) = (normSq (w * deriv h w) : ℂ) * I := by
        simp only [u, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]; linear_combination I * hcz
      rw [show ψ' 0 = (c * (I * u 0 * deriv h (u 0))).re from rfl, halg]; simp
    have hdh_comp : HasDerivAt (fun θ : ℝ ↦ deriv h (u θ)) (I * w * deriv (deriv h) w) 0 := by
      have h0 : u 0 = w := by simp [u]
      have hdh := ((hh.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      exact ((h0.symm ▸ hdh).scomp (0 : ℝ) (hu_d 0)).congr_deriv (by simp [h0, smul_eq_mul])
    have hprod_d : HasDerivAt (fun θ : ℝ ↦ I * u θ * deriv h (u θ))
        (-(w * deriv h w + w ^ 2 * deriv (deriv h) w)) 0 := by
      have h1 : HasDerivAt (fun θ : ℝ ↦ I * u θ) (-w) 0 :=
        ((hu_d 0).const_mul I).congr_deriv (by simp [u, ← mul_assoc])
      refine (h1.fun_mul hdh_comp).congr_deriv ?_
      simp only [u, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      linear_combination (w * w * deriv (deriv h) w) * I_sq
    have hψ'' : HasDerivAt ψ' (-(normSq (w * deriv h w) * (P w).re)) 0 := by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hprod_d.const_mul c)).congr_deriv ?_
      have hdw_ne : deriv h w ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj hw
      have halg : c * -(w * deriv h w + w ^ 2 * deriv (deriv h) w) =
          -((normSq (w * deriv h w) : ℂ) * P w) := by
        dsimp [P]; field_simp [hdw_ne]
        linear_combination -(deriv h w + w * deriv (deriv h) w) * hcz
      simp only [reCLM_apply, halg, neg_re, re_ofReal_mul]
    have hle0 := second_deriv_nonpos_of_isLocalMax hψ_max (Eventually.of_forall hψ_d) hψ'0 hψ''
    have hwdw_ne := mul_ne_zero hw0 (TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj hw)
    nlinarith [normSq_pos.mpr hwdw_ne]
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    (differentiableOn_const 1).add
      ((differentiableOn_id.mul ((hh.deriv isOpen_ball).deriv isOpen_ball)).div
        (hh.deriv isOpen_ball) fun w hw ↦ TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj hw)
  exact (isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hP_diff, hP_nonneg⟩, by simp [P]⟩).re_pos hz

/-- The affine normalization `z ↦ (h z - h 0) / deriv h 0` of any convex univalent function on
`Metric.ball (0 : ℂ) 1` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_normalized_of_convex_image {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) :
    IsConvexAnalytic (fun z ↦ (h z - h 0) / deriv h 0) := by
  let f : ℂ → ℂ := fun z ↦ (h z - h 0) / deriv h 0
  have hd0 : deriv h 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj (mem_ball_self one_pos)
  have hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = deriv h z / deriv h 0 := fun z hz ↦
    (((hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const
      (h 0)).div_const (deriv h 0)).deriv
  have hddf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv f) z = deriv (deriv h) z / deriv h 0 :=
    fun z hz ↦ by
      have hev : deriv f =ᶠ[𝓝 z] fun w ↦ deriv h w / deriv h 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf
      rw [hev.deriv_eq]
      exact (((hh.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.div_const (deriv h 0)).deriv
  refine isConvexAnalytic_iff.mpr ⟨isNormalizedAnalytic_iff.mpr
    ⟨(hh.sub (differentiableOn_const _)).div_const _, by simp,
      by rw [hdf 0 (mem_ball_self one_pos), div_self hd0]⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hdf z hz]; exact div_ne_zero (TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj hz) hd0
  · rw [hdf z hz, hddf z hz, mul_div_assoc, div_div_div_cancel_right₀ hd0, ← mul_div_assoc]
    exact re_one_add_mul_deriv_div_pos_of_convex_image hh hinj hconv hz

/-- **Equivalence of analytic convexity and prestarlikeness of order `0`.** A function `f : ℂ → ℂ`
belongs to `Complex.IsConvexAnalytic` if and only if it belongs to
`Complex.IsPrestarlikeOfOrder 0`. -/
theorem isConvexAnalytic_iff_isPrestarlikeOfOrder_zero {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsPrestarlikeOfOrder 0 f := by
  have hdslope_id : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.EqOn (dslope (fun w ↦ w * deriv F w) 0) (deriv F) (Metric.ball 0 1) := by
    intro F hF z _
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      have hF' := (hF.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      simpa using ((hasDerivAt_id' (0 : ℂ)).fun_mul hF'.hasDerivAt).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]; simp [mul_div_cancel_left₀ _ hz0]
  have h2 : (2 : ℝ) * (1 - 0) = 2 := by norm_num
  constructor
  · intro hf
    refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic, ?_⟩
    rw [h2]; have hd_eq := hdslope_id hf.isNormalizedAnalytic.differentiableOn
    have hstar : IsStarlikeOfOrder 0 (fun w ↦ w * deriv f w) :=
      ⟨⟨differentiableOn_id.mul (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball),
        by simp, by
          have hF' := (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self one_pos))
          simpa [hf.isNormalizedAnalytic.deriv_zero] using
            ((hasDerivAt_id' (0 : ℂ)).fun_mul hF'.hasDerivAt).deriv⟩,
        fun z hz ↦ hd_eq hz ▸ hf.deriv_ne_zero hz, fun z hz ↦ by
          rw [logDerivNormalized_def, hd_eq hz,
            (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
          exact hf.re_one_add_mul_deriv_div_pos hz⟩
    exact hstar.congr (ruscheweyhOp_two_eqOn hf.isNormalizedAnalytic.differentiableOn).symm
  · intro hp
    have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hp.1
    have hstar : IsStarlikeOfOrder 0 (fun w ↦ w * deriv f w) :=
      (h2 ▸ hp.2).congr (ruscheweyhOp_two_eqOn hfA.differentiableOn)
    have hd_eq := hdslope_id hfA.differentiableOn
    refine isConvexAnalytic_iff.mpr ⟨hfA, fun z hz ↦ hd_eq hz ▸ hstar.2.1 z hz, fun z hz ↦ ?_⟩
    have hpos := hstar.2.2 z hz
    rwa [logDerivNormalized_def, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq] at hpos

/-- The affine normalization `z ↦ (h z - h 0) / deriv h 0` of any convex univalent function on
`Metric.ball (0 : ℂ) 1` belongs to `Complex.IsPrestarlikeOfOrder 0`. -/
theorem isPrestarlikeOfOrder_zero_normalized_of_convex_image {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) :
    IsPrestarlikeOfOrder 0 (fun z ↦ (h z - h 0) / deriv h 0) :=
  isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mp
    (isConvexAnalytic_normalized_of_convex_image hh hinj hconv)

end StudyConverse

/-! ### Section 2: Miller–Mocanu Fundamental Lemma and Convex-Image ODE Subordination -/

section FundamentalLemma

/-- **Miller–Mocanu Fundamental Lemma (Lemma 2.2a).** Suppose `q` is holomorphic and injective on
`Metric.ball (0 : ℂ) R` with `1 < R`, `φ` is holomorphic on `Metric.ball (0 : ℂ) 1` with
`φ 0 = q 0`, and `¬ IsSubordinate φ q`. Then there exist `z₀ ∈ Metric.ball (0 : ℂ) 1` (`z₀ ≠ 0`),
`ζ₀ : ℂ` with `‖ζ₀‖ = 1`, and `m : ℝ` with `1 ≤ m` such that `φ z₀ = q ζ₀` and
`z₀ * deriv φ z₀ = (m : ℂ) * (ζ₀ * deriv q ζ₀)`. -/
theorem exists_mem_ball_sphere_mul_deriv_eq_of_not_isSubordinate
    {q φ : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 R)) (hq_inj : Set.InjOn q (Metric.ball 0 R))
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (h0 : φ 0 = q 0)
    (hnot : ¬ IsSubordinate φ q) :
    ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ∃ ζ₀ : ℂ, ∃ m : ℝ,
      z₀ ≠ 0 ∧ ‖ζ₀‖ = 1 ∧ 1 ≤ m ∧ φ z₀ = q ζ₀ ∧
      z₀ * deriv φ z₀ = (m : ℂ) * (ζ₀ * deriv q ζ₀) := by
  have hq1 := hq.mono (Metric.ball_subset_ball hR.le)
  have hq1_inj := hq_inj.mono (Metric.ball_subset_ball hR.le)
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_not⟩ := Set.not_subset.mp fun hsub ↦
    hnot (isSubordinate_of_injOn hφ hq1 hq1_inj h0 hsub)
  have hz₁_ne : z₁ ≠ 0 := fun h ↦
    hz₁_not (by rw [h, h0]; exact mem_image_of_mem q (mem_ball_self one_pos))
  let S : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 | ¬ (φ '' Metric.ball 0 r ⊆ q '' Metric.ball 0 1)}
  have hS_ne : S.Nonempty := ⟨(‖z₁‖ + 1) / 2,
    ⟨by linarith [norm_pos_iff.mpr hz₁_ne], by linarith [mem_ball_zero_iff.mp hz₁]⟩,
    fun hsub ↦ hz₁_not (hsub (mem_image_of_mem φ
      (by rw [mem_ball_zero_iff]; linarith [mem_ball_zero_iff.mp hz₁])))⟩
  have hq1_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq1 hq1_inj
  have hU1_open : IsOpen (Metric.ball (0 : ℂ) 1 ∩ φ ⁻¹' (q '' Metric.ball 0 1)) :=
    hφ.continuousOn.isOpen_inter_preimage isOpen_ball hq1_open
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU1_open 0
    ⟨mem_ball_self one_pos, by
      rw [mem_preimage, h0]; exact mem_image_of_mem q (mem_ball_self one_pos)⟩
  let r₀ : ℝ := sInf S
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.1.le⟩
  have hr₀_pos : 0 < r₀ := (lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 2)).trans_le <|
    le_csInf hS_ne fun r hr ↦ by
      by_contra hlt; push Not at hlt
      exact hr.2 (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hδ_sub (Metric.ball_subset_ball (x := (0 : ℂ))
          (hlt.le.trans (min_le_left _ _)) hz)).2)
  have hr₀_lt : r₀ < 1 := by
    obtain ⟨r₁, hr₁⟩ := hS_ne; exact (csInf_le hS_bdd hr₁).trans_lt hr₁.1.2
  have hball_sub : φ '' Metric.ball 0 r₀ ⊆ q '' Metric.ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    let r : ℝ := (‖z‖ + r₀) / 2
    have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [norm_nonneg z],
      by dsimp [r]; linarith⟩
    have hr_notS : r ∉ S := fun h ↦ by
      have hle := csInf_le hS_bdd h; dsimp [r] at hle; linarith
    have hsub : φ '' Metric.ball 0 r ⊆ q '' Metric.ball 0 1 := by
      by_contra h; exact hr_notS ⟨hr_mem, h⟩
    exact hsub (mem_image_of_mem φ (by rw [mem_ball_zero_iff]; dsimp [r]; linarith))
  have hcb_sub : φ '' Metric.closedBall 0 r₀ ⊆ q '' Metric.closedBall 0 1 := by
    rintro _ ⟨z, hz_cb, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (by rwa [closure_ball (0 : ℂ) hr₀_pos.ne'] : z ∈ closure (Metric.ball (0 : ℂ) r₀))
    choose w hw_ball hw_eq using fun n ↦ hball_sub (mem_image_of_mem φ (hu_mem n))
    obtain ⟨w₀, hw₀_cb, σ, hσ_mono, hσ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦
        Metric.ball_subset_closedBall (hw_ball n)
    have hlim_q := (hq.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hR hw₀_cb))).tendsto.comp hσ_lim
    have hlim_φ := (hφ.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr₀_lt hz_cb))).tendsto.comp
        (hu_lim.comp hσ_mono.tendsto_atTop)
    exact ⟨w₀, hw₀_cb, tendsto_nhds_unique hlim_q (hlim_φ.congr fun j ↦ (hw_eq (σ j)).symm)⟩
  obtain ⟨z₀, hz₀_cb, hz₀_not⟩ :
      ∃ z₀ ∈ Metric.closedBall (0 : ℂ) r₀, φ z₀ ∉ q '' Metric.ball 0 1 := by
    by_contra hall; push Not at hall
    obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_subset_open_of_closedBall_subset hr₀_pos.le hU1_open
      fun z hz ↦ ⟨Metric.closedBall_subset_ball hr₀_lt hz, hall z hz⟩
    obtain ⟨r, hrS, hr_lt⟩ := Real.lt_sInf_add_pos hS_ne hε_pos
    exact hrS.2 (by rintro _ ⟨z, hz, rfl⟩; exact (hε_sub (Metric.ball_subset_ball hr_lt.le hz)).2)
  have hz₀_norm : ‖z₀‖ = r₀ := le_antisymm (mem_closedBall_zero_iff.mp hz₀_cb) <|
    not_lt.mp fun hlt ↦ hz₀_not (hball_sub (mem_image_of_mem φ (mem_ball_zero_iff.mpr hlt)))
  have hUR_open : IsOpen (Metric.ball (0 : ℂ) 1 ∩ φ ⁻¹' (q '' Metric.ball 0 R)) :=
    hφ.continuousOn.isOpen_inter_preimage isOpen_ball
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq hq_inj)
  obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_subset_open_of_closedBall_subset hr₀_pos.le hUR_open
    fun z hz ↦ ⟨Metric.closedBall_subset_ball hr₀_lt hz,
      (Set.image_mono (Metric.closedBall_subset_ball hR)) (hcb_sub (mem_image_of_mem φ hz))⟩
  let ρ : ℝ := min (r₀ + ε) ((r₀ + 1) / 2)
  have hr₀_lt_ρ : r₀ < ρ := lt_min (by linarith) (by linarith)
  have hρ_le1 : ρ ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hφ_maps_ρ : Set.MapsTo φ (Metric.ball 0 ρ) (q '' Metric.ball 0 R) := fun z hz ↦
    (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2
  let ω : ℂ → ℂ := Function.invFunOn q (Metric.ball 0 R) ∘ φ
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 ρ) :=
    (DifferentiableOn.invFunOn hq isOpen_ball hq_inj).comp
      (hφ.mono (Metric.ball_subset_ball hρ_le1)) hφ_maps_ρ
  have hω0 : ω 0 = 0 := by
    simp only [ω, Function.comp_apply, h0]
    exact hq_inj.leftInvOn_invFunOn (mem_ball_self (zero_lt_one.trans hR))
  have hω_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, ‖ω z‖ ≤ 1 := fun z hz ↦ by
    obtain ⟨w, hw_cb, hqw⟩ := hcb_sub (mem_image_of_mem φ hz)
    have hωz : ω z = w := by
      simpa [ω, hqw] using hq_inj.leftInvOn_invFunOn (Metric.closedBall_subset_ball hR hw_cb)
    rw [hωz]; exact mem_closedBall_zero_iff.mp hw_cb
  have hqω_eq : ∀ z ∈ Metric.ball (0 : ℂ) ρ, q (ω z) = φ z := fun z hz ↦
    Function.invFunOn_eq (hφ_maps_ρ hz)
  have hz₀_ρ : z₀ ∈ Metric.ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀_lt_ρ
  have hωz₀_norm : ‖ω z₀‖ = 1 := le_antisymm (hω_cb z₀ hz₀_cb) <| not_lt.mp fun hlt ↦
    hz₀_not ⟨ω z₀, mem_ball_zero_iff.mpr hlt, hqω_eq z₀ hz₀_ρ⟩
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨m, hm1, hm_eq⟩ := jacks_lemma hr₀_pos hr₀_lt_ρ hω_diff hω0 hz₀_norm
    (fun z hz ↦ (hω_cb z hz).trans_eq hωz₀_norm.symm) hωz₀_ne
  refine ⟨z₀, Metric.closedBall_subset_ball hr₀_lt hz₀_cb, ω z₀, m,
    norm_pos_iff.mp (hz₀_norm ▸ hr₀_pos), hωz₀_norm, hm1, (hqω_eq z₀ hz₀_ρ).symm, ?_⟩
  have hcomp_d : HasDerivAt (fun z ↦ q (ω z)) (deriv q (ω z₀) * deriv ω z₀) z₀ :=
    (hq.differentiableAt (isOpen_ball.mem_nhds
      (by rw [mem_ball_zero_iff, hωz₀_norm]; exact hR))).hasDerivAt.comp z₀
        (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ρ)).hasDerivAt
  have hφ_deriv : deriv φ z₀ = deriv q (ω z₀) * deriv ω z₀ := by
    have hev : φ =ᶠ[𝓝 z₀] fun z ↦ q (ω z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ρ) fun z hz ↦ (hqω_eq z hz).symm
    rw [hev.deriv_eq, hcomp_d.deriv]
  rw [hφ_deriv]; linear_combination deriv q (ω z₀) * ((div_eq_iff hωz₀_ne).mp hm_eq)

/-- **General first-order differential subordination with convex dominant.** Suppose `h` is convex
and univalent on `Metric.ball (0 : ℂ) 1`, `0 < (F (h z)).re` for all `z ∈ Metric.ball (0 : ℂ) 1`,
`q` is a univalent holomorphic solution of `q z + z * deriv q z / F (q z) = h z` with `q 0 = h 0`,
and `φ` is holomorphic on `Metric.ball (0 : ℂ) 1` with `φ 0 = h 0` satisfying
`φ z + z * deriv φ z / F (φ z) ≺ h`. Then `φ ≺ q` and `q ≺ h`. -/
theorem isSubordinate_of_ode_convex_image {F h φ q : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh_inj : Set.InjOn h (Metric.ball 0 1))
    (hh_conv : Convex ℝ (h '' Metric.ball 0 1))
    (hF_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (F (h z)).re)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq_inj : Set.InjOn q (Metric.ball 0 1))
    (hq0 : q 0 = h 0)
    (hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / F (q z) = h z)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = h 0)
    (hsub : IsSubordinate (fun z ↦ φ z + z * deriv φ z / F (φ z)) h) :
    IsSubordinate φ q ∧ IsSubordinate q h := by
  have hscale : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      IsSubordinate (fun z ↦ φ ((r : ℂ) * z)) (fun z ↦ q ((r : ℂ) * z)) ∧
      IsSubordinate (fun z ↦ q ((r : ℂ) * z)) (fun z ↦ h ((r : ℂ) * z)) := by
    intro r hr
    let R : ℝ := r⁻¹
    have hR : 1 < R := (one_lt_inv₀ hr.1).mpr hr.2
    have hmaps_R : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 R) (Metric.ball 0 1) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr.1).trans_eq
          (mul_inv_cancel₀ hr.1.ne')
    have hmaps_1 : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 r) :=
      fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
        exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.mp hz)
    let h_r : ℂ → ℂ := fun z ↦ h ((r : ℂ) * z)
    let q_r : ℂ → ℂ := fun z ↦ q ((r : ℂ) * z)
    let φ_r : ℂ → ℂ := fun z ↦ φ ((r : ℂ) * z)
    have hmul_d : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 R) :=
      (differentiableOn_const (r : ℂ)).mul differentiableOn_id
    have hh_r := hh.comp hmul_d hmaps_R
    have hq_r := hq.comp hmul_d hmaps_R
    have hφ_r := hφ.comp (hmul_d.mono (Metric.ball_subset_ball hR.le))
      (hmaps_R.mono_left (Metric.ball_subset_ball hR.le))
    have hrc_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    have hh_r_inj : Set.InjOn h_r (Metric.ball 0 R) := fun z₁ hz₁ z₂ hz₂ heq ↦
      mul_left_cancel₀ hrc_ne (hh_inj (hmaps_R hz₁) (hmaps_R hz₂) heq)
    have hq_r_inj : Set.InjOn q_r (Metric.ball 0 R) := fun z₁ hz₁ z₂ hz₂ heq ↦
      mul_left_cancel₀ hrc_ne (hq_inj (hmaps_R hz₁) (hmaps_R hz₂) heq)
    have hderiv_s : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 1) →
        ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) R →
        z * deriv (fun w ↦ f ((r : ℂ) * w)) z = ((r : ℂ) * z) * deriv f ((r : ℂ) * z) := by
      intro f hf z hz
      have hd : HasDerivAt (fun w ↦ f ((r : ℂ) * w)) (deriv f ((r : ℂ) * z) * (r : ℂ)) z :=
        (hf.differentiableAt (isOpen_ball.mem_nhds (hmaps_R hz))).hasDerivAt.comp z
          (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
      rw [hd.deriv]; ring
    have hqr_sub_hr : IsSubordinate q_r h_r := by
      by_contra hnot
      obtain ⟨z₀, hz₀, ζ₀, m, -, hζ₀_norm, hm1, hqz₀, hderiv_eq⟩ :=
        exists_mem_ball_sphere_mul_deriv_eq_of_not_isSubordinate hR hh_r hh_r_inj
          (hq_r.mono (Metric.ball_subset_ball hR.le)) (by simp [hq0]) hnot
      have hζ₀_R : ζ₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hζ₀_norm]; exact hR
      have hrz₀ : (r : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r := hmaps_1 hz₀
      have hrζ₀_norm : ‖(r : ℂ) * ζ₀‖ = r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le, hζ₀_norm, mul_one]
      have hrζ₀_1 : (r : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hrζ₀_norm]; exact hr.2
      have hnonpos := re_conj_mul_deriv_mul_sub_nonpos_of_convex_image hh hh_inj hh_conv hr
        hrζ₀_norm (mem_image_of_mem h hrz₀)
      have hsub_eq : h ((r : ℂ) * z₀) - h ((r : ℂ) * ζ₀) =
          (m : ℂ) * (F (h ((r : ℂ) * ζ₀)))⁻¹ * (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) := by
        have h1 := hq_ode ((r : ℂ) * z₀) (Metric.ball_subset_ball hr.2.le hrz₀)
        have h2 : ((r : ℂ) * z₀) * deriv q ((r : ℂ) * z₀) =
            (m : ℂ) * (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) := by
          rw [← hderiv_s hq (Metric.ball_subset_ball hR.le hz₀), ← hderiv_s hh hζ₀_R]
          exact hderiv_eq
        rw [← h1, show q ((r : ℂ) * z₀) = h ((r : ℂ) * ζ₀) from hqz₀, h2]; ring
      have hcz : starRingEnd ℂ (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) *
          (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) =
          (normSq (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) : ℂ) := by rw [mul_comm, mul_conj]
      have hpos : 0 < (starRingEnd ℂ (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) *
          (h ((r : ℂ) * z₀) - h ((r : ℂ) * ζ₀))).re := by
        rw [hsub_eq, show starRingEnd ℂ (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) *
            ((m : ℂ) * (F (h ((r : ℂ) * ζ₀)))⁻¹ * (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀))) =
            ((m * normSq (((r : ℂ) * ζ₀) * deriv h ((r : ℂ) * ζ₀)) : ℝ) : ℂ) *
              (F (h ((r : ℂ) * ζ₀)))⁻¹ by
          push_cast; linear_combination ((m : ℂ) * (F (h ((r : ℂ) * ζ₀)))⁻¹) * hcz,
          re_ofReal_mul, inv_re]
        have hne1 := mul_ne_zero (norm_pos_iff.mp (hrζ₀_norm ▸ hr.1))
          (TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hh_inj hrζ₀_1)
        have hF_re := hF_pos _ hrζ₀_1
        have hF_ne : F (h ((r : ℂ) * ζ₀)) ≠ 0 := fun h0 ↦ by simp [h0] at hF_re
        have := normSq_pos.mpr hne1; have := normSq_pos.mpr hF_ne; positivity
      linarith
    have hφr_sub_qr : IsSubordinate φ_r q_r := by
      by_contra hnot
      obtain ⟨z₀, hz₀, ζ₀, m, -, hζ₀_norm, hm1, hφz₀, hderiv_eq⟩ :=
        exists_mem_ball_sphere_mul_deriv_eq_of_not_isSubordinate hR hq_r hq_r_inj hφ_r
          (by simp [hφ0, hq0]) hnot
      have hζ₀_R : ζ₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hζ₀_norm]; exact hR
      have hrz₀ : (r : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r := hmaps_1 hz₀
      have hrζ₀_norm : ‖(r : ℂ) * ζ₀‖ = r := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le, hζ₀_norm, mul_one]
      have hrζ₀_1 : (r : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hrζ₀_norm]; exact hr.2
      obtain ⟨ω, hω, hω_eq⟩ := isSubordinate_iff.mp hsub
      let w : ℂ := φ ((r : ℂ) * z₀) +
        ((r : ℂ) * z₀) * deriv φ ((r : ℂ) * z₀) / F (φ ((r : ℂ) * z₀))
      have hw_mem : w ∈ h '' Metric.ball 0 r := by
        have hrz₀_1 := Metric.ball_subset_ball hr.2.le hrz₀
        exact ⟨ω ((r : ℂ) * z₀), mem_ball_zero_iff.mpr
          ((hω.norm_le_norm hrz₀_1).trans_lt (mem_ball_zero_iff.mp hrz₀)), (hω_eq hrz₀_1).symm⟩
      have hw_eq : w = q ((r : ℂ) * ζ₀) + (m : ℂ) * (h ((r : ℂ) * ζ₀) - q ((r : ℂ) * ζ₀)) := by
        have h1 : ((r : ℂ) * z₀) * deriv φ ((r : ℂ) * z₀) =
            (m : ℂ) * (((r : ℂ) * ζ₀) * deriv q ((r : ℂ) * ζ₀)) := by
          rw [← hderiv_s hφ (Metric.ball_subset_ball hR.le hz₀), ← hderiv_s hq hζ₀_R]
          exact hderiv_eq
        dsimp only [w]; rw [show φ ((r : ℂ) * z₀) = q ((r : ℂ) * ζ₀) from hφz₀, h1, mul_div_assoc]
        linear_combination (m : ℂ) * hq_ode ((r : ℂ) * ζ₀) hrζ₀_1
      have hcombo : (1 - m⁻¹) • q ((r : ℂ) * ζ₀) + m⁻¹ • w = h ((r : ℂ) * ζ₀) := by
        rw [hw_eq]; simp only [Complex.real_smul]; push_cast
        field_simp [ofReal_ne_zero.mpr (by linarith : (0 : ℝ) < m).ne']; ring
      have hqr_img : q_r '' Metric.ball 0 1 ⊆ h '' Metric.ball 0 r :=
        hqr_sub_hr.image_subset.trans (by
          rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem h (hmaps_1 hz))
      have hqζ₀_cl : q ((r : ℂ) * ζ₀) ∈ closure (h '' Metric.ball 0 r) :=
        closure_mono hqr_img <| mem_closure_image_of_continuousAt
          (hq_r.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ₀_R))
          (by rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, hζ₀_norm])
      have hUr_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
        (hh.mono (Metric.ball_subset_ball hr.2.le)) (hh_inj.mono (Metric.ball_subset_ball hr.2.le))
      obtain ⟨z', hz'_r, hz'_eq⟩ := hcombo ▸ combo_mem_open_convex_of_mem_closure hUr_open
        (convex_image_ball_of_convex_image_ball hh hh_inj hh_conv hr) hqζ₀_cl hw_mem
        (inv_pos.mpr (by linarith)) (inv_le_one_of_one_le₀ hm1)
      have hlt : ‖z'‖ < r := mem_ball_zero_iff.mp hz'_r
      rw [hh_inj (Metric.ball_subset_ball hr.2.le hz'_r) hrζ₀_1 hz'_eq, hrζ₀_norm] at hlt
      exact lt_irrefl r hlt
    exact ⟨hφr_sub_qr, hqr_sub_hr⟩
  have hsub_of_scale : ∀ {f g : ℂ → ℂ},
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        IsSubordinate (fun z ↦ f ((r : ℂ) * z)) (fun z ↦ g ((r : ℂ) * z))) →
      f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1 := by
    intro f g hs
    rintro _ ⟨z, hz, rfl⟩
    let r : ℝ := (‖z‖ + 1) / 2
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [r]; linarith [norm_nonneg z], by dsimp [r]; linarith⟩
    have hzr : z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hr.1.le, div_lt_one hr.1]
      dsimp [r]; linarith
    obtain ⟨w, hw, hw_eq⟩ := (hs r hr).image_subset (mem_image_of_mem _ hzr)
    refine ⟨(r : ℂ) * w, ?_,
      by simpa [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.1.ne')] using hw_eq⟩
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.mp hw)).trans hr.2
  exact ⟨isSubordinate_of_injOn hφ hq hq_inj (hφ0.trans hq0.symm)
      (hsub_of_scale fun _ hr ↦ (hscale hr).1),
    isSubordinate_of_injOn hq hh hh_inj hq0 (hsub_of_scale fun _ hr ↦ (hscale hr).2)⟩

end FundamentalLemma

/-! ### Section 3: Sharpness Witness for Non-Convex Images -/

section Witnesses

/-- **Sharpness witness for the converse of Study's criterion:** for the non-convex univalent
map `h z = (1 + z) ^ 2`, `(1 + z * deriv (deriv h) z / deriv h z).re` fails to be positive on
`Metric.ball (0 : ℂ) 1` (evaluating to `-2` at `z = -3 / 4`). -/
theorem not_re_one_add_mul_deriv_div_pos_one_add_sq :
    ∃ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + z * deriv (deriv (fun w : ℂ ↦ (1 + w) ^ 2)) z /
        deriv (fun w : ℂ ↦ (1 + w) ^ 2) z).re ≤ 0 := by
  refine ⟨(-3 / 4 : ℂ), by rw [mem_ball_zero_iff]; norm_num, ?_⟩
  have hd1 : deriv (fun w : ℂ ↦ (1 + w) ^ 2) = fun w : ℂ ↦ 2 * (1 + w) := funext fun w ↦ by
    have h : HasDerivAt (fun u : ℂ ↦ (1 + u) ^ 2) (2 * (1 + w) ^ (2 - 1) * 1) w :=
      ((hasDerivAt_id w).const_add 1).pow 2
    simpa [mul_comm] using h.deriv
  have hd2 : deriv (deriv (fun w : ℂ ↦ (1 + w) ^ 2)) (-3 / 4 : ℂ) = 2 := by
    rw [hd1]
    exact (by simpa using (((hasDerivAt_id (-3 / 4 : ℂ)).const_add 1).const_mul 2) :
      HasDerivAt _ _ _).deriv
  rw [hd2, hd1]; norm_num

end Witnesses

end Complex
