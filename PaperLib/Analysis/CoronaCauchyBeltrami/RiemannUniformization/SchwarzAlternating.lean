/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.GreenFunction
import Mathlib.Analysis.Normed.Group.FunctionSeries

public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped Manifold

section SchwarzAlternating

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

private lemma cont_comp_symm {p : S} (d : CoordDisc S p) {h : S → ℝ} {r : ℝ} (hr : r ≤ 2)
    (hh : ContinuousOn h (d.circle r)) : ContinuousOn (h ∘ d.chart.symm) (sphere (0 : ℂ) r) :=
  hh.comp (d.chart.continuousOn_symm.mono
    (sphere_subset_closedBall.trans (d.closedBall_subset_target hr))) fun z hz ↦ ⟨z, hz, rfl⟩

private lemma circleInt_symm {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) : CircleIntegrable (h ∘ d.chart.symm) 0 1 :=
  (abs_one (α := ℝ) ▸ cont_comp_symm d (by norm_num) hh).circleIntegrable'

private lemma exists_min_max_circle {p : S} (d : CoordDisc S p) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    {f : S → ℝ} (hf : ContinuousOn f (d.circle r)) :
    ∃ x₁ ∈ d.circle r, ∃ x₂ ∈ d.circle r, ∀ x ∈ d.circle r, f x₁ ≤ f x ∧ f x ≤ f x₂ := by
  have hne : (d.circle r).Nonempty := ⟨d.chart.symm r, r, by simp [hr0], rfl⟩
  obtain ⟨x₁, hx₁, hmin⟩ := (d.isCompact_circle hr2).exists_isMinOn hne hf
  obtain ⟨x₂, hx₂, hmax⟩ := (d.isCompact_circle hr2).exists_isMaxOn hne hf
  exact ⟨x₁, hx₁, x₂, hx₂, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private lemma closedDisc_eq_union {p : S} (d : CoordDisc S p) {r : ℝ} (hr : r ≤ 2) :
    d.closedDisc r = d.disc r ∪ d.circle r := by
  ext x
  simp [d.mem_closedDisc_iff hr, d.mem_disc_iff hr, d.mem_circle_iff hr, le_iff_lt_or_eq,
    and_or_left]

private lemma compl_disc_eq {p : S} (d : CoordDisc S p) {r : ℝ} (hr : r ≤ 2) :
    (d.disc r)ᶜ = (d.closedDisc r)ᶜ ∪ d.circle r := by
  ext x
  by_cases hx : x ∈ d.chart.source <;>
    simp [d.mem_disc_iff hr, d.mem_closedDisc_iff hr, d.mem_circle_iff hr, hx, not_lt,
      le_iff_lt_or_eq, eq_comm]
  tauto

private lemma chart_mem_ball_one {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart x ∈ ball (0 : ℂ) |(1 : ℝ)| := by
  simpa using ((d.mem_disc_iff (by norm_num)).mp hx).2

lemma continuousOn_discLift_closedDisc {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) :
    ContinuousOn (discLift d h) (d.closedDisc 1) := by
  have hde := closedDisc_eq_union d (r := 1) (by norm_num)
  intro x hx
  by_cases hxD : x ∈ d.disc 1
  · exact ((discLift_harmonicOn d hh).continuousOn.continuousAt
      ((d.isOpen_disc (by norm_num)).mem_nhds hxD)).continuousWithinAt
  · have hxC : x ∈ d.circle 1 := (hde ▸ hx).resolve_left hxD
    obtain ⟨hxs, hxn⟩ := (d.mem_circle_iff (by norm_num)).mp hxC
    rw [hde]
    simp_rw [continuousWithinAt_union, ContinuousWithinAt, discLift_eq_of_notMem d h hxD]
    refine ⟨?_, (hh x hxC).congr' (eventually_of_mem self_mem_nhdsWithin fun y hy ↦
      (discLift_eq_of_notMem d h fun hD ↦ by
        linarith [((d.mem_disc_iff (by norm_num)).mp hD).2,
          ((d.mem_circle_iff (by norm_num)).mp hy).2]).symm)⟩
    have hlim := TauCeti.tendsto_planarPoissonIntegral
      (abs_one (α := ℝ) ▸ cont_comp_symm d (by norm_num) hh) (by simpa using hxn)
    have hct : Tendsto d.chart (𝓝[d.disc 1] x) (𝓝[ball (0 : ℂ) |(1 : ℝ)|] (d.chart x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((d.chart.continuousAt hxs).mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ chart_mem_ball_one d hy)
    simpa [d.chart.left_inv hxs] using (hlim.comp hct).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (discLift_eq_of_mem d h hy).symm)

private lemma discLift_add {p : S} (d : CoordDisc S p) {h₁ h₂ : S → ℝ}
    (hh₁ : ContinuousOn h₁ (d.circle 1)) (hh₂ : ContinuousOn h₂ (d.circle 1)) (x : S) :
    discLift d (h₁ + h₂) x = discLift d h₁ x + discLift d h₂ x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx]
    exact TauCeti.planarPoissonIntegral_add (circleInt_symm d hh₁) (circleInt_symm d hh₂)
      (by simpa using ((d.mem_disc_iff (by norm_num)).mp hx).2.ne)
  · simp [discLift_eq_of_notMem d _ hx]

private lemma discLift_smul {p : S} (d : CoordDisc S p) (a : ℝ) (h : S → ℝ) (x : S) :
    discLift d (a • h) x = a * discLift d h x := by
  by_cases hx : x ∈ d.disc 1
  · rw [discLift_eq_of_mem d _ hx, discLift_eq_of_mem d _ hx]
    exact TauCeti.planarPoissonIntegral_smul a (h ∘ d.chart.symm) 0 1 (d.chart x)
  · simp [discLift_eq_of_notMem d _ hx]

private lemma discLift_le_of_circle {p : S} (d : CoordDisc S p) {h : S → ℝ} {M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, h x ≤ M)
    {x : S} (hx : x ∈ d.disc 1) : discLift d h x ≤ M := by
  rw [discLift_eq_of_mem d h hx, ← TauCeti.planarPoissonIntegral_const (chart_mem_ball_one d hx) M]
  exact TauCeti.planarPoissonIntegral_mono (circleInt_symm d hh) (circleIntegrable_const M 0 1)
    (chart_mem_ball_one d hx) fun z hz ↦ hb _ ⟨z, by rwa [abs_one] at hz, rfl⟩

private lemma discLift_bounds {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M)
    {x : S} (hx : x ∈ d.closedDisc 1) :
    m ≤ discLift d h x ∧ discLift d h x ≤ M := by
  by_cases hxD : x ∈ d.disc 1
  · have hlo := discLift_le_of_circle d (hh.const_smul (-1 : ℝ)) (M := -m)
      (fun y hy ↦ by simpa using (hb y hy).1) hxD
    rw [discLift_smul] at hlo
    exact ⟨by linarith, discLift_le_of_circle d hh (fun y hy ↦ (hb y hy).2) hxD⟩
  · rw [discLift_eq_of_notMem d h hxD]
    exact hb x ((closedDisc_eq_union d (r := 1) (by norm_num) ▸ hx).resolve_left hxD)

private lemma le_of_limsup_le_circle (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hu_sub : SurfaceSubharmonicOn u (d.closedDisc (1 / 2))ᶜ)
    (hu_bdd : ∃ B : ℝ, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, u x ≤ B)
    {M : ℝ} (hlim : ∀ ξ ∈ d.circle (1 / 2), ∀ ε > 0,
      ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, u x ≤ M + ε) :
    ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, u x ≤ M := by
  intro x hxW
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let U : Set S := {y : S | ∀ᶠ z in 𝓝 y, z ∈ (d.closedDisc (1 / 2))ᶜ → u z ≤ M + ε}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h ↦ h.eventually_nhds
  let O : Set ℂ := ball (0 : ℂ) 1 ∩ d.chart.symm ⁻¹' U
  have hOo : IsOpen O := (d.chart.continuousOn_symm.mono
    (d.ball_subset_target (by norm_num))).isOpen_inter_preimage isOpen_ball hUo
  have hsphO : sphere (0 : ℂ) (1 / 2) ⊆ O := fun z hz ↦
    ⟨by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; norm_num,
      eventually_nhdsWithin_iff.mp (hlim _ ⟨z, hz, rfl⟩ ε hε)⟩
  obtain ⟨w, ⟨⟨hw1, hw2⟩, hwO⟩, hmin⟩ :=
    (((isCompact_closedBall (0 : ℂ) 1).diff (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))).diff
      hOo).exists_isMinOn
      ⟨(1 : ℂ), ⟨by simp, by simp; norm_num⟩, fun h ↦ by simpa using h.1⟩
      continuous_norm.continuousOn
  have hw_gt : 1 / 2 < ‖w‖ := lt_of_le_of_ne (not_lt.mp (by simpa using hw2)) fun h ↦
    hwO (hsphO (mem_sphere_zero_iff_norm.mpr h.symm))
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw1
  let r := (1 / 2 + ‖w‖) / 2
  have hr : 1 / 2 < r ∧ r < 1 := ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hA : ∀ y ∈ d.closedDisc r, y ∈ (d.closedDisc (1 / 2))ᶜ → u y ≤ M + ε := fun y hy hyW ↦ by
    obtain ⟨hys, hle⟩ := (d.mem_closedDisc_iff (by linarith)).mp hy
    have hgt : 1 / 2 < ‖d.chart y‖ := not_le.mp fun h ↦
      hyW ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hys, h⟩)
    have hzO : d.chart y ∈ O := by_contra fun hzO ↦ by
      have : ‖w‖ ≤ ‖d.chart y‖ := hmin ⟨⟨mem_closedBall_zero_iff.mpr (by linarith),
        by simp; linarith⟩, hzO⟩
      dsimp only [r] at hle; linarith
    exact (by simpa [d.chart.left_inv hys] using hzO.2 : y ∈ U).self_of_nhds hyW
  by_cases hxDr : x ∈ d.disc r
  · exact hA x (d.disc_subset_closedDisc r hxDr) hxW
  · have hr_sub : (d.disc r)ᶜ ⊆ (d.closedDisc (1 / 2))ᶜ :=
      compl_subset_compl.mpr (image_mono (closedBall_subset_ball hr.1))
    exact hMP p d r (by linarith) (by linarith) u
      (hu_sub.mono ((compl_subset_compl.mpr (d.disc_subset_closedDisc r)).trans hr_sub))
      (hu_sub.1.mono hr_sub) (hu_bdd.imp fun B hB y hy ↦ hB y (hr_sub hy)) (M + ε)
      (fun y hy ↦ hA y (d.circle_subset_closedDisc r hy) fun hcl ↦ by
        linarith [((d.mem_circle_iff (by linarith)).mp hy).2,
          ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2]) x hxDr

private lemma exists_ext_barrier [T2Space S] {p : S} (d : CoordDisc S p) {g : S → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) (hmM : ∀ η ∈ d.circle (1 / 2), m ≤ g η ∧ g η ≤ M)
    {ξ : S} (hξ : ξ ∈ d.circle (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : S → ℝ,
      (∀ v, SurfaceSubharmonicOn v (d.closedDisc (1 / 2))ᶜ →
        SurfaceSubharmonicOn (v + b) (d.closedDisc (1 / 2))ᶜ) ∧
      (∃ B, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, b x ≤ B) ∧
      (∀ η ∈ d.circle (1 / 2), ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] η, b x ≤ g η) ∧
      (∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, g ξ - ε < b x) := by
  obtain ⟨hξ_src, hξ_norm⟩ := (d.mem_circle_iff (by norm_num)).mp hξ
  let w₀ := d.chart ξ
  have hw0 : w₀ ≠ 0 := fun h ↦ by simp [w₀, h] at hξ_norm
  let β : ℂ → ℝ := fun z ↦ (1 - w₀ / z).re
  have hβ_eq : ∀ z : ℂ, z ≠ 0 → β z * (2 * ‖z‖ ^ 2) = ‖z‖ ^ 2 - 1 / 4 + ‖z - w₀‖ ^ 2 :=
    fun z hz ↦ by
      have h1 : Complex.normSq w₀ = 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq, show ‖w₀‖ = 1 / 2 from hξ_norm]; norm_num
      simp only [β, Complex.sub_re, Complex.one_re, Complex.div_re, ← Complex.normSq_eq_norm_sq]
      field_simp [(Complex.normSq_pos.mpr hz).ne']
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h1 ⊢
      ring_nf at h1 ⊢; linarith
  have hβ_nn : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → 0 ≤ β z := fun z hz ↦ by
    have := hβ_eq z (norm_ne_zero_iff.mp (by linarith))
    nlinarith [sq_nonneg (‖z‖ - 1 / 2), sq_nonneg ‖z - w₀‖]
  obtain ⟨δ₀, hδ₀, hδ₀_g⟩ := Metric.continuousWithinAt_iff.mp
    (cont_comp_symm d (by norm_num) hg w₀ (mem_sphere_zero_iff_norm.mpr hξ_norm))
    (ε / 2) (half_pos hε)
  let δ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  let A := 2 * (M - m + 1) / δ ^ 2
  have hA_pos : 0 < A := div_pos (by linarith [hmM ξ hξ]) (sq_pos_of_pos hδ_pos)
  let φ : ℂ → ℝ := fun z ↦ g ξ - ε / 2 - A * β z
  have hφ_harm : HarmonicOnNhd φ ({0}ᶜ : Set ℂ) :=
    (harmonicOnNhd_const _).sub (HarmonicOnNhd.const_smul (c := A) fun _ hz ↦
      (analyticAt_const.sub (analyticAt_const.div analyticAt_id hz)).harmonicAt_re)
  have hφ_far : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → δ ≤ ‖z - w₀‖ → φ z < m := fun z hz1 hz2 hzw ↦ by
    have := hβ_eq z (norm_ne_zero_iff.mp (by linarith))
    have h3 : δ ^ 2 / 2 ≤ β z := by
      nlinarith [sq_nonneg (‖z‖ - 1 / 2), sq_nonneg (‖z - w₀‖ - δ),
        mul_le_mul_of_nonneg_left (show ‖z‖ ^ 2 ≤ 1 by nlinarith) (hβ_nn z hz1)]
    have h4 := mul_le_mul_of_nonneg_left h3 hA_pos.le
    rw [show A * (δ ^ 2 / 2) = M - m + 1 by dsimp only [A]; field_simp] at h4
    dsimp only [φ]; linarith [(hmM ξ hξ).2]
  have hφ_c : ∀ {y}, y ∈ d.chart.source → d.chart y ≠ 0 → ContinuousAt (fun x ↦ φ (d.chart x)) y :=
    fun hys h0 ↦ (hφ_harm _ h0).1.continuousAt.comp (d.chart.continuousAt hys)
  let b : S → ℝ :=
    fun x ↦ @ite _ (x ∈ d.disc 1) (Classical.propDecidable _) (max (φ (d.chart x)) m) m
  have hb_max : ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, b x ≤ max (g ξ - ε / 2) m := fun x hxW ↦ by
    by_cases hxD : x ∈ d.disc 1
    · simp only [b, ite_eq_left hxD]
      have := hβ_nn (d.chart x) (not_le.mp fun h ↦ hxW ((d.mem_closedDisc_iff (by norm_num)).mpr
        ⟨d.disc_subset_source (by norm_num) hxD, h⟩)).le
      exact max_le_max (by dsimp only [φ]; nlinarith) le_rfl
    · simp [b, ite_eq_right hxD]
  refine ⟨b, fun v hv ↦ ?_, ⟨_, hb_max⟩, fun η hη ↦ ?_, ?_⟩
  · have hW₂_cl : IsClosed (d.closedDisc (1 / 2)) := (d.isCompact_closedDisc (by norm_num)).isClosed
    have hne0 : ∀ {y}, y ∈ d.chart.source → y ∈ (d.closedDisc (1 / 2))ᶜ → d.chart y ≠ 0 :=
      fun hys hyW h0 ↦ hyW ((d.mem_closedDisc_iff (by norm_num)).mpr ⟨hys, by simp [h0]⟩)
    have hadd : ∀ {V}, IsOpen V → V ⊆ (d.closedDisc (1 / 2))ᶜ →
        (∀ y ∈ V, b y = m) → SurfaceSubharmonicOn (v + b) V := fun hVo hsub heq ↦
      ((hv.mono hsub).sub_harmonicOn hVo (surfaceHarmonicOn_const (-m) _)).congr hVo
        fun y hy ↦ by simp [heq y hy]
    refine surfaceSubharmonicOn_of_open_cover fun x hxW ↦ ?_
    by_cases hxD : x ∈ d.disc 1
    · let U₁ := d.disc 1 \ d.closedDisc (1 / 2)
      have hU₁o : IsOpen U₁ := (d.isOpen_disc (by norm_num)).sdiff hW₂_cl
      have hφs : SurfaceHarmonicOn (fun y ↦ φ (d.chart y)) U₁ :=
        surfaceHarmonicOn_of_locally fun y ⟨hyD, hyW⟩ ↦
          have hys := d.disc_subset_source (by norm_num) hyD
          ⟨d.chart, d.mem_atlas, hys,
            (harmonicAt_congr_nhds <| Eventually.mono (d.chart.open_target.mem_nhds
              (d.chart.map_source hys)) fun z hz ↦ congrArg φ (d.chart.right_inv hz)).2
            (hφ_harm _ (hne0 hys hyW))⟩
      have hv₁ : SurfaceSubharmonicOn v U₁ := hv.mono fun _ h ↦ h.2
      refine ⟨U₁, hU₁o, ⟨hxD, hxW⟩, fun _ h ↦ h.2,
        ((hv₁.sub_harmonicOn hU₁o hφs.neg).sup hU₁o
          (hv₁.sub_harmonicOn hU₁o (surfaceHarmonicOn_const (-m) U₁))).congr hU₁o fun y hy ↦ ?_⟩
      simp only [b, Pi.add_apply, ite_eq_left hy.1, Pi.sup_apply, Pi.sub_apply, sub_neg_eq_add]
      exact (max_add_add_left (v y) (φ (d.chart y)) m).symm
    · by_cases hxcl : x ∈ d.closedDisc 1
      · let A₀ := d.chart.source \ d.closedDisc (1 / 2)
        have hAo : IsOpen A₀ := d.chart.open_source.sdiff hW₂_cl
        let V := {y ∈ A₀ | φ (d.chart y) < m}
        have hVo : IsOpen V := ContinuousOn.isOpen_inter_preimage (s := A₀)
          (fun y hy ↦ (hφ_c hy.1 (hne0 hy.1 hy.2)).continuousWithinAt) hAo isOpen_Iio
        obtain ⟨hxs, hxn⟩ := (d.mem_circle_iff (by norm_num)).mp
          ((closedDisc_eq_union d (r := 1) (by norm_num) ▸ hxcl).resolve_left hxD)
        refine ⟨V, hVo, ⟨⟨hxs, hxW⟩, hφ_far _ (by linarith) hxn.le
          (by linarith [norm_sub_norm_le (d.chart x) w₀])⟩, fun _ h ↦ h.1.2,
          hadd hVo (fun _ h ↦ h.1.2) fun y hy ↦ by
            by_cases hyD : y ∈ d.disc 1 <;> simp [b, hyD, max_eq_right hy.2.le]⟩
      · have hVo : IsOpen (d.closedDisc 1)ᶜ :=
          (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
        have hsub : (d.closedDisc 1)ᶜ ⊆ (d.closedDisc (1 / 2))ᶜ :=
          compl_subset_compl.mpr (image_mono (closedBall_subset_closedBall (by norm_num)))
        exact ⟨(d.closedDisc 1)ᶜ, hVo, hxcl, hsub, hadd hVo hsub fun y hy ↦
          ite_eq_right fun hD ↦ hy (d.disc_subset_closedDisc 1 hD)⟩
  · obtain ⟨hη_src, hη_norm⟩ := (d.mem_circle_iff (by norm_num)).mp hη
    by_cases hnear : ‖d.chart η - w₀‖ < δ
    · have h1 := hδ₀_g (mem_sphere_zero_iff_norm.mpr hη_norm)
        (by rw [dist_eq_norm]; exact hnear.trans_le (min_le_left _ _))
      simp only [comp_apply, w₀, d.chart.left_inv hη_src, d.chart.left_inv hξ_src,
        Real.dist_eq, abs_lt] at h1
      exact eventually_of_mem self_mem_nhdsWithin fun x hxW ↦
        (hb_max x hxW).trans (max_le (by linarith) (hmM η hη).1)
    · filter_upwards [nhdsWithin_le_nhds <|
        (hφ_c hη_src fun h ↦ by simp [h] at hη_norm).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (hφ_far _ hη_norm.ge (by linarith) (not_lt.mp hnear)))] with x hx
      by_cases hxD : x ∈ d.disc 1 <;> simp [b, hxD, max_eq_right hx.le, (hmM η hη).1]
  · filter_upwards [nhdsWithin_le_nhds <| (hφ_c hξ_src hw0).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by change g ξ - ε < φ w₀; simp [φ, β, div_self hw0]; linarith)),
      nhdsWithin_le_nhds <| (d.isOpen_disc (r := 1) (by norm_num)).mem_nhds
        ((d.mem_disc_iff (by norm_num)).mpr ⟨hξ_src, by linarith⟩)] with x hxφ hxD
    simp only [b, ite_eq_left hxD]
    exact hxφ.trans_le (le_max_left _ _)

private def extDirichletFamily {p : S} (d : CoordDisc S p) (g : S → ℝ) : Set (S → ℝ) :=
  {v : S → ℝ | SurfaceSubharmonicOn v (d.closedDisc (1 / 2))ᶜ ∧
    (∃ B : ℝ, ∀ x ∈ (d.closedDisc (1 / 2))ᶜ, v x ≤ B) ∧
    ∀ ξ ∈ d.circle (1 / 2), ∀ ε > 0,
      ∀ᶠ x in 𝓝[(d.closedDisc (1 / 2))ᶜ] ξ, v x ≤ g ξ + ε}

/-- Exterior Dirichlet solution on `(d.disc (1 / 2))ᶜ` with boundary data `g`. -/
def extDirichlet {p : S} (d : CoordDisc S p) (g : S → ℝ) (x : S) : ℝ :=
  @ite _ (x ∈ (d.closedDisc (1 / 2))ᶜ) (Classical.propDecidable _)
    (perronSup (extDirichletFamily d g) x) (g x)

lemma extDirichlet_eq_of_mem_circle {p : S} (d : CoordDisc S p) (g : S → ℝ) {x : S}
    (hx : x ∈ d.circle (1 / 2)) :
    extDirichlet d g x = g x :=
  ite_eq_right fun hxW ↦ hxW (d.circle_subset_closedDisc _ hx)

lemma extDirichlet_spec [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g : S → ℝ} (hg : ContinuousOn g (d.circle (1 / 2))) :
    SurfaceHarmonicOn (extDirichlet d g) (d.closedDisc (1 / 2))ᶜ ∧
    ContinuousOn (extDirichlet d g) (d.disc (1 / 2))ᶜ ∧
    (∀ x ∈ d.circle (1 / 2), extDirichlet d g x = g x) ∧
    (∃ B : ℝ, ∀ x ∈ (d.disc (1 / 2))ᶜ, |extDirichlet d g x| ≤ B) := by
  let W₂ := (d.closedDisc (1 / 2))ᶜ
  let C₂ := d.circle (1 / 2)
  let ℱ := extDirichletFamily d g
  have hW₂o : IsOpen W₂ := (d.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl
  obtain ⟨x_min, -, x_max, -, hmM⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hg
  let m_g := g x_min
  let M_g := g x_max
  have hconst_mem : (fun _ : S ↦ m_g) ∈ ℱ :=
    ⟨(surfaceHarmonicOn_const m_g W₂).subharmonicOn, ⟨m_g, fun _ _ ↦ le_rfl⟩,
      fun ξ hξ ε hε ↦ Eventually.of_forall fun _ ↦ by linarith [(hmM ξ hξ).1]⟩
  have hle_Mg : ∀ v ∈ ℱ, ∀ x ∈ W₂, v x ≤ M_g := fun v hv ↦
    le_of_limsup_le_circle hMP d hv.1 hv.2.1 fun ξ hξ ε hε ↦
      (hv.2.2 ξ hξ ε hε).mono fun _ h ↦ h.trans (by linarith [(hmM ξ hξ).2])
  have hsup : ∀ v ∈ ℱ, ∀ w ∈ ℱ, v ⊔ w ∈ ℱ := fun v hv w hw ↦
    ⟨hv.1.sup hW₂o hw.1,
      let ⟨B₁, hB₁⟩ := hv.2.1; let ⟨B₂, hB₂⟩ := hw.2.1
      ⟨max B₁ B₂, fun x hx ↦ max_le_max (hB₁ x hx) (hB₂ x hx)⟩,
      fun ξ hξ ε hε ↦
        ((hv.2.2 ξ hξ ε hε).and (hw.2.2 ξ hξ ε hε)).mono fun _ h ↦ max_le h.1 h.2⟩
  have hlift : ∀ v ∈ ℱ, ∀ (q : S) (dq : CoordDisc S q), dq.closedDisc 1 ⊆ W₂ →
      discLift dq v ∈ ℱ := fun v hv q dq hdq ↦
    ⟨surfaceSubharmonicOn_discLift dq hW₂o hv.1 hdq,
      hv.2.1.imp fun B hB x hxW ↦ by
        by_cases hxD : x ∈ dq.disc 1
        · exact discLift_le_of_circle dq (hv.1.1.mono ((dq.circle_subset_closedDisc 1).trans hdq))
            (fun y hy ↦ hB y (hdq (dq.circle_subset_closedDisc 1 hy))) hxD
        · rw [discLift_eq_of_notMem dq v hxD]; exact hB x hxW,
      fun ξ hξ ε hε ↦ by
        filter_upwards [hv.2.2 ξ hξ ε hε, nhdsWithin_le_nhds <|
          (dq.isCompact_closedDisc (by norm_num)).isClosed.isOpen_compl.mem_nhds
            fun hcl ↦ hdq hcl (d.circle_subset_closedDisc _ hξ)] with x hx hxo
        rwa [discLift_eq_of_notMem dq v fun hD ↦ hxo (dq.disc_subset_closedDisc 1 hD)]⟩
  have hbdd_all : ∀ x ∈ W₂, BddAbove ((fun v ↦ v x) '' ℱ) := fun x hx ↦
    ⟨M_g, by rintro _ ⟨v, hv, rfl⟩; exact hle_Mg v hv x hx⟩
  have hharm_sup : SurfaceHarmonicOn (perronSup ℱ) W₂ := by
    rcases perron_dichotomy hW₂o (isPreconnected_compl_closedDisc d (by norm_num) (by norm_num))
      ⟨_, hconst_mem⟩ (fun v hv ↦ hv.1) hsup hlift with ⟨-, hharm⟩ | hunb
    · exact hharm
    · have hpt : d.chart.symm (1 : ℂ) ∈ W₂ := fun hcl ↦ by
        have h1 := ((d.mem_closedDisc_iff (by norm_num)).mp hcl).2
        rw [d.chart.right_inv (d.closedBall_subset_target (r := 1) (by norm_num) (by simp))] at h1
        norm_num at h1
      exact (hunb _ hpt (hbdd_all _ hpt)).elim
  have hharm : SurfaceHarmonicOn (extDirichlet d g) W₂ :=
    hharm_sup.congr hW₂o fun x hx ↦ by dsimp only [extDirichlet]; exact ite_eq_left hx
  have hC₂_eq : ∀ x ∈ C₂, extDirichlet d g x = g x :=
    fun x hx ↦ extDirichlet_eq_of_mem_circle d g hx
  have htend_W₂ : ∀ ξ ∈ C₂, Tendsto (perronSup ℱ) (𝓝[W₂] ξ) (𝓝 (g ξ)) := fun ξ hξ ↦ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨b₁, hb₁_sub, hb₁_bdd, hb₁_le, hb₁_near⟩ := exists_ext_barrier d hg hmM hξ hε
    obtain ⟨b₂, hb₂_sub, ⟨B₂, hB₂⟩, hb₂_le, hb₂_near⟩ :=
      exists_ext_barrier d hg.neg (fun η hη ↦ ⟨neg_le_neg (hmM η hη).2, neg_le_neg (hmM η hη).1⟩)
        hξ hε
    have hb₁_mem : b₁ ∈ ℱ :=
      ⟨zero_add b₁ ▸ hb₁_sub 0 (surfaceHarmonicOn_const 0 W₂).subharmonicOn,
        hb₁_bdd, fun η hη ε' hε' ↦ (hb₁_le η hη).mono fun _ h ↦ by linarith⟩
    filter_upwards [hb₁_near, hb₂_near, self_mem_nhdsWithin] with x h1 h2 hxW
    have hlo : b₁ x ≤ perronSup ℱ x := le_csSup (hbdd_all x hxW) ⟨b₁, hb₁_mem, rfl⟩
    have hhi : perronSup ℱ x ≤ -b₂ x := csSup_le ⟨m_g, _, hconst_mem, rfl⟩ <| by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨B₁, hB₁⟩ := hv.2.1
      have hle : v x + b₂ x ≤ 0 := le_of_limsup_le_circle hMP d (hb₂_sub v hv.1)
        ⟨B₁ + B₂, fun y hy ↦ add_le_add (hB₁ y hy) (hB₂ y hy)⟩
        (fun η hη ε' hε' ↦ ((hv.2.2 η hη ε' hε').and (hb₂_le η hη)).mono fun _ ⟨h1, h2⟩ ↦
          by simp only [Pi.neg_apply] at h2; change v _ + b₂ _ ≤ _; linarith) x hxW
      linarith
    simp only [Pi.neg_apply] at h2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hE₂_eq : (d.disc (1 / 2))ᶜ = W₂ ∪ C₂ := compl_disc_eq d (by norm_num)
  refine ⟨hharm, fun x hxE ↦ ?_, hC₂_eq, max |m_g| |M_g|, fun x hxE ↦ ?_⟩
  · rcases hE₂_eq ▸ hxE with hxW | hxC
    · exact (hharm.continuousOn.continuousAt (hW₂o.mem_nhds hxW)).continuousWithinAt
    · rw [hE₂_eq]
      simp_rw [continuousWithinAt_union, ContinuousWithinAt, hC₂_eq x hxC]
      exact ⟨(htend_W₂ x hxC).congr'
          (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (ite_eq_left hy).symm),
        (hg x hxC).congr'
          (eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ (hC₂_eq _ hy).symm)⟩
  · have hb : m_g ≤ extDirichlet d g x ∧ extDirichlet d g x ≤ M_g := by
      rcases hE₂_eq ▸ hxE with hxW | hxC
      · dsimp only [extDirichlet]; rw [ite_eq_left hxW]
        exact ⟨le_csSup (hbdd_all x hxW) ⟨fun _ ↦ m_g, hconst_mem, rfl⟩,
          csSup_le ⟨m_g, _, hconst_mem, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hle_Mg v hv x hxW)⟩
      · rw [hC₂_eq x hxC]; exact hmM x hxC
    exact abs_le.mpr ⟨by linarith [neg_abs_le m_g, le_max_left |m_g| |M_g|],
      by linarith [le_abs_self M_g, le_max_right |m_g| |M_g|]⟩

private lemma hMP_half (hMP : ParabolicMaxPrinciple S) {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hh : SurfaceHarmonicOn u (d.closedDisc (1 / 2))ᶜ) (hc : ContinuousOn u (d.disc (1 / 2))ᶜ)
    (hb : ∃ B, ∀ x ∈ (d.disc (1 / 2))ᶜ, |u x| ≤ B) {m M : ℝ}
    (hmM : ∀ x ∈ d.circle (1 / 2), m ≤ u x ∧ u x ≤ M) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, m ≤ u x ∧ u x ≤ M := by
  obtain ⟨B, hB⟩ := hb
  have hup := hMP p d (1 / 2) (by norm_num) (by norm_num) u hh.subharmonicOn hc
    ⟨B, fun x hx ↦ (abs_le.mp (hB x hx)).2⟩ M fun x hx ↦ (hmM x hx).2
  have hlo := hMP p d (1 / 2) (by norm_num) (by norm_num) (-u) hh.neg.subharmonicOn hc.neg
    ⟨B, fun x hx ↦ neg_le.mp (abs_le.mp (hB x hx)).1⟩ (-m) fun x hx ↦ neg_le_neg (hmM x hx).1
  exact fun x hx ↦ ⟨neg_le_neg_iff.mp (hlo x hx), hup x hx⟩

private lemma extDirichlet_unique [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g u : S → ℝ} (hg : ContinuousOn g (d.circle (1 / 2)))
    (hu_h : SurfaceHarmonicOn u (d.closedDisc (1 / 2))ᶜ) (hu_c : ContinuousOn u (d.disc (1 / 2))ᶜ)
    (hu_b : ∃ B, ∀ x ∈ (d.disc (1 / 2))ᶜ, |u x| ≤ B) (hu_e : ∀ x ∈ d.circle (1 / 2), u x = g x) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, u x = extDirichlet d g x := by
  obtain ⟨he_h, he_c, he_e, B₂, hB₂⟩ := extDirichlet_spec hMP d hg
  obtain ⟨B₁, hB₁⟩ := hu_b
  have h := hMP_half hMP d (hu_h.sub he_h) (hu_c.sub he_c)
    ⟨B₁ + B₂, fun x hx ↦ (abs_sub _ _).trans (add_le_add (hB₁ x hx) (hB₂ x hx))⟩
    (m := 0) (M := 0) fun x hx ↦ by simp [hu_e x hx, he_e x hx]
  exact fun x hx ↦ sub_eq_zero.mp (le_antisymm (h x hx).2 (h x hx).1)

private lemma extDirichlet_congr [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g₁ g₂ : S → ℝ}
    (hg₁ : ContinuousOn g₁ (d.circle (1 / 2))) (hg₂ : ContinuousOn g₂ (d.circle (1 / 2)))
    (heq : ∀ x ∈ d.circle (1 / 2), g₁ x = g₂ x) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, extDirichlet d g₁ x = extDirichlet d g₂ x := by
  obtain ⟨h1, h2, h3, h4⟩ := extDirichlet_spec hMP d hg₁
  exact extDirichlet_unique hMP d hg₂ h1 h2 h4 fun x hx ↦ (h3 x hx).trans (heq x hx)

lemma extDirichlet_add [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g₁ g₂ : S → ℝ}
    (hg₁ : ContinuousOn g₁ (d.circle (1 / 2))) (hg₂ : ContinuousOn g₂ (d.circle (1 / 2))) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ,
      extDirichlet d (g₁ + g₂) x = extDirichlet d g₁ x + extDirichlet d g₂ x := by
  obtain ⟨h1a, h1b, h1c, B₁, hB₁⟩ := extDirichlet_spec hMP d hg₁
  obtain ⟨h2a, h2b, h2c, B₂, hB₂⟩ := extDirichlet_spec hMP d hg₂
  exact fun x hx ↦ (extDirichlet_unique hMP d (hg₁.add hg₂) (h1a.add h2a) (h1b.add h2b)
    ⟨B₁ + B₂, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hB₁ y hy) (hB₂ y hy))⟩
    (fun y hy ↦ by simp [h1c y hy, h2c y hy]) x hx).symm

lemma extDirichlet_smul [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) (a : ℝ) {g : S → ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, extDirichlet d (a • g) x = a * extDirichlet d g x := by
  obtain ⟨h1a, h1b, h1c, B, hB⟩ := extDirichlet_spec hMP d hg
  exact fun x hx ↦ (extDirichlet_unique hMP d (hg.const_smul a) (h1a.const_smul a)
    (h1b.const_smul a) ⟨|a| * B, fun y hy ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg a)⟩
    (fun y hy ↦ by simp [h1c y hy]) x hx).symm

private lemma extDirichlet_bounds [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {g : S → ℝ} {m M : ℝ}
    (hg : ContinuousOn g (d.circle (1 / 2))) (hb : ∀ x ∈ d.circle (1 / 2), m ≤ g x ∧ g x ≤ M) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, m ≤ extDirichlet d g x ∧ extDirichlet d g x ≤ M := by
  obtain ⟨hh, hc, heq, hB⟩ := extDirichlet_spec hMP d hg
  exact hMP_half hMP d hh hc hB fun x hx ↦ heq x hx ▸ hb x hx

/-- Schwarz alternating operator `extDirichlet d (discLift d h)`. -/
@[expose]
def schwarzOp {p : S} (d : CoordDisc S p) (h : S → ℝ) : S → ℝ :=
  extDirichlet d (discLift d h)

@[simp]
lemma schwarzOp_apply {p : S} (d : CoordDisc S p) (h : S → ℝ) (x : S) :
    schwarzOp d h x = extDirichlet d (discLift d h) x :=
  rfl

lemma circle1_subset_ext {p : S} (d : CoordDisc S p) :
    d.circle 1 ⊆ (d.disc (1 / 2))ᶜ := fun x hx hD ↦ by
  linarith [((d.mem_circle_iff (by norm_num)).mp hx).2,
    ((d.mem_disc_iff (by norm_num)).mp hD).2]

lemma circleHalf_subset_closedDisc1 {p : S} (d : CoordDisc S p) :
    d.circle (1 / 2) ⊆ d.closedDisc 1 :=
  image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))

private lemma cont_discLift_half {p : S} (d : CoordDisc S p) {h : S → ℝ}
    (hh : ContinuousOn h (d.circle 1)) : ContinuousOn (discLift d h) (d.circle (1 / 2)) :=
  (continuousOn_discLift_closedDisc d hh).mono (circleHalf_subset_closedDisc1 d)

lemma schwarzOp_add [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h₁ h₂ : S → ℝ}
    (hh₁ : ContinuousOn h₁ (d.circle 1)) (hh₂ : ContinuousOn h₂ (d.circle 1)) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, schwarzOp d (h₁ + h₂) x = schwarzOp d h₁ x + schwarzOp d h₂ x :=
  fun x hx ↦
    (extDirichlet_congr hMP d (cont_discLift_half d (hh₁.add hh₂))
      ((cont_discLift_half d hh₁).add (cont_discLift_half d hh₂))
      (fun y _ ↦ discLift_add d hh₁ hh₂ y) x hx).trans
    (extDirichlet_add hMP d (cont_discLift_half d hh₁) (cont_discLift_half d hh₂) x hx)

lemma schwarzOp_smul [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) (a : ℝ) {h : S → ℝ} (hh : ContinuousOn h (d.circle 1)) :
    ∀ x ∈ (d.disc (1 / 2))ᶜ, schwarzOp d (a • h) x = a * schwarzOp d h x := fun x hx ↦
  (extDirichlet_congr hMP d (cont_discLift_half d (hh.const_smul a))
    ((cont_discLift_half d hh).const_smul a) (fun y _ ↦ discLift_smul d a h y) x hx).trans
  (extDirichlet_smul hMP d a (cont_discLift_half d hh) x hx)

private lemma schwarzOp_bounds [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ} (hh : ContinuousOn h (d.circle 1))
    (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M) {x : S} (hx : x ∈ (d.disc (1 / 2))ᶜ) :
    m ≤ schwarzOp d h x ∧ schwarzOp d h x ≤ M :=
  extDirichlet_bounds hMP d (cont_discLift_half d hh)
    (fun _ hy ↦ discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hy)) x hx

private lemma schwarzOp_osc_le [T2Space S] [ConnectedSpace S] (hMP : ParabolicMaxPrinciple S)
    {p : S} (d : CoordDisc S p) {h : S → ℝ} {m M : ℝ}
    (hh : ContinuousOn h (d.circle 1)) (hb : ∀ x ∈ d.circle 1, m ≤ h x ∧ h x ≤ M) :
    ∃ q : ℝ × ℝ, m ≤ q.1 ∧ q.2 ≤ M ∧ q.2 - q.1 ≤ (2 / 3 : ℝ) * (M - m) ∧
      ∀ x ∈ d.circle 1, q.1 ≤ schwarzOp d h x ∧ schwarzOp d h x ≤ q.2 := by
  have hcont := cont_discLift_half d hh
  obtain ⟨x₁, hx₁, x₂, hx₂, hmM⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hcont
  have hD : d.circle (1 / 2) ⊆ d.disc 1 :=
    image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  refine ⟨(discLift d h x₁, discLift d h x₂),
    (discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hx₁)).1,
    (discLift_bounds d hh hb (circleHalf_subset_closedDisc1 d hx₂)).2, ?_,
    fun x hx ↦ extDirichlet_bounds hMP d hcont hmM x (circle1_subset_ext d hx)⟩
  rw [discLift_eq_of_mem d h (hD hx₂), discLift_eq_of_mem d h (hD hx₁)]
  exact planarPoissonIntegral_osc_le (cont_comp_symm d (by norm_num) hh)
    (fun ζ hζ ↦ hb _ ⟨ζ, hζ, rfl⟩)
    (mem_sphere_zero_iff_norm.mpr ((d.mem_circle_iff (by norm_num)).mp hx₂).2)
    (mem_sphere_zero_iff_norm.mpr ((d.mem_circle_iff (by norm_num)).mp hx₁).2)

theorem exists_schwarz_solution [T2Space S] [ConnectedSpace S]
    (hMP : ParabolicMaxPrinciple S) {p : S} (d : CoordDisc S p) {b : S → ℝ}
    (hb : ContinuousOn b (d.circle 1)) :
    ∃ (h : S → ℝ) (c : ℝ), ContinuousOn h (d.circle 1) ∧
      ∀ x ∈ d.circle 1, schwarzOp d h x + b x = h x + c := by
  let iter : ℕ → S → ℝ := fun k ↦ (schwarzOp d)^[k] b
  have hiter_cont : ∀ k, ContinuousOn (iter k) (d.circle 1) :=
    Nat.rec hb fun k ih ↦ by
      rw [show iter (k + 1) = schwarzOp d (iter k) from iterate_succ_apply' _ k b]
      exact (extDirichlet_spec hMP d (cont_discLift_half d ih)).2.1.mono (circle1_subset_ext d)
  obtain ⟨x₁, hx₁, x₂, -, hb_mm⟩ := exists_min_max_circle d (by norm_num) (by norm_num) hb
  let B : (k : ℕ) → {q : ℝ × ℝ // ∀ x ∈ d.circle 1, q.1 ≤ iter k x ∧ iter k x ≤ q.2} :=
    Nat.rec ⟨(b x₁, b x₂), hb_mm⟩ fun k q ↦
      let h := schwarzOp_osc_le hMP d (hiter_cont k) q.property
      ⟨h.choose, by simpa only [iter, iterate_succ_apply'] using h.choose_spec.2.2.2⟩
  let m : ℕ → ℝ := fun k ↦ (B k).val.1
  let M : ℕ → ℝ := fun k ↦ (B k).val.2
  have hstep : ∀ k, m k ≤ m (k + 1) ∧ M (k + 1) ≤ M k ∧
      M (k + 1) - m (k + 1) ≤ (2 / 3 : ℝ) * (M k - m k) := fun k ↦
    let h := (schwarzOp_osc_le hMP d (hiter_cont k) (B k).property).choose_spec
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hosc : ∀ k, M k - m k ≤ (2 / 3 : ℝ) ^ k * (M 0 - m 0) :=
    Nat.rec (by simp) fun k ih ↦ by have := (hstep k).2.2; rw [pow_succ]; nlinarith
  have hmk_le : ∀ j k, m j ≤ M k := fun j k ↦
    (monotone_nat_of_le_succ (fun i ↦ (hstep i).1) (le_max_left j k)).trans
      ((((B _).property x₁ hx₁).1.trans ((B _).property x₁ hx₁).2).trans
        (antitone_nat_of_succ_le (fun i ↦ (hstep i).2.1) (le_max_right j k)))
  let c : ℝ := sSup (range m)
  have hmc : ∀ k, m k ≤ c ∧ c ≤ M k := fun k ↦
    ⟨le_csSup ⟨M 0, by rintro _ ⟨j, rfl⟩; exact hmk_le j 0⟩ ⟨k, rfl⟩,
      csSup_le ⟨m 0, 0, rfl⟩ (by rintro _ ⟨j, rfl⟩; exact hmk_le j k)⟩
  let u : ℕ → ℝ := fun k ↦ (2 / 3 : ℝ) ^ k * (M 0 - m 0)
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hbound : ∀ k, ∀ x ∈ d.circle 1, ‖iter k x - c‖ ≤ u k := fun k x hx ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have h1 := (B k).property x hx; have h2 := hmc k; have h3 := hosc k
    constructor <;> linarith
  let h : S → ℝ := fun x ↦ ∑' k, (iter k x - c)
  have hh_cont : ContinuousOn h (d.circle 1) :=
    continuousOn_tsum (fun k ↦ (hiter_cont k).sub continuousOn_const) hu_sum hbound
  refine ⟨h, c, hh_cont, fun x hx ↦ ?_⟩
  have hx' := circle1_subset_ext d hx
  have hsub : ∀ {f₁ f₂}, ContinuousOn f₁ (d.circle 1) → ContinuousOn f₂ (d.circle 1) →
      schwarzOp d (f₁ - f₂) x = schwarzOp d f₁ x - schwarzOp d f₂ x := fun hf₁ hf₂ ↦ by
    have := schwarzOp_add hMP d hf₂ (hf₁.sub hf₂) x hx'; rw [add_sub_cancel] at this; linarith
  have hconst : ∀ a : ℝ, schwarzOp d (fun _ ↦ a) x = a := fun a ↦
    have ha := schwarzOp_bounds hMP d continuousOn_const (m := a) (M := a)
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hx'
    le_antisymm ha.2 ha.1
  let S_N : ℕ → S → ℝ := fun N y ↦ ∑ k ∈ Finset.range N, (iter k y - c)
  have hSN_cont : ∀ N, ContinuousOn (S_N N) (d.circle 1) := fun N ↦
    continuousOn_finsetSum _ fun k _ ↦ (hiter_cont k).sub continuousOn_const
  have htele : ∀ N, schwarzOp d (S_N N) x + b x = S_N N x + iter N x := by
    intro N; induction N with
    | zero => simpa [S_N, iter] using hconst 0
    | succ N ih =>
      have h1 : S_N (N + 1) = S_N N + (iter N - fun _ ↦ c) := by
        ext z; simp only [S_N, Pi.add_apply, Pi.sub_apply, Finset.sum_range_succ]
      have h2 := schwarzOp_add hMP d (hSN_cont N)
        ((hiter_cont N).sub (continuousOn_const (c := c))) x hx'
      rw [← h1, hsub (hiter_cont N) continuousOn_const, hconst c] at h2
      have h3 := congrFun h1 x
      have h4 := congrFun (iterate_succ_apply' (schwarzOp d) N b) x
      simp only [Pi.add_apply, Pi.sub_apply] at h3; change iter (N + 1) x = _ at h4; linarith
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨N, hN₁, hN₂⟩ :=
    ((tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hu_sum hbound) (ε / 3)
      (by positivity)).and (Metric.tendsto_nhds.mp hu_sum.tendsto_atTop_zero (ε / 3)
      (by positivity))).exists
  have hSN : ∀ y ∈ d.circle 1, |h y - S_N N y| ≤ ε / 3 := fun y hy ↦
    (Real.dist_eq _ _ ▸ hN₁ y hy).le
  have hop := schwarzOp_bounds hMP d (hh_cont.sub (hSN_cont N))
    (fun z hz ↦ abs_le.mp (hSN z hz)) hx'
  rw [hsub hh_cont (hSN_cont N)] at hop
  have hiter := abs_le.mp <| (Real.norm_eq_abs _ ▸ hbound N x hx).trans <| (le_abs_self _).trans <|
    by simpa [Real.dist_eq] using hN₂.le
  have hx0 := abs_le.mp (hSN x hx); have ht := htele N
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

end SchwarzAlternating

end Complex.Uniformization

end
