module

public import PaperLib.Analysis.Microlocal.Pullback.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.Support
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Hörmander's Distributional Pullback

This module constructs Hörmander's distributional pullback $f^*T \in \mathcal{D}'(\Omega_1,
\mathbb{C})$ of a complex distribution $T \in \mathcal{D}'(\Omega_2, \mathbb{C})$ along a smooth
map $f : \Omega_1 \to \Omega_2$ satisfying the wavefront transversality condition
`Disjoint (normalSet f Ω₁) T.waveFrontSet`, and establishes its fundamental properties.

## Main declarations

* `Distribution.pullback`: Hörmander's distributional pullback $f^*T \in \mathcal{D}'(\Omega_1,
  \mathbb{C})$ under `Disjoint (normalSet f Ω₁) T.waveFrontSet`.
* `Distribution.tendsto_complexPairing_pullback_mollifier`,
  `Distribution.complexPairing_pullback_eq_integral`,
  `Distribution.eq_pullback_of_tendsto_mollifier`: smooth mollifier limit characterization,
  localized oscillatory-Fourier integral representation, and uniqueness of `pullback`.
* `Distribution.pullback_zero`, `Distribution.pullback_add`, `Distribution.pullback_smul`,
  `Distribution.pullback_neg`, `Distribution.pullback_sub`: linearity of `pullback`.
* `Distribution.restrictCLM_pullback`, `Distribution.dsupport_pullback_subset`,
  `Distribution.inter_dsupport_pullback_subset`, `Distribution.pullback_ofFun_contDiffOn`:
  open restriction, support bound, and compatibility with smooth functions.

## References

* Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
  distributions*, arXiv:1507.06704 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace InnerProduct ContDiff
  CompactConvergenceCLM

namespace Distribution

section HormanderPullback

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

omit [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma integrable_mul_fourierChar_inner {U : Opens E₁} {f : E₁ → E₂}
    (hf : ContDiffOn ℝ ∞ f Ω₁) (hU : U ≤ Ω₁) (φ : 𝓓(U, ℂ)) (η : E₂) :
    Integrable fun x : E₁ ↦ φ x * 𝐞 ⟪f x, η⟫ := by
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_right
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ Ω₁
  · exact φ.continuous.continuousAt.mul
      ((continuous_subtypeVal.comp Real.continuous_fourierChar).continuousAt.comp
        ((hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hx₀)).inner continuousAt_const))
  · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      fun hm ↦ hx₀ (hU (φ.tsupport_subset hm))] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Local oscillatory-Fourier integrability and finite-order continuity estimate around `x₀ ∈ Ω₁`
under `Disjoint (normalSet f Ω₁) T.waveFrontSet`. -/
lemma exists_local_pullback_data {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) {x₀ : E₁} (hx₀ : x₀ ∈ Ω₁) :
    ∃ (U : Opens E₁) (χ₂ : 𝓓(Ω₂, ℂ)) (W₂ : Set E₂),
      x₀ ∈ U ∧ U ≤ Ω₁ ∧ IsOpen W₂ ∧ f '' (U : Set E₁) ⊆ W₂ ∧ (∀ y ∈ W₂, χ₂ y = 1) ∧
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : 𝓓(U, ℂ)) (B : ℝ), 0 ≤ B →
        (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
        Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) ∧
        ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤ C * B := by
  let S_f : Set E₂ := {η : E₂ | η ∈ sphere (0 : E₂) 1 ∧ ((fderiv ℝ f x₀)†) η = 0}
  have hSf_cpt : IsCompact S_f := (isCompact_sphere (0 : E₂) 1).of_isClosed_subset
    (isClosed_sphere.inter (isClosed_eq ((fderiv ℝ f x₀)†).continuous continuous_const))
    fun _ h ↦ h.1
  have hlocal : ∀ η : S_f, ∃ U ∈ 𝓝 (f x₀), ∃ Γ : Set E₂, IsOpen Γ ∧ η.val ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω₂, ℂ), tsupport ψ ⊆ U →
        ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ N * ‖T.localFourier ψ ζ‖ ≤ C := fun ⟨η, h1, h2⟩ ↦ by
    have hη0 : η ≠ 0 := by intro h0; simp [h0] at h1
    have hnotWF : (f x₀, η) ∉ T.waveFrontSet :=
      disjoint_left.mp hdisj (mem_normalSet_iff.mpr ⟨hη0, x₀, hx₀, rfl, h2⟩)
    exact (by_contra fun hns ↦ hnotWF (mem_waveFrontSet_iff.mpr ⟨hf_maps hx₀, hη0, hns⟩) :
      T.IsMicrolocallySmoothAt (f x₀) η).exists_nhds_cone
  choose U_η hU_η Γ_η hΓ_open hηΓ hΓ_cone hΓ_decay using hlocal
  obtain ⟨s, hs⟩ := hSf_cpt.elim_finite_subcover Γ_η hΓ_open
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, hηΓ ⟨η, hη⟩⟩
  let V₂ : Set E₂ := (Ω₂ : Set E₂) ∩ ⋂ i ∈ s, interior (U_η i)
  have hV₂_open : IsOpen V₂ :=
    Ω₂.isOpen.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
  have hfV₂ : f x₀ ∈ V₂ :=
    ⟨hf_maps hx₀, mem_iInter₂.mpr fun i _ ↦ mem_interior_iff_mem_nhds.mpr (hU_η i)⟩
  let Γ₂ : Set E₂ := ⋃ i ∈ s, Γ_η i
  have hΓ₂_open : IsOpen Γ₂ := isOpen_biUnion fun i _ ↦ hΓ_open i
  have hΓ₂_cone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ₂, t • η ∈ Γ₂ := fun t ht η hη ↦ by
    rcases mem_iUnion₂.mp hη with ⟨i, hi, hηi⟩
    exact mem_iUnion₂.mpr ⟨i, hi, hΓ_cone i t ht η hηi⟩
  obtain ⟨χ₂_r, hχ₂_smooth, -, hχ₂_one, hχ₂_cpt, hχ₂_sub⟩ :=
    (isCompact_singleton (x := f x₀)).exists_contDiff_cutoff hV₂_open
      (singleton_subset_iff.mpr hfV₂)
  let W₂ : Set E₂ := interior (χ₂_r ⁻¹' {1})
  let χ₂ : 𝓓(Ω₂, ℂ) :=
    ⟨fun y ↦ (χ₂_r y : ℂ), Complex.ofRealCLM.contDiff.comp hχ₂_smooth,
      hχ₂_cpt.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero χ₂_r).trans (hχ₂_sub.trans inter_subset_left)⟩
  let K_c : Set E₂ := sphere (0 : E₂) 1 \ Γ₂
  obtain ⟨c₀, hc₀, hc₀_bd⟩ : ∃ c₀ > 0, ∀ η ∈ K_c, 2 * c₀ ≤ ‖((fderiv ℝ f x₀)†) η‖ := by
    rcases K_c.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun η hη ↦ by simp [hemp] at hη⟩
    · obtain ⟨η_m, hη_m, hmin⟩ := ((isCompact_sphere (0 : E₂) 1).diff hΓ₂_open).exists_isMinOn hne
        ((fderiv ℝ f x₀)†).continuous.norm.continuousOn
      have hpos : 0 < ‖((fderiv ℝ f x₀)†) η_m‖ := norm_pos_iff.mpr fun h0 ↦ hη_m.2 (hs ⟨hη_m.1, h0⟩)
      exact ⟨‖((fderiv ℝ f x₀)†) η_m‖ / 2, half_pos hpos, fun η hη ↦ by
        have hle : ‖((fderiv ℝ f x₀)†) η_m‖ ≤ ‖((fderiv ℝ f x₀)†) η‖ := hmin hη
        linarith⟩
  have hnhds : {x : E₁ | x ∈ Ω₁ ∧ f x ∈ W₂ ∧ ‖fderiv ℝ f x - fderiv ℝ f x₀‖ < c₀} ∈ 𝓝 x₀ := by
    have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ Ω₁ := Ω₁.isOpen.mem_nhds hx₀
    have h2 : ∀ᶠ x in 𝓝 x₀, f x ∈ W₂ :=
      (hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hx₀)).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hχ₂_one rfl))
    have h3 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ f x - fderiv ℝ f x₀‖ < c₀ := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
        ((hf.continuousOn_fderiv_of_isOpen Ω₁.isOpen (by simp)).continuousAt
          (Ω₁.isOpen.mem_nhds hx₀)) c₀ hc₀
    exact h1.and (h2.and h3)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let K₀ : Set E₁ := closedBall x₀ (r / 2)
  have hK₀_cpt : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_sub : K₀ ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨W, _, _, _, hW_sub, hdecay⟩ := exists_uniform_oscillatory_decay
    isOpen_ball (hf.mono fun x hx ↦ (hr_sub hx).1) hK₀_cpt hK₀_sub hc₀
  let P := (volume : Measure E₂).integrablePower
  obtain ⟨C₀, k, hCk⟩ := T.exists_norm_localFourier_le χ₂
  let C₀' := max 0 C₀
  have hC₀' : 0 ≤ C₀' := le_max_left _ _
  have h_each : ∀ i : s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ η ∈ Γ_η i.val, (1 + ‖η‖) ^ P * ‖T.localFourier χ₂ η‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := hΓ_decay i.val χ₂ ((tsupport_comp_subset Complex.ofReal_zero χ₂_r).trans
      (hχ₂_sub.trans (inter_subset_right.trans
        ((biInter_subset_of_mem i.property).trans interior_subset)))) P
    exact ⟨max 0 C, le_max_left _ _, fun η hη ↦ (hC η hη).trans (le_max_right _ _)⟩
  choose C_i hC_i0 hC_i using h_each
  let C_Γ := ∑ i : s, C_i i
  have hC_Γ0 : 0 ≤ C_Γ := Finset.sum_nonneg fun i _ ↦ hC_i0 i
  have hC_Γ : ∀ η ∈ Γ₂, (1 + ‖η‖) ^ P * ‖T.localFourier χ₂ η‖ ≤ C_Γ := fun η hη ↦ by
    rcases mem_iUnion₂.mp hη with ⟨i, hi, hηi⟩
    exact (hC_i ⟨i, hi⟩ η hηi).trans (Finset.single_le_sum (fun j _ ↦ hC_i0 j) (Finset.mem_univ _))
  obtain ⟨C_osc, hC_osc0, hC_osc⟩ := hdecay (k + P)
  let I_pow := ∫ η : E₂, (1 + ‖η‖) ^ (-(P : ℝ))
  have hI_pow : Integrable (fun η : E₂ ↦ (1 + ‖η‖) ^ (-(P : ℝ))) :=
    Measure.integrable_pow_neg_integrablePower volume
  let C_tot := C_Γ * volume.real K₀ + C₀' * C_osc
  have hC_tot0 : 0 ≤ C_tot := add_nonneg (mul_nonneg hC_Γ0 measureReal_nonneg)
    (mul_nonneg hC₀' hC_osc0)
  have hU_sub : (⟨ball x₀ (r / 2), isOpen_ball⟩ : Opens E₁) ≤ Ω₁ :=
    fun x hx ↦ (hr_sub ((ball_subset_closedBall.trans hK₀_sub) hx)).1
  refine ⟨⟨ball x₀ (r / 2), isOpen_ball⟩, χ₂, W₂, mem_ball_self (half_pos hr), hU_sub,
    isOpen_interior,
    fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (hr_sub ((ball_subset_closedBall.trans hK₀_sub) hx)).2.1,
    fun y hy ↦ by
      have h1 : χ₂_r y = 1 := interior_subset hy
      change (χ₂_r y : ℂ) = 1
      simp [h1],
    k + P, C_tot * (I_pow + 1), by positivity, fun φ B hB0 hBu ↦ ?_⟩
  have hφK₀ : tsupport φ ⊆ K₀ := φ.tsupport_subset.trans ball_subset_closedBall
  have hφ_int_le : ∀ η : E₂, ‖∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤ B * volume.real K₀ := fun η ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x : E₁, ‖φ x * 𝐞 ⟪f x, η⟫‖
        ≤ ∫ x : E₁, K₀.indicator (fun _ ↦ B) x := integral_mono
          (integrable_mul_fourierChar_inner hf hU_sub φ η).norm
          ((integrable_indicator_iff hK₀_cpt.isClosed.measurableSet).mpr
            (integrableOn_const hK₀_cpt.measure_lt_top.ne)) fun x ↦ by
          by_cases hx : x ∈ K₀
          · simp only [norm_mul, Circle.norm_coe, mul_one, indicator_of_mem hx]
            simpa using hBu 0 (Nat.zero_le _) x
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφK₀ hm)]
      _ = B * volume.real K₀ := by
          rw [integral_indicator_const _ hK₀_cpt.isClosed.measurableSet, smul_eq_mul, mul_comm]
  have hpt_bd : ∀ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤
      C_tot * B * (1 + ‖η‖) ^ (-(P : ℝ)) := fun η ↦ by
    have h1η : 0 < 1 + ‖η‖ := by positivity
    rw [Real.rpow_neg h1η.le, Real.rpow_natCast, norm_mul]
    by_cases hη : η ∈ Γ₂
    · calc ‖T.localFourier χ₂ η‖ * ‖∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖
          ≤ (C_Γ * ((1 + ‖η‖) ^ P)⁻¹) * (B * volume.real K₀) := by
            gcongr
            · exact (le_mul_inv_iff₀ (pow_pos h1η P)).mpr (by simpa [mul_comm] using hC_Γ η hη)
            · exact hφ_int_le η
        _ ≤ C_tot * B * ((1 + ‖η‖) ^ P)⁻¹ := by
            rw [show C_Γ * ((1 + ‖η‖) ^ P)⁻¹ * (B * volume.real K₀) =
              C_Γ * volume.real K₀ * B * ((1 + ‖η‖) ^ P)⁻¹ from by ring]
            gcongr; exact le_add_of_nonneg_right (mul_nonneg hC₀' hC_osc0)
    · have hlow : ∀ x ∈ closure W, c₀ * (‖η‖ + ‖(0 : E₁)‖) ≤ ‖((fderiv ℝ f x)†) η - 0‖ := by
        intro x hxW; rw [norm_zero, add_zero, sub_zero]
        by_cases hη0 : η = 0
        · simp [hη0]
        · have hne0 : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη0
          have hunit : ‖η‖⁻¹ • η ∈ sphere (0 : E₂) 1 := by
            simp [norm_smul, inv_mul_cancel₀ hne0]
          have hnotΓ : ‖η‖⁻¹ • η ∉ Γ₂ := fun hm ↦ hη (by
            have := hΓ₂_cone ‖η‖ (norm_pos_iff.mpr hη0) _ hm
            simpa [smul_smul, mul_inv_cancel₀ hne0] using this)
          have h2c := hc₀_bd (‖η‖⁻¹ • η) ⟨hunit, hnotΓ⟩
          have hfx0 : ‖((fderiv ℝ f x)† - (fderiv ℝ f x₀)†) (‖η‖⁻¹ • η)‖ ≤ c₀ := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [mem_sphere_zero_iff_norm.mp hunit, mul_one, ← map_sub, LinearIsometryEquiv.norm_map]
            exact (hr_sub (hW_sub hxW)).2.2.le
          have hcx : c₀ ≤ ‖((fderiv ℝ f x)†) (‖η‖⁻¹ • η)‖ := by
            have hsub := norm_sub_norm_le (((fderiv ℝ f x₀)†) (‖η‖⁻¹ • η))
              (((fderiv ℝ f x)†) (‖η‖⁻¹ • η))
            have hfx0' :
                ‖((fderiv ℝ f x₀)†) (‖η‖⁻¹ • η) - ((fderiv ℝ f x)†) (‖η‖⁻¹ • η)‖ ≤ c₀ := by
              simpa only [sub_apply, norm_sub_rev] using hfx0
            linarith
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg η)),
            le_inv_mul_iff₀ (norm_pos_iff.mpr hη0)] at hcx
          simpa [mul_comm] using hcx
      have hosc := hC_osc η 0 hlow φ φ.contDiff hφK₀ B hB0 fun j hj y ↦ hBu j (by omega) y
      simp only [norm_zero, add_zero] at hosc
      calc ‖T.localFourier χ₂ η‖ * ‖∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖
          ≤ (C₀' * (1 + ‖η‖) ^ k) * (C_osc * B * ((1 + ‖η‖) ^ (k + P))⁻¹) := by
            gcongr
            · exact (hCk η).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            · exact (le_mul_inv_iff₀ (pow_pos h1η _)).mpr (by simpa [mul_comm] using hosc)
        _ = C₀' * C_osc * B * ((1 + ‖η‖) ^ P)⁻¹ := by
            rw [pow_add, mul_inv]; field_simp [h1η.ne']
        _ ≤ C_tot * B * ((1 + ‖η‖) ^ P)⁻¹ := by
            gcongr; exact le_add_of_nonneg_left (mul_nonneg hC_Γ0 measureReal_nonneg)
  have hmeas_int : AEStronglyMeasurable
      (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) := by
    have hcont2 : Continuous fun η : E₂ ↦ ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫ :=
      continuous_iff_continuousAt.mpr fun η₀ ↦
        MeasureTheory.continuousAt_of_dominated (bound := fun x ↦ ‖φ x‖)
          (Eventually.of_forall fun η ↦ (integrable_mul_fourierChar_inner hf hU_sub φ η
            ).aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by simp)
          (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport |>.norm)
          (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Ω₁
            · exact continuousAt_const.mul ((continuous_subtypeVal.comp
                Real.continuous_fourierChar).continuousAt.comp
                  (continuousAt_const.inner continuousAt_id))
            · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hU_sub (φ.tsupport_subset hm)),
                continuousAt_const])
    exact ((T.continuous_localFourier χ₂).mul hcont2).aestronglyMeasurable
  refine ⟨(hI_pow.const_mul (C_tot * B)).mono' hmeas_int (Eventually.of_forall hpt_bd), ?_⟩
  calc ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖
      ≤ ∫ η : E₂, C_tot * B * (1 + ‖η‖) ^ (-(P : ℝ)) :=
        integral_mono ((hI_pow.const_mul (C_tot * B)).mono' hmeas_int
          (Eventually.of_forall hpt_bd)).norm (hI_pow.const_mul (C_tot * B)) hpt_bd
    _ = C_tot * B * I_pow := integral_const_mul _ _
    _ ≤ C_tot * (I_pow + 1) * B := by
        have hI0 : 0 ≤ I_pow := integral_nonneg fun _ ↦ by positivity
        calc C_tot * B * I_pow = C_tot * I_pow * B := by ring
          _ ≤ C_tot * (I_pow + 1) * B := by gcongr; linarith

private lemma integrable_localPullback_of_bound {T : 𝓓'(Ω₂, ℂ)} {U : Opens E₁} {χ₂ : 𝓓(Ω₂, ℂ)}
    {f : E₁ → E₂} {N : ℕ} {C : ℝ}
    (hbd : ∀ (φ : 𝓓(U, ℂ)) (B : ℝ), 0 ≤ B → (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
      Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) ∧
      ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤ C * B)
    (φ : 𝓓(U, ℂ)) :
    Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) := by
  let K : Compacts E₁ := ⟨tsupport φ, φ.hasCompactSupport⟩
  let φK : 𝓓_{K}(E₁, ℂ) := .of_support_subset φ.contDiff (subset_tsupport _)
  let p := (Finset.range (N + 1)).sup fun i ↦ ContDiffMapSupportedIn.seminorm ℝ E₁ ℂ ⊤ K i
  exact (hbd φ (p φK) (apply_nonneg p φK) fun j hj x ↦
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
      (Finset.le_sup (f := fun i ↦ ContDiffMapSupportedIn.seminorm ℝ E₁ ℂ ⊤ K i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) φK)).1

private noncomputable def localPullbackCLM {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (T : 𝓓'(Ω₂, ℂ)) {U : Opens E₁} (hU : U ≤ Ω₁) {χ₂ : 𝓓(Ω₂, ℂ)} {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ (φ : 𝓓(U, ℂ)) (B : ℝ), 0 ≤ B → (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
      Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) ∧
      ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤ C * B) :
    𝓓(U, ℝ) →L[ℝ] ℂ :=
  let L : 𝓓(U, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun φ ↦
        ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, (φ x : ℂ) * 𝐞 ⟪f x, η⟫
      map_add' := fun φ ψ ↦ by
        let φc := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
        let ψc := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
        have hsum : (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, ((φ + ψ) x : ℂ) * 𝐞 ⟪f x, η⟫) =
            fun η : E₂ ↦ (T.localFourier χ₂ η * ∫ x : E₁, φc x * 𝐞 ⟪f x, η⟫) +
              (T.localFourier χ₂ η * ∫ x : E₁, ψc x * 𝐞 ⟪f x, η⟫) := by
          ext η
          have hint (θ : 𝓓(U, ℂ)) := integrable_mul_fourierChar_inner hf hU θ η
          have hadd : (fun x : E₁ ↦ ((φ + ψ) x : ℂ) * 𝐞 ⟪f x, η⟫) =
              fun x ↦ φc x * 𝐞 ⟪f x, η⟫ + ψc x * 𝐞 ⟪f x, η⟫ := by
            ext x; simp [φc, ψc, add_mul]
          rw [hadd, integral_add (hint φc) (hint ψc), mul_add]
        rw [hsum, integral_add (integrable_localPullback_of_bound hbd φc)
          (integrable_localPullback_of_bound hbd ψc)]
        rfl
      map_smul' := fun c φ ↦ by
        have hmul : (fun η : E₂ ↦ T.localFourier χ₂ η *
              ∫ x : E₁, ((c • φ) x : ℂ) * 𝐞 ⟪f x, η⟫) =
            fun η : E₂ ↦ (c : ℂ) *
              (T.localFourier χ₂ η * ∫ x : E₁, (φ x : ℂ) * 𝐞 ⟪f x, η⟫) := by
          ext η
          simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, integral_const_mul]
          ring
        simp only [RingHom.id_apply, hmul, integral_const_mul, Complex.real_smul] }
  { toLinearMap := L
    cont := by
      refine (TestFunction.continuous_iff_continuous_comp L).2 fun K hK ↦ ?_
      let LK : 𝓓_{K}(E₁, ℝ) →ₗ[ℝ] ℂ := L ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
      refine (ContDiffMapSupportedIn.withSeminorms ℝ E₁ ℝ ⊤ K).continuous_normedSpace_rng ℂ LK
        ⟨Finset.range (N + 1), Real.toNNReal C, fun ψ ↦ ?_⟩
      let φc : 𝓓(U, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (ofSupportedIn hK ψ)
      have hψ_bd := (hbd φc (((Finset.range (N + 1)).sup fun i ↦ N[ℝ]_{K, i}) ψ)
        (apply_nonneg _ ψ) fun j hj x ↦ ?_).2
      · rw [smul_apply, NNReal.smul_def, Real.coe_toNNReal C hC0, smul_eq_mul]
        exact (norm_integral_le_integral_norm _).trans hψ_bd
      · rw [show (φc : E₁ → ℂ) = Complex.ofRealLI ∘ (ψ : E₁ → ℝ) from by ext y; simp [φc],
          Complex.ofRealLI.norm_iteratedFDeriv_comp_left ψ.contDiff.contDiffAt (by simp)]
        exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
          (Finset.le_sup (f := fun i ↦ N[ℝ]_{K, i})
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) ψ) }

private lemma complexPairing_localPullbackCLM {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (T : 𝓓'(Ω₂, ℂ)) {U : Opens E₁} (hU : U ≤ Ω₁) {χ₂ : 𝓓(Ω₂, ℂ)} {N : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ (φ : 𝓓(U, ℂ)) (B : ℝ), 0 ≤ B → (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
      Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫) ∧
      ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫‖ ≤ C * B)
    (φ : 𝓓(U, ℂ)) :
    Distribution.complexPairing
        (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℂ _
          (localPullbackCLM hf T hU hC0 hbd))
        φ =
      ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫ := by
  let φre := postcompCLM Complex.reCLM φ
  let φim := postcompCLM Complex.imCLM φ
  rw [complexPairing_apply]
  change (∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, (φre x : ℂ) * 𝐞 ⟪f x, η⟫) +
      Complex.I * ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, (φim x : ℂ) * 𝐞 ⟪f x, η⟫ = _
  have hi_re := integrable_localPullback_of_bound hbd (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φre)
  have hi_im := (integrable_localPullback_of_bound hbd
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φim)).const_mul Complex.I
  simp only [postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply] at hi_re hi_im
  rw [← integral_const_mul, ← integral_add hi_re hi_im]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hint (θ : 𝓓(U, ℝ)) : Integrable fun x : E₁ ↦ (θ x : ℂ) * 𝐞 ⟪f x, η⟫ := by
    simpa using integrable_mul_fourierChar_inner hf hU (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ) η
  rw [← mul_assoc, mul_comm Complex.I (T.localFourier χ₂ η), mul_assoc, ← mul_add]
  congr 1
  rw [← integral_const_mul, ← integral_add (hint φre) ((hint φim).const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsplit : φ x = (φre x : ℂ) + Complex.I * (φim x : ℂ) := by
    simp only [φre, φim, postcompCLM_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply]; rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hsplit]; ring

private noncomputable def stdBump {E : Type*} [Zero E] (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹,
    inv_pos.mpr (by positivity), inv_strictAnti₀ (by positivity) (by linarith)⟩

private lemma tendsto_stdBump_rOut {E : Type*} [Zero E] :
    Tendsto (fun n : ℕ ↦ (stdBump (E := E) n).rOut) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private noncomputable def translateBump (ρ : ContDiffBump (0 : E₂)) (y : E₂)
    (hm : MapsTo (· + y) (tsupport (bumpTestFunction ρ)) Ω₂) : 𝓓(Ω₂, ℝ) :=
  let θ_top : 𝓓((⊤ : Opens E₂), ℝ) :=
    TauCeti.translateTestFunction (h := y) (fun _ _ ↦ trivial) (bumpTestFunction ρ)
  ⟨θ_top, θ_top.contDiff, θ_top.hasCompactSupport, by
    have hcoe : (θ_top : E₂ → ℝ) = fun z ↦ bumpTestFunction ρ (z - y) :=
      funext fun z ↦ TauCeti.translateTestFunction_apply _ _ _
    rw [hcoe, TauCeti.tsupport_comp_sub_right]
    exact fun z hz ↦ by simpa using hm hz⟩

private lemma translateBump_apply (ρ : ContDiffBump (0 : E₂)) (y : E₂)
    (hm : MapsTo (· + y) (tsupport (bumpTestFunction ρ)) Ω₂) (z : E₂) :
    translateBump ρ y hm z = bumpTestFunction ρ (z - y) :=
  TauCeti.translateTestFunction_apply _ _ _

private lemma tsupport_translateBump_subset (ρ : ContDiffBump (0 : E₂)) (y : E₂)
    (hm : MapsTo (· + y) (tsupport (bumpTestFunction ρ)) Ω₂) :
    tsupport (translateBump ρ y hm) ⊆ closedBall y ρ.rOut := by
  have hcoe : (translateBump ρ y hm : E₂ → ℝ) = fun z ↦ bumpTestFunction ρ (z - y) :=
    funext (translateBump_apply ρ y hm)
  rw [hcoe, TauCeti.tsupport_comp_sub_right]
  intro z hz
  simpa [mem_closedBall, dist_eq_norm] using
    mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset ρ hz)

private lemma eventually_integrable_mul_translatePairing {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ)) {K : Set E₁} (hK : IsCompact K) (hKΩ : K ⊆ Ω₁)
    {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : E₂)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ (g : E₁ → ℂ), Continuous g → tsupport g ⊆ K →
      Integrable (fun x : E₁ ↦ g x * T.translatePairing (bumpTestFunction (ρ i)) (f x)) := by
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := (hK.image_of_continuousOn (hf.continuousOn.mono hKΩ)
    ).exists_cthickening_subset_open Ω₂.isOpen fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hf_maps (hKΩ hx)
  filter_upwards [hρ.eventually (gt_mem_nhds (half_pos hr₀))] with i hi g hg hgK
  have hV₂ : thickening (r₀ / 2) (f '' K) ⊆
      {y : E₂ | MapsTo (· + y) (tsupport (bumpTestFunction (ρ i))) Ω₂} := fun y hy w hw ↦ by
    obtain ⟨z, hzK, hzy⟩ := Metric.mem_thickening_iff.mp hy
    refine hr₀Ω (Metric.mem_cthickening_of_dist_le (w + y) z r₀ (f '' K) hzK ?_)
    have hw_le : ‖w‖ ≤ (ρ i).rOut :=
      mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hw)
    calc dist (w + y) z ≤ dist (w + y) y + dist y z := dist_triangle _ _ _
      _ = ‖w‖ + dist y z := by simp [dist_eq_norm]
      _ ≤ (ρ i).rOut + r₀ / 2 := add_le_add hw_le hzy.le
      _ ≤ r₀ := by linarith
  have hcont_t := (T.contDiffOn_translatePairing (bumpTestFunction (ρ i))).continuousOn.mono hV₂
  have hcs : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgK
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
    hcs.mul_right
  by_cases hx₀ : x₀ ∈ K
  · exact hg.continuousAt.mul ((hcont_t.continuousAt (isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening (half_pos hr₀) (f '' K)
        (mem_image_of_mem f hx₀)))).comp
          (hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds (hKΩ hx₀))))
  · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx₀] with x hx
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hgK hm)]

private lemma existsUnique_pullback_gluing {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    ∃ S : 𝓓'(Ω₁, ℂ), ∀ φ : 𝓓(Ω₁, ℂ),
      Tendsto (fun n : ℕ ↦
        ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (stdBump n)) (f x))
        atTop (𝓝 (S.complexPairing φ)) := by
  let cover := fun p : {x : E₁ // x ∈ Ω₁} ↦ exists_local_pullback_data hf hf_maps T hdisj p.property
  let U : {x : E₁ // x ∈ Ω₁} → Opens E₁ := fun p ↦ (cover p).choose
  let χ₂ : {x : E₁ // x ∈ Ω₁} → 𝓓(Ω₂, ℂ) := fun p ↦ (cover p).choose_spec.choose
  let W₂ : {x : E₁ // x ∈ Ω₁} → Set E₂ := fun p ↦ (cover p).choose_spec.choose_spec.choose
  have hU_le : ∀ p, U p ≤ Ω₁ := fun p ↦ (cover p).choose_spec.choose_spec.choose_spec.2.1
  let localCLM : ∀ p, 𝓓(U p, ℝ) →L[ℝ] ℂ := fun p ↦
    let hs := (cover p).choose_spec.choose_spec.choose_spec
    localPullbackCLM hf T hs.2.1 hs.2.2.2.2.2.choose_spec.choose_spec.1
      hs.2.2.2.2.2.choose_spec.choose_spec.2
  have hU_sup : ⨆ p, U p = Ω₁ := le_antisymm
    (iSup_le hU_le)
    fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (cover ⟨x, hx⟩).choose_spec.choose_spec.choose_spec.1⟩
  have hcompat : ∀ p q (φ : 𝓓(U p ⊓ U q, ℝ)),
      localCLM p (monoCLM ℝ φ) = localCLM q (monoCLM ℝ φ) := by
    intro p q φ
    let φp : 𝓓(U p, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (monoCLM ℝ φ)
    let φq : 𝓓(U q, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (monoCLM ℝ φ)
    let φc : 𝓓(Ω₁, ℂ) := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (monoCLM ℝ (monoCLM ℝ φ : 𝓓(U p, ℝ)))
    have hp_s := (cover p).choose_spec.choose_spec.choose_spec
    have hq_s := (cover q).choose_spec.choose_spec.choose_spec
    have hφc_eq_p : (φc : E₁ → ℂ) = fun y ↦ ((monoCLM ℝ φ : 𝓓(U p, ℝ)) y : ℂ) := by
      ext y; simp [φc, monoCLM_apply, hU_le p]
    have hφc_eq_q : (φc : E₁ → ℂ) = fun y ↦ ((monoCLM ℝ φ : 𝓓(U q, ℝ)) y : ℂ) := by
      ext y; simp [φc, monoCLM_apply, hU_le p, inf_le_left, inf_le_right]
    have hfp : f '' tsupport φc ⊆ W₂ p := (image_mono fun x hx ↦ by
      rw [hφc_eq_p] at hx
      exact (monoCLM ℝ φ : 𝓓(U p, ℝ)).tsupport_subset
        ((tsupport_comp_subset Complex.ofReal_zero _) hx)).trans hp_s.2.2.2.1
    have hfq : f '' tsupport φc ⊆ W₂ q := (image_mono fun x hx ↦ by
      rw [hφc_eq_q] at hx
      exact (monoCLM ℝ φ : 𝓓(U q, ℝ)).tsupport_subset
        ((tsupport_comp_subset Complex.ofReal_zero _) hx)).trans hq_s.2.2.2.1
    have hp_eq : (fun η ↦ T.localFourier (χ₂ p) η * ∫ x : E₁, φc x * 𝐞 ⟪f x, η⟫) =
        fun η ↦ T.localFourier (χ₂ p) η * ∫ x : E₁, φp x * 𝐞 ⟪f x, η⟫ := by
      ext η; congr 2; ext x; simp [φp, hφc_eq_p]
    have hq_eq : (fun η ↦ T.localFourier (χ₂ q) η * ∫ x : E₁, φc x * 𝐞 ⟪f x, η⟫) =
        fun η ↦ T.localFourier (χ₂ q) η * ∫ x : E₁, φq x * 𝐞 ⟪f x, η⟫ := by
      ext η; congr 2; ext x; simp [φq, hφc_eq_q]
    have hp_lim := tendsto_integral_mul_translatePairing_eq_fourier T hp_s.2.2.1 hp_s.2.2.2.2.1
      hf φc hfp (hp_eq ▸ integrable_localPullback_of_bound
        hp_s.2.2.2.2.2.choose_spec.choose_spec.2 φp) (tendsto_stdBump_rOut (E := E₂))
    have hq_lim := tendsto_integral_mul_translatePairing_eq_fourier T hq_s.2.2.1 hq_s.2.2.2.2.1
      hf φc hfq (hq_eq ▸ integrable_localPullback_of_bound
        hq_s.2.2.2.2.2.choose_spec.choose_spec.2 φq) (tendsto_stdBump_rOut (E := E₂))
    have hvp : localCLM p (monoCLM ℝ φ) =
        ∫ η : E₂, T.localFourier (χ₂ p) η * ∫ x : E₁, φc x * 𝐞 ⟪f x, η⟫ := by
      dsimp only [localCLM, localPullbackCLM, χ₂]
      simp [hφc_eq_p]
    have hvq : localCLM q (monoCLM ℝ φ) =
        ∫ η : E₂, T.localFourier (χ₂ q) η * ∫ x : E₁, φc x * 𝐞 ⟪f x, η⟫ := by
      dsimp only [localCLM, localPullbackCLM, χ₂]
      simp [hφc_eq_q]
    rw [hvp, hvq]; exact tendsto_nhds_unique hp_lim hq_lim
  obtain ⟨S, hS, -⟩ := Distribution.existsUnique_gluing hU_sup hcompat
  let S' : 𝓓'(Ω₁, ℂ) := ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℂ _ S
  refine ⟨S', fun φ ↦ ?_⟩
  have hcover_φ : tsupport φ ⊆ ⋃ p : {x : E₁ // x ∈ Ω₁}, (U p : Set E₁) := fun x hx ↦ by
    have hxΩ : x ∈ Ω₁ := φ.tsupport_subset hx; rw [← hU_sup] at hxΩ
    exact mem_iUnion.mpr (Opens.mem_iSup.mp hxΩ)
  obtain ⟨s, ψ, hψ_sub, hsum, hψ_le⟩ := φ.exists_sum_subordinate (fun p ↦ (U p : Set E₁))
    (fun p ↦ (U p).isOpen) hcover_φ
  have hpiece : ∀ i : s, Tendsto (fun j : ℕ ↦
        ∫ x : E₁, ψ i x * T.translatePairing (bumpTestFunction (stdBump j)) (f x)) atTop
      (𝓝 (Distribution.complexPairing S' (ψ i))) := by
    intro ⟨p, hp⟩
    let ψp : 𝓓(U p, ℂ) :=
      ⟨ψ ⟨p, hp⟩, (ψ ⟨p, hp⟩).contDiff, (ψ ⟨p, hp⟩).hasCompactSupport, hψ_sub ⟨p, hp⟩⟩
    have hp_s := (cover p).choose_spec.choose_spec.choose_spec
    have hψ_mono : monoCLM ℝ ψp = ψ ⟨p, hp⟩ := TestFunction.ext fun x ↦ by
      simp [ψp, monoCLM_apply, hU_le p]
    have hS_eq : Distribution.complexPairing S' (ψ ⟨p, hp⟩) =
        ∫ η : E₂, T.localFourier (χ₂ p) η * ∫ x : E₁, ψ ⟨p, hp⟩ x * 𝐞 ⟪f x, η⟫ := by
      conv_lhs => rw [← hψ_mono, ← complexPairing_restrictCLM (Ω' := U p) S' ψp]
      have hres : restrictCLM S' =
          ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℂ _ (localCLM p) := by
        ext θ; rw [restrictCLM_apply]; exact DFunLike.congr_fun (hS p) θ
      rw [hres]
      dsimp only [localCLM]
      rw [complexPairing_localPullbackCLM]; rfl
    rw [hS_eq]
    exact tendsto_integral_mul_translatePairing_eq_fourier T hp_s.2.2.1 hp_s.2.2.2.2.1 hf
      (ψ ⟨p, hp⟩) ((image_mono (hψ_sub ⟨p, hp⟩)).trans hp_s.2.2.2.1)
      (integrable_localPullback_of_bound hp_s.2.2.2.2.2.choose_spec.choose_spec.2 ψp)
      (tendsto_stdBump_rOut (E := E₂))
  have hint_ev := eventually_integrable_mul_translatePairing hf hf_maps T
    φ.hasCompactSupport.isCompact φ.tsupport_subset (tendsto_stdBump_rOut (E := E₂))
  have hev_sum : (fun j : ℕ ↦
        ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (stdBump j)) (f x)) =ᶠ[atTop]
      fun j : ℕ ↦ ∑ i : s,
        ∫ x : E₁, ψ i x * T.translatePairing (bumpTestFunction (stdBump j)) (f x) := by
    refine hint_ev.mono fun j hj ↦ ?_
    dsimp only
    rw [← integral_finsetSum _ fun i _ ↦ hj (ψ i) (ψ i).continuous
      (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦
        hx (by simpa [h0] using hψ_le i x)) (isClosed_tsupport _))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsum_x : φ x = ∑ i : s, ψ i x := by
      simpa using (congrFun (congrArg DFunLike.coe hsum) x).symm
    rw [hsum_x, Finset.sum_mul]
  have hS_sum : ∑ i : s, Distribution.complexPairing S' (ψ i) =
      Distribution.complexPairing S' φ := by rw [← map_sum, hsum]
  rw [← hS_sum]
  exact (tendsto_finsetSum _ fun i _ ↦ hpiece i).congr' hev_sum.symm

/-- **Hörmander's distributional pullback** $f^*T \in \mathcal{D}'(\Omega_1, \mathbb{C})$ of a
distribution $T \in \mathcal{D}'(\Omega_2, \mathbb{C})$ along a smooth map $f : \Omega_1 \to
\Omega_2$ satisfying the wavefront transversality condition `Disjoint (normalSet f Ω₁)
T.waveFrontSet`. -/
noncomputable def pullback {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (T : 𝓓'(Ω₂, ℂ)) (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) : 𝓓'(Ω₁, ℂ) :=
  (existsUnique_pullback_gluing hf hf_maps T hdisj).choose

/-- **Mollifier limit characterization of `pullback`.** For every complex test function `φ` and
every sequence/net of normalized radial bumps `ρ_i` with `rOut → 0`, the regularized pairings
`∫ x, φ x * (T * ρ_i)(f x)` converge to `(pullback hf hf_maps T hdisj).complexPairing φ`. -/
theorem tendsto_complexPairing_pullback_mollifier {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) (φ : 𝓓(Ω₁, ℂ))
    {ι : Type*} {l : Filter ι} {ρ : ι → ContDiffBump (0 : E₂)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (ρ i)) (f x)) l
      (𝓝 ((pullback hf hf_maps T hdisj).complexPairing φ)) := by
  have hcover_φ : tsupport φ ⊆ ⋃ p : {x : E₁ // x ∈ Ω₁},
      ((exists_local_pullback_data hf hf_maps T hdisj p.property).choose : Set E₁) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, φ.tsupport_subset hx⟩,
      (exists_local_pullback_data hf hf_maps T hdisj
        (φ.tsupport_subset hx)).choose_spec.choose_spec.choose_spec.1⟩
  obtain ⟨s, ψ, hψ_sub, hsum, hψ_le⟩ := φ.exists_sum_subordinate
    (fun p : {x : E₁ // x ∈ Ω₁} ↦
      ((exists_local_pullback_data hf hf_maps T hdisj p.property).choose : Set E₁))
    (fun p ↦ (exists_local_pullback_data hf hf_maps T hdisj p.property).choose.isOpen) hcover_φ
  have hpiece : ∀ i : s, Tendsto (fun j ↦
        ∫ x : E₁, ψ i x * T.translatePairing (bumpTestFunction (ρ j)) (f x)) l
      (𝓝 ((pullback hf hf_maps T hdisj).complexPairing (ψ i))) := by
    intro ⟨p, hp⟩
    let d := exists_local_pullback_data hf hf_maps T hdisj p.property
    let U := d.choose
    let χ₂ := d.choose_spec.choose
    let W₂ := d.choose_spec.choose_spec.choose
    have hs := d.choose_spec.choose_spec.choose_spec
    let ψp : 𝓓(U, ℂ) :=
      ⟨ψ ⟨p, hp⟩, (ψ ⟨p, hp⟩).contDiff, (ψ ⟨p, hp⟩).hasCompactSupport, hψ_sub ⟨p, hp⟩⟩
    have hint_p : Integrable (fun η : E₂ ↦
        T.localFourier χ₂ η * ∫ x : E₁, ψ ⟨p, hp⟩ x * 𝐞 ⟪f x, η⟫) :=
      integrable_localPullback_of_bound hs.2.2.2.2.2.choose_spec.choose_spec.2 ψp
    have hfour_std := tendsto_integral_mul_translatePairing_eq_fourier T hs.2.2.1 hs.2.2.2.2.1 hf
      (ψ ⟨p, hp⟩) ((image_mono (hψ_sub ⟨p, hp⟩)).trans hs.2.2.2.1) hint_p
      (tendsto_stdBump_rOut (E := E₂))
    have hstd := (existsUnique_pullback_gluing hf hf_maps T hdisj).choose_spec (ψ ⟨p, hp⟩)
    have hS_eq : (pullback hf hf_maps T hdisj).complexPairing (ψ ⟨p, hp⟩) =
        ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, ψ ⟨p, hp⟩ x * 𝐞 ⟪f x, η⟫ :=
      tendsto_nhds_unique hstd hfour_std
    rw [hS_eq]
    exact tendsto_integral_mul_translatePairing_eq_fourier T hs.2.2.1 hs.2.2.2.2.1 hf
      (ψ ⟨p, hp⟩) ((image_mono (hψ_sub ⟨p, hp⟩)).trans hs.2.2.2.1) hint_p hρ
  have hint_ev := eventually_integrable_mul_translatePairing hf hf_maps T
    φ.hasCompactSupport.isCompact φ.tsupport_subset hρ
  have hev_sum : (fun j ↦ ∫ x : E₁, φ x * T.translatePairing (bumpTestFunction (ρ j)) (f x)) =ᶠ[l]
      fun j ↦ ∑ i : s, ∫ x : E₁, ψ i x * T.translatePairing (bumpTestFunction (ρ j)) (f x) := by
    refine hint_ev.mono fun j hj ↦ ?_
    dsimp only
    rw [← integral_finsetSum _ fun i _ ↦ hj (ψ i) (ψ i).continuous
      (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦
        hx (by simpa [h0] using hψ_le i x)) (isClosed_tsupport _))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsum_x : φ x = ∑ i : s, ψ i x := by
      simpa using (congrFun (congrArg DFunLike.coe hsum) x).symm
    rw [hsum_x, Finset.sum_mul]
  have hS_sum : ∑ i : s, (pullback hf hf_maps T hdisj).complexPairing (ψ i) =
      (pullback hf hf_maps T hdisj).complexPairing φ := by rw [← map_sum, hsum]
  rw [← hS_sum]
  exact (tendsto_finsetSum _ fun i _ ↦ hpiece i).congr' hev_sum.symm

/-- **Localized oscillatory-Fourier integral representation of `pullback`.** Whenever `χ₂ = 1` on
an open neighborhood `W₂` of `f '' tsupport φ` and `η ↦ T.localFourier χ₂ η * ∫ x, φ x * 𝐞 ⟪f x, η⟫`
is integrable, `(pullback hf hf_maps T hdisj).complexPairing φ` equals that Fourier integral. -/
theorem complexPairing_pullback_eq_integral {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet)
    {χ₂ : 𝓓(Ω₂, ℂ)} {W₂ : Set E₂} (hW₂ : IsOpen W₂) (hχ₂_one : ∀ y ∈ W₂, χ₂ y = 1)
    {φ : 𝓓(Ω₁, ℂ)} (hf_maps_φ : f '' tsupport φ ⊆ W₂)
    (h_int : Integrable (fun η : E₂ ↦ T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫)) :
    (pullback hf hf_maps T hdisj).complexPairing φ =
      ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 ⟪f x, η⟫ :=
  tendsto_nhds_unique
    (tendsto_complexPairing_pullback_mollifier hf hf_maps T hdisj φ
      (tendsto_stdBump_rOut (E := E₂)))
    (tendsto_integral_mul_translatePairing_eq_fourier T hW₂ hχ₂_one hf φ hf_maps_φ h_int
      (tendsto_stdBump_rOut (E := E₂)))

/-- **Uniqueness of `pullback` from mollifier limits.** Any distribution `S : 𝓓'(Ω₁, ℂ)` obtained
as the mollifier limit `∫ x, φ x * (T * ρ_i)(f x) → S φ` for all real test functions `φ` equals
`pullback hf hf_maps T hdisj`. -/
theorem eq_pullback_of_tendsto_mollifier {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) {S : 𝓓'(Ω₁, ℂ)}
    {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → ContDiffBump (0 : E₂)}
    (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0))
    (hS : ∀ φ : 𝓓(Ω₁, ℝ),
      Tendsto (fun i ↦ ∫ x : E₁, (φ x : ℂ) * T.translatePairing (bumpTestFunction (ρ i)) (f x)) l
        (𝓝 (S φ))) :
    S = pullback hf hf_maps T hdisj := by
  ext φ
  have h1 := tendsto_complexPairing_pullback_mollifier hf hf_maps T hdisj
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) hρ
  rw [complexPairing_postcompCLM_ofRealCLM] at h1
  exact tendsto_nhds_unique (hS φ) (by simpa using h1)

@[simp] theorem pullback_zero {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂) :
    pullback hf hf_maps 0 (by rw [waveFrontSet_zero]; exact disjoint_empty _) = 0 := by
  symm; refine eq_pullback_of_tendsto_mollifier hf hf_maps 0 _
    (tendsto_stdBump_rOut (E := E₂)) fun φ ↦ ?_
  simp [translatePairing_zero]

theorem pullback_add {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (T₁ T₂ : 𝓓'(Ω₂, ℂ)) (h₁ : Disjoint (normalSet f Ω₁) T₁.waveFrontSet)
    (h₂ : Disjoint (normalSet f Ω₁) T₂.waveFrontSet) :
    pullback hf hf_maps (T₁ + T₂)
        ((h₁.union_right h₂).mono_right (waveFrontSet_add_subset T₁ T₂)) =
      pullback hf hf_maps T₁ h₁ + pullback hf hf_maps T₂ h₂ := by
  symm; refine eq_pullback_of_tendsto_mollifier hf hf_maps (T₁ + T₂) _
    (tendsto_stdBump_rOut (E := E₂)) fun φ ↦ ?_
  have hl₁ := tendsto_complexPairing_pullback_mollifier hf hf_maps T₁ h₁
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) (tendsto_stdBump_rOut (E := E₂))
  have hl₂ := tendsto_complexPairing_pullback_mollifier hf hf_maps T₂ h₂
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) (tendsto_stdBump_rOut (E := E₂))
  rw [complexPairing_postcompCLM_ofRealCLM] at hl₁ hl₂
  simp only [postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply] at hl₁ hl₂
  have hev₁ := eventually_integrable_mul_translatePairing hf hf_maps T₁
    φ.hasCompactSupport.isCompact φ.tsupport_subset (tendsto_stdBump_rOut (E := E₂))
  have hev₂ := eventually_integrable_mul_translatePairing hf hf_maps T₂
    φ.hasCompactSupport.isCompact φ.tsupport_subset (tendsto_stdBump_rOut (E := E₂))
  refine (hl₁.add hl₂).congr' ((hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_)
  have hf₁ := hn₁ (fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.continuous.comp φ.continuous)
    (tsupport_comp_subset Complex.ofReal_zero (φ : E₁ → ℝ))
  have hf₂ := hn₂ (fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.continuous.comp φ.continuous)
    (tsupport_comp_subset Complex.ofReal_zero (φ : E₁ → ℝ))
  have hsum : (fun x : E₁ ↦ (φ x : ℂ) * (T₁ + T₂).translatePairing
      (bumpTestFunction (stdBump n)) (f x)) =
      fun x ↦ (φ x : ℂ) * T₁.translatePairing (bumpTestFunction (stdBump n)) (f x) +
        (φ x : ℂ) * T₂.translatePairing (bumpTestFunction (stdBump n)) (f x) := by
    ext x; simp [translatePairing_add, mul_add]
  dsimp only
  rw [hsum, integral_add hf₁ hf₂]

theorem pullback_smul {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (c : ℂ) (T : 𝓓'(Ω₂, ℂ)) (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    pullback hf hf_maps (c • T) (hdisj.mono_right (waveFrontSet_smul_subset c T)) =
      c • pullback hf hf_maps T hdisj := by
  symm; refine eq_pullback_of_tendsto_mollifier hf hf_maps (c • T) _
    (tendsto_stdBump_rOut (E := E₂)) fun φ ↦ ?_
  have hl := tendsto_complexPairing_pullback_mollifier hf hf_maps T hdisj
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) (tendsto_stdBump_rOut (E := E₂))
  rw [complexPairing_postcompCLM_ofRealCLM] at hl
  refine (hl.const_mul c).congr fun n ↦ ?_
  simp only [postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
    translatePairing_smul, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

theorem pullback_neg {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (T : 𝓓'(Ω₂, ℂ)) (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    pullback hf hf_maps (-T) (by simpa [waveFrontSet_neg] using hdisj) =
      -pullback hf hf_maps T hdisj := by
  have h := pullback_smul hf hf_maps (-1 : ℂ) T hdisj
  rw [← neg_one_smul ℂ (pullback hf hf_maps T hdisj), ← h]
  have hT : ∀ S (hS : Disjoint (normalSet f Ω₁) S.waveFrontSet),
      S = (-1 : ℂ) • T →
      pullback hf hf_maps S hS =
        pullback hf hf_maps ((-1 : ℂ) • T)
          (hdisj.mono_right (waveFrontSet_smul_subset (-1) T)) := by
    rintro S hS rfl; rfl
  exact hT (-T) _ (neg_one_smul ℂ T).symm

theorem pullback_sub {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (T₁ T₂ : 𝓓'(Ω₂, ℂ)) (h₁ : Disjoint (normalSet f Ω₁) T₁.waveFrontSet)
    (h₂ : Disjoint (normalSet f Ω₁) T₂.waveFrontSet) :
    pullback hf hf_maps (T₁ - T₂)
        ((h₁.union_right h₂).mono_right (waveFrontSet_sub_subset T₁ T₂)) =
      pullback hf hf_maps T₁ h₁ - pullback hf hf_maps T₂ h₂ := by
  have hneg : Disjoint (normalSet f Ω₁) (-T₂).waveFrontSet := by
    simpa [waveFrontSet_neg] using h₂
  have hadd := pullback_add hf hf_maps T₁ (-T₂) h₁ hneg
  rw [pullback_neg] at hadd
  simpa [sub_eq_add_neg] using hadd

/-- Restriction of `pullback` to an open subset `U ≤ Ω₁` equals the pullback of `T` along
`f|_U`. -/
theorem restrictCLM_pullback {U : Opens E₁} (hU : U ≤ Ω₁) {f : E₁ → E₂}
    (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    (restrictCLM (pullback hf hf_maps T hdisj) : 𝓓'(U, ℂ)) =
      pullback (hf.mono hU) (hf_maps.mono_left hU) T (hdisj.mono_left (normalSet_mono hU)) := by
  refine eq_pullback_of_tendsto_mollifier (hf.mono hU) (hf_maps.mono_left hU) T _
    (tendsto_stdBump_rOut (E := E₂)) fun φ ↦ ?_
  have hl := tendsto_complexPairing_pullback_mollifier hf hf_maps T hdisj
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (monoCLM ℝ φ)) (tendsto_stdBump_rOut (E := E₂))
  rw [complexPairing_postcompCLM_ofRealCLM, ← restrictCLM_apply (Ω' := U) _ φ] at hl
  exact hl.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [monoCLM_apply, hU])

/-- Support inclusion inside the ambient space: `dsupport (f^*T)` is contained in the closure of
`Ω₁ ∩ f⁻¹(dsupport T)`. -/
theorem dsupport_pullback_subset {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁) (hf_maps : MapsTo f Ω₁ Ω₂)
    (T : 𝓓'(Ω₂, ℂ)) (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    dsupport (pullback hf hf_maps T hdisj) ⊆ closure ((Ω₁ : Set E₁) ∩ f ⁻¹' dsupport T) := by
  intro x hx; by_contra hx_not
  refine ((notMem_dsupport_iff x).mpr ⟨(closure ((Ω₁ : Set E₁) ∩ f ⁻¹' dsupport T))ᶜ,
    fun φ hφ ↦ ?_, isClosed_closure.isOpen_compl, hx_not⟩) hx
  have hK : IsCompact (f '' tsupport φ) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hf.continuousOn.mono φ.tsupport_subset)
  obtain ⟨r₀, hr₀, hr₀T⟩ := hK.exists_cthickening_subset_open isClosed_dsupport.isOpen_compl
    (fun y hy hm ↦ by
      rcases hy with ⟨z, hz, rfl⟩
      exact hφ hz (subset_closure ⟨φ.tsupport_subset hz, hm⟩))
  have hl := tendsto_complexPairing_pullback_mollifier hf hf_maps T hdisj
    (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ) (tendsto_stdBump_rOut (E := E₂))
  rw [complexPairing_postcompCLM_ofRealCLM] at hl
  have hev0 : (fun n : ℕ ↦ ∫ z : E₁, (φ z : ℂ) *
      T.translatePairing (bumpTestFunction (stdBump n)) (f z)) =ᶠ[atTop] 0 := by
    filter_upwards [(tendsto_stdBump_rOut (E := E₂)).eventually (gt_mem_nhds hr₀)] with n hn
    have hz0 : ∀ z : E₁,
        (φ z : ℂ) * T.translatePairing (bumpTestFunction (stdBump n)) (f z) = 0 := fun z ↦ by
      by_cases hz : z ∈ tsupport φ
      · have ht0 : T.translatePairing (bumpTestFunction (stdBump n)) (f z) = 0 := by
          by_cases hm : MapsTo (· + f z) (tsupport (bumpTestFunction (stdBump n))) Ω₂
          · rw [T.translatePairing_eq (translateBump_apply (stdBump n) (f z) hm)]
            refine isVanishingOn_compl_dsupport T _ fun w hw ↦ ?_
            have hw_ball := tsupport_translateBump_subset (stdBump n) (f z) hm hw
            exact hr₀T (Metric.mem_cthickening_of_dist_le w (f z) r₀ (f '' tsupport φ)
              ⟨z, hz, rfl⟩ (by simpa [mem_closedBall] using hw_ball.trans hn.le))
          · exact T.translatePairing_eq_zero_of_not_mapsTo hm
        simp [ht0]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    simp [hz0]
  exact tendsto_nhds_unique (by simpa using hl) (tendsto_const_nhds.congr' hev0.symm)

/-- Relative support inclusion inside `Ω₁`: `dsupport (f^*T) ∩ Ω₁ ⊆ Ω₁ ∩ f⁻¹(dsupport T)`. -/
theorem inter_dsupport_pullback_subset {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    dsupport (pullback hf hf_maps T hdisj) ∩ (Ω₁ : Set E₁) ⊆
      (Ω₁ : Set E₁) ∩ f ⁻¹' dsupport T := by
  intro x ⟨hx, hxΩ⟩; by_contra hx_not
  have hopen : IsOpen ((Ω₁ : Set E₁) ∩ f ⁻¹' (dsupport T)ᶜ) :=
    isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzT⟩ ↦ Filter.inter_mem (Ω₁.isOpen.mem_nhds hzΩ)
      ((hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hzΩ)).preimage_mem_nhds
        (isClosed_dsupport.isOpen_compl.mem_nhds hzT))
  have hcl : closure ((Ω₁ : Set E₁) ∩ f ⁻¹' dsupport T) ⊆
      ((Ω₁ : Set E₁) ∩ f ⁻¹' (dsupport T)ᶜ)ᶜ :=
    closure_minimal (fun z ⟨hzΩ, hzT⟩ hc ↦ hc.2 hzT) hopen.isClosed_compl
  exact hcl (dsupport_pullback_subset hf hf_maps T hdisj hx) ⟨hxΩ, fun hm ↦ hx_not ⟨hxΩ, hm⟩⟩

/-- **Compatibility with smooth functions.** Pulling back the distribution `ofFun Ω₂ h volume ⊤`
of a smooth function `h` on `Ω₂` yields `ofFun Ω₁ (h ∘ f) volume ⊤`. -/
theorem pullback_ofFun_contDiffOn {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) {h : E₂ → ℂ} (hh : ContDiffOn ℝ ∞ h Ω₂) :
    pullback hf hf_maps (ofFun Ω₂ h volume ⊤)
        (by rw [waveFrontSet_ofFun_eq_empty hh]; exact disjoint_empty _) =
      ofFun Ω₁ (h ∘ f) volume ⊤ := by
  symm; refine eq_pullback_of_tendsto_mollifier hf hf_maps (ofFun Ω₂ h volume ⊤) _
    (tendsto_stdBump_rOut (E := E₂)) fun φ ↦ ?_
  have hh_loc : LocallyIntegrableOn h Ω₂ volume :=
    hh.continuousOn.locallyIntegrableOn Ω₂.isOpen.measurableSet
  have hhf_loc : LocallyIntegrableOn (h ∘ f) Ω₁ volume :=
    (hh.continuousOn.comp hf.continuousOn hf_maps).locallyIntegrableOn Ω₁.isOpen.measurableSet
  rw [ofFun_apply hhf_loc, Metric.tendsto_nhds]; intro ε hε
  have hK₁ : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  have hK₂ : IsCompact (f '' tsupport φ) :=
    hK₁.image_of_continuousOn (hf.continuousOn.mono φ.tsupport_subset)
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := hK₂.exists_cthickening_subset_open Ω₂.isOpen
    fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hf_maps (φ.tsupport_subset hx)
  obtain ⟨M_φ, hM_φ⟩ := hK₁.exists_bound_of_continuousOn φ.continuous.continuousOn
  let M_φ' := 1 + max 0 M_φ
  have hM_φ' : 0 < M_φ' := by positivity
  let M_int := M_φ' * (1 + volume.real (tsupport φ))
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₂.cthickening.uniformContinuousOn_of_continuous (hh.continuousOn.mono hr₀Ω))
    (ε / (2 * M_int)) (div_pos hε (by positivity))
  have hev_int := eventually_integrable_mul_translatePairing hf hf_maps (ofFun Ω₂ h volume ⊤) hK₁
    φ.tsupport_subset (tendsto_stdBump_rOut (E := E₂))
  refine (((tendsto_stdBump_rOut (E := E₂)).eventually (gt_mem_nhds (lt_min hr₀ hδ))).and
    hev_int).mono fun n ⟨hn, hn_int⟩ ↦ ?_
  have hnr₀ : (stdBump (E := E₂) n).rOut < r₀ := lt_of_lt_of_le hn (min_le_left _ _)
  have hnδ : (stdBump (E := E₂) n).rOut < δ := lt_of_lt_of_le hn (min_le_right _ _)
  have hcont_bump_h (x : E₁) (_hx : x ∈ tsupport φ)
      (hm : MapsTo (· + f x) (tsupport (bumpTestFunction (stdBump n))) Ω₂) :
      Continuous fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * h (f x + w) :=
    continuous_iff_continuousAt.mpr fun w₀ ↦ by
      by_cases hw₀ : w₀ ∈ tsupport (bumpTestFunction (stdBump n))
      · exact (Complex.ofRealCLM.continuous.comp (stdBump n).continuous_normed).continuousAt.mul
          ((hh.continuousOn.continuousAt (Ω₂.isOpen.mem_nhds
            (by simpa [add_comm] using hm hw₀))).comp (continuousAt_const.add continuousAt_id))
      · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw₀] with u hu
        have hu0 : (stdBump n).normed volume u = 0 := by
          rw [← bumpTestFunction_apply]; exact image_eq_zero_of_notMem_tsupport hu
        simp [hu0]
  have hpt : ∀ x : E₁,
      (φ x : ℂ) * (ofFun Ω₂ h volume ⊤).translatePairing (bumpTestFunction (stdBump n)) (f x) -
        φ x • h (f x) =
      (φ x : ℂ) *
        ∫ w : E₂, ((stdBump n).normed volume w : ℂ) * (h (f x + w) - h (f x)) := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hm : MapsTo (· + f x) (tsupport (bumpTestFunction (stdBump n))) Ω₂ := fun w hw ↦
        hr₀Ω (Metric.mem_cthickening_of_dist_le (w + f x) (f x) r₀ (f '' tsupport φ) ⟨x, hx, rfl⟩
          (by simpa [dist_eq_norm] using
            (mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hw)).trans hnr₀.le))
      rw [translatePairing_eq _ (translateBump_apply (stdBump n) (f x) hm), ofFun_apply hh_loc,
        show ∫ y : E₂, translateBump (stdBump n) (f x) hm y • h y =
          ∫ w : E₂, ((stdBump n).normed volume w : ℂ) * h (f x + w) from by
        rw [← integral_add_right_eq_self _ (f x)]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by
          simp [translateBump_apply, add_comm w (f x), Complex.real_smul])]
      have hi1 : Integrable (fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * h (f x + w)) :=
        (hcont_bump_h x hx hm).integrable_of_hasCompactSupport
          (((stdBump n).hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right)
      have hi2 : Integrable fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * h (f x) :=
        ((Complex.ofRealCLM.continuous.comp (stdBump n).continuous_normed
          ).integrable_of_hasCompactSupport ((stdBump n).hasCompactSupport_normed.comp_left
            Complex.ofReal_zero)).mul_const _
      have h1_int : ∫ w : E₂, ((stdBump n).normed volume w : ℂ) * h (f x) = h (f x) := by
        rw [integral_mul_const, show ∫ w : E₂, ((stdBump n).normed volume w : ℂ) = 1 from by
          rw [← Complex.ofReal_one, ← (stdBump (E := E₂) n).integral_normed (μ := volume)]
          simpa using (Complex.ofRealCLM.integral_comp_comm
            ((stdBump (E := E₂) n).integrable_normed (μ := volume))),
          one_mul]
      have hsub_int :
          (∫ w : E₂, ((stdBump n).normed volume w : ℂ) * h (f x + w)) - h (f x) =
            ∫ w : E₂, ((stdBump n).normed volume w : ℂ) * (h (f x + w) - h (f x)) := by
        have hd : (fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * (h (f x + w) - h (f x))) =
            fun w ↦ ((stdBump n).normed volume w : ℂ) * h (f x + w) -
              ((stdBump n).normed volume w : ℂ) * h (f x) := funext fun w ↦ by ring
        rw [hd, integral_sub hi1 hi2, h1_int]
      rw [Complex.real_smul, ← mul_sub, hsub_int]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi_l := hn_int (fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.continuous.comp φ.continuous)
    (tsupport_comp_subset Complex.ofReal_zero (φ : E₁ → ℝ))
  have hi_r : Integrable fun x : E₁ ↦ φ x • h (f x) := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
      φ.hasCompactSupport.smul_right
    by_cases hx₀ : x₀ ∈ tsupport φ
    · exact φ.continuous.continuousAt.smul ((hh.continuousOn.continuousAt (Ω₂.isOpen.mem_nhds
        (hf_maps (φ.tsupport_subset hx₀)))).comp (hf.continuousOn.continuousAt
          (Ω₁.isOpen.mem_nhds (φ.tsupport_subset hx₀))))
    · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx₀] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  rw [dist_eq_norm]
  change ‖(∫ x : E₁, (φ x : ℂ) * (ofFun Ω₂ h volume ⊤).translatePairing
      (bumpTestFunction (stdBump n)) (f x)) - ∫ x : E₁, φ x • h (f x)‖ < ε
  rw [← integral_sub hi_l hi_r]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hpt_bd : ∀ x : E₁,
      ‖(φ x : ℂ) * (ofFun Ω₂ h volume ⊤).translatePairing (bumpTestFunction (stdBump n)) (f x) -
        φ x • h (f x)‖ ≤ (tsupport φ).indicator (fun _ ↦ M_φ' * (ε / (2 * M_int))) x := fun x ↦ by
    rw [hpt x]; by_cases hx : x ∈ tsupport φ
    · simp only [indicator_of_mem hx, norm_mul, Complex.norm_real]
      refine mul_le_mul ((hM_φ x hx).trans ((le_max_right _ _).trans (by linarith))) ?_
        (norm_nonneg _) (by positivity)
      refine (norm_integral_le_integral_norm _).trans ?_
      have hm : MapsTo (· + f x) (tsupport (bumpTestFunction (stdBump n))) Ω₂ := fun u hu ↦
        hr₀Ω (Metric.mem_cthickening_of_dist_le (u + f x) (f x) r₀ (f '' tsupport φ) ⟨x, hx, rfl⟩
          (by simpa [dist_eq_norm] using
            (mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hu)).trans hnr₀.le))
      have hint_sub : Integrable fun w : E₂ ↦
          ‖((stdBump n).normed volume w : ℂ) * (h (f x + w) - h (f x))‖ := by
        have hi1 : Integrable (fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * h (f x + w)) :=
          (hcont_bump_h x hx hm).integrable_of_hasCompactSupport
            (((stdBump n).hasCompactSupport_normed.comp_left Complex.ofReal_zero).mul_right)
        have hi2 : Integrable fun w : E₂ ↦ ((stdBump n).normed volume w : ℂ) * h (f x) :=
          ((Complex.ofRealCLM.continuous.comp (stdBump n).continuous_normed
            ).integrable_of_hasCompactSupport ((stdBump n).hasCompactSupport_normed.comp_left
              Complex.ofReal_zero)).mul_const _
        simpa only [mul_sub, Pi.sub_apply] using (hi1.sub hi2).norm
      calc ∫ w : E₂, ‖((stdBump n).normed volume w : ℂ) * (h (f x + w) - h (f x))‖
          ≤ ∫ w : E₂, (ε / (2 * M_int)) * (stdBump n).normed volume w :=
            integral_mono hint_sub ((stdBump n).integrable_normed.const_mul _) fun w ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((stdBump n).nonneg_normed w),
                mul_comm]
              by_cases hw : w ∈ tsupport (bumpTestFunction (stdBump n))
              · have hw_le : ‖w‖ ≤ (stdBump n).rOut :=
                  mem_closedBall_zero_iff.mp (tsupport_bumpTestFunction_subset _ hw)
                have hdif := hδ_unif (f x + w) (Metric.mem_cthickening_of_dist_le (f x + w) (f x) r₀
                  (f '' tsupport φ) ⟨x, hx, rfl⟩
                  (by simpa [dist_eq_norm] using hw_le.trans hnr₀.le)) (f x)
                  (Metric.mem_cthickening_of_dist_le (f x) (f x) r₀
                    (f '' tsupport φ) ⟨x, hx, rfl⟩ (by simp [hr₀.le]))
                  (by simpa [dist_eq_norm] using hw_le.trans_lt hnδ)
                rw [dist_eq_norm] at hdif
                exact mul_le_mul_of_nonneg_right hdif.le ((stdBump n).nonneg_normed w)
              · have h0 : (stdBump n).normed volume w = 0 := by
                  rw [← bumpTestFunction_apply]; exact image_eq_zero_of_notMem_tsupport hw
                simp [h0]
        _ = ε / (2 * M_int) := by
            rw [integral_const_mul, (stdBump n).integral_normed, mul_one]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  calc ∫ x : E₁, ‖(φ x : ℂ) * (ofFun Ω₂ h volume ⊤).translatePairing
          (bumpTestFunction (stdBump n)) (f x) - φ x • h (f x)‖
      ≤ ∫ x : E₁, (tsupport φ).indicator (fun _ ↦ M_φ' * (ε / (2 * M_int))) x :=
        integral_mono (hi_l.sub hi_r).norm ((integrable_indicator_iff hK₁.isClosed.measurableSet
          ).mpr (integrableOn_const hK₁.measure_lt_top.ne)) hpt_bd
    _ = volume.real (tsupport φ) * (M_φ' * (ε / (2 * M_int))) := by
        rw [integral_indicator_const _ hK₁.isClosed.measurableSet, smul_eq_mul]
    _ = ε / 2 * (M_φ' * volume.real (tsupport φ) / M_int) := by
        have hMint0 : M_int ≠ 0 := by positivity
        field_simp
    _ ≤ ε / 2 * 1 := by
        gcongr; rw [div_le_one (by positivity)]; dsimp [M_int]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM_φ'.le
    _ < ε := by linarith

end HormanderPullback
end Distribution
