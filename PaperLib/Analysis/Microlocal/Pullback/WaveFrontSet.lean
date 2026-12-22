module

public import PaperLib.Analysis.Microlocal.Pullback.Hormander

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Convolution
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.PositiveDefinite.FourierAtom

/-!
# Wavefront Set and Identity Functoriality of Hörmander's Distributional Pullback

This module establishes the wavefront set upper bound and identity invariance of Hörmander's
distributional pullback `Distribution.pullback`:

1. **Wavefront set inclusion**: under `Disjoint (normalSet f Ω₁) T.waveFrontSet`, the wavefront set
   of the pullback `f^* T` is contained in the cotangent pullback `cotangentPullback f Ω₁
   T.waveFrontSet`:
   `(pullback hf hf_maps T hdisj).waveFrontSet ⊆ cotangentPullback f Ω₁ T.waveFrontSet`.
2. **Identity invariance**: `pullback` along the identity map on `Ω₁` equals `T`
   (`Distribution.pullback_id`).

## Main declarations

* `Distribution.waveFrontSet_pullback_subset`:
  `(pullback hf hf_maps T hdisj).waveFrontSet ⊆ cotangentPullback f Ω₁ T.waveFrontSet`.
* `Distribution.pullback_id`:
  `pullback contDiffOn_id mapsTo_id T _ = T`.

## References

* Brian Sherson, *Wavefront sets of convolutions of distributions with (weighted) line integral
  distributions*, arXiv:1507.06704 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace InnerProduct ContDiff
  CompactConvergenceCLM Convolution Pointwise

namespace Distribution

section PullbackWaveFrontSet

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}

omit [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma integrable_mul_fourierChar_phase {U : Opens E₁} {f : E₁ → E₂}
    (hf : ContDiffOn ℝ ∞ f Ω₁) (hU : U ≤ Ω₁) (φ : 𝓓(U, ℂ)) (η : E₂) (ξ : E₁) :
    Integrable fun x : E₁ ↦ φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport.mul_right
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ Ω₁
  · exact φ.continuous.continuousAt.mul
      ((continuous_subtypeVal.comp Real.continuous_fourierChar).continuousAt.comp
        (((hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hx₀)).inner continuousAt_const).sub
          (continuousAt_id.inner (continuousAt_const (y := ξ)))))
  · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      fun hm ↦ hx₀ (hU (φ.tsupport_subset hm))] with x hx
    simp [image_eq_zero_of_notMem_tsupport hx]

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma exists_uniform_C_bound {K : Set E₁} (hK : IsCompact K) (φ : E₁ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ N, ∀ x : E₁, ‖iteratedFDeriv ℝ j φ x‖ ≤ B := by
  have h_each : ∀ j : Fin (N + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ K, ‖iteratedFDeriv ℝ (j : ℕ) φ x‖ ≤ M := fun j ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((hφ.continuous_iteratedFDeriv (m := (j : ℕ)) (by simp)).continuousOn)
    exact ⟨max (0 : ℝ) M, le_max_left (0 : ℝ) M,
      fun x hx ↦ (hM x hx).trans (le_max_right (0 : ℝ) M)⟩
  choose M hM0 hM using h_each
  have hsum_nn : 0 ≤ ∑ j : Fin (N + 1), M j := Finset.sum_nonneg fun i _ ↦ hM0 i
  have hB_pos : 0 < 1 + ∑ j : Fin (N + 1), M j := by linarith
  refine ⟨1 + ∑ j : Fin (N + 1), M j, hB_pos, fun j hj x ↦ ?_⟩
  by_cases hx : x ∈ K
  · have hle : ‖iteratedFDeriv ℝ j φ x‖ ≤ M ⟨j, Nat.lt_succ_of_le hj⟩ :=
      hM ⟨j, Nat.lt_succ_of_le hj⟩ x hx
    have hsum : M ⟨j, Nat.lt_succ_of_le hj⟩ ≤ ∑ i : Fin (N + 1), M i :=
      Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ _)
    linarith
  · have h0 : iteratedFDeriv ℝ j φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφK (tsupport_iteratedFDeriv_subset _ hm))
    rw [h0, norm_zero]
    exact hB_pos.le

omit [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma isOpen_forall_compact_lt {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {g : E₂ → α → ℝ} (hg : Continuous (Function.uncurry g)) (c : ℝ) :
    IsOpen {η : E₂ | ∀ a ∈ K, c < g η a} := by
  refine isOpen_iff_mem_nhds.mpr fun η₀ hη₀ ↦ ?_
  have hsub : {η₀} ×ˢ K ⊆ {p : E₂ × α | c < g p.1 p.2} := by
    rintro ⟨η, a⟩ ⟨rfl, ha⟩
    exact hη₀ a ha
  obtain ⟨U, V, hU, hV, hη₀U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_lt continuous_const hg) hsub
  filter_upwards [hU.mem_nhds (singleton_subset_iff.mp hη₀U)] with η hη a ha
  exact hUV (mk_mem_prod hη (hKV ha))

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] in
private lemma norm_adjoint_sub_ge_of_rect (L : E₂ →L[ℝ] E₁) {ξ₀ : E₁} (hξ₀ : 0 < ‖ξ₀‖)
    {ap c₀ c_cut r_min r_high : ℝ} (hc₀ : 0 < c₀)
    (hc₀_le : c₀ ≤ 1 / (4 * (‖L‖ + 1))) (hr_min : r_min = c₀ / 2)
    (hr_high : r_high = 2 * (‖L‖ + 1) + 2)
    (hc_cut : c_cut = min (c₀ / 2) (1 / (4 * (‖L‖ + 1))))
    {η : E₂} (hη0 : η ≠ 0)
    (hrec : ∀ (ξ₁ : E₁) (t : ℝ), ‖ξ₁‖ = 1 →
      ‖ξ₁ - (‖ξ₁‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖ξ₁‖ → r_min ≤ t → t ≤ r_high →
      (3 * c₀ / 2) * (1 + t) < ‖L (‖η‖⁻¹ • η) - t • ξ₁‖)
    {ξ : E₁} (hξ0 : ξ ≠ 0) (hξ_cone : ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖ξ‖) :
    2 * c_cut * (‖η‖ + ‖ξ‖) ≤ ‖L η - ξ‖ := by
  have hA0_nn : 0 ≤ ‖L‖ := norm_nonneg L
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hξ₁_norm : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ hξ_pos.ne']
  have hξ₁_cone : ‖‖ξ‖⁻¹ • ξ - (‖‖ξ‖⁻¹ • ξ‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖‖ξ‖⁻¹ • ξ‖ := by
    rw [hξ₁_norm, mul_one]
    have hrew : ‖ξ‖⁻¹ • ξ - (1 / ‖ξ₀‖) • ξ₀ = ‖ξ‖⁻¹ • (ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀) := by
      rw [smul_sub, smul_smul]; congr 2; field_simp [hξ_pos.ne']
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le)]
    exact (inv_mul_le_iff₀ hξ_pos).mpr (by simpa [mul_comm] using hξ_cone)
  have hr_min_le_high : r_min ≤ r_high := by
    have h2 : 1 / (4 * (‖L‖ + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set t : ℝ := ‖ξ‖ / ‖η‖
  by_cases ht_low : t < r_min
  · have hrec_min := hrec (‖ξ‖⁻¹ • ξ) r_min hξ₁_norm hξ₁_cone le_rfl hr_min_le_high
    have hmul := mul_lt_mul_of_pos_left hrec_min hη_pos
    have hvec : ‖η‖ • (L (‖η‖⁻¹ • η) - r_min • (‖ξ‖⁻¹ • ξ)) =
        L η - (r_min * ‖η‖ / ‖ξ‖) • ξ := by
      have hcoeff : ‖η‖ * r_min * ‖ξ‖⁻¹ = r_min * ‖η‖ / ‖ξ‖ := by
        field_simp [hη_pos.ne', hξ_pos.ne']
      rw [smul_sub, map_smul, smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul,
        smul_smul, smul_smul, hcoeff]
    rw [← norm_smul_of_nonneg hη_pos.le, hvec] at hmul
    have hdiff_ξ : ‖((r_min * ‖η‖ / ‖ξ‖) • ξ) - ξ‖ ≤ r_min * ‖η‖ := by
      have h1 : 1 ≤ r_min * ‖η‖ / ‖ξ‖ :=
        (one_le_div hξ_pos).mpr ((div_lt_iff₀ hη_pos).mp ht_low).le
      have hsub : (r_min * ‖η‖ / ‖ξ‖) • ξ - ξ = (r_min * ‖η‖ / ‖ξ‖ - 1) • ξ := by
        rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hcancel : (r_min * ‖η‖ / ‖ξ‖ - 1) * ‖ξ‖ = r_min * ‖η‖ - ‖ξ‖ := by
        field_simp [hξ_pos.ne']
      linarith
    have htri : (3 * c₀ / 2) * (‖η‖ + r_min * ‖η‖) ≤ ‖L η - ξ‖ + r_min * ‖η‖ := by
      have h1 : ‖L η - (r_min * ‖η‖ / ‖ξ‖) • ξ‖ ≤ ‖L η - ξ‖ + ‖((r_min * ‖η‖ / ‖ξ‖) • ξ) - ξ‖ := by
        have : L η - (r_min * ‖η‖ / ‖ξ‖) • ξ =
            (L η - ξ) - (((r_min * ‖η‖ / ‖ξ‖) • ξ) - ξ) := by abel
        rw [this]; exact norm_sub_le _ _
      have h2 : ‖η‖ * ((3 * c₀ / 2) * (1 + r_min)) = (3 * c₀ / 2) * (‖η‖ + r_min * ‖η‖) := by ring
      linarith [hmul.le]
    have hξ_lt : ‖ξ‖ < r_min * ‖η‖ := (div_lt_iff₀ hη_pos).mp ht_low
    have hc_le : 2 * c_cut ≤ c₀ := by
      have : c_cut ≤ c₀ / 2 := hc_cut ▸ min_le_left _ _
      linarith
    nlinarith
  · push Not at ht_low
    by_cases ht_high : t ≤ r_high
    · have hrec_t := hrec (‖ξ‖⁻¹ • ξ) t hξ₁_norm hξ₁_cone ht_low ht_high
      have hmul := mul_lt_mul_of_pos_left hrec_t hη_pos
      have hvec : ‖η‖ • (L (‖η‖⁻¹ • η) - t • (‖ξ‖⁻¹ • ξ)) = L η - ξ := by
        have hcoeff : ‖η‖ * (t * ‖ξ‖⁻¹) = 1 := by
          dsimp [t]; field_simp [hη_pos.ne', hξ_pos.ne']
        rw [smul_sub, map_smul, smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul,
          smul_smul, smul_smul, mul_assoc, hcoeff, one_smul]
      rw [← norm_smul_of_nonneg hη_pos.le, hvec] at hmul
      have hrew : ‖η‖ * ((3 * c₀ / 2) * (1 + t)) = (3 * c₀ / 2) * (‖η‖ + ‖ξ‖) := by
        dsimp [t]; field_simp [hη_pos.ne']
      rw [hrew] at hmul
      have hc_le : 2 * c_cut ≤ 3 * c₀ / 2 := by
        have : c_cut ≤ c₀ / 2 := hc_cut ▸ min_le_left _ _
        linarith
      nlinarith
    · push Not at ht_high
      have hgt : r_high * ‖η‖ < ‖ξ‖ := (lt_div_iff₀ hη_pos).mp ht_high
      have hAη : ‖L‖ * ‖η‖ ≤ ‖ξ‖ / 2 := by
        have hA2 : 2 * ‖L‖ * ‖η‖ ≤ ‖ξ‖ :=
          (mul_le_mul_of_nonneg_right (by linarith) hη_pos.le).trans hgt.le
        linarith
      have htri2 : ‖ξ‖ ≤ ‖L η - ξ‖ + ‖L‖ * ‖η‖ := by
        have hsub : ‖ξ‖ - ‖L η‖ ≤ ‖L η - ξ‖ := by
          simpa only [norm_sub_rev] using norm_sub_norm_le ξ (L η)
        have hop : ‖L η‖ ≤ ‖L‖ * ‖η‖ := L.le_opNorm η
        linarith
      have hhalf : ‖ξ‖ / 2 ≤ ‖L η - ξ‖ := by linarith
      have hsum : ‖η‖ + ‖ξ‖ ≤ 2 * ‖ξ‖ := by
        have h1r : 1 * ‖η‖ ≤ r_high * ‖η‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        linarith
      have hc_le : 2 * c_cut ≤ 1 / 4 := by
        have h1 : c_cut ≤ c₀ / 2 := hc_cut ▸ min_le_left _ _
        have h2 : 1 / (4 * (‖L‖ + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith [h1, hc₀_le.trans h2]
      calc 2 * c_cut * (‖η‖ + ‖ξ‖) ≤ (1 / 4) * (2 * ‖ξ‖) := by gcongr
        _ = ‖ξ‖ / 2 := by ring
        _ ≤ ‖L η - ξ‖ := hhalf

/-- **Wavefront set inclusion under Hörmander's distributional pullback.**
If `f : Ω₁ → Ω₂` is smooth and `Disjoint (normalSet f Ω₁) T.waveFrontSet`, then
`(pullback hf hf_maps T hdisj).waveFrontSet ⊆ cotangentPullback f Ω₁ T.waveFrontSet`. -/
theorem waveFrontSet_pullback_subset {f : E₁ → E₂} (hf : ContDiffOn ℝ ∞ f Ω₁)
    (hf_maps : MapsTo f Ω₁ Ω₂) (T : 𝓓'(Ω₂, ℂ))
    (hdisj : Disjoint (normalSet f Ω₁) T.waveFrontSet) :
    (pullback hf hf_maps T hdisj).waveFrontSet ⊆ cotangentPullback f Ω₁ T.waveFrontSet := by
  rintro ⟨x₀, ξ₀⟩ hp
  by_contra hnot
  obtain ⟨hx₀, hξ₀, hns⟩ := mem_waveFrontSet_iff.mp hp
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀
  obtain ⟨U_loc, _, _, hx₀U, hUΩ₁, _, _, _, N_loc, C_loc, -, hbd_loc⟩ :=
    exists_local_pullback_data hf hf_maps T hdisj hx₀
  let K_ns : Set E₂ := {η ∈ sphere (0 : E₂) 1 | (f x₀, η) ∈ T.waveFrontSet}
  have hK_ns_closed : IsClosed K_ns := by
    have heq : K_ns = sphere (0 : E₂) 1 \
        ((fun η : E₂ ↦ (f x₀, η)) ⁻¹' (((Ω₂ : Set E₂) ×ˢ ({0}ᶜ : Set E₂)) \ T.waveFrontSet)) := by
      ext η
      simp only [K_ns, mem_ofPred_eq, Set.mem_sdiff, mem_preimage, mem_prod, mem_compl_iff,
        mem_singleton_iff, mem_sphere_zero_iff_norm]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h.2 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      by_contra hnot_wf
      exact h2 ⟨⟨hf_maps hx₀, by intro h0; simp [h0] at h1⟩, hnot_wf⟩
    rw [heq]
    exact isClosed_sphere.sdiff
      (T.isOpen_diff_waveFrontSet.preimage (continuous_const.prodMk continuous_id))
  have hK_ns_cpt : IsCompact K_ns := (isCompact_sphere (0 : E₂) 1).of_isClosed_subset hK_ns_closed
    fun _ h ↦ h.1
  have hK_ns_ne : ∀ η ∈ K_ns, ∀ t : ℝ, 0 ≤ t → ((fderiv ℝ f x₀)†) η ≠ t • ξ₀ := by
    intro η ⟨hη_sph, hη_wf⟩ t ht heq
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [zero_smul] at heq
      have hη0 : η ≠ 0 := by intro h0; simp [h0] at hη_sph
      exact disjoint_left.mp hdisj (mem_normalSet_iff.mpr ⟨hη0, x₀, hx₀, rfl, heq⟩) hη_wf
    · have hη_inv : (f x₀, t⁻¹ • η) ∈ T.waveFrontSet :=
        (smul_mem_waveFrontSet_iff (inv_pos.mpr ht_pos)).mpr hη_wf
      have hadj : ((fderiv ℝ f x₀)†) (t⁻¹ • η) = ξ₀ := by
        rw [map_smul, heq, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      exact hnot (mem_cotangentPullback_iff.mpr ⟨hx₀, t⁻¹ • η, hη_inv, hadj⟩)
  let A₀ : ℝ := ‖(fderiv ℝ f x₀)†‖
  have hA₀_nn : 0 ≤ A₀ := norm_nonneg _
  let R_max : ℝ := (A₀ + 1) / ‖ξ₀‖ + 1
  have hR_max_pos : 0 < R_max := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ : ∃ δ₁ > 0, ∀ η ∈ K_ns, ∀ t ∈ Icc (0 : ℝ) R_max,
      δ₁ ≤ ‖((fderiv ℝ f x₀)†) η - t • ξ₀‖ := by
    rcases K_ns.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun η hη ↦ by simp [hemp] at hη⟩
    · have hprod_cpt : IsCompact (K_ns ×ˢ Icc (0 : ℝ) R_max) := hK_ns_cpt.prod isCompact_Icc
      have hprod_ne : (K_ns ×ˢ Icc (0 : ℝ) R_max).Nonempty :=
        hne.prod ⟨0, left_mem_Icc.mpr hR_max_pos.le⟩
      have hcont : Continuous fun q : E₂ × ℝ ↦ ‖((fderiv ℝ f x₀)†) q.1 - q.2 • ξ₀‖ :=
        (((fderiv ℝ f x₀)†).continuous.comp continuous_fst).sub
          (continuous_snd.smul continuous_const) |>.norm
      obtain ⟨q_m, hq_m, hmin⟩ := hprod_cpt.exists_isMinOn hprod_ne hcont.continuousOn
      have hpos : 0 < ‖((fderiv ℝ f x₀)†) q_m.1 - q_m.2 • ξ₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hK_ns_ne q_m.1 hq_m.1 q_m.2 hq_m.2.1))
      exact ⟨‖((fderiv ℝ f x₀)†) q_m.1 - q_m.2 • ξ₀‖, hpos,
        fun η hη t ht ↦ hmin (show (η, t) ∈ K_ns ×ˢ Icc (0 : ℝ) R_max from ⟨hη, ht⟩)⟩
  let δ₂ : ℝ := min δ₁ 1
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos one_pos
  have hδ₂_all : ∀ η ∈ K_ns, ∀ t : ℝ, 0 ≤ t → δ₂ ≤ ‖((fderiv ℝ f x₀)†) η - t • ξ₀‖ := by
    intro η hη t ht
    by_cases htR : t ≤ R_max
    · exact (min_le_left _ _).trans (hδ₁_bd η hη t ⟨ht, htR⟩)
    · push Not at htR
      have h1 : ‖((fderiv ℝ f x₀)†) η‖ ≤ A₀ := by
        calc ‖((fderiv ℝ f x₀)†) η‖ ≤ A₀ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
          _ = A₀ * 1 := by rw [mem_sphere_zero_iff_norm.mp hη.1]
          _ = A₀ := mul_one _
      have h2 : A₀ + 1 ≤ t * ‖ξ₀‖ := by
        have hlt : (A₀ + 1) / ‖ξ₀‖ < t := by linarith
        exact (div_lt_iff₀ hξ₀_pos).mp hlt |>.le
      have h3 : ‖t • ξ₀‖ - ‖((fderiv ℝ f x₀)†) η‖ ≤ ‖((fderiv ℝ f x₀)†) η - t • ξ₀‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le (t • ξ₀) (((fderiv ℝ f x₀)†) η)
      rw [norm_smul, Real.norm_of_nonneg ht] at h3
      exact (min_le_right _ _).trans (by linarith)
  let ap : ℝ := δ₂ / (8 * (A₀ + 1))
  have hap_pos : 0 < ap := by positivity
  let Λ : Set E₁ := {ξ : E₁ | ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ < ap * ‖ξ‖}
  have hΛ_open : IsOpen Λ := isOpen_lt
    (continuous_id.sub ((continuous_norm.div_const _).smul continuous_const)).norm
    (continuous_const.mul continuous_norm)
  have hξ₀_Λ : ξ₀ ∈ Λ := by
    simp [Λ, div_self hξ₀_pos.ne', hap_pos, hξ₀_pos]
  have hΛ_cone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Λ, t • ξ ∈ Λ := by
    intro t ht ξ hξ
    simp only [Λ, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht.le] at hξ ⊢
    have hrew : t • ξ - (t * ‖ξ‖ / ‖ξ₀‖) • ξ₀ = t • (ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀) := by
      rw [smul_sub, smul_smul]; ring_nf
    rw [hrew, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ < t * (ap * ‖ξ‖) := mul_lt_mul_of_pos_left hξ ht
      _ = ap * (t * ‖ξ‖) := by ring
  let c₀ : ℝ := min (1 / (8 * (A₀ + 1))) ((3 * δ₂) / (8 * (2 * A₀ + 3)))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_sph : ∀ η ∈ K_ns, ∀ ξ : E₁, ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖ξ‖ →
      2 * c₀ * (1 + ‖ξ‖) ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ := by
    intro η hη ξ hξ_le
    have hη_norm : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη.1
    have hscale := hδ₂_all η hη (‖ξ‖ / ‖ξ₀‖) (by positivity)
    by_cases hregime : 1 ≤ (1 / (2 * (A₀ + 1))) * ‖ξ‖
    · have hA0 : A₀ ≤ ‖ξ‖ / 2 := by
        calc A₀ ≤ (A₀ + 1) * 1 := by linarith
          _ ≤ (A₀ + 1) * ((1 / (2 * (A₀ + 1))) * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left hregime (by linarith)
          _ = ‖ξ‖ / 2 := by field_simp [show A₀ + 1 ≠ 0 by linarith]
      have htri2 : ‖ξ‖ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ + A₀ := by
        have hsub : ‖ξ‖ - ‖((fderiv ℝ f x₀)†) η‖ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ := by
          simpa only [norm_sub_rev] using norm_sub_norm_le ξ (((fderiv ℝ f x₀)†) η)
        have hop : ‖((fderiv ℝ f x₀)†) η‖ ≤ A₀ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
        rw [hη_norm, mul_one] at hop
        linarith
      have hhalf : ‖ξ‖ / 2 ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ := by linarith
      have hsum : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by
        have h12 : (1 / (2 * (A₀ + 1))) * ‖ξ‖ ≤ 1 * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (by rw [div_le_one (by positivity)]; linarith) (norm_nonneg ξ)
        linarith
      have hc₀_le : 2 * c₀ ≤ 1 / 4 := by
        have h1 : c₀ ≤ 1 / (8 * (A₀ + 1)) :=
          min_le_left (1 / (8 * (A₀ + 1))) (3 * δ₂ / (8 * (2 * A₀ + 3)))
        have h2 : 1 / (8 * (A₀ + 1)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith [h1.trans h2]
      calc 2 * c₀ * (1 + ‖ξ‖) ≤ (1 / 4) * (2 * ‖ξ‖) :=
            mul_le_mul hc₀_le hsum (by positivity) (by norm_num)
        _ = ‖ξ‖ / 2 := by ring
        _ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ := hhalf
    · push Not at hregime
      have hξ_bound : ‖ξ‖ < 2 * (A₀ + 1) := by
        rw [one_div_mul_eq_div] at hregime
        have := (div_lt_iff₀ (show 0 < 2 * (A₀ + 1) by positivity)).mp hregime
        linarith
      have hap_ξ : ap * ‖ξ‖ ≤ δ₂ / 4 := by
        calc ap * ‖ξ‖ ≤ (δ₂ / (8 * (A₀ + 1))) * (2 * (A₀ + 1)) :=
              mul_le_mul_of_nonneg_left hξ_bound.le hap_pos.le
          _ = δ₂ / 4 := by field_simp [show A₀ + 1 ≠ 0 by linarith]; ring
      have htri1 : δ₂ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ + δ₂ / 4 := by
        have hsub : ((fderiv ℝ f x₀)†) η - (‖ξ‖ / ‖ξ₀‖) • ξ₀ =
            (((fderiv ℝ f x₀)†) η - ξ) + (ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀) := by abel
        calc δ₂ ≤ ‖((fderiv ℝ f x₀)†) η - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ := hscale
          _ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ + ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ := by
              rw [hsub]; exact norm_add_le _ _
          _ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ + ap * ‖ξ‖ := add_le_add_right hξ_le _
          _ ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ + δ₂ / 4 := add_le_add_right hap_ξ _
      have hsum : 1 + ‖ξ‖ ≤ 2 * A₀ + 3 := by linarith
      have hc₀_le : 2 * c₀ ≤ (3 * δ₂) / (4 * (2 * A₀ + 3)) := by
        have h1 : c₀ ≤ (3 * δ₂) / (8 * (2 * A₀ + 3)) :=
          min_le_right (1 / (8 * (A₀ + 1))) (3 * δ₂ / (8 * (2 * A₀ + 3)))
        have h2 : 2 * ((3 * δ₂) / (8 * (2 * A₀ + 3))) = (3 * δ₂) / (4 * (2 * A₀ + 3)) := by
          field_simp [show 2 * A₀ + 3 ≠ 0 by linarith]; ring
        linarith
      have hprod : 2 * c₀ * (1 + ‖ξ‖) ≤ 3 * δ₂ / 4 := by
        calc 2 * c₀ * (1 + ‖ξ‖) ≤ ((3 * δ₂) / (4 * (2 * A₀ + 3))) * (2 * A₀ + 3) :=
              mul_le_mul hc₀_le hsum (by positivity) (by positivity)
          _ = 3 * δ₂ / 4 := by field_simp [show 2 * A₀ + 3 ≠ 0 by linarith]
      linarith
  let S_Λ : Set E₁ := {ξ ∈ sphere (0 : E₁) 1 | ‖ξ - (‖ξ‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖ξ‖}
  have hS_Λ_cpt : IsCompact S_Λ := (isCompact_sphere (0 : E₁) 1).of_isClosed_subset
    (isClosed_sphere.inter (isClosed_le
      (continuous_id.sub ((continuous_norm.div_const _).smul continuous_const)).norm
      (continuous_const.mul continuous_norm)))
    fun _ h ↦ h.1
  let r_min : ℝ := c₀ / 2
  let r_high : ℝ := 2 * (A₀ + 1) + 2
  have hr_min_pos : 0 < r_min := by positivity
  have hr_high_pos : 0 < r_high := by positivity
  have hr_min_le_high : r_min ≤ r_high := by
    have h1 : c₀ ≤ 1 / (8 * (A₀ + 1)) :=
      min_le_left (1 / (8 * (A₀ + 1))) (3 * δ₂ / (8 * (2 * A₀ + 3)))
    have h2 : 1 / (8 * (A₀ + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [r_min, r_high]; linarith
  let rect : Set (E₁ × ℝ) := S_Λ ×ˢ Icc r_min r_high
  have hrect_cpt : IsCompact rect := hS_Λ_cpt.prod isCompact_Icc
  let g_rec : E₂ → E₁ × ℝ → ℝ := fun η q ↦
    ‖((fderiv ℝ f x₀)†) η - q.2 • q.1‖ - (3 * c₀ / 2) * (1 + q.2)
  have hg_rec_cont : Continuous (Function.uncurry g_rec) := by
    refine Continuous.sub ?_ ?_
    · exact (((fderiv ℝ f x₀)†).continuous.comp continuous_fst).sub
        (continuous_snd.snd.smul continuous_snd.fst) |>.norm
    · exact continuous_const.mul (continuous_const.add continuous_snd.snd)
  let U_ns : Set E₂ := {η : E₂ | ∀ q ∈ rect, 0 < g_rec η q}
  have hU_ns_open : IsOpen U_ns := isOpen_forall_compact_lt hrect_cpt hg_rec_cont 0
  have hK_ns_U : K_ns ⊆ U_ns := by
    intro η hη ⟨ξ₁, t⟩ ⟨hξ₁, ht⟩
    have hξ₁_norm : ‖ξ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₁.1
    have ht_pos : 0 < t := lt_of_lt_of_le hr_min_pos ht.1
    have htξ₁_le : ‖t • ξ₁ - (‖t • ξ₁‖ / ‖ξ₀‖) • ξ₀‖ ≤ ap * ‖t • ξ₁‖ := by
      simp only [norm_smul, Real.norm_of_nonneg ht_pos.le, hξ₁_norm, mul_one]
      have h1 : ‖ξ₁ - (1 / ‖ξ₀‖) • ξ₀‖ ≤ ap := by simpa [hξ₁_norm] using hξ₁.2
      have hrew : t • ξ₁ - (t / ‖ξ₀‖) • ξ₀ = t • (ξ₁ - (1 / ‖ξ₀‖) • ξ₀) := by
        rw [smul_sub, smul_smul]; ring_nf
      rw [hrew, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_comm ap t]
      exact mul_le_mul_of_nonneg_left h1 ht_pos.le
    have hsp := hc₀_sph η hη (t • ξ₁) htξ₁_le
    simp only [norm_smul, Real.norm_of_nonneg ht_pos.le, hξ₁_norm, mul_one] at hsp
    simp only [g_rec, sub_pos]
    have h1t : 0 < 1 + t := by positivity
    have hlt : (3 * c₀ / 2) * (1 + t) < 2 * c₀ * (1 + t) :=
      mul_lt_mul_of_pos_right (by linarith) h1t
    linarith
  let K_sm : Set E₂ := sphere (0 : E₂) 1 \ U_ns
  have hK_sm_cpt : IsCompact K_sm := (isCompact_sphere (0 : E₂) 1).diff hU_ns_open
  have hlocal : ∀ η : K_sm, ∃ V ∈ 𝓝 (f x₀), ∃ Γ : Set E₂, IsOpen Γ ∧ η.val ∈ Γ ∧
      (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) ∧
      ∀ ψ : 𝓓(Ω₂, ℂ), tsupport ψ ⊆ V →
        ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ N * ‖T.localFourier ψ ζ‖ ≤ C := fun ⟨η, h1, h2⟩ ↦ by
    have hη0 : η ≠ 0 := by intro h0; simp [h0] at h1
    have hnot_wf : (f x₀, η) ∉ T.waveFrontSet := fun hwf ↦ h2 (hK_ns_U ⟨h1, hwf⟩)
    exact (by_contra fun hns₂ ↦ hnot_wf (mem_waveFrontSet_iff.mpr ⟨hf_maps hx₀, hη0, hns₂⟩) :
      T.IsMicrolocallySmoothAt (f x₀) η).exists_nhds_cone
  choose V_η hV_η Γ_η hΓ_open hηΓ hΓ_cone hΓ_decay using hlocal
  obtain ⟨s, hs_cov⟩ := hK_sm_cpt.elim_finite_subcover Γ_η hΓ_open
    fun η hη ↦ mem_iUnion.mpr ⟨⟨η, hη⟩, hηΓ ⟨η, hη⟩⟩
  let V₂ : Set E₂ := (Ω₂ : Set E₂) ∩ ⋂ i ∈ s, interior (V_η i)
  have hV₂_open : IsOpen V₂ :=
    Ω₂.isOpen.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_interior)
  have hfV₂ : f x₀ ∈ V₂ :=
    ⟨hf_maps hx₀, mem_iInter₂.mpr fun i _ ↦ mem_interior_iff_mem_nhds.mpr (hV_η i)⟩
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
  have hχ₂_one_W₂ : ∀ y ∈ W₂, χ₂ y = 1 := fun y hy ↦ by
    have h1 : χ₂_r y = 1 := interior_subset hy
    change (χ₂_r y : ℂ) = 1
    simp [h1]
  have hnotΓ_U : ∀ η : E₂, η ≠ 0 → η ∉ Γ₂ → ‖η‖⁻¹ • η ∈ U_ns := by
    intro η hη0 hη_notΓ
    have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
    have hsph : ‖η‖⁻¹ • η ∈ sphere (0 : E₂) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hη_pos.ne']
    by_contra hnotU
    have hcov := hs_cov ⟨hsph, hnotU⟩
    rcases mem_iUnion₂.mp hcov with ⟨i, hi, hmemi⟩
    have hscale := hΓ_cone i ‖η‖ hη_pos _ hmemi
    simp only [smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul] at hscale
    exact hη_notΓ (mem_iUnion₂.mpr ⟨i, hi, hscale⟩)
  let c_cut : ℝ := min (c₀ / 2) (1 / (4 * (A₀ + 1)))
  have hc_cut_pos : 0 < c_cut := by positivity
  have hc_cut_base : ∀ η ∉ Γ₂, ∀ ξ ∈ Λ, 2 * c_cut * (‖η‖ + ‖ξ‖) ≤ ‖((fderiv ℝ f x₀)†) η - ξ‖ := by
    intro η hη_notΓ ξ hξΛ
    have hξ0_ne : ξ ≠ 0 := by intro h0; simp [Λ, h0] at hξΛ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0_ne
    by_cases hη0 : η = 0
    · simp only [hη0, map_zero, zero_sub, norm_neg, norm_zero, zero_add]
      have h1 : 2 * c_cut ≤ 1 := by
        have : c_cut ≤ 1 / (4 * (A₀ + 1)) := min_le_right (c₀ / 2) (1 / (4 * (A₀ + 1)))
        have : 1 / (4 * (A₀ + 1)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hξ_pos.le
    · refine norm_adjoint_sub_ge_of_rect ((fderiv ℝ f x₀)†) hξ₀_pos hc₀_pos
        ((min_le_left _ _).trans (by
          have : 1 / (8 * (A₀ + 1)) ≤ 1 / (4 * (A₀ + 1)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          exact this)) rfl rfl rfl hη0
        (fun ξ₁ t hξ₁_n hξ₁_c ht1 ht2 ↦ ?_) hξ0_ne (mem_ofPred_eq.mp hξΛ).le
      have hmem : (ξ₁, t) ∈ rect := ⟨⟨mem_sphere_zero_iff_norm.mpr hξ₁_n, hξ₁_c⟩, ht1, ht2⟩
      simpa only [g_rec, sub_pos] using hnotΓ_U η hη0 hη_notΓ (ξ₁, t) hmem
  have hnhds : {x : E₁ | x ∈ U_loc ∧ f x ∈ W₂ ∧ ‖fderiv ℝ f x - fderiv ℝ f x₀‖ < c_cut} ∈ 𝓝 x₀ := by
    refine Filter.Eventually.and (U_loc.is_open'.mem_nhds hx₀U) (Filter.Eventually.and ?_ ?_)
    · exact (hf.continuousOn.continuousAt (Ω₁.isOpen.mem_nhds hx₀)).preimage_mem_nhds
        (isOpen_interior.mem_nhds (hχ₂_one rfl))
    · simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
        ((hf.continuousOn_fderiv_of_isOpen Ω₁.isOpen (by simp)).continuousAt
          (Ω₁.isOpen.mem_nhds hx₀)) c_cut hc_cut_pos
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let K₀ : Set E₁ := closedBall x₀ (r / 2)
  have hK₀_cpt : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_sub : K₀ ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨W, _, _, _, hW_sub, hdecay_osc⟩ := exists_uniform_oscillatory_decay
    isOpen_ball (hf.mono fun x hx ↦ hUΩ₁ (hr_sub hx).1) hK₀_cpt hK₀_sub hc_cut_pos
  obtain ⟨φ_r, hφ_smooth, -, hφ_x₀, hφ_cpt, hφ_sub⟩ :=
    (isCompact_singleton (x := x₀)).exists_contDiff_cutoff isOpen_ball
      (singleton_subset_iff.mpr (mem_ball_self (half_pos hr)))
  let φ : 𝓓(Ω₁, ℂ) :=
    ⟨fun x ↦ (φ_r x : ℂ), Complex.ofRealCLM.contDiff.comp hφ_smooth,
      hφ_cpt.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero φ_r).trans
        (hφ_sub.trans (ball_subset_closedBall.trans
          (hK₀_sub.trans fun x hx ↦ hUΩ₁ (hr_sub hx).1)))⟩
  have hφ_tsupp_K₀ : tsupport (φ : E₁ → ℂ) ⊆ K₀ :=
    (tsupport_comp_subset Complex.ofReal_zero φ_r).trans (hφ_sub.trans ball_subset_closedBall)
  have hφ_tsupp_U : tsupport (φ : E₁ → ℂ) ⊆ U_loc :=
    hφ_tsupp_K₀.trans (hK₀_sub.trans fun x hx ↦ (hr_sub hx).1)
  have hφ_ne : φ x₀ ≠ 0 := by
    have h1 : φ_r x₀ = 1 := interior_subset (hφ_x₀ rfl)
    change (φ_r x₀ : ℂ) ≠ 0
    simp [h1]
  let P := (volume : Measure E₂).integrablePower
  obtain ⟨C_T, k_T, hCk_T⟩ := T.exists_norm_localFourier_le χ₂
  let C_T' := max 0 C_T
  have hC_T'0 : 0 ≤ C_T' := le_max_left _ _
  have hI_pow : Integrable (fun η : E₂ ↦ (1 + ‖η‖) ^ (-(P : ℝ))) :=
    Measure.integrable_pow_neg_integrablePower volume
  let I_pow := ∫ η : E₂, (1 + ‖η‖) ^ (-(P : ℝ))
  have hI_pow0 : 0 ≤ I_pow := integral_nonneg fun _ ↦ by positivity
  let c_far : ℝ := 1 / (2 * (A₀ + 1))
  have hc_far_pos : 0 < c_far := by positivity
  refine hns (isMicrolocallySmoothAt_iff.mpr ⟨φ, hφ_ne, Λ, hΛ_open, hξ₀_Λ, hΛ_cone, fun N ↦ ?_⟩)
  let M_exp : ℕ := k_T + P + N
  have h_each : ∀ i : s, ∃ C : ℝ, 0 ≤ C ∧
      ∀ η ∈ Γ_η i.val, (1 + ‖η‖) ^ (P + N) * ‖T.localFourier χ₂ η‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := hΓ_decay i.val χ₂ ((tsupport_comp_subset Complex.ofReal_zero χ₂_r).trans
      (hχ₂_sub.trans (inter_subset_right.trans
        ((biInter_subset_of_mem i.property).trans interior_subset)))) (P + N)
    exact ⟨max 0 C, le_max_left _ _, fun η hη ↦ (hC η hη).trans (le_max_right _ _)⟩
  choose C_i hC_i0 hC_i using h_each
  let C_Γ := ∑ i : s, C_i i
  have hC_Γ0 : 0 ≤ C_Γ := Finset.sum_nonneg fun i _ ↦ hC_i0 i
  have hC_Γ : ∀ η ∈ Γ₂, (1 + ‖η‖) ^ (P + N) * ‖T.localFourier χ₂ η‖ ≤ C_Γ := fun η hη ↦ by
    rcases mem_iUnion₂.mp hη with ⟨i, hi, hηi⟩
    exact (hC_i ⟨i, hi⟩ η hηi).trans (Finset.single_le_sum (fun j _ ↦ hC_i0 j) (Finset.mem_univ _))
  obtain ⟨C_osc, hC_osc0, hC_osc⟩ := hdecay_osc M_exp
  obtain ⟨B_φ, hB_φ0, hB_φ⟩ := exists_uniform_C_bound hK₀_cpt (φ : E₁ → ℂ) φ.contDiff
    hφ_tsupp_K₀ M_exp
  let α_scale : ℝ := min 1 c_far
  have hα_pos : 0 < α_scale := lt_min one_pos hc_far_pos
  let C_hi : ℝ := C_Γ * (B_φ * volume.real K₀) / (α_scale ^ N)
  let C_lo : ℝ := C_T' * C_osc * B_φ
  let C_tot : ℝ := C_hi + C_lo
  have hC_tot0 : 0 ≤ C_tot := add_nonneg (by positivity) (by positivity)
  refine ⟨C_tot * (I_pow + 1), fun ξ hξΛ ↦ ?_⟩
  let ψ_ξ : 𝓓(Ω₁, ℂ) :=
    bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom ξ) φ
  have hψ_ξ_apply : ∀ x : E₁, ψ_ξ x = φ x * 𝐞 (-⟪x, ξ⟫) := fun x ↦ by
    simp [ψ_ξ, bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply,
      mul_comm]
  have hψ_ξ_tsupp_φ : tsupport (ψ_ξ : E₁ → ℂ) ⊆ tsupport (φ : E₁ → ℂ) :=
    closure_mono fun x hx ↦ by
      simp only [Function.mem_support, hψ_ξ_apply, ne_eq, mul_eq_zero, not_or] at hx
      exact hx.1
  have hφ_int_le : ∀ η : E₂,
      ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤ B_φ * volume.real K₀ := fun η ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ x : E₁, ‖φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖
        ≤ ∫ x : E₁, K₀.indicator (fun _ ↦ B_φ) x := integral_mono
          (integrable_mul_fourierChar_phase hf hUΩ₁
            ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_tsupp_U⟩ η ξ).norm
          ((integrable_indicator_iff hK₀_cpt.isClosed.measurableSet).mpr
            (integrableOn_const hK₀_cpt.measure_lt_top.ne)) fun x ↦ by
          by_cases hx : x ∈ K₀
          · simp only [norm_mul, Circle.norm_coe, mul_one, indicator_of_mem hx]
            simpa using hB_φ 0 (Nat.zero_le _) x
          · simp [hx, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_tsupp_K₀ hm)]
      _ = B_φ * volume.real K₀ := by
          rw [integral_indicator_const _ hK₀_cpt.isClosed.measurableSet, smul_eq_mul, mul_comm]
  have h1ξ : 0 < 1 + ‖ξ‖ := by positivity
  let Lx (x : E₁) : E₂ →L[ℝ] E₁ := (fderiv ℝ f x)†
  have hpt_bd : ∀ η : E₂,
      (1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤
        C_tot * (1 + ‖η‖) ^ (-(P : ℝ)) := fun η ↦ by
    have h1η : 0 < 1 + ‖η‖ := by positivity
    rw [Real.rpow_neg h1η.le, Real.rpow_natCast, norm_mul]
    have h_osc_case :
        (∀ x ∈ closure W, c_cut * (‖η‖ + ‖ξ‖) ≤ ‖Lx x η - ξ‖) →
          (1 + ‖ξ‖) ^ N * (‖T.localFourier χ₂ η‖ * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖) ≤
            C_tot * ((1 + ‖η‖) ^ P)⁻¹ := by
      intro hlow
      have hosc := hC_osc η ξ hlow (φ : E₁ → ℂ) φ.contDiff hφ_tsupp_K₀ B_φ hB_φ0.le
        fun j hj x ↦ hB_φ j hj x
      have h1_le : (1 + ‖ξ‖) ^ N * (1 + ‖η‖) ^ (k_T + P) ≤
          (1 + ‖η‖ + ‖ξ‖) ^ M_exp := by
        dsimp [M_exp]
        rw [add_comm (k_T + P) N, pow_add, ← pow_add]
        have hle1 : 1 + ‖ξ‖ ≤ 1 + ‖η‖ + ‖ξ‖ := by linarith [norm_nonneg η]
        exact (mul_le_mul
          (pow_le_pow_left₀ h1ξ.le hle1 N)
          (pow_le_pow_left₀ h1η.le (le_add_of_nonneg_right (norm_nonneg ξ)) (k_T + P))
          (pow_nonneg h1η.le _) (by positivity)).trans_eq (pow_add _ _ _).symm
      have hosc' : (1 + ‖ξ‖) ^ N * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ ≤
          C_osc * B_φ * ((1 + ‖η‖) ^ (k_T + P))⁻¹ := by
        rw [le_mul_inv_iff₀ (pow_pos h1η _)]
        calc (1 + ‖ξ‖) ^ N * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ * (1 + ‖η‖) ^ (k_T + P)
            = ((1 + ‖ξ‖) ^ N * (1 + ‖η‖) ^ (k_T + P)) *
                ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := by ring
          _ ≤ (1 + ‖η‖ + ‖ξ‖) ^ M_exp *
                ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ :=
              mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)
          _ ≤ C_osc * B_φ := hosc
      calc (1 + ‖ξ‖) ^ N *
            (‖T.localFourier χ₂ η‖ * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖)
          = ‖T.localFourier χ₂ η‖ *
              ((1 + ‖ξ‖) ^ N * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖) := by
              ring
        _ ≤ (C_T' * (1 + ‖η‖) ^ k_T) * (C_osc * B_φ * ((1 + ‖η‖) ^ (k_T + P))⁻¹) :=
              mul_le_mul ((hCk_T η).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (pow_nonneg h1η.le _))) hosc'
                (mul_nonneg (pow_nonneg h1ξ.le _) (norm_nonneg _))
                (mul_nonneg hC_T'0 (pow_nonneg h1η.le _))
        _ = C_lo * ((1 + ‖η‖) ^ P)⁻¹ := by
              dsimp [C_lo]; rw [pow_add, mul_inv]; field_simp [h1η.ne']
        _ ≤ C_tot * ((1 + ‖η‖) ^ P)⁻¹ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
                (inv_nonneg.mpr (pow_nonneg h1η.le _))
    have hfx0_bd : ∀ x ∈ closure W, ‖Lx x η - Lx x₀ η‖ ≤ c_cut * ‖η‖ := fun x hxW ↦ by
      dsimp only [Lx]
      rw [← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hr_sub (hW_sub hxW)).2.2.le (norm_nonneg η)
    by_cases hηΓ : η ∈ Γ₂
    · by_cases hη_big : c_far * ‖ξ‖ ≤ ‖η‖
      · have hα_le : α_scale * (1 + ‖ξ‖) ≤ 1 + ‖η‖ := by
          have h1 : α_scale * 1 ≤ 1 := mul_le_of_le_one_left zero_le_one (min_le_left _ _)
          have h2 : α_scale * ‖ξ‖ ≤ c_far * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg ξ)
          linarith
        have hpow_le : α_scale ^ N * (1 + ‖ξ‖) ^ N ≤ (1 + ‖η‖) ^ N := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hα_pos.le h1ξ.le) hα_le N
        have hΓ_bound : (1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η‖ ≤
            (C_Γ / α_scale ^ N) * ((1 + ‖η‖) ^ P)⁻¹ := by
          rw [le_mul_inv_iff₀ (pow_pos h1η P)]
          have h1 : α_scale ^ N * ((1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η‖ * (1 + ‖η‖) ^ P) ≤
              (1 + ‖η‖) ^ (P + N) * ‖T.localFourier χ₂ η‖ := by
            calc α_scale ^ N * ((1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η‖ * (1 + ‖η‖) ^ P)
                = (α_scale ^ N * (1 + ‖ξ‖) ^ N) * (1 + ‖η‖) ^ P * ‖T.localFourier χ₂ η‖ := by ring
              _ ≤ (1 + ‖η‖) ^ N * (1 + ‖η‖) ^ P * ‖T.localFourier χ₂ η‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg h1η.le _)) (norm_nonneg _)
              _ = (1 + ‖η‖) ^ (P + N) * ‖T.localFourier χ₂ η‖ := by
                  rw [add_comm P N, pow_add]
          exact (le_div_iff₀' (pow_pos hα_pos N)).mpr (h1.trans (hC_Γ η hηΓ))
        calc (1 + ‖ξ‖) ^ N * (‖T.localFourier χ₂ η‖ * ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖)
            = ((1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η‖) *
                ‖∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := by ring
          _ ≤ ((C_Γ / α_scale ^ N) * ((1 + ‖η‖) ^ P)⁻¹) * (B_φ * volume.real K₀) :=
                mul_le_mul hΓ_bound (hφ_int_le η) (norm_nonneg _)
                  (mul_nonneg (div_nonneg hC_Γ0 (pow_nonneg hα_pos.le _))
                    (inv_nonneg.mpr (pow_nonneg h1η.le _)))
          _ = C_hi * ((1 + ‖η‖) ^ P)⁻¹ := by dsimp [C_hi]; ring
          _ ≤ C_tot * ((1 + ‖η‖) ^ P)⁻¹ :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
                  (inv_nonneg.mpr (pow_nonneg h1η.le _))
      · push Not at hη_big
        refine h_osc_case fun x hxW ↦ ?_
        have hfx0 := hfx0_bd x hxW
        have hA0_η : ‖Lx x₀ η‖ ≤ A₀ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
        have htri : ‖ξ‖ ≤ ‖Lx x η - ξ‖ + (A₀ + c_cut) * ‖η‖ := by
          have hsub : ξ = Lx x₀ η + (Lx x η - Lx x₀ η) - (Lx x η - ξ) := by abel
          calc ‖ξ‖ ≤ ‖Lx x₀ η‖ + ‖Lx x η - Lx x₀ η‖ + ‖Lx x η - ξ‖ := by
                  conv_lhs => rw [hsub]
                  exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ ≤ A₀ * ‖η‖ + c_cut * ‖η‖ + ‖Lx x η - ξ‖ :=
                  add_le_add_left (add_le_add hA0_η hfx0) _
            _ = ‖Lx x η - ξ‖ + (A₀ + c_cut) * ‖η‖ := by ring
        have hc_le : c_cut ≤ 1 / (4 * (A₀ + 1)) := min_le_right _ _
        have hAc : (A₀ + c_cut) * ‖η‖ ≤ ‖ξ‖ / 2 := by
          have h1 : A₀ + c_cut ≤ A₀ + 1 := by
            have : c_cut ≤ 1 := hc_le.trans (by rw [div_le_one (by linarith)]; linarith)
            linarith
          calc (A₀ + c_cut) * ‖η‖ ≤ (A₀ + 1) * (c_far * ‖ξ‖) :=
                mul_le_mul h1 hη_big.le (norm_nonneg η) (by linarith)
            _ = ‖ξ‖ / 2 := by dsimp [c_far]; field_simp [show A₀ + 1 ≠ 0 by linarith]
        have hhalf : ‖ξ‖ / 2 ≤ ‖Lx x η - ξ‖ := by linarith
        have hcfar_le1 : c_far ≤ 1 := by
          dsimp [c_far]; rw [div_le_one (by linarith)]; linarith
        have hsum : ‖η‖ + ‖ξ‖ ≤ 2 * ‖ξ‖ := by
          have : ‖η‖ ≤ ‖ξ‖ := hη_big.le.trans
            (mul_le_of_le_one_left (norm_nonneg ξ) hcfar_le1)
          linarith
        have hc_le4 : c_cut ≤ 1 / 4 := hc_le.trans
          (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
        have hq1 : c_cut * (‖η‖ + ‖ξ‖) ≤ (1 / 4) * (2 * ‖ξ‖) :=
          mul_le_mul hc_le4 hsum (by positivity) (by norm_num)
        linarith
    · refine h_osc_case fun x hxW ↦ ?_
      have hbase : 2 * c_cut * (‖η‖ + ‖ξ‖) ≤ ‖Lx x₀ η - ξ‖ := hc_cut_base η hηΓ ξ hξΛ
      have hfx0 := hfx0_bd x hxW
      have hsub : Lx x₀ η - ξ = (Lx x η - ξ) - (Lx x η - Lx x₀ η) := by abel
      have htri : 2 * c_cut * (‖η‖ + ‖ξ‖) ≤ ‖Lx x η - ξ‖ + c_cut * ‖η‖ := by
        calc 2 * c_cut * (‖η‖ + ‖ξ‖) ≤ ‖Lx x₀ η - ξ‖ := hbase
          _ ≤ ‖Lx x η - ξ‖ + ‖Lx x η - Lx x₀ η‖ := by rw [hsub]; exact norm_sub_le _ _
          _ ≤ ‖Lx x η - ξ‖ + c_cut * ‖η‖ := add_le_add_right hfx0 _
      have hη_le : c_cut * ‖η‖ ≤ c_cut * (‖η‖ + ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg ξ)) hc_cut_pos.le
      linarith
  have h_int_abs : Integrable (fun η : E₂ ↦
      T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)) := by
    have hcont2 : Continuous fun η : E₂ ↦ ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫) :=
      continuous_iff_continuousAt.mpr fun η₀ ↦
        MeasureTheory.continuousAt_of_dominated (bound := fun x ↦ ‖φ x‖)
          (Eventually.of_forall fun η ↦ (integrable_mul_fourierChar_phase hf hUΩ₁
            ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_tsupp_U⟩ η ξ).aestronglyMeasurable)
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by simp)
          (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport |>.norm)
          (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Ω₁
            · exact continuousAt_const.mul ((continuous_subtypeVal.comp
                Real.continuous_fourierChar).continuousAt.comp
                  ((continuousAt_const.inner continuousAt_id).sub continuousAt_const))
            · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm),
                continuousAt_const])
    refine (hI_pow.const_mul C_tot).mono'
      ((T.continuous_localFourier χ₂).mul hcont2).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ ?_)
    have hpow_ge : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg ξ])
    calc ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖
        = 1 * ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := (one_mul _).symm
      _ ≤ (1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ :=
            mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
      _ ≤ C_tot * (1 + ‖η‖) ^ (-(P : ℝ)) := hpt_bd η
  have h_int_ξ : Integrable (fun η : E₂ ↦
      T.localFourier χ₂ η * ∫ x : E₁, ψ_ξ x * 𝐞 ⟪f x, η⟫) volume := by
    refine h_int_abs.congr (Eventually.of_forall fun η ↦ ?_)
    refine mul_eq_mul_left_iff.mpr (Or.inl (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    dsimp only
    rw [hψ_ξ_apply, mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
      neg_add_eq_sub]
  have hfour_eq : (pullback hf hf_maps T hdisj).localFourier φ ξ =
      ∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫) := by
    rw [localFourier_eq _ φ hψ_ξ_apply,
      complexPairing_pullback_eq_integral hf hf_maps T hdisj isOpen_interior hχ₂_one_W₂
        (fun _ ⟨x, hx, heq⟩ ↦
          heq ▸ (hr_sub (hK₀_sub (hφ_tsupp_K₀ (hψ_ξ_tsupp_φ hx)))).2.1) h_int_ξ]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    refine mul_eq_mul_left_iff.mpr (Or.inl (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    dsimp only
    rw [hψ_ξ_apply, mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul,
      neg_add_eq_sub]
  rw [hfour_eq]
  calc (1 + ‖ξ‖) ^ N *
        ‖∫ η : E₂, T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖
      ≤ (1 + ‖ξ‖) ^ N *
          ∫ η : E₂, ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg h1ξ.le _)
    _ = ∫ η : E₂,
          (1 + ‖ξ‖) ^ N * ‖T.localFourier χ₂ η * ∫ x : E₁, φ x * 𝐞 (⟪f x, η⟫ - ⟪x, ξ⟫)‖ := by
        rw [← integral_const_mul]
    _ ≤ ∫ η : E₂, C_tot * (1 + ‖η‖) ^ (-(P : ℝ)) :=
        integral_mono (h_int_abs.norm.const_mul _) (hI_pow.const_mul C_tot) hpt_bd
    _ = C_tot * I_pow := integral_const_mul _ _
    _ ≤ C_tot * (I_pow + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC_tot0

/-- **Identity functoriality of `pullback`.** Pulling back any distribution `T : 𝓓'(Ω₁, ℂ)` along
the identity map `id : Ω₁ → Ω₁` yields `T`. -/
theorem pullback_id (T : 𝓓'(Ω₁, ℂ)) :
    pullback contDiffOn_id (mapsTo_id _) T
      (by rw [normalSet_id]; exact empty_disjoint _) = T := by
  symm
  let bumpSeq : ℕ → ContDiffBump (0 : E₁) := fun k ↦
    ⟨(1 / 2 : ℝ) ^ (k + 2), (1 / 2 : ℝ) ^ (k + 1), by positivity,
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)⟩
  have hbump_rOut : Tendsto (fun k ↦ (bumpSeq k).rOut) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    exact h0.comp (tendsto_add_atTop_nat 1)
  refine eq_pullback_of_tendsto_mollifier contDiffOn_id (mapsTo_id _) T
    (by rw [normalSet_id]; exact empty_disjoint _) hbump_rOut fun φ ↦ ?_
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    Ω₁.isOpen φ.tsupport_subset
  have hsub : ∀ k : ℕ, (bumpSeq k).rOut < r₀ →
      closedBall (0 : E₁) (bumpSeq k).rOut + tsupport (φ : E₁ → ℝ) ⊆ (Ω₁ : Set E₁) := by
    intro k hk a ⟨z, hz, x, hx, ha⟩
    subst ha
    refine hr₀Ω (Metric.mem_cthickening_of_dist_le (z + x) x r₀ (tsupport (φ : E₁ → ℝ)) hx ?_)
    simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp hz).trans hk.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbump_rOut.eventually (gt_mem_nhds hr₀))
  let ρ' : ℕ → ContDiffBump (0 : E₁) := fun k ↦ if k < N₀ then bumpSeq N₀ else bumpSeq k
  have hρ'_rOut : Tendsto (fun k ↦ (ρ' k).rOut) atTop (𝓝 0) := by
    refine hbump_rOut.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    simp [ρ', not_lt.mpr hk]
  have hsub' : ∀ k : ℕ,
      closedBall (0 : E₁) (ρ' k).rOut + tsupport (φ : E₁ → ℝ) ⊆ (Ω₁ : Set E₁) := by
    intro k
    by_cases hk : k < N₀
    · have hρk : ρ' k = bumpSeq N₀ := by simp [ρ', hk]
      rw [hρk]; exact hsub N₀ (hN₀ N₀ le_rfl)
    · have hρk : ρ' k = bumpSeq k := by simp [ρ', hk]
      rw [hρk]; exact hsub k (hN₀ k (not_lt.mp hk))
  have htend := (T.continuous.tendsto φ).comp
    (TestFunction.tendsto_mollify φ volume hρ'_rOut hsub')
  have hev' : (fun k : ℕ ↦ T (TestFunction.mollify φ volume (ρ' k) (hsub' k))) =ᶠ[atTop]
      fun k : ℕ ↦ ∫ x : E₁, (φ x : ℂ) * T.translatePairing (bumpTestFunction (bumpSeq k)) x := by
    filter_upwards [eventually_ge_atTop N₀, hbump_rOut.eventually (gt_mem_nhds hr₀)] with k hkN hk
    have hρk : ρ' k = bumpSeq k := by simp [ρ', not_lt.mpr hkN]
    have hm_eq : TestFunction.mollify φ volume (ρ' k) (hsub' k) =
        TestFunction.mollify φ volume (bumpSeq k) (hsub k hk) := by
      ext x; simp [TestFunction.mollify_apply, hρk]
    rw [hm_eq, T.apply_eq_integral_smul_translatePairing (bumpTestFunction (bumpSeq k))
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) φ.hasCompactSupport
      (fun y hy z hz ↦ hsub k hk
        (add_mem_add ((tsupport_bumpTestFunction_subset (bumpSeq k)) hz) hy))
      (ψ := TestFunction.mollify φ volume (bumpSeq k) (hsub k hk))
      (by
        ext z
        simp only [TestFunction.coe_mollify, coe_bumpTestFunction, convolution_def,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        simpa [mul_comm] using
          (integral_sub_left_eq_self
            (fun y ↦ (bumpSeq k).normed volume y * φ (z - y)) volume z).symm)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.real_smul]
  exact htend.congr' hev'

end PullbackWaveFrontSet
end Distribution
