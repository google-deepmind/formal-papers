module

public import PaperLib.Analysis.PDE.HalfPlaneBesselGreen.Basic

/-!
# Upper Half-Plane Bessel Potential Operator, Strip Decay, and Kinetic Energy

Develops uniform thin-strip `L¹` and `L²` decay bounds for `TauCeti.heatResolventKernel 1` and
`besselGreenHalfPlane`, local square-integrability of `besselGreenHalfPlane` on bounded planar
balls, and the operator theory of the upper half-plane Bessel potential `besselPotentialHalfPlane`
and kinetic energy `besselKineticEnergy` on `L¹(Π) ∩ L²(Π)`. For the canonical unification with
`TauCeti.besselKernel 2`, `TauCeti.convolutionLp`, Mathlib's `BesselPotentialSpace`, and
`TauCeti.Wkp`, see `PaperLib.Analysis.PDE.HalfPlaneBesselGreen.BesselBridge`.

## Main declarations

* `PDE.exists_const_setIntegral_heatResolventKernel_one_strip_le`,
  `PDE.exists_const_setIntegral_heatResolventKernel_one_sq_strip_le`,
  `PDE.tendsto_sup_setIntegral_heatResolventKernel_one_strip`,
  `PDE.tendsto_sup_setIntegral_heatResolventKernel_one_sq_strip`,
  `PDE.tendsto_sup_setIntegral_besselGreenHalfPlane_strip`,
  `PDE.tendsto_sup_setIntegral_besselGreenHalfPlane_sq_strip`: uniform `O(δ)` and `ε`–`δ`
  thin-strip `L¹` and `L²` bounds for `TauCeti.heatResolventKernel 1` and `besselGreenHalfPlane`.
* `PDE.integrableOn_besselGreenHalfPlane_sq_ball_prod`: local `L²` integrability of
  `besselGreenHalfPlane` on `(Metric.ball 0 R) ×ˢ (Metric.ball 0 R)`.
* `PDE.besselPotentialHalfPlane`, `PDE.besselKineticEnergy`: the upper half-plane
  Bessel potential operator and quadratic kinetic energy functional.
* `PDE.abs_besselPotentialHalfPlane_le`, `PDE.abs_besselKineticEnergy_le`,
  `PDE.exists_const_besselPotentialHalfPlane_le_and_energy_le`: quantitative `L^∞` and
  kinetic-energy bounds controlled by `‖ω‖_{L¹(Π)}^{1/2} ‖ω‖_{L²(Π)}^{1/2}` and
  `‖ω‖_{L¹(Π)}^{3/2} ‖ω‖_{L²(Π)}^{1/2}`.
* `PDE.integral_mul_besselPotentialHalfPlane_symm`,
  `PDE.besselKineticEnergy_add`: symmetry and quadratic polarization on `L¹(Π) ∩ L²(Π)`.
* `PDE.besselPotentialHalfPlane_comp_add_horiz`,
  `PDE.besselKineticEnergy_comp_add_horiz`,
  `PDE.besselPotentialHalfPlane_zero_boundary`: horizontal translation invariance and
  homogeneous Dirichlet boundary trace.
* `PDE.exists_norm_ge_abs_besselPotentialHalfPlane_lt`,
  `PDE.tendsto_besselPotentialHalfPlane_cocompact`: decay at infinity on `upperHalfPlane`.
* `PDE.exists_besselKineticEnergy_pos`: concrete nonnegative `L¹(Π) ∩ L²(Π)` witness with
  strictly positive kinetic energy.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Real Topology

namespace PDE

/-! ### 1. Uniform thin-strip `L¹` and `L²` decay bounds -/

private def planarProdEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma planarProdEquiv_apply (p : ℝ × ℝ) :
    planarProdEquiv p = !₂[p.1, p.2] := rfl

private lemma volume_preserving_planarProdEquiv :
    MeasurePreserving planarProdEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private def horizProfile (s : ℝ) : ℝ :=
  TauCeti.heatResolventKernel 1 !₂[s, 0]

private lemma continuous_horizEmbed :
    Continuous (fun s : ℝ ↦ (!₂[s, 0] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_const

private lemma measurable_horizProfile : Measurable horizProfile :=
  measurable_heatResolventKernel_one.comp continuous_horizEmbed.measurable

private lemma horizProfile_nonneg (s : ℝ) : 0 ≤ horizProfile s :=
  TauCeti.heatResolventKernel_nonneg 1 !₂[s, 0]

private lemma horizProfile_neg (s : ℝ) : horizProfile (-s) = horizProfile s := by
  dsimp [horizProfile]
  apply TauCeti.heatResolventKernel_eq_of_norm_eq
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change (-s) ^ 2 + 0 ^ 2 = s ^ 2 + 0 ^ 2
  ring

private lemma norm_horizEmbed_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = s := by
  refine (sq_eq_sq₀ (norm_nonneg _) hs).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change s ^ 2 + 0 ^ 2 = s ^ 2
  ring

private lemma horizProfile_le_of_Ioc {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    horizProfile s ≤ 8 * s ^ (-1 / 4 : ℝ) + 1 := by
  have hnorm : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = s := norm_horizEmbed_of_nonneg hs0.le
  have hne : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    rw [← norm_pos_iff, hnorm]; exact hs0
  have hb := heatResolventKernel_one_le_log_of_norm_le_two hne (by rw [hnorm]; exact hs2)
  rw [hnorm] at hb
  have hlog : Real.log (2 / s) ≤ 8 * s ^ (-1 / 4 : ℝ) := by
    have hu : 0 < 2 / s := by positivity
    have hl1 : Real.log (2 / s) = 4 * Real.log ((2 / s) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hu]; ring
    have hl2 : Real.log ((2 / s) ^ (1 / 4 : ℝ)) ≤ (2 / s) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)).trans (sub_le_self _ zero_le_one)
    have hrp : (2 / s) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hs0.le),
        Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
      norm_num
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hl1]
    calc 4 * Real.log ((2 / s) ^ (1 / 4 : ℝ))
        ≤ 4 * (2 / s) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = 4 * ((2 : ℝ) ^ (1 / 4 : ℝ) * s ^ (-1 / 4 : ℝ)) := by rw [hrp]
      _ ≤ 4 * (2 * s ^ (-1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs0.le _)) (by positivity)
      _ = 8 * s ^ (-1 / 4 : ℝ) := by ring
  have hpi : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsum : 0 ≤ Real.log (2 / s) + Real.exp (-1) :=
    add_nonneg (Real.log_nonneg ((one_le_div hs0).mpr hs2)) (Real.exp_pos _).le
  calc horizProfile s
      ≤ (2 * π)⁻¹ * (Real.log (2 / s) + Real.exp (-1)) := hb
    _ ≤ 1 * (Real.log (2 / s) + Real.exp (-1)) := mul_le_mul_of_nonneg_right hpi hsum
    _ ≤ 8 * s ^ (-1 / 4 : ℝ) + 1 := by linarith

private lemma horizProfile_le_of_Ioi {s : ℝ} (hs2 : 2 < s) :
    horizProfile s ≤ Real.exp (-s / 2) := by
  have hs0 : 0 < s := by linarith
  have hnorm : ‖(!₂[s, 0] : EuclideanSpace ℝ (Fin 2))‖ = s := norm_horizEmbed_of_nonneg hs0.le
  have hb := heatResolventKernel_one_le_exp_neg_half_of_two_le_norm
    (x := !₂[s, 0]) (by rw [hnorm]; exact hs2.le)
  simpa [horizProfile, hnorm] using hb

private lemma integrable_even_of_integrableOn_Ioi {g : ℝ → ℝ}
    (heven : ∀ s, g (-s) = g s) (hint : IntegrableOn g (Ioi 0) volume) :
    Integrable g volume := by
  have hIci : IntegrableOn g (Ici 0) volume := hint.congr_set_ae Ioi_ae_eq_Ici.symm
  have hIic : IntegrableOn g (Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext s; simp
    rw [hpre]
    exact IntegrableOn.congr_fun hIci (fun s _ ↦ (heven s).symm) measurableSet_Ici
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hint

private lemma integrable_horizProfile : Integrable horizProfile volume := by
  refine integrable_even_of_integrableOn_Ioi horizProfile_neg ?_
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_two : (0 : ℝ) ≤ 2)]
  refine IntegrableOn.union ?_ ?_
  · have hrp : IntegrableOn (fun s : ℝ ↦ 8 * s ^ (-1 / 4 : ℝ) + 1) (Ioc 0 2) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two]
      exact ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 4)).const_mul 8).add intervalIntegrable_const
    refine hrp.mono' measurable_horizProfile.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (horizProfile_nonneg s)]
    exact horizProfile_le_of_Ioc hs.1 hs.2
  · have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-1 / 2 * s)) (Ioi 2) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 2
    refine hexp.mono' measurable_horizProfile.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 2 < s)
    rw [Real.norm_of_nonneg (horizProfile_nonneg s)]
    exact (horizProfile_le_of_Ioi hs).trans_eq (by congr 1; ring)

private lemma integrable_horizProfile_sq : Integrable (fun s : ℝ ↦ horizProfile s ^ 2) volume := by
  refine integrable_even_of_integrableOn_Ioi (fun s ↦ by rw [horizProfile_neg]) ?_
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_two : (0 : ℝ) ≤ 2)]
  refine IntegrableOn.union ?_ ?_
  · have hrp : IntegrableOn (fun s : ℝ ↦ 128 * s ^ (-1 / 2 : ℝ) + 2) (Ioc 0 2) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two]
      exact ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul 128).add intervalIntegrable_const
    refine hrp.mono' (measurable_horizProfile.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := horizProfile_le_of_Ioc hs.1 hs.2
    have hsq1 : horizProfile s ^ 2 ≤ (8 * s ^ (-1 / 4 : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (horizProfile_nonneg s) hb 2
    have hsq2 : (8 * s ^ (-1 / 4 : ℝ) + 1) ^ 2 ≤ 2 * (8 * s ^ (-1 / 4 : ℝ)) ^ 2 + 2 * 1 ^ 2 := by
      nlinarith [sq_nonneg (8 * s ^ (-1 / 4 : ℝ) - 1)]
    have hrpow_sq : (s ^ (-1 / 4 : ℝ)) ^ 2 = s ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
      norm_num
    calc horizProfile s ^ 2 ≤ 2 * (8 * s ^ (-1 / 4 : ℝ)) ^ 2 + 2 * 1 ^ 2 := hsq1.trans hsq2
      _ = 128 * (s ^ (-1 / 4 : ℝ)) ^ 2 + 2 := by ring
      _ = 128 * s ^ (-1 / 2 : ℝ) + 2 := by rw [hrpow_sq]
  · have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 2) volume :=
      integrableOn_exp_neg_Ioi 2
    refine hexp.mono' (measurable_horizProfile.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 2 < s)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc horizProfile s ^ 2 ≤ Real.exp (-s / 2) ^ 2 :=
          pow_le_pow_left₀ (horizProfile_nonneg s) (horizProfile_le_of_Ioi hs) 2
      _ = Real.exp (-s) := by rw [sq, ← Real.exp_add]; ring_nf

private lemma heatResolventKernel_one_sub_planarProdEquiv_le (x : EuclideanSpace ℝ (Fin 2))
    {p : ℝ × ℝ} (hp : p.1 ≠ x 0) :
    TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ≤ horizProfile (x 0 - p.1) := by
  dsimp only [horizProfile, planarProdEquiv_apply]
  have hne : (!₂[x 0 - p.1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    change x 0 - p.1 = 0 at h
    exact hp (sub_eq_zero.mp h).symm
  refine heatResolventKernel_one_le_of_norm_le hne ?_
  have hsq : ‖(!₂[x 0 - p.1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      ‖x - !₂[p.1, p.2]‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    change (x 0 - p.1) ^ 2 + 0 ^ 2 ≤ (x 0 - p.1) ^ 2 + (x 1 - p.2) ^ 2
    nlinarith [sq_nonneg (x 1 - p.2)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma preimage_planarProdEquiv_strip (δ : ℝ) :
    planarProdEquiv ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1 ∧ y 1 < δ} =
      univ ×ˢ Ioo 0 δ := by
  ext ⟨a, b⟩
  change (0 < b ∧ b < δ) ↔ a ∈ univ ∧ 0 < b ∧ b < δ
  simp

private lemma setIntegral_strip_pow_le {k : ℕ} (hk : k = 1 ∨ k = 2) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.heatResolventKernel 1 (x - y) ^ k)
      {y | 0 < y 1 ∧ y 1 < δ} volume ∧
    ∫ y in {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1 ∧ y 1 < δ},
        TauCeti.heatResolventKernel 1 (x - y) ^ k ≤
      δ * ∫ s : ℝ, horizProfile s ^ k := by
  have hprof_int : Integrable (fun s : ℝ ↦ horizProfile s ^ k) volume := by
    rcases hk with rfl | rfl
    · simpa using integrable_horizProfile
    · exact integrable_horizProfile_sq
  let strip : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 1 ∧ y 1 < δ}
  let dom : ℝ × ℝ → ℝ := fun p ↦ horizProfile (x 0 - p.1) ^ k * (1 : ℝ)
  have hdom_int : Integrable dom (volume.prod (volume.restrict (Ioo (0 : ℝ) δ))) :=
    (hprof_int.comp_sub_left (x 0)).mul_prod
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hae_le : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioo (0 : ℝ) δ)),
      TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ^ k ≤ dom p := by
    have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ x 0 := by
      rw [ae_iff]
      simp
    have hne_prod : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioo (0 : ℝ) δ)), p.1 ≠ x 0 :=
      MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hne1
    filter_upwards [hne_prod] with p hp
    dsimp only [dom]
    rw [mul_one]
    exact pow_le_pow_left₀ (TauCeti.heatResolventKernel_nonneg 1 _)
      (heatResolventKernel_one_sub_planarProdEquiv_le x hp) k
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦
      TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ^ k) :=
    ((measurable_heatResolventKernel_one.comp
      ((measurable_const.sub planarProdEquiv.measurable))).pow_const k)
  have hf_prod_int : Integrable (fun p : ℝ × ℝ ↦
      TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ^ k)
      (volume.prod (volume.restrict (Ioo (0 : ℝ) δ))) := by
    refine hdom_int.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with p hp
    rw [Real.norm_of_nonneg (pow_nonneg (TauCeti.heatResolventKernel_nonneg 1 _) k)]
    exact hp
  have hmeas_eq : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioo (0 : ℝ) δ) =
      volume.prod (volume.restrict (Ioo (0 : ℝ) δ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint_on : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.heatResolventKernel 1 (x - y) ^ k)
      strip volume := by
    rw [← volume_preserving_planarProdEquiv.integrableOn_comp_preimage
      planarProdEquiv.measurableEmbedding, preimage_planarProdEquiv_strip, IntegrableOn, hmeas_eq]
    exact hf_prod_int
  refine ⟨hint_on, ?_⟩
  rw [← volume_preserving_planarProdEquiv.setIntegral_preimage_emb
    planarProdEquiv.measurableEmbedding _ strip, preimage_planarProdEquiv_strip]
  have h1 : (∫ p : ℝ × ℝ in univ ×ˢ Ioo (0 : ℝ) δ,
        TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ^ k) =
      ∫ p : ℝ × ℝ, TauCeti.heatResolventKernel 1 (x - planarProdEquiv p) ^ k
        ∂volume.prod (volume.restrict (Ioo (0 : ℝ) δ)) := by
    rw [hmeas_eq]
  rw [h1]
  refine (integral_mono_ae hf_prod_int hdom_int hae_le).trans_eq ?_
  dsimp only [dom]
  rw [integral_prod_mul (f := fun s : ℝ ↦ horizProfile (x 0 - s) ^ k) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_sub_left_eq_self (fun s : ℝ ↦ horizProfile s ^ k) volume (x 0),
    setIntegral_const, Real.volume_real_Ioo_of_le hδ.le, sub_zero, smul_eq_mul, mul_one, mul_comm]

/-- Uniform linear-in-`δ` `L¹` bound for `TauCeti.heatResolventKernel 1` over thin horizontal
strips `{y | 0 < y 1 ∧ y 1 < δ}`. -/
theorem exists_const_setIntegral_heatResolventKernel_one_strip_le :
    ∃ C > 0, ∀ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) ≤ C * δ := by
  refine ⟨(∫ s : ℝ, horizProfile s) + 1, ?_, fun δ hδ x ↦ ?_⟩
  · have hnn : 0 ≤ ∫ s : ℝ, horizProfile s :=
      integral_nonneg horizProfile_nonneg
    linarith
  · have h := (setIntegral_strip_pow_le (Or.inl rfl) hδ x).2
    simp only [pow_one] at h
    nlinarith

/-- Uniform linear-in-`δ` `L²` bound for `TauCeti.heatResolventKernel 1` over thin horizontal
strips `{y | 0 < y 1 ∧ y 1 < δ}`. -/
theorem exists_const_setIntegral_heatResolventKernel_one_sq_strip_le :
    ∃ C > 0, ∀ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) ^ 2 ≤ C * δ := by
  refine ⟨(∫ s : ℝ, horizProfile s ^ 2) + 1, ?_, fun δ hδ x ↦ ?_⟩
  · have hnn : 0 ≤ ∫ s : ℝ, horizProfile s ^ 2 :=
      integral_nonneg fun s ↦ sq_nonneg _
    linarith
  · have h := (setIntegral_strip_pow_le (Or.inr rfl) hδ x).2
    nlinarith

private lemma tendsto_sup_strip_of_linear
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlin : ∃ C > 0, ∀ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, F x y ≤ C * δ) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, F x y < ε := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hlin
  refine ⟨ε / (2 * C), by positivity, fun x ↦ ?_⟩
  calc ∫ y in {y | 0 < y 1 ∧ y 1 < ε / (2 * C)}, F x y
      ≤ C * (ε / (2 * C)) := hbound (ε / (2 * C)) (by positivity) x
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- **Thin-strip uniform `L¹` decay**: for every `ε > 0`, there exists `δ > 0` such that
`∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) < ε` for all `x ∈ ℝ²`. -/
theorem tendsto_sup_setIntegral_heatResolventKernel_one_strip :
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) < ε :=
  tendsto_sup_strip_of_linear exists_const_setIntegral_heatResolventKernel_one_strip_le

/-- **Thin-strip uniform `L²` decay**: for every `ε > 0`, there exists `δ > 0` such that
`∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) ^ 2 < ε` for all `x ∈ ℝ²`.
-/
theorem tendsto_sup_setIntegral_heatResolventKernel_one_sq_strip :
    ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) ^ 2 < ε :=
  tendsto_sup_strip_of_linear exists_const_setIntegral_heatResolventKernel_one_sq_strip_le

/-- **Thin-strip uniform `L¹` decay for `besselGreenHalfPlane`** across `x ∈ upperHalfPlane`. -/
theorem tendsto_sup_setIntegral_besselGreenHalfPlane_strip :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ upperHalfPlane,
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, besselGreenHalfPlane x y < ε := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := exists_const_setIntegral_heatResolventKernel_one_strip_le
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdom : IntegrableOn (fun y ↦ TauCeti.heatResolventKernel 1 (x - y))
      {y | 0 < y 1 ∧ y 1 < δ} volume := by
    simpa using (setIntegral_strip_pow_le (Or.inl rfl) hδ x).1
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1 ∧ y 1 < δ} ⊆ upperHalfPlane :=
    fun _ hy ↦ mem_upperHalfPlane_iff.mpr hy.1
  have hae_nn : ∀ᵐ y ∂volume.restrict {y | 0 < y 1 ∧ y 1 < δ}, 0 ≤ besselGreenHalfPlane x y :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_besselGreenHalfPlane_nonneg (mem_upperHalfPlane_iff.mp hx).le)
  have hint : IntegrableOn (fun y ↦ besselGreenHalfPlane x y) {y | 0 < y 1 ∧ y 1 < δ} volume :=
    hdom.mono' (measurable_besselGreenHalfPlane.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (hae_nn.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg hy]
        exact besselGreenHalfPlane_le_heatResolventKernel_one x y)
  calc ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, besselGreenHalfPlane x y
      ≤ ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) :=
        integral_mono_ae hint hdom
          (Eventually.of_forall (besselGreenHalfPlane_le_heatResolventKernel_one x))
    _ ≤ C * δ := hbound δ hδ x
    _ = ε / 2 := by dsimp [δ]; field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- **Thin-strip uniform `L²` decay for `besselGreenHalfPlane`** across `x ∈ upperHalfPlane`. -/
theorem tendsto_sup_setIntegral_besselGreenHalfPlane_sq_strip :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ upperHalfPlane,
      ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, besselGreenHalfPlane x y ^ 2 < ε := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := exists_const_setIntegral_heatResolventKernel_one_sq_strip_le
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdom := (setIntegral_strip_pow_le (Or.inr rfl) hδ x).1
  have hsub : {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1 ∧ y 1 < δ} ⊆ upperHalfPlane :=
    fun _ hy ↦ mem_upperHalfPlane_iff.mpr hy.1
  have hae_nn : ∀ᵐ y ∂volume.restrict {y | 0 < y 1 ∧ y 1 < δ}, 0 ≤ besselGreenHalfPlane x y :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
      (ae_besselGreenHalfPlane_nonneg (mem_upperHalfPlane_iff.mp hx).le)
  have hae_le : ∀ᵐ y ∂volume.restrict {y | 0 < y 1 ∧ y 1 < δ},
      besselGreenHalfPlane x y ^ 2 ≤ TauCeti.heatResolventKernel 1 (x - y) ^ 2 :=
    hae_nn.mono fun y hy ↦
      pow_le_pow_left₀ hy (besselGreenHalfPlane_le_heatResolventKernel_one x y) 2
  have hint : IntegrableOn (fun y ↦ besselGreenHalfPlane x y ^ 2)
      {y | 0 < y 1 ∧ y 1 < δ} volume :=
    hdom.mono' ((measurable_besselGreenHalfPlane.comp
      (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      (hae_le.mono fun y hy ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hy)
  calc ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, besselGreenHalfPlane x y ^ 2
      ≤ ∫ y in {y | 0 < y 1 ∧ y 1 < δ}, TauCeti.heatResolventKernel 1 (x - y) ^ 2 :=
        integral_mono_ae hint hdom hae_le
    _ ≤ C * δ := hbound δ hδ x
    _ = ε / 2 := by dsimp [δ]; field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-! ### 2. Local `L²` integrability of `besselGreenHalfPlane` on bounded balls -/

/-- **Local product `L²` integrability**: for every `R : ℝ`,
`p ↦ besselGreenHalfPlane p.1 p.2 ^ 2` is integrable on `(Metric.ball 0 R) ×ˢ (Metric.ball 0 R)`
with respect to `volume.prod volume`. -/
theorem integrableOn_besselGreenHalfPlane_sq_ball_prod (R : ℝ) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        besselGreenHalfPlane p.1 p.2 ^ 2)
      ((ball 0 R) ×ˢ (ball 0 R)) (volume.prod volume) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 R
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      besselGreenHalfPlane p.1 p.2 ^ 2) :=
    measurable_besselGreenHalfPlane.pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← Measure.prod_restrict, lintegral_prod _ hmeas.eNorm.aemeasurable]
  set I₂ : ℝ≥0∞ :=
    ∫⁻ z : EuclideanSpace ℝ (Fin 2), ‖TauCeti.heatResolventKernel 1 z ^ 2‖ₑ ∂volume
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2), ∫⁻ y in B, ‖besselGreenHalfPlane x y ^ 2‖ₑ ≤
    2 * I₂ := by
    intro x
    have hpt (y : EuclideanSpace ℝ (Fin 2)) :
        ‖besselGreenHalfPlane x y ^ 2‖ₑ ≤
          ‖TauCeti.heatResolventKernel 1 (x - y) ^ 2‖ₑ +
            ‖TauCeti.heatResolventKernel 1 (reflectSecond x - y) ^ 2‖ₑ := by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), Real.eNorm_eq_ofReal (sq_nonneg _),
        Real.eNorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [besselGreenHalfPlane_def]
      nlinarith [TauCeti.heatResolventKernel_nonneg 1 (x - y),
        TauCeti.heatResolventKernel_nonneg 1 (reflectSecond x - y)]
    have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖TauCeti.heatResolventKernel 1 (x - y) ^ 2‖ₑ) :=
      ((measurable_heatResolventKernel_one.comp
        (measurable_const.sub measurable_id)).pow_const 2).eNorm
    calc ∫⁻ y in B, ‖besselGreenHalfPlane x y ^ 2‖ₑ
        ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 2),
            (‖TauCeti.heatResolventKernel 1 (x - y) ^ 2‖ₑ +
              ‖TauCeti.heatResolventKernel 1 (reflectSecond x - y) ^ 2‖ₑ) :=
          (lintegral_mono hpt).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
      _ = (∫⁻ y : EuclideanSpace ℝ (Fin 2),
            ‖TauCeti.heatResolventKernel 1 (x - y) ^ 2‖ₑ) +
          ∫⁻ y : EuclideanSpace ℝ (Fin 2),
            ‖TauCeti.heatResolventKernel 1 (reflectSecond x - y) ^ 2‖ₑ :=
          lintegral_add_left hm1 _
      _ = 2 * I₂ := by
          rw [lintegral_sub_left_eq_self
              (fun z ↦ ‖TauCeti.heatResolventKernel 1 z ^ 2‖ₑ) x,
            lintegral_sub_left_eq_self
              (fun z ↦ ‖TauCeti.heatResolventKernel 1 z ^ 2‖ₑ) (reflectSecond x),
            ← two_mul]
  calc ∫⁻ x in B, ∫⁻ y in B, ‖besselGreenHalfPlane x y ^ 2‖ₑ
      ≤ ∫⁻ _ in B, 2 * I₂ := lintegral_mono hinner
    _ = (2 * I₂) * volume B := by rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
        integrable_heatResolventKernel_one_sq.hasFiniteIntegral) measure_ball_lt_top

/-! ### 3. Half-plane Bessel potential operator and kinetic energy -/

/-- The upper half-plane Bessel potential operator
`besselPotentialHalfPlane ω x = ∫ y in upperHalfPlane, besselGreenHalfPlane x y * ω y`. -/
def besselPotentialHalfPlane (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y in upperHalfPlane, besselGreenHalfPlane x y * ω y

/-- Unfolds `besselPotentialHalfPlane` to its integral over `upperHalfPlane`. -/
theorem besselPotentialHalfPlane_def (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane ω x =
      ∫ y in upperHalfPlane, besselGreenHalfPlane x y * ω y := by rfl

/-- The upper half-plane Bessel kinetic energy functional
`besselKineticEnergy ω = (1 / 2) * ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x`. -/
def besselKineticEnergy (ω : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x

/-- Unfolds `besselKineticEnergy` to
`(1 / 2) * ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x`. -/
theorem besselKineticEnergy_def (ω : EuclideanSpace ℝ (Fin 2) → ℝ) :
    besselKineticEnergy ω =
      (1 / 2 : ℝ) * ∫ x in upperHalfPlane, ω x * besselPotentialHalfPlane ω x := by rfl

@[simp, grind =]
theorem besselPotentialHalfPlane_zero (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane 0 x = 0 := by
  simp [besselPotentialHalfPlane_def]

@[simp, grind =]
theorem besselKineticEnergy_zero : besselKineticEnergy 0 = 0 := by
  simp [besselKineticEnergy_def]

/-- Homogeneous Dirichlet boundary trace: if `x 1 = 0`, then `besselPotentialHalfPlane ω x = 0`. -/
theorem besselPotentialHalfPlane_zero_boundary (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    besselPotentialHalfPlane ω x = 0 := by
  simp [besselPotentialHalfPlane_def, besselGreenHalfPlane_zero_boundary hx]

/-- Scalar multiplication law
`besselPotentialHalfPlane (c • ω) x = c * besselPotentialHalfPlane ω x`. -/
theorem besselPotentialHalfPlane_smul (c : ℝ) (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane (c • ω) x = c * besselPotentialHalfPlane ω x := by
  rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma preimage_add_horiz_upperHalfPlane (c : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ y + !₂[c, 0]) ⁻¹' upperHalfPlane =
      upperHalfPlane := by
  ext y
  simp only [mem_preimage, mem_upperHalfPlane_iff, PiLp.add_apply]
  change 0 < y 1 + 0 ↔ 0 < y 1
  simp

/-- Horizontal translation covariance of `besselPotentialHalfPlane` along `(c, 0)`. -/
theorem besselPotentialHalfPlane_comp_add_horiz (ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane (fun y ↦ ω (y + !₂[c, 0])) x =
      besselPotentialHalfPlane ω (x + !₂[c, 0]) := by
  let τ := Homeomorph.addRight (!₂[c, 0] : EuclideanSpace ℝ (Fin 2))
  rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def]
  conv_rhs =>
    rw [← (measurePreserving_add_right volume !₂[c, 0]).setIntegral_preimage_emb
      τ.measurableEmbedding _ upperHalfPlane]
  rw [preimage_add_horiz_upperHalfPlane]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ ?_
  rw [besselGreenHalfPlane_translate_first]

/-- Horizontal translation invariance of `besselKineticEnergy`:
`besselKineticEnergy (fun y ↦ ω (y + !₂[c, 0])) = besselKineticEnergy ω`. -/
theorem besselKineticEnergy_comp_add_horiz (ω : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ) :
    besselKineticEnergy (fun y ↦ ω (y + !₂[c, 0])) = besselKineticEnergy ω := by
  let τ := Homeomorph.addRight (!₂[c, 0] : EuclideanSpace ℝ (Fin 2))
  rw [besselKineticEnergy_def, besselKineticEnergy_def]
  congr 1
  conv_rhs =>
    rw [← (measurePreserving_add_right volume !₂[c, 0]).setIntegral_preimage_emb
      τ.measurableEmbedding _ upperHalfPlane]
  rw [preimage_add_horiz_upperHalfPlane]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun x _ ↦ ?_
  rw [besselPotentialHalfPlane_comp_add_horiz]

/-! ### 4. Core `L¹ ∩ L²` potential and kinetic energy estimates -/

private lemma lintegral_heatResolventKernel_one_mul_enorm_le
    {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω_meas : AEStronglyMeasurable ω (volume.restrict upperHalfPlane))
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) * ‖ω y‖ₑ
        ∂volume.restrict upperHalfPlane ≤
      eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume *
        (eLpNorm ω 1 (volume.restrict upperHalfPlane)) ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 (volume.restrict upperHalfPlane)) ^ (1 / 2 : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  set c₄ : ℝ≥0∞ :=
    eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume
  have hc₄_pow : ∫⁻ z : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (TauCeti.heatResolventKernel 1 z) ^ (4 : ℝ) ∂volume = c₄ ^ (4 : ℝ) := by
    dsimp only [c₄]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      measurable_heatResolventKernel_one.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (TauCeti.heatResolventKernel_nonneg 1 z)]
  have hg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_heatResolventKernel_one.comp (measurable_const.sub measurable_id))
  have hG4 : ∫⁻ y,
      (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ ≤
      c₄ ^ (4 : ℝ) := by
    calc ∫⁻ y,
          (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ
        = ∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (4 : ℝ) ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (4 : ℝ) ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = c₄ ^ (4 : ℝ) := by
          rw [lintegral_sub_left_eq_self
            (fun z ↦ ENNReal.ofReal (TauCeti.heatResolventKernel 1 z) ^ (4 : ℝ)) z₀, hc₄_pow]
  have hcs1 : ∫⁻ y,
      ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ) * ‖ω y‖ₑ ∂μ ≤
      c₄ ^ (2 : ℝ) * eLpNorm ω 2 μ := by
    calc ∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ) * ‖ω y‖ₑ ∂μ
        ≤ (∫⁻ y,
            (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^
            (1 / 2 : ℝ) *
          (∫⁻ y, ‖ω y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (hg_meas.pow_const (2 : ℝ)).aemeasurable hω_meas.eNorm
      _ ≤ (c₄ ^ (4 : ℝ)) ^ (1 / 2 : ℝ) * eLpNorm ω 2 μ := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hω_meas,
            ENNReal.toReal_ofNat]
          gcongr
      _ = c₄ ^ (2 : ℝ) * eLpNorm ω 2 μ := by
          rw [← ENNReal.rpow_mul]; norm_num
  have hsplit : ∀ y : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) * ‖ω y‖ₑ =
        ‖ω y‖ₑ ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) * ‖ω y‖ₑ ^ (1 / 2 : ℝ)) := by
    intro y
    have hw : ‖ω y‖ₑ = ‖ω y‖ₑ ^ (1 / 2 : ℝ) * ‖ω y‖ₑ ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      norm_num
    conv_lhs => rw [hw]
    ring
  simp_rw [hsplit]
  calc ∫⁻ y, ‖ω y‖ₑ ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) * ‖ω y‖ₑ ^ (1 / 2 : ℝ)) ∂μ
      ≤ (∫⁻ y, (‖ω y‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ y, (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) *
            ‖ω y‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
          (hω_meas.eNorm.pow_const (1 / 2 : ℝ))
          (hg_meas.aemeasurable.mul (hω_meas.eNorm.pow_const (1 / 2 : ℝ)))
    _ = (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (z₀ - y)) ^ (2 : ℝ) * ‖ω y‖ₑ ∂μ) ^
            (1 / 2 : ℝ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hω_meas]
        congr 2
        · refine lintegral_congr fun y ↦ ?_
          rw [← ENNReal.rpow_mul]; norm_num
        · refine lintegral_congr fun y ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
          norm_num
    _ ≤ (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) * (c₄ ^ (2 : ℝ) * eLpNorm ω 2 μ) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = c₄ * (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        norm_num
        ring

/-- For `ω ∈ L¹(Π) ∩ L²(Π)` and any `x ∈ ℝ²`, `y ↦ besselGreenHalfPlane x y * ω y` is integrable
on `upperHalfPlane`. -/
theorem integrableOn_besselGreenHalfPlane_mul {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun y ↦ besselGreenHalfPlane x y * ω y) upperHalfPlane volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  have hmG : Measurable (fun y ↦ besselGreenHalfPlane x y) :=
    measurable_besselGreenHalfPlane.comp (measurable_const.prodMk measurable_id)
  refine ⟨(hmG.aestronglyMeasurable.mul hω1.aestronglyMeasurable), ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖besselGreenHalfPlane x y * ω y‖ₑ ≤
        ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω y‖ₑ +
          ENNReal.ofReal (TauCeti.heatResolventKernel 1 (reflectSecond x - y)) * ‖ω y‖ₑ := by
    intro y
    rw [eNorm_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [besselGreenHalfPlane_def, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_add (TauCeti.heatResolventKernel_nonneg 1 _)
        (TauCeti.heatResolventKernel_nonneg 1 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (TauCeti.heatResolventKernel_nonneg 1 _),
        abs_of_nonneg (TauCeti.heatResolventKernel_nonneg 1 _)])
  have hm1 : AEMeasurable
      (fun y ↦ ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω y‖ₑ) μ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_heatResolventKernel_one.comp
        (measurable_const.sub measurable_id))).aemeasurable.mul
      hω1.aestronglyMeasurable.eNorm
  have hfin : eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume *
      (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top memLp_heatResolventKernel_one_four.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω1.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω2.eLpNorm_ne_top)
  calc ∫⁻ y, ‖besselGreenHalfPlane x y * ω y‖ₑ ∂μ
      ≤ ∫⁻ y, (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω y‖ₑ +
          ENNReal.ofReal (TauCeti.heatResolventKernel 1 (reflectSecond x - y)) * ‖ω y‖ₑ) ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω y‖ₑ ∂μ) +
          ∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (reflectSecond x - y)) *
            ‖ω y‖ₑ ∂μ :=
        lintegral_add_left' hm1 _
    _ < ∞ := ENNReal.add_lt_top.mpr
        ⟨(lintegral_heatResolventKernel_one_mul_enorm_le
            hω1.aestronglyMeasurable x).trans_lt hfin,
         (lintegral_heatResolventKernel_one_mul_enorm_le
            hω1.aestronglyMeasurable (reflectSecond x)).trans_lt hfin⟩

/-- Additivity of `besselPotentialHalfPlane` on `L¹(Π) ∩ L²(Π)`. -/
theorem besselPotentialHalfPlane_add {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω₁1 : MemLp ω₁ 1 (volume.restrict upperHalfPlane))
    (hω₁2 : MemLp ω₁ 2 (volume.restrict upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict upperHalfPlane))
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane (ω₁ + ω₂) x =
      besselPotentialHalfPlane ω₁ x + besselPotentialHalfPlane ω₂ x := by
  rw [besselPotentialHalfPlane_def, besselPotentialHalfPlane_def, besselPotentialHalfPlane_def,
    ← integral_add (integrableOn_besselGreenHalfPlane_mul hω₁1 hω₁2 x)
      (integrableOn_besselGreenHalfPlane_mul hω₂1 hω₂2 x)]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun y _ ↦ ?_
  simp [mul_add]

/-- Subtraction law for `besselPotentialHalfPlane` on `L¹(Π) ∩ L²(Π)`. -/
theorem besselPotentialHalfPlane_sub {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω₁1 : MemLp ω₁ 1 (volume.restrict upperHalfPlane))
    (hω₁2 : MemLp ω₁ 2 (volume.restrict upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict upperHalfPlane))
    (x : EuclideanSpace ℝ (Fin 2)) :
    besselPotentialHalfPlane (ω₁ - ω₂) x =
      besselPotentialHalfPlane ω₁ x - besselPotentialHalfPlane ω₂ x := by
  rw [sub_eq_add_neg, besselPotentialHalfPlane_add hω₁1 hω₁2 hω₂1.neg hω₂2.neg,
    show (-ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ) = (-1 : ℝ) • ω₂ by ext; simp,
    besselPotentialHalfPlane_smul, neg_one_mul, ← sub_eq_add_neg]

/-- Nonnegativity of `besselPotentialHalfPlane ω x` for `0 ≤ x 1` when `ω ≥ 0` a.e. on
`upperHalfPlane`. -/
theorem besselPotentialHalfPlane_nonneg {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω : ∀ᵐ y ∂volume.restrict upperHalfPlane, 0 ≤ ω y)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 1) :
    0 ≤ besselPotentialHalfPlane ω x := by
  rw [besselPotentialHalfPlane_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_besselGreenHalfPlane_nonneg hx, hω] with y hG hy
  exact mul_nonneg hG hy

/-- Nonnegativity of `besselKineticEnergy ω` when `ω ≥ 0` a.e. on `upperHalfPlane`. -/
theorem besselKineticEnergy_nonneg {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω : ∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ω x) :
    0 ≤ besselKineticEnergy ω := by
  rw [besselKineticEnergy_def]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane, hω] with x hx hx_nn
  exact mul_nonneg hx_nn
    (besselPotentialHalfPlane_nonneg hω (mem_upperHalfPlane_iff.mp hx).le)

/-- `besselPotentialHalfPlane ω` is strongly measurable when `ω` is a.e. strongly measurable on
`upperHalfPlane`. -/
theorem aestronglyMeasurable_besselPotentialHalfPlane {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω : AEStronglyMeasurable ω (volume.restrict upperHalfPlane))
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    AEStronglyMeasurable (besselPotentialHalfPlane ω) ν := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun x y ↦ besselGreenHalfPlane x y * ω y)
      (ν.prod (volume.restrict upperHalfPlane)) :=
    measurable_besselGreenHalfPlane.aestronglyMeasurable.mul
      (hω.comp_snd)
  exact hm.integral_prod_right'

private lemma eLpNorm_heatResolventKernel_one_four_toReal_pos :
    0 < (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal :=
  by
  refine ENNReal.toReal_pos ?_ memLp_heatResolventKernel_one_four.eLpNorm_ne_top
  intro h0
  have hae := (eLpNorm_eq_zero_iff (by norm_num : (4 : ℝ≥0∞) ≠ 0)).mp h0
  have hball : 0 < volume (ball (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) 1) :=
    measure_ball_pos volume !₂[0, 2] zero_lt_one
  have hsub : ball (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      {x | TauCeti.heatResolventKernel 1 x ≠ 0} := by
    intro x hx
    refine (heatResolventKernel_one_pos ?_).ne'
    intro hx0
    rw [hx0, mem_ball, dist_zero_left] at hx
    have hnorm : (2 : ℝ) ≤ ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ := by
      have hsq : (2 : ℝ) ^ 2 ≤ ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (2 : ℝ) ^ 2 ≤ 0 ^ 2 + 2 ^ 2
        norm_num
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    linarith
  have hnull : volume {x : EuclideanSpace ℝ (Fin 2) | TauCeti.heatResolventKernel 1 x ≠ 0} = 0 := by
    rw [EventuallyEq, ae_iff] at hae
    exact hae
  exact hball.ne' (measure_mono_null hsub hnull)

/-- Quantitative `L^∞` bound on the closed upper half-plane (`0 ≤ x 1`): for `ω ∈ L¹(Π) ∩ L²(Π)`,
`|besselPotentialHalfPlane ω x| ≤ ‖G₁‖_{L⁴(ℝ²)} * ‖ω‖_{L¹(Π)}^{1/2} * ‖ω‖_{L²(Π)}^{1/2}`. -/
theorem abs_besselPotentialHalfPlane_le {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 1) :
    |besselPotentialHalfPlane ω x| ≤
      (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal *
        (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  rw [besselPotentialHalfPlane_def, ← Real.norm_eq_abs]
  have hae : ∀ᵐ y ∂μ,
      ‖besselGreenHalfPlane x y * ω y‖ₑ ≤
        ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω y‖ₑ := by
    filter_upwards [ae_besselGreenHalfPlane_nonneg hx] with y hG
    rw [eNorm_mul, Real.eNorm_eq_ofReal hG]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (besselGreenHalfPlane_le_heatResolventKernel_one x y)) bot_le
  have hle : ‖∫ y, besselGreenHalfPlane x y * ω y ∂μ‖ₑ ≤
      eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume *
        (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ) ^ (1 / 2 : ℝ) :=
    (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_mono_ae hae).trans
        (lintegral_heatResolventKernel_one_mul_enorm_le hω1.aestronglyMeasurable x))
  have hrhs_ne : eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume *
      (eLpNorm ω 1 μ) ^ (1 / 2 : ℝ) * (eLpNorm ω 2 μ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top memLp_heatResolventKernel_one_four.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hω1.eLpNorm_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hω2.eLpNorm_ne_top)
  have htr := ENNReal.toReal_mono hrhs_ne hle
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using htr

/-- For `ω₁ ∈ L¹(Π)` and `ω₂ ∈ L¹(Π) ∩ L²(Π)`, `x ↦ ω₁ x * besselPotentialHalfPlane ω₂ x` is
integrable on `upperHalfPlane`. -/
theorem integrableOn_mul_besselPotentialHalfPlane {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω₁ : MemLp ω₁ 1 (volume.restrict upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict upperHalfPlane)) :
    IntegrableOn (fun x ↦ ω₁ x * besselPotentialHalfPlane ω₂ x) upperHalfPlane volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  set M : ℝ :=
    (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal *
    (eLpNorm ω₂ 1 μ).toReal ^ (1 / 2 : ℝ) * (eLpNorm ω₂ 2 μ).toReal ^ (1 / 2 : ℝ)
  have hω₁_int : Integrable ω₁ μ := memLp_one_iff_integrable.mp hω₁
  refine (hω₁_int.norm.mul_const M).mono'
    (hω₁.aestronglyMeasurable.mul
      (aestronglyMeasurable_besselPotentialHalfPlane hω₂1.aestronglyMeasurable μ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [norm_mul, Real.norm_eq_abs (besselPotentialHalfPlane ω₂ x)]
  exact mul_le_mul_of_nonneg_left
    (abs_besselPotentialHalfPlane_le hω₂1 hω₂2 (mem_upperHalfPlane_iff.mp hx).le) (norm_nonneg _)

/-- Quantitative kinetic-energy bound on `L¹(Π) ∩ L²(Π)`:
`|besselKineticEnergy ω| ≤ (‖G₁‖_{L⁴(ℝ²)} / 2) * ‖ω‖_{L¹(Π)}^{3/2} * ‖ω‖_{L²(Π)}^{1/2}`. -/
theorem abs_besselKineticEnergy_le {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane)) :
    |besselKineticEnergy ω| ≤
      ((eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal /
          2) *
        (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (3 / 2 : ℝ) *
        (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  set C₀ : ℝ :=
    (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal
  set n₁ : ℝ := (eLpNorm ω 1 μ).toReal
  set n₂ : ℝ := (eLpNorm ω 2 μ).toReal
  have hω_int : Integrable ω μ := memLp_one_iff_integrable.mp hω1
  have hn₁_eq : ∫ x, ‖ω x‖ ∂μ = n₁ := by
    change _ = (eLpNorm ω 1 μ).toReal
    rw [eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hω1.aestronglyMeasurable]
  rw [besselKineticEnergy_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    ← Real.norm_eq_abs]
  have hint_norm : ‖∫ x, ω x * besselPotentialHalfPlane ω x ∂μ‖ ≤
      C₀ * n₁ ^ (1 / 2 : ℝ) * n₂ ^ (1 / 2 : ℝ) * n₁ := by
    calc ‖∫ x, ω x * besselPotentialHalfPlane ω x ∂μ‖
        ≤ ∫ x, ‖ω x * besselPotentialHalfPlane ω x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖ω x‖ * (C₀ * n₁ ^ (1 / 2 : ℝ) * n₂ ^ (1 / 2 : ℝ)) ∂μ := by
          refine integral_mono_ae (integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2).norm
            (hω_int.norm.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
          rw [norm_mul, Real.norm_eq_abs (besselPotentialHalfPlane ω x)]
          exact mul_le_mul_of_nonneg_left
            (abs_besselPotentialHalfPlane_le hω1 hω2 (mem_upperHalfPlane_iff.mp hx).le)
            (norm_nonneg _)
      _ = C₀ * n₁ ^ (1 / 2 : ℝ) * n₂ ^ (1 / 2 : ℝ) * n₁ := by
          rw [integral_mul_const, hn₁_eq, mul_comm]
  have hn₁_pow : n₁ ^ (1 / 2 : ℝ) * n₁ = n₁ ^ (3 / 2 : ℝ) := by
    have hn_nn : 0 ≤ n₁ := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hn_nn with hn0 | hn_pos
    · rw [← hn0]; norm_num
    · rw [← Real.rpow_add_one hn_pos.ne']; norm_num
  calc (1 / 2 : ℝ) * ‖∫ x, ω x * besselPotentialHalfPlane ω x ∂μ‖
      ≤ (1 / 2 : ℝ) * (C₀ * n₁ ^ (1 / 2 : ℝ) * n₂ ^ (1 / 2 : ℝ) * n₁) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (C₀ / 2) * (n₁ ^ (1 / 2 : ℝ) * n₁) * n₂ ^ (1 / 2 : ℝ) := by ring
    _ = (C₀ / 2) * n₁ ^ (3 / 2 : ℝ) * n₂ ^ (1 / 2 : ℝ) := by rw [hn₁_pow]

/-- **Uniform `L^∞` and kinetic-energy bounds on `L¹(Π) ∩ L²(Π)`**: there exists `C > 0` such
that for every a.e. nonnegative `ω ∈ L¹(Π) ∩ L²(Π)`, `|besselPotentialHalfPlane ω x| ≤
C * ‖ω‖₁^{1/2} * ‖ω‖₂^{1/2}` on `upperHalfPlane` and
`besselKineticEnergy ω ≤ C * ‖ω‖₁^{3/2} * ‖ω‖₂^{1/2}`. -/
theorem exists_const_besselPotentialHalfPlane_le_and_energy_le :
    ∃ C > 0, ∀ ω : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ᵐ x ∂volume.restrict upperHalfPlane, 0 ≤ ω x) →
      MemLp ω 1 (volume.restrict upperHalfPlane) →
      MemLp ω 2 (volume.restrict upperHalfPlane) →
      (∀ x ∈ upperHalfPlane,
        |besselPotentialHalfPlane ω x| ≤
          C * (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ)) ∧
      besselKineticEnergy ω ≤
        C * (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (3 / 2 : ℝ) *
          (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) := by
  set C : ℝ :=
    (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal
  have hC : 0 < C := eLpNorm_heatResolventKernel_one_four_toReal_pos
  refine ⟨C, hC, fun ω hω0 hω1 hω2 ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · have hx' : 0 ≤ x 1 := (mem_upperHalfPlane_iff.mp hx).le
    rw [abs_of_nonneg (besselPotentialHalfPlane_nonneg hω0 hx')]
    exact (le_abs_self _).trans (abs_besselPotentialHalfPlane_le hω1 hω2 hx')
  · refine (le_abs_self _).trans ((abs_besselKineticEnergy_le hω1 hω2).trans ?_)
    have hnn : 0 ≤ (eLpNorm ω 1 (volume.restrict upperHalfPlane)).toReal ^ (3 / 2 : ℝ) *
        (eLpNorm ω 2 (volume.restrict upperHalfPlane)).toReal ^ (1 / 2 : ℝ) := by positivity
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn

/-! ### 5. Symmetry, polarization, decay at infinity, and positive witness -/

/-- **Symmetry of `besselPotentialHalfPlane` between `L¹(Π)` and `L¹(Π) ∩ L²(Π)`**:
`∫ x in upperHalfPlane, ω₁ x * besselPotentialHalfPlane ω₂ x =
∫ x in upperHalfPlane, ω₂ x * besselPotentialHalfPlane ω₁ x`. -/
theorem integral_mul_besselPotentialHalfPlane_symm {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω₁1 : MemLp ω₁ 1 (volume.restrict upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict upperHalfPlane)) :
    ∫ x in upperHalfPlane, ω₁ x * besselPotentialHalfPlane ω₂ x =
      ∫ x in upperHalfPlane, ω₂ x * besselPotentialHalfPlane ω₁ x := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ ω₁ x * (besselGreenHalfPlane x y * ω₂ y)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    hω₁1.aestronglyMeasurable.comp_fst.mul
      (measurable_besselGreenHalfPlane.aestronglyMeasurable.mul
        hω₂1.aestronglyMeasurable.comp_snd)
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm]
    set B₂ : ℝ≥0∞ :=
      eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume *
      (eLpNorm ω₂ 1 μ) ^ (1 / 2 : ℝ) * (eLpNorm ω₂ 2 μ) ^ (1 / 2 : ℝ)
    have hB₂_lt : B₂ < ∞ :=
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top memLp_heatResolventKernel_one_four.eLpNorm_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω₂1.eLpNorm_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hω₂2.eLpNorm_ne_top)
    have hae_x : ∀ᵐ x ∂μ, ∫⁻ y, ‖F x y‖ₑ ∂μ ≤ ‖ω₁ x‖ₑ * B₂ := by
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
      have hae_y : ∀ᵐ y ∂μ,
          ‖F x y‖ₑ ≤
            ‖ω₁ x‖ₑ * (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω₂ y‖ₑ) := by
        filter_upwards [ae_besselGreenHalfPlane_nonneg (mem_upperHalfPlane_iff.mp hx).le] with y hG
        dsimp only [F]
        rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal hG]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (besselGreenHalfPlane_le_heatResolventKernel_one x y)) bot_le)
          bot_le
      calc ∫⁻ y, ‖F x y‖ₑ ∂μ
          ≤ ∫⁻ y, ‖ω₁ x‖ₑ *
              (ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω₂ y‖ₑ) ∂μ :=
            lintegral_mono_ae hae_y
        _ = ‖ω₁ x‖ₑ *
              ∫⁻ y, ENNReal.ofReal (TauCeti.heatResolventKernel 1 (x - y)) * ‖ω₂ y‖ₑ ∂μ :=
            lintegral_const_mul'' _
              ((ENNReal.measurable_ofReal.comp
                (measurable_heatResolventKernel_one.comp
                  (measurable_const.sub measurable_id))).aemeasurable.mul
                hω₂1.aestronglyMeasurable.eNorm)
        _ ≤ ‖ω₁ x‖ₑ * B₂ :=
            mul_le_mul_of_nonneg_left
              (lintegral_heatResolventKernel_one_mul_enorm_le
                hω₂1.aestronglyMeasurable x) bot_le
    calc ∫⁻ x, ∫⁻ y, ‖F x y‖ₑ ∂μ ∂μ
        ≤ ∫⁻ x, ‖ω₁ x‖ₑ * B₂ ∂μ := lintegral_mono_ae hae_x
      _ = eLpNorm ω₁ 1 μ * B₂ := by
          rw [lintegral_mul_const'' _ hω₁1.aestronglyMeasurable.eNorm,
            eLpNorm_one_eq_lintegral_eNorm hω₁1.aestronglyMeasurable]
      _ < ∞ := ENNReal.mul_lt_top hω₁1.eLpNorm_lt_top hB₂_lt
  have hlhs : ∫ x, ω₁ x * besselPotentialHalfPlane ω₂ x ∂μ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [besselPotentialHalfPlane_def, ← integral_const_mul]
  have hrhs : ∫ y, ω₂ y * besselPotentialHalfPlane ω₁ y ∂μ = ∫ y, ∫ x, F x y ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [besselPotentialHalfPlane_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [besselGreenHalfPlane_symm x y]
    ring
  rw [hlhs, hrhs, integral_integral_swap hF_int]

/-- Quadratic polarization of `besselKineticEnergy` on `L¹(Π) ∩ L²(Π)`. -/
theorem besselKineticEnergy_add {ω₁ ω₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω₁1 : MemLp ω₁ 1 (volume.restrict upperHalfPlane))
    (hω₁2 : MemLp ω₁ 2 (volume.restrict upperHalfPlane))
    (hω₂1 : MemLp ω₂ 1 (volume.restrict upperHalfPlane))
    (hω₂2 : MemLp ω₂ 2 (volume.restrict upperHalfPlane)) :
    besselKineticEnergy (ω₁ + ω₂) =
      besselKineticEnergy ω₁ + besselKineticEnergy ω₂ +
        ∫ x in upperHalfPlane, ω₁ x * besselPotentialHalfPlane ω₂ x := by
  have hi11 := integrableOn_mul_besselPotentialHalfPlane hω₁1 hω₁1 hω₁2
  have hi12 := integrableOn_mul_besselPotentialHalfPlane hω₁1 hω₂1 hω₂2
  have hi21 := integrableOn_mul_besselPotentialHalfPlane hω₂1 hω₁1 hω₁2
  have hi22 := integrableOn_mul_besselPotentialHalfPlane hω₂1 hω₂1 hω₂2
  rw [besselKineticEnergy_def, besselKineticEnergy_def, besselKineticEnergy_def]
  have hcongr_add :
      (∫ x in upperHalfPlane, (ω₁ + ω₂) x * besselPotentialHalfPlane (ω₁ + ω₂) x) =
        ∫ x in upperHalfPlane,
          (ω₁ x * besselPotentialHalfPlane ω₁ x + ω₁ x * besselPotentialHalfPlane ω₂ x) +
            (ω₂ x * besselPotentialHalfPlane ω₁ x + ω₂ x * besselPotentialHalfPlane ω₂ x) := by
    refine setIntegral_congr_fun measurableSet_upperHalfPlane fun x _ ↦ ?_
    simp only [Pi.add_apply, besselPotentialHalfPlane_add hω₁1 hω₁2 hω₂1 hω₂2 x]
    ring
  rw [hcongr_add,
    integral_add (f := fun x ↦ ω₁ x * besselPotentialHalfPlane ω₁ x +
      ω₁ x * besselPotentialHalfPlane ω₂ x)
      (g := fun x ↦ ω₂ x * besselPotentialHalfPlane ω₁ x +
      ω₂ x * besselPotentialHalfPlane ω₂ x) (hi11.add hi12) (hi21.add hi22),
    integral_add (f := fun x ↦ ω₁ x * besselPotentialHalfPlane ω₁ x)
      (g := fun x ↦ ω₁ x * besselPotentialHalfPlane ω₂ x) hi11 hi12,
    integral_add (f := fun x ↦ ω₂ x * besselPotentialHalfPlane ω₁ x)
      (g := fun x ↦ ω₂ x * besselPotentialHalfPlane ω₂ x) hi21 hi22,
    integral_mul_besselPotentialHalfPlane_symm hω₂1 hω₁1 hω₁2]
  ring

private lemma tendsto_tail_eLpNorm_toReal {ω : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hω : MemLp ω p (volume.restrict upperHalfPlane)) :
    Tendsto (fun r : ℝ ↦ (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω) p
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  set q : ℝ := p.toReal
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hptop
  have hind_mem (r : ℝ) : MemLp ((ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω) p μ :=
    MemLp.indicator measurableSet_ball.compl.nullMeasurableSet hω
  have hlim_int : Tendsto (fun r : ℝ ↦
      ∫ y, ‖(ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω y‖ ^ q ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖ω y‖ ^ q)
      (Eventually.of_forall fun r ↦ ((hind_mem r).integrable_norm_rpow hp0 hptop).1)
      (Eventually.of_forall fun r ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self _ _) hq0.le)
      (hω.integrable_norm_rpow hp0 hptop)
      (Eventually.of_forall fun y ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
    filter_upwards [eventually_gt_atTop ‖y‖] with r hr
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r := by simpa using hr
    simp [indicator_of_notMem (notMem_compl_iff.mpr hy_ball), Real.zero_rpow hq0.ne']
  have hlim_rpow : Tendsto (fun r : ℝ ↦
      (∫ y, ‖(ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω y‖ ^ q ∂μ) ^ (1 / q))
      atTop (𝓝 0) := by
    have hc := ((Real.continuous_rpow_const (one_div_pos.mpr hq0).le).tendsto 0).comp hlim_int
    rw [Real.zero_rpow (one_div_pos.mpr hq0).ne'] at hc
    exact hc
  refine hlim_rpow.congr fun r ↦ ?_
  have hind := hind_mem r
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hind.aestronglyMeasurable,
    ← ENNReal.toReal_rpow]
  congr 1
  rw [show (∫⁻ y, ‖(ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω y‖ₑ ^ q ∂μ) =
      ∫⁻ y, ENNReal.ofReal (‖(ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω y‖ ^ q) ∂μ from
      lintegral_congr fun y ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le],
    ← ofReal_integral_eq_lintegral_ofReal (hind.integrable_norm_rpow hp0 hptop)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

/-- **Decay of `besselPotentialHalfPlane` at spatial infinity**: for `ω ∈ L¹(Π) ∩ L²(Π)` and every
`ε > 0`, there exists `R > 0` such that `|besselPotentialHalfPlane ω x| < ε` for all
`x ∈ upperHalfPlane` with `R ≤ ‖x‖`. -/
theorem exists_norm_ge_abs_besselPotentialHalfPlane_lt {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane)) :
    ∀ ε > 0, ∃ R > 0, ∀ x ∈ upperHalfPlane, R ≤ ‖x‖ → |besselPotentialHalfPlane ω x| < ε := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict upperHalfPlane
  intro ε hε
  set C₀ : ℝ :=
    (eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume).toReal
  have hprod : Tendsto (fun r : ℝ ↦ C₀ *
      (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω) 1 μ).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm ((ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ.indicator ω) 2 μ).toReal ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hr1 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      (tendsto_tail_eLpNorm_toReal one_ne_zero ENNReal.one_ne_top hω1)
    have hr2 := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).tendsto 0).comp
      (tendsto_tail_eLpNorm_toReal two_ne_zero (by norm_num) hω2)
    rw [Real.zero_rpow (by positivity)] at hr1 hr2
    simpa using (hr1.const_mul C₀).mul hr2
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hprod.eventually (Iio_mem_nhds (half_pos hε)))).exists
  set N₁ : ℝ := (eLpNorm ω 1 μ).toReal + 1
  have hN₁ : 0 < N₁ := by dsimp [N₁]; positivity
  set R : ℝ := max (max (2 * r₀) 4) (4 * Real.log (2 * N₁ / ε) + 4)
  refine ⟨R, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    ((le_max_right _ _).trans (le_max_left _ _)), fun x hx hRx ↦ ?_⟩
  have hx' : 0 ≤ x 1 := (mem_upperHalfPlane_iff.mp hx).le
  let ω_in : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 r₀).indicator ω
  let ω_out : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 r₀)ᶜ.indicator ω
  have h_in1 : MemLp ω_in 1 μ := MemLp.indicator measurableSet_ball.nullMeasurableSet hω1
  have h_in2 : MemLp ω_in 2 μ := MemLp.indicator measurableSet_ball.nullMeasurableSet hω2
  have h_out1 : MemLp ω_out 1 μ := MemLp.indicator measurableSet_ball.compl.nullMeasurableSet hω1
  have h_out2 : MemLp ω_out 2 μ := MemLp.indicator measurableSet_ball.compl.nullMeasurableSet hω2
  rw [show ω = ω_in + ω_out by ext y; by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀ <;>
    simp [ω_in, ω_out, hy], besselPotentialHalfPlane_add h_in1 h_in2 h_out1 h_out2]
  have hout_bound : |besselPotentialHalfPlane ω_out x| < ε / 2 :=
    (abs_besselPotentialHalfPlane_le h_out1 h_out2 hx').trans_lt hr₀_lt
  have hin_bound : |besselPotentialHalfPlane ω_in x| < ε / 2 := by
    rw [besselPotentialHalfPlane_def, ← Real.norm_eq_abs]
    have hae_in : ∀ᵐ y ∂μ, ‖besselGreenHalfPlane x y * ω_in y‖ ≤ Real.exp (-R / 4) * ‖ω y‖ := by
      filter_upwards [ae_besselGreenHalfPlane_nonneg hx'] with y hG
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₀
      · simp only [ω_in, indicator_of_mem hy, norm_mul,
          Real.norm_eq_abs (besselGreenHalfPlane x y), abs_of_nonneg hG]
        have hy_lt : ‖y‖ < r₀ := by simpa using hy
        have hR2r : 2 * r₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
        have hR4 : 4 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
        have htri := norm_sub_norm_le x y
        exact mul_le_mul_of_nonneg_right
          ((besselGreenHalfPlane_le_heatResolventKernel_one x y).trans
            ((heatResolventKernel_one_le_exp_neg_half_of_two_le_norm (by linarith)).trans
              (Real.exp_le_exp.mpr (by linarith)))) (norm_nonneg _)
      · simp only [ω_in, indicator_of_notMem hy, mul_zero, norm_zero]; positivity
    have hint_le : ‖∫ y, besselGreenHalfPlane x y * ω_in y ∂μ‖ ≤
        Real.exp (-R / 4) * (eLpNorm ω 1 μ).toReal := by
      calc ‖∫ y, besselGreenHalfPlane x y * ω_in y ∂μ‖
          ≤ ∫ y, ‖besselGreenHalfPlane x y * ω_in y‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, Real.exp (-R / 4) * ‖ω y‖ ∂μ :=
            integral_mono_ae (integrableOn_besselGreenHalfPlane_mul h_in1 h_in2 x).norm
              ((memLp_one_iff_integrable.mp hω1).norm.const_mul _) hae_in
        _ = Real.exp (-R / 4) * (eLpNorm ω 1 μ).toReal := by
            rw [integral_const_mul, eLpNorm_one_eq_lintegral_eNorm hω1.aestronglyMeasurable,
              ← integral_norm_eq_lintegral_eNorm hω1.aestronglyMeasurable]
    have hRlog : 4 * Real.log (2 * N₁ / ε) + 4 ≤ R := le_max_right _ _
    have hlt_exp : -R / 4 < -Real.log (2 * N₁ / ε) := by linarith
    have hexp_lt : Real.exp (-R / 4) * N₁ < ε / 2 := by
      calc Real.exp (-R / 4) * N₁ < Real.exp (-Real.log (2 * N₁ / ε)) * N₁ :=
            mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hlt_exp) hN₁
        _ = (2 * N₁ / ε)⁻¹ * N₁ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / 2 := by field_simp [hN₁.ne', hε.ne']
    calc ‖∫ y, besselGreenHalfPlane x y * ω_in y ∂μ‖
        ≤ Real.exp (-R / 4) * (eLpNorm ω 1 μ).toReal := hint_le
      _ ≤ Real.exp (-R / 4) * N₁ :=
          mul_le_mul_of_nonneg_left (by dsimp [N₁]; linarith) (Real.exp_pos _).le
      _ < ε / 2 := hexp_lt
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Cocompact decay on `upperHalfPlane`**: for `ω ∈ L¹(Π) ∩ L²(Π)`,
`besselPotentialHalfPlane ω` tends to `0` along `comap Subtype.val (cocompact _)`. -/
theorem tendsto_besselPotentialHalfPlane_cocompact {ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hω1 : MemLp ω 1 (volume.restrict upperHalfPlane))
    (hω2 : MemLp ω 2 (volume.restrict upperHalfPlane)) :
    Tendsto (fun x : upperHalfPlane ↦ besselPotentialHalfPlane ω x.val)
      (comap Subtype.val (cocompact (EuclideanSpace ℝ (Fin 2)))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hR⟩ := exists_norm_ge_abs_besselPotentialHalfPlane_lt hω1 hω2 ε hε
  filter_upwards [(tendsto_norm_cocompact_atTop.comp tendsto_comap).eventually
    (eventually_ge_atTop R)] with x hx
  simpa [Real.dist_eq] using hR x.val x.property hx

/-- Concrete positive witness: there exists a nonnegative `ω ∈ L¹(Π) ∩ L²(Π)` with
`0 < besselKineticEnergy ω`. -/
theorem exists_besselKineticEnergy_pos :
    ∃ ω : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, 0 ≤ ω x) ∧
      MemLp ω 1 (volume.restrict upperHalfPlane) ∧
      MemLp ω 2 (volume.restrict upperHalfPlane) ∧
      0 < besselKineticEnergy ω := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := ball !₂[0, 2] 1
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator (fun _ ↦ 1)
  have hB_sub : B ⊆ upperHalfPlane := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h1 : |x 1 - 2| ≤ ‖x - !₂[0, 2]‖ := abs_le_of_sq_le_sq (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      change (x 1 - 2) ^ 2 ≤ (x 0 - 0) ^ 2 + (x 1 - 2) ^ 2
      nlinarith [sq_nonneg (x 0 - 0)]) (norm_nonneg _)
    rw [mem_upperHalfPlane_iff]
    linarith [(abs_lt.mp (h1.trans_lt hx)).1]
  have hB_fin : (volume.restrict upperHalfPlane) B ≠ ∞ :=
    ((Measure.restrict_apply_le _ B).trans_lt measure_ball_lt_top).ne
  have hω_nn : ∀ x, 0 ≤ ω x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hω1 : MemLp ω 1 (volume.restrict upperHalfPlane) :=
    memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet 1 (Or.inr hB_fin)
  have hω2 : MemLp ω 2 (volume.restrict upperHalfPlane) :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1 (Or.inr hB_fin)
  refine ⟨ω, hω_nn, hω1, hω2, ?_⟩
  rw [besselKineticEnergy_def]
  refine mul_pos (by positivity) ?_
  have hpot_pos : ∀ x ∈ B, 0 < besselPotentialHalfPlane ω x := by
    intro x hx
    rw [besselPotentialHalfPlane_def, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : B \ {x} ⊆
          (Function.support fun y ↦ besselGreenHalfPlane x y * ω y) ∩ upperHalfPlane := by
        intro y ⟨hyB, hyx⟩
        have hy_ne : y ≠ x := mem_singleton_iff.not.mp hyx
        have hpos : 0 < besselGreenHalfPlane x y * ω y := by
          simp only [ω, indicator_of_mem hyB, mul_one]
          exact besselGreenHalfPlane_pos (hB_sub hx) (hB_sub hyB) hy_ne.symm
        exact ⟨hpos.ne', hB_sub hyB⟩
      have hmeas_pos : 0 < volume (B \ {x}) := by
        rw [measure_sdiff_null (measure_singleton x)]
        exact measure_ball_pos volume !₂[0, 2] zero_lt_one
      exact hmeas_pos.trans_le (measure_mono hsub)
    · filter_upwards [ae_besselGreenHalfPlane_nonneg (mem_upperHalfPlane_iff.mp (hB_sub hx)).le]
        with y hG
      exact mul_nonneg hG (hω_nn y)
    · exact integrableOn_besselGreenHalfPlane_mul hω1 hω2 x
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : B ⊆
        (Function.support fun x ↦ ω x * besselPotentialHalfPlane ω x) ∩ upperHalfPlane := by
      intro x hxB
      have hpos : 0 < ω x * besselPotentialHalfPlane ω x := by
        simp only [ω, indicator_of_mem hxB, one_mul]; exact hpot_pos x hxB
      exact ⟨hpos.ne', hB_sub hxB⟩
    exact (measure_ball_pos volume !₂[0, 2] zero_lt_one).trans_le (measure_mono hsub)
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_upperHalfPlane) fun x hx ↦ ?_
    exact mul_nonneg (hω_nn x)
      (besselPotentialHalfPlane_nonneg (Eventually.of_forall hω_nn)
        (mem_upperHalfPlane_iff.mp hx).le)
  · exact integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2

end PDE

end
