module

public import PaperLib.Analysis.RadonTransform.DiskSVD.Measures

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Unit-Disk Radon Transform and $L^2$ Continuity

This module defines the point-level unit-disk Radon transform `MeasureTheory.radonDiskFun` on
$B(0, 1) \subset \mathbb{R}^2$, establishes its chord interval-integral representation on
$(-1, 1)$, proves the sharp Cauchy–Schwarz $L^2(\mathbb{D}) \to
L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$ bound with constant
$\sqrt{4\pi}$, and constructs the bounded linear operator `MeasureTheory.radonDiskCLM`.

## Main declarations

- `MeasureTheory.radonDiskFun`, `MeasureTheory.radonDiskFun_def`,
  `MeasureTheory.radonDiskFun_apply`, `MeasureTheory.radonDiskFun_eq_zero_of_one_le_abs`,
  `MeasureTheory.ae_radonDiskFun_congr`, `MeasureTheory.aestronglyMeasurable_radonDiskFun`,
  `MeasureTheory.lintegral_sq_radonDisk_slice_le`, `MeasureTheory.eLpNorm_radonDiskFun_le`,
  `MeasureTheory.memLp_radonDiskFun`, `MeasureTheory.ae_integrable_radonDiskFun_line`,
  `MeasureTheory.radonDiskFun_eq_intervalIntegral`.
- `MeasureTheory.radonDiskCLM`, `MeasureTheory.norm_radonDiskCLM_le`,
  `MeasureTheory.norm_radonDiskCLM_apply_le`, `MeasureTheory.coeFn_radonDiskCLM`.

## References

* Andrea Aspri, Leon Frischauf, Otmar Scherzer, *Spectral Function Space Learning and Numerical
  Linear Algebra Networks for Solving Linear Inverse Problems*, arXiv:2408.10690 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace

section UnitDiskRadonOperator

private lemma measurable_radonWeightDensity :
    Measurable ((Set.Ioo (-1 : ℝ) 1).indicator
      fun s : ℝ ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) :=
  (ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).indicator measurableSet_Ioo

/-- Point-level unit-disk Radon transform
$(R_{\mathbb{D}} f)(\omega, s) = R(\mathbf{1}_{B(0, 1)} f)(\omega, s)$. -/
noncomputable def radonDiskFun (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) : ℝ :=
  realRadonTransform ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f) ω s

/-- Function-level unfolding of `MeasureTheory.radonDiskFun`. -/
lemma radonDiskFun_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    radonDiskFun f ω =
      realRadonTransform ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f) ω := rfl

/-- Pointwise evaluation of `MeasureTheory.radonDiskFun`. -/
@[simp, grind =]
theorem radonDiskFun_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) :
    radonDiskFun f ω s =
      realRadonTransform ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f) ω s := rfl

private lemma rpow_neg_half_eq_inv_sqrt {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - s ^ 2))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by nlinarith [hs.1, hs.2])]

private lemma measurable_planarSlicePoint :
    Measurable (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
      q.1.2 • q.1.1.val + q.2 • perpUnit2 q.1.1.val) :=
  (measurable_fst.snd.smul (measurable_subtypeVal.comp measurable_fst.fst)).add
    (measurable_snd.smul (continuous_perpUnit2.measurable.comp
      (measurable_subtypeVal.comp measurable_fst.fst)))

private lemma norm_sq_planarFrame (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s t : ℝ) :
    ‖s • ω.val + t • perpUnit2 ω.val‖ ^ 2 = s ^ 2 + t ^ 2 := by
  have hω : ‖ω.val‖ = 1 := by simp
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_perpUnit2_right, norm_smul,
    norm_smul, norm_perpUnit2, hω, RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]; ring

private lemma mem_ball_add_perpUnit2_iff_mem_Ioo
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    s • ω.val + t • perpUnit2 ω.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      t ∈ Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2)) := by
  have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [abs_le.mp hs]
  rw [Metric.mem_ball, dist_zero_right, Set.mem_Ioo, ← abs_lt]
  have hsq_norm : ‖s • ω.val + t • perpUnit2 ω.val‖ < 1 ↔ s ^ 2 + t ^ 2 < 1 := by
    have hn := norm_sq_planarFrame ω s t
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (s • ω.val + t • perpUnit2 ω.val)],
      fun h ↦ by nlinarith [norm_nonneg (s • ω.val + t • perpUnit2 ω.val)]⟩
  rw [hsq_norm]
  refine ⟨fun h ↦ Real.sqrt_sq_eq_abs t ▸ Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith), fun h ↦ ?_⟩
  have hsq := sq_lt_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)] :
    |t| < |Real.sqrt (1 - s ^ 2)|)
  rw [Real.sq_sqrt hnn] at hsq; linarith

private lemma radonDiskMeasure_ac_radonMeasure2 : radonDiskMeasure ≪ radonMeasure2 := by
  rw [radonDiskMeasure_def, radonMeasure2_def]
  exact Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)

private lemma ae_radonDiskMeasure_of_ae_radonMeasure2
    {P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → Prop}
    (h : ∀ᵐ p ∂radonMeasure2, P p) : ∀ᵐ p ∂radonDiskMeasure, P p :=
  ae_iff.mpr (radonDiskMeasure_ac_radonMeasure2 (ae_iff.mp h))

private lemma lintegral_sq_enorm_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  have h := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div] at h
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h; exact lt_irrefl ⊤ h

/-- `radonDiskFun f ω s` vanishes whenever $|s| \ge 1$. -/
theorem radonDiskFun_eq_zero_of_one_le_abs (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : 1 ≤ |s|) :
    radonDiskFun f ω s = 0 := by
  rw [radonDiskFun_apply, realRadonTransform_apply]
  have hind : (fun t : ℝ ↦
      ((Metric.ball 0 1).indicator f) (s • ω.val + t • perpUnit2 ω.val)) = 0 := by
    ext t; refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    rw [Metric.mem_ball, dist_zero_right] at hm
    have h1 : 1 ≤ |s| ^ 2 := by nlinarith
    rw [sq_abs] at h1; have hnsq := norm_sq_planarFrame ω s t
    nlinarith [norm_nonneg (s • ω.val + t • perpUnit2 ω.val), sq_nonneg t]
  simp [hind]

private lemma ae_indicator_ball_eq_of_ae_diskMeasure {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : f₁ =ᵐ[diskMeasure] f₂) :
    (Metric.ball 0 1).indicator f₁ =ᵐ[volume] (Metric.ball 0 1).indicator f₂ := by
  rw [Filter.EventuallyEq, diskMeasure_def, ae_restrict_iff' measurableSet_ball] at h
  exact h.mono fun x hx ↦ by by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;>
    simp [hmem, hx]

/-- If $f_1 = f_2$ almost everywhere with respect to `diskMeasure`, then
`radonDiskFun f₁ = radonDiskFun f₂` almost everywhere with respect to `radonDiskMeasure`. -/
theorem ae_radonDiskFun_congr {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : f₁ =ᵐ[diskMeasure] f₂) :
    Function.uncurry (radonDiskFun f₁) =ᵐ[radonDiskMeasure]
      Function.uncurry (radonDiskFun f₂) :=
  radonDiskMeasure_ac_radonMeasure2.ae_eq
    (ae_realRadonTransform_congr (ae_indicator_ball_eq_of_ae_diskMeasure h))

private lemma stronglyMeasurable_realRadonTransform_indicator
    {f₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₀ : StronglyMeasurable f₀) :
    StronglyMeasurable (Function.uncurry
      (realRadonTransform ((Metric.ball 0 1).indicator f₀))) := by
  have h_joint : StronglyMeasurable
      (fun q : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) × ℝ ↦
        (Metric.ball 0 1).indicator f₀ (q.1.2 • q.1.1.val + q.2 • perpUnit2 q.1.1.val)) :=
    (hf₀.indicator measurableSet_ball).comp_measurable measurable_planarSlicePoint
  change StronglyMeasurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
    ∫ t : ℝ, (Metric.ball 0 1).indicator f₀ (q.2 • q.1.val + t • perpUnit2 q.1.val))
  exact h_joint.integral_prod_right'

/-- Strong measurability on `diskMeasure` propagates to `radonDiskFun` with respect to
`radonDiskMeasure`. -/
theorem aestronglyMeasurable_radonDiskFun {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f diskMeasure) :
    AEStronglyMeasurable (Function.uncurry (radonDiskFun f)) radonDiskMeasure :=
  (stronglyMeasurable_realRadonTransform_indicator
    hf.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (ae_radonDiskFun_congr hf.ae_eq_mk.symm)


/-- Tonelli/Cauchy–Schwarz $L^2$ slice bound for the unit-disk Radon transform with constant
$4\pi$. -/
theorem lintegral_sq_radonDisk_slice_le
    {F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        (∫⁻ t : ℝ, (Metric.ball 0 1).indicator F
          (p.2 • p.1.val + t • perpUnit2 p.1.val)) ^ (2 : ℝ) ∂radonDiskMeasure) ≤
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
  let Fb := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator F
  have hFb : Measurable Fb := hF.indicator measurableSet_ball
  have hslice_m : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, Fb (p.2 • p.1.val + t • perpUnit2 p.1.val)) :=
    (hFb.comp measurable_planarSlicePoint).lintegral_prod_right'
  rw [radonDiskMeasure_def, lintegral_prod _ (hslice_m.pow_const (2 : ℝ)).aemeasurable]
  have h_omega : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∫⁻ s : ℝ, (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ)
        ∂radonWeightMeasure1D) ≤
      2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
    intro ω
    have hsm_ω : Measurable (fun s : ℝ ↦ (∫⁻ t : ℝ, Fb (s • ω.val +
        t • perpUnit2 ω.val)) ^ (2 : ℝ)) :=
      (hslice_m.comp (measurable_const.prodMk measurable_id)).pow_const (2 : ℝ)
    rw [radonWeightMeasure1D_def,
      lintegral_withDensity_eq_lintegral_mul _ measurable_radonWeightDensity hsm_ω]
    simp only [Pi.mul_apply]
    have h_ind_eq :
        (∫⁻ s : ℝ, (Set.Ioo (-1 : ℝ) 1).indicator
            (fun s ↦ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ)))) s *
          (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ)) =
        ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun s ↦ by by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hs]
    rw [h_ind_eq]
    have h_pt : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ) ≤
        2 * ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) := by
      intro s hs
      let L : ℝ := Real.sqrt (1 - s ^ 2); let I : Set ℝ := Set.Ioo (-L) L
      have h_mul_eq : (fun t : ℝ ↦ Fb (s • ω.val + t • perpUnit2 ω.val)) =
          fun t : ℝ ↦ I.indicator (fun _ ↦ (1 : ℝ≥0∞)) t * Fb (s • ω.val +
              t • perpUnit2 ω.val) := by
        ext t; by_cases ht : t ∈ I
        · simp [ht]
        · simp [ht, Fb, mt (mem_ball_add_perpUnit2_iff_mem_Ioo ω
            (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) t).mp ht]
      have hconj : Real.HolderConjugate (2 : ℝ) 2 :=
        Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
      have hm1 : Measurable (I.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator measurableSet_Ioo
      have hm2 : Measurable (fun t : ℝ ↦ Fb (s • ω.val + t • perpUnit2 ω.val)) :=
        hFb.comp ((measurable_const : Measurable (fun _ : ℝ ↦ s • ω.val)).add
          (measurable_id.smul_const (perpUnit2 ω.val)))
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hm1.aemeasurable hm2.aemeasurable
      simp only [Pi.mul_apply] at hcs; rw [← h_mul_eq] at hcs
      have hsq_cs := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq_cs
      have hind_sq : (fun t : ℝ ↦ I.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ^ (2 : ℝ)) =
          I.indicator 1 := by ext t; by_cases ht : t ∈ I <;> simp [ht]
      rw [hind_sq, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo,
        show L - -L = 2 * L by ring] at hsq_cs
      have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h_cancel : ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (2 * L) = 2 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _)]
        have hr : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * (2 * L) = 2 := by
          dsimp only [L]; rw [rpow_neg_half_eq_inv_sqrt hs]
          field_simp [(Real.sqrt_pos.mpr h0).ne']
        rw [hr, ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) *
            (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ)
          ≤ ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal (2 * L) *
              ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ)) := by gcongr
        _ = (ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (2 * L)) *
              ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) := (mul_assoc _ _ _).symm
        _ = 2 * ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) := by rw [h_cancel]
    calc
      ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - s ^ 2) ^ (-(1 / 2 : ℝ))) *
          (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ)
        ≤ ∫⁻ s in Set.Ioo (-1 : ℝ) 1,
            2 * ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) :=
          setLIntegral_mono_ae' measurableSet_Ioo (.of_forall h_pt)
      _ ≤ ∫⁻ s : ℝ, 2 * ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) :=
          setLIntegral_le_lintegral _ _
      _ = 2 * ∫⁻ s : ℝ, ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ) :=
          lintegral_const_mul 2 (((hFb.pow_const (2 : ℝ)).comp
            ((measurable_fst.smul_const ω.val).add
              (measurable_snd.smul_const (perpUnit2 ω.val)))).lintegral_prod_right')
      _ = 2 * ∫⁻ x : EuclideanSpace ℝ (Fin 2), Fb x ^ (2 : ℝ) := by
          congr 1
          have hm : Measurable (fun q : ℝ × ℝ ↦ Fb (planarFrameEquiv ω q) ^ (2 : ℝ)) :=
            (hFb.comp (planarFrameEquiv ω).measurable).pow_const (2 : ℝ)
          have h_pf : (∫⁻ s : ℝ, ∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val) ^ (2 : ℝ)) =
              ∫⁻ q : ℝ × ℝ, Fb (planarFrameEquiv ω q) ^ (2 : ℝ) :=
            (lintegral_prod _ hm.aemeasurable).symm
          rw [h_pf, Measure.volume_eq_prod,
            (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
              (planarFrameEquiv ω).measurableEmbedding (fun x ↦ Fb x ^ (2 : ℝ))]
      _ = 2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
          congr 1; rw [← lintegral_indicator measurableSet_ball]
          exact lintegral_congr fun x ↦ by
            by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [Fb, hx]
  have h4pi : ENNReal.ofReal (2 * Real.pi) * 2 = ENNReal.ofReal (4 * Real.pi) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul Real.two_pi_pos.le]; congr 1; ring
  calc
    ∫⁻ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (∫⁻ s : ℝ,
        (∫⁻ t : ℝ, Fb (s • ω.val + t • perpUnit2 ω.val)) ^ (2 : ℝ) ∂radonWeightMeasure1D)
        ∂Measure.toSphere volume
      ≤ ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (2 * ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ))
          ∂Measure.toSphere volume := lintegral_mono h_omega
    _ = ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, F x ^ (2 : ℝ) := by
        rw [lintegral_const, toSphere_volume_two_univ,
          mul_comm _ (ENNReal.ofReal (2 * Real.pi)), ← mul_assoc, h4pi]

/-- Sharp $L^2(\mathbb{D}) \to L^2(\mathbb{S}^1 \times \mathbb{R},
\mu_{\mathrm{R}, \mathbb{D}})$ bound for `radonDiskFun` with constant $\sqrt{4\pi}$. -/
theorem eLpNorm_radonDiskFun_le (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    eLpNorm (Function.uncurry (radonDiskFun f)) 2 radonDiskMeasure ≤
      ENNReal.ofReal (Real.sqrt (4 * Real.pi)) * eLpNorm f 2 diskMeasure := by
  by_cases hf : AEStronglyMeasurable f diskMeasure
  · let f₀ := hf.mk f
    have hf₀_sm : AEStronglyMeasurable f₀ diskMeasure :=
      hf.stronglyMeasurable_mk.aestronglyMeasurable
    have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) := hf.stronglyMeasurable_mk.measurable.eNorm
    rw [eLpNorm_congr_ae (ae_radonDiskFun_congr hf.ae_eq_mk), eLpNorm_congr_ae hf.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (aestronglyMeasurable_radonDiskFun hf₀_sm),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf₀_sm]
    simp only [ENNReal.toReal_ofNat, one_div]
    have h_pt : (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
        ‖Function.uncurry (radonDiskFun f₀) p‖ₑ ^ (2 : ℝ) ∂radonDiskMeasure) ≤
        ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
          (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
            (fun x ↦ ‖f₀ x‖ₑ) (p.2 • p.1.val + t • perpUnit2 p.1.val)) ^ (2 : ℝ)
          ∂radonDiskMeasure := by
      refine lintegral_mono fun p ↦ ENNReal.rpow_le_rpow
        ((eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)) (by norm_num)
      by_cases hmem : p.2 • p.1.val + t • perpUnit2 p.1.val ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hmem]
    have h_sq := h_pt.trans (lintegral_sq_radonDisk_slice_le hf₀_meas)
    rw [← diskMeasure_def] at h_sq
    calc
      (∫⁻ p, ‖Function.uncurry (radonDiskFun f₀) p‖ₑ ^ (2 : ℝ) ∂radonDiskMeasure) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂diskMeasure) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow h_sq (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (4 * Real.pi)) *
            (∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂diskMeasure) ^ (2 : ℝ)⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← one_div, ← Real.sqrt_eq_rpow]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne']
    exact le_top

/-- If $f \in L^2(\mathbb{D})$, then `Function.uncurry (radonDiskFun f)` belongs to
$L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$. -/
theorem memLp_radonDiskFun {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 diskMeasure) :
    MemLp (Function.uncurry (radonDiskFun f)) 2 radonDiskMeasure :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
    (eLpNorm_radonDiskFun_le f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Every $f \in L^2(\mathbb{D})$ is integrable along almost every line slice with respect to
`radonDiskMeasure`. -/
theorem ae_integrable_radonDiskFun_line {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 diskMeasure) :
    ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonDiskMeasure,
      Integrable (fun t : ℝ ↦
        ((Metric.ball 0 1).indicator f) (p.2 • p.1.val + t • perpUnit2 p.1.val)) volume := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_mem : MemLp f₀ 2 diskMeasure := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable (fun x ↦ ‖f₀ x‖ₑ) :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
  have hfin : (∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ,
      (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
        (fun x ↦ ‖f₀ x‖ₑ) (p.2 • p.1.val + t • perpUnit2 p.1.val)) ^ (2 : ℝ)
      ∂radonDiskMeasure) < ⊤ :=
    (lintegral_sq_radonDisk_slice_le hf₀_meas).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_sq_enorm_lt_top hf₀_mem))
  have hT_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, (Metric.ball 0 1).indicator
        (fun x ↦ ‖f₀ x‖ₑ) (p.2 • p.1.val + t • perpUnit2 p.1.val)) :=
    ((hf₀_meas.indicator measurableSet_ball).comp measurable_planarSlicePoint).lintegral_prod_right'
  have h_ae_lt : ∀ᵐ p ∂radonDiskMeasure, (∫⁻ t : ℝ, (Metric.ball 0 1).indicator
      (fun x ↦ ‖f₀ x‖ₑ) (p.2 • p.1.val + t • perpUnit2 p.1.val)) < ⊤ :=
    (ae_lt_top (hT_meas.pow_const (2 : ℝ)) hfin.ne).mono fun p hp ↦ by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hp; exact lt_irrefl ⊤ hp
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_indicator_ball_eq_of_ae_diskMeasure hf.aestronglyMeasurable.ae_eq_mk)
  let indN : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := N.indicator 1
  have hindN : Measurable indN := measurable_const.indicator hN_meas
  have h_l : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      ∫⁻ t : ℝ, indN (p.2 • p.1.val + t • perpUnit2 p.1.val)) :=
    (hindN.comp measurable_planarSlicePoint).lintegral_prod_right'
  have hz : ∫⁻ p, (∫⁻ t : ℝ, indN (p.2 • p.1.val + t • perpUnit2 p.1.val)) ∂radonMeasure2 = 0 := by
    rw [radonMeasure2_def, lintegral_prod _ h_l.aemeasurable]
    refine (lintegral_eq_zero_iff h_l.lintegral_prod_right').mpr (.of_forall fun ω ↦ ?_)
    have hm : Measurable (fun q : ℝ × ℝ ↦ indN (planarFrameEquiv ω q)) :=
      hindN.comp (planarFrameEquiv ω).measurable
    change ∫⁻ s : ℝ, (∫⁻ t : ℝ, indN (planarFrameEquiv ω (s, t))) = 0
    rw [← lintegral_prod _ hm.aemeasurable,
      (measurePreserving_planarFrameEquiv ω).lintegral_comp_emb
        (planarFrameEquiv ω).measurableEmbedding indN, lintegral_indicator_one hN_meas, hN_zero]
  have h_ae_eq : ∀ᵐ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ∂radonDiskMeasure,
      (fun t : ℝ ↦ ((Metric.ball 0 1).indicator f) (p.2 • p.1.val +
          t • perpUnit2 p.1.val)) =ᵐ[volume]
      fun t : ℝ ↦ ((Metric.ball 0 1).indicator f₀) (p.2 • p.1.val + t • perpUnit2 p.1.val) :=
    (ae_radonDiskMeasure_of_ae_radonMeasure2 ((lintegral_eq_zero_iff h_l).mp hz)).mono
      fun p hp ↦ ((lintegral_eq_zero_iff (hindN.comp (measurable_const.add
        (measurable_id.smul_const (perpUnit2 p.1.val))))).mp hp).mono fun t ht ↦ by_contra
        fun hne ↦ by simp [indN, Set.indicator_of_mem (hN_sub hne)] at ht
  refine (h_ae_lt.and h_ae_eq).mono fun p ⟨hp_lt, hp_eq⟩ ↦ ?_
  have hsm : AEStronglyMeasurable (fun t : ℝ ↦
      ((Metric.ball 0 1).indicator f₀) (p.2 • p.1.val + t • perpUnit2 p.1.val)) volume :=
    ((hf.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_ball).comp_measurable
      (measurable_const.add (measurable_id.smul_const (perpUnit2 p.1.val)))).aestronglyMeasurable
  have hp_lt' : (∫⁻ t : ℝ, ‖((Metric.ball 0 1).indicator f₀)
      (p.2 • p.1.val + t • perpUnit2 p.1.val)‖ₑ) < ⊤ :=
    (lintegral_congr fun t ↦ by
      by_cases hmem : p.2 • p.1.val + t • perpUnit2 p.1.val ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hmem]).trans_lt hp_lt
  exact Integrable.congr ⟨hsm, hp_lt'⟩ hp_eq.symm

/-- For $s \in (-1, 1)$, the unit-disk Radon transform reduces to the chord interval integral
$\int_{-\sqrt{1 - s^2}}^{\sqrt{1 - s^2}} f(s \omega + t \omega^\perp)\,dt$. -/
theorem radonDiskFun_eq_intervalIntegral (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    radonDiskFun f ω s =
      ∫ t in (-Real.sqrt (1 - s ^ 2))..(Real.sqrt (1 - s ^ 2)),
        f (s • ω.val + t • perpUnit2 ω.val) := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
  rw [radonDiskFun_apply, realRadonTransform_apply]
  have heq : (fun t : ℝ ↦ ((Metric.ball 0 1).indicator f) (s • ω.val + t • perpUnit2 ω.val)) =
      (Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2))).indicator
        (fun t : ℝ ↦ f (s • ω.val + t • perpUnit2 ω.val)) := by
    ext t; by_cases ht : t ∈ Set.Ioo (-Real.sqrt (1 - s ^ 2)) (Real.sqrt (1 - s ^ 2))
    · rw [Set.indicator_of_mem ((mem_ball_add_perpUnit2_iff_mem_Ioo ω hs_abs t).mpr ht),
        Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (mt (mem_ball_add_perpUnit2_iff_mem_Ioo ω hs_abs t).mp ht),
        Set.indicator_of_notMem ht]
  rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (1 - s ^ 2)])]

/-- The unit-disk Radon transform as a bounded continuous linear operator
$R_{\mathbb{D}} : L^2(\mathbb{D}) \to
L^2(\mathbb{S}^1 \times \mathbb{R}, \mu_{\mathrm{R}, \mathbb{D}})$. -/
noncomputable def radonDiskCLM : Lp ℝ 2 diskMeasure →L[ℝ] Lp ℝ 2 radonDiskMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_radonDiskFun (Lp.memLp f)).toLp (Function.uncurry (radonDiskFun f))
      map_add' := fun f₁ f₂ ↦ by
        have hm₁ := memLp_radonDiskFun (Lp.memLp f₁)
        have hm₂ := memLp_radonDiskFun (Lp.memLp f₂)
        rw [← MemLp.toLp_add hm₁ hm₂]
        refine MemLp.toLp_congr (memLp_radonDiskFun (Lp.memLp (f₁ + f₂))) (hm₁.add hm₂) ?_
        filter_upwards [ae_radonDiskFun_congr (Lp.coeFn_add f₁ f₂),
          ae_integrable_radonDiskFun_line (Lp.memLp f₁),
          ae_integrable_radonDiskFun_line (Lp.memLp f₂)] with p hp hp₁ hp₂
        have hind_add : ((Metric.ball 0 1).indicator (⇑f₁ + ⇑f₂)) =
            (Metric.ball 0 1).indicator ⇑f₁ + (Metric.ball 0 1).indicator ⇑f₂ :=
          Set.indicator_add _ _ _
        have hpt : radonDiskFun (⇑f₁ + ⇑f₂) p.1 p.2 =
            radonDiskFun f₁ p.1 p.2 + radonDiskFun f₂ p.1 p.2 := by
          rw [radonDiskFun_apply, hind_add]; exact realRadonTransform_add p.1 p.2 hp₁ hp₂
        simpa [Function.uncurry, Pi.add_apply] using hp.trans hpt
      map_smul' := fun c f ↦ by
        have hm := memLp_radonDiskFun (Lp.memLp f)
        simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul c hm]
        refine MemLp.toLp_congr (memLp_radonDiskFun (Lp.memLp (c • f))) (hm.const_smul c) ?_
        filter_upwards [ae_radonDiskFun_congr (Lp.coeFn_smul c f)] with p hp
        have hind_smul : ((Metric.ball 0 1).indicator (c • ⇑f)) =
            c • (Metric.ball 0 1).indicator ⇑f := by
          ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hx]
        have hpt : radonDiskFun (c • ⇑f) p.1 p.2 = c * radonDiskFun f p.1 p.2 := by
          rw [radonDiskFun_apply, hind_smul]; exact realRadonTransform_smul c _ p.1 p.2
        simpa [Function.uncurry, Pi.smul_apply, smul_eq_mul] using hp.trans hpt }
    (Real.sqrt (4 * Real.pi))
    (fun f ↦ by
      have hmem := memLp_radonDiskFun (Lp.memLp f)
      change ‖hmem.toLp (Function.uncurry (radonDiskFun f))‖ ≤ _
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top)
        (eLpNorm_radonDiskFun_le f)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htoReal)

/-- Operator norm bound $\|R_{\mathbb{D}}\| \le \sqrt{4\pi}$. -/
theorem norm_radonDiskCLM_le : ‖radonDiskCLM‖ ≤ Real.sqrt (4 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- Pointwise $L^2$ operator norm estimate $\|R_{\mathbb{D}} f\| \le \sqrt{4\pi}\,\|f\|$. -/
theorem norm_radonDiskCLM_apply_le (f : Lp ℝ 2 diskMeasure) :
    ‖radonDiskCLM f‖ ≤ Real.sqrt (4 * Real.pi) * ‖f‖ :=
  (radonDiskCLM.le_opNorm f).trans (mul_le_mul_of_nonneg_right norm_radonDiskCLM_le (norm_nonneg f))

/-- Almost-everywhere evaluation of `radonDiskCLM`. -/
theorem coeFn_radonDiskCLM (f : Lp ℝ 2 diskMeasure) :
    (radonDiskCLM f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ → ℝ) =ᵐ[
      radonDiskMeasure] Function.uncurry (radonDiskFun f) :=
  (memLp_radonDiskFun (Lp.memLp f)).coeFn_toLp

end UnitDiskRadonOperator

end MeasureTheory
