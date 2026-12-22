/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.FractionalSpace

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Compactly Supported Functions, Interior Precompactness, and `C¹` / `(S_+)` Calculus

Calculus and compactness infrastructure for `FractionalMusielakSobolev d s G Ω`:

1. **Compactly supported Lipschitz and `C^n` membership**:
   every compactly supported Lipschitz (or `C^n`, `n ≠ 0`) function lies in
   `FractionalMusielakSobolev d s G Ω` under uniform scaling `(0 < ℓ ≤ m)` and `(ℬ_f)`.
2. **Interior `L¹` precompactness and slow-growth Vitali convergence
**: extraction of `L¹`-convergent subsequences from bounded
   families in `FractionalMusielakSobolev d s G Ω` on bounded open sets, and strong
   Musielak--Orlicz norm convergence under `EssentialSlowGrowthOn`.
3. **Global `C¹` regularity and unconditional `(S_+)` convergence**:
   `ContDiff ℝ 1` differentiability of `fracGagliardoIntegral` and `jointModular` with derivatives
   `fracGagliardoFDeriv` and `jointModularFDeriv`, unconditional `(S_+)` seminorm convergence, and
   unconditional `(S_+)` strong convergence for `jointModularFDeriv`.

##
(Harjulehto--Hästö, Springer LNM 2236, 2019; Fernández Bonder--Salort, *J. Funct. Anal.* 277,
2019; Albuquerque--Assis--Carvalho--Salort, *J. Geom. Anal.* 33, 2023).

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

namespace MeasureTheory

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section
public section

/-! ### 1. Compactly supported Lipschitz and `C^n` membership -/

section LipschitzMembership

private lemma memGenMusielakOrlicz_diagTrace_of_bounded_of_hasCompactSupport {d : ℕ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G)) {ℓ m C₁ C₂ : ℝ}
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hsupp : HasCompactSupport f) (hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    MemGenMusielakOrlicz (diagTrace G) f (volume.restrict Set.univ) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  rw [Measure.restrict_univ]
  refine MemGenMusielakOrlicz.of_bdd_support hG.diagTrace hf_meas measurableSet_ball
    measure_ball_lt_top.ne (M := M) (C := C₂ * simonenkoUpper ℓ m M)
    (fun x _ ↦ hM x) (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hR htx))
    fun x _ ↦ ?_
  have hs := (hsc.diagTrace_univ.sandwich_of_unitBounds hG.diagTrace hb.diagTrace_univ
    (mem_univ x) M).2
  rwa [abs_of_nonneg hM_nn] at hs

private lemma near_rpow_ball_bound {d : ℕ} {s q : ℝ} (hs1 : s < 1) (hq : 0 < q) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ C_near : ℝ≥0∞, C_near < ∞ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y in Metric.ball x 2, ENNReal.ofReal ((K * ‖x - y‖ ^ (1 - s)) ^ q) /
        edist x y ^ (d : ℝ) ∂volume ≤ C_near := by
  have hs_fin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (1 - s) * q - d := by
    rw [finrank_euclideanSpace_fin]; linarith [mul_pos (sub_pos.2 hs1) hq]
  let C_near : ℝ≥0∞ := ENNReal.ofReal (K ^ q) * ENNReal.ofReal
    ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) * volume.real (Metric.ball
      (0 : EuclideanSpace ℝ (Fin d)) 1) * ((2 : ℝ) ^ ((Module.finrank ℝ (EuclideanSpace ℝ
      (Fin d)) : ℝ) + ((1 - s) * q - d)) / ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) +
      ((1 - s) * q - d))))
  refine ⟨C_near, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
  calc ∫⁻ y in Metric.ball x 2, ENNReal.ofReal ((K * ‖x - y‖ ^ (1 - s)) ^ q) /
        edist x y ^ (d : ℝ) ∂volume
      ≤ ∫⁻ y in Metric.closedBall x 2, ENNReal.ofReal (K ^ q) *
          ‖x - y‖ₑ ^ ((1 - s) * q - d) ∂volume := by
        refine lintegral_mono' (Measure.restrict_mono ball_subset_closedBall le_rfl) fun y ↦ ?_
        by_cases hxy : x = y
        · subst hxy
          simp [Real.zero_rpow (sub_pos.2 hs1).ne', Real.zero_rpow hq.ne']
        · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
          have hreal : (K * ‖x - y‖ ^ (1 - s)) ^ q / ‖x - y‖ ^ (d : ℝ) =
              K ^ q * ‖x - y‖ ^ ((1 - s) * q - d) := by
            rw [Real.mul_rpow hK (Real.rpow_nonneg hnorm_pos.le _), ← Real.rpow_mul hnorm_pos.le,
              mul_div_assoc, ← Real.rpow_sub hnorm_pos]
          have hle : ENNReal.ofReal ((K * ‖x - y‖ ^ (1 - s)) ^ q) / edist x y ^ (d : ℝ) =
              ENNReal.ofReal (K ^ q) * ‖x - y‖ₑ ^ ((1 - s) * q - d) := by
            rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm_pos,
              ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hnorm_pos _), hreal,
              ENNReal.ofReal_mul (Real.rpow_nonneg hK _)]
            congr 1
            exact (ENNReal.ofReal_rpow_of_pos hnorm_pos).symm
          exact le_of_eq hle
    _ = C_near := by
        have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ₑ ^ ((1 - s) * q - d) :=
          (measurable_const.sub measurable_id).eNorm.pow_const _
        rw [lintegral_const_mul _ hm,
          TauCeti.setLIntegral_closedBall_enorm_sub_rpow hs_fin (by norm_num : (0 : ℝ) ≤ 2) x]

private lemma far_rpow_compl_bound {d : ℕ} (hd : 0 < d) {s q : ℝ} (hs0 : 0 < s) (hq : 0 < q)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C_far : ℝ≥0∞, C_far < ∞ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y in (Metric.closedBall x 1)ᶜ, ENNReal.ofReal ((2 * M * ‖x - y‖ ^ (-s)) ^ q) /
        edist x y ^ (d : ℝ) ∂volume ≤ C_far := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, hd⟩) h0
      simp at this⟩⟩
  have hlt_fin : -s * q - (d : ℝ) < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith [mul_pos hs0 hq]
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-s * q - (d : ℝ)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin d))
      (mu := volume) zero_lt_one).2 hlt_fin
  let I₀ : ℝ≥0∞ := ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
    ENNReal.ofReal (‖z‖ ^ (-s * q - (d : ℝ))) ∂volume
  have hI₀_lt : I₀ < ∞ := by
    dsimp only [I₀]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]
    exact ENNReal.ofReal_lt_top
  refine ⟨ENNReal.ofReal ((2 * M) ^ q) * I₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₀_lt, fun x ↦ ?_⟩
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) x
  have hemb := (MeasurableEquiv.addRight x).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ z + x) ⁻¹' (Metric.closedBall x 1)ᶜ =
      (Metric.closedBall 0 1)ᶜ := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  have hshift : ∫⁻ y in (Metric.closedBall x 1)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-s * q - (d : ℝ)))
      ∂volume = I₀ := by
    rw [← hpres.setLIntegral_comp_preimage_emb hemb _ (Metric.closedBall x 1)ᶜ, hpre]
    refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z _ ↦ ?_
    simp [norm_neg]
  refine le_of_eq ?_
  calc ∫⁻ y in (Metric.closedBall x 1)ᶜ,
          ENNReal.ofReal ((2 * M * ‖x - y‖ ^ (-s)) ^ q) / edist x y ^ (d : ℝ) ∂volume
      = ∫⁻ y in (Metric.closedBall x 1)ᶜ, ENNReal.ofReal ((2 * M) ^ q) *
          ENNReal.ofReal (‖x - y‖ ^ (-s * q - (d : ℝ))) ∂volume := by
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun y hy ↦ ?_
        have hnorm_pos : 0 < ‖x - y‖ := by
          have h1 : 1 < dist y x := by simpa [Metric.mem_closedBall, not_le] using hy
          rw [dist_comm, dist_eq_norm] at h1; exact zero_lt_one.trans h1
        have hreal : (2 * M * ‖x - y‖ ^ (-s)) ^ q / ‖x - y‖ ^ (d : ℝ) =
            (2 * M) ^ q * ‖x - y‖ ^ (-s * q - (d : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hnorm_pos.le _),
            ← Real.rpow_mul hnorm_pos.le, mul_div_assoc, ← Real.rpow_sub hnorm_pos, neg_mul]
        rw [eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm_pos,
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hnorm_pos _), hreal,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    _ = ENNReal.ofReal ((2 * M) ^ q) *
          ∫⁻ y in (Metric.closedBall x 1)ᶜ,
            ENNReal.ofReal (‖x - y‖ ^ (-s * q - (d : ℝ))) ∂volume :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const _))
    _ = ENNReal.ofReal ((2 * M) ^ q) * I₀ := by rw [hshift]

/-- **Compactly supported Lipschitz functions belong to `W^{s, G}(Ω)`**: for `0 < d`,
`0 < s < 1`, uniform scaling `(0 < ℓ ≤ m)`, and `(ℬ_f)`, every compactly supported Lipschitz
function lies in `FractionalMusielakSobolev d s G Ω`. -/
theorem memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport {d : ℕ} (hd : 0 < d)
    {s ℓ m C₁ C₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlip : LipschitzWith K f) (hsupp : HasCompactSupport f) :
    MemFractionalMusielakSobolev d s G Ω f := by
  refine MemFractionalMusielakSobolev.mono_set (subset_univ Ω) ⟨?_, ?_⟩
  · exact memGenMusielakOrlicz_diagTrace_of_bounded_of_hasCompactSupport hG hsc hb
      hlip.continuous.aestronglyMeasurable hsupp (hsupp.exists_bound_of_continuous hlip.continuous)
  · obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hlip.continuous
    have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
    have hf_zero : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → f x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hR htx)
    have hae_meas : AEStronglyMeasurable (fracDiffQuot s f) (fracGagliardoMeasure d Set.univ) :=
      aestronglyMeasurable_fracDiffQuot s hlip.continuous.aestronglyMeasurable
    refine MemGenMusielakOrlicz.of_genMusielakModular_lt_top hG hae_meas ?_
    rw [← fracGagliardoModular_def, fracGagliardoModular_eq_setLIntegral hd,
      Set.univ_prod_univ, setLIntegral_univ]
    let bound_q (q : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
      ENNReal.ofReal (‖fracDiffQuot s f p‖ ^ q) / edist p.1 p.2 ^ (d : ℝ)
    have hbound_meas : ∀ q : ℝ, Measurable (bound_q q) := fun q ↦ by
      have hfm : Measurable (fracDiffQuot s f) :=
        ((hlip.continuous.comp continuous_fst).sub
          (hlip.continuous.comp continuous_snd)).measurable.div
          (((continuous_fst.sub continuous_snd).norm.measurable).pow_const s)
      exact (ENNReal.measurable_ofReal.comp (hfm.norm.pow_const q)).div
        ((continuous_fst.edist continuous_snd).measurable.pow_const (d : ℝ))
    have hbound_unif : ∀ q : ℝ, 0 < q →
        ∃ C_q : ℝ≥0∞, C_q < ∞ ∧ ∀ x : EuclideanSpace ℝ (Fin d),
          ∫⁻ y, bound_q q (x, y) ∂volume ≤ C_q := fun q hq ↦ by
      obtain ⟨C_near, hC_near_lt, hC_near⟩ := near_rpow_ball_bound (d := d) hs1 hq K.coe_nonneg
      obtain ⟨C_far, hC_far_lt, hC_far⟩ := far_rpow_compl_bound hd hs0 hq hM_nn
      refine ⟨C_near + C_far, ENNReal.add_lt_top.2 ⟨hC_near_lt, hC_far_lt⟩, fun x ↦ ?_⟩
      let nearFn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
        ENNReal.ofReal (((K : ℝ) * ‖x - y‖ ^ (1 - s)) ^ q) / edist x y ^ (d : ℝ)
      let farFn : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
        ENNReal.ofReal ((2 * M * ‖x - y‖ ^ (-s)) ^ q) / edist x y ^ (d : ℝ)
      have hnear_meas : Measurable nearFn :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.mul
          ((continuous_norm.measurable.comp (measurable_const.sub measurable_id)).pow_const
            (1 - s))).pow_const q)).div
          ((measurable_const.edist measurable_id).pow_const (d : ℝ))
      have hcov : ∀ y : EuclideanSpace ℝ (Fin d),
          bound_q q (x, y) ≤ (Metric.ball x 2).indicator nearFn y +
            (Metric.closedBall x 1)ᶜ.indicator farFn y := fun y ↦ by
        rcases eq_or_ne x y with rfl | hxy
        · simp [bound_q, fracDiffQuot_def, Real.zero_rpow hq.ne']
        · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
          have hdq_near : ‖fracDiffQuot s f (x, y)‖ ≤ (K : ℝ) * ‖x - y‖ ^ (1 - s) := by
            rw [fracDiffQuot_def, norm_div,
              Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _)]
            calc ‖f x - f y‖ / ‖x - y‖ ^ s
                ≤ ((K : ℝ) * ‖x - y‖) / ‖x - y‖ ^ s := div_le_div_of_nonneg_right
                  (by simpa only [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x y)
                  (Real.rpow_nonneg hnorm_pos.le _)
              _ = (K : ℝ) * ‖x - y‖ ^ (1 - s) := by
                  rw [mul_div_assoc, Real.rpow_sub hnorm_pos, Real.rpow_one]
          have hdq_far : ‖fracDiffQuot s f (x, y)‖ ≤ 2 * M * ‖x - y‖ ^ (-s) := by
            rw [fracDiffQuot_def, norm_div, Real.norm_of_nonneg (Real.rpow_nonneg
              hnorm_pos.le _), Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hnorm_pos.le _)
            calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (hM x) (hM y)
              _ = 2 * M := (two_mul M).symm
          by_cases hy2 : y ∈ Metric.ball x 2
          · refine le_add_of_le_of_nonneg ?_ zero_le
            rw [indicator_of_mem hy2]
            exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) hdq_near hq.le)) _
          · have hy1 : y ∈ (Metric.closedBall x 1)ᶜ := by
              intro hmem; apply hy2
              rw [Metric.mem_ball]; exact (Metric.mem_closedBall.1 hmem).trans_lt one_lt_two
            refine le_add_of_nonneg_of_le zero_le ?_
            rw [indicator_of_mem hy1]
            exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (norm_nonneg _) hdq_far hq.le)) _
      calc ∫⁻ y, bound_q q (x, y) ∂volume
          ≤ ∫⁻ y, (Metric.ball x 2).indicator nearFn y +
              (Metric.closedBall x 1)ᶜ.indicator farFn y ∂volume := lintegral_mono hcov
        _ = ∫⁻ y in Metric.ball x 2, nearFn y ∂volume +
              ∫⁻ y in (Metric.closedBall x 1)ᶜ, farFn y ∂volume := by
            rw [lintegral_add_left (hnear_meas.indicator measurableSet_ball),
              lintegral_indicator measurableSet_ball,
              lintegral_indicator isClosed_closedBall.measurableSet.compl]
        _ ≤ C_near + C_far := add_le_add (hC_near x) (hC_far x)
    obtain ⟨C_ℓ, hC_ℓ_lt, hC_ℓ⟩ := hbound_unif ℓ hℓ
    obtain ⟨C_m, hC_m_lt, hC_m⟩ := hbound_unif m (hℓ.trans_le hℓm)
    let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal C₂ * (bound_q ℓ p + bound_q m p)
    have hΨ_meas : Measurable Ψ := ((hbound_meas ℓ).add (hbound_meas m)).const_mul _
    have hΨ_symm : ∀ x y : EuclideanSpace ℝ (Fin d), Ψ (y, x) = Ψ (x, y) := fun x y ↦ by
      have hdq : |fracDiffQuot s f (y, x)| = |fracDiffQuot s f (x, y)| := by
        simp [fracDiffQuot_def, abs_div, abs_sub_comm, norm_sub_rev]
      simp [Ψ, bound_q, Real.norm_eq_abs, hdq, edist_comm]
    let F_sub : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.univ).indicator Ψ
    have hF_meas : Measurable F_sub :=
      hΨ_meas.indicator (measurableSet_ball.prod MeasurableSet.univ)
    have hG_le_Ψ : ∀ x y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (G x y ‖fracDiffQuot s f (x, y)‖) / edist x y ^ (d : ℝ) ≤ Ψ (x, y) :=
      fun x y ↦ by
        have hs := (hsc.sandwich_of_unitBounds hG hb (mem_univ (x, y))
          ‖fracDiffQuot s f (x, y)‖).2
        simp only [uncurryTwoPoint_apply, Real.norm_eq_abs, abs_abs] at hs
        have hC₂_nn : 0 ≤ C₂ := (hb.1.trans_le hb.2.1).le
        have hsim_le : simonenkoUpper ℓ m ‖fracDiffQuot s f (x, y)‖ ≤
            ‖fracDiffQuot s f (x, y)‖ ^ ℓ + ‖fracDiffQuot s f (x, y)‖ ^ m := by
          rw [simonenkoUpper_def]
          exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
            (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
        have hG_le : ENNReal.ofReal (G x y ‖fracDiffQuot s f (x, y)‖) ≤
            ENNReal.ofReal C₂ * (ENNReal.ofReal (‖fracDiffQuot s f (x, y)‖ ^ ℓ) +
              ENNReal.ofReal (‖fracDiffQuot s f (x, y)‖ ^ m)) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _),
            ← ENNReal.ofReal_mul hC₂_nn, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal
            (hs.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hsim_le)
              hC₂_nn))
        refine (ENNReal.div_le_div_right hG_le _).trans ?_
        simp only [Ψ, bound_q, mul_add, ENNReal.add_div, mul_div_assoc]
        exact le_rfl
    have hpt_le : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s f p‖) / edist p.1 p.2 ^ (d : ℝ) ≤
          F_sub p + F_sub (p.2, p.1) := fun ⟨x, y⟩ ↦ by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
      · refine le_add_of_le_of_nonneg ?_ zero_le
        dsimp only [F_sub]
        rw [indicator_of_mem (⟨hx, mem_univ y⟩ :
          (x, y) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.univ)]
        exact hG_le_Ψ x y
      · by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
        · refine le_add_of_nonneg_of_le zero_le ?_
          dsimp only [F_sub]
          rw [indicator_of_mem (⟨hy, mem_univ x⟩ :
            (y, x) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.univ), hΨ_symm]
          exact hG_le_Ψ x y
        · have hx0 : f x = 0 := hf_zero x hx
          have hy0 : f y = 0 := hf_zero y hy
          have hdq0 : fracDiffQuot s f (x, y) = 0 := by simp [fracDiffQuot_def, hx0, hy0]
          rw [hdq0, norm_zero, (hG.isNFunction (x, y)).map_zero, ENNReal.ofReal_zero,
            ENNReal.zero_div]
          exact zero_le
    have hF_swap : ∫⁻ p, F_sub (p.2, p.1) ∂(volume.prod volume) =
        ∫⁻ p, F_sub p ∂(volume.prod volume) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).lintegral_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding F_sub
    have hF_lt : ∫⁻ p, F_sub p ∂(volume.prod volume) < ∞ := by
      rw [lintegral_prod _ hF_meas.aemeasurable]
      let C_tot : ℝ≥0∞ := ENNReal.ofReal C₂ * (C_ℓ + C_m)
      have hC_tot_lt : C_tot < ∞ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hC_ℓ_lt, hC_m_lt⟩)
      have hrow : ∀ x : EuclideanSpace ℝ (Fin d),
          ∫⁻ y, F_sub (x, y) ∂volume ≤
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ C_tot) x :=
        fun x ↦ by
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
          · rw [indicator_of_mem hx]
            have heq : (fun y ↦ F_sub (x, y)) =
                fun y ↦ ENNReal.ofReal C₂ * (bound_q ℓ (x, y) + bound_q m (x, y)) :=
              funext fun y ↦ by
                dsimp only [F_sub, Ψ]
                exact indicator_of_mem (⟨hx, mem_univ y⟩ :
                  (x, y) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.univ) _
            rw [heq]
            have hmℓ : Measurable fun y ↦ bound_q ℓ (x, y) :=
              (hbound_meas ℓ).comp (measurable_const.prodMk measurable_id)
            have hmm : Measurable fun y ↦ bound_q m (x, y) :=
              (hbound_meas m).comp (measurable_const.prodMk measurable_id)
            calc ∫⁻ y, ENNReal.ofReal C₂ * (bound_q ℓ (x, y) + bound_q m (x, y)) ∂volume
                = ENNReal.ofReal C₂ * (∫⁻ y, bound_q ℓ (x, y) ∂volume +
                    ∫⁻ y, bound_q m (x, y) ∂volume) := by
                  rw [lintegral_const_mul' (ENNReal.ofReal C₂) _ ENNReal.ofReal_ne_top,
                    lintegral_add_left hmℓ]
              _ ≤ C_tot := mul_le_mul_of_nonneg_left (add_le_add (hC_ℓ x) (hC_m x)) zero_le
          · have hzero : (fun y ↦ F_sub (x, y)) = fun _ ↦ 0 := funext fun y ↦ by
              dsimp only [F_sub]
              exact indicator_of_notMem (by simp [hx] :
                (x, y) ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.univ) _
            rw [indicator_of_notMem hx, hzero, lintegral_zero]
      calc ∫⁻ x, ∫⁻ y, F_sub (x, y) ∂volume ∂volume
          ≤ ∫⁻ x, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ C_tot) x
              ∂volume := lintegral_mono hrow
        _ = C_tot * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
            rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
        _ < ∞ := ENNReal.mul_lt_top hC_tot_lt measure_ball_lt_top
    calc ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s f p‖) / edist p.1 p.2 ^ (d : ℝ)
            ∂(volume.prod volume)
        ≤ ∫⁻ p, F_sub p + F_sub (p.2, p.1) ∂(volume.prod volume) := lintegral_mono hpt_le
      _ = ∫⁻ p, F_sub p ∂(volume.prod volume) + ∫⁻ p, F_sub (p.2, p.1) ∂(volume.prod volume) :=
          lintegral_add_left hF_meas _
      _ = 2 * ∫⁻ p, F_sub p ∂(volume.prod volume) := by rw [hF_swap, two_mul]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hF_lt

/-- **Compactly supported `C^n` (`n ≠ 0`) functions belong to `W^{s, G}(Ω)`**. -/
theorem memFractionalMusielakSobolev_of_contDiff_of_hasCompactSupport {d : ℕ} (hd : 0 < d)
    {s ℓ m C₁ C₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {n : WithTop ℕ∞} (hn : n ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f) (hsupp : HasCompactSupport f) :
    MemFractionalMusielakSobolev d s G Ω f := by
  obtain ⟨K, hlip⟩ := hf.lipschitzWith_of_hasCompactSupport hsupp hn
  exact memFractionalMusielakSobolev_of_lipschitzWith_of_hasCompactSupport hd hs0 hs1 hℓ hℓm hG
    hsc hb Ω hlip hsupp

end LipschitzMembership

/-! ### 2. Interior `L¹` precompactness and slow-growth Vitali convergence -/

section InteriorPrecompactness

private lemma simonenkoUpper_mono' {ℓ m a b : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (ha : 0 ≤ a)
    (hab : a ≤ b) : simonenkoUpper ℓ m a ≤ simonenkoUpper ℓ m b := by
  rw [simonenkoUpper_def, simonenkoUpper_def]
  exact max_le (le_max_of_le_left (Real.rpow_le_rpow ha hab hℓ.le))
    (le_max_of_le_right (Real.rpow_le_rpow ha hab (hℓ.trans_le hℓm).le))

private lemma rpow_le_one_add_simonenkoLower {ℓ m t : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (ht : 0 ≤ t) : t ^ ℓ ≤ 1 + simonenkoLower ℓ m t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (Real.rpow_le_one ht ht1 hℓ.le).trans
      (le_add_of_nonneg_right (simonenkoLower_nonneg ℓ m ht))
  · rw [simonenkoLower_of_one_le hℓm ht1.le]; exact le_add_of_nonneg_left zero_le_one

private lemma l1_precompact_diag_bound {d : ℕ} {s ℓ m C₁ C₂ : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    {R : ℝ} (hR_nn : 0 ≤ R) (u : FractionalMusielakSobolev d s G Ω) (hu : ‖u‖ ≤ R) :
    eLpNorm (u : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal ℓ) (volume.restrict Ω) ≤
      ENNReal.ofReal ((volume.real Ω + C₁⁻¹ * simonenkoUpper ℓ m R) ^ (1 / ℓ)) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  have hC₁ : 0 < C₁ := hb.1
  have hΩ_lt : volume Ω < ∞ := hbdd.measure_lt_top
  have hmod_le : genMusielakModular (diagTrace G) u (volume.restrict Ω) ≤
      ENNReal.ofReal (simonenkoUpper ℓ m R) := by
    have hi := integrable_of_memGenMusielakOrlicz hG.out.diagTrace hsc.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz u.toMusielakOrlicz)
    rw [← ofReal_musielakIntegral_eq_genMusielakModular hG.out.diagTrace hi]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmi := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓ0 hℓm
      hsc.diagTrace_univ u.toMusielakOrlicz
    exact hmi.trans (simonenkoUpper_mono' hℓ0 hℓm (norm_nonneg _)
      (u.norm_toMusielakOrlicz_le.trans hu))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖u x‖ₑ ^ ℓ ≤ 1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G x ‖u x‖) := fun x ↦ by
    have hs := (hsc.diagTrace_univ.sandwich_of_unitBounds hG.out.diagTrace hb.diagTrace_univ
      (mem_univ x) ‖u x‖).1
    rw [Real.norm_eq_abs, abs_abs] at hs
    have hpow : ‖u x‖ ^ ℓ ≤ 1 + C₁⁻¹ * diagTrace G x ‖u x‖ :=
      (rpow_le_one_add_simonenkoLower hℓ0 hℓm (norm_nonneg _)).trans
        (add_le_add_right ((le_inv_mul_iff₀ hC₁).2 (by simpa [Real.norm_eq_abs] using hs)) 1)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hℓ0.le]
    exact (ENNReal.ofReal_le_ofReal hpow).trans_eq (by
      rw [ENNReal.ofReal_add zero_le_one
          (mul_nonneg (inv_nonneg.2 hC₁.le) ((hG.out.diagTrace.isNFunction x).nonneg _)),
        ENNReal.ofReal_one, ENNReal.ofReal_mul (inv_nonneg.2 hC₁.le)])
  have hlint : ∫⁻ x in Ω, ‖u x‖ₑ ^ ℓ ∂volume ≤
      ENNReal.ofReal (volume.real Ω + C₁⁻¹ * simonenkoUpper ℓ m R) := by
    have hm1 : AEMeasurable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞))
        (volume.restrict Ω) := measurable_const.aemeasurable
    calc ∫⁻ x in Ω, ‖u x‖ₑ ^ ℓ ∂volume
        ≤ ∫⁻ x in Ω, 1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G x ‖u x‖) ∂volume :=
          lintegral_mono hpt
      _ = volume Ω +
          ENNReal.ofReal C₁⁻¹ * genMusielakModular (diagTrace G) u (volume.restrict Ω) := by
          rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne,
            setLIntegral_const, one_mul]
          rfl
      _ ≤ volume Ω + ENNReal.ofReal (C₁⁻¹ * simonenkoUpper ℓ m R) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hC₁.le)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmod_le zero_le)
      _ = ENNReal.ofReal (volume.real Ω + C₁⁻¹ * simonenkoUpper ℓ m R) := by
          rw [← ofReal_measureReal hΩ_lt.ne, ← ENNReal.ofReal_add measureReal_nonneg
            (mul_nonneg (inv_nonneg.2 hC₁.le) (simonenkoUpper_nonneg _ _ hR_nn))]
  have hp_ne0 : (ENNReal.ofReal ℓ : ℝ≥0∞) ≠ 0 := (ENNReal.ofReal_pos.2 hℓ0).ne'
  have hp_neTop : (ENNReal.ofReal ℓ : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have hbase_nn : 0 ≤ volume.real Ω + C₁⁻¹ * simonenkoUpper ℓ m R :=
    add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (inv_nonneg.2 hC₁.le) (simonenkoUpper_nonneg _ _ hR_nn))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop u.aestronglyMeasurable,
    ENNReal.toReal_ofReal hℓ0.le]
  exact (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hℓ0.le)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg hbase_nn (one_div_nonneg.2 hℓ0.le))

private lemma l1_precompact_gag_bound {d : ℕ} (hd : 0 < d) {s ℓ m C₁ C₂ : ℝ} (hs0 : 0 < s)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (R : ℝ) :
    ∃ C_gag : ℝ≥0∞, C_gag < ∞ ∧ ∀ u : FractionalMusielakSobolev d s G Ω, ‖u‖ ≤ R →
      ∫⁻ q in Ω ×ˢ Ω, ‖u q.1 - u q.2‖ₑ ^ ℓ / edist q.1 q.2 ^ ((d : ℝ) + (s / 2) * ℓ)
        ∂(volume.prod volume) ≤ C_gag := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  have hC₁ : 0 < C₁ := hb.1
  let D : ℝ := max 1 (Metric.diam Ω)
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_pos : 0 < (s / 2) * ℓ := mul_pos (half_pos hs0) hℓ0
  have hball_exp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) <
      (s / 2) * ℓ - (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let C_ball : ℝ≥0∞ := ENNReal.ofReal ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D ^ ((Module.finrank ℝ
    (EuclideanSpace ℝ (Fin d)) : ℝ) + ((s / 2) * ℓ - (d : ℝ))) / ((Module.finrank ℝ
    (EuclideanSpace ℝ (Fin d)) : ℝ) + ((s / 2) * ℓ - (d : ℝ)))))
  refine ⟨volume Ω * C_ball + ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ) * simonenkoUpper ℓ m R),
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hbdd.measure_lt_top ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩, fun u hu ↦ ?_⟩
  let fn : EuclideanSpace ℝ (Fin d) → ℝ := ⇑u
  have hg_mod : fracGagliardoModular d s G Ω fn ≤ ENNReal.ofReal (simonenkoUpper ℓ m R) := by
    have hi := integrable_of_memGenMusielakOrlicz hG.out hsc u.memGenMusielakOrlicz_fracDiffQuot
    have hof := ofReal_musielakIntegral_eq_genMusielakModular hG.out hi
    rw [fracGagliardoModular_def, ← hof, ← fracGagliardoIntegral_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsg := u.fracGagliardoIntegral_le_simonenkoUpper_seminorm hℓ0 hℓm hsc
    have hsn : fracGagliardoSeminorm d s G Ω fn ≤ R := by
      change fracGagliardoSeminorm d s G Ω u ≤ R
      rw [← u.norm_diffQuotOrlicz]; exact u.norm_diffQuotOrlicz_le.trans hu
    exact hsg.trans (simonenkoUpper_mono' hℓ0 hℓm (fracGagliardoSeminorm_nonneg d s G Ω u) hsn)
  have hpt : ∀ q ∈ Ω ×ˢ Ω,
      ‖fn q.1 - fn q.2‖ₑ ^ ℓ / edist q.1 q.2 ^ ((d : ℝ) + (s / 2) * ℓ) ≤
        ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) + ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
          (ENNReal.ofReal (G q.1 q.2 ‖fracDiffQuot s fn q‖) / edist q.1 q.2 ^ (d : ℝ)) :=
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · simp [ENNReal.zero_rpow_of_pos hℓ0]
      · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hnorm_le : ‖x - y‖ ≤ D := by
          rw [← dist_eq_norm]
          exact (Metric.dist_le_diam_of_mem hbdd hx hy).trans (le_max_right _ _)
        have hed : edist x y = ENNReal.ofReal ‖x - y‖ := by
          rw [eDist_eq_eNorm_sub, ofReal_norm]
        have hdiff_rpow : ‖fn x - fn y‖ ^ ℓ / ‖x - y‖ ^ ((d : ℝ) + (s / 2) * ℓ) =
            ‖fracDiffQuot s fn (x, y)‖ ^ ℓ * ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) := by
          have hpos_s : 0 < ‖x - y‖ ^ s := Real.rpow_pos_of_pos hnorm_pos s
          rw [fracDiffQuot_def, norm_div, Real.norm_of_nonneg hpos_s.le,
            Real.div_rpow (norm_nonneg _) hpos_s.le, ← Real.rpow_mul hnorm_pos.le,
            Real.rpow_add hnorm_pos, Real.rpow_sub hnorm_pos,
            show s * ℓ = (s / 2) * ℓ + (s / 2) * ℓ by ring, Real.rpow_add hnorm_pos]
          have h1 : ‖x - y‖ ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos _).ne'
          have h2 : ‖x - y‖ ^ ((s / 2) * ℓ) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos _).ne'
          dsimp only
          field_simp [h1, h2]
        have hpow_g : ‖fracDiffQuot s fn (x, y)‖ ^ ℓ ≤
            1 + C₁⁻¹ * G x y ‖fracDiffQuot s fn (x, y)‖ := by
          have hs := (hsc.sandwich_of_unitBounds hG.out hb (mem_univ (x, y))
            ‖fracDiffQuot s fn (x, y)‖).1
          rw [uncurryTwoPoint_apply, Real.norm_eq_abs, abs_abs] at hs
          exact (rpow_le_one_add_simonenkoLower hℓ0 hℓm (norm_nonneg _)).trans
            (add_le_add_right ((le_inv_mul_iff₀ hC₁).2 hs) 1)
        have hG_nn : 0 ≤ G x y ‖fracDiffQuot s fn (x, y)‖ := (hG.out.isNFunction (x, y)).nonneg _
        have hreal_bound : ‖fn x - fn y‖ ^ ℓ / ‖x - y‖ ^ ((d : ℝ) + (s / 2) * ℓ) ≤
            ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) + (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
              (G x y ‖fracDiffQuot s fn (x, y)‖ / ‖x - y‖ ^ (d : ℝ)) := by
          rw [hdiff_rpow]
          calc ‖fracDiffQuot s fn (x, y)‖ ^ ℓ * ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ))
              ≤ (1 + C₁⁻¹ * G x y ‖fracDiffQuot s fn (x, y)‖) *
                  ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) :=
                mul_le_mul_of_nonneg_right hpow_g (Real.rpow_nonneg hnorm_pos.le _)
            _ = ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) + (C₁⁻¹ * ‖x - y‖ ^ ((s / 2) * ℓ)) *
                  (G x y ‖fracDiffQuot s fn (x, y)‖ / ‖x - y‖ ^ (d : ℝ)) := by
                rw [add_mul, one_mul, Real.rpow_sub hnorm_pos]; ring
            _ ≤ ‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) + (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
                  (G x y ‖fracDiffQuot s fn (x, y)‖ / ‖x - y‖ ^ (d : ℝ)) := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hnorm_pos.le hnorm_le hexp_pos.le) (inv_nonneg.2 hC₁.le))
                  (div_nonneg hG_nn (Real.rpow_nonneg hnorm_pos.le _)))
        have hlhs_eq : ‖fn x - fn y‖ₑ ^ ℓ / edist x y ^ ((d : ℝ) + (s / 2) * ℓ) =
            ENNReal.ofReal (‖fn x - fn y‖ ^ ℓ / ‖x - y‖ ^ ((d : ℝ) + (s / 2) * ℓ)) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hℓ0.le, hed,
            ENNReal.ofReal_rpow_of_pos hnorm_pos,
            ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hnorm_pos _)]
        have hrhs_eq : ‖x - y‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) +
            ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
              (ENNReal.ofReal (G x y ‖fracDiffQuot s fn (x, y)‖) / edist x y ^ (d : ℝ)) =
            ENNReal.ofReal (‖x - y‖ ^ ((s / 2) * ℓ - (d : ℝ)) +
              (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
                (G x y ‖fracDiffQuot s fn (x, y)‖ / ‖x - y‖ ^ (d : ℝ))) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hnorm_pos, hed,
            ENNReal.ofReal_rpow_of_pos hnorm_pos,
            ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hnorm_pos _),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hC₁.le) (Real.rpow_nonneg hD_pos.le _)),
            ← ENNReal.ofReal_add (Real.rpow_nonneg hnorm_pos.le _) (mul_nonneg
              (mul_nonneg (inv_nonneg.2 hC₁.le) (Real.rpow_nonneg hD_pos.le _))
              (div_nonneg hG_nn (Real.rpow_nonneg hnorm_pos.le _)))]
        dsimp only
        rw [hlhs_eq, hrhs_eq]
        exact ENNReal.ofReal_le_ofReal hreal_bound
  have hterm1 : ∫⁻ q in Ω ×ˢ Ω, ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) ∂(volume.prod volume) ≤
      volume Ω * C_ball := by
    rw [← Measure.prod_restrict,
      lintegral_prod (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)))
        ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _).aemeasurable]
    have hrow : ∀ x ∈ Ω,
        ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) ∂volume ≤ C_ball := fun x hx ↦ by
      have hsub : Ω ⊆ Metric.closedBall x D := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_comm]
        exact (Metric.dist_le_diam_of_mem hbdd hx hy).trans (le_max_right _ _)
      exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans_eq
        (TauCeti.setLIntegral_closedBall_enorm_sub_rpow hball_exp hD_pos.le x)
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, ‖x - y‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) ∂volume ∂volume
        ≤ ∫⁻ _ in Ω, C_ball ∂volume := setLIntegral_mono_ae' hΩ.measurableSet
          (Eventually.of_forall hrow)
      _ = volume Ω * C_ball := by rw [setLIntegral_const, mul_comm]
  have hterm2 : ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
      ∫⁻ q in Ω ×ˢ Ω, ENNReal.ofReal (G q.1 q.2 ‖fracDiffQuot s fn q‖) /
        edist q.1 q.2 ^ (d : ℝ) ∂(volume.prod volume) ≤
      ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ) * simonenkoUpper ℓ m R) := by
    rw [← fracGagliardoModular_eq_setLIntegral hd,
      show C₁⁻¹ * D ^ ((s / 2) * ℓ) * simonenkoUpper ℓ m R =
        (C₁⁻¹ * D ^ ((s / 2) * ℓ)) * simonenkoUpper ℓ m R from rfl,
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hC₁.le) (Real.rpow_nonneg hD_pos.le _))]
    exact mul_le_mul_of_nonneg_left hg_mod zero_le
  have hm_norm : AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)))
      ((volume.prod volume).restrict (Ω ×ˢ Ω)) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _).aemeasurable
  calc ∫⁻ q in Ω ×ˢ Ω, ‖fn q.1 - fn q.2‖ₑ ^ ℓ / edist q.1 q.2 ^ ((d : ℝ) + (s / 2) * ℓ)
          ∂(volume.prod volume)
      ≤ ∫⁻ q in Ω ×ˢ Ω, ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) +
          ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
            (ENNReal.ofReal (G q.1 q.2 ‖fracDiffQuot s fn q‖) / edist q.1 q.2 ^ (d : ℝ))
          ∂(volume.prod volume) :=
        setLIntegral_mono_ae' (hΩ.measurableSet.prod hΩ.measurableSet) (Eventually.of_forall hpt)
    _ = ∫⁻ q in Ω ×ˢ Ω, ‖q.1 - q.2‖ₑ ^ ((s / 2) * ℓ - (d : ℝ)) ∂(volume.prod volume) +
          ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ)) *
            ∫⁻ q in Ω ×ˢ Ω, ENNReal.ofReal (G q.1 q.2 ‖fracDiffQuot s fn q‖) /
              edist q.1 q.2 ^ (d : ℝ) ∂(volume.prod volume) := by
        rw [lintegral_add_left' hm_norm, lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    _ ≤ volume Ω * C_ball + ENNReal.ofReal (C₁⁻¹ * D ^ ((s / 2) * ℓ) * simonenkoUpper ℓ m R) :=
        add_le_add hterm1 hterm2

/-- **Interior `L¹` precompactness in `FractionalMusielakSobolev`**: on a bounded open set
`Ω ⊆ ℝ^d`, every norm-bounded sequence in `W^{s, G}(Ω)` (`0 < s`, `1 < ℓ ≤ m`, `(ℬ_f)`)
admits a subsequence converging in `L¹(Ω)`. -/
theorem FractionalMusielakSobolev.exists_subseq_tendsto_L1 {d : ℕ} {s ℓ m C₁ C₂ : ℝ} (hs0 : 0 < s)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : ℕ → FractionalMusielakSobolev d s G Ω} (hu : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u₀ : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp u₀ 1 (volume.restrict Ω) ∧
        Tendsto (fun k ↦ eLpNorm (⇑(u (φ k)) - u₀) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hu
  have hR_nn : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  let M_lp : ℝ := (volume.real Ω + C₁⁻¹ * simonenkoUpper ℓ m R) ^ (1 / ℓ)
  have hM_lp_nn : 0 ≤ M_lp := Real.rpow_nonneg
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (inv_nonneg.2 hb.1.le)
      (simonenkoUpper_nonneg _ _ hR_nn))) _
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ ⇑(u n)
  have heLp_le : ∀ n, eLpNorm (fn n) (ENNReal.ofReal ℓ) (volume.restrict Ω) ≤
      ENNReal.ofReal M_lp := fun n ↦ l1_precompact_diag_bound hℓ hℓm hsc hb hbdd hR_nn (u n) (hR n)
  have hu_lp : ∀ n, MemLp (fn n) (ENNReal.ofReal ℓ) (volume.restrict Ω) := fun n ↦
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hℓ0)).2
      ((heLp_le n).trans_lt ENNReal.ofReal_lt_top)
  have hC_gag_ex : ∃ C_gag : ℝ, 0 ≤ C_gag ∧ ∀ n, ∫⁻ q in Ω ×ˢ Ω,
      ‖fn n q.1 - fn n q.2‖ₑ ^ ℓ / edist q.1 q.2 ^ ((d : ℝ) + (s / 2) * ℓ)
        ∂(volume.prod volume) ≤ ENNReal.ofReal C_gag := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨0, le_rfl, fun n ↦ ?_⟩
      have h0 : ∫⁻ q in Ω ×ˢ Ω,
          ‖fn n q.1 - fn n q.2‖ₑ ^ ℓ / edist q.1 q.2 ^ (((0 : ℕ) : ℝ) + (s / 2) * ℓ)
          ∂(volume.prod volume) = 0 := by
        rw [setLIntegral_congr_fun (hΩ.measurableSet.prod hΩ.measurableSet) fun q _ ↦ ?_,
          lintegral_zero]
        have hq : q.1 = q.2 := by ext i; exact Fin.elim0 i
        simp [hq, ENNReal.zero_rpow_of_pos hℓ0]
      rw [h0]; exact zero_le
    · obtain ⟨C_gag_e, hC_lt, hC_le⟩ := l1_precompact_gag_bound hd hs0 hℓ hℓm hsc hb hΩ hbdd R
      exact ⟨C_gag_e.toReal, ENNReal.toReal_nonneg, fun n ↦ by
        rw [ENNReal.ofReal_toReal hC_lt.ne]; exact hC_le (u n) (hR n)⟩
  exact exists_subseq_tendsto_L1_of_bounded_fractionalGagliardo (half_pos hs0) hℓ hΩ hbdd
    (u := fn) hu_lp ⟨M_lp, hM_lp_nn, heLp_le⟩ hC_gag_ex

/-- **Slow-growth Vitali norm convergence** without scaling or unit bounds on `A`: on a
finite-measure space `(X, μ)`, if `A ≪ B` (`EssentialSlowGrowthOn S A B`), `B` is uniformly
bounded on fixed-radius balls over `S`, `(u_n)` is modular-bounded in `B` alongside `u₀ ∈ L^B`,
and `u_n → u₀` `μ`-a.e., then `musielakLuxemburgNorm A (u_n - u₀) μ → 0`. -/
theorem tendsto_musielakLuxemburgNorm_sub_zero_of_ae_of_essentialSlowGrowthOn
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    {A B : X → ℝ → ℝ} (hA : IsGenNFunction A) (hB : IsGenNFunction B)
    (hsg : EssentialSlowGrowthOn S A B)
    (hB_bdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ x ∈ S, B x T ≤ M)
    {u : ℕ → X → ℝ} (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_int : ∀ n, Integrable (fun x ↦ B x ‖u n x‖) μ)
    (hu_bdd : ∃ M : ℝ, ∀ n, ∫ x, B x ‖u n x‖ ∂μ ≤ M)
    {u₀ : X → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ μ)
    (hu₀_int : Integrable (fun x ↦ B x ‖u₀ x‖) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    Tendsto (fun n ↦ musielakLuxemburgNorm A (fun x ↦ u n x - u₀ x) μ) atTop (𝓝 0) := by
  have hA_bdd : ∀ R : ℝ, 0 ≤ R → ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ x ∈ S, A x R ≤ M_A := fun R hR ↦ by
    obtain ⟨T₀, hT₀, hAT₀⟩ := hsg 1 zero_lt_one 1 zero_lt_one
    let t : ℝ := max R T₀
    have ht_nn : 0 ≤ t := hR.trans (le_max_left R T₀)
    obtain ⟨M, hM⟩ := hB_bdd t ht_nn
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have h1 := (hA.isNFunction x).strictMonoOn_Ici.monotoneOn hR ht_nn (le_max_left R T₀)
    have h2 := hAT₀ x hx t (by rw [abs_of_nonneg ht_nn]; exact le_max_right R T₀)
    rw [one_mul, one_mul] at h2
    exact (h1.trans (h2.trans (hM x hx))).trans (le_max_left _ _)
  obtain ⟨M_B, hM_B⟩ := hu_bdd
  let I₀ : ℝ := ∫ x, B x ‖u₀ x‖ ∂μ
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun x ↦ (hB.isNFunction x).nonneg _
  have hM_B_nn : 0 ≤ M_B := (integral_nonneg fun x ↦ (hB.isNFunction x).nonneg _).trans (hM_B 0)
  rw [Metric.tendsto_nhds]
  intro η hη
  lift η to ℝ≥0 using hη.le
  have hη_pos : 0 < η := by exact_mod_cast hη
  let r : ℝ≥0 := η / 2
  have hr_pos : 0 < r := half_pos hη_pos
  have hr_real : 0 < (r : ℝ) := hr_pos
  let K_tot : ℝ := 1 / 2 * (M_B + I₀) + 1
  have hK_tot_pos : 0 < K_tot := by positivity
  let ε : ℝ := 1 / (2 * K_tot)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨T, hT_nn, hT⟩ := hsg (2 * (r : ℝ)⁻¹) (mul_pos zero_lt_two (inv_pos.2 hr_real)) ε hε_pos
  obtain ⟨M_A, hM_A_nn, hM_A⟩ := hA_bdd (2 * T / (r : ℝ)) (div_nonneg (mul_nonneg zero_le_two hT_nn)
    hr_real.le)
  let tail : ℕ → X → ℝ := fun n x ↦ A x (‖u n x - u₀ x‖ / (r : ℝ))
  let cap : ℕ → X → ℝ := fun n x ↦ min (tail n x) M_A
  have htail_meas : ∀ n, AEStronglyMeasurable (tail n) μ := fun n ↦
    hA.aestronglyMeasurable_comp (((hu_meas n).sub hu₀_meas).norm.mul_const _)
  have hcap_meas : ∀ n, AEStronglyMeasurable (cap n) μ := fun n ↦
    (continuous_id.min continuous_const).comp_aestronglyMeasurable (htail_meas n)
  have hconv_B : ∀ n, ∀ x : X,
      B x (‖u n x - u₀ x‖ / 2) ≤ 1 / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) := fun n x ↦ by
    have hm := (hB.isNFunction x).strictMonoOn_Ici.monotoneOn
      (div_nonneg (norm_nonneg _) zero_le_two)
      (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two)
      (div_le_div_of_nonneg_right (norm_sub_le (u n x) (u₀ x)) zero_le_two)
    have hc := (hB.isNFunction x).convexOn.2 (mem_univ ‖u n x‖) (mem_univ ‖u₀ x‖)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hc
    have hm' : B x (‖u n x - u₀ x‖ / 2) ≤ B x (1 / 2 * ‖u n x‖ + 1 / 2 * ‖u₀ x‖) := by
      convert hm using 2; ring
    exact hm'.trans (hc.trans_eq (by ring))
  have hsplit : ∀ n, ∀ᵐ x ∂μ,
      tail n x ≤ cap n x + ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) := fun n ↦
    hS.mono fun x hx ↦ by
      by_cases hT_le : T ≤ ‖u n x - u₀ x‖ / 2
      · have hle := hT x hx (‖u n x - u₀ x‖ / 2)
          (by rwa [abs_of_nonneg (div_nonneg (norm_nonneg _) zero_le_two)])
        have heq : 2 * (r : ℝ)⁻¹ * (‖u n x - u₀ x‖ / 2) = ‖u n x - u₀ x‖ / (r : ℝ) := by ring
        rw [heq] at hle
        have hcap_nn : 0 ≤ cap n x := le_min ((hA.isNFunction x).nonneg _) hM_A_nn
        have htail_le : tail n x ≤ ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) :=
          hle.trans ((mul_le_mul_of_nonneg_left (hconv_B n x) hε_pos.le).trans_eq (by ring))
        linarith
      · push Not at hT_le
        have hle_M : tail n x ≤ M_A := by
          have hm := (hA.isNFunction x).strictMonoOn_Ici.monotoneOn
            (div_nonneg (norm_nonneg _) hr_real.le)
            (div_nonneg (mul_nonneg zero_le_two hT_nn) hr_real.le)
            (div_le_div_of_nonneg_right (by linarith : ‖u n x - u₀ x‖ ≤ 2 * T) hr_real.le)
          exact hm.trans (hM_A x hx)
        rw [show cap n x = tail n x from min_eq_left hle_M]
        exact le_add_of_nonneg_right (mul_nonneg (half_pos hε_pos).le
          (add_nonneg ((hB.isNFunction x).nonneg _) ((hB.isNFunction x).nonneg _)))
  have htail_int : ∀ n, Integrable (tail n) μ := fun n ↦ by
    have hdom : Integrable (fun x ↦ M_A + ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖)) μ :=
      (integrable_const M_A).add (((hu_int n).add hu₀_int).const_mul (ε / 2))
    refine hdom.mono (htail_meas n) ((hsplit n).mono fun x hx ↦ ?_)
    have hnn : 0 ≤ tail n x := (hA.isNFunction x).nonneg _
    have hdom_nn : 0 ≤ M_A + ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) :=
      add_nonneg hM_A_nn (mul_nonneg (half_pos hε_pos).le
        (add_nonneg ((hB.isNFunction x).nonneg _) ((hB.isNFunction x).nonneg _)))
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hdom_nn]
    exact hx.trans (add_le_add (min_le_right _ _) le_rfl)
  have hcap_bound : ∀ n, ∀ᵐ x ∂μ, ‖cap n x‖ ≤ M_A := fun n ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_min ((hA.isNFunction x).nonneg _) hM_A_nn)]
      exact min_le_right _ _
  have hcap_lim_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ cap n x) atTop (𝓝 0) :=
    hae.mono fun x hx ↦ by
      have h0 : Tendsto (fun n ↦ ‖u n x - u₀ x‖ / (r : ℝ)) atTop (𝓝 0) := by
        simpa [sub_self, zero_div] using ((hx.sub_const (u₀ x)).norm.div_const (r : ℝ))
      have hA0 : Tendsto (fun n ↦ tail n x) atTop (𝓝 0) := by
        have hc := ((hA.isNFunction x).continuous.tendsto 0).comp h0
        rwa [(hA.isNFunction x).map_zero] at hc
      have hcap0 := hA0.min (tendsto_const_nhds (x := M_A))
      rwa [min_eq_left hM_A_nn] at hcap0
  have hcap_lim : Tendsto (fun n ↦ ∫ x, cap n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ M_A) hcap_meas (integrable_const M_A) hcap_bound hcap_lim_ae
  have hcap_int : ∀ n, Integrable (cap n) μ := fun n ↦
    (integrable_const M_A).mono (hcap_meas n) ((hcap_bound n).mono fun x hx ↦ by
      simpa [Real.norm_of_nonneg hM_A_nn] using hx)
  have hnorm_ev : ∀ᶠ n in atTop, musielakLuxemburgNorm A (fun x ↦ u n x - u₀ x) μ ≤ (r : ℝ) := by
    filter_upwards [(Metric.tendsto_nhds.1 hcap_lim) (1 / 2) (by norm_num)] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn
    have hsplit_int : ∫ x, tail n x ∂μ ≤
        ∫ x, cap n x ∂μ + ε / 2 * (∫ x, B x ‖u n x‖ ∂μ + I₀) := by
      have hrhs_int : Integrable (fun x ↦ cap n x + ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖)) μ :=
        (hcap_int n).add (((hu_int n).add hu₀_int).const_mul (ε / 2))
      refine (integral_mono_ae (htail_int n) hrhs_int (hsplit n)).trans_eq ?_
      have h1 : ∫ x, (cap n x + ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖)) ∂μ =
          ∫ x, cap n x ∂μ + ∫ x, ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) ∂μ :=
        integral_add (hcap_int n) (((hu_int n).add hu₀_int).const_mul (ε / 2))
      have h2 : ∫ x, ε / 2 * (B x ‖u n x‖ + B x ‖u₀ x‖) ∂μ =
          ε / 2 * (∫ x, B x ‖u n x‖ ∂μ + I₀) := by
        rw [integral_const_mul, integral_add (hu_int n) hu₀_int]
      exact h1.trans (congrArg (∫ x, cap n x ∂μ + ·) h2)
    have hmod_le_one : ∫ x, tail n x ∂μ ≤ 1 := by
      have hsec : ε / 2 * (∫ x, B x ‖u n x‖ ∂μ + I₀) ≤ 1 / 2 := by
        have hsum_le : ∫ x, B x ‖u n x‖ ∂μ + I₀ ≤ 2 * K_tot := by
          dsimp only [K_tot]; linarith [hM_B n]
        calc ε / 2 * (∫ x, B x ‖u n x‖ ∂μ + I₀)
            ≤ ε / 2 * (2 * K_tot) := mul_le_mul_of_nonneg_left hsum_le (half_pos hε_pos).le
          _ = 1 / 2 := by dsimp only [ε]; field_simp [hK_tot_pos.ne']
      linarith [hn.2]
    have hl_le_one : ∫⁻ x, ENNReal.ofReal (A x (‖u n x - u₀ x‖ / (r : ℝ))) ∂μ ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (htail_int n)
        (ae_of_all _ fun x ↦ (hA.isNFunction x).nonneg _)]
      exact (ENNReal.ofReal_le_ofReal hmod_le_one).trans_eq ENNReal.ofReal_one
    have he_le := (eMusielakLuxemburgNorm_le_coe_iff hA ((hu_meas n).sub hu₀_meas) hr_pos).2
      hl_le_one
    rw [musielakLuxemburgNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq (ENNReal.coe_toReal r)
  refine hnorm_ev.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (musielakLuxemburgNorm_nonneg _ _ _)]
  have hr_lt : (r : ℝ) < (η : ℝ) := by
    dsimp only [r]; rw [NNReal.coe_div, NNReal.coe_ofNat]; exact half_lt_self hη
  exact hn.trans_lt hr_lt

/-- **Slow-growth Vitali norm convergence to `0`** without scaling or unit bounds on `A`. -/
theorem tendsto_musielakLuxemburgNorm_zero_of_ae_of_essentialSlowGrowthOn
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S)
    {A B : X → ℝ → ℝ} (hA : IsGenNFunction A) (hB : IsGenNFunction B)
    (hsg : EssentialSlowGrowthOn S A B)
    (hB_bdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ x ∈ S, B x T ≤ M)
    {u : ℕ → X → ℝ} (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu_int : ∀ n, Integrable (fun x ↦ B x ‖u n x‖) μ)
    (hu_bdd : ∃ M : ℝ, ∀ n, ∫ x, B x ‖u n x‖ ∂μ ≤ M)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ musielakLuxemburgNorm A (u n) μ) atTop (𝓝 0) := by
  have hu0_int : Integrable (fun x ↦ B x ‖(0 : X → ℝ) x‖) μ := by
    simp [fun x ↦ (hB.isNFunction x).map_zero]
  simpa [sub_zero] using tendsto_musielakLuxemburgNorm_sub_zero_of_ae_of_essentialSlowGrowthOn
    hS hA hB hsg hB_bdd hu_meas hu_int hu_bdd aestronglyMeasurable_zero hu0_int hae

end InteriorPrecompactness

/-! ### 3. Global `C¹` regularity and unconditional `(S_+)` property -/

section DensityCLMs

private def diffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))] :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity (uncurryTwoPoint a))
        (fracGagliardoMeasure d Ω) :=
  (MusielakOrliczSpace.congrEquiv
    (uncurryTwoPoint_twoPointNFunctionOfDensity a)).toLinearIsometry.toContinuousLinearMap.comp
    (FractionalMusielakSobolev.diffQuotOrliczCLM d s (twoPointNFunctionOfDensity a) Ω)

private def toOrliczDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a)))] :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity (diagTrace a)) (volume.restrict Ω) :=
  (MusielakOrliczSpace.congrEquiv
    (diagTrace_twoPointNFunctionOfDensity a)).toLinearIsometry.toContinuousLinearMap.comp
    (FractionalMusielakSobolev.toMusielakOrliczCLM d s (twoPointNFunctionOfDensity a) Ω)

private lemma coeFn_diffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    ⇑(diffQuotDensityCLM (s := s) (Ω := Ω) a u) =ᵐ[fracGagliardoMeasure d Ω]
      fracDiffQuot s u := by
  dsimp only [diffQuotDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    FractionalMusielakSobolev.diffQuotOrliczCLM_apply]
  rw [MusielakOrliczSpace.coeFn_congrEquiv]
  exact FractionalMusielakSobolev.coeFn_diffQuotOrlicz u

private lemma coeFn_toOrliczDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    ⇑(toOrliczDensityCLM (s := s) (Ω := Ω) a u) = ⇑u := by
  dsimp only [toOrliczDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    FractionalMusielakSobolev.toMusielakOrliczCLM_apply]
  rw [MusielakOrliczSpace.coeFn_congrEquiv]

private lemma congrEquiv_symm_diffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    (MusielakOrliczSpace.congrEquiv (μ := fracGagliardoMeasure d Ω) (E := ℝ)
      (uncurryTwoPoint_twoPointNFunctionOfDensity a)).symm
      (diffQuotDensityCLM (s := s) (Ω := Ω) a u) = u.diffQuotOrlicz := by
  apply MusielakOrliczSpace.ext
  refine Eventually.of_forall fun x ↦ ?_
  rw [MusielakOrliczSpace.coeFn_congrEquiv_symm]
  dsimp only [diffQuotDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    FractionalMusielakSobolev.diffQuotOrliczCLM_apply]
  rw [MusielakOrliczSpace.coeFn_congrEquiv]

private lemma congrEquiv_symm_toOrliczDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a)))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    (MusielakOrliczSpace.congrEquiv (μ := volume.restrict Ω) (E := ℝ)
      (diagTrace_twoPointNFunctionOfDensity a)).symm
      (toOrliczDensityCLM (s := s) (Ω := Ω) a u) = u.toMusielakOrlicz := by
  apply MusielakOrliczSpace.ext
  refine Eventually.of_forall fun x ↦ ?_
  rw [MusielakOrliczSpace.coeFn_congrEquiv_symm, coeFn_toOrliczDensityCLM]

end DensityCLMs

section C1AndSPlus

variable {d : ℕ} {s : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  (ha : IsGenNFunctionDensity (uncurryTwoPoint a)) {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
  (hsim : HasUniformSimonenkoBoundsOn Set.univ (uncurryTwoPoint a)
    (genNFunctionOfDensity (uncurryTwoPoint a)) ℓ m)
  {Ω : Set (EuclideanSpace ℝ (Fin d))}
  [hG : Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]

/-- Fréchet derivative functional of `fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω`:
`v ↦ ∫ p, genFlux (uncurryTwoPoint a) p (fracDiffQuot s u p) * fracDiffQuot s v p ∂μ`. -/
def fracGagliardoFDeriv
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ] ℝ :=
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  (musielakModularFDeriv ha hℓ hℓm hsim (diffQuotDensityCLM a u)).comp (diffQuotDensityCLM a)

/-- Integral formula for `fracGagliardoFDeriv`. -/
theorem fracGagliardoFDeriv_apply
    (u v : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    fracGagliardoFDeriv ha hℓ hℓm hsim u v =
      ∫ p, genFlux (uncurryTwoPoint a) p (fracDiffQuot s u p) * fracDiffQuot s v p
        ∂(fracGagliardoMeasure d Ω) := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  dsimp only [fracGagliardoFDeriv, ContinuousLinearMap.comp_apply]
  rw [musielakModularFDeriv_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_diffQuotDensityCLM a u, coeFn_diffQuotDensityCLM a v] with p hpu hpv
  rw [hpu, hpv]

@[simp, grind =] theorem fracGagliardoFDeriv_zero :
    fracGagliardoFDeriv ha hℓ hℓm hsim
      (0 : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) = 0 := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  ext v
  simp [fracGagliardoFDeriv]

/-- Norm-to-norm continuity of `fracGagliardoFDeriv`. -/
theorem continuous_fracGagliardoFDeriv :
    Continuous (fracGagliardoFDeriv ha hℓ hℓm hsim (s := s) (Ω := Ω)) := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  exact ((ContinuousLinearMap.compL ℝ
    (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
    (MusielakOrliczSpace ℝ (genNFunctionOfDensity (uncurryTwoPoint a))
      (fracGagliardoMeasure d Ω)) ℝ).flip (diffQuotDensityCLM a)).continuous.comp
    ((continuous_musielakModularFDeriv ha hℓ hℓm hsim).comp (diffQuotDensityCLM a).continuous)

private lemma fracGagliardoIntegral_eq_musielakIntegral
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    (w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w =
      musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
        (diffQuotDensityCLM a w) (fracGagliardoMeasure d Ω) := by
  rw [fracGagliardoIntegral_def, musielakIntegral_def, musielakIntegral_def,
    uncurryTwoPoint_twoPointNFunctionOfDensity]
  exact integral_congr_ae ((coeFn_diffQuotDensityCLM a w).mono fun p hp ↦ by dsimp only; rw [hp])

/-- Fréchet differentiability of `fracGagliardoIntegral` at every `u ∈ W^{s, G}(Ω)`. -/
theorem hasFDerivAt_fracGagliardoIntegral
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    HasFDerivAt
      (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w)
      (fracGagliardoFDeriv ha hℓ hℓm hsim u) u := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  have heq : (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w) =
      fun w ↦ musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
        (diffQuotDensityCLM a w) (fracGagliardoMeasure d Ω) :=
    funext fracGagliardoIntegral_eq_musielakIntegral
  rw [heq]
  exact (hasFDerivAt_musielakIntegral ha hℓ hℓm hsim (diffQuotDensityCLM a u)).comp u
    (diffQuotDensityCLM a).hasFDerivAt

include ha hℓ hℓm hsim in
/-- Global Fréchet differentiability of `fracGagliardoIntegral`. -/
theorem differentiable_fracGagliardoIntegral :
    Differentiable ℝ (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w) :=
  fun u ↦ (hasFDerivAt_fracGagliardoIntegral ha hℓ hℓm hsim u).differentiableAt

/-- Explicit Fréchet derivative formula `fderiv ℝ (fracGagliardoIntegral ...) u`. -/
theorem fderiv_fracGagliardoIntegral
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    fderiv ℝ (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w) u =
      fracGagliardoFDeriv ha hℓ hℓm hsim u :=
  (hasFDerivAt_fracGagliardoIntegral ha hℓ hℓm hsim u).fderiv

include ha hℓ hℓm hsim in
/-- **Global `C¹` smoothness of `fracGagliardoIntegral`** on `FractionalMusielakSobolev`. -/
theorem contDiff_one_fracGagliardoIntegral :
    ContDiff ℝ 1 (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_fracGagliardoIntegral ha hℓ hℓm hsim, ?_⟩
  rw [show fderiv ℝ (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w) =
      fracGagliardoFDeriv ha hℓ hℓm hsim from
    funext (fderiv_fracGagliardoIntegral ha hℓ hℓm hsim)]
  exact continuous_fracGagliardoFDeriv ha hℓ hℓm hsim

/-- Fréchet derivative functional of the diagonal Musielak modular
`w ↦ musielakIntegral (diagTrace G) w (volume.restrict Ω)`. -/
def diagModularFDeriv
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ] ℝ :=
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  (musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ (toOrliczDensityCLM a u)).comp
    (toOrliczDensityCLM a)

/-- Integral formula for `diagModularFDeriv`. -/
theorem diagModularFDeriv_apply
    (u v : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    diagModularFDeriv ha hℓ hℓm hsim u v =
      ∫ x in Ω, genFlux (diagTrace a) x (u x) * v x ∂volume := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  dsimp only [diagModularFDeriv, ContinuousLinearMap.comp_apply]
  rw [musielakModularFDeriv_apply, coeFn_toOrliczDensityCLM, coeFn_toOrliczDensityCLM]

@[simp, grind =] theorem diagModularFDeriv_zero :
    diagModularFDeriv ha hℓ hℓm hsim
      (0 : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) = 0 := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  ext v
  simp [diagModularFDeriv]

/-- Norm-to-norm continuity of `diagModularFDeriv`. -/
theorem continuous_diagModularFDeriv :
    Continuous (diagModularFDeriv ha hℓ hℓm hsim (s := s) (Ω := Ω)) := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  exact ((ContinuousLinearMap.compL ℝ
    (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
    (MusielakOrliczSpace ℝ (genNFunctionOfDensity (diagTrace a)) (volume.restrict Ω)) ℝ).flip
    (toOrliczDensityCLM a)).continuous.comp
    ((continuous_musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ).comp
      (toOrliczDensityCLM a).continuous)

/-- Fréchet derivative functional of the joint modular `jointModular` on `W^{s, G}(Ω)`. -/
def jointModularFDeriv
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ] ℝ :=
  diagModularFDeriv ha hℓ hℓm hsim u + fracGagliardoFDeriv ha hℓ hℓm hsim u

/-- Integral formula for `jointModularFDeriv`. -/
theorem jointModularFDeriv_apply
    (u v : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    jointModularFDeriv ha hℓ hℓm hsim u v =
      ∫ x in Ω, genFlux (diagTrace a) x (u x) * v x ∂volume +
        ∫ p, genFlux (uncurryTwoPoint a) p (fracDiffQuot s u p) * fracDiffQuot s v p
          ∂(fracGagliardoMeasure d Ω) := by
  rw [jointModularFDeriv, add_apply, diagModularFDeriv_apply, fracGagliardoFDeriv_apply]

@[simp, grind =] theorem jointModularFDeriv_zero :
    jointModularFDeriv ha hℓ hℓm hsim
      (0 : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) = 0 := by
  simp [jointModularFDeriv]

/-- Norm-to-norm continuity of `jointModularFDeriv`. -/
theorem continuous_jointModularFDeriv :
    Continuous (jointModularFDeriv ha hℓ hℓm hsim (s := s) (Ω := Ω)) :=
  (continuous_diagModularFDeriv ha hℓ hℓm hsim).add
    (continuous_fracGagliardoFDeriv ha hℓ hℓm hsim)

private lemma diagModular_eq_musielakIntegral
    [Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a)))]
    (w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    musielakIntegral (diagTrace (twoPointNFunctionOfDensity a)) w.toMusielakOrlicz
        (volume.restrict Ω) =
      musielakIntegral (genNFunctionOfDensity (diagTrace a))
        (toOrliczDensityCLM a w) (volume.restrict Ω) := by
  rw [musielakIntegral_def, musielakIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [congrFun (congrFun (diagTrace_twoPointNFunctionOfDensity a) x) _, coeFn_toOrliczDensityCLM]

/-- Fréchet differentiability of `jointModular` at every `u ∈ W^{s, G}(Ω)`. -/
theorem hasFDerivAt_jointModular
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    HasFDerivAt (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
        w.jointModular)
      (jointModularFDeriv ha hℓ hℓm hsim u) u := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  have heq : (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      w.jointModular) = fun w ↦
        musielakIntegral (genNFunctionOfDensity (diagTrace a))
          (toOrliczDensityCLM a w) (volume.restrict Ω) +
        fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Ω w := funext fun w ↦ by
    rw [FractionalMusielakSobolev.jointModular_def, diagModular_eq_musielakIntegral]
  rw [heq]
  exact ((hasFDerivAt_musielakIntegral ha.diagTrace hℓ hℓm hsim.diagTrace_univ
      (toOrliczDensityCLM a u)).comp u (toOrliczDensityCLM a).hasFDerivAt).add
    (hasFDerivAt_fracGagliardoIntegral ha hℓ hℓm hsim u)

include ha hℓ hℓm hsim in
/-- Global Fréchet differentiability of `jointModular`. -/
theorem differentiable_jointModular :
    Differentiable ℝ
      (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
        w.jointModular) :=
  fun u ↦ (hasFDerivAt_jointModular ha hℓ hℓm hsim u).differentiableAt

/-- Explicit Fréchet derivative formula `fderiv ℝ (jointModular) u`. -/
theorem fderiv_jointModular
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) :
    fderiv ℝ (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
        w.jointModular) u =
      jointModularFDeriv ha hℓ hℓm hsim u :=
  (hasFDerivAt_jointModular ha hℓ hℓm hsim u).fderiv

include ha hℓ hℓm hsim in
/-- **Global `C¹` smoothness of `jointModular`** on `FractionalMusielakSobolev`. -/
theorem contDiff_one_jointModular :
    ContDiff ℝ 1
      (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
        w.jointModular) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_jointModular ha hℓ hℓm hsim, ?_⟩
  rw [show fderiv ℝ (fun w : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω ↦
      w.jointModular) = jointModularFDeriv ha hℓ hℓm hsim from
    funext (fderiv_jointModular ha hℓ hℓm hsim)]
  exact continuous_jointModularFDeriv ha hℓ hℓm hsim

/-- **Unconditional `(S_+)` Gagliardo seminorm convergence**: if `u_n ⇀ u₀` weakly in
`W^{s, G}(Ω)` and `limsup_{n → ∞} J_{s, G}'(u_n)(u_n - u₀) ≤ 0`, then
`[u_n - u₀]_{s, G, Ω} → 0` (i.e., `u_n.diffQuotOrlicz → u₀.diffQuotOrlicz` strongly). -/
theorem tendsto_diffQuotOrlicz_of_weak_tendsto_of_limsup_fracGagliardoFDeriv_le_zero
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    {u₀ : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
        (u n))
      atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, fracGagliardoFDeriv ha hℓ hℓm hsim (u n) (u n - u₀) < ε) :
    Tendsto (fun n ↦ (u n).diffQuotOrlicz) atTop (𝓝 u₀.diffQuotOrlicz) := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  let e := MusielakOrliczSpace.congrEquiv (μ := fracGagliardoMeasure d Ω) (E := ℝ)
    (uncurryTwoPoint_twoPointNFunctionOfDensity a)
  have hw_e : Tendsto (fun n ↦ toWeakSpace ℝ _ (diffQuotDensityCLM a (u n))) atTop
      (𝓝 (toWeakSpace ℝ _ (diffQuotDensityCLM a u₀))) := by
    have hmap : ∀ x : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω,
        WeakSpace.map (diffQuotDensityCLM a (s := s) (Ω := Ω))
          (toWeakSpace ℝ _ x) = toWeakSpace ℝ _ (diffQuotDensityCLM a x) := fun _ ↦ rfl
    have hc := ((WeakSpace.map (diffQuotDensityCLM a (s := s) (Ω := Ω))).continuous.tendsto
      (toWeakSpace ℝ _ u₀)).comp hw
    simpa only [Function.comp_def, hmap] using hc
  have hlim_e : Tendsto (fun n ↦ diffQuotDensityCLM a (u n)) atTop (𝓝 (diffQuotDensityCLM a u₀)) :=
    tendsto_of_weak_tendsto_of_limsup_musielakModularFDeriv_le_zero ha hℓ hℓm hsim hw_e
      fun ε hε ↦ (hlim ε hε).mono fun n hn ↦ by
        simpa [fracGagliardoFDeriv, map_sub] using hn
  have he_eq : (fun n ↦ (u n).diffQuotOrlicz) = fun n ↦ e.symm (diffQuotDensityCLM a (u n)) :=
    funext fun n ↦ (congrEquiv_symm_diffQuotDensityCLM a (u n)).symm
  rw [he_eq, ← congrEquiv_symm_diffQuotDensityCLM a u₀]
  exact (e.symm.continuous.tendsto _).comp hlim_e

/-- **Unconditional `(S_+)` convergence for `jointModularFDeriv`**: on any open/measurable domain
`Ω ⊆ ℝ^d` (including `Ω = ℝ^d`), if `u_n ⇀ u₀` weakly in `W^{s, G}(Ω)` and
`limsup_{n → ∞} ρ_Ω'(u_n)(u_n - u₀) ≤ 0`, then `u_n → u₀` strongly in `W^{s, G}(Ω)`. -/
theorem tendsto_of_weak_tendsto_of_limsup_jointModularFDeriv_le_zero
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    {u₀ : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
        (u n))
      atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, jointModularFDeriv ha hℓ hℓm hsim (u n) (u n - u₀) < ε) :
    Tendsto u atTop (𝓝 u₀) := by
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (diagTrace a))) :=
    ⟨ha.diagTrace.isGenNFunction⟩
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) := ⟨ha.isGenNFunction⟩
  let Λ₀ := jointModularFDeriv ha hℓ hℓm hsim u₀
  have hΛ₀_cont : Continuous (fun w :
      WeakSpace ℝ (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω) ↦
      WeakSpace.pairing ℝ (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
        w Λ₀) :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) Λ₀
  have hΛ₀_tend : Tendsto (fun n ↦ Λ₀ (u n - u₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Λ₀ (u n)) atTop (𝓝 (Λ₀ u₀)) :=
      (hΛ₀_cont.tendsto (toWeakSpace ℝ _ u₀)).comp hw
    simpa [map_sub, sub_self] using h1.sub_const (Λ₀ u₀)
  have hdiff_lim : ∀ ε > 0, ∀ᶠ n in atTop,
      (jointModularFDeriv ha hℓ hℓm hsim (u n) - Λ₀) (u n - u₀) < ε := fun ε hε ↦ by
    filter_upwards [hlim (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 hΛ₀_tend (ε / 2) (half_pos hε)] with n hn1 hn2
    rw [Real.dist_eq, sub_zero, abs_lt] at hn2
    rw [sub_apply]
    linarith [hn2.1]
  have hdiag_nonneg : ∀ n,
      0 ≤ (musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ
          (toOrliczDensityCLM a (u n)) -
        musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ (toOrliczDensityCLM a u₀))
        (toOrliczDensityCLM a (u n) - toOrliczDensityCLM a u₀) := fun n ↦
    musielakModularFDeriv_sub_apply_sub_nonneg ha.diagTrace hℓ hℓm hsim.diagTrace_univ _ _
  have hgag_nonneg : ∀ n,
      0 ≤ (musielakModularFDeriv ha hℓ hℓm hsim (diffQuotDensityCLM a (u n)) -
        musielakModularFDeriv ha hℓ hℓm hsim (diffQuotDensityCLM a u₀))
        (diffQuotDensityCLM a (u n) - diffQuotDensityCLM a u₀) := fun n ↦
    musielakModularFDeriv_sub_apply_sub_nonneg ha hℓ hℓm hsim _ _
  have hsum_eq : ∀ n,
      (jointModularFDeriv ha hℓ hℓm hsim (u n) - Λ₀) (u n - u₀) =
        (musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ
          (toOrliczDensityCLM a (u n)) -
          musielakModularFDeriv ha.diagTrace hℓ hℓm hsim.diagTrace_univ
          (toOrliczDensityCLM a u₀))
          (toOrliczDensityCLM a (u n) - toOrliczDensityCLM a u₀) +
        (musielakModularFDeriv ha hℓ hℓm hsim (diffQuotDensityCLM a (u n)) -
          musielakModularFDeriv ha hℓ hℓm hsim (diffQuotDensityCLM a u₀))
          (diffQuotDensityCLM a (u n) - diffQuotDensityCLM a u₀) := fun n ↦ by
    simp only [Λ₀, jointModularFDeriv, diagModularFDeriv, fracGagliardoFDeriv,
      sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    ring
  have hdiag_e : Tendsto (fun n ↦ toOrliczDensityCLM a (u n)) atTop
      (𝓝 (toOrliczDensityCLM a u₀)) :=
    tendsto_of_limsup_musielakModularFDeriv_sub_le_zero ha.diagTrace hℓ hℓm hsim.diagTrace_univ
      fun ε hε ↦ (hdiff_lim ε hε).mono fun n hn ↦ by
        rw [hsum_eq n] at hn; linarith [hgag_nonneg n]
  have hgag_e : Tendsto (fun n ↦ diffQuotDensityCLM a (u n)) atTop
      (𝓝 (diffQuotDensityCLM a u₀)) :=
    tendsto_of_limsup_musielakModularFDeriv_sub_le_zero ha hℓ hℓm hsim
      fun ε hε ↦ (hdiff_lim ε hε).mono fun n hn ↦ by
        rw [hsum_eq n] at hn; linarith [hdiag_nonneg n]
  let e_diag := MusielakOrliczSpace.congrEquiv (μ := volume.restrict Ω) (E := ℝ)
    (diagTrace_twoPointNFunctionOfDensity a)
  let e_gag := MusielakOrliczSpace.congrEquiv (μ := fracGagliardoMeasure d Ω) (E := ℝ)
    (uncurryTwoPoint_twoPointNFunctionOfDensity a)
  have hdiag_lim : Tendsto (fun n ↦ (u n).toMusielakOrlicz) atTop (𝓝 u₀.toMusielakOrlicz) := by
    have he_eq : (fun n ↦ (u n).toMusielakOrlicz) =
        fun n ↦ e_diag.symm (toOrliczDensityCLM a (u n)) :=
      funext fun n ↦ (congrEquiv_symm_toOrliczDensityCLM a (u n)).symm
    rw [he_eq, ← congrEquiv_symm_toOrliczDensityCLM a u₀]
    exact (e_diag.symm.continuous.tendsto _).comp hdiag_e
  have hgag_lim : Tendsto (fun n ↦ (u n).diffQuotOrlicz) atTop (𝓝 u₀.diffQuotOrlicz) := by
    have he_eq : (fun n ↦ (u n).diffQuotOrlicz) =
        fun n ↦ e_gag.symm (diffQuotDensityCLM a (u n)) :=
      funext fun n ↦ (congrEquiv_symm_diffQuotDensityCLM a (u n)).symm
    rw [he_eq, ← congrEquiv_symm_diffQuotDensityCLM a u₀]
    exact (e_gag.symm.continuous.tendsto _).comp hgag_e
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun n ↦ ‖u n - u₀‖) =
      fun n ↦ ‖(u n).toMusielakOrlicz - u₀.toMusielakOrlicz‖ +
        ‖(u n).diffQuotOrlicz - u₀.diffQuotOrlicz‖ := funext fun n ↦ by
    rw [FractionalMusielakSobolev.norm_def, FractionalMusielakSobolev.toMusielakOrlicz_sub,
      FractionalMusielakSobolev.diffQuotOrlicz_sub]
  rw [hnorm_eq]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hdiag_lim).add
    (tendsto_iff_norm_sub_tendsto_zero.1 hgag_lim)

/-- **Strong convergence from weak convergence, `L^{\widehat{G}_x}` convergence, and `(S_+)` on
the Gagliardo derivative**. -/
theorem tendsto_of_weak_tendsto_of_limsup_fracGagliardoFDeriv_le_zero_of_tendsto_toMusielakOrlicz
    {u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    {u₀ : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω}
    (hw : Tendsto
      (fun n ↦ toWeakSpace ℝ (FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω)
        (u n))
      atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hto : Tendsto (fun n ↦ (u n).toMusielakOrlicz) atTop (𝓝 u₀.toMusielakOrlicz))
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, fracGagliardoFDeriv ha hℓ hℓm hsim (u n) (u n - u₀) < ε) :
    Tendsto u atTop (𝓝 u₀) := by
  have hgag := tendsto_diffQuotOrlicz_of_weak_tendsto_of_limsup_fracGagliardoFDeriv_le_zero
    ha hℓ hℓm hsim hw hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun n ↦ ‖u n - u₀‖) =
      fun n ↦ ‖(u n).toMusielakOrlicz - u₀.toMusielakOrlicz‖ +
        ‖(u n).diffQuotOrlicz - u₀.diffQuotOrlicz‖ := funext fun n ↦ by
    rw [FractionalMusielakSobolev.norm_def, FractionalMusielakSobolev.toMusielakOrlicz_sub,
      FractionalMusielakSobolev.diffQuotOrlicz_sub]
  rw [hnorm_eq]
  simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hto).add
    (tendsto_iff_norm_sub_tendsto_zero.1 hgag)

end C1AndSPlus

end
end
end MeasureTheory
