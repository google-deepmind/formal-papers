/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession

import PaperLib.Analysis.NormedSpace.EuclideanDual
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Legendre–Fenchel Conjugates of Norm Powers and Dual-Norm Envelopes

On any real normed vector space `E` paired with `StrongDual ℝ E` via `(topDualPairing ℝ E).flip`,
translated radial penalties `v ↦ lam * ‖v - d‖ ^ p` (`0 ≤ lam`, `p.HolderConjugate q`) conjugate to
`φ ↦ φ d + dualNormPerspective q lam φ`, where `dualNormPerspective` is the extended-real
perspective of `ψ ↦ normConjCoeff q * ‖ψ‖ ^ q` with `normConjCoeff q = (q - 1) ^ (q - 1) / q ^ q`.
As `q → +∞`, `dualNormPerspective q lam` converges pointwise to `erealIndicator {ψ | ‖ψ‖ ≤ lam}`,
matching the conjugate of `v ↦ lam * ‖v - d‖`, while minimizing `dualNormPerspective q lam φ +
lam * ε ^ p` over `0 ≤ lam` recovers `ε * ‖φ‖` at `dualNormOptLambda q ε φ` and `conjRatioBound`
controls quantitative `q → 1⁺` perturbations.

## Main declarations

* **Coefficient & perspective**: `TauCeti.normConjCoeff`, `TauCeti.dualNormPerspective`,
  `TauCeti.dualNormPerspective_eq_erealPerspective`, `TauCeti.tendsto_dualNormPerspective_atTop`.
* **Conjugates & Hilbert specializations**: `TauCeti.fenchelConjugate_mul_norm_sub_rpow`,
  `TauCeti.fenchelConjugate_mul_norm_sub`, `TauCeti.fenchelConjugate_erealIndicator_closedBall`,
  `TauCeti.fenchelConjugate_innerₗ_mul_norm_sub_rpow`,
  `TauCeti.fenchelConjugate_innerₗ_mul_norm_sub`,
  `TauCeti.fenchelConjugate_innerₗ_erealIndicator_closedBall`.
* **Dual-norm envelope & conjugate ratio**: `TauCeti.le_dualNormPerspective_add_mul_rpow`,
  `TauCeti.dualNormOptLambda`, `TauCeti.dualNormPerspective_dualNormOptLambda_add`,
  `TauCeti.isLeast_dualNormPerspective_add_mul_rpow`,
  `TauCeti.iInf_dualNormPerspective_add_mul_rpow`, `TauCeti.conjRatioFun`,
  `TauCeti.conjRatioBound`, `TauCeti.isGreatest_conjRatioFun_uIcc`,
  `TauCeti.isGreatest_conjRatioFun_Icc`, `TauCeti.conjRatioBound_sub_one_le_sqrt`.
* **Witnesses**: `TauCeti.fenchelConjugate_real_quadratic_witness`,
  `TauCeti.fenchelConjugate_euclidean_closedBall_witness`,
  `TauCeti.conjRatioBound_five_and_Icc_empty`.

## References

* Irina Wang, Cole Becker, Bart Van Parys, Bartolomeo Stellato, *Mean Robust Optimization*,
  arXiv:2207.10820 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Real Set Topology

namespace TauCeti

/-! ### Conjugate exponent coefficient -/

section NormConjCoeff

/-- The conjugate exponent coefficient `φ(q) = (q - 1) ^ (q - 1) / q ^ q`. -/
def normConjCoeff (q : ℝ) : ℝ := (q - 1) ^ (q - 1) / q ^ q

/-- The defining formula of `normConjCoeff`. -/
theorem normConjCoeff_def (q : ℝ) : normConjCoeff q = (q - 1) ^ (q - 1) / q ^ q := (rfl)

/-- For `1 < q`, `normConjCoeff q` is strictly positive. -/
theorem normConjCoeff_pos {q : ℝ} (hq : 1 < q) : 0 < normConjCoeff q :=
  div_pos (rpow_pos_of_pos (sub_pos.2 hq) _) (rpow_pos_of_pos (zero_lt_one.trans hq) _)

/-- For `1 < q`, `normConjCoeff q` is nonnegative. -/
theorem normConjCoeff_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ normConjCoeff q := (normConjCoeff_pos hq).le

/-- At `q = 2`, `normConjCoeff 2 = 1 / 4`. -/
@[simp] theorem normConjCoeff_two : normConjCoeff 2 = 1 / 4 := by rw [normConjCoeff_def]; norm_num

/-- For `1 < q`, `(q - 1) * normConjCoeff q = ((q - 1) / q) ^ q`. -/
theorem sub_one_mul_normConjCoeff {q : ℝ} (hq : 1 < q) :
    (q - 1) * normConjCoeff q = ((q - 1) / q) ^ q := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  rw [normConjCoeff_def, ← mul_div_assoc, div_rpow hq1.le (zero_lt_one.trans hq).le]
  congr 1; nth_rw 1 [← rpow_one (q - 1)]; rw [← rpow_add hq1]; ring_nf

/-- When `p` and `q` are Hölder conjugate (`p⁻¹ + q⁻¹ = 1`), `normConjCoeff q = p ^ (1 - q) / q`. -/
theorem normConjCoeff_eq_rpow_div {p q : ℝ} (hpq : p.HolderConjugate q) :
    normConjCoeff q = p ^ (1 - q) / q := by
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq0 : 0 < q := hpq.symm.pos
  rw [normConjCoeff_def, hpq.symm.conjugate_eq, div_rpow hq0.le hq1.le,
    show 1 - q = -(q - 1) by ring, rpow_neg hq0.le, rpow_neg hq1.le, inv_div_inv, div_div]
  congr 1; nth_rw 2 [show q = q - 1 + 1 by ring]; rw [rpow_add hq0, rpow_one]

/-- Right-hand limit `lim_{q → 1⁺} normConjCoeff q = 1`. -/
theorem tendsto_normConjCoeff_nhdsGT_one : Tendsto normConjCoeff (𝓝[>] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun q : ℝ ↦ q - 1) 1 := continuousAt_id.sub continuousAt_const
  have hsub0 : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0 ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q) using sub_pos.2 hq
  have hnum_exp : Tendsto (fun x : ℝ ↦ exp (log x * x)) (𝓝[>] 0) (𝓝 1) := by
    have hlog := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simp only [rpow_one] at hlog
    simpa only [Function.comp_def, exp_zero] using continuous_exp.continuousAt.tendsto.comp hlog
  have hnum : Tendsto (fun q : ℝ ↦ (q - 1) ^ (q - 1)) (𝓝[>] 1) (𝓝 1) :=
    (hnum_exp.congr' <| eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦
      (rpow_def_of_pos hx x).symm).comp hsub
  have hden_cont : ContinuousAt (fun q : ℝ ↦ q ^ q) 1 :=
    continuousAt_id.rpow continuousAt_id (.inl one_ne_zero)
  have hden : Tendsto (fun q : ℝ ↦ q ^ q) (𝓝[>] 1) (𝓝 1) := by
    simpa using hden_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun q : ℝ ↦ (q - 1) ^ (q - 1) / q ^ q) (𝓝[>] 1) (𝓝 (1 / 1)) :=
    hnum.div hden one_ne_zero
  simpa only [div_one, ← normConjCoeff_def] using hdiv

/-- Asymptotic limit `lim_{q → +∞} normConjCoeff q = 0`. -/
theorem tendsto_normConjCoeff_atTop : Tendsto normConjCoeff atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  rw [Real.norm_of_nonneg (normConjCoeff_nonneg hq), normConjCoeff_def]
  calc
    (q - 1) ^ (q - 1) / q ^ q ≤ q ^ (q - 1) / q ^ q :=
      div_le_div_of_nonneg_right (rpow_le_rpow hq1.le (by linarith) hq1.le)
        (rpow_pos_of_pos hq0 q).le
    _ = q⁻¹ := by rw [← rpow_sub hq0, show q - 1 - q = -1 by ring, rpow_neg_one]

end NormConjCoeff

/-! ### Extended-real dual-norm perspective penalty -/

section DualNormPerspective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended-real dual-norm perspective penalty on `StrongDual ℝ E`:
`((normConjCoeff q * lam * (‖φ‖ / lam) ^ q : ℝ) : EReal)` for `0 < lam`, `0` at `(lam, φ) = (0, 0)`,
and `⊤` otherwise. -/
def dualNormPerspective (q lam : ℝ) (φ : StrongDual ℝ E) : EReal := by
  classical
  exact if 0 < lam then ((normConjCoeff q * lam * (‖φ‖ / lam) ^ q : ℝ) : EReal)
    else if lam = 0 then (if φ = 0 then 0 else ⊤) else ⊤

/-- The defining nested-`ite` formula of `dualNormPerspective`. -/
theorem dualNormPerspective_def (q lam : ℝ) (φ : StrongDual ℝ E) :
    dualNormPerspective q lam φ =
      if 0 < lam then ((normConjCoeff q * lam * (‖φ‖ / lam) ^ q : ℝ) : EReal)
      else if lam = 0 then (@ite EReal (φ = 0) (Classical.propDecidable _) 0 ⊤) else ⊤ := (rfl)

@[simp, grind =]
theorem dualNormPerspective_of_pos (q : ℝ) {lam : ℝ} (hlam : 0 < lam) (φ : StrongDual ℝ E) :
    dualNormPerspective q lam φ = ((normConjCoeff q * lam * (‖φ‖ / lam) ^ q : ℝ) : EReal) := by
  rw [dualNormPerspective_def, ite_eq_left hlam]

@[simp, grind =]
theorem dualNormPerspective_zero_of_eq_zero (q : ℝ) {φ : StrongDual ℝ E} (hφ : φ = 0) :
    dualNormPerspective q 0 φ = 0 := by
  rw [dualNormPerspective_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl, ite_eq_left hφ]

@[simp, grind =]
theorem dualNormPerspective_zero_of_ne_zero (q : ℝ) {φ : StrongDual ℝ E} (hφ : φ ≠ 0) :
    dualNormPerspective q 0 φ = ⊤ := by
  rw [dualNormPerspective_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl, ite_eq_right hφ]

@[simp, grind =]
theorem dualNormPerspective_of_neg (q : ℝ) {lam : ℝ} (hlam : lam < 0) (φ : StrongDual ℝ E) :
    dualNormPerspective q lam φ = ⊤ := by
  rw [dualNormPerspective_def, ite_eq_right (not_lt.2 hlam.le), ite_eq_right hlam.ne]

@[simp] theorem dualNormPerspective_ne_bot (q lam : ℝ) (φ : StrongDual ℝ E) :
    dualNormPerspective q lam φ ≠ ⊥ := by
  rcases lt_trichotomy 0 lam with hpos | rfl | hneg
  · rw [dualNormPerspective_of_pos q hpos φ]; exact EReal.coe_ne_bot _
  · by_cases hφ : φ = 0
    · rw [dualNormPerspective_zero_of_eq_zero q hφ]; exact EReal.zero_ne_bot
    · rw [dualNormPerspective_zero_of_ne_zero q hφ]; exact top_ne_bot
  · rw [dualNormPerspective_of_neg q hneg φ]; exact top_ne_bot

/-- For `1 < q`, `dualNormPerspective q lam φ` is everywhere nonnegative. -/
theorem dualNormPerspective_nonneg {q : ℝ} (hq : 1 < q) (lam : ℝ) (φ : StrongDual ℝ E) :
    0 ≤ dualNormPerspective q lam φ := by
  rcases lt_trichotomy 0 lam with hpos | rfl | hneg
  · rw [dualNormPerspective_of_pos q hpos φ]
    exact EReal.coe_nonneg.2 <| mul_nonneg (mul_nonneg (normConjCoeff_nonneg hq) hpos.le)
      (rpow_nonneg (div_nonneg (norm_nonneg φ) hpos.le) q)
  · by_cases hφ : φ = 0
    · rw [dualNormPerspective_zero_of_eq_zero q hφ]
    · rw [dualNormPerspective_zero_of_ne_zero q hφ]; exact le_top
  · rw [dualNormPerspective_of_neg q hneg φ]; exact le_top

/-- For `0 < lam`, `dualNormPerspective q lam φ` agrees with `erealPerspective` of
`ψ ↦ ((normConjCoeff q * ‖ψ‖ ^ q : ℝ) : EReal)` at `(φ, lam)`. -/
theorem dualNormPerspective_eq_erealPerspective (q : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (φ : StrongDual ℝ E) :
    dualNormPerspective q lam φ =
      erealPerspective (fun ψ : StrongDual ℝ E ↦ ((normConjCoeff q * ‖ψ‖ ^ q : ℝ) : EReal))
        (φ, lam) := by
  rw [dualNormPerspective_of_pos q hlam φ, erealPerspective_of_pos _ hlam]
  simp only [← EReal.coe_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), div_eq_inv_mul]
  congr 1; ring

/-- Asymptotic `q → +∞` limit of `dualNormPerspective` to the dual-ball indicator
`erealIndicator {ψ | ‖ψ‖ ≤ lam} φ` for `0 ≤ lam` (including at `‖φ‖ = lam > 0`). -/
theorem tendsto_dualNormPerspective_atTop {lam : ℝ} (hlam : 0 ≤ lam) (φ : StrongDual ℝ E) :
    Tendsto (fun q : ℝ ↦ dualNormPerspective q lam φ) atTop
      (𝓝 (erealIndicator {ψ : StrongDual ℝ E | ‖ψ‖ ≤ lam} φ)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · by_cases hφ : φ = 0
    · subst hφ
      have hmem : (0 : StrongDual ℝ E) ∈ {ψ : StrongDual ℝ E | ‖ψ‖ ≤ 0} := by simp
      simp_rw [dualNormPerspective_zero_of_eq_zero _ rfl, erealIndicator_of_mem hmem]
      exact tendsto_const_nhds
    · have hnot : φ ∉ {ψ : StrongDual ℝ E | ‖ψ‖ ≤ 0} := not_le.2 (norm_pos_iff.2 hφ)
      simp_rw [dualNormPerspective_zero_of_ne_zero _ hφ, erealIndicator_of_notMem hnot]
      exact tendsto_const_nhds
  · simp_rw [dualNormPerspective_of_pos _ hlam_pos φ]
    by_cases hle : ‖φ‖ ≤ lam
    · rw [erealIndicator_of_mem hle, ← EReal.coe_zero]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      have hr0 : 0 ≤ ‖φ‖ / lam := div_nonneg (norm_nonneg φ) hlam_pos.le
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_normConjCoeff_atTop.mul_const lam)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hnn : 0 ≤ normConjCoeff q * lam := mul_nonneg (normConjCoeff_nonneg hq) hlam_pos.le
      rw [Real.norm_of_nonneg (mul_nonneg hnn (rpow_nonneg hr0 q))]
      exact mul_le_of_le_one_right hnn
        (rpow_le_one hr0 ((div_le_one hlam_pos).2 hle) (zero_lt_one.trans hq).le)
    · rw [erealIndicator_of_notMem hle]; push Not at hle
      set r : ℝ := ‖φ‖ / lam
      have hr_gt : 1 < r := (one_lt_div hlam_pos).2 hle
      set s : ℝ := (1 + r) / 2
      have hs_gt : 1 < s := by simp only [s]; linarith
      have hs_lt : s < r := by simp only [s]; linarith
      have h_ratio : Tendsto (fun q : ℝ ↦ (q - 1) / q * r) atTop (𝓝 r) := by
        have h1 : Tendsto (fun q : ℝ ↦ (q - 1) / q) atTop (𝓝 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds.sub tendsto_inv_atTop_zero).congr' <|
            (eventually_gt_atTop (0 : ℝ)).mono fun q hq ↦ by rw [sub_div, div_self hq.ne', one_div]
        simpa only [one_mul] using h1.mul_const r
      have h_div_atTop : Tendsto (fun q : ℝ ↦ lam * (exp (log s * q) / q)) atTop atTop := by
        have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (log s) (log_pos hs_gt)
        have hpos : ∀ᶠ q : ℝ in atTop, 0 < q ^ (1 : ℝ) * exp (-log s * q) :=
          (eventually_gt_atTop (0 : ℝ)).mono fun q hq ↦ mul_pos (rpow_pos_of_pos hq 1) (exp_pos _)
        have hinv := Tendsto.inv_tendsto_nhdsGT_zero <|
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos
        refine Tendsto.const_mul_atTop hlam_pos (hinv.congr' ?_)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with q _
        dsimp only [Pi.inv_apply]
        rw [mul_inv, rpow_one, ← exp_neg, neg_mul, neg_neg, inv_mul_eq_div]
      refine EReal.tendsto_coe_atTop.comp (tendsto_atTop_mono' atTop ?_ h_div_atTop)
      filter_upwards [eventually_gt_atTop (1 : ℝ), h_ratio.eventually (le_mem_nhds hs_lt)] with
        q hq hqs
      have hq0 : 0 < q := zero_lt_one.trans hq
      have hq1 : 0 < q - 1 := sub_pos.2 hq
      have hmul : normConjCoeff q * lam * r ^ q * (q - 1) = lam * ((q - 1) / q * r) ^ q := by
        calc
          normConjCoeff q * lam * r ^ q * (q - 1) =
              lam * ((q - 1) * normConjCoeff q * r ^ q) := by ring
          _ = lam * ((q - 1) / q * r) ^ q := by
            rw [sub_one_mul_normConjCoeff hq,
              mul_rpow (div_nonneg hq1.le hq0.le) (zero_le_one.trans hr_gt.le)]
      have h_id : normConjCoeff q * lam * r ^ q = lam / (q - 1) * ((q - 1) / q * r) ^ q := by
        calc
          normConjCoeff q * lam * r ^ q =
              normConjCoeff q * lam * r ^ q * (q - 1) / (q - 1) :=
            (mul_div_cancel_right₀ _ hq1.ne').symm
          _ = lam / (q - 1) * ((q - 1) / q * r) ^ q := by rw [hmul]; ring
      rw [h_id]
      calc
        lam * (exp (log s * q) / q) = lam / q * s ^ q := by
          rw [rpow_def_of_pos (zero_lt_one.trans hs_gt) q]; ring
        _ ≤ lam / (q - 1) * s ^ q := by gcongr; linarith
        _ ≤ lam / (q - 1) * ((q - 1) / q * r) ^ q := by gcongr

end DualNormPerspective

/-! ### Legendre–Fenchel conjugates of shifted norm powers and closed balls -/

section NormPowerConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mul_le_normConjCoeff_add_mul_rpow {p q lam u v : ℝ} (hpq : p.HolderConjugate q)
    (hlam : 0 < lam) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ≤ normConjCoeff q * lam * (v / lam) ^ q + lam * u ^ p := by
  have hp_pos : 0 < p := hpq.pos
  have hplam : 0 < p * lam := mul_pos hp_pos hlam
  set a : ℝ := (p * lam) ^ (-p⁻¹) * v
  set b : ℝ := (p * lam) ^ p⁻¹ * u
  have ha : 0 ≤ a := mul_nonneg (rpow_nonneg hplam.le _) hv
  have hb : 0 ≤ b := mul_nonneg (rpow_nonneg hplam.le _) hu
  have hab : u * v = b * a := by
    simp only [a, b]
    calc
      u * v = ((p * lam) ^ p⁻¹ * (p * lam) ^ (-p⁻¹)) * (u * v) := by
        rw [← rpow_add hplam, add_neg_cancel, rpow_zero, one_mul]
      _ = (p * lam) ^ p⁻¹ * u * ((p * lam) ^ (-p⁻¹) * v) := by ring
  have hyoung := Real.young_inequality_of_nonneg hb ha hpq
  have hbp : b ^ p / p = lam * u ^ p := by
    simp only [b]; rw [mul_rpow (rpow_nonneg hplam.le _) hu, ← rpow_mul hplam.le,
      inv_mul_cancel₀ hp_pos.ne', rpow_one, mul_assoc, mul_div_cancel_left₀ _ hp_pos.ne']
  have haq : a ^ q / q = normConjCoeff q * lam * (v / lam) ^ q := by
    simp only [a]
    have hexp : -p⁻¹ * q = 1 - q := by
      have h1 := hpq.inv_add_inv_eq_one; field_simp [hp_pos.ne', hpq.symm.pos.ne'] at h1 ⊢; linarith
    rw [mul_rpow (rpow_nonneg hplam.le _) hv, ← rpow_mul hplam.le, hexp,
      mul_rpow hp_pos.le hlam.le, normConjCoeff_eq_rpow_div hpq, div_rpow hv hlam.le]
    have hlam_pow : lam * (v ^ q / lam ^ q) = lam ^ (1 - q) * v ^ q := by
      rw [show lam * (v ^ q / lam ^ q) = (lam / lam ^ q) * v ^ q by ring,
        ← rpow_one_sub' hlam.le (by linarith [hpq.symm.lt] : 1 - q ≠ 0)]
    rw [mul_assoc (p ^ (1 - q) / q), hlam_pow]; ring
  linarith

private lemma nontrivial_of_strongDual_ne_zero {φ : StrongDual ℝ E} (hφ : φ ≠ 0) :
    Nontrivial E := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hφ (Subsingleton.elim _ _)

private lemma fenchelConjugate_shift_normed (g : E → EReal) (d : E) (φ : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip (fun v : E ↦ g (v - d)) φ =
      (φ d : EReal) + fenchelConjugate (topDualPairing ℝ E).flip g φ := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  have hreindex : (⨆ v : E, (((topDualPairing ℝ E).flip v φ : EReal) - g (v - d))) =
      ⨆ w : E, (((topDualPairing ℝ E).flip (w + d) φ : EReal) - g w) := by
    rw [← (Equiv.addRight d).iSup_comp]; simp
  have hterm (w : E) : ((topDualPairing ℝ E).flip (w + d) φ : EReal) - g w =
      (φ d : EReal) + ((φ w : EReal) - g w) := by
    change ((φ (w + d) : ℝ) : EReal) - g w = (φ d : EReal) + ((φ w : EReal) - g w)
    rw [map_add, add_comm (φ w) (φ d), EReal.coe_add, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  rw [hreindex]; simp_rw [hterm]
  change (⨆ w : E, ((φ d : EReal) + ((φ w : EReal) - g w))) =
    (φ d : EReal) + ⨆ w : E, ((φ w : EReal) - g w)
  refine le_antisymm
    (iSup_le fun w ↦ add_le_add le_rfl (le_iSup (fun u ↦ (φ u : EReal) - g u) w))
    (EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_)
  rcases eq_or_ne (⨆ u : E, ((φ u : EReal) - g u)) ⊥ with hbot | _
  · rw [hbot, EReal.add_bot] at hz; exact (not_lt_bot hz).elim
  · have hsub : ((z - φ d : ℝ) : EReal) < ⨆ u : E, ((φ u : EReal) - g u) := by
      rw [EReal.coe_sub]; exact EReal.sub_lt_of_lt_add (by simpa [add_comm] using hz)
    obtain ⟨w, hw⟩ := lt_iSup_iff.1 hsub
    have hadd := add_le_add (le_refl (φ d : EReal)) hw.le
    rw [← EReal.coe_add, add_sub_cancel] at hadd
    exact hadd.trans (le_iSup (fun u ↦ (φ d : EReal) + ((φ u : EReal) - g u)) w)

/-- **Legendre–Fenchel conjugate of a shifted norm power** `v ↦ lam * ‖v - d‖ ^ p` on any real
normed space `E` (valid unconditionally without `[Nontrivial E]` or finite-dimensionality): for
Hölder conjugate exponents `p` and `q` and `0 ≤ lam`, the conjugate at `φ : StrongDual ℝ E` equals
`(φ d : EReal) + dualNormPerspective q lam φ`. -/
theorem fenchelConjugate_mul_norm_sub_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    (hlam : 0 ≤ lam) (d : E) (φ : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip
        (fun v : E ↦ ((lam * ‖v - d‖ ^ p : ℝ) : EReal)) φ =
      (φ d : EReal) + dualNormPerspective q lam φ := by
  rw [fenchelConjugate_shift_normed (fun w : E ↦ ((lam * ‖w‖ ^ p : ℝ) : EReal)) d φ]; congr 1
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · by_cases hφ : φ = 0
    · subst hφ; rw [dualNormPerspective_zero_of_eq_zero q rfl]
      refine le_antisymm (fenchelConjugate_le _ fun w ↦ by simp) ?_
      simpa [hp_pos.ne'] using sub_le_fenchelConjugate (topDualPairing ℝ E).flip
        (fun w : E ↦ (((0 : ℝ) * ‖w‖ ^ p : ℝ) : EReal)) 0 0
    · rw [dualNormPerspective_zero_of_ne_zero q hφ]
      obtain ⟨w₀, hw₀⟩ : ∃ w : E, φ w ≠ 0 := by
        by_contra h_all; push Not at h_all; exact hφ (ContinuousLinearMap.ext h_all)
      obtain ⟨u, hu⟩ : ∃ u : E, 0 < φ u :=
        (lt_or_gt_of_ne hw₀).elim (fun hlt ↦ ⟨-w₀, by simp [hlt]⟩) (fun hgt ↦ ⟨w₀, hgt⟩)
      refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
      set t : ℝ := (|z| + 1) / φ u
      have hval : ((t * φ u : ℝ) : EReal) ≤ fenchelConjugate (topDualPairing ℝ E).flip
          (fun w : E ↦ (((0 : ℝ) * ‖w‖ ^ p : ℝ) : EReal)) φ := by
        simpa [LinearMap.flip_apply, topDualPairing_apply] using
          sub_le_fenchelConjugate (topDualPairing ℝ E).flip
            (fun w : E ↦ (((0 : ℝ) * ‖w‖ ^ p : ℝ) : EReal)) (t • u) φ
      exact (EReal.coe_le_coe_iff.2 (by linarith [le_abs_self z, div_mul_cancel₀ (|z| + 1) hu.ne']))
        |>.trans hval
  · rw [dualNormPerspective_of_pos q hlam_pos φ]
    refine le_antisymm (fenchelConjugate_le _ fun w ↦ ?_) ?_
    · simp only [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hpair : φ w ≤ ‖w‖ * ‖φ‖ := by
        simpa [mul_comm, Real.norm_eq_abs] using (le_abs_self (φ w)).trans (φ.le_opNorm w)
      linarith [mul_le_normConjCoeff_add_mul_rpow hpq hlam_pos (norm_nonneg w) (norm_nonneg φ)]
    · by_cases hφ : φ = 0
      · subst hφ; simpa [hp_pos.ne', zero_rpow hq_pos.ne'] using sub_le_fenchelConjugate
          (topDualPairing ℝ E).flip (fun w : E ↦ ((lam * ‖w‖ ^ p : ℝ) : EReal)) 0 0
      · have hnt : Nontrivial E := nontrivial_of_strongDual_ne_zero hφ
        have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.2 hφ
        have hcont : ContinuousAt
            (fun θ : ℝ ↦ ((normConjCoeff q * lam * (θ / lam) ^ q : ℝ) : EReal)) ‖φ‖ :=
          continuous_coe_real_ereal.continuousAt.comp <| continuousAt_const.mul <|
            (continuousAt_id.div_const lam).rpow continuousAt_const
              (.inl (div_pos hφ_pos hlam_pos).ne')
        refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
        have hev : ∀ᶠ θ : ℝ in 𝓝[<] ‖φ‖,
            (z : EReal) < ((normConjCoeff q * lam * (θ / lam) ^ q : ℝ) : EReal) :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hz)
        have hmem_Ioo : Ioo 0 ‖φ‖ ∈ 𝓝[<] ‖φ‖ :=
          inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hφ_pos)) self_mem_nhdsWithin
        obtain ⟨θ, hzθ, ⟨hθ_pos, hθ_lt⟩⟩ := (hev.and hmem_Ioo).exists
        change θ < ‖φ‖ at hθ_lt; rw [NormedSpace.norm_strongDual_eq_sSup] at hθ_lt
        obtain ⟨_, ⟨u, hu_ne, rfl⟩, hθr⟩ :=
          exists_lt_of_lt_csSup (NormedSpace.dualNormQuotientSet_nonempty φ) hθ_lt
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
        let uhat : E := ‖u‖⁻¹ • u
        have huhat_norm : ‖uhat‖ = 1 := by
          simp [uhat, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne']
        have hφ_uhat : θ < φ uhat := by
          simpa [uhat, map_smul, smul_eq_mul, inv_mul_eq_div] using hθr
        have hplam : 0 < p * lam := mul_pos hp_pos hlam_pos
        set t : ℝ := (θ / (p * lam)) ^ (q - 1)
        have ht_pos : 0 < t := rpow_pos_of_pos (div_pos hθ_pos hplam) _
        have hval := sub_le_fenchelConjugate (topDualPairing ℝ E).flip
          (fun w : E ↦ ((lam * ‖w‖ ^ p : ℝ) : EReal)) (t • uhat) φ
        have hp1 : (topDualPairing ℝ E).flip (t • uhat) φ = t * φ uhat := by
          change φ (t • uhat) = t * φ uhat; rw [map_smul, smul_eq_mul]
        rw [hp1, norm_smul, huhat_norm, mul_one, Real.norm_of_nonneg ht_pos.le,
          ← EReal.coe_sub] at hval
        refine hzθ.le.trans (le_trans (EReal.coe_le_coe_iff.2 ?_) hval)
        have htp : t ^ p = (θ / (p * lam)) ^ q := by
          simp only [t]; rw [← rpow_mul (div_pos hθ_pos hplam).le, hpq.symm.sub_one_mul_conj]
        have h1 : θ * t = p * lam * (θ / (p * lam)) ^ q := by
          calc
            θ * t = p * lam * ((θ / (p * lam)) * (θ / (p * lam)) ^ (q - 1)) := by
              simp only [t]; field_simp [hplam.ne']
            _ = p * lam * (θ / (p * lam)) ^ q := by
              rw [← rpow_one_add' (div_pos hθ_pos hplam).le (by linarith)]; ring_nf
        have halg : θ * t - lam * t ^ p = normConjCoeff q * lam * (θ / lam) ^ q := by
          rw [h1, htp, show p * lam * (θ / (p * lam)) ^ q - lam * (θ / (p * lam)) ^ q =
              (p - 1) * lam * (θ / (p * lam)) ^ q by ring,
            show θ / (p * lam) = p⁻¹ * (θ / lam) by field_simp [hp_pos.ne', hlam_pos.ne'],
            mul_rpow (inv_nonneg.2 hp_pos.le) (div_pos hθ_pos hlam_pos).le,
            inv_rpow hp_pos.le, normConjCoeff_eq_rpow_div hpq]
          have hp_pow : (p - 1) * (p ^ q)⁻¹ = p ^ (1 - q) / q := by
            rw [← hpq.div_conj_eq_sub_one, show p / q * (p ^ q)⁻¹ = (p / p ^ q) / q by ring,
              ← rpow_one_sub' hp_pos.le (by linarith [hpq.symm.lt] : 1 - q ≠ 0)]
          rw [show (p - 1) * lam * ((p ^ q)⁻¹ * (θ / lam) ^ q) =
              ((p - 1) * (p ^ q)⁻¹) * lam * (θ / lam) ^ q by ring, hp_pow]
        nlinarith [mul_lt_mul_of_pos_right hφ_uhat ht_pos]

/-- **Legendre–Fenchel conjugate of a scaled shifted norm** `v ↦ lam * ‖v - d‖` (`p = 1`) on any
real normed space `E`: for `0 ≤ lam`, the conjugate at `φ : StrongDual ℝ E` equals
`(φ d : EReal) + erealIndicator {ψ | ‖ψ‖ ≤ lam} φ`. -/
theorem fenchelConjugate_mul_norm_sub {lam : ℝ} (hlam : 0 ≤ lam) (d : E) (φ : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip (fun v : E ↦ ((lam * ‖v - d‖ : ℝ) : EReal)) φ =
      (φ d : EReal) + erealIndicator {ψ : StrongDual ℝ E | ‖ψ‖ ≤ lam} φ := by
  rw [fenchelConjugate_shift_normed (fun w : E ↦ ((lam * ‖w‖ : ℝ) : EReal)) d φ]; congr 1
  by_cases hle : ‖φ‖ ≤ lam
  · rw [erealIndicator_of_mem hle]
    refine le_antisymm (fenchelConjugate_le _ fun w ↦ ?_) ?_
    · simp only [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_sub]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have hpair : φ w ≤ ‖φ‖ * ‖w‖ :=
        (le_abs_self (φ w)).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm w)
      nlinarith [norm_nonneg w]
    · simpa using sub_le_fenchelConjugate (topDualPairing ℝ E).flip
        (fun w : E ↦ ((lam * ‖w‖ : ℝ) : EReal)) 0 φ
  · rw [erealIndicator_of_notMem hle]; push Not at hle
    have hnt : Nontrivial E := nontrivial_of_strongDual_ne_zero (norm_pos_iff.1 (hlam.trans_lt hle))
    rw [NormedSpace.norm_strongDual_eq_sSup] at hle
    obtain ⟨_, ⟨u, hu_ne, rfl⟩, hlr⟩ :=
      exists_lt_of_lt_csSup (NormedSpace.dualNormQuotientSet_nonempty φ) hle
    have hgap : 0 < φ u - lam * ‖u‖ := by linarith [(lt_div_iff₀ (norm_pos_iff.2 hu_ne)).1 hlr]
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set t : ℝ := max 1 ((|z| + 1) / (φ u - lam * ‖u‖))
    have ht_nonneg : 0 ≤ t := zero_le_one.trans (le_max_left _ _)
    have hval := sub_le_fenchelConjugate (topDualPairing ℝ E).flip
      (fun w : E ↦ ((lam * ‖w‖ : ℝ) : EReal)) (t • u) φ
    have hp1 : (topDualPairing ℝ E).flip (t • u) φ = t * φ u := by
      change φ (t • u) = t * φ u; rw [map_smul, smul_eq_mul]
    rw [hp1, norm_smul, Real.norm_of_nonneg ht_nonneg, ← EReal.coe_sub] at hval
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hval
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 ((|z| + 1) / (φ u - lam * ‖u‖))) hgap.le
    rw [div_mul_cancel₀ _ hgap.ne'] at hm
    linarith [le_abs_self z, show t * (φ u - lam * ‖u‖) = t * φ u - lam * (t * ‖u‖) by ring]

/-- **Legendre–Fenchel conjugate of a closed-ball indicator** (`p = ∞` support function) on any
real normed space `E`: for `0 ≤ ε`, the conjugate of `erealIndicator (closedBall d ε)` at
`φ : StrongDual ℝ E` equals `((φ d + ε * ‖φ‖ : ℝ) : EReal)`. -/
theorem fenchelConjugate_erealIndicator_closedBall {ε : ℝ} (hε : 0 ≤ ε) (d : E)
    (φ : StrongDual ℝ E) :
    fenchelConjugate (topDualPairing ℝ E).flip (erealIndicator (closedBall d ε)) φ =
      ((φ d + ε * ‖φ‖ : ℝ) : EReal) := by
  have hshift : (fun v : E ↦ erealIndicator (closedBall (0 : E) ε) (v - d)) =
      erealIndicator (closedBall d ε) := by
    ext v; have hmem : (v - d ∈ closedBall (0 : E) ε) ↔ (v ∈ closedBall d ε) := by
      simp [mem_closedBall, dist_eq_norm]
    by_cases hv : v ∈ closedBall d ε
    · rw [erealIndicator_of_mem (hmem.2 hv), erealIndicator_of_mem hv]
    · rw [erealIndicator_of_notMem (mt hmem.1 hv), erealIndicator_of_notMem hv]
  rw [← hshift, fenchelConjugate_shift_normed, EReal.coe_add]; congr 1
  refine le_antisymm (fenchelConjugate_le _ fun w ↦ ?_) ?_
  · by_cases hw : w ∈ closedBall (0 : E) ε
    · rw [erealIndicator_of_mem hw, sub_zero]
      simp only [LinearMap.flip_apply, topDualPairing_apply, EReal.coe_le_coe_iff]
      rw [mem_closedBall, dist_zero_right] at hw
      have hpair : φ w ≤ ‖φ‖ * ‖w‖ :=
        (le_abs_self (φ w)).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm w)
      nlinarith [norm_nonneg φ]
    · rw [erealIndicator_of_notMem hw, EReal.sub_top]; exact bot_le
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hval := sub_le_fenchelConjugate (topDualPairing ℝ E).flip
        (erealIndicator (closedBall (0 : E) 0)) 0 φ
      rw [erealIndicator_of_mem (mem_closedBall_self le_rfl)] at hval
      simp only [map_zero, LinearMap.zero_apply, EReal.coe_zero, sub_zero, zero_mul] at hval ⊢
      exact hval
    · by_cases hφ : φ = 0
      · subst hφ
        have hval := sub_le_fenchelConjugate (topDualPairing ℝ E).flip
          (erealIndicator (closedBall (0 : E) ε)) 0 0
        rw [erealIndicator_of_mem (mem_closedBall_self hε_pos.le)] at hval
        simp only [map_zero, EReal.coe_zero, sub_zero, norm_zero, mul_zero] at hval ⊢; exact hval
      · have hnt : Nontrivial E := nontrivial_of_strongDual_ne_zero hφ
        refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
        rw [EReal.coe_lt_coe_iff] at hz
        have hlt : z / ε < ‖φ‖ := (div_lt_iff₀ hε_pos).2 (by linarith)
        rw [NormedSpace.norm_strongDual_eq_sSup] at hlt
        obtain ⟨_, ⟨u, hu_ne, rfl⟩, hzr⟩ :=
          exists_lt_of_lt_csSup (NormedSpace.dualNormQuotientSet_nonempty φ) hlt
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
        let w : E := (ε / ‖u‖) • u
        have hw_mem : w ∈ closedBall (0 : E) ε := by
          rw [mem_closedBall, dist_zero_right]
          simp [w, norm_smul, Real.norm_of_nonneg (div_nonneg hε_pos.le hu_pos.le),
            div_mul_cancel₀ _ hu_pos.ne']
        have hval := sub_le_fenchelConjugate (topDualPairing ℝ E).flip
          (erealIndicator (closedBall (0 : E) ε)) w φ
        have hp1 : (topDualPairing ℝ E).flip w φ = ε / ‖u‖ * φ u := by
          change φ ((ε / ‖u‖) • u) = ε / ‖u‖ * φ u; rw [map_smul, smul_eq_mul]
        rw [erealIndicator_of_mem hw_mem, sub_zero, hp1] at hval
        refine le_trans (EReal.coe_le_coe_iff.2 ?_) hval
        linarith [(div_lt_iff₀ hε_pos).1 hzr, show ε / ‖u‖ * φ u = φ u / ‖u‖ * ε by ring]

end NormPowerConjugate

/-! ### Hilbert-space `innerₗ` specializations -/

section HilbertNormPowerConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fenchelConjugate_innerₗ_eq_topDualPairing (f : H → EReal) (y : H) :
    fenchelConjugate (innerₗ H) f y =
      fenchelConjugate (topDualPairing ℝ H).flip f (InnerProductSpace.toDual ℝ H y) := by
  rw [fenchelConjugate_apply, fenchelConjugate_apply]
  exact iSup_congr fun _ ↦ by
    simp [innerₗ_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Hilbert-space specialization of `fenchelConjugate_mul_norm_sub_rpow` with respect to `innerₗ H`
for Hölder conjugate exponents `p` and `q` and `0 ≤ lam`. -/
theorem fenchelConjugate_innerₗ_mul_norm_sub_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    (hlam : 0 ≤ lam) (d y : H) :
    fenchelConjugate (innerₗ H) (fun v : H ↦ ((lam * ‖v - d‖ ^ p : ℝ) : EReal)) y =
      (inner ℝ d y : EReal) + dualNormPerspective q lam (InnerProductSpace.toDual ℝ H y) := by
  rw [fenchelConjugate_innerₗ_eq_topDualPairing,
    fenchelConjugate_mul_norm_sub_rpow hpq hlam d (InnerProductSpace.toDual ℝ H y)]
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

/-- Hilbert-space specialization of `fenchelConjugate_mul_norm_sub` with respect to `innerₗ H` for
`0 ≤ lam`. -/
theorem fenchelConjugate_innerₗ_mul_norm_sub {lam : ℝ} (hlam : 0 ≤ lam) (d y : H) :
    fenchelConjugate (innerₗ H) (fun v : H ↦ ((lam * ‖v - d‖ : ℝ) : EReal)) y =
      (inner ℝ d y : EReal) + erealIndicator {z : H | ‖z‖ ≤ lam} y := by
  rw [fenchelConjugate_innerₗ_eq_topDualPairing,
    fenchelConjugate_mul_norm_sub hlam d (InnerProductSpace.toDual ℝ H y)]; congr 1
  · simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  · by_cases hy : ‖y‖ ≤ lam
    · rw [erealIndicator_of_mem (by simpa using hy), erealIndicator_of_mem hy]
    · rw [erealIndicator_of_notMem (by simpa using hy), erealIndicator_of_notMem hy]

/-- Hilbert-space specialization of `fenchelConjugate_erealIndicator_closedBall` with respect to
`innerₗ H` for `0 ≤ ε`. -/
theorem fenchelConjugate_innerₗ_erealIndicator_closedBall {ε : ℝ} (hε : 0 ≤ ε) (d y : H) :
    fenchelConjugate (innerₗ H) (erealIndicator (closedBall d ε)) y =
      ((inner ℝ d y + ε * ‖y‖ : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_topDualPairing,
    fenchelConjugate_erealIndicator_closedBall hε d (InnerProductSpace.toDual ℝ H y)]
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

end HilbertNormPowerConjugate

/-! ### Exact dual-norm infimal envelope -/

section DualNormEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise dual-norm upper bound: for Hölder conjugate exponents `p` and `q`, `0 ≤ lam`, and
`0 ≤ ε`, `((ε * ‖φ‖ : ℝ) : EReal) ≤ dualNormPerspective q lam φ + ((lam * ε ^ p : ℝ) : EReal)`. -/
theorem le_dualNormPerspective_add_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {lam ε : ℝ}
    (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (φ : StrongDual ℝ E) :
    ((ε * ‖φ‖ : ℝ) : EReal) ≤ dualNormPerspective q lam φ + ((lam * ε ^ p : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · by_cases hφ : φ = 0
    · subst hφ; simp [dualNormPerspective_zero_of_eq_zero q rfl]
    · rw [dualNormPerspective_zero_of_ne_zero q hφ, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · rw [dualNormPerspective_of_pos q hlam_pos φ, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact mul_le_normConjCoeff_add_mul_rpow hpq hlam_pos hε (norm_nonneg φ)

/-- The optimal dual multiplier `λ* = (q - 1) / q * ε ^ (1 / (1 - q)) * ‖φ‖`. -/
def dualNormOptLambda (q ε : ℝ) (φ : StrongDual ℝ E) : ℝ :=
  (q - 1) / q * ε ^ (1 / (1 - q)) * ‖φ‖

/-- The defining formula of `dualNormOptLambda`. -/
theorem dualNormOptLambda_def (q ε : ℝ) (φ : StrongDual ℝ E) :
    dualNormOptLambda q ε φ = (q - 1) / q * ε ^ (1 / (1 - q)) * ‖φ‖ := (rfl)

/-- For `1 < q` and `0 < ε`, `dualNormOptLambda q ε φ` is nonnegative. -/
theorem dualNormOptLambda_nonneg {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) (φ : StrongDual ℝ E) :
    0 ≤ dualNormOptLambda q ε φ :=
  mul_nonneg
    (mul_nonneg (div_nonneg (sub_pos.2 hq).le (zero_lt_one.trans hq).le) (rpow_nonneg hε.le _))
    (norm_nonneg φ)

/-- Exact evaluation at `dualNormOptLambda` for Hölder conjugate exponents `p` and `q` and `0 < ε`
(valid for both `φ = 0` and `φ ≠ 0`). -/
theorem dualNormPerspective_dualNormOptLambda_add {p q : ℝ} (hpq : p.HolderConjugate q) {ε : ℝ}
    (hε : 0 < ε) (φ : StrongDual ℝ E) :
    dualNormPerspective q (dualNormOptLambda q ε φ) φ +
        ((dualNormOptLambda q ε φ * ε ^ p : ℝ) : EReal) = ((ε * ‖φ‖ : ℝ) : EReal) := by
  by_cases hφ : φ = 0
  · subst hφ; simp [dualNormOptLambda_def, dualNormPerspective_zero_of_eq_zero q rfl]
  · have hq : 1 < q := hpq.symm.lt
    have hq0 : 0 < q := hpq.symm.pos
    have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
    have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.2 hφ
    have hlam_pos : 0 < dualNormOptLambda q ε φ :=
      mul_pos (mul_pos (div_pos hq1 hq0) (rpow_pos_of_pos hε _)) hφ_pos
    rw [dualNormPerspective_of_pos q hlam_pos φ, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hquot : ‖φ‖ / dualNormOptLambda q ε φ = q / (q - 1) * ε ^ (1 / (q - 1)) := by
      have hdiv1 : ‖φ‖ / dualNormOptLambda q ε φ = q / (q - 1) * (ε ^ (1 / (1 - q)))⁻¹ := by
        rw [dualNormOptLambda_def]
        field_simp [hφ_pos.ne', hq0.ne', hq1.ne', (rpow_pos_of_pos hε _).ne']
      rw [hdiv1, ← rpow_neg hε.le]
      congr 2; rw [show 1 - q = -(q - 1) by ring]; field_simp [hq1.ne']
    have hcoeff : normConjCoeff q * ((q - 1) / q) * (q / (q - 1)) ^ q = 1 / q := by
      calc
        normConjCoeff q * ((q - 1) / q) * (q / (q - 1)) ^ q =
            ((q - 1) * normConjCoeff q) * (q / (q - 1)) ^ q / q := by ring
        _ = ((q - 1) / q * (q / (q - 1))) ^ q / q := by
          rw [sub_one_mul_normConjCoeff hq,
            ← mul_rpow (div_nonneg hq1.le hq0.le) (div_nonneg hq0.le hq1.le)]
        _ = 1 / q := by
          rw [show (q - 1) / q * (q / (q - 1)) = 1 by field_simp [hq0.ne', hq1.ne'], one_rpow]
    have hexp : ε ^ (1 / (1 - q)) * ε ^ (q / (q - 1)) = ε := by
      rw [← rpow_add hε]
      have hsum : 1 / (1 - q) + q / (q - 1) = 1 := by
        rw [show 1 - q = -(q - 1) by ring]; field_simp [hq1.ne']; ring
      rw [hsum, rpow_one]
    have hterm1 : normConjCoeff q * dualNormOptLambda q ε φ *
        (‖φ‖ / dualNormOptLambda q ε φ) ^ q = 1 / q * (ε * ‖φ‖) := by
      rw [hquot, mul_rpow (div_nonneg hq0.le hq1.le) (rpow_nonneg hε.le _),
        ← rpow_mul hε.le, show 1 / (q - 1) * q = q / (q - 1) by ring, dualNormOptLambda_def]
      calc
        normConjCoeff q * ((q - 1) / q * ε ^ (1 / (1 - q)) * ‖φ‖) *
              ((q / (q - 1)) ^ q * ε ^ (q / (q - 1))) =
            (normConjCoeff q * ((q - 1) / q) * (q / (q - 1)) ^ q) *
              ((ε ^ (1 / (1 - q)) * ε ^ (q / (q - 1))) * ‖φ‖) := by ring
        _ = 1 / q * (ε * ‖φ‖) := by rw [hcoeff, hexp]
    have hterm2 : dualNormOptLambda q ε φ * ε ^ p = (q - 1) / q * (ε * ‖φ‖) := by
      rw [dualNormOptLambda_def, hpq.symm.conjugate_eq]
      calc
        (q - 1) / q * ε ^ (1 / (1 - q)) * ‖φ‖ * ε ^ (q / (q - 1)) =
            (q - 1) / q * ((ε ^ (1 / (1 - q)) * ε ^ (q / (q - 1))) * ‖φ‖) := by ring
        _ = (q - 1) / q * (ε * ‖φ‖) := by rw [hexp]
    rw [hterm1, hterm2]; field_simp [hq0.ne']; ring

/-- **Attained dual-norm infimal envelope (`0 < ε`)**: for Hölder conjugate exponents `p` and `q`
and `0 < ε`, `((ε * ‖φ‖ : ℝ) : EReal)` is the least element of
`(fun lam ↦ dualNormPerspective q lam φ + ((lam * ε ^ p : ℝ) : EReal)) '' Set.Ici 0`, attained at
`dualNormOptLambda q ε φ`. -/
theorem isLeast_dualNormPerspective_add_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {ε : ℝ}
    (hε : 0 < ε) (φ : StrongDual ℝ E) :
    IsLeast
      ((fun lam : ℝ ↦ dualNormPerspective q lam φ + ((lam * ε ^ p : ℝ) : EReal)) '' Ici 0)
      ((ε * ‖φ‖ : ℝ) : EReal) := by
  refine ⟨⟨dualNormOptLambda q ε φ, dualNormOptLambda_nonneg hpq.symm.lt hε φ,
    dualNormPerspective_dualNormOptLambda_add hpq hε φ⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩; exact le_dualNormPerspective_add_mul_rpow hpq hlam hε.le φ

/-- **Exact dual-norm infimum over `0 ≤ lam`** (valid for all `0 ≤ ε`, including `ε = 0`): for
Hölder conjugate exponents `p` and `q` and `0 ≤ ε`,
`⨅ (lam : ℝ) (_ : 0 ≤ lam), (dualNormPerspective q lam φ + lam * ε ^ p) = ε * ‖φ‖`. -/
theorem iInf_dualNormPerspective_add_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {ε : ℝ}
    (hε : 0 ≤ ε) (φ : StrongDual ℝ E) :
    (⨅ (lam : ℝ) (_ : 0 ≤ lam),
        (dualNormPerspective q lam φ + ((lam * ε ^ p : ℝ) : EReal))) = ((ε * ‖φ‖ : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun lam hlam ↦
    le_dualNormPerspective_add_mul_rpow hpq hlam hε φ)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [zero_mul, EReal.coe_zero, zero_rpow hpq.pos.ne', mul_zero, add_zero]
    have htend : Tendsto
        (fun lam : ℝ ↦ ((normConjCoeff q * ‖φ‖ ^ q * lam ^ (-(q - 1)) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) := by
      rw [← EReal.coe_zero]; exact continuous_coe_real_ereal.continuousAt.tendsto.comp <| by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop hpq.symm.sub_one_pos).const_mul
          (normConjCoeff q * ‖φ‖ ^ q)
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    obtain ⟨lam, hzlam, hlam_gt⟩ :=
      ((htend.eventually (gt_mem_nhds hz)).and (eventually_gt_atTop (0 : ℝ))).exists
    have hstep2 : dualNormPerspective q lam φ =
        ((normConjCoeff q * ‖φ‖ ^ q * lam ^ (-(q - 1)) : ℝ) : EReal) := by
      rw [dualNormPerspective_of_pos q hlam_gt φ]; congr 1
      rw [div_rpow (norm_nonneg φ) hlam_gt.le,
        show normConjCoeff q * lam * (‖φ‖ ^ q / lam ^ q) =
          normConjCoeff q * ‖φ‖ ^ q * (lam / lam ^ q) by ring,
        ← rpow_one_sub' hlam_gt.le (by linarith [hpq.symm.lt] : 1 - q ≠ 0)]; ring_nf
    exact (iInf₂_le lam hlam_gt.le).trans (hstep2 ▸ hzlam.le)
  · exact (iInf₂_le (dualNormOptLambda q ε φ)
      (dualNormOptLambda_nonneg hpq.symm.lt hε_pos φ)).trans_eq
      (dualNormPerspective_dualNormOptLambda_add hpq hε_pos φ)

end DualNormEnvelope

/-! ### Conjugate ratio helper and `q → 1⁺` asymptotics -/

section ConjRatioBound

/-- The conjugate ratio function `R_q(t) = 1 / q * t ^ (1 - q) + (q - 1) / q * t`. -/
def conjRatioFun (q t : ℝ) : ℝ := 1 / q * t ^ (1 - q) + (q - 1) / q * t

/-- The defining formula of `conjRatioFun`. -/
theorem conjRatioFun_def (q t : ℝ) :
    conjRatioFun q t = 1 / q * t ^ (1 - q) + (q - 1) / q * t := (rfl)

/-- At `t = 1`, `conjRatioFun q 1 = 1` whenever `q ≠ 0`. -/
@[simp] theorem conjRatioFun_one {q : ℝ} (hq : q ≠ 0) : conjRatioFun q 1 = 1 := by
  rw [conjRatioFun_def, one_rpow, mul_one, mul_one, ← add_div, add_sub_cancel, div_self hq]

private lemma hasDerivAt_conjRatioFun (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (conjRatioFun q) ((q - 1) / q * (1 - x ^ (-q))) x := by
  have hd1 := (hasDerivAt_rpow_const (p := 1 - q) (.inl hx.ne')).const_mul (1 / q)
  have hd2 := (hasDerivAt_id x).const_mul ((q - 1) / q)
  refine (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ conjRatioFun_def q t)
    |>.congr_deriv ?_
  rw [show 1 - q - 1 = -q by ring]; ring

/-- For `1 < q`, `conjRatioFun q` is monotone nondecreasing on `Set.Ici 1`. -/
theorem monotoneOn_conjRatioFun_Ici {q : ℝ} (hq : 1 < q) : MonotoneOn (conjRatioFun q) (Ici 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hderiv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivAt (conjRatioFun q) ((q - 1) / q * (1 - x ^ (-q))) x := by
    intro x hx; rw [interior_Ici, mem_Ioi] at hx
    exact hasDerivAt_conjRatioFun q (zero_lt_one.trans hx)
  have hcont : ContinuousOn (conjRatioFun q) (Ici 1) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx ↦
      .inl (zero_lt_one.trans_le hx).ne')).add (continuousOn_const.mul continuousOn_id)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [(hderiv x hx).deriv]; rw [interior_Ici, mem_Ioi] at hx
  have hpow : x ^ (-q) ≤ 1 := by
    rw [rpow_neg (zero_lt_one.trans hx).le]
    exact inv_le_one_of_one_le₀ (one_le_rpow hx.le hq0.le)
  exact mul_nonneg (div_nonneg (sub_pos.2 hq).le hq0.le) (sub_nonneg.2 hpow)

/-- The conjugate ratio bound
`D(q) = max 1 (1 / q * (q - 1) ^ ((q - 1) / 2) + Real.sqrt (q - 1) / q)`. -/
def conjRatioBound (q : ℝ) : ℝ := max 1 (1 / q * (q - 1) ^ ((q - 1) / 2) + √(q - 1) / q)

/-- The defining formula of `conjRatioBound`. -/
theorem conjRatioBound_def (q : ℝ) :
    conjRatioBound q = max 1 (1 / q * (q - 1) ^ ((q - 1) / 2) + √(q - 1) / q) := (rfl)

/-- `conjRatioBound q` is always at least `1`. -/
theorem one_le_conjRatioBound (q : ℝ) : 1 ≤ conjRatioBound q := le_max_left _ _

private lemma conjRatioFun_inv_sqrt_sub_one {q : ℝ} (hq : 1 < q) :
    conjRatioFun q (1 / √(q - 1)) = 1 / q * (q - 1) ^ ((q - 1) / 2) + √(q - 1) / q := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hb : 1 / √(q - 1) = (q - 1) ^ (-(1 : ℝ) / 2) := by
    rw [one_div, sqrt_eq_rpow, ← rpow_neg hq1.le]; ring_nf
  rw [conjRatioFun_def, hb, ← rpow_mul hq1.le, show -(1 : ℝ) / 2 * (1 - q) = (q - 1) / 2 by ring]
  congr 1; rw [← hb]
  calc
    (q - 1) / q * (1 / √(q - 1)) = (√(q - 1) * √(q - 1)) / (q * √(q - 1)) := by
      rw [mul_self_sqrt hq1.le]; ring
    _ = √(q - 1) / q := mul_div_mul_right _ _ (sqrt_pos.2 hq1).ne'

private lemma convexOn_conjRatioFun_Ioi {q : ℝ} (hq : 1 < q) :
    ConvexOn ℝ (Ioi 0) (conjRatioFun q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (conjRatioFun q) ((q - 1) / q * (1 - x ^ (-q))) x :=
    fun _ ↦ hasDerivAt_conjRatioFun q
  have hdiff : DifferentiableOn ℝ (conjRatioFun q) (interior (Ioi 0)) := by
    rw [interior_Ioi]; exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) hdiff ?_
  rw [interior_Ioi]; intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (div_nonneg (sub_pos.2 hq).le hq0.le)
  rw [rpow_neg hy.le, rpow_neg hx.le]
  exact inv_anti₀ (rpow_pos_of_pos hx q) (rpow_le_rpow hx.le hxy hq0.le)

/-- For **every** `1 < q`, `conjRatioBound q` is the greatest value of `conjRatioFun q` on the
unordered segment `Set.uIcc 1 (1 / Real.sqrt (q - 1))`. -/
theorem isGreatest_conjRatioFun_uIcc {q : ℝ} (hq : 1 < q) :
    IsGreatest (conjRatioFun q '' uIcc 1 (1 / √(q - 1))) (conjRatioBound q) := by
  set b : ℝ := 1 / √(q - 1)
  have hb_pos : 0 < b := div_pos zero_lt_one (sqrt_pos.2 (sub_pos.2 hq))
  have hbound_eq : conjRatioBound q = max (conjRatioFun q 1) (conjRatioFun q b) := by
    rw [conjRatioBound_def, conjRatioFun_one (zero_lt_one.trans hq).ne',
      conjRatioFun_inv_sqrt_sub_one hq]
  rw [hbound_eq]; refine ⟨?_, ?_⟩
  · rcases le_total (conjRatioFun q 1) (conjRatioFun q b) with hle | hle
    · rw [max_eq_right hle]; exact ⟨b, right_mem_uIcc, rfl⟩
    · rw [max_eq_left hle]; exact ⟨1, left_mem_uIcc, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    let a₁ : ℝ := min 1 b; let a₂ : ℝ := max 1 b
    change a₁ ≤ t ∧ t ≤ a₂ at ht
    have ha₁_pos : 0 < a₁ := lt_min zero_lt_one hb_pos
    have hmax_eq : max (conjRatioFun q a₁) (conjRatioFun q a₂) =
        max (conjRatioFun q 1) (conjRatioFun q b) := by
      rcases le_total 1 b with h1b | hb1
      · simp [a₁, a₂, min_eq_left h1b, max_eq_right h1b]
      · simp [a₁, a₂, min_eq_right hb1, max_eq_left hb1, max_comm]
    rw [← hmax_eq]
    rcases eq_or_lt_of_le (min_le_max (a := (1 : ℝ)) (b := b)) with heq | (hlt : a₁ < a₂)
    · rw [le_antisymm (ht.2.trans_eq heq.symm) ht.1]; exact le_max_left _ _
    · set α : ℝ := (t - a₁) / (a₂ - a₁)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hlt).le
      have hα1 : 0 ≤ 1 - α :=
        sub_nonneg.2 ((div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right ht.2 a₁))
      have hcomb : (1 - α) * a₁ + α * a₂ = t := by
        simp only [α]; field_simp [(sub_pos.2 hlt).ne']; ring
      have hconv := (convexOn_conjRatioFun_Ioi hq).2 ha₁_pos (ha₁_pos.trans hlt) hα1 hα0
        (sub_add_cancel 1 α)
      simp only [smul_eq_mul, hcomb] at hconv
      calc conjRatioFun q t ≤ (1 - α) * conjRatioFun q a₁ + α * conjRatioFun q a₂ := hconv
        _ ≤ (1 - α) * max (conjRatioFun q a₁) (conjRatioFun q a₂) +
              α * max (conjRatioFun q a₁) (conjRatioFun q a₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0)
        _ = max (conjRatioFun q a₁) (conjRatioFun q a₂) := by ring

/-- For `1 < q` and `q ≤ 2`, `conjRatioBound q` is the greatest value of `conjRatioFun q` on the
ordered interval `Set.Icc 1 (1 / Real.sqrt (q - 1))`. -/
theorem isGreatest_conjRatioFun_Icc {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    IsGreatest (conjRatioFun q '' Icc 1 (1 / √(q - 1))) (conjRatioBound q) := by
  have hsqrt_le : √(q - 1) ≤ 1 := by simpa using sqrt_le_sqrt (by linarith : q - 1 ≤ 1)
  simpa only [uIcc_of_le ((one_le_div (sqrt_pos.2 (sub_pos.2 hq1))).2 hsqrt_le)] using
    isGreatest_conjRatioFun_uIcc hq1

/-- For `2 < q`, `1 / Real.sqrt (q - 1) < 1`, so `Set.Icc 1 (1 / Real.sqrt (q - 1)) = ∅`. -/
theorem Icc_one_inv_sqrt_sub_one_eq_empty {q : ℝ} (hq : 2 < q) :
    Icc (1 : ℝ) (1 / √(q - 1)) = ∅ := by
  have hsqrt_gt : 1 < √(q - 1) := by simpa using sqrt_lt_sqrt zero_le_one (by linarith : 1 < q - 1)
  exact Icc_eq_empty_of_lt ((div_lt_one (zero_lt_one.trans hsqrt_gt)).2 hsqrt_gt)

/-- Elementary sandwich bound for `conjRatioBound`: for `1 < q` and `q ≤ 2`,
`0 ≤ conjRatioBound q - 1 ∧ conjRatioBound q - 1 ≤ Real.sqrt (q - 1)`. -/
theorem conjRatioBound_sub_one_le_sqrt {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    0 ≤ conjRatioBound q - 1 ∧ conjRatioBound q - 1 ≤ √(q - 1) := by
  refine ⟨sub_nonneg.2 (one_le_conjRatioBound q), ?_⟩
  rw [conjRatioBound_def, sub_le_iff_le_add]; refine max_le (by linarith [sqrt_nonneg (q - 1)]) ?_
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hrpow_le : (q - 1) ^ ((q - 1) / 2) ≤ 1 :=
    rpow_le_one (sub_pos.2 hq1).le (by linarith) (by linarith)
  calc 1 / q * (q - 1) ^ ((q - 1) / 2) + √(q - 1) / q ≤ 1 / q * 1 + √(q - 1) / q := by gcongr
    _ = (1 + √(q - 1)) / q := by ring
    _ ≤ (q + √(q - 1)) / q := by gcongr
    _ = 1 + √(q - 1) / q := by rw [add_div, div_self hq0.ne']
    _ ≤ 1 + √(q - 1) / 1 := by gcongr
    _ = √(q - 1) + 1 := by ring

private lemma tendsto_sub_one_rpow_nhdsGT_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun q : ℝ ↦ (q - 1) ^ α) (𝓝[>] 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun q : ℝ ↦ q - 1) 1 := continuousAt_id.sub continuousAt_const
  have hsub : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ α) 0 := continuousAt_id.rpow_const (.inr hα.le)
  simpa only [Function.comp_def, zero_rpow hα.ne'] using hrpow.tendsto.comp hsub

private lemma tendsto_rpow_mul_conjRatioBound_sub_one {β : ℝ} (hβ : -(1 : ℝ) / 2 < β) :
    Tendsto (fun q : ℝ ↦ (q - 1) ^ β * (conjRatioBound q - 1)) (𝓝[>] 1) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_sub_one_rpow_nhdsGT_one (by linarith : 0 < β + 1 / 2))
  have hev : ∀ᶠ q : ℝ in 𝓝[>] 1, q ∈ Ioc (1 : ℝ) 2 :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [hev] with q ⟨hq1, hq2⟩
  have hsub_pos : 0 < q - 1 := sub_pos.2 hq1
  obtain ⟨h0, hle⟩ := conjRatioBound_sub_one_le_sqrt hq1 hq2
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hsub_pos.le _) h0)]
  calc (q - 1) ^ β * (conjRatioBound q - 1) ≤ (q - 1) ^ β * √(q - 1) :=
      mul_le_mul_of_nonneg_left hle (rpow_nonneg hsub_pos.le _)
    _ = (q - 1) ^ (β + 1 / 2) := by rw [sqrt_eq_rpow, ← rpow_add hsub_pos]

/-- Right-hand limit `lim_{q → 1⁺} conjRatioBound q = 1`. -/
theorem tendsto_conjRatioBound_nhdsGT_one : Tendsto conjRatioBound (𝓝[>] 1) (𝓝 1) := by
  have h0 := tendsto_rpow_mul_conjRatioBound_sub_one (β := 0) (by norm_num)
  simp only [rpow_zero, one_mul] at h0
  simpa only [sub_add_cancel, zero_add] using h0.add_const (1 : ℝ)

/-- Quantitative right-hand limit `lim_{q → 1⁺} (q - 1) ^ (-1 / 4) * (conjRatioBound q - 1) = 0`. -/
theorem tendsto_rpow_neg_quarter_mul_conjRatioBound_sub_one :
    Tendsto (fun q : ℝ ↦ (q - 1) ^ (-(1 : ℝ) / 4) * (conjRatioBound q - 1)) (𝓝[>] 1) (𝓝 0) :=
  tendsto_rpow_mul_conjRatioBound_sub_one (by norm_num)

/-- Quantitative right-hand limit `lim_{q → 1⁺} (q - 1) ^ (1 / 4) * (conjRatioBound q - 1) = 0`. -/
theorem tendsto_rpow_quarter_mul_conjRatioBound_sub_one :
    Tendsto (fun q : ℝ ↦ (q - 1) ^ ((1 : ℝ) / 4) * (conjRatioBound q - 1)) (𝓝[>] 1) (𝓝 0) :=
  tendsto_rpow_mul_conjRatioBound_sub_one (by norm_num)

end ConjRatioBound

/-! ### Concrete `[Nontrivial]` witnesses and `q > 2` ordered-interval refutation -/

section Witnesses

/-- Concrete witness on `ℝ` (`p = q = 2`, `lam = 1`, `d = 3`, `ε = 1`) for the shifted quadratic
conjugate and dual-norm optimal multiplier at `(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ`. -/
theorem fenchelConjugate_real_quadratic_witness :
    ∃ φ : StrongDual ℝ ℝ, ‖φ‖ = 2 ∧
      fenchelConjugate (topDualPairing ℝ ℝ).flip
          (fun v : ℝ ↦ ((1 * ‖v - 3‖ ^ (2 : ℝ) : ℝ) : EReal)) φ = (7 : EReal) ∧
      dualNormOptLambda 2 1 φ = 1 ∧
      dualNormPerspective 2 1 φ + ((1 * (1 : ℝ) ^ (2 : ℝ) : ℝ) : EReal) = (2 : EReal) := by
  let φ : StrongDual ℝ ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hnorm : ‖φ‖ = 2 := by simp [φ, norm_smul]
  have hpersp : dualNormPerspective 2 1 φ = ((1 : ℝ) : EReal) := by
    rw [dualNormPerspective_of_pos 2 zero_lt_one φ, normConjCoeff_two, hnorm]; norm_num
  refine ⟨φ, hnorm, ?_, by rw [dualNormOptLambda_def, hnorm]; norm_num, ?_⟩
  · rw [fenchelConjugate_mul_norm_sub_rpow HolderConjugate.two_two (zero_le_one' ℝ) (3 : ℝ) φ,
      show φ 3 = 6 by simp [φ]; norm_num, hpersp, ← EReal.coe_add]; norm_cast
  · rw [hpersp, ← EReal.coe_add]; norm_num; norm_cast

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` for the closed unit-ball support function at
`y = (3, 4)` (`‖y‖ = 5`). -/
theorem fenchelConjugate_euclidean_closedBall_witness :
    ∃ y : EuclideanSpace ℝ (Fin 2), ‖y‖ = 5 ∧
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (erealIndicator (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) y = (5 : EReal) := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), (4 : ℝ)]
  have hy : ‖y‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, show ‖y.ofLp 0‖ = 3 by simp [y],
      show ‖y.ofLp 1‖ = 4 by simp [y], show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  refine ⟨y, hy, ?_⟩
  rw [fenchelConjugate_innerₗ_erealIndicator_closedBall zero_le_one 0 y, inner_zero_left,
    zero_add, one_mul, hy]; norm_cast

/-- Sharpness and `q > 2` ordered-interval refutation at `q = 5`: the ordered interval
`Set.Icc 1 (1 / Real.sqrt (5 - 1))` is empty, whereas `conjRatioBound 5 = 18 / 5` is attained on
the unordered segment `Set.uIcc 1 (1 / Real.sqrt (5 - 1))` at `t = 1 / 2`. -/
theorem conjRatioBound_five_and_Icc_empty :
    Icc (1 : ℝ) (1 / √((5 : ℝ) - 1)) = ∅ ∧ conjRatioBound 5 = 18 / 5 ∧
      IsGreatest (conjRatioFun 5 '' uIcc 1 (1 / √((5 : ℝ) - 1))) (18 / 5) := by
  have hsqrt : √((5 : ℝ) - 1) = 2 := by
    rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hbound : conjRatioBound 5 = 18 / 5 := by
    rw [conjRatioBound_def, hsqrt, show (5 : ℝ) - 1 = 4 by norm_num,
      show (4 : ℝ) / 2 = (2 : ℝ) by norm_num, rpow_two]; norm_num
  exact ⟨Icc_one_inv_sqrt_sub_one_eq_empty (by norm_num), hbound,
    hbound ▸ isGreatest_conjRatioFun_uIcc (by norm_num)⟩

end Witnesses

end TauCeti

end
end
