/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.FractionalConjugate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaling Exponents and Slow-Growth Comparisons for Fractional Conjugates

Quantitative scaling bounds, uniform Donaldson--Trudinger control, Musielak slow-growth
comparisons (`≺≺_S`), and concrete witnesses for fractional Musielak--Sobolev conjugates:

1. **Subcritical Donaldson--Trudinger criterion**: automatic `FracDonaldsonTrudinger` and
   `FracDonaldsonTrudingerOn` when `s * m < d`, and tail divergence on `[1, ∞)` whenever
   `s * m ≤ d`.
2. **Simonenko scaling of conjugates**: unconditional lower scaling `ℓ_*` whenever `s * ℓ < d`
   and `FracDonaldsonTrudinger d s Φ`, full two-sided scaling `(ℓ_*, m_*)` when `s * m < d`, and
   uniform unit bounds `(ℬ_f)` for `Φ^*`.
3. **Musielak slow-growth domination**: lower power growth `(|t| / max 1 K₀) ^ ℓ_* ≤ Φ^* t` from
   `UniformFracDTZeroBoundOn`, `Φ ≺≺_S Φ^*`, and superlinear variable-exponent composition
   `R_x ∘ Φ_x ≺≺_S Φ^*` whenever `1 < r⁻ ≤ p x ≤ r⁺ < ℓ_* / m`.
4. **Positive and sharpness witnesses**: concrete conjugate exponents in `d = 3`, a double-power
   example with `s * ℓ < d ≤ s * m` (`d = 3, s = 3/4, ℓ = 2, m = 4`) satisfying
   `FracDonaldsonTrudinger`, and failure of `FracDonaldsonTrudinger` for `p = 10` in
   `d = 3, s = 1/2`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Fractional Donaldson--Trudinger integral tests from Simonenko scaling -/

section DonaldsonTrudingerFromScaling

private lemma fracExp_sub_add_one_eq_inv {d : ℕ} (hd : 0 < d) {s p : ℝ} (hp : 0 < p) :
    1 / p - ((d : ℝ) + s) / (d : ℝ) + 1 = (fracSobolevConjugateExp d s p)⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [inv_fracSobolevConjugateExp_eq hd hp]
  field_simp [hp.ne', hd_pos.ne']
  ring

private lemma fracExp_sub_gt_neg_one {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hsp : s * p < (d : ℝ)) : -1 < 1 / p - ((d : ℝ) + s) / (d : ℝ) := by
  linarith [fracExp_sub_add_one_eq_inv hd (s := s) hp,
    inv_pos.2 (fracSobolevConjugateExp_pos hs hp hsp)]

private lemma integral_rpow_zero_one_eq_fracExp {d : ℕ} (hd : 0 < d) {s p : ℝ} (hs : 0 < s)
    (hp : 0 < p) (hsp : s * p < (d : ℝ)) :
    ∫ u in (0 : ℝ)..1, u ^ (1 / p - ((d : ℝ) + s) / (d : ℝ)) =
      fracSobolevConjugateExp d s p := by
  rw [integral_rpow (Or.inl (fracExp_sub_gt_neg_one hd hs hp hsp)), Real.one_rpow,
    Real.zero_rpow (by linarith [fracExp_sub_gt_neg_one hd hs hp hsp]), sub_zero,
    fracExp_sub_add_one_eq_inv hd hp, one_div, inv_inv]

/-- Divergence of the tail integral on `[1, ∞)` holds whenever `s * m ≤ d`. -/
theorem HasScalingBounds.lintegral_Ici_fracConjugateIntegrand_eq_top {d : ℕ} (hd : 0 < d)
    {s : ℝ} {Φ : ℝ → ℝ} {ℓ m : ℝ} (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hm_crit : s * m ≤ (d : ℝ)) (hsc : HasScalingBounds Φ ℓ m) :
    (∫⁻ τ in Ici (1 : ℝ), ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) = ∞ := by
  have hm : 0 < m := hℓ.trans_le hℓm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hinv_le := one_div_le_one_div_of_le hℓ hℓm
  have hΦ1 := hΦ.nFunctionInv_pos zero_lt_one
  have hexp_ge : -1 ≤ 1 / m - ((d : ℝ) + s) / (d : ℝ) := by
    have hsm : s / (d : ℝ) ≤ 1 / m := by
      rw [div_le_div_iff₀ hd_pos hm]; linarith
    have hid : 1 / m - ((d : ℝ) + s) / (d : ℝ) + 1 = 1 / m - s / (d : ℝ) := by
      field_simp [hm.ne', hd_pos.ne']; ring
    linarith
  by_contra hne
  have hlt : (∫⁻ τ in Ici (1 : ℝ), ENNReal.ofReal (fracConjugateIntegrand d s Φ τ)) < ∞ :=
    lt_top_iff_ne_top.2 hne
  have hint_conj : IntegrableOn (fracConjugateIntegrand d s Φ) (Ioi 1) volume := by
    refine ⟨((continuousOn_fracConjugateIntegrand hΦ).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi, ?_⟩
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (fracConjugateIntegrand_nonneg hΦ (zero_le_one.trans hτ.le))])).trans_lt ?_
    exact (lintegral_mono_set Ioi_subset_Ici_self).trans_lt hlt
  have hint_rpow : IntegrableOn (fun τ : ℝ ↦ τ ^ (1 / m - ((d : ℝ) + s) / (d : ℝ)))
      (Ioi 1) volume := by
    refine (hint_conj.const_mul (nFunctionInv Φ 1)⁻¹).mono'
      (measurable_id.pow_const _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    have h1τ : (1 : ℝ) ≤ τ := hτ.le
    have hτ_pos : 0 < τ := zero_lt_one.trans hτ
    have hinv := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm zero_le_one (zero_le_one.trans h1τ)).1
    rw [one_mul, simonenkoLower_of_one_le hinv_le h1τ] at hinv
    have hbd : nFunctionInv Φ 1 * τ ^ (1 / m - ((d : ℝ) + s) / (d : ℝ)) ≤
        fracConjugateIntegrand d s Φ τ := by
      rw [fracConjugateIntegrand_def]
      calc nFunctionInv Φ 1 * τ ^ (1 / m - ((d : ℝ) + s) / (d : ℝ))
          = (τ ^ (1 / m) * nFunctionInv Φ 1) * τ ^ (-(((d : ℝ) + s) / (d : ℝ))) := by
            rw [sub_eq_add_neg, Real.rpow_add hτ_pos]; ring
        _ ≤ nFunctionInv Φ τ * τ ^ (-(((d : ℝ) + s) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hτ_pos.le _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _)]
    have hdiv := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 hΦ1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hΦ1.ne', one_mul] at hdiv
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hexp_ge hint_rpow

/-- Automatic subcritical fractional Donaldson--Trudinger condition whenever `s * m < d`. -/
theorem HasScalingBounds.fracDonaldsonTrudinger {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {Φ : ℝ → ℝ} {ℓ m : ℝ} (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hm_crit : s * m < (d : ℝ)) (hsc : HasScalingBounds Φ ℓ m) :
    FracDonaldsonTrudinger d s Φ := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hinv_le := one_div_le_one_div_of_le hℓ hℓm
  have hinv_m := one_div_pos.2 hm
  refine ⟨?_, hsc.lintegral_Ici_fracConjugateIntegrand_eq_top hd hΦ hℓ hℓm hm_crit.le⟩
  have h01 : IntervalIntegrable (fracConjugateIntegrand d s Φ) volume 0 1 := by
    refine IntervalIntegrable.mono_fun'
      ((intervalIntegral.intervalIntegrable_rpow'
        (fracExp_sub_gt_neg_one hd hs hm hm_crit)).const_mul (nFunctionInv Φ 1))
      (((continuousOn_fracConjugateIntegrand hΦ).mono
        (by rw [uIoc_of_le zero_le_one]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
        measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_)
    dsimp only
    rw [uIoc_of_le zero_le_one] at hτ
    have hinv := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm zero_le_one hτ.1.le).2
    rw [one_mul, simonenkoUpper_of_le_one hinv_m hinv_le hτ.1.le hτ.2] at hinv
    rw [Real.norm_of_nonneg (fracConjugateIntegrand_nonneg hΦ hτ.1.le),
      fracConjugateIntegrand_def]
    refine (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hτ.1.le _)).trans_eq ?_
    rw [mul_comm (τ ^ (1 / m)), mul_assoc, ← Real.rpow_add hτ.1]
    ring_nf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h01

end DonaldsonTrudingerFromScaling

/-! ### 2. Scaling exponents of fractional Sobolev conjugates -/

section PointwiseScaling

private lemma rpow_sub_one_eq_fracExp {d : ℕ} (hd : 0 < d) {s p lam : ℝ} (hp : 0 < p)
    (hlam : 0 < lam) :
    lam ^ (1 / p) * lam ^ (-(((d : ℝ) + s) / (d : ℝ))) =
      lam ^ ((fracSobolevConjugateExp d s p)⁻¹ - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.rpow_add hlam, inv_fracSobolevConjugateExp_eq hd hp]
  congr 1
  field_simp [hp.ne', hd_pos.ne']
  ring

private lemma fracSobolevConjugateInv_mul_change_var {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hdt : FracDonaldsonTrudinger d s Φ) {lam u : ℝ} (hlam : 0 < lam)
    (hu : 0 < u) :
    fracSobolevConjugateInv d s Φ (lam * u) =
        lam * ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ (lam * τ) ∧
      IntervalIntegrable (fracConjugateIntegrand d s Φ) volume 0 u ∧
      IntervalIntegrable (fun τ ↦ fracConjugateIntegrand d s Φ (lam * τ)) volume 0 u := by
  rw [fracSobolevConjugateInv_of_nonneg d s Φ (mul_nonneg hlam.le hu.le)]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fracConjugateIntegrand d s Φ) (a := 0) (b := u) lam
  rw [mul_zero, smul_eq_mul] at hsub
  have hi_u := intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl hu.le
  have hi_lu := intervalIntegrable_fracConjugateIntegrand hΦ hdt le_rfl (mul_pos hlam hu).le
  refine ⟨hsub.symm, hi_u, ?_⟩
  simpa [zero_div, mul_div_cancel_left₀ _ hlam.ne'] using hi_lu.comp_mul_left (c := lam)

private lemma fracSobolevConjugate_mul_ge_of_inv_le {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hdt : FracDonaldsonTrudinger d s Φ) {p t σ : ℝ} (hp : 0 < p)
    (hσ : 1 ≤ σ)
    (hinv_le : ∀ {lam u : ℝ}, 1 ≤ lam → 0 ≤ u →
      fracSobolevConjugateInv d s Φ (lam * u) ≤
        lam ^ p⁻¹ * fracSobolevConjugateInv d s Φ u) :
    σ ^ p * fracSobolevConjugate d s Φ t ≤ fracSobolevConjugate d s Φ (σ * t) := by
  let lam : ℝ := σ ^ p
  have hlam : 1 ≤ lam := Real.one_le_rpow hσ hp.le
  have hu_nn : 0 ≤ fracSobolevConjugate d s Φ t := fracSobolevConjugate_nonneg hΦ hdt t
  have hinv := hinv_le hlam hu_nn
  rw [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt] at hinv
  have hpow : lam ^ p⁻¹ = σ := by
    dsimp only [lam]
    rw [← Real.rpow_mul (zero_le_one.trans hσ), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  rw [hpow, ← abs_of_nonneg (zero_le_one.trans hσ), ← abs_mul] at hinv
  have hmon := (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn
    (fracSobolevConjugateInv_nonneg hΦ _) (abs_nonneg (σ * t)) hinv
  rwa [fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt,
    abs_of_nonneg (mul_nonneg (zero_le_one.trans hlam) hu_nn), fracSobolevConjugate_abs] at hmon

private lemma fracSobolevConjugate_mul_le_of_inv_ge {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hdt : FracDonaldsonTrudinger d s Φ) {p t σ : ℝ} (hp : 0 < p)
    (hσ : 1 ≤ σ)
    (hinv_ge : ∀ {lam u : ℝ}, 1 ≤ lam → 0 ≤ u →
      lam ^ p⁻¹ * fracSobolevConjugateInv d s Φ u ≤
        fracSobolevConjugateInv d s Φ (lam * u)) :
    fracSobolevConjugate d s Φ (σ * t) ≤ σ ^ p * fracSobolevConjugate d s Φ t := by
  let lam : ℝ := σ ^ p
  have hlam : 1 ≤ lam := Real.one_le_rpow hσ hp.le
  have hu_nn : 0 ≤ fracSobolevConjugate d s Φ t := fracSobolevConjugate_nonneg hΦ hdt t
  have hinv := hinv_ge hlam hu_nn
  rw [fracSobolevConjugateInv_fracSobolevConjugate hΦ hdt] at hinv
  have hpow : lam ^ p⁻¹ = σ := by
    dsimp only [lam]
    rw [← Real.rpow_mul (zero_le_one.trans hσ), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  rw [hpow, ← abs_of_nonneg (zero_le_one.trans hσ), ← abs_mul] at hinv
  have hmon := (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn
    (abs_nonneg (σ * t)) (fracSobolevConjugateInv_nonneg hΦ _) hinv
  rwa [fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt,
    abs_of_nonneg (mul_nonneg (zero_le_one.trans hlam) hu_nn), fracSobolevConjugate_abs] at hmon

variable {d : ℕ} {s : ℝ} {Φ : ℝ → ℝ} {ℓ m : ℝ}
  (hd : 0 < d) (hs : 0 < s) (hΦ : IsNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
  (hsc : HasScalingBounds Φ ℓ m)

include hd hΦ hℓ hℓm hsc in
/-- Unconditional inverse-conjugate dilation bound for `s * ℓ < d` and `λ ≥ 1` (no upper
assumption `s * m < d` needed): `(Φ^*)⁻¹(λ u) ≤ λ ^ (1 / ℓ_*) * (Φ^*)⁻¹(u)`. -/
theorem HasScalingBounds.fracSobolevConjugateInv_mul_le_of_one_le
    (hdt : FracDonaldsonTrudinger d s Φ) {lam u : ℝ} (hlam : 1 ≤ lam) (hu : 0 ≤ u) :
    fracSobolevConjugateInv d s Φ (lam * u) ≤
      lam ^ (fracSobolevConjugateExp d s ℓ)⁻¹ * fracSobolevConjugateInv d s Φ u := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  obtain ⟨heq, hi_u, hi_comp⟩ := fracSobolevConjugateInv_mul_change_var hΦ hdt hlam_pos hu_pos
  rw [heq, fracSobolevConjugateInv_of_nonneg d s Φ hu_pos.le]
  have hmono : ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ (lam * τ) ≤
      lam ^ ((fracSobolevConjugateExp d s ℓ)⁻¹ - 1) *
        ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hu_pos.le hi_comp (hi_u.const_mul _)
      fun τ hτ ↦ ?_
    have hinv_le := one_div_le_one_div_of_le hℓ hℓm
    have h1 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hτ.1.le hlam_pos.le).2
    rw [mul_comm τ lam, simonenkoUpper_of_one_le hinv_le hlam] at h1
    rw [fracConjugateIntegrand_def, fracConjugateIntegrand_def, Real.mul_rpow hlam_pos.le hτ.1.le]
    calc nFunctionInv Φ (lam * τ) * (lam ^ (-(((d : ℝ) + s) / (d : ℝ))) *
            τ ^ (-(((d : ℝ) + s) / (d : ℝ))))
        ≤ (lam ^ (1 / ℓ) * nFunctionInv Φ τ) * (lam ^ (-(((d : ℝ) + s) / (d : ℝ))) *
            τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg hτ.1.le _))
      _ = lam ^ ((fracSobolevConjugateExp d s ℓ)⁻¹ - 1) *
            (nFunctionInv Φ τ * τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) := by
          rw [← rpow_sub_one_eq_fracExp hd hℓ hlam_pos]; ring
  have hmul := mul_le_mul_of_nonneg_left hmono hlam_pos.le
  refine hmul.trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [mul_comm lam _, ← Real.rpow_add_one hlam_pos.ne', sub_add_cancel]

include hd hs hΦ hℓ hℓm hsc in
/-- Unconditional lower scaling of `fracSobolevConjugate d s Φ` with exponent `ℓ_*` for
`σ ≥ 1` whenever `s * ℓ < d` and `FracDonaldsonTrudinger d s Φ`. -/
theorem HasScalingBounds.fracSobolevConjugate_mul_ge_of_one_le (hℓ_crit : s * ℓ < (d : ℝ))
    (hdt : FracDonaldsonTrudinger d s Φ) (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) :
    σ ^ fracSobolevConjugateExp d s ℓ * fracSobolevConjugate d s Φ t ≤
      fracSobolevConjugate d s Φ (σ * t) :=
  fracSobolevConjugate_mul_ge_of_inv_le hΦ hdt (fracSobolevConjugateExp_pos hs hℓ hℓ_crit) hσ
    (fun hlam hu ↦
      hsc.fracSobolevConjugateInv_mul_le_of_one_le hd hΦ hℓ hℓm hdt hlam hu)

include hd hs hΦ hℓ hℓm hsc in
/-- Unconditional contraction bound of `fracSobolevConjugate d s Φ` with exponent `ℓ_*` for
`σ ∈ [0, 1]` whenever `s * ℓ < d` and `FracDonaldsonTrudinger d s Φ`. -/
theorem HasScalingBounds.fracSobolevConjugate_mul_le_of_le_one (hℓ_crit : s * ℓ < (d : ℝ))
    (hdt : FracDonaldsonTrudinger d s Φ) (t : ℝ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    fracSobolevConjugate d s Φ (σ * t) ≤
      σ ^ fracSobolevConjugateExp d s ℓ * fracSobolevConjugate d s Φ t := by
  have hℓs_pos : 0 < fracSobolevConjugateExp d s ℓ :=
    fracSobolevConjugateExp_pos hs hℓ hℓ_crit
  rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
  · simp [Real.zero_rpow hℓs_pos.ne']
  have hge := hsc.fracSobolevConjugate_mul_ge_of_one_le hd hs hΦ hℓ hℓm hℓ_crit hdt (σ * t)
    ((one_le_inv₀ hσ_pos).2 hσ1)
  rw [← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hσ0 (fracSobolevConjugateExp d s ℓ))
  rwa [← mul_assoc, Real.inv_rpow hσ0, mul_inv_cancel₀ (Real.rpow_pos_of_pos hσ_pos _).ne',
    one_mul] at hmul

include hd hs hΦ hℓ hℓm hsc in
/-- Supercritical-upper-index growth bound: if `s * ℓ < d` and `(Φ^*)⁻¹(1) ≤ K₀`, then
`(|t| / max 1 K₀) ^ ℓ_* ≤ Φ^*(t)` for all `|t| ≥ max 1 K₀`. -/
theorem HasScalingBounds.rpow_le_fracSobolevConjugate_of_inv_one_le (hℓ_crit : s * ℓ < (d : ℝ))
    (hdt : FracDonaldsonTrudinger d s Φ) {K₀ : ℝ}
    (hinv : fracSobolevConjugateInv d s Φ 1 ≤ K₀) {t : ℝ} (ht : max 1 K₀ ≤ |t|) :
    (|t| / max 1 K₀) ^ fracSobolevConjugateExp d s ℓ ≤ fracSobolevConjugate d s Φ t := by
  have hK1 : 1 ≤ max 1 K₀ := le_max_left _ _
  have hK_pos : 0 < max 1 K₀ := zero_lt_one.trans_le hK1
  have hK_ge1 : 1 ≤ fracSobolevConjugate d s Φ (max 1 K₀) := by
    have hmon := (strictMonoOn_fracSobolevConjugate hΦ hdt).monotoneOn
      (fracSobolevConjugateInv_nonneg hΦ 1) hK_pos.le (hinv.trans (le_max_right 1 K₀))
    rwa [fracSobolevConjugate_fracSobolevConjugateInv hΦ hdt, abs_one] at hmon
  have hge := hsc.fracSobolevConjugate_mul_ge_of_one_le hd hs hΦ hℓ hℓm hℓ_crit hdt (max 1 K₀)
    ((one_le_div hK_pos).2 ht)
  rw [div_mul_cancel₀ _ hK_pos.ne', fracSobolevConjugate_abs] at hge
  have hrpow_nn : 0 ≤ (|t| / max 1 K₀) ^ fracSobolevConjugateExp d s ℓ :=
    Real.rpow_nonneg (div_nonneg (abs_nonneg t) hK_pos.le) _
  exact (le_mul_of_one_le_right hrpow_nn hK_ge1).trans hge

include hd hs hΦ hℓ hℓm hsc in
/-- Full two-sided bounds on `fracSobolevConjugateInv d s Φ` when `s * m < d`. -/
theorem HasScalingBounds.fracSobolevConjugateInv_bounds (hm_crit : s * m < (d : ℝ))
    {u : ℝ} (hu : 0 < u) :
    fracSobolevConjugateExp d s ℓ * (u ^ (-(s / (d : ℝ))) * nFunctionInv Φ u) ≤
        fracSobolevConjugateInv d s Φ u ∧
      fracSobolevConjugateInv d s Φ u ≤
        fracSobolevConjugateExp d s m * (u ^ (-(s / (d : ℝ))) * nFunctionInv Φ u) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hℓ_crit : s * ℓ < (d : ℝ) := (mul_le_mul_of_nonneg_left hℓm hs.le).trans_lt hm_crit
  have hinv_le := one_div_le_one_div_of_le hℓ hℓm
  have hinv_m := one_div_pos.2 hm
  have hdt := hsc.fracDonaldsonTrudinger hd hs hΦ hℓ hℓm hm_crit
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fracConjugateIntegrand d s Φ) (a := 0) (b := 1) u
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hexp_ne : -(((d : ℝ) + s) / (d : ℝ)) ≠ 0 := by
    linarith [div_pos (by linarith : (0 : ℝ) < (d : ℝ) + s) hd_pos]
  have heq : fracSobolevConjugateInv d s Φ u = u ^ (-(s / (d : ℝ))) *
      ∫ τ in (0 : ℝ)..1, nFunctionInv Φ (u * τ) * τ ^ (-(((d : ℝ) + s) / (d : ℝ))) := by
    rw [fracSobolevConjugateInv_of_nonneg d s Φ hu.le, ← hsub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp [fracConjugateIntegrand_def, hexp_ne]
    rw [fracConjugateIntegrand_def, Real.mul_rpow hu.le hτ_pos.le]
    have hpow : u * u ^ (-(((d : ℝ) + s) / (d : ℝ))) = u ^ (-(s / (d : ℝ))) := by
      rw [mul_comm, ← Real.rpow_add_one hu.ne']
      congr 1
      field_simp [hd_pos.ne']
      ring
    linear_combination (nFunctionInv Φ (u * τ) * τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) * hpow
  have hpt_hi : ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 →
      nFunctionInv Φ (u * τ) * τ ^ (-(((d : ℝ) + s) / (d : ℝ))) ≤
        nFunctionInv Φ u * τ ^ (1 / m - ((d : ℝ) + s) / (d : ℝ)) := fun hτ0 hτ1 ↦ by
    have h2 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hu.le hτ0.le).2
    rw [simonenkoUpper_of_le_one hinv_m hinv_le hτ0.le hτ1] at h2
    exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hτ0.le _)).trans_eq
      (by rw [sub_eq_add_neg, Real.rpow_add hτ0]; ring)
  have hint_m := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (fracExp_sub_gt_neg_one hd hs hm hm_crit)).const_mul (nFunctionInv Φ u)
  have hint_u : IntervalIntegrable
      (fun τ : ℝ ↦ nFunctionInv Φ (u * τ) * τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) volume 0 1 :=
    IntervalIntegrable.mono_fun' hint_m
      ((((hΦ.continuous_nFunctionInv.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id (s := Ioi 0) fun _ hx ↦
          Or.inl (ne_of_gt hx))).mono
          (by rw [uIoc_of_le zero_le_one]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
        measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ by
        dsimp only; rw [uIoc_of_le zero_le_one] at hτ
        rw [Real.norm_of_nonneg (mul_nonneg (hΦ.nFunctionInv_nonneg _)
          (Real.rpow_nonneg hτ.1.le _))]
        exact hpt_hi hτ.1 hτ.2)
  have hlo := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (fracExp_sub_gt_neg_one hd hs hℓ hℓ_crit)).const_mul (nFunctionInv Φ u)) hint_u
    fun τ hτ ↦ by
      have h1 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hu.le hτ.1.le).1
      rw [simonenkoLower_of_le_one hinv_m hinv_le hτ.1.le hτ.2.le] at h1
      exact (by rw [sub_eq_add_neg, Real.rpow_add hτ.1]; ring :
        nFunctionInv Φ u * τ ^ (1 / ℓ - ((d : ℝ) + s) / (d : ℝ)) =
          (τ ^ (1 / ℓ) * nFunctionInv Φ u) * τ ^ (-(((d : ℝ) + s) / (d : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hτ.1.le _))
  have hhi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint_u hint_m
    fun _ hτ ↦ hpt_hi hτ.1 hτ.2.le
  rw [intervalIntegral.integral_const_mul,
    integral_rpow_zero_one_eq_fracExp hd hs hℓ hℓ_crit] at hlo
  rw [intervalIntegral.integral_const_mul,
    integral_rpow_zero_one_eq_fracExp hd hs hm hm_crit] at hhi
  rw [heq]
  have hu_nn := Real.rpow_nonneg hu.le (-(s / (d : ℝ)))
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlo hu_nn],
    by nlinarith [mul_le_mul_of_nonneg_left hhi hu_nn]⟩

include hd hs hΦ hℓ hℓm hsc in
/-- Full Fukagai--Narukawa scaling bounds `(ℓ_*, m_*)` for `fracSobolevConjugate d s Φ` when
`s * m < d`. -/
theorem HasScalingBounds.fracSobolevConjugate (hm_crit : s * m < (d : ℝ)) :
    HasScalingBounds (MeasureTheory.fracSobolevConjugate d s Φ) (fracSobolevConjugateExp d s ℓ)
      (fracSobolevConjugateExp d s m) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hℓ_crit : s * ℓ < (d : ℝ) := (mul_le_mul_of_nonneg_left hℓm hs.le).trans_lt hm_crit
  have hℓs_pos : 0 < fracSobolevConjugateExp d s ℓ := fracSobolevConjugateExp_pos hs hℓ hℓ_crit
  have hms_pos : 0 < fracSobolevConjugateExp d s m := fracSobolevConjugateExp_pos hs hm hm_crit
  have hℓms : fracSobolevConjugateExp d s ℓ ≤ fracSobolevConjugateExp d s m :=
    fracSobolevConjugateExp_mono hs hℓ hℓm hm_crit
  have hdt := hsc.fracDonaldsonTrudinger hd hs hΦ hℓ hℓm hm_crit
  have hinv_ge_of_one_le : ∀ {lam u : ℝ}, 1 ≤ lam → 0 ≤ u →
      lam ^ (fracSobolevConjugateExp d s m)⁻¹ * fracSobolevConjugateInv d s Φ u ≤
        fracSobolevConjugateInv d s Φ (lam * u) := fun {lam u} hlam hu ↦ by
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    obtain ⟨heq, hi_u, hi_comp⟩ := fracSobolevConjugateInv_mul_change_var hΦ hdt hlam_pos hu_pos
    rw [heq, fracSobolevConjugateInv_of_nonneg d s Φ hu_pos.le]
    have hmono : lam ^ ((fracSobolevConjugateExp d s m)⁻¹ - 1) *
          ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ τ ≤
        ∫ τ in (0 : ℝ)..u, fracConjugateIntegrand d s Φ (lam * τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hu_pos.le (hi_u.const_mul _) hi_comp
        fun τ hτ ↦ ?_
      have hinv_le := one_div_le_one_div_of_le hℓ hℓm
      have h1 := (hsc.nFunctionInv_mul_bounds hΦ hℓ hℓm hτ.1.le hlam_pos.le).1
      rw [mul_comm τ lam, simonenkoLower_of_one_le hinv_le hlam] at h1
      rw [fracConjugateIntegrand_def, fracConjugateIntegrand_def,
        Real.mul_rpow hlam_pos.le hτ.1.le]
      calc lam ^ ((fracSobolevConjugateExp d s m)⁻¹ - 1) *
              (nFunctionInv Φ τ * τ ^ (-(((d : ℝ) + s) / (d : ℝ))))
          = (lam ^ (1 / m) * nFunctionInv Φ τ) * (lam ^ (-(((d : ℝ) + s) / (d : ℝ))) *
              τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) := by
              rw [← rpow_sub_one_eq_fracExp hd hm hlam_pos]; ring
        _ ≤ nFunctionInv Φ (lam * τ) * (lam ^ (-(((d : ℝ) + s) / (d : ℝ))) *
              τ ^ (-(((d : ℝ) + s) / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_right h1
              (mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (Real.rpow_nonneg hτ.1.le _))
    have hmul := mul_le_mul_of_nonneg_left hmono hlam_pos.le
    refine hmul.trans_eq' ?_
    rw [← mul_assoc]
    congr 1
    rw [mul_comm lam _, ← Real.rpow_add_one hlam_pos.ne', sub_add_cancel]
  have hup_ge1 : ∀ t : ℝ, ∀ σ ≥ 1,
      MeasureTheory.fracSobolevConjugate d s Φ (σ * t) ≤
        σ ^ fracSobolevConjugateExp d s m * MeasureTheory.fracSobolevConjugate d s Φ t :=
    fun _ _ hσ ↦ fracSobolevConjugate_mul_le_of_inv_ge hΦ hdt hms_pos hσ hinv_ge_of_one_le
  refine hasScalingBounds_iff.2 fun t _ τ hτ ↦ ?_
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp [simonenkoLower_zero hℓs_pos hms_pos, simonenkoUpper_zero hℓs_pos hms_pos]
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · rw [simonenkoLower_of_le_one hℓs_pos hℓms hτ hτ1,
      simonenkoUpper_of_le_one hℓs_pos hℓms hτ hτ1]
    refine ⟨?_, ?_⟩
    · have h1 := hup_ge1 (t * τ) τ⁻¹ ((one_le_inv₀ hτ_pos).2 hτ1)
      rw [mul_comm τ⁻¹ (t * τ), mul_assoc, mul_inv_cancel₀ hτ_pos.ne', mul_one] at h1
      have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hτ (fracSobolevConjugateExp d s m))
      rwa [← mul_assoc, Real.inv_rpow hτ,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ_pos _).ne', one_mul] at hm
    · simpa [mul_comm t τ] using
        hsc.fracSobolevConjugate_mul_le_of_le_one hd hs hΦ hℓ hℓm hℓ_crit hdt t hτ hτ1
  · rw [simonenkoLower_of_one_le hℓms hτ1.le, simonenkoUpper_of_one_le hℓms hτ1.le]
    exact ⟨by simpa [mul_comm t τ] using
      hsc.fracSobolevConjugate_mul_ge_of_one_le hd hs hΦ hℓ hℓm hℓ_crit hdt t hτ1.le,
      by simpa [mul_comm t τ] using hup_ge1 t τ hτ1.le⟩

end PointwiseScaling

/-! ### 3. Spatial unit bounds and Musielak slow-growth domination (`≺≺_S`) -/

section SpatialScalingAndComparison

/-- Subcritical `s * m < d` automatically gives `FracDonaldsonTrudingerOn S d s Φ`. -/
theorem HasUniformScalingBoundsOn.fracDonaldsonTrudingerOn {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {d : ℕ} {s ℓ m : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hΦ : IsGenNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) :
    FracDonaldsonTrudingerOn S d s Φ := fun x hx ↦
  (hsc x hx).fracDonaldsonTrudinger hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit

/-- Uniform scaling bounds `(ℓ_*, m_*)` for spatial fractional conjugates when `s * m < d`. -/
theorem HasUniformScalingBoundsOn.fracSobolevConjugate {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {d : ℕ} {s ℓ m : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hΦ : IsGenNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) :
    HasUniformScalingBoundsOn S (fun x ↦ MeasureTheory.fracSobolevConjugate d s (Φ x))
      (fracSobolevConjugateExp d s ℓ) (fracSobolevConjugateExp d s m) := fun x hx ↦
  (hsc x hx).fracSobolevConjugate hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit

private lemma uniform_nFunctionInv_one_bounds {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {ℓ m C₁ C₂ : ℝ} (hΦ : IsGenNFunction Φ) (hℓ : 0 < ℓ)
    (hℓm : ℓ ≤ m) (hsc : HasUniformScalingBoundsOn S Φ ℓ m)
    (hb : UniformUnitBoundsOn S Φ C₁ C₂) {x : X} (hx : x ∈ S) :
    min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m)) ≤ nFunctionInv (Φ x) 1 ∧
      nFunctionInv (Φ x) 1 ≤ max 1 ((C₁⁻¹) ^ (1 / ℓ)) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hC₁ : 0 < C₁ := hb.1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hb.2.1
  set u := nFunctionInv (Φ x) 1
  have hu_nn : 0 ≤ u := (hΦ.isNFunction x).nFunctionInv_nonneg 1
  have hΦu : Φ x u = 1 := (hΦ.isNFunction x).apply_nFunctionInv zero_le_one
  have hsnd := hsc.sandwich_of_unitBounds hΦ hb hx u
  rw [hΦu, abs_of_nonneg hu_nn] at hsnd
  refine ⟨?_, ?_⟩
  · have hup : 1 ≤ C₂ * simonenkoUpper ℓ m u := hsnd.2
    rcases le_or_gt u 1 with hu1 | hu1
    · rw [simonenkoUpper_of_le_one hℓ hℓm hu_nn hu1] at hup
      have h1 : C₂⁻¹ ≤ u ^ ℓ := (inv_le_iff_one_le_mul₀' hC₂).2 (by linarith)
      have h2 := Real.rpow_le_rpow (inv_nonneg.2 hC₂.le) h1 (one_div_pos.2 hℓ).le
      rw [← Real.rpow_mul hu_nn, mul_one_div_cancel hℓ.ne', Real.rpow_one] at h2
      exact (min_le_left _ _).trans h2
    · rw [simonenkoUpper_of_one_le hℓm hu1.le] at hup
      have h1 : C₂⁻¹ ≤ u ^ m := (inv_le_iff_one_le_mul₀' hC₂).2 (by linarith)
      have h2 := Real.rpow_le_rpow (inv_nonneg.2 hC₂.le) h1 (one_div_pos.2 hm).le
      rw [← Real.rpow_mul hu_nn, mul_one_div_cancel hm.ne', Real.rpow_one] at h2
      exact (min_le_right _ _).trans h2
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact hu1.trans (le_max_left _ _)
    · have hlo : C₁ * u ^ ℓ ≤ 1 := by
        simpa [simonenkoLower_of_one_le hℓm hu1.le] using hsnd.1
      have h1 : u ^ ℓ ≤ C₁⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hC₁).2 (by linarith)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hu_nn _) h1 (one_div_pos.2 hℓ).le
      rw [← Real.rpow_mul hu_nn, mul_one_div_cancel hℓ.ne', Real.rpow_one] at h2
      exact h2.trans (le_max_right _ _)

/-- Explicit `UniformFracDTZeroBoundOn` from `s * m < d`, uniform scaling, and uniform unit bounds.
-/
theorem HasUniformScalingBoundsOn.uniformFracDTZeroBoundOn {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {d : ℕ} {s ℓ m C₁ C₂ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hΦ : IsGenNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) (hb : UniformUnitBoundsOn S Φ C₁ C₂) :
    UniformFracDTZeroBoundOn S d s Φ
      (fracSobolevConjugateExp d s m * max 1 ((C₁⁻¹) ^ (1 / ℓ))) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hms_pos : 0 < fracSobolevConjugateExp d s m :=
    fracSobolevConjugateExp_pos hs hm hm_crit
  refine ⟨mul_pos hms_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun x hx ↦ ?_⟩
  have hb_inv := (hsc x hx).fracSobolevConjugateInv_bounds hd hs (hΦ.isNFunction x) hℓ hℓm
    hm_crit zero_lt_one
  rw [Real.one_rpow, one_mul] at hb_inv
  have hu := (uniform_nFunctionInv_one_bounds hΦ hℓ hℓm hsc hb hx).2
  exact hb_inv.2.trans (mul_le_mul_of_nonneg_left hu hms_pos.le)

/-- Uniform unit bounds `(ℬ_f)` for `fracSobolevConjugate d s (Φ x)` when `s * m < d`. -/
theorem HasUniformScalingBoundsOn.fracSobolevConjugate_unitBoundsOn {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {d : ℕ} {s ℓ m C₁ C₂ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hΦ : IsGenNFunction Φ) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < (d : ℝ))
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) (hb : UniformUnitBoundsOn S Φ C₁ C₂) :
    let a : ℝ := fracSobolevConjugateExp d s ℓ * min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m))
    let b : ℝ := fracSobolevConjugateExp d s m * max 1 ((C₁⁻¹) ^ (1 / ℓ))
    UniformUnitBoundsOn S (fun x ↦ MeasureTheory.fracSobolevConjugate d s (Φ x))
      (min 1 (b ^ (-fracSobolevConjugateExp d s m)))
      (max 1 (a ^ (-fracSobolevConjugateExp d s m))) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hℓ_crit : s * ℓ < (d : ℝ) := (mul_le_mul_of_nonneg_left hℓm hs.le).trans_lt hm_crit
  have hℓs_pos : 0 < fracSobolevConjugateExp d s ℓ := fracSobolevConjugateExp_pos hs hℓ hℓ_crit
  have hms_pos : 0 < fracSobolevConjugateExp d s m := fracSobolevConjugateExp_pos hs hm hm_crit
  have hC₁ : 0 < C₁ := hb.1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hb.2.1
  let a : ℝ := fracSobolevConjugateExp d s ℓ * min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m))
  let b : ℝ := fracSobolevConjugateExp d s m * max 1 ((C₁⁻¹) ^ (1 / ℓ))
  have ha_pos : 0 < a := mul_pos hℓs_pos (lt_min (Real.rpow_pos_of_pos (inv_pos.2 hC₂) _)
    (Real.rpow_pos_of_pos (inv_pos.2 hC₂) _))
  have hb_pos : 0 < b := mul_pos hms_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine uniformUnitBoundsOn_iff.2 ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos hb_pos _),
    (min_le_left _ _).trans (le_max_left _ _), fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hdt := (hsc x hx).fracDonaldsonTrudinger hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit
    have hsc_s := (hsc x hx).fracSobolevConjugate hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit
    have hψb : fracSobolevConjugateInv d s (Φ x) 1 ≤ b :=
      (hsc.uniformFracDTZeroBoundOn hd hs hΦ hℓ hℓm hm_crit hb).2 x hx
    have h1_le : 1 ≤ MeasureTheory.fracSobolevConjugate d s (Φ x) b := by
      have hmon := (strictMonoOn_fracSobolevConjugate (hΦ.isNFunction x) hdt).monotoneOn
        (fracSobolevConjugateInv_nonneg (hΦ.isNFunction x) 1) hb_pos.le hψb
      rwa [fracSobolevConjugate_fracSobolevConjugateInv (hΦ.isNFunction x) hdt, abs_one] at hmon
    rcases le_or_gt b 1 with hb1 | hb1
    · have hmon := (strictMonoOn_fracSobolevConjugate (hΦ.isNFunction x) hdt).monotoneOn
        hb_pos.le zero_le_one hb1
      exact (min_le_left _ _).trans (h1_le.trans hmon)
    · have hsc1 := (hasScalingBounds_iff.1 hsc_s b hb_pos.le b⁻¹ (inv_pos.2 hb_pos).le).1
      rw [mul_inv_cancel₀ hb_pos.ne',
        simonenkoLower_of_le_one hℓs_pos (fracSobolevConjugateExp_mono hs hℓ hℓm hm_crit)
          (inv_pos.2 hb_pos).le (inv_le_one_of_one_le₀ hb1.le)] at hsc1
      have hlow : (b⁻¹) ^ fracSobolevConjugateExp d s m ≤
          MeasureTheory.fracSobolevConjugate d s (Φ x) 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1_le
          (Real.rpow_nonneg (inv_pos.2 hb_pos).le (fracSobolevConjugateExp d s m))
        rw [mul_one] at hmul
        exact hmul.trans hsc1
      rw [Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le] at hlow
      exact (min_le_right _ _).trans hlow
  · have hdt := (hsc x hx).fracDonaldsonTrudinger hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit
    have hsc_s := (hsc x hx).fracSobolevConjugate hd hs (hΦ.isNFunction x) hℓ hℓm hm_crit
    have hb_inv := (hsc x hx).fracSobolevConjugateInv_bounds hd hs (hΦ.isNFunction x) hℓ hℓm
      hm_crit zero_lt_one
    rw [Real.one_rpow, one_mul] at hb_inv
    have ha_le : a ≤ fracSobolevConjugateInv d s (Φ x) 1 :=
      (mul_le_mul_of_nonneg_left (uniform_nFunctionInv_one_bounds hΦ hℓ hℓm hsc hb hx).1
        hℓs_pos.le).trans hb_inv.1
    have h_le1 : MeasureTheory.fracSobolevConjugate d s (Φ x) a ≤ 1 := by
      have hmon := (strictMonoOn_fracSobolevConjugate (hΦ.isNFunction x) hdt).monotoneOn
        ha_pos.le (fracSobolevConjugateInv_nonneg (hΦ.isNFunction x) 1) ha_le
      rwa [fracSobolevConjugate_fracSobolevConjugateInv (hΦ.isNFunction x) hdt, abs_one] at hmon
    rcases le_or_gt 1 a with ha1 | ha1
    · have hmon := (strictMonoOn_fracSobolevConjugate (hΦ.isNFunction x) hdt).monotoneOn
        zero_le_one ha_pos.le ha1
      exact (hmon.trans h_le1).trans (le_max_left _ _)
    · have hsc1 := (hasScalingBounds_iff.1 hsc_s a ha_pos.le a⁻¹ (inv_pos.2 ha_pos).le).2
      rw [mul_inv_cancel₀ ha_pos.ne',
        simonenkoUpper_of_one_le (fracSobolevConjugateExp_mono hs hℓ hℓm hm_crit)
          ((one_le_inv₀ ha_pos).2 ha1.le)] at hsc1
      have h1 : MeasureTheory.fracSobolevConjugate d s (Φ x) 1 ≤
          (a⁻¹) ^ fracSobolevConjugateExp d s m := by
        have hinv_pos : 0 < (a⁻¹) ^ fracSobolevConjugateExp d s m :=
          Real.rpow_pos_of_pos (inv_pos.2 ha_pos) _
        have hmul := mul_le_mul_of_nonneg_left h_le1 hinv_pos.le
        rw [mul_one] at hmul
        exact hsc1.trans hmul
      rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le] at h1
      exact h1.trans (le_max_right _ _)

private lemma uniform_apply_mul_le_rpow {X : Type*} [MeasurableSpace X]
    {S : Set X} {A : X → ℝ → ℝ} {ℓA mA CA₁ CA₂ : ℝ} (hA : IsGenNFunction A)
    (hℓA : 0 < ℓA) (hℓmA : ℓA ≤ mA) (hscA : HasUniformScalingBoundsOn S A ℓA mA)
    (hbA : UniformUnitBoundsOn S A CA₁ CA₂) {k : ℝ} (hk : 0 < k) {x : X} (hx : x ∈ S)
    {t : ℝ} (ht : 1 ≤ |t|) :
    A x (k * t) ≤ CA₂ * max (k ^ ℓA) (k ^ mA) * |t| ^ mA := by
  have hCA₂ : 0 < CA₂ := lt_of_lt_of_le hbA.1 hbA.2.1
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
  have hAup := (hscA.sandwich_of_unitBounds hA hbA hx (k * t)).2
  rw [abs_mul, abs_of_pos hk] at hAup
  have hkt_up : simonenkoUpper ℓA mA (k * |t|) ≤
      simonenkoUpper ℓA mA k * simonenkoUpper ℓA mA |t| := by
    rcases le_or_gt k 1 with hk1 | hk1
    · rw [simonenkoUpper_of_le_one hℓA hℓmA hk.le hk1, simonenkoUpper_of_one_le hℓmA ht]
      rcases le_or_gt (k * |t|) 1 with hkt1 | hkt1
      · rw [simonenkoUpper_of_le_one hℓA hℓmA (mul_nonneg hk.le ht_pos.le) hkt1,
          Real.mul_rpow hk.le ht_pos.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hℓmA)
          (Real.rpow_nonneg hk.le _)
      · rw [simonenkoUpper_of_one_le hℓmA hkt1.le, Real.mul_rpow hk.le ht_pos.le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hk hk1 hℓmA) (Real.rpow_nonneg ht_pos.le _)
    · rw [simonenkoUpper_of_one_le hℓmA hk1.le, simonenkoUpper_of_one_le hℓmA ht,
        simonenkoUpper_of_one_le hℓmA (one_le_mul_of_one_le_of_one_le hk1.le ht),
        Real.mul_rpow hk.le ht_pos.le]
  rw [simonenkoUpper_of_one_le hℓmA ht] at hkt_up
  have hsup_k : simonenkoUpper ℓA mA k = max (k ^ ℓA) (k ^ mA) := by
    rcases le_or_gt k 1 with hk1 | hk1
    · rw [simonenkoUpper_of_le_one hℓA hℓmA hk.le hk1,
        max_eq_left (Real.rpow_le_rpow_of_exponent_ge hk hk1 hℓmA)]
    · rw [simonenkoUpper_of_one_le hℓmA hk1.le,
        max_eq_right (Real.rpow_le_rpow_of_exponent_le hk1.le hℓmA)]
  rw [hsup_k] at hkt_up
  exact hAup.trans ((mul_le_mul_of_nonneg_left hkt_up hCA₂.le).trans_eq (by ring))

private lemma essentialSlowGrowthOn_of_rpow_sandwich {X : Type*} {S : Set X} {A B : X → ℝ → ℝ}
    {M K₁ α p : ℝ} (hM : 0 ≤ M) (hK₁ : 1 ≤ K₁) (hαp : α < p)
    (hA_up : ∀ x ∈ S, ∀ t : ℝ, 1 ≤ |t| → A x t ≤ M * |t| ^ α)
    (hB_low : ∀ x ∈ S, ∀ t : ℝ, K₁ ≤ |t| → (|t| / K₁) ^ p ≤ B x t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ 0, ∀ x ∈ S, ∀ t : ℝ, T ≤ |t| → A x t ≤ ε * B x t := by
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁
  let N : ℝ := M * K₁ ^ p
  have hN_nn : 0 ≤ N := mul_nonneg hM (Real.rpow_nonneg hK₁_pos.le _)
  have htend : Tendsto (fun t : ℝ ↦ N * t ^ (-(p - α))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.2 hαp)).const_mul N
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 htend) ε hε
  let T : ℝ := max (max T₀ K₁) 1
  refine ⟨T, zero_le_one.trans (le_max_right _ _), fun x hx t ht ↦ ?_⟩
  have ht_ge1 : 1 ≤ |t| := (le_max_right _ _).trans ht
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht_ge1
  have ht_geK : K₁ ≤ |t| := ((le_max_right T₀ K₁).trans (le_max_left _ _)).trans ht
  have ht_geT₀ : T₀ ≤ |t| := ((le_max_left T₀ K₁).trans (le_max_left _ _)).trans ht
  have hB_ge : (|t| / K₁) ^ p ≤ B x t := hB_low x hx t ht_geK
  have hpow_mul : |t| ^ (-(p - α)) * |t| ^ p = |t| ^ α := by
    rw [← Real.rpow_add ht_pos]; ring_nf
  have hscaled : A x t ≤ N * |t| ^ (-(p - α)) * B x t := by
    calc A x t ≤ M * |t| ^ α := hA_up x hx t ht_ge1
      _ = N * |t| ^ (-(p - α)) * (|t| ^ p / K₁ ^ p) := by
          dsimp only [N]; rw [← hpow_mul]; field_simp [hK₁_pos.ne']
      _ = N * |t| ^ (-(p - α)) * (|t| / K₁) ^ p := by rw [Real.div_rpow ht_pos.le hK₁_pos.le]
      _ ≤ N * |t| ^ (-(p - α)) * B x t :=
          mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hN_nn (Real.rpow_nonneg ht_pos.le _))
  have h_eps : N * |t| ^ (-(p - α)) ≤ ε := by
    have hdist := hT₀ |t| ht_geT₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hN_nn (Real.rpow_nonneg ht_pos.le _))]
      at hdist
    exact hdist.le
  exact hscaled.trans (mul_le_mul_of_nonneg_right h_eps
    ((Real.rpow_nonneg (div_nonneg ht_pos.le hK₁_pos.le) _).trans hB_ge))

/-- General `EssentialSlowGrowthOn` criterion when `A` has upper scaling `mA`, uniform upper unit
bound `CA₂`, and `B` dominates `( |t| / K₁ ) ^ p` near infinity with `mA < p`. -/
theorem essentialSlowGrowthOn_of_upperScaling_lt_rpow {X : Type*} [MeasurableSpace X]
    {S : Set X} {A B : X → ℝ → ℝ} {ℓA mA CA₁ CA₂ K₁ p : ℝ} (hA : IsGenNFunction A)
    (hℓA : 0 < ℓA) (hℓmA : ℓA ≤ mA) (hscA : HasUniformScalingBoundsOn S A ℓA mA)
    (hbA : UniformUnitBoundsOn S A CA₁ CA₂) (hK₁ : 1 ≤ K₁) (hmp : mA < p)
    (hB_low : ∀ x ∈ S, ∀ t : ℝ, K₁ ≤ |t| → (|t| / K₁) ^ p ≤ B x t) :
    EssentialSlowGrowthOn S A B := fun k hk ε hε ↦ by
  have hCA₂ : 0 < CA₂ := lt_of_lt_of_le hbA.1 hbA.2.1
  let M : ℝ := CA₂ * max (k ^ ℓA) (k ^ mA)
  have hM : 0 ≤ M := by positivity
  obtain ⟨T, hT, hbd⟩ := essentialSlowGrowthOn_of_rpow_sandwich hM hK₁ hmp
    (A := fun x t ↦ A x (k * t)) (B := B)
    (fun x hx t ht ↦ uniform_apply_mul_le_rpow hA hℓA hℓmA hscA hbA hk hx ht)
    hB_low hε
  exact ⟨T, hT, hbd⟩

/-- Slow-growth domination `Φ ≺≺_S Φ^*` whenever `s * ℓ < d`, `m < ℓ_*`, and `Φ` has
`UniformFracDTZeroBoundOn` and `UniformUnitBoundsOn` (no `s * m < d` needed!). -/
theorem HasUniformScalingBoundsOn.essentialSlowGrowthOn_fracSobolevConjugate
    {X : Type*} [MeasurableSpace X] {S : Set X} {Φ : X → ℝ → ℝ}
    {d : ℕ} {s ℓ m C₁ C₂ K₀ : ℝ} (hd : 0 < d) (hs : 0 < s) (hΦ : IsGenNFunction Φ)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hℓ_crit : s * ℓ < (d : ℝ))
    (hm_lt : m < fracSobolevConjugateExp d s ℓ)
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) (hb : UniformUnitBoundsOn S Φ C₁ C₂)
    (hdt : FracDonaldsonTrudingerOn S d s Φ) (hK₀ : UniformFracDTZeroBoundOn S d s Φ K₀) :
    EssentialSlowGrowthOn S Φ fun x ↦ MeasureTheory.fracSobolevConjugate d s (Φ x) :=
  essentialSlowGrowthOn_of_upperScaling_lt_rpow hΦ hℓ hℓm hsc hb (le_max_left 1 K₀) hm_lt
    fun x hx _ ht ↦ (hsc x hx).rpow_le_fracSobolevConjugate_of_inv_one_le hd hs (hΦ.isNFunction x)
      hℓ hℓm hℓ_crit (hdt x hx) (hK₀.2 x hx) ht

/-- Generalized $N$-function and Simonenko/unit structure for variable-exponent auxiliary power
functions `R x t = (p x)⁻¹ * |t| ^ (p x)`. -/
theorem rpow_var_isGenNFunction {X : Type*} [MeasurableSpace X] {S : Set X} {p : X → ℝ}
    {r_lo r_hi : ℝ} (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable p)
    (hp_bd : ∀ x ∈ S, r_lo ≤ p x ∧ p x ≤ r_hi) (hp_all : ∀ x : X, 1 < p x) :
    IsGenNFunction (fun x t ↦ (p x)⁻¹ * |t| ^ p x) ∧
      HasUniformScalingBoundsOn S (fun x t ↦ (p x)⁻¹ * |t| ^ p x) r_lo r_hi ∧
      UniformUnitBoundsOn S (fun x t ↦ (p x)⁻¹ * |t| ^ p x) r_hi⁻¹ r_lo⁻¹ := by
  have hr_lo_pos : 0 < r_lo := zero_lt_one.trans hr_lo
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans_le hlo_hi
  refine ⟨isGenNFunction_iff.2 ⟨fun _ ↦ hp_meas.inv.mul (measurable_const.pow hp_meas),
    fun x ↦ ?_⟩, hasUniformScalingBoundsOn_iff.2 fun x hx ↦ hasScalingBounds_iff.2
    fun t _ τ hτ ↦ ?_, uniformUnitBoundsOn_iff.2 ?_⟩
  · simpa [div_eq_inv_mul] using isNFunction_rpow_div (hp_all x)
  · obtain ⟨hp_lo, hp_hi⟩ := hp_bd x hx
    have hp_pos : 0 < p x := hr_lo_pos.trans_le hp_lo
    have hmul : (p x)⁻¹ * |t * τ| ^ p x = τ ^ p x * ((p x)⁻¹ * |t| ^ p x) := by
      rw [abs_mul, abs_of_nonneg hτ, Real.mul_rpow (abs_nonneg t) hτ]
      ring
    have hrpow_nn : 0 ≤ (p x)⁻¹ * |t| ^ p x :=
      mul_nonneg (inv_nonneg.2 hp_pos.le) (Real.rpow_nonneg (abs_nonneg t) _)
    rw [hmul]
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · rw [simonenkoLower_of_le_one hr_lo_pos hlo_hi hτ hτ1,
        simonenkoUpper_of_le_one hr_lo_pos hlo_hi hτ hτ1]
      exact ⟨mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge' hτ hτ1 hp_pos.le hp_hi) hrpow_nn,
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge' hτ hτ1 hr_lo_pos.le hp_lo) hrpow_nn⟩
    · rw [simonenkoLower_of_one_le hlo_hi hτ1.le, simonenkoUpper_of_one_le hlo_hi hτ1.le]
      exact ⟨mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hτ1.le hp_lo) hrpow_nn,
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hτ1.le hp_hi) hrpow_nn⟩
  · refine ⟨inv_pos.2 hr_hi_pos, (inv_le_inv₀ hr_hi_pos hr_lo_pos).2 hlo_hi, fun x hx ↦ ?_⟩
    obtain ⟨hp_lo, hp_hi⟩ := hp_bd x hx
    have hp_pos : 0 < p x := hr_lo_pos.trans_le hp_lo
    simp only [abs_one, Real.one_rpow, mul_one]
    exact ⟨(inv_le_inv₀ hr_hi_pos hp_pos).2 hp_hi, (inv_le_inv₀ hp_pos hr_lo_pos).2 hp_lo⟩

/-- Superlinear composition domination `(R_x ∘ Φ_x) ≺≺_S Φ^*` whenever
`1 < r⁻ ≤ p x ≤ r⁺ < ℓ_* / m`, `s * ℓ < d`, and `Φ` satisfies uniform Simonenko, `(ℬ_f)`,
and zero-level Donaldson--Trudinger bounds. -/
theorem HasUniformScalingBoundsOn.rpow_comp_essentialSlowGrowthOn
    {X : Type*} [MeasurableSpace X] {S : Set X} {Φ : X → ℝ → ℝ} {p : X → ℝ}
    {d : ℕ} {s ℓ m C₁ C₂ K₀ r_lo r_hi : ℝ} (hd : 0 < d) (hs : 0 < s) (hΦ : IsGenNFunction Φ)
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hℓ_crit : s * ℓ < (d : ℝ)) (hr_lo : 1 < r_lo)
    (hmr_lt : r_hi * m < fracSobolevConjugateExp d s ℓ)
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) (hb : UniformUnitBoundsOn S Φ C₁ C₂)
    (hdt : FracDonaldsonTrudingerOn S d s Φ) (hK₀ : UniformFracDTZeroBoundOn S d s Φ K₀)
    (hp_bd : ∀ x ∈ S, r_lo ≤ p x ∧ p x ≤ r_hi) :
    EssentialSlowGrowthOn S (fun x t ↦ (p x)⁻¹ * |Φ x t| ^ p x)
      (fun x ↦ MeasureTheory.fracSobolevConjugate d s (Φ x)) := by
  have hm : 0 < m := hℓ.trans_le hℓm
  have hr_lo_pos : 0 < r_lo := zero_lt_one.trans hr_lo
  intro k hk ε hε
  let D : ℝ := C₂ * max (k ^ ℓ) (k ^ m)
  let M : ℝ := r_lo⁻¹ * (max 1 D) ^ r_hi
  have hM : 0 ≤ M := by positivity
  obtain ⟨T, hT, hbd⟩ := essentialSlowGrowthOn_of_rpow_sandwich hM (le_max_left 1 K₀) hmr_lt
    (A := fun x t ↦ (p x)⁻¹ * |Φ x (k * t)| ^ p x)
    (B := fun x ↦ MeasureTheory.fracSobolevConjugate d s (Φ x))
    (fun x hx t ht ↦ by
      obtain ⟨hp_lo, hp_hi⟩ := hp_bd x hx
      have hp_pos : 0 < p x := hr_lo_pos.trans_le hp_lo
      have hΦ_nn : 0 ≤ Φ x (k * t) := (hΦ.isNFunction x).nonneg _
      have hΦ_up : Φ x (k * t) ≤ D * |t| ^ m :=
        uniform_apply_mul_le_rpow hΦ hℓ hℓm hsc hb hk hx ht
      have ht_m : 1 ≤ |t| ^ m := Real.one_le_rpow ht hm.le
      have hbase_ge1 : 1 ≤ max 1 D * |t| ^ m :=
        one_le_mul_of_one_le_of_one_le (le_max_left 1 D) ht_m
      have hΦ_le : Φ x (k * t) ≤ max 1 D * |t| ^ m :=
        hΦ_up.trans (mul_le_mul_of_nonneg_right (le_max_right 1 D) (zero_le_one.trans ht_m))
      rw [abs_of_nonneg hΦ_nn]
      have hrpow1 : Φ x (k * t) ^ p x ≤ (max 1 D * |t| ^ m) ^ p x :=
        Real.rpow_le_rpow hΦ_nn hΦ_le hp_pos.le
      have hrpow2 : (max 1 D * |t| ^ m) ^ p x ≤ (max 1 D * |t| ^ m) ^ r_hi :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hp_hi
      have hrpow3 : (max 1 D * |t| ^ m) ^ r_hi = (max 1 D) ^ r_hi * |t| ^ (r_hi * m) := by
        rw [Real.mul_rpow (zero_le_one.trans (le_max_left 1 D)) (zero_le_one.trans ht_m),
          ← Real.rpow_mul (abs_nonneg t), mul_comm m r_hi]
      have hpinv : (p x)⁻¹ ≤ r_lo⁻¹ := (inv_le_inv₀ hp_pos hr_lo_pos).2 hp_lo
      calc (p x)⁻¹ * Φ x (k * t) ^ p x
          ≤ r_lo⁻¹ * (max 1 D * |t| ^ m) ^ r_hi :=
            mul_le_mul hpinv (hrpow1.trans hrpow2) (Real.rpow_nonneg hΦ_nn _)
              (inv_nonneg.2 hr_lo_pos.le)
        _ = M * |t| ^ (r_hi * m) := by rw [hrpow3]; ring)
    (fun x hx t ht ↦ (hsc x hx).rpow_le_fracSobolevConjugate_of_inv_one_le hd hs (hΦ.isNFunction x)
      hℓ hℓm hℓ_crit (hdt x hx) (hK₀.2 x hx) ht)
    hε
  exact ⟨T, hT, hbd⟩

end SpatialScalingAndComparison

/-! ### 4. Positive and sharpness witnesses -/

section Witnesses

/-- In `d = 3`, `s = 1/2`, and `p = 2`, the fractional Sobolev conjugate exponent is `3`. -/
theorem fracSobolevConjugateExp_three_half_two :
    fracSobolevConjugateExp 3 (1 / 2 : ℝ) 2 = 3 := by
  norm_num [fracSobolevConjugateExp_def]

/-- Double-power $N$-function `t ↦ |t| ^ 2 / 2 + |t| ^ 4 / 4` satisfies `HasScalingBounds` `(2, 4)`
and `FracDonaldsonTrudinger 3 (3/4)` even though `s * m = 3 ≥ 3` (`s * ℓ < d ≤ s * m`)! -/
theorem exists_fracDonaldsonTrudinger_of_supercritical_upper :
    ∃ Φ : ℝ → ℝ, IsNFunction Φ ∧ HasScalingBounds Φ 2 4 ∧
      (3 / 4 : ℝ) * 2 < 3 ∧ 3 ≤ (3 / 4 : ℝ) * 4 ∧
      fracSobolevConjugateExp 3 (3 / 4 : ℝ) 2 = 4 ∧
      FracDonaldsonTrudinger 3 (3 / 4 : ℝ) Φ := by
  let Φ : ℝ → ℝ := fun t ↦ |t| ^ (2 : ℝ) / 2 + |t| ^ (4 : ℝ) / 4
  have h2 := isNFunction_rpow_div (by norm_num : (1 : ℝ) < 2)
  have h4 := isNFunction_rpow_div (by norm_num : (1 : ℝ) < 4)
  have hΦ : IsNFunction Φ := by
    refine isNFunction_iff.2 ⟨fun t ↦ by simp [Φ], h2.convexOn.add h4.convexOn, fun t ↦ ?_, ?_, ?_⟩
    · have h2_nn : 0 ≤ |t| ^ (2 : ℝ) / 2 := h2.nonneg t
      have h4_nn : 0 ≤ |t| ^ (4 : ℝ) / 4 := h4.nonneg t
      refine ⟨fun ht ↦ h2.eq_zero_iff.1 (by dsimp [Φ] at ht; linarith),
        fun h ↦ by simp [Φ, h]⟩
    · have h0 : Tendsto (fun t : ℝ ↦ |t| ^ (2 : ℝ) / 2 / t + |t| ^ (4 : ℝ) / 4 / t)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [add_zero] using
          h2.tendsto_div_nhdsWithin_zero.add h4.tendsto_div_nhdsWithin_zero
      refine h0.congr' (Eventually.of_forall fun t : ℝ ↦ ?_)
      dsimp only [Φ]
      ring
    · have ht_mono : ∀ t > 0, |t| ^ (2 : ℝ) / 2 / t ≤ Φ t / t := fun t ht ↦
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (h4.nonneg t)) ht.le
      exact tendsto_atTop_mono' atTop (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ht_mono t ht)
        h2.tendsto_div_atTop
  have hsc : HasScalingBounds Φ 2 4 := hasScalingBounds_iff.2 fun t _ τ hτ ↦ by
    have hmul : Φ (t * τ) = τ ^ (2 : ℝ) * (|t| ^ (2 : ℝ) / 2) +
        τ ^ (4 : ℝ) * (|t| ^ (4 : ℝ) / 4) := by
      dsimp only [Φ]
      rw [abs_mul, abs_of_nonneg hτ, Real.mul_rpow (abs_nonneg t) hτ,
        Real.mul_rpow (abs_nonneg t) hτ]
      ring
    have h2_nn : 0 ≤ |t| ^ (2 : ℝ) / 2 := h2.nonneg t
    have h4_nn : 0 ≤ |t| ^ (4 : ℝ) / 4 := h4.nonneg t
    rw [hmul]
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · rw [simonenkoLower_of_le_one (by norm_num) (by norm_num) hτ hτ1,
        simonenkoUpper_of_le_one (by norm_num) (by norm_num) hτ hτ1]
      have hτ_le :=
        Real.rpow_le_rpow_of_exponent_ge' hτ hτ1 (by norm_num) (by norm_num : (2 : ℝ) ≤ 4)
      exact ⟨by dsimp only [Φ]; linarith [mul_le_mul_of_nonneg_right hτ_le h2_nn],
        by dsimp only [Φ]; linarith [mul_le_mul_of_nonneg_right hτ_le h4_nn]⟩
    · rw [simonenkoLower_of_one_le (by norm_num) hτ1.le,
        simonenkoUpper_of_one_le (by norm_num) hτ1.le]
      have hτ_le := Real.rpow_le_rpow_of_exponent_le hτ1.le (by norm_num : (2 : ℝ) ≤ 4)
      exact ⟨by dsimp only [Φ]; linarith [mul_le_mul_of_nonneg_right hτ_le h4_nn],
        by dsimp only [Φ]; linarith [mul_le_mul_of_nonneg_right hτ_le h2_nn]⟩
  have hdt : FracDonaldsonTrudinger 3 (3 / 4 : ℝ) Φ := by
    refine fracDonaldsonTrudinger_iff.2
      ⟨?_, hsc.lintegral_Ici_fracConjugateIntegrand_eq_top (by norm_num)
        hΦ (by norm_num) (by norm_num) (by norm_num)⟩
    have hinv_le : ∀ {τ : ℝ}, 0 < τ → nFunctionInv Φ τ ≤ (2 * τ) ^ (1 / 2 : ℝ) :=
      fun {τ} hτ ↦ by
        have h1 : |nFunctionInv Φ τ| ^ (2 : ℝ) / 2 ≤ τ := by
          have hle := le_add_of_nonneg_right (h4.nonneg (nFunctionInv Φ τ))
            (a := |nFunctionInv Φ τ| ^ (2 : ℝ) / 2)
          have heq := hΦ.apply_nFunctionInv hτ.le
          dsimp [Φ] at heq
          linarith
        rw [abs_of_nonneg (hΦ.nFunctionInv_nonneg τ)] at h1
        have hsq : nFunctionInv Φ τ ^ (2 : ℝ) ≤ 2 * τ := by linarith
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hΦ.nFunctionInv_nonneg τ) (2 : ℝ)) hsq
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_mul (hΦ.nFunctionInv_nonneg τ),
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have hint_dom : IntervalIntegrable (fun τ : ℝ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) * τ ^ (-3 / 4 : ℝ))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have h01 : IntervalIntegrable (fracConjugateIntegrand 3 (3 / 4 : ℝ) Φ) volume 0 1 := by
      refine IntervalIntegrable.mono_fun' hint_dom
        (((continuousOn_fracConjugateIntegrand hΦ).mono
          (by rw [uIoc_of_le zero_le_one]; exact fun _ hx ↦ hx.1)).aestronglyMeasurable
          measurableSet_uIoc)
        (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ ?_)
      dsimp only
      rw [uIoc_of_le zero_le_one] at hτ
      rw [Real.norm_of_nonneg (fracConjugateIntegrand_nonneg hΦ hτ.1.le),
        fracConjugateIntegrand_def]
      calc nFunctionInv Φ τ * τ ^ (-((((3 : ℕ) : ℝ) + 3 / 4) / (3 : ℕ)))
          ≤ (2 * τ) ^ (1 / 2 : ℝ) * τ ^ (-((((3 : ℕ) : ℝ) + 3 / 4) / (3 : ℕ))) :=
            mul_le_mul_of_nonneg_right (hinv_le hτ.1) (Real.rpow_nonneg hτ.1.le _)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * τ ^ (-3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hτ.1.le, mul_assoc, ← Real.rpow_add hτ.1]
            norm_num
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h01
  exact ⟨Φ, hΦ, hsc, by norm_num, by norm_num, by norm_num [fracSobolevConjugateExp_def], hdt⟩

/-- Sharpness negative witness: for `d = 3`, `s = 1/2`, and supercritical exponent `p = 10`
(`s * p = 5 > 3`), `FracDonaldsonTrudinger 3 (1/2) (fun t ↦ |t| ^ 10 / 10)` fails because the
tail integral converges. -/
theorem not_fracDonaldsonTrudinger_rpow_ten :
    ¬ FracDonaldsonTrudinger 3 (1 / 2 : ℝ) (fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10) := by
  intro hdt
  have hΦ := isNFunction_rpow_div (by norm_num : (1 : ℝ) < 10)
  have hinv_eq : ∀ {τ : ℝ}, 0 < τ →
      nFunctionInv (fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10) τ =
        (10 : ℝ) ^ (1 / 10 : ℝ) * τ ^ (1 / 10 : ℝ) :=
    fun {τ} hτ ↦ by
      have heq := hΦ.apply_nFunctionInv hτ.le
      rw [abs_of_nonneg (hΦ.nFunctionInv_nonneg τ)] at heq
      have hpow : nFunctionInv (fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10) τ ^ (10 : ℝ) = 10 * τ := by
        linarith
      have hr := congrArg (fun x : ℝ ↦ x ^ (1 / 10 : ℝ)) hpow
      rw [← Real.rpow_mul (hΦ.nFunctionInv_nonneg τ), show (10 : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
        Real.rpow_one, Real.mul_rpow (by norm_num) hτ.le] at hr
      exact hr
  have hint_tail : IntegrableOn
      (fracConjugateIntegrand 3 (1 / 2 : ℝ) (fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10)) (Ici 1) volume := by
    have hbase : IntegrableOn (fun τ : ℝ ↦ (10 : ℝ) ^ (1 / 10 : ℝ) * τ ^ (-16 / 15 : ℝ))
        (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-16 / 15 : ℝ) < -1) zero_lt_one).const_mul _
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hbase
    refine hbase.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ici
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
    rw [fracConjugateIntegrand_def, hinv_eq hτ_pos, mul_assoc, ← Real.rpow_add hτ_pos]
    norm_num
  have hlt_top :
      (∫⁻ τ in Ici (1 : ℝ),
          ENNReal.ofReal (fracConjugateIntegrand 3 (1 / 2 : ℝ)
            (fun t : ℝ ↦ |t| ^ (10 : ℝ) / 10) τ)) < ∞ := by
    have hfin := hint_tail.2
    refine lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ici
      fun τ hτ ↦ ?_)) hfin
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
      (fracConjugateIntegrand_nonneg hΦ (zero_le_one.trans hτ))]
  exact hlt_top.ne hdt.2

end Witnesses

end MeasureTheory
