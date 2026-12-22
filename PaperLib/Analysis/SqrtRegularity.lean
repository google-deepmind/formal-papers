/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Square-Root Regularity for Absolutely Continuous Functions

This module proves that if `K : ℝ → ℝ` is nonnegative and absolutely continuous on `[a, b]`
(`a ≤ b`) and satisfies the one-sided differential inequality
`deriv K t ≤ 2 * Real.sqrt (K t) * g t` almost everywhere on `[a, b]` for an interval-integrable
function `g` that is almost everywhere nonnegative on the zero locus `{t | K t = 0}`, then
`t ↦ Real.sqrt (K t)` is itself absolutely continuous on `[a, b]` with
`deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t` almost everywhere on `[a, b]`, even when `K` vanishes
on subsets of `[a, b]` or `g < 0` on `{t | 0 < K t}`.

The proof regularizes `w n t = Real.sqrt (K t + (1 / (n + 1 : ℝ)) ^ 2)`, applies Fermat's
interior minimum rule wherever `K t = 0`, establishes `L¹` integrability of the pointwise candidate
derivative via monotone convergence on negative parts using `max (g t) 0` as the integrable
upper bound, and passes to the limit by dominated convergence.

## Main declarations

- `AbsolutelyContinuousOnInterval.sqrt_of_ae_deriv_le_of_eq_zero` / `sqrt_of_ae_deriv_le`:
  absolute continuity and a.e. derivative bound for `t ↦ Real.sqrt (K t)` on `[a, b]`.
- `AbsolutelyContinuousOnInterval.sqrt_div_of_ae_deriv_le_of_eq_zero` / `sqrt_div_of_ae_deriv_le`:
  scaled version for `t ↦ Real.sqrt (2 * K t / m)` under
  `deriv K t ≤ Real.sqrt (2 * m * K t) * g t`.
- `AbsolutelyContinuousOnInterval.half_mul_sq_of_ae_deriv_le`: quadratic-energy converse for
  nonnegative absolutely continuous velocities.
- `AbsolutelyContinuousOnInterval.sqrt_sq_sub_one_witness`: zero-touching corner witness
  `K t = (t - 1) ^ 2` on `[0, 2]`.
- `AbsolutelyContinuousOnInterval.sqrt_deriv_le_sharpness_neg_bound`: sharpness counterexample
  showing `K t = 0 → 0 ≤ g t` cannot be dropped.

## References

* Nicholas Moehle, *Optimal Racing of an Energy-Limited Vehicle*, arXiv:2306.06419 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace AbsolutelyContinuousOnInterval

private lemma ae_mem_Ioo_of_restrict_Icc {a b : ℝ} :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_)
    (Set.Countable.measure_zero (by simp : ({a, b} : Set ℝ).Countable) _)
  simp only [Set.mem_ofPred_eq, not_imp, mem_Icc, mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ⟨⟨hat, htb⟩, ha | hb⟩
  · exact Or.inl (le_antisymm ha hat)
  · exact Or.inr (le_antisymm htb hb)

private lemma deriv_eq_zero_of_nonneg_of_eq_zero {K : ℝ → ℝ} {a b t : ℝ}
    (hK_nn : ∀ s ∈ Icc a b, 0 ≤ K s) (ht : t ∈ Ioo a b) (hKt : K t = 0)
    (hdiff : DifferentiableAt ℝ K t) : deriv K t = 0 := by
  have hmin : IsLocalMin K t := by
    refine Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ ?_
    simpa [hKt] using hK_nn s hs
  exact hmin.hasDerivAt_eq_zero hdiff.hasDerivAt

private lemma sqrt_ac_reg_step {K g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hK : AbsolutelyContinuousOnInterval K a b) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_zero : ∀ᵐ t ∂volume.restrict (Icc a b), K t = 0 → 0 ≤ g t)
    (hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv K t ≤ 2 * Real.sqrt (K t) * g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (K t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t := by
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let w : ℕ → ℝ → ℝ := fun n t ↦ Real.sqrt (K t + (eps n) ^ 2)
  let h : ℝ → ℝ := fun t ↦ if 0 < K t then deriv K t / (2 * Real.sqrt (K t)) else 0
  let α : ℕ → ℝ → ℝ := fun n t ↦ Real.sqrt (K t) / Real.sqrt (K t + (eps n) ^ 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by positivity
  have heps_anti : Antitone eps := fun m n hmn ↦ by
    dsimp [eps]
    exact inv_anti₀ (by positivity) (by gcongr)
  have heps_le_one : ∀ n : ℕ, eps n ≤ 1 := fun n ↦ by
    dsimp [eps]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heps_tendsto : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hw_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval (w n) a b := by
    intro n
    have hadd : AbsolutelyContinuousOnInterval (fun t ↦ K t + (eps n) ^ 2) a b :=
      hK.add (LipschitzWith.const ((eps n) ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hadd.comp_of_contDiffAt fun _ ⟨t, ht, hEq⟩ ↦ by
      have hpos : 0 < K t + (eps n) ^ 2 :=
        add_pos_of_nonneg_of_pos (hK_nn t (uIcc_of_le hab.le ▸ ht)) (sq_pos_of_pos (heps_pos n))
      exact hEq ▸ Real.contDiffAt_sqrt hpos.ne'
  have hK_diff_ae : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ K t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hK.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab.le ▸ hmem)
  have hgood : ∀ᵐ t ∂volume.restrict (Icc a b),
      t ∈ Ioo a b ∧ DifferentiableAt ℝ K t ∧ (K t = 0 → 0 ≤ g t) ∧
        deriv K t ≤ 2 * Real.sqrt (K t) * g t :=
    ae_mem_Ioo_of_restrict_Icc.and (hK_diff_ae.and (hg_zero.and hK_deriv))
  have hh_le_g : ∀ᵐ t ∂volume.restrict (Icc a b), h t ≤ g t := by
    filter_upwards [hgood] with t ⟨htIoo, _, hgt_zero, hd_le⟩
    dsimp [h]
    split_ifs with hKpos
    · exact (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hKpos))).mpr (by linarith)
    · have hKt0 : K t = 0 := le_antisymm (not_lt.mp hKpos) (hK_nn t ⟨htIoo.1.le, htIoo.2.le⟩)
      exact hgt_zero hKt0
  let gp : ℝ → ℝ := fun t ↦ max (g t) 0
  have hw_deriv_all : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ n : ℕ,
      HasDerivAt (w n) (α n t * h t) t ∧ deriv (w n) t = α n t * h t ∧
        deriv (w n) t ≤ gp t := by
    filter_upwards [hgood] with t ⟨htIoo, hdiff, _, hd_le⟩ n
    have hKt_nn : 0 ≤ K t := hK_nn t ⟨htIoo.1.le, htIoo.2.le⟩
    have hpos : 0 < K t + (eps n) ^ 2 :=
      add_pos_of_nonneg_of_pos hKt_nn (sq_pos_of_pos (heps_pos n))
    have hden_pos : 0 < Real.sqrt (K t + (eps n) ^ 2) := Real.sqrt_pos.mpr hpos
    have hderiv_wn : HasDerivAt (w n) (deriv K t / (2 * Real.sqrt (K t + (eps n) ^ 2))) t := by
      have hc := (Real.hasDerivAt_sqrt hpos.ne').comp t (hdiff.hasDerivAt.add_const ((eps n) ^ 2))
      exact hc.congr_deriv (by ring)
    have hval : deriv K t / (2 * Real.sqrt (K t + (eps n) ^ 2)) = α n t * h t := by
      rcases hKt_nn.eq_or_lt with hKt0 | hKt_pos
      · have hK0 : K t = 0 := hKt0.symm
        have hd0 : deriv K t = 0 := deriv_eq_zero_of_nonneg_of_eq_zero hK_nn htIoo hK0 hdiff
        simp [α, h, hK0, hd0]
      · have hsq_ne : Real.sqrt (K t) ≠ 0 := (Real.sqrt_pos.mpr hKt_pos).ne'
        simp only [α, h, hKt_pos, ↓reduceIte]
        field_simp [hsq_ne, hden_pos.ne']
    have hd_eq : HasDerivAt (w n) (α n t * h t) t := hval ▸ hderiv_wn
    have hα_nn : 0 ≤ α n t := div_nonneg (Real.sqrt_nonneg _) hden_pos.le
    have hα_le_one : α n t ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) hden_pos.le
    have h_le_gp : h t ≤ gp t := by
      dsimp [h, gp]
      split_ifs with hKpos
      · have hle_g : deriv K t / (2 * Real.sqrt (K t)) ≤ g t :=
          (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hKpos))).mpr (by linarith)
        exact hle_g.trans (le_max_left _ _)
      · exact le_max_right _ _
    have hwn_le_gp : α n t * h t ≤ gp t := by
      rcases le_total (h t) 0 with hneg | hpos_h
      · exact (mul_nonpos_of_nonneg_of_nonpos hα_nn hneg).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left hpos_h hα_le_one).trans h_le_gp
    exact ⟨hd_eq, hd_eq.deriv, hd_eq.deriv ▸ hwn_le_gp⟩
  have hw_deriv_int : ∀ n : ℕ, IntegrableOn (deriv (w n)) (Icc a b) volume := fun n ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp (hw_ac n).intervalIntegrable_deriv
  have hw_deriv_tendsto : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ deriv (w n) t) atTop (𝓝 (h t)) := by
    filter_upwards [ae_mem_Ioo_of_restrict_Icc, hw_deriv_all] with t htIoo h_all
    have hKt_nn : 0 ≤ K t := hK_nn t ⟨htIoo.1.le, htIoo.2.le⟩
    have h_fn_eq : (fun n ↦ deriv (w n) t) = fun n ↦ α n t * h t :=
      funext fun n ↦ (h_all n).2.1
    rw [h_fn_eq]
    rcases hKt_nn.eq_or_lt with hKt0 | hKt_pos
    · have hK0 : K t = 0 := hKt0.symm
      simp [α, h, hK0]
    · have hsq_pos : 0 < Real.sqrt (K t) := Real.sqrt_pos.mpr hKt_pos
      have hden_tend : Tendsto (fun n ↦ Real.sqrt (K t + (eps n) ^ 2)) atTop
          (𝓝 (Real.sqrt (K t))) := by
        have hcont : ContinuousAt (fun x ↦ Real.sqrt (K t + x ^ 2)) 0 := by fun_prop
        simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] using hcont.tendsto.comp heps_tendsto
      have hα_tend : Tendsto (fun n ↦ α n t) atTop (𝓝 1) := by
        have hd : Tendsto (fun n ↦ Real.sqrt (K t) / Real.sqrt (K t + eps n ^ 2)) atTop
            (𝓝 (Real.sqrt (K t) / Real.sqrt (K t))) :=
          tendsto_const_nhds.div hden_tend hsq_pos.ne'
        simpa only [α, div_self hsq_pos.ne'] using hd
      simpa using hα_tend.mul_const (h t)
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hw_deriv_int n).aestronglyMeasurable)
      hw_deriv_tendsto
  let hp : ℝ → ℝ := fun t ↦ max (h t) 0
  let hm : ℝ → ℝ := fun t ↦ max (-h t) 0
  have hhp_meas : AEStronglyMeasurable hp (volume.restrict (Icc a b)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hh_meas
  have hhm_meas : AEStronglyMeasurable hm (volume.restrict (Icc a b)) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hh_meas.neg
  have hg_icc : IntegrableOn g (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hg_int
  have hgp_icc : IntegrableOn gp (Icc a b) volume :=
    hg_icc.abs.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable hg_icc.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hhp_int : IntegrableOn hp (Icc a b) volume := by
    refine hgp_icc.mono' hhp_meas ?_
    filter_upwards [hh_le_g] with t hle
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (hle.trans (le_max_left _ _)) (le_max_right _ _)
  let C : ℝ := (∫ t in Icc a b, gp t) + Real.sqrt (K a) + 1
  have hw_neg_int : ∀ n : ℕ, IntegrableOn (fun t ↦ max (-deriv (w n) t) 0) (Icc a b) volume :=
    fun n ↦ (hw_deriv_int n).abs.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hw_deriv_int n).aestronglyMeasurable.neg)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hw_pos_int : ∀ n : ℕ, IntegrableOn (fun t ↦ max (deriv (w n) t) 0) (Icc a b) volume :=
    fun n ↦ (hw_deriv_int n).abs.mono'
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hw_deriv_int n).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hw_neg_bound : ∀ n : ℕ, ∫ t in Icc a b, max (-deriv (w n) t) 0 ≤ C := by
    intro n
    have hsplit : (fun t ↦ max (-deriv (w n) t) 0) =
        fun t ↦ max (deriv (w n) t) 0 - deriv (w n) t := by
      ext t
      rcases le_total (deriv (w n) t) 0 with hle | hge
      · rw [max_eq_left (neg_nonneg.mpr hle), max_eq_right hle, zero_sub]
      · rw [max_eq_right (neg_nonpos.mpr hge), max_eq_left hge, sub_self]
    rw [hsplit, integral_sub (hw_pos_int n) (hw_deriv_int n)]
    have hpos_le : ∫ t in Icc a b, max (deriv (w n) t) 0 ≤ ∫ t in Icc a b, gp t := by
      refine integral_mono_ae (hw_pos_int n) hgp_icc ?_
      filter_upwards [hw_deriv_all] with t h_all
      exact max_le (h_all n).2.2 (le_max_right _ _)
    have hftc : ∫ t in Icc a b, deriv (w n) t = w n b - w n a := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      exact (hw_ac n).integral_deriv_eq_sub
    have hwa_le : w n a ≤ Real.sqrt (K a) + 1 := by
      dsimp [w]
      have hKa : 0 ≤ K a := hK_nn a (left_mem_Icc.mpr hab.le)
      have hle_sq : K a + (eps n) ^ 2 ≤ (Real.sqrt (K a) + eps n) ^ 2 := by
        nlinarith [Real.mul_self_sqrt hKa, Real.sqrt_nonneg (K a), heps_pos n]
      calc Real.sqrt (K a + (eps n) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (K a) + eps n) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = Real.sqrt (K a) + eps n :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (heps_pos n).le)
        _ ≤ Real.sqrt (K a) + 1 := add_le_add_right (heps_le_one n) _
    have hwb_nn : 0 ≤ w n b := Real.sqrt_nonneg _
    dsimp [C]
    linarith
  let F : ℕ → ℝ → ENNReal := fun n t ↦ ENNReal.ofReal (α n t * hm t)
  have hF_eq : ∀ n : ℕ, (fun t ↦ F n t) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ENNReal.ofReal (max (-deriv (w n) t) 0) := by
    intro n
    filter_upwards [hw_deriv_all] with t h_all
    have hα_nn : 0 ≤ α n t := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp [F, hm]
    rw [(h_all n).2.1, neg_mul_eq_mul_neg, mul_max_of_nonneg _ _ hα_nn, mul_zero]
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) (volume.restrict (Icc a b)) := fun n ↦
    ((hw_neg_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).congr (hF_eq n).symm
  have hF_mono : ∀ᵐ t ∂volume.restrict (Icc a b), Monotone fun n ↦ F n t := by
    filter_upwards [ae_mem_Ioo_of_restrict_Icc] with t htIoo m n hmn
    have hKt_nn : 0 ≤ K t := hK_nn t ⟨htIoo.1.le, htIoo.2.le⟩
    have hhm_nn : 0 ≤ hm t := le_max_right _ _
    have hden_pos : 0 < Real.sqrt (K t + (eps n) ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hKt_nn (sq_pos_of_pos (heps_pos n)))
    have hden_le : Real.sqrt (K t + (eps n) ^ 2) ≤ Real.sqrt (K t + (eps m) ^ 2) := by
      refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
      exact sq_le_sq' (by linarith [heps_pos n, heps_anti hmn]) (heps_anti hmn)
    have hα_le : α m t ≤ α n t :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos hden_le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hα_le hhm_nn)
  have hF_tendsto : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ F n t) atTop (𝓝 (ENNReal.ofReal (hm t))) := by
    filter_upwards [hw_deriv_tendsto, hw_deriv_all] with t hdt h_all
    have hneg_tend : Tendsto (fun n ↦ ENNReal.ofReal (max (-deriv (w n) t) 0)) atTop
        (𝓝 (ENNReal.ofReal (hm t))) := by
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (max (-x) 0)) :=
        ENNReal.continuous_ofReal.comp (continuous_neg.max continuous_const)
      exact hcont.continuousAt.tendsto.comp hdt
    refine hneg_tend.congr fun n ↦ ?_
    have hα_nn : 0 ≤ α n t := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    dsimp [F, hm]
    rw [(h_all n).2.1, neg_mul_eq_mul_neg, mul_max_of_nonneg _ _ hα_nn, mul_zero]
  have hhm_lint_le : ∫⁻ t in Icc a b, ENNReal.ofReal (hm t) ≤ ENNReal.ofReal C := by
    have htend := lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_tendsto
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    rw [lintegral_congr_ae (hF_eq n)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_neg_int n)
      (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (hw_neg_bound n)
  have hhm_int : IntegrableOn hm (Icc a b) volume := by
    refine ⟨hhm_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun t ↦ ‖hm t‖ₑ) = fun t ↦ ENNReal.ofReal (hm t) := by
      ext t
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    rw [henorm]
    exact hhm_lint_le.trans_lt ENNReal.ofReal_lt_top
  have hh_icc : IntegrableOn h (Icc a b) volume := by
    have heq : h = fun t ↦ hp t - hm t := by
      ext t
      rcases le_total (h t) 0 with hle | hge
      · simp [hp, hm, hle]
      · simp [hp, hm, hge]
    rw [heq]
    exact hhp_int.sub hhm_int
  have hh_int : IntervalIntegrable h volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hh_icc
  have hsqrt_rep : ∀ t ∈ Icc a b, Real.sqrt (K t) = Real.sqrt (K a) + ∫ s in a..t, h s := by
    intro t ht
    have hat : uIoc a t ⊆ Icc a b := by
      rw [uIoc_of_le ht.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hbound : ∀ n : ℕ, ∀ᵐ s ∂volume, s ∈ uIoc a t → ‖deriv (w n) s‖ ≤ |h s| := by
      intro n
      have h_ae := (ae_restrict_iff' measurableSet_Icc).mp hw_deriv_all
      filter_upwards [h_ae] with s hs_icc hs_uIoc
      have hs_ab := hat hs_uIoc
      obtain ⟨_, hdeq, _⟩ := (hs_icc hs_ab) n
      have hα_nn : 0 ≤ α n s := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hα_le : α n s ≤ 1 := by
        have hKs : 0 ≤ K s := hK_nn s hs_ab
        have hden : 0 < Real.sqrt (K s + (eps n) ^ 2) :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hKs (sq_pos_of_pos (heps_pos n)))
        exact div_le_one_of_le₀ (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) hden.le
      rw [hdeq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα_nn]
      exact mul_le_of_le_one_left (abs_nonneg _) hα_le
    have hlim : ∀ᵐ s ∂volume, s ∈ uIoc a t →
        Tendsto (fun n ↦ deriv (w n) s) atTop (𝓝 (h s)) := by
      have h_ae := (ae_restrict_iff' measurableSet_Icc).mp hw_deriv_tendsto
      filter_upwards [h_ae] with s hs_icc hs_uIoc
      exact hs_icc (hat hs_uIoc)
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right ht.2
    have hint_tend : Tendsto (fun n ↦ ∫ s in a..t, deriv (w n) s) atTop (𝓝 (∫ s in a..t, h s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s ↦ |h s|)
        (Eventually.of_forall fun n ↦
          ((hw_deriv_int n).mono_set hat).aestronglyMeasurable)
        (Eventually.of_forall hbound)
        (hh_int.mono_set hsub).abs
        hlim
    have hint_eq : (fun n ↦ ∫ s in a..t, deriv (w n) s) = fun n ↦ w n t - w n a := by
      ext n
      exact ((hw_ac n).mono hsub).integral_deriv_eq_sub
    have hlhs_tend :
        Tendsto (fun n ↦ w n t - w n a) atTop (𝓝 (Real.sqrt (K t) - Real.sqrt (K a))) := by
      have hcont_t : ContinuousAt (fun x ↦ Real.sqrt (K t + x ^ 2)) 0 := by fun_prop
      have hcont_a : ContinuousAt (fun x ↦ Real.sqrt (K a + x ^ 2)) 0 := by fun_prop
      simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] using (hcont_t.tendsto.comp heps_tendsto).sub (hcont_a.tendsto.comp heps_tendsto)
    rw [hint_eq] at hint_tend
    have heq_sub : Real.sqrt (K t) - Real.sqrt (K a) = ∫ s in a..t, h s :=
      tendsto_nhds_unique hlhs_tend hint_tend
    linarith
  have hsqrt_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (K t)) a b := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ Real.sqrt (K a)) a b :=
      (LipschitzWith.const (Real.sqrt (K a))).lipschitzOnWith.absolutelyContinuousOnInterval
    have hint_ac : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, h s) a b :=
      hh_int.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
    refine (hconst.add hint_ac).congr fun t ht ↦ ?_
    exact (hsqrt_rep t (uIcc_of_le hab.le ▸ ht)).symm
  have hsqrt_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t := by
    have h_ae_int : ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s ↦ Real.sqrt (K a) + ∫ u in a..s, h u) (h t) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hh_int.ae_hasDerivAt_integral] with t ht hmem
      exact (ht (uIcc_of_le hab.le ▸ hmem) a left_mem_uIcc).const_add (Real.sqrt (K a))
    filter_upwards [ae_mem_Ioo_of_restrict_Icc, h_ae_int, hh_le_g] with t htIoo hd_int hle
    have hev : (fun s ↦ Real.sqrt (K s)) =ᶠ[𝓝 t] fun s ↦ Real.sqrt (K a) + ∫ u in a..s, h u := by
      filter_upwards [Icc_mem_nhds htIoo.1 htIoo.2] with s hs
      exact hsqrt_rep s hs
    have hd_sqrt : HasDerivAt (fun s ↦ Real.sqrt (K s)) (h t) t := hd_int.congr_of_eventuallyEq hev
    rw [hd_sqrt.deriv]
    exact hle
  exact ⟨hsqrt_ac, hsqrt_deriv⟩

/-- **Square-root regularity with zero-locus nonnegativity**: if `K : ℝ → ℝ` is nonnegative and
absolutely continuous on `[a, b]` (`a ≤ b`), `g` is interval integrable on `[a, b]`,
`K t = 0 → 0 ≤ g t` holds almost everywhere on `[a, b]`, and `deriv K t ≤ 2 * Real.sqrt (K t) * g t`
holds almost everywhere on `[a, b]`, then `t ↦ Real.sqrt (K t)` is absolutely continuous on `[a, b]`
and satisfies `deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t` almost everywhere on `[a, b]`. -/
theorem sqrt_of_ae_deriv_le_of_eq_zero {K g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hK : AbsolutelyContinuousOnInterval K a b) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_zero : ∀ᵐ t ∂volume.restrict (Icc a b), K t = 0 → 0 ≤ g t)
    (hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv K t ≤ 2 * Real.sqrt (K t) * g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (K t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨AbsolutelyContinuousOnInterval.refl _ _, ?_⟩
    rw [Icc_self, Measure.restrict_singleton]
    simp
  · exact sqrt_ac_reg_step hlt hK hK_nn hg_int hg_zero hK_deriv

/-- **Square-root regularity for absolutely continuous nonnegative functions**: if `K : ℝ → ℝ`
is nonnegative and absolutely continuous on `[a, b]` (`a ≤ b`), `g` is interval integrable and
almost everywhere nonnegative on `[a, b]`, and `deriv K t ≤ 2 * Real.sqrt (K t) * g t` holds
almost everywhere on `[a, b]`, then `t ↦ Real.sqrt (K t)` is absolutely continuous on `[a, b]` and
satisfies `deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t` almost everywhere on `[a, b]`. -/
theorem sqrt_of_ae_deriv_le {K g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hK : AbsolutelyContinuousOnInterval K a b) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ g t)
    (hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv K t ≤ 2 * Real.sqrt (K t) * g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (K t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t :=
  sqrt_of_ae_deriv_le_of_eq_zero hab hK hK_nn hg_int (hg_nn.mono fun _ h _ ↦ h) hK_deriv

/-- **Scaled square-root velocity recovery with zero-locus nonnegativity**: if `K : ℝ → ℝ` is
nonnegative and absolutely continuous on `[a, b]` (`a ≤ b`), `m > 0`, `g` is interval integrable on
`[a, b]`, `K t = 0 → 0 ≤ g t` holds almost everywhere on `[a, b]`, and
`deriv K t ≤ Real.sqrt (2 * m * K t) * g t` almost everywhere on `[a, b]`, then
`t ↦ Real.sqrt (2 * K t / m)` is absolutely continuous on `[a, b]` with
`deriv (fun t ↦ Real.sqrt (2 * K t / m)) t ≤ g t` almost everywhere on `[a, b]`. -/
theorem sqrt_div_of_ae_deriv_le_of_eq_zero {K g : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hK : AbsolutelyContinuousOnInterval K a b) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_zero : ∀ᵐ t ∂volume.restrict (Icc a b), K t = 0 → 0 ≤ g t)
    (hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv K t ≤ Real.sqrt (2 * m * K t) * g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (2 * K t / m)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (2 * K t / m)) t ≤ g t := by
  let Ktilde : ℝ → ℝ := fun t ↦ (2 / m) * K t
  have hKt_ac : AbsolutelyContinuousOnInterval Ktilde a b := hK.const_mul (2 / m)
  have hKt_nn : ∀ t ∈ Icc a b, 0 ≤ Ktilde t := fun t ht ↦
    mul_nonneg (div_nonneg zero_le_two hm.le) (hK_nn t ht)
  have hK_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ K t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hK.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  have hKt_zero : ∀ᵐ t ∂volume.restrict (Icc a b), Ktilde t = 0 → 0 ≤ g t := by
    filter_upwards [hg_zero] with t ht h0
    have h2m : (2 / m) ≠ 0 := div_ne_zero two_ne_zero hm.ne'
    exact ht ((mul_eq_zero.mp h0).resolve_left h2m)
  have hKt_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv Ktilde t ≤ 2 * Real.sqrt (Ktilde t) * g t := by
    filter_upwards [hK_deriv, hK_diff] with t ht hdiff
    have hderiv_eq : deriv Ktilde t = (2 / m) * deriv K t := deriv_const_mul (2 / m) hdiff
    have hsqrt_eq : 2 * Real.sqrt (Ktilde t) = (2 / m) * Real.sqrt (2 * m * K t) := by
      dsimp [Ktilde]
      rcases le_total (K t) 0 with hKle | hKge
      · have hKt_le : (2 / m) * K t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hKle
        have hKm_le : 2 * m * K t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hKle
        simp [Real.sqrt_eq_zero_of_nonpos hKt_le, Real.sqrt_eq_zero_of_nonpos hKm_le]
      · have h1 : (2 / m) * K t = (2 * m * K t) * (m⁻¹) ^ 2 := by field_simp [hm.ne']
        rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        field_simp [hm.ne']
    rw [hderiv_eq, hsqrt_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  simpa [Ktilde, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    sqrt_of_ae_deriv_le_of_eq_zero hab hKt_ac hKt_nn hg_int hKt_zero hKt_deriv

/-- **Scaled square-root velocity recovery**: if `K : ℝ → ℝ` is nonnegative and absolutely
continuous on `[a, b]` (`a ≤ b`), `m > 0`, `g` is interval integrable and almost everywhere
nonnegative on `[a, b]`, and `deriv K t ≤ Real.sqrt (2 * m * K t) * g t` almost everywhere on
`[a, b]`, then `t ↦ Real.sqrt (2 * K t / m)` is absolutely continuous on `[a, b]` with
`deriv (fun t ↦ Real.sqrt (2 * K t / m)) t ≤ g t` almost everywhere on `[a, b]`. -/
theorem sqrt_div_of_ae_deriv_le {K g : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hK : AbsolutelyContinuousOnInterval K a b) (hK_nn : ∀ t ∈ Icc a b, 0 ≤ K t)
    (hg_int : IntervalIntegrable g volume a b)
    (hg_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ g t)
    (hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv K t ≤ Real.sqrt (2 * m * K t) * g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (2 * K t / m)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), deriv (fun t ↦ Real.sqrt (2 * K t / m)) t ≤ g t :=
  sqrt_div_of_ae_deriv_le_of_eq_zero hab hm hK hK_nn hg_int (hg_nn.mono fun _ h _ ↦ h) hK_deriv

/-- **Quadratic-energy regularity converse**: if `v : ℝ → ℝ` is nonnegative and absolutely
continuous on `[a, b]` (`a ≤ b`) with `deriv v t ≤ g t` almost everywhere on `[a, b]` and
`0 ≤ m`, then `K t := (1 / 2) * m * (v t) ^ 2` is absolutely continuous on `[a, b]` and satisfies
`deriv K t ≤ Real.sqrt (2 * m * K t) * g t` almost everywhere on `[a, b]`. -/
theorem half_mul_sq_of_ae_deriv_le {v g : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hm : 0 ≤ m)
    (hv : AbsolutelyContinuousOnInterval v a b) (hv_nn : ∀ t ∈ Icc a b, 0 ≤ v t)
    (hv_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv v t ≤ g t) :
    AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2) * m * (v t) ^ 2) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        deriv (fun t ↦ (1 / 2) * m * (v t) ^ 2) t ≤
          Real.sqrt (2 * m * ((1 / 2) * m * (v t) ^ 2)) * g t := by
  have hsq : AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2) * m * (v t) ^ 2) a b := by
    have hvv : AbsolutelyContinuousOnInterval (fun t ↦ v t * v t) a b := hv.mul hv
    simpa only [sq] using hvv.const_mul ((1 / 2) * m)
  refine ⟨hsq, ?_⟩
  have hv_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ v t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hv.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab ▸ hmem)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hv_diff, hv_deriv] with t ht hdiff hle
  have hd : HasDerivAt (fun s ↦ (1 / 2) * m * (v s) ^ 2) (m * v t * deriv v t) t := by
    have h := ((hdiff.hasDerivAt.pow 2).const_mul ((1 / 2) * m))
    exact h.congr_deriv (by ring)
  rw [hd.deriv]
  have hsq_eq : Real.sqrt (2 * m * ((1 / 2) * m * (v t) ^ 2)) = m * v t := by
    rw [show 2 * m * ((1 / 2) * m * (v t) ^ 2) = (m * v t) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg hm (hv_nn t ht))
  rw [hsq_eq]
  exact mul_le_mul_of_nonneg_left hle (mul_nonneg hm (hv_nn t ht))

/-- **Zero-touching corner witness**: on `[0, 2]`, `K t = (t - 1) ^ 2` and `g t = 1` satisfy all
hypotheses of `sqrt_of_ae_deriv_le`, and `t ↦ Real.sqrt (K t)` is absolutely continuous on `[0, 2]`
with a.e. derivative `≤ 1`, despite not being differentiable at `t = 1`. -/
theorem sqrt_sq_sub_one_witness :
    let K : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    let g : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ K t) ∧
      AbsolutelyContinuousOnInterval K 0 2 ∧
      IntervalIntegrable g volume 0 2 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), 0 ≤ g t) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), deriv K t ≤ 2 * Real.sqrt (K t) * g t) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ Real.sqrt (K t)) 0 2 ∧
      ¬ DifferentiableAt ℝ (fun t ↦ Real.sqrt (K t)) 1 := by
  intro K g
  have hK_cont : ContDiffOn ℝ 1 K (uIcc 0 2) :=
    ((contDiff_id.sub contDiff_const).pow 2).contDiffOn
  have hK_ac : AbsolutelyContinuousOnInterval K 0 2 := hK_cont.absolutelyContinuousOnInterval
  have hK_nn : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ K t := fun t _ ↦ sq_nonneg _
  have hg_int : IntervalIntegrable g volume 0 2 := intervalIntegrable_const
  have hg_nn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), 0 ≤ g t :=
    Eventually.of_forall fun _ ↦ zero_le_one
  have hK_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      deriv K t ≤ 2 * Real.sqrt (K t) * g t := by
    refine Eventually.of_forall fun t ↦ ?_
    have hd : HasDerivAt K (2 * (t - 1)) t := by
      have h := (((hasDerivAt_id t).sub_const 1).pow 2)
      exact h.congr_deriv (by simp)
    rw [hd.deriv]
    dsimp [K, g]
    rw [Real.sqrt_sq_eq_abs, mul_one]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  have ⟨hsqrt_ac, _⟩ := sqrt_of_ae_deriv_le (by norm_num) hK_ac hK_nn hg_int hg_nn hK_deriv
  have hnot_diff : ¬ DifferentiableAt ℝ (fun t ↦ Real.sqrt (K t)) 1 := by
    have heq : (fun t ↦ Real.sqrt (K t)) = fun t ↦ |t - 1| := by
      ext t; exact Real.sqrt_sq_eq_abs _
    rw [heq]
    intro hdiff
    have hright : HasDerivWithinAt (fun t : ℝ ↦ |t - 1|) (1 : ℝ) (Ici 1) 1 := by
      refine (((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt).congr ?_ (by simp)
      intro t ht
      change |t - 1| = t - 1
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    have hleft : HasDerivWithinAt (fun t : ℝ ↦ |t - 1|) (-1 : ℝ) (Iic 1) 1 := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) (Iic 1) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt (s := Iic 1)
      refine hd.congr ?_ (by simp)
      intro t ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
    have h1 :=
      (hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 1)).derivWithin (uniqueDiffWithinAt_Ici 1)
    have h2 :=
      (hdiff.hasDerivAt.hasDerivWithinAt (s := Iic 1)).derivWithin (uniqueDiffWithinAt_Iic 1)
    have hr := hright.derivWithin (uniqueDiffWithinAt_Ici 1)
    have hl := hleft.derivWithin (uniqueDiffWithinAt_Iic 1)
    linarith
  exact ⟨hK_nn, hK_ac, hg_int, hg_nn, hK_deriv, hsqrt_ac, hnot_diff⟩

/-- **Sharpness counterexample for nonnegativity of `g`**: on `[0, 1]`, `K ≡ 0` and `g ≡ -1`
satisfy `deriv K t ≤ 2 * Real.sqrt (K t) * g t` everywhere, yet `deriv (Real.sqrt ∘ K) ≤ᵐ g` fails
because `0 ≤ᵐ g` is violated. -/
theorem sqrt_deriv_le_sharpness_neg_bound :
    let K : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ -1
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ K t) ∧
      AbsolutelyContinuousOnInterval K 0 1 ∧
      IntervalIntegrable g volume 0 1 ∧
      (∀ t : ℝ, deriv K t ≤ 2 * Real.sqrt (K t) * g t) ∧
      ¬ (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), deriv (fun t ↦ Real.sqrt (K t)) t ≤ g t) := by
  intro K g
  have hK_ac : AbsolutelyContinuousOnInterval K 0 1 :=
    (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨fun _ _ ↦ le_rfl, hK_ac, intervalIntegrable_const, fun t ↦ by simp [K, g], ?_⟩
  intro hae
  have hfalse : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), False := by
    filter_upwards [hae] with t ht
    simp only [K, g, Real.sqrt_zero, deriv_const'] at ht
    linarith
  have hzero : volume (Icc (0 : ℝ) 1) = 0 := by
    have h1 := ae_iff.mp hfalse
    simp at h1
  rw [Real.volume_Icc] at hzero
  simp at hzero

end AbsolutelyContinuousOnInterval
