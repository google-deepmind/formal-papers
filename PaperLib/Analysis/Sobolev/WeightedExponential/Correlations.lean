/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedExponential.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Sobolev.WeightedExponential.Laplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weighted Correlation Transfer and Sharpness Witnesses

Weighted autocorrelation transfer from `MemExpW1Infty ρ` to `MemExpW1InftyPos ρ₁` (`ρ₁ < ρ`,
`0 < ρ`), uniform-in-`ω` bounds on oscillatory cross-correlations, and active non-vacuity and
endpoint-sharpness witnesses.

## Main declarations

* `MeasureTheory.memExpW1InftyPos_autoCorr_of_memExpW1Infty`: autocorrelation transfer for `ρ₁ < ρ`.
* `MeasureTheory.exists_oscillatoryCrossCorr_bounds`: uniform-in-`ω` `expSupNorm` and
  `MemExpW1InftyPos` bounds for oscillatory cross-correlations.
* `MeasureTheory.memExpW1Infty_exp_neg_abs`, `MeasureTheory.memExpW1Infty_tent`,
  `MeasureTheory.memExpW1Infty_gaussian`: active positive witnesses.
* `MeasureTheory.not_memExpW1InftyPos_one`,
  `MeasureTheory.not_expBoundedOnIci_expNegAbs_autoCorr`: negative sharpness witnesses.

## References

* J. Douglas Wright, *A simple model of radiating solitary waves*, arXiv:2202.06339 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Section 4: Weighted autocorrelation and oscillatory cross-correlation transfer -/

section WeightedCorrelations

private lemma exp_neg_abs_add_abs_le {ρ ρ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ₁ < ρ)
    {t x y : ℝ} (ht : 0 ≤ t) (hxy : t ≤ |y| + |x|) :
    Real.exp (ρ₁ * t) * (Real.exp (-(ρ * |y|)) * Real.exp (-(ρ * |x|))) ≤
      Real.exp (-((ρ - max ρ₁ 0) * |x|)) := by
  set ρp : ℝ := max ρ₁ 0
  set ε : ℝ := ρ - ρp
  have hε : 0 < ε := sub_pos.mpr (max_lt hρ₁ hρ)
  have h1 : ρ₁ * t ≤ ρp * (|y| + |x|) :=
    (mul_le_mul_of_nonneg_right (le_max_left ρ₁ 0) ht).trans
      (mul_le_mul_of_nonneg_left hxy (le_max_right ρ₁ 0))
  have h2 : ε * |x| ≤ ε * (|y| + |x|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg y)) hε.le
  have hsum : ρ₁ * t + ε * |x| ≤ ρ * |y| + ρ * |x| := by
    have : ρp * (|y| + |x|) + ε * (|y| + |x|) = ρ * |y| + ρ * |x| := by dsimp only [ε]; ring
    linarith
  rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

private lemma exp_neg_mul_abs_le_of_weighted {ρ M : ℝ} {g : ℝ → ℝ} (x : ℝ)
    (h : Real.exp (ρ * |x|) * |g x| ≤ M) : |g x| ≤ M * Real.exp (-(ρ * |x|)) := by
  calc |g x| = (Real.exp (ρ * |x|) * |g x|) * Real.exp (-(ρ * |x|)) := by
        rw [mul_assoc, mul_comm |g x|, ← mul_assoc, Real.exp_neg,
          mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ M * Real.exp (-(ρ * |x|)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

private lemma memExpW1Infty_regularized_data {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ → ℝ}
    (hq : MemExpW1Infty ρ q) :
    ∃ (qRep q' : ℝ → ℝ) (M₀ M₁ : ℝ),
      Continuous qRep ∧ q =ᵐ[volume] qRep ∧ 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ x : ℝ, Real.exp (ρ * |x|) * |qRep x| ≤ M₀) ∧
      (∀ᵐ x ∂volume, Real.exp (ρ * |x|) * |q' x| ≤ M₁) ∧
      TauCeti.HasWeakLineDerivOn volume ⊤ qRep q' 1 ∧
      (∀ᵐ u ∂volume, HasDerivAt qRep (q' u) u) ∧
      (∀ x y : ℝ, |qRep x - qRep y| ≤ M₁ * |x - y|) := by
  obtain ⟨qRep, M₀, hqRep_cont, hqRep_ae, hqRep_bd⟩ := hq.continuous_rep
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (by simpa using hqRep_bd 0)
  obtain ⟨_, q', hweak, hq'_mem⟩ := memExpW1Infty_iff.mp (hq.congr_ae hqRep_ae)
  let U' := hq'_mem.toLp (fun x ↦ Real.exp (ρ * |x|) * q' x)
  have hq'_ae : ∀ᵐ x ∂volume, Real.exp (ρ * |x|) * |q' x| ≤ ‖U'‖ := by
    filter_upwards [hq'_mem.coeFn_toLp, Lp.ae_norm_le_norm_top U'] with x h1 h2
    rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h2; exact h2
  have hq'_unif : ∀ᵐ x ∂volume, |q' x| ≤ ‖U'‖ := hq'_ae.mono fun x hx ↦
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ.le
      (abs_nonneg x)))).trans hx
  have hderiv : ∀ᵐ u ∂volume, HasDerivAt qRep (q' u) u := by
    have hn (n : ℕ) : ∀ᵐ u, u ∈ Set.uIoc (-(n + 1 : ℝ)) (n + 1) → HasDerivAt qRep (q' u) u :=
      (hweak.mono (le_top : ⟨Set.Ioo (-(n + 1 : ℝ)) (n + 1), isOpen_Ioo⟩ ≤ ⊤)).ae_hasDerivAt
        hqRep_cont.continuousOn (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ rfl)) (by linarith)
    filter_upwards [ae_all_iff.2 hn] with u hu
    obtain ⟨n, hn_gt⟩ := exists_nat_gt |u|
    have habs := abs_lt.mp (hn_gt.trans (lt_add_one _))
    exact hu n (by rw [Set.uIoc_of_le (by linarith)]; exact ⟨habs.1, habs.2.le⟩)
  have hlip : ∀ x y : ℝ, |qRep x - qRep y| ≤ ‖U'‖ * |x - y| := by
    intro x y
    wlog hyx : y ≤ x generalizing x y
    · rw [abs_sub_comm (qRep x), abs_sub_comm x]; exact this y x (le_of_not_ge hyx)
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (max |x| |y|)
    have hx_lt : |x| < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn_gt.trans (lt_add_one _))
    have hy_lt : |y| < (n : ℝ) + 1 := (le_max_right _ _).trans_lt (hn_gt.trans (lt_add_one _))
    have hweak_n := hweak.mono (le_top : ⟨Set.Ioo (-(n + 1 : ℝ)) (n + 1), isOpen_Ioo⟩ ≤ ⊤)
    have hint_n : IntegrableOn q' (Set.Ioo (-(n + 1 : ℝ)) (n + 1)) volume :=
      (integrableOn_const (C := ‖U'‖) (by simp)).mono'
        hweak_n.locallyIntegrableOn_deriv.aestronglyMeasurable (ae_restrict_of_ae hq'_unif)
    have hx_mem : x ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1) := by
      have := abs_lt.mp hx_lt; exact ⟨by linarith, by linarith⟩
    have hy_mem : y ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1) := by
      have := abs_lt.mp hy_lt; exact ⟨by linarith, by linarith⟩
    rw [← hweak_n.integral_eq_sub hint_n hqRep_cont.continuousOn (Eventually.of_forall fun _ ↦ rfl)
      hy_mem hx_mem]
    have hint_yx : IntervalIntegrable q' volume y x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hyx).2
        (hint_n.mono_set (Set.Ioo_subset_Ioo hy_mem.1 hx_mem.2))
    calc |∫ s in y..x, q' s|
        ≤ ∫ s in y..x, |q' s| := intervalIntegral.abs_integral_le_integral_abs hyx
      _ = ∫ s in Set.Ioc y x, |q' s| := intervalIntegral.integral_of_le hyx
      _ ≤ ∫ _ in Set.Ioc y x, ‖U'‖ := setIntegral_mono_ae
          hint_yx.1.abs (integrableOn_const (by simp : volume (Set.Ioc y x) ≠ ⊤)) hq'_unif
      _ = ‖U'‖ * |x - y| := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal
            (sub_nonneg.mpr hyx), smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hyx), mul_comm]
  exact ⟨qRep, q', M₀, ‖U'‖, hqRep_cont, hqRep_ae, hM₀, norm_nonneg _, hqRep_bd, hq'_ae, hweak,
    hderiv, hlip⟩

/-- Weighted autocorrelation transfer: if `0 < ρ` and `MemExpW1Infty ρ q`, then for every
`ρ₁ < ρ` the autocorrelation `t ↦ ∫ x, q (x + t) * q x` belongs to `MemExpW1InftyPos ρ₁`. -/
theorem memExpW1InftyPos_autoCorr_of_memExpW1Infty {ρ ρ₁ : ℝ} {q : ℝ → ℝ}
    (hρ : 0 < ρ) (hq : MemExpW1Infty ρ q) (hρ₁ : ρ₁ < ρ) :
    MemExpW1InftyPos ρ₁ (fun t ↦ ∫ x : ℝ, q (x + t) * q x) := by
  obtain ⟨qRep, q', M₀, M₁, hqRep_cont, hqRep_ae, hM₀, hM₁, hqRep_bd, hq'_ae, hweak, hderiv,
    hlip⟩ := memExpW1Infty_regularized_data hρ hq
  have hqRep_le (x : ℝ) : |qRep x| ≤ M₀ * Real.exp (-(ρ * |x|)) :=
    exp_neg_mul_abs_le_of_weighted x (hqRep_bd x)
  have hqRep_unif (x : ℝ) : |qRep x| ≤ M₀ := (hqRep_le x).trans (mul_le_of_le_one_right hM₀
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le (abs_nonneg _)))))
  have hq'_le : ∀ᵐ x ∂volume, |q' x| ≤ M₁ * Real.exp (-(ρ * |x|)) :=
    hq'_ae.mono fun x hx ↦ exp_neg_mul_abs_le_of_weighted x hx
  have hqRep_int : Integrable (fun x : ℝ ↦ |qRep x|) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs hρ).const_mul M₀).mono' hqRep_cont.abs.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hqRep_le x)
  let A : ℝ → ℝ := fun t ↦ ∫ x : ℝ, q (x + t) * q x
  let A' : ℝ → ℝ := fun t ↦ ∫ x : ℝ, q' (x + t) * q x
  have hA_eq (t : ℝ) : A t = ∫ x : ℝ, qRep (x + t) * qRep x := integral_congr_ae (by
    filter_upwards [(measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
      hqRep_ae, hqRep_ae] with x h1 h2
    simp only [Function.comp_apply] at h1; rw [h1, h2])
  have hA'_eq (t : ℝ) : A' t = ∫ x : ℝ, q' (x + t) * qRep x :=
    integral_congr_ae (hqRep_ae.mono fun _ h2 ↦ by dsimp only; rw [h2])
  have hq'_meas : AEStronglyMeasurable q' volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hi_prod (t : ℝ) : Integrable (fun x ↦ qRep (x + t) * qRep x) volume :=
    (hqRep_int.const_mul M₀).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hqRep_unif _) (abs_nonneg _))
  have hA_deriv : ∀ t₀ : ℝ, HasDerivAt A (A' t₀) t₀ := fun t₀ ↦ by
    have hlip_F : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (M₁ * |qRep x|))
        (fun t ↦ qRep (x + t) * qRep x) Set.univ := Eventually.of_forall fun x ↦
      LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
        rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg hM₁ (abs_nonneg _)), ← sub_mul,
          abs_mul]
        have h1 : |qRep (x + t₁) - qRep (x + t₂)| * |qRep x| ≤ M₁ * |t₁ - t₂| * |qRep x| :=
          mul_le_mul_of_nonneg_right
            ((hlip (x + t₁) (x + t₂)).trans_eq (by
              rw [show x + t₁ - (x + t₂) = t₁ - t₂ by ring]))
            (abs_nonneg _)
        rw [Real.dist_eq]; linarith [h1])
    have hdiff_F : ∀ᵐ x ∂volume, HasDerivAt (fun t ↦ qRep (x + t) * qRep x)
        (q' (x + t₀) * qRep x) t₀ := by
      have hq := (measurePreserving_add_right volume
        t₀).quasiMeasurePreserving.tendsto_ae.eventually hderiv
      filter_upwards [hq] with x hx
      simpa using (hx.comp t₀ ((hasDerivAt_id t₀).const_add x)).mul_const (qRep x)
    have hF'_meas : AEStronglyMeasurable (fun x ↦ q' (x + t₀) * qRep x) volume :=
      (hq'_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume t₀).quasiMeasurePreserving).mul
        hqRep_cont.aestronglyMeasurable
    have hres := hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun t x ↦ qRep (x + t) * qRep x) (F' := fun x ↦ q' (x + t₀) * qRep x)
      Filter.univ_mem
      (Eventually.of_forall fun _ ↦ (hqRep_cont.comp (continuous_id.add continuous_const)).mul
        hqRep_cont |>.aestronglyMeasurable)
      (hi_prod t₀) hF'_meas hlip_F (hqRep_int.const_mul M₁) hdiff_F
    simpa only [← funext hA_eq, ← hA'_eq] using hres.2
  have hA_loc : LocallyLipschitzOn (Set.Ioi (0 : ℝ)) A :=
    (LipschitzWith.of_dist_le_mul (K := Real.nnabs (M₁ * ∫ x : ℝ, |qRep x|)) fun t₁ t₂ ↦ by
      rw [Real.dist_eq, hA_eq t₁, hA_eq t₂, Real.coe_nnabs,
        abs_of_nonneg (mul_nonneg hM₁ (integral_nonneg fun _ ↦ abs_nonneg _)),
        ← integral_sub (hi_prod t₁) (hi_prod t₂)]
      calc |∫ x : ℝ, qRep (x + t₁) * qRep x - qRep (x + t₂) * qRep x|
          ≤ ∫ x : ℝ, |qRep (x + t₁) * qRep x - qRep (x + t₂) * qRep x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, M₁ * |t₁ - t₂| * |qRep x| :=
            integral_mono_ae ((hi_prod t₁).sub (hi_prod t₂)).abs
              ((hqRep_int.const_mul (M₁ * |t₁ - t₂|)).congr (Eventually.of_forall fun _ ↦ by ring))
              (Eventually.of_forall fun x ↦ by
                dsimp only; rw [← sub_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  ((hlip (x + t₁) (x + t₂)).trans_eq (by
                    rw [show x + t₁ - (x + t₂) = t₁ - t₂ by ring]))
                  (abs_nonneg _))
        _ = M₁ * (∫ x : ℝ, |qRep x|) * |t₁ - t₂| := by rw [integral_const_mul]; ring
      ).locallyLipschitz.locallyLipschitzOn
  set ε : ℝ := ρ - max ρ₁ 0
  have hε : 0 < ε := sub_pos.mpr (max_lt hρ₁ hρ)
  have hint_eps : Integrable (fun x : ℝ ↦ Real.exp (-(ε * |x|))) volume :=
    TauCeti.integrable_exp_neg_mul_abs hε
  have hA_bd : ∀ t : ℝ, 0 < t → Real.exp (ρ₁ * t) * |A t| ≤ M₀ * M₀ * (2 / ε) := fun t ht ↦ by
    rw [hA_eq t, ← abs_of_pos (Real.exp_pos (ρ₁ * t)), ← abs_mul, ← integral_const_mul]
    calc |∫ x : ℝ, Real.exp (ρ₁ * t) * (qRep (x + t) * qRep x)|
        ≤ ∫ x : ℝ, |Real.exp (ρ₁ * t) * (qRep (x + t) * qRep x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (M₀ * M₀) * Real.exp (-(ε * |x|)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hint_eps.const_mul (M₀ * M₀)) (Eventually.of_forall fun x ↦ by
              dsimp only; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hxy : t ≤ |x + t| + |x| := by simpa [abs_of_pos ht] using abs_sub_le (x + t) 0 x
              calc Real.exp (ρ₁ * t) * (|qRep (x + t)| * |qRep x|)
                  ≤ (M₀ * M₀) * (Real.exp (ρ₁ * t) *
                      (Real.exp (-(ρ * |x + t|)) * Real.exp (-(ρ * |x|)))) := by
                    nlinarith [mul_le_mul (hqRep_le (x + t)) (hqRep_le x) (abs_nonneg _)
                      (mul_nonneg hM₀ (Real.exp_pos _).le), Real.exp_pos (ρ₁ * t)]
                _ ≤ (M₀ * M₀) * Real.exp (-(ε * |x|)) :=
                    mul_le_mul_of_nonneg_left (exp_neg_abs_add_abs_le hρ hρ₁ ht.le hxy)
                      (mul_nonneg hM₀ hM₀))
      _ = M₀ * M₀ * (2 / ε) := by
          rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hε]
  have hA'_bd : ∀ t : ℝ, 0 < t → Real.exp (ρ₁ * t) * |A' t| ≤ M₁ * M₀ * (2 / ε) := fun t ht ↦ by
    rw [hA'_eq t, ← abs_of_pos (Real.exp_pos (ρ₁ * t)), ← abs_mul, ← integral_const_mul]
    have hF' : Integrable (fun x ↦ q' (x + t) * qRep x) volume := (hqRep_int.const_mul M₁).mono'
      ((hq'_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume t).quasiMeasurePreserving).mul
        hqRep_cont.aestronglyMeasurable)
      ((measurePreserving_add_right volume t).quasiMeasurePreserving.tendsto_ae.eventually
        hq'_ae |>.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (abs_nonneg _)
            (Real.one_le_exp (mul_nonneg hρ.le (abs_nonneg _)))).trans hx) (abs_nonneg _))
    calc |∫ x : ℝ, Real.exp (ρ₁ * t) * (q' (x + t) * qRep x)|
        ≤ ∫ x : ℝ, |Real.exp (ρ₁ * t) * (q' (x + t) * qRep x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (M₁ * M₀) * Real.exp (-(ε * |x|)) :=
          integral_mono_ae (hF'.const_mul (Real.exp (ρ₁ * t))).abs
            (hint_eps.const_mul (M₁ * M₀))
            (((measurePreserving_add_right volume t).quasiMeasurePreserving.tendsto_ae.eventually
              hq'_le).mono fun x hx ↦ by
              dsimp only; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hxy : t ≤ |x + t| + |x| := by
                simpa [abs_of_pos ht] using abs_sub_le (x + t) 0 x
              calc Real.exp (ρ₁ * t) * (|q' (x + t)| * |qRep x|)
                  ≤ (M₁ * M₀) * (Real.exp (ρ₁ * t) *
                      (Real.exp (-(ρ * |x + t|)) * Real.exp (-(ρ * |x|)))) := by
                    nlinarith [mul_le_mul hx (hqRep_le x) (abs_nonneg _)
                      (mul_nonneg hM₁ (Real.exp_pos _).le), Real.exp_pos (ρ₁ * t)]
                _ ≤ (M₁ * M₀) * Real.exp (-(ε * |x|)) :=
                    mul_le_mul_of_nonneg_left (exp_neg_abs_add_abs_le hρ hρ₁ ht.le hxy)
                      (mul_nonneg hM₁ hM₀))
      _ = M₁ * M₀ * (2 / ε) := by
          rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hε]
  exact memExpW1InftyPos_of_locallyLipschitzOn hA_loc (Eventually.of_forall fun t _ ↦ hA_deriv t)
    ⟨_, hA_bd⟩ ⟨_, Eventually.of_forall hA'_bd⟩

private lemma oscKernel_norm_exp (ω t : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ω * t)

private lemma oscKernel_hasDerivAt (ω : ℝ) (ψ₀x : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ψ₀x).re)
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re t := by
  have hl : HasDerivAt (fun u : ℝ ↦ Complex.I * (ω : ℂ) * (u : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (Complex.I * (ω : ℂ))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by convert hl.cexp.mul_const ψ₀x using 1; ring)

private lemma oscKernel_lip (ω : ℝ) (ψ₀x : ℂ) (t₁ t₂ : ℝ) :
    |(Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) * ψ₀x).re -
        (Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) * ψ₀x).re| ≤ |ω| * ‖ψ₀x‖ * |t₁ - t₂| := by
  have hdc : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ψ₀x)
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x) t := fun t ↦ by
    have hl : HasDerivAt (fun u : ℝ ↦ Complex.I * (ω : ℂ) * (u : ℂ)) (Complex.I * (ω : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul (Complex.I * (ω : ℂ))
    convert hl.cexp.mul_const ψ₀x using 1; ring
  have hl_c : LipschitzWith ‖Complex.I * (ω : ℂ) * ψ₀x‖₊
      (fun u : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ψ₀x) :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hdc t).differentiableAt) fun t ↦ by
      rw [(hdc t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_mul, norm_mul,
        norm_mul, Complex.norm_I, one_mul, oscKernel_norm_exp, mul_one,
        norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hdist := hl_c.dist_le_mul t₁ t₂; rw [dist_eq_norm, Real.dist_eq] at hdist
  calc |(Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) * ψ₀x).re -
          (Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) * ψ₀x).re|
      = |(Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) * ψ₀x -
          Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) * ψ₀x).re| := by simp [Complex.sub_re]
    _ ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) * ψ₀x -
          Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) * ψ₀x‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Complex.I * (ω : ℂ) * ψ₀x‖ * |t₁ - t₂| := hdist
    _ = |ω| * ‖ψ₀x‖ * |t₁ - t₂| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma oscCross_prod_lip {ω M₀ M₁ : ℝ} {qRep : ℝ → ℝ}
    (hq_bd : ∀ x, |qRep x| ≤ M₀) (hq_lip : ∀ x y, |qRep x - qRep y| ≤ M₁ * |x - y|)
    (ψ₀x : ℂ) (x t₁ t₂ : ℝ) :
    |(Complex.exp (Complex.I * (ω : ℂ) * (t₁ : ℂ)) * ψ₀x).re * qRep (x - t₁) -
        (Complex.exp (Complex.I * (ω : ℂ) * (t₂ : ℂ)) * ψ₀x).re * qRep (x - t₂)| ≤
      (|ω| * M₀ + M₁) * ‖ψ₀x‖ * |t₁ - t₂| := by
  let h₁ : ℝ → ℝ := fun t ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re
  have hh₁_bd : |h₁ t₂| ≤ ‖ψ₀x‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, oscKernel_norm_exp, one_mul])
  have hq_lip' : |qRep (x - t₁) - qRep (x - t₂)| ≤ M₁ * |t₁ - t₂| :=
    (hq_lip (x - t₁) (x - t₂)).trans_eq
      (by rw [show x - t₁ - (x - t₂) = -(t₁ - t₂) by ring, abs_neg])
  calc |h₁ t₁ * qRep (x - t₁) - h₁ t₂ * qRep (x - t₂)|
      = |(h₁ t₁ - h₁ t₂) * qRep (x - t₁) + h₁ t₂ * (qRep (x - t₁) - qRep (x - t₂))| := by
        congr 1; ring
    _ ≤ |h₁ t₁ - h₁ t₂| * |qRep (x - t₁)| + |h₁ t₂| * |qRep (x - t₁) - qRep (x - t₂)| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (|ω| * ‖ψ₀x‖ * |t₁ - t₂|) * M₀ + ‖ψ₀x‖ * (M₁ * |t₁ - t₂|) :=
        add_le_add (mul_le_mul (oscKernel_lip ω ψ₀x t₁ t₂) (hq_bd _) (abs_nonneg _)
          (by positivity)) (mul_le_mul hh₁_bd hq_lip' (abs_nonneg _) (norm_nonneg _))
    _ = (|ω| * M₀ + M₁) * ‖ψ₀x‖ * |t₁ - t₂| := by ring

private lemma oscCross_deriv_integrand_le {ω M₀ M₁ : ℝ} {q'x : ℝ} (hq' : |q'x| ≤ M₁)
    (ψ₀x : ℂ) (t : ℝ) (qRx : ℝ) (hqR : |qRx| ≤ M₀) :
    |(Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re * qRx -
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re * q'x| ≤
      (|ω| * M₀ + M₁) * ‖ψ₀x‖ := by
  have hr1 : |(Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re| ≤
      |ω| * ‖ψ₀x‖ := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, oscKernel_norm_exp, mul_one,
      Complex.norm_real, Real.norm_eq_abs])
  have hr2 : |(Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀x).re| ≤ ‖ψ₀x‖ :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, oscKernel_norm_exp, one_mul])
  calc |_ - _| ≤ _ * |qRx| + _ * |q'x| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (|ω| * ‖ψ₀x‖) * M₀ + ‖ψ₀x‖ * M₁ :=
        add_le_add (mul_le_mul hr1 hqR (abs_nonneg _) (by positivity))
          (mul_le_mul hr2 hq' (abs_nonneg _) (norm_nonneg _))
    _ = (|ω| * M₀ + M₁) * ‖ψ₀x‖ := by ring

/-- Uniform-in-`ω` weighted half-line estimates and `MemExpW1InftyPos ρ₁` regularity for the
oscillatory cross-correlation
`j(t) = -(1 / ω) * ∫ x, (Complex.exp (Complex.I * ω * t) * ψ₀ x).re * q (x - t)`. -/
theorem exists_oscillatoryCrossCorr_bounds {ρ ρ₁ : ℝ} {q : ℝ → ℝ} {ψ₀ : ℝ → ℂ}
    (hρ : 0 < ρ) (hq : MemExpW1Infty ρ q)
    (hψ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume) (hρ₁ : ρ₁ < ρ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ {ω : ℝ}, ω ≠ 0 →
      let j : ℝ → ℝ := fun t ↦
        -(1 / ω) * ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q (x - t)
      Continuous j ∧ ExpBoundedOnIci ρ₁ j ∧ expSupNorm ρ₁ j ≤ C₀ / |ω| ∧
        MemExpW1InftyPos ρ₁ j ∧ Differentiable ℝ j ∧
        (∀ t : ℝ, 0 ≤ t → Real.exp (ρ₁ * t) * |deriv j t| ≤ C₀ + C₁ / |ω|) := by
  obtain ⟨qRep, q', M₀, M₁, hqRep_cont, hqRep_ae, hM₀, hM₁, hqRep_bd, hq'_ae, hweak, hderiv,
    hlip⟩ := memExpW1Infty_regularized_data hρ hq
  have hψ_int : Integrable ψ₀ volume :=
    memLp_one_iff_integrable.mp (memLp_of_memLp_top_exp_mul_abs hρ hψ le_rfl)
  let Uψ := hψ.toLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x)
  set Mψ : ℝ := ‖Uψ‖
  have hMψ : 0 ≤ Mψ := norm_nonneg _
  have hψ_le : ∀ᵐ x ∂volume, ‖ψ₀ x‖ ≤ Mψ * Real.exp (-(ρ * |x|)) := by
    filter_upwards [hψ.coeFn_toLp, Lp.ae_norm_le_norm_top Uψ] with x h1 h2
    rw [h1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    calc ‖ψ₀ x‖ = (Real.exp (ρ * |x|) * ‖ψ₀ x‖) * Real.exp (-(ρ * |x|)) := by
          rw [mul_assoc, mul_comm ‖ψ₀ x‖, ← mul_assoc, Real.exp_neg,
            mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
      _ ≤ Mψ * Real.exp (-(ρ * |x|)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hqRep_le (x : ℝ) : |qRep x| ≤ M₀ * Real.exp (-(ρ * |x|)) :=
    exp_neg_mul_abs_le_of_weighted x (hqRep_bd x)
  have hqRep_unif (x : ℝ) : |qRep x| ≤ M₀ := (hqRep_le x).trans (mul_le_of_le_one_right hM₀
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le (abs_nonneg _)))))
  have hq'_le : ∀ᵐ x ∂volume, |q' x| ≤ M₁ * Real.exp (-(ρ * |x|)) :=
    hq'_ae.mono fun x hx ↦ exp_neg_mul_abs_le_of_weighted x hx
  set ε : ℝ := ρ - max ρ₁ 0
  have hε : 0 < ε := sub_pos.mpr (max_lt hρ₁ hρ)
  have hint_eps : Integrable (fun x : ℝ ↦ Real.exp (-(ε * |x|))) volume :=
    TauCeti.integrable_exp_neg_mul_abs hε
  refine ⟨Mψ * M₀ * (2 / ε), by positivity, Mψ * M₁ * (2 / ε), by positivity, ?_⟩
  intro ω hω
  let j : ℝ → ℝ := fun t ↦
    -(1 / ω) * ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q (x - t)
  let I : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t)
  let I' : ℝ → ℝ := fun t ↦
    ∫ x : ℝ, ((Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re *
      qRep (x - t) -
      (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t))
  have hj_eq (t : ℝ) : j t = -(1 / ω) * I t := by
    dsimp only [j, I]; congr 1
    exact integral_congr_ae
      (((measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae_eq_comp hqRep_ae).mono
        fun x hx ↦ by
          dsimp only; simp only [Function.comp_apply, ← sub_eq_add_neg] at hx; rw [hx])
  have hq'_meas : AEStronglyMeasurable q' volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hF_meas (t : ℝ) : AEStronglyMeasurable
      (fun x ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t)) volume :=
    (Complex.reCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hψ_int.aestronglyMeasurable)).mul
      (hqRep_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hF_int (t : ℝ) : Integrable
      (fun x ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t)) volume :=
    (hψ_int.norm.const_mul M₀).mono' (hF_meas t) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M₀]
      exact mul_le_mul ((Complex.abs_re_le_norm _).trans
        (by rw [norm_mul, oscKernel_norm_exp, one_mul])) (hqRep_unif _) (abs_nonneg _)
        (norm_nonneg _))
  have hF'_meas (t : ℝ) : AEStronglyMeasurable (fun x ↦
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t) -
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t)) volume :=
    ((Complex.reCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hψ_int.aestronglyMeasurable)).mul
      (hqRep_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).sub
      ((Complex.reCLM.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul hψ_int.aestronglyMeasurable)).mul
        (hq'_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (-t)).quasiMeasurePreserving))
  have hF'_ae (t : ℝ) : ∀ᵐ x ∂volume,
      ‖(Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re *
          qRep (x - t) -
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t)‖ ≤
        (|ω| * M₀ + M₁) * ‖ψ₀ x‖ :=
    ((measurePreserving_add_right volume (-t)).quasiMeasurePreserving.tendsto_ae.eventually
      hq'_ae).mono fun x hx ↦ by
      have hq'1 : |q' (x - t)| ≤ M₁ := (le_mul_of_one_le_left (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg hρ.le (abs_nonneg _)))).trans
          (by simpa [sub_eq_add_neg] using hx)
      rw [Real.norm_eq_abs]
      exact oscCross_deriv_integrand_le hq'1 (ψ₀ x) t (qRep (x - t)) (hqRep_unif _)
  have hF'_int (t : ℝ) : Integrable (fun x ↦
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re *
          qRep (x - t) -
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t)) volume :=
    (hψ_int.norm.const_mul (|ω| * M₀ + M₁)).mono' (hF'_meas t) (hF'_ae t)
  have hI_deriv : ∀ t₀ : ℝ, HasDerivAt I (I' t₀) t₀ := fun t₀ ↦ by
    have hlip_F : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs ((|ω| * M₀ + M₁) * ‖ψ₀ x‖))
        (fun (t : ℝ) ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t))
        Set.univ := Eventually.of_forall fun x ↦
      LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun (t₁ t₂ : ℝ) ↦ by
        rw [Real.dist_eq, Real.coe_nnabs,
          abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact oscCross_prod_lip hqRep_unif hlip (ψ₀ x) x t₁ t₂)
    have hdiff_F : ∀ᵐ x ∂volume, HasDerivAt
        (fun (t : ℝ) ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t))
        ((Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) * ψ₀ x).re *
          qRep (x - t₀) -
          (Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) * ψ₀ x).re * q' (x - t₀)) t₀ := by
      have hq := (measurePreserving_add_right volume
        (-t₀)).quasiMeasurePreserving.tendsto_ae.eventually hderiv
      filter_upwards [hq] with x hx
      have h1 := oscKernel_hasDerivAt ω (ψ₀ x) t₀
      have h2 : HasDerivAt (fun (t : ℝ) ↦ qRep (x - t)) (-q' (x - t₀)) t₀ :=
        ((by simpa [sub_eq_add_neg] using hx : HasDerivAt qRep (q' (x - t₀)) (x - t₀)).comp
          t₀ ((hasDerivAt_id t₀).const_sub x)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun (t x : ℝ) ↦ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t))
      Filter.univ_mem (Eventually.of_forall hF_meas) (hF_int t₀) (hF'_meas t₀) hlip_F
      ((hψ_int.norm.const_mul (|ω| * M₀ + M₁)).congr (Eventually.of_forall fun _ ↦ by ring))
      hdiff_F).2
  have hj_deriv : ∀ t₀ : ℝ, HasDerivAt j (-(1 / ω) * I' t₀) t₀ := fun t₀ ↦ by
    rw [show j = fun t ↦ -(1 / ω) * I t from funext hj_eq]
    exact (hI_deriv t₀).const_mul (-(1 / ω))
  have hj_diff : Differentiable ℝ j := fun t ↦ (hj_deriv t).differentiableAt
  have hj_bd : ∀ t : ℝ, 0 ≤ t → Real.exp (ρ₁ * t) * |j t| ≤ (Mψ * M₀ * (2 / ε)) / |ω| := by
    intro t ht
    rw [hj_eq t, abs_mul, abs_neg, one_div, abs_inv, mul_left_comm, div_eq_mul_inv,
      mul_comm _ |ω|⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg ω))
    rw [← abs_of_pos (Real.exp_pos (ρ₁ * t)), ← abs_mul, ← integral_const_mul]
    calc |∫ x : ℝ, Real.exp (ρ₁ * t) *
            ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t))|
        ≤ ∫ x : ℝ, |Real.exp (ρ₁ * t) *
            ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * qRep (x - t))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (Mψ * M₀) * Real.exp (-(ε * |x|)) :=
          integral_mono_ae ((hF_int t).const_mul (Real.exp (ρ₁ * t))).abs
            (hint_eps.const_mul (Mψ * M₀)) (hψ_le.mono fun x hx ↦ by
              dsimp only; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have h1 : |(Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re| ≤
                  Mψ * Real.exp (-(ρ * |x|)) :=
                ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, oscKernel_norm_exp,
                  one_mul])).trans hx
              have hxy : t ≤ |x - t| + |x| := by
                simpa [abs_of_nonneg ht, add_comm, abs_sub_comm] using abs_sub_le x 0 (x - t)
              calc Real.exp (ρ₁ * t) *
                      (|(Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re| *
                        |qRep (x - t)|)
                  ≤ (Mψ * M₀) * (Real.exp (ρ₁ * t) *
                      (Real.exp (-(ρ * |x - t|)) * Real.exp (-(ρ * |x|)))) := by
                    nlinarith [mul_le_mul h1 (hqRep_le (x - t)) (abs_nonneg _)
                      (mul_nonneg hMψ (Real.exp_pos _).le), Real.exp_pos (ρ₁ * t)]
                _ ≤ (Mψ * M₀) * Real.exp (-(ε * |x|)) :=
                    mul_le_mul_of_nonneg_left (exp_neg_abs_add_abs_le hρ hρ₁ ht hxy)
                      (mul_nonneg hMψ hM₀))
      _ = Mψ * M₀ * (2 / ε) := by
          rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hε]
  have hj_deriv_bd : ∀ t : ℝ, 0 ≤ t →
      Real.exp (ρ₁ * t) * |deriv j t| ≤ Mψ * M₀ * (2 / ε) + Mψ * M₁ * (2 / ε) / |ω| := by
    intro t ht
    rw [(hj_deriv t).deriv, abs_mul, abs_neg, one_div, abs_inv,
      show Real.exp (ρ₁ * t) * (|ω|⁻¹ * |I' t|) = |ω|⁻¹ * (Real.exp (ρ₁ * t) * |I' t|) by ring]
    have hI'_bd : Real.exp (ρ₁ * t) * |I' t| ≤ |ω| * (Mψ * M₀ * (2 / ε)) + Mψ * M₁ * (2 / ε) := by
      rw [← abs_of_pos (Real.exp_pos (ρ₁ * t)), ← abs_mul]
      dsimp only [I']; rw [← integral_const_mul]
      calc |∫ x : ℝ, Real.exp (ρ₁ * t) *
              ((Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re *
                qRep (x - t) -
                (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t))|
          ≤ ∫ x : ℝ, |Real.exp (ρ₁ * t) *
              ((Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re *
                qRep (x - t) -
                (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (|ω| * (Mψ * M₀) + Mψ * M₁) * Real.exp (-(ε * |x|)) := by
            refine integral_mono_ae ((hF'_int t).const_mul (Real.exp (ρ₁ * t))).abs
              (hint_eps.const_mul (|ω| * (Mψ * M₀) + Mψ * M₁)) ?_
            have hq'_s := (measurePreserving_add_right volume
              (-t)).quasiMeasurePreserving.tendsto_ae.eventually hq'_le
            filter_upwards [hψ_le, hq'_s] with x hx hq'x
            have hq'x' : |q' (x - t)| ≤ M₁ * Real.exp (-(ρ * |x - t|)) := by
              simpa [sub_eq_add_neg] using hq'x
            have hxy : t ≤ |x - t| + |x| := by
              simpa [abs_of_nonneg ht, add_comm, abs_sub_comm] using abs_sub_le x 0 (x - t)
            have hr1 : |(Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
                ψ₀ x).re| ≤ |ω| * (Mψ * Real.exp (-(ρ * |x|))) :=
              ((Complex.abs_re_le_norm _).trans (by
                rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, oscKernel_norm_exp,
                  mul_one, Complex.norm_real, Real.norm_eq_abs])).trans
                (mul_le_mul_of_nonneg_left hx (abs_nonneg ω))
            have hr2 : |(Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re| ≤
                Mψ * Real.exp (-(ρ * |x|)) :=
              ((Complex.abs_re_le_norm _).trans (by
                rw [norm_mul, oscKernel_norm_exp, one_mul])).trans hx
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (ρ₁ * t) * |_ - _|
                ≤ Real.exp (ρ₁ * t) * (|ω| * (Mψ * Real.exp (-(ρ * |x|))) *
                    (M₀ * Real.exp (-(ρ * |x - t|))) +
                    (Mψ * Real.exp (-(ρ * |x|))) * (M₁ * Real.exp (-(ρ * |x - t|)))) := by
                  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
                  rw [abs_mul, abs_mul]
                  exact add_le_add (mul_le_mul hr1 (hqRep_le _) (abs_nonneg _) (by positivity))
                    (mul_le_mul hr2 hq'x' (abs_nonneg _) (by positivity))
              _ = (|ω| * (Mψ * M₀) + Mψ * M₁) * (Real.exp (ρ₁ * t) *
                    (Real.exp (-(ρ * |x - t|)) * Real.exp (-(ρ * |x|)))) := by ring
              _ ≤ (|ω| * (Mψ * M₀) + Mψ * M₁) * Real.exp (-(ε * |x|)) :=
                  mul_le_mul_of_nonneg_left (exp_neg_abs_add_abs_le hρ hρ₁ ht hxy) (by positivity)
        _ = |ω| * (Mψ * M₀ * (2 / ε)) + Mψ * M₁ * (2 / ε) := by
            rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hε]; ring
    calc |ω|⁻¹ * (Real.exp (ρ₁ * t) * |I' t|)
        ≤ |ω|⁻¹ * (|ω| * (Mψ * M₀ * (2 / ε)) + Mψ * M₁ * (2 / ε)) :=
          mul_le_mul_of_nonneg_left hI'_bd (inv_nonneg.mpr (abs_nonneg ω))
      _ = Mψ * M₀ * (2 / ε) + Mψ * M₁ * (2 / ε) / |ω| := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hω), one_mul]
          ring
  have hj_lip : LipschitzWith (Real.nnabs (|ω|⁻¹ * ((|ω| * M₀ + M₁) * ∫ x : ℝ, ‖ψ₀ x‖))) j :=
    lipschitzWith_of_nnNorm_deriv_le hj_diff fun t ↦ by
      rw [(hj_deriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs,
        abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_neg, one_div, abs_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg ω))
      calc |I' t| ≤ ∫ x : ℝ, ‖(Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ψ₀ x).re * qRep (x - t) -
              (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ x).re * q' (x - t)‖ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ, (|ω| * M₀ + M₁) * ‖ψ₀ x‖ :=
            integral_mono_ae (hF'_int t).norm (hψ_int.norm.const_mul _) (hF'_ae t)
        _ = (|ω| * M₀ + M₁) * ∫ x : ℝ, ‖ψ₀ x‖ := integral_const_mul _ _
  refine ⟨hj_diff.continuous,
    (expBoundedOnIci_iff ρ₁ j).mpr ⟨(Mψ * M₀ * (2 / ε)) / |ω|, hj_bd⟩, expSupNorm_le hj_bd,
    memExpW1InftyPos_of_locallyLipschitzOn hj_lip.locallyLipschitz.locallyLipschitzOn
      (Eventually.of_forall fun t _ ↦ (hj_diff t).hasDerivAt)
      ⟨_, fun t ht ↦ hj_bd t ht.le⟩
      ⟨_, Eventually.of_forall fun t ht ↦ hj_deriv_bd t ht.le⟩,
    hj_diff, hj_deriv_bd⟩

end WeightedCorrelations

/-! ### Section 5: Active non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `x ↦ Real.exp (-|x|)` belongs to `MemExpW1Infty 1`. -/
theorem memExpW1Infty_exp_neg_abs : MemExpW1Infty 1 (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hloc : LocallyLipschitzOn Set.univ (fun x : ℝ ↦ Real.exp (-|x|)) := by
    have hlip_exp : LipschitzOnWith 1 Real.exp (Set.Iic 0) :=
      (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x (hx : x ≤ 0) ↦ by
        change ‖Real.exp x‖₊ ≤ 1
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr hx
    exact (LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h := hlip_exp.dist_le_mul (x := -|x|) (neg_nonpos.mpr (abs_nonneg x))
        (y := -|y|) (neg_nonpos.mpr (abs_nonneg y))
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, neg_sub_neg] at h
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact h.trans ((abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x))
      ).locallyLipschitz.locallyLipschitzOn
  let f' : ℝ → ℝ := fun x ↦ (if 0 < x then -1 else 1) * Real.exp (-|x|)
  refine memExpW1Infty_of_locallyLipschitzOn (f' := f') hloc ?_ ⟨1, fun x ↦ ?_⟩
    ⟨1, Eventually.of_forall fun x ↦ ?_⟩
  · filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    simpa [f', mul_comm] using hasDerivAt_exp_mul_abs (-1) hx
  · rw [one_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · dsimp only [f']
    rw [one_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, mul_comm (Real.exp |x|),
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    split_ifs <;> norm_num

/-- Positive compactly-supported witness: the unit tent `x ↦ max (1 - |x|) 0` belongs to
`MemExpW1Infty ρ` for every `ρ : ℝ`. -/
theorem memExpW1Infty_tent (ρ : ℝ) : MemExpW1Infty ρ (fun x : ℝ ↦ max (1 - |x|) 0) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ max (1 - |x|) 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_max_sub_max_le_abs _ _ 0).trans (by
        simpa [sub_sub_sub_cancel_left] using (abs_abs_sub_abs_le_abs_sub y x).trans_eq
          (abs_sub_comm y x))
  let g' : ℝ → ℝ := fun x ↦ if |x| < 1 then (if 0 < x then -1 else 1) else 0
  have hderiv : ∀ᵐ x ∂volume, HasDerivAt (fun x : ℝ ↦ max (1 - |x|) 0) (g' x) x := by
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ), volume.ae_ne (-1 : ℝ)]
      with x h0 h1 hm1
    have hne : |x| ≠ 1 := fun heq ↦ by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq with rfl | rfl <;> contradiction
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun y : ℝ ↦ max (1 - |y|) 0) =ᶠ[𝓝 x] fun y ↦ 1 - |y| :=
        (continuousAt_const.eventually_lt (continuous_const.sub continuous_abs).continuousAt
          (sub_pos.mpr hlt)).mono fun y hy ↦ max_eq_left hy.le
      have hd : HasDerivAt (fun y : ℝ ↦ 1 - |y|) (if 0 < x then -1 else 1) x := by
        rcases lt_or_gt_of_ne h0 with hx0 | hx0
        · simp only [not_lt.mpr hx0.le, ↓reduceIte]
          have habs : (fun y : ℝ ↦ 1 - |y|) =ᶠ[𝓝 x] fun y ↦ 1 + y :=
            eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx0) fun y hy ↦ by rw [abs_of_neg hy]; ring
          exact ((hasDerivAt_id x).const_add 1).congr_of_eventuallyEq habs
        · simp only [hx0, ↓reduceIte]
          have habs : (fun y : ℝ ↦ 1 - |y|) =ᶠ[𝓝 x] fun y ↦ 1 - y :=
            eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx0) fun y hy ↦ by rw [abs_of_pos hy]
          exact ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).congr_deriv (by ring)
            |>.congr_of_eventuallyEq habs
      simpa [g', hlt] using hd.congr_of_eventuallyEq hev
    · have hev : (fun y : ℝ ↦ max (1 - |y|) 0) =ᶠ[𝓝 x] 0 :=
        ((continuous_const.sub continuous_abs).continuousAt.eventually_lt continuousAt_const
          (sub_neg.mpr hgt)).mono fun y hy ↦ max_eq_right hy.le
      simpa [g', not_lt.mpr hgt.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  refine memExpW1Infty_of_locallyLipschitzOn hlip.locallyLipschitz.locallyLipschitzOn hderiv
    ⟨Real.exp |ρ|, fun x ↦ ?_⟩ ⟨Real.exp |ρ|, Eventually.of_forall fun x ↦ ?_⟩
  · by_cases hx : |x| ≤ 1
    · have h1 : max (1 - |x|) 0 ≤ 1 := max_le (by linarith [abs_nonneg x]) zero_le_one
      rw [abs_of_nonneg (le_max_right (1 - |x|) 0)]
      calc Real.exp (ρ * |x|) * max (1 - |x|) 0 ≤ Real.exp (ρ * |x|) * 1 :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp |ρ| := by
            rw [mul_one]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul, abs_abs]; exact mul_le_of_le_one_right (abs_nonneg ρ) hx))
    · simp [max_eq_right (by linarith [not_le.mp hx] : 1 - |x| ≤ 0), (Real.exp_pos _).le]
  · dsimp only [g']
    split_ifs with h1 _
    · simpa using Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul, abs_abs]; exact mul_le_of_le_one_right (abs_nonneg ρ) h1.le))
    · simpa using Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul, abs_abs]; exact mul_le_of_le_one_right (abs_nonneg ρ) h1.le))
    · simp [(Real.exp_pos _).le]

/-- Positive smooth super-exponential witness: for every `ρ : ℝ`, `x ↦ Real.exp (-(x ^ 2))`
satisfies `MemExpW1Infty ρ`. -/
theorem memExpW1Infty_gaussian (ρ : ℝ) : MemExpW1Infty ρ (fun x : ℝ ↦ Real.exp (-(x ^ 2))) := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-(x ^ 2))) := by fun_prop
  refine memExpW1Infty_of_contDiff hcd ⟨Real.exp (ρ ^ 2 / 4), fun x ↦ ?_⟩
    ⟨2 * Real.exp ((ρ + 1) ^ 2 / 4), fun x ↦ ?_⟩
  · rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - ρ / 2)]
  · have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2))) (-2 * x * Real.exp (-(x ^ 2))) x := by
      have h2 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-2 * x) x := by
        simpa [mul_comm] using (hasDerivAt_pow 2 x).fun_neg
      convert h2.exp using 1; ring
    rw [hd.deriv, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (Real.exp_pos _)]
    have hx_le : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have hexp : Real.exp (ρ * |x|) * Real.exp |x| * Real.exp (-(x ^ 2)) =
        Real.exp (ρ * |x| + |x| + -(x ^ 2)) := by rw [← Real.exp_add, ← Real.exp_add]
    calc Real.exp (ρ * |x|) * (2 * |x| * Real.exp (-(x ^ 2)))
        ≤ Real.exp (ρ * |x|) * (2 * Real.exp |x| * Real.exp (-(x ^ 2))) := by gcongr
      _ = 2 * Real.exp (ρ * |x| + |x| + -(x ^ 2)) := by linear_combination 2 * hexp
      _ ≤ 2 * Real.exp ((ρ + 1) ^ 2 / 4) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
          have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          nlinarith [sq_nonneg (|x| - (ρ + 1) / 2)]

/-- Negative sharpness witness: the constant function `1` does not belong to
`MemExpW1InftyPos 1`. -/
theorem not_memExpW1InftyPos_one : ¬ MemExpW1InftyPos 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have hbd := h.expBoundedOnIci_of_continuousOn continuousOn_const
  rw [expBoundedOnIci_iff] at hbd
  obtain ⟨C, hC⟩ := hbd
  have hle := hC (max C 0 + 1) (by positivity)
  simp only [one_mul, norm_one] at hle
  linarith [Real.add_one_le_exp (max C 0 + 1), le_max_left C 0]

/-- Negative sharpness witness at the critical rate: the autocorrelation of `x ↦ Real.exp (-|x|)`
is not `ExpBoundedOnIci 1` (showing `ρ₁ < ρ` in `memExpW1InftyPos_autoCorr_of_memExpW1Infty` is
sharp). -/
theorem not_expBoundedOnIci_expNegAbs_autoCorr :
    ¬ ExpBoundedOnIci 1 (fun t : ℝ ↦ ∫ x : ℝ, Real.exp (-|x + t|) * Real.exp (-|x|)) := by
  rw [expBoundedOnIci_iff]; rintro ⟨C, hC⟩
  let t : ℝ := max C 0 + 1
  have ht : 0 ≤ t := by positivity
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-|x + t|) * Real.exp (-|x|)) volume :=
    (TauCeti.integrable_exp_neg_mul_abs one_pos).mono'
      (by fun_prop : Continuous fun x ↦ Real.exp (-|x + t|) * Real.exp (-|x|)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)), one_mul]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  have hlow : t * Real.exp (-t) ≤ ∫ x : ℝ, Real.exp (-|x + t|) * Real.exp (-|x|) := by
    have hset : ∫ x in Set.Icc (-t) 0, Real.exp (-t) ≤
        ∫ x in Set.Icc (-t) 0, Real.exp (-|x + t|) * Real.exp (-|x|) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
        measurableSet_Icc fun x hx ↦ ?_
      rw [← Real.exp_add, abs_of_nonneg (by linarith [hx.1]), abs_of_nonpos hx.2]
      exact Real.exp_le_exp.mpr (by linarith)
    have heval : ∫ x in Set.Icc (-t) 0, Real.exp (-t) = t * Real.exp (-t) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_neg_eq_add, zero_add,
        ENNReal.toReal_ofReal ht, smul_eq_mul]
    exact heval ▸ hset.trans (setIntegral_le_integral hint
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hle := hC t ht
  rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun x ↦
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at hle
  have ht_le : t ≤ C := by
    calc t = Real.exp t * (t * Real.exp (-t)) := by
          rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp t * ∫ x : ℝ, Real.exp (-|x + t|) * Real.exp (-|x|) :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      _ ≤ C := hle
  dsimp only [t] at ht_le; linarith [le_max_left C 0]

end Witnesses

end MeasureTheory
