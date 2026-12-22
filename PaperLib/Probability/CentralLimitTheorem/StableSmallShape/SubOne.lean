module

public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.Common

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Generalized Central Limit Theorem for Small Shapes $\alpha \in (0, 1)$

For $\alpha \in (0, 1)$ and $c > 0$, a Borel probability measure $\mu$ on $\mathbb{R}$ with
one-sided Pareto tail $y^\alpha \mu([y, \infty)) \to c$ and $y^\alpha \mu((-\infty, -y]) \to 0$
(or vice versa) satisfies $(\varphi_\mu(u) - 1) / |u|^\alpha \to
-s(\alpha, c)^\alpha (1 \mp i\,\mathrm{sgn}(u)\tan(\pi\alpha/2))$ as $u \to 0$ without any
finite-mean assumption, and uncentered partial sums $n^{-1/\alpha} \sum_{k < n} X_k$ converge
weakly and in distribution to `stableAttrMeasure α (±1) c`.

## Main declarations

* `ProbabilityTheory.tendsto_charFun_sub_one_div_rpow_of_right_tail_of_lt_one`,
  `ProbabilityTheory.tendsto_charFun_sub_one_div_rpow_of_left_tail_of_lt_one`: exact
  characteristic-function expansion around $u = 0$ for $\alpha \in (0, 1)$.
* `ProbabilityTheory.tendsto_probabilityMeasure_stable_of_right_tail_of_lt_one`,
  `ProbabilityTheory.tendstoInDistribution_stable_of_right_tail_of_lt_one`,
  `ProbabilityTheory.tendsto_probabilityMeasure_stable_of_left_tail_of_lt_one`,
  `ProbabilityTheory.tendstoInDistribution_stable_of_left_tail_of_lt_one`: uncentered generalized
  central limit theorems for $\alpha \in (0, 1)$.

## References

* Mindaugas Bloznelis, Joona Karjalainen, Lasse Leskelä, *Normal and stable approximation to
  subgraph counts in superpositions of Bernoulli random graphs*, arXiv:2107.02683 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open SmallShape

/-! ### Uncentered Attraction for $\alpha \in (0, 1)$ -/

section SmallShapeLtOne

private lemma integral_Ioo_rpow_neg_mul_sin_eq_ibp {α R : ℝ} (hα : α ∈ Ioo 0 1) (hR : 0 < R) :
    ∫ w in Ioo (0 : ℝ) R, w ^ (-α) * Real.sin w =
      R ^ (-α) * (1 - Real.cos R) +
        α * ∫ w in Ioo (0 : ℝ) R, w ^ (-(α + 1)) * (1 - Real.cos w) := by
  have hint_sin : IntegrableOn (fun w : ℝ ↦ w ^ (-α) * Real.sin w) (Ioo 0 R) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -α) hR).2 (by linarith [hα.2])).mono'
      (by fun_prop) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.1.le (-α))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hw.1.le (-α)) (Real.abs_sin_le_one w))
  have hint_cos : IntegrableOn (fun w : ℝ ↦ α * (w ^ (-(α + 1)) * (1 - Real.cos w))) (Ioo 0 R) := by
    have h0 : IntegrableOn (fun w : ℝ ↦ α * (w ^ (-(α + 1)) * (1 - Real.cos (1 * w)))) (Ioo 0 R) :=
      ((TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := α) (t := 1) hα.1
        (by linarith [hα.2])).mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) R ⊆ Ioi 0)).const_mul α
    exact IntegrableOn.congr_fun h0 (fun _ _ ↦ by simp only [one_mul]) measurableSet_Ioo
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ t ^ (-α) * (1 - Real.cos t))
        (w ^ (-α) * Real.sin w - α * (w ^ (-(α + 1)) * (1 - Real.cos w))) w := by
    intro w hw
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * w ^ (-α - 1)) w := by
      simpa using Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw.1.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin w) w := by
      simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (Real.hasDerivAt_cos w)
    refine (h1.mul h2).congr_deriv ?_
    rw [show -α - 1 = -(α + 1) by ring]; ring
  have hbd0 : Tendsto (fun t : ℝ ↦ t ^ (-α) * (1 - Real.cos t)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith [hα.2] : (2 - α : ℝ) ≠ 0)] using
          (Real.continuousAt_rpow_const (0 : ℝ) (2 - α)
            (Or.inr (by linarith [hα.2] : 0 ≤ 2 - α))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (1 / 2 : ℝ)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hnn : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
    have hle : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le (-α)) hnn)]
    calc t ^ (-α) * (1 - Real.cos t) ≤ t ^ (-α) * (t ^ 2 / 2) := by gcongr
      _ = (1 / 2 : ℝ) * (t ^ (-α) * t ^ (2 : ℝ)) := by norm_cast; ring
      _ = (1 / 2 : ℝ) * t ^ (2 - α) := by
          rw [← Real.rpow_add ht, show -α + (2 : ℝ) = 2 - α by ring]
  have hbdR : Tendsto (fun t : ℝ ↦ t ^ (-α) * (1 - Real.cos t)) (𝓝[<] R)
      (𝓝 (R ^ (-α) * (1 - Real.cos R))) :=
    (((Real.continuousAt_rpow_const R (-α) (Or.inl hR.ne')).mul
      (continuous_const.sub Real.continuous_cos).continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hderiv
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr hint_sin).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr hint_cos))
    hbd0 hbdR
  rw [sub_zero, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo,
    integral_sub hint_sin hint_cos, integral_const_mul] at hftc
  linarith

private lemma integral_Ioo_rpow_neg_mul_cos_eq_ibp {α R : ℝ} (hα : α ∈ Ioo 0 1) (hR : 0 < R) :
    ∫ w in Ioo (0 : ℝ) R, w ^ (-α) * Real.cos w =
      R ^ (-α) * Real.sin R + α * ∫ w in Ioo (0 : ℝ) R, w ^ (-(α + 1)) * Real.sin w := by
  have hint_cos : IntegrableOn (fun w : ℝ ↦ w ^ (-α) * Real.cos w) (Ioo 0 R) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -α) hR).2 (by linarith [hα.2])).mono'
      (by fun_prop) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.1.le (-α))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hw.1.le (-α)) (Real.abs_cos_le_one w))
  have hint_sin : IntegrableOn (fun w : ℝ ↦ α * (w ^ (-(α + 1)) * Real.sin w)) (Ioo 0 R) := by
    have h0 : IntegrableOn (fun w : ℝ ↦ α * (w ^ (-(α + 1)) • Real.sin w)) (Ioo 0 R) :=
      ((TauCeti.integrableOn_rpow_mul_sin hα).mono_set
        (Ioo_subset_Ioi_self : Ioo (0 : ℝ) R ⊆ Ioi 0)).const_mul α
    exact IntegrableOn.congr_fun h0 (fun _ _ ↦ by simp only [smul_eq_mul]) measurableSet_Ioo
  have hderiv : ∀ w ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ t ^ (-α) * Real.sin t)
        (w ^ (-α) * Real.cos w - α * (w ^ (-(α + 1)) * Real.sin w)) w := by
    intro w hw
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * w ^ (-α - 1)) w := by
      simpa using Real.hasDerivAt_rpow_const (p := -α) (Or.inl hw.1.ne')
    refine (h1.mul (Real.hasDerivAt_sin w)).congr_deriv ?_
    rw [show -α - 1 = -(α + 1) by ring]; ring
  have hbd0 : Tendsto (fun t : ℝ ↦ t ^ (-α) * Real.sin t) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith [hα.2] : (1 - α : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const (0 : ℝ) (1 - α)
          (Or.inr (by linarith [hα.2] : 0 ≤ 1 - α))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le (-α))]
    calc t ^ (-α) * |Real.sin t|
        ≤ t ^ (-α) * |t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
            (Real.rpow_nonneg ht.le (-α))
      _ = t ^ (-α) * t ^ (1 : ℝ) := by rw [abs_of_pos ht, Real.rpow_one]
      _ = t ^ (1 - α) := by rw [← Real.rpow_add ht, show -α + 1 = 1 - α by ring]
  have hbdR : Tendsto (fun t : ℝ ↦ t ^ (-α) * Real.sin t) (𝓝[<] R) (𝓝 (R ^ (-α) * Real.sin R)) :=
    (((Real.continuousAt_rpow_const R (-α) (Or.inl hR.ne')).mul
      Real.continuous_sin.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hderiv
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr hint_cos).sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr hint_sin))
    hbd0 hbdR
  rw [sub_zero, intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo,
    integral_sub hint_cos hint_sin, integral_const_mul] at hftc
  linarith

private lemma tendsto_rpow_neg_mul_one_sub_cos_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ R ^ (-α) * (1 - Real.cos R)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul 2)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR (-α))]
  have hbd : |1 - Real.cos R| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos R, Real.cos_le_one R]
  calc R ^ (-α) * |1 - Real.cos R| ≤ R ^ (-α) * 2 := by gcongr
    _ = 2 * R ^ (-α) := by ring

private lemma tendsto_rpow_neg_mul_sin_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ R ^ (-α) * Real.sin R) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR (-α))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR (-α)) (Real.abs_sin_le_one R)

private lemma tendsto_charFun_sub_one_div_rpow_nhdsGT_zero_of_lt_one
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I)))) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hR_open := tendsto_rpow_mul_Ioi_of_Ici hRight
  have hL_open : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iio (-y))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_Ioi_of_Ici (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])).congr fun y ↦ by
      rw [map_neg_real_Ioi]
  obtain ⟨K₁, _, hbdR⟩ := exists_rpow_mul_le_of_tendsto (S := Ioi) hα.1 hR_open
  obtain ⟨K₂, _, hbdL⟩ := exists_rpow_mul_le_of_tendsto (S := fun y ↦ Iio (-y)) hα.1 hL_open
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα.1).ne'
  have hG1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.1.ne'
  have hsin : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])).ne'
  have hcos : Real.cos (Real.pi * α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1],
      by nlinarith [Real.pi_pos, hα.2]⟩).ne'
  have hre : Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re) (𝓝[>] 0)
      (𝓝 (-((stableAttrScale α c : ℝ) ^ α))) := by
    refine tendsto_charFun_re_sub_one_div_rpow_nhdsGT_zero ⟨hα.1, hα.2.le⟩ hRight hLeft ?_
    have hval : -(c * (0 + α * ∫ w in Ioi (0 : ℝ), w ^ (-(α + 1)) * (1 - Real.cos w))) =
        -((stableAttrScale α c : ℝ) ^ α) := by
      have hi := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos (q := α) hα.1
        (by linarith [hα.2]) 1
      simp only [one_mul, abs_one, Real.one_rpow] at hi
      rw [hi, hG1, stableAttrScale_rpow_of_lt_one hα hc,
        TauCeti.Probability.stableTailConstant_def]
      field_simp [hc.ne', hα.1.ne', hG, hsin, Real.pi_ne_zero]; ring
    have hlim_int : Tendsto (fun R : ℝ ↦ ∫ w in Ioo (0 : ℝ) R, w ^ (-(α + 1)) * (1 - Real.cos w))
        atTop (𝓝 (∫ w in Ioi (0 : ℝ), w ^ (-(α + 1)) * (1 - Real.cos w))) := by
      have hint_full := TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (q := α) (t := 1) hα.1
        (by linarith [hα.2])
      simp only [one_mul] at hint_full
      refine (intervalIntegral_tendsto_integral_Ioi 0 hint_full tendsto_id).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      simp only [id_eq]
      rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
    have hlim_all := ((tendsto_rpow_neg_mul_one_sub_cos_atTop hα.1).add
      (hlim_int.const_mul α)).const_mul c |>.neg
    rw [hval] at hlim_all
    refine hlim_all.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [integral_Ioo_rpow_neg_mul_sin_eq_ibp hα hR]
  have him : Tendsto (fun u : ℝ ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).im) (𝓝[>] 0)
      (𝓝 ((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2))) := by
    let g_im : ℝ → ℝ := fun u ↦ ((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).im
    let f_im : ℝ → ℝ → ℝ := fun R u ↦
      (∫ w in Ioo (0 : ℝ) R, Real.cos w * (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u))))) /
        u ^ α
    let L_im : ℝ → ℝ := fun R ↦ c * ∫ w in Ioo (0 : ℝ) R, w ^ (-α) * Real.cos w
    have hf_lim : ∀ R ≥ 1, Tendsto (f_im R) (𝓝[>] 0) (𝓝 (L_im R)) := fun R hR ↦ by
      have hR0 : 0 < R := zero_lt_one.trans_le hR
      have hB_int : IntegrableOn (fun w : ℝ ↦ (K₁ + K₂) * w ^ (-α)) (Ioo 0 R) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hR0).2 (by linarith [hα.2])).const_mul _
      have hlim := tendsto_integral_Ioo_scaled_tail_mul (a := 0) (b := R) hα.1 le_rfl hR0.le
        hR_open hL_open hbdR hbdL Real.continuous_cos hB_int (fun w hw ↦ by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw.1.le (-α))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (Real.rpow_nonneg hw.1.le (-α)) (Real.abs_cos_le_one w))
            (by positivity)) (σ := -1) (by norm_num)
      simpa only [f_im, L_im, neg_one_mul, ← sub_eq_add_neg] using hlim
    have herr : ∀ R ≥ 1, ∀ u > 0, |g_im u - f_im R u| ≤ 2 * (K₁ + K₂) * R ^ (-α) := by
      intro R hR u hu
      have hR0 : 0 < R := zero_lt_one.trans_le hR
      have hM : 0 < R / u := div_pos hR0 hu
      have hsin_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          Integrable (fun x : ℝ ↦ Real.sin (u * x)) ν := fun ν _ ↦
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (u * x))
      have hmin_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          Integrable (fun x : ℝ ↦ Real.sin (u * min x (R / u))) ν := fun ν _ ↦
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hprim : ∀ a, 0 ≤ a → ∫ y in (0 : ℝ)..a, u * Real.cos (u * y) = Real.sin (u * a) :=
        fun a _ ↦ by
          have hd : ∀ y ∈ uIcc (0 : ℝ) a,
              HasDerivAt (fun t : ℝ ↦ Real.sin (u * t)) (u * Real.cos (u * y)) y := fun y _ ↦ by
            convert ((hasDerivAt_id' y).const_mul u).sin using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul
            (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 a)]
          simp
      have hbd_cos : ∀ y : ℝ, |u * Real.cos (u * y)| ≤ u := fun y ↦ by
        rw [abs_mul, abs_of_pos hu]
        exact mul_le_of_le_one_right hu.le (Real.abs_cos_le_one _)
      have hfub (ν : Measure ℝ) [IsProbabilityMeasure ν] :=
        setIntegral_Ici_min_eq_Ioo (μ := ν) (g := fun y ↦ u * Real.cos (u * y))
          (h := fun a ↦ Real.sin (u * a)) (C := u) hM (by fun_prop) hbd_cos hprim
      have hsplit_full := integral_split_neg_refl (hsin_int μ) (by simp)
      have hf_eq : f_im R u = ((∫ x in Ici (0 : ℝ), Real.sin (u * min x (R / u)) ∂μ) -
          ∫ x in Ici (0 : ℝ), Real.sin (u * min x (R / u)) ∂(μ.map (fun x ↦ -x))) / u ^ α := by
        have hm (ν : Measure ℝ) [IsProbabilityMeasure ν] := integrableOn_tail_mul
          (f := fun y ↦ u * Real.cos (u * y))
          (continuous_const.mul
            (continuous_cos.comp (continuous_const.mul continuous_id))).measurable
          u hbd_cos 0 (R / u) 1 (μ := ν)
        simp only [div_one] at hm
        rw [hfub μ, hfub (μ.map (fun x ↦ -x)), ← integral_sub (hm μ) (hm (μ.map (fun x ↦ -x)))]
        have heq_Ioo : ∫ y in Ioo (0 : ℝ) (R / u), (u * Real.cos (u * y) * μ.real (Ioi y) -
            u * Real.cos (u * y) * (μ.map (fun x ↦ -x)).real (Ioi y)) =
            ∫ w in Ioo (0 : ℝ) R, Real.cos w *
              (μ.real (Ioi (w / u)) - μ.real (Iio (-(w / u)))) := by
          rw [← integral_Ioo_scale_eq (κ := Real.cos)
            (τ := fun y ↦ μ.real (Ioi y) - μ.real (Iio (-y))) hR0 hu]
          exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [map_neg_real_Ioi]; ring
        rw [heq_Ioo]
      have hdiff_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] :
          |∫ x in Ici (0 : ℝ), (Real.sin (u * x) - Real.sin (u * min x (R / u))) ∂ν| ≤
            2 * ν.real (Ioi (R / u)) :=
        abs_setIntegral_Ici_sub_le_two_mul_tail hM.le (hsin_int ν).integrableOn
          (hmin_int ν).integrableOn (fun x _ hx ↦ by rw [min_eq_left hx]) (fun x hx ↦ by
            rw [min_eq_right hx.le, abs_le]
            constructor <;> linarith [Real.neg_one_le_sin (u * x), Real.sin_le_one (u * x),
              Real.neg_one_le_sin (u * (R / u)), Real.sin_le_one (u * (R / u))])
      have hgim : g_im u = (∫ x : ℝ, Real.sin (u * x) ∂μ) / u ^ α := by
        dsimp only [g_im]
        rw [Complex.div_ofReal_im, Complex.sub_im, Complex.one_im, sub_zero, charFun_im_eq]
      rw [hgim, hf_eq, hsplit_full, div_sub_div_same, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hu α), div_le_iff₀ (Real.rpow_pos_of_pos hu α)]
      have hneg_sin : ∫ x in Ici (0 : ℝ), Real.sin (u * (-x)) ∂(μ.map (fun x ↦ -x)) =
          -∫ x in Ici (0 : ℝ), Real.sin (u * x) ∂(μ.map (fun x ↦ -x)) := by
        rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ici fun x _ ↦ by rw [mul_neg, Real.sin_neg]
      have hdiff_eq : (∫ x in Ici (0 : ℝ), Real.sin (u * x) ∂μ +
          ∫ x in Ici (0 : ℝ), Real.sin (u * (-x)) ∂(μ.map (fun x ↦ -x))) -
          ((∫ x in Ici (0 : ℝ), Real.sin (u * min x (R / u)) ∂μ) -
          ∫ x in Ici (0 : ℝ), Real.sin (u * min x (R / u)) ∂(μ.map (fun x ↦ -x))) =
          (∫ x in Ici (0 : ℝ), (Real.sin (u * x) - Real.sin (u * min x (R / u))) ∂μ) -
          ∫ x in Ici (0 : ℝ), (Real.sin (u * x) - Real.sin (u * min x (R / u)))
            ∂(μ.map (fun x ↦ -x)) := by
        rw [hneg_sin, integral_sub (hsin_int μ).integrableOn (hmin_int μ).integrableOn,
          integral_sub (hsin_int (μ.map (fun x ↦ -x))).integrableOn
            (hmin_int (μ.map (fun x ↦ -x))).integrableOn]; ring
      rw [hdiff_eq]
      have hbd1 := hdiff_tail μ
      have hbd2 := hdiff_tail (μ.map (fun x ↦ -x))
      rw [map_neg_real_Ioi] at hbd2
      have hR1 : μ.real (Ioi (R / u)) ≤ K₁ * (R / u) ^ (-α) := by
        have h1 := hbdR (R / u) hM
        rwa [Real.rpow_neg hM.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hM α), mul_comm]
      have hR2 : μ.real (Iio (-(R / u))) ≤ K₂ * (R / u) ^ (-α) := by
        have h1 := hbdL (R / u) hM
        rwa [Real.rpow_neg hM.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hM α), mul_comm]
      calc |∫ x in Ici (0 : ℝ), (Real.sin (u * x) - Real.sin (u * min x (R / u))) ∂μ -
            ∫ x in Ici (0 : ℝ), (Real.sin (u * x) - Real.sin (u * min x (R / u)))
              ∂(μ.map (fun x ↦ -x))|
          ≤ 2 * μ.real (Ioi (R / u)) + 2 * μ.real (Iio (-(R / u))) :=
            (abs_sub _ _).trans (add_le_add hbd1 hbd2)
        _ ≤ 2 * (K₁ * (R / u) ^ (-α)) + 2 * (K₂ * (R / u) ^ (-α)) := by gcongr
        _ = 2 * (K₁ + K₂) * R ^ (-α) * u ^ α := by
            rw [Real.div_rpow hR0.le hu.le, Real.rpow_neg hR0.le, Real.rpow_neg hu.le]
            field_simp [(Real.rpow_pos_of_pos hR0 α).ne', (Real.rpow_pos_of_pos hu α).ne']
    have hL_lim : Tendsto L_im atTop
        (𝓝 ((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2))) := by
      have hval : c * (0 + α * ∫ w in Ioi (0 : ℝ), w ^ (-(α + 1)) * Real.sin w) =
          (stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) := by
        have hi := TauCeti.integral_Ioi_rpow_mul_sin hα
        simp only [smul_eq_mul] at hi
        rw [hi, hG1, stableAttrScale_rpow_of_lt_one hα hc,
          TauCeti.Probability.stableTailConstant_def, Real.tan_eq_sin_div_cos, zero_add]
        have hsin' : Real.sin (α * Real.pi / 2) ≠ 0 := by
          convert hsin using 2; ring
        field_simp [hc.ne', hα.1.ne', hG, hsin, hsin', hcos, Real.pi_ne_zero]
      have hlim_int : Tendsto (fun R : ℝ ↦ ∫ w in Ioo (0 : ℝ) R, w ^ (-(α + 1)) * Real.sin w)
          atTop (𝓝 (∫ w in Ioi (0 : ℝ), w ^ (-(α + 1)) * Real.sin w)) := by
        have hint_full : IntegrableOn (fun w : ℝ ↦ w ^ (-(α + 1)) * Real.sin w) (Ioi 0) :=
          (TauCeti.integrableOn_rpow_mul_sin hα).congr_fun
            (fun _ _ ↦ by simp only [smul_eq_mul]) measurableSet_Ioi
        refine (intervalIntegral_tendsto_integral_Ioi 0 hint_full tendsto_id).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        simp only [id_eq]
        rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
      have hlim_all := ((tendsto_rpow_neg_mul_sin_atTop hα.1).add
        (hlim_int.const_mul α)).const_mul c
      rw [hval] at hlim_all
      refine hlim_all.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      dsimp only [L_im]; rw [integral_Ioo_rpow_neg_mul_cos_eq_ibp hα hR]
    exact tendsto_of_cutoff_approx hf_lim herr
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα.1).const_mul (2 * (K₁ + K₂)))
      hL_lim
  have hcomb : Tendsto (fun u : ℝ ↦
      (((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).re : ℂ) +
        (((charFun μ u - 1) / ((u ^ α : ℝ) : ℂ)).im : ℂ) * Complex.I) (𝓝[>] 0)
      (𝓝 (((-((stableAttrScale α c : ℝ) ^ α) : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  rw [show (((-((stableAttrScale α c : ℝ) ^ α) : ℝ) : ℂ)) +
      (((stableAttrScale α c : ℝ) ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I =
      -((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I)) by push_cast; ring] at hcomb
  exact hcomb.congr fun u ↦ Complex.re_add_im _

/-- **Characteristic-function expansion at zero for $\alpha \in (0, 1)$ (right Pareto tail)**:
without any finite-mean assumption, $(\varphi_\mu(u) - 1) / |u|^\alpha +
s(\alpha, c)^\alpha (1 - i\,\mathrm{sgn}(u)\tan(\pi\alpha/2)) \to 0$ as $u \to 0$ along `𝓝[≠] 0`. -/
theorem tendsto_charFun_sub_one_div_rpow_of_right_tail_of_lt_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
          (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[≠] 0) (𝓝 0) := by
  have hpos : Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
      (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 := (tendsto_charFun_sub_one_div_rpow_nhdsGT_zero_of_lt_one hα hc hRight
      hLeft).add_const ((((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - (Real.tan (Real.pi * α / 2) : ℂ) * Complex.I))
    rw [neg_add_cancel] at h0; refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [abs_of_pos hu, Real.sign_of_pos hu, one_mul]
  have hneg : Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
      (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
        (1 - ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[<] 0) (𝓝 0) := by
    have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact neg_pos.mpr hu)
    have hconj := (Complex.continuous_conj.tendsto 0).comp (hpos.comp hneg_map)
    rw [map_zero] at hconj; refine hconj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
    simp only [Function.comp_apply, map_add, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_ofReal, Complex.conj_I, abs_neg, Real.sign_of_pos (neg_pos.mpr hu),
      Real.sign_of_neg hu]
    rw [show starRingEnd ℂ (charFun μ (-u)) = charFun μ u by
      rw [charFun_neg, starRingEnd_self_apply]]; push_cast; ring
  rw [← nhdsLT_sup_nhdsGT]; exact tendsto_sup.mpr ⟨hneg, hpos⟩

/-- **Characteristic-function expansion at zero for $\alpha \in (0, 1)$ (left Pareto tail)**:
derived from `tendsto_charFun_sub_one_div_rpow_of_right_tail_of_lt_one` by reflection
$x \mapsto -x$. -/
theorem tendsto_charFun_sub_one_div_rpow_of_left_tail_of_lt_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ (charFun μ u - 1) / ((|u| ^ α : ℝ) : ℂ) +
        (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ) *
          (1 + ((Real.sign u * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I))
      (𝓝[≠] 0) (𝓝 0) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hν := tendsto_charFun_sub_one_div_rpow_of_right_tail_of_lt_one hα hc
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic])
  have hneg_map : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact neg_ne_zero.mpr hu)
  refine (hν.comp hneg_map).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  have hcf : charFun (μ.map (fun x ↦ -x)) (-u) = charFun μ u := by
    rw [show (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1 : ℝ) * x by ext x; ring,
      TauCeti.Probability.charFun_map_affine]; simp
  simp only [Function.comp_apply, hcf, abs_neg, Real.sign_neg]; push_cast; ring

private lemma tendsto_charFun_iid_sum_of_right_tail_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α c : ℝ}
    (hα : α ∈ Ioo 0 1) (hc : 0 < c) (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map (fun ω ↦
        ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) t)
      atTop (𝓝 (charFun (stableAttrMeasure α 1 c) t)) := by
  have hcf_eq : ∀ n : ℕ, charFun (P.map (fun ω ↦
      ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) t =
      charFun μ (((n : ℝ) ^ (1 / α))⁻¹ * t) ^ n := fun n ↦ by
    simpa only [sub_zero, mul_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      one_mul] using charFun_iid_affine_sum hIndep hLaw (((n : ℝ) ^ (1 / α))⁻¹) 0 t n
  simp_rw [hcf_eq]; rw [charFun_stableAttrMeasure_of_lt_one hα (by simp : |(1 : ℝ)| ≤ 1)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hα.1.ne']
  · have hu_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / α))⁻¹ * t) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
          (one_div_pos.mpr hα.1)).comp tendsto_natCast_atTop_atTop)).mul_const t) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by omega)) _).ne') ht
    let a_t : ℂ := ((|t| ^ α : ℝ) : ℂ)
    let b_s : ℂ := (((stableAttrScale α c : ℝ) ^ α : ℝ) : ℂ)
    let c_i : ℂ := 1 - ((Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I
    refine tendsto_pow_exp_of_tendsto_mul_sub_one ?_
    have hscaled := (((tendsto_charFun_sub_one_div_rpow_of_right_tail_of_lt_one hα hc hRight
      hLeft).comp hu_zero).const_mul a_t).sub_const (a_t * (b_s * c_i))
    simp only [mul_zero, zero_sub] at hscaled
    rw [show -(a_t * (b_s * c_i)) = -((((stableAttrScale α c : ℝ) ^ α * |t| ^ α : ℝ) : ℂ) *
      (1 - ((1 * Real.sign t * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) * Complex.I)) by
      dsimp only [a_t, b_s, c_i]; push_cast; ring] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrp : 0 < ((n : ℝ) ^ (1 / α))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn0 _)
    have habs : |((n : ℝ) ^ (1 / α))⁻¹ * t| ^ α = (n : ℝ)⁻¹ * |t| ^ α := by
      rw [abs_mul, abs_of_pos hrp, Real.mul_rpow hrp.le (abs_nonneg t),
        Real.inv_rpow (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
        one_div_mul_cancel hα.1.ne', Real.rpow_one]
    have hsign : Real.sign (((n : ℝ) ^ (1 / α))⁻¹ * t) = Real.sign t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hrp hlt), Real.sign_of_neg hlt]
      · rw [Real.sign_of_pos (mul_pos hrp hgt), Real.sign_of_pos hgt]
    simp only [Function.comp_apply, habs, hsign]
    have htα : a_t ≠ 0 := by
      dsimp only [a_t]; exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr ht) α).ne'
    have hnC : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    dsimp only [a_t, b_s, c_i] at htα ⊢; push_cast; field_simp [htα, hnC]; ring

/-- **Uncentered Generalized Central Limit Theorem for $\alpha \in (0, 1)$
(`ProbabilityMeasure` form, right Pareto tail)**: weak convergence of
$n^{-1/\alpha} \sum_{k < n} X_k$ to `stableAttrMeasure α 1 c` without finite mean. -/
theorem tendsto_probabilityMeasure_stable_of_right_tail_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α 1 c,
        isProbabilityMeasure_stableAttrMeasure_of_lt_one hα (by simp) c⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    tendsto_charFun_iid_sum_of_right_tail_of_lt_one hα hc hIndep hLaw hRight hLeft t

/-- **Uncentered Generalized Central Limit Theorem for $\alpha \in (0, 1)$
(`TendstoInDistribution` form, right Pareto tail)**: convergence in distribution of
$n^{-1/\alpha} \sum_{k < n} X_k$ to `stableAttrMeasure α 1 c`. -/
theorem tendstoInDistribution_stable_of_right_tail_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 c))
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrMeasure α 1 c) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop Z (fun _ ↦ P) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact tendsto_charFun_iid_sum_of_right_tail_of_lt_one hα hc hIndep hLaw hRight hLeft t

/-- **Uncentered Generalized Central Limit Theorem for $\alpha \in (0, 1)$
(`ProbabilityMeasure` form, left Pareto tail)**: spectrally negative counterpart obtained by
reflecting $X_k \mapsto -X_k$. -/
theorem tendsto_probabilityMeasure_stable_of_left_tail_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω),
        (Measure.isProbabilityMeasure_map_iff (aemeasurable_const.mul
          (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))).mpr inferInstance⟩)
      atTop (𝓝 ⟨stableAttrMeasure α (-1) c,
        isProbabilityMeasure_stableAttrMeasure_of_lt_one hα (by simp) c⟩) := by
  have _ := isProbabilityMeasure_map_neg μ
  have hLaw' : ∀ k, HasLaw (fun ω ↦ -X k ω) (μ.map (fun x ↦ -x)) P := fun k ↦
    ⟨measurable_neg.comp_aemeasurable (hLaw k).aemeasurable, by
      change P.map ((fun x : ℝ ↦ -x) ∘ X k) = _
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        (hLaw k).aemeasurable, (hLaw k).map_eq]⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hpos := tendsto_charFun_iid_sum_of_right_tail_of_lt_one hα hc
    (hIndep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) hLaw'
    (hLeft.congr fun y ↦ by rw [← map_neg_real_Ici])
    (hRight.congr fun y ↦ by rw [← map_neg_real_Iic]) (-t)
  have hlim_eq : charFun (stableAttrMeasure α 1 c) (-t) =
      charFun (stableAttrMeasure α (-1) c) t := by
    have hmap : (stableAttrMeasure α 1 c).map (fun x ↦ -x) = stableAttrMeasure α (-1) c := by
      rw [stableAttrMeasure_def, stableAttrMeasure_def, TauCeti.Probability.stableMeasure_map_neg]
      congr 1; rw [stableAttrLoc_def, stableAttrLoc_def]; ring
    rw [← hmap, show (fun x : ℝ ↦ -x) = fun x ↦ 0 + (-1 : ℝ) * x by ext x; ring,
      TauCeti.Probability.charFun_map_affine]; simp
  rw [hlim_eq] at hpos
  refine hpos.congr fun n ↦ ?_
  have hsum_meas : AEMeasurable (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω) P :=
    aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable)
  have hneg_map : P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, -X k ω) =
      (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)).map
        (fun x ↦ 0 + (-1 : ℝ) * x) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsum_meas]
    congr 1; ext ω; simp [Finset.sum_neg_distrib]
  change charFun (P.map (fun ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, -X k ω)) (-t) = _
  rw [hneg_map, TauCeti.Probability.charFun_map_affine]; simp

/-- **Uncentered Generalized Central Limit Theorem for $\alpha \in (0, 1)$
(`TendstoInDistribution` form, left Pareto tail)**: convergence in distribution of
$n^{-1/\alpha} \sum_{k < n} X_k$ to `stableAttrMeasure α (-1) c`. -/
theorem tendstoInDistribution_stable_of_left_tail_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {α c : ℝ} (hα : α ∈ Ioo 0 1) (hc : 0 < c)
    (hIndep : iIndepFun X P) (hLaw : ∀ k, HasLaw (X k) μ P)
    (hLeft : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Iic (-y))) atTop (𝓝 c))
    (hRight : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Ici y)) atTop (𝓝 0))
    (hZ : HasLaw Z (stableAttrMeasure α (-1) c) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ((n : ℝ) ^ (1 / α))⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop Z (fun _ ↦ P) P' := by
  have hprob := tendsto_probabilityMeasure_stable_of_left_tail_of_lt_one hα hc hIndep hLaw
    hLeft hRight
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hLaw k).aemeasurable))
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]; exact (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hprob) t

end SmallShapeLtOne

end ProbabilityTheory
