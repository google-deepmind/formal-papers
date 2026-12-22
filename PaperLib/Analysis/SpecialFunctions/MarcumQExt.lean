/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

/-!
# The Generalized Marcum Q-Function and Small-Argument Incomplete Gamma Asymptotics

This module introduces the real-order generalized Marcum $Q$-function `Real.marcumQReal` on top
of `TauCeti.Probability.noncentralChiSquaredMeasure`, together with small-argument bounds and
asymptotic equivalences for `TauCeti.lowerIncompleteGamma`, `TauCeti.regularizedGamma`, and
`1 - Real.marcumQReal m a b`.

## Main declarations

* `Real.marcumQReal`, `Real.marcumQReal_def`: real-order generalized Marcum $Q$-function
  $Q_m(a, b) = 1 - \mathrm{cdf}(\chi'^2_{2m}(a^2))(b^2)$ for $m > 0$ and $b > 0$ (extended by
  $1$ for $b \le 0$ when $m > 0$, and $0$ for $m \le 0$).
* `Real.marcumQReal_nonneg`, `Real.marcumQReal_le_one`, `Real.marcumQReal_zero_right`,
  `Real.marcumQReal_zero_left`, `Real.marcumQReal_one_zero`, `Real.marcumQReal_neg_left`:
  range bounds and special values.
* `Real.one_sub_marcumQReal_eq_tsum`: Poisson--regularized-Gamma series expansion of
  $1 - Q_m(a, b)$.
* `Real.one_sub_marcumQReal_eq_integral_besselI`, `Real.marcumQReal_eq_integral_besselI`: classical
  modified Bessel integral representations on $[0, b]$ and $(b, \infty)$ for $a > 0$.
* `Real.exp_neg_mul_rpow_div_le_lowerIncompleteGamma`,
  `Real.lowerIncompleteGamma_le_rpow_div`, `Real.lowerIncompleteGamma_isEquivalent`,
  `Real.regularizedGamma_isEquivalent`: non-asymptotic bounds and small-argument asymptotic
  equivalences $\gamma(s, x) \sim x^s / s$ and $P(s, x) \sim x^s / (s \Gamma(s))$ as $x \to 0^+$.
* `Real.exp_mul_rpow_le_one_sub_marcumQReal`, `Real.one_sub_marcumQReal_le_exp_mul_rpow`,
  `Real.one_sub_marcumQReal_isEquivalent`: two-sided envelope bounds and small-argument asymptotic
  equivalence $1 - Q_m(a, b) \sim e^{-a^2 / 2} (b^2 / 2)^m / \Gamma(m + 1)$ as $b \to 0^+$.
* `Real.integral_rpow_mul_exp_neg_sq`: quadratic substitution evaluation
  $\int_0^y r^{2m - 1} e^{-A r^2}\,dr = \frac{1}{2} A^{-m} \gamma(m, A y^2)$.
* `Real.marcumQReal_one_zero_sqrt_two`, `Real.marcumQReal_zero_neg_one`: concrete special values.

## References

* José David Vega-Sánchez, Arianna Estefanía López-Ramírez, Luis Urquiza-Aguiar, Diana Pamela
  Moya Osorio, *Novel Expressions for the Outage Probability and Diversity Gains in Fluid
  Antenna System*, arXiv:2309.08441 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval NNReal ENNReal BigOperators Asymptotics

namespace Real

/-! ### Core definition and basic identities -/

/-- The generalized Marcum $Q$-function $Q_m(a, b)$ of order $m > 0$, noncentrality parameter
`a : ℝ`, and threshold `b : ℝ`, defined as the upper tail $1 - F_{\chi'^2_{2m}(a^2)}(b^2)$ of a
noncentral chi-squared distribution with $2m$ degrees of freedom and noncentrality $a^2$, extended
by `1` for `b ≤ 0` (`0 < m`) and `0` for `m ≤ 0`. -/
def marcumQReal (m a b : ℝ) : ℝ :=
  if 0 < m then
    if b ≤ 0 then 1
    else 1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
      (Real.toNNReal (a ^ 2))) (b ^ 2)
  else 0

/-- Definitional unfolding of `Real.marcumQReal`. -/
theorem marcumQReal_def (m a b : ℝ) :
    marcumQReal m a b =
      if 0 < m then
        if b ≤ 0 then 1
        else 1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m)
          (Real.toNNReal (a ^ 2))) (b ^ 2)
      else 0 := by
  rfl

/-- Outside the positive order range `0 < m`, `Real.marcumQReal` vanishes. -/
@[simp]
theorem marcumQReal_of_nonpos_order {m : ℝ} (hm : m ≤ 0) (a b : ℝ) : marcumQReal m a b = 0 := by
  rw [marcumQReal_def, ite_eq_right (not_lt.mpr hm)]

/-- For `0 < m` and `b ≤ 0`, `Real.marcumQReal` equals `1`. -/
@[simp]
theorem marcumQReal_of_nonpos_right {m : ℝ} (hm : 0 < m) (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    marcumQReal m a b = 1 := by
  rw [marcumQReal_def, ite_eq_left hm, ite_eq_left hb]

/-- For `0 < m`, `Q_m(a, 0) = 1`. -/
theorem marcumQReal_zero_right {m : ℝ} (hm : 0 < m) (a : ℝ) : marcumQReal m a 0 = 1 :=
  marcumQReal_of_nonpos_right hm a le_rfl

/-- `Q_m(-a, b) = Q_m(a, b)`. -/
@[simp]
theorem marcumQReal_neg_left (m a b : ℝ) : marcumQReal m (-a) b = marcumQReal m a b := by
  simp only [marcumQReal_def, neg_sq]

/-- `Real.marcumQReal` is nonnegative for all parameter values. -/
theorem marcumQReal_nonneg (m a b : ℝ) : 0 ≤ marcumQReal m a b := by
  rw [marcumQReal_def]
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (cdf_le_one _ _)
  · exact le_rfl

/-- `Real.marcumQReal` is at most `1` for all parameter values. -/
theorem marcumQReal_le_one (m a b : ℝ) : marcumQReal m a b ≤ 1 := by
  rw [marcumQReal_def]
  split_ifs
  · exact le_rfl
  · exact sub_le_self _ (cdf_nonneg _ _)
  · exact zero_le_one

/-- At zero noncentrality `a = 0` and `0 < m`, `0 ≤ b`, `Q_m(0, b)` is the regularized upper
incomplete gamma function `Q(m, b^2 / 2)`. -/
theorem marcumQReal_zero_left {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b) :
    marcumQReal m 0 b = regularizedUpperGamma m (b ^ 2 / 2) := by
  rw [marcumQReal_def, ite_eq_left hm]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [regularizedUpperGamma_zero_right hm]
  · rw [ite_eq_right (not_le.mpr hb_pos)]
    have hzero : Real.toNNReal ((0 : ℝ) ^ 2) = 0 := by simp
    rw [hzero, TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
      TauCeti.Probability.cdf_chiSquaredMeasure_eq (by positivity : (0 : ℝ) < 2 * m),
      regularizedUpperGamma_eq_one_sub hm]
    congr 2
    ring

/-- At `m = 1`, `a = 0`, and `0 ≤ b`, `Q_1(0, b) = exp (-b^2 / 2)`. -/
theorem marcumQReal_one_zero {b : ℝ} (hb : 0 ≤ b) :
    marcumQReal 1 0 b = Real.exp (-(b ^ 2 / 2)) := by
  rw [marcumQReal_zero_left one_pos hb, regularizedUpperGamma_one_left (by positivity)]

/-! ### Poisson series and modified Bessel integral representations -/

/-- For `0 < m` and `0 ≤ b`, `1 - Q_m(a, b)` equals the Poisson-weighted series of regularized
lower incomplete gamma functions. -/
theorem one_sub_marcumQReal_eq_tsum {m : ℝ} (hm : 0 < m) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQReal m a b = ∑' n : ℕ,
      (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n.factorial) *
        TauCeti.regularizedGamma (m + n) (b ^ 2 / 2) := by
  rw [marcumQReal_def, ite_eq_left hm]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [TauCeti.regularizedGamma_eq_zero_of_nonpos_right]
  · rw [ite_eq_right (not_le.mpr hb_pos), sub_sub_cancel,
      TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq (by positivity : (0 : ℝ) < 2 * m)]
    refine tsum_congr fun n ↦ ?_
    have hshape : (2 * m + 2 * (n : ℝ)) / 2 = m + n := by ring
    have hcoe : ((Real.toNNReal (a ^ 2) : ℝ≥0) : ℝ) = a ^ 2 := Real.coe_toNNReal _ (sq_nonneg a)
    rw [hshape, neg_div, hcoe]

private lemma intervalIntegrable_marcum_bessel_integrand {m a b : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦
      t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
        Real.besselI (m - 1) (a * t)) volume 0 b := by
  let g : ℝ → ℝ := fun t ↦
    a ^ (1 - m) * (a / 2) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
      (Complex.regularizedHGFun 0 {(m : ℂ)} (((a * t / 2) ^ 2 : ℝ) : ℂ)).re
  have hH_cont : Continuous fun t : ℝ ↦
      (Complex.regularizedHGFun 0 {(m : ℂ)} (((a * t / 2) ^ 2 : ℝ) : ℂ)).re :=
    Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (f := fun t : ℝ ↦ (m, (a * t / 2) ^ 2))
      (continuous_const.prodMk (((continuous_const_mul a).div_const 2).pow 2))
  have hg_cont : Continuous g := by
    have h1 : Continuous fun t : ℝ ↦ -((t ^ 2 + a ^ 2) / 2) :=
      (((continuous_pow 2).add continuous_const).div_const 2).neg
    have h2 : Continuous fun t : ℝ ↦
        a ^ (1 - m) * (a / 2) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) :=
      continuous_const.mul (Real.continuous_exp.comp h1)
    exact h2.mul hH_cont
  have hpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * m - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * m - 1)
  refine (hpow_int.mul_continuousOn hg_cont.continuousOn).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hb] at ht
  have ht_pos : 0 < t := ht.1
  rw [Real.besselI_eq_rpow_mul (m - 1) (a * t)]
  have hm1 : m - 1 + 1 = m := by ring
  rw [hm1]
  have h1 : t * (t / a) ^ (m - 1) = a ^ (1 - m) * t ^ m := by
    have htpow : t * t ^ (m - 1) = t ^ m := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]
      congr 1; ring
    have hapow : (a ^ (m - 1))⁻¹ = a ^ (1 - m) := by
      rw [← Real.rpow_neg ha.le, show -(m - 1) = 1 - m by ring]
    rw [Real.div_rpow ht_pos.le ha.le, div_eq_mul_inv, ← mul_assoc, htpow, hapow, mul_comm]
  have h2 : (a * t / 2) ^ (m - 1) = (a / 2) ^ (m - 1) * t ^ (m - 1) := by
    rw [show a * t / 2 = (a / 2) * t by ring, Real.mul_rpow (by positivity) ht_pos.le]
  have h3 : t ^ m * t ^ (m - 1) = t ^ (2 * m - 1) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  dsimp only [g]
  calc t ^ (2 * m - 1) *
        (a ^ (1 - m) * (a / 2) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
          (Complex.regularizedHGFun 0 {(m : ℂ)} (((a * t / 2) ^ 2 : ℝ) : ℂ)).re)
      = (a ^ (1 - m) * t ^ m) * ((a / 2) ^ (m - 1) * t ^ (m - 1)) *
          Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
          (Complex.regularizedHGFun 0 {(m : ℂ)} (((a * t / 2) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h3]; ring
    _ = t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
          ((a * t / 2) ^ (m - 1) *
            (Complex.regularizedHGFun 0 {(m : ℂ)} (((a * t / 2) ^ 2 : ℝ) : ℂ)).re) := by
        rw [← h1, ← h2]; ring

private lemma continuousOn_marcum_bessel_integrand {m a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦
      t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
        Real.besselI (m - 1) (a * t)) (Ioi 0) := by
  intro t ht
  have ht_pos : 0 < t := ht
  have h1 : ContinuousAt (fun s : ℝ ↦ s * (s / a) ^ (m - 1)) t :=
    continuousAt_id.mul
      ((continuousAt_id.div continuousAt_const ha.ne').rpow_const (Or.inl (div_pos ht_pos ha).ne'))
  have h2 : ContinuousAt (fun s : ℝ ↦ Real.exp (-((s ^ 2 + a ^ 2) / 2))) t :=
    (Real.continuous_exp.comp
      (((continuous_pow 2).add continuous_const).div_const 2).neg).continuousAt
  have h3 : ContinuousAt (fun s : ℝ ↦ Real.besselI (m - 1) (a * s)) t := by
    have hci : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2) (m - 1, a * t) :=
      Real.continuousAt_besselI (Or.inl (mul_pos ha ht_pos).ne')
    have hp : ContinuousAt (fun s : ℝ ↦ (m - 1, a * s)) t :=
      continuousAt_const.prodMk ((continuous_const_mul a).continuousAt (x := t))
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2)
      (f := fun s : ℝ ↦ (m - 1, a * s)) hci hp
  exact ((h1.mul h2).mul h3).continuousWithinAt

private lemma cdf_noncentralChiSquared_eq_integral_sq {m : ℝ} (hm : 0 < m) (l : ℝ≥0)
    (b : ℝ) :
    cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l) (b ^ 2) =
      ∫ y in (0 : ℝ)..(b ^ 2), TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l y := by
  have := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (k := 2 * m)
    (by positivity) l
  rw [cdf_eq_real, measureReal_def,
    TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity (by positivity),
    withDensity_apply _ measurableSet_Iic]
  have hint : IntegrableOn (fun y ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l y) (Iic (b ^ 2)) :=
    (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal (2 * m) l).integrableOn
  have hl_eq : ∫⁻ y in Iic (b ^ 2), TauCeti.Probability.noncentralChiSquaredPDF (2 * m) l y =
      ∫⁻ y in Iic (b ^ 2), ENNReal.ofReal
        (TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l y) := by
    refine setLIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
    exact TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal _ _ _
  rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun y ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg _ _ _),
    intervalIntegral.integral_of_le (sq_nonneg b)]
  have hsplit : Iic (b ^ 2) = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) (b ^ 2) := by
    ext y
    simp only [mem_Iic, mem_union, mem_Ioc]
    constructor
    · intro hy
      rcases le_or_gt y 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hy⟩
    · rintro (hy | ⟨_, hy⟩)
      · exact le_trans hy (sq_nonneg b)
      · exact hy
  have hzero : ∫ y in Iic (0 : ℝ),
      TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    exact TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hy
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 (b ^ 2)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [mem_Iic.mp hy1, (mem_Ioc.mp hy2).1]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (Iic_subset_Iic.mpr (sq_nonneg b))) (hint.mono_set Ioc_subset_Iic_self),
    hzero, zero_add]

/-- For `0 < m`, `0 < a`, and `0 ≤ b`, `1 - Q_m(a, b)` equals the classical Bessel integral
$\int_0^b t (t / a)^{m - 1} e^{-(t^2 + a^2) / 2} I_{m - 1}(a t)\,dt$. -/
theorem one_sub_marcumQReal_eq_integral_besselI {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 ≤ b) :
    1 - marcumQReal m a b = ∫ t in (0 : ℝ)..b,
      t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
        Real.besselI (m - 1) (a * t) := by
  let l : ℝ≥0 := Real.toNNReal (a ^ 2)
  have hl_val : (l : ℝ) = a ^ 2 := Real.coe_toNNReal _ (sq_nonneg a)
  have hl_pos : 0 < l := by change 0 < (l : ℝ); rw [hl_val]; positivity
  let f : ℝ → ℝ := TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..(x ^ 2), f y
  let g : ℝ → ℝ := fun t ↦
    t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) * Real.besselI (m - 1) (a * t)
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hLHS : ∀ x : ℝ, 0 ≤ x → 1 - marcumQReal m a x = F x := by
    intro x hx
    rw [marcumQReal_def, ite_eq_left hm]
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [F]
    · rw [ite_eq_right (not_le.mpr hx_pos), sub_sub_cancel]
      exact cdf_noncentralChiSquared_eq_integral_sq hm l x
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [hLHS 0 le_rfl, F]
  · rw [hLHS b hb]
    have hdiff_F : ∀ x ∈ Ioo 0 (b + 1), HasDerivAt F (g x) x := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      have hf_int : IntervalIntegrable f volume 0 (x ^ 2) :=
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal (2 * m) l).intervalIntegrable
      have hf_cont : ContinuousAt f (x ^ 2) := by
        have hcont_bessel : ContinuousOn (fun y : ℝ ↦
            (1 / 2 : ℝ) * Real.exp (-(y + (l : ℝ)) / 2) * (y / (l : ℝ)) ^ ((2 * m) / 4 - 1 / 2) *
              Real.besselI ((2 * m) / 2 - 1) (Real.sqrt ((l : ℝ) * y))) (Ioi 0) := by
          intro y hy
          have hy_pos : 0 < y := hy
          have h1 : ContinuousAt (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(z + (l : ℝ)) / 2)) y :=
            continuousAt_const.mul
              (Real.continuous_exp.comp
                (((continuous_id.add continuous_const).neg).div_const 2)).continuousAt
          have h2 : ContinuousAt (fun z : ℝ ↦ (z / (l : ℝ)) ^ ((2 * m) / 4 - 1 / 2)) y :=
            (continuousAt_id.div_const (l : ℝ)).rpow_const
              (Or.inl (div_pos hy_pos (by exact_mod_cast hl_pos)).ne')
          have h3 : ContinuousAt
              (fun z : ℝ ↦ Real.besselI ((2 * m) / 2 - 1) (Real.sqrt ((l : ℝ) * z))) y := by
            have hci := Real.continuousAt_besselI (ν := (2 * m) / 2 - 1)
              (x := Real.sqrt ((l : ℝ) * y))
              (Or.inl (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hl_pos) hy_pos)).ne')
            have hp : ContinuousAt (fun z : ℝ ↦ ((2 * m) / 2 - 1, Real.sqrt ((l : ℝ) * z))) y :=
              continuousAt_const.prodMk
                ((Real.continuous_sqrt.comp (continuous_const_mul (l : ℝ))).continuousAt (x := y))
            exact ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2)
              (f := fun z : ℝ ↦ ((2 * m) / 2 - 1, Real.sqrt ((l : ℝ) * z))) hci hp
          exact ((h1.mul h2).mul h3).continuousWithinAt
        have hev : f =ᶠ[𝓝 (x ^ 2)] fun y : ℝ ↦
            (1 / 2 : ℝ) * Real.exp (-(y + (l : ℝ)) / 2) * (y / (l : ℝ)) ^ ((2 * m) / 4 - 1 / 2) *
              Real.besselI ((2 * m) / 2 - 1) (Real.sqrt ((l : ℝ) * y)) := by
          filter_upwards [eventually_gt_nhds hx2_pos] with y hy
          exact TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI
            (by positivity) hl_pos hy
        exact ((hcont_bessel (x ^ 2) hx2_pos).continuousAt (Ioi_mem_nhds hx2_pos)).congr hev.symm
      have hf_sm := (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal
        (2 * m) l).stronglyMeasurable
      have hF_base : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, f y) (f (x ^ 2)) (x ^ 2) :=
        intervalIntegral.integral_hasDerivAt_right hf_int hf_sm.stronglyMeasurableAtFilter hf_cont
      have hsq_deriv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
        (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
      have hF_comp : HasDerivAt F (f (x ^ 2) * (2 * x)) x :=
        HasDerivAt.comp (h₂ := fun u ↦ ∫ y in (0 : ℝ)..u, f y) (h := fun t : ℝ ↦ t ^ 2)
          x hF_base hsq_deriv
      refine hF_comp.congr_deriv ?_
      rw [show f (x ^ 2) = TauCeti.Probability.noncentralChiSquaredPDFReal (2 * m) l (x ^ 2)
          by rfl,
        TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by positivity) hl_pos hx2_pos]
      have hsqrt : Real.sqrt ((l : ℝ) * x ^ 2) = a * x := by
        rw [hl_val, ← mul_pow, Real.sqrt_sq (mul_pos ha hx_pos).le]
      have hpow : (x ^ 2 / (l : ℝ)) ^ ((2 * m) / 4 - 1 / 2) = (x / a) ^ (m - 1) := by
        rw [hl_val, ← div_pow, show (2 * m) / 4 - 1 / 2 = (1 / 2 : ℝ) * (m - 1) by ring,
          Real.rpow_mul (sq_nonneg (x / a)), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (div_pos hx_pos ha).le]
      have hexp : -(x ^ 2 + (l : ℝ)) / 2 = -((x ^ 2 + a ^ 2) / 2) := by rw [hl_val]; ring
      rw [hsqrt, hpow, show (2 * m) / 2 - 1 = m - 1 by ring, hexp]
      dsimp only [g]
      ring
    have hdiff_G : ∀ x ∈ Ioo 0 (b + 1), HasDerivAt G (g x) x := by
      intro x hx
      have hx_pos : 0 < x := hx.1
      have hg_int : IntervalIntegrable g volume 0 x :=
        intervalIntegrable_marcum_bessel_integrand hm ha hx_pos.le
      have hg_cont := continuousOn_marcum_bessel_integrand (m := m) ha
      exact intervalIntegral.integral_hasDerivAt_right hg_int
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx_pos)
        (hg_cont.continuousAt (Ioi_mem_nhds hx_pos))
    have hdiff_sub : DifferentiableOn ℝ (fun x ↦ F x - G x) (Ioo 0 (b + 1)) := fun x hx ↦
      ((hdiff_F x hx).sub (hdiff_G x hx)).differentiableAt.differentiableWithinAt
    have hderiv_zero : EqOn (deriv (fun x ↦ F x - G x)) 0 (Ioo 0 (b + 1)) := fun x hx ↦ by
      change deriv (F - G) x = 0
      rw [((hdiff_F x hx).sub (hdiff_G x hx)).deriv, sub_self]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff_sub hderiv_zero
    have hF_cont : Continuous F := by
      have hf_all : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal (2 * m) l).intervalIntegrable
      exact (intervalIntegral.continuous_primitive hf_all 0).comp (continuous_pow 2)
    have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
      have hb1 : (0 : ℝ) ≤ b + 1 := by positivity
      have hint_b1 : IntegrableOn g [[0, b + 1]] volume := by
        have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hb1).mp
          (intervalIntegrable_marcum_bessel_integrand hm ha hb1)
        simpa [uIcc_of_le hb1] using hint
      have hprim : ContinuousOn G [[0, b + 1]] :=
        intervalIntegral.continuousOn_primitive_interval hint_b1
      have hG0 : ContinuousWithinAt G (Icc 0 (b + 1)) 0 := by
        simpa [uIcc_of_le hb1] using hprim 0 (by simp [hb1])
      exact hG0.tendsto.mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (eventually_of_mem (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < b + 1))
          fun _ h ↦ Ioc_subset_Icc_self h)))
    have hlim : Tendsto (fun x ↦ F x - G x) (𝓝[>] 0) (𝓝 (F 0 - G 0)) :=
      (hF_cont.continuousAt.continuousWithinAt.tendsto).sub hG_lim
    have hev : (fun x ↦ F x - G x) =ᶠ[𝓝[>] 0] fun _ ↦ c := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < b + 1)] with x hx
      exact hc x hx
    have hc0 : c = 0 := by
      have h0 : F 0 - G 0 = 0 := by simp [F, G]
      rw [h0] at hlim
      exact tendsto_nhds_unique (Tendsto.congr' hev.symm tendsto_const_nhds) hlim
    have hsub := hc b ⟨hb_pos, lt_add_one b⟩
    rw [hc0, sub_eq_zero] at hsub
    exact hsub

/-- For `0 < m`, `0 < a`, and `0 ≤ b`, `Q_m(a, b)` equals the improper Bessel integral
$\int_b^\infty t (t / a)^{m - 1} e^{-(t^2 + a^2) / 2} I_{m - 1}(a t)\,dt$. -/
theorem marcumQReal_eq_integral_besselI {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 ≤ b) :
    marcumQReal m a b = ∫ t in Set.Ioi b,
      t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) *
        Real.besselI (m - 1) (a * t) := by
  let l : ℝ≥0 := Real.toNNReal (a ^ 2)
  let g : ℝ → ℝ := fun t ↦
    t * (t / a) ^ (m - 1) * Real.exp (-((t ^ 2 + a ^ 2) / 2)) * Real.besselI (m - 1) (a * t)
  have h1_sub : ∀ x : ℝ, 0 ≤ x → 1 - marcumQReal m a x = ∫ t in (0 : ℝ)..x, g t :=
    fun x hx ↦ one_sub_marcumQReal_eq_integral_besselI hm ha hx
  have hlim_Q : Tendsto (fun x : ℝ ↦ marcumQReal m a x) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hcdf : Tendsto (fun y : ℝ ↦
        cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l) y) atTop (𝓝 1) :=
      tendsto_cdf_atTop _
    have hsub : Tendsto (fun x : ℝ ↦
        1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * m) l) (x ^ 2))
        atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (hcdf.comp hsq)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [marcumQReal_def, ite_eq_left hm, ite_eq_right (not_le.mpr hx)]
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_Q
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact h1_sub x hx
  have hg_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hbi : 0 ≤ Real.besselI (m - 1) (a * t) :=
      (Real.besselI_pos (by linarith : -1 < m - 1) (mul_pos ha ht_pos)).le
    dsimp only [g]
    positivity
  have hg_int_Ioi_zero : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto 1 0
      (fun x ↦ ?_) tendsto_id ?_
    · by_cases hx : 0 ≤ x
      · exact (intervalIntegrable_marcum_bessel_integrand hm ha hx).1
      · dsimp only [id_eq]
        rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hx).le)]
        exact integrableOn_empty
    · refine hlim_int.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [id_eq]
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact (Real.norm_of_nonneg (hg_nonneg t ht.1)).symm
  have hfull : ∫ t in Ioi (0 : ℝ), g t = 1 :=
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi 0 hg_int_Ioi_zero tendsto_id) hlim_int
  have hsplit : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t b with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hb.trans_lt ht
  have hg_int_Ioc : IntegrableOn g (Ioc 0 b) :=
    hg_int_Ioi_zero.mono_set Ioc_subset_Ioi_self
  have hg_int_Ioi_b : IntegrableOn g (Ioi b) :=
    hg_int_Ioi_zero.mono_set (Ioi_subset_Ioi hb)
  have hdisj : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [(mem_Ioc.mp ht1).2, mem_Ioi.mp ht2]
  have hadd := setIntegral_union hdisj measurableSet_Ioi hg_int_Ioc hg_int_Ioi_b
  rw [← hsplit, hfull, ← intervalIntegral.integral_of_le hb, ← h1_sub b hb] at hadd
  linarith

/-! ### Small-argument bounds and asymptotics for incomplete Gamma and Marcum Q -/

/-- Lower non-asymptotic bound on `TauCeti.lowerIncompleteGamma`: for `0 < s` and `0 ≤ x`,
`exp (-x) * (x ^ s / s) ≤ γ(s, x)`. -/
theorem exp_neg_mul_rpow_div_le_lowerIncompleteGamma {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ s / s) ≤ TauCeti.lowerIncompleteGamma s x := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-x) * t ^ (s - 1)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)).const_mul _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hmono : ∫ t in (0 : ℝ)..x, Real.exp (-x) * t ^ (s - 1) ≤
      ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hx hint1 hint2 fun t ht ↦ ?_
    rw [mul_comm (Real.exp (-x))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
      (Real.rpow_nonneg ht.1 _)
  have heval : ∫ t in (0 : ℝ)..x, Real.exp (-x) * t ^ (s - 1) =
      Real.exp (-x) * (x ^ s / s) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)),
      sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  linarith

/-- Upper non-asymptotic bound on `TauCeti.lowerIncompleteGamma`: for `0 < s` and `0 ≤ x`,
`γ(s, x) ≤ x ^ s / s`. -/
private theorem lowerIncompleteGamma_le_rpow_div {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma s x ≤ x ^ s / s := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < s - 1)
  have hmono : ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) ≤
      ∫ t in (0 : ℝ)..x, t ^ (s - 1) := by
    refine intervalIntegral.integral_mono_on hx hint1 hint2 fun t ht ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have heval : ∫ t in (0 : ℝ)..x, t ^ (s - 1) = x ^ s / s := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1)),
      sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  linarith

/-- Small-argument asymptotic equivalence for the lower incomplete gamma function:
for `0 < s`, `γ(s, x) ~ x ^ s / s` as `x → 0⁺`. -/
theorem lowerIncompleteGamma_isEquivalent {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s x) ~[𝓝[>] 0] (fun x : ℝ ↦ x ^ s / s) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  change Tendsto (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s x / (x ^ s / s)) (𝓝[>] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x : ℝ ↦ Real.exp (-x))
    (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hc : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    have hden_pos : 0 < x ^ s / s := div_pos (Real.rpow_pos_of_pos hx_pos s) hs
    rw [le_div_iff₀ hden_pos]
    exact exp_neg_mul_rpow_div_le_lowerIncompleteGamma hs hx_pos.le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_pos : 0 < x := hx
    have hden_pos : 0 < x ^ s / s := div_pos (Real.rpow_pos_of_pos hx_pos s) hs
    rw [div_le_one hden_pos]
    exact lowerIncompleteGamma_le_rpow_div hs hx_pos.le

/-- Small-argument asymptotic equivalence for the regularized lower incomplete gamma function:
for `0 < s`, `P(s, x) ~ x ^ s / (s * Γ(s))` as `x → 0⁺`. -/
theorem regularizedGamma_isEquivalent {s : ℝ} (hs : 0 < s) :
    (fun x : ℝ ↦ TauCeti.regularizedGamma s x) ~[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ s / (s * Real.Gamma s)) := by
  have h := (lowerIncompleteGamma_isEquivalent hs).div
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma s) (l := 𝓝[>] 0))
  refine (h.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun x ↦ (TauCeti.regularizedGamma_eq_div s x).symm
  · exact Eventually.of_forall fun x ↦ by simp only [Pi.div_apply, div_div]

private lemma gamma_add_one_le_gamma_add_nat {m : ℝ} (hm : 0 < m) :
    ∀ n : ℕ, Real.Gamma (m + 1) ≤ Real.Gamma (m + n + 1)
  | 0 => by simp
  | n + 1 => by
    have hstep : Real.Gamma (m + n + 1) ≤ Real.Gamma (m + (n + 1 : ℕ) + 1) := by
      have hadd : m + (n + 1 : ℕ) + 1 = (m + n + 1) + 1 := by push_cast; ring
      rw [hadd, Real.Gamma_add_one (by positivity : m + n + 1 ≠ 0)]
      have h1 : (1 : ℝ) ≤ m + n + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      exact le_mul_of_one_le_left (Real.Gamma_pos_of_pos (by positivity)).le h1
    exact (gamma_add_one_le_gamma_add_nat hm n).trans hstep

/-- Non-asymptotic lower bound for `1 - Q_m(a, b)`: for `0 < m` and `0 ≤ b`,
`exp (-a^2 / 2) * exp (-b^2 / 2) * ((b^2 / 2)^m / Γ(m + 1)) ≤ 1 - Q_m(a, b)`. -/
theorem exp_mul_rpow_le_one_sub_marcumQReal {m : ℝ} (hm : 0 < m) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-(a ^ 2 / 2)) * Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) ≤
      1 - marcumQReal m a b := by
  rw [one_sub_marcumQReal_eq_tsum hm a hb]
  let f : ℕ → ℝ := fun n ↦
    (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n.factorial) *
      TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
      (Nat.cast_nonneg _)) (TauCeti.regularizedGamma_nonneg _ _)
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nonneg (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (a ^ 2 / 2)).mul_left (Real.exp (-(a ^ 2 / 2))))
    dsimp only [f]
    calc (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n.factorial) *
          TauCeti.regularizedGamma (m + n) (b ^ 2 / 2)
        ≤ (Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n.factorial) * 1 := by
          gcongr
          exact TauCeti.regularizedGamma_le_one _ _
      _ = Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ n / n.factorial) := by ring
  have h0_le : f 0 ≤ ∑' n : ℕ, f n := hf_sum.le_tsum 0 (fun n _ ↦ hf_nonneg n)
  have h0_val : f 0 = Real.exp (-(a ^ 2 / 2)) * TauCeti.regularizedGamma m (b ^ 2 / 2) := by
    simp [f]
  have hreg : Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) ≤
      TauCeti.regularizedGamma m (b ^ 2 / 2) := by
    rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hm.ne']
    have hlow := exp_neg_mul_rpow_div_le_lowerIncompleteGamma hm (by positivity : 0 ≤ b ^ 2 / 2)
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    calc Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / (m * Real.Gamma m))
        = (Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / m)) / Real.Gamma m := by ring
      _ ≤ TauCeti.lowerIncompleteGamma m (b ^ 2 / 2) / Real.Gamma m := by gcongr
  calc Real.exp (-(a ^ 2 / 2)) * Real.exp (-(b ^ 2 / 2)) *
        ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1))
      = Real.exp (-(a ^ 2 / 2)) *
          (Real.exp (-(b ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1))) := by ring
    _ ≤ Real.exp (-(a ^ 2 / 2)) * TauCeti.regularizedGamma m (b ^ 2 / 2) := by gcongr
    _ = f 0 := h0_val.symm
    _ ≤ ∑' n : ℕ, f n := h0_le

/-- Non-asymptotic upper bound for `1 - Q_m(a, b)`: for `0 < m` and `0 ≤ b`,
`1 - Q_m(a, b) ≤ exp (-a^2 / 2) * ((b^2 / 2)^m / Γ(m + 1)) * exp (a^2 * b^2 / 4)`. -/
theorem one_sub_marcumQReal_le_exp_mul_rpow {m : ℝ} (hm : 0 < m) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    1 - marcumQReal m a b ≤
      Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) *
        Real.exp (a ^ 2 * b ^ 2 / 4) := by
  rw [one_sub_marcumQReal_eq_tsum hm a hb]
  let u : ℝ := a ^ 2 / 2
  let x : ℝ := b ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have hx : 0 ≤ x := by positivity
  let f : ℕ → ℝ := fun n ↦
    (Real.exp (-u) * u ^ n / n.factorial) * TauCeti.regularizedGamma (m + n) x
  let g : ℕ → ℝ := fun n ↦
    (Real.exp (-u) * (x ^ m / Real.Gamma (m + 1))) * ((u * x) ^ n / n.factorial)
  have hf_le : ∀ n : ℕ, f n ≤ g n := fun n ↦ by
    have hmn : 0 < m + n := by positivity
    have hreg : TauCeti.regularizedGamma (m + n) x ≤ x ^ m / Real.Gamma (m + 1) * x ^ n := by
      rw [TauCeti.regularizedGamma_eq_div]
      have hup := lowerIncompleteGamma_le_rpow_div hmn hx
      have hgam_le : Real.Gamma (m + 1) ≤ Real.Gamma (m + n + 1) :=
        gamma_add_one_le_gamma_add_nat hm n
      have hgam_eq : (m + n) * Real.Gamma (m + n) = Real.Gamma (m + n + 1) := by
        rw [← Real.Gamma_add_one hmn.ne']
      have hx_pow : x ^ (m + n) = x ^ m * x ^ n := by
        rcases hx.eq_or_lt with hx0 | hx_pos
        · rw [← hx0, Real.zero_rpow hmn.ne', Real.zero_rpow hm.ne', zero_mul]
        · rw [Real.rpow_add hx_pos, Real.rpow_natCast]
      have hG1 : 0 < Real.Gamma (m + n) := Real.Gamma_pos_of_pos hmn
      have hG2 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
      calc TauCeti.lowerIncompleteGamma (m + n) x / Real.Gamma (m + n)
          ≤ (x ^ (m + n) / (m + n)) / Real.Gamma (m + n) := by gcongr
        _ = x ^ (m + n) / Real.Gamma (m + n + 1) := by rw [div_div, hgam_eq]
        _ = (x ^ m * x ^ n) / Real.Gamma (m + n + 1) := by rw [hx_pow]
        _ ≤ (x ^ m * x ^ n) / Real.Gamma (m + 1) := by gcongr
        _ = x ^ m / Real.Gamma (m + 1) * x ^ n := by ring
    dsimp only [f, g]
    calc (Real.exp (-u) * u ^ n / n.factorial) * TauCeti.regularizedGamma (m + n) x
        ≤ (Real.exp (-u) * u ^ n / n.factorial) * (x ^ m / Real.Gamma (m + 1) * x ^ n) := by
          gcongr
      _ = (Real.exp (-u) * (x ^ m / Real.Gamma (m + 1))) * ((u * x) ^ n / n.factorial) := by
          rw [mul_pow]; ring
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial u).mul_left (Real.exp (-u)))
    · exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hu _))
        (Nat.cast_nonneg _)) (TauCeti.regularizedGamma_nonneg _ _)
    · dsimp only [f]
      calc (Real.exp (-u) * u ^ n / n.factorial) * TauCeti.regularizedGamma (m + n) x
          ≤ (Real.exp (-u) * u ^ n / n.factorial) * 1 := by
            gcongr; exact TauCeti.regularizedGamma_le_one _ _
        _ = Real.exp (-u) * (u ^ n / n.factorial) := by ring
  have hg_sum : Summable g :=
    (Real.summable_pow_div_factorial (u * x)).mul_left
      (Real.exp (-u) * (x ^ m / Real.Gamma (m + 1)))
  have htsum_le := hf_sum.tsum_le_tsum hf_le hg_sum
  have hg_eval : ∑' n : ℕ, g n =
      Real.exp (-u) * (x ^ m / Real.Gamma (m + 1)) * Real.exp (u * x) := by
    dsimp only [g]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hux : u * x = a ^ 2 * b ^ 2 / 4 := by dsimp only [u, x]; ring
  calc ∑' n : ℕ, f n ≤ ∑' n : ℕ, g n := htsum_le
    _ = Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) *
          Real.exp (a ^ 2 * b ^ 2 / 4) := by rw [hg_eval, hux]

/-- Small-argument asymptotic equivalence for `1 - Q_m(a, b)` as `b → 0⁺`: for `0 < m` and
`a : ℝ`, `1 - Q_m(a, b) ~ exp (-a^2 / 2) * ((b^2 / 2)^m / Γ(m + 1))` as `b → 0⁺`. -/
theorem one_sub_marcumQReal_isEquivalent {m : ℝ} (hm : 0 < m) (a : ℝ) :
    (fun b : ℝ ↦ 1 - marcumQReal m a b) ~[𝓝[>] 0]
      (fun b : ℝ ↦ Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  change Tendsto (fun b : ℝ ↦ (1 - marcumQReal m a b) /
    (Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)))) (𝓝[>] 0) (𝓝 1)
  have hlow_lim : Tendsto (fun b : ℝ ↦ Real.exp (-(b ^ 2 / 2))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun b : ℝ ↦ Real.exp (-(b ^ 2 / 2))) 0 :=
      (Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg)).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  have hup_lim : Tendsto (fun b : ℝ ↦ Real.exp (a ^ 2 * b ^ 2 / 4)) (𝓝[>] 0) (𝓝 1) := by
    have hq : Continuous fun b : ℝ ↦ a ^ 2 * b ^ 2 / 4 :=
      ((continuous_const_mul (a ^ 2)).comp (continuous_pow 2)).div_const 4
    have hc : ContinuousAt (fun b : ℝ ↦ Real.exp (a ^ 2 * b ^ 2 / 4)) 0 :=
      (Real.continuous_exp.comp hq).continuousAt
    simpa using hc.continuousWithinAt.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb_pos : 0 < b := hb
    have hG : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hden : 0 < Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) :=
      mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos (by positivity) _) hG)
    rw [le_div_iff₀ hden]
    calc Real.exp (-(b ^ 2 / 2)) *
          (Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)))
        = Real.exp (-(a ^ 2 / 2)) * Real.exp (-(b ^ 2 / 2)) *
            ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) := by ring
      _ ≤ 1 - marcumQReal m a b := exp_mul_rpow_le_one_sub_marcumQReal hm a hb_pos.le
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb_pos : 0 < b := hb
    have hG : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hden : 0 < Real.exp (-(a ^ 2 / 2)) * ((b ^ 2 / 2) ^ m / Real.Gamma (m + 1)) :=
      mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos (by positivity) _) hG)
    rw [div_le_iff₀ hden, mul_comm (Real.exp (a ^ 2 * b ^ 2 / 4))]
    exact one_sub_marcumQReal_le_exp_mul_rpow hm a hb_pos.le

/-! ### Quadratic incomplete Gamma integral evaluation -/

/-- Quadratic substitution evaluation for the incomplete gamma integral:
for `0 < m`, `0 < A`, and `0 ≤ y`,
`∫ r in 0..y, r ^ (2 * m - 1) * exp (-(A * r^2)) = (1 / 2) * A ^ (-m) * γ(m, A * y^2)`. -/
theorem integral_rpow_mul_exp_neg_sq {m A y : ℝ} (hm : 0 < m) (hA : 0 < A) (hy : 0 ≤ y) :
    ∫ r in (0 : ℝ)..y, r ^ (2 * m - 1) * Real.exp (-(A * r ^ 2)) =
      (1 / 2 : ℝ) * A ^ (-m) * TauCeti.lowerIncompleteGamma m (A * y ^ 2) := by
  let f : ℝ → ℝ := fun r ↦ r ^ (2 * m - 1) * Real.exp (-(A * r ^ 2))
  let F : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, f r
  let G : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * A ^ (-m) * TauCeti.lowerIncompleteGamma m (A * u ^ 2)
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦ by
    have hpow := intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < 2 * m - 1) (a := u) (b := v)
    have hexp : Continuous fun r : ℝ ↦ Real.exp (-(A * r ^ 2)) :=
      Real.continuous_exp.comp ((continuous_const_mul A |>.comp (continuous_pow 2)).neg)
    exact hpow.mul_continuousOn hexp.continuousOn
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right]
  · have hdiff_F : ∀ u ∈ Ioo 0 (y + 1), HasDerivAt F (f u) u := fun u hu ↦ by
      have hu_pos : 0 < u := hu.1
      have hexp : Continuous fun r : ℝ ↦ Real.exp (-(A * r ^ 2)) :=
        Real.continuous_exp.comp ((continuous_const_mul A |>.comp (continuous_pow 2)).neg)
      have hf_cont : ContinuousOn f (Ioi 0) := fun r hr ↦
        ((Real.continuousAt_rpow_const r (2 * m - 1)
          (Or.inl (ne_of_gt hr))).mul hexp.continuousAt).continuousWithinAt
      exact intervalIntegral.integral_hasDerivAt_right (hf_int 0 u)
        (hf_cont.stronglyMeasurableAtFilter isOpen_Ioi u hu_pos)
        (hf_cont.continuousAt (Ioi_mem_nhds hu_pos))
    have hdiff_G : ∀ u ∈ Ioo 0 (y + 1), HasDerivAt G (f u) u := fun u hu ↦ by
      have hu_pos : 0 < u := hu.1
      have hAu_pos : 0 < A * u ^ 2 := mul_pos hA (sq_pos_of_pos hu_pos)
      have houter := TauCeti.hasDerivAt_lowerIncompleteGamma hm hAu_pos
      have hinner : HasDerivAt (fun t : ℝ ↦ A * t ^ 2) (A * (2 * u)) u :=
        ((hasDerivAt_pow 2 u).const_mul A).congr_deriv (by norm_num)
      have hcomp := (houter.comp u hinner).const_mul ((1 / 2 : ℝ) * A ^ (-m))
      refine hcomp.congr_deriv ?_
      have hpow : (A * u ^ 2) ^ (m - 1) = A ^ (m - 1) * u ^ (2 * m - 2) := by
        rw [Real.mul_rpow hA.le (sq_nonneg u), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
        congr 2; ring
      have hA_pow : A ^ (-m) * A ^ (m - 1) * A = 1 := by
        calc A ^ (-m) * A ^ (m - 1) * A = A ^ (-m) * (A ^ (m - 1) * A) := by ring
          _ = A ^ (-m) * A ^ m := by
            rw [← Real.rpow_add_one hA.ne' (m - 1), sub_add_cancel]
          _ = A ^ (-m + m) := (Real.rpow_add hA (-m) m).symm
          _ = 1 := by simp
      have hu_pow : u ^ (2 * m - 2) * u = u ^ (2 * m - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu_pos]
        congr 1; ring
      dsimp only [f]
      calc (1 / 2 : ℝ) * A ^ (-m) *
            ((A * u ^ 2) ^ (m - 1) * Real.exp (-(A * u ^ 2)) * (A * (2 * u)))
          = (A ^ (-m) * A ^ (m - 1) * A) * (u ^ (2 * m - 2) * u) * Real.exp (-(A * u ^ 2)) := by
            rw [hpow]; ring
        _ = u ^ (2 * m - 1) * Real.exp (-(A * u ^ 2)) := by rw [hA_pow, hu_pow, one_mul]
    have hdiff_sub : DifferentiableOn ℝ (fun u ↦ F u - G u) (Ioo 0 (y + 1)) := fun u hu ↦
      ((hdiff_F u hu).sub (hdiff_G u hu)).differentiableAt.differentiableWithinAt
    have hderiv_zero : EqOn (deriv (fun u ↦ F u - G u)) 0 (Ioo 0 (y + 1)) := fun u hu ↦ by
      change deriv (F - G) u = 0
      rw [((hdiff_F u hu).sub (hdiff_G u hu)).deriv, sub_self]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      hdiff_sub hderiv_zero
    have hF_cont : Continuous F := intervalIntegral.continuous_primitive hf_int 0
    have hG_cont : Continuous G :=
      continuous_const.mul ((TauCeti.continuous_lowerIncompleteGamma m).comp
        (continuous_const_mul A |>.comp (continuous_pow 2)))
    have hlim : Tendsto (fun u ↦ F u - G u) (𝓝[>] 0) (𝓝 (F 0 - G 0)) :=
      (hF_cont.continuousAt.sub hG_cont.continuousAt).continuousWithinAt
    have hev : (fun u ↦ F u - G u) =ᶠ[𝓝[>] 0] fun _ ↦ c := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < y + 1)] with u hu
      exact hc u hu
    have hc0 : c = 0 := by
      have h0 : F 0 - G 0 = 0 := by simp [F, G]
      rw [h0] at hlim
      exact tendsto_nhds_unique (Tendsto.congr' hev.symm tendsto_const_nhds) hlim
    have hsub := hc y ⟨hy_pos, lt_add_one y⟩
    rw [hc0, sub_eq_zero] at hsub
    exact hsub

/-! ### Concrete special values -/

/-- Exact closed-form evaluation at order `m = 1`, `a = 0`, `b = √2`: `Q_1(0, √2) = exp (-1)`. -/
theorem marcumQReal_one_zero_sqrt_two : marcumQReal 1 0 (Real.sqrt 2) = Real.exp (-1) := by
  rw [marcumQReal_one_zero (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Evaluation at a nonpositive threshold: `Q_1(0, -1) = 1`. -/
theorem marcumQReal_zero_neg_one : marcumQReal 1 0 (-1) = 1 :=
  marcumQReal_of_nonpos_right one_pos 0 (by norm_num)

end Real

end
