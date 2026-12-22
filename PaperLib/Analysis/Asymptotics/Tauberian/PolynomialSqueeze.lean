module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.Polynomial.OneSidedApproximation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Vanishing-at-Zero One-Sided Polynomial Squeeze for the Exponential Step Kernel

Building on `TauCeti.Analysis.Polynomial.OneSidedApproximation` and
`TauCeti.MeasureTheory.Integral.RpowLaplace`, this module proves Karamata's vanishing-at-zero
one-sided polynomial approximation bounds for the step kernel $\mathbf{1}_{[\mathrm{e}^{-1}, 1]}(u)$
on $[0, 1]$ with weighted coefficient sums $\sum_j c_j (j + 1)^{-\rho}$ arbitrarily close to
$\Gamma(\rho + 1)^{-1}$ for every $\rho \ge 0$.

## Main declarations

- `Asymptotics.exists_polynomial_ge_exp_step_div`: upper vanishing-at-zero polynomial squeeze
  $\mathbf{1}_{[\mathrm{e}^{-1}, 1]}(u) \le u P_+(u)$ on $[0, 1]$ with
  $\sum_j c_j (j + 1)^{-\rho} \le \Gamma(\rho + 1)^{-1} + \eta$.
- `Asymptotics.exists_polynomial_le_exp_step_div`: lower vanishing-at-zero polynomial squeeze
  $u P_-(u) \le \mathbf{1}_{[\mathrm{e}^{-1}, 1]}(u)$ on $[0, 1]$ with
  $\Gamma(\rho + 1)^{-1} - \eta \le \sum_j c_j (j + 1)^{-\rho}$.
-/

@[expose] public section

open Filter MeasureTheory Set Polynomial

namespace Asymptotics

/-! ### Vanishing-at-Zero One-Sided Polynomial Squeeze for the Exponential Step Kernel -/

private noncomputable def stepDivRamp (b w u : ℝ) : ℝ :=
  max 0 (min 1 ((u - b) / w)) / max u b

private lemma continuous_stepDivRamp {b : ℝ} (hb : 0 < b) (w : ℝ) :
    Continuous (stepDivRamp b w) :=
  (continuous_const.max (continuous_const.min
    ((continuous_id.sub continuous_const).div_const w))).div
    (continuous_id.max continuous_const) fun u ↦ (hb.trans_le (le_max_right u b)).ne'

private lemma stepDivRamp_nonneg {b : ℝ} (hb : 0 < b) (w u : ℝ) : 0 ≤ stepDivRamp b w u :=
  div_nonneg (le_max_left _ _) (hb.trans_le (le_max_right u b)).le

private lemma stepDivRamp_eq_zero {b w u : ℝ} (hw : 0 < w) (hu : u ≤ b) :
    stepDivRamp b w u = 0 := by
  dsimp only [stepDivRamp]
  rw [max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)),
    zero_div]

private lemma stepDivRamp_eq_inv {b w u : ℝ} (hw : 0 < w) (hu : b + w ≤ u) :
    stepDivRamp b w u = u⁻¹ := by
  dsimp only [stepDivRamp]
  rw [min_eq_left ((le_div_iff₀ hw).mpr (by linarith)), max_eq_right zero_le_one,
    max_eq_left (by linarith), one_div]

private lemma stepDivRamp_le_inv {b w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    stepDivRamp b w u ≤ u⁻¹ := by
  by_cases hbu : b ≤ u
  · dsimp only [stepDivRamp]
    rw [max_eq_left hbu, ← one_div]
    exact div_le_div_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) hu.le
  · rw [stepDivRamp_eq_zero hw (not_le.mp hbu).le]; exact inv_nonneg.mpr hu.le

private lemma exp_mem_polynomial_sum {ρ : ℝ} (P : ℝ[X]) (t : ℝ) :
    t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (t ^ (ρ - 1) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))) := by
  rw [P.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_natCast_mul]
  have hexp : Real.exp (-t) * Real.exp (j * -t) = Real.exp (-(((j + 1 : ℕ) : ℝ) * t)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc t ^ (ρ - 1) * Real.exp (-t) * (P.coeff j * Real.exp (j * -t))
      = P.coeff j * (t ^ (ρ - 1) * (Real.exp (-t) * Real.exp (j * -t))) := by ring
    _ = P.coeff j * (t ^ (ρ - 1) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))) := by rw [hexp]

private lemma integrableOn_Ioi_rpow_sub_one_exp_neg_mul_polynomial {ρ : ℝ} (hρ : 0 < ρ)
    (P : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)))
      (Ioi 0) volume := by
  have hsum : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (t ^ (ρ - 1) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t)))) (Ioi 0) volume :=
    integrable_finsetSum _ fun j _ ↦ (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      hρ (by positivity)).const_mul (P.coeff j)
  exact hsum.congr_fun (fun t _ ↦ (exp_mem_polynomial_sum P t).symm) measurableSet_Ioi

private lemma integral_Ioi_rpow_sub_one_exp_neg_mul_polynomial {ρ : ℝ} (hρ : 0 < ρ) (P : ℝ[X]) :
    ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) =
      Real.Gamma ρ * ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (((j + 1 : ℕ) : ℝ) ^ (-ρ)) := by
  have h_int : ∀ j : ℕ, IntegrableOn
      (fun t : ℝ ↦ P.coeff j * (t ^ (ρ - 1) * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))))
      (Ioi 0) volume := fun j ↦
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hρ (by positivity)).const_mul (P.coeff j)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ exp_mem_polynomial_sum P t),
    integral_finsetSum _ (fun j _ ↦ h_int j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hj_pos,
    one_div, Real.inv_rpow hj_pos.le, ← Real.rpow_neg hj_pos.le]
  ring

private lemma integrableOn_indicator_Ioc_rpow_sub_one {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    IntegrableOn ((Ioc (0 : ℝ) B).indicator (fun t ↦ t ^ (ρ - 1))) (Ioi 0) volume := by
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
  change IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1)) (Ioc 0 B) (volume.restrict (Ioi 0))
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma integral_indicator_Ioc_rpow_sub_one {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) :
    ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) B).indicator (fun t ↦ t ^ (ρ - 1)) t = B ^ ρ / ρ := by
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hB, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hρ.ne', sub_zero]

private lemma stepDivRamp_exp_le_indicator {ρ b w t : ℝ} (hb0 : 0 < b) (hw : 0 < w) (ht : 0 < t) :
    t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t)) ≤
      (Ioc (0 : ℝ) (-Real.log b)).indicator (fun t ↦ t ^ (ρ - 1)) t := by
  by_cases htB : t ≤ -Real.log b
  · rw [indicator_of_mem (s := Ioc (0 : ℝ) (-Real.log b)) ⟨ht, htB⟩]
    calc t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t))
        ≤ t ^ (ρ - 1) * Real.exp (-t) * (Real.exp (-t))⁻¹ :=
          mul_le_mul_of_nonneg_left (stepDivRamp_le_inv hw (Real.exp_pos (-t)))
            (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
      _ = t ^ (ρ - 1) := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  · rw [indicator_of_notMem (s := Ioc (0 : ℝ) (-Real.log b)) (fun h ↦ htB h.2)]
    have hexp_le : Real.exp (-t) ≤ b := by rw [← Real.exp_log hb0, Real.exp_le_exp]; linarith
    rw [stepDivRamp_eq_zero hw hexp_le, mul_zero]

private lemma integrableOn_stepDivRamp {ρ b w : ℝ} (hρ : 0 < ρ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t)))
      (Ioi 0) volume := by
  have hB : 0 ≤ -Real.log b := neg_nonneg.mpr (Real.log_nonpos hb0.le hb1)
  have h_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_id.pow_const (ρ - 1)).mul (Real.measurable_exp.comp measurable_neg)).mul
      ((continuous_stepDivRamp hb0 w).measurable.comp
        (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable
  refine (integrableOn_indicator_Ioc_rpow_sub_one hρ hB).mono' h_meas
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
    (Real.exp_nonneg _)) (stepDivRamp_nonneg hb0 w _))]
  exact stepDivRamp_exp_le_indicator hb0 hw ht

private lemma integral_stepDivRamp_le {ρ b w : ℝ} (hρ : 0 < ρ) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t)) ≤
      (-Real.log b) ^ ρ / ρ := by
  have hB : 0 ≤ -Real.log b := neg_nonneg.mpr (Real.log_nonpos hb0.le hb1)
  exact (setIntegral_mono_on (integrableOn_stepDivRamp hρ hb0 hb1 hw)
    (integrableOn_indicator_Ioc_rpow_sub_one hρ hB) measurableSet_Ioi
    fun _ ht ↦ stepDivRamp_exp_le_indicator hb0 hw ht).trans_eq
    (integral_indicator_Ioc_rpow_sub_one hρ hB)

private lemma le_integral_stepDivRamp {ρ b w : ℝ} (hρ : 0 < ρ) (hb0 : 0 < b) (hw : 0 < w)
    (hbw1 : b + w ≤ 1) :
    (-Real.log (b + w)) ^ ρ / ρ ≤
      ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp b w (Real.exp (-t)) := by
  have hbw0 : 0 < b + w := add_pos hb0 hw
  have hB : 0 ≤ -Real.log (b + w) := neg_nonneg.mpr (Real.log_nonpos hbw0.le hbw1)
  refine (integral_indicator_Ioc_rpow_sub_one hρ hB).symm.trans_le
    (setIntegral_mono_on (integrableOn_indicator_Ioc_rpow_sub_one hρ hB)
      (integrableOn_stepDivRamp hρ hb0 (by linarith) hw) measurableSet_Ioi fun t ht ↦ ?_)
  by_cases htB : t ≤ -Real.log (b + w)
  · rw [indicator_of_mem (s := Ioc (0 : ℝ) (-Real.log (b + w))) ⟨ht, htB⟩]
    have hexp_ge : b + w ≤ Real.exp (-t) := by rw [← Real.exp_log hbw0, Real.exp_le_exp]; linarith
    rw [stepDivRamp_eq_inv hw hexp_ge, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  · rw [indicator_of_notMem (s := Ioc (0 : ℝ) (-Real.log (b + w))) (fun h ↦ htB h.2)]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
      (stepDivRamp_nonneg hb0 w _)

private lemma poly_sum_rpow_eq_range (P : ℝ[X]) (ρ : ℝ) :
    P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-ρ) :=
  P.sum_over_range (f := fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ))
    (fun j ↦ zero_mul (((j + 1 : ℕ) : ℝ) ^ (-ρ)))

/-- Upper vanishing-at-zero one-sided polynomial approximation for the exponential step kernel on
$[0, 1]$: for every $\rho \ge 0$ and $\eta > 0$, there exists $P_+ \in \mathbb{R}[X]$ such that
$\mathbf{1}_{[\mathrm{e}^{-1}, 1]}(u) \le u P_+(u)$ on $[0, 1]$ and
$\sum_{j=0}^{\deg P_+} c_j (j + 1)^{-\rho} \le \Gamma(\rho + 1)^{-1} + \eta$. -/
theorem exists_polynomial_ge_exp_step_div {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) :
    ∃ P : ℝ[X],
      (∀ u ∈ Icc (0 : ℝ) 1, (if Real.exp (-1) ≤ u then (1 : ℝ) else 0) ≤ u * P.eval u) ∧
      P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) ≤ (Real.Gamma (ρ + 1))⁻¹ + η := by
  let a : ℝ := Real.exp (-1)
  have ha0 : 0 < a := Real.exp_pos (-1)
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · let w : ℝ := a / 2
    have hw : 0 < w := half_pos ha0
    have haw : 0 < a - w := by dsimp only [w]; linarith
    obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_ge_of_continuousOn
      (continuous_stepDivRamp haw w).continuousOn (a := 0) (b := 1) hη
    refine ⟨P, fun u hu ↦ ?_, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hP u hu).1 hu.1)
      split_ifs with h_au
      · rw [stepDivRamp_eq_inv hw (by linarith), mul_inv_cancel₀ (ha0.trans_le h_au).ne']
      · exact mul_nonneg hu.1 (stepDivRamp_nonneg haw w u)
    · rw [poly_sum_rpow_eq_range]
      have hP1 := (hP 1 ⟨zero_le_one, le_rfl⟩).2
      rw [stepDivRamp_eq_inv hw (by linarith : a - w + w ≤ 1), inv_one] at hP1
      have h_eval : ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-(0 : ℝ)) = P.eval 1 := by
        rw [P.eval_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp
      rwa [h_eval, zero_add, Real.Gamma_one, inv_one]
  · have hΓ_pos : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ_pos
    have hΓ1 : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ_pos.ne'
    have h_cont : ContinuousAt (fun x : ℝ ↦ (-Real.log x) ^ ρ / (ρ * Real.Gamma ρ)) a :=
      (ContinuousAt.rpow_const ((Real.continuousAt_log ha0.ne').neg) (Or.inr hρ_pos.le)).div
        continuousAt_const (mul_pos hρ_pos hΓ_pos).ne'
    have h_val : (-Real.log a) ^ ρ / (ρ * Real.Gamma ρ) = (Real.Gamma (ρ + 1))⁻¹ := by
      dsimp only [a]; rw [Real.log_exp, neg_neg, Real.one_rpow, hΓ1, one_div]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont (η / 2) (half_pos hη)
    let w : ℝ := min (a / 2) (δ / 2)
    have hw : 0 < w := lt_min (half_pos ha0) (half_pos hδ_pos)
    have haw : 0 < a - w := by have : w ≤ a / 2 := min_le_left _ _; linarith
    have h_close := hδ (x := a - w) (by
      rw [Real.dist_eq, show a - w - a = -w by ring, abs_neg, abs_of_pos hw]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    rw [h_val, Real.dist_eq] at h_close
    have h_ramp_bound : (-Real.log (a - w)) ^ ρ / (ρ * Real.Gamma ρ) <
        (Real.Gamma (ρ + 1))⁻¹ + η / 2 := by linarith [(le_abs_self _).trans_lt h_close]
    obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_ge_of_continuousOn
      (continuous_stepDivRamp haw w).continuousOn (a := 0) (b := 1) (half_pos hη)
    refine ⟨P, fun u hu ↦ ?_, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hP u hu).1 hu.1)
      split_ifs with h_au
      · rw [stepDivRamp_eq_inv hw (by linarith), mul_inv_cancel₀ (ha0.trans_le h_au).ne']
      · exact mul_nonneg hu.1 (stepDivRamp_nonneg haw w u)
    · rw [poly_sum_rpow_eq_range]
      have h_int_ramp := integrableOn_stepDivRamp hρ_pos haw (by linarith) hw
      have h_int_err :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hρ_pos zero_lt_one).const_mul (η / 2)
      have h_mono : ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) ≤
          ∫ t in Ioi (0 : ℝ), (t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp (a - w) w (Real.exp (-t)) +
            (η / 2) * (t ^ (ρ - 1) * Real.exp (-(1 * t)))) :=
        setIntegral_mono_on (integrableOn_Ioi_rpow_sub_one_exp_neg_mul_polynomial hρ_pos P)
          (h_int_ramp.add h_int_err) measurableSet_Ioi fun t ht ↦ by
            have ht_pos : 0 < t := ht
            have hu_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
              ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith)⟩
            calc t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t))
                ≤ t ^ (ρ - 1) * Real.exp (-t) * (stepDivRamp (a - w) w (Real.exp (-t)) + η / 2) :=
                  mul_le_mul_of_nonneg_left (hP _ hu_mem).2
                    (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_nonneg _))
              _ = t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp (a - w) w (Real.exp (-t)) +
                  (η / 2) * (t ^ (ρ - 1) * Real.exp (-(1 * t))) := by rw [one_mul]; ring
      rw [integral_add h_int_ramp h_int_err, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hρ_pos zero_lt_one, div_one, Real.one_rpow,
        one_mul, integral_Ioi_rpow_sub_one_exp_neg_mul_polynomial hρ_pos P] at h_mono
      have h_div := (div_le_div_iff_of_pos_right hΓ_pos).mpr
        (h_mono.trans (add_le_add (integral_stepDivRamp_le hρ_pos haw (by linarith) hw) le_rfl))
      rw [mul_div_cancel_left₀ _ hΓ_pos.ne', add_div, mul_div_cancel_right₀ _ hΓ_pos.ne',
        div_div] at h_div
      linarith

/-- Lower vanishing-at-zero one-sided polynomial approximation for the exponential step kernel on
$[0, 1]$: for every $\rho \ge 0$ and $\eta > 0$, there exists $P_- \in \mathbb{R}[X]$ such that
$u P_-(u) \le \mathbf{1}_{[\mathrm{e}^{-1}, 1]}(u)$ on $[0, 1]$ and
$\Gamma(\rho + 1)^{-1} - \eta \le \sum_{j=0}^{\deg P_-} c_j (j + 1)^{-\rho}$. -/
theorem exists_polynomial_le_exp_step_div {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) :
    ∃ P : ℝ[X],
      (∀ u ∈ Icc (0 : ℝ) 1, u * P.eval u ≤ if Real.exp (-1) ≤ u then (1 : ℝ) else 0) ∧
      (Real.Gamma (ρ + 1))⁻¹ - η ≤ P.sum (fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) := by
  let a : ℝ := Real.exp (-1)
  have ha0 : 0 < a := Real.exp_pos (-1)
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · let w : ℝ := (1 - a) / 2
    have hw : 0 < w := half_pos (sub_pos.mpr ha1)
    obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_le_of_continuousOn
      (continuous_stepDivRamp ha0 w).continuousOn (a := 0) (b := 1) hη
    refine ⟨P, fun u hu ↦ (mul_le_mul_of_nonneg_left (hP u hu).2 hu.1).trans ?_, ?_⟩
    · split_ifs with h_au
      · have hu_pos : 0 < u := ha0.trans_le h_au
        exact (mul_le_mul_of_nonneg_left (stepDivRamp_le_inv hw hu_pos) hu.1).trans_eq
          (mul_inv_cancel₀ hu_pos.ne')
      · rw [stepDivRamp_eq_zero hw (not_le.mp h_au).le, mul_zero]
    · rw [poly_sum_rpow_eq_range]
      have hP1 := (hP 1 ⟨zero_le_one, le_rfl⟩).1
      rw [stepDivRamp_eq_inv hw (by dsimp only [w]; linarith : a + w ≤ 1), inv_one] at hP1
      have h_eval : ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-(0 : ℝ)) = P.eval 1 := by
        rw [P.eval_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp
      rwa [h_eval, zero_add, Real.Gamma_one, inv_one]
  · have hΓ_pos : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ_pos
    have hΓ1 : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ_pos.ne'
    have h_cont : ContinuousAt (fun x : ℝ ↦ (-Real.log x) ^ ρ / (ρ * Real.Gamma ρ)) a :=
      (ContinuousAt.rpow_const ((Real.continuousAt_log ha0.ne').neg) (Or.inr hρ_pos.le)).div
        continuousAt_const (mul_pos hρ_pos hΓ_pos).ne'
    have h_val : (-Real.log a) ^ ρ / (ρ * Real.Gamma ρ) = (Real.Gamma (ρ + 1))⁻¹ := by
      dsimp only [a]; rw [Real.log_exp, neg_neg, Real.one_rpow, hΓ1, one_div]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h_cont (η / 2) (half_pos hη)
    let w : ℝ := min ((1 - a) / 2) (δ / 2)
    have hw : 0 < w := lt_min (half_pos (sub_pos.mpr ha1)) (half_pos hδ_pos)
    have haw1 : a + w ≤ 1 := by have : w ≤ (1 - a) / 2 := min_le_left _ _; linarith
    have h_close := hδ (x := a + w) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hw]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    rw [h_val, Real.dist_eq, abs_sub_comm] at h_close
    have h_ramp_bound : (Real.Gamma (ρ + 1))⁻¹ - η / 2 <
        (-Real.log (a + w)) ^ ρ / (ρ * Real.Gamma ρ) := by
      linarith [(le_abs_self _).trans_lt h_close]
    obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_le_of_continuousOn
      (continuous_stepDivRamp ha0 w).continuousOn (a := 0) (b := 1) (half_pos hη)
    refine ⟨P, fun u hu ↦ (mul_le_mul_of_nonneg_left (hP u hu).2 hu.1).trans ?_, ?_⟩
    · split_ifs with h_au
      · have hu_pos : 0 < u := ha0.trans_le h_au
        exact (mul_le_mul_of_nonneg_left (stepDivRamp_le_inv hw hu_pos) hu.1).trans_eq
          (mul_inv_cancel₀ hu_pos.ne')
      · rw [stepDivRamp_eq_zero hw (not_le.mp h_au).le, mul_zero]
    · rw [poly_sum_rpow_eq_range]
      have h_int_ramp := integrableOn_stepDivRamp hρ_pos ha0 ha1.le hw
      have h_int_err :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hρ_pos zero_lt_one).const_mul (η / 2)
      have h_mono : ∫ t in Ioi (0 : ℝ),
          (t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp a w (Real.exp (-t)) -
            (η / 2) * (t ^ (ρ - 1) * Real.exp (-(1 * t)))) ≤
          ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) :=
        setIntegral_mono_on (h_int_ramp.sub h_int_err)
          (integrableOn_Ioi_rpow_sub_one_exp_neg_mul_polynomial hρ_pos P) measurableSet_Ioi
          fun t ht ↦ by
            have ht_pos : 0 < t := ht
            have hu_mem : Real.exp (-t) ∈ Icc (0 : ℝ) 1 :=
              ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith)⟩
            calc t ^ (ρ - 1) * Real.exp (-t) * stepDivRamp a w (Real.exp (-t)) -
                  (η / 2) * (t ^ (ρ - 1) * Real.exp (-(1 * t)))
                = t ^ (ρ - 1) * Real.exp (-t) * (stepDivRamp a w (Real.exp (-t)) - η / 2) := by
                  rw [one_mul]; ring
              _ ≤ t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) :=
                  mul_le_mul_of_nonneg_left (hP _ hu_mem).1
                    (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_nonneg _))
      rw [integral_sub h_int_ramp h_int_err, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hρ_pos zero_lt_one, div_one, Real.one_rpow,
        one_mul, integral_Ioi_rpow_sub_one_exp_neg_mul_polynomial hρ_pos P] at h_mono
      have h_div := (div_le_div_iff_of_pos_right hΓ_pos).mpr
        ((sub_le_sub_right (le_integral_stepDivRamp hρ_pos ha0 hw haw1) _).trans h_mono)
      rw [mul_div_cancel_left₀ _ hΓ_pos.ne', sub_div, mul_div_cancel_right₀ _ hΓ_pos.ne',
        div_div] at h_div
      linarith

end Asymptotics
