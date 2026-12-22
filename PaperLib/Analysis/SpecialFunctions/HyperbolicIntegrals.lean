module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues

/-!
# Classical Hyperbolic and Trigonometric Integrals

Classical exact definite integrals and finite-cutoff tail bounds of hyperbolic and trigonometric
rational functions (Gradshteyn–Ryzhik 3.411.3, 3.511.4, 2.553.3, and 3.613.1).

## Main declarations

* `Real.integral_t_div_exp_two_pi_sub_one`, `Real.integral_t_div_exp_two_pi_add_one`,
  `Real.integral_Ioi_t_div_exp_two_pi_add_one_le`,
  `Real.integral_Ioi_t_div_exp_two_pi_add_one_le_div`: GR 3.411.3 moments and tail bounds.
* `Real.integral_cosh_div_cosh`, `Real.integral_cosh_div_cosh_elliptic`,
  `Real.integral_Ioi_cosh_div_cosh_elliptic_le`,
  `Real.integral_Ioi_cosh_div_cosh_elliptic_le_div`: GR 3.511.4, elliptic case, and tails.
* `Real.hasDerivAt_two_div_sqrt_mul_arctan_tan_half`, `Real.integral_inv_add_mul_cos_pi`,
  `Real.integral_inv_add_mul_cos_two_pi`, `Real.integral_zero_to_inv_add_mul_cos_eq`:
  GR 2.553.3 & 3.613.1 antiderivative, period integrals, and linear + bounded-periodic split.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Real

/-! ### Exponential half-line helpers -/

private theorem integrableOn_Ioi_t_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c)
    (by norm_num) one_pos hc).congr_fun (fun _ _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi

private theorem integral_Ioi_t_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-c * t) = (c ^ 2)⁻¹ := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := c) one_pos (by norm_num) hc
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
      t ^ (1 : ℝ) * Real.exp (-c * t ^ (1 : ℝ))) fun _ _ ↦ by simp [Real.rpow_one],
    h1, show (-(1 + 1 : ℝ) / 1) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
    zpow_two, show (1 + 1 : ℝ) / 1 = 2 by norm_num, Real.Gamma_two]; ring

private theorem integrableOn_Ioi_exp_neg_mul_tail {c T : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi T) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) T).congr_fun
    (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi

private theorem integral_Ioi_exp_neg_mul_tail {c T : ℝ} (hc : 0 < c) :
    ∫ t in Ioi T, Real.exp (-c * t) = Real.exp (-c * T) / c := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) T, neg_div_neg_eq]

private theorem integral_Ioi_tail_t_mul_exp_neg_mul {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Ioi T) ∧
      ∫ t in Ioi T, t * Real.exp (-c * t) = (c * T + 1) / c ^ 2 * Real.exp (-c * T) := by
  have h1 := integrableOn_Ioi_t_mul_exp_neg_mul hc
  have h_exp := integrableOn_Ioi_exp_neg_mul_tail (T := 0) hc
  refine ⟨h1.mono_set (Ioi_subset_Ioi hT), ?_⟩
  have hkey : (Set.indicator (Ioi (0 : ℝ)) fun u ↦ (u + T) * Real.exp (-c * (u + T))) =
      fun t ↦ Set.indicator (Ioi T) (fun u ↦ u * Real.exp (-c * u)) (t + T) := by
    ext t; simp only [Set.indicator, Set.mem_Ioi]; split_ifs <;> first | rfl | linarith
  have heq : (fun u : ℝ ↦ (u + T) * Real.exp (-c * (u + T))) =
      fun u ↦ Real.exp (-c * T) * (u * Real.exp (-c * u)) +
        (T * Real.exp (-c * T)) * Real.exp (-c * u) := by ext u; rw [mul_add, Real.exp_add]; ring
  rw [show ∫ u in Ioi T, u * Real.exp (-c * u) =
      ∫ u in Ioi (0 : ℝ), (u + T) * Real.exp (-c * (u + T)) by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioi, hkey]
        exact (MeasureTheory.integral_add_right_eq_self _ T).symm,
    heq, MeasureTheory.integral_add (h1.const_mul _) (h_exp.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_t_mul_exp_neg_mul hc, integral_Ioi_exp_neg_mul_tail hc, mul_zero, Real.exp_zero]
  field_simp [hc.ne']; ring

/-! ### Gradshteyn–Ryzhik 3.411.3: Bose–Einstein and Fermi–Dirac moment integrals -/

private theorem hasSum_inv_sq_succ :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz := hasSum_zeta_two; rw [← hasSum_nat_add_iff' 1] at hz
  simpa [Nat.cast_add, Nat.cast_one, add_comm] using hz

private theorem integrableOn_t_div_exp_two_pi_sub_one :
    IntegrableOn (fun t : ℝ ↦ t / (Real.exp (2 * Real.pi * t) - 1)) (Ioi 0) :=
  ((integrableOn_Ioi_exp_neg_mul_tail Real.pi_pos).div_const Real.pi).mono'
    ((continuousOn_id.div ((Real.continuous_exp.comp (continuous_id.const_mul (2 * Real.pi))).sub
      continuous_const).continuousOn fun _ ht ↦ sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
        (mul_pos (by positivity) ht)).ne').aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hgt1 : 1 < Real.exp (2 * Real.pi * t) :=
        Real.one_lt_exp_iff.mpr (mul_pos (by positivity) ht)
      rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ht) (by linarith)),
        div_le_div_iff₀ (by linarith) Real.pi_pos, neg_mul, Real.exp_neg, ← div_eq_inv_mul,
        le_div_iff₀ (Real.exp_pos _), show Real.exp (2 * Real.pi * t) =
          Real.exp (Real.pi * t) * Real.exp (Real.pi * t) by rw [← Real.exp_add]; congr 1; ring]
      have h1 := Real.one_le_exp (mul_nonneg Real.pi_pos.le (le_of_lt ht))
      nlinarith [Real.add_one_le_exp (Real.pi * t), Real.pi_pos])

/-- **Gradshteyn–Ryzhik 3.411.3** (Bose–Einstein moment):
`∫ t in Ioi 0, t / (exp (2 * π * t) - 1) = 1 / 24`. -/
theorem integral_t_div_exp_two_pi_sub_one :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) - 1) = 1 / 24 := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ t * Real.exp (-(2 * Real.pi * ((n : ℝ) + 1)) * t)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) :=
    fun _ ↦ integrableOn_Ioi_t_mul_exp_neg_mul (by positivity)
  have hF_val (n : ℕ) : ∫ t in Ioi (0 : ℝ), F n t =
      (2 * Real.pi) ^ (-2 : ℤ) * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [integral_Ioi_t_mul_exp_neg_mul (by positivity), zpow_neg, zpow_two]
    field_simp [Real.pi_ne_zero]
  have hnorm : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    have heq (n : ℕ) : ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ∫ t in Ioi (0 : ℝ), F n t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)
    simp_rw [heq, hF_val]; exact hasSum_inv_sq_succ.summable.mul_left _
  have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm
  have hcongr : ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
      ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hlt1 : Real.exp (-(2 * Real.pi * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, show (0 : ℝ) < t from ht])
    have hg := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left
      (t * Real.exp (-(2 * Real.pi * t)))
    have hne : Real.exp (2 * Real.pi * t) - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
      (by nlinarith [Real.pi_pos, show (0 : ℝ) < t from ht])).ne'
    rw [show t * Real.exp (-(2 * Real.pi * t)) * (1 - Real.exp (-(2 * Real.pi * t)))⁻¹ =
        t / (Real.exp (2 * Real.pi * t) - 1) by
          rw [Real.exp_neg]; field_simp [hne, (Real.exp_pos _).ne']] at hg
    exact (hg.congr_fun fun n ↦ by
      dsimp only [F]; rw [← exp_natCast_mul, mul_assoc t, ← Real.exp_add]; congr 2; ring).tsum_eq
  rw [← hcongr, ← htsum.tsum_eq]
  simp_rw [hF_val, tsum_mul_left, hasSum_inv_sq_succ.tsum_eq, zpow_neg, zpow_two]
  field_simp [Real.pi_ne_zero]; norm_num

/-- **Gradshteyn–Ryzhik 3.411.3** (Fermi–Dirac moment):
`∫ t in Ioi 0, t / (exp (2 * π * t) + 1) = 1 / 48`. -/
theorem integral_t_div_exp_two_pi_add_one :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) + 1) = 1 / 48 := by
  have hint1 := integrableOn_t_div_exp_two_pi_sub_one
  have hscaled : ∫ t in Ioi (0 : ℝ), (2 * t) / (Real.exp (2 * Real.pi * (2 * t)) - 1) =
      (1 / 2 : ℝ) * (1 / 24) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u / (Real.exp (2 * Real.pi * u) - 1)) 0 two_pos
    rw [mul_zero, smul_eq_mul, integral_t_div_exp_two_pi_sub_one] at hcomp
    simpa [one_div] using hcomp
  have hint2 : IntegrableOn (fun t : ℝ ↦ (2 * t) / (Real.exp (2 * Real.pi * (2 * t)) - 1))
      (Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u / (Real.exp (2 * Real.pi * u) - 1)) 0 two_pos).mpr
      (by simpa [mul_zero] using hint1)
  have hpt : ∀ t ∈ Ioi (0 : ℝ), t / (Real.exp (2 * Real.pi * t) + 1) =
      t / (Real.exp (2 * Real.pi * t) - 1) -
        (2 * t) / (Real.exp (2 * Real.pi * (2 * t)) - 1) := fun t ht ↦ by
    have hgt1 : 1 < Real.exp (2 * Real.pi * t) :=
      Real.one_lt_exp_iff.mpr (mul_pos (by positivity) ht)
    have h1 : Real.exp (2 * Real.pi * t) - 1 ≠ 0 := by linarith
    have h2 : Real.exp (2 * Real.pi * t) + 1 ≠ 0 := by linarith
    rw [show Real.exp (2 * Real.pi * (2 * t)) - 1 =
        (Real.exp (2 * Real.pi * t) - 1) * (Real.exp (2 * Real.pi * t) + 1) by
          rw [show Real.exp (2 * Real.pi * (2 * t)) = Real.exp (2 * Real.pi * t) ^ 2 by
            rw [sq, ← Real.exp_add]; congr 1; ring]; ring,
      div_sub_div _ _ h1 (mul_ne_zero h1 h2),
      div_eq_div_iff h2 (mul_ne_zero h1 (mul_ne_zero h1 h2))]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_sub hint1 hint2,
    integral_t_div_exp_two_pi_sub_one, hscaled]; norm_num

/-- Finite-cutoff exponential tail bound for the Fermi–Dirac moment (`0 < T`). -/
theorem integral_Ioi_t_div_exp_two_pi_add_one_le {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, t / (Real.exp (2 * Real.pi * t) + 1) ≤
      (2 * Real.pi * T + 1) / (4 * Real.pi ^ 2) * Real.exp (-2 * Real.pi * T) := by
  have hpair := integral_Ioi_tail_t_mul_exp_neg_mul (by positivity : 0 < 2 * Real.pi) hT.le
  have hpt : ∀ t ∈ Ioi T,
      t / (Real.exp (2 * Real.pi * t) + 1) ≤ t * Real.exp (-(2 * Real.pi) * t) := fun t ht ↦ by
    rw [div_le_iff₀ (by positivity), neg_mul, Real.exp_neg,
      show t * (Real.exp (2 * Real.pi * t))⁻¹ * (Real.exp (2 * Real.pi * t) + 1) =
        t + t * (Real.exp (2 * Real.pi * t))⁻¹ by field_simp [(Real.exp_pos _).ne']]
    linarith [mul_pos (hT.trans ht) (inv_pos.mpr (Real.exp_pos (2 * Real.pi * t)))]
  have hint : IntegrableOn (fun t : ℝ ↦ t / (Real.exp (2 * Real.pi * t) + 1)) (Ioi T) :=
    hpair.1.mono' ((continuous_id.div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const)
      fun t ↦ (add_pos (Real.exp_pos (2 * Real.pi * t)) one_pos).ne').aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (div_nonneg (hT.trans ht).le (by positivity))]; exact hpt t ht)
  refine (setIntegral_mono_on hint hpair.1 measurableSet_Ioi hpt).trans_eq ?_
  rw [hpair.2]; ring_nf

/-- Polynomial-rate corollary of the Fermi–Dirac tail bound (`1 ≤ T`). -/
theorem integral_Ioi_t_div_exp_two_pi_add_one_le_div {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Ioi T, t / (Real.exp (2 * Real.pi * t) + 1) ≤
      (2 * Real.pi + 1) / (4 * Real.pi ^ 2 * Real.exp (2 * Real.pi)) / T := by
  have hTpos : 0 < T := by linarith
  refine (integral_Ioi_t_div_exp_two_pi_add_one_le hTpos).trans ?_
  have hexp_le : Real.exp (-2 * Real.pi * T) ≤ Real.exp (-2 * Real.pi) / T ^ 2 := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * Real.pi * (T - 1) by
      nlinarith [Real.pi_pos])
    have hpi : 2 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hTsq : T ^ 2 ≤ Real.exp (2 * Real.pi * (T - 1)) := by
      have : 2 * (T - 1) ^ 2 ≤ (2 * Real.pi * (T - 1)) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      nlinarith [show T ^ 2 = 1 + 2 * (T - 1) + (T - 1) ^ 2 by ring]
    rw [le_div_iff₀ (sq_pos_of_pos hTpos)]
    exact (mul_le_mul_of_nonneg_left hTsq (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  calc
    (2 * Real.pi * T + 1) / (4 * Real.pi ^ 2) * Real.exp (-2 * Real.pi * T)
        ≤ (2 * Real.pi * T + T) / (4 * Real.pi ^ 2) * (Real.exp (-2 * Real.pi) / T ^ 2) := by
          gcongr
    _ = (2 * Real.pi + 1) / (4 * Real.pi ^ 2 * Real.exp (2 * Real.pi)) / T := by
          rw [show Real.exp (-2 * Real.pi) = (Real.exp (2 * Real.pi))⁻¹ by
            rw [← Real.exp_neg]; congr 1; ring]
          field_simp [Real.pi_ne_zero, hTpos.ne', (Real.exp_pos (2 * Real.pi)).ne']

/-! ### Gradshteyn–Ryzhik 3.511.4: Ratio of hyperbolic cosines -/

private theorem cosh_div_cosh_le_two_exp {a b t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (a * t) / Real.cosh (b * t) ≤ 2 * Real.exp (-(b - |a|) * t) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hnum : (Real.exp (a * t) + Real.exp (-(a * t))) / 2 ≤ Real.exp (|a| * t) := by
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a) ht),
      Real.exp_le_exp.mpr (by simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_abs a) ht)]
  calc
    (Real.exp (a * t) + Real.exp (-(a * t))) / 2 /
        ((Real.exp (b * t) + Real.exp (-(b * t))) / 2)
      ≤ Real.exp (|a| * t) / (Real.exp (b * t) / 2) :=
        div_le_div₀ (Real.exp_pos _).le hnum (by positivity)
          (by linarith [Real.exp_pos (-(b * t))])
    _ = 2 * Real.exp (-(b - |a|) * t) := by
        rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg, mul_comm _ 2, mul_assoc,
          ← Real.exp_add]; congr 2; ring

private theorem integrableOn_Ioi_cosh_div_cosh_on {a b T : ℝ} (hab : |a| < b) (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ ↦ Real.cosh (a * t) / Real.cosh (b * t)) (Ioi T) :=
  ((integrableOn_Ioi_exp_neg_mul_tail (sub_pos.mpr hab)).const_mul 2).mono'
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      fun _ ↦ (Real.cosh_pos _).ne').aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)]
        exact cosh_div_cosh_le_two_exp (hT.trans (le_of_lt ht)))

private theorem cotTerm_real_re (u : ℝ) (n : ℕ) :
    Complex.reCLM (cotTerm (u : ℂ) n) = 1 / (u - ((n : ℝ) + 1)) + 1 / (u + ((n : ℝ) + 1)) := by
  rw [show cotTerm (u : ℂ) n =
      (((1 / (u - ((n : ℝ) + 1)) + 1 / (u + ((n : ℝ) + 1))) : ℝ) : ℂ) by
    simp only [cotTerm, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_natCast], Complex.reCLM_apply, Complex.ofReal_re]

private theorem tendsto_partial_sum_sec_half_pi {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (4 / Real.pi) * ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 - x ^ 2)))
      atTop (𝓝 (Real.cos (Real.pi * x / 2))⁻¹) := by
  have hlt := abs_lt.mp hx
  set z₁ : ℝ := (1 + x) / 4; set z₂ : ℝ := (1 - x) / 4
  have hcomp (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : (u : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]; rintro ⟨n, hn⟩
    have hnR : (n : ℝ) = u := by exact_mod_cast hn
    have : (0 : ℤ) < n := Int.cast_pos.mp (hnR ▸ hu0)
    have : n < 1 := Int.cast_lt.mp (by simpa [Int.cast_one] using hnR ▸ hu1)
    omega
  have hz1 : (z₁ : ℂ) ∈ Complex.integerComplement :=
    hcomp _ (by dsimp [z₁]; linarith) (by dsimp [z₁]; linarith)
  have hz2 : (z₂ : ℂ) ∈ Complex.integerComplement :=
    hcomp _ (by dsimp [z₂]; linarith) (by dsimp [z₂]; linarith)
  have hcos_pos : 0 < Real.cos (Real.pi * x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsum_re : HasSum (fun n : ℕ ↦
      (1 / (z₁ - ((n : ℝ) + 1)) + 1 / (z₁ + ((n : ℝ) + 1))) +
      (1 / (z₂ - ((n : ℝ) + 1)) + 1 / (z₂ + ((n : ℝ) + 1))))
      (2 * Real.pi / Real.cos (Real.pi * x / 2) - 8 / (1 - x ^ 2)) := by
    have hs1 := (summable_cotTerm hz1).hasSum; rw [← cot_series_rep' hz1] at hs1
    have hs2 := (summable_cotTerm hz2).hasSum; rw [← cot_series_rep' hz2] at hs2
    have hcot_add : Complex.cot ((Real.pi : ℂ) * (z₁ : ℂ)) +
        Complex.cot ((Real.pi : ℂ) * (z₂ : ℂ)) = ((2 / Real.cos (Real.pi * x / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.cot_eq_cos_div_sin,
        Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_div, ← Complex.ofReal_div,
        ← Complex.ofReal_add]
      congr 1
      have hα : 0 < Real.sin (Real.pi * z₁) := Real.sin_pos_of_pos_of_lt_pi
        (by dsimp [z₁]; nlinarith [Real.pi_pos]) (by dsimp [z₁]; nlinarith [Real.pi_pos])
      have hβ : 0 < Real.sin (Real.pi * z₂) := Real.sin_pos_of_pos_of_lt_pi
        (by dsimp [z₂]; nlinarith [Real.pi_pos]) (by dsimp [z₂]; nlinarith [Real.pi_pos])
      have hprod := Real.two_mul_sin_mul_sin (Real.pi * z₁) (Real.pi * z₂)
      have hsadd := Real.sin_add (Real.pi * z₁) (Real.pi * z₂)
      rw [show Real.pi * z₁ - Real.pi * z₂ = Real.pi * x / 2 by dsimp [z₁, z₂]; ring,
        show Real.pi * z₁ + Real.pi * z₂ = Real.pi / 2 by dsimp [z₁, z₂]; ring,
        Real.cos_pi_div_two, sub_zero] at hprod
      rw [show Real.pi * z₁ + Real.pi * z₂ = Real.pi / 2 by dsimp [z₁, z₂]; ring,
        Real.sin_pi_div_two] at hsadd
      rw [div_add_div _ _ hα.ne' hβ.ne', div_eq_div_iff (mul_ne_zero hα.ne' hβ.ne') hcos_pos.ne']
      nlinarith [hsadd, hprod]
    have htot : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z₁ : ℂ)) - 1 / (z₁ : ℂ)) +
        ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z₂ : ℂ)) - 1 / (z₂ : ℂ)) =
        ((2 * Real.pi / Real.cos (Real.pi * x / 2) - 8 / (1 - x ^ 2) : ℝ) : ℂ) := by
      have h1x : 1 + x ≠ 0 := by linarith
      have h2x : 1 - x ≠ 0 := by linarith
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
      calc
        _ = (Real.pi : ℂ) * (Complex.cot ((Real.pi : ℂ) * (z₁ : ℂ)) +
              Complex.cot ((Real.pi : ℂ) * (z₂ : ℂ))) - ((1 / z₁ + 1 / z₂ : ℝ) : ℂ) := by
                push_cast; ring
        _ = (Real.pi : ℂ) * ((2 / Real.cos (Real.pi * x / 2) : ℝ) : ℂ) -
            ((8 / (1 - x ^ 2) : ℝ) : ℂ) := by
              rw [hcot_add]; congr 2; dsimp [z₁, z₂]
              rw [one_div_div, one_div_div, div_add_div _ _ h1x h2x,
                div_eq_div_iff (mul_ne_zero h1x h2x) h1x2]; ring
        _ = _ := by push_cast; ring
    have hre := (hs1.add hs2).map Complex.reCLM Complex.reCLM.continuous
    rw [htot, Complex.reCLM_apply, Complex.ofReal_re] at hre
    exact hre.congr_fun fun n ↦ by
      dsimp only [Function.comp_apply]; rw [map_add, cotTerm_real_re, cotTerm_real_re]
  let f : ℕ → ℝ := fun k ↦
    (4 / Real.pi) * ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 - x ^ 2))
  have hsum_pair : HasSum (fun n : ℕ ↦ f (2 * n + 1) + f (2 * n + 2))
      ((Real.cos (Real.pi * x / 2))⁻¹ - f 0) := by
    have hsc := hsum_re.mul_left (1 / (2 * Real.pi))
    rw [show (1 / (2 * Real.pi)) * (2 * Real.pi / Real.cos (Real.pi * x / 2) - 8 / (1 - x ^ 2)) =
        (Real.cos (Real.pi * x / 2))⁻¹ - f 0 by
          simp only [f, Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul, one_pow]
          field_simp [Real.pi_ne_zero, hcos_pos.ne', (by nlinarith : 1 - x ^ 2 ≠ 0)]; ring] at hsc
    refine hsc.congr_fun fun n ↦ ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * n + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
    have hd1 : (4 * (n : ℝ) + 3) ^ 2 - x ^ 2 ≠ 0 := by nlinarith
    have hd2 : (4 * (n : ℝ) + 5) ^ 2 - x ^ 2 ≠ 0 := by nlinarith
    have h1 : z₁ - ((n : ℝ) + 1) ≠ 0 := by dsimp [z₁]; linarith
    have h2 : z₁ + ((n : ℝ) + 1) ≠ 0 := by dsimp [z₁]; linarith
    have h3 : z₂ - ((n : ℝ) + 1) ≠ 0 := by dsimp [z₂]; linarith
    have h4 : z₂ + ((n : ℝ) + 1) ≠ 0 := by dsimp [z₂]; linarith
    simp only [f, hp1, hp2]; push_cast
    rw [show 2 * (2 * (n : ℝ) + 1) + 1 = 4 * (n : ℝ) + 3 by ring,
      show 2 * (2 * (n : ℝ) + 2) + 1 = 4 * (n : ℝ) + 5 by ring]
    have hs1 : 1 / (z₁ - ((n : ℝ) + 1)) + 1 / (z₂ - ((n : ℝ) + 1)) =
        -(8 * (4 * (n : ℝ) + 3)) / ((4 * (n : ℝ) + 3) ^ 2 - x ^ 2) := by
      rw [div_add_div _ _ h1 h3, div_eq_div_iff (mul_ne_zero h1 h3) hd1]; dsimp [z₁, z₂]; ring
    have hs2 : 1 / (z₁ + ((n : ℝ) + 1)) + 1 / (z₂ + ((n : ℝ) + 1)) =
        (8 * (4 * (n : ℝ) + 5)) / ((4 * (n : ℝ) + 5) ^ 2 - x ^ 2) := by
      rw [div_add_div _ _ h2 h4, div_eq_div_iff (mul_ne_zero h2 h4) hd2]; dsimp [z₁, z₂]; ring
    rw [show (1 / (z₁ - ((n : ℝ) + 1)) + 1 / (z₁ + ((n : ℝ) + 1))) +
        (1 / (z₂ - ((n : ℝ) + 1)) + 1 / (z₂ + ((n : ℝ) + 1))) =
        -(8 * (4 * (n : ℝ) + 3)) / ((4 * (n : ℝ) + 3) ^ 2 - x ^ 2) +
          (8 * (4 * (n : ℝ) + 5)) / ((4 * (n : ℝ) + 5) ^ 2 - x ^ 2) by linarith [hs1, hs2]]
    field_simp [Real.pi_ne_zero, hd1, hd2]; ring
  have h_even_sub : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1), f k) atTop
      (𝓝 (Real.cos (Real.pi * x / 2))⁻¹) := by
    have heq_sum (M : ℕ) : ∑ k ∈ Finset.range (2 * M + 1), f k =
        f 0 + ∑ n ∈ Finset.range M, (f (2 * n + 1) + f (2 * n + 2)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    simp_rw [heq_sum]; simpa using hsum_pair.tendsto_sum_nat.const_add (f 0)
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 8 / Real.pi)).div_atTop
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ge : (3 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hpos : 0 < 2 * (k : ℝ) + 1 := by linarith
    have hden0 : 0 < (2 * (k : ℝ) + 1) ^ 2 - x ^ 2 := by nlinarith
    simp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos),
      abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos,
      abs_of_pos hden0, le_div_iff₀ hpos,
      show 4 / Real.pi * ((2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 - x ^ 2)) *
          (2 * (k : ℝ) + 1) = (4 * (2 * (k : ℝ) + 1) ^ 2 / ((2 * (k : ℝ) + 1) ^ 2 - x ^ 2)) /
          Real.pi by ring, div_le_div_iff_of_pos_right Real.pi_pos, div_le_iff₀ hden0]; nlinarith
  have hfn : Tendsto (fun N : ℕ ↦ ‖f N‖) atTop (𝓝 0) := by simpa using hf_lim.norm
  have hsub := (h_even_sub.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨2 * b, fun a ha ↦ by omega⟩ : Tendsto (fun N : ℕ ↦ N / 2) atTop atTop)).sub
    (squeeze_zero_norm (fun N ↦ by split_ifs <;> simp) hfn :
      Tendsto (fun N : ℕ ↦ if N % 2 = 0 then f N else 0) atTop (𝓝 0))
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]; split_ifs with h
  · rw [show 2 * (N / 2) + 1 = N + 1 by omega, Finset.sum_range_succ, add_sub_cancel_right]
  · rw [show 2 * (N / 2) + 1 = N by omega, sub_zero]

/-- **Gradshteyn–Ryzhik 3.511.4**: for `0 < b` and `|a| < b`,
`∫ t in Ioi 0, cosh (a * t) / cosh (b * t) = (π / (2 * b)) / cos (π * a / (2 * b))`. -/
theorem integral_cosh_div_cosh (a b : ℝ) (hb : 0 < b) (hab : |a| < b) :
    ∫ t in Ioi (0 : ℝ), Real.cosh (a * t) / Real.cosh (b * t) =
      (Real.pi / (2 * b)) / Real.cos (Real.pi * a / (2 * b)) := by
  let g : ℕ → ℝ → ℝ := fun k t ↦ (-1 : ℝ) ^ k *
    (Real.exp (-((2 * (k : ℝ) + 1) * b - a) * t) + Real.exp (-((2 * (k : ℝ) + 1) * b + a) * t))
  let rem : ℕ → ℝ → ℝ := fun N t ↦ (-1 : ℝ) ^ N * (Real.exp (a * t) + Real.exp (-(a * t))) *
    Real.exp (-((2 * (N : ℝ) + 1) * b * t)) / (1 + Real.exp (-(2 * b * t)))
  have hdecomp (N : ℕ) (t : ℝ) :
      Real.cosh (a * t) / Real.cosh (b * t) = ∑ k ∈ Finset.range N, g k t + rem N t := by
    rw [Real.cosh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
    set r := Real.exp (-(2 * b * t)); set s := Real.exp (a * t) + Real.exp (-(a * t))
    set e := Real.exp (-(b * t))
    have hr1 : 1 + r ≠ 0 := by positivity
    have hneg_pow (k : ℕ) : (-r) ^ k = (-1 : ℝ) ^ k * Real.exp ((k : ℝ) * -(2 * b * t)) := by
      dsimp [r]; rw [← neg_one_mul, mul_pow, ← exp_natCast_mul]
    have hlhs : s / (Real.exp (b * t) + e) = s * e / (1 + r) := by
      rw [show Real.exp (b * t) + e = Real.exp (b * t) * (1 + r) by
          dsimp [e, r]; rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring,
        div_eq_div_iff (mul_ne_zero (Real.exp_pos _).ne' hr1) hr1]
      have h1 : e * Real.exp (b * t) = 1 := by
        dsimp [e]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc s * (1 + r) = s * (e * Real.exp (b * t)) * (1 + r) := by rw [h1, mul_one]
        _ = _ := by ring
    have hgeom : ∑ k ∈ Finset.range N, (-r) ^ k = (1 - (-r) ^ N) / (1 + r) := by
      rw [geom_sum_eq (by dsimp [r]; linarith [Real.exp_pos (-(2 * b * t))]) N,
        show -r - 1 = -(1 + r) by ring, div_neg, ← neg_div, neg_sub]
    have hsum_eq : ∑ k ∈ Finset.range N, g k t = s * e * ∑ k ∈ Finset.range N, (-r) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g, s, e]; rw [hneg_pow k,
        ← show Real.exp (a * t) * Real.exp (-(b * t)) * Real.exp ((k : ℝ) * -(2 * b * t)) =
          Real.exp (-((2 * (k : ℝ) + 1) * b - a) * t) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
        ← show Real.exp (-(a * t)) * Real.exp (-(b * t)) * Real.exp ((k : ℝ) * -(2 * b * t)) =
          Real.exp (-((2 * (k : ℝ) + 1) * b + a) * t) by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
    have hrem : rem N t = s * e * ((-r) ^ N / (1 + r)) := by
      dsimp only [rem, s, e, r]; rw [hneg_pow N,
        ← show Real.exp (-(b * t)) * Real.exp ((N : ℝ) * -(2 * b * t)) =
          Real.exp (-((2 * (N : ℝ) + 1) * b * t)) by rw [← Real.exp_add]; congr 1; ring]; ring
    rw [hlhs, hsum_eq, hgeom, hrem]; ring
  have hpm (k : ℕ) : 0 < (2 * (k : ℝ) + 1) * b - a := by
    nlinarith [abs_lt.mp hab, Nat.cast_nonneg (α := ℝ) k]
  have hpp (k : ℕ) : 0 < (2 * (k : ℝ) + 1) * b + a := by
    nlinarith [abs_lt.mp hab, Nat.cast_nonneg (α := ℝ) k]
  have hg_int (k : ℕ) : IntegrableOn (g k) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul_tail (hpm k)).add
      (integrableOn_Ioi_exp_neg_mul_tail (hpp k))).const_mul _
  have hg_val (k : ℕ) : ∫ t in Ioi (0 : ℝ), g k t = (Real.pi / (2 * b)) * ((4 / Real.pi) *
      ((-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 - (a / b) ^ 2))) := by
    change ∫ t in Ioi (0 : ℝ), (-1 : ℝ) ^ k * (Real.exp (-((2 * (k : ℝ) + 1) * b - a) * t) +
        Real.exp (-((2 * (k : ℝ) + 1) * b + a) * t)) = _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
      (integrableOn_Ioi_exp_neg_mul_tail (hpm k)) (integrableOn_Ioi_exp_neg_mul_tail (hpp k)),
      integral_Ioi_exp_neg_mul_tail (hpm k), integral_Ioi_exp_neg_mul_tail (hpp k)]
    simp only [mul_zero, Real.exp_zero]
    have hab' : |a / b| < 1 := by rwa [abs_div, abs_of_pos hb, div_lt_one hb]
    have hden : (2 * (k : ℝ) + 1) ^ 2 - (a / b) ^ 2 ≠ 0 := by
      have : 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : (a / b) ^ 2 < 1 := by nlinarith [abs_lt.mp hab']
      nlinarith
    rw [div_add_div _ _ (hpm k).ne' (hpp k).ne',
      show 1 * ((2 * (k : ℝ) + 1) * b + a) + ((2 * (k : ℝ) + 1) * b - a) * 1 =
        2 * ((2 * (k : ℝ) + 1) * b) by ring,
      show ((2 * (k : ℝ) + 1) * b - a) * ((2 * (k : ℝ) + 1) * b + a) =
        b ^ 2 * ((2 * (k : ℝ) + 1) ^ 2 - (a / b) ^ 2) by field_simp [hb.ne']; ring]
    field_simp [Real.pi_ne_zero, hb.ne', hden]; norm_num
  have hrem_int (N : ℕ) : IntegrableOn (rem N) (Ioi 0) := by
    rw [show rem N = fun t ↦ Real.cosh (a * t) / Real.cosh (b * t) -
        ∑ k ∈ Finset.range N, g k t by ext t; linarith [hdecomp N t]]
    exact (integrableOn_Ioi_cosh_div_cosh_on hab le_rfl).sub
      (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hg_int k)
  have hrem_lim : Tendsto (fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ), rem N t) atTop (𝓝 0) := by
    have hdom (N : ℕ) : ‖∫ t in Ioi (0 : ℝ), rem N t‖ ≤
        ((2 * (N : ℝ) + 1) * b - |a|)⁻¹ + ((2 * (N : ℝ) + 1) * b + |a|)⁻¹ := by
      have hc1 : 0 < (2 * (N : ℝ) + 1) * b - |a| := by
        nlinarith [abs_lt.mp hab, Nat.cast_nonneg (α := ℝ) N]
      have hc2 : 0 < (2 * (N : ℝ) + 1) * b + |a| := by
        nlinarith [abs_nonneg a, Nat.cast_nonneg (α := ℝ) N]
      have hB : IntegrableOn (fun t : ℝ ↦ Real.exp (-((2 * (N : ℝ) + 1) * b - |a|) * t) +
          Real.exp (-((2 * (N : ℝ) + 1) * b + |a|) * t)) (Ioi 0) :=
        (integrableOn_Ioi_exp_neg_mul_tail hc1).add (integrableOn_Ioi_exp_neg_mul_tail hc2)
      refine ((norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hrem_int N).norm hB measurableSet_Ioi fun t _ ↦ ?_)).trans_eq ?_
      · simp only [rem, Real.norm_eq_abs]
        have hnum : |Real.exp (a * t) + Real.exp (-(a * t))| ≤
            Real.exp (|a| * t) + Real.exp (-(|a| * t)) := by
          rw [abs_of_pos (by positivity)]; rcases abs_choice a with h | h <;> simp [h, add_comm]
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 1 + Real.exp (-(2 * b * t)))]
        exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le)
          zero_lt_one (by linarith [Real.exp_pos (-(2 * b * t))])).trans_eq
          (by rw [div_one, add_mul, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring)
      · rw [MeasureTheory.integral_add (integrableOn_Ioi_exp_neg_mul_tail hc1)
          (integrableOn_Ioi_exp_neg_mul_tail hc2),
          integral_Ioi_exp_neg_mul_tail hc1, integral_Ioi_exp_neg_mul_tail hc2]; simp [one_div]
    have hlin : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) * b) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).atTop_mul_const hb
    exact squeeze_zero_norm hdom (by
      simpa [sub_eq_add_neg] using
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-|a|) hlin)).add
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ |a| hlin)))
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∫ t in Ioi (0 : ℝ), g k t) atTop
      (𝓝 ((Real.pi / (2 * b)) / Real.cos (Real.pi * a / (2 * b)))) := by
    have hab' : |a / b| < 1 := by rwa [abs_div, abs_of_pos hb, div_lt_one hb]
    have ht := (tendsto_partial_sum_sec_half_pi hab').const_mul (Real.pi / (2 * b))
    rw [← div_eq_mul_inv, show Real.pi * (a / b) / 2 = Real.pi * a / (2 * b) by ring] at ht
    exact ht.congr fun N ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ (hg_val k).symm
  have hconst : Tendsto (fun _ : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.cosh (a * t) / Real.cosh (b * t))
      atTop (𝓝 ((Real.pi / (2 * b)) / Real.cos (Real.pi * a / (2 * b)))) := by
    have hadd := hsum_lim.add hrem_lim; rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    rw [show (fun t : ℝ ↦ Real.cosh (a * t) / Real.cosh (b * t)) =
        fun t ↦ ∑ k ∈ Finset.range N, g k t + rem N t from funext (hdecomp N),
      MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hg_int k)
        (hrem_int N), MeasureTheory.integral_finsetSum _ fun k _ ↦ hg_int k]
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private theorem abs_two_mul_div_sub_one_lt_one {m k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    |2 * (k : ℝ) / (m : ℝ) - 1| < 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
  exact abs_lt.mpr ⟨by linarith [show 0 < 2 * (k : ℝ) / (m : ℝ) by positivity],
    by linarith [show 2 * (k : ℝ) / (m : ℝ) < 2 by rw [div_lt_iff₀ hm0]; linarith]⟩

/-- Elliptic specialization of Gradshteyn–Ryzhik 3.511.4: for `2 ≤ m` and `1 ≤ k < m`,
`∫ t in Ioi 0, cosh (π * (2 * k / m - 1) * t) / cosh (π * t) = 1 / (2 * sin (π * k / m))`. -/
theorem integral_cosh_div_cosh_elliptic (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m) :
    ∫ t in Ioi (0 : ℝ),
        Real.cosh (Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1) * t) / Real.cosh (Real.pi * t) =
      1 / (2 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkmR : (k : ℝ) < m := by exact_mod_cast hkm
  have hab : |Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1)| < Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_lt_iff_lt_one_right Real.pi_pos]
    exact abs_two_mul_div_sub_one_lt_one hk hkm
  rw [integral_cosh_div_cosh _ _ Real.pi_pos hab,
    show Real.pi * (Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1)) / (2 * Real.pi) =
      Real.pi * (k : ℝ) / (m : ℝ) - Real.pi / 2 by field_simp [Real.pi_ne_zero],
    Real.cos_sub_pi_div_two]
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hmR).mpr (by nlinarith [Real.pi_pos]))
  field_simp [Real.pi_ne_zero, hsin_pos.ne']

/-- Exponential tail bound for the elliptic specialization of Gradshteyn–Ryzhik 3.511.4. -/
theorem integral_Ioi_cosh_div_cosh_elliptic_le (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hkm : k < m) {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T,
        Real.cosh (Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1) * t) / Real.cosh (Real.pi * t) ≤
      (2 / (Real.pi * (1 - |2 * (k : ℝ) / (m : ℝ) - 1|))) *
        Real.exp (-(1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi * T) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hab1 := abs_two_mul_div_sub_one_lt_one hk hkm
  have hab : |Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1)| < Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_lt_iff_lt_one_right Real.pi_pos]; exact hab1
  have hc : 0 < Real.pi - |Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1)| := sub_pos.mpr hab
  refine (setIntegral_mono_on (integrableOn_Ioi_cosh_div_cosh_on hab hT.le)
    ((integrableOn_Ioi_exp_neg_mul_tail (T := T) hc).const_mul 2) measurableSet_Ioi
    fun t ht ↦ cosh_div_cosh_le_two_exp (hT.le.trans (le_of_lt ht))).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul_tail hc,
    show Real.pi - |Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1)| =
      (1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi by rw [abs_mul, abs_of_pos Real.pi_pos]; ring,
    show Real.exp (-((1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi) * T) =
      Real.exp (-(1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi * T) by congr 1; ring]
  field_simp [Real.pi_ne_zero, (mul_ne_zero (sub_pos.mpr hab1).ne' Real.pi_ne_zero),
    (Nat.cast_pos.mpr hm0).ne']

/-- Polynomial-rate corollary of the elliptic Gradshteyn–Ryzhik 3.511.4 tail bound: for `2 ≤ m`,
`1 ≤ k < m`, and `0 < T`, the tail on `Ioi T` is `≤ (m : ℝ) ^ 2 / (2 * π ^ 2 * exp 1) / T`. -/
theorem integral_Ioi_cosh_div_cosh_elliptic_le_div (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hkm : k < m) {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T,
        Real.cosh (Real.pi * (2 * (k : ℝ) / (m : ℝ) - 1) * t) / Real.cosh (Real.pi * t) ≤
      (m : ℝ) ^ 2 / (2 * Real.pi ^ 2 * Real.exp 1) / T := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hkm : k + 1 ≤ m)
  have hgap : (2 : ℝ) / (m : ℝ) ≤ 1 - |2 * (k : ℝ) / (m : ℝ) - 1| := by
    have h1 : 2 * (k : ℝ) / (m : ℝ) - 1 ≤ 1 - 2 / (m : ℝ) := by
      have : (2 * ((k : ℝ) + 1)) / (m : ℝ) ≤ (2 * (m : ℝ)) / (m : ℝ) := by gcongr
      rw [mul_div_cancel_right₀ _ hm0.ne'] at this
      linarith [show (2 * ((k : ℝ) + 1)) / (m : ℝ) = 2 * (k : ℝ) / (m : ℝ) + 2 / (m : ℝ) by ring]
    have h2 : -(1 - 2 / (m : ℝ)) ≤ 2 * (k : ℝ) / (m : ℝ) - 1 := by
      rw [neg_sub, sub_le_sub_iff_right, div_le_div_iff₀ hm0 hm0]; nlinarith
    linarith [abs_le.mpr ⟨h2, h1⟩]
  refine (integral_Ioi_cosh_div_cosh_elliptic_le m k hm hk hkm hT).trans ?_
  set c := (1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi
  have hc : 0 < c := mul_pos (lt_of_lt_of_le (by positivity) hgap) Real.pi_pos
  have hexp_le : Real.exp (-c * T) ≤ (c * T * Real.exp 1)⁻¹ := by
    have hu : (c * T) * Real.exp (1 - c * T) ≤ 1 := by
      rw [show Real.exp (1 - c * T) = (Real.exp (c * T - 1))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (c * T - 1)]
    rw [show Real.exp (-c * T) = (c * T * Real.exp (1 - c * T)) * (c * T * Real.exp 1)⁻¹ by
      rw [Real.exp_sub]; field_simp [hc.ne', hT.ne', (Real.exp_pos 1).ne']
      rw [← Real.exp_add, show -(c * T) + c * T = 0 by ring, Real.exp_zero]]
    simpa using mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (c * T * Real.exp 1)⁻¹)
  have hcsq : (2 * Real.pi / (m : ℝ)) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity)
    (by calc 2 * Real.pi / (m : ℝ) = (2 / (m : ℝ)) * Real.pi := by ring
          _ ≤ c := by dsimp only [c]; gcongr) 2
  calc
    (2 / (Real.pi * (1 - |2 * (k : ℝ) / (m : ℝ) - 1|))) *
        Real.exp (-(1 - |2 * (k : ℝ) / (m : ℝ) - 1|) * Real.pi * T)
        = (2 / c) * Real.exp (-c * T) := by dsimp only [c]; rw [mul_comm Real.pi]; congr 2; ring
    _ ≤ (2 / c) * (c * T * Real.exp 1)⁻¹ := by gcongr
    _ = 2 / (c ^ 2 * Real.exp 1) / T := by field_simp [hc.ne', hT.ne', (Real.exp_pos 1).ne']
    _ ≤ 2 / ((2 * Real.pi / (m : ℝ)) ^ 2 * Real.exp 1) / T := by gcongr
    _ = (m : ℝ) ^ 2 / (2 * Real.pi ^ 2 * Real.exp 1) / T := by
          field_simp [Real.pi_ne_zero, hm0.ne', (Real.exp_pos 1).ne']

/-! ### Gradshteyn–Ryzhik 2.553.3 & 3.613.1: `(a + b * cos u)⁻¹` -/

private theorem add_mul_cos_ne_zero {a b : ℝ} (hab : |b| < a) (u : ℝ) :
    a + b * Real.cos u ≠ 0 := by
  have hlt := abs_lt.mp hab
  exact (show 0 < a + b * Real.cos u by
    rcases le_or_gt 0 b with hb0 | hb0 <;> nlinarith [Real.neg_one_le_cos u, Real.cos_le_one u]).ne'

/-- Exact antiderivative on `(-π, π)` of `(a + b * cos u)⁻¹` for `0 < a` and `|b| < a`. -/
theorem hasDerivAt_two_div_sqrt_mul_arctan_tan_half {a b u : ℝ} (ha : 0 < a) (hab : |b| < a)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt
      (fun t : ℝ ↦ (2 / Real.sqrt (a ^ 2 - b ^ 2)) *
        Real.arctan (((a - b) / Real.sqrt (a ^ 2 - b ^ 2)) * Real.tan (t / 2)))
      (a + b * Real.cos u)⁻¹ u := by
  have hdisc : 0 < a ^ 2 - b ^ 2 := sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos ha]))
  have hsq : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hdisc
  have hcos_half : Real.cos (u / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩).ne'
  have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2)) ((2 * Real.cos (u / 2) ^ 2)⁻¹) u := by
    have hcomp := (Real.hasDerivAt_tan hcos_half).comp u
      (by simpa using (hasDerivAt_id u).div_const 2)
    exact hcomp.congr_deriv (by ring)
  refine ((htan.const_mul ((a - b) / Real.sqrt (a ^ 2 - b ^ 2))).arctan.const_mul
    (2 / Real.sqrt (a ^ 2 - b ^ 2))).congr_deriv ?_
  have h_double : Real.cos u = Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2); rw [show 2 * (u / 2) = u by ring] at h
    linarith [Real.cos_sq_add_sin_sq (u / 2)]
  have hden2 : 1 + ((a - b) / Real.sqrt (a ^ 2 - b ^ 2) * Real.tan (u / 2)) ^ 2 ≠ 0 := by positivity
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hsq.ne', hcos_half, add_mul_cos_ne_zero hab u, hden2]
  rw [Real.sq_sqrt hdisc.le, h_double]; nlinarith [Real.cos_sq_add_sin_sq (u / 2)]

private theorem continuous_inv_add_mul_cos {a b : ℝ} (hab : |b| < a) :
    Continuous (fun u : ℝ ↦ (a + b * Real.cos u)⁻¹) :=
  (continuous_const.add (continuous_const.mul Real.continuous_cos)).inv₀ (add_mul_cos_ne_zero hab)

/-- **Gradshteyn–Ryzhik 3.613.1** (half-period): for `0 < a` and `|b| < a`,
`∫ u in 0..π, (a + b * cos u)⁻¹ = π / √(a ^ 2 - b ^ 2)`. -/
theorem integral_inv_add_mul_cos_pi {a b : ℝ} (ha : 0 < a) (hab : |b| < a) :
    ∫ u in (0 : ℝ)..Real.pi, (a + b * Real.cos u)⁻¹ = Real.pi / Real.sqrt (a ^ 2 - b ^ 2) := by
  have hab_lt := abs_lt.mp hab
  set d := Real.sqrt (a ^ 2 - b ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  let F : ℝ → ℝ := fun u ↦ (2 / d) * Real.arctan (((a - b) / d) * Real.tan (u / 2))
  have hF_lim : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / d)) := by
    have hhalf : Tendsto (fun u : ℝ ↦ u / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuousAt_id.div_const 2).tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with _ hu
             exact div_lt_div_of_pos_right hu two_pos⟩
    have harctan : Tendsto (fun u : ℝ ↦ Real.arctan (((a - b) / d) * Real.tan (u / 2)))
        (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        ((Real.tendsto_tan_pi_div_two.comp hhalf).const_mul_atTop (div_pos (by linarith) hd))
    convert harctan.const_mul (2 / d) using 2; ring
  have hint_lim : Tendsto (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, (a + b * Real.cos u)⁻¹)
      (𝓝[<] Real.pi) (𝓝 (∫ u in (0 : ℝ)..Real.pi, (a + b * Real.cos u)⁻¹)) :=
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun x y ↦ (continuous_inv_add_mul_cos hab).intervalIntegrable x y) 0
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, (a + b * Real.cos u)⁻¹) =ᶠ[𝓝[<] Real.pi] F := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with r hr
    simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
      (f' := fun u ↦ (a + b * Real.cos u)⁻¹) (a := 0) (b := r)
      (fun u hu ↦ by
        rw [uIcc_of_le hr.1.le] at hu
        exact hasDerivAt_two_div_sqrt_mul_arctan_tan_half ha hab
          ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hr.2]⟩)
      ((continuous_inv_add_mul_cos hab).intervalIntegrable 0 r)
  exact tendsto_nhds_unique hint_lim (hF_lim.congr' hev.symm)

/-- **Gradshteyn–Ryzhik 3.613.1** (full period): for `0 < a` and `|b| < a`,
`∫ u in 0..(2 * π), (a + b * cos u)⁻¹ = 2 * π / √(a ^ 2 - b ^ 2)`. -/
theorem integral_inv_add_mul_cos_two_pi {a b : ℝ} (ha : 0 < a) (hab : |b| < a) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos u)⁻¹ =
      2 * Real.pi / Real.sqrt (a ^ 2 - b ^ 2) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_inv_add_mul_cos hab).intervalIntegrable 0 Real.pi)
    ((continuous_inv_add_mul_cos hab).intervalIntegrable Real.pi (2 * Real.pi))]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (a + b * Real.cos u)⁻¹) (a := Real.pi) (b := 2 * Real.pi) (2 * Real.pi)
  rw [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
  rw [show ∫ u in Real.pi..(2 * Real.pi), (a + b * Real.cos u)⁻¹ =
      ∫ u in (0 : ℝ)..Real.pi, (a + b * Real.cos u)⁻¹ by simpa [Real.cos_two_pi_sub] using hcomp,
    integral_inv_add_mul_cos_pi ha hab]; ring

/-- Exact linear + bounded-periodic decomposition of `∫ u in 0..X, (a + b * cos u)⁻¹` for `X ≥ 0`,
`0 < a`, and `|b| < a` (Gradshteyn–Ryzhik 2.553.3). -/
theorem integral_zero_to_inv_add_mul_cos_eq {a b X : ℝ} (ha : 0 < a) (hab : |b| < a) (hX : 0 ≤ X) :
    let N : ℕ := ⌊X / Real.pi⌋₊
    let α : ℝ := X - (N : ℝ) * Real.pi
    ∫ u in (0 : ℝ)..X, (a + b * Real.cos u)⁻¹ =
      (N : ℝ) * (Real.pi / Real.sqrt (a ^ 2 - b ^ 2)) + (2 / Real.sqrt (a ^ 2 - b ^ 2)) *
        Real.arctan (((a - (-1 : ℝ) ^ N * b) / Real.sqrt (a ^ 2 - b ^ 2)) * Real.tan (α / 2)) := by
  intro N α
  have hint (x y : ℝ) := (continuous_inv_add_mul_cos hab).intervalIntegrable (μ := volume) x y
  have hneg_sq (k : ℕ) : ((-1 : ℝ) ^ k * b) ^ 2 = b ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hα0 : 0 ≤ α := by
    linarith [(le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hX Real.pi_pos.le))]
  have hα_lt : α < Real.pi := by
    linarith [(div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (X / Real.pi))]
  have hper (k : ℕ) (u : ℝ) :
      (a + b * Real.cos (u + (k : ℝ) * Real.pi))⁻¹ = (a + ((-1 : ℝ) ^ k * b) * Real.cos u)⁻¹ := by
    rw [Real.cos_add_nat_mul_pi]; ring_nf
  have hab_k (k : ℕ) : |(-1 : ℝ) ^ k * b| < a := by
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hfull : ∫ u in (0 : ℝ)..((N : ℝ) * Real.pi), (a + b * Real.cos u)⁻¹ =
      (N : ℝ) * (Real.pi / Real.sqrt (a ^ 2 - b ^ 2)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ (a + b * Real.cos u)⁻¹) (a := (0 : ℝ)) (b := Real.pi) ((k : ℝ) * Real.pi)
      rw [zero_add, show Real.pi + (k : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring] at hcomp
      simp_rw [hper k] at hcomp
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ _), ih, ← hcomp,
        integral_inv_add_mul_cos_pi ha (hab_k k), hneg_sq k]; push_cast; ring
  have htail : ∫ u in ((N : ℝ) * Real.pi)..X, (a + b * Real.cos u)⁻¹ =
      (2 / Real.sqrt (a ^ 2 - b ^ 2)) *
        Real.arctan (((a - (-1 : ℝ) ^ N * b) / Real.sqrt (a ^ 2 - b ^ 2)) * Real.tan (α / 2)) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ (a + b * Real.cos u)⁻¹) (a := (0 : ℝ)) (b := α) ((N : ℝ) * Real.pi)
    rw [zero_add, show α + (N : ℝ) * Real.pi = X by simp [α]] at hcomp
    simp_rw [hper N] at hcomp
    rw [← hcomp, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [uIcc_of_le hα0] at hu
        exact hasDerivAt_two_div_sqrt_mul_arctan_tan_half ha (hab_k N)
          ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, hα_lt]⟩)
      ((continuous_inv_add_mul_cos (hab_k N)).intervalIntegrable 0 α), hneg_sq N]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ _), hfull, htail]

end Real
