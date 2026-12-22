module

public import PaperLib.NumberTheory.Pretentious.Halasz

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.Analytic.WeightedHilbert.Inequality
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Lipschitz
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Dyadic Plancherel and Montgomery–Vaughan Mean-Value Bounds

Proves the Mellin–Plancherel $L^2$ identity, Montgomery–Vaughan tail bound, and dyadic mean-value
estimate for $1$-bounded completely multiplicative functions
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, forming the $L^2$ core for
`PaperLib.NumberTheory.Pretentious.HalaszTheorem` (`[Ten, Cor. III.4.12]`) and
`PaperLib.NumberTheory.Pretentious.HalaszLogarithmic` (`[GSPret, Lem. 4.3]`):

1. `Pretentious.mellin_plancherel_of_sum_le`: generalized Plancherel identity for Dirichlet series.
2. `Pretentious.setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le`: tail bound via
   Montgomery–Vaughan.
3. `Pretentious.LSeries_logMul_eq_mul_vonMangoldt`: logarithmic-derivative factorization
   $L(f \cdot \log, s) = L(f, s) L(f \cdot \Lambda, s)$.
4. `Pretentious.integral_norm_sum_logMul_div_sq_le`: dyadic $L^1$ mean-value bound for
   $\sum_{n \le u} f(n) \log n$.

## Main declarations

* `Pretentious.mellin_plancherel_of_sum_le`
* `Pretentious.setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le`
* `Pretentious.LSeries_logMul_eq_mul_vonMangoldt`
* `Pretentious.integral_norm_sum_logMul_div_sq_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology FourierTransform

namespace Pretentious

/-! ### Section 1: Mellin–Plancherel $L^2$ identity and Montgomery–Vaughan tail -/

section MellinPlancherelAndTail

/-- Compact real `LSeries` bound for nonnegative sequences `g` with `∑_{k ≤ x} g k ≤ B * x ^ r`. -/
private lemma tsum_div_rpow_le_of_sum_le {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {B r σ : ℝ}
    (hr : 0 ≤ r) (hrσ : r < σ)
    (hsum : ∀ x : ℝ, 1 ≤ x → ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, g k ≤ B * x ^ r) :
    Summable (fun n : ℕ ↦ g n / (n : ℝ) ^ σ) ∧
      ∑' n : ℕ, g n / (n : ℝ) ^ σ ≤ B * σ / (σ - r) := by
  have hσ_pos : 0 < σ := hr.trans_lt hrσ
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, g k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨B, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    simpa [Nat.floor_natCast] using hsum (n : ℝ) (by exact_mod_cast hn)
  have hL := LSeries_eq_mul_integral_of_nonneg g hr (s := (σ : ℂ)) (by simpa using hrσ) hO hg
  have hO_c : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(g k : ℂ)‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ r := hO.congr_left fun _ ↦ by
    simp [Complex.norm_real, Real.norm_of_nonneg (hg _)]
  have hS : LSeriesSummable (fun n ↦ (g n : ℂ)) (σ : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO hO_c hr (by simpa using hrσ)
  have hsumm : Summable fun n : ℕ ↦ g n / (n : ℝ) ^ σ := by
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (hg n) (by positivity)) (fun n ↦ ?_) hS.norm
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow hσ_pos.ne']
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (hg n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.ofReal_re, le_refl]
  refine ⟨hsumm, ?_⟩
  have hre_L : (LSeries (fun n ↦ (g n : ℂ)) (σ : ℂ)).re = ∑' n : ℕ, g n / (n : ℝ) ^ σ := by
    change (∑' n : ℕ, LSeries.term (fun n ↦ (g n : ℂ)) (σ : ℂ) n).re = _
    rw [Complex.re_tsum hS]; refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero, Real.zero_rpow hσ_pos.ne']
    · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
  have hint_dom : IntegrableOn (fun t : ℝ ↦ B * t ^ (r - σ - 1)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
  have hint_f : IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)))
      (Set.Ioi 1) volume := by
    have hmeas : Measurable fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) :=
      ((measurable_of_countable (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, g k)).comp
        (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)).mul (measurable_id.pow_const _)
    refine hint_dom.mono' hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hg _) (by positivity))]
    calc (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1))
        ≤ (B * t ^ r) * t ^ (-(σ + 1)) := mul_le_mul_of_nonneg_right (hsum t ht1) (by positivity)
      _ = B * t ^ (r - σ - 1) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
  have hre_I : (∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (g k : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))).re =
      ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) := by
    have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (g k : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
          (((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) : ℝ) : ℂ) := fun t ht ↦ by
      have ht0 : 0 ≤ t := (zero_lt_one.trans (Set.mem_Ioi.mp ht)).le
      rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcast]
    have hint_c : IntegrableOn
        (fun t : ℝ ↦ (((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) : ℝ) : ℂ))
        (Set.Ioi 1) volume := Complex.ofRealCLM.integrable_comp hint_f
    simpa [Complex.reCLM_apply] using
      (ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c).symm
  have hle_I : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) ≤
      B / (σ - r) := by
    have h1 := MeasureTheory.setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht ↦ by
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := zero_lt_one.trans_le ht1
      calc (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1))
          ≤ (B * t ^ r) * t ^ (-(σ + 1)) := mul_le_mul_of_nonneg_right (hsum t ht1) (by positivity)
        _ = B * t ^ (r - σ - 1) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
    refine h1.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [Real.one_rpow, show r - σ - 1 + 1 = -(σ - r) by ring]; field_simp
  have hre_eq : (LSeries (fun n ↦ (g n : ℂ)) (σ : ℂ)).re =
      σ * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * t ^ (-(σ + 1)) := by
    rw [hL, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_I]
  rw [← hre_L, hre_eq]
  exact (mul_le_mul_of_nonneg_left hle_I hσ_pos.le).trans_eq (by ring)

private lemma integrable_ite_exp_neg {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ if 0 ≤ u then Real.exp (-c * u) else 0) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have heq : (fun u : ℝ ↦ if 0 ≤ u then Real.exp (-c * u) else 0) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-c * u)) := by
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with u hu
    change u ≠ 0 at hu
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), ite_eq_left hpos.le]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos),
        ite_eq_right (not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu))]
  exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr h1).congr heq.symm

lemma mellin_plancherel_of_sum_le {a : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (ha_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ A * (1 + Real.log (max 1 (n : ℝ))) * n)
    {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t : ℝ ↦ ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
        2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ),
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u) := by
  let g : ℝ → ℂ := fun u ↦ if 0 ≤ u then
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n) * ((Real.exp (-σ * u) : ℝ) : ℂ) else 0
  have hε : 0 < (σ - 1) / 2 := by linarith
  set r : ℝ := 1 + (σ - 1) / 2
  have hL_eq : ∀ t : ℝ,
      LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ)) =
        𝓕 g (t / (2 * Real.pi)) := fun t ↦ by
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs_re : r < s.re := by
      have hs_eq : s.re = σ := by simp [s]
      dsimp only [r]; linarith
    have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨A * (1 + 1 / ((σ - 1) / 2)), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le r)]
      have hlog_le : Real.log (n : ℝ) ≤ (1 / ((σ - 1) / 2)) * (n : ℝ) ^ ((σ - 1) / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((σ - 1) / 2))
        rw [Real.log_rpow hn_pos] at h1; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((σ - 1) / 2) := Real.one_le_rpow hn1 hε.le
      have hpow_split : (n : ℝ) ^ r = (n : ℝ) ^ ((σ - 1) / 2) * (n : ℝ) := by
        dsimp only [r]; rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      have hsum_n := ha_sum n; rw [max_eq_right hn1] at hsum_n
      calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ A * (1 + Real.log (n : ℝ)) * (n : ℝ) := hsum_n
        _ ≤ A * ((n : ℝ) ^ ((σ - 1) / 2) +
              (1 / ((σ - 1) / 2)) * (n : ℝ) ^ ((σ - 1) / 2)) * (n : ℝ) := by gcongr
        _ = A * (1 + 1 / ((σ - 1) / 2)) * (n : ℝ) ^ r := by rw [hpow_split]; ring
    have hL := LSeries_eq_mul_integral' a (by dsimp only [r]; linarith) hs_re hO
    rw [show LSeries a s / s = ∫ x in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, a k) * (x : ℂ) ^ (-(s + 1)) by
        rw [hL, mul_div_cancel_left₀ _ hs_ne], Real.fourier_eq]
    have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr hu,
        fun hy ↦ ⟨Real.log y, Real.log_pos hy, Real.exp_log (zero_lt_one.trans hy)⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    have hrhs : ∫ v : ℝ, Real.fourierChar (-inner ℝ v (t / (2 * Real.pi))) • g v =
        ∫ u in Set.Ioi (0 : ℝ),
          (Real.fourierChar (-inner ℝ u (t / (2 * Real.pi))) : ℂ) • g u := by
      have h1 : ∫ u : ℝ, (Real.fourierChar (-inner ℝ u (t / (2 * Real.pi))) : ℂ) • g u =
          ∫ u in Set.Ioi (0 : ℝ),
            (Real.fourierChar (-inner ℝ u (t / (2 * Real.pi))) : ℂ) • g u := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with u hu
        change u ≠ 0 at hu
        by_cases hpos : 0 < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
        · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos)]
          simp [g, not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu)]
      simpa [Circle.smul_def] using h1
    rw [hrhs]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
    simp only [g, ite_eq_left hu0, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply,
      smul_eq_mul]
    have hpow : ((Real.exp u : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(t / (2 * Real.pi) * u) : ℝ)) *
          ((Real.exp (-σ * u) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [s]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mul_left_comm ((Real.exp u : ℝ) : ℂ), hpow, mul_left_comm]
    congr 1; congr 1; push_cast; field_simp
  have hS_meas : Measurable fun u : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ hxy ↦ Nat.floor_mono (Real.exp_le_exp.mpr hxy))
  have hg_meas : AEStronglyMeasurable g volume :=
    (Measurable.ite measurableSet_Ici (hS_meas.mul (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))))
      measurable_const).aestronglyMeasurable
  set Cg : ℝ := A * (1 + 1 / ((σ - 1) / 2))
  have hg_norm : ∀ u : ℝ, ‖g u‖ ≤ if 0 ≤ u then Cg * Real.exp (-((σ - 1) / 2) * u) else 0 :=
    fun u ↦ by
      dsimp only [g]; split_ifs with hu
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
        have hlog_fl : Real.log (max 1 (⌊Real.exp u⌋₊ : ℝ)) ≤ u :=
          (Real.log_le_log (by positivity) (max_le (Real.one_le_exp hu) hfl_le)).trans_eq
            (Real.log_exp u)
        have hS : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ≤ A * (1 + u) * Real.exp u :=
          ((norm_sum_le _ _).trans (ha_sum _)).trans (by gcongr)
        have hu_exp : 1 + u ≤ (1 + 1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * u) := by
          have h1 : 1 ≤ Real.exp (((σ - 1) / 2) * u) := Real.one_le_exp (by positivity)
          have h2 : ((σ - 1) / 2) * u + 1 ≤ Real.exp (((σ - 1) / 2) * u) := Real.add_one_le_exp _
          have h3 : u ≤ (1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * u) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
          linarith
        calc ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ * Real.exp (-σ * u)
            ≤ (A * ((1 + 1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * u)) * Real.exp u) *
                Real.exp (-σ * u) :=
              mul_le_mul_of_nonneg_right (hS.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hu_exp hA) (Real.exp_pos u).le)) (Real.exp_pos _).le
          _ = Cg * Real.exp (-((σ - 1) / 2) * u) := by
              have hexp : Real.exp (((σ - 1) / 2) * u) * Real.exp u * Real.exp (-σ * u) =
                  Real.exp (-((σ - 1) / 2) * u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc A * ((1 + 1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * u)) * Real.exp u *
                    Real.exp (-σ * u)
                  = Cg * (Real.exp (((σ - 1) / 2) * u) * Real.exp u * Real.exp (-σ * u)) := by
                      dsimp only [Cg]; ring
                _ = Cg * Real.exp (-((σ - 1) / 2) * u) := by rw [hexp]
      · simp
  have hg_int : Integrable g volume :=
    Integrable.mono' ((integrable_ite_exp_neg hε).const_mul Cg) hg_meas (.of_forall fun u ↦ by
      have h1 := hg_norm u; split_ifs with hu
      · simpa [ite_eq_left hu] using h1
      · simpa [ite_eq_right hu] using h1)
  have hg_sq_int : Integrable (fun u : ℝ ↦ ‖g u‖ ^ 2) volume :=
    Integrable.mono' ((integrable_ite_exp_neg (c := σ - 1) (by linarith)).const_mul (Cg ^ 2))
      (hg_meas.norm.pow 2) (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hg_norm u; split_ifs with hu
        · rw [ite_eq_left hu] at h1
          exact (sq_le_sq' (by linarith [norm_nonneg (g u),
            show 0 ≤ Cg * Real.exp (-((σ - 1) / 2) * u) by positivity]) h1).trans_eq
            (by rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
        · rw [ite_eq_right hu] at h1
          simp [le_antisymm h1 (norm_nonneg _)])
  have hg_memLp : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq_int
  have hF_memLp : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_memLp
  have hF_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 g ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF_memLp.aestronglyMeasurable).mp hF_memLp
  have hrew : (fun t : ℝ ↦ ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ ‖𝓕 g ((2 * Real.pi)⁻¹ * t)‖ ^ 2 := by
    ext t; rw [hL_eq t, div_eq_inv_mul]
  refine ⟨hrew ▸ hF_sq.comp_mul_left' (inv_ne_zero (by positivity)), ?_⟩
  have hsq_eq : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 := by
    have hof : ∀ {h : ℝ → ℂ}, MemLp h 2 volume →
        ENNReal.ofReal (∫ x : ℝ, ‖h x‖ ^ 2) = (eLpNorm h 2 volume) ^ 2 := fun {h} hh ↦ by
      have hsq := (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hh.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
      refine MeasureTheory.lintegral_congr fun x ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]; rfl
    have h1 : ENNReal.ofReal (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) = ENNReal.ofReal (∫ u : ℝ, ‖g u‖ ^ 2) := by
      rw [hof hF_memLp, hof hg_memLp, hg_int.eLpNorm_fourier_two_eq hg_memLp]
    exact (ENNReal.ofReal_eq_ofReal_iff (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
  have hg_rhs : ∫ u : ℝ, ‖g u‖ ^ 2 = ∫ u in Set.Ioi (0 : ℝ),
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with u hu
    change u ≠ 0 at hu
    by_cases hpos : 0 < u
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), g, ite_eq_left hpos.le, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    · simp [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos), g,
        not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu)]
  rw [hrew, Measure.integral_comp_mul_left (fun ξ ↦ ‖𝓕 g ξ‖ ^ 2) (2 * Real.pi)⁻¹,
    abs_of_pos (inv_pos.mpr (by positivity)), inv_inv, smul_eq_mul, hsq_eq, hg_rhs]

private lemma integral_norm_LSeries_vonMangoldt_div_sq_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    ∫ t : ℝ, ‖LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      36 * Real.pi / (σ - 1) := by
  let a : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hsum_psi : ∀ x : ℝ, 0 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖ ≤ 6 * x := fun x hx ↦ by
    have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
          rw [hIcc]; refine Finset.sum_le_sum fun n _ ↦ ?_
          dsimp only [a]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf n)
      _ = Chebyshev.psi x := rfl
      _ ≤ 6 * x := (Chebyshev.psi_le_const_mul_self hx).trans
          (mul_le_mul_of_nonneg_right hlog4 hx)
  have ha_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤
      6 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    have h1 := hsum_psi (n : ℝ) (Nat.cast_nonneg n); rw [Nat.floor_natCast] at h1
    nlinarith [Real.log_nonneg (le_max_left (1 : ℝ) (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]
  rw [(mellin_plancherel_of_sum_le (by norm_num) ha_sum hσ).2]
  have hint2 : IntegrableOn (fun u : ℝ ↦ 36 * Real.exp (-(2 * (σ - 1)) * u))
      (Set.Ioi 0) volume := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 36
  have hmeas1 : AEStronglyMeasurable
      (fun u : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u))
      (volume.restrict (Set.Ioi 0)) :=
    ((((measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono (Real.exp_le_exp.mpr h))).norm.pow_const 2)
      |>.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hpt : ∀ u : ℝ, ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u) ≤
      36 * Real.exp (-(2 * (σ - 1)) * u) := fun u ↦ by
    have hS : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ≤ 6 * Real.exp u :=
      (norm_sum_le _ _).trans (hsum_psi (Real.exp u) (Real.exp_pos u).le)
    have hS2 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 ≤ (6 * Real.exp u) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n),
        Real.exp_pos u]) hS
    exact (mul_le_mul_of_nonneg_right hS2 (Real.exp_pos _).le).trans_eq (by
      rw [mul_pow, sq (Real.exp u), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      norm_num; ring)
  have hle := MeasureTheory.setIntegral_mono_on (hint2.mono' hmeas1 (.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt u)) hint2 measurableSet_Ioi fun u _ ↦ hpt u
  have heval : ∫ u in Set.Ioi (0 : ℝ), 36 * Real.exp (-(2 * (σ - 1)) * u) = 18 / (σ - 1) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]; simp; ring
  calc 2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u)
      ≤ 2 * Real.pi * (18 / (σ - 1)) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 36 * Real.pi / (σ - 1) := by ring

/-- Compact bound $\sum_{n=1}^{\infty} (\log n)^2 / n^{1 + \alpha} \le 128 / \alpha^3$ for
$0 < \alpha \le 1$ via `tsum_div_rpow_le_of_sum_le`. -/
private lemma tsum_log_sq_div_rpow_le {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    Summable (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + α)) ∧
      ∑' n : ℕ, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + α) ≤ 128 / α ^ 3 := by
  have h1 := tsum_div_rpow_le_of_sum_le (g := fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)
    (fun _ ↦ sq_nonneg _) (B := 16 / α ^ 2) (r := 1 + α / 2) (σ := 1 + α)
    (by positivity) (by linarith) fun x hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hlogx : Real.log x ≤ (4 / α) * x ^ (α / 4) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (α / 4))
        rw [Real.log_rpow hx0] at h; rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
      have hlog2 : (Real.log x) ^ 2 ≤ (16 / α ^ 2) * x ^ (α / 2) := by
        have h2 := sq_le_sq' (by linarith [Real.log_nonneg hx,
          show 0 ≤ (4 / α) * x ^ (α / 4) by positivity]) hlogx
        refine h2.trans_eq ?_
        rw [mul_pow, div_pow, ← Real.rpow_natCast (x ^ (α / 4)) 2, ← Real.rpow_mul hx0.le,
          show (α / 4) * ((2 : ℕ) : ℝ) = α / 2 by push_cast; ring]
        norm_num
      calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log (k : ℝ)) ^ 2
          ≤ ∑ _ ∈ Finset.Icc 1 ⌊x⌋₊, (Real.log x) ^ 2 := Finset.sum_le_sum fun k hk ↦ by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hk).2
            exact sq_le_sq' (by linarith [Real.log_nonneg hk1, Real.log_nonneg hx])
              (Real.log_le_log (by positivity) hkx)
        _ = (⌊x⌋₊ : ℝ) * (Real.log x) ^ 2 := by simp
        _ ≤ x * ((16 / α ^ 2) * x ^ (α / 2)) :=
            mul_le_mul (Nat.floor_le hx0.le) hlog2 (sq_nonneg _) hx0.le
        _ = (16 / α ^ 2) * x ^ (1 + α / 2) := by
            rw [Real.rpow_add hx0, Real.rpow_one]; ring
  refine ⟨h1.1, h1.2.trans ?_⟩
  have hrew : (16 / α ^ 2) * (1 + α) / (1 + α - (1 + α / 2)) = 32 * (1 + α) / α ^ 3 := by
    have hsub : 1 + α - (1 + α / 2) = α / 2 := by ring
    rw [hsub]; field_simp; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma intervalIntegral_norm_LSeries_logMul_sq_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {V K : ℝ} (hV : 2 ≤ V) (hK : 1 ≤ K) :
    let σ : ℝ := 1 + 1 / V
    ∫ t in (-K)..K,
        ‖LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      256 * K + 3000 * V ^ 3 := by
  intro σ
  have hV_pos : 0 < V := by linarith
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  obtain ⟨hsumm_2, htsum_2⟩ := tsum_log_sq_div_rpow_le zero_lt_one le_rfl
  obtain ⟨hsumm_v, htsum_v⟩ := tsum_log_sq_div_rpow_le (by positivity : 0 < 2 / V)
    ((div_le_one hV_pos).mpr hV)
  let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  have hdom_summ : Summable fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ σ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0; · simp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)) (by positivity))
      (fun n ↦ ?_) ((Real.summable_one_div_nat_rpow.mpr
        (by linarith [show (0 : ℝ) < 1 / (2 * V) by positivity] :
          1 < 1 + 1 / (2 * V))).mul_left (2 * V))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, Real.log_zero, zero_div]
      positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have h1 : Real.log (n : ℝ) ≤ (2 * V) * (n : ℝ) ^ (1 / (2 * V)) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / (2 * V)))
        rw [Real.log_rpow hn_pos] at h
        have : (2 * V) * (1 / (2 * V) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * V)]
      have hpow : (n : ℝ) ^ σ = (n : ℝ) ^ (1 / (2 * V)) * (n : ℝ) ^ (1 + 1 / (2 * V)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [σ]; ring
      rw [hpow]
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (by
        have := (Real.rpow_pos_of_pos hn_pos (1 / (2 * V))).ne'; field_simp)
  let P : ℕ → ℝ → ℂ := fun N t ↦
    ∑ n ∈ Finset.range N, LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n
  have hP_bound : ∀ N : ℕ, ∫ t in (-K)..K, ‖P N t‖ ^ 2 ≤ 256 * K + 3000 * V ^ 3 := fun N ↦ by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [P, Finset.range_zero, Finset.sum_empty, norm_zero, zero_pow two_ne_zero,
        intervalIntegral.integral_zero]; positivity
    let ι := Finset.Icc 1 N
    let freq : ι → ℝ := fun n ↦ Real.log (n.val : ℝ)
    let δ : ι → ℝ := fun n ↦ 1 / (2 * (n.val : ℝ))
    have hsp : AnalyticNumberTheory.IsMinSpacedBy freq δ := by
      rw [AnalyticNumberTheory.isMinSpacedBy_iff]
      refine ⟨fun n ↦ by have := (Finset.mem_Icc.mp n.property).1; dsimp only [δ]; positivity,
        fun m n hmn ↦ ?_⟩
      have hm1 := (Finset.mem_Icc.mp m.property).1; have hn1 := (Finset.mem_Icc.mp n.property).1
      have hne : m.val ≠ n.val := fun h ↦ hmn (Subtype.ext h)
      have hlog_step : ∀ {p q : ℕ}, 1 ≤ p → p < q →
          1 / (2 * (p : ℝ)) ≤ Real.log (q : ℝ) - Real.log (p : ℝ) := fun {p q} hp1 hpq ↦ by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
        have hq_ge : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hpq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
        have h1 : 1 - (p : ℝ) / (q : ℝ) ≤ Real.log (q : ℝ) - Real.log (p : ℝ) := by
          have := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
          rw [Real.log_div hp_pos.ne' hq_pos.ne'] at this; linarith
        have h2 : 1 / (2 * (p : ℝ)) ≤ 1 - (p : ℝ) / (q : ℝ) := by
          rw [show 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) by field_simp,
            div_le_div_iff₀ (by positivity) hq_pos]
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
          nlinarith
        exact h2.trans h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hlog_step hm1 hlt
        have h2 : δ n ≤ δ m := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by exact_mod_cast Nat.mul_le_mul_left 2 hlt.le)
        have h3 : |freq m - freq n| = Real.log (n.val : ℝ) - Real.log (m.val : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
            (Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)))]
        dsimp only [δ] at h2 ⊢; linarith
      · have h1 := hlog_step hn1 hgt
        have h3 : |freq m - freq n| = Real.log (m.val : ℝ) - Real.log (n.val : ℝ) :=
          abs_of_nonneg (sub_nonneg.mpr
            (Real.log_le_log (by positivity) (by exact_mod_cast hgt.le)))
        dsimp only [δ]; linarith
    let b : ι → ℂ := fun n ↦ if n.val < N then a n.val / (((n.val : ℝ) ^ σ : ℝ) : ℂ) else 0
    have hP_eq : ∀ t : ℝ, P N t =
        ∑ n : ι, b n * Complex.exp (-((freq n * t : ℝ) : ℂ) * Complex.I) := fun t ↦ by
      have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [show P N t = ∑ n ∈ Finset.range N, LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n
        from rfl, hrange, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      have hsub : Finset.Icc 1 (N - 1) = (Finset.Icc 1 N).filter (fun k ↦ k < N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub, Finset.sum_filter, ← Finset.sum_attach (Finset.Icc 1 N)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn0 : n.val ≠ 0 := by have := (Finset.mem_Icc.mp n.property).1; omega
      have hn_pos : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp only [b, freq]; split_ifs with hlt
      · rw [LSeries.term_of_ne_zero hn0]
        have hcpow : ((n.val : ℕ) : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) =
            (((n.val : ℝ) ^ σ : ℝ) : ℂ) * Complex.exp (((Real.log (n.val : ℝ) * t : ℝ) : ℂ) *
              Complex.I) := by
          rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0),
            ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le]
          congr 2; push_cast; ring
        rw [hcpow, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg]
        congr 2; push_cast; ring
      · simp
    have hmv := AnalyticNumberTheory.intervalIntegral_norm_expSum_sq_le hsp b (-K)
      (by linarith : (0 : ℝ) ≤ 2 * K)
    rw [show -K + 2 * K = K by ring] at hmv
    rw [show (fun t : ℝ ↦ ‖P N t‖ ^ 2) =
      fun t : ℝ ↦ ‖∑ n : ι, b n * Complex.exp (-((freq n * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 by
      ext t; rw [hP_eq t]]
    refine hmv.trans ?_
    have hterm_le : ∀ n : ι, ‖b n‖ ^ 2 * (2 * K + 3 * Real.pi / δ n) ≤
        2 * K * ((Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 1 : ℝ)) +
          6 * Real.pi * ((Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 2 / V)) := fun n ↦ by
      have hn1 : 1 ≤ n.val := (Finset.mem_Icc.mp n.property).1
      have hn_pos : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ge1 : (1 : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast hn1
      have hbn : ‖b n‖ ^ 2 ≤ (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (2 * σ) := by
        dsimp only [b]; split_ifs
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
            div_pow, ← Real.rpow_natCast ((n.val : ℝ) ^ σ) 2, ← Real.rpow_mul hn_pos.le,
            show σ * ((2 : ℕ) : ℝ) = 2 * σ by push_cast; ring]
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          have h1 : ‖a n.val‖ ≤ Real.log (n.val : ℝ) := by
            dsimp only [a]; rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg hn_ge1)]
            exact mul_le_of_le_one_left (Real.log_nonneg hn_ge1) (hf n.val)
          exact sq_le_sq' (by linarith [norm_nonneg (a n.val), Real.log_nonneg hn_ge1]) h1
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
      have hδ : 3 * Real.pi / δ n = 6 * Real.pi * (n.val : ℝ) := by dsimp only [δ]; field_simp; ring
      have hpow1 : (n.val : ℝ) ^ (1 + 1 : ℝ) ≤ (n.val : ℝ) ^ (2 * σ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hpow2 : (n.val : ℝ) ^ (2 * σ) = (n.val : ℝ) * (n.val : ℝ) ^ (1 + 2 / V) := by
        rw [show (2 * σ : ℝ) = 1 + (1 + 2 / V) by dsimp only [σ]; ring,
          Real.rpow_add hn_pos, Real.rpow_one]
      rw [hδ]
      calc ‖b n‖ ^ 2 * (2 * K + 6 * Real.pi * (n.val : ℝ))
          ≤ ((Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (2 * σ)) * (2 * K +
              6 * Real.pi * (n.val : ℝ)) :=
            mul_le_mul_of_nonneg_right hbn (by positivity)
        _ = 2 * K * ((Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (2 * σ)) +
              6 * Real.pi * ((Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 2 / V)) := by
            rw [mul_add]; congr 1; · ring
            · rw [hpow2]; field_simp
        _ ≤ _ := by gcongr
    have hsum1 : ∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 1 : ℝ) ≤ 128 := by
      have h1 : (∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 1 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + 1 : ℝ) :=
        Finset.sum_attach (Finset.Icc 1 N) (fun n ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + 1 : ℝ))
      rw [h1]; exact (hsumm_2.sum_le_tsum _ fun _ _ ↦ by positivity).trans (by simpa using htsum_2)
    have hsum2 : ∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 2 / V) ≤ 16 * V ^ 3 := by
      have h1 : (∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 2 / V)) =
          ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + 2 / V) :=
        Finset.sum_attach (Finset.Icc 1 N) (fun n ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 + 2 / V))
      rw [h1]
      exact (hsumm_v.sum_le_tsum _ fun _ _ ↦ by positivity).trans
        (htsum_v.trans_eq (by field_simp; ring))
    calc ∑ n : ι, ‖b n‖ ^ 2 * (2 * K + 3 * Real.pi / δ n)
        ≤ 2 * K * (∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 1 : ℝ)) +
            6 * Real.pi * ∑ n : ι, (Real.log (n.val : ℝ)) ^ 2 / (n.val : ℝ) ^ (1 + 2 / V) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ ≤ 2 * K * 128 + 6 * Real.pi * (16 * V ^ 3) := by gcongr
      _ ≤ 256 * K + 3000 * V ^ 3 := by
          have : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
          nlinarith [pow_nonneg hV_pos.le 3]
  set M_dom : ℝ := ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ σ
  have hpt_term : ∀ t : ℝ, ∀ n : ℕ, ‖LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n‖ ≤
      Real.log (n : ℝ) / (n : ℝ) ^ σ := fun t n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero hn0), Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [a]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))]
      exact mul_le_of_le_one_left
        (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)) (hf n)
  have hP_le_M : ∀ N : ℕ, ∀ t : ℝ, ‖P N t‖ ≤ M_dom := fun N t ↦
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hpt_term t n)).trans
      (hdom_summ.sum_le_tsum _ fun n _ ↦ by
        rcases eq_or_ne n 0 with rfl | hn0; · simp
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))
          (by positivity))
  have hP_cont : ∀ N : ℕ, Continuous fun t : ℝ ↦ ‖P N t‖ ^ 2 := fun N ↦ by
    have hterm_cont : ∀ n : ℕ,
        Continuous fun t : ℝ ↦ LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp_rw [LSeries.term_zero]; exact continuous_const
      · simp_rw [LSeries.term_of_ne_zero hn0]
        exact continuous_const.div (Continuous.const_cpow (by fun_prop)
          (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun _ ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn0))
    have hsum_cont : Continuous (P N) := by
      dsimp only [P]
      induction N with
      | zero => simpa using continuous_const
      | succ k ih =>
        have : (fun t : ℝ ↦ ∑ n ∈ Finset.range (k + 1),
            LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n) =
            fun t : ℝ ↦ (∑ n ∈ Finset.range k,
              LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) n) +
              LSeries.term a ((σ : ℂ) + Complex.I * (t : ℂ)) k := by
          ext t; exact Finset.sum_range_succ _ k
        rw [this]; exact ih.add (hterm_cont k)
    exact hsum_cont.norm.pow 2
  have hM_nn : 0 ≤ M_dom := tsum_nonneg fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)) (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith : -K ≤ K)]
  have hlim : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioc (-K) K, ‖P N t‖ ^ 2) atTop
      (𝓝 (∫ t in Set.Ioc (-K) K, ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M_dom ^ 2)
      (fun N ↦ (hP_cont N).aestronglyMeasurable) (integrableOn_const (by simp))
      (fun N ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (P N t)]) (hP_le_M N t))
      (.of_forall fun t ↦
        ((Summable.of_norm_bounded hdom_summ (hpt_term t)).hasSum.tendsto_sum_nat.norm.pow 2))
  exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith : -K ≤ K)]; exact hP_bound N⟩)

lemma setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {V U : ℝ} (hV : 2 ≤ V) (hU : 1 / 2 ≤ U) :
    let σ : ℝ := 1 + 1 / V
    ∫ t in {t : ℝ | U < |t|},
        ‖LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
      2048 / U + 8000 * V ^ 3 / U ^ 2 := by
  intro σ
  have hU_pos : 0 < U := by linarith
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  let F : ℝ → ℝ := fun t ↦
    ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have ha_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤
      1 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖
        ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (max 1 (n : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkn : (k : ℝ) ≤ max 1 (n : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (le_max_right 1 _)
          dsimp only [a]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk1)]
          exact (mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
            (Real.log_le_log (by positivity) hkn)
      _ = (n : ℝ) * Real.log (max 1 (n : ℝ)) := by simp
      _ ≤ 1 * (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hF_int : Integrable F volume := (mellin_plancherel_of_sum_le zero_le_one ha_sum hσ_gt1).1
  have hcont : Continuous fun t : ℝ ↦ ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
    have habsc : LSeries.abscissaOfAbsConv a ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx ↦ ?_
      have hε : 0 < (x - 1) / 2 := by linarith
      refine Summable.of_norm_bounded
        ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + (x - 1) / 2)).mul_left
          (1 / ((x - 1) / 2))) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero, one_div]
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        simp only [LSeries.term_of_ne_zero hn0, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
        have h1 : Real.log (n : ℝ) ≤ (1 / ((x - 1) / 2)) * (n : ℝ) ^ ((x - 1) / 2) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((x - 1) / 2))
          rw [Real.log_rpow hn_pos] at h; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
        have ha_le : ‖a n‖ ≤ Real.log (n : ℝ) := by
          dsimp only [a]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0))]
          exact mul_le_of_le_one_left
            (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)) (hf n)
        have hpow : (n : ℝ) ^ x = (n : ℝ) ^ ((x - 1) / 2) * (n : ℝ) ^ (1 + (x - 1) / 2) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        rw [hpow]
        exact (div_le_div_of_nonneg_right (ha_le.trans h1) (by positivity)).trans_eq (by
          have := (Real.rpow_pos_of_pos hn_pos ((x - 1) / 2)).ne'; field_simp)
    have hdiff : DifferentiableOn ℂ (LSeries a) {s : ℂ | (1 : EReal) < s.re} :=
      (LSeries_differentiableOn a).mono fun s hs ↦ lt_of_le_of_lt habsc hs
    exact (hdiff.continuousOn.comp_continuous (by fun_prop : Continuous fun t : ℝ ↦
      (σ : ℂ) + Complex.I * (t : ℂ)) fun t ↦ by
      change (1 : EReal) < (((σ : ℂ) + Complex.I * (t : ℂ)).re : EReal)
      rw [show ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ by simp]; exact_mod_cast hσ_gt1).norm.pow 2
  let A : ℕ → Set ℝ := fun j ↦ {t : ℝ | (2 : ℝ) ^ j * U < |t| ∧ |t| ≤ (2 : ℝ) ^ (j + 1) * U}
  have hshell : ∀ j : ℕ, ∫ t in A j, F t ≤
      (512 / U) * (1 / 2 : ℝ) ^ j + (3000 * V ^ 3 / U ^ 2) * (1 / 4 : ℝ) ^ j := fun j ↦ by
    set R₁ : ℝ := (2 : ℝ) ^ j * U; set R₂ : ℝ := (2 : ℝ) ^ (j + 1) * U
    have hR₁_pos : 0 < R₁ := by positivity
    have hR₂_ge1 : 1 ≤ R₂ := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
      dsimp only [R₂]; nlinarith
    have hA_sub : A j ⊆ Set.Icc (-R₂) R₂ := fun t ht ↦ abs_le.mp ht.2
    have hA_meas : MeasurableSet (A j) :=
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    have hpt : ∀ t ∈ A j, F t ≤ ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 / R₁ ^ 2 :=
      fun t ht ↦ by
        dsimp only [F]; rw [norm_div, div_pow]
        have hle_t : R₁ ≤ ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ := by
          have him : |t| = |((σ : ℂ) + Complex.I * (t : ℂ)).im| := by simp
          exact ht.1.le.trans (him ▸ Complex.abs_im_le_norm _)
        have hs_ge : R₁ ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg ((σ : ℂ) + Complex.I * (t : ℂ))]) hle_t
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR₁_pos) hs_ge
    calc ∫ t in A j, F t
        ≤ (∫ t in A j, ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) / R₁ ^ 2 := by
          rw [← MeasureTheory.integral_div]
          exact MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            ((hcont.integrableOn_Icc.mono_set hA_sub).div_const _) hA_meas hpt
      _ ≤ (∫ t in (-R₂)..R₂, ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) / R₁ ^ 2 := by
          rw [intervalIntegral.integral_of_le (by linarith : -R₂ ≤ R₂),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          exact div_le_div_of_nonneg_right (MeasureTheory.setIntegral_mono_set
            hcont.integrableOn_Icc (.of_forall fun _ ↦ sq_nonneg _) hA_sub.eventuallySubset)
            (by positivity)
      _ ≤ (256 * R₂ + 3000 * V ^ 3) / R₁ ^ 2 :=
          div_le_div_of_nonneg_right (intervalIntegral_norm_LSeries_logMul_sq_le hf hV hR₂_ge1)
            (by positivity)
      _ = (512 / U) * (1 / 2 : ℝ) ^ j + (3000 * V ^ 3 / U ^ 2) * (1 / 4 : ℝ) ^ j := by
          dsimp only [R₁, R₂]
          have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
          have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [mul_pow, pow_succ, one_div, inv_pow, one_div, inv_pow, h4]
          have h4j : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← h4, sq]
          rw [h4j]; field_simp; ring
  have hpart : ∀ J : ℕ, ∫ t in {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ J * U}, F t ≤
      2048 / U + 8000 * V ^ 3 / U ^ 2 := fun J ↦ by
    have hsplit : ∫ t in {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ J * U}, F t =
        ∑ j ∈ Finset.range J, ∫ t in A j, F t := by
      induction J with
      | zero =>
        simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
        rw [show {t : ℝ | U < |t| ∧ |t| ≤ U} = ∅ by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun ⟨h1, h2⟩ ↦ by linarith,
          MeasureTheory.setIntegral_empty]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        let B : Set ℝ := {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ k * U}
        have hUeq : {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ (k + 1) * U} = B ∪ A k := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, B, A]
          have hle : (2 : ℝ) ^ k * U ≤ (2 : ℝ) ^ (k + 1) * U := by
            rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two (α := ℝ)) k]
          refine ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt |t| ((2 : ℝ) ^ k * U)).elim
            (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩), fun h ↦ h.elim
            (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hle⟩) fun ⟨h1, h2⟩ ↦
            ⟨(by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)] :
              U ≤ (2 : ℝ) ^ k * U).trans_lt h1, h2⟩⟩
        have hdisj : Disjoint B (A k) := Set.disjoint_left.mpr fun t (h1 : t ∈ B) (h2 : t ∈ A k) ↦
          by dsimp only [B, A] at h1 h2; linarith [h1.2, h2.1]
        have hAk_meas : MeasurableSet (A k) :=
          (measurableSet_lt measurable_const continuous_abs.measurable).inter
            (measurableSet_le continuous_abs.measurable measurable_const)
        rw [hUeq, MeasureTheory.setIntegral_union hdisj hAk_meas hF_int.integrableOn
          hF_int.integrableOn]
    rw [hsplit]
    have hgeom_half : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J]
    have hgeom_qtr : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
        show ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ J) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) J]
    calc ∑ j ∈ Finset.range J, ∫ t in A j, F t
        ≤ (512 / U) * (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) +
            (3000 * V ^ 3 / U ^ 2) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ hshell j
      _ ≤ (512 / U) * 2 + (3000 * V ^ 3 / U ^ 2) * (4 / 3) := by gcongr
      _ ≤ 2048 / U + 8000 * V ^ 3 / U ^ 2 := by
          have h1 : (512 / U) * 2 ≤ 2048 / U := by
            rw [show (512 / U) * 2 = 1024 / U by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hU_pos.le
          have h2 : (3000 * V ^ 3 / U ^ 2) * (4 / 3) ≤ 8000 * V ^ 3 / U ^ 2 := by
            rw [show (3000 * V ^ 3 / U ^ 2) * (4 / 3) = 4000 * V ^ 3 / U ^ 2 by ring]
            exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by linarith : 0 ≤ V) 3])
              (by positivity)
          linarith
  have htend : Tendsto (fun J : ℕ ↦
      ∫ t in {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ J * U}, F t) atTop
      (𝓝 (∫ t in {t : ℝ | U < |t|}, F t)) := by
    let S : ℕ → Set ℝ := fun J ↦ {t : ℝ | U < |t| ∧ |t| ≤ (2 : ℝ) ^ J * U}
    let S_inf : Set ℝ := {t : ℝ | U < |t|}
    have hSm : ∀ J, MeasurableSet (S J) := fun _ ↦
      (measurableSet_lt measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const)
    have hSinfm : MeasurableSet S_inf := measurableSet_lt measurable_const continuous_abs.measurable
    have hLHS : (fun J : ℕ ↦ ∫ t in S J, F t) = fun J : ℕ ↦ ∫ t : ℝ, (S J).indicator F t := by
      ext J; exact (MeasureTheory.integral_indicator (hSm J)).symm
    have hRHS : ∫ t in S_inf, F t = ∫ t : ℝ, S_inf.indicator F t :=
      (MeasureTheory.integral_indicator hSinfm).symm
    change Tendsto (fun J : ℕ ↦ ∫ t in S J, F t) atTop (𝓝 (∫ t in S_inf, F t))
    rw [hLHS, hRHS]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence F
      (fun J ↦ hF_int.aestronglyMeasurable.indicator (hSm J)) hF_int
      (fun J ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) t)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) t)
      (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ S_inf
    · obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (|t| / U)
      refine tendsto_atTop_of_eventually_const (i₀ := J₀) fun J hJ ↦ ?_
      have hle : |t| ≤ (2 : ℝ) ^ J * U := (div_le_iff₀ hU_pos).mp
        ((hJ₀.le.trans (Nat.cast_le.mpr hJ)).trans (by exact_mod_cast Nat.lt_two_pow_self.le))
      rw [Set.indicator_of_mem (show t ∈ S J from ⟨ht, hle⟩), Set.indicator_of_mem ht]
    · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun J _ ↦ by
        rw [Set.indicator_of_notMem (fun h : t ∈ S J ↦ ht h.1), Set.indicator_of_notMem ht]
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun J _ ↦ hpart J⟩)

end MellinPlancherelAndTail

/-! ### Section 2: Completely multiplicative $L$-series factorization and Montgomery averaging -/

section MontgomeryAveraging

lemma LSeries_logMul_eq_mul_vonMangoldt {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) s =
      LSeries (fun n ↦ f n) s *
        LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s := by
  let g₁ : ℕ → ℂ := fun n ↦ f n
  let g₂ : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hmul_eq : ∀ n : ℕ, LSeries.convolution g₁ g₂ n =
      f n * ((Real.log (n : ℝ) : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.convolution_map_zero]
    · rw [LSeries.convolution_def]; dsimp only
      have hterm : ∀ d ∈ n.divisorsAntidiagonal,
          g₁ d.1 * g₂ d.2 = f n * ((ArithmeticFunction.vonMangoldt d.2 : ℝ) : ℂ) := fun d hd ↦ by
        have hprod : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
        dsimp only [g₁, g₂]
        rw [← mul_assoc, ← hf_cm.map_mul, hprod]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
      congr 2
      have hbij : ∑ d ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt d.2 =
          ∑ i ∈ n.divisors, ArithmeticFunction.vonMangoldt i :=
        Finset.sum_nbij Prod.snd (fun d hd ↦ Nat.snd_mem_divisors_of_mem_antidiagonal hd)
          (fun d₁ hd₁ d₂ hd₂ h ↦ by
            have h1 := (Nat.mem_divisorsAntidiagonal.mp hd₁).1
            have h2 := (Nat.mem_divisorsAntidiagonal.mp hd₂).1
            have hd2_ne : d₁.2 ≠ 0 := by
              intro h0; rw [h0, mul_zero] at h1; exact hn0 h1.symm
            exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd2_ne)
              (h1.trans (h2.symm.trans (by rw [h])))) h)
          (fun i hi ↦ ⟨(n / i, i), Nat.mem_divisorsAntidiagonal.mpr
            ⟨Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi), hn0⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ArithmeticFunction.vonMangoldt_sum]
  have hs1 : LSeriesSummable g₁ s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (s := s) (fun n _ ↦ hf n) hs
  have hs2 : LSeriesSummable g₂ s := by
    have hε : 0 < (s.re - 1) / 2 := by linarith
    refine Summable.of_norm_bounded
      ((Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + (s.re - 1) / 2)).mul_left
        (1 / ((s.re - 1) / 2))) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero, one_div]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg le_rfl _))
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      simp only [LSeries.term_of_ne_zero hn0, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      have h1 : Real.log (n : ℝ) ≤ (1 / ((s.re - 1) / 2)) * (n : ℝ) ^ ((s.re - 1) / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((s.re - 1) / 2))
        rw [Real.log_rpow hn_pos] at h; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
      have hg2_le : ‖g₂ n‖ ≤ Real.log (n : ℝ) := by
        dsimp only [g₂]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf n)).trans
          ArithmeticFunction.vonMangoldt_le_log
      have hpow : (n : ℝ) ^ s.re = (n : ℝ) ^ ((s.re - 1) / 2) * (n : ℝ) ^ (1 + (s.re - 1) / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hpow]
      exact (div_le_div_of_nonneg_right (hg2_le.trans h1) (by positivity)).trans_eq (by
        have := (Real.rpow_pos_of_pos hn_pos ((s.re - 1) / 2)).ne'; field_simp)
  have hconv := LSeries_convolution' hs1 hs2
  have hcongr : LSeries (LSeries.convolution g₁ g₂) s =
      LSeries (fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) s :=
    LSeries_congr (s := s) fun _ ↦ hmul_eq _
  rw [← hcongr, hconv]

/-- **Dyadic weighted $L^1$ bound for $\sum_{n \le u} f(n) \log n$**: for completely multiplicative
$1$-bounded $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$ satisfying the Euler-product bound
with constant $C_0 > 0$, every $V \ge 2$, $U \ge 1/2$, and lower bound $M_v$ on
$\mathbb{D}^2(f, n^{it}; e^V)$ for $t \in [-U, U]$,
$$\int_{e^{V/2}}^{e^V} \frac{\left\|\sum_{1 \le n \le u} f(n)\log n\right\|}{u^2}\,du
  \le e^2 \sqrt{\frac{V}{2}}
    \sqrt{\frac{36\pi C_0^2 V^3 e^{-2M_v} + 2048/U + 8000 V^3 / U^2}{2\pi}}.$$ -/
theorem integral_norm_sum_logMul_div_sq_le {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hL0 : ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
      ‖LSeries (fun n ↦ f n) ((1 + 1 / Real.log v : ℝ) + Complex.I * (t : ℂ))‖ ≤
        C0 * Real.log v * Real.exp (-distanceSq f (archTwist t) v))
    {V U : ℝ} (hV : 2 ≤ V) (hU : 1 / 2 ≤ U)
    {Mv : ℝ} (hMv : ∀ t ∈ Set.Icc (-U) U, Mv ≤ distanceSq f (archTwist t) (Real.exp V)) :
    ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V),
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ / u ^ 2 ≤
      Real.exp 2 * Real.sqrt (V / 2) *
        Real.sqrt ((36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
          2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi)) := by
  have hV_pos : 0 < V := by linarith
  have hU_pos : 0 < U := by linarith
  set σ : ℝ := 1 + 1 / V
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  have hv_ge2 : 2 ≤ Real.exp V := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n
  have ha_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤
      1 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖
        ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (max 1 (n : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hkn : (k : ℝ) ≤ max 1 (n : ℝ) :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (le_max_right 1 _)
          dsimp only [a]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hk1)]
          exact (mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
            (Real.log_le_log (by positivity) hkn)
      _ = (n : ℝ) * Real.log (max 1 (n : ℝ)) := by simp
      _ ≤ 1 * (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hF_int, hplanch⟩ := mellin_plancherel_of_sum_le zero_le_one ha_sum hσ_gt1
  let F : ℝ → ℝ := fun t ↦
    ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have hF_split : ∫ t : ℝ, F t =
      (∫ t in {t : ℝ | |t| ≤ U}, F t) + ∫ t in {t : ℝ | U < |t|}, F t := by
    have hcompl : ({t : ℝ | U < |t|} : Set ℝ) = {t : ℝ | |t| ≤ U}ᶜ := by
      ext t; simp [Set.mem_ofPred_eq, not_le]
    rw [hcompl, MeasureTheory.integral_add_compl
      (measurableSet_le continuous_abs.measurable measurable_const) hF_int]
  have hF_inner : ∫ t in {t : ℝ | |t| ≤ U}, F t ≤
      36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) := by
    let G : ℝ → ℝ := fun t ↦
      ‖LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
    have hG_int : Integrable G volume := by
      let b : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      have hlog4 : Real.log 4 + 4 ≤ 6 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num; linarith [Real.log_two_lt_d9]
      have hb_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖b k‖ ≤
          6 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
        have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hpsi : ∑ k ∈ Finset.Icc 1 n, ‖b k‖ ≤ 6 * (n : ℝ) := by
          calc ∑ k ∈ Finset.Icc 1 n, ‖b k‖
              ≤ ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k := by
                rw [hIcc]; refine Finset.sum_le_sum fun k _ ↦ ?_
                dsimp only [b]; rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf k)
            _ = Chebyshev.psi (n : ℝ) := by simp [Chebyshev.psi]
            _ ≤ 6 * (n : ℝ) := (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)).trans
                (mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg n))
        nlinarith [Real.log_nonneg (le_max_left (1 : ℝ) (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]
      exact (mellin_plancherel_of_sum_le (by norm_num) hb_sum hσ_gt1).1
    have hpt : ∀ t ∈ {t : ℝ | |t| ≤ U},
        F t ≤ (C0 * V * Real.exp (-Mv)) ^ 2 * G t := fun t ht ↦ by
      have ht_Icc : t ∈ Set.Icc (-U) U := abs_le.mp ht
      have hre : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ_gt1
      have hfac := LSeries_logMul_eq_mul_vonMangoldt hf_cm hf hre
      have hL_bd : ‖LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          C0 * V * Real.exp (-Mv) := by
        have h1 := hL0 hv_ge2 t
        rw [Real.log_exp] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (hMv t ht_Icc))) (by positivity))
      dsimp only [F, G, a]
      rw [hfac, mul_div_assoc, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hL_bd 2) (sq_nonneg _)
    calc ∫ t in {t : ℝ | |t| ≤ U}, F t
        ≤ ∫ t in {t : ℝ | |t| ≤ U}, (C0 * V * Real.exp (-Mv)) ^ 2 * G t :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            (hG_int.const_mul _).integrableOn
            (measurableSet_le continuous_abs.measurable measurable_const) hpt
      _ = (C0 * V * Real.exp (-Mv)) ^ 2 * ∫ t in {t : ℝ | |t| ≤ U}, G t :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (C0 * V * Real.exp (-Mv)) ^ 2 * ∫ t : ℝ, G t :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hG_int (.of_forall fun _ ↦ sq_nonneg _))
            (sq_nonneg _)
      _ ≤ (C0 * V * Real.exp (-Mv)) ^ 2 * (36 * Real.pi / (σ - 1)) :=
          mul_le_mul_of_nonneg_left (integral_norm_LSeries_vonMangoldt_div_sq_le hf hσ_gt1)
            (sq_nonneg _)
      _ = 36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) := by
          have hσ1 : σ - 1 = 1 / V := by dsimp only [σ]; ring
          rw [hσ1, mul_pow, mul_pow, sq (Real.exp (-Mv)), ← Real.exp_add]
          have h2M : -Mv + -Mv = -2 * Mv := by ring
          rw [h2M]; field_simp
  have hF_outer : ∫ t in {t : ℝ | U < |t|}, F t ≤ 2048 / U + 8000 * V ^ 3 / U ^ 2 :=
    setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le hf hV hU
  have hI_bound : ∫ y in Set.Ioi (0 : ℝ),
      ‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y) ≤
        (36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
          2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi) := by
    rw [le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi), ← hplanch]
    change ∫ t : ℝ, F t ≤ _
    rw [hF_split]; linarith
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hI_int : IntegrableOn (fun y : ℝ ↦ ‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y))
      (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ 2 * Real.exp (-(2 * (σ - 1)) * y))
        (Set.Ioi 0) volume := by
      have hε : 0 < σ - 1 := by linarith
      refine ((integrableOn_exp_mul_Ioi (by linarith : -(σ - 1) < 0) 0).const_mul
        ((1 + 1 / ((σ - 1) / 2)) ^ 2)).mono'
        (((continuous_const.add continuous_id).pow 2 |>.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
      have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 1 + y ≤ (1 + 1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * y) := by
        have ha : 1 ≤ Real.exp (((σ - 1) / 2) * y) := Real.one_le_exp (by positivity)
        have hb : ((σ - 1) / 2) * y + 1 ≤ Real.exp (((σ - 1) / 2) * y) := Real.add_one_le_exp _
        have hc : y ≤ (1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * y) := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        linarith
      have hsq : (1 + y) ^ 2 ≤
          (1 + 1 / ((σ - 1) / 2)) ^ 2 * Real.exp ((σ - 1) * y) := by
        calc (1 + y) ^ 2 ≤ ((1 + 1 / ((σ - 1) / 2)) * Real.exp (((σ - 1) / 2) * y)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) h1 2
          _ = (1 + 1 / ((σ - 1) / 2)) ^ 2 * Real.exp ((σ - 1) * y) := by
              rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      exact (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    refine hdom.mono' (((hS_meas.comp Real.measurable_exp).norm.pow_const 2).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
    rw [Real.norm_of_nonneg (by positivity)]
    have hfl_le : (⌊Real.exp y⌋₊ : ℝ) ≤ Real.exp y := Nat.floor_le (Real.exp_pos y).le
    have hlog_fl : Real.log (max 1 (⌊Real.exp y⌋₊ : ℝ)) ≤ y :=
      (Real.log_le_log (by positivity) (max_le (Real.one_le_exp hy0) hfl_le)).trans_eq
        (Real.log_exp y)
    have hSy : ‖S (Real.exp y)‖ ≤ (1 + y) * Real.exp y := by
      have h1 := ((norm_sum_le _ _).trans (ha_sum ⌊Real.exp y⌋₊))
      rw [one_mul] at h1
      exact h1.trans (mul_le_mul (by linarith) hfl_le (Nat.cast_nonneg _) (by linarith))
    have hSy2 : ‖S (Real.exp y)‖ ^ 2 ≤ (1 + y) ^ 2 * Real.exp (2 * y) :=
      (pow_le_pow_left₀ (norm_nonneg _) hSy 2).trans_eq (by
        rw [mul_pow, sq (Real.exp y), ← Real.exp_add]; congr 2; ring)
    exact (mul_le_mul_of_nonneg_right hSy2 (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hsub_Ioc : Set.Ioc (V / 2) V ⊆ Set.Ioi (0 : ℝ) := fun y hy ↦ by
    exact Set.mem_Ioi.mpr (by linarith [hy.1])
  have hIoc_sq : ∫ y in Set.Ioc (V / 2) V,
      (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2 ≤
        Real.exp 4 * ((36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
          2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi)) := by
    have hpt : ∀ y ∈ Set.Ioc (V / 2) V,
        (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2 ≤
          Real.exp 4 * (‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y)) := fun y hy ↦ by
      have hexp_le : Real.exp (2 * y / V) ≤ Real.exp 4 :=
        Real.exp_le_exp.mpr (by rw [div_le_iff₀ hV_pos]; linarith [hy.2])
      have heq : (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2 =
          Real.exp (2 * y / V) * (‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y)) := by
        rw [mul_pow, sq (Real.exp (-y)), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        congr 2; dsimp only [σ]; field_simp; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    have hint_lhs : IntegrableOn (fun y : ℝ ↦ (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2)
        (Set.Ioc (V / 2) V) volume :=
      ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)).mono'
        (((hS_meas.comp Real.measurable_exp).norm.mul
          (Real.measurable_exp.comp measurable_neg)).pow_const 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y hy)
    calc ∫ y in Set.Ioc (V / 2) V, (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2
        ≤ ∫ y in Set.Ioc (V / 2) V,
            Real.exp 4 * (‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y)) :=
          MeasureTheory.setIntegral_mono_on hint_lhs
            ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)) measurableSet_Ioc hpt
      _ = Real.exp 4 * ∫ y in Set.Ioc (V / 2) V,
            ‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp 4 * ∫ y in Set.Ioi (0 : ℝ),
            ‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y) :=
          mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hI_int
            (.of_forall fun _ ↦ by positivity) hsub_Ioc.eventuallySubset) (Real.exp_pos 4).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hI_bound (Real.exp_pos 4).le
  have hchange : ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖S u‖ / u ^ 2 =
      ∫ y in Set.Ioc (V / 2) V, ‖S (Real.exp y)‖ * Real.exp (-y) := by
    have himg : Real.exp '' Set.Ioc (V / 2) V = Set.Ioc (Real.exp (V / 2)) (Real.exp V) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
      · rintro ⟨h1, h2⟩
        have hu_pos : 0 < u := (Real.exp_pos _).trans h1
        refine ⟨Real.log u, ⟨?_, ?_⟩, Real.exp_log hu_pos⟩
        · rw [← Real.log_exp (V / 2)]; exact Real.log_lt_log (Real.exp_pos _) h1
        · rw [← Real.log_exp V]; exact Real.log_le_log hu_pos h2
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos y), smul_eq_mul, Real.exp_neg, sq (Real.exp y)]
    have := (Real.exp_pos y).ne'; field_simp
  rw [hchange]
  have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ ‖S (Real.exp y)‖ * Real.exp (-y))
      (volume.restrict (Set.Ioc (V / 2) V)) :=
    ((hS_meas.comp Real.measurable_exp).norm.mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hf_sq_int : Integrable (fun y : ℝ ↦ (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2)
      (volume.restrict (Set.Ioc (V / 2) V)) := by
    have hpt : ∀ y ∈ Set.Ioc (V / 2) V,
        (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2 ≤
          Real.exp 4 * (‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y)) := fun y hy ↦ by
      have hexp_le : Real.exp (2 * y / V) ≤ Real.exp 4 :=
        Real.exp_le_exp.mpr (by rw [div_le_iff₀ hV_pos]; linarith [hy.2])
      have heq : (‖S (Real.exp y)‖ * Real.exp (-y)) ^ 2 =
          Real.exp (2 * y / V) * (‖S (Real.exp y)‖ ^ 2 * Real.exp (-2 * σ * y)) := by
        rw [mul_pow, sq (Real.exp (-y)), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
        congr 2; dsimp only [σ]; field_simp; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    exact ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)).mono'
      (hf_meas.pow 2) (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y hy)
  have hf_L2 : MemLp (fun y : ℝ ↦ ‖S (Real.exp y)‖ * Real.exp (-y)) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioc (V / 2) V)) := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) by norm_num,
      memLp_two_iff_integrable_sq_norm hf_meas]
    refine hf_sq_int.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  have h1_L2 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioc (V / 2) V)) := memLp_const 1
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume.restrict (Set.Ioc (V / 2) V))
    Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ zero_le_one)
    (.of_forall fun _ ↦ by positivity) h1_L2 hf_L2
  have h1_int : ∫ _ in Set.Ioc (V / 2) V, (1 : ℝ) ^ 2 = V / 2 := by
    simp only [one_pow, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith : V / 2 ≤ V)]
    ring
  simp only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [h1_int] at hcs
  calc ∫ y in Set.Ioc (V / 2) V, ‖S (Real.exp y)‖ * Real.exp (-y)
      ≤ Real.sqrt (V / 2) *
          Real.sqrt (Real.exp 4 * ((36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
            2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi))) :=
        hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hIoc_sq) (Real.sqrt_nonneg _))
    _ = Real.exp 2 * Real.sqrt (V / 2) *
          Real.sqrt ((36 * Real.pi * C0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
            2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi)) := by
        rw [Real.sqrt_mul (Real.exp_pos 4).le,
          show Real.exp 4 = (Real.exp 2) ^ 2 by rw [sq, ← Real.exp_add]; norm_num,
          Real.sqrt_sq (Real.exp_pos 2).le]; ring

end MontgomeryAveraging

end Pretentious
