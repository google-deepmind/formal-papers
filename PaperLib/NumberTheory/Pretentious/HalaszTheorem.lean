module

public import PaperLib.NumberTheory.Pretentious.HalaszAveraging
public import PaperLib.NumberTheory.Pretentious.HalaszFejer
public import PaperLib.NumberTheory.Pretentious.HalaszMeanValue

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Halász–Montgomery–Tenenbaum Mean-Value Inequality

Proves the quantitative Halász–Montgomery–Tenenbaum inequality (`[Ten, Cor. III.4.12]`)
for $1$-bounded completely multiplicative functions
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$,
combining Montgomery's Brun–Titchmarsh averaging inequality
(`PaperLib.NumberTheory.Pretentious.HalaszAveraging`), Fejér-average distance monotonicity
(`PaperLib.NumberTheory.Pretentious.HalaszFejer`), and the dyadic
Plancherel–Montgomery–Vaughan mean-value bound
(`PaperLib.NumberTheory.Pretentious.HalaszMeanValue`):
$$\frac{\left\|\sum_{1 \le n \le x} f(n)\right\|}{x}
  \le C \left((1 + M) e^{-M} + \frac{1}{T} + \frac{\log\log x}{\log x}\right),$$
where $M = \min_{|t| \le T} \mathbb{D}^2(f, n^{it}; x)$.

## Main declarations

* `Pretentious.exists_halasz_montgomery_tenenbaum_of_isMinOn`
* `Pretentious.exists_halasz_montgomery_tenenbaum`
* `Pretentious.exists_halasz_montgomery_tenenbaum_sInf`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ENNReal

namespace Pretentious

/-! ### Helper calculus and elementary estimates -/

section Helpers

private lemma integral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / u ^ 2 = 1 / a - 1 / b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hpow : ∫ u in a..b, (1 : ℝ) / u ^ 2 = ∫ u in a..b, u ^ (-2 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := ha.trans_le hu.1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
      Real.rpow_natCast, one_div]
  rw [hpow, integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
    rcases Set.mem_uIcc.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith⟩)]
  norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring

private lemma integral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / u = Real.log b - Real.log a := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt Real.log (1 / u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    exact (Real.hasDerivAt_log (ha.trans_le hu.1).ne').congr_deriv (by rw [one_div])
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / u) (Set.uIcc a b) :=
    continuousOn_const.div continuousOn_id fun u hu ↦ by
      rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma sqrt_add_add_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h1 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have h2 : Real.sqrt ((a + b) + c) ≤ Real.sqrt (a + b) + Real.sqrt c := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (a + b) + Real.sqrt c)]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt hc, Real.sqrt_nonneg (a + b),
      Real.sqrt_nonneg c]
  linarith

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) this

private lemma log_log_three_ge : (1 / 24 : ℝ) ≤ Real.log (Real.log 3) := by
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := log_three_gt_one
  have hlog3_lt2 : Real.log 3 < 2 := by
    have h2 : (3 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) h2
  have h1 : 1 - Real.exp 1 / 3 ≤ Real.log (3 / Real.exp 1) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1))
    rwa [inv_div] at this
  have hlog3_sub : (1 / 12 : ℝ) ≤ Real.log 3 - 1 := by
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith [show Real.exp 1 / 3 ≤ 2.72 / 3 by linarith]
  have h2 : 1 - (Real.log 3)⁻¹ ≤ Real.log (Real.log 3) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h3 : (1 / 24 : ℝ) ≤ 1 - (Real.log 3)⁻¹ := by
    rw [show 1 - (Real.log 3)⁻¹ = (Real.log 3 - 1) / Real.log 3 by field_simp,
      le_div_iff₀ (by linarith)]
    linarith
  exact h3.trans h2

private lemma norm_sum_Icc_logMul_le {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) :
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤
      u * Real.log u := by
  calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          ‖f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊u⌋₊, Real.log u := Finset.sum_le_sum fun n hn ↦ by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1)]
        exact (mul_le_of_le_one_left (Real.log_nonneg hn1) (hf n)).trans
          (Real.log_le_log (by positivity) hnu)
    _ = (⌊u⌋₊ : ℝ) * Real.log u := by simp
    _ ≤ u * Real.log u :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hu)

private lemma measurable_sum_Icc_logMul (f : ArithmeticFunction ℂ) :
    Measurable (fun u : ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) :=
  (measurable_of_countable (fun N : ℕ ↦
    ∑ n ∈ Finset.Icc 1 N, f n * ((Real.log (n : ℝ) : ℝ) : ℂ))).comp
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)

private lemma integrableOn_norm_sum_Icc_logMul_div {f : ArithmeticFunction ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} :
    IntegrableOn
      (fun u : ℝ ↦
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ /
          (u ^ 2 * Real.log u))
      (Set.Ioc (Real.exp 1) x) volume := by
  have he1_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hdom : IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc (Real.exp 1) x) volume :=
    (continuousOn_const.div continuousOn_id fun u hu ↦
      ((Real.exp_pos 1).trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine hdom.mono'
    (((measurable_sum_Icc_logMul f).norm.div
      ((measurable_id.pow_const 2).mul Real.measurable_log))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
  have hu1 : 1 < u := he1_gt1.trans (Set.mem_Ioc.mp hu).1
  have hlog_pos : 0 < Real.log u := Real.log_pos hu1
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg u) hlog_pos.le))]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ /
        (u ^ 2 * Real.log u)
      ≤ (u * Real.log u) / (u ^ 2 * Real.log u) :=
        div_le_div_of_nonneg_right (norm_sum_Icc_logMul_le hf hu1.le) (by positivity)
    _ = 1 / u := by field_simp

end Helpers

/-! ### Section 1: Halász–Montgomery–Tenenbaum inequality (`[Ten, Cor. III.4.12]`) -/

section HalaszMontgomeryTenenbaum

private lemma integral_norm_sum_Icc_div_sq_le_logMul {f : ArithmeticFunction ℂ}
    (hf1 : f 1 = 1) (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} (hx : Real.exp 2 ≤ x) :
    ∫ u in Set.Ioc (1 : ℝ) x, ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n‖ / u ^ 2 ≤
      20 + 2 * ∫ u in Set.Ioc (Real.exp 2) x,
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ /
          (u ^ 2 * Real.log u) := by
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
  let S_log : ℝ → ℂ := fun u ↦
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  change ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 ≤
    20 + 2 * ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u)
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he2_gt1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have he2_gt2 : (2 : ℝ) < Real.exp 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have he2_lt8 : Real.exp 2 < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hS_norm_le : ∀ {u : ℝ}, 0 ≤ u → ‖S u‖ ≤ u := fun {u} hu ↦
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
      (by simpa using Nat.floor_le hu)
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hSlog_meas : Measurable S_log := measurable_sum_Icc_logMul f
  have hS_int : IntegrableOn (fun u : ℝ ↦ ‖S u‖ / u ^ 2) (Set.Ioc 1 x) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ x / u ^ 2) (Set.Ioc 1 x) volume :=
      (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦
        pow_ne_zero 2 (zero_lt_one.trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    refine hdom.mono' (hS_meas.norm.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg u))]
    exact div_le_div_of_nonneg_right ((hS_norm_le (by linarith [hu.1])).trans hu.2) (sq_nonneg u)
  have hSlog_int : IntegrableOn (fun u : ℝ ↦ ‖S_log u‖ / (u ^ 2 * Real.log u))
      (Set.Ioc (Real.exp 2) x) volume :=
    (integrableOn_norm_sum_Icc_logMul_div hf).mono_set
      (Set.Ioc_subset_Ioc_left (Real.exp_le_exp.mpr (by norm_num)))
  have hsplit_int : ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 =
      (∫ u in Set.Ioc (1 : ℝ) (Real.exp 2), ‖S u‖ / u ^ 2) +
        ∫ u in Set.Ioc (Real.exp 2) x, ‖S u‖ / u ^ 2 := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc he2_gt1.le hx,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hS_int.mono_set (Set.Ioc_subset_Ioc_right hx))
        (hS_int.mono_set (Set.Ioc_subset_Ioc_left he2_gt1.le))]
  have hlow_int : ∫ u in Set.Ioc (1 : ℝ) (Real.exp 2), ‖S u‖ / u ^ 2 ≤ 2 := by
    have h1u : IntegrableOn (fun u : ℝ ↦ 1 / u) (Set.Ioc (1 : ℝ) (Real.exp 2)) volume :=
      (continuousOn_const.div continuousOn_id fun u hu ↦
        (zero_lt_one.trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    calc ∫ u in Set.Ioc (1 : ℝ) (Real.exp 2), ‖S u‖ / u ^ 2
        ≤ ∫ u in Set.Ioc (1 : ℝ) (Real.exp 2), (1 : ℝ) / u := by
          refine MeasureTheory.setIntegral_mono_on
            (hS_int.mono_set (Set.Ioc_subset_Ioc_right hx)) h1u measurableSet_Ioc fun u hu ↦ ?_
          have hu_pos : 0 < u := zero_lt_one.trans hu.1
          calc ‖S u‖ / u ^ 2 ≤ u / u ^ 2 :=
                div_le_div_of_nonneg_right (hS_norm_le hu_pos.le) (sq_nonneg u)
            _ = 1 / u := by field_simp
      _ = 2 := by rw [integral_inv_Ioc zero_lt_one he2_gt1.le, Real.log_exp, Real.log_one, sub_zero]
  let g : ℝ → ℝ := fun t ↦ if 2 < t then ‖S_log t‖ / (t * (Real.log t) ^ 2) else 0
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; split_ifs with ht
    · exact div_nonneg (norm_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    · exact le_rfl
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi
      (hSlog_meas.norm.div (measurable_id.mul (Real.measurable_log.pow_const 2))) measurable_const
  have hg_le_two : ∀ {t : ℝ}, 2 < t → g t ≤ 2 := fun {t} ht ↦ by
    have ht1 : 1 ≤ t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_gt : (1 / 2 : ℝ) < Real.log t := hlog2_ge.trans (Real.log_lt_log two_pos ht)
    calc g t = ‖S_log t‖ / (t * (Real.log t) ^ 2) := by simp only [g, ht, ↓reduceIte]
      _ ≤ (t * Real.log t) / (t * (Real.log t) ^ 2) :=
          div_le_div_of_nonneg_right (norm_sum_Icc_logMul_le hf ht1) (by positivity)
      _ = 1 / Real.log t := by field_simp
      _ ≤ 2 := by rw [div_le_iff₀ hlog_pos]; linarith
  have hS_pt : ∀ u ∈ Set.Ioc (Real.exp 2) x,
      ‖S u‖ ≤ 1 + ‖S_log u‖ / Real.log u + ∫ t in Set.Ioc (2 : ℝ) u, g t := by
    intro u hu
    have hu_gt2 : 2 < u := he2_gt2.trans hu.1
    have hu_gt1 : 1 < u := by linarith
    have hIcc_ins : ∀ {N : ℕ}, 1 ≤ N → Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := fun hN ↦ by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hS_eq : S u = f 1 + ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n := by
      dsimp only [S]; rw [hIcc_ins (Nat.floor_pos.mpr hu_gt1.le), Finset.sum_insert (by simp)]
    have hSlog_eq : S_log u =
        ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      dsimp only [S_log]
      rw [hIcc_ins (Nat.floor_pos.mpr hu_gt1.le), Finset.sum_insert (by simp),
        Nat.cast_one, Real.log_one, Complex.ofReal_zero, mul_zero, zero_add]
    let term : ℕ → ℝ → ℂ := fun n t ↦ Set.indicator (Set.Ici (n : ℝ))
      (fun t ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ) /
        (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ)) t
    have hterm_int : ∀ n ∈ Finset.Icc 2 ⌊u⌋₊,
        IntegrableOn (term n) (Set.Ioc (2 : ℝ) u) volume := fun n hn ↦ by
      have hmeas : Measurable (term n) := Measurable.indicator
        (measurable_const.div (Complex.measurable_ofReal.comp
          (measurable_id.mul (Real.measurable_log.pow_const 2)))) measurableSet_Ici
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
          IntegrableOn (fun _ : ℝ ↦ Real.log (n : ℝ) / (2 * (Real.log 2) ^ 2))
            (Set.Ioc (2 : ℝ) u) volume).mono' hmeas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      have hlogt_ge : Real.log 2 < Real.log t := Real.log_lt_log two_pos ht.1
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast le_trans one_le_two (Finset.mem_Icc.mp hn).1)
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith [ht.1]) (sq_pos_of_pos (Real.log_pos (by linarith [ht.1])))
      by_cases hnt : (n : ℝ) ≤ t
      · simp only [term, Set.indicator_of_mem (Set.mem_Ici.mpr hnt), norm_div, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hlogn_nn, Real.norm_of_nonneg hden_pos.le]
        calc ‖f n‖ * Real.log (n : ℝ) / (t * (Real.log t) ^ 2)
            ≤ Real.log (n : ℝ) / (t * (Real.log t) ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_of_le_one_left hlogn_nn (hf n)) hden_pos.le
          _ ≤ Real.log (n : ℝ) / (2 * (Real.log 2) ^ 2) :=
              div_le_div_of_nonneg_left hlogn_nn (by positivity) (mul_le_mul ht.1.le
                (pow_le_pow_left₀ (Real.log_pos one_lt_two).le hlogt_ge.le 2)
                (by positivity) (by linarith [ht.1]))
      · simp only [term, Set.indicator_of_notMem (show t ∉ Set.Ici (n : ℝ) from hnt), norm_zero]
        exact div_nonneg hlogn_nn (by positivity)
    have hpart_n : ∀ n ∈ Finset.Icc 2 ⌊u⌋₊,
        f n = (f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) / ((Real.log u : ℝ) : ℂ) +
          ∫ t in Set.Ioc (2 : ℝ) u, term n t := fun n hn ↦ by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt1
      have hint_part : ∫ t in (n : ℝ)..u, (1 : ℝ) / (t * (Real.log t) ^ 2) =
          1 / Real.log (n : ℝ) - 1 / Real.log u := by
        have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) u,
            HasDerivAt (fun r : ℝ ↦ -(Real.log r)⁻¹) (1 / (t * (Real.log t) ^ 2)) t :=
          fun t ht ↦ by
            rw [Set.uIcc_of_le hnu] at ht; have ht1 : 1 < t := by linarith [ht.1]
            exact (((Real.hasDerivAt_log (zero_lt_one.trans ht1).ne').inv
              (Real.log_pos ht1).ne').neg).congr_deriv (by field_simp)
        have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (t * (Real.log t) ^ 2))
            (Set.uIcc (n : ℝ) u) := by
          refine continuousOn_const.div (continuousOn_id.mul (ContinuousOn.pow ?_ 2))
            fun t ht ↦ ?_
          · exact Real.continuousOn_log.mono fun t ht ↦ by
              rw [Set.uIcc_of_le hnu] at ht
              exact Set.mem_compl_singleton_iff.mpr (by linarith [ht.1] : (0 : ℝ) < t).ne'
          · rw [Set.uIcc_of_le hnu] at ht
            exact mul_ne_zero (by linarith [ht.1])
              (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        simp only [one_div]; ring
      have hint_ioc : ∫ t in Set.Ioc (2 : ℝ) u,
          Set.indicator (Set.Ici (n : ℝ)) (fun t ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) t =
          1 / Real.log (n : ℝ) - 1 / Real.log u := by
        have hae : Set.indicator (Set.Ici (n : ℝ))
              (fun t ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) =ᵐ[volume.restrict (Set.Ioc 2 u)]
            Set.indicator (Set.Ioi (n : ℝ)) (fun t ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) := by
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (by simp : volume ({(n : ℝ)} : Set ℝ) = 0))] with t ht
          by_cases heq : t = (n : ℝ)
          · exact False.elim (ht heq)
          · simp [Set.indicator, lt_iff_le_and_ne, Ne.symm heq]
        have hinter : Set.Ioc (2 : ℝ) u ∩ Set.Ioi (n : ℝ) = Set.Ioc (n : ℝ) u := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
          exact ⟨fun ⟨⟨_, htu⟩, hnt⟩ ↦ ⟨hnt, htu⟩,
            fun ⟨hnt, htu⟩ ↦ ⟨⟨hn2.trans_lt hnt, htu⟩, hnt⟩⟩
        rw [MeasureTheory.integral_congr_ae hae,
          MeasureTheory.setIntegral_indicator measurableSet_Ioi, hinter,
          ← intervalIntegral.integral_of_le hnu]
        exact hint_part
      have hterm_eq : ∀ t : ℝ, term n t = (f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
          ((Set.indicator (Set.Ici (n : ℝ))
            (fun t ↦ (1 : ℝ) / (t * (Real.log t) ^ 2)) t : ℝ) : ℂ) := fun t ↦ by
        by_cases hnt : (n : ℝ) ≤ t
        · simp only [term, Set.indicator_of_mem (Set.mem_Ici.mpr hnt), Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, mul_one_div]
        · simp [term, hnt]
      simp_rw [hterm_eq]
      rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, hint_ioc]
      have hlogn_c : ((Real.log (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogn_pos.ne'
      have hlogu_c : ((Real.log u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_u_pos.ne'
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
      field_simp; ring
    have hsum_id : ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n =
        S_log u / ((Real.log u : ℝ) : ℂ) +
          ∫ t in Set.Ioc (2 : ℝ) u, S_log t / (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ) := by
      calc ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n
          = ∑ n ∈ Finset.Icc 2 ⌊u⌋₊,
              ((f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) / ((Real.log u : ℝ) : ℂ) +
                ∫ t in Set.Ioc (2 : ℝ) u, term n t) := Finset.sum_congr rfl hpart_n
        _ = (∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)) /
              ((Real.log u : ℝ) : ℂ) +
              ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, ∫ t in Set.Ioc (2 : ℝ) u, term n t := by
            rw [Finset.sum_add_distrib, Finset.sum_div]
        _ = S_log u / ((Real.log u : ℝ) : ℂ) +
              ∫ t in Set.Ioc (2 : ℝ) u, ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, term n t := by
            rw [hSlog_eq, MeasureTheory.integral_finsetSum _ hterm_int]
        _ = S_log u / ((Real.log u : ℝ) : ℂ) +
              ∫ t in Set.Ioc (2 : ℝ) u,
                S_log t / (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ) := by
            congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            have hfl_le : ⌊t⌋₊ ≤ ⌊u⌋₊ := Nat.floor_mono ht.2
            have hfilter : ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, term n t =
                ∑ n ∈ (Finset.Icc 2 ⌊u⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ t),
                  f n * ((Real.log (n : ℝ) : ℝ) : ℂ) /
                    (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
              by_cases hnt : (n : ℝ) ≤ t <;> simp [term, hnt]
            have hsub_eq :
                (Finset.Icc 2 ⌊u⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ t) = Finset.Icc 2 ⌊t⌋₊ := by
              ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨fun ⟨⟨h2, _⟩, hnt⟩ ↦ ⟨h2, (Nat.le_floor_iff (by linarith [ht.1])).mpr hnt⟩,
                fun ⟨h2, hnt⟩ ↦ ⟨⟨h2, hnt.trans hfl_le⟩,
                  (Nat.le_floor_iff (by linarith [ht.1])).mp hnt⟩⟩
            rw [hfilter, hsub_eq, ← Finset.sum_div]
            congr 1; dsimp only [S_log]
            rw [hIcc_ins (Nat.floor_pos.mpr (by linarith [ht.1])), Finset.sum_insert (by simp),
              Nat.cast_one, Real.log_one, Complex.ofReal_zero, mul_zero, zero_add]
    have hlog_u_pos : 0 < Real.log u := Real.log_pos hu_gt1
    have hint_norm : ‖∫ t in Set.Ioc (2 : ℝ) u,
          S_log t / (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ)‖ ≤
        ∫ t in Set.Ioc (2 : ℝ) u, g t := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hpos : 0 ≤ t * (Real.log t) ^ 2 := mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos]
      simp only [g, ht.1, ↓reduceIte]
    calc ‖S u‖ ≤ ‖f 1‖ + ‖∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n‖ := by rw [hS_eq]; exact norm_add_le _ _
      _ ≤ 1 + (‖S_log u / ((Real.log u : ℝ) : ℂ)‖ +
            ‖∫ t in Set.Ioc (2 : ℝ) u,
              S_log t / (((t * (Real.log t) ^ 2 : ℝ) : ℝ) : ℂ)‖) := by
          rw [hf1, norm_one, hsum_id]; gcongr; exact norm_add_le _ _
      _ ≤ 1 + ‖S_log u‖ / Real.log u + ∫ t in Set.Ioc (2 : ℝ) u, g t := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlog_u_pos.le]; linarith
  let G : ℝ → ℝ := fun u ↦ ∫ t in Set.Ioc (2 : ℝ) u, g t
  have hg_int_on : ∀ {b : ℝ}, IntegrableOn g (Set.Ioc (2 : ℝ) b) volume := fun {b} ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioc (2 : ℝ) b) volume).mono'
      hg_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (hg_nn t)]; exact hg_le_two ht.1)
  have hG_mono : Monotone G := fun u₁ u₂ h12 ↦ by
    dsimp only [G]
    by_cases h2u2 : 2 < u₂
    · exact MeasureTheory.setIntegral_mono_set hg_int_on (.of_forall hg_nn)
        (.of_forall fun _ ht ↦ Set.Ioc_subset_Ioc_right h12 ht)
    · rw [Set.Ioc_eq_empty (by linarith : ¬ (2 < u₂)),
        Set.Ioc_eq_empty (by linarith : ¬ (2 < u₁))]
  have hG_int : IntegrableOn (fun u : ℝ ↦ G u / u ^ 2) (Set.Ioc (Real.exp 2) x) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ 2 * x) (Set.Ioc (Real.exp 2) x) volume).mono'
      (hG_mono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hGu_nn : 0 ≤ G u := MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _
    have hGu_le : G u ≤ 2 * u := calc
      G u ≤ ∫ _ in Set.Ioc (2 : ℝ) u, (2 : ℝ) :=
            MeasureTheory.setIntegral_mono_on hg_int_on
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun t ht ↦ hg_le_two ht.1
      _ = 2 * (u - 2) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (by linarith [he2_gt2.trans hu.1])]; ring
      _ ≤ 2 * u := by linarith
    rw [Real.norm_of_nonneg (div_nonneg hGu_nn (sq_nonneg u))]
    have hu_ge1 : 1 ≤ u ^ 2 := by nlinarith [he2_gt1.trans hu.1]
    calc G u / u ^ 2 ≤ (2 * u) / 1 :=
        div_le_div₀ (by linarith [he2_gt2.trans hu.1]) hGu_le zero_lt_one hu_ge1
      _ ≤ 2 * x := by linarith [hu.2]
  have h1u2_int : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Set.Ioc (Real.exp 2) x) volume :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦
      pow_ne_zero 2 ((Real.exp_pos 2).trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have h1u2_le : ∫ u in Set.Ioc (Real.exp 2) x, (1 : ℝ) / u ^ 2 ≤ 1 := by
    rw [integral_inv_sq_Ioc (Real.exp_pos 2) hx]
    have h1 : (1 : ℝ) / Real.exp 2 ≤ 1 := by rw [div_le_one (Real.exp_pos 2)]; exact he2_gt1.le
    have hx0 : (0 : ℝ) ≤ 1 / x := div_nonneg zero_le_one (by linarith [Real.exp_pos 2])
    linarith
  have hdouble : ∫ u in Set.Ioc (Real.exp 2) x, G u / u ^ 2 ≤
      16 + (1 / 2) * ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u) := by
    set μ := volume.restrict (Set.Ioc (Real.exp 2) x)
    set ν := volume.restrict (Set.Ioc (2 : ℝ) x)
    let F : ℝ → ℝ → ℝ≥0∞ := fun u t ↦ if t ≤ u then ENNReal.ofReal (g t / u ^ 2) else 0
    have hF_meas : Measurable (Function.uncurry F) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (ENNReal.continuous_ofReal.measurable.comp
          ((hg_meas.comp measurable_snd).div (measurable_fst.pow_const 2)))
        measurable_const
    have hLHS_eq : ENNReal.ofReal (∫ u in Set.Ioc (Real.exp 2) x, G u / u ^ 2) =
        ∫⁻ u, ∫⁻ t, F u t ∂ν ∂μ := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hG_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦
          div_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hg_nn _)
            (sq_nonneg u))]
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hGu_eq : G u / u ^ 2 =
          ∫ t in Set.Ioc (2 : ℝ) x, (if t ≤ u then g t / u ^ 2 else 0) := by
        have hsub : Set.Ioc (2 : ℝ) u = Set.Ioc (2 : ℝ) x ∩ Set.Iic u := by
          ext t; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
          exact ⟨fun ⟨h2, htu⟩ ↦ ⟨⟨h2, htu.trans hu.2⟩, htu⟩, fun ⟨⟨h2, _⟩, htu⟩ ↦ ⟨h2, htu⟩⟩
        dsimp only [G]
        rw [← MeasureTheory.integral_div, hsub,
          ← MeasureTheory.setIntegral_indicator (measurableSet_Iic : MeasurableSet (Set.Iic u))]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        by_cases htu : t ≤ u <;> simp [Set.indicator, htu]
      dsimp only
      rw [hGu_eq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal _ _]
      · refine lintegral_congr fun t ↦ ?_
        by_cases htu : t ≤ u <;> simp [F, htu]
      · exact IntegrableOn.congr_fun
          ((hg_int_on.div_const (u ^ 2)).indicator (measurableSet_Iic : MeasurableSet (Set.Iic u)))
          (fun t _ ↦ by by_cases htu : t ≤ u <;> simp [Set.indicator, htu]) measurableSet_Ioc
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ by
          by_cases htu : t ≤ u <;> simp [htu, div_nonneg (hg_nn t) (sq_nonneg u)]
    have hswap : ∫⁻ u, ∫⁻ t, F u t ∂ν ∂μ = ∫⁻ t, ∫⁻ u, F u t ∂μ ∂ν :=
      MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable
    have hinner : ∫⁻ t, ∫⁻ u, F u t ∂μ ∂ν ≤
        ENNReal.ofReal 16 +
          ENNReal.ofReal ((1 / 2) * ∫ u in Set.Ioc (Real.exp 2) x,
            ‖S_log u‖ / (u ^ 2 * Real.log u)) := by
      have hν_eq : ν = volume.restrict (Set.Ioc (2 : ℝ) (Real.exp 2)) +
          volume.restrict (Set.Ioc (Real.exp 2) x) := by
        dsimp only [ν]
        rw [← Set.Ioc_union_Ioc_eq_Ioc he2_gt2.le hx, MeasureTheory.Measure.restrict_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      rw [hν_eq, MeasureTheory.lintegral_add_measure]
      refine add_le_add ?_ ?_
      · calc ∫⁻ t in Set.Ioc (2 : ℝ) (Real.exp 2), ∫⁻ u, F u t ∂μ
            ≤ ∫⁻ t in Set.Ioc (2 : ℝ) (Real.exp 2), ∫⁻ u in Set.Ioc (Real.exp 2) x,
                ENNReal.ofReal (2 / u ^ 2) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ ?_)
              by_cases htu : t ≤ u
              · simp only [F, htu, ↓reduceIte]
                exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hg_le_two ht.1)
                  (sq_nonneg u))
              · simp [F, htu]
          _ = ∫⁻ _ in Set.Ioc (2 : ℝ) (Real.exp 2),
                ENNReal.ofReal (2 * ∫ u in Set.Ioc (Real.exp 2) x, (1 : ℝ) / u ^ 2) := by
              congr 1; ext t
              simp_rw [show ∀ u : ℝ, (2 : ℝ) / u ^ 2 = 2 * (1 / u ^ 2) by intro u; ring]
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (h1u2_int.const_mul 2)
                (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by positivity),
                MeasureTheory.integral_const_mul]
          _ ≤ ∫⁻ _ in Set.Ioc (2 : ℝ) (Real.exp 2), ENNReal.ofReal 2 :=
              lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal 2 * volume (Set.Ioc (2 : ℝ) (Real.exp 2)) :=
              MeasureTheory.setLIntegral_const _ _
          _ ≤ ENNReal.ofReal 16 := by
              rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      · calc ∫⁻ t in Set.Ioc (Real.exp 2) x, ∫⁻ u, F u t ∂μ
            ≤ ∫⁻ t in Set.Ioc (Real.exp 2) x, ENNReal.ofReal (g t * (1 / t)) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
              have ht_pos : 0 < t := (Real.exp_pos 2).trans ht.1
              have hle_u : ∫⁻ u, F u t ∂μ ≤
                  ∫⁻ u in Set.Ioc t x, ENNReal.ofReal (g t / u ^ 2) := by
                have hF_ae : (fun u ↦ F u t) ≤ᵐ[μ]
                    Set.indicator (Set.Ioc t x) (fun u ↦ ENNReal.ofReal (g t / u ^ 2)) := by
                  dsimp only [μ]
                  filter_upwards [ae_restrict_mem measurableSet_Ioc,
                    ae_restrict_of_ae (compl_mem_ae_iff.mpr
                      (by simp : volume ({t} : Set ℝ) = 0))] with u hu hne
                  by_cases htu : t ≤ u
                  · simp only [F, htu, ↓reduceIte, Set.indicator_of_mem
                      (show u ∈ Set.Ioc t x from ⟨lt_of_le_of_ne htu (Ne.symm hne), hu.2⟩), le_rfl]
                  · simp [F, htu]
                have h2 : ∫⁻ u, Set.indicator (Set.Ioc t x)
                    (fun u ↦ ENNReal.ofReal (g t / u ^ 2)) u ∂μ ≤
                    ∫⁻ u, Set.indicator (Set.Ioc t x)
                      (fun u ↦ ENNReal.ofReal (g t / u ^ 2)) u ∂volume :=
                  MeasureTheory.lintegral_mono' MeasureTheory.Measure.restrict_le_self le_rfl
                conv_rhs at h2 => rw [MeasureTheory.lintegral_indicator measurableSet_Ioc]
                exact (lintegral_mono_ae hF_ae).trans h2
              have htx_int : IntegrableOn (fun u : ℝ ↦ g t / u ^ 2) (Set.Ioc t x) volume :=
                (continuousOn_const.div (continuousOn_id.pow 2) fun u hu ↦ pow_ne_zero 2
                  (ht_pos.trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self
              have htx_eq : ∫⁻ u in Set.Ioc t x, ENNReal.ofReal (g t / u ^ 2) =
                  ENNReal.ofReal (g t * ∫ u in Set.Ioc t x, (1 : ℝ) / u ^ 2) := by
                rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal htx_int
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
                    div_nonneg (hg_nn t) (sq_nonneg _))]
                congr 1
                simp_rw [show ∀ u : ℝ, g t / u ^ 2 = g t * (1 / u ^ 2) by intro u; ring]
                exact MeasureTheory.integral_const_mul _ _
              have hint_t : ∫ u in Set.Ioc t x, (1 : ℝ) / u ^ 2 ≤ 1 / t := by
                rw [integral_inv_sq_Ioc ht_pos ht.2]
                have hx0 : (0 : ℝ) ≤ 1 / x := div_nonneg zero_le_one (by linarith [Real.exp_pos 2])
                linarith
              exact hle_u.trans (htx_eq.le.trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left hint_t (hg_nn t))))
            _ ≤ ∫⁻ t in Set.Ioc (Real.exp 2) x,
                  ENNReal.ofReal ((1 / 2) * (‖S_log t‖ / (t ^ 2 * Real.log t))) := by
              refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
              refine ENNReal.ofReal_le_ofReal ?_
              have ht_pos : 0 < t := (Real.exp_pos 2).trans ht.1
              have hlogt_gt2 : 2 < Real.log t := by
                rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) ht.1
              have heq_t : g t * (1 / t) = ‖S_log t‖ / (t ^ 2 * Real.log t) / Real.log t := by
                simp only [g, he2_gt2.trans ht.1, ↓reduceIte]; ring
              have hq_nn : 0 ≤ ‖S_log t‖ / (t ^ 2 * Real.log t) :=
                div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg t) (by linarith))
              rw [heq_t, div_le_iff₀ (by linarith)]
              have hmul : ‖S_log t‖ / (t ^ 2 * Real.log t) * 2 ≤
                  ‖S_log t‖ / (t ^ 2 * Real.log t) * Real.log t :=
                mul_le_mul_of_nonneg_left hlogt_gt2.le hq_nn
              linarith
            _ = ENNReal.ofReal ((1 / 2) * ∫ t in Set.Ioc (Real.exp 2) x,
                  ‖S_log t‖ / (t ^ 2 * Real.log t)) := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                (hSlog_int.const_mul (1 / 2))
                (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
                  mul_nonneg (by norm_num) (div_nonneg (norm_nonneg _)
                    (mul_nonneg (sq_nonneg u) (Real.log_nonneg (he2_gt1.le.trans hu.1.le))))),
                MeasureTheory.integral_const_mul]
    have hint_nn : 0 ≤ ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg u)
          (Real.log_nonneg (he2_gt1.le.trans hu.1.le)))
    have hle_enn : ENNReal.ofReal (∫ u in Set.Ioc (Real.exp 2) x, G u / u ^ 2) ≤
        ENNReal.ofReal (16 + (1 / 2) * ∫ u in Set.Ioc (Real.exp 2) x,
          ‖S_log u‖ / (u ^ 2 * Real.log u)) := by
      rw [hLHS_eq, hswap]; refine hinner.trans_eq ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hrhs_int : IntegrableOn (fun u : ℝ ↦
      1 / u ^ 2 + ‖S_log u‖ / (u ^ 2 * Real.log u) + G u / u ^ 2)
      (Set.Ioc (Real.exp 2) x) volume := (h1u2_int.add hSlog_int).add hG_int
  have hhigh_int : ∫ u in Set.Ioc (Real.exp 2) x, ‖S u‖ / u ^ 2 ≤
      17 + (3 / 2) * ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u) := by
    have hmono : ∫ u in Set.Ioc (Real.exp 2) x, ‖S u‖ / u ^ 2 ≤
        ∫ u in Set.Ioc (Real.exp 2) x,
          (1 / u ^ 2 + ‖S_log u‖ / (u ^ 2 * Real.log u) + G u / u ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on
        (hS_int.mono_set (Set.Ioc_subset_Ioc_left he2_gt1.le)) hrhs_int measurableSet_Ioc
        fun u hu ↦ ?_
      calc ‖S u‖ / u ^ 2 ≤ (1 + ‖S_log u‖ / Real.log u + G u) / u ^ 2 :=
            div_le_div_of_nonneg_right (hS_pt u hu) (sq_nonneg u)
        _ = 1 / u ^ 2 + ‖S_log u‖ / (u ^ 2 * Real.log u) + G u / u ^ 2 := by ring
    have hadd1 := MeasureTheory.integral_add (h1u2_int.add hSlog_int) hG_int
    have hadd2 := MeasureTheory.integral_add h1u2_int hSlog_int
    dsimp only [Pi.add_apply] at hadd1 hadd2; linarith
  have hint_nn : 0 ≤ ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg u)
        (Real.log_nonneg (he2_gt1.le.trans hu.1.le)))
  linarith [hsplit_int, hlow_int, hhigh_int]

private lemma hmt_shell_bound {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x T t₀ V C_0 C_F : ℝ} (hx : 3 ≤ x) (hT : 1 ≤ T) (hC0 : 0 < C_0)
    (hV2 : 2 ≤ V)
    (hL0 : ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
      ‖LSeries (fun n ↦ f n) ((1 + 1 / Real.log v : ℝ) + Complex.I * (t : ℂ))‖ ≤
        C_0 * Real.log v * Real.exp (-distanceSq f (archTwist t) v))
    (hfejer : ∀ t ∈ Set.Icc (-(T / 2)) (T / 2),
      distanceSq f (archTwist t₀) x - Real.log (Real.log x / V) - C_F ≤
        distanceSq f (archTwist t) (Real.exp V)) :
    let L := Real.log x
    let M := distanceSq f (archTwist t₀) x
    let C_shell := 6 * C_0 * Real.exp (C_F + 2)
    ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V),
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ /
          (u ^ 2 * Real.log u) ≤
      C_shell * L * Real.exp (-M) + 128 * Real.exp 2 * (1 / Real.sqrt V) +
        100 * Real.exp 2 / (T / 2) * V := by
  intro L M C_shell
  let S_log : ℝ → ℂ := fun u ↦
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  change ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖S_log u‖ / (u ^ 2 * Real.log u) ≤ _
  have hL_pos : 0 < L :=
    zero_lt_one.trans (log_three_gt_one.trans_le (Real.log_le_log (by norm_num) hx))
  have hV_pos : 0 < V := by linarith
  set U : ℝ := T / 2
  have hU_ge : 1 / 2 ≤ U := by dsimp only [U]; linarith
  have hU_pos : 0 < U := by linarith
  set Mv : ℝ := M - Real.log (L / V) - C_F
  have hmv_int := integral_norm_sum_logMul_div_sq_le hf_cm hf hC0 hL0 hV2 hU_ge hfejer
  have hshell_int : IntegrableOn (fun u : ℝ ↦ ‖S_log u‖ / (u ^ 2 * Real.log u))
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume :=
    (integrableOn_norm_sum_Icc_logMul_div hf).mono_set
      (Set.Ioc_subset_Ioc_left (Real.exp_le_exp.mpr (by linarith)))
  have hmv_dom : IntegrableOn (fun u : ℝ ↦ ‖S_log u‖ / u ^ 2)
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ Real.exp V * V)
          (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume).mono'
      ((measurable_sum_Icc_logMul f).norm.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    have hu_ge1 : 1 ≤ u := (Real.one_lt_exp_iff.mpr (by linarith : 0 < V / 2)).le.trans hu.1.le
    have hu2_ge1 : 1 ≤ u ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg u))]
    calc ‖S_log u‖ / u ^ 2 ≤ (u * Real.log u) / u ^ 2 :=
          div_le_div_of_nonneg_right (norm_sum_Icc_logMul_le hf hu_ge1) (sq_nonneg u)
      _ ≤ (u * Real.log u) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) (Real.log_nonneg hu_ge1))
            zero_lt_one hu2_ge1
      _ ≤ Real.exp V * V := by
          rw [div_one]; exact mul_le_mul hu.2
            ((Real.log_le_log (by linarith) hu.2).trans_eq (Real.log_exp V))
            (Real.log_nonneg hu_ge1) (Real.exp_pos V).le
  have hlog_mono : ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V),
        ‖S_log u‖ / (u ^ 2 * Real.log u) ≤
      (2 / V) * ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖S_log u‖ / u ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hshell_int (hmv_dom.const_mul _)
      measurableSet_Ioc fun u hu ↦ ?_
    have hlog_gt : V / 2 < Real.log u := by
      rw [← Real.log_exp (V / 2)]; exact Real.log_lt_log (Real.exp_pos _) hu.1
    have h1 : 1 / Real.log u ≤ 2 / V := by rw [div_le_div_iff₀ (by linarith) hV_pos]; linarith
    calc ‖S_log u‖ / (u ^ 2 * Real.log u) = (1 / Real.log u) * (‖S_log u‖ / u ^ 2) := by ring
      _ ≤ (2 / V) * (‖S_log u‖ / u ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (norm_nonneg _) (sq_nonneg u))
  have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_split : Real.sqrt ((36 * Real.pi * C_0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
        2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi)) ≤
      3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * Real.exp (-Mv) +
        32 * Real.sqrt 2 / Real.sqrt U + 64 * V * Real.sqrt V / U := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3pi : 3 < Real.pi := Real.pi_gt_three
    have hA : 36 * Real.pi * C_0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) / (2 * Real.pi) =
        (3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * Real.exp (-Mv)) ^ 2 := by
      have hV3 : V ^ 3 = V ^ 2 * (Real.sqrt V) ^ 2 := by rw [Real.sq_sqrt hV_pos.le]; ring
      have hexp2 : Real.exp (-2 * Mv) = (Real.exp (-Mv)) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hV3, hexp2]; field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hB : 2048 / U / (2 * Real.pi) ≤ (32 * Real.sqrt 2 / Real.sqrt U) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hU_pos.le,
        div_div, div_le_div_iff₀ (by positivity) hU_pos]
      nlinarith [show (0 : ℝ) < 2048 * U by positivity]
    have hC : 8000 * V ^ 3 / U ^ 2 / (2 * Real.pi) ≤ (64 * V * Real.sqrt V / U) ^ 2 := by
      have hR : (64 * V * Real.sqrt V / U) ^ 2 = 4096 * V ^ 3 / U ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hV_pos.le]; ring
      rw [hR, div_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hU_pos)]
      nlinarith [show 0 ≤ V ^ 3 * U ^ 2 by positivity]
    rw [add_div, add_div]
    refine (sqrt_add_add_le (by positivity) (by positivity) (by positivity)).trans ?_
    have h1 : Real.sqrt (36 * Real.pi * C_0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) / (2 * Real.pi)) =
        3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * Real.exp (-Mv) := by
      rw [hA, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (2048 / U / (2 * Real.pi)) ≤ 32 * Real.sqrt 2 / Real.sqrt U :=
      (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
    have h3 : Real.sqrt (8000 * V ^ 3 / U ^ 2 / (2 * Real.pi)) ≤ 64 * V * Real.sqrt V / U :=
      (Real.sqrt_le_sqrt hC).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have hpre_eq : (2 / V) * (Real.exp 2 * Real.sqrt (V / 2)) =
      Real.sqrt 2 * Real.exp 2 / Real.sqrt V := by
    have hV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [Real.sqrt_div hV_pos.le]
    have h1 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt two_pos.le).symm
    have h2 : V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV_pos.le).symm
    calc (2 / V) * (Real.exp 2 * (Real.sqrt V / Real.sqrt 2))
        = (Real.sqrt 2 ^ 2 / Real.sqrt V ^ 2) * (Real.exp 2 * (Real.sqrt V / Real.sqrt 2)) := by
          rw [← h1, ← h2]
      _ = Real.sqrt 2 * Real.exp 2 / Real.sqrt V := by field_simp
  have hexp_Mv : Real.exp (-Mv) = Real.exp C_F * (L / V) * Real.exp (-M) := by
    dsimp only [Mv]
    rw [show -(M - Real.log (L / V) - C_F) = C_F + Real.log (L / V) + -M by ring,
      Real.exp_add, Real.exp_add, Real.exp_log (div_pos hL_pos hV_pos)]
  have hV_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
  have hterm1 : (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) *
        (3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * Real.exp (-Mv)) =
      C_shell * L * Real.exp (-M) := by
    rw [hexp_Mv]
    calc (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) *
          (3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * (Real.exp C_F * (L / V) * Real.exp (-M)))
        = 3 * (Real.sqrt 2) ^ 2 * C_0 * (Real.exp C_F * Real.exp 2) *
            (V * (L / V)) * Real.exp (-M) := by field_simp
      _ = 6 * C_0 * Real.exp (C_F + 2) * L * Real.exp (-M) := by
          rw [Real.sq_sqrt (by norm_num), ← Real.exp_add, mul_div_cancel₀ L hV_pos.ne']; ring
  have hterm2 : (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) * (32 * Real.sqrt 2 / Real.sqrt U) ≤
      128 * Real.exp 2 * (1 / Real.sqrt V) := by
    have h1 : 1 / Real.sqrt U ≤ Real.sqrt 2 := by
      rw [one_div, inv_le_comm₀ (Real.sqrt_pos.mpr hU_pos) (Real.sqrt_pos.mpr two_pos),
        ← Real.sqrt_inv, ← one_div]
      exact Real.sqrt_le_sqrt hU_ge
    calc (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) * (32 * Real.sqrt 2 / Real.sqrt U)
        = 32 * (Real.sqrt 2) ^ 2 * Real.exp 2 * (1 / Real.sqrt V) * (1 / Real.sqrt U) := by ring
      _ ≤ 64 * Real.exp 2 * (1 / Real.sqrt V) * Real.sqrt 2 := by
          rw [Real.sq_sqrt (by norm_num)]; gcongr; linarith
      _ ≤ 64 * Real.exp 2 * (1 / Real.sqrt V) * 2 := by
          gcongr; rw [Real.sqrt_le_iff]; norm_num
      _ = 128 * Real.exp 2 * (1 / Real.sqrt V) := by ring
  have hterm3 : (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) * (64 * V * Real.sqrt V / U) ≤
      100 * Real.exp 2 / U * V := by
    have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) * (64 * V * Real.sqrt V / U)
        = 64 * Real.sqrt 2 * Real.exp 2 / U * V := by field_simp
      _ ≤ 64 * (3 / 2) * Real.exp 2 / U * V := by gcongr
      _ = 96 * (Real.exp 2 / U * V) := by ring
      _ ≤ 100 * (Real.exp 2 / U * V) := by gcongr; norm_num
      _ = 100 * Real.exp 2 / U * V := by ring
  have hprod_le : (2 / V) * (Real.exp 2 * Real.sqrt (V / 2) *
        Real.sqrt ((36 * Real.pi * C_0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
          2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi))) ≤
      C_shell * L * Real.exp (-M) + 128 * Real.exp 2 * (1 / Real.sqrt V) +
        100 * Real.exp 2 / U * V := by
    rw [← mul_assoc, hpre_eq]
    calc (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) *
          Real.sqrt ((36 * Real.pi * C_0 ^ 2 * V ^ 3 * Real.exp (-2 * Mv) +
            2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi))
        ≤ (Real.sqrt 2 * Real.exp 2 / Real.sqrt V) *
            (3 * Real.sqrt 2 * C_0 * V * Real.sqrt V * Real.exp (-Mv) +
              32 * Real.sqrt 2 / Real.sqrt U + 64 * V * Real.sqrt V / U) := by gcongr
      _ ≤ _ := by rw [mul_add, mul_add]; exact add_le_add (add_le_add hterm1.le hterm2) hterm3
  exact hlog_mono.trans ((mul_le_mul_of_nonneg_left hmv_int (by positivity)).trans hprod_le)

private lemma hmt_dyadic_high_bound {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x T t₀ V_star C_0 C_F : ℝ} (hx : 3 ≤ x) (hT : 1 ≤ T)
    (hC0 : 0 < C_0) (hL4 : 4 < Real.log x) (hVs2 : 2 ≤ V_star) (hVsL : V_star ≤ Real.log x)
    (hVs_exp : Real.log x * Real.exp (-distanceSq f (archTwist t₀) x) ≤ V_star)
    (hL0 : ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
      ‖LSeries (fun n ↦ f n) ((1 + 1 / Real.log v : ℝ) + Complex.I * (t : ℂ))‖ ≤
        C_0 * Real.log v * Real.exp (-distanceSq f (archTwist t) v))
    (hfejer : ∀ {v : ℝ}, 2 ≤ v → v ≤ Real.log x → ∀ t ∈ Set.Icc (-(T / 2)) (T / 2),
      distanceSq f (archTwist t₀) x - Real.log (Real.log x / v) - C_F ≤
        distanceSq f (archTwist t) (Real.exp v)) :
    let L := Real.log x
    let M := distanceSq f (archTwist t₀) x
    let C_shell := 6 * C_0 * Real.exp (C_F + 2)
    let C_mid := 384 * Real.exp 2
    let C_err := 400 * Real.exp 2
    (1 / L) * ∫ u in Set.Ioc (Real.exp V_star) x,
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ /
          (u ^ 2 * Real.log u) ≤
      2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T := by
  intro L M C_shell C_mid C_err
  let S_log : ℝ → ℂ := fun u ↦
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  change (1 / L) * ∫ u in Set.Ioc (Real.exp V_star) x, ‖S_log u‖ / (u ^ 2 * Real.log u) ≤ _
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  have hVs_pos : 0 < V_star := by linarith
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₀ p)
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) (h1.trans hL4)).le
  have hinvL_le : 1 / L ≤ Real.log L / L := div_le_div_of_nonneg_right hlogL_ge1 hL_pos.le
  set U : ℝ := T / 2
  have hU_pos : 0 < U := by dsimp only [U]; linarith
  by_cases hVeq : V_star = L
  · rw [hVeq, Real.exp_log hx_pos, Set.Ioc_self, MeasureTheory.setIntegral_empty, mul_zero]
    positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set K : ℕ := ⌊Real.log (L / V_star) / Real.log 2⌋₊ + 1
  let V : ℕ → ℝ := fun k ↦ L / (2 : ℝ) ^ k
  have hV_ge_star : ∀ k ∈ Finset.range K, V_star ≤ V k := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ Real.log (L / V_star) / Real.log 2 := by
      have hk' : k ≤ ⌊Real.log (L / V_star) / Real.log 2⌋₊ :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hnn : 0 ≤ Real.log (L / V_star) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div hVs_pos).mpr hVsL)) hlog2_pos.le
      exact (Nat.cast_le.mpr hk').trans (Nat.floor_le hnn)
    have hpow_le : (2 : ℝ) ^ k ≤ L / V_star := by
      have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hk_le)
      rwa [← Real.log_pow, Real.exp_log (pow_pos two_pos k),
        Real.exp_log (div_pos hL_pos hVs_pos)] at h1
    dsimp only [V]
    exact (le_div_iff₀ (pow_pos two_pos k)).mpr
      ((mul_le_mul_of_nonneg_left hpow_le hVs_pos.le).trans_eq (by field_simp))
  have hV_le_L : ∀ k : ℕ, V k ≤ L := fun k ↦ div_le_self hL_pos.le (one_le_pow₀ one_le_two)
  have hcov : Set.Ioc (Real.exp V_star) x ⊆
      ⋃ k ∈ Finset.range K, Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)) := fun u hu ↦ by
    have hlog_gt : V_star < Real.log u := by
      rw [← Real.log_exp V_star]; exact Real.log_lt_log (Real.exp_pos V_star) hu.1
    have hlog_le : Real.log u ≤ L := Real.log_le_log ((Real.exp_pos V_star).trans hu.1) hu.2
    have hlog_pos : 0 < Real.log u := hVs_pos.trans hlog_gt
    have hratio_ge1 : 1 ≤ L / Real.log u := (one_le_div hlog_pos).mpr hlog_le
    set j : ℕ := ⌊Real.log (L / Real.log u) / Real.log 2⌋₊
    have hj_lt : j < K := Nat.lt_succ_of_le <| Nat.floor_mono <|
      div_le_div_of_nonneg_right (Real.log_le_log (div_pos hL_pos hlog_pos)
        (div_le_div_of_nonneg_left hL_pos.le hVs_pos hlog_gt.le)) hlog2_pos.le
    have hlo_j : (2 : ℝ) ^ j ≤ L / Real.log u := by
      have h1 := (le_div_iff₀ hlog2_pos).mp
        (Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le))
      have h2 := Real.exp_le_exp.mpr h1
      rwa [← Real.log_pow, Real.exp_log (pow_pos two_pos j),
        Real.exp_log (div_pos hL_pos hlog_pos)] at h2
    have hhi_j : L / Real.log u < (2 : ℝ) ^ (j + 1) := by
      have h1 := (div_lt_iff₀ hlog2_pos).mp
        (Nat.lt_floor_add_one (Real.log (L / Real.log u) / Real.log 2))
      have h2 := Real.exp_lt_exp.mpr h1
      rw [show ((j : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (j + 1)) by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_one],
        Real.exp_log (div_pos hL_pos hlog_pos), Real.exp_log (pow_pos two_pos (j + 1))] at h2
      exact h2
    have hVk_hi : Real.log u ≤ V j :=
      (le_div_iff₀ (pow_pos two_pos j)).mpr
        ((mul_le_mul_of_nonneg_left hlo_j hlog_pos.le).trans_eq (by field_simp))
    have hVk_lo : V j / 2 < Real.log u := by
      dsimp only [V]
      rw [div_div, ← pow_succ, div_lt_iff₀ (pow_pos two_pos (j + 1)), mul_comm]
      exact (div_lt_iff₀ hlog_pos).mp hhi_j
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_, ?_⟩
    · simpa [Real.exp_log ((Real.exp_pos V_star).trans hu.1)] using Real.exp_lt_exp.mpr hVk_lo
    · simpa [Real.exp_log ((Real.exp_pos V_star).trans hu.1)] using Real.exp_le_exp.mpr hVk_hi
  have hK_le : (K : ℝ) ≤ 2 * (1 + M) := by
    have hLV_le : L / V_star ≤ Real.exp M := by
      rw [div_le_iff₀ hVs_pos]
      calc L = L * Real.exp (-M) * Real.exp M := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ V_star * Real.exp M := mul_le_mul_of_nonneg_right hVs_exp (Real.exp_pos M).le
        _ = Real.exp M * V_star := mul_comm _ _
    have hlogLV : Real.log (L / V_star) ≤ M := by
      simpa [Real.log_exp] using Real.log_le_log (div_pos hL_pos hVs_pos) hLV_le
    have hfl_le : (⌊Real.log (L / V_star) / Real.log 2⌋₊ : ℝ) ≤ M / Real.log 2 :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hVs_pos).mpr hVsL))
        hlog2_pos.le)).trans (div_le_div_of_nonneg_right hlogLV hlog2_pos.le)
    have hM2 : M / Real.log 2 ≤ 2 * M := by rw [div_le_iff₀ hlog2_pos]; nlinarith
    calc (K : ℝ) = (⌊Real.log (L / V_star) / Real.log 2⌋₊ : ℝ) + 1 := by
          dsimp only [K]; push_cast; rfl
      _ ≤ 2 * M + 1 := by linarith
      _ ≤ 2 * (1 + M) := by linarith
  have hsqrt_pow : ∀ k : ℕ, (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (by positivity)]
  have hsum_mid : (1 / L) * ∑ k ∈ Finset.range K, (1 / Real.sqrt (V k)) ≤ 3 / L := by
    have hrt2_gt : 4 / 3 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hgeom_rt2 : ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k ≤ 3 * (Real.sqrt 2) ^ K := by
      rw [geom_sum_eq (by linarith : Real.sqrt 2 ≠ 1)]
      have hnum : (Real.sqrt 2) ^ K - 1 ≤ (Real.sqrt 2) ^ K := by linarith
      calc ((Real.sqrt 2) ^ K - 1) / (Real.sqrt 2 - 1)
          ≤ (Real.sqrt 2) ^ K / (1 / 3) :=
            div_le_div₀ (pow_nonneg (Real.sqrt_nonneg _) K) hnum (by norm_num) (by linarith)
        _ = 3 * (Real.sqrt 2) ^ K := by ring
    have hpow_K : (Real.sqrt 2) ^ K ≤ Real.sqrt L := by
      have h2Km1 : (2 : ℝ) ^ (K - 1) ≤ L / 2 := by
        have hk_le : ((K - 1 : ℕ) : ℝ) ≤ Real.log (L / V_star) / Real.log 2 := by
          have : K - 1 = ⌊Real.log (L / V_star) / Real.log 2⌋₊ := by dsimp only [K]; omega
          rw [this]
          exact Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hVs_pos).mpr hVsL))
            hlog2_pos.le)
        have h1 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2_pos).mp hk_le)
        rw [← Real.log_pow, Real.exp_log (pow_pos two_pos _),
          Real.exp_log (div_pos hL_pos hVs_pos)] at h1
        exact h1.trans (div_le_div_of_nonneg_left hL_pos.le (by norm_num) hVs2)
      have hrt2_sq : (Real.sqrt 2) ^ K = Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (K - 1)) := by
        have hK_pos : 1 ≤ K := by dsimp only [K]; omega
        conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_add, pow_one, mul_comm]
        congr 1; exact hsqrt_pow (K - 1)
      rw [hrt2_sq, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hterm_eq :
        ∀ k : ℕ, 1 / Real.sqrt (V k) = (Real.sqrt 2) ^ k / Real.sqrt L := fun k ↦ by
      dsimp only [V]; rw [Real.sqrt_div hL_pos.le, ← hsqrt_pow k, one_div_div]
    simp_rw [hterm_eq]
    rw [← Finset.sum_div, one_div_mul_eq_div, div_div]
    calc (∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k) / (Real.sqrt L * L)
        ≤ (3 * Real.sqrt L) / (Real.sqrt L * L) := by gcongr; exact hgeom_rt2.trans (by gcongr)
      _ = 3 / L := by have : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'; field_simp
  have hsum_err : (1 / L) * ∑ k ∈ Finset.range K, V k ≤ 2 := by
    have hV_eq : ∀ k : ℕ, (1 / L) * V k = (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [V]; rw [one_div_pow]; field_simp
    rw [Finset.mul_sum]; simp_rw [hV_eq]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
      show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
  have hSlog_int1 := integrableOn_norm_sum_Icc_logMul_div hf (x := x)
  have hbi_le : ∀ (s : Finset ℕ) (g : ℝ → ℝ≥0∞),
      ∫⁻ u in ⋃ k ∈ s, Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)), g u ≤
        ∑ k ∈ s, ∫⁻ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)), g u := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
      exact (MeasureTheory.lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  have hSlog_nn_k : ∀ (k : ℕ) {u : ℝ},
      u ∈ Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)) →
      0 ≤ ‖S_log u‖ / (u ^ 2 * Real.log u) := fun k {u} hu ↦ by
    have hVk_pos : 0 < V k := div_pos hL_pos (pow_pos two_pos k)
    have hlog_nn : 0 ≤ Real.log u :=
      Real.log_nonneg ((Real.one_lt_exp_iff.mpr (by positivity : 0 < V k / 2)).le.trans hu.1.le)
    exact div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg u) hlog_nn)
  have hlint_cov : ∫ u in Set.Ioc (Real.exp V_star) x, ‖S_log u‖ / (u ^ 2 * Real.log u) ≤
      ∑ k ∈ Finset.range K,
        ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)),
          ‖S_log u‖ / (u ^ 2 * Real.log u) := by
    have h1 : ENNReal.ofReal
          (∫ u in Set.Ioc (Real.exp V_star) x, ‖S_log u‖ / (u ^ 2 * Real.log u)) ≤
        ENNReal.ofReal (∑ k ∈ Finset.range K,
          ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)),
            ‖S_log u‖ / (u ^ 2 * Real.log u)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hSlog_int1.mono_set (Set.Ioc_subset_Ioc_left (Real.exp_le_exp.mpr (by linarith))))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg
            ((Real.one_lt_exp_iff.mpr (by linarith : 0 < V_star)).le.trans hu.1.le)
          exact div_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg u) hlog_nn))]
      refine (MeasureTheory.lintegral_mono_set hcov).trans ((hbi_le _ _).trans_eq ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hSlog_nn_k k hu]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hVkL : V k ≤ L := hV_le_L k
      have hVk2 : 2 ≤ V k := hVs2.trans (hV_ge_star k hk)
      have hsub : Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)) ⊆ Set.Ioc (Real.exp 1) x :=
        Set.Ioc_subset_Ioc (Real.exp_le_exp.mpr (by linarith))
          ((Real.exp_le_exp.mpr hVkL).trans_eq (Real.exp_log hx_pos))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hSlog_int1.mono_set hsub)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hSlog_nn_k k hu)]
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ ↦
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hSlog_nn_k k hu)).mp h1
  have hsum_all :
      (1 / L) * ∑ k ∈ Finset.range K,
          (C_shell * L * Real.exp (-M) + 128 * Real.exp 2 * (1 / Real.sqrt (V k)) +
            100 * Real.exp 2 / U * V k) ≤
        2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [mul_add, mul_add]
    have hA : (1 / L) * ((K : ℝ) * (C_shell * L * Real.exp (-M))) ≤
        2 * C_shell * (1 + M) * Real.exp (-M) := by
      rw [show (1 / L) * ((K : ℝ) * (C_shell * L * Real.exp (-M))) =
        (K : ℝ) * (C_shell * Real.exp (-M)) by field_simp]
      exact (mul_le_mul_of_nonneg_right hK_le (by positivity)).trans_eq (by ring)
    have hB : (1 / L) * (128 * Real.exp 2 * ∑ k ∈ Finset.range K, 1 / Real.sqrt (V k)) ≤
        C_mid * (Real.log L / L) := by
      calc (1 / L) * (128 * Real.exp 2 * ∑ k ∈ Finset.range K, 1 / Real.sqrt (V k))
          = 128 * Real.exp 2 * ((1 / L) * ∑ k ∈ Finset.range K, 1 / Real.sqrt (V k)) := by ring
        _ ≤ 128 * Real.exp 2 * (3 / L) := by gcongr
        _ = C_mid * (1 / L) := by dsimp only [C_mid]; ring
        _ ≤ C_mid * (Real.log L / L) := by gcongr
    have hC : (1 / L) * (100 * Real.exp 2 / U * ∑ k ∈ Finset.range K, V k) ≤ C_err / T := by
      calc (1 / L) * (100 * Real.exp 2 / U * ∑ k ∈ Finset.range K, V k)
          = 100 * Real.exp 2 / U * ((1 / L) * ∑ k ∈ Finset.range K, V k) := by ring
        _ ≤ 100 * Real.exp 2 / U * 2 := by gcongr
        _ = C_err / T := by dsimp only [C_err, U]; field_simp; ring
    linarith
  calc (1 / L) * ∫ u in Set.Ioc (Real.exp V_star) x, ‖S_log u‖ / (u ^ 2 * Real.log u)
      ≤ (1 / L) * ∑ k ∈ Finset.range K,
          ∫ u in Set.Ioc (Real.exp (V k / 2)) (Real.exp (V k)),
            ‖S_log u‖ / (u ^ 2 * Real.log u) := by gcongr
    _ ≤ (1 / L) * ∑ k ∈ Finset.range K,
          (C_shell * L * Real.exp (-M) + 128 * Real.exp 2 * (1 / Real.sqrt (V k)) +
            100 * Real.exp 2 / U * V k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
        have hVk2 : 2 ≤ V k := hVs2.trans (hV_ge_star k hk)
        exact hmt_shell_bound hf_cm hf hx hT hC0 hVk2 hL0
          fun t ht ↦ hfejer hVk2 (hV_le_L k) t ht
    _ ≤ 2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T := hsum_all

/-- **Halász–Montgomery–Tenenbaum inequality**: there exists an absolute constant $C > 0$ such that
for every $1$-bounded completely multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$,
$x \ge 3$, $T \ge 1$, and minimizer $t_0 \in [-T, T]$ of $t \mapsto \mathbb{D}^2(f, n^{it}; x)$,
setting $M := \mathbb{D}^2(f, n^{it_0}; x)$,
$$\frac{\left\|\sum_{1 \le n \le x} f(n)\right\|}{x}
  \le C \left((1 + M) e^{-M} + \frac{1}{T} + \frac{\log\log x}{\log x}\right).$$ -/
theorem exists_halasz_montgomery_tenenbaum_of_isMinOn :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T t₀ : ℝ}, 3 ≤ x → 1 ≤ T →
      t₀ ∈ Set.Icc (-T) T →
      IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ →
        let M := distanceSq f (archTwist t₀) x
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x ≤
          C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C_A, hCA, havg⟩ := exists_norm_sum_Icc_le_integral_div_sq
  obtain ⟨C_F, hCF, hfejer⟩ := exists_distanceSq_exp_ge_sub_log_div
  obtain ⟨C_0, hC0, hL0⟩ := exists_norm_LSeries_le_log_mul_exp_neg_distanceSq
  let C_shell : ℝ := 6 * C_0 * Real.exp (C_F + 2)
  let C_mid : ℝ := 384 * Real.exp 2
  let C_err : ℝ := 400 * Real.exp 2
  let C_hi : ℝ := max (C_A * (2 + 4 * C_shell)) (max (C_A * 2 * C_err) (C_A * (25 + 2 * C_mid)))
  refine ⟨max 96 C_hi, by positivity, fun {f} hf_cm hf {x T t₀} hx hT ht₀ hmin ↦ ?_⟩
  intro M
  have hx_pos : 0 < x := by linarith
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; rw [distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₀ p)
  have hlogx_gt1 : 1 < Real.log x := log_three_gt_one.trans_le (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have hloglog_ge : 1 / 24 ≤ Real.log (Real.log x) :=
    log_log_three_ge.trans
      (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx))
  have hterm_nn :
      0 ≤ (1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x := by
    positivity
  let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
  have hS_triv : ‖S x‖ / x ≤ 1 := by
    have h1 : ‖S x‖ ≤ (⌊x⌋₊ : ℝ) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans_eq (by simp)
    exact (div_le_one hx_pos).mpr (h1.trans (Nat.floor_le hx_pos.le))
  by_cases hL4 : Real.log x ≤ 4
  · have hll_ge : 1 / 96 ≤ Real.log (Real.log x) / Real.log x := by
      rw [le_div_iff₀ hlogx_pos]; linarith
    have h96 : 1 ≤ 96 * (Real.log (Real.log x) / Real.log x) := by linarith
    calc ‖S x‖ / x ≤ 1 := hS_triv
      _ ≤ 96 * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) := by
          nlinarith [show 0 ≤ (1 + M) * Real.exp (-M) + 1 / T by positivity]
      _ ≤ max 96 C_hi *
            ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hterm_nn
  push Not at hL4
  set L : ℝ := Real.log x
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact (Real.log_lt_log (Real.exp_pos 1) (h1.trans hL4)).le
  have hinvL_le : 1 / L ≤ Real.log L / L := div_le_div_of_nonneg_right hlogL_ge1 hlogx_pos.le
  have hexp2_le_x : Real.exp 2 ≤ x :=
    (Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ L)).trans_eq (Real.exp_log hx_pos)
  let S_log : ℝ → ℂ := fun u ↦
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  have hS_avg := havg hf_cm hf hx
  have hS_log := integral_norm_sum_Icc_div_sq_le_logMul hf_cm.map_one hf hexp2_le_x
  set V_star : ℝ := max 2 (L * Real.exp (-M))
  have hV_star_ge2 : 2 ≤ V_star := le_max_left _ _
  have hV_star_le_L : V_star ≤ L := max_le (by linarith)
    (mul_le_of_le_one_right hlogx_pos.le (Real.exp_le_one_iff.mpr (by linarith)))
  have hexpVs_ge2 : Real.exp 2 ≤ Real.exp V_star := Real.exp_le_exp.mpr hV_star_ge2
  have hexpVs_le_x : Real.exp V_star ≤ x :=
    (Real.exp_le_exp.mpr hV_star_le_L).trans_eq (Real.exp_log hx_pos)
  have hSlog_int : IntegrableOn (fun u : ℝ ↦ ‖S_log u‖ / (u ^ 2 * Real.log u))
      (Set.Ioc (Real.exp 2) x) volume :=
    (integrableOn_norm_sum_Icc_logMul_div hf).mono_set
      (Set.Ioc_subset_Ioc_left (Real.exp_le_exp.mpr (by norm_num)))
  have hsplit_Slog : ∫ u in Set.Ioc (Real.exp 2) x, ‖S_log u‖ / (u ^ 2 * Real.log u) =
      (∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star), ‖S_log u‖ / (u ^ 2 * Real.log u)) +
        ∫ u in Set.Ioc (Real.exp V_star) x, ‖S_log u‖ / (u ^ 2 * Real.log u) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hexpVs_ge2 hexpVs_le_x,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hSlog_int.mono_set (Set.Ioc_subset_Ioc_right hexpVs_le_x))
        (hSlog_int.mono_set (Set.Ioc_subset_Ioc_left hexpVs_ge2))]
  have hlow_Slog :
      (1 / L) * ∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star),
          ‖S_log u‖ / (u ^ 2 * Real.log u) ≤
        Real.exp (-M) + 2 * (Real.log L / L) := by
    have he2_gt1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have h1u_int : IntegrableOn (fun u : ℝ ↦ 1 / u)
        (Set.Ioc (Real.exp 2) (Real.exp V_star)) volume :=
      (continuousOn_const.div continuousOn_id fun u hu ↦
        ((Real.exp_pos 2).trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_le : ∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star),
        ‖S_log u‖ / (u ^ 2 * Real.log u) ≤ V_star := by
      calc ∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star), ‖S_log u‖ / (u ^ 2 * Real.log u)
          ≤ ∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star), (1 : ℝ) / u := by
            refine MeasureTheory.setIntegral_mono_on
              (hSlog_int.mono_set (Set.Ioc_subset_Ioc_right hexpVs_le_x)) h1u_int
              measurableSet_Ioc fun u hu ↦ ?_
            have hu1 : 1 < u := he2_gt1.trans hu.1
            have hlog_pos : 0 < Real.log u := Real.log_pos hu1
            calc ‖S_log u‖ / (u ^ 2 * Real.log u)
                ≤ (u * Real.log u) / (u ^ 2 * Real.log u) :=
                  div_le_div_of_nonneg_right (norm_sum_Icc_logMul_le hf hu1.le)
                    (mul_nonneg (sq_nonneg u) hlog_pos.le)
              _ = 1 / u := by field_simp
        _ = V_star - 2 := by
            rw [integral_inv_Ioc (Real.exp_pos 2) hexpVs_ge2, Real.log_exp, Real.log_exp]
        _ ≤ V_star := by linarith
    have hV_div : V_star / L ≤ Real.exp (-M) + 2 / L := by
      rw [div_le_iff₀ hlogx_pos]
      have h1 : 2 ≤ L * Real.exp (-M) + 2 := by
        linarith [mul_nonneg hlogx_pos.le (Real.exp_pos (-M)).le]
      calc V_star ≤ L * Real.exp (-M) + 2 := max_le h1 (by linarith)
        _ = (Real.exp (-M) + 2 / L) * L := by field_simp
    calc (1 / L) * ∫ u in Set.Ioc (Real.exp 2) (Real.exp V_star),
            ‖S_log u‖ / (u ^ 2 * Real.log u)
        ≤ V_star / L := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hint_le hlogx_pos.le
      _ ≤ Real.exp (-M) + 2 / L := hV_div
      _ ≤ Real.exp (-M) + 2 * (Real.log L / L) := by
            rw [show 2 / L = 2 * (1 / L) by ring]; gcongr
  have hhigh_Slog := hmt_dyadic_high_bound hf_cm hf hx hT hC0 hL4 hV_star_ge2 hV_star_le_L
    (le_max_right _ _) (fun {v} hv t ↦ by simpa using hL0 hf_cm.isMultiplicative hf hv t)
    (fun {v} hv2 hvL t ht ↦ hfejer (fun p _ ↦ hf p) hx hv2 hvL hT (abs_le.mpr ht)
      fun s hs ↦ hmin hs)
  have hdiv_S : (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) / L ≤
      20 * (Real.log L / L) + 2 * ((Real.exp (-M) + 2 * (Real.log L / L)) +
        (2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T)) := by
    have hstep : (1 / L) * ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2 ≤
        20 / L + 2 * ((1 / L) * ∫ u in Set.Ioc (Real.exp 2) x,
          ‖S_log u‖ / (u ^ 2 * Real.log u)) := by
      calc (1 / L) * ∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2
          ≤ (1 / L) * (20 + 2 * ∫ u in Set.Ioc (Real.exp 2) x,
              ‖S_log u‖ / (u ^ 2 * Real.log u)) := by gcongr
        _ = 20 / L + 2 * ((1 / L) * ∫ u in Set.Ioc (Real.exp 2) x,
              ‖S_log u‖ / (u ^ 2 * Real.log u)) := by ring
    rw [one_div_mul_eq_div, hsplit_Slog, mul_add] at hstep
    have h20L : 20 / L ≤ 20 * (Real.log L / L) := by
      rw [show 20 / L = 20 * (1 / L) by ring]; gcongr
    linarith [hstep, hlow_Slog, hhigh_Slog, h20L]
  have h2 : Real.exp (-M) ≤ (1 + M) * Real.exp (-M) :=
    le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have hCA_nonneg : 0 ≤ C_A := hCA.le
  have hcomb :
      C_A / L * (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) + C_A * Real.log L / L ≤
      C_hi * ((1 + M) * Real.exp (-M) + 1 / T + Real.log L / L) := by
    have hinner : (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) / L + Real.log L / L ≤
        (2 + 4 * C_shell) * ((1 + M) * Real.exp (-M)) +
          (2 * C_err) * (1 / T) + (25 + 2 * C_mid) * (Real.log L / L) := by
      calc (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) / L + Real.log L / L
          ≤ 20 * (Real.log L / L) + 2 * ((Real.exp (-M) + 2 * (Real.log L / L)) +
              (2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T)) +
              Real.log L / L := by gcongr
        _ ≤ 20 * (Real.log L / L) + 2 * (((1 + M) * Real.exp (-M) + 2 * (Real.log L / L)) +
              (2 * C_shell * (1 + M) * Real.exp (-M) + C_mid * (Real.log L / L) + C_err / T)) +
              Real.log L / L := by gcongr
        _ = (2 + 4 * C_shell) * ((1 + M) * Real.exp (-M)) +
              (2 * C_err) * (1 / T) + (25 + 2 * C_mid) * (Real.log L / L) := by ring
    calc C_A / L * (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) + C_A * Real.log L / L
        = C_A * ((∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) / L + Real.log L / L) := by ring
      _ ≤ C_A * ((2 + 4 * C_shell) * ((1 + M) * Real.exp (-M)) +
            (2 * C_err) * (1 / T) + (25 + 2 * C_mid) * (Real.log L / L)) :=
          mul_le_mul_of_nonneg_left hinner hCA_nonneg
      _ = (C_A * (2 + 4 * C_shell)) * ((1 + M) * Real.exp (-M)) +
            (C_A * 2 * C_err) * (1 / T) + (C_A * (25 + 2 * C_mid)) * (Real.log L / L) := by ring
      _ ≤ C_hi * ((1 + M) * Real.exp (-M)) + C_hi * (1 / T) + C_hi * (Real.log L / L) := by
          gcongr
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = C_hi * ((1 + M) * Real.exp (-M) + 1 / T + Real.log L / L) := by ring
  calc ‖S x‖ / x
      ≤ C_A / L * (∫ u in Set.Ioc (1 : ℝ) x, ‖S u‖ / u ^ 2) + C_A * Real.log L / L := hS_avg
    _ ≤ C_hi * ((1 + M) * Real.exp (-M) + 1 / T + Real.log L / L) := hcomb
    _ ≤ max 96 C_hi * ((1 + M) * Real.exp (-M) + 1 / T + Real.log L / L) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hterm_nn

/-- **Halász–Montgomery–Tenenbaum inequality** (existential minimizer): for every $1$-bounded
completely multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$, and $T \ge 1$,
there exists $t_0 \in [-T, T]$ minimizing $t \mapsto \mathbb{D}^2(f, n^{it}; x)$ on $[-T, T]$ and
satisfying the HMT bound. -/
theorem exists_halasz_montgomery_tenenbaum :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T : ℝ}, 3 ≤ x → 1 ≤ T →
        ∃ t₀ ∈ Set.Icc (-T) T,
          IsMinOn (fun t : ℝ ↦ distanceSq f (archTwist t) x) (Set.Icc (-T) T) t₀ ∧
          let M := distanceSq f (archTwist t₀) x
          ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x ≤
            C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C, hC, hHMT⟩ := exists_halasz_montgomery_tenenbaum_of_isMinOn
  refine ⟨C, hC, fun {f} hf_cm hf {x T} hx hT ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_distanceSq_archTwist f x (by linarith : 0 ≤ T)
  exact ⟨t₀, ht₀, hmin, hHMT hf_cm hf hx hT ht₀ hmin⟩

/-- **Halász–Montgomery–Tenenbaum inequality** (`sInf` form): for every $1$-bounded completely
multiplicative $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$, and $T \ge 1$, setting
$M := \inf_{|t| \le T} \mathbb{D}^2(f, n^{it}; x)$,
$$\frac{\left\|\sum_{1 \le n \le x} f(n)\right\|}{x}
  \le C \left((1 + M) e^{-M} + \frac{1}{T} + \frac{\log\log x}{\log x}\right).$$ -/
theorem exists_halasz_montgomery_tenenbaum_sInf :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x T : ℝ}, 3 ≤ x → 1 ≤ T →
        let M := sInf ((fun t : ℝ ↦ distanceSq f (archTwist t) x) '' Set.Icc (-T) T)
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ / x ≤
          C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) := by
  obtain ⟨C, hC, hHMT⟩ := exists_halasz_montgomery_tenenbaum
  refine ⟨C, hC, fun {f} hf_cm hf {x T} hx hT ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmin, hbound⟩ := hHMT hf_cm hf hx hT
  have hM_eq := sInf_distanceSq_archTwist_eq_of_isMinOn ht₀ hmin
  intro M
  dsimp only [M]
  rwa [hM_eq]

end HalaszMontgomeryTenenbaum

end Pretentious
