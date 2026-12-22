module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.Basic

import PaperLib.NumberTheory.SelbergDelange.HankelContour
import PaperLib.NumberTheory.SelbergDelange.KeyholeTransfer
import PaperLib.NumberTheory.SelbergDelange.RieszPerron
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Deriv

/-!
# Selberg–Delange Hankel Contour Transfer via Iterated Riesz Means

This module combines the exact $k$-fold Riesz–Perron vertical integral formula
(`PaperLib.NumberTheory.SelbergDelange.RieszPerron`), the keyhole-to-Hankel contour shift and
iterated monotone Tauberian differencing
(`PaperLib.NumberTheory.SelbergDelange.KeyholeTransfer`), and the Hankel singularity asymptotic
expansion (`PaperLib.NumberTheory.SelbergDelange.HankelContour`) to establish the quantitative
Selberg–Delange master theorem for bounded nonnegative arithmetic functions (following Tenenbaum,
*Introduction to Analytic and Probabilistic Number Theory*, Ch. II.5; Montgomery–Vaughan,
*Multiplicative Number Theory I*, Ch. 5; and Davenport, *Multiplicative Number Theory*).

## Main declarations

- `ArithmeticFunction.exists_abs_sum_Icc_sub_selbergDelange_le`: Selberg–Delange Hankel transfer
  theorem yielding $\sum_{1 \le n \le x} f(n) = \frac{\mathrm{Re}(H(1))}{\Gamma(\beta)} x
  (\log x)^{\beta - 1} + O(x (\log x)^{\beta - 2})$ for all $x \ge 2$.

## References

* Greg Martin, Chau Nguyen, *The least primary factor of the multiplicative group*,
  arXiv:2403.02548 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace ArithmeticFunction

/-! ### Private analytic and contour-estimate helpers -/

private noncomputable def rieszDenom (k : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range (k + 1), (s + (j : ℂ))

private lemma rieszDenom_ne_zero {k : ℕ} {s : ℂ} (hs : 0 < s.re) : rieszDenom k s ≠ 0 := by
  dsimp only [rieszDenom]
  refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
  have := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

private lemma rieszDenom_analyticOnNhd (k : ℕ) (S : Set ℂ) :
    AnalyticOnNhd ℂ (rieszDenom k) S := by
  have hfin : ∀ m : ℕ,
      AnalyticOnNhd ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range m, (s + (j : ℂ))) S := by
    intro m
    induction m with
    | zero => simpa using analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ)) (s := S)
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (analyticOnNhd_id.add analyticOnNhd_const)
  exact hfin (k + 1)

private lemma rieszDenom_differentiable (k : ℕ) : Differentiable ℂ (rieszDenom k) := by
  have hfin : ∀ m : ℕ, Differentiable ℂ (fun s : ℂ ↦ ∏ j ∈ Finset.range m, (s + (j : ℂ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (differentiable_id.add (differentiable_const _))
  exact hfin (k + 1)

private lemma rieszDenom_one (k : ℕ) : rieszDenom k 1 = ((k + 1).factorial : ℂ) := by
  dsimp only [rieszDenom]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) := by
  have hcomp : Integrable (fun t : ℝ ↦ (1 + (c⁻¹ * t) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')
  refine (hcomp.const_mul (c ^ 2)⁻¹).congr (Eventually.of_forall fun t ↦ ?_)
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

private lemma norm_sq_add_sq_le_norm_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)‖ := by
  rw [norm_mul]
  have h1 : ‖(c : ℂ) + t * Complex.I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have h2 : Real.sqrt (c ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * Complex.I + 1‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re, Complex.add_im,
      Complex.mul_im, zero_add, Complex.one_im]
    nlinarith
  calc c ^ 2 + t ^ 2
    _ = Real.sqrt (c ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2) :=
      (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ Real.sqrt (c ^ 2 + t ^ 2) * ‖(c : ℂ) + t * Complex.I + 1‖ :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = ‖(c : ℂ) + t * Complex.I‖ * ‖(c : ℂ) + t * Complex.I + 1‖ := by rw [h1]

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 1 ≤ g i) : 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma norm_rieszDenom_ge_sq_add_sq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    c ^ 2 + t ^ 2 ≤ ‖rieszDenom k ((c : ℂ) + t * Complex.I)‖ := by
  dsimp only [rieszDenom]
  have hk2 : 2 ≤ k + 1 := by omega
  have hsplit : ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ)) =
      (((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I + 1)) *
        ∏ j ∈ Finset.Ico 2 (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hk2]; simp [Finset.prod_range_succ]
  rw [hsplit, norm_mul, norm_prod]
  have hge1 : 1 ≤ ∏ j ∈ Finset.Ico 2 (k + 1), ‖((c : ℂ) + t * Complex.I) + (j : ℂ)‖ := by
    refine one_le_prod_real _ fun j hj ↦ ?_
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    exact (show (1 : ℝ) ≤ (((c : ℂ) + t * Complex.I) + (j : ℂ)).re by simp; linarith).trans
      (Complex.re_le_norm _)
  exact (norm_sq_add_sq_le_norm_mul hc t).trans
    (le_mul_of_one_le_right (norm_nonneg _) hge1)

private lemma LSeries_abs_le {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I)‖ ≤
      B * ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c) := by
  rw [LSeries]
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) := by
    refine (Real.summable_nat_rpow_inv.mpr hc).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : c ≠ 0)]
    · simp only [hn, ↓reduceIte, Real.rpow_neg (Nat.cast_nonneg n)]
  have hnorm_le : ∀ n : ℕ, ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖ ≤
      B * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) := fun n ↦ by
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      simp only [hn, ↓reduceIte, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hf n) (by positivity)
  have htsum : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le (hsum.mul_left B)
  calc ‖∑' n : ℕ, LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) n‖ :=
      norm_tsum_le_tsum_norm htsum
    _ ≤ ∑' n : ℕ, B * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) :=
      htsum.tsum_le_tsum hnorm_le (hsum.mul_left B)
    _ = B * ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c) := tsum_mul_left

private lemma continuous_LSeries_vertical {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    {c : ℝ} (hc : 1 < c) :
    Continuous (fun t : ℝ ↦ LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I)) := by
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ (f n : ℂ)) < c := by
    refine (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun s hs ↦
      LSeriesSummable_of_bounded_of_one_lt_re (m := max B 0)
        (fun n _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (hf n).trans (le_max_left _ _))
        hs).trans_lt (by exact_mod_cast hc)
  have hdiff := LSeries_differentiableOn (fun n ↦ (f n : ℂ))
  refine continuousOn_univ.mp
    (hdiff.continuousOn.comp (f := fun t : ℝ ↦ (c : ℂ) + t * Complex.I) (by fun_prop)
      fun t _ ↦ ?_)
  change LSeries.abscissaOfAbsConv (fun n ↦ (f n : ℂ)) < ((c : ℂ) + t * Complex.I).re
  simpa using habs

private lemma norm_cpow_neg_ofReal {w : ℂ} (hw : w ≠ 0) (β : ℝ) :
    ‖w ^ (-(β : ℂ))‖ = ‖w‖ ^ (-β) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, mul_zero,
    sub_zero, Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

private lemma tsum_nat_rpow_neg_le {c : ℝ} (hc : 1 < c) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) ≤ 1 + (c - 1)⁻¹ := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by split_ifs <;> positivity) fun N ↦ ?_
  rcases N with _ | _ | M
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · simp only [zero_add, Finset.sum_range_one, ↓reduceIte]
    positivity
  · have hsplit : (∑ n ∈ Finset.range (M + 2), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-c)) =
        1 + ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) ^ (-c) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_one,
        Nat.cast_add, add_zero]
      rw [add_comm]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_ofNat]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hsplit]
    refine add_le_add_right ?_ 1
    have hint_k : ∀ k : ℕ, IntervalIntegrable (fun u : ℝ ↦ u ^ (-c)) volume
        ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := fun k ↦ by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      exact (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by
        rw [Set.uIcc_of_le hk_le] at hu; exact (hk1.trans_le hu.1).ne')).intervalIntegrable
    calc ∑ k ∈ Finset.range M, ((k + 2 : ℕ) : ℝ) ^ (-c)
      _ ≤ ∑ k ∈ Finset.range M, ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-c) :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (k + 1)
          calc ((k + 2 : ℕ) : ℝ) ^ (-c)
            _ = ∫ _u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-c) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
            _ ≤ ∫ u in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-c) :=
              intervalIntegral.integral_mono_on hk_le intervalIntegrable_const (hint_k k)
                fun u hu ↦ Real.rpow_le_rpow_of_nonpos (hk1.trans_le hu.1) hu.2 (by linarith)
      _ = ∫ u in (1 : ℝ)..((M + 1 : ℕ) : ℝ), u ^ (-c) := by
        have hsum := intervalIntegral.sum_integral_adjacent_intervals
          (μ := volume) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (f := fun u : ℝ ↦ u ^ (-c))
          (n := M) fun k _ ↦ hint_k k
        simpa only [Nat.zero_add, Nat.cast_one] using hsum
      _ = (((M + 1 : ℕ) : ℝ) ^ (1 - c) - 1) / (1 - c) := by
        have hnot0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((M + 1 : ℕ) : ℝ) := by
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.succ_pos M)]; intro h; linarith [h.1]
        rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩), Real.one_rpow,
          show -c + 1 = 1 - c by ring]
      _ ≤ (c - 1)⁻¹ := by
        have hpow_nn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - c) := by positivity
        rw [show (((M + 1 : ℕ) : ℝ) ^ (1 - c) - 1) / (1 - c) =
            (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - c)) / (c - 1) by
          have : (1 - c) ≠ 0 := by linarith
          field_simp; ring, div_le_iff₀ hc1, inv_mul_cancel₀ hc1.ne']
        linarith

private lemma pow_mul_exp_neg_sqrt_le (m : ℕ) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    L ^ m * Real.exp (-(κ * Real.sqrt L)) ≤ ((2 * m).factorial : ℝ) / κ ^ (2 * m) := by
  have hu : 0 < κ * Real.sqrt L := mul_pos hκ (Real.sqrt_pos.mpr hL)
  have h1 := Real.pow_div_factorial_le_exp (κ * Real.sqrt L) hu.le (2 * m)
  have hpow : (κ * Real.sqrt L) ^ (2 * m) = κ ^ (2 * m) * L ^ m := by
    rw [mul_pow, pow_mul (Real.sqrt L) 2 m, Real.sq_sqrt hL.le]
  rw [hpow] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hκ (2 * m))]
  have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m)))).mp h1
  linarith

private lemma log_pow_add_five_le_sqrt {L : ℝ} (hL : 1 ≤ L) (P : ℕ) :
    Real.log (L ^ P + 5) ≤ (5 + 2 * (P : ℝ)) * Real.sqrt L := by
  have hLP : 1 ≤ L ^ P := one_le_pow₀ hL
  have h1 : L ^ P + 5 ≤ 6 * L ^ P := by linarith
  have hlog6 : Real.log 6 ≤ 5 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hsqrt : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt L)
    calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (by linarith)]
      _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.sqrt L := by linarith
  calc Real.log (L ^ P + 5)
    _ ≤ Real.log (6 * L ^ P) := Real.log_le_log (by positivity) h1
    _ = Real.log 6 + (P : ℝ) * Real.log L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ ≤ 5 * Real.sqrt L + (P : ℝ) * (2 * Real.sqrt L) := by nlinarith
    _ = (5 + 2 * (P : ℝ)) * Real.sqrt L := by ring

private lemma perron_tail_bound {g : ℝ → ℂ} {M T : ℝ} (hT : 1 ≤ T)
    (hg_int : Integrable g) (hg_bd : ∀ t : ℝ, T ≤ |t| → ‖g t‖ ≤ M * (t ^ 2)⁻¹) :
    ‖(∫ t : ℝ, g t) - (∫ t in -T..T, g t)‖ ≤ 2 * M * T⁻¹ := by
  have hT0 : 0 < T := by linarith
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    sub_eq_of_eq_add' (integral_add_compl measurableSet_Ioc hg_int).symm]
  have hset : (Set.Ioc (-T) T)ᶜ = Set.Iic (-T) ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    by_cases h : t ≤ -T
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h, not_le]
  have hdisj : Disjoint (Set.Iic (-T)) (Set.Ioi T) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
    have : t ≤ -T := h1; have : T < t := h2; linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT0
  have hval_pos : (∫ t in Set.Ioi T, t ^ (-2 : ℝ)) = T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT0]; norm_num [Real.rpow_neg_one]
  have hrpow_eq : ∀ t : ℝ, 0 < t → (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := fun t ht ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
  have hpos_bd : ‖∫ t in Set.Ioi T, g t‖ ≤ M * T⁻¹ := by
    refine (norm_integral_le_of_norm_le (hint_pos.const_mul M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      rw [← hrpow_eq t ht0]; exact hg_bd t (by rw [abs_of_pos ht0]; exact ht.le)
    · rw [integral_const_mul, hval_pos]
  have hneg_bd : ‖∫ t in Set.Iic (-T), g t‖ ≤ M * T⁻¹ := by
    rw [← integral_comp_neg_Ioi (c := T) (f := g)]
    refine (norm_integral_le_of_norm_le (hint_pos.const_mul M) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      have hsq : ((-t) ^ 2)⁻¹ = t ^ (-2 : ℝ) := by rw [neg_sq]; exact hrpow_eq t ht0
      rw [← hsq]; exact hg_bd (-t) (by rw [abs_neg, abs_of_pos ht0]; exact ht.le)
    · rw [integral_const_mul, hval_pos]
  exact (norm_add_le _ _).trans (by linarith)

/-! ### Contour-segment bounds for the Selberg–Delange transfer -/

private lemma tail_bound_rieszTransfer
    {f : ℕ → ℝ} {B β x : ℝ} {k N P : ℕ} {H : ℂ → ℂ}
    (hB_nn : 0 ≤ B) (hf_abs : ∀ n, |f n| ≤ B) (hk1 : 1 ≤ k)
    (hx0 : 0 < x) (hL_ge4 : 4 ≤ Real.log x) (hP : P = N + 3)
    (hL : ∀ s : ℂ, 1 < s.re → s.re < 5 / 2 →
      LSeries (fun n ↦ (f n : ℂ)) s = H s * (s - 1) ^ (-(β : ℂ))) :
    let L : ℝ := Real.log x
    let c : ℝ := 1 + 2 / L
    let T : ℝ := L ^ P
    let g_k : ℂ → ℂ := fun s ↦ (H s / rieszDenom k s) * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, g_k ((c : ℂ) + t * Complex.I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g_k ((c : ℂ) + t * Complex.I))‖ ≤
      ((2 * Real.pi)⁻¹ * (4 * B * Real.exp 2)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
  intro L c T g_k
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL_pos]
  have hc_lt : c < 5 / 2 := by
    dsimp only [c]; have : 2 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith); linarith
  have hT_ge1 : 1 ≤ T := one_le_pow₀ hL_ge1
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hg_eq : ∀ t : ℝ, g_k ((c : ℂ) + t * Complex.I) =
      LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
        (x : ℂ) ^ (((c : ℂ) + t * Complex.I) - 1) /
          rieszDenom k ((c : ℂ) + t * Complex.I) := fun t ↦ by
    have hs_re : 1 < ((c : ℂ) + t * Complex.I).re := by simp [hc1]
    have hs_re2 : ((c : ℂ) + t * Complex.I).re < 5 / 2 := by simp [hc_lt]
    dsimp only [g_k]; rw [hL _ hs_re hs_re2]; ring
  have hg_bd : ∀ t : ℝ, ‖g_k ((c : ℂ) + t * Complex.I)‖ ≤
      (B * (1 + L / 2) * Real.exp 2) * (c ^ 2 + t ^ 2)⁻¹ := fun t ↦ by
    rw [hg_eq t, norm_div, norm_mul]
    have hL_bd : ‖LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I)‖ ≤ B * (1 + L / 2) := by
      refine (LSeries_abs_le hf_abs hc1 t).trans (mul_le_mul_of_nonneg_left ?_ hB_nn)
      refine (tsum_nat_rpow_neg_le hc1).trans_eq ?_
      dsimp only [c]; rw [add_sub_cancel_left, inv_div]
    have hx_bd : ‖(x : ℂ) ^ (((c : ℂ) + t * Complex.I) - 1)‖ = Real.exp 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.one_re, add_sub_cancel_left]
      rw [Real.rpow_def_of_pos hx0, show Real.log x = L from rfl, mul_div_cancel₀ 2 hL_pos.ne']
    have hD_ge := norm_rieszDenom_ge_sq_add_sq (zero_lt_one.trans hc1) hk1 t
    rw [hx_bd, div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hL_bd (Real.exp_pos 2).le)
      (inv_anti₀ (by positivity) hD_ge) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  have hg_cont : Continuous (fun t : ℝ ↦ g_k ((c : ℂ) + t * Complex.I)) := by
    rw [show (fun t : ℝ ↦ g_k ((c : ℂ) + t * Complex.I)) = fun t : ℝ ↦
        LSeries (fun n ↦ (f n : ℂ)) ((c : ℂ) + t * Complex.I) *
          (x : ℂ) ^ (((c : ℂ) + t * Complex.I) - 1) /
            rieszDenom k ((c : ℂ) + t * Complex.I) from funext hg_eq]
    refine ((continuous_LSeries_vertical hf_abs hc1).mul (Continuous.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))).div
      ((rieszDenom_differentiable k).continuous.comp (by fun_prop))
      fun t ↦ rieszDenom_ne_zero (by simp; linarith)
  have hg_int : Integrable (fun t : ℝ ↦ g_k ((c : ℂ) + t * Complex.I)) :=
    ((integrable_inv_sq_add_sq (zero_lt_one.trans hc1)).const_mul
      (B * (1 + L / 2) * Real.exp 2)).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall hg_bd)
  have htail1 : ‖(∫ t : ℝ, g_k ((c : ℂ) + t * Complex.I)) -
      ∫ t in -T..T, g_k ((c : ℂ) + t * Complex.I)‖ ≤
      2 * (B * (1 + L / 2) * Real.exp 2) * T⁻¹ :=
    perron_tail_bound hT_ge1 hg_int fun t ht ↦ by
      have ht_ne : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by linarith) ht)
      exact (hg_bd t).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (sq_pos_of_ne_zero ht_ne) (le_add_of_nonneg_left (sq_nonneg c)))
        (by positivity))
  have hpow_T : (1 + L / 2) * T⁻¹ ≤ 2 * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    have h1L : 1 + L / 2 ≤ 2 * L := by linarith
    have hTL : L * T⁻¹ ≤ L ^ (-((N + 1 : ℕ) : ℝ)) := by
      dsimp only [T]
      have h1 : L * (L ^ P)⁻¹ = L ^ (1 - (P : ℝ)) := by
        rw [← Real.rpow_natCast L P, ← Real.rpow_neg hL_pos.le, sub_eq_add_neg,
          Real.rpow_add hL_pos, Real.rpow_one]
      rw [h1]
      refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
      rw [hP]; push_cast; linarith
    calc (1 + L / 2) * T⁻¹ ≤ (2 * L) * T⁻¹ := mul_le_mul_of_nonneg_right h1L (by positivity)
      _ = 2 * (L * T⁻¹) := by ring
      _ ≤ 2 * L ^ (-((N + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hTL (by norm_num)
  calc (2 * Real.pi)⁻¹ * ‖(∫ t : ℝ, g_k ((c : ℂ) + t * Complex.I)) -
        ∫ t in -T..T, g_k ((c : ℂ) + t * Complex.I)‖
    _ ≤ (2 * Real.pi)⁻¹ * (2 * (B * (1 + L / 2) * Real.exp 2) * T⁻¹) :=
        mul_le_mul_of_nonneg_left htail1 (by positivity)
    _ = (2 * Real.pi)⁻¹ * (2 * B * Real.exp 2) * ((1 + L / 2) * T⁻¹) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * (2 * B * Real.exp 2) * (2 * L ^ (-((N + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_T (by positivity)
    _ = (2 * Real.pi)⁻¹ * (4 * B * Real.exp 2) * L ^ (-((N + 1 : ℕ) : ℝ)) := by ring

private lemma two_le_pow_of_four_le {L : ℝ} {P : ℕ} (hL : 4 ≤ L) (hP : 3 ≤ P) :
    (2 : ℝ) ≤ L ^ P := by
  have hL1 : 1 ≤ L := by linarith
  have hLP : (4 : ℝ) ^ 3 ≤ L ^ P := calc (4 : ℝ) ^ 3
    _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    _ ≤ L ^ P := pow_le_pow_right₀ hL1 hP
  norm_num at hLP; linarith

private lemma horiz_bound_rieszTransfer
    {β C_H ρ_T x sgn : ℝ} {K₀ k N P : ℕ} {H : ℂ → ℂ}
    (hβ₀ : 0 < β) (hC_H : 0 < C_H) (hρT_pos : 0 < ρ_T) (h2ρT_lt1 : 2 * ρ_T < 1)
    (hx1 : 1 < x) (hL_ge4 : 4 ≤ Real.log x)
    (hk_eq : k = K₀ + 2) (hP : P = N + 3) (hsgn : |sgn| = 1)
    (hH_bd : ∀ s ∈ Set.Icc (1 - ρ_T) 2 ×ℂ Set.Icc (-(Real.log x ^ P)) (Real.log x ^ P),
      ‖H s‖ ≤ C_H * (Real.log x ^ P + 5) ^ K₀) :
    let L : ℝ := Real.log x
    let c : ℝ := 1 + 2 / L
    let T : ℝ := L ^ P
    let g_k : ℂ → ℂ := fun s ↦ (H s / rieszDenom k s) * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
      ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
  intro L c T g_k
  have hx0 : 0 < x := by linarith
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]; have : 2 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith); linarith
  have hT_ge2 : 2 ≤ T := two_le_pow_of_four_le hL_ge4 (by omega)
  have hT_gt1 : 1 < T := by linarith
  rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.norm_I, mul_one]
  have hseg_le : ‖∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
      (C_H * 4 ^ K₀ * Real.exp 2 * T⁻¹) * (c - (1 - ρ_T)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_H * 4 ^ K₀ *
        Real.exp 2 * T⁻¹) fun σ hσ ↦ ?_).trans_eq (by rw [abs_of_nonneg (by linarith)])
    rw [Set.uIoc_of_le (by linarith)] at hσ
    let s : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
    have hs_mem : s ∈ Set.Icc (1 - ρ_T) 2 ×ℂ Set.Icc (-T) T := by
      refine ⟨⟨by simp [s, hσ.1.le], by simp [s]; linarith [hσ.2]⟩,
        ⟨by simp [s]; nlinarith [(abs_le.mp hsgn.le).1],
         by simp [s]; nlinarith [(abs_le.mp hsgn.le).2]⟩⟩
    have hH_le : ‖H s‖ ≤ C_H * 4 ^ K₀ * T ^ K₀ := by
      have hT5 : T + 5 ≤ 4 * T := by linarith
      calc ‖H s‖ ≤ C_H * (T + 5) ^ K₀ := hH_bd s hs_mem
        _ ≤ C_H * (4 * T) ^ K₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hT5 K₀) hC_H.le
        _ = C_H * 4 ^ K₀ * T ^ K₀ := by rw [mul_pow]; ring
    have hD_ge : T ^ (k + 1) ≤ ‖rieszDenom k s‖ := by
      dsimp only [rieszDenom]; rw [norm_prod]
      calc T ^ (k + 1) = ∏ _j ∈ Finset.range (k + 1), T := by simp
        _ ≤ ∏ j ∈ Finset.range (k + 1), ‖s + (j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun j _ ↦ by
            have him : (s + (j : ℂ)).im = sgn * T := by simp [s]
            calc T = |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
              _ = |(s + (j : ℂ)).im| := by rw [him]
              _ ≤ ‖s + (j : ℂ)‖ := Complex.abs_im_le_norm _
    have hs1_ge : T ≤ ‖s - 1‖ := by
      have him : (s - 1).im = sgn * T := by simp [s]
      calc T = |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
        _ = |(s - 1).im| := by rw [him]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hpow_le : ‖(s - 1) ^ (-(β : ℂ))‖ ≤ 1 := by
      have hs1_ne : s - 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [norm_cpow_neg_ofReal hs1_ne]
      exact (Real.rpow_le_rpow_of_nonpos (by linarith) hs1_ge (by linarith)).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hT_gt1.le (by linarith))
    have hx_le : ‖(x : ℂ) ^ (s - 1)‖ ≤ Real.exp 2 := by
      have hre : (s - 1).re = σ - 1 := by simp [s]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
      calc x ^ (σ - 1) ≤ x ^ (c - 1) :=
            Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hσ.2])
        _ = Real.exp 2 := by
            rw [Real.rpow_def_of_pos hx0, show Real.log x = L from rfl]
            dsimp only [c]; rw [add_sub_cancel_left, mul_div_cancel₀ 2 hL_pos.ne']
    have hdiv_T : T ^ K₀ / T ^ (k + 1) ≤ T⁻¹ := by
      have hTpow : T ^ (k + 1) = T ^ K₀ * T ^ 3 := by
        rw [hk_eq, ← pow_add]
      rw [hTpow, div_mul_eq_div_div, div_self (pow_ne_zero K₀ (by linarith)), one_div]
      exact inv_anti₀ (by linarith)
        ((pow_one T).symm.trans_le (pow_le_pow_right₀ hT_gt1.le (by norm_num)))
    dsimp only [g_k]; rw [norm_mul, norm_mul, norm_div]
    calc ‖H s‖ / ‖rieszDenom k s‖ * ‖(s - 1) ^ (-(β : ℂ))‖ * ‖(x : ℂ) ^ (s - 1)‖
      _ ≤ (C_H * 4 ^ K₀ * T ^ K₀ / T ^ (k + 1)) * 1 * Real.exp 2 := by
          have hdiv_le : ‖H s‖ / ‖rieszDenom k s‖ ≤ C_H * 4 ^ K₀ * T ^ K₀ / T ^ (k + 1) :=
            div_le_div₀ (by positivity) hH_le (by positivity) hD_ge
          exact mul_le_mul (mul_le_mul hdiv_le hpow_le (norm_nonneg _) (by positivity))
            hx_le (norm_nonneg _) (by positivity)
      _ = C_H * 4 ^ K₀ * Real.exp 2 * (T ^ K₀ / T ^ (k + 1)) := by ring
      _ ≤ C_H * 4 ^ K₀ * Real.exp 2 * T⁻¹ :=
          mul_le_mul_of_nonneg_left hdiv_T (by positivity)
  have hlen : c - (1 - ρ_T) ≤ 2 := by linarith
  have hlen_nn : 0 ≤ c - (1 - ρ_T) := by linarith
  have hT_inv : T⁻¹ ≤ L ^ (-((N + 1 : ℕ) : ℝ)) := by
    dsimp only [T]; rw [← Real.rpow_natCast L P, ← Real.rpow_neg hL_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
    rw [hP]; push_cast; linarith
  calc (2 * Real.pi)⁻¹ *
        ‖∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
    _ ≤ (2 * Real.pi)⁻¹ * ((C_H * 4 ^ K₀ * Real.exp 2 * T⁻¹) * (c - (1 - ρ_T))) :=
        mul_le_mul_of_nonneg_left hseg_le (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((C_H * 4 ^ K₀ * Real.exp 2 * L ^ (-((N + 1 : ℕ) : ℝ))) * 2) := by
        gcongr
    _ = ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
        ring

private lemma left_bound_rieszTransfer
    {β C_H κ ρ_T x : ℝ} {K₀ k N P : ℕ} {H : ℂ → ℂ}
    (hβ₀ : 0 < β) (hC_H : 0 < C_H) (hκ_pos : 0 < κ) (hρT_pos : 0 < ρ_T)
    (h2ρT_lt1 : 2 * ρ_T < 1) (hx0 : 0 < x) (hL_ge4 : 4 ≤ Real.log x)
    (hP : P = N + 3)
    (hκ_sqrt : κ * Real.sqrt (Real.log x) ≤ ρ_T * Real.log x)
    (hρT_pow_le : ρ_T ^ (-β) ≤ κ ^ (-β) * Real.log x)
    (hH_bd : ∀ s ∈ Set.Icc (1 - ρ_T) 2 ×ℂ Set.Icc (-(Real.log x ^ P)) (Real.log x ^ P),
      ‖H s‖ ≤ C_H * (Real.log x ^ P + 5) ^ K₀) :
    let L : ℝ := Real.log x
    let T : ℝ := L ^ P
    let M_left : ℕ := P * (K₀ + 1) + 1 + (N + 1)
    let g_k : ℂ → ℂ := fun s ↦ (H s / rieszDenom k s) * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in -T..T, g_k (((1 - ρ_T : ℝ) : ℂ) + t * Complex.I)‖ ≤
      ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β)) *
        (((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left))) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
  intro L T M_left g_k
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hT_ge2 : 2 ≤ T := two_le_pow_of_four_le hL_ge4 (by omega)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hseg : ‖∫ t in -T..T, g_k (((1 - ρ_T : ℝ) : ℂ) + t * Complex.I)‖ ≤
      (C_H * 4 ^ K₀ * T ^ K₀ * 2 ^ (k + 1) * (κ ^ (-β) * L) *
        Real.exp (-(κ * Real.sqrt L))) * (2 * T) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq (by
      rw [show T - -T = 2 * T by ring, abs_of_nonneg (by linarith)])
    rw [Set.uIoc_of_le (by linarith)] at ht
    let s : ℂ := ((1 - ρ_T : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs_mem : s ∈ Set.Icc (1 - ρ_T) 2 ×ℂ Set.Icc (-T) T :=
      ⟨⟨by simp [s], by simp [s]; linarith⟩, ⟨by simp [s, ht.1.le], by simp [s, ht.2]⟩⟩
    have hH_le : ‖H s‖ ≤ C_H * 4 ^ K₀ * T ^ K₀ := by
      have hT5 : T + 5 ≤ 4 * T := by linarith
      calc ‖H s‖ ≤ C_H * (T + 5) ^ K₀ := hH_bd s hs_mem
        _ ≤ C_H * (4 * T) ^ K₀ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hT5 K₀) hC_H.le
        _ = C_H * 4 ^ K₀ * T ^ K₀ := by rw [mul_pow]; ring
    have hD_ge : (1 / 2 : ℝ) ^ (k + 1) ≤ ‖rieszDenom k s‖ := by
      dsimp only [rieszDenom]; rw [norm_prod]
      calc (1 / 2 : ℝ) ^ (k + 1) = ∏ _j ∈ Finset.range (k + 1), (1 / 2 : ℝ) := by simp
        _ ≤ ∏ j ∈ Finset.range (k + 1), ‖s + (j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ by
            have hre : 1 / 2 ≤ (s + (j : ℂ)).re := by
              simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
                Complex.natCast_re]
              have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              linarith
            exact hre.trans (Complex.re_le_norm _)
    have hs1_ge : ρ_T ≤ ‖s - 1‖ := by
      have hre : (s - 1).re = -ρ_T := by simp [s]
      calc ρ_T = |(s - 1).re| := by rw [hre, abs_neg, abs_of_pos hρT_pos]
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    have hpow_le : ‖(s - 1) ^ (-(β : ℂ))‖ ≤ κ ^ (-β) * L := by
      have hs1_ne : s - 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [norm_cpow_neg_ofReal hs1_ne]
      exact (Real.rpow_le_rpow_of_nonpos hρT_pos hs1_ge (by linarith)).trans hρT_pow_le
    have hx_le : ‖(x : ℂ) ^ (s - 1)‖ ≤ Real.exp (-(κ * Real.sqrt L)) := by
      have hre : (s - 1).re = -ρ_T := by simp [s]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre,
        Real.rpow_def_of_pos hx0, show Real.log x = L from rfl]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [g_k]; rw [norm_mul, norm_mul, norm_div]
    have hdiv_le : ‖H s‖ / ‖rieszDenom k s‖ ≤ C_H * 4 ^ K₀ * T ^ K₀ * 2 ^ (k + 1) := by
      have h1 := div_le_div₀ (by positivity) hH_le (by positivity) hD_ge
      rw [one_div, inv_pow, div_inv_eq_mul] at h1; exact h1
    exact mul_le_mul (mul_le_mul hdiv_le hpow_le (norm_nonneg _) (by positivity))
      hx_le (norm_nonneg _) (by positivity)
  have hpow_comb : T ^ K₀ * L * T * Real.exp (-(κ * Real.sqrt L)) ≤
      (((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    have hL_eq : T ^ K₀ * L * T = L ^ M_left * L ^ (-((N + 1 : ℕ) : ℝ)) := by
      dsimp only [T, M_left]
      have hnat : (L ^ P) ^ K₀ * L * L ^ P = L ^ (P * (K₀ + 1) + 1) := by
        rw [← pow_mul, mul_right_comm, ← pow_add, ← pow_succ]; congr 1
      rw [hnat, ← Real.rpow_natCast L (P * (K₀ + 1) + 1),
        ← Real.rpow_natCast L (P * (K₀ + 1) + 1 + (N + 1)), ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    rw [hL_eq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_sqrt_le M_left hκ_pos hL_pos)
      (by positivity)
  calc (2 * Real.pi)⁻¹ * ‖∫ t in -T..T, g_k (((1 - ρ_T : ℝ) : ℂ) + t * Complex.I)‖
    _ ≤ (2 * Real.pi)⁻¹ *
          ((C_H * 4 ^ K₀ * T ^ K₀ * 2 ^ (k + 1) * (κ ^ (-β) * L) *
            Real.exp (-(κ * Real.sqrt L))) * (2 * T)) :=
        mul_le_mul_of_nonneg_left hseg (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β))) *
          (T ^ K₀ * L * T * Real.exp (-(κ * Real.sqrt L))) := by ring
    _ ≤ ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β))) *
          ((((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left)) * L ^ (-((N + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β)) *
          (((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left))) *
          L ^ (-((N + 1 : ℕ) : ℝ)) := by ring

private lemma slit_bound_rieszTransfer
    {β ρ₀ ρ_T κ M_ball x : ℝ} {N : ℕ} {H_k : ℂ → ℂ}
    (hβ₀ : 0 < β) (hκ_pos : 0 < κ) (hρT_pos : 0 < ρ_T) (hρT_le : ρ_T ≤ ρ₀ / 2)
    (hM_ball_nn : 0 ≤ M_ball) (hx0 : 0 < x) (hL_pos : 0 < Real.log x)
    (hr_lt_ρT : 2 * (Real.log x)⁻¹ < ρ_T)
    (hκ_sqrt : κ * Real.sqrt (Real.log x) ≤ ρ_T * Real.log x)
    (hρT_pow_le : ρ_T ^ (-β) ≤ κ ^ (-β) * Real.log x)
    (hHk_ball : AnalyticOnNhd ℂ H_k (Metric.closedBall (1 : ℂ) ρ₀))
    (hM_ball : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ₀, ‖H_k s‖ ≤ M_ball) :
    let L : ℝ := Real.log x
    let M_slit : ℕ := 1 + (N + 1)
    ‖Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x -
      Complex.hankelSingularityIntegral ρ_T H_k (β : ℂ) x‖ ≤
      ((‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β) *
        (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit))) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
  intro L M_slit
  let r : ℝ := L⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hL_pos
  have hdiff_eq : Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x -
      Complex.hankelSingularityIntegral ρ_T H_k (β : ℂ) x =
      Complex.sin (Real.pi * (β : ℂ)) / Real.pi *
        ∫ u in ρ_T..ρ₀, H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)) := by
    rw [Complex.hankelSingularityIntegral_def, Complex.hankelSingularityIntegral_def]
    have hcont_u : ContinuousOn
        (fun u : ℝ ↦ H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))
        (Set.Icc r ρ₀) := by
      have hmap : Set.MapsTo (fun u : ℝ ↦ (1 : ℂ) - (u : ℂ)) (Set.Icc r ρ₀)
          (Metric.closedBall (1 : ℂ) ρ₀) := fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos.trans_le hu.1)]
        exact hu.2
      exact ((hHk_ball.continuousOn.comp (by fun_prop) hmap).mul
        (Complex.continuous_ofReal.continuousOn.cpow_const fun u hu ↦
          Complex.ofReal_mem_slitPlane.mpr (hr_pos.trans_le hu.1))).mul
        (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousOn
    have h1 : IntervalIntegrable
        (fun u : ℝ ↦ H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))
        volume r ρ_T := by
      refine (hcont_u.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have h2 : IntervalIntegrable
        (fun u : ℝ ↦ H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ)))
        volume ρ_T ρ₀ := by
      refine (hcont_u.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp only [r] at hadj
    linear_combination -(Complex.sin (Real.pi * (β : ℂ)) / Real.pi) * hadj
  rw [hdiff_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hseg : ‖∫ u in ρ_T..ρ₀,
        H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))‖ ≤
      (M_ball * (κ ^ (-β) * L) * Real.exp (-(κ * Real.sqrt L))) * (ρ₀ - ρ_T) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_).trans_eq (by
      rw [abs_of_nonneg (by linarith)])
    rw [Set.uIoc_of_le (by linarith)] at hu
    have hu_pos : 0 < u := hρT_pos.trans hu.1
    have hH_le : ‖H_k (1 - (u : ℂ))‖ ≤ M_ball := hM_ball _ (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      exact hu.2)
    have hu_pow : ‖(u : ℂ) ^ (-(β : ℂ))‖ ≤ κ ^ (-β) * L := by
      rw [norm_cpow_neg_ofReal (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      exact (Real.rpow_le_rpow_of_nonpos hρT_pos hu.1.le (by linarith)).trans hρT_pow_le
    have hx_le : ‖(x : ℂ) ^ (-(u : ℂ))‖ ≤ Real.exp (-(κ * Real.sqrt L)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re, Complex.ofReal_re,
        Real.rpow_def_of_pos hx0, show Real.log x = L from rfl]
      have h1 : ρ_T * L ≤ u * L := mul_le_mul_of_nonneg_right hu.1.le hL_pos.le
      exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hH_le hu_pow (norm_nonneg _) hM_ball_nn)
      hx_le (norm_nonneg _) (by positivity)
  have hpow_comb : L * Real.exp (-(κ * Real.sqrt L)) ≤
      (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    have hL_eq : L = L ^ M_slit * L ^ (-((N + 1 : ℕ) : ℝ)) := by
      dsimp only [M_slit]
      rw [← Real.rpow_natCast L, ← Real.rpow_add hL_pos, show ((1 + (N + 1) : ℕ) : ℝ) +
        -((N + 1 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
    calc L * Real.exp (-(κ * Real.sqrt L))
      _ = (L ^ M_slit * Real.exp (-(κ * Real.sqrt L))) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
          rw [mul_right_comm, ← hL_eq]
      _ ≤ (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit)) * L ^ (-((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_mul_exp_neg_sqrt_le M_slit hκ_pos hL_pos) (by positivity)
  have hρ_diff : ρ₀ - ρ_T ≤ ρ₀ := by linarith
  have hρ₀_nn : 0 ≤ ρ₀ := by linarith
  calc ‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi *
        ‖∫ u in ρ_T..ρ₀, H_k (1 - (u : ℂ)) * (u : ℂ) ^ (-(β : ℂ)) * (x : ℂ) ^ (-(u : ℂ))‖
    _ ≤ ‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi *
          ((M_ball * (κ ^ (-β) * L) * Real.exp (-(κ * Real.sqrt L))) * (ρ₀ - ρ_T)) :=
        mul_le_mul_of_nonneg_left hseg (by positivity)
    _ ≤ ‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi *
          ((M_ball * (κ ^ (-β) * L) * Real.exp (-(κ * Real.sqrt L))) * ρ₀) := by gcongr
    _ = ((‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β)) *
          (L * Real.exp (-(κ * Real.sqrt L))) := by ring
    _ ≤ ((‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β)) *
          ((((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit)) * L ^ (-((N + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    _ = ((‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β) *
          (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit))) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
        ring

private lemma rieszMean_real_part_of_norm_le
    {R x L β C : ℝ} {k N : ℕ} {a : ℕ → ℂ}
    (hx0 : 0 < x) (hL_pos : 0 < L)
    (hnorm : ‖(R : ℂ) / (x : ℂ) ^ (k + 1) -
        (L : ℂ) ^ ((β : ℂ) - 1) * ∑ m ∈ Finset.range (N + 1), a m * ((L : ℂ) ^ m)⁻¹‖ ≤
      C * L ^ ((β - 1) - (2 ^ k : ℝ))) :
    |R - ∑ m ∈ Finset.range (N + 1), (a m).re * x ^ (k + 1) * L ^ ((β - 1) - (m : ℝ))| ≤
      C * x ^ (k + 1) * L ^ ((β - 1) - (2 ^ k : ℝ)) := by
  have hre_main : ((R : ℂ) / (x : ℂ) ^ (k + 1) -
      (L : ℂ) ^ ((β : ℂ) - 1) * ∑ m ∈ Finset.range (N + 1), a m * ((L : ℂ) ^ m)⁻¹).re =
      R / x ^ (k + 1) - ∑ m ∈ Finset.range (N + 1), (a m).re * L ^ ((β - 1) - (m : ℝ)) := by
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.ofReal_re,
      Finset.mul_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hL_pow : (L : ℂ) ^ ((β : ℂ) - 1) * ((L : ℂ) ^ m)⁻¹ =
        ((L ^ ((β - 1) - (m : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.cpow_natCast (L : ℂ) m, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hL_pos.ne'),
        Complex.ofReal_cpow hL_pos.le]
      congr 1; push_cast; ring
    rw [show (L : ℂ) ^ ((β : ℂ) - 1) * (a m * ((L : ℂ) ^ m)⁻¹) =
        a m * ((L : ℂ) ^ ((β : ℂ) - 1) * ((L : ℂ) ^ m)⁻¹) by ring,
      hL_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hre_bd : |R / x ^ (k + 1) -
      ∑ m ∈ Finset.range (N + 1), (a m).re * L ^ ((β - 1) - (m : ℝ))| ≤
      C * L ^ ((β - 1) - (2 ^ k : ℝ)) := by
    rw [← hre_main]
    exact (Complex.abs_re_le_norm _).trans hnorm
  have hxpow_pos : 0 < x ^ (k + 1) := pow_pos hx0 (k + 1)
  have hmul_eq : R - ∑ m ∈ Finset.range (N + 1),
      (a m).re * x ^ (k + 1) * L ^ ((β - 1) - (m : ℝ)) =
      x ^ (k + 1) * (R / x ^ (k + 1) -
        ∑ m ∈ Finset.range (N + 1), (a m).re * L ^ ((β - 1) - (m : ℝ))) := by
    rw [mul_sub, mul_div_cancel₀ _ hxpow_pos.ne', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hmul_eq, abs_mul, abs_of_pos hxpow_pos]
  calc x ^ (k + 1) * |R / x ^ (k + 1) -
        ∑ m ∈ Finset.range (N + 1), (a m).re * L ^ ((β - 1) - (m : ℝ))|
    _ ≤ x ^ (k + 1) * (C * L ^ ((β - 1) - (2 ^ k : ℝ))) :=
        mul_le_mul_of_nonneg_left hre_bd hxpow_pos.le
    _ = C * x ^ (k + 1) * L ^ ((β - 1) - (2 ^ k : ℝ)) := by ring

private lemma rieszMean_k_hankel_shift
    {f : ℕ → ℝ} {B β ρ₀ c₀ C_H M_ball κ x : ℝ} {K₀ k N P : ℕ} {H : ℂ → ℂ}
    (hB_nn : 0 ≤ B) (hf_abs : ∀ n, |f n| ≤ B)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4)
    (hc₀ : 0 < c₀) (hC_H : 0 < C_H) (hM_ball_nn : 0 ≤ M_ball) (hκ_pos : 0 < κ)
    (hκ_le1 : κ ≤ ρ₀ / 2) (hκ_le2 : κ ≤ c₀ / (5 + 2 * (P : ℝ)))
    (hk_eq : k = K₀ + 2) (hN : N = 2 ^ k) (hP : P = N + 3)
    (hx2 : 2 ≤ x) (hL_ge4 : 4 ≤ Real.log x)
    (hL_rho : 5 / ρ₀ ≤ Real.log x)
    (hL_sq : (2 * (5 + 2 * (P : ℝ)) / c₀ + 1) ^ 2 ≤ Real.log x)
    (hHk_ball : AnalyticOnNhd ℂ (fun s ↦ H s / rieszDenom k s) (Metric.closedBall (1 : ℂ) ρ₀))
    (hM_ball : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ₀, ‖H s / rieszDenom k s‖ ≤ M_ball)
    (hH_cont : ∀ T : ℝ, 2 ≤ T →
      let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
      DifferentiableOn ℂ H (Set.Ioo (1 - 2 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) ∧
      (∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖H s‖ ≤ C_H * (T + 5) ^ K₀))
    (hL : ∀ s : ℂ, 1 < s.re → s.re < 5 / 2 →
      LSeries (fun n ↦ (f n : ℂ)) s = H s * (s - 1) ^ (-(β : ℂ))) :
    let M_left : ℕ := P * (K₀ + 1) + 1 + (N + 1)
    let M_slit : ℕ := 1 + (N + 1)
    let C_shift : ℝ :=
      (2 * Real.pi)⁻¹ * (4 * B * Real.exp 2) +
      2 * ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) +
      (2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β)) *
        (((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left)) +
      (‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β) *
        (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit)) + 1
    ‖(rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) -
      Complex.hankelSingularityIntegral ρ₀ (fun s ↦ H s / rieszDenom k s) (β : ℂ) x‖ ≤
      C_shift * Real.log x ^ ((β - 1) - (2 ^ k : ℝ)) := by
  intro M_left M_slit C_shift
  have hk1 : 1 ≤ k := by omega
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  let L : ℝ := Real.log x
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  let c : ℝ := 1 + 2 / L
  let r : ℝ := L⁻¹
  let T : ℝ := L ^ P
  let ρ_T : ℝ := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]; have : 2 / L ≤ 1 := (div_le_one hL_pos).mpr (by linarith); linarith
  have hc_lt : c < 5 / 2 := by linarith
  have hr_pos : 0 < r := inv_pos.mpr hL_pos
  have h1r_lt_c : 1 + r < c := by
    dsimp only [c, r]; rw [div_eq_mul_inv]; linarith [inv_pos.mpr hL_pos]
  have hT_ge2 : 2 ≤ T := two_le_pow_of_four_le hL_ge4 (by omega)
  have hT_gt1 : 1 < T := by linarith
  have hlogT_pos : 0 < Real.log (T + 5) := Real.log_pos (by linarith)
  have hlogT_le : Real.log (T + 5) ≤ (5 + 2 * (P : ℝ)) * Real.sqrt L :=
    log_pow_add_five_le_sqrt hL_ge1 P
  have hsqrt_gt : 2 * (5 + 2 * (P : ℝ)) / c₀ < Real.sqrt L := by
    have h1 : 2 * (5 + 2 * (P : ℝ)) / c₀ + 1 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (5 + 2 * (P : ℝ)) / c₀ + 1)]
      exact Real.sqrt_le_sqrt hL_sq
    linarith
  have hr_lt_ρT : 2 * r < ρ_T := by
    refine lt_min ?_ ?_
    · dsimp only [r]; rw [← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have := (div_le_iff₀ hρ₀).mp hL_rho; nlinarith
    · have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      have hstep1 : 2 * r < c₀ / ((5 + 2 * (P : ℝ)) * Real.sqrt L) := by
        dsimp only [r]; rw [← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by positivity)]
        have hmul : 2 * (5 + 2 * (P : ℝ)) < c₀ * Real.sqrt L := by
          have := (div_lt_iff₀ hc₀).mp hsqrt_gt; linarith
        calc 2 * ((5 + 2 * (P : ℝ)) * Real.sqrt L)
          _ = (2 * (5 + 2 * (P : ℝ))) * Real.sqrt L := by ring
          _ < (c₀ * Real.sqrt L) * Real.sqrt L := mul_lt_mul_of_pos_right hmul hsqrt_pos
          _ = c₀ * (Real.sqrt L ^ 2) := by ring
          _ = c₀ * L := by rw [Real.sq_sqrt hL_pos.le]
      exact hstep1.trans_le (div_le_div_of_nonneg_left hc₀.le hlogT_pos hlogT_le)
  have hρT_pos : 0 < ρ_T := (by positivity : 0 < 2 * r).trans hr_lt_ρT
  have hρT_le : ρ_T ≤ ρ₀ / 2 := min_le_left _ _
  have h2ρT_lt1 : 2 * ρ_T < 1 := by linarith
  have hκ_sqrt : κ * Real.sqrt L ≤ ρ_T * L := by
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1
    have hsqrt_le_L : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt hL_pos.le]
    have hdiv : κ * Real.sqrt L / L ≤ ρ_T := by
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hL_pos]
        calc κ * Real.sqrt L ≤ (ρ₀ / 2) * Real.sqrt L :=
              mul_le_mul_of_nonneg_right hκ_le1 hsqrt_pos.le
          _ ≤ (ρ₀ / 2) * L := mul_le_mul_of_nonneg_left hsqrt_le_L (by positivity)
      · have heq : κ * Real.sqrt L / L = κ / Real.sqrt L := by
          rw [div_eq_div_iff hL_pos.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hL_pos.le]
        rw [heq]
        calc κ / Real.sqrt L
          _ ≤ (c₀ / (5 + 2 * (P : ℝ))) / Real.sqrt L :=
              div_le_div_of_nonneg_right hκ_le2 hsqrt_pos.le
          _ = c₀ / ((5 + 2 * (P : ℝ)) * Real.sqrt L) := div_div _ _ _
          _ ≤ c₀ / Real.log (T + 5) := div_le_div_of_nonneg_left hc₀.le hlogT_pos hlogT_le
    exact (div_le_iff₀ hL_pos).mp hdiv
  have hρT_pow_le : ρ_T ^ (-β) ≤ κ ^ (-β) * L := by
    have hsqrt_ge1 : 1 ≤ Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1
    have hρT_ge_κL : κ / L ≤ ρ_T := (div_le_iff₀ hL_pos).mpr (by nlinarith)
    have h1 : ρ_T ^ (-β) ≤ (κ / L) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hκ_pos hL_pos) hρT_ge_κL (by linarith)
    rw [Real.div_rpow hκ_pos.le hL_pos.le, Real.rpow_neg hL_pos.le, div_inv_eq_mul] at h1
    have hLβ : L ^ β ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL_ge1 hβ₁).trans_eq (Real.rpow_one L)
    exact h1.trans (mul_le_mul_of_nonneg_left hLβ (by positivity))
  obtain ⟨hH_diff_T, hH_bd_T⟩ := hH_cont T hT_ge2
  let H_k : ℂ → ℂ := fun s ↦ H s / rieszDenom k s
  have hHk_diff_T : DifferentiableOn ℂ H_k
      (Set.Ioo (1 - 2 * ρ_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) :=
    hH_diff_T.div (rieszDenom_differentiable k).differentiableOn
      fun s hs ↦ rieszDenom_ne_zero (by linarith [hs.1.1])
  let g_k : ℂ → ℂ := fun s ↦ H_k s * (s - 1) ^ (-(β : ℂ)) * (x : ℂ) ^ (s - 1)
  have hperron_div : (rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, g_k ((c : ℂ) + t * Complex.I) := by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    rw [rieszMean_eq_perronIntegral hB_nn hf_abs hk1 hc1 hx0, mul_div_assoc,
      div_eq_mul_inv (∫ t : ℝ, _), ← MeasureTheory.integral_mul_const]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hs_re : 1 < ((c : ℂ) + t * Complex.I).re := by simp [hc1]
    have hs_re2 : ((c : ℂ) + t * Complex.I).re < 5 / 2 := by simp [hc_lt]
    rw [hL _ hs_re hs_re2]
    have hpow_split : (x : ℂ) ^ (((c : ℂ) + t * Complex.I) + (k : ℂ)) * ((x : ℂ) ^ (k + 1))⁻¹ =
        (x : ℂ) ^ (((c : ℂ) + t * Complex.I) - 1) := by
      rw [← Complex.cpow_natCast (x : ℂ) (k + 1), ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hx_ne]
      congr 1; push_cast; ring
    dsimp only [g_k, H_k, rieszDenom]
    linear_combination (H ((c : ℂ) + t * Complex.I) *
      (((c : ℂ) + t * Complex.I) - 1) ^ (-(β : ℂ)) /
      ∏ j ∈ Finset.range (k + 1), (((c : ℂ) + t * Complex.I) + (j : ℂ))) * hpow_split
  have hshift := Complex.keyhole_hankel_contour_shift (H := H_k) (β := β) (ρ := ρ_T) (r := r)
    (c := c) (T := T) (x := x) hβ₀ hr_pos hr_lt_ρT h1r_lt_c hc_lt h2ρT_lt1 hT_gt1 hx1 rfl
    hHk_diff_T
  dsimp only at hshift
  have htail_norm := tail_bound_rieszTransfer (k := k) (N := N) (P := P)
    hB_nn hf_abs hk1 hx0 hL_ge4 hP hL
  have htop_bd : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) + T * Complex.I)‖ ≤
      ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    have h := horiz_bound_rieszTransfer (K₀ := K₀) (k := k) (N := N) (P := P)
      hβ₀ hC_H hρT_pos h2ρT_lt1 hx1 hL_ge4 hk_eq hP (sgn := 1) (by norm_num) hH_bd_T
    dsimp only at h
    have harg : (fun σ : ℝ ↦ g_k ((σ : ℂ) + (((1 : ℝ) * T : ℝ) : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ g_k ((σ : ℂ) + T * Complex.I) := by
      ext σ; rw [one_mul]
    exact (congrArg (fun fn : ℝ → ℂ ↦ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in (1 - ρ_T)..c, fn σ‖) harg.symm).trans_le h
  have hbot_bd : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) - T * Complex.I)‖ ≤
      ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    have h := horiz_bound_rieszTransfer (K₀ := K₀) (k := k) (N := N) (P := P)
      hβ₀ hC_H hρT_pos h2ρT_lt1 hx1 hL_ge4 hk_eq hP (sgn := -1) (by norm_num) hH_bd_T
    dsimp only at h
    have harg : (fun σ : ℝ ↦ g_k ((σ : ℂ) + (((-1 : ℝ) * T : ℝ) : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ g_k ((σ : ℂ) - T * Complex.I) := by
      ext σ; congr 1; push_cast; ring
    exact (congrArg (fun fn : ℝ → ℂ ↦ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ σ in (1 - ρ_T)..c, fn σ‖) harg.symm).trans_le h
  have hleft_bd := left_bound_rieszTransfer (K₀ := K₀) (k := k) (N := N) (P := P)
    hβ₀ hC_H hκ_pos hρT_pos h2ρT_lt1 hx0 hL_ge4 hP hκ_sqrt hρT_pow_le hH_bd_T
  have hslit_bd := slit_bound_rieszTransfer (N := N) hβ₀ hκ_pos hρT_pos hρT_le hM_ball_nn hx0
    hL_pos hr_lt_ρT hκ_sqrt hρT_pow_le hHk_ball hM_ball
  dsimp only at htail_norm hleft_bd hslit_bd
  let z_tail : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, g_k ((c : ℂ) + t * Complex.I)) -
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T, g_k ((c : ℂ) + t * Complex.I))
  let z_top : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) + T * Complex.I)
  let z_bot : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ σ in (1 - ρ_T)..c, g_k ((σ : ℂ) - T * Complex.I)
  let z_left : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in -T..T, g_k (((1 - ρ_T : ℝ) : ℂ) + t * Complex.I)
  let z_slit : ℂ := Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x -
    Complex.hankelSingularityIntegral ρ_T H_k (β : ℂ) x
  have hdecomp : (rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) -
      Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x =
      z_tail + z_top - z_bot + z_left - z_slit := by
    dsimp only [z_tail, z_top, z_bot, z_left, z_slit]
    rw [hperron_div]; linear_combination hshift
  rw [hdecomp]
  have htri : ‖z_tail + z_top - z_bot + z_left - z_slit‖ ≤
      ‖z_tail‖ + ‖z_top‖ + ‖z_bot‖ + ‖z_left‖ + ‖z_slit‖ := by
    have h1 := norm_sub_le (z_tail + z_top - z_bot + z_left) z_slit
    have h2 := norm_add_le (z_tail + z_top - z_bot) z_left
    have h3 := norm_sub_le (z_tail + z_top) z_bot
    have h4 := norm_add_le z_tail z_top
    linarith
  have hL_pow : L ^ (-((N + 1 : ℕ) : ℝ)) ≤ L ^ ((β - 1) - (2 ^ k : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
    rw [hN]; push_cast; linarith
  have hC_shift_pos : 0 < C_shift := by dsimp only [C_shift]; positivity
  have h5 : ‖z_tail‖ + ‖z_top‖ + ‖z_bot‖ + ‖z_left‖ + ‖z_slit‖ ≤
      (C_shift - 1) * L ^ (-((N + 1 : ℕ) : ℝ)) := by
    dsimp only [z_tail, z_top, z_bot, z_left, z_slit, C_shift, g_k, H_k, c, T, L, M_left, M_slit]
    linarith
  exact htri.trans (h5.trans (mul_le_mul (by linarith) hL_pow (by positivity) hC_shift_pos.le))

private lemma selbergDelange_of_tauberian
    {f : ℕ → ℝ} {B β lead X' C' : ℝ} {M : ℕ} {c' : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hfB : ∀ n, f n ≤ B) (hβ₁ : β ≤ 1)
    (hX'_ge2 : 2 ≤ X') (hC'_pos : 0 < C') (hc'0 : c' 0 = lead)
    (hG0 : ∀ x : ℝ, X' ≤ x →
      |rieszMean f 0 x -
          ∑ m ∈ Finset.range (M + 1), c' m * x * Real.log x ^ ((β - 1) - (m : ℝ))| ≤
        C' * x * Real.log x ^ ((β - 1) - 1)) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - lead * x * Real.log x ^ (β - 1)| ≤
        C * x * Real.log x ^ (β - 2) := by
  have hB_nn : 0 ≤ B := (hf0 0).trans (hfB 0)
  let X₁ : ℝ := max X' (Real.exp 1)
  have hX₁_ge2 : 2 ≤ X₁ := hX'_ge2.trans (le_max_left _ _)
  let C_hi : ℝ := C' + ∑ m ∈ Finset.range M, |c' (m + 1)|
  have hC_hi_pos : 0 < C_hi :=
    add_pos_of_pos_of_nonneg hC'_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hhi_bd : ∀ x : ℝ, X₁ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - lead * x * Real.log x ^ (β - 1)| ≤
        C_hi * x * Real.log x ^ (β - 2) := by
    intro x hx
    have hx' : X' ≤ x := (le_max_left _ _).trans hx
    have hx_e : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 < x := by linarith
    have hLx_ge1 : 1 ≤ Real.log x := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx_e
    have h0 := hG0 x hx'
    rw [rieszMean_zero, Finset.sum_range_succ'] at h0
    simp only [Nat.cast_zero, sub_zero, hc'0] at h0
    rw [show (β - 1) - 1 = β - 2 by ring] at h0
    have hdecomp : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - lead * x * Real.log x ^ (β - 1) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          ((∑ m ∈ Finset.range M,
              c' (m + 1) * x * Real.log x ^ (β - 1 - ((m + 1 : ℕ) : ℝ))) +
            lead * x * Real.log x ^ (β - 1))) +
        ∑ m ∈ Finset.range M,
          c' (m + 1) * x * Real.log x ^ (β - 1 - ((m + 1 : ℕ) : ℝ)) := by ring
    rw [hdecomp]
    have htail_sum : |∑ m ∈ Finset.range M,
        c' (m + 1) * x * Real.log x ^ (β - 1 - ((m + 1 : ℕ) : ℝ))| ≤
        (∑ m ∈ Finset.range M, |c' (m + 1)|) * x * Real.log x ^ (β - 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_pos hx0,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      have hLle : Real.log x ^ (β - 1 - ((m + 1 : ℕ) : ℝ)) ≤ Real.log x ^ (β - 2) := by
        refine Real.rpow_le_rpow_of_exponent_le hLx_ge1 ?_
        push_cast; linarith
      exact mul_le_mul_of_nonneg_left hLle (mul_nonneg (abs_nonneg _) hx0.le)
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ C' * x * Real.log x ^ (β - 2) +
            (∑ m ∈ Finset.range M, |c' (m + 1)|) * x * Real.log x ^ (β - 2) :=
          add_le_add h0 htail_sum
      _ = C_hi * x * Real.log x ^ (β - 2) := by dsimp only [C_hi]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX1_pos : 0 < Real.log X₁ := Real.log_pos (by linarith)
  let C_lo : ℝ := (B * X₁ + |lead| * X₁ * Real.log 2 ^ (β - 1)) /
    (2 * Real.log X₁ ^ (β - 2))
  refine ⟨max C_hi C_lo + 1, by positivity, fun x hx2 ↦ ?_⟩
  rcases le_or_gt X₁ x with hge | hlt
  · exact (hhi_bd x hge).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left C_hi C_lo]) (by linarith))
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
  · have hx0 : 0 < x := by linarith
    have hLx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
    have hlog_le : Real.log x ≤ Real.log X₁ := Real.log_le_log hx0 hlt.le
    have hsum_le : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| ≤ B * X₁ := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ hf0 n)]
      calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, B := Finset.sum_le_sum fun n _ ↦ hfB n
        _ = (⌊x⌋₊ : ℝ) * B := by simp
        _ ≤ x * B := mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) hB_nn
        _ ≤ X₁ * B := mul_le_mul_of_nonneg_right hlt.le hB_nn
        _ = B * X₁ := mul_comm _ _
    have hmain_le : |lead * x * Real.log x ^ (β - 1)| ≤
        |lead| * X₁ * Real.log 2 ^ (β - 1) := by
      rw [abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (Real.rpow_pos_of_pos hLx_pos _)]
      have h1 : Real.log x ^ (β - 1) ≤ Real.log 2 ^ (β - 1) :=
        Real.rpow_le_rpow_of_nonpos hlog2_pos hlog_ge (by linarith)
      gcongr
    have hden_ge : 2 * Real.log X₁ ^ (β - 2) ≤ x * Real.log x ^ (β - 2) := by
      have h1 : Real.log X₁ ^ (β - 2) ≤ Real.log x ^ (β - 2) :=
        Real.rpow_le_rpow_of_nonpos hLx_pos hlog_le (by linarith)
      exact mul_le_mul hx2 h1 (by positivity) hx0.le
    have hC_lo_ge : B * X₁ + |lead| * X₁ * Real.log 2 ^ (β - 1) ≤
        C_lo * (x * Real.log x ^ (β - 2)) := by
      have hden_pos : 0 < 2 * Real.log X₁ ^ (β - 2) := by positivity
      calc B * X₁ + |lead| * X₁ * Real.log 2 ^ (β - 1)
        _ = C_lo * (2 * Real.log X₁ ^ (β - 2)) := by
            dsimp only [C_lo]; rw [div_mul_cancel₀ _ hden_pos.ne']
        _ ≤ C_lo * (x * Real.log x ^ (β - 2)) :=
            mul_le_mul_of_nonneg_left hden_ge (by dsimp only [C_lo]; positivity)
    calc |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) - lead * x * Real.log x ^ (β - 1)|
      _ ≤ |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n| + |lead * x * Real.log x ^ (β - 1)| := abs_sub _ _
      _ ≤ B * X₁ + |lead| * X₁ * Real.log 2 ^ (β - 1) := add_le_add hsum_le hmain_le
      _ ≤ C_lo * (x * Real.log x ^ (β - 2)) := hC_lo_ge
      _ ≤ (max C_hi C_lo + 1) * x * Real.log x ^ (β - 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [le_max_right C_hi C_lo]) (by positivity)

/-! ### Selberg–Delange Hankel contour transfer theorem -/

/-- Selberg–Delange Hankel contour transfer theorem: if $f \colon \mathbb{N} \to \mathbb{R}$ is
bounded and nonnegative ($0 \le f(n) \le B$) and its Dirichlet series satisfies
$L(f, s) = H(s)(s - 1)^{-\beta}$ on $1 < \mathrm{Re}(s) < 5/2$ with $0 < \beta \le 1$, where $H$
is analytic on $\overline{B}(1, \rho_0)$ and extends holomorphically with polynomial growth
$O((T + 5)^{K_0})$ into standard logarithmic zero-free regions, then
$\sum_{1 \le n \le x} f(n) = \frac{\mathrm{Re}(H(1))}{\Gamma(\beta)} x (\log x)^{\beta - 1} +
O(x (\log x)^{\beta - 2})$ for all $x \ge 2$. -/
theorem exists_abs_sum_Icc_sub_selbergDelange_le
    {f : ℕ → ℝ} {B : ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfB : ∀ n, f n ≤ B)
    {β ρ₀ c₀ C_H : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ₀ : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 4) (hc₀ : 0 < c₀) (hC_H : 0 < C_H) (K₀ : ℕ)
    {H : ℂ → ℂ}
    (hH_ball : AnalyticOnNhd ℂ H (Metric.closedBall (1 : ℂ) ρ₀))
    (hH_cont : ∀ T : ℝ, 2 ≤ T →
      let r_T := min (ρ₀ / 2) (c₀ / Real.log (T + 5))
      DifferentiableOn ℂ H (Set.Ioo (1 - 2 * r_T) (5 / 2) ×ℂ Set.Ioo (-(T + 1)) (T + 1)) ∧
      (∀ s ∈ Set.Icc (1 - r_T) 2 ×ℂ Set.Icc (-T) T, ‖H s‖ ≤ C_H * (T + 5) ^ K₀))
    (hL : ∀ s : ℂ, 1 < s.re → s.re < 5 / 2 →
      LSeries (fun n ↦ (f n : ℂ)) s = H s * (s - 1) ^ (-(β : ℂ))) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          (H 1).re / Real.Gamma β * x * Real.log x ^ (β - 1)| ≤
        C * x * Real.log x ^ (β - 2) := by
  have hB_nn : 0 ≤ B := (hf0 0).trans (hfB 0)
  have hf_abs : ∀ n, |f n| ≤ B := fun n ↦ by rw [abs_of_nonneg (hf0 n)]; exact hfB n
  let k : ℕ := K₀ + 2
  let N : ℕ := 2 ^ k
  let P : ℕ := N + 3
  let H_k : ℂ → ℂ := fun s ↦ H s / rieszDenom k s
  have hHk_ball : AnalyticOnNhd ℂ H_k (Metric.closedBall (1 : ℂ) ρ₀) := by
    refine hH_ball.div (rieszDenom_analyticOnNhd k _) fun s hs ↦ rieszDenom_ne_zero ?_
    have hdist : ‖s - 1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have hre := (Complex.abs_re_le_norm (s - 1)).trans hdist
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  obtain ⟨M_ball_raw, hM_ball_raw⟩ :=
    (isCompact_closedBall (1 : ℂ) ρ₀).bddAbove_image hHk_ball.continuousOn.norm
  let M_ball : ℝ := max M_ball_raw 0
  have hM_ball_nn : 0 ≤ M_ball := le_max_right _ _
  have hM_ball : ∀ s ∈ Metric.closedBall (1 : ℂ) ρ₀, ‖H_k s‖ ≤ M_ball := fun s hs ↦
    (hM_ball_raw ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C_hankel, hC_hankel_pos, hHankel⟩ :=
    Complex.exists_norm_hankelSingularityIntegral_sub_sum_le hρ₀ hHk_ball (β : ℂ) N
  let κ : ℝ := min (ρ₀ / 2) (c₀ / (5 + 2 * (P : ℝ)))
  have hκ_pos : 0 < κ := lt_min (half_pos hρ₀) (div_pos hc₀ (by positivity))
  let L₀ : ℝ := max (max 4 (5 / ρ₀)) ((2 * (5 + 2 * (P : ℝ)) / c₀ + 1) ^ 2)
  let X₀ : ℝ := max (max 2 (Real.exp (2 / ρ₀))) (Real.exp L₀)
  let M_left : ℕ := P * (K₀ + 1) + 1 + (N + 1)
  let M_slit : ℕ := 1 + (N + 1)
  let C_shift : ℝ :=
    (2 * Real.pi)⁻¹ * (4 * B * Real.exp 2) +
    2 * ((2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * Real.exp 2)) +
    (2 * Real.pi)⁻¹ * (2 * C_H * 4 ^ K₀ * 2 ^ (k + 1) * κ ^ (-β)) *
      (((2 * M_left).factorial : ℝ) / κ ^ (2 * M_left)) +
    (‖Complex.sin (Real.pi * (β : ℂ))‖ / Real.pi) * ρ₀ * M_ball * κ ^ (-β) *
      (((2 * M_slit).factorial : ℝ) / κ ^ (2 * M_slit)) + 1
  have hC_shift_pos : 0 < C_shift := by dsimp only [C_shift]; positivity
  let a_k : ℕ → ℂ := fun m ↦
    iteratedDeriv m H_k 1 / ((m.factorial : ℂ) * Complex.Gamma ((β : ℂ) - (m : ℂ)))
  have ha_k0 : (a_k 0).re = (H 1).re / (((k + 1).factorial : ℝ) * Real.Gamma β) := by
    dsimp only [a_k, H_k]
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
      sub_zero, rieszDenom_one, Complex.Gamma_ofReal]
    rw [div_div, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.div_ofReal_re]
  have hRk_asymp : ∀ x : ℝ, X₀ ≤ x →
      |rieszMean f k x - ∑ m ∈ Finset.range (N + 1),
          (a_k m).re * x ^ (k + 1) * Real.log x ^ ((β - 1) - (m : ℝ))| ≤
        (C_shift + C_hankel) * x ^ (k + 1) * Real.log x ^ ((β - 1) - (2 ^ k : ℝ)) := by
    intro x hx
    have hx_hankel : max 2 (Real.exp (2 / ρ₀)) ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx_hankel
    have hx_exp : Real.exp L₀ ≤ x := (le_max_right _ _).trans hx
    have hL_ge : L₀ ≤ Real.log x :=
      (Real.log_exp L₀).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx_exp)
    have hL_ge4 : 4 ≤ Real.log x := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
    have hL_rho : 5 / ρ₀ ≤ Real.log x := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    have hL_sq : (2 * (5 + 2 * (P : ℝ)) / c₀ + 1) ^ 2 ≤ Real.log x := (le_max_right _ _).trans hL_ge
    have hshift_x : ‖(rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) -
        Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x‖ ≤
        C_shift * Real.log x ^ ((β - 1) - (2 ^ k : ℝ)) :=
      rieszMean_k_hankel_shift hB_nn hf_abs hβ₀ hβ₁ hρ₀ hρ₀_le hc₀ hC_H hM_ball_nn hκ_pos
        (min_le_left _ _) (min_le_right _ _) rfl rfl rfl hx2 hL_ge4 hL_rho hL_sq
        hHk_ball hM_ball hH_cont hL
    have hH_x' : ‖Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x -
        (Real.log x : ℂ) ^ ((β : ℂ) - 1) * ∑ m ∈ Finset.range (N + 1),
          a_k m * ((Real.log x : ℂ) ^ m)⁻¹‖ ≤
        C_hankel * Real.log x ^ ((β - 1) - (2 ^ k : ℝ)) := by
      refine (hHankel x hx_hankel).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) hC_hankel_pos.le)
      simp only [Complex.ofReal_re]; dsimp only [N]; push_cast; linarith
    have hcomb_norm : ‖(rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) -
        (Real.log x : ℂ) ^ ((β : ℂ) - 1) * ∑ m ∈ Finset.range (N + 1),
          a_k m * ((Real.log x : ℂ) ^ m)⁻¹‖ ≤
        (C_shift + C_hankel) * Real.log x ^ ((β - 1) - (2 ^ k : ℝ)) := by
      have htri := norm_add_le
        ((rieszMean f k x : ℂ) / (x : ℂ) ^ (k + 1) -
          Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x)
        (Complex.hankelSingularityIntegral ρ₀ H_k (β : ℂ) x -
          (Real.log x : ℂ) ^ ((β : ℂ) - 1) * ∑ m ∈ Finset.range (N + 1),
            a_k m * ((Real.log x : ℂ) ^ m)⁻¹)
      rw [sub_add_sub_cancel] at htri
      linarith
    exact rieszMean_real_part_of_norm_le (by linarith) (by linarith) hcomb_norm
  have hX₀_ge2 : 2 ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨c', hc'0, X', hX'_ge2, C', hC'_pos, hG0⟩ :=
    Real.exists_asymp_of_iterated_monotone_integral k (G := rieszMean f)
      (fun j _ ↦ rieszMean_monoOn hf0 j) (fun j _ x _ ↦ rieszMean_succ f j x)
      (Nat.succ_pos N) (α := β - 1) hX₀_ge2 (add_pos hC_shift_pos hC_hankel_pos) hRk_asymp
  have hc'0_val : c' 0 = (H 1).re / Real.Gamma β := by
    rw [hc'0, ha_k0]
    have hfac_ne : (((k + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  exact selbergDelange_of_tauberian (M := N + k) hf0 hfB hβ₁ hX'_ge2 hC'_pos hc'0_val
    (by simpa only [show N + 1 + k = (N + k) + 1 by omega] using hG0)

end ArithmeticFunction
