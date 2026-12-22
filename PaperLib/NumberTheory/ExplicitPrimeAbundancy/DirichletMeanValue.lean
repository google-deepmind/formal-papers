module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Mean-Value Theorems for Dirichlet Polynomials and Rectangular Contour Helpers

This module proves continuous and discrete mean-value theorems for Dirichlet polynomials
in `namespace RiemannZeta`, together with reusable rectangular contour integral helpers:
- `integral_norm_dirichletSum_sq_le`: continuous mean-value theorem for Dirichlet polynomials
  with explicit constant `10`.
- `exists_sum_norm_dyadic_dirichletSum_sq_le`: discrete mean-value theorem for `1`-separated
  points on a dyadic range `(N, 2N]`.
- `rectInt` and contour lemmas (`rectInt_eq_zero_of_diff`, `rectInt_inv_sub`, etc.).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### Section 1: Continuous mean-value theorem for Dirichlet polynomials -/

private lemma natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le]
  congr 1; push_cast; ring

private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [natCast_cpow_neg_mul_I hn,
    show I * (-(Real.log n) : ℝ) * (t : ℂ) = (((-(Real.log n) * t : ℝ) : ℂ) * I) by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gaussian_fourier_eval {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-(((1 / (4 * T ^ 2) : ℝ) : ℂ)) * (t : ℂ) ^ 2) =
      ((2 * √π * T * Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  have h := fourierIntegral_gaussian (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (ω : ℂ)
  rw [h]
  have hpi_b : ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π * T : ℝ) : ℂ) := by
    have hdiv : (π : ℂ) / (b : ℂ) = (((4 * π * T ^ 2 : ℝ) : ℂ)) := by
      dsimp only [b]; push_cast; field_simp [hT.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : 4 * π * T ^ 2 = (2 * √π * T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp : Complex.exp (-((ω : ℂ) ^ 2) / (4 * (b : ℂ))) =
      ((Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b]
    push_cast
    field_simp [hT.ne']
  rw [hpi_b, hexp, ← Complex.ofReal_mul]

private lemma gaussian_sum_Icc_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) ≤ √(π / c) / 2 := by
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) =
        ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hsub]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      Real.exp (-c * (k : ℝ) ^ 2) ≤
        ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
    calc Real.exp (-c * (k : ℝ) ^ 2)
        = ∫ _ in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * (k : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (hcont.intervalIntegrable _ _) fun u hu ↦ Real.exp_le_exp.mpr ?_
            have huk : u ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2
            nlinarith
  calc ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := hsum_int
    _ = ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * u ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg N)
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hu ↦ hu.1)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

private lemma sum_exp_log_diff_sq_le {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      1 + √π * (N : ℝ) / T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (T / (N : ℝ)) ^ 2
  have hc : 0 < c := by positivity
  have hlog_ge : ∀ n ∈ Finset.Icc 1 N,
      ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤ (Real.log n - Real.log m) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    suffices h : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log n - Real.log m| by
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hNpos.le) h 2
      simpa only [div_pow, sq_abs] using hsq
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmn),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hmn)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - m) / n by
        field_simp [show (n : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) (by linarith) hnN
    · rw [abs_sub_comm (n : ℝ) m, abs_sub_comm (Real.log n) (Real.log m),
        abs_of_nonneg (sub_nonneg.mpr hnm),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hnm)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - n) / m by
        field_simp [show (m : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) (by linarith) hmN
  have h1 : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    refine Finset.sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
    have hge := hlog_ge n hn
    dsimp only [c]
    rw [div_pow, neg_mul, show T ^ 2 / (N : ℝ) ^ 2 * ((n : ℝ) - m) ^ 2 =
      T ^ 2 * (((n : ℝ) - m) ^ 2 / (N : ℝ) ^ 2) by ring]
    nlinarith [sq_nonneg T]
  refine h1.trans ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) =
      1 + ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) +
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.Icc 1 N).erase m =
        (Finset.Icc 1 N).filter (· < m) ∪ (Finset.Icc 1 N).filter (m < ·) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hm, hunion, Finset.sum_union hdisj]
    simp [add_assoc]
  have hlt_le : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hlt.le]; congr 1; ring
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hlt := (Finset.mem_filter.mp hn).2
    have hm1 := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt_le : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hgt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hgt.le]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hgt := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsqrt_c : √(π / c) = √π * (N : ℝ) / T := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity), div_div_eq_mul_div]
  have hg := gaussian_sum_Icc_le hc N
  rw [hsqrt_c] at hg
  linarith

/-- **Continuous mean-value theorem for Dirichlet polynomials**: there exists `C > 0` (explicitly
`C = 10` works) such that for all `N : ℕ`, `a : ℕ → ℂ`, and `T ≥ 1`,
`∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
  C * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2`. -/
theorem integral_norm_dirichletSum_sq_le (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hTpos : 0 < T := by linarith
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have heq : (fun t : ℝ ↦ a n * (n : ℂ) ^ (-(t : ℂ) * I)) =
        fun t : ℝ ↦ a n * Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) :=
      funext fun t ↦ by rw [natCast_cpow_neg_mul_I hn1]
    rw [heq]; fun_prop
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := fun t ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
      rw [norm_mul, norm_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1, mul_one])
  have hInt_w : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hb).mul_const
      ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hS_bd t) 2)
      (Real.exp_pos _).le
  have hstep1 : ∫ t in (-T)..T, ‖S t‖ ^ 2 ≤
      Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (-T) T, ‖S t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-T) T,
            Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
          have hintS : IntegrableOn (fun t : ℝ ↦ ‖S t‖ ^ 2) (Set.Ioc (-T) T) :=
            ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          refine setIntegral_mono_on hintS (hInt_w.const_mul _).integrableOn
            measurableSet_Ioc fun t ht ↦ ?_
          have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
          have hexp1 : 1 ≤ Real.exp (1 / 4) * Real.exp (-b * t ^ 2) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            dsimp only [b]
            have hT2 : 0 < 4 * T ^ 2 := by positivity
            have : t ^ 2 / (4 * T ^ 2) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT2 (by norm_num)]; linarith
            linarith [show -((1 / (4 * T ^ 2)) * t ^ 2) = -(t ^ 2 / (4 * T ^ 2)) by ring]
          calc ‖S t‖ ^ 2 = 1 * ‖S t‖ ^ 2 := (one_mul _).symm
            _ ≤ (Real.exp (1 / 4) * Real.exp (-b * t ^ 2)) * ‖S t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
            _ = Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := mul_assoc _ _ _
      _ ≤ ∫ t : ℝ, Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) :=
          setIntegral_le_integral (hInt_w.const_mul _)
            (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hterm_int : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2))) := by
    intro m _ n _
    refine ((integrable_exp_neg_mul_sq hb).const_mul (‖a m * starRingEnd ℂ (a n)‖)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul,
      show I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ) =
        (((Real.log n - Real.log m) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  have hquad_eq : ∀ t : ℝ, ((Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by
    intro t
    have hnormSq : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq, Complex.ofReal_exp]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [map_mul, natCast_cpow_neg_mul_I hm1, natCast_cpow_neg_mul_I hn1, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (-(Real.log n) : ℝ) * (t : ℂ)) =
        I * (Real.log n : ℝ) * (t : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [hconj]
    have hexp_eq : Complex.exp ((-b * t ^ 2 : ℝ) : ℂ) =
        Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hcomb : Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
        Complex.exp (I * (Real.log n : ℝ) * (t : ℂ)) =
        Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) *
          (a m * Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
            (starRingEnd ℂ (a n) * Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))))
        = (a m * starRingEnd ℂ (a n)) *
            ((Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
              Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))) *
            Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hcomb]
  have hval : ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 ≤
      2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
    have hC : ((∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
          ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp_rw [hquad_eq]
      rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, gaussian_fourier_eval hTpos (Real.log n - Real.log m)]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    calc (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)).re
        ≤ ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T *
              Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖(a m * starRingEnd ℂ (a n)) *
              ((2 * √π * T *
                Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = 2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
  have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      (1 + √π * (N : ℝ) / T) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
    have ham : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    refine ham.trans ?_
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
          ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      have h1 : ∀ m n : ℕ, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
          Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
          (‖a m‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) +
          (‖a n‖ ^ 2 / 2) *
            Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)) := fun m n ↦ by
        rw [show (Real.log m - Real.log n) ^ 2 = (Real.log n - Real.log m) ^ 2 by ring]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 N)
        (f := fun m n ↦
          (‖a n‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [mul_comm (1 + √π * (N : ℝ) / T)]
    exact mul_le_mul_of_nonneg_left (sum_exp_log_diff_sq_le hN hTpos hm) (sq_nonneg _)
  have hconst : Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T)) ≤
      10 * (T + (N : ℝ)) := by
    have hexp4 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : (Real.exp (-1 / 4))⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) h1
      rw [← Real.exp_neg, neg_div, neg_neg] at h2
      linarith
    have hsqrt_le : √π ≤ π := by
      have h1 : 1 ≤ π := by linarith [Real.two_le_pi]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hmul : 2 * √π * T * (1 + √π * (N : ℝ) / T) =
        2 * √π * T + 2 * π * (N : ℝ) := by
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [hTpos.ne']
      nlinarith
    rw [hmul]
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hbd1 : 2 * √π * T + 2 * π * (N : ℝ) ≤ 2 * π * (T + (N : ℝ)) := by nlinarith
    calc Real.exp (1 / 4) * (2 * √π * T + 2 * π * (N : ℝ))
        ≤ (4 / 3) * (2 * π * (T + (N : ℝ))) :=
          mul_le_mul hexp4 hbd1 (by positivity) (by norm_num)
      _ ≤ 10 * (T + (N : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc ∫ t in (-T)..T, ‖S t‖ ^ 2
      ≤ Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 4) * (2 * √π * T * ((1 + √π * (N : ℝ) / T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hval.trans (mul_le_mul_of_nonneg_left hsymm (by positivity)))
          (Real.exp_pos _).le
    _ = (Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### Section 2: Discrete mean-value theorem for dyadic Dirichlet polynomials -/

private lemma sobolev_pointwise_unit {F F' G : ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hderiv : ∀ t, HasDerivAt F (F' t) t) (hFG : ∀ t, |F' t| ≤ G t) (τ : ℝ) :
    F τ ≤ (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
      ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
  have hG_nn : ∀ s, 0 ≤ G s := fun s ↦ (abs_nonneg (F' s)).trans (hFG s)
  have hpt : ∀ t ∈ Set.Icc (τ - 1 / 2) (τ + 1 / 2),
      F τ ≤ F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := τ)
      (fun s _ ↦ hderiv s) (hF'.intervalIntegrable _ _)
    have hdiff_le : F τ - F t ≤ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
      rw [← hftc]
      rcases le_total t τ with hle | hle
      · have h1 : ∫ s in t..τ, F' s ≤ ∫ s in t..τ, G s :=
          intervalIntegral.integral_mono_on hle (hF'.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (le_abs_self _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2.trans (by linarith)⟩)
      · rw [intervalIntegral.integral_symm τ t]
        have h1 : -(∫ s in τ..t, F' s) ≤ ∫ s in τ..t, G s := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on hle (hF'.neg.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (neg_le_abs _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨(by linarith : τ - 1 / 2 ≤ τ).trans_lt hs.1,
            hs.2.trans ht.2⟩)
    linarith
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s)
      volume (τ - 1 / 2) (τ + 1 / 2) := intervalIntegrable_const
  calc F τ = ∫ _ in (τ - 1 / 2)..(τ + 1 / 2), F τ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in (τ - 1 / 2)..(τ + 1 / 2), (F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s) :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hF.intervalIntegrable _ _).add hint_c) hpt
    _ = (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
        rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) hint_c,
          intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Summing integrals of a nonnegative continuous function over disjoint unit intervals
around `1`-separated points `S` inside `[A, B]` is bounded by the integral over `[A, B]`. -/
lemma sum_integral_unit_intervals_le (S : Finset ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|))
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t ≤ ∫ t in A..B, w t := by
  set J : ℝ → Set ℝ := fun τ ↦ Set.Ioc (τ - 1 / 2) (τ + 1 / 2)
  have hJ_sub : ∀ τ ∈ S, J τ ⊆ Set.Ioc A B := fun τ hτ t ht ↦
    ⟨(hsub τ hτ).1.trans_lt ht.1, ht.2.trans (hsub τ hτ).2⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint fun x : {τ // τ ∈ S} ↦ J x.val) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun t htx hty ↦ by
      have hsp : 1 ≤ |x.val - y.val| := hsep x.property y.property (Subtype.coe_ne_coe.mpr hxy)
      rcases le_total x.val y.val with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [htx.2, hty.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [hty.2, htx.1]
  have hw_AB : IntegrableOn w (Set.Ioc A B) :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t =
      ∑ x : {τ // τ ∈ S}, ∫ t in J x.val, w t :=
    (Finset.sum_congr rfl fun τ _ ↦ intervalIntegral.integral_of_le (by linarith)).trans
      (Finset.sum_attach S fun τ ↦ ∫ t in J τ, w t).symm
  rw [heq, ← MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_disj
    (fun x ↦ hw_AB.mono_set (hJ_sub x.val x.property)), intervalIntegral.integral_of_le hAB]
  exact setIntegral_mono_set hw_AB (Eventually.of_forall hw_nn)
    (Eventually.of_forall fun t ht ↦ by
      rcases Set.mem_iUnion.mp ht with ⟨x, htx⟩; exact hJ_sub x.val x.property htx)

/-- **Discrete mean-value theorem for `1`-separated points on a dyadic range**: for any `N ≥ 1`,
`T ≥ 2`, `a : ℕ → ℂ`, and finite set `S : Finset ℝ` of `1`-separated points in `[-T, T]`,
`∑ t ∈ S, ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
  C * (T + N) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2`. -/
theorem exists_sum_norm_dyadic_dirichletSum_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (T : ℝ) (S : Finset ℝ),
      1 ≤ N → 2 ≤ T → (∀ t ∈ S, |t| ≤ T) →
      (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ S, ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
        C * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
  refine ⟨60, by norm_num, fun N a T S hN hT hS hsep ↦ ?_⟩
  set u : ℝ := (Real.log N + Real.log (2 * N : ℕ)) / 2
  set a' : ℕ → ℂ := fun n ↦ (-I * ((Real.log n - u : ℝ) : ℂ)) * a n
  set D : (ℕ → ℂ) → ℝ → ℂ := fun b t ↦
    ∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ (-(t : ℂ) * I)
  set W : (ℕ → ℂ) → ℝ → ℂ := fun b t ↦
    ∑ n ∈ Finset.Ioc N (2 * N),
      b n * Complex.exp (-I * ((Real.log n - u : ℝ) : ℂ) * (t : ℂ))
  have hIoc_pos : ∀ n ∈ Finset.Ioc N (2 * N), 1 ≤ n := fun n hn ↦ by
    have := (Finset.mem_Ioc.mp hn).1; omega
  have hW_eq : ∀ (b : ℕ → ℂ) (t : ℝ),
      W b t = Complex.exp (I * (u : ℂ) * (t : ℂ)) * D b t := fun b t ↦ by
    dsimp only [W, D]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [natCast_cpow_neg_mul_I (hIoc_pos n hn), mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hW_norm : ∀ (b : ℕ → ℂ) (t : ℝ), ‖W b t‖ = ‖D b t‖ := fun b t ↦ by
    rw [hW_eq, norm_mul,
      show I * (u : ℂ) * (t : ℂ) = (((u * t : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hW_deriv : ∀ t : ℝ, HasDerivAt (W a) (W a' t) t := fun t ↦ by
    dsimp only [W]
    have hterm : ∀ n ∈ Finset.Ioc N (2 * N), HasDerivAt
        (fun τ : ℝ ↦ a n * Complex.exp (-I * ((Real.log n - u : ℝ) : ℂ) * (τ : ℂ)))
        (a' n * Complex.exp (-I * ((Real.log n - u : ℝ) : ℂ) * (t : ℂ))) t := fun n _ ↦ by
      set c : ℂ := -I * ((Real.log n - u : ℝ) : ℂ)
      have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) (c * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)))
          (c * Complex.exp (c * (t : ℂ))) t := by
        simpa [mul_comm] using hlin.cexp
      have hmul := hexp.const_mul (a n)
      convert hmul using 1
      dsimp only [a', c]; ring
    simpa [Finset.sum_fn] using HasDerivAt.sum hterm
  have hW_cont : ∀ b : ℕ → ℂ, Continuous (W b) := fun b ↦
    continuous_finsetSum _ fun _ _ ↦ by fun_prop
  set F : ℝ → ℝ := fun t ↦ ‖W a t‖ ^ 2
  set F' : ℝ → ℝ := fun t ↦ 2 * (W a' t * starRingEnd ℂ (W a t)).re
  set Gf : ℝ → ℝ := fun t ↦ ‖W a t‖ ^ 2 + ‖W a' t‖ ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hEq : F = fun τ : ℝ ↦ (W a τ * starRingEnd ℂ (W a τ)).re := funext fun τ ↦ by
      dsimp only [F]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hEq]
    have hd1 := hW_deriv t
    have hd2 : HasDerivAt (fun τ : ℝ ↦ starRingEnd ℂ (W a τ))
        (starRingEnd ℂ (W a' t)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd1
    have hprod := hd1.mul hd2
    have hre : HasDerivAt (fun τ : ℝ ↦ (W a τ * starRingEnd ℂ (W a τ)).re)
        ((W a' t * starRingEnd ℂ (W a t) + W a t * starRingEnd ℂ (W a' t)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    have heq_d : (W a' t * starRingEnd ℂ (W a t) + W a t * starRingEnd ℂ (W a' t)).re =
        F' t := by
      dsimp only [F']
      rw [Complex.add_re]
      have hsym : (W a t * starRingEnd ℂ (W a' t)).re =
          (W a' t * starRingEnd ℂ (W a t)).re := by
        rw [← Complex.conj_re (W a t * starRingEnd ℂ (W a' t)), map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp [mul_comm]
      linarith
    rwa [heq_d] at hre
  have hFG : ∀ t : ℝ, |F' t| ≤ Gf t := fun t ↦ by
    dsimp only [F', Gf]
    have h1 : |2 * (W a' t * starRingEnd ℂ (W a t)).re| ≤ 2 * ‖W a' t‖ * ‖W a t‖ := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      calc 2 * |(W a' t * starRingEnd ℂ (W a t)).re|
          ≤ 2 * ‖W a' t * starRingEnd ℂ (W a t)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
        _ = 2 * ‖W a' t‖ * ‖W a t‖ := by rw [norm_mul, Complex.norm_conj, mul_assoc]
    nlinarith [sq_nonneg (‖W a t‖ - ‖W a' t‖)]
  have hF_cont : Continuous F := (continuous_pow 2).comp (hW_cont a).norm
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    exact continuous_const.mul (Complex.continuous_re.comp ((hW_cont a').mul
      (Complex.continuous_conj.comp (hW_cont a))))
  have hG_cont : Continuous Gf :=
    ((continuous_pow 2).comp (hW_cont a).norm).add ((continuous_pow 2).comp (hW_cont a').norm)
  have hsob_sum : ∑ τ ∈ S, F τ ≤
      (∫ t in (-(T + 1))..(T + 1), F t) + ∫ t in (-(T + 1))..(T + 1), Gf t := by
    have hsub : ∀ τ ∈ S, -(T + 1) ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ T + 1 := fun τ hτ ↦ by
      have := abs_le.mp (hS τ hτ); exact ⟨by linarith, by linarith⟩
    calc ∑ τ ∈ S, F τ
        ≤ ∑ τ ∈ S, ((∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s) :=
          Finset.sum_le_sum fun τ _ ↦ sobolev_pointwise_unit hF_cont hF'_cont hG_cont
            hF_deriv hFG τ
      _ = (∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∑ τ ∈ S, ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s := Finset.sum_add_distrib
      _ ≤ (∫ t in (-(T + 1))..(T + 1), F t) + ∫ t in (-(T + 1))..(T + 1), Gf t :=
          add_le_add (sum_integral_unit_intervals_le S (by linarith) hsub hsep hF_cont
            fun _ ↦ sq_nonneg _)
            (sum_integral_unit_intervals_le S (by linarith) hsub hsep hG_cont
              fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcont_Ioc : ∀ b : ℕ → ℂ,
      ∫ t in (-(T + 1))..(T + 1), ‖W b t‖ ^ 2 ≤
        10 * (T + 1 + 2 * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 := fun b ↦ by
    set b' : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc N (2 * N) then b n else 0
    have hsub_Ioc : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := fun n hn ↦ by
      have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hsum_eq : ∀ t : ℝ,
        D b t = ∑ n ∈ Finset.Icc 1 (2 * N), b' n * (n : ℂ) ^ (-(t : ℂ) * I) := fun t ↦ by
      dsimp only [D]
      rw [← Finset.sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [b', hn, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp only [b', hn, ↓reduceIte]
    have hnorm_eq : ∑ n ∈ Finset.Icc 1 (2 * N), ‖b' n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc N (2 * N), ‖b n‖ ^ 2 := by
      rw [← Finset.sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [b', hn, ↓reduceIte, norm_zero, sq, mul_zero])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp only [b', hn, ↓reduceIte]
    have hmv := integral_norm_dirichletSum_sq_le (2 * N) b' (T := T + 1) (by linarith)
    simp_rw [hW_norm, hsum_eq]
    rw [hnorm_eq, Nat.cast_mul, Nat.cast_ofNat] at hmv
    exact hmv
  have ha'_le : ∑ n ∈ Finset.Ioc N (2 * N), ‖a' n‖ ^ 2 ≤
      ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Ioc.mp hn
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlo : Real.log N ≤ Real.log n := Real.log_le_log hNpos (Nat.cast_le.mpr hn_mem.1.le)
    have hhi : Real.log n ≤ Real.log (2 * N : ℕ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn_mem.2)
    have hdiff : Real.log (2 * N : ℕ) - Real.log N = Real.log 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hNpos.ne']; ring
    have habs : |Real.log n - u| ≤ 1 := by
      rw [abs_le]
      have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      dsimp only [u]
      constructor <;> linarith
    have hna : ‖a' n‖ = |Real.log n - u| * ‖a n‖ := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hna, mul_pow]
    have hsq1 : |Real.log n - u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (Real.log n - u)]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  have hG_int : ∫ t in (-(T + 1))..(T + 1), Gf t =
      (∫ t in (-(T + 1))..(T + 1), ‖W a t‖ ^ 2) +
        ∫ t in (-(T + 1))..(T + 1), ‖W a' t‖ ^ 2 :=
    intervalIntegral.integral_add
      (((continuous_pow 2).comp (hW_cont a).norm).intervalIntegrable _ _)
      (((continuous_pow 2).comp (hW_cont a').norm).intervalIntegrable _ _)
  have h1 := hcont_Ioc a
  have h2 := (hcont_Ioc a').trans (mul_le_mul_of_nonneg_left ha'_le (by positivity))
  have hTN : T + 1 + 2 * (N : ℝ) ≤ 2 * (T + (N : ℝ)) := by linarith
  have hG_nn : 0 ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hLHS : ∑ t ∈ S, ‖D a t‖ ^ 2 = ∑ t ∈ S, F t :=
    Finset.sum_congr rfl fun t _ ↦ by dsimp only [F]; rw [hW_norm]
  rw [show (∑ t ∈ S,
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) =
      ∑ t ∈ S, F t from hLHS]
  calc ∑ t ∈ S, F t
      ≤ (∫ t in (-(T + 1))..(T + 1), F t) + ∫ t in (-(T + 1))..(T + 1), Gf t := hsob_sum
    _ = 2 * (∫ t in (-(T + 1))..(T + 1), ‖W a t‖ ^ 2) +
          ∫ t in (-(T + 1))..(T + 1), ‖W a' t‖ ^ 2 := by rw [hG_int]; dsimp only [F]; ring
    _ ≤ 2 * (10 * (T + 1 + 2 * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2) +
          10 * (T + 1 + 2 * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by
        linarith
    _ = 30 * (T + 1 + 2 * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by ring
    _ ≤ 60 * (T + (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by nlinarith

/-! ### Section 3: Rectangle contour integral helpers -/

/-- Counterclockwise contour integral of `f` around the boundary of `[a, b] × [c, d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Unfolding lemma for `rectInt`. -/
lemma rectInt_def (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f a b c d =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := rfl

/-- Cauchy's theorem on a closed rectangle `[a, b] × [c, d]`. -/
lemma rectInt_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

/-- Congruence lemma for `rectInt` along the four boundary edges. -/
lemma rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hbot : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hleft : ∀ y ∈ Set.uIcc c d,
      f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- Scalar linearity of `rectInt`. -/
lemma rectInt_const_mul (c₀ : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ c₀ * f z) a b c d = c₀ * rectInt f a b c d := by
  dsimp only [rectInt]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `rectInt` for functions integrable on all four edges. -/
lemma rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf₁ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hf₂ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hf₃ : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hf₄ : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₁ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hg₂ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hg₃ : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₄ : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁ hg₁, intervalIntegral.integral_add hf₂ hg₂,
    intervalIntegral.integral_add hf₃ hg₃, intervalIntegral.integral_add hf₄ hg₄]
  ring

/-- Contour integral of `(z - p)⁻²` around a rectangle avoiding `p` vanishes. -/
lemma rectInt_inv_sub_sq {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    rectInt (fun z ↦ ((z - p) ^ 2)⁻¹) a b c d = 0 := by
  have hhoriz : ∀ {y₀ : ℝ}, p.im ≠ y₀ →
      ∫ x : ℝ in a..b, (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ =
        -(((b : ℂ) + (y₀ : ℂ) * I - p)⁻¹) -
          -(((a : ℂ) + (y₀ : ℂ) * I - p)⁻¹) := by
    intro y₀ hy₀
    have hne : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun x h ↦
      hy₀ (by have := congrArg Complex.im h; simp at this; linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
      (f' := fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) (fun x _ ↦ ?_)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop)
        fun x ↦ pow_ne_zero 2 (hne x)) a b)
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I - p) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)).sub_const p
    exact (h1.inv (hne x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hvert : ∀ {x₀ : ℝ}, p.re ≠ x₀ →
      I * (∫ y : ℝ in c..d, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) =
        -(((x₀ : ℂ) + (d : ℂ) * I - p)⁻¹) -
          -(((x₀ : ℂ) + (c : ℂ) * I - p)⁻¹) := by
    intro x₀ hx₀
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun y h ↦
      hx₀ (by have := congrArg Complex.re h; simp at this; linarith)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -(((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹))
      (f' := fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y))) c d)
    have h1 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using (hm.const_add (x₀ : ℂ)).sub_const p
    have h2 := (h1.inv (hne y)).neg
    convert h2 using 1
    simp [div_eq_mul_inv]
  dsimp only [rectInt]
  rw [hhoriz hc, hhoriz hd, hvert hb, hvert ha]
  ring

/-- Contour integral of `(z - p)⁻¹` around a rectangle strictly enclosing `p` equals `2πi`. -/
lemma rectInt_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectInt (fun z ↦ (z - p)⁻¹) a b c d = 2 * (π : ℂ) * I := by
  set a' : ℝ := a - p.re
  set b' : ℝ := b - p.re
  set c' : ℝ := c - p.im
  set d' : ℝ := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift_x : ∀ y : ℝ, ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ x : ℝ in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ x : ℝ, ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ y : ℝ in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 →
      ∫ x : ℝ in a'..b', ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        ((1 / 2 * Real.log (b' ^ 2 + y ^ 2) - 1 / 2 * Real.log (a' ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-Real.arctan (b' / y) + Real.arctan (a' / y) : ℝ) : ℂ) * I := by
    intro y hy
    have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x ↦ by positivity
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    set F : ℝ → ℂ := fun x ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan (x / y) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I)⁻¹) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
        convert hlog using 1; field_simp
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y)) (-y / (x ^ 2 + y ^ 2)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / y) (1 / y) x := by
          simpa using (hasDerivAt_id x).div_const y
        have harc1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y))
            (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
          HasDerivAt.comp (h₂ := Real.arctan) x (Real.hasDerivAt_arctan (x / y)) hdiv
        have harc : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y))
            (-(1 / (1 + (x / y) ^ 2) * (1 / y))) x := harc1.neg
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp [hy, hden]; ring
      have hdC : HasDerivAt F
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ))
            ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / y) : ℝ) : ℂ) * I)
            (((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      refine eq_inv_of_mul_eq_one_left ?_
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos x).ne']; ring
      · field_simp [(hpos x).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a') (b := b')
      (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hne) a' b')
    rw [hftc]; dsimp only [F]; apply Complex.ext <;> simp
  have hvert : ∀ {x : ℝ}, x ≠ 0 →
      I * (∫ y : ℝ in c'..d', ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + d' ^ 2) - 1 / 2 * Real.log (x ^ 2 + c' ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (d' / x) - Real.arctan (c' / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y ↦ by positivity
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    set F : ℝ → ℂ := fun y ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((Real.arctan (y / x) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt F (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := fun y ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (x ^ 2 + t ^ 2))
          (y / (x ^ 2 + y ^ 2)) y := by
        have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
        have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
        convert hlog using 1; field_simp
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := by
          simpa using (hasDerivAt_id y).div_const x
        have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x))
            (1 / (1 + (y / x) ^ 2) * (1 / x)) y :=
          HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y / x)) hdiv
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp [hx, hden]
      have hdC : HasDerivAt F
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ))
            ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) y :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.arctan (t / x) : ℝ) : ℂ) * I)
            (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      rw [← div_eq_mul_inv, eq_div_iff (hne y)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos y).ne']; ring
      · field_simp [(hpos y).ne']; ring
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := d')
      (fun y _ ↦ hderiv y)
      (Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)) c' d')
    rw [hftc]; dsimp only [F]; apply Complex.ext <;> simp
  dsimp only [rectInt]
  rw [hshift_x c, hshift_x d, hshift_y b, hshift_y a]
  change (∫ x : ℝ in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (π : ℂ) * I
  rw [hhoriz hc'.ne, hhoriz hd'.ne', hvert hb'.ne', hvert ha'.ne]
  have h1 : Real.arctan (d' / b') = π / 2 - Real.arctan (b' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hb' hd')
  have h2 : Real.arctan (c' / a') = π / 2 - Real.arctan (a' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha' hc')
  have h3 : Real.arctan (d' / a') = -(π / 2) - Real.arctan (a' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha' hd')
  have h4 : Real.arctan (c' / b') = -(π / 2) - Real.arctan (b' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb' hc')
  apply Complex.ext <;> simp
  · ring
  · linarith

/-- Additivity of `rectInt` for functions continuous on the boundary edges of `[a, b] × [c, d]`. -/
lemma rectInt_add_continuous {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d))
    (hg : ContinuousOn g (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d)) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  have hi : ∀ {h : ℂ → ℂ},
      ContinuousOn h (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) →
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (c : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (d : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) volume c d) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) volume c d) := fun hh ↦
    ⟨(hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable⟩
  obtain ⟨f1, f2, f3, f4⟩ := hi hf
  obtain ⟨g1, g2, g3, g4⟩ := hi hg
  exact rectInt_add f1 f2 f3 f4 g1 g2 g3 g4

/-- Continuity of `(z - p)⁻¹` on the boundary edges of a rectangle avoiding `p`. -/
lemma continuousOn_rectEdges_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹)
      (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_
  have hzp : z = p := sub_eq_zero.mp h0
  subst hzp
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h

end RiemannZeta
