module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import PaperLib.NumberTheory.ZetaMoments.SmoothedPerron
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Conditional Prime-Square Tail Truncation on the Critical Line

Establishes the uniform conditional bound (under `RiemannHypothesis`) on the prime-square tail
`∑_{min(√x, log T) < p ≤ √x} p^{-(1 + 2it)}` for `T ≥ T₀`, `2 ≤ x ≤ T^2`, and `t ∈ [T, 2T]`.
The upper regime `(log T)^10 < u ≤ T` is handled by shifting a difference of truncated Perron
integrals for `-logDeriv riemannZeta` from `Re w = 1 / log T` to `Re w = -1 / 4` using the
conditional vertical bound from `PaperLib.NumberTheory.ZetaMoments.SmoothedPerron`, subtracting
higher prime powers via `Chebyshev.psi_sub_theta_le_mul_sqrt`, and transferring via discrete
summation by parts.

## Main declarations

- `RiemannZeta.exists_norm_sum_vonMangoldt_inv_shift_le_of_rh`: uniform conditional bound on
  `∑ n ∈ Finset.Ioc ⌊(Real.log T) ^ 10⌋₊ ⌊u⌋₊, (Λ n : ℂ) / (n : ℂ) ^ (1 + 2 * t * I)` for
  `(Real.log T) ^ 10 ≤ u ≤ T` and `t ∈ [T, 2 * T]`.
- `RiemannZeta.exists_norm_sum_prime_inv_sq_tail_le_of_rh`: uniform conditional bound on
  `∑_{min(√x, log T) < p ≤ √x} p^{-(1 + 2it)}` for `2 ≤ x ≤ T^2` and `t ∈ [T, 2 * T]`.
- `RiemannZeta.exists_norm_sum_prime_inv_sq_tail_le_of_rh_nonvacuous`: intended-domain
  non-vacuity check exhibiting both nonempty and empty filter instances.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace RiemannZeta

/-! ### Section 1: Elementary bounds and Perron truncation error -/

private lemma ten_le_exp_ten : (10 : ℝ) ≤ Real.exp 10 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2p : (2 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  rw [show Real.exp 10 = Real.exp 1 ^ 10 by rw [← Real.exp_natCast_mul]; norm_num]
  linarith [show (10 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]

private lemma ten_le_log_of_exp_ten_le {T : ℝ} (hT : Real.exp 10 ≤ T) : 10 ≤ Real.log T := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hT

private lemma rpow_inv_log_le_exp_two {T v : ℝ} (hT : Real.exp 10 ≤ T) (hv : 0 < v)
    (hvT : v ≤ T ^ 2) : v ^ (1 / Real.log T) ≤ Real.exp 2 := by
  have hT_pos : 0 < T := (Real.exp_pos 10).trans_le hT
  have hlog_pos : 0 < Real.log T := lt_of_lt_of_le (by norm_num) (ten_le_log_of_exp_ten_le hT)
  have hT2 : (T ^ 2) ^ (1 / Real.log T) = Real.exp 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le, Real.rpow_def_of_pos hT_pos]
    congr 1; push_cast; field_simp [hlog_pos.ne']
  exact (Real.rpow_le_rpow hv.le hvT (div_nonneg zero_le_one hlog_pos.le)).trans_eq hT2

private lemma abs_log_div_ge_of_near {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht_hi : t < 2 * y) :
    |t - y| / (2 * y) ≤ |Real.log (y / t)| := by
  by_cases hty : t ≤ y
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy ht); rw [inv_div] at h1
    rw [abs_of_nonneg (Real.log_nonneg ((one_le_div ht).mpr hty)),
      abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    have h2 := div_le_div_of_nonneg_left (a := y - t) (by linarith) hy (by linarith : y ≤ 2 * y)
    linarith [show (y - t) / y = 1 - t / y by field_simp]
  · push Not at hty
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht hy); rw [inv_div] at h1
    rw [show Real.log (y / t) = -Real.log (t / y) by
        rw [Real.log_div hy.ne' ht.ne', Real.log_div ht.ne' hy.ne']; ring,
      abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hty.le)),
      abs_of_pos (sub_pos.mpr hty)]
    have h2 := div_le_div_of_nonneg_left (a := t - y) (by linarith) ht ht_hi.le
    linarith [show (t - y) / t = 1 - y / t by field_simp]

private lemma sum_near_inv_sub_half_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  rw [show Finset.Icc 1 (2 * N + 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega, Finset.sum_union hdisj]
  have hharm : ∀ K : ℕ, 1 ≤ K → K ≤ N + 1 → (harmonic K : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) :=
    fun K hK1 hKN ↦ (harmonic_le_one_add_log K).trans (by
      linarith [Real.log_le_log (by exact_mod_cast hK1 : (0 : ℝ) < K)
        (by exact_mod_cast hKN : (K : ℝ) ≤ (N : ℝ) + 1)])
  have hleft : ∑ n ∈ Finset.Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤ 2 * (harmonic N : ℝ) :=
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) * ((N + 1 - n : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum fun n hn ↦ by
            have hnN := (Finset.mem_Icc.mp hn).2
            have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
            have : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
            rw [abs_of_neg (by linarith), neg_sub, hcast,
              show (2 : ℝ) * ((N : ℝ) + 1 - n)⁻¹ = (((N : ℝ) + 1 - n) / 2)⁻¹ by field_simp]
            exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_nbij' (fun n ↦ N + 1 - n) (fun k ↦ N + 1 - k)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
            (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
            (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
      _ = 2 * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hright : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      2 * (harmonic (N + 1) : ℝ) :=
    calc _ ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (2 : ℝ) * ((n - N : ℕ) : ℝ)⁻¹ :=
          Finset.sum_le_sum fun n hn ↦ by
            have hn1 := (Finset.mem_Icc.mp hn).1
            have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
            have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn1
            rw [abs_of_pos (by linarith), hcast,
              show (2 : ℝ) * ((n : ℝ) - N)⁻¹ = (((n : ℝ) - N) / 2)⁻¹ by field_simp]
            exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_nbij' (fun n ↦ n - N) (fun k ↦ N + k)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
            (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega)
            (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)
      _ = 2 * (harmonic (N + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  linarith [hharm N (by omega) (by omega), hharm (N + 1) (by omega) le_rfl]

private lemma log_sq_le_four_mul {T : ℝ} (hT : 1 ≤ T) : (Real.log T) ^ 2 ≤ 4 * T := by
  have hT_pos : 0 < T := by linarith
  have h1 : Real.log (Real.sqrt T) ≤ Real.sqrt T := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hT_pos)]
  have h2 : Real.log T = 2 * Real.log (Real.sqrt T) := by
    calc Real.log T = Real.log (Real.sqrt T ^ 2) := by rw [Real.sq_sqrt hT_pos.le]
      _ = 2 * Real.log (Real.sqrt T) := by rw [Real.log_pow]; ring
  calc _ ≤ (2 * Real.sqrt T) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hT) (by linarith) 2
    _ = 4 * T := by rw [mul_pow, Real.sq_sqrt hT_pos.le]; norm_num

private lemma LSeries_term_vonMangoldt_shift (s₀ w : ℂ) (n : ℕ) :
    LSeries.term (fun k : ℕ ↦ (Λ k : ℂ) / (k : ℂ) ^ s₀) w n =
      LSeries.term (fun k : ℕ ↦ (Λ k : ℂ)) (s₀ + w) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn0), div_div]

private lemma LSeriesSummable_vonMangoldt_shift {s₀ w : ℂ} (hre : 1 < (s₀ + w).re) :
    LSeriesSummable (fun k : ℕ ↦ (Λ k : ℂ) / (k : ℂ) ^ s₀) w :=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).congr
    fun n ↦ (LSeries_term_vonMangoldt_shift s₀ w n).symm

private lemma LSeries_vonMangoldt_shift_eq {s₀ w : ℂ} (hre : 1 < (s₀ + w).re) :
    LSeries (fun k : ℕ ↦ (Λ k : ℂ) / (k : ℂ) ^ s₀) w = -logDeriv riemannZeta (s₀ + w) := by
  have heq : LSeries (fun k : ℕ ↦ (Λ k : ℂ) / (k : ℂ) ^ s₀) w =
      LSeries (↗ArithmeticFunction.vonMangoldt) (s₀ + w) :=
    tsum_congr fun n ↦ LSeries_term_vonMangoldt_shift s₀ w n
  rw [heq, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
    logDeriv_apply, neg_div]

private lemma tsum_norm_term_vonMangoldt_le {T Cζ : ℝ} (hT : Real.exp 10 ≤ T)
    (hCζ : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖-logDeriv riemannZeta (1 + η) - (η : ℂ)⁻¹‖ ≤ Cζ) :
    let c : ℝ := 1 / Real.log T
    ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n‖ ≤ Real.log T + max 0 Cζ := by
  intro c
  have hlogT : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  have hc_pos : 0 < c := div_pos zero_lt_one (by linarith)
  have hc_le1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one (by linarith)]; linarith
  have hsumΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((1 + c : ℝ) : ℂ))
    (by simp [hc_pos])
  have hre_eq : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n‖ =
      (LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n).re := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
      have hden : (n : ℂ) ^ ((1 + c : ℝ) : ℂ) = (((n : ℝ) ^ (1 + c) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hden, Complex.div_ofReal_re, Complex.ofReal_re]
  simp_rw [hre_eq]; rw [← Complex.re_tsum hsumΛ]
  have hLS : (∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n) =
      -logDeriv riemannZeta (1 + (c : ℂ)) := by
    change LSeries (↗ArithmeticFunction.vonMangoldt) ((1 + c : ℝ) : ℂ) =
      -logDeriv riemannZeta (1 + (c : ℂ))
    rw [show ((1 + c : ℝ) : ℂ) = 1 + (c : ℂ) by push_cast; rfl,
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [hc_pos]),
      logDeriv_apply, neg_div]
  rw [hLS]
  have hbd := hCζ c hc_pos hc_le1
  have htri := norm_add_le (-logDeriv riemannZeta (1 + (c : ℂ)) - (c : ℂ)⁻¹) (c : ℂ)⁻¹
  rw [sub_add_cancel, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
    show c⁻¹ = Real.log T by dsimp only [c]; rw [one_div, inv_inv]] at htri
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
    (htri.trans (by linarith [le_max_right (0 : ℝ) Cζ]))

private lemma norm_perron_vonMangoldt_inv_tail_le {M : ℕ} {T t Cζ : ℝ}
    (hM : 3 ≤ M) (hT : Real.exp 10 ≤ T) (hM_le : (M : ℝ) + 1 / 2 ≤ T + 1 / 2)
    (hCζ : ∀ η : ℝ, 0 < η → η ≤ 1 → ‖-logDeriv riemannZeta (1 + η) - (η : ℂ)⁻¹‖ ≤ Cζ) :
    let v : ℝ := (M : ℝ) + 1 / 2
    let c : ℝ := 1 / Real.log T
    let s₀ : ℂ := (1 : ℂ) + (2 * (t : ℂ)) * Complex.I
    let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) / (n : ℂ) ^ s₀
    ∑' n : ℕ, ‖f n‖ * ((v / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (v / (n : ℝ))|)) ≤
      Real.exp 2 * (1 + max 0 Cζ) + 600 := by
  intro v c s₀ f
  have hT_pos : 0 < T := (Real.exp_pos 10).trans_le hT
  have hT_ge10 : 10 ≤ T := ten_le_exp_ten.trans hT
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  have hc_pos : 0 < c := div_pos zero_lt_one (by linarith)
  have hc_le1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one (by linarith)]; linarith
  have hv_ge3 : (3 : ℝ) ≤ v := by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp only [v]; linarith
  have hv_pos : 0 < v := by linarith
  have hvc_le := rpow_inv_log_le_exp_two hT hv_pos (by dsimp only [v]; rw [sq]; nlinarith)
  have hv_ne_nat : ∀ n : ℕ, v ≠ (n : ℝ) := fun n hvn ↦ by
    have h2 : (2 * M + 1 : ℕ) = 2 * n := by
      exact_mod_cast (by push_cast; dsimp only [v] at hvn; linarith :
        ((2 * M + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ))
    omega
  have hs₀_re : s₀.re = 1 := by simp [s₀]
  let nearPred : ℕ → Prop := fun n ↦ v / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * v
  let near : Finset ℕ := (Finset.Icc 1 (2 * M + 1)).filter nearPred
  let gFar : ℕ → ℝ := fun n ↦ (Real.exp 2 / (Real.pi * T * Real.log 2)) *
    ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n‖
  let gNear : ℕ → ℝ := fun n ↦
    if n ∈ near then (8 * Real.log (2 * v) / (Real.pi * T)) * |(n : ℝ) - v|⁻¹ else 0
  have hsumΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((1 + c : ℝ) : ℂ))
    (by simp [hc_pos])
  have hsum_gFar : Summable gFar := (summable_norm_iff.mpr hsumΛ).mul_left _
  have hsum_gNear : Summable gNear :=
    summable_of_ne_finset_zero (s := near) fun n hn ↦ by simp [gNear, hn]
  have hlog2v_nn : 0 ≤ Real.log (2 * v) := Real.log_nonneg (by linarith)
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((v / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (v / (n : ℝ))|)) ≤
        gFar n + gNear n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0_not : (0 : ℕ) ∉ near := fun h ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
      simp only [f, gNear, h0_not, ↓reduceIte, ArithmeticFunction.map_zero, Complex.ofReal_zero,
        zero_div, norm_zero, Nat.cast_zero, div_zero, zero_mul, add_zero]; positivity
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hnorm_fn : ‖f n‖ = Λ n / (n : ℝ) := by
        dsimp only [f]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos hn_ge1, hs₀_re, Real.rpow_one]
      by_cases hmem : n ∈ near
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (norm_nonneg _)) ?_
        dsimp only [gNear]; simp only [hmem, ↓reduceIte]
        have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hmem
        have hfn_bd : ‖f n‖ ≤ 2 * Real.log (2 * v) / v := by
          rw [hnorm_fn]; exact (div_le_div₀ hlog2v_nn (ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log hn_pos hhi.le)) (by positivity) hlo.le).trans_eq
            (by field_simp [hv_pos.ne'])
        have hratio_le : (v / (n : ℝ)) ^ c ≤ 2 :=
          (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hn_pos).mpr (by linarith))
            hc_pos.le).trans
            ((Real.rpow_le_rpow_of_exponent_le one_le_two hc_le1).trans_eq (Real.rpow_one 2))
        have habs_pos : 0 < |(n : ℝ) - v| := abs_pos.mpr (sub_ne_zero.mpr (hv_ne_nat n).symm)
        have hden_le := inv_anti₀ (by positivity : 0 < Real.pi * T * (|(n : ℝ) - v| / (2 * v)))
          (mul_le_mul_of_nonneg_left (abs_log_div_ge_of_near hv_pos hn_pos hhi) (by positivity))
        calc _ ≤ (2 * Real.log (2 * v) / v) * (2 * (Real.pi * T * (|(n : ℝ) - v| / (2 * v)))⁻¹) :=
              by rw [div_eq_mul_inv]; exact mul_le_mul hfn_bd (mul_le_mul hratio_le hden_le
                (by positivity) (by norm_num)) (by positivity) (by positivity)
          _ = (8 * Real.log (2 * v) / (Real.pi * T)) * |(n : ℝ) - v|⁻¹ := by
              field_simp [hv_pos.ne', hT_pos.ne', Real.pi_ne_zero, habs_pos.ne']; ring
      · refine le_add_of_le_of_nonneg ?_ (by dsimp only [gNear]; simp [hmem])
        have hfar : (n : ℝ) ≤ v / 2 ∨ 2 * v ≤ (n : ℝ) := by
          by_contra hcon; push Not at hcon; apply hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_ge1, ?_⟩, hcon⟩
          have h2v : 2 * v = (2 * M + 1 : ℕ) := by dsimp only [v]; push_cast; ring
          exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (n : ℝ) < (2 * M + 1 : ℕ)))
        have hlog_ge : Real.log 2 ≤ |Real.log (v / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
              (le_abs_self _)
          · rw [show Real.log (v / (n : ℝ)) = -Real.log ((n : ℝ) / v) by
              rw [Real.log_div hv_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hv_pos.ne']; ring,
              abs_neg]
            exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hv_pos).mpr (by linarith))).trans
              (le_abs_self _)
        have hnorm_term : ‖LSeries.term (fun k ↦ (Λ k : ℂ)) ((1 + c : ℝ) : ℂ) n‖ =
            Λ n / (n : ℝ) ^ (1 + c) := by
          rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos hn_ge1, Complex.ofReal_re]
        dsimp only [gFar]; rw [hnorm_fn, hnorm_term, Real.div_rpow hv_pos.le hn_pos.le]
        calc _ ≤ (Λ n / (n : ℝ)) * (Real.exp 2 / (n : ℝ) ^ c / (Real.pi * T * Real.log 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
                (div_le_div_of_nonneg_right hvc_le (by positivity)) (by positivity)
                (mul_le_mul_of_nonneg_left hlog_ge (by positivity)))
                (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hn_pos.le)
          _ = Real.exp 2 / (Real.pi * T * Real.log 2) * (Λ n / ((n : ℝ) * (n : ℝ) ^ c)) := by ring
          _ = Real.exp 2 / (Real.pi * T * Real.log 2) * (Λ n / (n : ℝ) ^ (1 + c)) := by
              rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hsplit_le := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
    (hsum_gFar.add hsum_gNear)).tsum_le_tsum hterm_le (hsum_gFar.add hsum_gNear)
  rw [hsum_gFar.tsum_add hsum_gNear] at hsplit_le
  have hfar_bd : ∑' n : ℕ, gFar n ≤ Real.exp 2 * (1 + max 0 Cζ) := by
    have hpi_log2 : (1 : ℝ) ≤ Real.pi * Real.log 2 := by
      have := Real.pi_gt_three; have : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hlogT_le_T : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    dsimp only [gFar]; rw [tsum_mul_left]
    calc _ ≤ (Real.exp 2 / T) * (Real.log T + max 0 Cζ) :=
          mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos 2).le hT_pos (by nlinarith))
            (tsum_norm_term_vonMangoldt_le hT hCζ) (tsum_nonneg fun _ ↦ norm_nonneg _)
            (by positivity)
      _ = Real.exp 2 * ((Real.log T + max 0 Cζ) / T) := by ring
      _ ≤ Real.exp 2 * (1 + max 0 Cζ) := mul_le_mul_of_nonneg_left (by
          rw [add_div]; exact add_le_add ((div_le_one hT_pos).mpr hlogT_le_T)
            (div_le_self (le_max_left 0 Cζ) (by linarith))) (Real.exp_pos 2).le
  have hnear_bd : ∑' n : ℕ, gNear n ≤ 600 := by
    rw [tsum_eq_sum (s := near) (fun n hn ↦ by simp [gNear, hn]),
      show ∑ n ∈ near, gNear n = (8 * Real.log (2 * v) / (Real.pi * T)) *
        ∑ n ∈ near, |(n : ℝ) - v|⁻¹ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by simp [gNear, hn]]
    have hsub_le := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset nearPred _)
      (f := fun n : ℕ ↦ |(n : ℝ) - v|⁻¹) fun _ _ _ ↦ by positivity).trans
      (sum_near_inv_sub_half_le M hM)
    have hlog2v : Real.log (2 * v) ≤ 2 * Real.log T := by
      calc Real.log (2 * v) ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by positivity) (by dsimp only [v]; rw [sq]; nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    have hlogM1 : 1 + Real.log ((M : ℝ) + 1) ≤ 3 * Real.log T := by
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) + 1)
        (by dsimp only [v]; linarith : (M : ℝ) + 1 ≤ 2 * v)]
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    calc _ ≤ (8 * (2 * Real.log T) / (3 * T)) * (4 * (3 * Real.log T)) :=
          mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith))
            (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 64 * ((Real.log T) ^ 2 / T) := by ring
      _ ≤ 64 * 4 := by gcongr; rw [div_le_iff₀ hT_pos]; exact log_sq_le_four_mul (by linarith)
      _ ≤ 600 := by norm_num
  exact hsplit_le.trans (add_le_add hfar_bd hnear_bd)

/-! ### Section 2: Difference kernel and contour shift under `RiemannHypothesis` -/

private noncomputable def diffKernel (a b : ℝ) (w : ℂ) : ℂ :=
  dslope (fun s : ℂ ↦ (b : ℂ) ^ s) 0 w - dslope (fun s : ℂ ↦ (a : ℂ) ^ s) 0 w

private lemma differentiable_diffKernel {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Differentiable ℂ (diffKernel a b) := by
  have hd : ∀ x : ℝ, x ≠ 0 → Differentiable ℂ (dslope (fun s : ℂ ↦ (x : ℂ) ^ s) 0) :=
    fun x hx ↦ differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).2
      (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx))).differentiableOn)
  exact (hd b hb).sub (hd a ha)

private lemma diffKernel_eq_of_ne_zero (a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    diffKernel a b w = ((b : ℂ) ^ w - (a : ℂ) ^ w) / w := by
  rw [diffKernel, dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field,
    Complex.cpow_zero, Complex.cpow_zero, sub_zero]; ring

private lemma diffKernel_eq_perronIntegrand_sub {a b c y : ℝ} (hc : c ≠ 0) :
    diffKernel a b ((c : ℂ) + (y : ℂ) * I) =
      TauCeti.perronIntegrand b c y - TauCeti.perronIntegrand a c y := by
  have hne : (c : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ hc (by simpa using congrArg Complex.re h)
  rw [diffKernel_eq_of_ne_zero a b hne, TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
  ring

private lemma differentiableAt_neg_logDeriv_riemannZeta_of_rh (hRH : RiemannHypothesis) {z : ℂ}
    (hre : (3 / 4 : ℝ) ≤ z.re) (him : 2 ≤ |z.im|) :
    DifferentiableAt ℂ (fun w ↦ -logDeriv riemannZeta w) z := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
  have hζz : riemannZeta z ≠ 0 := by
    rcases le_or_gt 1 z.re with h1 | h1
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · intro h0
      have hnot_triv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
        rintro ⟨n, hn⟩; have hre' := congrArg Complex.re hn; simp at hre'
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [hRH z h0 hnot_triv hz1]
  rw [show (fun w ↦ -logDeriv riemannZeta w) = fun w ↦ -(deriv riemannZeta w / riemannZeta w)
      from funext fun w ↦ by rw [logDeriv_apply]]
  exact ((analyticOn_riemannZeta z hz1).deriv.differentiableAt.div
    (differentiableAt_riemannZeta hz1) hζz).neg

private lemma continuousAt_neg_logDeriv_riemannZeta_of_one_lt_re {z : ℂ} (hre : 1 < z.re) :
    ContinuousAt (fun w ↦ -logDeriv riemannZeta w) z := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hre; linarith
  have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre.le
  rw [show (fun w ↦ -logDeriv riemannZeta w) = fun w ↦ -(deriv riemannZeta w / riemannZeta w)
      from funext fun w ↦ by rw [logDeriv_apply]]
  exact ((analyticOn_riemannZeta z hz1).deriv.differentiableAt.div
    (differentiableAt_riemannZeta hz1) hζz).neg.continuousAt

private lemma integral_inv_norm_neg_quarter_add_mul_I_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y in (-T)..T, ‖(-1 / 4 : ℂ) + (y : ℂ) * I‖⁻¹ ≤ 8 + 2 * Real.log T := by
  let g : ℝ → ℝ := fun y ↦ ‖(-1 / 4 : ℂ) + (y : ℂ) * I‖⁻¹
  have hcont : Continuous g :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun y ↦
      norm_ne_zero_iff.mpr fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have h1 : ∫ y in (-T)..T, g y =
      (∫ y in (-T)..(-1), g y) + (∫ y in (-1 : ℝ)..1, g y) + ∫ y in (1 : ℝ)..T, g y := by
    have hA := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-T) (-1))
      (hcont.intervalIntegrable (μ := volume) (-1) 1)
    have hB := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-T) 1)
      (hcont.intervalIntegrable (μ := volume) 1 T)
    linarith
  have hmid : ∫ y in (-1 : ℝ)..1, g y ≤ 8 := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := -1) (b := 1)
      (C := 4) fun y _ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (by
          simpa [abs_div, abs_neg] using
            Complex.abs_re_le_norm ((-1 / 4 : ℂ) + (y : ℂ) * I))).trans_eq (by norm_num)
    have hnn := intervalIntegral.integral_nonneg (f := g) (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (by norm_num) fun y _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn] at hint; norm_num at hint; exact hint
  have hpos : ∫ y in (1 : ℝ)..T, g y ≤ Real.log T :=
    (intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable 1 T)
      (ContinuousOn.intervalIntegrable fun y hy ↦ by
        rw [Set.uIcc_of_le hT] at hy
        exact (continuousAt_inv₀ (by linarith [hy.1])).continuousWithinAt)
      fun y hy ↦ inv_anti₀ (lt_of_lt_of_le zero_lt_one hy.1) (by
        simpa [abs_of_pos (lt_of_lt_of_le zero_lt_one hy.1)] using
          Complex.abs_im_le_norm ((-1 / 4 : ℂ) + (y : ℂ) * I))).trans_eq
      (by rw [integral_inv_of_pos zero_lt_one (by linarith), div_one])
  have hneg : ∫ y in (-T)..(-1), g y = ∫ y in (1 : ℝ)..T, g y := by
    rw [show ∫ y in (-T)..(-1), g y = ∫ y in (1 : ℝ)..T, g (-y) by
      simpa only [neg_neg] using (intervalIntegral.integral_comp_neg g (a := 1) (b := T)).symm]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hconj : (-1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * I =
        starRingEnd ℂ ((-1 / 4 : ℂ) + (y : ℂ) * I) := by apply Complex.ext <;> simp [map_ofNat]
    dsimp only [g]; rw [hconj, Complex.norm_conj]
  change ∫ y in (-T)..T, g y ≤ 8 + 2 * Real.log T; linarith

private lemma norm_perron_diff_left_le {T u₀ y₁ C_rh : ℝ} {s₀ : ℂ}
    (hT : Real.exp 10 ≤ T) (hu₀_pos : 0 < u₀) (hu₀_le : u₀ ≤ y₁)
    (hu₀_lower : (Real.log T) ^ 10 / 2 ≤ u₀) (hC_rh_pos : 0 < C_rh)
    (hld_bd : ∀ y ∈ Set.Ioc (-T) T,
      ‖-logDeriv riemannZeta (s₀ + ((-1 / 4 : ℂ) + (y : ℂ) * I))‖ ≤ 2 * C_rh * Real.log T) :
    ‖∫ y in (-T)..T, (-logDeriv riemannZeta (s₀ + ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        diffKernel u₀ y₁ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 72 * C_rh := by
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hu₀_pos hu₀_le
  have hT_ge10 : 10 ≤ T := ten_le_exp_ten.trans hT
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  have hlogT_pos : 0 < Real.log T := by linarith
  have hu₀_pow : u₀ ^ (-(1 / 4 : ℝ)) ≤ 2 * (Real.log T) ^ (-(5 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (Real.log T) ^ 10 / 2) hu₀_lower
      (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    have h2 : ((Real.log T) ^ 10 / 2) ^ (-(1 / 4 : ℝ)) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log T) ^ (-(5 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one 2,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (Real.log T) 10,
        ← Real.rpow_mul hlogT_pos.le]; norm_num; ring
    have h3 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    linarith [mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hlogT_pos.le (-(5 / 2 : ℝ)))]
  let M_left : ℝ := (2 * C_rh * Real.log T) * (4 * (Real.log T) ^ (-(5 / 2 : ℝ)))
  have hmaj : Continuous fun y : ℝ ↦ M_left * ‖(-1 / 4 : ℂ) + (y : ℂ) * I‖⁻¹ :=
    continuous_const.mul ((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀ fun y ↦
        norm_ne_zero_iff.mpr fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
  have hnorm_pt : ∀ y ∈ Set.Ioc (-T) T,
      ‖(-logDeriv riemannZeta (s₀ + ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          diffKernel u₀ y₁ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        M_left * ‖(-1 / 4 : ℂ) + (y : ℂ) * I‖⁻¹ := fun y hy ↦ by
    set w : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
    have hw_ne : w ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [w] at this
    have hker : ‖diffKernel u₀ y₁ w‖ ≤ (4 * (Real.log T) ^ (-(5 / 2 : ℝ))) * ‖w‖⁻¹ := by
      rw [diffKernel_eq_of_ne_zero u₀ y₁ hw_ne, norm_div, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 := norm_sub_le ((y₁ : ℂ) ^ w) ((u₀ : ℂ) ^ w)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy₁_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hu₀_pos, show w.re = -1 / 4 by simp [w]] at h1
      have hy1_u0 := Real.rpow_le_rpow_of_nonpos hu₀_pos hu₀_le (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      linarith
    rw [norm_mul]
    exact (mul_le_mul (hld_bd y hy) hker (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp only [M_left]; ring)
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Eventually.of_forall hnorm_pt) (hmaj.intervalIntegrable (μ := volume) (-T) T)
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hint_inv := (integral_inv_norm_neg_quarter_add_mul_I_le (by linarith : 1 ≤ T)).trans
    (by linarith : 8 + 2 * Real.log T ≤ 3 * Real.log T)
  have hpow_comb : Real.log T * (Real.log T) ^ (-(5 / 2 : ℝ)) * Real.log T =
      (Real.log T) ^ (-(1 / 2 : ℝ)) := by
    calc _ = (Real.log T) ^ (1 : ℝ) * (Real.log T) ^ (-(5 / 2 : ℝ)) * (Real.log T) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (Real.log T) ^ (1 + -(5 / 2 : ℝ) + 1) := by
          rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
      _ = (Real.log T) ^ (-(1 / 2 : ℝ)) := by norm_num
  calc _ ≤ M_left * ∫ y in (-T)..T, ‖(-1 / 4 : ℂ) + (y : ℂ) * I‖⁻¹ := hint_bd
    _ ≤ M_left * (3 * Real.log T) := mul_le_mul_of_nonneg_left hint_inv (by positivity)
    _ = 24 * C_rh * (Real.log T) ^ (-(1 / 2 : ℝ)) := by
        rw [← hpow_comb]; dsimp only [M_left]; ring
    _ ≤ 24 * C_rh * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)) (by positivity)
    _ ≤ 72 * C_rh := by linarith

private lemma norm_perron_diff_integral_le_of_rh (hRH : RiemannHypothesis) {T t u₀ y₁ C_rh : ℝ}
    (hT : Real.exp 10 ≤ T) (ht_lo : T ≤ t) (ht_hi : t ≤ 2 * T)
    (hu₀_pos : 0 < u₀) (hu₀_le : u₀ ≤ y₁) (hy₁_le : y₁ ≤ T + 1 / 2)
    (hu₀_lower : (Real.log T) ^ 10 / 2 ≤ u₀) (hC_rh_pos : 0 < C_rh)
    (hC_rh : ∀ z : ℂ, (3 / 4 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖logDeriv riemannZeta z‖ ≤ C_rh * Real.log (|z.im| + 2)) :
    let c : ℝ := 1 / Real.log T
    let s₀ : ℂ := (1 : ℂ) + (2 * (t : ℂ)) * Complex.I
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y in (-T)..T,
          (-logDeriv riemannZeta (s₀ + ((c : ℂ) + (y : ℂ) * I))) *
            diffKernel u₀ y₁ ((c : ℂ) + (y : ℂ) * I)‖ ≤
      (2 * Real.exp 2 + 12) * C_rh := by
  intro c s₀
  have hT_pos : 0 < T := (Real.exp_pos 10).trans_le hT
  have hT_ge10 : 10 ≤ T := ten_le_exp_ten.trans hT
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  have hc_pos : 0 < c := div_pos zero_lt_one (by linarith)
  have hc_le : c ≤ 1 / 4 := by dsimp only [c]; rw [div_le_iff₀ (by linarith)]; linarith
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hu₀_pos hu₀_le
  have hy₁_c := rpow_inv_log_le_exp_two hT hy₁_pos (by rw [sq]; nlinarith)
  have hu₀_ge1 : 1 ≤ u₀ := by
    have : (10 : ℝ) ^ 10 ≤ (Real.log T) ^ 10 := by gcongr
    linarith
  have hy₁_ge1 : 1 ≤ y₁ := hu₀_ge1.trans hu₀_le
  let G : ℂ → ℂ := fun w ↦ (-logDeriv riemannZeta (s₀ + w)) * diffKernel u₀ y₁ w
  have hrect_im : ∀ w ∈ Set.uIcc (-1 / 4 : ℝ) c ×ℂ Set.uIcc (-T) T,
      (3 / 4 : ℝ) ≤ (s₀ + w).re ∧ T ≤ (s₀ + w).im ∧ (s₀ + w).im ≤ 5 * T := fun w hw ↦ by
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    have hsre : (s₀ + w).re = 1 + w.re := by simp [s₀]
    have hsim : (s₀ + w).im = 2 * t + w.im := by simp [s₀]
    exact ⟨by linarith [hw.1.1], by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hG_diff : DifferentiableOn ℂ G (Set.uIcc (-1 / 4 : ℝ) c ×ℂ Set.uIcc (-T) T) :=
    fun w hw ↦ by
      obtain ⟨hre, him_lo, _⟩ := hrect_im w hw
      have him2 : 2 ≤ |(s₀ + w).im| := by rw [abs_of_nonneg (by linarith)]; linarith
      exact ((differentiableAt_neg_logDeriv_riemannZeta_of_rh hRH hre him2).comp w
        (differentiableAt_id.const_add s₀) |>.mul
        (differentiable_diffKernel hu₀_pos.ne' hy₁_pos.ne' w)).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-1 / 4 : ℂ) + (-T : ℝ) * I) ((c : ℂ) + (T : ℂ) * I) (by simpa using hG_diff)
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero, Complex.add_im, Complex.neg_im, Complex.div_ofNat_im,
    Complex.one_im, zero_div, neg_zero, Complex.mul_im, zero_add, Complex.ofReal_neg,
    smul_eq_mul] at hcauchy
  let I_bot := ∫ σ in (-1 / 4 : ℝ)..c, G ((σ : ℂ) + (-T : ℝ) * I)
  let I_top := ∫ σ in (-1 / 4 : ℝ)..c, G ((σ : ℂ) + (T : ℂ) * I)
  let I_right := ∫ y in (-T)..T, G ((c : ℂ) + (y : ℂ) * I)
  let I_left := ∫ y in (-T)..T, G ((-1 / 4 : ℂ) + (y : ℂ) * I)
  have hsplit : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right =
      (2 * (Real.pi : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    have hI_right : I * I_right = I_top - I_bot + I * I_left := by
      have hcauchy' : I_bot - I_top + I * I_right - I * I_left = 0 := by
        simpa [I_bot, I_top, I_right, I_left] using hcauchy
      linear_combination hcauchy'
    have hmul := congrArg (fun v ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * v) hI_right
    rwa [show (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_right) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right
      by push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]] at hmul
  have hld_bd : ∀ w ∈ Set.uIcc (-1 / 4 : ℝ) c ×ℂ Set.uIcc (-T) T,
      ‖-logDeriv riemannZeta (s₀ + w)‖ ≤ 2 * C_rh * Real.log T := fun w hw ↦ by
    obtain ⟨hre, him_lo, him_hi⟩ := hrect_im w hw
    have him2 : 2 ≤ |(s₀ + w).im| := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [norm_neg]
    have hlog_le : Real.log (|(s₀ + w).im| + 2) ≤ 2 * Real.log T := by
      have habs : |(s₀ + w).im| + 2 ≤ T ^ 2 := by rw [abs_of_nonneg (by linarith)]; nlinarith
      calc _ ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) habs
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    calc _ ≤ C_rh * Real.log (|(s₀ + w).im| + 2) := hC_rh (s₀ + w) hre him2
      _ ≤ 2 * C_rh * Real.log T := by nlinarith
  have hhoriz : ∀ y : ℝ, |y| = T →
      ‖∫ σ in (-1 / 4 : ℝ)..c, G ((σ : ℂ) + (y : ℂ) * I)‖ ≤ 4 * Real.exp 2 * C_rh := fun y hy ↦ by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ : ℝ ↦ G ((σ : ℂ) + (y : ℂ) * I)) (a := -1 / 4) (b := c)
      (C := (2 * C_rh * Real.log T) * (2 * Real.exp 2 / T)) fun σ hσ ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hσ
        set w : ℂ := (σ : ℂ) + (y : ℂ) * I
        have hwre : w.re = σ := by simp [w]
        have hwim : w.im = y := by simp [w]
        have hw_mem : w ∈ Set.uIcc (-1 / 4 : ℝ) c ×ℂ Set.uIcc (-T) T := by
          rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact ⟨⟨hwre ▸ hσ.1.le, hwre ▸ hσ.2⟩, hwim ▸ abs_le.mp hy.le⟩
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; rw [hwim, Complex.zero_im] at this
          rw [this, abs_zero] at hy; linarith
        have hw_norm : T ≤ ‖w‖ := by
          have h := Complex.abs_im_le_norm w; rw [hwim, hy] at h; exact h
        have hker : ‖diffKernel u₀ y₁ w‖ ≤ 2 * Real.exp 2 / T := by
          rw [diffKernel_eq_of_ne_zero u₀ y₁ hw_ne, norm_div]
          have h1 := norm_sub_le ((y₁ : ℂ) ^ w) ((u₀ : ℂ) ^ w)
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy₁_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hu₀_pos, hwre] at h1
          have hy1_bd := (Real.rpow_le_rpow_of_exponent_le hy₁_ge1 hσ.2).trans hy₁_c
          have hu0_bd := (Real.rpow_le_rpow_of_exponent_le hu₀_ge1 hσ.2).trans
            ((Real.rpow_le_rpow hu₀_pos.le hu₀_le hc_pos.le).trans hy₁_c)
          exact div_le_div₀ (by positivity) (by linarith) hT_pos hw_norm
        rw [show G w = (-logDeriv riemannZeta (s₀ + w)) * diffKernel u₀ y₁ w from rfl, norm_mul]
        exact mul_le_mul (hld_bd w hw_mem) hker (norm_nonneg _) (by positivity)
    have hlen : |c - (-1 / 4 : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlogT_le_T : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
    calc _ ≤ (2 * C_rh * Real.log T) * (2 * Real.exp 2 / T) * 1 :=
          hint.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
      _ = 4 * Real.exp 2 * C_rh * (Real.log T / T) := by ring
      _ ≤ 4 * Real.exp 2 * C_rh := by
          simpa using mul_le_mul_of_nonneg_left ((div_le_one hT_pos).mpr hlogT_le_T) (by positivity)
  have hbot : ‖I_bot‖ ≤ 4 * Real.exp 2 * C_rh := hhoriz (-T) (by rw [abs_neg, abs_of_pos hT_pos])
  have htop : ‖I_top‖ ≤ 4 * Real.exp 2 * C_rh := hhoriz T (abs_of_pos hT_pos)
  have hleft : ‖I_left‖ ≤ 72 * C_rh := norm_perron_diff_left_le hT hu₀_pos hu₀_le hu₀_lower
    hC_rh_pos fun y hy ↦ hld_bd ((-1 / 4 : ℂ) + (y : ℂ) * I) (by
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -1 / 4 := by simp
      have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
      exact ⟨⟨by rw [hre], by rw [hre]; linarith⟩,
        ⟨by rw [him]; exact hy.1.le, by rw [him]; exact hy.2⟩⟩)
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hedges : ‖I_top - I_bot + I * I_left‖ ≤ 8 * Real.exp 2 * C_rh + 72 * C_rh := by
    have h1 := (norm_add_le (I_top - I_bot) (I * I_left)).trans
      (add_le_add (norm_sub_le I_top I_bot) (by rw [norm_mul, Complex.norm_I, one_mul]))
    linarith
  have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  rw [hsplit, norm_mul, hnorm_2piI]
  calc _ ≤ (2 * 3)⁻¹ * (8 * Real.exp 2 * C_rh + 72 * C_rh) :=
        mul_le_mul (inv_anti₀ (by norm_num) (by linarith)) hedges (norm_nonneg _) (by positivity)
    _ ≤ (2 * Real.exp 2 + 12) * C_rh := by nlinarith [Real.exp_pos 2]

/-! ### Section 3: Conditional von Mangoldt shifted sum bound -/

/-- Under `RiemannHypothesis`, the shifted von Mangoldt sum
`∑ n ∈ Finset.Ioc ⌊(Real.log T) ^ 10⌋₊ ⌊u⌋₊, (Λ n : ℂ) / (n : ℂ) ^ (1 + 2 * t * I)` is bounded
by an absolute constant uniformly for `T ≥ T₀`, `(Real.log T) ^ 10 ≤ u ≤ T`, and
`t ∈ [T, 2 * T]`. -/
theorem exists_norm_sum_vonMangoldt_inv_shift_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ u ∈ Set.Icc ((Real.log T) ^ 10) T, ∀ t ∈ Set.Icc T (2 * T),
        ‖∑ n ∈ Finset.Ioc ⌊(Real.log T) ^ 10⌋₊ ⌊u⌋₊,
          (Λ n : ℂ) / (n : ℂ) ^ ((1 : ℂ) + (2 * (t : ℂ)) * Complex.I)‖ ≤ C := by
  obtain ⟨C_rh, hC_rh_pos, hC_rh⟩ :=
    exists_norm_logDeriv_riemannZeta_le_of_re_ge_three_fourths_of_rh hRH
  obtain ⟨C_ζ, hC_ζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  set C_tail : ℝ := Real.exp 2 * (1 + max 0 C_ζ) + 600
  refine ⟨2 * C_tail + (2 * Real.exp 2 + 12) * C_rh, by positivity, Real.exp 10, ten_le_exp_ten,
    fun T hT u hu t ht ↦ ?_⟩
  have hT_pos : 0 < T := (Real.exp_pos 10).trans_le hT
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  set U₀ : ℝ := (Real.log T) ^ 10
  have hU₀_ge : (10 : ℝ) ^ 10 ≤ U₀ := by dsimp only [U₀]; gcongr
  set M₀ : ℕ := ⌊U₀⌋₊; set M₁ : ℕ := ⌊u⌋₊
  have hM₀_le : M₀ ≤ M₁ := Nat.floor_mono hu.1
  have hM₀_ge3 : 3 ≤ M₀ := by
    rw [Nat.le_floor_iff (by positivity)]; exact le_trans (by norm_num) hU₀_ge
  set u₀ : ℝ := (M₀ : ℝ) + 1 / 2; set y₁ : ℝ := (M₁ : ℝ) + 1 / 2
  have hu₀_pos : 0 < u₀ := by positivity
  have hy₁_pos : 0 < y₁ := by positivity
  have hu₀_le_y₁ : u₀ ≤ y₁ := by
    have : (M₀ : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr hM₀_le; dsimp only [u₀, y₁]; linarith
  have hy₁_le : y₁ ≤ T + 1 / 2 := by
    have h1 : (M₁ : ℝ) ≤ u := Nat.floor_le (by linarith [hu.1, hU₀_ge])
    dsimp only [y₁]; linarith [hu.2]
  have hu₀_le : u₀ ≤ T + 1 / 2 := hu₀_le_y₁.trans hy₁_le
  have hu₀_lower : U₀ / 2 ≤ u₀ := by
    have h1 : U₀ < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one U₀; dsimp only [u₀]; linarith
  set c : ℝ := 1 / Real.log T
  have hc_pos : 0 < c := div_pos zero_lt_one (by linarith)
  set s₀ : ℂ := (1 : ℂ) + (2 * (t : ℂ)) * Complex.I
  let f : ℕ → ℂ := fun n ↦ (Λ n : ℂ) / (n : ℂ) ^ s₀
  have hsumf : LSeriesSummable f (c : ℂ) := LSeriesSummable_vonMangoldt_shift (by simp [s₀, hc_pos])
  have hv_ne_nat : ∀ (M : ℕ) (n : ℕ), (M : ℝ) + 1 / 2 ≠ (n : ℝ) := fun M n hvn ↦ by
    have h2 : (2 * M + 1 : ℕ) = 2 * n := by
      exact_mod_cast (by push_cast; linarith : ((2 * M + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ))
    omega
  have hIco_eq : ∀ M : ℕ, Finset.Ico 1 ⌈(M : ℝ) + 1 / 2⌉₊ = Finset.Icc 1 M := fun M ↦ by
    have hceil : ⌈(M : ℝ) + 1 / 2⌉₊ = M + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero M)]; push_cast; constructor <;> linarith
    rw [hceil]; ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hperr_u₀ := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (f := f) (T := T)
    hu₀_pos hc_pos hT_pos (fun n _ ↦ hv_ne_nat M₀ n) hsumf
  have hperr_y₁ := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (f := f) (T := T)
    hy₁_pos hc_pos hT_pos (fun n _ ↦ hv_ne_nat M₁ n) hsumf
  rw [hIco_eq M₀] at hperr_u₀; rw [hIco_eq M₁] at hperr_y₁
  have hsum_diff : (∑ n ∈ Finset.Icc 1 M₁, f n) - (∑ n ∈ Finset.Icc 1 M₀, f n) =
      ∑ n ∈ Finset.Ioc M₀ M₁, f n := by
    rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hM₀_le)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  let intV : ℝ → ℂ := fun v ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y in (-T)..T, LSeries f ((c : ℂ) + (y : ℂ) * I) * TauCeti.perronIntegrand v c y
  have hint_diff : intV y₁ - intV u₀ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-T)..T, (-logDeriv riemannZeta (s₀ + ((c : ℂ) + (y : ℂ) * I))) *
        diffKernel u₀ y₁ ((c : ℂ) + (y : ℂ) * I) := by
    have hL_cont :
        Continuous fun y : ℝ ↦ -logDeriv riemannZeta (s₀ + ((c : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (continuousAt_neg_logDeriv_riemannZeta_of_one_lt_re (by simp [s₀, hc_pos])).comp
          (by fun_prop : Continuous fun y' : ℝ ↦ s₀ + ((c : ℂ) + (y' : ℂ) * I)).continuousAt
    have hint_v : ∀ v : ℝ, v ≠ 0 →
        IntervalIntegrable (fun y : ℝ ↦ LSeries f ((c : ℂ) + (y : ℂ) * I) *
          TauCeti.perronIntegrand v c y) volume (-T) T := fun v hv ↦ by
      rw [show (fun y : ℝ ↦ LSeries f ((c : ℂ) + (y : ℂ) * I) * TauCeti.perronIntegrand v c y) =
          fun y : ℝ ↦ (-logDeriv riemannZeta (s₀ + ((c : ℂ) + (y : ℂ) * I))) *
            TauCeti.perronIntegrand v c y from funext fun y ↦ by
          rw [LSeries_vonMangoldt_shift_eq (by simp [s₀, hc_pos])]]
      exact (hL_cont.mul (TauCeti.continuous_perronIntegrand hv hc_pos.ne')).intervalIntegrable
        (-T) T
    dsimp only [intV]
    rw [← mul_sub, ← intervalIntegral.integral_sub (hint_v y₁ hy₁_pos.ne') (hint_v u₀ hu₀_pos.ne')]
    congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [LSeries_vonMangoldt_shift_eq (by simp [s₀, hc_pos]),
      diffKernel_eq_perronIntegrand_sub hc_pos.ne']; ring
  have h1 := hperr_y₁.trans (norm_perron_vonMangoldt_inv_tail_le (hM₀_ge3.trans hM₀_le) hT hy₁_le
    hC_ζ (t := t))
  have h2 := hperr_u₀.trans (norm_perron_vonMangoldt_inv_tail_le hM₀_ge3 hT hu₀_le hC_ζ (t := t))
  have h3 : ‖intV y₁ - intV u₀‖ ≤ (2 * Real.exp 2 + 12) * C_rh := by
    rw [hint_diff]; exact norm_perron_diff_integral_le_of_rh hRH hT ht.1 ht.2 hu₀_pos hu₀_le_y₁
      hy₁_le hu₀_lower hC_rh_pos hC_rh
  have hdecomp : ∑ n ∈ Finset.Ioc M₀ M₁, f n =
      (intV y₁ - intV u₀) - (intV y₁ - ∑ n ∈ Finset.Icc 1 M₁, f n) +
        (intV u₀ - ∑ n ∈ Finset.Icc 1 M₀, f n) := by rw [← hsum_diff]; ring
  rw [show (∑ n ∈ Finset.Ioc M₀ M₁, (Λ n : ℂ) / (n : ℂ) ^ s₀) = ∑ n ∈ Finset.Ioc M₀ M₁, f n
      from rfl, hdecomp]
  have hna := norm_add_le ((intV y₁ - intV u₀) - (intV y₁ - ∑ n ∈ Finset.Icc 1 M₁, f n))
    (intV u₀ - ∑ n ∈ Finset.Icc 1 M₀, f n)
  have hns := norm_sub_le (intV y₁ - intV u₀) (intV y₁ - ∑ n ∈ Finset.Icc 1 M₁, f n)
  linarith

/-! ### Section 4: Prime-power reduction, summation by parts, and prime-square tail -/

private lemma sum_by_parts_identity {R : Type*} [CommRing R] (M₀ M₁ : ℕ) (hM : M₀ ≤ M₁)
    (a : ℕ → R) (w : ℕ → R) :
    let S : ℕ → R := fun N ↦ ∑ k ∈ Finset.Ioc M₀ N, a k
    ∑ k ∈ Finset.Ioc M₀ M₁, w k * a k =
      w M₁ * S M₁ + ∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1)) * S k := by
  intro S
  induction M₁, hM using Nat.le_induction with
  | base => simp [S]
  | succ k hk ih =>
    have hIoc : Finset.Ioc M₀ (k + 1) = insert (k + 1) (Finset.Ioc M₀ k) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Ioc M₀ k := by simp
    have ha_eq : a (k + 1) = S (k + 1) - S k := by
      dsimp only [S]; rw [hIoc, Finset.sum_insert hnot]; ring
    rw [hIoc, Finset.sum_insert hnot, ih]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hS0 : S M₀ = 0 := by simp [S]
      rw [hS0, Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le le_rfl]
      simp [ha_eq, hS0]
    · have hIco : Finset.Ico (M₀ + 1) (k + 1) = insert k (Finset.Ico (M₀ + 1) k) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp : k ∉ Finset.Ico (M₀ + 1) k), ha_eq]; ring

private lemma sum_Ico_sub_telescope (a b : ℕ) (hab : a ≤ b) (w : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (w k - w (k + 1)) = w a - w b := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hIco : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp : k ∉ Finset.Ico a k), ih]; ring

private lemma exists_sum_vonMangoldt_div_not_prime_le :
    ∃ C_np : ℝ, 0 ≤ C_np ∧ ∀ M : ℕ,
      ∑ n ∈ (Finset.Ioc 0 M).filter (fun n ↦ ¬n.Prime), Λ n / (n : ℝ) ≤ C_np := by
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC₀_nn : 0 ≤ C₀ := by
    have h1 := hC₀ 2; have h2 := sub_nonneg.mpr (Chebyshev.theta_le_psi 2)
    have := Real.sqrt_pos.mpr zero_lt_two; nlinarith
  refine ⟨3 * C₀, by positivity, fun M ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]; positivity
  let b : ℕ → ℝ := fun k ↦ if ¬k.Prime then Λ k else 0
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.Ioc 0 N, b k
  have hS_le : ∀ N : ℕ, S N ≤ C₀ * Real.sqrt (N : ℝ) := fun N ↦ by
    have h1 := Chebyshev.psi_sub_theta_eq_sum_not_prime (N : ℝ)
    rw [Nat.floor_natCast, Finset.sum_filter] at h1
    rw [show S N = ∑ k ∈ Finset.Ioc 0 N, if ¬k.Prime then Λ k else 0 from rfl, ← h1]
    exact hC₀ (N : ℝ)
  have hlhs : ∑ n ∈ (Finset.Ioc 0 M).filter (fun n ↦ ¬n.Prime), Λ n / (n : ℝ) =
      ∑ k ∈ Finset.Ioc 0 M, (k : ℝ)⁻¹ * b k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [b]; split_ifs <;> ring
  rw [hlhs, sum_by_parts_identity 0 M (Nat.zero_le M) b (fun k ↦ (k : ℝ)⁻¹), zero_add]
  have hM_term : (M : ℝ)⁻¹ * S M ≤ C₀ := by
    have hM_pos' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    calc _ ≤ (M : ℝ)⁻¹ * (C₀ * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (hS_le M) (by positivity)
      _ = C₀ / Real.sqrt (M : ℝ) := by
          have hsq := Real.mul_self_sqrt hM_pos'.le
          field_simp [(Real.sqrt_pos.mpr hM_pos').ne', hM_pos'.ne']; nlinarith
      _ ≤ C₀ := div_le_self hC₀_nn (Real.one_le_sqrt.mpr (by exact_mod_cast hM_pos))
  have hstep : ∀ k ∈ Finset.Ico 1 M, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * S k ≤
      2 * C₀ * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hdiff_nn := sub_nonneg.mpr (inv_anti₀ hk_pos
      ((by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))))
    have hdiff_eq : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp [hk_pos.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring
    set a : ℝ := Real.sqrt (k : ℝ); set b' : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hk_pos
    have hb_pos : 0 < b' := Real.sqrt_pos.mpr hk1_pos
    have hle : a ≤ b' := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hba : (b' - a) * (b' + a) = 1 := by
      have h1 : b' ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
      have h2 : a ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      push_cast at h1; linarith
    have hineq : ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ * a ≤ 2 * (1 / a - 1 / b') := by
      have hka : (k : ℝ) = a * a := (Real.mul_self_sqrt hk_pos.le).symm
      have hkb : ((k + 1 : ℕ) : ℝ) = b' * b' := (Real.mul_self_sqrt hk1_pos.le).symm
      rw [show ((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ * a = (b' - a) * (b' + a) / (b' * b' * a) by
        rw [hba, hka, hkb]; field_simp [ha_pos.ne', hb_pos.ne'],
        show 2 * (1 / a - 1 / b') = (b' - a) * (2 * b') / (b' * b' * a) by
          field_simp [ha_pos.ne', hb_pos.ne']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)) (by positivity)
    calc _ ≤ ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (C₀ * a) :=
          mul_le_mul_of_nonneg_left (hS_le k) hdiff_nn
      _ = C₀ * (((k : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹ * a) := by rw [hdiff_eq]; ring
      _ ≤ C₀ * (2 * (1 / a - 1 / b')) := mul_le_mul_of_nonneg_left hineq hC₀_nn
      _ = 2 * C₀ * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by ring
  have hsum_ico : ∑ k ∈ Finset.Ico 1 M, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * S k ≤ 2 * C₀ :=
    calc _ ≤ ∑ k ∈ Finset.Ico 1 M,
            2 * C₀ * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 * C₀ * (1 / Real.sqrt ((1 : ℕ) : ℝ) - 1 / Real.sqrt (M : ℝ)) := by
          rw [← Finset.mul_sum, sum_Ico_sub_telescope 1 M hM_pos (fun k ↦ 1 / Real.sqrt (k : ℝ))]
      _ ≤ 2 * C₀ := (mul_le_mul_of_nonneg_left (by
          have hnn : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
          rw [Nat.cast_one, Real.sqrt_one, div_one]; linarith) (by positivity)).trans_eq
          (mul_one _)
  linarith

private lemma norm_sum_prime_inv_cpow_le_of_log_bound {M₀ M₁ : ℕ} (hM₀ : 2 ≤ M₀)
    (hM : M₀ ≤ M₁) {s : ℂ} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hbd : ∀ N ∈ Finset.Icc M₀ M₁,
      ‖∑ p ∈ (Finset.Ioc M₀ N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) / (p : ℂ) ^ s‖ ≤ C₂) :
    ‖∑ p ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (1 : ℂ) / (p : ℂ) ^ s‖ ≤
      (Real.log 2)⁻¹ * C₂ := by
  rcases eq_or_lt_of_le hM with rfl | hlt
  · simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, norm_zero]; positivity
  let a : ℕ → ℂ := fun k ↦ if k.Prime then (Real.log (k : ℝ) : ℂ) / (k : ℂ) ^ s else 0
  let S : ℕ → ℂ := fun N ↦ ∑ k ∈ Finset.Ioc M₀ N, a k
  let w : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ))⁻¹
  have hS_bd : ∀ N ∈ Finset.Icc M₀ M₁, ‖S N‖ ≤ C₂ := fun N hN ↦ by
    dsimp only [S, a]; rw [← Finset.sum_filter]; exact hbd N hN
  have hlhs : ∑ p ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (1 : ℂ) / (p : ℂ) ^ s =
      ∑ k ∈ Finset.Ioc M₀ M₁, (w k : ℂ) * a k := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_gt2 : 2 < k := lt_of_le_of_lt hM₀ (Finset.mem_Ioc.mp hk).1
    have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    by_cases hkp : k.Prime
    · simp only [hkp, ↓reduceIte, a, w]
      rw [mul_div_assoc', ← Complex.ofReal_mul, inv_mul_cancel₀ hlog_ne, Complex.ofReal_one]
    · simp [hkp, a]
  rw [hlhs, sum_by_parts_identity M₀ M₁ hM a (fun k ↦ (w k : ℂ))]
  have hw_nn : ∀ k : ℕ, 2 ≤ k → 0 ≤ w k := fun k hk ↦
    inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k)))
  have hw_anti : ∀ k : ℕ, 2 ≤ k → 0 ≤ w k - w (k + 1) := fun k hk ↦
    sub_nonneg.mpr (inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)))
  have h1 : ‖(w M₁ : ℂ) * S M₁‖ ≤ w M₁ * C₂ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn M₁ (by omega))]
    exact mul_le_mul_of_nonneg_left (hS_bd M₁ (Finset.mem_Icc.mpr ⟨hM, le_rfl⟩))
      (hw_nn M₁ (by omega))
  have h2 : ‖∑ k ∈ Finset.Ico (M₀ + 1) M₁, ((w k : ℂ) - (w (k + 1) : ℂ)) * S k‖ ≤
      (∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1))) * C₂ :=
    calc _ ≤ ∑ k ∈ Finset.Ico (M₀ + 1) M₁, ‖((w k - w (k + 1) : ℝ) : ℂ) * S k‖ :=
          norm_sum_le_of_le _ fun k _ ↦ by push_cast; rfl
      _ ≤ ∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1)) * C₂ :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_mem := Finset.mem_Ico.mp hk
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_anti k (by omega))]
            exact mul_le_mul_of_nonneg_left
              (hS_bd k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (hw_anti k (by omega))
      _ = (∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1))) * C₂ := by rw [← Finset.sum_mul]
  have htele : w M₁ + ∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1)) = w (M₀ + 1) := by
    rw [sum_Ico_sub_telescope (M₀ + 1) M₁ hlt w]; ring
  have hw_M₀ : w (M₀ + 1) ≤ (Real.log 2)⁻¹ := inv_anti₀ (Real.log_pos one_lt_two)
    (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ M₀ + 1)))
  calc _ ≤ ‖(w M₁ : ℂ) * S M₁‖ +
          ‖∑ k ∈ Finset.Ico (M₀ + 1) M₁, ((w k : ℂ) - (w (k + 1) : ℂ)) * S k‖ := norm_add_le _ _
    _ ≤ w M₁ * C₂ + (∑ k ∈ Finset.Ico (M₀ + 1) M₁, (w k - w (k + 1))) * C₂ := add_le_add h1 h2
    _ = w (M₀ + 1) * C₂ := by rw [← add_mul, htele]
    _ ≤ (Real.log 2)⁻¹ * C₂ := mul_le_mul_of_nonneg_right hw_M₀ hC₂

private lemma mertens_block_inv_primes_le {T y : ℝ} (hT : Real.exp 10 ≤ T)
    (hy : y ≤ (Real.log T) ^ 10) :
    ∑ p ∈ (Nat.primesBelow (⌊y⌋₊ + 1)).filter (fun p : ℕ ↦ Real.log T < (p : ℝ)),
      (1 : ℝ) / (p : ℝ) ≤ Real.log 10 + 30 / Real.log 2 := by
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT
  have hlogT_ge2 : 2 ≤ Real.log T := by linarith
  set U₀ : ℝ := (Real.log T) ^ 10
  have hU₀_ge : Real.log T ≤ U₀ := by
    have h1 : Real.log T ^ 1 ≤ Real.log T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simpa [U₀] using h1
  have hsub : (Nat.primesBelow (⌊y⌋₊ + 1)).filter (fun p : ℕ ↦ Real.log T < (p : ℝ)) ⊆
      (Nat.primesBelow (⌊U₀⌋₊ + 1)).filter (fun p : ℕ ↦ Real.log T < (p : ℝ)) := fun p hp ↦ by
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp ⊢
    exact ⟨⟨hp.1.1.trans (Nat.floor_mono hy), hp.1.2⟩, hp.2⟩
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) fun _ _ _ ↦ by positivity
  have hmert := AnalyticNumberTheory.sum_inv_primes_Ioc_le hlogT_ge2 hU₀_ge
  have hlog_ratio : Real.log U₀ / Real.log (Real.log T) = 10 := by
    have hpos : 0 < Real.log (Real.log T) := Real.log_pos (by linarith)
    dsimp only [U₀]; rw [Real.log_pow]; push_cast; field_simp [hpos.ne']
  have h30 : 30 / Real.log (Real.log T) ≤ 30 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
      (Real.log_le_log (by norm_num) hlogT_ge2)
  rw [hlog_ratio] at hmert; linarith

/-- Under `RiemannHypothesis`, there exist absolute constants `C > 0` and `T₀ ≥ 10` such that
for all `T ≥ T₀`, `2 ≤ x ≤ T ^ 2`, and `t ∈ [T, 2 * T]`,
`‖∑_{min(√x, log T) < p ≤ √x} p^{-(1 + 2it)}‖ ≤ C`. -/
theorem exists_norm_sum_prime_inv_sq_tail_le_of_rh (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2),
      ∀ t ∈ Set.Icc T (2 * T),
        ‖∑ p ∈ (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
            (fun p : ℕ ↦ min (Real.sqrt x) (Real.log T) < (p : ℝ)),
          (1 : ℂ) / (p : ℂ) ^ ((1 : ℂ) + (2 * (t : ℂ)) * Complex.I)‖ ≤ C := by
  obtain ⟨C₁, hC₁_pos, T₀, hT₀_ge10, hvm⟩ := exists_norm_sum_vonMangoldt_inv_shift_le_of_rh hRH
  obtain ⟨C_np, hC_np_nn, hnp⟩ := exists_sum_vonMangoldt_div_not_prime_le
  set C_mert : ℝ := Real.log 10 + 30 / Real.log 2
  set C_prime : ℝ := (Real.log 2)⁻¹ * (C₁ + C_np)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_mert_pos : 0 < C_mert := by
    have : 0 < Real.log 10 := Real.log_pos (by norm_num); positivity
  refine ⟨C_mert + C_prime, by positivity, max T₀ (Real.exp 10),
    le_trans hT₀_ge10 (le_max_left _ _), fun T hT x hx t ht ↦ ?_⟩
  have hT_exp : Real.exp 10 ≤ T := (le_max_right T₀ (Real.exp 10)).trans hT
  have hT_T₀ : T₀ ≤ T := (le_max_left T₀ (Real.exp 10)).trans hT
  have hlogT_ge10 : 10 ≤ Real.log T := ten_le_log_of_exp_ten_le hT_exp
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  set s₀ : ℂ := (1 : ℂ) + (2 * (t : ℂ)) * Complex.I
  have hs₀_re : s₀.re = 1 := by simp [s₀]
  have hterm_norm : ∀ p : ℕ, p.Prime →
      ‖(1 : ℂ) / (p : ℂ) ^ s₀‖ = (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hp.pos, hs₀_re, Real.rpow_one]
  by_cases hle_log : Real.sqrt x ≤ Real.log T
  · have hempty : (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
        (fun p : ℕ ↦ min (Real.sqrt x) (Real.log T) < (p : ℝ)) = ∅ := by
      rw [min_eq_left hle_log, Finset.eq_empty_iff_forall_notMem]; intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp
      linarith [(Nat.cast_le.mpr hp.1.1).trans (Nat.floor_le hsqrt_nn)]
    rw [hempty, Finset.sum_empty, norm_zero]; positivity
  · push Not at hle_log
    rw [min_eq_right hle_log.le]
    set U₀ : ℝ := (Real.log T) ^ 10
    have hU₀_ge : (10 : ℝ) ^ 10 ≤ U₀ := by dsimp only [U₀]; gcongr
    have hlogT_le_U₀ : Real.log T ≤ U₀ := by
      have h1 : Real.log T ^ 1 ≤ Real.log T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      simpa [U₀] using h1
    by_cases hle_U₀ : Real.sqrt x ≤ U₀
    · calc _ ≤ ∑ p ∈ (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
              (fun p : ℕ ↦ Real.log T < (p : ℝ)), ‖(1 : ℂ) / (p : ℂ) ^ s₀‖ := norm_sum_le _ _
        _ = ∑ p ∈ (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
              (fun p : ℕ ↦ Real.log T < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_congr rfl fun p hp ↦
              hterm_norm p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
        _ ≤ C_mert := mertens_block_inv_primes_le hT_exp hle_U₀
        _ ≤ C_mert + C_prime := by linarith [show 0 ≤ C_prime by positivity]
    · push Not at hle_U₀
      let S₁ := (Nat.primesBelow (⌊U₀⌋₊ + 1)).filter (fun p : ℕ ↦ Real.log T < (p : ℝ))
      let S₂ := (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter (fun p : ℕ ↦ U₀ < (p : ℝ))
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [S₁, S₂, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff] at hp1 hp2
        linarith [(Nat.cast_le.mpr hp1.1.1).trans (Nat.floor_le (by positivity))]
      have hunion : (Nat.primesBelow (⌊Real.sqrt x⌋₊ + 1)).filter
          (fun p : ℕ ↦ Real.log T < (p : ℝ)) = S₁ ∪ S₂ := by
        ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Nat.mem_primesBelow,
          Nat.lt_succ_iff]
        constructor
        · rintro ⟨⟨hp_le, hp_pr⟩, hp_gt⟩
          rcases le_or_gt p ⌊U₀⌋₊ with hle | hgt
          · exact Or.inl ⟨⟨hle, hp_pr⟩, hp_gt⟩
          · exact Or.inr ⟨⟨hp_le, hp_pr⟩, (Nat.floor_lt (by positivity)).mp hgt⟩
        · rintro (⟨⟨hp_le, hp_pr⟩, hp_gt⟩ | ⟨⟨hp_le, hp_pr⟩, hp_gt⟩)
          · exact ⟨⟨hp_le.trans (Nat.floor_mono hle_U₀.le), hp_pr⟩, hp_gt⟩
          · exact ⟨⟨hp_le, hp_pr⟩, hlogT_le_U₀.trans_lt hp_gt⟩
      have hS₁_le : ‖∑ p ∈ S₁, (1 : ℂ) / (p : ℂ) ^ s₀‖ ≤ C_mert :=
        (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun p hp ↦
          hterm_norm p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)).trans_le
          (mertens_block_inv_primes_le hT_exp le_rfl))
      have hsqrt_le_T : Real.sqrt x ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, hx.2⟩
      have hM₀_ge2 : 2 ≤ ⌊U₀⌋₊ := by
        rw [Nat.le_floor_iff (by positivity)]; exact le_trans (by norm_num) hU₀_ge
      have hbd_log : ∀ N ∈ Finset.Icc ⌊U₀⌋₊ ⌊Real.sqrt x⌋₊,
          ‖∑ p ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) / (p : ℂ) ^ s₀‖ ≤ C₁ + C_np := fun N hN ↦ by
        have hN_mem := Finset.mem_Icc.mp hN
        rcases eq_or_lt_of_le hN_mem.1 with rfl | hlt
        · simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, norm_zero]; positivity
        have hu_mem : (N : ℝ) ∈ Set.Icc U₀ T := ⟨((Nat.floor_lt (by positivity)).mp hlt).le,
          (Nat.cast_le.mpr hN_mem.2).trans ((Nat.floor_le hsqrt_nn).trans hsqrt_le_T)⟩
        have hvm_N := hvm T hT_T₀ (N : ℝ) hu_mem t ht
        rw [Nat.floor_natCast] at hvm_N
        have hsplit_np : ∑ n ∈ Finset.Ioc ⌊U₀⌋₊ N, (Λ n : ℂ) / (n : ℂ) ^ s₀ =
            (∑ p ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) / (p : ℂ) ^ s₀) +
            (∑ n ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter (fun n ↦ ¬n.Prime),
              (Λ n : ℂ) / (n : ℂ) ^ s₀) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊U₀⌋₊ N) Nat.Prime]
          congr 1; exact Finset.sum_congr rfl fun p hp ↦ by
            rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
        have hnp_bd : ‖∑ n ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter (fun n ↦ ¬n.Prime),
            (Λ n : ℂ) / (n : ℂ) ^ s₀‖ ≤ C_np :=
          (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun n hn ↦ by
            have hn_pos : 1 ≤ n := by
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
            rw [norm_div, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Complex.norm_natCast_cpow_of_pos hn_pos, hs₀_re, Real.rpow_one]).trans_le
            ((Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
              simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
              exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩) fun _ _ _ ↦ by positivity).trans (hnp N)))
        rw [show ∑ p ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter Nat.Prime,
              (Real.log (p : ℝ) : ℂ) / (p : ℂ) ^ s₀ =
            (∑ n ∈ Finset.Ioc ⌊U₀⌋₊ N, (Λ n : ℂ) / (n : ℂ) ^ s₀) -
            (∑ n ∈ (Finset.Ioc ⌊U₀⌋₊ N).filter (fun n ↦ ¬n.Prime),
              (Λ n : ℂ) / (n : ℂ) ^ s₀) by rw [hsplit_np]; ring]
        exact (norm_sub_le _ _).trans (add_le_add hvm_N hnp_bd)
      have hS₂_le : ‖∑ p ∈ S₂, (1 : ℂ) / (p : ℂ) ^ s₀‖ ≤ C_prime := by
        rw [show S₂ = (Finset.Ioc ⌊U₀⌋₊ ⌊Real.sqrt x⌋₊).filter Nat.Prime from by
          ext p; simp only [S₂, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff,
            Finset.mem_Ioc]
          rw [← Nat.floor_lt (by positivity : 0 ≤ U₀)]; tauto]
        exact norm_sum_prime_inv_cpow_le_of_log_bound hM₀_ge2 (Nat.floor_mono hle_U₀.le)
          (by positivity) hbd_log
      rw [hunion, Finset.sum_union hdisj]
      exact (norm_add_le _ _).trans (add_le_add hS₁_le hS₂_le)

/-! ### Section 5: Non-vacuity witness -/

private lemma log_pow_ten_lt_self_of_exp_hundred {T : ℝ} (hT : Real.exp 100 ≤ T) :
    (Real.log T) ^ 10 < T := by
  have hz : (100 : ℝ) ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hT
  have h1 : Real.log T / 20 ≤ Real.exp (Real.log T / 20) - 1 := by
    have hlog := Real.log_le_sub_one_of_pos (Real.exp_pos (Real.log T / 20))
    rwa [Real.log_exp] at hlog
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hT
  have h3 : (Real.log T) ^ 10 < (20 : ℝ) ^ 10 * Real.exp (Real.log T / 2) := by
    have hpow := pow_lt_pow_left₀ (by linarith : Real.log T < 20 * Real.exp (Real.log T / 20))
      (Real.log_nonneg hT1) (by norm_num : 10 ≠ 0)
    rw [mul_pow, ← Real.exp_natCast_mul] at hpow
    rwa [show ((10 : ℕ) : ℝ) * (Real.log T / 20) = Real.log T / 2 by push_cast; ring] at hpow
  have h4 : (20 : ℝ) ^ 10 < Real.exp (Real.log T / 2) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he50 : (2 : ℝ) ^ 50 < Real.exp 50 := by
      rw [show Real.exp 50 = Real.exp 1 ^ 50 by rw [← Real.exp_natCast_mul]; norm_num]
      exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [Real.exp_le_exp.mpr (by linarith : (50 : ℝ) ≤ Real.log T / 2),
      show (20 : ℝ) ^ 10 < (2 : ℝ) ^ 50 by norm_num]
  have h5 : Real.exp (Real.log T / 2) * Real.exp (Real.log T / 2) = T := by
    rw [← Real.exp_add, show Real.log T / 2 + Real.log T / 2 = Real.log T by ring,
      Real.exp_log ((Real.exp_pos 100).trans_le hT)]
  exact (h3.trans (mul_lt_mul_of_pos_right h4 (Real.exp_pos _))).trans_eq h5

/-- Intended-domain non-vacuity check for `exists_norm_sum_prime_inv_sq_tail_le_of_rh` and
`exists_norm_sum_vonMangoldt_inv_shift_le_of_rh`, verifying simultaneous satisfaction of all
hypotheses on both an empty range (`x = 2`) and a provably nonempty prime range
(`x = T ^ 2`). -/
theorem exists_norm_sum_prime_inv_sq_tail_le_of_rh_nonvacuous (hRH : RiemannHypothesis) :
    ∃ (C C₁ T : ℝ), 0 < C ∧ 0 < C₁ ∧ 10 ≤ T ∧
      (2 : ℝ) ∈ Set.Icc (2 : ℝ) (T ^ 2) ∧ T ^ 2 ∈ Set.Icc (2 : ℝ) (T ^ 2) ∧
      T ∈ Set.Icc T (2 * T) ∧ (Real.log T) ^ 10 < T ∧
      (∃ p : ℕ, p ∈ (Nat.primesBelow (⌊Real.sqrt (T ^ 2)⌋₊ + 1)).filter
        (fun p : ℕ ↦ min (Real.sqrt (T ^ 2)) (Real.log T) < (p : ℝ))) ∧
      ‖∑ p ∈ (Nat.primesBelow (⌊Real.sqrt 2⌋₊ + 1)).filter
          (fun p : ℕ ↦ min (Real.sqrt 2) (Real.log T) < (p : ℝ)),
        (1 : ℂ) / (p : ℂ) ^ ((1 : ℂ) + (2 * (T : ℂ)) * Complex.I)‖ ≤ C ∧
      ‖∑ p ∈ (Nat.primesBelow (⌊Real.sqrt (T ^ 2)⌋₊ + 1)).filter
          (fun p : ℕ ↦ min (Real.sqrt (T ^ 2)) (Real.log T) < (p : ℝ)),
        (1 : ℂ) / (p : ℂ) ^ ((1 : ℂ) + (2 * (T : ℂ)) * Complex.I)‖ ≤ C ∧
      ‖∑ n ∈ Finset.Ioc ⌊(Real.log T) ^ 10⌋₊ ⌊T⌋₊,
        (Λ n : ℂ) / (n : ℂ) ^ ((1 : ℂ) + (2 * (T : ℂ)) * Complex.I)‖ ≤ C₁ := by
  obtain ⟨C, hC, T₀, hT₀, htail⟩ := exists_norm_sum_prime_inv_sq_tail_le_of_rh hRH
  obtain ⟨C₁, hC₁, T₁, hT₁, hvm⟩ := exists_norm_sum_vonMangoldt_inv_shift_le_of_rh hRH
  set T : ℝ := max (max T₀ T₁) (Real.exp 100)
  have hT_exp : Real.exp 100 ≤ T := le_max_right _ _
  have hT_T₀ : T₀ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT_T₁ : T₁ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpow_lt : (Real.log T) ^ 10 < T := log_pow_ten_lt_self_of_exp_hundred hT_exp
  have hlogT_ge100 : 100 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hT_exp
  have hsqrt_T2 : Real.sqrt (T ^ 2) = T := Real.sqrt_sq (by linarith [hT₀, hT_T₀])
  have hlog_lt_T : Real.log T < T := lt_of_le_of_lt
    (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ Real.log T) (by norm_num : 1 ≤ 10))
    hpow_lt
  have h2_mem : (2 : ℝ) ∈ Set.Icc (2 : ℝ) (T ^ 2) := ⟨le_rfl, by nlinarith [hT₀, hT_T₀]⟩
  have hT2_mem : T ^ 2 ∈ Set.Icc (2 : ℝ) (T ^ 2) := ⟨by nlinarith [hT₀, hT_T₀], le_rfl⟩
  have hT_mem : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith [hT₀, hT_T₀]⟩
  have hnonempty : ∃ p : ℕ, p ∈ (Nat.primesBelow (⌊Real.sqrt (T ^ 2)⌋₊ + 1)).filter
      (fun p : ℕ ↦ min (Real.sqrt (T ^ 2)) (Real.log T) < (p : ℝ)) := by
    set m : ℕ := ⌊Real.log T⌋₊ + 1
    obtain ⟨p, hp_pr, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (Nat.succ_ne_zero _)
    have hm_gt : Real.log T < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (Real.log T)
    have h2log_le_T : 2 * Real.log T + 2 ≤ T := by
      have hsq : 100 * Real.log T ≤ (Real.log T) ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ (by linarith : 1 ≤ Real.log T) (by norm_num : 2 ≤ 10)]
    have hp_real_le : (p : ℝ) ≤ T := by
      have h1 : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hp_le
      have h2 : (m : ℝ) ≤ Real.log T + 1 := by
        dsimp only [m]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ Real.log T)]
      linarith
    have hp_le_fl : p ≤ ⌊Real.sqrt (T ^ 2)⌋₊ := by
      rw [hsqrt_T2, Nat.le_floor_iff (by linarith [hT₀, hT_T₀])]; exact hp_real_le
    refine ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hp_le_fl, hp_pr⟩, ?_⟩⟩
    rw [hsqrt_T2, min_eq_right hlog_lt_T.le]
    exact hm_gt.trans (Nat.cast_lt.mpr hp_gt)
  refine ⟨C, C₁, T, hC, hC₁, le_trans hT₀ hT_T₀, h2_mem, hT2_mem, hT_mem, hpow_lt, hnonempty,
    htail T hT_T₀ 2 h2_mem T hT_mem, htail T hT_T₀ (T ^ 2) hT2_mem T hT_mem,
    hvm T hT_T₁ T ⟨hpow_lt.le, le_rfl⟩ T hT_mem⟩

end RiemannZeta
