module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Truncated Explicit Formula for Chebyshev's `ψ`

This module proves the quantitative truncated Perron error bound for the von Mangoldt function `Λ`
and establishes the truncated explicit formula for `Chebyshev.psi` and its short-interval
difference `ψ(x₂) - ψ(x₁)` via rectangular contour shifting.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

namespace RiemannZeta

/-! ### Section 4: Truncated Perron error bound for `Λ` and rectangular contour shift -/

/-- `LSeriesSummable` for `fun n ↦ (Λ n : ℂ)` on `Re s > 1`. -/
private lemma LSeriesSummable_vonMangoldt_ofReal {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  simpa only [LSeriesSummable, LSeries.term] using h

/-- For `Re s > 1`, `LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s`. -/
private lemma LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
  have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [logDeriv_apply, ← neg_div]
  simpa only [LSeries] using h

/-- Elementary logarithm lower bound `|x - n| / (2 * x) ≤ |Real.log (x / n)|` for
`0 < n ≤ 2 * x` and `x > 0`. -/
private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have h1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
      rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have h1 : 1 ≤ y / x := (one_le_div hx).mpr hgt.le
    have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
      rwa [inv_div] at h
    have hlog_neg : Real.log (x / y) = -Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_of_neg (by linarith), hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    have hneg_eq : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    linarith

/-- Quantitative truncated Perron error bound for `Chebyshev.psi` at a half-integer
`x = m + 1 / 2` (`m ≥ 2`), with abscissa `c = 1 + 1 / Real.log x` and `T ≥ 2`. -/
private lemma exists_perron_vonMangoldt_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (T : ℝ), 2 ≤ m → 2 ≤ T →
      let x : ℝ := (m : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
            TauCeti.perronIntegrand x c t) - (Chebyshev.psi x : ℂ)‖ ≤
        C * (x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_tail : ℝ := Real.exp 1 * (2 / Real.log 2 + |C₀| / Real.log 2) /
      (π * (Real.log 2) ^ 2)
  set C_near : ℝ := (2 : ℝ) ^ (1 + 1 / Real.log 2) * (64 / π) * (1 + 1 / Real.log 2)
  refine ⟨C_tail + C_near, by positivity, fun m T hm hT ↦ ?_⟩
  set x : ℝ := (m : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) :=
    LSeriesSummable_vonMangoldt_ofReal (by simpa using hc_gt1)
  have hoff : ∀ n : ℕ, (Λ n : ℂ) ≠ 0 → x ≠ (n : ℝ) := by
    intro n _ hEq
    have h1 : (m : ℝ) < x := by dsimp only [x]; linarith
    have h2 : x < ((m + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; linarith
    rw [hEq] at h1 h2
    have h1' : m < n := Nat.cast_lt.mp h1
    have h2' : n < m + 1 := Nat.cast_lt.mp h2
    omega
  have hfloor : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff hx_pos.le]
    exact ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
  have hceil : ⌈x⌉₊ = m + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero m)]
    exact ⟨by dsimp only [x]; push_cast; linarith, by dsimp only [x]; push_cast; linarith⟩
  have hpsi_eq : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, (Λ n : ℂ) = (Chebyshev.psi x : ℂ) := by
    rw [Chebyshev.psi, hfloor, hceil, Complex.ofReal_sum]
    have hset : Finset.Ico 1 (m + 1) = Finset.Ioc 0 m := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [hset]
  have hper := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    (f := fun n ↦ (Λ n : ℂ)) (T := T) hx_pos hc_pos (by linarith) hoff hLsum
  rw [hpsi_eq] at hper
  have hint_eq : (∫ t in (-T)..T, (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t) =
      ∫ t in (-T)..T, LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [LSeries_vonMangoldt_eq_neg_logDeriv (by simp [hc_gt1])]
  dsimp only
  rw [hint_eq]
  refine hper.trans ?_
  set g : ℕ → ℝ := fun n ↦ ‖(Λ n : ℂ)‖ * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by dsimp only [g]; positivity
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 1)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hLsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  -- Bound `∑' n, Λ n / n ^ c ≤ (2 / log 2 + |C₀| / log 2) * log x`.
  have htsum_Λ : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤
      (2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x := by
    have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
        ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      congr 1 with n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, ArithmeticFunction.map_zero]
      · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
        congr 1
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hre : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c = (-logDeriv riemannZeta (c : ℂ)).re := by
      have h := congrArg Complex.re
        (LSeries_vonMangoldt_eq_neg_logDeriv (s := (c : ℂ)) (by simpa using hc_gt1))
      rw [hL_eq, Complex.ofReal_re] at h
      exact h
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
    have hC0_le : C₀ ≤ |C₀| / Real.log 2 * Real.log x := by
      calc C₀ ≤ |C₀| := le_abs_self _
        _ = |C₀| * 1 := (mul_one _).symm
        _ ≤ |C₀| * ((1 / Real.log 2) * Real.log x) := by gcongr
        _ = |C₀| / Real.log 2 * Real.log x := by ring
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h
        _ = 1 := Real.log_exp 1
    by_cases hη : 1 / Real.log x ≤ 1
    · rw [hre]
      have hbd := hC₀ (1 / Real.log x) (div_pos one_pos hlogx_pos) hη
      have hcast_c : (c : ℂ) = 1 + ((1 / Real.log x : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [hcast_c]
      have htri : ‖-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))‖ ≤
          ‖((1 / Real.log x : ℝ) : ℂ)⁻¹‖ + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ)) -
          ((1 / Real.log x : ℝ) : ℂ)⁻¹) ((1 / Real.log x : ℝ) : ℂ)⁻¹
        rw [sub_add_cancel] at h
        linarith
      have hnorm_inv : ‖((1 / Real.log x : ℝ) : ℂ)⁻¹‖ = Real.log x := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hlogx_pos), one_div, inv_inv]
      have h1 : (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))).re ≤ Real.log x + C₀ :=
        (Complex.re_le_norm _).trans (by linarith)
      have hlogx_le : Real.log x ≤ (2 / Real.log 2) * Real.log x := by
        have : (1 : ℝ) ≤ 2 / Real.log 2 := by rw [one_le_div hlog2]; linarith
        nlinarith
      linarith
    · push Not at hη
      have hc2 : 2 ≤ c := by dsimp only [c]; linarith
      have hsum2 : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        have h2 := LSeriesSummable_vonMangoldt_ofReal (s := (2 : ℂ)) (by norm_num)
        refine h2.norm.congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.re_ofNat]
      have hle2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
        refine hLsum_real.tsum_le_tsum (fun n ↦ ?_) hsum2
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          gcongr
      have hL2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) = (-logDeriv riemannZeta 2).re := by
        have hL_eq2 : LSeries (fun n ↦ (Λ n : ℂ)) (2 : ℂ) =
            ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
          rw [LSeries, Complex.ofReal_tsum]
          congr 1 with n
          rcases eq_or_ne n 0 with rfl | hn
          · simp [LSeries.term, ArithmeticFunction.map_zero]
          · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
            congr 1
            rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
              Complex.ofReal_ofNat]
        have := congrArg Complex.re (LSeries_vonMangoldt_eq_neg_logDeriv (s := 2) (by norm_num))
        rw [hL_eq2, Complex.ofReal_re] at this
        exact this
      have hbd1 := hC₀ 1 zero_lt_one le_rfl
      have h2eq : (2 : ℂ) = 1 + ((1 : ℝ) : ℂ) := by norm_num
      rw [← h2eq, Complex.ofReal_one, inv_one] at hbd1
      have hnorm2 : ‖-logDeriv riemannZeta 2‖ ≤ 1 + C₀ := by
        have h := norm_add_le (-logDeriv riemannZeta 2 - 1) 1
        rw [sub_add_cancel, norm_one] at h
        linarith
      have hle_re : (-logDeriv riemannZeta 2).re ≤ 1 + C₀ :=
        (Complex.re_le_norm _).trans hnorm2
      have h2_le : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
        calc (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := h1_le
          _ ≤ (2 / Real.log 2) * Real.log x := by gcongr; norm_num
      linarith
  -- Pointwise majorant for `g n` outside `S_near`.
  have hg_out : ∀ n : ℕ, n ∉ S_near →
      g n ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [g, ArithmeticFunction.map_zero]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := by
        intro h
        apply hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, ?_⟩, h⟩
        have h2x : (2 * m + 1 : ℝ) = 2 * x := by dsimp only [x]; ring
        have : (n : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_le.mp this
      rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
      · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_rpos).mpr (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
      · have hgt : 2 * x < (n : ℝ) := by
          by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
        have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        have hneg : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.div_rpow hx_pos.le hn_rpos.le, hxc]
    have hle1 : (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2) := by gcongr
    have hmul : (Λ n : ℝ) * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|)) ≤
        (Λ n : ℝ) * ((x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2)) :=
      mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg
    exact hmul.trans_eq (by ring)
  -- Split `∑' n, g n` into `∑ n ∈ S_near, g n` and the complement via a summable majorant!
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun n ↦ ?_)
      ((hLsum_real.mul_left (x * Real.exp 1 / (π * T * Real.log 2))).add
        (summable_of_ne_finset_zero (s := S_near) (f := fun n ↦ if n ∈ S_near then g n else 0)
          fun n hn ↦ by simp [hn]))
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]
      have h1 : 0 ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * ((Λ n : ℝ) / (n : ℝ) ^ c) := by
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      linarith
    · simp only [hn, ↓reduceIte, add_zero]
      exact hg_out n hn
  have hg_split : ∑' n : ℕ, g n ≤
      (∑ n ∈ S_near, g n) +
      (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
    have hpart : ∑' n : ℕ, g n =
        (∑ n ∈ S_near, g n) + ∑' n : ℕ, (if n ∈ S_near then 0 else g n) := by
      have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then g n else 0 :=
        summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
      have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else g n := by
        refine (hg_sum.sub hfin).congr fun n ↦ ?_
        by_cases hn : n ∈ S_near <;> simp [hn]
      have hsum_ite : ∑ n ∈ S_near, g n = ∑' n : ℕ, if n ∈ S_near then g n else 0 := by
        rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [hsum_ite, ← hfin.tsum_add hcomp]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart]
    gcongr
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (hLsum_real.mul_left _)
    · by_cases hn : n ∈ S_near
      · simp only [hn, ↓reduceIte]
        have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
      · simp only [hn, ↓reduceIte]
        exact hg_out n hn
    · refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact hg_nn n])
        (fun n ↦ by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg_sum
  -- Bound the tail part by `C_tail * (x * (Real.log x)^2 / T)`.
  have htail_bd : (x * Real.exp 1 / (π * T * Real.log 2)) *
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_tail * (x * (Real.log x) ^ 2 / T) := by
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) := by gcongr
      _ = (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) * 1 := (mul_one _).symm
      _ ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
            ((2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x) * (Real.log x / Real.log 2) := by
              gcongr
      _ = C_tail * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_tail]; ring
  -- Bound the near sum `∑ n ∈ S_near, g n` by `C_near * (x * (Real.log x)^2 / T)`.
  have hnear_bd : ∑ n ∈ S_near, g n ≤ C_near * (x * (Real.log x) ^ 2 / T) := by
    -- Each `n ∈ S_near` satisfies
    -- `g n ≤ (2^(1 + 1/log 2) * (2 log x) * (2 x) / (π T)) * (1 / |x - n|)`.
    have hterm : ∀ n ∈ S_near, g n ≤
        ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
          (1 / |x - (n : ℝ)|) := by
      intro n hn
      obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIcc).1
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hΛ_le : (Λ n : ℝ) ≤ 2 * Real.log x := by
        calc (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * x) := Real.log_le_log hn_rpos hhi
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hxn_le : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) := by
        have h2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_rpos).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le) h2 hc_pos.le
          _ ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hc_le
      have hlog_lo : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| :=
        abs_sub_div_le_abs_log_div hx_pos hn_rpos hhi
      have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by
        intro hEq
        have h1 : (m : ℝ) < (n : ℝ) := by dsimp only [x] at hEq; linarith
        have h2 : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by dsimp only [x] at hEq; push_cast; linarith
        have h1' : m < n := Nat.cast_lt.mp h1
        have h2' : n < m + 1 := Nat.cast_lt.mp h2
        omega))
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hdiv_le : (x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|) ≤
          (2 : ℝ) ^ (1 + 1 / Real.log 2) / (π * T * (|x - (n : ℝ)| / (2 * x))) := by
        refine div_le_div₀ (by positivity) hxn_le (by positivity) (by gcongr)
      calc (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Real.log x) * ((2 : ℝ) ^ (1 + 1 / Real.log 2) /
              (π * T * (|x - (n : ℝ)| / (2 * x)))) :=
            mul_le_mul hΛ_le hdiv_le (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
              (1 / |x - (n : ℝ)|) := by field_simp; ring
    -- Bound `∑ n ∈ S_near, 1 / |x - n| ≤ 16 * (1 + 1 / log 2) * log x`.
    -- Elementary harmonic sum: `∀ N ≥ 1, ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ≤ 1 + Real.log N`.
    have hharm : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
      intro N hN
      induction N with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp)]
          have hih := ih hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
            rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
            rw [inv_div] at h1
            have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            linarith
          linarith
    have hinv_sum : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
        16 * (1 + 1 / Real.log 2) * Real.log x := by
      have hsub_Icc : S_near ⊆ Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) := by
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        rw [Finset.mem_Icc] at hmem
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      have hle1 : ∑ n ∈ S_near, (1 : ℝ) / |x - (n : ℝ)| ≤
          (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|) +
          (∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ ↦ by positivity)).trans_eq
          (Finset.sum_union hdisj)
      have hleft : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤
          2 * (1 + Real.log (m : ℝ)) := by
        have hre : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)| ≤
            ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := by
          have hbij : ∑ n ∈ Finset.Icc 1 m, (2 : ℝ) / ((m + 1 - n : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := by
            refine Finset.sum_nbij (fun n ↦ m + 1 - n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
              (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_Icc] at hn ⊢; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hk
              exact ⟨m + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
                by dsimp only; omega⟩
          rw [← hbij]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hdiff : ((m + 1 - n : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
            have hcast : ((m + 1 - n : ℕ) : ℝ) = (m : ℝ) + 1 - (n : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.2
            rw [hcast, abs_of_pos (by dsimp only [x]; linarith)]
            dsimp only [x]; linarith
          have hpos_k : (0 : ℝ) < ((m + 1 - n : ℕ) : ℝ) / 2 := by
            have : (1 : ℝ) ≤ ((m + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 - n)
            linarith
          calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((m + 1 - n : ℕ) : ℝ) / 2) :=
                  div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
            _ = 2 / ((m + 1 - n : ℕ) : ℝ) := by ring
        calc ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / |x - (n : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) / (k : ℝ) := hre
          _ = 2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 2 * (1 + Real.log (m : ℝ)) := by gcongr; exact hharm m (by omega)
      have hright : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
          2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by
        have hre : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)| ≤
            ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := by
          have hbij : ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (2 : ℝ) / ((n - m : ℕ) : ℝ) =
              ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := by
            refine Finset.sum_nbij (fun n ↦ n - m) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
              (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
            · rw [Finset.mem_Icc] at hn ⊢; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at h; omega
            · rw [Finset.mem_coe, Finset.mem_Icc] at hk
              exact ⟨k + m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
                by dsimp only; omega⟩
          rw [← hbij]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hdiff : ((n - m : ℕ) : ℝ) / 2 ≤ |x - (n : ℝ)| := by
            have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
            rw [hcast, abs_of_neg (by dsimp only [x]; linarith)]
            dsimp only [x]; linarith
          have hpos_k : (0 : ℝ) < ((n - m : ℕ) : ℝ) / 2 := by
            have : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - m)
            linarith
          calc (1 : ℝ) / |x - (n : ℝ)| ≤ 1 / (((n - m : ℕ) : ℝ) / 2) :=
                  div_le_div_of_nonneg_left zero_le_one hpos_k hdiff
            _ = 2 / ((n - m : ℕ) : ℝ) := by ring
        calc ∑ n ∈ Finset.Icc (m + 1) (2 * m + 1), (1 : ℝ) / |x - (n : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 (m + 1), (2 : ℝ) / (k : ℝ) := hre
          _ = 2 * ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 2 * (1 + Real.log ((m + 1 : ℕ) : ℝ)) := by gcongr; exact hharm (m + 1) (by omega)
      have hlogm : Real.log (m : ℝ) ≤ Real.log x :=
        Real.log_le_log (by positivity) (by dsimp only [x]; linarith)
      have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
        have hle2x : ((m + 1 : ℕ) : ℝ) ≤ 2 * x := by
          dsimp only [x]
          push_cast
          have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        calc Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) hle2x
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
        rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
      nlinarith
    calc ∑ n ∈ S_near, g n
        ≤ ∑ n ∈ S_near, ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (1 / |x - (n : ℝ)|) := Finset.sum_le_sum hterm
      _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            ∑ n ∈ S_near, (1 / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (16 * (1 + 1 / Real.log 2) * Real.log x) := by gcongr
      _ = C_near * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_near]; ring
  calc ∑' n : ℕ, g n
      ≤ (∑ n ∈ S_near, g n) +
          (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := hg_split
    _ ≤ C_near * (x * (Real.log x) ^ 2 / T) + C_tail * (x * (Real.log x) ^ 2 / T) :=
          add_le_add hnear_bd htail_bd
    _ = (C_tail + C_near) * (x * (Real.log x) ^ 2 / T) := by ring

/-! ### Section 5: Residues, rectangular contour shift, and truncated explicit formula -/

/-- `riemannZeta` is meromorphic at every complex point. -/
private lemma meromorphicAt_riemannZeta (s : ℂ) : MeromorphicAt riemannZeta s := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] s] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    by_cases hs : s = 1
    · subst hs
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hs)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
  have hm : MeromorphicAt (fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z) s :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      (analyticAt_riemannZeta₁ s).meromorphicAt
  exact hm.congr hgerm.symm

/-- `logDeriv riemannZeta` is meromorphic at every complex point. -/
private lemma meromorphicAt_logDeriv_riemannZeta (s : ℂ) :
    MeromorphicAt (logDeriv riemannZeta) s := by
  have hm := meromorphicAt_riemannZeta s
  have hlog : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z := by
    ext z; exact logDeriv_apply riemannZeta z
  rw [hlog]
  exact hm.deriv.div hm

/-- The integrand `F(s) = -logDeriv riemannZeta s * (x : ℂ) ^ s / s` is meromorphic everywhere. -/
private lemma meromorphicAt_explicitIntegrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) s := by
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s := by
    have h := (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
      (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s
    exact h
  exact ((meromorphicAt_logDeriv_riemannZeta s).neg.mul hpow.meromorphicAt).div
    analyticAt_id.meromorphicAt

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at `z = 0` is
`-logDeriv riemannZeta 0`. -/
private lemma residue_explicitIntegrand_zero {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 0 =
      -logDeriv riemannZeta 0 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 0) ?_
  have hcont_ζ : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) 0 := by
    have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) 0 :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta 0 zero_ne_one) hζ0
    have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 0 :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt 0
    exact (hlog_an.neg.mul hpow_an).continuousAt
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv riemannZeta 0)) := by
    have h : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z) (𝓝[≠] 0)
        (𝓝 (-logDeriv riemannZeta 0 * (x : ℂ) ^ (0 : ℂ))) :=
      hcont_ζ.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.cpow_zero, mul_one] using h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]
  field_simp [hz]

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at `z = 1` is `(x : ℂ)`. -/
private lemma residue_explicitIntegrand_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) 1 = (x : ℂ) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx 1) ?_
  have hlog1 : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    AnalyticAt.logDeriv (analyticAt_riemannZeta₁ 1)
      (by rw [riemannZeta₁_one]; exact one_ne_zero)
  have hg_cont : ContinuousAt
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z)) 1 := by
    have h1 : ContinuousAt (fun z : ℂ ↦ 1 - (z - 1) * logDeriv riemannZeta₁ z) 1 :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul hlog1.continuousAt)
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) 1 :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div
        continuousAt_id one_ne_zero
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
      (𝓝[≠] 1) (𝓝 (x : ℂ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (1 - (z - 1) * logDeriv riemannZeta₁ z) * ((x : ℂ) ^ z / z))
        (𝓝[≠] 1)
        (𝓝 ((1 - ((1 : ℂ) - 1) * logDeriv riemannZeta₁ 1) * ((x : ℂ) ^ (1 : ℂ) / 1))) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_self, zero_mul, sub_zero, one_mul, Complex.cpow_one, div_one] using h
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta₁ z ≠ 0 :=
    riemannZeta₁_ne_zero_of_near_one.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz1 : z ≠ 1) hζ₁
  have hsub1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hlog_eq : logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv riemannZeta₁ z := by
    rw [logDeriv_apply, logDeriv_apply, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [hsub1, hζ₁]
  rw [hlog_eq]
  field_simp [hsub1]
  ring

/-- Residue of `-logDeriv riemannZeta z * (x : ℂ) ^ z / z` at a nontrivial zero `ρ`
(`ρ ≠ 0`, `ρ ≠ 1`) is `-(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ`. -/
private lemma residue_explicitIntegrand_zero_point {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv riemannZeta z * (x : ℂ) ^ z / z) ρ =
      -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_explicitIntegrand hx ρ) ?_
  -- `riemannZeta` has meromorphic order `zetaZeroOrder ρ` at `ρ` (since `ρ ≠ 1`).
  have hord : meromorphicOrderAt riemannZeta ρ = ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
      filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
      (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hinv_an.meromorphicAt (analyticAt_riemannZeta₁ ρ).meromorphicAt]
    have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
      rw [hinv_an.meromorphicOrderAt_eq,
        hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
      rfl
    rw [hinv0, zero_add, meromorphicOrderAt_riemannZeta₁_eq]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart (meromorphicAt_riemannZeta ρ) hord
  have hlogg_an : AnalyticAt ℂ (logDeriv g) ρ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hf_cont : ContinuousAt
      (fun z : ℂ ↦ (-((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z)) ρ := by
    have h1 :
        ContinuousAt (fun z : ℂ ↦ -((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) ρ :=
      (continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul hlogg_an.continuousAt)).neg
    have h2 : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ z / z) ρ :=
      ((Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuous.continuousAt).div continuousAt_id hρ0
    exact h1.mul h2
  have hlim : Tendsto
      (fun z : ℂ ↦ (-((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z))
      (𝓝[≠] ρ) (𝓝 (-(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) := by
    have h : Tendsto
        (fun z : ℂ ↦ (-((zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z))
        (𝓝[≠] ρ)
        (𝓝 ((-((zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) * ((x : ℂ) ^ ρ / ρ))) :=
      hf_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (-((zetaZeroOrder ρ : ℂ) + (ρ - ρ) * logDeriv g ρ)) * ((x : ℂ) ^ ρ / ρ) =
        -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by ring
    rwa [hval] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hsubρ : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
  have hgz' : logDeriv riemannZeta z = ((zetaZeroOrder ρ : ℂ)) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']
  field_simp [hsubρ]

/-- Horizontal edge bound for the explicit formula contour integral on `[-1/2, c] + y * I`
whenever `|y| ≥ T ≥ 2` and `‖logDeriv riemannZeta (σ + y * I)‖ ≤ C_hor * (log T)^2`. -/
private lemma norm_horizontal_explicitIntegrand_le {x T y C_hor : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hTx : T ≤ x) (hyT : T ≤ |y|) (hC_hor : 0 < C_hor)
    (hlog_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log T) ^ 2) :
    let c : ℝ := 1 + 1 / Real.log x
    ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hlogT_le : Real.log T ≤ Real.log x := Real.log_le_log (by linarith) hTx
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hc_le3 : c ≤ 3 := by
    have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
    linarith
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hbd_pt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) c,
      ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
        (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hlog := hlog_bd σ hσ.1.le (hσ.2.trans hc_le3)
    have hpow_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ ≤ x * Real.exp 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      rw [← hxc]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
    have hden_ge : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
      have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
      calc T ≤ |y| := hyT
        _ = |((σ : ℂ) + (y : ℂ) * I).im| := by rw [him]
        _ ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
    rw [norm_div, norm_mul, norm_neg]
    have h1 := div_le_div₀ (by positivity)
      (mul_le_mul hlog hpow_bd (norm_nonneg _) (by positivity)) (by linarith) hden_ge
    have h2 : (Real.log T) ^ 2 ≤ (Real.log x) ^ 2 := by
      gcongr; exact Real.log_nonneg (by linarith)
    calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ *
          ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ / ‖(σ : ℂ) + (y : ℂ) * I‖
        ≤ (C_hor * (Real.log T) ^ 2) * (x * Real.exp 1) / T := h1
      _ ≤ (C_hor * (Real.log x) ^ 2) * (x * Real.exp 1) / T := by gcongr
      _ = C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_pt
  have hlen : |c - (-1 / 2 : ℝ)| ≤ 2 + 1 / Real.log 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc ‖∫ σ in (-1 / 2 : ℝ)..c,
        -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * |c - (-1 / 2 : ℝ)| := hnorm
    _ ≤ C_hor * Real.exp 1 * (x * (Real.log x) ^ 2 / T) * (2 + 1 / Real.log 2) := by gcongr
    _ = C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) := by ring

/-- Left vertical edge bound for the explicit formula contour integral on `-1/2 + [-T', T'] * I`. -/
private lemma norm_left_explicitIntegrand_le {x T T' C_left : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hT'lo : T ≤ T') (hT'_le_x : T' ≤ x) (hC_left : 0 < C_left)
    (hleft : ∀ y : ℝ,
      ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C_left * Real.log (|y| + 2)) :
    ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      48 * C_left * (x * (Real.log x) ^ 2 / T) := by
  have hx_pos : 0 < x := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hle_int : ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y in (-T')..T', (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with y hy
      have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have hlog_y : Real.log (|y| + 2) ≤ 3 * Real.log x := by
        have h1 : |y| + 2 ≤ x ^ 3 := by
          have hsq : 4 ≤ x ^ 2 := by nlinarith
          have : |y| + 2 ≤ x + 2 := by linarith
          nlinarith
        calc Real.log (|y| + 2) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) h1
          _ = 3 * Real.log x := by rw [Real.log_pow]; ring
      have hld : ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          3 * C_left * Real.log x := by
        have h := hleft y
        have hcast : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by push_cast; ring
        rw [hcast]
        calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I)‖
            ≤ C_left * Real.log (|y| + 2) := h
          _ ≤ C_left * (3 * Real.log x) := by gcongr
          _ = 3 * C_left * Real.log x := by ring
      have hpow :
          ‖(x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ = x ^ (-1 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        simp
      have hden : (1 + |y|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
        have hre_val : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re = -1 / 2 := by simp
        have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        have h1 : (1 / 2 : ℝ) ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          rwa [hre_val, habs] at h
        have h2 : |y| ≤ ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
          have h := Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
          simpa using h
        linarith
      rw [norm_div, norm_mul, norm_neg, hpow]
      calc ‖logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            x ^ (-1 / 2 : ℝ) / ‖((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ (3 * C_left * Real.log x) * x ^ (-1 / 2 : ℝ) / ((1 + |y|) / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (2 / (1 + |y|)) := by
            field_simp; ring
    · exact (continuous_const.mul (continuous_const.div
        (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne'))).intervalIntegrable _ _
  have hint_abs : ∫ y in (-T')..T', (2 : ℝ) / (1 + |y|) = 4 * Real.log (1 + T') := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|)) (μ := volume) (a := -T') (b := 0) (c := T')
      ((continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')).intervalIntegrable _ _)
      ((continuous_const.div (continuous_const.add continuous_abs)
        (fun y ↦ (by positivity : (0 : ℝ) < 1 + |y|).ne')).intervalIntegrable _ _)
    rw [← hsplit]
    have hpos_int : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) = 2 * Real.log (1 + T') := by
      have hcongr : ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) =
          ∫ y in (0 : ℝ)..T', (2 : ℝ) * (1 + y)⁻¹ := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hT'_pos.le] at hy
        rw [abs_of_nonneg hy.1, div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hftc : ∫ y in (0 : ℝ)..T', (1 + y)⁻¹ = Real.log (1 + T') := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y ↦ Real.log (1 + y)) (f' := fun y ↦ (1 + y)⁻¹)
          (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 y := (hasDerivAt_id y).const_add 1
            simpa using h1.log (by linarith [hy.1]))
          ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy ↦ by
            rw [Set.uIcc_of_le hT'_pos.le] at hy
            change (1 : ℝ) + y ≠ 0
            linarith [hy.1])).intervalIntegrable
        simpa using h
      rw [hftc]
    have hneg_int : ∫ y in (-T')..(0 : ℝ), (2 : ℝ) / (1 + |y|) =
        ∫ y in (0 : ℝ)..T', (2 : ℝ) / (1 + |y|) := by
      have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (2 : ℝ) / (1 + |y|))
        (a := 0) (b := T')
      simpa only [neg_zero, abs_neg] using h.symm
    rw [hneg_int, hpos_int]; ring
  rw [intervalIntegral.integral_const_mul, hint_abs] at hle_int
  have hlog1T : Real.log (1 + T') ≤ 2 * Real.log x := by
    have h1 : 1 + T' ≤ x ^ 2 := by nlinarith
    calc Real.log (1 + T') ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log x := by rw [Real.log_pow]; ring
  have hlog1T_nn : 0 ≤ Real.log (1 + T') := Real.log_nonneg (by linarith)
  have hxm : x ^ (-1 / 2 : ℝ) ≤ x / T := by
    have h1 : x ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h2 : 1 ≤ x / T := (one_le_div (by linarith)).mpr (by linarith)
    linarith
  calc ‖∫ y in (-T')..T',
        -logDeriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (6 * C_left * Real.log x * x ^ (-1 / 2 : ℝ)) * (4 * Real.log (1 + T')) := hle_int
    _ ≤ (6 * C_left * Real.log x * (x / T)) * (4 * (2 * Real.log x)) := by gcongr
    _ = 48 * C_left * (x * (Real.log x) ^ 2 / T) := by ring

/-- **Truncated explicit formula for `Chebyshev.psi`**: there exists an absolute constant `C > 0`
such that for every `T ≥ 2`, there is a height `T' ∈ [T, T + 1]` (independent of `m`!) such that
for all `m : ℕ` with `2 ≤ m` and `T + 1 ≤ m`, setting `x = m + 1 / 2`:
`‖(Chebyshev.psi x : ℂ) - x + ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * x ^ ρ / ρ‖ ≤
  C * (x * (Real.log x) ^ 2 / T + Real.log x)`. -/
theorem exists_psi_truncated_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ∀ m : ℕ, 2 ≤ m → T + 1 ≤ (m : ℝ) →
          let x : ℝ := (m : ℝ) + 1 / 2
          ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
            ∑ ρ ∈ zetaZerosInBox 0 T',
              (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
            C * (x * (Real.log x) ^ 2 / T + Real.log x) := by
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_vonMangoldt_error_le
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C_left, hC_left, hleft⟩ := exists_norm_logDeriv_riemannZeta_neg_half_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_res0 : ℝ := ‖logDeriv riemannZeta 0‖ / Real.log 2
  set C_h : ℝ := (2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2)) / (2 * π)
  set C_l : ℝ := (48 * C_left) / (2 * π)
  set C_tot : ℝ := C_per + C_h + C_l + C_res0 + 1
  refine ⟨C_tot, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor T hT
  refine ⟨T', hT'lo, hT'hi, fun m hm hmT ↦ ?_⟩
  set x : ℝ := (m : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp only [x]; linarith
  have hx_pos : 0 < x := by linarith
  have hT'_le_x : T' ≤ x := by dsimp only [x]; linarith
  have hT'_pos : 0 < T' := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  -- Step 1: Truncated Perron at height `T'`.
  have hper_T' := hper m T' hm (by linarith)
  have hper_T : ‖((2 * π : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t) - (Chebyshev.psi x : ℂ)‖ ≤
      C_per * (x * (Real.log x) ^ 2 / T) := by
    refine hper_T'.trans ?_
    gcongr
  -- Step 2: Residue theorem on the rectangle `z_bl = -1/2 - T'*I`, `w_tr = c + T'*I`.
  set F : ℂ → ℂ := fun s ↦ -logDeriv riemannZeta s * (x : ℂ) ^ s / s
  set z_bl : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
  set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  have hz_re : z_bl.re = -1 / 2 := by simp [z_bl]
  have hz_im : z_bl.im = -T' := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = T' := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-1 : ℝ) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm,
      Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
    exact ⟨⟨by linarith [hs.1.1, hz_re], by linarith [hs.1.2, hw_re]⟩,
      ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_all : Finset ℂ := insert 0 (insert 1 (zetaZerosInBox (-1) (T' + 1)))
  -- `F` is differentiable on `U \ S_all`.
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := by
    intro s hs
    obtain ⟨hsU, hsS⟩ := hs
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦
      hsS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hs1 : s ≠ 1 := fun h ↦ hsS (Finset.mem_coe.mpr (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζs : riemannZeta s ≠ 0 := by
      intro h0
      apply hsS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      rw [mem_zetaZerosInBox]
      have hre1 : s.re ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
      exact ⟨h0, hsU.1.1.le, hre1, abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩
    have hlog_an : AnalyticAt ℂ (logDeriv riemannZeta) s :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))) s
    exact ((hlog_an.differentiableAt.neg.mul hpow_diff).div
      differentiableAt_id hs0).differentiableWithinAt
  -- `rectBoundary z_bl w_tr` avoids `S_all`.
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    have hfr := Complex.frontier_rectangle z_bl w_tr
    rw [hfr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, mem_zetaZerosInBox] at hmem
    rcases hmem with rfl | rfl | ⟨hζ, hlo, hhi, _⟩
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, one_re, one_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have hre_strip : 0 < s.re ∧ s.re < 1 := by
        have hlt1 : s.re < 1 := by
          by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζ
        have hgt0 : 0 < s.re := by
          by_contra h; push Not at h
          exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        exact ⟨hgt0, hlt1⟩
      have him_ne := hno_zero s hζ
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact him_ne (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact him_ne (by rw [him, abs_of_pos hT'_pos])
      · linarith
      · linarith
  -- Apply `classicalResidueTheorem_nullHomologous`.
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  -- Compute the sum of `windingNumber * residue` over `S_all`.
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s =
      -logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    have h0_not : (0 : ℂ) ∉ insert (1 : ℂ) (zetaZerosInBox (-1) (T' + 1)) := by
      simp only [Finset.mem_insert, zero_ne_one, false_or, mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; rw [riemannZeta_zero] at hζ; norm_num at hζ
    have h1_not : (1 : ℂ) ∉ zetaZerosInBox (-1) (T' + 1) := by
      simp only [mem_zetaZerosInBox]
      rintro ⟨hζ, _⟩; exact riemannZeta_ne_zero_of_one_le_re (by norm_num) hζ
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    rw [hw0, hw1, one_mul, one_mul, residue_explicitIntegrand_zero hx_pos,
      residue_explicitIntegrand_one hx_pos]
    have hsub_box : zetaZerosInBox 0 T' ⊆ zetaZerosInBox (-1) (T' + 1) := by
      intro ρ hρ
      obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
      exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ zetaZerosInBox (-1) (T' + 1),
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ zetaZerosInBox 0 T', -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne him (hno_zero ρ hζ)
        have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        rw [hwρ, one_mul, residue_explicitIntegrand_zero_point hx_pos hρ0 hρ1]
      · intro ρ hρ hnot
        obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hρ
        have hgt0 : 0 < ρ.re := by
          by_contra h; push Not at h
          exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hgt0.le, hhi, hle⟩)
        have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          have : |ρ.im| ≤ T' := abs_le.mpr hmem.2
          linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hsum_zeros]
    have hneg_sum :
        ∑ ρ ∈ zetaZerosInBox 0 T', -(zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
        -(∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    rw [hneg_sum]
    ring
  -- Step 3: Decompose the contour integral into the 4 rectangle edges.
  have hF_cont_front : ContinuousOn F (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  have hright_eq : (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      ∫ t in (-T')..T', (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        TauCeti.perronIntegrand x c t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]
  set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_left : ℂ := ∫ y in (-T')..T', F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set I_right : ℂ := ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hdiv_res : ((2 * π : ℝ) : ℂ)⁻¹ * I_right =
      (-logDeriv riemannZeta 0 + (x : ℂ) -
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    have hI_right : I * I_right =
        2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
          ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) +
        (I_top - I_bot + I * I_left) := by
      have hres' : I_bot - I_top + I * I_right - I * I_left =
          2 * (π : ℂ) * I * (-logDeriv riemannZeta 0 + (x : ℂ) -
            ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ) := by
        simpa only [I_bot, I_top, I_left, I_right, ofReal_neg, ofReal_div,
          ofReal_one, ofReal_ofNat] using hres
      linear_combination hres'
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hI_right
    have hlhs :
        (2 * (π : ℂ) * I)⁻¹ * (I * I_right) = ((2 * π : ℝ) : ℂ)⁻¹ * I_right := by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
    exact hmul
  -- Step 4: Bound the 3 error edges `I_top`, `I_bot`, `I_left`.
  have hI_top :
      ‖I_top‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_le hx2 hT (by linarith)
      (by rwa [abs_of_pos hT'_pos]) hC_hor (fun σ h1 h2 ↦ (hhor_bd σ h1 h2).1)
  have hI_bot :
      ‖I_bot‖ ≤ C_hor * Real.exp 1 * (2 + 1 / Real.log 2) * (x * (Real.log x) ^ 2 / T) :=
    norm_horizontal_explicitIntegrand_le hx2 hT (by linarith)
      (by rwa [abs_neg, abs_of_pos hT'_pos]) hC_hor (fun σ h1 h2 ↦ by
        have heq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I := by push_cast; ring
        rw [heq]; exact (hhor_bd σ h1 h2).2)
  have hI_left : ‖I_left‖ ≤ 48 * C_left * (x * (Real.log x) ^ 2 / T) :=
    norm_left_explicitIntegrand_le hx2 hT hT'lo hT'_le_x hC_left hleft
  -- Combine Perron + contour identity + edge bounds!
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hres0_bd : ‖logDeriv riemannZeta 0‖ ≤ C_res0 * Real.log x := by
    dsimp only [C_res0]
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc ‖logDeriv riemannZeta 0‖ = ‖logDeriv riemannZeta 0‖ * 1 := (mul_one _).symm
      _ ≤ ‖logDeriv riemannZeta 0‖ * (Real.log x / Real.log 2) := by gcongr
      _ = ‖logDeriv riemannZeta 0‖ / Real.log 2 * Real.log x := by ring
  have hdiff_id : (Chebyshev.psi x : ℂ) - (x : ℂ) +
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      -(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
      (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
    linear_combination hdiv_res
  dsimp only
  rw [hdiff_id]
  have htri1 : ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
      (-logDeriv riemannZeta 0) +
      (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ ≤
      ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ +
      ‖logDeriv riemannZeta 0‖ +
      (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ := by
    calc _ ≤ ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
              (-logDeriv riemannZeta 0)‖ +
            ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ := norm_add_le _ _
      _ ≤ (‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ))‖ +
            ‖-logDeriv riemannZeta 0‖) +
            ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖ := by
          gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg, norm_neg, norm_mul, hnorm_2piI]
  have hedges : ‖I_top - I_bot + I * I_left‖ ≤ ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ := by
    calc ‖I_top - I_bot + I * I_left‖
        ≤ ‖I_top - I_bot‖ + ‖I * I_left‖ := norm_add_le _ _
      _ ≤ (‖I_top‖ + ‖I_bot‖) + ‖I_left‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
            gcongr; exact norm_sub_le I_top I_bot
  have hper_I : ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ ≤
      C_per * (x * (Real.log x) ^ 2 / T) := by
    rwa [hright_eq]
  have hcomb : (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) ≤
      (C_h + C_l) * (x * (Real.log x) ^ 2 / T) := by
    have h1 : ‖I_top‖ + ‖I_bot‖ + ‖I_left‖ ≤
        (2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) + 48 * C_left) *
          (x * (Real.log x) ^ 2 / T) := by linarith
    calc (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖)
        ≤ (2 * π)⁻¹ * ((2 * C_hor * Real.exp 1 * (2 + 1 / Real.log 2) + 48 * C_left) *
            (x * (Real.log x) ^ 2 / T)) := by gcongr
      _ = (C_h + C_l) * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_h, C_l]; ring
  have h2pi_nn : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  have hper_nn : 0 ≤ x * (Real.log x) ^ 2 / T := by positivity
  have hlog_nn : 0 ≤ Real.log x := hlogx_pos.le
  have hCh_nn : 0 ≤ C_h := by positivity
  have hCl_nn : 0 ≤ C_l := by positivity
  have hCres_nn : 0 ≤ C_res0 := by positivity
  calc ‖-(((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)) +
          (-logDeriv riemannZeta 0) +
          (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left)‖
      ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * I_right - (Chebyshev.psi x : ℂ)‖ +
          ‖logDeriv riemannZeta 0‖ +
          (2 * π)⁻¹ * ‖I_top - I_bot + I * I_left‖ := htri1
    _ ≤ C_per * (x * (Real.log x) ^ 2 / T) + C_res0 * Real.log x +
          (2 * π)⁻¹ * (‖I_top‖ + ‖I_bot‖ + ‖I_left‖) := by gcongr
    _ ≤ C_per * (x * (Real.log x) ^ 2 / T) + C_res0 * Real.log x +
          (C_h + C_l) * (x * (Real.log x) ^ 2 / T) := by gcongr
    _ ≤ C_tot * (x * (Real.log x) ^ 2 / T + Real.log x) := by
          dsimp only [C_tot]; nlinarith

/-- **Short-interval difference form of the truncated explicit formula**: for every `T ≥ 2`,
there exists `T' ∈ [T, T + 1]` such that for all `2 ≤ m₁ ≤ m₂` with `T + 1 ≤ m₁`, setting
`x₁ = m₁ + 1 / 2` and `x₂ = m₂ + 1 / 2`, the short-interval error
`|Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁)|` is bounded by
`(x₂ - x₁) * ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) +
  C * (x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂)`. -/
theorem exists_psi_sub_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
        ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ ≤ m₂ → T + 1 ≤ (m₁ : ℝ) →
          let x₁ : ℝ := (m₁ : ℝ) + 1 / 2
          let x₂ : ℝ := (m₂ : ℝ) + 1 / 2
          |Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁)| ≤
            (x₂ - x₁) * (∑ ρ ∈ zetaZerosInBox 0 T',
              (zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)) +
            C * (x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂) := by
  obtain ⟨C, hC, hexp⟩ := exists_psi_truncated_explicit_formula
  refine ⟨2 * C, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT'lo, hT'hi, hT'⟩ := hexp T hT
  refine ⟨T', hT'lo, hT'hi, fun m₁ m₂ hm₁ hm₁₂ hm₁T ↦ ?_⟩
  set x₁ : ℝ := (m₁ : ℝ) + 1 / 2
  set x₂ : ℝ := (m₂ : ℝ) + 1 / 2
  have hx₁2 : 2 ≤ x₁ := by
    have hm₁_r : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    dsimp only [x₁]; linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₁₂
    dsimp only [x₁, x₂]; linarith
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₂_pos : 0 < x₂ := by linarith
  have h1 := hT' m₁ hm₁ hm₁T
  have h2 := hT' m₂ (hm₁.trans hm₁₂) (hm₁T.trans (by exact_mod_cast hm₁₂))
  -- Subtract the two complex explicit formulas and take real part.
  set Z : ℂ := ∑ ρ ∈ zetaZerosInBox 0 T',
      (zetaZeroOrder ρ : ℂ) * (((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ)
  have hsub_eq : (((Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁) : ℝ) : ℂ) + Z) =
      ((Chebyshev.psi x₂ : ℂ) - (x₂ : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x₂ : ℂ) ^ ρ / ρ) -
      ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ) := by
    have hZ :
        Z = (∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x₂ : ℂ) ^ ρ / ρ) -
          (∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ) := by
      dsimp only [Z]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    rw [hZ]; push_cast; ring
  have herr_mono : x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁ ≤
      x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂ := by
    have hlog1 : 0 ≤ Real.log x₁ := Real.log_nonneg (by linarith)
    have hlog12 : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log hx₁_pos hx₁₂
    have hsq : (Real.log x₁) ^ 2 ≤ (Real.log x₂) ^ 2 := by gcongr
    have hmul : x₁ * (Real.log x₁) ^ 2 ≤ x₂ * (Real.log x₂) ^ 2 := by gcongr
    have hdiv : x₁ * (Real.log x₁) ^ 2 / T ≤ x₂ * (Real.log x₂) ^ 2 / T := by gcongr
    linarith
  have hnorm_comb :
      ‖((Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁) : ℝ) : ℂ)‖ ≤
        ‖Z‖ + 2 * C * (x₂ * (Real.log x₂) ^ 2 / T + Real.log x₂) := by
    have htri : ‖((Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁) : ℝ) : ℂ)‖ ≤
        ‖((Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁) : ℝ) : ℂ) + Z‖ + ‖Z‖ := by
      have := norm_sub_le
        (((Chebyshev.psi x₂ - Chebyshev.psi x₁ - (x₂ - x₁) : ℝ) : ℂ) + Z) Z
      simpa only [add_sub_cancel_right] using this
    rw [hsub_eq] at htri
    have hsub_le := (norm_sub_le _ _).trans (add_le_add h2 h1)
    nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_comb
  -- Bound `‖Z‖ ≤ (x₂ - x₁) * ∑ ρ, (zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)` via FTC!
  have hZ_bd : ‖Z‖ ≤ (x₂ - x₁) * ∑ ρ ∈ zetaZerosInBox 0 T',
      (zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    obtain ⟨hgt0, hlt1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
    have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
    have hftc :
        ((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ = ∫ t in x₁..x₂, (t : ℂ) ^ (ρ - 1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t : ℂ) ^ ρ / ρ) (f' := fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le hx₁₂] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hx₁_pos ht.1
          have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1) * 1) t :=
            ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [ht_pos]))).comp_ofReal
          have hd' := hd.div_const ρ
          rwa [mul_one, mul_div_cancel_left₀ _ hρ0] at hd')
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          rw [Set.uIcc_of_le hx₁₂] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hx₁_pos ht.1
          have hcont : ContinuousAt (fun u : ℝ ↦ (u : ℂ) ^ (ρ - 1)) t :=
            ((hasDerivAt_id (t : ℂ)).cpow_const
              (Or.inl (by simp [ht_pos]))).comp_ofReal.continuousAt
          exact hcont.continuousWithinAt)
      rw [h]; ring
    have hint_bd :
        ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖ ≤ (x₂ - x₁) * x₁ ^ (ρ.re - 1) := by
      rw [hftc]
      have hpt :
          ∀ t ∈ Set.uIoc x₁ x₂, ‖(t : ℂ) ^ (ρ - 1)‖ ≤ x₁ ^ (ρ.re - 1) := by
        intro t ht
        rw [Set.uIoc_of_le hx₁₂] at ht
        have ht_pos : 0 < t := hx₁_pos.trans ht.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [sub_re, one_re]
        exact Real.rpow_le_rpow_of_nonpos hx₁_pos ht.1.le (by linarith)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.mpr hx₁₂), mul_comm] at h
      exact h
    rw [norm_mul, Complex.norm_natCast]
    calc (zetaZeroOrder ρ : ℝ) * ‖((x₂ : ℂ) ^ ρ - (x₁ : ℂ) ^ ρ) / ρ‖
        ≤ (zetaZeroOrder ρ : ℝ) * ((x₂ - x₁) * x₁ ^ (ρ.re - 1)) := by gcongr
      _ = (x₂ - x₁) * ((zetaZeroOrder ρ : ℝ) * x₁ ^ (ρ.re - 1)) := by ring
  linarith

end RiemannZeta

