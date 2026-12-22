module

public import PaperLib.NumberTheory.ZetaMoments.SmoothedPerron

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Shifted Smoothed Perron Explicit Formula for `-ζ'/ζ`

Proves the shifted smoothed Perron explicit formula for
`(-logDeriv riemannZeta s) * Real.log x + deriv (-logDeriv riemannZeta) s` on
`1 / 2 < s.re ≤ 2`, `T / 2 ≤ s.im ≤ 3 * T` via rectangular contour shifting from `Re z = 3`
to `Re z = -(2M + 1)`.

## Main declarations

- `RiemannZeta.exists_smoothed_perron_logDeriv_formula`: shifted smoothed Perron explicit formula
  for `(-logDeriv riemannZeta s) * log x + deriv (-logDeriv riemannZeta) s`.
- `RiemannZeta.exists_smoothed_perron_logDeriv_formula_nonvacuous`: intended-domain non-vacuity
  check at `(T = 10, x = 4, s = 3 / 2 + 10 * I)`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace RiemannZeta

/-! ### Section 4: Shifted smoothed Perron explicit formula for `-ζ'/ζ` -/

private noncomputable def shiftIntegrand (x : ℝ) (s z : ℂ) : ℂ :=
  (-logDeriv riemannZeta z) * (x : ℂ) ^ (z - s) / (z - s) ^ 2

private lemma residue_mul_neg_logDeriv_zeta {f h : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ (-logDeriv f z) * h z) z₀ = -(n : ℂ) * h z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have hlogg := AnalyticAt.logDeriv hg_an hg_ne
  have hmero_ld : MeromorphicAt (logDeriv f) z₀ :=
    (((analyticAt_const (v := (n : ℂ))).meromorphicAt.mul
      (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add hlogg.meromorphicAt).congr hgerm.symm
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * ((-logDeriv f z) * h z)) (𝓝[≠] z₀)
      (𝓝 (-(n : ℂ) * h z₀)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * logDeriv g z * h z) z₀ :=
      (continuousAt_const.mul hh.continuousAt).sub
        (((continuousAt_id.sub continuousAt_const).mul hlogg.continuousAt).mul hh.continuousAt)
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    rw [show -(n : ℂ) * h z₀ - (z₀ - z₀) * logDeriv g z₀ * h z₀ = -(n : ℂ) * h z₀ by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz hzne
    rw [hz]; field_simp [sub_ne_zero.mpr hzne]; ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hmero_ld.neg.mul hh.meromorphicAt) htend

private lemma meromorphicOrderAt_riemannZeta_of_strip {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    meromorphicOrderAt riemannZeta ρ = ((zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] ρ] (fun z : ℂ ↦ (z - 1)⁻¹) * riemannZeta₁ := by
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hρ1)] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
  have hinv0 : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
    rw [hinv_an.meromorphicOrderAt_eq,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]; rfl
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul hinv_an.meromorphicAt (analyticAt_riemannZeta₁ ρ).meromorphicAt,
    hinv0, zero_add, meromorphicOrderAt_riemannZeta₁_eq]

private lemma residue_shiftIntegrand_s {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs1 : s ≠ 1) (hζs : riemannZeta s ≠ 0) :
    TauCeti.Contour.residue (shiftIntegrand x s) s =
      (-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s := by
  set g : ℂ → ℂ := fun z ↦ (-logDeriv riemannZeta z) * (x : ℂ) ^ (z - s)
  have hlog_an :=
    AnalyticAt.logDeriv (analyticOn_riemannZeta s hs1) hζs
  have hg_an : AnalyticAt ℂ g s := hlog_an.neg.mul
    (((differentiable_id.sub_const s).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt s)
  rw [show shiftIntegrand x s = fun z ↦ g z / (z - s) ^ (1 + 1) by ext z; simp [shiftIntegrand, g],
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 1, iteratedDeriv_one]
  have hd_pow : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z - s)) (Real.log x : ℂ) s := by
    simpa [sub_self, Complex.cpow_zero, Complex.ofReal_log hx.le] using
      (((hasDerivAt_id s).sub_const s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
  have hd_g : HasDerivAt g (deriv (-logDeriv riemannZeta) s * (x : ℂ) ^ (s - s) +
      (-logDeriv riemannZeta s) * (Real.log x : ℂ)) s :=
    hlog_an.neg.differentiableAt.hasDerivAt.mul hd_pow
  rw [hd_g.deriv, sub_self, Complex.cpow_zero, mul_one]
  simp only [Nat.factorial_one, Nat.cast_one, div_one]; ring

private lemma fiftyFour_le_exp_four : (54 : ℝ) ≤ Real.exp 4 := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (2.718 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have he4 : (54 : ℝ) < Real.exp 1 ^ 4 := by nlinarith
  rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_natCast_mul]; norm_num]; exact he4.le

private lemma exp_two_log_add_four_eq {T : ℝ} (hT : 0 < T) :
    Real.exp (2 * Real.log T + 4) = T ^ 2 * Real.exp 4 := by
  rw [Real.exp_add, show (2 : ℝ) * Real.log T = ((2 : ℕ) : ℝ) * Real.log T by norm_num,
    Real.exp_natCast_mul, Real.exp_log hT]

private lemma norm_right_edge_shift_sub_sum_le {x T H : ℝ}
    (hx2 : 2 ≤ x) (hT : 10 ≤ T) (hH : Real.exp (2 * Real.log T + 4) + x ^ 4 ≤ H)
    {s : ℂ} (hs_lo : 1 / 2 < s.re) (hs_hi : s.re ≤ 2) (him_lo : T / 2 ≤ s.im)
    (him_hi : s.im ≤ 3 * T) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I)) -
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
          (Real.log (x / (n : ℝ)) : ℂ)‖ ≤
      2 * (-logDeriv riemannZeta 3).re := by
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hH_gt : 500 * T < H := by
    have he4 := fiftyFour_le_exp_four; have hexp := exp_two_log_add_four_eq hT_pos
    have hx4 : 0 ≤ x ^ 4 := by positivity
    nlinarith
  have hH_pos : 0 < H := by linarith
  set c : ℝ := 3 - s.re
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith
  have hc_lt : c < 5 / 2 := by dsimp only [c]; linarith
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (3 : ℂ) := by
    simpa only [LSeriesSummable, LSeries.term] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : (1 : ℝ) < (3 : ℂ).re)
  let termFn : ℕ → ℝ → ℂ := fun n y ↦
    LSeries.term (fun k ↦ (Λ k : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n *
      ((x : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I - s) / ((3 : ℂ) + (y : ℂ) * I - s) ^ 2)
  have hterm_cont : ∀ n : ℕ, Continuous (termFn n) := fun n ↦ by
    have hline : Continuous fun y : ℝ ↦ (3 : ℂ) + (y : ℂ) * I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hpow : Continuous fun y : ℝ ↦ (x : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I - s) :=
      (differentiable_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).continuous.comp
        (hline.sub continuous_const)
    have hker : Continuous fun y : ℝ ↦
        (x : ℂ) ^ ((3 : ℂ) + (y : ℂ) * I - s) / ((3 : ℂ) + (y : ℂ) * I - s) ^ 2 :=
      hpow.div ((hline.sub continuous_const).pow 2) fun y h ↦ by
        have hre := congrArg Complex.re (sq_eq_zero_iff.mp h); simp at hre; linarith
    have ht : Continuous fun y : ℝ ↦
        LSeries.term (fun k ↦ (Λ k : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using continuous_const
      · simp only [LSeries.term_of_ne_zero hn]
        exact continuous_const.div (hline.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
          fun y h ↦ Nat.cast_ne_zero.mpr hn ((Complex.cpow_eq_zero_iff _ _).mp h).1
    exact ht.mul hker
  have hlin_top : ∑' n : ℕ, ∫⁻ y in Set.Ioc (-H) H, ‖termFn n y‖ₑ ≠ ⊤ := by
    have hstep : ∀ n : ℕ, ∫⁻ y in Set.Ioc (-H) H, ‖termFn n y‖ₑ ≤
        ENNReal.ofReal (‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 : ℂ) n‖ * x ^ c) *
          ENNReal.ofReal (2 * H) := fun n ↦ by
      have hbd : ∀ y : ℝ, ‖termFn n y‖ₑ ≤
          ENNReal.ofReal (‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 : ℂ) n‖ * x ^ c) := fun y ↦ by
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow,
          show ((3 : ℂ) + (y : ℂ) * I - s).re = c by simp [c]]
        have hden_ge : 1 ≤ ‖(3 : ℂ) + (y : ℂ) * I - s‖ ^ 2 := by
          have h1 := Complex.re_le_norm ((3 : ℂ) + (y : ℂ) * I - s)
          rw [show ((3 : ℂ) + (y : ℂ) * I - s).re = c by simp [c]] at h1; nlinarith
        exact mul_le_mul (LSeries.norm_term_le_of_re_le_re _ (by simp) n)
          (div_le_self (Real.rpow_nonneg hx_pos.le c) hden_ge) (by positivity) (norm_nonneg _)
      calc ∫⁻ y in Set.Ioc (-H) H, ‖termFn n y‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (-H) H,
              ENNReal.ofReal (‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 : ℂ) n‖ * x ^ c) :=
            lintegral_mono hbd
        _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, show H - -H = 2 * H by ring]
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hLsum.norm.mul_right _)]
    exact ENNReal.ofReal_lt_top
  let termInt : ℕ → ℂ := fun n ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in (-H)..H, termFn n y
  let termMain : ℕ → ℂ := fun n ↦
    (Λ n : ℂ) / (n : ℂ) ^ s * ((max 0 (Real.log (x / (n : ℝ))) : ℝ) : ℂ)
  have hinterchange : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I) = ∑' n : ℕ, termInt n := by
    have hL_eq : ∀ y : ℝ, -logDeriv riemannZeta ((3 : ℂ) + (y : ℂ) * I) =
        ∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) ((3 : ℂ) + (y : ℂ) * I) n := fun y ↦ by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (3 : ℂ) + (y : ℂ) * I) (by simp)
      rw [logDeriv_apply, ← neg_div]; simpa only [LSeries] using h.symm
    rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
    have hcongr : ∫ y in Set.Ioc (-H) H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I) =
        ∫ y in Set.Ioc (-H) H, ∑' n : ℕ, termFn n y :=
      setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        simp only [shiftIntegrand, termFn, hL_eq y, tsum_mul_right, mul_div_assoc]
    rw [hcongr, MeasureTheory.integral_tsum (fun n ↦ (hterm_cont n).aestronglyMeasurable) hlin_top,
      ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      simp only [termInt, intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
  have hterm_eval : ∀ n : ℕ, 1 ≤ n → termInt n = ((Λ n : ℂ) / (n : ℂ) ^ s) *
      (smoothedPerronKernel (x / (n : ℝ)) c H + ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t in (-H - s.im)..(-H),
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) ^ 2) -
         ∫ t in (H - s.im)..H,
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) ^ 2)) := by
    intro n hn
    have hn_ne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpt : ∀ y : ℝ, termFn n y = ((Λ n : ℂ) / (n : ℂ) ^ s) *
        (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + ((y - s.im : ℝ) : ℂ) * I) /
          ((c : ℂ) + ((y - s.im : ℝ) : ℂ) * I) ^ 2) := fun y ↦ by
      have hw : (3 : ℂ) + (y : ℂ) * I - s = (c : ℂ) + ((y - s.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [c]
      have h3y : (3 : ℂ) + (y : ℂ) * I = s + ((c : ℂ) + ((y - s.im : ℝ) : ℂ) * I) := by
        rw [← hw]; ring
      dsimp only [termFn]
      rw [LSeries.term_of_ne_zero hn_ne, hw, h3y, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn_ne),
        Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx_pos.le hn_pos.le,
        Complex.ofReal_natCast]; ring
    simp only [termInt, hpt, intervalIntegral.integral_const_mul]
    let g : ℝ → ℂ := fun t ↦
      ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) ^ 2
    have hsub : ∫ y in (-H)..H, g (y - s.im) = ∫ t in (-H - s.im)..(H - s.im), g t := by
      simp [intervalIntegral.integral_comp_sub_right]
    have hg_cont : Continuous g := by
      have hline : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * I :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hx_pos hn_pos).ne'))).div
        (hline.pow 2) fun t h ↦ by
          have hre := congrArg Complex.re (sq_eq_zero_iff.mp h); simp at hre; linarith
    have hsplit_int : ∫ t in (-H - s.im)..(H - s.im), g t = (∫ t in (-H)..H, g t) +
        ((∫ t in (-H - s.im)..(-H), g t) - ∫ t in (H - s.im)..H, g t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-H - s.im) (-H))
        (hg_cont.intervalIntegrable (μ := volume) (-H) (H - s.im))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-H) (H - s.im))
        (hg_cont.intervalIntegrable (μ := volume) (H - s.im) H)
      linear_combination -h1 + h2
    rw [hsub, hsplit_int, mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹ _, mul_assoc, smoothedPerronKernel_def]
    ring
  have hzero_out : ∀ n : ℕ, n ∉ Finset.Icc 1 ⌊x⌋₊ → termMain n = 0 := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [termMain, ArithmeticFunction.map_zero]
    · have hgt : ⌊x⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and] at hn; exact Nat.not_le.mp (hn hn_pos)
      have hxdiv := (div_lt_one (Nat.cast_pos.mpr hn_pos)).mpr ((Nat.floor_lt hx_pos.le).mp hgt)
      simp [termMain,
        max_eq_left (Real.log_neg (div_pos hx_pos (Nat.cast_pos.mpr hn_pos)) hxdiv).le]
  have hmax_sum : ∑' n : ℕ, termMain n =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) / (n : ℂ) ^ s * (Real.log (x / (n : ℝ)) : ℂ) := by
    rw [tsum_eq_sum hzero_out]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    simp [termMain, max_eq_right (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le))]
  have hsum_main : Summable termMain := summable_of_ne_finset_zero hzero_out
  have hsum_err : Summable fun n : ℕ ↦ 2 * (Λ n / (n : ℝ) ^ (3 : ℝ)) := by
    have h3 := ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num : (1 : ℝ) < (3 : ℂ).re)
    refine (h3.norm.mul_left 2).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.map_zero]
    · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.re_ofNat]
  have herr_term : ∀ n : ℕ, ‖termInt n - termMain n‖ ≤ 2 * (Λ n / (n : ℝ) ^ (3 : ℝ)) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [termInt, termFn, termMain, LSeries.term, ArithmeticFunction.map_zero]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [hterm_eval n hn_pos, show termMain n =
        ((Λ n : ℂ) / (n : ℂ) ^ s) * ((max 0 (Real.log (x / (n : ℝ))) : ℝ) : ℂ) from rfl,
      ← mul_sub, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hn_pos]
    have hker_bd := norm_smoothedPerronKernel_sub_max_log_le
      (u := x / (n : ℝ)) (c := c) (H := H) (div_pos hx_pos hn_rpos) (by linarith) hH_pos
    have htail_bd : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Set.uIoc a b, H / 2 ≤ |t|) → b - a ≤ 3 * T →
        ‖∫ t in a..b, ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
            ((c : ℂ) + (t : ℂ) * I) ^ 2‖ ≤ (3 * T) * ((x / (n : ℝ)) ^ c / (H ^ 2 / 4)) := by
      intro a b hab ht_ge hlen
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ ↦ ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
          ((c : ℂ) + (t : ℂ) * I) ^ 2) (a := a) (b := b)
        (C := (x / (n : ℝ)) ^ c / (H ^ 2 / 4)) fun t ht ↦ by
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hx_pos hn_rpos), norm_pow,
            show ((c : ℂ) + (t : ℂ) * I).re = c by simp]
          have ht1 := ht_ge t ht
          have ht2 := Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
          rw [show ((c : ℂ) + (t : ℂ) * I).im = t by simp] at ht2
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (div_pos hx_pos hn_rpos).le c)
            (by positivity) (by nlinarith [norm_nonneg ((c : ℂ) + (t : ℂ) * I)])
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
      calc ‖_‖ ≤ (x / (n : ℝ)) ^ c / (H ^ 2 / 4) * (b - a) := h1
        _ ≤ (3 * T) * ((x / (n : ℝ)) ^ c / (H ^ 2 / 4)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlen (by positivity)
    have htail1 := htail_bd (-H - s.im) (-H) (by linarith) (fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
      (by linarith)
    have htail2 := htail_bd (H - s.im) H (by linarith) (fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
      (by linarith)
    have hnorm_2pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    let Btail : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t in (-H - s.im)..(-H),
          ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) ^ 2) -
       ∫ t in (H - s.im)..H,
          ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) ^ 2)
    have htail_tot : ‖Btail‖ ≤ (x / (n : ℝ)) ^ c / H := by
      dsimp only [Btail]; rw [norm_mul, hnorm_2pi]
      have hdiff := (norm_sub_le _ _).trans (add_le_add htail1 htail2)
      have hle1 : 12 * T / (Real.pi * H) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
      calc (2 * Real.pi)⁻¹ * ‖_‖
          ≤ (2 * Real.pi)⁻¹ * (2 * ((3 * T) * ((x / (n : ℝ)) ^ c / (H ^ 2 / 4)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (12 * T / (Real.pi * H)) * ((x / (n : ℝ)) ^ c / H) := by
            field_simp [Real.pi_ne_zero, hH_pos.ne']; ring
        _ ≤ 1 * ((x / (n : ℝ)) ^ c / H) := by gcongr
        _ = (x / (n : ℝ)) ^ c / H := one_mul _
    let Aker : ℂ := smoothedPerronKernel (x / (n : ℝ)) c H
    let Cmax : ℂ := ((max 0 (Real.log (x / (n : ℝ))) : ℝ) : ℂ)
    have hcomb_ker : ‖Aker + Btail - Cmax‖ ≤ 2 * ((x / (n : ℝ)) ^ c / H) :=
      calc ‖Aker + Btail - Cmax‖ = ‖(Aker - Cmax) + Btail‖ := by ring_nf
        _ ≤ ‖Aker - Cmax‖ + ‖Btail‖ := norm_add_le _ _
        _ ≤ (x / (n : ℝ)) ^ c / H + (x / (n : ℝ)) ^ c / H := add_le_add hker_bd htail_tot
        _ = 2 * ((x / (n : ℝ)) ^ c / H) := by ring
    have hxc : x ^ c / H ≤ 1 := by
      have hc4 : c ≤ ((4 : ℕ) : ℝ) := by norm_num; linarith
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hc4
      rw [Real.rpow_natCast] at h1
      rw [div_le_one hH_pos]; linarith [Real.exp_pos (2 * Real.log T + 4)]
    have hpow_n : (n : ℝ) ^ s.re * (n : ℝ) ^ c = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_add hn_rpos]; congr 1; dsimp only [c]; ring
    calc Λ n / (n : ℝ) ^ s.re * ‖Aker + Btail - Cmax‖
        ≤ Λ n / (n : ℝ) ^ s.re * (2 * ((x / (n : ℝ)) ^ c / H)) :=
          mul_le_mul_of_nonneg_left hcomb_ker
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = 2 * (x ^ c / H) * (Λ n / (n : ℝ) ^ (3 : ℝ)) := by
          rw [Real.div_rpow hx_pos.le hn_rpos.le, ← hpow_n]; ring
      _ ≤ 2 * 1 * (Λ n / (n : ℝ) ^ (3 : ℝ)) := by gcongr
      _ = 2 * (Λ n / (n : ℝ) ^ (3 : ℝ)) := by ring
  have hsum_int : Summable termInt :=
    by simpa using (Summable.of_norm_bounded hsum_err herr_term).add hsum_main
  rw [hinterchange, ← hmax_sum, ← hsum_int.tsum_sub hsum_main]
  have htsum_eq : ∑' n : ℕ, 2 * (Λ n / (n : ℝ) ^ (3 : ℝ)) = 2 * (-logDeriv riemannZeta 3).re := by
    rw [tsum_mul_left]; congr 1
    have hL3 : LSeries (fun n ↦ (Λ n : ℂ)) (3 : ℂ) =
        ((∑' n : ℕ, Λ n / (n : ℝ) ^ (3 : ℝ) : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      congr 1 with n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, ArithmeticFunction.map_zero]
      · simp only [LSeries.term_of_ne_zero hn, Complex.ofReal_div]
        congr 1; rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast,
          Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hre := congrArg Complex.re
      (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := 3) (by norm_num))
    rw [← show LSeries (fun n ↦ (Λ n : ℂ)) (3 : ℂ) =
      LSeries (↗ArithmeticFunction.vonMangoldt) (3 : ℂ) from rfl, hL3, Complex.ofReal_re] at hre
    have hre' : ∑' n : ℕ, Λ n / (n : ℝ) ^ (3 : ℝ) = (-logDeriv riemannZeta 3).re := by
      simpa [logDeriv_apply, neg_div] using hre
    exact hre'
  rw [← htsum_eq]
  exact (norm_tsum_le_tsum_norm (hsum_err.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    herr_term)).trans (Summable.tsum_le_tsum herr_term
    (hsum_err.of_nonneg_of_le (fun _ ↦ norm_nonneg _) herr_term) hsum_err)

private lemma integral_log_one_add_abs_div_one_add_sq_le {K : ℝ} (hK : 0 ≤ K) :
    ∫ u in (-K)..K, Real.log (1 + |u|) / (1 + u ^ 2) ≤ 16 := by
  have hpos_add : ∀ u : ℝ, 0 < 1 + |u| := fun u ↦ by linarith [abs_nonneg u]
  have hcont : Continuous fun u : ℝ ↦ 4 * (1 + |u|) ^ (-(3 / 2 : ℝ)) :=
    continuous_const.mul ((continuous_const.add continuous_abs).rpow_const
      fun u ↦ Or.inl (hpos_add u).ne')
  have hpt : ∀ u : ℝ, Real.log (1 + |u|) / (1 + u ^ 2) ≤
      4 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := fun u ↦ by
    have hu1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have hsq1 : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by
      have : 0 ≤ (1 - |u|) ^ 2 := sq_nonneg _; nlinarith [sq_abs u]
    have hlog : Real.log (1 + |u|) ≤ 2 * (1 + |u|) ^ (1 / 2 : ℝ) := by
      have hhalf := Real.log_rpow (hpos_add u) (1 / 2 : ℝ)
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (hpos_add u) (1 / 2 : ℝ))]
    have hpow : (1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2 = (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (1 + |u|) 2,
        ← Real.rpow_neg (hpos_add u).le, ← Real.rpow_add (hpos_add u)]
      congr 1; norm_num
    calc Real.log (1 + |u|) / (1 + u ^ 2)
        ≤ (2 * (1 + |u|) ^ (1 / 2 : ℝ)) / ((1 + |u|) ^ 2 / 2) :=
          div_le_div₀ (by positivity) hlog (by positivity) (by linarith)
      _ = 4 * ((1 + |u|) ^ (1 / 2 : ℝ) / (1 + |u|) ^ 2) := by field_simp; ring
      _ = 4 * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  have hcont_l : Continuous fun u : ℝ ↦ Real.log (1 + |u|) / (1 + u ^ 2) :=
    ((continuous_const.add continuous_abs).log fun u ↦ by
      change 1 + |u| ≠ 0; linarith [abs_nonneg u]).div
      (continuous_const.add (continuous_pow 2)) (fun u ↦ by positivity)
  have hle1 : ∫ u in (-K)..K, Real.log (1 + |u|) / (1 + u ^ 2) ≤
      ∫ u in (-K)..K, 4 * (1 + |u|) ^ (-(3 / 2 : ℝ)) :=
    intervalIntegral.integral_mono_on (by linarith) (hcont_l.intervalIntegrable (-K) K)
      (hcont.intervalIntegrable (-K) K) (fun u _ ↦ hpt u)
  have hsplit : ∫ u in (-K)..K, (4 : ℝ) * (1 + |u|) ^ (-(3 / 2 : ℝ)) =
      2 * ∫ u in (0 : ℝ)..K, 4 * (1 + u) ^ (-(3 / 2 : ℝ)) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-K) 0)
      (hcont.intervalIntegrable (μ := volume) 0 K)
    have hneg : ∫ u in (-K)..(0 : ℝ), (4 : ℝ) * (1 + |u|) ^ (-(3 / 2 : ℝ)) =
        ∫ u in (0 : ℝ)..K, (4 : ℝ) * (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
      simpa only [neg_zero, abs_neg] using (intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ (4 : ℝ) * (1 + |u|) ^ (-(3 / 2 : ℝ))) (a := 0) (b := K)).symm
    have hcongr : ∫ u in (0 : ℝ)..K, (4 : ℝ) * (1 + |u|) ^ (-(3 / 2 : ℝ)) =
        ∫ u in (0 : ℝ)..K, (4 : ℝ) * (1 + u) ^ (-(3 / 2 : ℝ)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hK] at hu; rw [abs_of_nonneg hu.1]
    rw [← hadj, hneg, hcongr]; ring
  have hftc : ∫ u in (0 : ℝ)..K, (4 : ℝ) * (1 + u) ^ (-(3 / 2 : ℝ)) ≤ 8 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) K,
        HasDerivAt (fun x : ℝ ↦ -8 * (1 + x) ^ (-(1 / 2 : ℝ)))
          (4 * (1 + u) ^ (-(3 / 2 : ℝ))) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hK] at hu
      have h2 := ((hasDerivAt_id' u).const_add 1).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (by linarith [hu.1]))
      refine (h2.const_mul (-8 : ℝ)).congr_deriv ?_
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    have hint_r : ContinuousOn (fun u : ℝ ↦ (4 : ℝ) * (1 + u) ^ (-(3 / 2 : ℝ))) (Set.uIcc 0 K) := by
      intro u hu; rw [Set.uIcc_of_le hK] at hu
      exact (((continuous_const.add continuous_id).continuousAt.rpow_const
        (Or.inl (by change 1 + u ≠ 0; linarith [hu.1]))).const_mul 4).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r.intervalIntegrable]
    simp only [add_zero, Real.one_rpow, mul_one]
    linarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + K) (-(1 / 2 : ℝ))]
  linarith

private lemma norm_horiz_edge_shift_le {x T T₀ H C_hor C_hl y : ℝ} {M : ℕ} {s : ℂ}
    (hx_pos : 0 < x) (hx_ge1 : 1 ≤ x) (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ Real.log T + 3)
    (hT₀_ge1 : 1 ≤ T₀) (hH_lo : T₀ ≤ H) (hH_gt : 500 * T < H) (hT_pos : 0 < T)
    (hT10 : 10 ≤ T) (hx4 : x ^ 4 ≤ H) (hy : |y| = H) (hC_hl : 0 ≤ C_hl) (hC_hor : 0 ≤ C_hor)
    (hs_lo : 1 / 2 < s.re) (him_lo : T / 2 ≤ s.im) (him_hi : s.im ≤ 3 * T)
    (hhl : ∀ M' : ℕ, 1 ≤ M' → ∀ z : ℂ, -(2 * (M' : ℝ) + 1) ≤ z.re → z.re ≤ -1 / 2 →
      1 ≤ |z.im| → ‖logDeriv riemannZeta z‖ ≤ C_hl * Real.log (|z.im| + (2 * (M' : ℝ) + 4)))
    (hH_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv riemannZeta ((σ : ℂ) + (H : ℂ) * I)‖ ≤ C_hor * Real.log T₀ ^ 2 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) - (H : ℂ) * I)‖ ≤ C_hor * Real.log T₀ ^ 2)
    (hlogH_exp : 2 * Real.log T + 4 ≤ Real.log H) :
    ‖∫ σ in (-(2 * (M : ℝ) + 1))..3, shiftIntegrand x s ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      216 * 4 * (C_hl * 2 + C_hor) * 2 := by
  have hT₀_pos : 0 < T₀ := by linarith
  have hH_pos : 0 < H := by linarith
  have hH_ge_1 : 1 ≤ |y| := by rw [hy]; linarith
  have hM_le_H : 2 * (M : ℝ) + 4 ≤ H := by
    have := Real.log_le_sub_one_of_pos hT_pos; linarith
  have hlogH_ge1 : 1 ≤ Real.log H :=
    (Real.log_exp 1).symm.le.trans
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlog_tot : Real.log (|y| + (2 * (M : ℝ) + 4)) ≤ 2 * Real.log H := by
    calc Real.log (|y| + (2 * (M : ℝ) + 4)) ≤ Real.log (H ^ 2) :=
          Real.log_le_log (by positivity) (by rw [hy]; nlinarith)
      _ = 2 * Real.log H := by rw [Real.log_pow]; norm_num
  have hlog_sq_ge : Real.log T₀ ^ 2 ≤ Real.log H ^ 2 := by
    have := Real.log_le_log hT₀_pos hH_lo; have hnn := Real.log_nonneg hT₀_ge1; nlinarith
  have hint1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun σ : ℝ ↦ shiftIntegrand x s ((σ : ℂ) + (y : ℂ) * I))
    (a := -(2 * (M : ℝ) + 1)) (b := 3)
    (C := (C_hl * 2 + C_hor) * Real.log H ^ 2 * (x ^ (5 / 2 : ℝ) / (H ^ 2 / 4)))
    fun σ hσ ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have hker_bd : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I - s) /
            ((σ : ℂ) + (y : ℂ) * I - s) ^ 2‖ ≤ x ^ (5 / 2 : ℝ) / (H ^ 2 / 4) := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow,
          show ((σ : ℂ) + (y : ℂ) * I - s).re = σ - s.re by simp]
        have hnum := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith [hσ.2] : σ - s.re ≤ 5 / 2)
        have him1 : H / 2 ≤ |y - s.im| := by
          rcases abs_eq hH_pos.le |>.mp hy with rfl | rfl
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        have him2 := Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I - s)
        rw [show ((σ : ℂ) + (y : ℂ) * I - s).im = y - s.im by simp] at him2
        exact div_le_div₀ (by positivity) hnum (by positivity)
          (by nlinarith [norm_nonneg ((σ : ℂ) + (y : ℂ) * I - s)])
      have hld_bd : ‖-logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          (C_hl * 2 + C_hor) * Real.log H ^ 2 := by
        rw [norm_neg]
        rcases le_or_gt σ (-1 / 2) with hle | hgt
        · have h1 := hhl M hM1 ((σ : ℂ) + (y : ℂ) * I) (by simpa using hσ.1.le)
            (by simpa using hle) (by simpa using hH_ge_1)
          have h1' : ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
              C_hl * Real.log (|y| + (2 * (M : ℝ) + 4)) := by
            simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, mul_zero, mul_one, zero_add, add_zero] using h1
          have h2 : Real.log (|y| + (2 * (M : ℝ) + 4)) ≤ 2 * Real.log H ^ 2 := by
            have : Real.log H ≤ Real.log H ^ 2 := by nlinarith
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 hC_hl
          have h4 : C_hl * (2 * Real.log H ^ 2) ≤ (C_hl * 2 + C_hor) * Real.log H ^ 2 := by
            nlinarith [sq_nonneg (Real.log H)]
          linarith
        · have h_alt : ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
              C_hor * Real.log T₀ ^ 2 := by
            rcases abs_eq hH_pos.le |>.mp hy with rfl | rfl
            · exact (hH_bd σ hgt.le hσ.2).1
            · rw [show (σ : ℂ) + ((-H : ℝ) : ℂ) * I = (σ : ℂ) - (H : ℂ) * I by push_cast; ring]
              exact (hH_bd σ hgt.le hσ.2).2
          have h1 := mul_le_mul_of_nonneg_left hlog_sq_ge hC_hor
          have h2 : C_hor * Real.log H ^ 2 ≤ (C_hl * 2 + C_hor) * Real.log H ^ 2 := by
            nlinarith [sq_nonneg (Real.log H)]
          exact h_alt.trans (h1.trans h2)
      rw [shiftIntegrand, mul_div_assoc, norm_mul]
      exact mul_le_mul hld_bd hker_bd (norm_nonneg _) (by positivity)
  have hlogT_ge1 : 1 ≤ Real.log T :=
    (Real.log_exp 1).symm.le.trans
      (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hlen : |3 - -(2 * (M : ℝ) + 1)| ≤ 2 * Real.log H := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hlogH_cube : Real.log H ^ 3 ≤ 216 * H ^ (1 / 2 : ℝ) := by
    have h6 := Real.log_rpow hH_pos (1 / 6 : ℝ)
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos (1 / 6 : ℝ))
    have hcub := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log H)
      (by linarith : Real.log H ≤ 6 * H ^ (1 / 6 : ℝ)) 3
    have hpow : (H ^ (1 / 6 : ℝ)) ^ 3 = H ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (H ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hH_pos.le]; norm_num
    rw [mul_pow, hpow] at hcub; norm_num at hcub; exact hcub
  have hxH : x ^ (5 / 2 : ℝ) * H ^ (1 / 2 : ℝ) / H ^ 2 ≤ 1 := by
    have hH4 : x ^ ((4 : ℕ) : ℝ) ≤ H := by rwa [Real.rpow_natCast]
    have hH32 : x ^ (6 : ℝ) ≤ H ^ (3 / 2 : ℝ) :=
      calc x ^ (6 : ℝ) = (x ^ ((4 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_mul hx_pos.le]; norm_num
        _ ≤ H ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hH4 (by norm_num)
    have hx52 := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num : (5 / 2 : ℝ) ≤ 6)
    have hpow_eq : H ^ (1 / 2 : ℝ) / H ^ 2 = (H ^ (3 / 2 : ℝ))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast H 2, ← Real.rpow_neg hH_pos.le,
        ← Real.rpow_add hH_pos, ← Real.rpow_neg hH_pos.le]; congr 1; norm_num
    calc x ^ (5 / 2 : ℝ) * H ^ (1 / 2 : ℝ) / H ^ 2
        = x ^ (5 / 2 : ℝ) * (H ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_div_assoc, hpow_eq]
      _ ≤ H ^ (3 / 2 : ℝ) * (H ^ (3 / 2 : ℝ))⁻¹ := by gcongr; exact hx52.trans hH32
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hH_pos _).ne'
  have hfac_nn : 0 ≤ (C_hl * 2 + C_hor) * Real.log H ^ 2 * (x ^ (5 / 2 : ℝ) / (H ^ 2 / 4)) :=
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (div_nonneg (by positivity) (by positivity))
  have h4_nn : 0 ≤ 4 * (C_hl * 2 + C_hor) * 2 := by linarith
  calc ‖∫ σ in (-(2 * (M : ℝ) + 1))..3, shiftIntegrand x s ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ (C_hl * 2 + C_hor) * Real.log H ^ 2 * (x ^ (5 / 2 : ℝ) / (H ^ 2 / 4)) * (2 * Real.log H) :=
        hint1.trans (mul_le_mul_of_nonneg_left hlen hfac_nn)
    _ = 4 * (C_hl * 2 + C_hor) * 2 * (Real.log H ^ 3 * (x ^ (5 / 2 : ℝ) / H ^ 2)) := by ring
    _ ≤ 4 * (C_hl * 2 + C_hor) * 2 * ((216 * H ^ (1 / 2 : ℝ)) * (x ^ (5 / 2 : ℝ) / H ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogH_cube
          (div_nonneg (by positivity) (by positivity))) h4_nn
    _ = (216 * 4 * (C_hl * 2 + C_hor) * 2) * (x ^ (5 / 2 : ℝ) * H ^ (1 / 2 : ℝ) / H ^ 2) := by ring
    _ ≤ 216 * 4 * (C_hl * 2 + C_hor) * 2 := by nlinarith

private lemma norm_left_edge_shift_le {x T H C_odd : ℝ} {M : ℕ} {s : ℂ}
    (hx2 : 2 ≤ x) (hT : 10 ≤ T) (hM1 : 1 ≤ M) (hM_log : Real.log T + 1 < (M : ℝ))
    (hM_le : (M : ℝ) ≤ Real.log T + 3) (hH_pos : 0 < H) (hC_odd : 0 ≤ C_odd)
    (hs_lo : 1 / 2 < s.re) (him_nn : 0 ≤ s.im) (him_hi : s.im ≤ 3 * T)
    (hodd : ∀ M' : ℕ, 1 ≤ M' → ∀ y : ℝ,
      ‖logDeriv riemannZeta (-(2 * (M' : ℂ) + 1) + (y : ℂ) * I)‖ ≤
        C_odd * Real.log (|y| + (2 * (M' : ℝ) + 4))) :
    ‖∫ y in (-H)..H, shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C_odd * (Real.pi / 4 + 2) := by
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hM1_r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hpos_log : ∀ y : ℝ, 0 < 1 + |y - s.im| := fun y ↦ by linarith [abs_nonneg (y - s.im)]
  have h_inv_cont : Continuous fun y : ℝ ↦ (1 + (y - s.im) ^ 2)⁻¹ :=
    (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).inv₀ fun y ↦
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have h_log_cont : Continuous fun y : ℝ ↦ Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2) :=
    ((continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))).log
      fun y ↦ ne_of_gt (by linarith [abs_nonneg (y - s.im)] : 0 < 1 + |y - s.im|)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun y ↦
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hmaj_cont : Continuous fun y : ℝ ↦ C_odd * 2 ^ (-(2 * (M : ℝ) + 1)) *
      (Real.log (3 * T + (2 * (M : ℝ) + 4)) * (1 + (y - s.im) ^ 2)⁻¹ +
        Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2)) :=
    continuous_const.mul ((continuous_const.mul h_inv_cont).add h_log_cont)
  have hpt_bd : ∀ y ∈ Set.Ioc (-H) H,
      ‖shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        C_odd * 2 ^ (-(2 * (M : ℝ) + 1)) *
          (Real.log (3 * T + (2 * (M : ℝ) + 4)) * (1 + (y - s.im) ^ 2)⁻¹ +
            Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2)) := fun y _ ↦ by
    have hcast : (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I) =
        -(2 * (M : ℂ) + 1) + (y : ℂ) * I := by push_cast; ring
    have hodd_y : ‖logDeriv riemannZeta (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        C_odd * Real.log (|y| + (2 * (M : ℝ) + 4)) := by rw [hcast]; exact hodd M hM1 y
    have hlog_y : Real.log (|y| + (2 * (M : ℝ) + 4)) ≤
        Real.log (3 * T + (2 * (M : ℝ) + 4)) + Real.log (1 + |y - s.im|) := by
      have hprod : |y| + (2 * (M : ℝ) + 4) ≤ (3 * T + (2 * (M : ℝ) + 4)) * (1 + |y - s.im|) := by
        have hy_tri : |y| ≤ |y - s.im| + |s.im| := by
          simpa only [sub_add_cancel] using abs_add_le (y - s.im) s.im
        rw [abs_of_nonneg him_nn] at hy_tri; nlinarith [abs_nonneg (y - s.im)]
      calc Real.log (|y| + (2 * (M : ℝ) + 4))
          ≤ Real.log ((3 * T + (2 * (M : ℝ) + 4)) * (1 + |y - s.im|)) :=
            Real.log_le_log (by positivity) hprod
        _ = Real.log (3 * T + (2 * (M : ℝ) + 4)) + Real.log (1 + |y - s.im|) :=
            Real.log_mul (by linarith) (hpos_log y).ne'
    have hpow_bd : ‖(x : ℂ) ^ (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I - s)‖ ≤
        2 ^ (-(2 * (M : ℝ) + 1)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        show (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I - s).re =
          -(2 * (M : ℝ) + 1) - s.re by simp]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hx2 (by linarith))
    have hden_ge : 1 + (y - s.im) ^ 2 ≤
        ‖((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I - s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply,
        show (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I - s).re =
          -(2 * (M : ℝ) + 1) - s.re by simp,
        show (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I - s).im = y - s.im by simp, ← sq, ← sq]
      have : -(2 * (M : ℝ) + 1) - s.re ≤ -3 := by linarith
      nlinarith
    have hsum_nn : 0 ≤ C_odd * (Real.log (3 * T + (2 * (M : ℝ) + 4)) + Real.log (1 + |y - s.im|)) :=
      mul_nonneg hC_odd (add_nonneg (Real.log_nonneg (by linarith))
        (Real.log_nonneg (by linarith [abs_nonneg (y - s.im)])))
    let z₀ : ℂ := ((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I
    rw [shiftIntegrand, norm_div, norm_mul, norm_neg, norm_pow]
    calc ‖logDeriv riemannZeta z₀‖ * ‖(x : ℂ) ^ (z₀ - s)‖ / ‖z₀ - s‖ ^ 2
        ≤ (C_odd * (Real.log (3 * T + (2 * (M : ℝ) + 4)) + Real.log (1 + |y - s.im|))) *
            (2 ^ (-(2 * (M : ℝ) + 1))) / (1 + (y - s.im) ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (hodd_y.trans (mul_le_mul_of_nonneg_left hlog_y hC_odd)) hpow_bd
              (norm_nonneg _) hsum_nn)
            (by positivity) hden_ge
      _ = _ := by ring
  have hint_le :
      ‖∫ y in (-H)..H, shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C_odd * 2 ^ (-(2 * (M : ℝ) + 1)) *
        (Real.log (3 * T + (2 * (M : ℝ) + 4)) * (∫ y in (-H)..H, (1 + (y - s.im) ^ 2)⁻¹) +
          ∫ y in (-H)..H, Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2)) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall hpt_bd) (hmaj_cont.intervalIntegrable (μ := volume) (-H) H)
    have ha : IntervalIntegrable (fun y : ℝ ↦
        Real.log (3 * T + (2 * (M : ℝ) + 4)) * (1 + (y - s.im) ^ 2)⁻¹) volume (-H) H :=
      (continuous_const.mul h_inv_cont).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun y : ℝ ↦
        Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2)) volume (-H) H :=
      h_log_cont.intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hint_inv : ∫ y in (-H)..H, (1 + (y - s.im) ^ 2)⁻¹ ≤ Real.pi := by
    have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) s.im
      (a := -H) (b := H)
    rw [hsub]
    have hpi : ∫ u in (-H - s.im)..(H - s.im), (1 + u ^ 2)⁻¹ =
        Real.arctan (H - s.im) - Real.arctan (-H - s.im) := by simp
    rw [hpi]
    linarith [Real.neg_pi_div_two_lt_arctan (-H - s.im), Real.arctan_lt_pi_div_two (H - s.im)]
  have hint_log : ∫ y in (-H)..H, Real.log (1 + |y - s.im|) / (1 + (y - s.im) ^ 2) ≤ 16 := by
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ Real.log (1 + |u|) / (1 + u ^ 2)) s.im (a := -H) (b := H)
    rw [hsub]
    set K : ℝ := H + 3 * T
    have hcont_l : Continuous fun u : ℝ ↦ Real.log (1 + |u|) / (1 + u ^ 2) :=
      ((continuous_const.add continuous_abs).log fun u ↦ by
        change 1 + |u| ≠ 0; linarith [abs_nonneg u]).div
        (continuous_const.add (continuous_pow 2)) (fun u ↦ by positivity)
    exact (intervalIntegral.integral_mono_interval (μ := volume) (a := -H - s.im) (b := H - s.im)
      (c := -K) (d := K) (by dsimp [K]; linarith) (by linarith) (by dsimp [K]; linarith)
      (Eventually.of_forall fun u ↦ div_nonneg (Real.log_nonneg (by linarith [abs_nonneg u]))
        (by positivity))
      (hcont_l.intervalIntegrable (-K) K)).trans
      (integral_log_one_add_abs_div_one_add_sq_le (by dsimp [K]; linarith))
  have hpow_log_bd : 2 ^ (-(2 * (M : ℝ) + 1)) * Real.log (3 * T + (2 * (M : ℝ) + 4)) ≤ 1 / 4 := by
    have hM_le_T : 2 * (M : ℝ) + 4 ≤ 3 * T := by
      have := Real.log_le_sub_one_of_pos hT_pos; linarith
    have hlog6T : Real.log (3 * T + (2 * (M : ℝ) + 4)) ≤ 2 * Real.log T := by
      calc Real.log (3 * T + (2 * (M : ℝ) + 4)) ≤ Real.log (T ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have h2exp : 8 * T ≤ 2 ^ (2 * (M : ℝ) + 1) := by
      have hlog4 : 1 ≤ 2 * Real.log 2 := by
        have h2 : (1 : ℝ) ≤ Real.log 4 :=
          (Real.log_exp 1).symm.le.trans
            (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h2; norm_num at h2; linarith
      have hT_le : T ≤ 2 ^ (2 * Real.log T) := by
        rw [Real.rpow_def_of_pos two_pos]
        calc T = Real.exp (Real.log T) := (Real.exp_log hT_pos).symm
          _ ≤ Real.exp (Real.log 2 * (2 * Real.log T)) := Real.exp_le_exp.mpr (by
              nlinarith [Real.log_nonneg (by linarith : 1 ≤ T)])
      calc 8 * T = 2 ^ (3 : ℝ) * T := by norm_num
        _ ≤ 2 ^ (3 : ℝ) * 2 ^ (2 * Real.log T) := by gcongr
        _ = 2 ^ (3 + 2 * Real.log T) := (Real.rpow_add two_pos _ _).symm
        _ ≤ 2 ^ (2 * (M : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_neg zero_le_two]
    have hlog_nn : 0 ≤ Real.log (3 * T + (2 * (M : ℝ) + 4)) := Real.log_nonneg (by linarith)
    calc (2 ^ (2 * (M : ℝ) + 1))⁻¹ * Real.log (3 * T + (2 * (M : ℝ) + 4))
        ≤ (8 * T)⁻¹ * (2 * Real.log T) :=
          mul_le_mul (inv_anti₀ (by positivity) h2exp) hlog6T hlog_nn (by positivity)
      _ ≤ (8 * T)⁻¹ * (2 * T) := by gcongr; linarith [Real.log_le_sub_one_of_pos hT_pos]
      _ = 1 / 4 := by field_simp [hT_pos.ne']; ring
  have hpow_16 : (2 : ℝ) ^ (-(2 * (M : ℝ) + 1)) * 16 ≤ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (3 : ℝ) ≤ 2 * M + 1)
    rw [Real.rpow_neg zero_le_two]
    have hinv : ((2 : ℝ) ^ (2 * (M : ℝ) + 1))⁻¹ ≤ (8 : ℝ)⁻¹ := by
      have h23 : ((2 : ℝ) ^ (3 : ℝ)) = 8 := by norm_num
      rw [← h23]; exact inv_anti₀ (by positivity) h1
    linarith
  have hlog_nn : 0 ≤ Real.log (3 * T + (2 * (M : ℝ) + 4)) := Real.log_nonneg (by linarith)
  calc ‖∫ y in (-H)..H, shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ C_odd * 2 ^ (-(2 * (M : ℝ) + 1)) *
          (Real.log (3 * T + (2 * (M : ℝ) + 4)) * Real.pi + 16) := hint_le.trans (by gcongr)
    _ = C_odd * (2 ^ (-(2 * (M : ℝ) + 1)) * Real.log (3 * T + (2 * (M : ℝ) + 4)) * Real.pi +
          2 ^ (-(2 * (M : ℝ) + 1)) * 16) := by ring
    _ ≤ C_odd * (1 / 4 * Real.pi + 2) := by
        gcongr
    _ = C_odd * (Real.pi / 4 + 2) := by ring

private lemma norm_poles_tail_shift_le {x T : ℝ} {M : ℕ} {s : ℂ}
    (hx2 : 2 ≤ x) (hxT2 : x ≤ T ^ 2) (hT : 10 ≤ T) (hs_lo : 1 / 2 < s.re) (him_lo : T / 2 ≤ s.im) :
    ‖(x : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ ≤ 1 ∧
      ‖∑ n ∈ Finset.Icc 1 M, (x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2‖ ≤ 1 := by
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow,
      show (1 - s).re = 1 - s.re by simp]
    have hnum : x ^ (1 - s.re) ≤ T := by
      calc x ^ (1 - s.re) ≤ x ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (T ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hx_pos.le hxT2 (by norm_num)
        _ = T := by rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]; norm_num
    have hden : T ^ 2 / 4 ≤ ‖1 - s‖ ^ 2 := by
      have h1 : T / 2 ≤ |(1 - s).im| := by
        simp only [sub_im, one_im, zero_sub, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s.im)]
        exact him_lo
      have h2 := Complex.abs_im_le_norm (1 - s)
      nlinarith [norm_nonneg (1 - s)]
    calc x ^ (1 - s.re) / ‖1 - s‖ ^ 2 ≤ T / (T ^ 2 / 4) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 / T := by field_simp [hT_pos.ne']
      _ ≤ 1 := by rw [div_le_one hT_pos]; linarith
  · calc ‖∑ n ∈ Finset.Icc 1 M, _‖
        ≤ ∑ n ∈ Finset.Icc 1 M,
            ‖(x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ n / 25 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, norm_pow,
            show (-(2 * (n : ℂ)) - s).re = -(2 * (n : ℝ)) - s.re by simp]
          have hnum : x ^ (-(2 * (n : ℝ)) - s.re) ≤ (1 / 4 : ℝ) ^ n := by
            have h1 : x ^ (-(2 * (n : ℝ)) - s.re) ≤ 2 ^ (-(2 * (n : ℝ))) :=
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
                (Real.rpow_le_rpow_of_nonpos (by norm_num) hx2
                  (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            have h2 : (2 : ℝ) ^ (-(2 * (n : ℝ))) = (1 / 4 : ℝ) ^ n := by
              rw [Real.rpow_neg zero_le_two,
                show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast, pow_mul]
              norm_num [← inv_pow]
            linarith
          have hden : 25 ≤ ‖-(2 * (n : ℂ)) - s‖ ^ 2 := by
            have h1 : 5 ≤ |(-(2 * (n : ℂ)) - s).im| := by
              have him : (-(2 * (n : ℂ)) - s).im = -s.im := by simp
              rw [him, abs_neg, abs_of_nonneg (by linarith : 0 ≤ s.im)]; linarith
            have h2 := Complex.abs_im_le_norm (-(2 * (n : ℂ)) - s)
            nlinarith [norm_nonneg (-(2 * (n : ℂ)) - s)]
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (1 / 25 : ℝ) * ∑ n ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / 25 : ℝ) * (4 / 3) := by
          gcongr
          have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := fun n hn ↦
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega)
          have hgeom : ∑ n ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ n ≤ 4 / 3 := by
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
              show ((1 / 4 : ℝ) ^ (M + 1) - 1) / (1 / 4 - 1) =
                (4 / 3) * (1 - (1 / 4 : ℝ) ^ (M + 1)) by ring]
            linarith [show 0 ≤ (1 / 4 : ℝ) ^ (M + 1) by positivity]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hgeom
      _ ≤ 1 := by norm_num

private lemma contour_residue_split_shift {x H : ℝ} {M : ℕ} {s : ℂ}
    (hx_pos : 0 < x) (hH_pos : 0 < H) (hM1 : 1 ≤ M) (hs_lo : 1 / 2 < s.re) (hs_hi : s.re ≤ 2)
    (hs_im_pos : 0 < s.im) (hs_im_lt : s.im < H) (hζs : riemannZeta s ≠ 0)
    (hH_no_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ H) :
    let I_bot := ∫ σ in (-(2 * (M : ℝ) + 1))..3,
      shiftIntegrand x s ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)
    let I_top := ∫ σ in (-(2 * (M : ℝ) + 1))..3, shiftIntegrand x s ((σ : ℂ) + (H : ℂ) * I)
    let I_left := ∫ y in (-H)..H, shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)
    let I_right := ∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I)
    (-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (Real.log (x / (n : ℝ)) : ℂ)) -
      (∑ ρ ∈ zetaZerosInBox 0 H, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s * (Real.log (x / (n : ℝ)) : ℂ)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top - I * I_left) -
      (x : ℂ) ^ (1 - s) / (1 - s) ^ 2 +
      ∑ n ∈ Finset.Icc 1 M, (x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2 := by
  have hM1_r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im] at hs_im_pos; linarith
  set z_bl : ℂ := (-(2 * (M : ℝ) + 1 : ℝ) : ℂ) - (H : ℂ) * I
  set w_tr : ℂ := (3 : ℂ) + (H : ℂ) * I
  have hz_re : z_bl.re = -(2 * (M : ℝ) + 1) := by simp [z_bl]
  have hz_im : z_bl.im = -H := by simp [z_bl]
  have hw_re : w_tr.re = 3 := by simp [w_tr]
  have hw_im : w_tr.im = H := by simp [w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (M : ℝ) + 2)) 4 ×ℂ Set.Ioo (-(H + 1)) (H + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun z hz ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  set S_triv : Finset ℂ := (Finset.Icc 1 M).image (fun n : ℕ ↦ -(2 * (n : ℂ)))
  set S_zeros : Finset ℂ := zetaZerosInBox 0 (H + 1)
  set S_all : Finset ℂ := insert s (insert 1 (S_triv ∪ S_zeros))
  have hF_diff : DifferentiableOn ℂ (shiftIntegrand x s) (U \ (S_all : Set ℂ)) :=
      fun z ⟨hzU, hzS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hzU
    have hzs : z ≠ s := fun h ↦
      hzS (Finset.mem_coe.mpr (by rw [h]; exact Finset.mem_insert_self _ _))
    have hz1 : z ≠ 1 := fun h ↦ hzS (Finset.mem_coe.mpr (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hζz : riemannZeta z ≠ 0 := by
      intro h0; apply hzS
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      rw [Finset.mem_union]
      rcases le_or_gt z.re 0 with hre0 | hre0
      · left; obtain ⟨n, hzn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre0).mp h0
        refine Finset.mem_image.mpr ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos n, ?_⟩,
          by rw [hzn]; push_cast; ring⟩
        have hre_lt : -(2 * (M : ℝ) + 2) < -(2 * ((n : ℝ) + 1)) := by
          have := hzU.1.1; rw [hzn] at this
          simpa [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
            Complex.add_re, Complex.one_re] using this
        have hn_lt' : n + 1 < M + 1 := by exact_mod_cast (by linarith : (n : ℝ) + 1 < (M : ℝ) + 1)
        omega
      · right; rw [mem_zetaZerosInBox]
        have hre1 : z.re ≤ 1 := by
          by_contra hgt; push Not at hgt; exact riemannZeta_ne_zero_of_one_le_re hgt.le h0
        exact ⟨h0, hre0.le, hre1, abs_le.mpr ⟨hzU.2.1.le, hzU.2.2.le⟩⟩
    have hlog_an :=
      AnalyticAt.logDeriv (analyticOn_riemannZeta z hz1) hζz
    have hpow_diff := ((differentiable_id.sub_const s).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))) z
    exact ((hlog_an.differentiableAt.neg.mul hpow_diff).div
      ((differentiableAt_id.sub_const s).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hzs))).differentiableWithinAt
  have hfront_off : ∀ z ∈ frontier (Complex.Rectangle z_bl w_tr), z ∉ (S_all : Set ℂ) := by
    intro z hz hmem
    rw [Complex.frontier_rectangle, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
    simp only [S_all, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc, S_triv, S_zeros, mem_zetaZerosInBox] at hmem
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hz
    rcases hmem with rfl | rfl | ⟨n, ⟨hn1, hnM⟩, rfl⟩ | ⟨hζz, hzlo, _, _⟩
    · rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · simp only [one_re, one_im] at hz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn_M : (n : ℝ) ≤ M := by exact_mod_cast hnM
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · simp at him; linarith
      · simp at him; linarith
      · simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
          sub_zero] at hre; linarith
      · simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
          sub_zero] at hre; linarith
    · have hgt0 : 0 < z.re := by
        by_contra h; push Not at h
        exact riemannZeta_ne_zero_of_neg_two_lt_re_le_zero (by linarith) h hζz
      have hlt1 : z.re < 1 := by
        by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζz
      have him_ne := hH_no_zero z hζz
      rcases hz with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact him_ne (by rw [him, abs_neg, abs_of_pos hH_pos])
      · exact him_ne (by rw [him, abs_of_pos hH_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hsum_res : ∑ z ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 z *
        TauCeti.Contour.residue (shiftIntegrand x s) z =
      ((-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s) +
        (x : ℂ) ^ (1 - s) / (1 - s) ^ 2 -
        (∑ n ∈ Finset.Icc 1 M, (x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2) -
        ∑ ρ ∈ zetaZerosInBox 0 H,
          (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2 := by
    have hs_not : s ∉ insert (1 : ℂ) (S_triv ∪ S_zeros) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        S_triv, S_zeros, mem_zetaZerosInBox]
      rintro (rfl | ⟨n, _, hzn⟩ | ⟨hζ, _⟩)
      · exact hs1 rfl
      · have him := congrArg Complex.im hzn; simp at him; linarith
      · exact hζs hζ
    have h1_not : (1 : ℂ) ∉ S_triv ∪ S_zeros := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, S_triv, S_zeros,
        mem_zetaZerosInBox]
      rintro (⟨n, ⟨hn1, _⟩, hn⟩ | ⟨hζ, _⟩)
      · have hre := congrArg Complex.re hn
        simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      · exact riemannZeta_ne_zero_of_one_le_re le_rfl hζ
    have hdisj : Disjoint S_triv S_zeros := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [S_triv, Finset.mem_image, Finset.mem_Icc] at hz1
      rcases hz1 with ⟨n, ⟨hn1, _⟩, rfl⟩
      have hz_lo := (mem_zetaZerosInBox.mp hz2).2.1
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      simp at hz_lo; linarith
    rw [Finset.sum_insert hs_not, Finset.sum_insert h1_not, Finset.sum_union hdisj]
    have hws : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [one_re, one_im, Set.mem_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hshift_eq : shiftIntegrand x s =
        fun z : ℂ ↦ (-logDeriv riemannZeta z) * ((x : ℂ) ^ (z - s) / (z - s) ^ 2) := by
      ext z; simp [shiftIntegrand]; ring
    have hres1 : TauCeti.Contour.residue (shiftIntegrand x s) 1 =
        (x : ℂ) ^ (1 - s) / (1 - s) ^ 2 := by
      have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z - s) / (z - s) ^ 2) 1 :=
        (((differentiable_id.sub_const s).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt 1).div
          ((analyticAt_id.sub analyticAt_const).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hs1.symm))
      rw [hshift_eq]
      simpa using residue_mul_neg_logDeriv_zeta (TauCeti.meromorphic_riemannZeta 1)
        (n := -1) TauCeti.meromorphicOrderAt_riemannZeta_one hh
    have hsum_triv : ∑ z ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 z *
          TauCeti.Contour.residue (shiftIntegrand x s) z =
        ∑ n ∈ Finset.Icc 1 M, -((x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2) := by
      dsimp only [S_triv]; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
        have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have hn_M : (n : ℝ) ≤ M := by exact_mod_cast hnM
        have hw_n : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4
            (-(2 * (n : ℂ))) = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
            exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
        have hne_s : -(2 * (n : ℂ)) ≠ s := fun h ↦ by
          have him := congrArg Complex.im h; simp at him; linarith
        have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z - s) / (z - s) ^ 2) (-(2 * (n : ℂ))) :=
          (((differentiable_id.sub_const s).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt _).div
            ((analyticAt_id.sub analyticAt_const).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hne_s))
        rw [hw_n, one_mul, hshift_eq]
        simpa using residue_mul_neg_logDeriv_zeta
          (TauCeti.meromorphic_riemannZeta (-(2 * (n : ℂ))))
          (meromorphicOrderAt_riemannZeta_neg_two_mul hn1) hh
      · intro a _ b _ hab
        have hre := congrArg Complex.re hab
        simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
          sub_zero] at hre
        exact_mod_cast (by linarith : (a : ℝ) = b)
    have hsub_box : zetaZerosInBox 0 H ⊆ S_zeros := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
      exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_zeros,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue (shiftIntegrand x s) ρ =
        ∑ ρ ∈ zetaZerosInBox 0 H, -((zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := mem_zetaZerosInBox.mp hρ
        obtain ⟨_, hlt1⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have him_lt : |ρ.im| < H := lt_of_le_of_ne him (hH_no_zero ρ hζ)
        have hw_ρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
            rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
            exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩)
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        have hh : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z - s) / (z - s) ^ 2) ρ :=
          (((differentiable_id.sub_const s).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt ρ).div
            ((analyticAt_id.sub analyticAt_const).pow 2)
            (pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hζs (h ▸ hζ)))
        rw [hw_ρ, one_mul, hshift_eq]
        simpa [mul_div_assoc] using residue_mul_neg_logDeriv_zeta
          (TauCeti.meromorphic_riemannZeta ρ) (meromorphicOrderAt_riemannZeta_of_strip hρ1) hh
      · intro ρ hρ hnot
        obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hρ
        have him_gt : H < |ρ.im| := by
          by_contra hle; push Not at hle; exact hnot (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
        have hnotRect : ρ ∉ Complex.Rectangle z_bl w_tr := fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2]
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnotRect, zero_mul]
    rw [hws, hw1, one_mul, one_mul, residue_shiftIntegrand_s hx_pos hs1 hζs, hres1,
      hsum_triv, hsum_zeros]
    simp only [Finset.sum_neg_distrib]; ring
  have hF_cont_front : ContinuousOn (shiftIntegrand x s)
      (frontier (Complex.Rectangle z_bl w_tr)) :=
    hF_diff.continuousOn.mono fun z hz ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hz), hfront_off z hz⟩
  have hrect_int := Complex.integral_rectBoundary hF_cont_front
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  have hres' :
      (∫ σ in (-(2 * (M : ℝ) + 1))..3, shiftIntegrand x s ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)) -
      (∫ σ in (-(2 * (M : ℝ) + 1))..3, shiftIntegrand x s ((σ : ℂ) + (H : ℂ) * I)) +
      I * (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-H)..H, shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I *
        ((-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s +
          (x : ℂ) ^ (1 - s) / (1 - s) ^ 2 -
          (∑ n ∈ Finset.Icc 1 M,
            (x : ℂ) ^ (-(2 * (n : ℂ)) - s) / (-(2 * (n : ℂ)) - s) ^ 2) -
          ∑ ρ ∈ zetaZerosInBox 0 H,
            (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one] using hres
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul := congrArg (fun u ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * u) hres'
  rw [← mul_assoc (2 * (Real.pi : ℂ) * I)⁻¹ (2 * (Real.pi : ℂ) * I) _,
    inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  have hI_right : (2 * (Real.pi : ℂ) * I)⁻¹ *
      (I * (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I))) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I)) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hsplit_2piI :
      (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((((∫ σ in (-(2 * (M : ℝ) + 1))..3,
              shiftIntegrand x s ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)) -
            ∫ σ in (-(2 * (M : ℝ) + 1))..3,
              shiftIntegrand x s ((σ : ℂ) + (H : ℂ) * I)) +
            I * (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I))) -
          I * (∫ y in (-H)..H,
            shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I))) =
        (2 * (Real.pi : ℂ) * I)⁻¹ *
            ((∫ σ in (-(2 * (M : ℝ) + 1))..3,
                shiftIntegrand x s ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)) -
              (∫ σ in (-(2 * (M : ℝ) + 1))..3,
                shiftIntegrand x s ((σ : ℂ) + (H : ℂ) * I)) -
              I * (∫ y in (-H)..H,
                shiftIntegrand x s (((-(2 * (M : ℝ) + 1) : ℝ) : ℂ) + (y : ℂ) * I))) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ y in (-H)..H, shiftIntegrand x s ((3 : ℂ) + (y : ℂ) * I)) := by
    rw [← hI_right]; ring
  rw [hsplit_2piI] at hmul
  dsimp only
  linear_combination -hmul

private lemma norm_contour_error_add_sub_le {R H1 H2 V P1 P2 : ℂ}
    {cR cH cL cP1 cP2 : ℝ} (hR : ‖R‖ ≤ cR) (hH1 : ‖H1‖ ≤ cH) (hH2 : ‖H2‖ ≤ cH)
    (hL : ‖V‖ ≤ cL) (hP1 : ‖P1‖ ≤ cP1) (hP2 : ‖P2‖ ≤ cP2) :
    ‖R + (2 * (Real.pi : ℂ) * I)⁻¹ * (H1 - H2 - I * V) - P1 + P2‖ ≤
      cR + cH / Real.pi + cL / (2 * Real.pi) + cP1 + cP2 := by
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hcontour : ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (H1 - H2 - I * V)‖ ≤
      cH / Real.pi + cL / (2 * Real.pi) := by
    rw [norm_mul, hnorm_2piI]
    have h1 : ‖H1 - H2 - I * V‖ ≤ cH + cH + cL := by
      have hna := norm_sub_le (H1 - H2) (I * V)
      have hnb := norm_sub_le H1 H2
      rw [norm_mul, Complex.norm_I, one_mul] at hna
      linarith
    calc (2 * Real.pi)⁻¹ * ‖H1 - H2 - I * V‖
        ≤ (2 * Real.pi)⁻¹ * (cH + cH + cL) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = cH / Real.pi + cL / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]; ring
  have hna1 := norm_add_le (R + (2 * (Real.pi : ℂ) * I)⁻¹ * (H1 - H2 - I * V) - P1) P2
  have hns1 := norm_sub_le (R + (2 * (Real.pi : ℂ) * I)⁻¹ * (H1 - H2 - I * V)) P1
  have hna2 := norm_add_le R ((2 * (Real.pi : ℂ) * I)⁻¹ * (H1 - H2 - I * V))
  linarith

/-- **Smoothed Perron explicit formula for `-logDeriv riemannZeta`**: there exists an absolute
constant `C > 0` such that for all `T ≥ 10` and `x ∈ [2, T ^ 2]`, there exists
`H ≥ Real.exp (2 * Real.log T + 4) + x ^ 4` avoiding all zero ordinates of `riemannZeta` such that
for every `s : ℂ` with `1 / 2 < s.re ≤ 2`, `T / 2 ≤ s.im ≤ 3 * T`, and `riemannZeta s ≠ 0`,
`‖(-logDeriv riemannZeta s) * log x + deriv (-logDeriv riemannZeta) s -
  ∑_{1 ≤ n ≤ x} Λ(n) / n^s * log(x/n) - ∑_{ρ ∈ Box(0, H)} m_ρ x^{ρ - s} / (ρ - s)^2‖ ≤ C`. -/
theorem exists_smoothed_perron_logDeriv_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2),
      ∃ H : ℝ, Real.exp (2 * Real.log T + 4) + x ^ 4 ≤ H ∧
        (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ H) ∧
        ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T / 2 ≤ s.im → s.im ≤ 3 * T →
          riemannZeta s ≠ 0 →
          ‖(-logDeriv riemannZeta s) * (Real.log x : ℂ) + deriv (-logDeriv riemannZeta) s -
            (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s *
                (Real.log (x / (n : ℝ)) : ℂ)) -
            ∑ ρ ∈ zetaZerosInBox 0 H,
              (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ (ρ - s) / (ρ - s) ^ 2‖ ≤ C := by
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_good_height_and_logDeriv_bound
  obtain ⟨C_odd, hC_odd, hodd⟩ := norm_logDeriv_riemannZeta_neg_odd_le
  obtain ⟨C_hl, hC_hl, hhl⟩ := norm_logDeriv_riemannZeta_horizontal_left_le
  set C_right : ℝ := 2 * (-logDeriv riemannZeta 3).re
  have hC_right_nn : 0 ≤ C_right := le_trans (norm_nonneg _)
    (norm_right_edge_shift_sub_sum_le (x := 2) (T := 10)
      (H := Real.exp (2 * Real.log 10 + 4) + 2 ^ 4) (s := (2 : ℂ) + (10 : ℂ) * I)
      le_rfl le_rfl le_rfl (by simp; norm_num) (by simp) (by simp) (by simp))
  set C_horiz : ℝ := 216 * 4 * (C_hl * 2 + C_hor) * 2
  set C_left : ℝ := C_odd * (Real.pi / 4 + 2)
  set C_tot : ℝ := C_right + C_horiz / Real.pi + C_left / (2 * Real.pi) + 2 + 1
  refine ⟨C_tot, by positivity, fun T hT x ⟨hx2, hxT2⟩ ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  set T₀ : ℝ := Real.exp (2 * Real.log T + 4) + x ^ 4
  have hT₀_ge : 500 * T < T₀ := by
    have he4 := fiftyFour_le_exp_four; have hexp := exp_two_log_add_four_eq hT_pos
    have hx4 : 0 ≤ x ^ 4 := by positivity
    dsimp only [T₀]; nlinarith
  obtain ⟨H, hH_lo, _, hH_no_zero, hH_bd⟩ := hhor T₀ (by linarith)
  have hH_gt : 500 * T < H := by linarith
  have hH_pos : 0 < H := by linarith
  refine ⟨H, hH_lo, hH_no_zero, fun s hs_lo hs_hi him_lo him_hi hζs ↦ ?_⟩
  set M : ℕ := Nat.ceil (Real.log T) + 2
  have hM1 : 1 ≤ M := by omega
  have hM_log : Real.log T + 1 < (M : ℝ) := by
    have := Nat.le_ceil (Real.log T); dsimp only [M]; push_cast; linarith
  have hM_le : (M : ℝ) ≤ Real.log T + 3 := by
    have := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith : 1 ≤ T))
    dsimp only [M]; push_cast; linarith
  have hdiv_res := contour_residue_split_shift (x := x) (H := H) (M := M) (s := s)
    hx_pos hH_pos hM1 hs_lo hs_hi (by linarith) (by linarith) hζs hH_no_zero
  dsimp only at hdiv_res
  have hbd_right := norm_right_edge_shift_sub_sum_le hx2 hT hH_lo hs_lo hs_hi him_lo him_hi
  have hlogH_exp : 2 * Real.log T + 4 ≤ Real.log H :=
    (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _)
      (by linarith [show 0 ≤ x ^ 4 by positivity]))
  have hx4 : x ^ 4 ≤ H := by linarith [Real.exp_pos (2 * Real.log T + 4)]
  have hbot_bd := norm_horiz_edge_shift_le hx_pos (by linarith) hM1 hM_le (by linarith) hH_lo
    hH_gt hT_pos hT hx4 (by rw [abs_neg, abs_of_pos hH_pos]) hC_hl.le hC_hor.le
    hs_lo him_lo him_hi hhl hH_bd hlogH_exp
  have htop_bd := norm_horiz_edge_shift_le hx_pos (by linarith) hM1 hM_le (by linarith) hH_lo
    hH_gt hT_pos hT hx4 (abs_of_pos hH_pos) hC_hl.le hC_hor.le
    hs_lo him_lo him_hi hhl hH_bd hlogH_exp
  have hleft_bd := norm_left_edge_shift_le hx2 hT hM1 hM_log hM_le hH_pos hC_odd.le hs_lo
    (by linarith) him_hi hodd
  obtain ⟨hpole1_bd, htriv_bd⟩ := norm_poles_tail_shift_le (M := M) hx2 hxT2 hT hs_lo him_lo
  rw [hdiv_res]
  exact (norm_contour_error_add_sub_le hbd_right hbot_bd htop_bd hleft_bd hpole1_bd htriv_bd).trans
    (by dsimp only [C_tot, C_right, C_horiz, C_left]; linarith)


/-- Intended-domain non-vacuity check for `exists_smoothed_perron_logDeriv_formula`:
the concrete tuple `(T = 10, x = 4, s = 3 / 2 + 10 * I)` jointly satisfies every hypothesis
and produces an explicit bound from the theorem. -/
theorem exists_smoothed_perron_logDeriv_formula_nonvacuous :
    ∃ (C H : ℝ), 0 < C ∧ Real.exp (2 * Real.log 10 + 4) + (4 : ℝ) ^ 4 ≤ H ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ H) ∧
      riemannZeta ((3 / 2 : ℂ) + (10 : ℂ) * I) ≠ 0 ∧
      ‖(-logDeriv riemannZeta ((3 / 2 : ℂ) + (10 : ℂ) * I)) * (Real.log 4 : ℂ) +
          deriv (-logDeriv riemannZeta) ((3 / 2 : ℂ) + (10 : ℂ) * I) -
        (∑ n ∈ Finset.Icc 1 ⌊(4 : ℝ)⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ ((3 / 2 : ℂ) + (10 : ℂ) * I) *
            (Real.log (4 / (n : ℝ)) : ℂ)) -
        ∑ ρ ∈ zetaZerosInBox 0 H,
          (zetaZeroOrder ρ : ℂ) * (4 : ℂ) ^ (ρ - ((3 / 2 : ℂ) + (10 : ℂ) * I)) /
            (ρ - ((3 / 2 : ℂ) + (10 : ℂ) * I)) ^ 2‖ ≤ C := by
  obtain ⟨C, hC, hform⟩ := exists_smoothed_perron_logDeriv_formula
  obtain ⟨H, hH, hno, hs⟩ := hform 10 le_rfl 4 (by norm_num)
  have hζ : riemannZeta ((3 / 2 : ℂ) + (10 : ℂ) * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
  have hre : ((3 / 2 : ℂ) + (10 : ℂ) * I).re = 3 / 2 := by simp
  have him : ((3 / 2 : ℂ) + (10 : ℂ) * I).im = 10 := by simp
  exact ⟨C, H, hC, hH, hno, hζ,
    hs _ (by rw [hre]; norm_num) (by rw [hre]; norm_num)
      (by rw [him]; norm_num) (by rw [him]; norm_num) hζ⟩

end RiemannZeta
