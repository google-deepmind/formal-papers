module

public import PaperLib.NumberTheory.ZetaMoments.PrimeTailMarkov

import PaperLib.NumberTheory.Analytic.HarperSplitting
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import PaperLib.NumberTheory.ZetaMoments.LogZetaUpper

/-!
# Soundararajan's Conditional Upper-Tail Measure Bound for `ζ(1/2 + it)`

Combines the Stirling-Markov bounds of `PaperLib.NumberTheory.ZetaMoments.PrimeTailMarkov` with
Regime 3 (`(1 / 2) * L₂ * L₃ < V`) and the conditional log-zeta upper bound from
`PaperLib.NumberTheory.ZetaMoments.LogZetaUpper` to establish the conditional Soundararajan
upper-tail measure bounds on `RiemannZeta.zetaLargeValueSet T V`.

## Main declarations

- `RiemannZeta.volume_soundPrimeSum_regime3_le`: unconditional Regime 3 Markov bound for
  `RiemannZeta.soundPrimeSum`.
- `RiemannZeta.exists_soundararajan_tail_measure_bound_of_rh`: Soundararajan's conditional
  upper-tail measure theorem across all three regimes assuming `RiemannHypothesis`.
- `RiemannZeta.exists_soundararajan_tail_measure_bound_of_rh_nonvacuous`: intended-domain
  non-vacuity witness on `zetaLargeValueSet`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

private lemma twentySeven_tenths_pow_le_exp' (n : ℕ) :
    (27 / 10 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (27 / 10 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  linarith

private lemma exp_nat_le_three_pow' (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
  have h1 : (Real.exp 1) ^ n ≤ (3 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) n
  have h2 : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  linarith

private lemma log_div_le_log_div' {W V : ℝ} (hW : Real.exp 1 ≤ W) (hWV : W ≤ V) :
    Real.log V / V ≤ Real.log W / W := by
  have hW_pos : 0 < W := lt_of_lt_of_le (Real.exp_pos 1) hW
  have hV_pos : 0 < V := hW_pos.trans_le hWV
  have hlogW : 1 ≤ Real.log W :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hW)
  have hdiv : Real.log (V / W) ≤ V / W - 1 := Real.log_le_sub_one_of_pos (div_pos hV_pos hW_pos)
  rw [Real.log_div hV_pos.ne' hW_pos.ne'] at hdiv
  have h1 : Real.log V - Real.log W ≤ (V / W - 1) * Real.log W :=
    hdiv.trans (le_mul_of_one_le_right (sub_nonneg.mpr ((one_le_div hW_pos).mpr hWV)) hlogW)
  have h2 : W * Real.log V ≤ V * Real.log W := by
    have hmul := mul_le_mul_of_nonneg_left h1 hW_pos.le
    have hid : W * ((V / W - 1) * Real.log W) = (V - W) * Real.log W := by
      field_simp [hW_pos.ne']
    linarith
  exact (div_le_div_iff₀ hV_pos hW_pos).mpr (by linarith)

private lemma large_scale_facts' {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 1000)) ≤ T) :
    let L₂ := Real.log (Real.log T)
    let L₃ := Real.log L₂
    1000 ≤ L₃ ∧ (10 : ℝ) ^ 100 ≤ L₂ ∧ L₃ ^ 4 ≤ 202 * Real.sqrt L₂ ∧
      20 * L₂ ≤ Real.exp (L₂ / 2) ∧ Real.exp (Real.exp 2) < T := by
  intro L₂ L₃
  have hT_gt_e2 : Real.exp (Real.exp 2) < T :=
    (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr ((by norm_num : (2 : ℝ) < 1000 + 1).trans_le
      (Real.add_one_le_exp 1000)))).trans_le hT
  have hlogT_ge : Real.exp (Real.exp 1000) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
  have hL₂_ge : Real.exp 1000 ≤ L₂ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
  have hL₃_ge : 1000 ≤ L₃ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hL₂_ge)
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos _) hL₂_ge
  have hL₂_100 : (10 : ℝ) ^ 100 ≤ L₂ := by
    have h1 : (10 : ℝ) ^ 100 ≤ (2 : ℝ) ^ 340 := by
      have ha : (10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 34 := by norm_num
      have hb := pow_le_pow_left₀ (by positivity) ha 10
      rwa [← pow_mul, ← pow_mul] at hb
    have h2 : (2 : ℝ) ^ 340 ≤ (Real.exp 1) ^ 340 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 340
    have h3 : (Real.exp 1) ^ 340 = Real.exp 340 := by rw [← Real.exp_natCast_mul]; norm_num
    have h4 : Real.exp 340 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
    exact (h1.trans h2).trans ((h3 ▸ h4).trans hL₂_ge)
  have hpow8 : L₃ ^ 8 ≤ 40320 * L₂ := by
    have h1 := Real.pow_div_factorial_le_exp L₃ (by linarith) 8
    have h2 : Real.exp L₃ = L₂ := Real.exp_log hL₂_pos
    rw [h2, show ((8 : ℕ).factorial : ℝ) = 40320 by norm_num, div_le_iff₀ (by norm_num)] at h1
    linarith
  have hL₃_4 : L₃ ^ 4 ≤ 202 * Real.sqrt L₂ := by
    have hsq : (L₃ ^ 4) ^ 2 ≤ (202 * Real.sqrt L₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hL₂_pos.le, show (L₃ ^ 4) ^ 2 = L₃ ^ 8 by ring]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  have hexp_L₂ : 20 * L₂ ≤ Real.exp (L₂ / 2) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := L₂ / 2) (by linarith)
    nlinarith only [h1, hL₂_100]
  exact ⟨hL₃_ge, hL₂_100, hL₃_4, hexp_L₂, hT_gt_e2⟩

private lemma soundPrimeSum_split_set_subset' (T : ℝ) {x z V E V₁ V₂ : ℝ} (hz2 : 2 ≤ z)
    (hzx : z ≤ x) (hV12 : V₁ + V₂ ≤ V - E) :
    {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re} ⊆
      {t ∈ Set.Icc T (2 * T) |
        V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
          ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) |
        V₂ ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} := by
  intro t ⟨ht_icc, ht_ge⟩
  have hsplit := soundPrimeSum_split hz2 hzx t
  have htri : (soundPrimeSum x t).re ≤
      ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ +
      ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [hsplit, Complex.add_re]; exact add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have ha1 : ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
      ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ < V₁ := by
    by_contra hge; exact hnot.1 ⟨ht_icc, not_lt.mp hge⟩
  have ha2 : ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
        (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ < V₂ := by
    by_contra hge; exact hnot.2 ⟨ht_icc, not_lt.mp hge⟩
  linarith

private lemma volume_union_Icc_subsets_le' {T B₁ B₂ : ℝ} {S A₁ A₂ : Set ℝ}
    (hsub : S ⊆ A₁ ∪ A₂) (hA₁ : A₁ ⊆ Set.Icc T (2 * T)) (hA₂ : A₂ ⊆ Set.Icc T (2 * T))
    (hB₁ : (volume A₁).toReal ≤ B₁) (hB₂ : (volume A₂).toReal ≤ B₂) :
    (volume S).toReal ≤ B₁ + B₂ := by
  have hfin₁ : volume A₁ ≠ ⊤ := ne_of_lt ((measure_mono hA₁).trans_lt (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hfin₂ : volume A₂ ≠ ⊤ := ne_of_lt ((measure_mono hA₂).trans_lt (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hto : (volume S).toReal ≤ (volume A₁ + volume A₂).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
      ((measure_mono hsub).trans (measure_union_le A₁ A₂))
  rw [ENNReal.toReal_add hfin₁ hfin₂] at hto; linarith

private lemma meisselMertensConstant_lt_two_thirds' :
    EulerProduct.meisselMertensConstant < 2 / 3 := by
  have hid := EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect
  have hnn : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    tsum_nonneg EulerProduct.primeLogDefect_nonneg
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

private lemma markov_S1_bound_regime3 {T V x z_exp z L₂ L₃ V₁ : ℝ}
    (hT_pos : 0 < T) (hT_gt_1 : 1 < T) (hL₂_pos : 0 < L₂) (hL₃_pos : 0 < L₃)
    (hL₃_1000 : 1000 ≤ L₃) (hL₂_100 : (10 : ℝ) ^ 100 ≤ L₂)
    (hV_lo : (1 / 2 : ℝ) * L₂ * L₃ < V) (hV_100 : (10 : ℝ) ^ 100 ≤ V) (hV_pos : 0 < V)
    (hlogV_ge10 : 10 ≤ Real.log V) (hx_ge2 : 2 ≤ x) (hz_ge2 : 2 ≤ z) (hzx : z ≤ x)
    (hz_def : z = max 2 z_exp) (hz_exp_def : z_exp = T ^ (1 / (15 * V * Real.log V)))
    (hlogT_eq : Real.log T = Real.exp L₂) (hL₃_eq : L₃ = Real.log L₂)
    (hV₁_def : V₁ = (3 / 4 : ℝ) * V) (hV₁_pos : 0 < V₁) :
    (volume {t ∈ Set.Icc T (2 * T) |
      V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ((soundPrimeCoeff x p : ℝ) : ℂ) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 3) * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
  by_cases hz_case : z_exp ≤ 2
  · have hz_eq : z = 2 := by rw [hz_def, max_eq_left hz_case]
    have hmt : {t ∈ Set.Icc T (2 * T) |
        V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
          ((soundPrimeCoeff x p : ℝ) : ℂ) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _
      rw [hz_eq]
      have hfl2 : Nat.primesBelow (⌊(2 : ℝ)⌋₊ + 1) = {2} := by
        rw [show (⌊(2 : ℝ)⌋₊ + 1 : ℕ) = 3 by norm_num]; decide
      rw [hfl2, Finset.sum_singleton, norm_div, Complex.norm_natCast_cpow_of_pos (by norm_num),
        show ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 by simp]
      have hbd := soundPrimeCoeff_nonneg_and_le_one hx_ge2 (by norm_num) hx_ge2
      rw [Complex.norm_real, Real.norm_of_nonneg hbd.1]
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have hdiv1 : soundPrimeCoeff x 2 / (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
        (div_le_one (Real.rpow_pos_of_pos (by norm_num) _)).mpr (hbd.2.trans hpow1)
      have hV2 : 2 ≤ V := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 100).trans hV_100
      rw [hV₁_def]; linarith
    rw [hmt, measure_empty, ENNReal.toReal_zero]; positivity
  · push Not at hz_case
    have hz_eq : z = z_exp := by rw [hz_def, max_eq_right hz_case.le]
    let k₁ : ℕ := Nat.floor (V * Real.log V / 15)
    have hV15 : 15 ≤ V * Real.log V := by
      have : (100 : ℝ) ≤ V := (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 100).trans hV_100
      nlinarith only [this, hlogV_ge10]
    have hk₁_ge : 1 ≤ k₁ :=
      Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by norm_num)]; linarith)
    have hzk₁ : z ^ k₁ ≤ T := by
      rw [hz_eq, ← Real.rpow_natCast z_exp k₁, hz_exp_def, ← Real.rpow_mul hT_pos.le]
      have hexp_le : 1 / (15 * V * Real.log V) * (k₁ : ℝ) ≤ 1 := by
        calc 1 / (15 * V * Real.log V) * (k₁ : ℝ)
            ≤ 1 / (15 * V * Real.log V) * (V * Real.log V / 15) := by
              gcongr; exact Nat.floor_le (by positivity)
          _ = 1 / 225 := by
              field_simp [hV_pos.ne', (by linarith : Real.log V ≠ 0)]; norm_num
          _ ≤ 1 := by norm_num
      calc T ^ (1 / (15 * V * Real.log V) * (k₁ : ℝ)) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
        _ = T := Real.rpow_one T
    have hS₁_le : ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤ L₂ := by
      refine (sum_soundPrimeCoeff_norm_sq_div_le hx_ge2 hzx).trans ?_
      have hmert := AnalyticNumberTheory.sum_inv_primes_le hz_ge2
      by_cases hlogz15 : Real.log z ≤ 15
      · have hlog2z : Real.log (Real.log z) ≤ Real.log 15 :=
          Real.log_le_log (Real.log_pos (by linarith)) hlogz15
        have hlog15 : Real.log 15 ≤ 3 :=
          (Real.log_le_log (by norm_num) ((by norm_num : (15 : ℝ) ≤ (27 / 10 : ℝ) ^ 3).trans
            (by simpa using twentySeven_tenths_pow_le_exp' 3))).trans_eq (Real.log_exp 3)
        have hlog2_ge : 3 / 5 ≤ Real.log 2 := by
          have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 := by
            rw [← Real.exp_natCast_mul, show (5 : ℕ) * (3 / 5 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
            exact (exp_nat_le_three_pow' 3).trans (by norm_num)
          exact (Real.log_exp (3 / 5)).symm.trans_le (Real.log_le_log (Real.exp_pos _)
            ((pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)).mp h5))
        have h15 : 15 / Real.log z ≤ 25 := by
          have : 3 / 5 ≤ Real.log z := hlog2_ge.trans (Real.log_le_log (by norm_num) hz_ge2)
          rw [div_le_iff₀ (by linarith)]; linarith
        have h30_L₂ : (30 : ℝ) ≤ L₂ := (by norm_num : (30 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        linarith [meisselMertensConstant_lt_two_thirds']
      · push Not at hlogz15
        have hlogz_eq : Real.log z = (1 / (15 * V * Real.log V)) * Real.log T := by
          rw [hz_eq, hz_exp_def, Real.log_rpow hT_pos]
        have hlog2z : Real.log (Real.log z) ≤ L₂ - 2 := by
          rw [hlogz_eq, hlogT_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          have hexp2 : Real.exp 2 ≤ 15 * V * Real.log V := by
            have h2 := exp_nat_le_three_pow' 2
            norm_num at h2; nlinarith only [h2, hV15]
          have hdiv_le : 1 / (15 * V * Real.log V) ≤ Real.exp (-2) := by
            rw [Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos 2) hexp2
          have hlog_div := Real.log_le_log (by positivity) hdiv_le
          rw [Real.log_exp] at hlog_div; linarith
        have h15 : 15 / Real.log z ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith [meisselMertensConstant_lt_two_thirds']
    have hst := volume_norm_sum_prime_le_stirling hT_pos hz_ge2 hzk₁ hk₁_ge hV₁_pos
      (fun p ↦ ((soundPrimeCoeff x p : ℝ) : ℂ)) hS₁_le
    have hr₁_le : (k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2) ≤ Real.exp (-2) := by
      have hk₁_le : (k₁ : ℝ) ≤ V * Real.log V / 15 := Nat.floor_le (by positivity)
      have hW_ge : Real.exp 1 ≤ (1 / 2 : ℝ) * L₂ * L₃ := by
        have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hL₂_10 : (10 : ℝ) ≤ L₂ := (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [this, hL₂_10, hL₃_1000]
      have hlogV_div := log_div_le_log_div' hW_ge hV_lo.le
      have hlog_W : Real.log ((1 / 2 : ℝ) * L₂ * L₃) ≤ (3 / 2 : ℝ) * L₃ := by
        rw [Real.log_mul (by positivity) hL₃_pos.ne', Real.log_mul (by norm_num) hL₂_pos.ne',
          ← hL₃_eq]
        have hlog_half : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
        have hlog_L₃ : Real.log L₃ ≤ (1 / 2 : ℝ) * L₃ := by
          have h1 : Real.log L₃ = 2 * Real.log (Real.sqrt L₃) := by
            rw [Real.sqrt_eq_rpow, Real.log_rpow hL₃_pos]; ring
          have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL₃_pos)
          have h3 : 4 ≤ Real.sqrt L₃ := Real.le_sqrt_of_sq_le (by linarith)
          have h4 : 2 * Real.sqrt L₃ ≤ (1 / 2 : ℝ) * L₃ := by
            nlinarith only [h3, Real.sq_sqrt hL₃_pos.le]
          linarith
        linarith
      have hL₂_rat : L₂ * Real.log V / V ≤ 3 := by
        calc L₂ * Real.log V / V = L₂ * (Real.log V / V) := by ring
          _ ≤ L₂ * (Real.log ((1 / 2 : ℝ) * L₂ * L₃) / ((1 / 2 : ℝ) * L₂ * L₃)) :=
              mul_le_mul_of_nonneg_left hlogV_div hL₂_pos.le
          _ ≤ L₂ * (((3 / 2 : ℝ) * L₃) / ((1 / 2 : ℝ) * L₂ * L₃)) := by gcongr
          _ = 3 := by field_simp [hL₂_pos.ne', hL₃_pos.ne']
      have hnum_le : (k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2) ≤ 16 / (45 * Real.exp 1) := by
        calc (k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2)
            ≤ (V * Real.log V / 15) * L₂ / (Real.exp 1 * ((3 / 4 : ℝ) * V) ^ 2) := by
              rw [hV₁_def]; gcongr
          _ = (16 / (135 * Real.exp 1)) * (L₂ * Real.log V / V) := by
              field_simp [(Real.exp_pos 1).ne', hV_pos.ne']; ring
          _ ≤ (16 / (135 * Real.exp 1)) * 3 := by gcongr
          _ = 16 / (45 * Real.exp 1) := by ring
      have hexp2_le : 16 / (45 * Real.exp 1) ≤ Real.exp (-2) := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
          show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        have he_lt : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [he_lt, Real.exp_pos 1]
      exact hnum_le.trans hexp2_le
    have hpow_r₁ : ((k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2)) ^ k₁ ≤
        Real.exp 2 * Real.exp (-(2 / 15 : ℝ) * V * Real.log V) := by
      have h1 := pow_le_pow_left₀ (by positivity) hr₁_le k₁
      rw [← Real.exp_natCast_mul] at h1
      have hk₁_gt := Nat.lt_floor_add_one (V * Real.log V / 15)
      refine h1.trans ?_; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt_k₁ : Real.sqrt (k₁ : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * V * Real.log V) := by
      have hk₁_le : (k₁ : ℝ) ≤ V * Real.log V / 15 := Nat.floor_le (by positivity)
      have hVL : 1 ≤ V * Real.log V := by linarith
      have h1 : Real.sqrt (k₁ : ℝ) ≤ V * Real.log V :=
        (Real.sqrt_le_sqrt (by nlinarith only [hk₁_le, hVL])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hVL200 : 200 ≤ V * Real.log V := by
        have : (100 : ℝ) ≤ V := (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 100).trans hV_100
        nlinarith only [this, hlogV_ge10]
      have h2 : V * Real.log V ≤ Real.exp ((1 / 10 : ℝ) * V * Real.log V) := by
        have hq := Real.quadratic_le_exp_of_nonneg
          (x := (1 / 10 : ℝ) * V * Real.log V) (by positivity)
        nlinarith only [hq, hVL200]
      exact h1.trans h2
    have hexp_cmp : Real.exp ((1 / 10 : ℝ) * V * Real.log V) *
        Real.exp (-(2 / 15 : ℝ) * V * Real.log V) ≤
        Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hV_pos, hlogV_ge10])
    calc (volume _).toReal
        ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k₁ : ℝ) *
            ((k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2)) ^ k₁ := hst
      _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.exp ((1 / 10 : ℝ) * V * Real.log V) *
            (Real.exp 2 * Real.exp (-(2 / 15 : ℝ) * V * Real.log V)) := by gcongr
      _ = (1 + 2 * Real.pi) * Real.exp 3 * T *
            (Real.exp ((1 / 10 : ℝ) * V * Real.log V) *
              Real.exp (-(2 / 15 : ℝ) * V * Real.log V)) := by
          rw [show Real.exp 3 = Real.exp 1 * Real.exp 2 by rw [← Real.exp_add]; norm_num]; ring
      _ ≤ ((1 + 2 * Real.pi) * Real.exp 3) * T *
            Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by gcongr

private lemma markov_S2_bound_regime3 {T V x z_exp z V₂ : ℝ}
    (hT_pos : 0 < T) (hT_gt_1 : 1 < T) (hV_100 : (10 : ℝ) ^ 100 ≤ V) (hV_pos : 0 < V)
    (hlogV_ge10 : 10 ≤ Real.log V) (hx_ge2 : 2 ≤ x) (hz_ge2 : 2 ≤ z) (hzx : z ≤ x)
    (hz_def : z = max 2 z_exp) (hz_exp_def : z_exp = T ^ (1 / (15 * V * Real.log V)))
    (hz_exp_pos : 0 < z_exp) (hx_def : x = T ^ (4 / V))
    (hlogx_eq : Real.log x = (4 / V) * Real.log T) (hV₂_def : V₂ = (3 / 50 : ℝ) * V)
    (hV₂_pos : 0 < V₂) :
    (volume {t ∈ Set.Icc T (2 * T) |
      V₂ ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 3) * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
  let k₂ : ℕ := Nat.floor (V / 4)
  have hV4 : 4 ≤ V := (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ 100).trans hV_100
  have hk₂_ge : 1 ≤ k₂ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by norm_num)]; linarith)
  have hxk₂ : x ^ k₂ ≤ T := by
    rw [← Real.rpow_natCast x k₂, hx_def, ← Real.rpow_mul hT_pos.le]
    have hexp_le : 4 / V * (k₂ : ℝ) ≤ 1 := by
      calc 4 / V * (k₂ : ℝ) ≤ 4 / V * (V / 4) := by gcongr; exact Nat.floor_le (by positivity)
        _ = 1 := by field_simp [hV_pos.ne']
    calc T ^ (4 / V * (k₂ : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
      _ = T := Real.rpow_one T
  have hS₂_le : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
      Real.log (Real.log V) + 65 := by
    refine (sum_if_gt_soundPrimeCoeff_norm_sq_div_le hx_ge2).trans ?_
    have hlog2_ge : 1 / 2 < Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr
        (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)
    by_cases hz_case : z_exp ≤ 2
    · have hsub_P : (Nat.primesBelow (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ z < (p : ℝ)) ⊆
          Nat.primesBelow (⌊x⌋₊ + 1) := Finset.filter_subset _ _
      have hmert := AnalyticNumberTheory.sum_inv_primes_le hx_ge2
      have hlogx_le : Real.log x ≤ 45 * Real.log V := by
        have hz_exp_le : (1 / (15 * V * Real.log V)) * Real.log T ≤ Real.log 2 := by
          rw [← Real.log_rpow hT_pos, ← hz_exp_def]; exact Real.log_le_log hz_exp_pos hz_case
        have hlog2_lt : Real.log 2 ≤ 3 / 4 := by
          have h1 : (2 : ℝ) ^ 4 ≤ Real.exp ((3 : ℕ) : ℝ) :=
            (by norm_num : (2 : ℝ) ^ 4 ≤ (27 / 10 : ℝ) ^ 3).trans
              (twentySeven_tenths_pow_le_exp' 3)
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow, Real.log_exp] at h2; push_cast at h2; linarith
        have hlogT_V : Real.log T / V ≤ 15 * Real.log 2 * Real.log V := by
          rw [div_le_iff₀ hV_pos]
          have := mul_le_mul_of_nonneg_left hz_exp_le (by positivity : 0 ≤ 15 * V * Real.log V)
          rw [show (15 * V * Real.log V) * (1 / (15 * V * Real.log V) * Real.log T) =
            Real.log T by field_simp [hV_pos.ne', (by linarith : Real.log V ≠ 0)]] at this
          linarith
        calc Real.log x = 4 * (Real.log T / V) := by rw [hlogx_eq]; ring
          _ ≤ 4 * (15 * Real.log 2 * Real.log V) := by gcongr
          _ ≤ 4 * (15 * (3 / 4) * Real.log V) := by gcongr
          _ = 45 * Real.log V := by ring
      have hlog2x_le : Real.log (Real.log x) ≤ Real.log (Real.log V) + 4 := by
        have hexp4 : (45 : ℝ) ≤ Real.exp ((4 : ℕ) : ℝ) :=
          (by norm_num : (45 : ℝ) ≤ (27 / 10 : ℝ) ^ 4).trans (twentySeven_tenths_pow_le_exp' 4)
        have h1 : Real.log x ≤ Real.exp ((4 : ℕ) : ℝ) * Real.log V :=
          hlogx_le.trans (mul_le_mul_of_nonneg_right hexp4 (by linarith))
        have h2 := Real.log_le_log (Real.log_pos (by linarith)) h1
        rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at h2
        push_cast at h2; linarith
      have h15 : 15 / Real.log x ≤ 30 := by
        have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx_ge2
        rw [div_le_iff₀ (by linarith)]; linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ ↦ by positivity).trans
        (by linarith [meisselMertensConstant_lt_two_thirds'])
    · push Not at hz_case
      have hz_eq : z = z_exp := by rw [hz_def, max_eq_right hz_case.le]
      have hmert := AnalyticNumberTheory.sum_inv_primes_Ioc_le hz_ge2 hzx
      have hlogz_eq : Real.log z = (1 / (15 * V * Real.log V)) * Real.log T := by
        rw [hz_eq, hz_exp_def, Real.log_rpow hT_pos]
      have hrat : Real.log x / Real.log z = 60 * Real.log V := by
        have hlogT_ne : Real.log T ≠ 0 := (Real.log_pos hT_gt_1).ne'
        calc Real.log x / Real.log z
            = ((4 / V) * Real.log T) / ((1 / (15 * V * Real.log V)) * Real.log T) := by
              rw [hlogx_eq, hlogz_eq]
          _ = 60 * Real.log V := by
              field_simp [hlogT_ne, hV_pos.ne', (by linarith : Real.log V ≠ 0)]; ring
      have h60 : Real.log 60 ≤ 5 :=
        (Real.log_le_log (by norm_num) ((by norm_num : (60 : ℝ) ≤ (27 / 10 : ℝ) ^ 5).trans
          (twentySeven_tenths_pow_le_exp' 5))).trans_eq (Real.log_exp 5)
      have hlog_rat : Real.log (Real.log x / Real.log z) ≤ Real.log (Real.log V) + 5 := by
        rw [hrat, Real.log_mul (by norm_num) (by linarith)]; linarith
      have h30 : 30 / Real.log z ≤ 60 := by
        have : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz_ge2
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  have hst := volume_norm_sum_prime_le_stirling hT_pos hx_ge2 hxk₂ hk₂_ge hV₂_pos
    (fun p ↦ if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) hS₂_le
  have hV_qtr : (10 : ℝ) ^ 25 ≤ V ^ (1 / 4 : ℝ) := by
    calc (10 : ℝ) ^ 25 = ((10 : ℝ) ^ 100) ^ (1 / 4 : ℝ) := by
          rw [show (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 25) ^ (4 : ℕ) by ring,
            ← Real.rpow_natCast ((10 : ℝ) ^ 25) 4, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ V ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hV_100 (by norm_num)
  have hV_half_eq : V ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ) = V ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hV_pos]; norm_num
  have hlogV_le : Real.log V ≤ 4 * V ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hV_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hV_pos] at h1; linarith
  have hS₂_V : Real.log (Real.log V) + 65 ≤ 5 * V ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log V) ≤ Real.log V :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hq25 : (1000 : ℝ) ≤ V ^ (1 / 4 : ℝ) :=
      (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ 25).trans hV_qtr
    linarith
  have hlog2V_nn : 0 ≤ Real.log (Real.log V) + 65 := by
    have : 0 ≤ Real.log (Real.log V) := Real.log_nonneg (by linarith)
    linarith
  have hr₂_le : (k₂ : ℝ) * (Real.log (Real.log V) + 65) / (Real.exp 1 * V₂ ^ 2) ≤
      V ^ (-(1 / 2 : ℝ)) := by
    have hk₂_le : (k₂ : ℝ) ≤ V / 4 := Nat.floor_le (by positivity)
    have hhe : (3125 / (9 * Real.exp 1) : ℝ) ≤ 350 := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      rw [div_le_iff₀ (by positivity)]; linarith
    have hq350 : (350 : ℝ) ≤ V ^ (1 / 4 : ℝ) :=
      (by norm_num : (350 : ℝ) ≤ (10 : ℝ) ^ 25).trans hV_qtr
    calc (k₂ : ℝ) * (Real.log (Real.log V) + 65) / (Real.exp 1 * V₂ ^ 2)
        ≤ (V / 4) * (5 * V ^ (1 / 4 : ℝ)) / (Real.exp 1 * ((3 / 50 : ℝ) * V) ^ 2) := by
          rw [hV₂_def]; gcongr
      _ = (3125 / (9 * Real.exp 1)) * (V ^ (1 / 4 : ℝ) / V) := by
          field_simp [(Real.exp_pos 1).ne', hV_pos.ne']; ring
      _ ≤ 350 * (V ^ (1 / 4 : ℝ) / V) := by gcongr
      _ ≤ V ^ (1 / 4 : ℝ) * (V ^ (1 / 4 : ℝ) / V) := by gcongr
      _ = (V ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ)) / V := by ring
      _ = V ^ (1 / 2 : ℝ) / V ^ (1 : ℝ) := by rw [hV_half_eq, Real.rpow_one]
      _ = V ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub hV_pos]; norm_num
  have hr₂_nn : 0 ≤ (k₂ : ℝ) * (Real.log (Real.log V) + 65) / (Real.exp 1 * V₂ ^ 2) := by
    positivity
  have hpow_r₂ : ((k₂ : ℝ) * (Real.log (Real.log V) + 65) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ ≤
      Real.exp (-(1 / 10 : ℝ) * V * Real.log V) := by
    have h1 := pow_le_pow_left₀ hr₂_nn hr₂_le k₂
    rw [← Real.rpow_natCast (V ^ (-(1 / 2 : ℝ))) k₂, ← Real.rpow_mul hV_pos.le,
      Real.rpow_def_of_pos hV_pos] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hk₂_gt := Nat.lt_floor_add_one (V / 4)
    have h1_le : (1 : ℝ) ≤ V / 100 := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 100 := by norm_num
      linarith
    have hk₂_24 : (6 / 25 : ℝ) * V ≤ (k₂ : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hk₂_24 (by linarith : 0 ≤ Real.log V)
    nlinarith only [hmul, hV_pos, hlogV_ge10]
  have hsqrt_k₂ : Real.sqrt (k₂ : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * V * Real.log V) := by
    have hk₂_le : (k₂ : ℝ) ≤ V / 4 := Nat.floor_le (by positivity)
    have h1 : Real.sqrt (k₂ : ℝ) ≤ V :=
      (Real.sqrt_le_sqrt (by nlinarith only [hk₂_le, hV4, hV_pos])).trans_eq
        (Real.sqrt_sq hV_pos.le)
    have h2 : V ≤ Real.exp ((1 / 20 : ℝ) * V * Real.log V) := by
      have hexp := Real.add_one_le_exp ((1 / 20 : ℝ) * V * Real.log V)
      have h20 : 20 ≤ Real.log V := by
        have h1 : Real.exp ((20 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 20 := exp_nat_le_three_pow' 20
        have h2 : (3 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 100 := by norm_num
        have hexp_V : Real.exp 20 ≤ V := by
          calc Real.exp 20 ≤ (3 : ℝ) ^ 20 := by simpa using h1
            _ ≤ (10 : ℝ) ^ 100 := h2
            _ ≤ V := hV_100
        exact (Real.log_exp 20).symm.trans_le (Real.log_le_log (Real.exp_pos 20) hexp_V)
      nlinarith only [hexp, hV_pos, h20]
    exact h1.trans h2
  have hexp_cmp : Real.exp ((1 / 20 : ℝ) * V * Real.log V) *
      Real.exp (-(1 / 10 : ℝ) * V * Real.log V) ≤
      Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hV_pos, hlogV_ge10])
  calc (volume _).toReal
      ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k₂ : ℝ) *
          ((k₂ : ℝ) * (Real.log (Real.log V) + 65) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ := hst
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.exp ((1 / 20 : ℝ) * V * Real.log V) *
          Real.exp (-(1 / 10 : ℝ) * V * Real.log V) := by gcongr
    _ = (1 + 2 * Real.pi) * Real.exp 1 * T *
          (Real.exp ((1 / 20 : ℝ) * V * Real.log V) *
            Real.exp (-(1 / 10 : ℝ) * V * Real.log V)) := by ring
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
        gcongr
    _ ≤ ((1 + 2 * Real.pi) * Real.exp 3) * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
        have : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num); gcongr

/-- **Regime 3 Markov tail bound**: for `exp(exp(exp 1000)) ≤ T`,
`(1 / 2) * L₂ * L₃ < V ≤ 2 * log T / L₂`, and `E ≤ (19 / 100) * V`, the measure of
`{t ∈ [T, 2T] : V - E ≤ Re(soundPrimeSum x t)}` at `x = T ^ (4 / V)` is at most
`2 * ((1 + 2 * Real.pi) * Real.exp 3) * T * exp(-(1 / 33) * V * log V)`. -/
theorem volume_soundPrimeSum_regime3_le {T V E : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 1000)) ≤ T)
    (hV_lo : (1 / 2 : ℝ) * Real.log (Real.log T) * Real.log (Real.log (Real.log T)) < V)
    (hV_hi : V ≤ 2 * Real.log T / Real.log (Real.log T))
    (hE : E ≤ (19 / 100 : ℝ) * V) :
    let x := T ^ (4 / V)
    (volume {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re}).toReal ≤
      2 * ((1 + 2 * Real.pi) * Real.exp 3) * T *
        Real.exp (-(1 / 33 : ℝ) * V * Real.log V) := by
  intro x
  set L₂ : ℝ := Real.log (Real.log T)
  set L₃ : ℝ := Real.log L₂
  obtain ⟨hL₃_1000, hL₂_100, _, _, hT_gt_e2⟩ := large_scale_facts' hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hT_gt_1 : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hT_gt_e2
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₃_pos : 0 < L₃ := by positivity
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log (Real.log_pos hT_gt_1)).symm
  have hV_100 : (10 : ℝ) ^ 100 ≤ V := by
    have : L₂ ≤ (1 / 2 : ℝ) * L₂ * L₃ := by nlinarith only [hL₂_pos, hL₃_1000]
    linarith
  have hV_pos : 0 < V := by linarith
  have hlogV_ge10 : 10 ≤ Real.log V := by
    have h1 : Real.exp ((10 : ℕ) : ℝ) ≤ (3 : ℝ) ^ 10 := exp_nat_le_three_pow' 10
    have h2 : (3 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 100 := by norm_num
    have hexp_V : Real.exp 10 ≤ V := by
      calc Real.exp 10 ≤ (3 : ℝ) ^ 10 := by simpa using h1
        _ ≤ (10 : ℝ) ^ 100 := h2
        _ ≤ V := hV_100
    exact (Real.log_exp 10).symm.trans_le (Real.log_le_log (Real.exp_pos 10) hexp_V)
  have hlogx_eq : Real.log x = (4 / V) * Real.log T := Real.log_rpow hT_pos _
  have hx_ge2 : 2 ≤ x := by
    have hlogx_ge2 : 2 ≤ Real.log x := by
      rw [hlogx_eq, show (4 / V) * Real.log T = 4 * (Real.log T / V) by ring]
      have hmul : V * L₂ ≤ 2 * Real.log T := (le_div_iff₀ hL₂_pos).mp hV_hi
      have : L₂ / 2 ≤ Real.log T / V := (le_div_iff₀ hV_pos).mpr (by linarith)
      nlinarith only [this, hL₂_100]
    exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq
      (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
  let z_exp : ℝ := T ^ (1 / (15 * V * Real.log V))
  let z : ℝ := max 2 z_exp
  have hz_ge2 : 2 ≤ z := le_max_left _ _
  have hz_exp_pos : 0 < z_exp := Real.rpow_pos_of_pos hT_pos _
  have hzx : z ≤ x := max_le hx_ge2 (Real.rpow_le_rpow_of_exponent_le hT_gt_1.le (by
    rw [div_le_div_iff₀ (by positivity) hV_pos]; nlinarith only [hV_pos, hlogV_ge10]))
  let V₁ : ℝ := (3 / 4 : ℝ) * V
  let V₂ : ℝ := (3 / 50 : ℝ) * V
  have hV₁_pos : 0 < V₁ := by dsimp [V₁]; positivity
  have hV₂_pos : 0 < V₂ := by dsimp [V₂]; positivity
  have hV12_le : V₁ + V₂ ≤ V - E := by
    have h12 : V₁ + V₂ = V - (19 / 100 : ℝ) * V := by dsimp [V₁, V₂]; ring
    linarith
  have hsub := soundPrimeSum_split_set_subset' T hz_ge2 hzx hV12_le
  have hB₁ := markov_S1_bound_regime3 hT_pos hT_gt_1 hL₂_pos hL₃_pos hL₃_1000 hL₂_100
    hV_lo hV_100 hV_pos hlogV_ge10 hx_ge2 hz_ge2 hzx rfl rfl hlogT_eq rfl rfl hV₁_pos
  have hB₂ := markov_S2_bound_regime3 hT_pos hT_gt_1 hV_100 hV_pos hlogV_ge10 hx_ge2 hz_ge2
    hzx rfl rfl hz_exp_pos rfl hlogx_eq rfl hV₂_pos
  exact (volume_union_Icc_subsets_le' hsub (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1) hB₁ hB₂).trans_eq
    (by ring)

/-! ### Conditional Assembly from Abstract Log-Zeta Upper Bound -/

private def LogZetaBoundAt (N T_log : ℝ) : Prop :=
  0 < N ∧ 10 ≤ T_log ∧
    ∀ T : ℝ, T_log ≤ T → ∀ x ∈ Set.Icc (2 : ℝ) (T ^ 2), ∀ t ∈ Set.Icc T (2 * T),
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp ((soundPrimeSum x t).re +
          (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
            ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
          (373 / 500 : ℝ) * (Real.log T / Real.log x) + N)

private lemma log3_ge_of_exp3_le {M₀ T : ℝ} (hT : Real.exp (Real.exp (Real.exp M₀)) ≤ T) :
    M₀ ≤ Real.log (Real.log (Real.log T)) := by
  have h1 : Real.exp (Real.exp M₀) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
  have h2 : Real.exp M₀ ≤ Real.log (Real.log T) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)

private lemma volume_zetaLargeValueSet_le_of_soundPrimeSum (V : ℝ) {N T_log T x E : ℝ}
    (hlog : LogZetaBoundAt N T_log) (hT_log : T_log ≤ T) (hT_e : Real.exp 1 ≤ T)
    (hL₂ : 15 ≤ Real.log (Real.log T)) (hx : x ∈ Set.Icc (2 : ℝ) (T ^ 2))
    (hE : (373 / 500 : ℝ) * (Real.log T / Real.log x) +
      ((1 / 2 : ℝ) * Real.log (Real.log (Real.log T)) + 1 + N) ≤ E) :
    (volume (zetaLargeValueSet T V)).toReal ≤
      (volume {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re}).toReal := by
  have hsub : zetaLargeValueSet T V ⊆
      {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re} := fun t ht ↦ by
    rw [mem_zetaLargeValueSet_iff] at ht
    have hzeta := hlog.2.2 T hT_log x hx t ht.1
    have hre_sq := (Complex.re_le_norm _).trans (norm_sum_primeSq_le (x := x) (t := t) hT_e hL₂)
    have hV_le : V ≤ (soundPrimeSum x t).re +
        (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
        (373 / 500 : ℝ) * (Real.log T / Real.log x) + N :=
      Real.exp_le_exp.mp (ht.2.trans hzeta)
    exact ⟨ht.1, by linarith⟩
  have hsub_icc :
      {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re} ⊆ Set.Icc T (2 * T) :=
    fun _ ht ↦ ht.1
  have hfin : volume {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re} ≠ ⊤ :=
    ne_of_lt ((measure_mono hsub_icc).trans_lt (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

private lemma zetaLargeValueSet_regime3_empty_of_logZeta {N T_log : ℝ}
    (hlog : LogZetaBoundAt N T_log)
    {T V : ℝ} (hT : max T_log (Real.exp (Real.exp (Real.exp (max 1000 (1000 * (N + 2)))))) ≤ T)
    (hV : 2 * Real.log T / Real.log (Real.log T) < V) :
    zetaLargeValueSet T V = ∅ := by
  have hT_log : T_log ≤ T := (le_max_left _ _).trans hT
  have hT_exp3 : Real.exp (Real.exp (Real.exp (max 1000 (1000 * (N + 2))))) ≤ T :=
    (le_max_right _ _).trans hT
  have hT_1000 : Real.exp (Real.exp (Real.exp 1000)) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans
      hT_exp3
  obtain ⟨hL₃_1000, hL₂_100, hL₃_4, hexp_L₂, hT_gt_e2⟩ := large_scale_facts' hT_1000
  set L₂ := Real.log (Real.log T)
  set L₃ := Real.log L₂
  have hN_le : N + 1 ≤ L₃ / 1000 := by
    have h1 : 1000 * (N + 2) ≤ L₃ := (le_max_right 1000 _).trans (log3_ge_of_exp3_le hT_exp3)
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_1000
  have hT_gt_1 : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hT_gt_e2
  have hT_ge_e : Real.exp 1 ≤ T :=
    (Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 2 + 1).trans
      (Real.add_one_le_exp 2))).trans hT_gt_e2.le
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₂_15 : 15 ≤ L₂ := (by norm_num : (15 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log (Real.log_pos hT_gt_1)).symm
  have hlogT_2 : 2 ≤ Real.log T := by
    have hL₂_2 : (2 : ℝ) ≤ L₂ := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
    linarith [hlogT_eq, Real.add_one_le_exp L₂]
  have hx_mem : Real.log T ∈ Set.Icc (2 : ℝ) (T ^ 2) := by
    refine ⟨hlogT_2, ?_⟩
    have h1 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    nlinarith only [h1, hT_gt_1]
  ext t
  simp only [mem_zetaLargeValueSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro ht
  have hzeta := hlog.2.2 T hT_log (Real.log T) hx_mem t ht
  have hP_bd : (soundPrimeSum (Real.log T) t).re ≤ 2 * Real.sqrt (Real.log T) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [soundPrimeSum_def]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
        ‖(1 : ℂ) / (p : ℂ) ^ (((1 / 2 + (492 / 1000 : ℝ) / Real.log (Real.log T) : ℝ) : ℂ) +
            (t : ℂ) * Complex.I) *
          ((Real.log (Real.log T / (p : ℝ)) / Real.log (Real.log T) : ℝ) : ℂ)‖ ≤
        1 / Real.sqrt (p : ℝ) := fun p hp ↦ by
      have hp_mem := Nat.mem_primesBelow.mp hp
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_mem.2.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp_ge1
      have hp_le : (p : ℝ) ≤ Real.log T :=
        (Nat.le_floor_iff (by linarith)).mp (Nat.lt_succ_iff.mp hp_mem.1)
      have hlog_nn : 0 ≤ Real.log (Real.log T / (p : ℝ)) / Real.log (Real.log T) :=
        div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hp_le)) hL₂_pos.le
      have hlog_le1 : Real.log (Real.log T / (p : ℝ)) / Real.log (Real.log T) ≤ 1 := by
        rw [div_le_one hL₂_pos]
        exact Real.log_le_log (div_pos (by linarith) hp_pos) (div_le_self (by linarith) hp_ge1)
      have hpow_ge : Real.sqrt (p : ℝ) ≤
          (p : ℝ) ^ (1 / 2 + (492 / 1000 : ℝ) / Real.log (Real.log T)) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1
          (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 492 / 1000) hL₂_pos.le])
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hp_mem.2.pos,
        Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        show (((1 / 2 + (492 / 1000 : ℝ) / Real.log (Real.log T) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I).re = 1 / 2 + (492 / 1000 : ℝ) / Real.log (Real.log T) by simp]
      calc (1 / (p : ℝ) ^ (1 / 2 + (492 / 1000 : ℝ) / Real.log (Real.log T))) *
            (Real.log (Real.log T / (p : ℝ)) / Real.log (Real.log T))
          ≤ (1 / Real.sqrt (p : ℝ)) * 1 :=
            mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) hpow_ge) hlog_le1
              hlog_nn (by positivity)
        _ = 1 / Real.sqrt (p : ℝ) := mul_one _
    have hsub : Nat.primesBelow (⌊Real.log T⌋₊ + 1) ⊆ Finset.Icc 1 ⌊Real.log T⌋₊ := fun p hp ↦ by
      have hm := Nat.mem_primesBelow.mp hp
      exact Finset.mem_Icc.mpr ⟨hm.2.one_le, Nat.lt_succ_iff.mp hm.1⟩
    calc ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1), _
        ≤ ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1), (1 : ℝ) / Real.sqrt (p : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.log T⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 * Real.sqrt (⌊Real.log T⌋₊ : ℝ) := sum_Icc_one_div_sqrt_le _
      _ ≤ 2 * Real.sqrt (Real.log T) := by gcongr; exact Nat.floor_le (by linarith)
  have hsq := (Complex.re_le_norm _).trans
    (norm_sum_primeSq_le (x := Real.log T) (t := t) hT_ge_e hL₂_15)
  have hsqrt_le : 2 * Real.sqrt (Real.log T) ≤ (1 / 10 : ℝ) * (Real.log T / L₂) := by
    have hexp_half : Real.sqrt (Real.log T) = Real.exp (L₂ / 2) := by
      rw [hlogT_eq, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have h1 : Real.exp L₂ = Real.exp (L₂ / 2) * Real.exp (L₂ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 2 * Real.exp (L₂ / 2) * L₂ ≤ (1 / 10 : ℝ) * Real.exp L₂ := by
      rw [h1]; nlinarith only [hexp_L₂, Real.exp_pos (L₂ / 2)]
    rw [hexp_half, show (1 / 10 : ℝ) * (Real.log T / L₂) = ((1 / 10 : ℝ) * Real.exp L₂) / L₂ by
      rw [hlogT_eq]; ring, le_div_iff₀ hL₂_pos]
    exact h2
  have hsq_le : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (1 / 10 : ℝ) * (Real.log T / L₂) := by
    have h501 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (501 / 1000 : ℝ) * L₃ := by linarith
    have hL₃_sq : L₃ ^ 2 ≤ L₂ := by
      have hsq_le : Real.sqrt L₂ ≤ L₂ := Real.sqrt_le_iff.mpr ⟨hL₂_pos.le, by
        have h1 : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [h1, hL₂_pos]⟩
      have h202 : 202 * Real.sqrt L₂ ≤ L₂ ^ 2 := by
        have h1 : (202 : ℝ) ≤ L₂ := (by norm_num : (202 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [h1, hsq_le, hL₂_pos]
      nlinarith only [hL₃_4, h202, sq_nonneg L₃, hL₂_pos]
    have hL₃_le : L₃ ≤ L₂ := by nlinarith only [hL₃_sq, hL₃_1000]
    have h2 : L₂ ^ 3 ≤ 6 * Real.exp L₂ := by
      have := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 3
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at this; linarith
    have h60_L₂ : (60 : ℝ) ≤ L₂ := (by norm_num : (60 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
    have h1 : L₃ * L₂ ≤ (1 / 10 : ℝ) * Real.exp L₂ := by
      calc L₃ * L₂ ≤ L₂ * L₂ := by gcongr
        _ ≤ (L₂ / 60) * (L₂ * L₂) := by nlinarith only [h60_L₂, hL₂_pos]
        _ = (1 / 10 : ℝ) * (L₂ ^ 3 / 6) := by ring
        _ ≤ (1 / 10 : ℝ) * Real.exp L₂ := by gcongr; linarith
    rw [show (1 / 10 : ℝ) * (Real.log T / L₂) = ((1 / 10 : ℝ) * Real.exp L₂) / L₂ by
      rw [hlogT_eq]; ring, le_div_iff₀ hL₂_pos]
    have hmul : (1 / 2 * L₃ + 1 + N) * L₂ ≤ L₃ * L₂ :=
      mul_le_mul_of_nonneg_right (h501.trans (by linarith [hL₃_1000])) hL₂_pos.le
    exact hmul.trans h1
  have hsum_lt : (soundPrimeSum (Real.log T) t).re +
      (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt (Real.log T)) (Real.log T)⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
      (373 / 500 : ℝ) * (Real.log T / Real.log (Real.log T)) + N < V := by
    have hsum_le : (soundPrimeSum (Real.log T) t).re +
        (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt (Real.log T)) (Real.log T)⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
        (373 / 500 : ℝ) * (Real.log T / Real.log (Real.log T)) + N ≤
        (973 / 1000 : ℝ) * (Real.log T / L₂) := by
      have hsq' : (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt (Real.log T)) (Real.log T)⌋₊ + 1),
          ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re ≤
          (1 / 2 : ℝ) * L₃ + 1 := hsq
      calc (soundPrimeSum (Real.log T) t).re +
            (∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt (Real.log T)) (Real.log T)⌋₊ + 1),
              ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).re +
            (373 / 500 : ℝ) * (Real.log T / Real.log (Real.log T)) + N
          ≤ 2 * Real.sqrt (Real.log T) + ((1 / 2 : ℝ) * L₃ + 1) +
              (373 / 500 : ℝ) * (Real.log T / L₂) + N := by
            gcongr
        _ = 2 * Real.sqrt (Real.log T) + ((1 / 2 : ℝ) * L₃ + 1 + N) +
              (373 / 500 : ℝ) * (Real.log T / L₂) := by ring
        _ ≤ (1 / 10 : ℝ) * (Real.log T / L₂) + (1 / 10 : ℝ) * (Real.log T / L₂) +
              (373 / 500 : ℝ) * (Real.log T / L₂) := by gcongr
        _ = (946 / 1000 : ℝ) * (Real.log T / L₂) := by ring
        _ ≤ (973 / 1000 : ℝ) * (Real.log T / L₂) := by
            have hpos : 0 ≤ Real.log T / L₂ := div_nonneg (Real.log_pos hT_gt_1).le hL₂_pos.le
            linarith
    have h973 : (973 / 1000 : ℝ) * (Real.log T / L₂) < V := by
      have hpos : 0 < Real.log T / L₂ := div_pos (Real.log_pos hT_gt_1) hL₂_pos
      have hV' : 2 * (Real.log T / L₂) < V := by rwa [← mul_div_assoc]
      linarith
    exact hsum_le.trans_lt h973
  exact hzeta.trans_lt (Real.exp_lt_exp.mpr hsum_lt)

private lemma exists_soundararajan_tail_measure_bound_of_logZeta {N T_log : ℝ}
    (hlog : LogZetaBoundAt N T_log) :
    ∃ (b₁ b₂ b₃ T₀ : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ V : ℝ, 3 ≤ V →
        let L₂ := Real.log (Real.log T)
        let L₃ := Real.log L₂
        (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₁ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
        (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
        ((1 / 2 : ℝ) * L₂ * L₃ < V →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)) := by
  let b₁ : ℝ := 2 * ((1 + 2 * Real.pi) * Real.exp 2)
  let b₃ : ℝ := 2 * ((1 + 2 * Real.pi) * Real.exp 3)
  let M₀ : ℝ := max 1000 (1000 * (N + 2))
  let T₀ : ℝ := max T_log (Real.exp (Real.exp (Real.exp M₀)))
  have hT₀_gt : Real.exp (Real.exp 1) < T₀ := by
    have hM₀ : 1 < Real.exp M₀ := Real.one_lt_exp_iff.mpr
      (lt_of_lt_of_le (by norm_num) (le_max_left 1000 (1000 * (N + 2))))
    exact (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr hM₀)).trans_le (le_max_right _ _)
  refine ⟨b₁, b₁, b₃, T₀, by positivity, by positivity, by positivity, hT₀_gt, fun T hT V _ ↦ ?_⟩
  dsimp only
  set L₂ : ℝ := Real.log (Real.log T)
  set L₃ : ℝ := Real.log L₂
  have hT_log : T_log ≤ T := (le_max_left _ _).trans hT
  have hT_exp3 : Real.exp (Real.exp (Real.exp M₀)) ≤ T := (le_max_right _ _).trans hT
  have hT_1000 : Real.exp (Real.exp (Real.exp 1000)) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans
      hT_exp3
  obtain ⟨hL₃_1000, hL₂_100, hL₃_4, _, hT_gt_e2⟩ := large_scale_facts' hT_1000
  have hN_le : N + 1 ≤ L₃ / 1000 := by
    have h1 : 1000 * (N + 2) ≤ L₃ := (le_max_right 1000 _).trans (log3_ge_of_exp3_le hT_exp3)
    linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_1000
  have hT_gt_1 : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hT_gt_e2
  have hT_ge_e : Real.exp 1 ≤ T :=
    (Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 2 + 1).trans
      (Real.add_one_le_exp 2))).trans hT_gt_e2.le
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₃_pos : 0 < L₃ := by positivity
  have hL₂_15 : 15 ≤ L₂ := (by norm_num : (15 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log (Real.log_pos hT_gt_1)).symm
  have hL₃_2 : L₃ ^ 2 ≤ Real.sqrt L₂ / 4000 := by
    have hmul : (1000 : ℝ) ^ 2 * L₃ ^ 2 ≤ L₃ ^ 4 := by
      calc (1000 : ℝ) ^ 2 * L₃ ^ 2 ≤ L₃ ^ 2 * L₃ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL₃_1000 2) (sq_nonneg _)
        _ = L₃ ^ 4 := by ring
    calc L₃ ^ 2 ≤ L₃ ^ 4 / (1000 : ℝ) ^ 2 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
      _ ≤ 202 * Real.sqrt L₂ / (1000 : ℝ) ^ 2 := by gcongr
      _ ≤ Real.sqrt L₂ / 4000 := by
          have hnn := Real.sqrt_nonneg L₂
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  refine ⟨fun hV_lo hV_hi ↦ ?_, fun hV_lo hV_hi ↦ ?_, fun hV_lo ↦ ?_⟩
  · have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
    let x : ℝ := T ^ ((2 / 5 : ℝ) * L₃ / V)
    let E : ℝ := (19 / 10 : ℝ) * V / L₃
    have hx_mem : x ∈ Set.Icc (2 : ℝ) (T ^ 2) := by
      have hlogx : Real.log x = ((2 / 5 : ℝ) * L₃ / V) * Real.log T := Real.log_rpow hT_pos _
      have hAV_le : (2 / 5 : ℝ) * L₃ / V ≤ 2 := by
        have h1 : (2 / 5 : ℝ) * L₃ ≤ (2 / 5 : ℝ) * (Real.sqrt L₂ / 4000) := by
          have : L₃ ≤ L₃ ^ 2 := by nlinarith only [hL₃_1000]
          linarith
        rw [div_le_iff₀ hV_pos]; nlinarith only [h1, hV_lo, Real.sqrt_pos.mpr hL₂_pos]
      have h2_le : 2 ≤ x := by
        have hlogx_ge : 1 ≤ Real.log x := by
          have hexp_cube : L₂ ^ 3 ≤ 6 * Real.exp L₂ := by
            have := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 3
            rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at this
            linarith
          rw [hlogx, hlogT_eq, div_mul_eq_mul_div, le_div_iff₀ hV_pos]
          have hL₂_3 : L₂ ≤ L₂ ^ 3 := by
            have h1 : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
            have h2 : L₂ ≤ L₂ ^ 2 := by nlinarith only [h1, hL₂_pos]
            calc L₂ = 1 * L₂ := (one_mul _).symm
              _ ≤ L₂ ^ 2 * L₂ := mul_le_mul_of_nonneg_right (h1.trans h2) hL₂_pos.le
              _ = L₂ ^ 3 := by ring
          calc 1 * V ≤ L₂ := by linarith
            _ ≤ (2 / 5 : ℝ) * 1000 * (L₂ ^ 3 / 6) := by linarith only [hL₂_3, hL₂_pos]
            _ ≤ (2 / 5 : ℝ) * L₃ * Real.exp L₂ := by gcongr; linarith
        exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr hlogx_ge).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
      refine ⟨h2_le, ?_⟩
      rw [← Real.rpow_natCast T 2, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hAV_le
    have hE_le : (373 / 500 : ℝ) * (Real.log T / Real.log x) +
        ((1 / 2 : ℝ) * L₃ + 1 + N) ≤ E := by
      have hlog_rat : Real.log T / Real.log x = V / ((2 / 5 : ℝ) * L₃) := by
        rw [Real.log_rpow hT_pos]
        field_simp [(by linarith [Real.add_one_le_exp L₂, hlogT_eq] : Real.log T ≠ 0),
          hL₃_pos.ne', hV_pos.ne']
      have h1 : (373 / 500 : ℝ) * (Real.log T / Real.log x) = (1865 / 1000 : ℝ) * V / L₃ := by
        rw [hlog_rat]; ring
      have h2 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (35 / 1000 : ℝ) * V / L₃ := by
        have h501 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (501 / 1000 : ℝ) * L₃ := by linarith
        have hsq : 501 * L₃ ^ 2 ≤ 35 * V := by
          nlinarith only [hL₃_2, hV_lo, Real.sqrt_pos.mpr hL₂_pos]
        exact h501.trans ((le_div_iff₀ hL₃_pos).mpr (by linarith))
      have hE_eq : (1865 / 1000 : ℝ) * V / L₃ + (35 / 1000 : ℝ) * V / L₃ = E := by
        dsimp [E]; ring
      linarith
    exact (volume_zetaLargeValueSet_le_of_soundPrimeSum V hlog hT_log hT_ge_e hL₂_15 hx_mem
      hE_le).trans (volume_soundPrimeSum_regime1_le hT_1000 hV_lo hV_hi le_rfl)
  · have hV_pos : 0 < V := hL₂_pos.trans hV_lo
    let x : ℝ := T ^ (L₂ * L₃ / (2 * V ^ 2))
    let E : ℝ := (3 / 2 : ℝ) * V ^ 2 / (L₂ * L₃)
    have hL₃_sq : L₃ ^ 2 ≤ L₂ := by
      have hsq_le : Real.sqrt L₂ ≤ L₂ := Real.sqrt_le_iff.mpr ⟨hL₂_pos.le, by
        have h1 : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [h1, hL₂_pos]⟩
      have h202 : 202 * Real.sqrt L₂ ≤ L₂ ^ 2 := by
        have h1 : (202 : ℝ) ≤ L₂ := (by norm_num : (202 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [h1, hsq_le, hL₂_pos]
      nlinarith only [hL₃_4, h202, sq_nonneg L₃, hL₂_pos]
    have hx_mem : x ∈ Set.Icc (2 : ℝ) (T ^ 2) := by
      have hAV_le : L₂ * L₃ / (2 * V ^ 2) ≤ 2 := by
        have hV_sq : L₂ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hL₃_sq, hL₃_1000, hV_sq, hL₂_pos]
      have h2_le : 2 ≤ x := by
        have hlogx_ge : 1 ≤ Real.log x := by
          have hexp_5 : L₂ ^ 5 ≤ 120 * Real.exp L₂ := by
            have := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 5
            rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num, div_le_iff₀ (by norm_num)] at this
            linarith
          have hV_le_sq : V ^ 2 ≤ L₂ ^ 2 * L₃ ^ 2 := by
            calc V ^ 2 ≤ ((1 / 2 : ℝ) * L₂ * L₃) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
              _ = (1 / 4 : ℝ) * (L₂ ^ 2 * L₃ ^ 2) := by ring
              _ ≤ L₂ ^ 2 * L₃ ^ 2 := by nlinarith only [sq_nonneg L₂, sq_nonneg L₃]
          have h200 : (2 : ℝ) ≤ L₂ ^ 2 := by nlinarith only [hL₂_100]
          rw [Real.log_rpow hT_pos, hlogT_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          calc 1 * (2 * V ^ 2) ≤ 2 * (L₂ ^ 2 * L₃ ^ 2) := by nlinarith only [hV_le_sq]
            _ ≤ 2 * (L₂ ^ 2 * L₂) := by gcongr
            _ = 2 * L₂ ^ 3 := by ring
            _ ≤ L₂ ^ 2 * L₂ ^ 3 := by gcongr
            _ = (1 : ℝ) * L₂ ^ 5 := by ring
            _ ≤ (L₂ * L₃ / 120) * L₂ ^ 5 :=
                mul_le_mul_of_nonneg_right
                  (by rw [le_div_iff₀ (by norm_num)]; nlinarith only [hL₂_100, hL₃_1000])
                  (by positivity)
            _ = (L₂ * L₃) * (L₂ ^ 5 / 120) := by ring
            _ ≤ (L₂ * L₃) * Real.exp L₂ :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr hlogx_ge).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
      refine ⟨h2_le, ?_⟩
      rw [← Real.rpow_natCast T 2, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hAV_le
    have hE_le : (373 / 500 : ℝ) * (Real.log T / Real.log x) +
        ((1 / 2 : ℝ) * L₃ + 1 + N) ≤ E := by
      have hlog_rat : Real.log T / Real.log x = 2 * V ^ 2 / (L₂ * L₃) := by
        rw [Real.log_rpow hT_pos]
        field_simp [(by linarith [Real.add_one_le_exp L₂, hlogT_eq] : Real.log T ≠ 0),
          hL₂_pos.ne', hL₃_pos.ne', hV_pos.ne']
      have h1 : (373 / 500 : ℝ) * (Real.log T / Real.log x) =
          (1492 / 1000 : ℝ) * V ^ 2 / (L₂ * L₃) := by
        rw [hlog_rat]; ring
      have h2 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (8 / 1000 : ℝ) * V ^ 2 / (L₂ * L₃) := by
        have h501 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (501 / 1000 : ℝ) * L₃ := by linarith
        have hV_sq : L₂ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
        have hsqrt_le : Real.sqrt L₂ ≤ L₂ := Real.sqrt_le_iff.mpr ⟨hL₂_pos.le, by
          have : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
          nlinarith only [this, hL₂_pos]⟩
        have hL₃_bd : 501 * L₃ ^ 2 ≤ 8 * L₂ := by
          nlinarith only [hL₃_2, hsqrt_le, hL₂_pos]
        have hmul : (501 / 1000 : ℝ) * L₃ * (L₂ * L₃) ≤ (8 / 1000 : ℝ) * V ^ 2 := by
          calc (501 / 1000 : ℝ) * L₃ * (L₂ * L₃)
              = (1 / 1000 : ℝ) * ((501 * L₃ ^ 2) * L₂) := by ring
            _ ≤ (1 / 1000 : ℝ) * ((8 * L₂) * L₂) := by gcongr
            _ = (8 / 1000 : ℝ) * L₂ ^ 2 := by ring
            _ ≤ (8 / 1000 : ℝ) * V ^ 2 := by gcongr
        exact h501.trans ((le_div_iff₀ (by positivity)).mpr hmul)
      have hE_eq : (1492 / 1000 : ℝ) * V ^ 2 / (L₂ * L₃) + (8 / 1000 : ℝ) * V ^ 2 / (L₂ * L₃) =
          E := by dsimp [E]; ring
      linarith
    exact (volume_zetaLargeValueSet_le_of_soundPrimeSum V hlog hT_log hT_ge_e hL₂_15 hx_mem
      hE_le).trans (volume_soundPrimeSum_regime2_le hT_1000 hV_lo hV_hi le_rfl)
  · by_cases hV_huge : 2 * Real.log T / L₂ < V
    · rw [zetaLargeValueSet_regime3_empty_of_logZeta hlog hT hV_huge, measure_empty,
        ENNReal.toReal_zero]
      positivity
    · push Not at hV_huge
      have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo.le
      let x : ℝ := T ^ (4 / V)
      let E : ℝ := (19 / 100 : ℝ) * V
      have hV_100 : (10 : ℝ) ^ 100 ≤ V := by
        have : L₂ ≤ (1 / 2 : ℝ) * L₂ * L₃ := by nlinarith only [hL₂_pos, hL₃_1000]
        linarith
      have hx_mem : x ∈ Set.Icc (2 : ℝ) (T ^ 2) := by
        have h2_le : 2 ≤ x := by
          have hlogx_ge : 2 ≤ Real.log x := by
            rw [Real.log_rpow hT_pos, show (4 / V) * Real.log T = 4 * (Real.log T / V) by ring]
            have hmul : V * L₂ ≤ 2 * Real.log T := (le_div_iff₀ hL₂_pos).mp hV_huge
            have : L₂ / 2 ≤ Real.log T / V := (le_div_iff₀ hV_pos).mpr (by linarith)
            nlinarith only [this, hL₂_100]
          exact Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq
            (Real.exp_log (Real.rpow_pos_of_pos hT_pos _)))
        refine ⟨h2_le, ?_⟩
        rw [← Real.rpow_natCast T 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hT_gt_1.le ((div_le_iff₀ hV_pos).mpr (by linarith))
      have hE_le : (373 / 500 : ℝ) * (Real.log T / Real.log x) +
          ((1 / 2 : ℝ) * L₃ + 1 + N) ≤ E := by
        have hlog_rat : Real.log T / Real.log x = V / 4 := by
          rw [Real.log_rpow hT_pos]
          field_simp [(by linarith [Real.add_one_le_exp L₂, hlogT_eq] : Real.log T ≠ 0),
            hV_pos.ne']
        have h1 : (373 / 500 : ℝ) * (Real.log T / Real.log x) = (373 / 2000 : ℝ) * V := by
          rw [hlog_rat]; ring
        have h2 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (7 / 2000 : ℝ) * V := by
          have h501 : (1 / 2 : ℝ) * L₃ + 1 + N ≤ (501 / 1000 : ℝ) * L₃ := by linarith
          have h3 : (501 / 1000 : ℝ) * L₃ ≤ (7 / 2000 : ℝ) * ((1 / 2 : ℝ) * L₂ * L₃) := by
            nlinarith only [hL₂_100, hL₃_pos]
          linarith
        dsimp [E]; linarith
      exact (volume_zetaLargeValueSet_le_of_soundPrimeSum V hlog hT_log hT_ge_e hL₂_15 hx_mem
        hE_le).trans (volume_soundPrimeSum_regime3_le hT_1000 hV_lo hV_huge le_rfl)

/-- **Soundararajan upper-tail measure theorem**: assuming `RiemannHypothesis`, there exist
absolute constants `b₁, b₂, b₃ > 0` and `T₀ > Real.exp (Real.exp 1)` such that for all `T ≥ T₀`
and `V ≥ 3`, writing `L₂ = Real.log (Real.log T)` and `L₃ = Real.log L₂`, the measure of
`zetaLargeValueSet T V` satisfies Soundararajan's three upper-tail estimates. -/
theorem exists_soundararajan_tail_measure_bound_of_rh (hRH : RiemannHypothesis) :
    ∃ (b₁ b₂ b₃ T₀ : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ V : ℝ, 3 ≤ V →
        let L₂ := Real.log (Real.log T)
        let L₃ := Real.log L₂
        (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₁ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
        (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
        ((1 / 2 : ℝ) * L₂ * L₃ < V →
          (volume (zetaLargeValueSet T V)).toReal ≤
            b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)) := by
  obtain ⟨N, hN, T_log, hT_log, hbd⟩ := exists_norm_riemannZeta_half_add_le_of_rh hRH
  have hlog : LogZetaBoundAt N T_log := by
    refine ⟨hN, hT_log, fun T hT x hx t ht ↦ ?_⟩
    have hlam : (492 / 1000 : ℝ) ∈ Set.Icc (492 / 1000 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    have h1 := hbd (492 / 1000 : ℝ) hlam T hT x hx t ht
    rw [Complex.add_re, show (1 + (492 / 1000 : ℝ)) / 2 = 373 / 500 by norm_num] at h1
    rwa [soundPrimeSum_def]
  exact exists_soundararajan_tail_measure_bound_of_logZeta hlog

/-- Intended-domain non-vacuity witness for `exists_soundararajan_tail_measure_bound_of_rh`,
instantiating Regime 1 at `T = max T₀ (Real.exp (Real.exp 100))` and `V = 10 * √(log (log T))`. -/
theorem exists_soundararajan_tail_measure_bound_of_rh_nonvacuous (hRH : RiemannHypothesis) :
    ∃ (b₁ b₂ b₃ T₀ T : ℝ), 0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ Real.exp (Real.exp 1) < T₀ ∧ T₀ ≤ T ∧
      let L₂ := Real.log (Real.log T)
      let L₃ := Real.log L₂
      let V := 10 * Real.sqrt L₂
      3 ≤ V ∧ 10 * Real.sqrt L₂ ≤ V ∧ V ≤ L₂ ∧
        (volume (zetaLargeValueSet T V)).toReal ≤
          b₁ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
  obtain ⟨b₁, b₂, b₃, T₀, hb₁, hb₂, hb₃, hT₀, hbound⟩ :=
    exists_soundararajan_tail_measure_bound_of_rh hRH
  let T : ℝ := max T₀ (Real.exp (Real.exp 100))
  have hT_ge : Real.exp (Real.exp 100) ≤ T := le_max_right _ _
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_ge
  have hlogT : Real.exp 100 ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_ge)
  have hL₂ : 100 ≤ Real.log (Real.log T) :=
    (Real.log_exp 100).symm.trans_le (Real.log_le_log (Real.exp_pos 100) hlogT)
  have hsqrt10 : 10 ≤ Real.sqrt (Real.log (Real.log T)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hV_ge3 : 3 ≤ 10 * Real.sqrt (Real.log (Real.log T)) := by linarith
  have hV_le : 10 * Real.sqrt (Real.log (Real.log T)) ≤ Real.log (Real.log T) := by
    calc 10 * Real.sqrt (Real.log (Real.log T))
        ≤ Real.sqrt (Real.log (Real.log T)) * Real.sqrt (Real.log (Real.log T)) :=
          mul_le_mul_of_nonneg_right hsqrt10 (Real.sqrt_nonneg _)
      _ = Real.log (Real.log T) := Real.mul_self_sqrt (by linarith)
  exact ⟨b₁, b₂, b₃, T₀, T, hb₁, hb₂, hb₃, hT₀, le_max_left _ _, hV_ge3, le_rfl, hV_le,
    (hbound T (le_max_left _ _) _ hV_ge3).1 le_rfl hV_le⟩

end RiemannZeta
