module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroSumBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroFreeRegion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

/-!
# Explicit Lower Bound for Chebyshev's $\theta(x)$ for $x \ge 200000$

This module combines the dyadic zero-sum bounds and asymptotic regime from `ZeroSumBounds` with a
16-interval pure-`ℕ` kernel certificate covering $\log x \in [12.2, 2000]$ to prove:

* `theta_ge_of_ge_200000_le`: for $200000 \le x$ with $\log x \le 120$,
  $$\theta(x) \ge x \left(1 - \frac{17}{20 \log x}\right).$$
* `theta_ge_of_ge_200000`: for all $x \ge 200000$,
  $$\theta(x) \ge x \left(1 - \frac{19}{20 \log x}\right).$$
-/

open Real Complex Set Filter Finset

namespace Nat.ExplicitPrimeAbundancy

/-! ### Certified Interval Checker for $\log x \in [12.2, 2000]$ -/

private lemma mul_exp_neg_le_left {La L s : ℝ} (hLa : 0 < La) (hL : La ≤ L)
    (hs : 1 ≤ La * s) :
    L * Real.exp (-L * s) ≤ La * Real.exp (-La * s) := by
  have h1 : L / La ≤ Real.exp ((L - La) * s) := by
    have h2 : L / La = (L - La) / La + 1 := by field_simp [hLa.ne']; ring
    have h3 : (L - La) / La ≤ (L - La) * s := by
      rw [div_le_iff₀ hLa]
      have : (L - La) * 1 ≤ (L - La) * (La * s) :=
        mul_le_mul_of_nonneg_left hs (by linarith)
      linarith
    rw [h2]
    linarith [Real.add_one_le_exp ((L - La) * s)]
  rw [div_le_iff₀ hLa] at h1
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-L * s))
  rw [mul_right_comm, ← Real.exp_add] at h4
  rw [mul_comm (Real.exp _) La] at h4
  have hexp : (L - La) * s + -L * s = -La * s := by ring
  rwa [hexp] at h4

private def kScale : ℕ := 1000000000000000

private def kUp (T2 wHi : ℕ) : ℕ :=
  let k1 := (2 * kScale) / T2 + 1
  if T2 * T2 > 4 * wHi * wHi + 4 then
    let den := 3141592 * T2 * T2 * (T2 * T2 - 4 * wHi * wHi - 4)
    let k2 := (16000000 * wHi * wHi * wHi * kScale) / den + 1
    min k1 k2
  else k1

private lemma kUp_sound {h : ℝ} (hh : 0 < h) {T2 wHi : ℕ} (hT2 : 0 < T2)
    (hwHi : 2 * Real.pi / h ≤ (wHi : ℝ)) {ρ : zetaZeroSupport}
    (hγ : (T2 : ℝ) / 2 < |(ρ : ℂ).im|) :
    ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ (kUp T2 wHi : ℝ) / (kScale : ℝ) := by
  have hρ := Set.mem_Ioo.mp (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
    (mem_zetaZeroSupport_iff.mp ρ.property))
  have hT2pos : (0 : ℝ) < (T2 : ℝ) := by exact_mod_cast hT2
  have hkSpos : (0 : ℝ) < (kScale : ℝ) := by dsimp [kScale]; norm_num
  have hk1 : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤
      (((2 * kScale) / T2 + 1 : ℕ) : ℝ) / (kScale : ℝ) := by
    have hker := norm_hannKernel_le_one hh hρ.1.le
    have h1 : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ 2 / (T2 : ℝ) :=
      (div_le_div_of_nonneg_right hker (norm_nonneg _)).trans
        ((one_div_le_one_div_of_le (by positivity)
          (hγ.le.trans (Complex.abs_im_le_norm _))).trans (by rw [one_div_div]))
    have h2 : 2 / (T2 : ℝ) ≤ (((2 * kScale) / T2 + 1 : ℕ) : ℝ) / (kScale : ℝ) := by
      rw [div_le_div_iff₀ hT2pos hkSpos]
      have hN : 2 * kScale < ((2 * kScale) / T2 + 1) * T2 := by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hT2
      have hR : (2 * kScale : ℝ) < (((2 * kScale) / T2 + 1 : ℕ) : ℝ) * (T2 : ℝ) := by
        exact_mod_cast hN
      linarith
    exact h1.trans h2
  unfold kUp
  dsimp only
  split_ifs with hgt
  · have hmin_div : ∀ a b : ℕ, ((min a b : ℕ) : ℝ) / (kScale : ℝ) =
        min ((a : ℝ) / (kScale : ℝ)) ((b : ℝ) / (kScale : ℝ)) := fun a b ↦ by
      rcases le_total a b with h | h
      · rw [min_eq_left h,
          min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hkSpos.le)]
      · rw [min_eq_right h,
          min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hkSpos.le)]
    rw [hmin_div]
    refine le_min hk1 ?_
    set w : ℝ := 2 * Real.pi / h
    have hw_pos : 0 < w := by dsimp [w]; positivity
    have hsubN : 4 * wHi * wHi + 4 < T2 * T2 := hgt
    have hsubR : (4 : ℝ) * (wHi : ℝ) ^ 2 + 4 < (T2 : ℝ) ^ 2 := by
      have : ((4 * wHi * wHi + 4 : ℕ) : ℝ) < ((T2 * T2 : ℕ) : ℝ) := by exact_mod_cast hsubN
      push_cast at this; nlinarith
    have hT_sq : w ^ 2 + 1 < ((T2 : ℝ) / 2) ^ 2 := by nlinarith
    have him_sq : w ^ 2 + 1 < (ρ : ℂ).im ^ 2 := by
      have h1 : ((T2 : ℝ) / 2) ^ 2 < (ρ : ℂ).im ^ 2 := by
        rw [← sq_abs (ρ : ℂ).im]; nlinarith
      linarith
    have hkern := norm_hannKernel_div_le_of_im_gt hh hρ.1.le hρ.2.le him_sq
    have hnum_le : w ^ 3 / Real.pi ≤ (wHi : ℝ) ^ 3 / 3.141592 := by
      have hpi : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      have hw3 : w ^ 3 ≤ (wHi : ℝ) ^ 3 := pow_le_pow_left₀ hw_pos.le hwHi 3
      calc w ^ 3 / Real.pi ≤ (wHi : ℝ) ^ 3 / Real.pi :=
            div_le_div_of_nonneg_right hw3 Real.pi_pos.le
        _ ≤ (wHi : ℝ) ^ 3 / 3.141592 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    have hden_ge : ((T2 : ℝ) / 2) ^ 2 * (((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1) ≤
        (ρ : ℂ).im ^ 2 * ((ρ : ℂ).im ^ 2 - w ^ 2 - 1) := by
      have hsq : ((T2 : ℝ) / 2) ^ 2 ≤ (ρ : ℂ).im ^ 2 := by
        rw [← sq_abs (ρ : ℂ).im]; nlinarith
      have hdiff1 : 0 < ((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1 := by nlinarith
      have hdiff2 : ((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1 ≤ (ρ : ℂ).im ^ 2 - w ^ 2 - 1 := by
        nlinarith
      exact mul_le_mul hsq hdiff2 hdiff1.le (sq_nonneg _)
    have hden_pos : 0 < ((T2 : ℝ) / 2) ^ 2 * (((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1) := by
      have : 0 < ((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    have hbd1 : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤
        ((wHi : ℝ) ^ 3 / 3.141592) /
          (((T2 : ℝ) / 2) ^ 2 * (((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1)) :=
      hkern.trans ((div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge).trans
        (div_le_div_of_nonneg_right hnum_le hden_pos.le))
    set denN : ℕ := 3141592 * T2 * T2 * (T2 * T2 - 4 * wHi * wHi - 4)
    have hdenN_pos : 0 < denN := by
      dsimp [denN]
      have : 0 < T2 * T2 - 4 * wHi * wHi - 4 := by omega
      positivity
    have hdenN_eq : (denN : ℝ) =
        3141592 * (T2 : ℝ) ^ 2 * ((T2 : ℝ) ^ 2 - 4 * (wHi : ℝ) ^ 2 - 4) := by
      dsimp [denN]
      have hle : 4 * wHi * wHi + 4 ≤ T2 * T2 := by omega
      have hsub1 : ((T2 * T2 - 4 * wHi * wHi - 4 : ℕ) : ℝ) =
          (T2 : ℝ) ^ 2 - 4 * (wHi : ℝ) ^ 2 - 4 := by
        rw [Nat.sub_sub, Nat.cast_sub hle]
        push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub1]
      push_cast; ring
    have hrew : ((wHi : ℝ) ^ 3 / 3.141592) /
          (((T2 : ℝ) / 2) ^ 2 * (((T2 : ℝ) / 2) ^ 2 - (wHi : ℝ) ^ 2 - 1)) =
        (16000000 * (wHi : ℝ) ^ 3) / (denN : ℝ) := by
      rw [hdenN_eq]
      have h1 : (T2 : ℝ) ^ 2 - 4 * (wHi : ℝ) ^ 2 - 4 ≠ 0 := by nlinarith
      field_simp [hT2pos.ne', h1]
      ring
    rw [hrew] at hbd1
    have hbd2 : (16000000 * (wHi : ℝ) ^ 3) / (denN : ℝ) ≤
        (((16000000 * wHi * wHi * wHi * kScale) / denN + 1 : ℕ) : ℝ) / (kScale : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hdenN_pos) hkSpos]
      have hN : 16000000 * wHi * wHi * wHi * kScale <
          ((16000000 * wHi * wHi * wHi * kScale) / denN + 1) * denN := by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hdenN_pos
      have hR : ((16000000 * wHi * wHi * wHi * kScale : ℕ) : ℝ) <
          (((16000000 * wHi * wHi * wHi * kScale) / denN + 1 : ℕ) : ℝ) * (denN : ℝ) := by
        exact_mod_cast hN
      have hw3 : (wHi : ℝ) ^ 3 = (wHi : ℝ) * (wHi : ℝ) * (wHi : ℝ) := by ring
      rw [hw3]
      push_cast at hR ⊢
      linarith
    exact hbd1.trans hbd2
  · exact hk1

private def slabWeight (La10 Lb10 wHi T2 T1 : ℕ) : ℕ :=
  let denSigma := (746 * logNatHi T1) / 100 + 1 - 10000000000
  let sLo := 1000000000000000000 / denSigma
  let uLo := (La10 * sLo) / 10
  let eUp := expNegUp uLo
  let Lfac10 := if 1000000000 ≤ uLo then La10 else Lb10
  (Lfac10 * eUp * kUp T2 wHi) / 10000000000 + 1

private lemma slabWeight_sound {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h)
    {La10 Lb10 wHi T2 T1 : ℕ}
    (hLa : 0 < La10) (hL_lo : (La10 : ℝ) / 10 ≤ Real.log x)
    (hL_hi : Real.log x ≤ (Lb10 : ℝ) / 10)
    (hwHi : 2 * Real.pi / h ≤ (wHi : ℝ))
    (hT2 : 0 < T2) (hT1_lo : 2003 ≤ T1) (hT1_hi : T1 ≤ 499999 * 65536)
    (hden_ok : 10000000000 < (746 * logNatHi T1) / 100 + 1)
    {ρ : zetaZeroSupport}
    (hγ_lo : (T2 : ℝ) / 2 < |(ρ : ℂ).im|)
    (hγ_hi : |(ρ : ℂ).im| ≤ (T1 : ℝ))
    (hγ_2000 : 2000 ≤ |(ρ : ℂ).im|) :
    Real.log x * x ^ ((ρ : ℂ).re - 1) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
      (slabWeight La10 Lb10 wHi T2 T1 : ℝ) / (kScale : ℝ) := by
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x
  set La : ℝ := (La10 : ℝ) / 10
  set Lb : ℝ := (Lb10 : ℝ) / 10
  have hLa_pos : 0 < La := by dsimp [La]; positivity
  set denSigma : ℕ := (746 * logNatHi T1) / 100 + 1 - 10000000000
  have hden_pos : 0 < denSigma := by dsimp [denSigma]; omega
  set sLo : ℕ := 1000000000000000000 / denSigma
  set uLo : ℕ := (La10 * sLo) / 10
  set s : ℝ := (sLo : ℝ) / 1000000000
  have hs_nn : 0 ≤ s := by dsimp [s]; positivity
  -- Show `s ≤ 1 - (ρ : ℂ).re`:
  have hlogT1 := logNatHi_sound (T := T1) (by omega) hT1_hi
  have hden_ub : 7.46 * Real.log (T1 : ℝ) - 10 ≤ (denSigma : ℝ) / 1000000000 := by
    have hdiv : (746 * logNatHi T1 : ℝ) / 100 ≤ (((746 * logNatHi T1) / 100 + 1 : ℕ) : ℝ) := by
      have hN : 746 * logNatHi T1 < ((746 * logNatHi T1) / 100 + 1) * 100 := by omega
      have hR : ((746 * logNatHi T1 : ℕ) : ℝ) < (((746 * logNatHi T1) / 100 + 1 : ℕ) : ℝ) * 100 :=
        by exact_mod_cast hN
      push_cast at hR ⊢; linarith
    have hcast : (denSigma : ℝ) = (((746 * logNatHi T1) / 100 + 1 : ℕ) : ℝ) - 10000000000 := by
      dsimp [denSigma]; rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast]
    linarith
  have hzf := zeroFreeRegion_rosserSchoenfeld ρ hγ_2000
  have hlog_le : Real.log |(ρ : ℂ).im| ≤ Real.log (T1 : ℝ) :=
    Real.log_le_log (by linarith) hγ_hi
  have hdenγ_pos : 0 < 7.46 * Real.log |(ρ : ℂ).im| - 10 := by
    have hl1024 : Real.log 1024 ≤ Real.log |(ρ : ℂ).im| :=
      Real.log_le_log (by norm_num) (by linarith)
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hs_le_zf : s ≤ 1 - (ρ : ℂ).re := by
    have hs1 : s ≤ 1 / ((denSigma : ℝ) / 1000000000) := by
      dsimp [s, sLo]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hN : (1000000000000000000 / denSigma) * denSigma ≤ 1000000000000000000 :=
        Nat.div_mul_le_self _ _
      have hR : (((1000000000000000000 / denSigma : ℕ) : ℝ) * (denSigma : ℝ)) ≤
          1000000000000000000 := by exact_mod_cast hN
      linarith
    have hs2 : 1 / ((denSigma : ℝ) / 1000000000) ≤ 1 / (7.46 * Real.log |(ρ : ℂ).im| - 10) :=
      one_div_le_one_div_of_le hdenγ_pos (by linarith)
    exact hs1.trans (hs2.trans hzf)
  have hxr : x ^ ((ρ : ℂ).re - 1) ≤ Real.exp (-L * s) := by
    rw [Real.rpow_def_of_pos hx0]
    refine Real.exp_le_exp.mpr ?_
    have : L * s ≤ L * (1 - (ρ : ℂ).re) := mul_le_mul_of_nonneg_left hs_le_zf (by linarith)
    linarith
  have huLo_le : (uLo : ℝ) / 1000000000 ≤ La * s := by
    dsimp [uLo, La, s]
    have hN : ((La10 * sLo) / 10) * 10 ≤ La10 * sLo := Nat.div_mul_le_self _ _
    have hR : (((La10 * sLo) / 10 : ℕ) : ℝ) * 10 ≤ (La10 : ℝ) * (sLo : ℝ) := by
      exact_mod_cast hN
    linarith
  have hexp_La : Real.exp (-La * s) ≤ (expNegUp uLo : ℝ) / 1000000000 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (expNegUp_sound uLo)
  set Lfac10 : ℕ := if 1000000000 ≤ uLo then La10 else Lb10
  have hLexp : L * Real.exp (-L * s) ≤ ((Lfac10 : ℝ) / 10) * ((expNegUp uLo : ℝ) / 1000000000) := by
    dsimp [Lfac10]
    split_ifs with hu
    · have huR : (1 : ℝ) ≤ La * s := by
        have : (1000000000 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hu
        linarith
      exact (mul_exp_neg_le_left hLa_pos hL_lo huR).trans
        (mul_le_mul_of_nonneg_left hexp_La hLa_pos.le)
    · have h1 : L * Real.exp (-L * s) ≤ Lb * Real.exp (-La * s) := by
        calc L * Real.exp (-L * s) ≤ Lb * Real.exp (-L * s) :=
              mul_le_mul_of_nonneg_right hL_hi (Real.exp_nonneg _)
          _ ≤ Lb * Real.exp (-La * s) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  have : La * s ≤ L * s := mul_le_mul_of_nonneg_right hL_lo hs_nn
                  linarith))
                (by dsimp [Lb]; positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_La (by dsimp [Lb]; positivity))
  have hker := kUp_sound hh hT2 hwHi hγ_lo
  have hprod : L * x ^ ((ρ : ℂ).re - 1) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) ≤
      (((Lfac10 : ℝ) / 10) * ((expNegUp uLo : ℝ) / 1000000000)) *
        ((kUp T2 wHi : ℝ) / (kScale : ℝ)) := by
    have h1 : L * x ^ ((ρ : ℂ).re - 1) ≤
        ((Lfac10 : ℝ) / 10) * ((expNegUp uLo : ℝ) / 1000000000) :=
      (mul_le_mul_of_nonneg_left hxr (by linarith)).trans hLexp
    exact mul_le_mul h1 hker (by positivity) (by positivity)
  have hround : (((Lfac10 : ℝ) / 10) * ((expNegUp uLo : ℝ) / 1000000000)) *
        ((kUp T2 wHi : ℝ) / (kScale : ℝ)) ≤
      (slabWeight La10 Lb10 wHi T2 T1 : ℝ) / (kScale : ℝ) := by
    unfold slabWeight
    dsimp only
    have hkS : (0 : ℝ) < (kScale : ℝ) := by dsimp [kScale]; norm_num
    rw [show (((Lfac10 : ℝ) / 10) * ((expNegUp uLo : ℝ) / 1000000000)) *
        ((kUp T2 wHi : ℝ) / (kScale : ℝ)) =
        ((Lfac10 * expNegUp uLo * kUp T2 wHi : ℕ) : ℝ) / 10000000000 / (kScale : ℝ) by
      push_cast; ring]
    refine div_le_div_of_nonneg_right ?_ hkS.le
    set N : ℕ := Lfac10 * expNegUp uLo * kUp T2 wHi
    have hN : N < (N / 10000000000 + 1) * 10000000000 := by omega
    have hR : (N : ℝ) < ((N / 10000000000 + 1 : ℕ) : ℝ) * 10000000000 := by exact_mod_cast hN
    linarith
  exact hprod.trans hround

private def t2Pt (Ts : List ℕ) (k : ℕ) : ℕ :=
  match k with
  | 0 => 4005
  | k' + 1 => 2 * Ts.getD k' 2003

private noncomputable def gridPt (Ts : List ℕ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 4005 / 2
  | k' + 1 => (Ts.getD k' 2003 : ℝ)

private lemma gridPt_eq_t2Pt (Ts : List ℕ) (k : ℕ) :
    gridPt Ts k = (t2Pt Ts k : ℝ) / 2 := by
  cases k with
  | zero => simp [gridPt, t2Pt]
  | succ k' => simp [gridPt, t2Pt]

private def checkGridGo (wHi prev : ℕ) : List ℕ → Bool
  | [] => decide (prev + 39 ≤ 499999 * 65536) && decide (2 * wHi + 2 ≤ prev) &&
          decide (10000000000 < (746 * logNatHi prev) / 100 + 1)
  | t :: tl =>
    decide (prev < t) && decide (10000000000 < (746 * logNatHi prev) / 100 + 1) &&
      checkGridGo wHi t tl

private def checkGrid (Ts : List ℕ) (wHi : ℕ) : Bool :=
  match Ts with
  | [] => false
  | t0 :: rest => decide (2003 ≤ t0) && checkGridGo wHi t0 rest

private lemma checkGridGo_spec : ∀ (rest : List ℕ) (prev : ℕ) (wHi : ℕ),
    checkGridGo wHi prev rest = true →
    (prev + 39 ≤ 499999 * 65536) ∧
    (10000000000 < (746 * logNatHi prev) / 100 + 1) ∧
    (∀ k < rest.length, (prev :: rest).getD k 2003 < (prev :: rest).getD (k + 1) 2003) ∧
    (∀ k < rest.length + 1,
      prev ≤ (prev :: rest).getD k 2003 ∧
      (prev :: rest).getD k 2003 + 39 ≤ 499999 * 65536 ∧
      10000000000 < (746 * logNatHi ((prev :: rest).getD k 2003)) / 100 + 1) ∧
    (2 * wHi + 2 ≤ (prev :: rest).getD rest.length 2003) := by
  intro rest
  induction rest with
  | nil =>
    intro prev wHi h
    simp only [checkGridGo, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.2, fun k hk ↦ by simp at hk, fun k hk ↦ ?_, by simpa using h.1.2⟩
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [h.1.1, h.2]
  | cons t tl ih =>
    intro prev wHi h
    simp only [checkGridGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht_hi, ht_den, hinc, hall, hlast⟩ := ih t wHi h.2
    have hprev_hi : prev + 39 ≤ 499999 * 65536 := by omega
    refine ⟨hprev_hi, h.1.2, ?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using h.1.1
      | succ k' => exact hinc k' (by simpa using hk)
    · intro k hk
      cases k with
      | zero => simp [hprev_hi, h.1.2]
      | succ k' =>
        have hk' := hall k' (by simpa using hk)
        simp only [List.getD_cons_succ]
        exact ⟨by omega, hk'.2.1, hk'.2.2⟩
    · simpa using hlast

private def posNegMid (Ts : List ℕ) (M : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let pn := posNegMid Ts M k
    let mk := M k
    let mk1 := M (k + 1)
    if mk1 ≤ mk then (pn.1 + zeroCountUp (Ts.getD k 2003) * (mk - mk1), pn.2)
    else (pn.1, pn.2 + 1519 * (mk1 - mk))

private lemma posNegMid_fst (Ts : List ℕ) (M : ℕ → ℕ) (n : ℕ) :
    (posNegMid Ts M n).1 = ∑ k ∈ Finset.range n,
      if M (k + 1) ≤ M k then zeroCountUp (Ts.getD k 2003) * (M k - M (k + 1)) else 0 := by
  induction n with
  | zero => simp [posNegMid]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [posNegMid]
    split_ifs <;> simp

private lemma posNegMid_snd (Ts : List ℕ) (M : ℕ → ℕ) (n : ℕ) :
    (posNegMid Ts M n).2 = ∑ k ∈ Finset.range n,
      if M (k + 1) ≤ M k then 0 else 1519 * (M (k + 1) - M k) := by
  induction n with
  | zero => simp [posNegMid]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [posNegMid]
    split_ifs <;> simp

private def checkInterval (La10 Lb10 hNum : ℕ) (Ts : List ℕ) (target100 : ℕ) : Bool :=
  if 122 ≤ La10 ∧ La10 < Lb10 ∧ 1 ≤ hNum ∧ hNum < La10 * 100000 then
    let wHi := 6283186 / hNum + 1
    if !checkGrid Ts wHi then false
    else
      let m := Ts.length
      let M : ℕ → ℕ := fun k ↦ slabWeight La10 Lb10 wHi (t2Pt Ts k) (Ts.getD k 2003)
      let Tlast := Ts.getD (m - 1) 2003
      let mainK := (Lb10 * hNum * kScale) / 20000000 + 1
      let lowK := (13 * La10 * expNegUp (La10 * 50000000) * kScale) / 10000000000 + 1
      let lhLast := logNatHi Tlast
      let tailNum := 4000000 * wHi * wHi * wHi * (5 * lhLast + 4000000000) * Lb10 * kScale
      let tailDen := 21 * 3141592 * 10000000000 * Tlast * Tlast * Tlast
      let tailK := tailNum / tailDen + 1
      let pn := posNegMid Ts M (m - 1)
      let posSum := zeroCountUp Tlast * M (m - 1) + pn.1
      let negSum := 1519 * M 0 + pn.2
      let lhs := mainK + lowK + tailK + 2 * posSum
      let rhs := (target100 * kScale) / 100 + 2 * negSum
      decide (lhs ≤ rhs)
  else false

private lemma theta_ge_of_checkInterval {La10 Lb10 hNum target100 : ℕ} {Ts : List ℕ}
    (hchk : checkInterval La10 Lb10 hNum Ts target100 = true)
    {x : ℝ} (hx : 200000 ≤ x)
    (hL_lo : (La10 : ℝ) / 10 ≤ Real.log x) (hL_hi : Real.log x ≤ (Lb10 : ℝ) / 10) :
    x * (1 - ((target100 : ℝ) / 100) / Real.log x) ≤ Chebyshev.theta x := by
  unfold checkInterval at hchk
  have hcond : 122 ≤ La10 ∧ La10 < Lb10 ∧ 1 ≤ hNum ∧ hNum < La10 * 100000 := by
    by_contra h; simp [h] at hchk
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hgrid_true : checkGrid Ts (6283186 / hNum + 1) = true := by
    cases hc : checkGrid Ts (6283186 / hNum + 1)
    · simp [hc] at hchk
    · rfl
  simp only [hgrid_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at hchk
  obtain ⟨hLa122, hLaLb, hh1, hhLa⟩ := hcond
  set wHi : ℕ := 6283186 / hNum + 1
  cases Ts with
  | nil => simp [checkGrid] at hgrid_true
  | cons t0 rest =>
    simp only [checkGrid, Bool.and_eq_true, decide_eq_true_eq] at hgrid_true
    obtain ⟨ht0_ge, hgo⟩ := hgrid_true
    obtain ⟨ht0_hi, ht0_den, hinc, hall, hlast_w⟩ := checkGridGo_spec rest t0 wHi hgo
    set Ts : List ℕ := t0 :: rest
    set m' : ℕ := rest.length
    have hm_eq : Ts.length = m' + 1 := rfl
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    set L : ℝ := Real.log x
    have hLpos : 0 < L := by
      have : (12.2 : ℝ) ≤ (La10 : ℝ) / 10 := by
        have : (122 : ℝ) ≤ (La10 : ℝ) := by exact_mod_cast hLa122
        linarith
      linarith
    set h : ℝ := (hNum : ℝ) / 1000000
    have hh0 : 0 < h := by dsimp [h]; positivity
    have hhx : Real.exp h < x := by
      rw [← Real.exp_log hx0]
      refine Real.exp_lt_exp.mpr ?_
      have h1 : (hNum : ℝ) < (La10 : ℝ) * 100000 := by exact_mod_cast hhLa
      dsimp [h]; linarith
    have hwHi_ge : 2 * Real.pi / h ≤ (wHi : ℝ) := by
      have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
      have hdiv : 2 * Real.pi / h < (6283186 : ℝ) / (hNum : ℝ) := by
        dsimp [h]
        rw [div_div_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]
        linarith
      have hN : 6283186 < (6283186 / hNum + 1) * hNum := by
        rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega : 0 < hNum)
      have hR : (6283186 : ℝ) < (wHi : ℝ) * (hNum : ℝ) := by exact_mod_cast hN
      have hdiv2 : (6283186 : ℝ) / (hNum : ℝ) ≤ (wHi : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hbase := theta_ge_of_high_zeros hx hh0 hhx
    let f : zetaZeroSupport → ℝ := fun ρ ↦
      ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
          (ρ : ℂ)).toNat : ℝ) *
        x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
    have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ ↦ by dsimp [f]; positivity
    have hf_sum : Summable f := summable_hannKernel_zero_term hx1 hh0
    set Tlast : ℕ := Ts.getD m' 2003
    have hTlast_eq : gridPt Ts (m' + 1) = (Tlast : ℝ) := rfl
    have hgrid_mono : ∀ k < m' + 1, gridPt Ts k ≤ gridPt Ts (k + 1) := by
      intro k hk
      cases k with
      | zero =>
        simp only [gridPt, Ts, List.getD_cons_zero]
        have : (2003 : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast ht0_ge
        linarith
      | succ k' =>
        simp only [gridPt]
        exact_mod_cast (hinc k' (by omega)).le
    have hT0_le_Tlast : 4005 / 2 ≤ (Tlast : ℝ) := by
      have := (hall m' (by omega)).1
      have : (2003 : ℝ) ≤ (Tlast : ℝ) := by exact_mod_cast (by omega : 2003 ≤ Tlast)
      linarith
    have hsplit := tsum_split_zetaZero_two hf_nn hf_sum hT0_le_Tlast
    -- 1. Main term bound:
    have hkS : (0 : ℝ) < (kScale : ℝ) := by dsimp [kScale]; norm_num
    set mainK : ℕ := (Lb10 * hNum * kScale) / 20000000 + 1
    have hmain : L * (h / 2) ≤ (mainK : ℝ) / (kScale : ℝ) := by
      have h1 : L * (h / 2) ≤ ((Lb10 * hNum : ℕ) : ℝ) / 20000000 := by
        calc L * (h / 2) ≤ ((Lb10 : ℝ) / 10) * (h / 2) :=
              mul_le_mul_of_nonneg_right hL_hi (by positivity)
          _ = ((Lb10 * hNum : ℕ) : ℝ) / 20000000 := by dsimp [h]; push_cast; ring
      have h2 : ((Lb10 * hNum : ℕ) : ℝ) / 20000000 ≤ (mainK : ℝ) / (kScale : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hkS]
        have hN : Lb10 * hNum * kScale < mainK * 20000000 := by
          dsimp [mainK]; omega
        have hR : ((Lb10 * hNum * kScale : ℕ) : ℝ) < (mainK : ℝ) * 20000000 := by
          exact_mod_cast hN
        push_cast at hR ⊢; linarith
      exact h1.trans h2
    -- 2. Low + (ψ - θ) + 3 bound:
    set lowK : ℕ := (13 * La10 * expNegUp (La10 * 50000000) * kScale) / 10000000000 + 1
    have hlow : L * (13 * Real.exp (-L / 2)) ≤ (lowK : ℝ) / (kScale : ℝ) := by
      have hLa_pos : (0 : ℝ) < (La10 : ℝ) / 10 := by positivity
      have hdec : L * Real.exp (-L * (1 / 2)) ≤ ((La10 : ℝ) / 10) *
          Real.exp (-((La10 : ℝ) / 10) * (1 / 2)) := by
        refine mul_exp_neg_le_left hLa_pos hL_lo ?_
        have : (122 : ℝ) ≤ (La10 : ℝ) := by exact_mod_cast hLa122
        linarith
      have hexp_u : Real.exp (-((La10 : ℝ) / 10) * (1 / 2)) ≤
          (expNegUp (La10 * 50000000) : ℝ) / 1000000000 := by
        have harg : -((La10 : ℝ) / 10) * (1 / 2) =
            -(((La10 * 50000000 : ℕ) : ℝ) / 1000000000) := by
          push_cast; ring
        rw [harg]
        exact expNegUp_sound (La10 * 50000000)
      have h1 : L * (13 * Real.exp (-L / 2)) ≤
          13 * ((La10 : ℝ) / 10) * ((expNegUp (La10 * 50000000) : ℝ) / 1000000000) := by
        have hrew : L * (13 * Real.exp (-L / 2)) = 13 * (L * Real.exp (-L * (1 / 2))) := by
          rw [show -L / 2 = -L * (1 / 2) by ring]; ring
        rw [hrew]
        have hstep := hdec.trans (mul_le_mul_of_nonneg_left hexp_u hLa_pos.le)
        have h13 := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 13)
        linarith
      have h2 : 13 * ((La10 : ℝ) / 10) * ((expNegUp (La10 * 50000000) : ℝ) / 1000000000) ≤
          (lowK : ℝ) / (kScale : ℝ) := by
        rw [show 13 * ((La10 : ℝ) / 10) * ((expNegUp (La10 * 50000000) : ℝ) / 1000000000) =
            ((13 * La10 * expNegUp (La10 * 50000000) : ℕ) : ℝ) / 10000000000 by
          push_cast; ring]
        rw [div_le_div_iff₀ (by norm_num) hkS]
        have hN : 13 * La10 * expNegUp (La10 * 50000000) * kScale < lowK * 10000000000 := by
          dsimp [lowK]; omega
        have hR : ((13 * La10 * expNegUp (La10 * 50000000) * kScale : ℕ) : ℝ) <
            (lowK : ℝ) * 10000000000 := by exact_mod_cast hN
        push_cast at hR ⊢; linarith
      exact h1.trans h2
    -- 3. Tail bound above `Tlast`:
    set lhLast : ℕ := logNatHi Tlast
    set tailNum : ℕ := 4000000 * wHi * wHi * wHi * (5 * lhLast + 4000000000) * Lb10 * kScale
    set tailDen : ℕ := 21 * 3141592 * 10000000000 * Tlast * Tlast * Tlast
    set tailK : ℕ := tailNum / tailDen + 1
    have hTlast_ge : 2003 ≤ Tlast := by
      have := (hall m' (by omega)).1; omega
    have hTlast_hi : Tlast + 39 ≤ 499999 * 65536 := (hall m' (by omega)).2.1
    have htail : L / x * (∑' ρ : zetaZeroSupport, if (Tlast : ℝ) < |(ρ : ℂ).im| then f ρ else 0) ≤
        (tailK : ℝ) / (kScale : ℝ) := by
      have hTw : 2 * (2 * Real.pi / h) + 2 ≤ (Tlast : ℝ) := by
        have : (2 * wHi + 2 : ℝ) ≤ (Tlast : ℝ) := by exact_mod_cast hlast_w
        linarith
      have hraw := high_zero_tail_le hx1 hh0 (by linarith) hTw
      have hlogL := logNatHi_sound (T := Tlast) (by omega) (by omega)
      have hpi : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      have hw3 : (2 * Real.pi / h) ^ 3 / Real.pi ≤ (wHi : ℝ) ^ 3 / 3.141592 := by
        have hw3' : (2 * Real.pi / h) ^ 3 ≤ (wHi : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hwHi_ge 3
        calc (2 * Real.pi / h) ^ 3 / Real.pi ≤ (wHi : ℝ) ^ 3 / Real.pi :=
              div_le_div_of_nonneg_right hw3' Real.pi_pos.le
          _ ≤ (wHi : ℝ) ^ 3 / 3.141592 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
      have hnum_le : L * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
            (5 * Real.log (Tlast : ℝ) + 4) / (7 * (Tlast : ℝ) ^ 3)) ≤
          ((tailNum : ℝ) / (kScale : ℝ)) / (tailDen : ℝ) := by
        have hTlast_pos : (0 : ℝ) < (Tlast : ℝ) := by positivity
        have h1 : L * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
              (5 * Real.log (Tlast : ℝ) + 4) / (7 * (Tlast : ℝ) ^ 3)) ≤
            ((Lb10 : ℝ) / 10) * ((4 / 3 : ℝ) * ((wHi : ℝ) ^ 3 / 3.141592) *
              (5 * ((lhLast : ℝ) / 1000000000) + 4) / (7 * (Tlast : ℝ) ^ 3)) := by
          gcongr
        have h2 : ((Lb10 : ℝ) / 10) * ((4 / 3 : ℝ) * ((wHi : ℝ) ^ 3 / 3.141592) *
              (5 * ((lhLast : ℝ) / 1000000000) + 4) / (7 * (Tlast : ℝ) ^ 3)) =
            ((tailNum : ℝ) / (kScale : ℝ)) / (tailDen : ℝ) := by
          dsimp [tailNum, tailDen]
          push_cast
          field_simp [hTlast_pos.ne', hkS.ne']
          ring
        linarith
      have hden_pos : 0 < tailDen := by dsimp [tailDen]; positivity
      have hround : ((tailNum : ℝ) / (kScale : ℝ)) / (tailDen : ℝ) ≤
          (tailK : ℝ) / (kScale : ℝ) := by
        rw [div_right_comm]
        refine div_le_div_of_nonneg_right ?_ hkS.le
        have hN : tailNum < tailK * tailDen := by
          dsimp [tailK]
          rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hden_pos
        have hR : (tailNum : ℝ) < (tailK : ℝ) * (tailDen : ℝ) := by exact_mod_cast hN
        rw [div_le_iff₀ (by exact_mod_cast hden_pos)]
        linarith
      have hstep1 : L / x * (∑' ρ : zetaZeroSupport,
            if (Tlast : ℝ) < |(ρ : ℂ).im| then f ρ else 0) ≤
          L * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
            (5 * Real.log (Tlast : ℝ) + 4) / (7 * (Tlast : ℝ) ^ 3)) := by
        have := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ L / x)
        have hcancel : L / x * (x * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
              (5 * Real.log (Tlast : ℝ) + 4) / (7 * (Tlast : ℝ) ^ 3))) =
            L * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
              (5 * Real.log (Tlast : ℝ) + 4) / (7 * (Tlast : ℝ) ^ 3)) := by
          field_simp [hx0.ne']
        linarith
      exact hstep1.trans (hnum_le.trans hround)
    -- 4. Band sum via telescoping:
    let M : ℕ → ℕ := fun k ↦ slabWeight La10 Lb10 wHi (t2Pt Ts k) (Ts.getD k 2003)
    set posMid : ℕ := ∑ k ∈ Finset.range m',
      if M (k + 1) ≤ M k then zeroCountUp (Ts.getD k 2003) * (M k - M (k + 1)) else 0
    set negMid : ℕ := ∑ k ∈ Finset.range m',
      if M (k + 1) ≤ M k then 0 else 1519 * (M (k + 1) - M k)
    set posSum : ℕ := zeroCountUp Tlast * M m' + posMid
    set negSum : ℕ := 1519 * M 0 + negMid
    have hband :
        L / x * (∑ ρ ∈ zetaZeroFinsetAbs (Tlast : ℝ) \ zetaZeroFinsetAbs (4005 / 2), f ρ) ≤
        2 * ((posSum : ℝ) - (negSum : ℝ)) / (kScale : ℝ) := by
      rw [Finset.mul_sum]
      have hrew_sum : (∑ ρ ∈ zetaZeroFinsetAbs (Tlast : ℝ) \ zetaZeroFinsetAbs (4005 / 2),
            L / x * f ρ) =
          ∑ ρ ∈ zetaZeroFinsetAbs (gridPt Ts (m' + 1)) \ zetaZeroFinsetAbs (gridPt Ts 0),
            ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
                (ρ : ℂ)).toNat : ℝ) *
              (L * x ^ ((ρ : ℂ).re - 1) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := by
        refine Finset.sum_congr (by rw [hTlast_eq]; rfl) fun ρ _ ↦ ?_
        dsimp [f]
        have hxsub : x ^ ((ρ : ℂ).re - 1) = x ^ (ρ : ℂ).re / x := by
          rw [Real.rpow_sub hx0, Real.rpow_one]
        rw [hxsub]; field_simp [hx0.ne']
      rw [hrew_sum, sum_finset_sdiff_chain (gridPt Ts) hgrid_mono]
      let a : ℕ → ℝ := fun k ↦ (zetaZeroCountPos (gridPt Ts k) : ℝ)
      let wM : ℕ → ℝ := fun k ↦ (M k : ℝ) / (kScale : ℝ)
      have hshells : (∑ k ∈ Finset.range (m' + 1),
            ∑ ρ ∈ zetaZeroFinsetAbs (gridPt Ts (k + 1)) \ zetaZeroFinsetAbs (gridPt Ts k),
              ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ
                  (ρ : ℂ)).toNat : ℝ) *
                (L * x ^ ((ρ : ℂ).re - 1) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖))) ≤
          2 * ∑ k ∈ Finset.range (m' + 1), (a (k + 1) - a k) * wM k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < m' + 1 := Finset.mem_range.mp hk
        have hk_spec := hall k hk_lt
        have hT2_pos : 0 < t2Pt Ts k := by
          cases k with
          | zero => simp [t2Pt]
          | succ k' =>
            simp only [t2Pt]
            have := (hall k' (by omega)).1
            omega
        have hT1_lo : 2003 ≤ Ts.getD k 2003 := by omega
        have hle := sum_shell_le (f := fun ρ ↦
            L * x ^ ((ρ : ℂ).re - 1) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖))
          (hgrid_mono k hk_lt) (C := wM k) fun ρ hgt hle' ↦ by
            have hγ_lo : (t2Pt Ts k : ℝ) / 2 < |(ρ : ℂ).im| := by
              rwa [← gridPt_eq_t2Pt]
            have hγ_2000 : 2000 ≤ |(ρ : ℂ).im| := by
              have hgrid_ge : 2000 ≤ gridPt Ts k := by
                cases k with
                | zero => simp [gridPt]; norm_num
                | succ k' =>
                  simp only [gridPt]
                  have := (hall k' (by omega)).1
                  exact_mod_cast (by omega : 2000 ≤ Ts.getD k' 2003)
              linarith
            exact slabWeight_sound hx1 hh0 (by omega) hL_lo hL_hi hwHi_ge hT2_pos hT1_lo
              (by omega) hk_spec.2.2 hγ_lo hle' hγ_2000
        calc _ ≤ 2 * (a (k + 1) - a k) * wM k := hle
          _ = 2 * ((a (k + 1) - a k) * wM k) := by ring
      rw [sum_telescoping_diff a wM] at hshells
      have ha0 : a 0 = 1519 := by
        dsimp [a, gridPt]; rw [zetaZeroCountPos_top]; norm_num
      have ha_last : a (m' + 1) ≤ (zeroCountUp Tlast : ℝ) := by
        dsimp [a]; rw [hTlast_eq]
        exact zeroCountUp_sound (by omega) hTlast_hi
      have hmid_le : (∑ k ∈ Finset.range m', a (k + 1) * (wM k - wM (k + 1))) ≤
          ((posMid : ℝ) - (negMid : ℝ)) / (kScale : ℝ) := by
        have hrew_pn : ((posMid : ℝ) - (negMid : ℝ)) / (kScale : ℝ) =
            ∑ k ∈ Finset.range m',
              ((if M (k + 1) ≤ M k then
                  (zeroCountUp (Ts.getD k 2003) : ℝ) * ((M k - M (k + 1) : ℕ) : ℝ)
                else 0) -
               (if M (k + 1) ≤ M k then 0
                else (1519 : ℝ) * ((M (k + 1) - M k : ℕ) : ℝ))) / (kScale : ℝ) := by
          dsimp [posMid, negMid]
          rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> push_cast <;> ring
        rw [hrew_pn]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < m' := Finset.mem_range.mp hk
        have hk_spec := hall k (by omega)
        split_ifs with hM
        · have hdiff_eq : wM k - wM (k + 1) = (((M k - M (k + 1) : ℕ) : ℝ)) / (kScale : ℝ) := by
            dsimp [wM]; rw [Nat.cast_sub hM]; ring
          have hak : a (k + 1) ≤ (zeroCountUp (Ts.getD k 2003) : ℝ) := by
            dsimp [a, gridPt]
            exact zeroCountUp_sound (by omega) hk_spec.2.1
          rw [hdiff_eq, sub_zero, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hak (Nat.cast_nonneg _)) hkS.le
        · have hM' : M k ≤ M (k + 1) := by omega
          have hdiff_eq : wM k - wM (k + 1) =
              -(((M (k + 1) - M k : ℕ) : ℝ)) / (kScale : ℝ) := by
            dsimp [wM]; rw [Nat.cast_sub hM']; ring
          have hak_ge : (1519 : ℝ) ≤ a (k + 1) := by
            have hmono : 4005 / 2 ≤ gridPt Ts (k + 1) := by
              simp only [gridPt]
              have : (2003 : ℝ) ≤ (Ts.getD k 2003 : ℝ) := by
                exact_mod_cast (by omega : 2003 ≤ Ts.getD k 2003)
              linarith
            have := zetaZeroCountPos_mono hmono
            rw [zetaZeroCountPos_top] at this
            dsimp [a]
            exact_mod_cast this
          rw [hdiff_eq, zero_sub]
          have hneg_le : a (k + 1) * (-((M (k + 1) - M k : ℕ) : ℝ)) ≤
              1519 * (-((M (k + 1) - M k : ℕ) : ℝ)) := by
            have hpos := mul_le_mul_of_nonneg_right hak_ge
              (Nat.cast_nonneg (α := ℝ) (M (k + 1) - M k))
            linarith
          rw [show a (k + 1) * (-((M (k + 1) - M k : ℕ) : ℝ) / (kScale : ℝ)) =
              (a (k + 1) * (-((M (k + 1) - M k : ℕ) : ℝ))) / (kScale : ℝ) by ring,
            show -(1519 * ((M (k + 1) - M k : ℕ) : ℝ)) / (kScale : ℝ) =
              (1519 * (-((M (k + 1) - M k : ℕ) : ℝ))) / (kScale : ℝ) by ring]
          exact div_le_div_of_nonneg_right hneg_le hkS.le
      have htop_le : a (m' + 1) * wM m' ≤
          (zeroCountUp Tlast : ℝ) * (M m' : ℝ) / (kScale : ℝ) := by
        dsimp [wM]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha_last (Nat.cast_nonneg _)) hkS.le
      have hcast_pn : 2 * ((posSum : ℝ) - (negSum : ℝ)) / (kScale : ℝ) =
          2 * ((zeroCountUp Tlast : ℝ) * (M m' : ℝ) / (kScale : ℝ) -
            1519 * wM 0 + ((posMid : ℝ) - (negMid : ℝ)) / (kScale : ℝ)) := by
        dsimp [posSum, negSum, wM]; push_cast; ring
      rw [ha0] at hshells
      rw [hcast_pn]
      linarith
    -- 5. Combine everything using the verified `lhs ≤ rhs`:
    have hposMid_eq : (posNegMid Ts M m').1 = posMid := posNegMid_fst Ts M m'
    have hnegMid_eq : (posNegMid Ts M m').2 = negMid := posNegMid_snd Ts M m'
    have hchk_eq : mainK + lowK + tailK + 2 * posSum ≤
        (target100 * kScale) / 100 + 2 * negSum := by
      have h1 : mainK + lowK + tailK +
          2 * (zeroCountUp Tlast * M m' + (posNegMid Ts M m').1) ≤
          (target100 * kScale) / 100 + 2 * (1519 * M 0 + (posNegMid Ts M m').2) := by
        simpa only [hm_eq, Nat.add_sub_cancel] using hchk
      rwa [hposMid_eq, hnegMid_eq] at h1
    have hchkR : (mainK : ℝ) + (lowK : ℝ) + (tailK : ℝ) + 2 * (posSum : ℝ) ≤
        ((target100 : ℝ) / 100) * (kScale : ℝ) + 2 * (negSum : ℝ) := by
      have hR : ((mainK + lowK + tailK + 2 * posSum : ℕ) : ℝ) ≤
          (((target100 * kScale) / 100 + 2 * negSum : ℕ) : ℝ) := by exact_mod_cast hchk_eq
      have hdiv100 : (((target100 * kScale) / 100 : ℕ) : ℝ) ≤
          ((target100 : ℝ) / 100) * (kScale : ℝ) := by
        have hN : ((target100 * kScale) / 100) * 100 ≤ target100 * kScale :=
          Nat.div_mul_le_self _ _
        have hR' : (((target100 * kScale) / 100 : ℕ) : ℝ) * 100 ≤
            (target100 : ℝ) * (kScale : ℝ) := by exact_mod_cast hN
        linarith
      push_cast at hR
      linarith
    have htot_L : L * (h / 2 + 13 * Real.exp (-L / 2)) +
        L / x * (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0) ≤
        (target100 : ℝ) / 100 := by
      have hhi : L / x * (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0) ≤
          2 * ((posSum : ℝ) - (negSum : ℝ)) / (kScale : ℝ) + (tailK : ℝ) / (kScale : ℝ) := by
        rw [hsplit, mul_add]
        linarith
      have hcomb : (mainK : ℝ) / (kScale : ℝ) + (lowK : ℝ) / (kScale : ℝ) +
          (tailK : ℝ) / (kScale : ℝ) + 2 * ((posSum : ℝ) - (negSum : ℝ)) / (kScale : ℝ) ≤
          (target100 : ℝ) / 100 := by
        rw [show (mainK : ℝ) / (kScale : ℝ) + (lowK : ℝ) / (kScale : ℝ) +
            (tailK : ℝ) / (kScale : ℝ) + 2 * ((posSum : ℝ) - (negSum : ℝ)) / (kScale : ℝ) =
            ((mainK : ℝ) + (lowK : ℝ) + (tailK : ℝ) + 2 * (posSum : ℝ) - 2 * (negSum : ℝ)) /
              (kScale : ℝ) by ring,
          div_le_iff₀ hkS]
        linarith
      linarith
    have hmul_xL := mul_le_mul_of_nonneg_left htot_L (by positivity : 0 ≤ x / L)
    have hsimp_lhs : x / L * (L * (h / 2 + 13 * Real.exp (-L / 2)) +
          L / x * (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0)) =
        x * (h / 2 + 13 * Real.exp (-L / 2)) +
          (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0) := by
      field_simp [hLpos.ne', hx0.ne']
    have hsimp_rhs : x / L * ((target100 : ℝ) / 100) = x * (((target100 : ℝ) / 100) / L) := by
      ring
    rw [hsimp_lhs, hsimp_rhs] at hmul_xL
    linarith


/-! ### Interval Cover Checker and Verified 16-Interval Tables -/

private def checkCover (cur endPt target100 : ℕ) : List (ℕ × ℕ × ℕ × List ℕ) → Bool
  | [] => false
  | [(La10, Lb10, hNum, Ts)] =>
    decide (La10 = cur) && decide (Lb10 = endPt) &&
      checkInterval La10 Lb10 hNum Ts target100
  | (La10, Lb10, hNum, Ts) :: rest =>
    decide (La10 = cur) && checkInterval La10 Lb10 hNum Ts target100 &&
      checkCover Lb10 endPt target100 rest

private lemma theta_ge_of_checkCover :
    ∀ (entries : List (ℕ × ℕ × ℕ × List ℕ)) (cur endPt target100 : ℕ),
      checkCover cur endPt target100 entries = true →
      ∀ {x : ℝ}, 200000 ≤ x →
        (cur : ℝ) / 10 ≤ Real.log x →
        Real.log x ≤ (endPt : ℝ) / 10 →
        x * (1 - ((target100 : ℝ) / 100) / Real.log x) ≤ Chebyshev.theta x := by
  intro entries
  induction entries with
  | nil =>
    intro cur endPt target100 hchk
    simp [checkCover] at hchk
  | cons entry rest ih =>
    rcases entry with ⟨La10, Lb10, hNum, Ts⟩
    cases rest with
    | nil =>
      intro cur endPt target100 hchk x hx hlo hhi
      simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨rfl, rfl⟩, hint⟩
      exact theta_ge_of_checkInterval hint hx hlo hhi
    | cons next tail =>
      intro cur endPt target100 hchk x hx hlo hhi
      simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨rfl, hint⟩, hrest⟩
      by_cases hmid : Real.log x ≤ (Lb10 : ℝ) / 10
      · exact theta_ge_of_checkInterval hint hx hlo hmid
      · exact ih Lb10 endPt target100 hrest hx (le_of_not_ge hmid) hhi

private def coverSmall : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (122, 427, 15222,
      [2554, 3256, 4152, 5295, 6752, 8610, 10979, 14001, 17853, 22766, 29031, 37020]),
    (427, 854, 13466,
      [2636, 3469, 4566, 6011, 7911, 10413, 13707, 18041, 23747, 31256, 41141, 54152]),
    (854, 1200, 10417,
      [2722, 3701, 5032, 6841, 9301, 12645, 17192, 23373, 31777, 43202, 58734, 79852]) ]

private def coverLarge : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (1200, 1620, 8951,
      [2655, 3521, 4669, 6191, 8210, 10887, 14436, 19143, 25384, 33660, 44634, 59186,
       78483, 104071]),
    (1620, 1912, 7584,
      [2699, 3639, 4905, 6613, 8914, 12016, 16198, 21836, 29435, 39679, 53489, 72104,
       97199, 131026]),
    (1912, 2141, 6773,
      [2730, 3721, 5073, 6916, 9428, 12853, 17521, 23886, 32562, 44389, 60513, 82494,
       112458, 153307]),
    (2141, 2312, 6272,
      [2751, 3779, 5190, 7130, 9794, 13454, 18481, 25386, 34872, 47903, 65802, 90389,
       124164, 170558]),
    (2312, 2497, 5807,
      [2772, 3837, 5311, 7351, 10175, 14084, 19495, 26984, 37351, 51701, 71563, 99056,
       137111, 189786]),
    (2497, 2697, 5562,
      [2786, 3876, 5393, 7504, 10440, 14525, 20209, 28117, 39120, 54428, 75727, 105359,
       146588, 203950]),
    (2697, 2913, 5149,
      [2807, 3936, 5518, 7736, 10846, 15206, 21319, 29888, 41902, 58746, 82361, 115468,
       161883, 226956]),
    (2913, 3146, 4768,
      [2829, 3996, 5646, 7975, 11267, 15916, 22485, 31764, 44872, 63390, 89550, 126506,
       178713, 252464]),
    (3146, 3398, 4414,
      [2851, 4058, 5776, 8222, 11705, 16662, 23718, 33762, 48060, 68414, 97387, 138631,
       197341, 280915]),
    (3398, 3806, 4204,
      [2869, 4111, 5890, 8438, 12090, 17322, 24817, 35557, 50944, 72990, 104576, 149831,
       214670, 307568]),
    (3806, 4491, 2783,
      [2970, 4404, 6530, 9684, 14360, 21295, 31579, 46829, 69444, 102981, 152712, 226461,
       335824, 498000]),
    (4491, 7635, 1637,
      [3129, 4889, 7640, 11937, 18652, 29145, 45540, 71159, 111189, 173737, 271472, 424186,
       662809, 1035667]),
    (7635, 20000, 175,
      [3773, 7110, 13398, 25247, 47574, 89646, 168924, 318310, 599805, 1130238, 2129754,
       4013185, 7562213, 14249795]) ]

private lemma coverSmall_ok : checkCover 122 1200 85 coverSmall = true := by decide

private lemma coverLarge_ok : checkCover 1200 20000 95 coverLarge = true := by decide

/-! ### Public Explicit $\theta(x)$ Lower Bounds -/

/-- Certified lower bound $\log 200000 \ge 12.2$. -/
public theorem log_200000_ge : (122 : ℝ) / 10 ≤ Real.log 200000 := by
  have h := (abs_le.mp (logFix_sound (a := 200000000000000) (by norm_num) (by norm_num))).2
  have hval : 12206000000 ≤ logFix 200000000000000 := by decide
  have hvalR : (12206000000 : ℝ) ≤ (logFix 200000000000000 : ℝ) := by exact_mod_cast hval
  have harg : ((200000000000000 : ℕ) : ℝ) / 1000000000 = 200000 := by norm_num
  rw [harg] at h
  linarith

/-- Explicit lower bound $\theta(x) \ge x (1 - 17 / (20 \log x))$ for $x \ge 200000$ with
$\log x \le 120$. -/
public theorem theta_ge_of_ge_200000_le {x : ℝ} (hx0 : 200000 ≤ x) (hx1 : Real.log x ≤ 120) :
    x * (1 - 17 / 20 / Real.log x) ≤ Chebyshev.theta x := by
  have hlo : ((122 : ℕ) : ℝ) / 10 ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num) hx0
    have h2 := log_200000_ge
    push_cast; linarith
  have hhi : Real.log x ≤ ((1200 : ℕ) : ℝ) / 10 := by push_cast; linarith
  have hres := theta_ge_of_checkCover coverSmall 122 1200 85 coverSmall_ok hx0 hlo hhi
  have heq : (((85 : ℕ) : ℝ) / 100) = (17 / 20 : ℝ) := by norm_num
  rwa [heq] at hres

/-- Explicit lower bound $\theta(x) \ge x (1 - 19 / (20 \log x))$ for all $x \ge 200000$. -/
public theorem theta_ge_of_ge_200000 {x : ℝ} (hx0 : 200000 ≤ x) :
    x * (1 - 19 / 20 / Real.log x) ≤ Chebyshev.theta x := by
  by_cases h120 : Real.log x ≤ 120
  · have h85 := theta_ge_of_ge_200000_le hx0 h120
    have hx_nn : 0 ≤ x := by linarith
    have hlog_pos : 0 < Real.log x := by
      have h1 := Real.log_le_log (by norm_num) hx0
      linarith [log_200000_ge]
    have hcmp : x * (1 - 19 / 20 / Real.log x) ≤ x * (1 - 17 / 20 / Real.log x) := by
      refine mul_le_mul_of_nonneg_left ?_ hx_nn
      have : 17 / 20 / Real.log x ≤ 19 / 20 / Real.log x :=
        div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
      linarith
    exact hcmp.trans h85
  · by_cases h2000 : Real.log x ≤ 2000
    · have hlo : ((1200 : ℕ) : ℝ) / 10 ≤ Real.log x := by
        push_cast; linarith [not_le.mp h120]
      have hhi : Real.log x ≤ ((20000 : ℕ) : ℝ) / 10 := by push_cast; linarith
      have hres := theta_ge_of_checkCover coverLarge 1200 20000 95 coverLarge_ok hx0 hlo hhi
      have heq : (((95 : ℕ) : ℝ) / 100) = (19 / 20 : ℝ) := by norm_num
      rwa [heq] at hres
    · exact theta_ge_of_log_ge_2000 hx0 (le_of_not_ge h2000)

end Nat.ExplicitPrimeAbundancy
