module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.VinogradovMeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vinogradov Exponential Sum Bound for `n^{-it}`

Establishes the discrete-grid Vinogradov exponential sum bound for `∑_{N < n ≤ M} n^{-it}`
(`N < M ≤ 2 N`) in the small-to-medium range `exp((log t)^(4/5)) ≤ N ≤ t^(3/5)`:
* `RiemannZeta.exists_norm_sum_cpow_neg_I_le_vinogradov`.
-/

@[expose] public section

open Complex Real Filter Finset
open scoped Topology ComplexConjugate

namespace RiemannZeta

private lemma norm_exp_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp (I * (x : ℂ)) - 1‖ ^ 2 ≤ x ^ 2 := by
    have he : Complex.exp (I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
      rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
      one_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
      simpa only [sq_abs] using h2
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  have h1 : ‖Complex.exp (I * (x : ℂ)) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    simpa only [sq_abs] using hsq
  nlinarith [norm_nonneg (Complex.exp (I * (x : ℂ)) - 1), abs_nonneg x]

private lemma norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp (I * (x : ℂ)) - Complex.exp (I * (y : ℂ))‖ ≤ |x - y| := by
  have h1 : Complex.exp (I * (x : ℂ)) - Complex.exp (I * (y : ℂ)) =
      Complex.exp (I * (y : ℂ)) * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_sub_one_le (x - y)

private lemma norm_sum_cpow_neg_I_eq_pos {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n) (t : ℝ) :
    ‖∑ n ∈ S, (n : ℂ) ^ (-(I * (t : ℂ)))‖ =
      ‖∑ n ∈ S, Complex.exp (I * ((t * Real.log n : ℝ) : ℂ))‖ := by
  rw [← Complex.norm_conj, map_sum]
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hS n hn; omega)
  have hcpow :
      (n : ℂ) ^ (-(I * (t : ℂ))) = Complex.exp (-(I * ((t * Real.log n : ℝ) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [hcpow, ← Complex.exp_conj]
  congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma log_one_add_taylor_error {u : ℝ} (hu : 0 ≤ u) (K : ℕ) :
    |Real.log (1 + u) - ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * u ^ (j + 1) / (j + 1)| ≤
      u ^ (K + 1) / (K + 1) := by
  have hc1 : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Set.uIcc 0 u) := fun x hx ↦ by
    rw [Set.uIcc_of_le hu] at hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    exact ((continuous_const.add continuous_id).continuousAt.inv₀ h1x).continuousWithinAt
  have hlog : Real.log (1 + u) = ∫ x in (0 : ℝ)..u, (1 + x)⁻¹ := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + x)⁻¹ x := by
      intro x hx; rw [Set.uIcc_of_le hu] at hx
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      simpa using h1.log (by linarith [hx.1])
    simpa [Real.log_one] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc1.intervalIntegrable).symm
  have hsum : ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * u ^ (j + 1) / (j + 1) =
      ∫ x in (0 : ℝ)..u, ∑ j ∈ Finset.range K, (-x) ^ j := by
    induction K with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 u)
        (Continuous.intervalIntegrable (by fun_prop) 0 u), ← ih]
      congr 1
      have hfn : (fun x : ℝ ↦ (-x) ^ m) = fun x : ℝ ↦ (-1 : ℝ) ^ m * x ^ m :=
        funext fun x ↦ by rw [← neg_one_mul, mul_pow]
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero m), sub_zero]
      ring
  have hc2 : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range K, (-x) ^ j) := by fun_prop
  rw [hlog, hsum,
    ← intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.intervalIntegrable 0 u)]
  have hrem : ∀ x ∈ Set.Icc (0 : ℝ) u,
      (1 + x)⁻¹ - ∑ j ∈ Finset.range K, (-x) ^ j = (-x) ^ K / (1 + x) := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hg := geom_sum_mul (-x) K
    have hmul : (∑ j ∈ Finset.range K, (-x) ^ j) * (1 + x) = 1 - (-x) ^ K := by
      have : -x - 1 = -(1 + x) := by ring
      linarith
    field_simp [h1x]; linarith
  calc |∫ x in (0 : ℝ)..u, ((1 + x)⁻¹ - ∑ j ∈ Finset.range K, (-x) ^ j)|
      ≤ ∫ x in (0 : ℝ)..u, |(1 + x)⁻¹ - ∑ j ∈ Finset.range K, (-x) ^ j| :=
        intervalIntegral.abs_integral_le_integral_abs hu
    _ ≤ ∫ x in (0 : ℝ)..u, x ^ K := by
        refine intervalIntegral.integral_mono_on hu
          (hc1.sub hc2.continuousOn).abs.intervalIntegrable
          (Continuous.intervalIntegrable (by fun_prop) 0 u) fun x hx ↦ ?_
        rw [hrem x hx, abs_div, abs_pow, abs_neg, abs_of_nonneg hx.1,
          abs_of_pos (by linarith [hx.1])]
        exact div_le_self (pow_nonneg hx.1 K) (by linarith [hx.1])
    _ = u ^ (K + 1) / (K + 1) := by
        rw [integral_pow, zero_pow (Nat.succ_ne_zero K), sub_zero]

private noncomputable def weylSum (K m : ℕ) (γ : Fin K → ℝ) : ℂ :=
  ∑ y ∈ Finset.range m,
    Complex.exp (2 * π * I * ((∑ l : Fin K, γ l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ))

private lemma norm_weylSum_perturbation_pow_le {K Y s : ℕ}
    (hK : 1 ≤ K) (hY : 1 ≤ Y) (hs : 1 ≤ s) (α β : Fin K → ℝ)
    (hclose : ∀ l : Fin K,
      |α l - β l| ≤ 1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))) :
    ‖weylSum K Y α‖ ^ (2 * s) ≤
      (2 : ℝ) ^ (2 * s) *
        (‖weylSum K Y β‖ ^ (2 * s) +
          (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖ ^ (2 * s)) := by
  let g : ℕ → ℂ := fun y ↦ Complex.exp
    (2 * π * I * ((∑ l : Fin K, (α l - β l) * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ))
  let h : ℕ → ℂ := fun y ↦
    Complex.exp (2 * π * I * ((∑ l : Fin K, β l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ))
  have hsplit : weylSum K Y α = ∑ y ∈ Finset.range Y, g y * h y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [g, h, ← Complex.exp_add]; congr 1
    rw [← mul_add, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun l _ ↦ by ring
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ y ∈ Finset.range M, g y * h y =
        g (M - 1) * weylSum K M β -
          ∑ m ∈ Finset.Icc 1 (M - 1), (g m - g (m - 1)) * weylSum K m β := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base => simp [weylSum, h]
    | succ k hk ih =>
      rw [Finset.sum_range_succ, ih, show k + 1 - 1 = k by omega]
      have hIcc : ∑ m ∈ Finset.Icc 1 k, (g m - g (m - 1)) * weylSum K m β =
          ∑ m ∈ Finset.Icc 1 (k - 1), (g m - g (m - 1)) * weylSum K m β +
            (g k - g (k - 1)) * weylSum K k β := by
        have hk' : k = k - 1 + 1 := by omega
        conv_lhs => rw [hk']
        rw [Finset.sum_Icc_succ_top (by omega), ← hk']
      have hW : weylSum K (k + 1) β = weylSum K k β + h k := Finset.sum_range_succ _ k
      rw [hIcc, hW]; ring
  have hgnorm : ∀ y, ‖g y‖ = 1 := fun y ↦ by
    have h1 : g y = Complex.exp (((2 * π *
        ∑ l : Fin K, (α l - β l) * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ) * I) := by
      dsimp only [g]; congr 1; push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  have hgdiff : ∀ m ∈ Icc 1 (Y - 1), ‖g m - g (m - 1)‖ ≤ 1 / (Y : ℝ) := by
    intro m hm; rcases mem_Icc.mp hm with ⟨hm1, hmY⟩
    have hdiff_eq : ∀ y : ℕ, g y = Complex.exp
        (I * ((2 * π * ∑ l : Fin K, (α l - β l) * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ)) :=
      fun y ↦ by dsimp only [g]; congr 1; push_cast; ring
    rw [hdiff_eq m, hdiff_eq (m - 1)]
    refine (norm_exp_I_sub_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      ← Finset.sum_sub_distrib]
    have hpow_diff : ∀ l : Fin K,
        |(m : ℝ) ^ ((l : ℕ) + 1) - ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1)| ≤
          (((l : ℕ) + 1 : ℕ) : ℝ) * (Y : ℝ) ^ (l : ℕ) := fun l ↦ by
      have hm_sub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      have hgeom := geom_sum₂_mul (m : ℝ) ((m - 1 : ℕ) : ℝ) ((l : ℕ) + 1)
      rw [hm_sub, mul_one] at hgeom
      rw [← hgeom, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      calc ∑ i ∈ Finset.range ((l : ℕ) + 1),
              (m : ℝ) ^ i * ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1 - 1 - i)
          ≤ ∑ _i ∈ Finset.range ((l : ℕ) + 1), (Y : ℝ) ^ (l : ℕ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ (l : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hm_le : (m : ℝ) ≤ Y := by exact_mod_cast (by omega : m ≤ Y)
            have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ Y := by exact_mod_cast (by omega : m - 1 ≤ Y)
            calc (m : ℝ) ^ i * ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1 - 1 - i)
                ≤ (Y : ℝ) ^ i * (Y : ℝ) ^ ((l : ℕ) - i) := by
                  rw [Nat.add_sub_cancel]; gcongr
              _ = (Y : ℝ) ^ (l : ℕ) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
        _ = (((l : ℕ) + 1 : ℕ) : ℝ) * (Y : ℝ) ^ (l : ℕ) := by simp
    have hsum_le : |∑ l : Fin K, ((α l - β l) * (m : ℝ) ^ ((l : ℕ) + 1) -
        (α l - β l) * ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1))| ≤ 1 / (8 * (Y : ℝ)) := by
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
      calc _ ≤ ∑ l : Fin K, |(α l - β l) * ((m : ℝ) ^ ((l : ℕ) + 1) -
              ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
            rw [mul_sub]
        _ ≤ ∑ _l : Fin K, 1 / (8 * (K : ℝ) * (Y : ℝ)) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_; rw [abs_mul]
            have hlK : (((l : ℕ) + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast l.isLt
            calc |α l - β l| *
                    |(m : ℝ) ^ ((l : ℕ) + 1) - ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1)|
                ≤ (1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))) *
                    ((((l : ℕ) + 1 : ℕ) : ℝ) * (Y : ℝ) ^ (l : ℕ)) :=
                  mul_le_mul (hclose l) (hpow_diff l) (abs_nonneg _) (by positivity)
              _ ≤ (1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))) *
                    ((K : ℝ) * (Y : ℝ) ^ (l : ℕ)) := by gcongr
              _ = 1 / (8 * (K : ℝ) * (Y : ℝ)) := by
                  rw [pow_succ (Y : ℝ) (l : ℕ)]
                  field_simp [hKpos.ne', hYpos.ne', (pow_pos hYpos _).ne']
        _ = 1 / (8 * (Y : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hKpos.ne', hYpos.ne']
    calc 2 * π * |∑ l : Fin K, ((α l - β l) * (m : ℝ) ^ ((l : ℕ) + 1) -
            (α l - β l) * ((m - 1 : ℕ) : ℝ) ^ ((l : ℕ) + 1))|
        ≤ 2 * π * (1 / (8 * (Y : ℝ))) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 1 / (Y : ℝ) := by
          have : 2 * π / 8 ≤ 1 := by linarith [Real.pi_lt_d2]
          calc 2 * π * (1 / (8 * (Y : ℝ))) = (2 * π / 8) * (1 / (Y : ℝ)) := by ring
            _ ≤ 1 * (1 / (Y : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
            _ = 1 / (Y : ℝ) := one_mul _
  have hnorm1 : ‖weylSum K Y α‖ ≤
      ‖weylSum K Y β‖ + (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖ := by
    rw [hsplit, habel Y hY]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hgnorm, one_mul]
    · calc _ ≤ ∑ m ∈ Icc 1 (Y - 1), ‖(g m - g (m - 1)) * weylSum K m β‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 (Y - 1), (1 / (Y : ℝ)) * ‖weylSum K m β‖ :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hgdiff m hm) (norm_nonneg _)
        _ = (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖ :=
            (Finset.mul_sum _ _ _).symm
  have h2s_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * (a ^ (2 * s) + b ^ (2 * s)) := by
    intro a b ha hb
    have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    calc (a + b) ^ (2 * s) ≤ (2 * max a b) ^ (2 * s) :=
          pow_le_pow_left₀ (by linarith) hm (2 * s)
      _ = (2 : ℝ) ^ (2 * s) * (max a b) ^ (2 * s) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (2 * s) * (a ^ (2 * s) + b ^ (2 * s)) := by
          gcongr; rcases max_choice a b with h | h <;> rw [h]
          · linarith [pow_nonneg hb (2 * s)]
          · linarith [pow_nonneg ha (2 * s)]
  have hjensen : ((1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖) ^ (2 * s) ≤
      (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖ ^ (2 * s) := by
    set J := Icc 1 (Y - 1)
    have hcard : (J.card : ℝ) ≤ Y := by
      simp only [J, Nat.card_Icc]; exact_mod_cast (by omega : Y - 1 + 1 - 1 ≤ Y)
    have hp := pow_sum_le_card_mul_sum_pow (s := J)
      (f := fun m ↦ ‖weylSum K m β‖) (fun _ _ ↦ norm_nonneg _) (2 * s - 1)
    rw [Nat.sub_add_cancel (by omega)] at hp
    have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
    calc _ = (1 / (Y : ℝ)) ^ (2 * s) * (∑ m ∈ J, ‖weylSum K m β‖) ^ (2 * s) :=
          mul_pow _ _ _
      _ ≤ (1 / (Y : ℝ)) ^ (2 * s) *
            ((Y : ℝ) ^ (2 * s - 1) * ∑ m ∈ J, ‖weylSum K m β‖ ^ (2 * s)) := by
          gcongr; exact hp.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (sum_nonneg fun _ _ ↦ by positivity))
      _ = (1 / (Y : ℝ)) * ∑ m ∈ J, ‖weylSum K m β‖ ^ (2 * s) := by
          rw [← mul_assoc]; congr 1
          rw [one_div_pow, one_div_mul_eq_div, div_eq_div_iff (pow_ne_zero _ hYpos.ne') hYpos.ne',
            one_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
  calc ‖weylSum K Y α‖ ^ (2 * s)
      ≤ (‖weylSum K Y β‖ +
          (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖) ^ (2 * s) :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm1 (2 * s)
    _ ≤ (2 : ℝ) ^ (2 * s) *
          (‖weylSum K Y β‖ ^ (2 * s) +
            ((1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖) ^ (2 * s)) :=
        h2s_le _ _ (norm_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ (2 * s) *
          (‖weylSum K Y β‖ ^ (2 * s) +
            (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ‖weylSum K m β‖ ^ (2 * s)) := by gcongr

private lemma sum_weylSum_pow_eq_vinogradovCount {K m s P : ℕ} (hP : 0 < P)
    (hbound : s * m ^ K < P) :
    ∑ r : Fin K → Fin P,
        ‖weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s) =
      (P : ℝ) ^ K * (vinogradovCount s K m : ℝ) := by
  let eP : ℤ → ℂ := fun n ↦ Complex.exp (2 * π * I * (n : ℂ) / (P : ℂ))
  have heP_add : ∀ a b : ℤ, eP (a + b) = eP a * eP b := fun a b ↦ by
    simp only [eP, Int.cast_add, mul_add, add_div, Complex.exp_add]
  have heP_neg : ∀ a : ℤ, eP (-a) = conj (eP a) := fun a ↦ by
    simp only [eP, Int.cast_neg, mul_neg, neg_div, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      Complex.conj_natCast, map_intCast]; ring
  have heP_nat : ∀ (a : ℕ) (n : ℤ), eP ((a : ℤ) * n) = (eP n) ^ a := fun a n ↦ by
    simp only [eP, ← Complex.exp_natCast_mul, Int.cast_mul, Int.cast_natCast]; congr 1; ring
  have horthog1 : ∀ n : ℤ, n.natAbs < P →
      ∑ a : Fin P, eP ((a : ℤ) * n) = if n = 0 then (P : ℂ) else 0 := by
    intro n hn; split_ifs with h0
    · simp [h0, eP]
    · have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
      have hne : eP n ≠ 1 := fun h1 ↦ by
        dsimp only [eP] at h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul :
            (2 * π * I : ℂ) * (n : ℂ) = (2 * π * I : ℂ) * ((q * P : ℤ) : ℂ) := by
          have h1' := congrArg (· * (P : ℂ)) hq; rw [div_mul_cancel₀ _ hP0] at h1'
          push_cast; linear_combination h1'
        have hnq : n = q * (P : ℤ) := by exact_mod_cast mul_left_cancel₀ h2pi hmul
        have hdiv : P ∣ n.natAbs := by
          rw [hnq, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_left P q.natAbs
        exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hdiv).not_gt hn
      have hzP : (eP n) ^ P = 1 := by
        have hmul' : (2 : ℂ) * π * I * ((P : ℂ) * n) / P = (n : ℂ) * (2 * π * I) := by
          field_simp [hP0]
        rw [← heP_nat]; dsimp only [eP]; rw [Int.cast_mul, Int.cast_natCast, hmul']
        exact Complex.exp_int_mul_two_pi_mul_I n
      calc ∑ a : Fin P, eP ((a : ℤ) * n) = ∑ a ∈ Finset.range P, (eP n) ^ a := by
            rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ eP ((a : ℤ) * n))]
            exact Finset.sum_congr rfl fun a _ ↦ heP_nat a n
        _ = ((eP n) ^ P - 1) / (eP n - 1) := geom_sum_eq hne P
        _ = 0 := by rw [hzP, sub_self, zero_div]
  let B : Finset (Fin s → ℤ) :=
    Fintype.piFinset fun _ : Fin s ↦ (Finset.range m).image (Nat.cast : ℕ → ℤ)
  have hpow : ∀ r : Fin K → Fin P,
      (weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))) ^ s =
        ∑ x ∈ B, ∏ l : Fin K, eP ((r l : ℤ) * ∑ i : Fin s, (x i) ^ ((l : ℕ) + 1)) := by
    intro r
    have he1 : weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ)) =
        ∑ y ∈ (Finset.range m).image (Nat.cast : ℕ → ℤ),
          ∏ l : Fin K, eP ((r l : ℤ) * y ^ ((l : ℕ) + 1)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [eP]; rw [← Complex.exp_sum]; congr 1
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [he1, Finset.sum_pow']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
    have hsum : ∀ S : Finset (Fin s), ∀ f : Fin s → ℤ,
        eP (∑ i ∈ S, f i) = ∏ i ∈ S, eP (f i) := fun S f ↦ by
      classical induction S using Finset.induction_on with
      | empty => simp [eP]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, heP_add, ih]
    exact (hsum Finset.univ _).symm
  have hC : (∑ r : Fin K → Fin P,
      (‖weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s) : ℂ)) =
      ((P : ℕ) : ℂ) ^ K * (vinogradovCount s K m : ℂ) := by
    have hnorm : ∀ r : Fin K → Fin P,
        (‖weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s) : ℂ) =
          (weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))) ^ s *
            conj ((weylSum K m (fun l ↦ ((r l : ℕ) : ℝ) / (P : ℝ))) ^ s) := fun r ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
        show s * 2 = 2 * s by ring, Complex.ofReal_pow]
    simp_rw [hnorm, hpow, map_sum, map_prod, ← heP_neg]
    have hdiff_lt : ∀ x ∈ B, ∀ y ∈ B, ∀ l : Fin K,
        (∑ i : Fin s, (x i) ^ ((l : ℕ) + 1) -
          ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1)).natAbs < P := by
      intro x hx y hy l
      have hxb : ∀ z ∈ B, (0 : ℤ) ≤ ∑ i : Fin s, (z i) ^ ((l : ℕ) + 1) ∧
          ∑ i : Fin s, (z i) ^ ((l : ℕ) + 1) ≤ (s : ℤ) * (m : ℤ) ^ K := fun z hz ↦ by
        have hterm : ∀ i : Fin s, (0 : ℤ) ≤ (z i) ^ ((l : ℕ) + 1) ∧
            (z i) ^ ((l : ℕ) + 1) ≤ (m : ℤ) ^ K := fun i ↦ by
          rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hz i) with ⟨n, hn, hzn⟩
          rw [← hzn]; have hnm : n < m := Finset.mem_range.mp hn; have hm1 : 1 ≤ m := by omega
          exact ⟨by positivity, by
            exact_mod_cast (Nat.pow_le_pow_left hnm.le _).trans (Nat.pow_le_pow_right hm1 l.isLt)⟩
        exact ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1,
          (Finset.sum_le_sum fun i _ ↦ (hterm i).2).trans_eq (by simp)⟩
      have h1 := hxb x hx; have h2 := hxb y hy
      have hlt : ((s : ℤ) * (m : ℤ) ^ K) < (P : ℤ) := by exact_mod_cast hbound
      omega
    calc ∑ r : Fin K → Fin P,
          (∑ x ∈ B, ∏ l : Fin K, eP ((r l : ℤ) * ∑ i : Fin s, (x i) ^ ((l : ℕ) + 1))) *
          (∑ y ∈ B, ∏ l : Fin K, eP (-((r l : ℤ) * ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1))))
        = ∑ x ∈ B, ∑ y ∈ B, ∑ r : Fin K → Fin P, ∏ l : Fin K,
            eP ((r l : ℤ) * (∑ i : Fin s, (x i) ^ ((l : ℕ) + 1) -
              ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1))) := by
          trans (∑ r : Fin K → Fin P, ∑ x ∈ B, ∑ y ∈ B, ∏ l : Fin K,
            eP ((r l : ℤ) * (∑ i : Fin s, (x i) ^ ((l : ℕ) + 1) -
              ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1))))
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun l _ ↦ by rw [← heP_add]; congr 1; ring
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = ∑ x ∈ B, ∑ y ∈ B,
            if (∀ l : Fin K, ∑ i : Fin s, (x i) ^ ((l : ℕ) + 1) =
              ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1)) then ((P : ℕ) : ℂ) ^ K else 0 := by
          refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
          rw [(Fintype.prod_sum fun (l : Fin K) (a : Fin P) ↦
            eP ((a : ℤ) * (∑ i : Fin s, (x i) ^ ((l : ℕ) + 1) -
              ∑ i : Fin s, (y i) ^ ((l : ℕ) + 1)))).symm]
          simp_rw [fun l ↦ horthog1 _ (hdiff_lt x hx y hy l)]
          split_ifs with hall
          · simp [hall]
          · push Not at hall; obtain ⟨l, hl⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [sub_ne_zero.mpr hl])
      _ = ((P : ℕ) : ℂ) ^ K * (vinogradovCount s K m : ℂ) := by
          rw [← Finset.sum_product']
          simp only [vinogradovCount, B, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
            zero_mul, add_zero, mul_comm]
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hC

private lemma card_grid_interval_ge {a b : ℝ} (hab : 2 ≤ b - a) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≥ (b - a) / 2 := by
  have hle : ⌈a⌉ ≤ ⌊b⌋ := Int.ceil_le.mpr (by linarith [Int.sub_one_lt_floor b])
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
    rw [Int.card_Icc]; have : (0 : ℤ) ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have h1 : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg this
    rw [h1]; push_cast; ring
  linarith [Int.ceil_lt_add_one a, Int.sub_one_lt_floor b]

private lemma alpha_diff_bounds {N M j : ℕ} {t : ℝ} (ht : 0 < t) (hN : 1 ≤ N) (hj : 1 ≤ j)
    (hM2N : M ≤ 2 * N) {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Icc (N + 1) M)
    (hn₂ : n₂ ∈ Icc (N + 1) M) (hle : n₁ ≤ n₂) :
    t * ((n₂ : ℝ) - (n₁ : ℝ)) / (2 * π * (2 * (N : ℝ)) ^ (j + 1)) ≤
      |t / (2 * π * (j : ℝ) * (n₁ : ℝ) ^ j) -
        t / (2 * π * (j : ℝ) * (n₂ : ℝ) ^ j)| ∧
    |t / (2 * π * (j : ℝ) * (n₁ : ℝ) ^ j) - t / (2 * π * (j : ℝ) * (n₂ : ℝ) ^ j)| ≤
      t * ((n₂ : ℝ) - (n₁ : ℝ)) / (2 * π * (N : ℝ) ^ (j + 1)) := by
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by have := (mem_Icc.mp hn₁).1; omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle' : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.mpr hle
  have hcont :
      ContinuousOn (fun x : ℝ ↦ x ^ (-(j + 1 : ℤ))) (Set.uIcc (n₁ : ℝ) (n₂ : ℝ)) := by
    intro x hx; rw [Set.uIcc_of_le hle'] at hx
    exact (continuousAt_zpow₀ _ _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have h1 :
      t / (2 * π * (j : ℝ) * (n₁ : ℝ) ^ j) - t / (2 * π * (j : ℝ) * (n₂ : ℝ) ^ j) =
      t / (2 * π) * ∫ x in (n₁ : ℝ)..(n₂ : ℝ), x ^ (-(j + 1 : ℤ)) := by
    have hd : ∀ x ∈ Set.uIcc (n₁ : ℝ) (n₂ : ℝ),
        HasDerivAt (fun y : ℝ ↦ -(y ^ (-(j : ℤ)) / (j : ℝ))) (x ^ (-(j + 1 : ℤ))) x := by
      intro x hx; rw [Set.uIcc_of_le hle'] at hx
      have h2 := hasDerivAt_zpow (-(j : ℤ)) x (Or.inl (by linarith [hx.1]))
      rw [Int.cast_neg, Int.cast_natCast, show -(j : ℤ) - 1 = -(j + 1 : ℤ) by ring] at h2
      convert (h2.div_const (j : ℝ)).neg using 1; field_simp [hj_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp only [zpow_neg, zpow_natCast]; field_simp [Real.pi_ne_zero, hj_pos.ne']; ring
  have hnn : 0 ≤ ∫ x in (n₁ : ℝ)..(n₂ : ℝ), x ^ (-(j + 1 : ℤ)) :=
    intervalIntegral.integral_nonneg hle' fun x hx ↦ zpow_nonneg (by linarith [hx.1]) _
  rw [h1, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
  have hn₁_ge : (N : ℝ) ≤ n₁ := by
    exact_mod_cast (by have := (mem_Icc.mp hn₁).1; omega : N ≤ n₁)
  have hn₂_le : (n₂ : ℝ) ≤ 2 * N := by
    exact_mod_cast (mem_Icc.mp hn₂).2.trans hM2N
  constructor
  · have hlo : ((n₂ : ℝ) - (n₁ : ℝ)) * (2 * (N : ℝ)) ^ (-(j + 1 : ℤ)) ≤
        ∫ x in (n₁ : ℝ)..(n₂ : ℝ), x ^ (-(j + 1 : ℤ)) := by
      have hc_int : ∫ _x in (n₁ : ℝ)..(n₂ : ℝ), (2 * (N : ℝ)) ^ (-(j + 1 : ℤ)) =
          ((n₂ : ℝ) - (n₁ : ℝ)) * (2 * (N : ℝ)) ^ (-(j + 1 : ℤ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc_int]
      refine intervalIntegral.integral_mono_on hle' intervalIntegrable_const
        hcont.intervalIntegrable fun x hx ↦ ?_
      rw [zpow_neg, zpow_neg, show x ^ (j + 1 : ℤ) = x ^ (j + 1 : ℕ) by norm_cast,
        show (2 * (N : ℝ)) ^ (j + 1 : ℤ) = (2 * (N : ℝ)) ^ (j + 1 : ℕ) by norm_cast]
      exact inv_anti₀ (pow_pos (by linarith [hx.1]) _)
        (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _)
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ t / (2 * π)))
    rw [zpow_neg,
      show (2 * (N : ℝ)) ^ (j + 1 : ℤ) = (2 * (N : ℝ)) ^ (j + 1 : ℕ) by norm_cast]
    field_simp [Real.pi_ne_zero]
  · have hhi : ∫ x in (n₁ : ℝ)..(n₂ : ℝ), x ^ (-(j + 1 : ℤ)) ≤
        ((n₂ : ℝ) - (n₁ : ℝ)) * (N : ℝ) ^ (-(j + 1 : ℤ)) := by
      have hc_int : ∫ _x in (n₁ : ℝ)..(n₂ : ℝ), (N : ℝ) ^ (-(j + 1 : ℤ)) =
          ((n₂ : ℝ) - (n₁ : ℝ)) * (N : ℝ) ^ (-(j + 1 : ℤ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hc_int]
      refine intervalIntegral.integral_mono_on hle' hcont.intervalIntegrable
        intervalIntegrable_const fun x hx ↦ ?_
      rw [zpow_neg, zpow_neg, show x ^ (j + 1 : ℤ) = x ^ (j + 1 : ℕ) by norm_cast,
        show (N : ℝ) ^ (j + 1 : ℤ) = (N : ℝ) ^ (j + 1 : ℕ) by norm_cast]
      exact inv_anti₀ (pow_pos hN_pos _) (pow_le_pow_left₀ hN_pos.le (by linarith [hx.1]) _)
    refine (mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ t / (2 * π))).trans_eq ?_
    rw [zpow_neg, show (N : ℝ) ^ (j + 1 : ℤ) = (N : ℝ) ^ (j + 1 : ℕ) by norm_cast]
    field_simp [Real.pi_ne_zero]

private lemma vinogradovCount_mono_X {s k X₁ X₂ : ℕ} (h : X₁ ≤ X₂) :
    vinogradovCount s k X₁ ≤ vinogradovCount s k X₂ := by
  have hsub : (Fintype.piFinset fun _ : Fin s ↦ (range X₁).image (Nat.cast : ℕ → ℤ)) ⊆
      (Fintype.piFinset fun _ : Fin s ↦ (range X₂).image (Nat.cast : ℕ → ℤ)) := by
    intro x hx; exact Fintype.mem_piFinset.mpr fun i ↦
      image_subset_image (range_mono h) (Fintype.mem_piFinset.mp hx i)
  exact card_le_card (filter_subset_filter _ (product_subset_product hsub hsub))

private lemma weylSum_congr_int_shift {K m : ℕ} {β γ : Fin K → ℝ}
    (h : ∀ l : Fin K, ∃ q : ℤ, β l - γ l = q) :
    weylSum K m β = weylSum K m γ := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  choose q hq using h
  have hQ : ∑ l : Fin K, β l * (y : ℝ) ^ ((l : ℕ) + 1) -
      ∑ l : Fin K, γ l * (y : ℝ) ^ ((l : ℕ) + 1) =
      ((∑ l : Fin K, q l * (y : ℤ) ^ ((l : ℕ) + 1) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← sub_mul, hq l]
  set Q : ℤ := ∑ l : Fin K, q l * (y : ℤ) ^ ((l : ℕ) + 1)
  have heq : 2 * π * I * ((∑ l : Fin K, β l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ) =
      2 * π * I * ((∑ l : Fin K, γ l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ) +
        (Q : ℂ) * (2 * π * I) := by
    have hQ' : (∑ l : Fin K, β l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) =
        (∑ l : Fin K, γ l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) + (Q : ℝ) := by linarith
    rw [hQ']; push_cast; ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_sum_cpow_shift_taylor {N M K Y : ℕ} {t : ℝ} (ht : 1 ≤ t) (hN : 1 ≤ N)
    (hM2N : M ≤ 2 * N) (hY1 : 1 ≤ Y)
    (htaylor : t * ((Y : ℝ) / (N : ℝ)) ^ (K + 1) ≤ 1 / (N : ℝ)) :
    let α : ℕ → Fin K → ℝ := fun n l ↦ (-1 : ℝ) ^ (l : ℕ) * t /
      (2 * π * (((l : ℕ) + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1))
    ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      1 + 2 * (Y : ℝ) +
        (1 / (Y : ℝ)) * ∑ n ∈ Icc (N + 1) M, ‖weylSum K Y (α n)‖ := by
  intro α
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  rw [norm_sum_cpow_neg_I_eq_pos (fun n hn ↦ by have := (mem_Icc.mp hn).1; omega)]
  let F : ℕ → ℂ := fun n ↦ Complex.exp (I * ((t * Real.log n : ℝ) : ℂ))
  have hF1 : ∀ n, ‖F n‖ = 1 := fun n ↦ by
    simp only [F, mul_comm I, Complex.norm_exp_ofReal_mul_I]
  have havg : ∀ y ∈ range Y,
      ‖(∑ n ∈ Icc (N + 1) M, F n) - (∑ n ∈ Icc (N + 1) M, F (n + y))‖ ≤
        2 * (Y : ℝ) := fun y hy ↦ by
    have hyY : y < Y := mem_range.mp hy
    have h1 : (∑ n ∈ Icc (N + 1) M, F (n + y)) =
        ∑ m ∈ Icc (N + 1 + y) (M + y), F m := by
      rw [← sum_image (f := F) (g := (· + y)) (fun _ _ _ _ h ↦ by dsimp at h; omega)]
      congr 1; ext m; simp only [mem_image, mem_Icc]
      exact ⟨fun ⟨n, ⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨m - y, ⟨by omega, by omega⟩, Nat.sub_add_cancel (by omega)⟩⟩
    rw [h1]; set A := Icc (N + 1) M; set B := Icc (N + 1 + y) (M + y)
    have hdecomp : (∑ n ∈ A, F n) - (∑ n ∈ B, F n) =
        (∑ n ∈ A \ B, F n) - (∑ n ∈ B \ A, F n) := by
      have hA : ∑ n ∈ A \ B, F n + ∑ n ∈ A ∩ B, F n = ∑ n ∈ A, F n := by
        simpa only [sdiff_inter_self_left] using
          sum_sdiff (inter_subset_left (s₁ := A) (s₂ := B)) (f := F)
      have hB : ∑ n ∈ B \ A, F n + ∑ n ∈ B ∩ A, F n = ∑ n ∈ B, F n := by
        simpa only [sdiff_inter_self_left] using
          sum_sdiff (inter_subset_left (s₁ := B) (s₂ := A)) (f := F)
      rw [inter_comm] at hB; linear_combination hB - hA
    rw [hdecomp]
    have hcardAB : (A \ B).card ≤ y := by
      have hsub : A \ B ⊆ Ico (N + 1) (N + 1 + y) := fun n hn ↦ by
        rcases mem_sdiff.mp hn with ⟨hA, hB⟩; rcases mem_Icc.mp hA with ⟨h1, _⟩
        simp only [B, mem_Icc, not_and_or, not_le] at hB
        exact mem_Ico.mpr ⟨h1, by omega⟩
      exact (card_le_card hsub).trans (by simp [Nat.card_Ico])
    have hcardBA : (B \ A).card ≤ y := by
      have hsub : B \ A ⊆ Ioc M (M + y) := fun n hn ↦ by
        rcases mem_sdiff.mp hn with ⟨hB, hA⟩; rcases mem_Icc.mp hB with ⟨_, h2⟩
        simp only [A, mem_Icc, not_and_or, not_le] at hA
        exact mem_Ioc.mpr ⟨by omega, h2⟩
      exact (card_le_card hsub).trans (by simp [Nat.card_Ioc])
    calc ‖(∑ n ∈ A \ B, F n) - (∑ n ∈ B \ A, F n)‖
        ≤ ‖∑ n ∈ A \ B, F n‖ + ‖∑ n ∈ B \ A, F n‖ := norm_sub_le _ _
      _ ≤ (A \ B).card + (B \ A).card := by
          gcongr
          · exact (norm_sum_le _ _).trans (by simp [hF1])
          · exact (norm_sum_le _ _).trans (by simp [hF1])
      _ ≤ 2 * (Y : ℝ) := by exact_mod_cast (by omega : (A \ B).card + (B \ A).card ≤ 2 * Y)
  have hY_sum : (Y : ℝ) * ‖∑ n ∈ Icc (N + 1) M, F n‖ ≤
      2 * (Y : ℝ) ^ 2 +
        ∑ n ∈ Icc (N + 1) M, ‖∑ y ∈ range Y, F (n + y)‖ := by
    have h1 : (Y : ℂ) * ∑ n ∈ Icc (N + 1) M, F n =
        (∑ y ∈ range Y,
          ((∑ n ∈ Icc (N + 1) M, F n) - (∑ n ∈ Icc (N + 1) M, F (n + y)))) +
        ∑ n ∈ Icc (N + 1) M, ∑ y ∈ range Y, F (n + y) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_comm (s := Icc (N + 1) M)]; ring
    have h2 := congrArg norm h1; rw [norm_mul, Complex.norm_natCast] at h2; rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
    exact ((norm_sum_le _ _).trans (sum_le_sum havg)).trans_eq (by simp [sq]; ring)
  have htay_n : ∀ n ∈ Icc (N + 1) M,
      ‖∑ y ∈ range Y, F (n + y)‖ ≤ ‖weylSum K Y (α n)‖ + (Y : ℝ) / (N : ℝ) := by
    intro n hn
    have hn1 : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hfactor : ‖∑ y ∈ Finset.range Y, F (n + y)‖ =
        ‖∑ y ∈ Finset.range Y,
          Complex.exp (I * ((t * Real.log (1 + (y : ℝ) / (n : ℝ)) : ℝ) : ℂ))‖ := by
      have : ∑ y ∈ Finset.range Y, F (n + y) =
          F n * ∑ y ∈ Finset.range Y,
            Complex.exp (I * ((t * Real.log (1 + (y : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [F, ← Complex.exp_add]; congr 1
        rw [← mul_add, ← Complex.ofReal_add, ← mul_add,
          ← Real.log_mul hn_pos.ne' (by positivity)]
        congr 3; push_cast; field_simp
      rw [this, norm_mul, hF1, one_mul]
    rw [hfactor]
    have htri := norm_le_norm_sub_add
      (∑ y ∈ Finset.range Y,
        Complex.exp (I * ((t * Real.log (1 + (y : ℝ) / (n : ℝ)) : ℝ) : ℂ)))
      (weylSum K Y (α n))
    have hdiff : ‖(∑ y ∈ Finset.range Y,
          Complex.exp (I * ((t * Real.log (1 + (y : ℝ) / (n : ℝ)) : ℝ) : ℂ))) -
        weylSum K Y (α n)‖ ≤ (Y : ℝ) / (N : ℝ) := by
      rw [weylSum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _y ∈ Finset.range Y, (1 / (N : ℝ)) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hR : 2 * π * ∑ l : Fin K, α n l * (y : ℝ) ^ ((l : ℕ) + 1) =
                t * ∑ l ∈ Finset.range K,
                  (-1 : ℝ) ^ l * ((y : ℝ) / (n : ℝ)) ^ (l + 1) / (l + 1) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [α, div_pow]; push_cast; field_simp [Real.pi_ne_zero, hn_pos.ne']
            rw [show 2 * π * I *
                ((∑ l : Fin K, α n l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ) =
              I * ((2 * π * ∑ l : Fin K, α n l * (y : ℝ) ^ ((l : ℕ) + 1) : ℝ) : ℂ) by
                push_cast; ring, hR]
            refine (norm_exp_I_sub_le _ _).trans ?_
            rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < t)]
            have herr := log_one_add_taylor_error (by positivity : 0 ≤ (y : ℝ) / (n : ℝ)) K
            have hyN : (y : ℝ) / (n : ℝ) ≤ (Y : ℝ) / (N : ℝ) :=
              div_le_div₀ (by positivity)
                (by exact_mod_cast (Finset.mem_range.mp hy).le) hNpos
                (by exact_mod_cast (by omega : N ≤ n))
            calc t * |Real.log (1 + (y : ℝ) / (n : ℝ)) -
                    ∑ l ∈ Finset.range K,
                      (-1 : ℝ) ^ l * ((y : ℝ) / (n : ℝ)) ^ (l + 1) / (l + 1)|
                ≤ t * (((y : ℝ) / (n : ℝ)) ^ (K + 1) / (K + 1)) :=
                  mul_le_mul_of_nonneg_left herr (by linarith)
              _ ≤ t * (((Y : ℝ) / (N : ℝ)) ^ (K + 1) / 1) := by gcongr; linarith
              _ ≤ 1 / (N : ℝ) := by rwa [div_one]
        _ = (Y : ℝ) / (N : ℝ) := by simp; ring
    linarith
  have hcard_le : ((Finset.Icc (N + 1) M).card : ℝ) ≤ N := by
    simp only [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - (N + 1) ≤ N)
  have htot : (Y : ℝ) * ‖∑ n ∈ Finset.Icc (N + 1) M, F n‖ ≤
      2 * (Y : ℝ) ^ 2 + (Y : ℝ) + ∑ n ∈ Finset.Icc (N + 1) M, ‖weylSum K Y (α n)‖ :=
    calc _ ≤ 2 * (Y : ℝ) ^ 2 +
          ∑ n ∈ Finset.Icc (N + 1) M, (‖weylSum K Y (α n)‖ + (Y : ℝ) / (N : ℝ)) :=
          hY_sum.trans (add_le_add le_rfl (Finset.sum_le_sum htay_n))
      _ = 2 * (Y : ℝ) ^ 2 + ((Finset.Icc (N + 1) M).card : ℝ) * ((Y : ℝ) / (N : ℝ)) +
          ∑ n ∈ Finset.Icc (N + 1) M, ‖weylSum K Y (α n)‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (Y : ℝ) ^ 2 + (N : ℝ) * ((Y : ℝ) / (N : ℝ)) +
          ∑ n ∈ Finset.Icc (N + 1) M, ‖weylSum K Y (α n)‖ := by gcongr
      _ = 2 * (Y : ℝ) ^ 2 + (Y : ℝ) + ∑ n ∈ Icc (N + 1) M, ‖weylSum K Y (α n)‖ := by
          field_simp [hNpos.ne']
  have hdiv := div_le_div_of_nonneg_right htot hYpos.le
  rw [mul_div_cancel_left₀ _ hYpos.ne'] at hdiv
  exact hdiv.trans_eq (by field_simp [hYpos.ne']; ring)

private lemma vinogradov_core_finish {N M K r Y : ℕ} {t : ℝ} {α : ℕ → Fin K → ℝ}
    (hN : 1 ≤ N) (hM2N : M ≤ 2 * N) (hK : 2 ≤ K) (hY1 : 1 ≤ Y)
    (hr_exp : (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r ≤ 1 / 2)
    (hshift_bound : ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      1 + 2 * (Y : ℝ) + (1 / (Y : ℝ)) * ∑ n ∈ Icc (N + 1) M, ‖weylSum K Y (α n)‖)
    (hsum_2s : ∑ n ∈ Icc (N + 1) M, ‖weylSum K Y (α n)‖ ^ (2 * (2 * K ^ 2 + r * K)) ≤
      (2 : ℝ) ^ (2 * (2 * K ^ 2 + r * K) + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
        (Y : ℝ) ^ (K * (K + 1) / 2) * (vinogradovCount (2 * K ^ 2 + r * K) K Y : ℝ)) :
    let s : ℕ := 2 * K ^ 2 + r * K
    ‖∑ n ∈ Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      1 + 2 * (Y : ℝ) +
        ((2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
          (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)) ^ (1 / (2 * (s : ℝ))) *
          (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) * (Y : ℝ) ^ (1 / (4 * (s : ℝ))) := by
  intro s
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hvmv := vinogradovCount_le hK r hY1
  have hhalf_eq : ((K * (K + 1) / 2 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
    have h1 : (2 : ℝ) * ((K * (K + 1) / 2 : ℕ) : ℝ) = ((K * (K + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self K))
    push_cast at h1; linarith
  have hY_comb : (Y : ℝ) ^ (K * (K + 1) / 2) *
      (Y : ℝ) ^ ((2 * (2 * K ^ 2 + r * K) : ℝ) -
        (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - (1 - 1 / (K : ℝ)) ^ r)) ≤
      (Y : ℝ) ^ (2 * s) * (Y : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast (Y : ℝ) (K * (K + 1) / 2), ← rpow_add hYpos,
      ← rpow_natCast (Y : ℝ) (2 * s), ← rpow_add hYpos]
    refine rpow_le_rpow_of_exponent_le (by exact_mod_cast hY1) ?_
    rw [hhalf_eq]; simp only [s, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith
  set A : ℝ := (2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
      (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)
  set S : Finset ℕ := Icc (N + 1) M
  have h2s_bound : ((1 / (Y : ℝ)) * ∑ n ∈ S, ‖weylSum K Y (α n)‖) ^ (2 * s) ≤
      A * (N : ℝ) ^ (2 * s - 1) * (Y : ℝ) ^ (1 / 2 : ℝ) := by
    have hholder := pow_sum_le_card_mul_sum_pow (s := S)
      (f := fun n ↦ ‖weylSum K Y (α n)‖) (fun _ _ ↦ norm_nonneg _) (2 * s - 1)
    rw [Nat.sub_add_cancel (by omega)] at hholder
    have hcard : (S.card : ℝ) ≤ N := by
      simp only [S, Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - (N + 1) ≤ N)
    have hvmv' : (vinogradovCount s K Y : ℝ) ≤
        (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) *
          (Y : ℝ) ^ ((2 * (2 * K ^ 2 + r * K) : ℝ) -
            (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - (1 - 1 / (K : ℝ)) ^ r)) := by
      simpa only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hvmv
    have hsum_final : ∑ n ∈ S, ‖weylSum K Y (α n)‖ ^ (2 * s) ≤
        A * ((Y : ℝ) ^ (2 * s) * (Y : ℝ) ^ (1 / 2 : ℝ)) :=
      calc _ ≤ (2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
              (Y : ℝ) ^ (K * (K + 1) / 2) *
              ((4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) *
                (Y : ℝ) ^ ((2 * (2 * K ^ 2 + r * K) : ℝ) -
                  (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - (1 - 1 / (K : ℝ)) ^ r))) :=
            hsum_2s.trans (mul_le_mul_of_nonneg_left hvmv' (by positivity))
        _ = A * ((Y : ℝ) ^ (K * (K + 1) / 2) *
              (Y : ℝ) ^ ((2 * (2 * K ^ 2 + r * K) : ℝ) -
                (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - (1 - 1 / (K : ℝ)) ^ r))) := by
            dsimp only [A]; ring
        _ ≤ _ := by gcongr
    calc _ = (1 / (Y : ℝ)) ^ (2 * s) * (∑ n ∈ S, ‖weylSum K Y (α n)‖) ^ (2 * s) :=
          mul_pow _ _ _
      _ ≤ (1 / (Y : ℝ)) ^ (2 * s) * ((N : ℝ) ^ (2 * s - 1) *
            ∑ n ∈ S, ‖weylSum K Y (α n)‖ ^ (2 * s)) := by
          gcongr; exact hholder.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (sum_nonneg fun _ _ ↦ by positivity))
      _ ≤ (1 / (Y : ℝ)) ^ (2 * s) * ((N : ℝ) ^ (2 * s - 1) *
            (A * ((Y : ℝ) ^ (2 * s) * (Y : ℝ) ^ (1 / 2 : ℝ)))) := by gcongr
      _ = _ := by rw [one_div_pow]; field_simp [(pow_pos hYpos (2 * s)).ne']
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hroot : (1 / (Y : ℝ)) * ∑ n ∈ S, ‖weylSum K Y (α n)‖ ≤
      A ^ (1 / (2 * (s : ℝ))) * (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) *
        (Y : ℝ) ^ (1 / (4 * (s : ℝ))) := by
    have hpow_le := rpow_le_rpow (by positivity) h2s_bound
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (s : ℝ)))
    have hlhs : (((1 / (Y : ℝ)) * ∑ n ∈ S, ‖weylSum K Y (α n)‖) ^ (2 * s)) ^
        (1 / (2 * (s : ℝ))) = (1 / (Y : ℝ)) * ∑ n ∈ S, ‖weylSum K Y (α n)‖ := by
      rw [← rpow_natCast, ← rpow_mul (by positivity)]
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel h2s_pos.ne', rpow_one]
    have hrhs : (A * (N : ℝ) ^ (2 * s - 1) * (Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / (2 * (s : ℝ))) =
        A ^ (1 / (2 * (s : ℝ))) * (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) *
          (Y : ℝ) ^ (1 / (4 * (s : ℝ))) := by
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
        ← rpow_natCast (N : ℝ), ← rpow_mul hNpos.le, ← rpow_mul hYpos.le]
      congr 2
      · rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [h2s_pos.ne']
      · ring
    linarith
  linarith

private lemma vinogradov_sum_Phi_le {K Y s P : ℕ} (hY1 : 1 ≤ Y) (hP_pos : 0 < P)
    (hP_gt : s * Y ^ K < P) :
    ∑ q : Fin K → Fin P,
        (‖weylSum K Y (fun l ↦ ((q l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s) +
          (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1),
            ‖weylSum K m (fun l ↦ ((q l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s)) ≤
      2 * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) := by
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  let W : ℕ → (Fin K → Fin P) → ℝ := fun m q ↦
    ‖weylSum K m (fun l ↦ ((q l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s)
  simp only [sum_add_distrib, ← mul_sum, sum_comm (s := univ)]
  rw [sum_weylSum_pow_eq_vinogradovCount hP_pos hP_gt]
  have hinner : ∑ m ∈ Icc 1 (Y - 1), ∑ q : Fin K → Fin P, W m q ≤
      (Y : ℝ) * ((P : ℝ) ^ K * (vinogradovCount s K Y : ℝ)) := by
    calc _ ≤ ∑ _m ∈ Icc 1 (Y - 1), ((P : ℝ) ^ K * (vinogradovCount s K Y : ℝ)) := by
          refine sum_le_sum fun m hm ↦ ?_
          have hmY : m ≤ Y := (mem_Icc.mp hm).2.trans (Nat.sub_le Y 1)
          have hbm : s * m ^ K < P :=
            (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hmY K)).trans_lt hP_gt
          dsimp only [W]; rw [sum_weylSum_pow_eq_vinogradovCount hP_pos hbm]
          gcongr; exact_mod_cast vinogradovCount_mono_X hmY
      _ = ((Icc 1 (Y - 1)).card : ℝ) * ((P : ℝ) ^ K * (vinogradovCount s K Y : ℝ)) := by simp
      _ ≤ (Y : ℝ) * ((P : ℝ) ^ K * (vinogradovCount s K Y : ℝ)) := by
          gcongr; simp only [Nat.card_Icc]; exact_mod_cast (by omega : Y - 1 + 1 - 1 ≤ Y)
  have h1 : (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1), ∑ q : Fin K → Fin P, W m q ≤
      (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) :=
    (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by field_simp [hYpos.ne'])
  dsimp only [W] at h1; linarith

private lemma vinogradov_grid_mult_le {N M K j Y P : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N) (hK : 2 ≤ K) (hj1 : 1 ≤ j)
    (hjK : j ≤ K)
    (hY1 : 1 ≤ Y) (hP_pos : 0 < P) (ht_le_Nj : t ≤ (N : ℝ) ^ j)
    (hQ_ratio : (N : ℝ) ^ (j + 1) / (t * (Y : ℝ) ^ j) ≤ (2 : ℝ) ^ j)
    {B : ℕ → Finset (Fin K → ℤ)} {modP : (Fin K → ℤ) → (Fin K → Fin P)}
    (hmodP : ∀ a l, (modP a l : ℕ) = (a l % (P : ℤ)).toNat)
    (hB_close : ∀ n, ∀ a ∈ B n, ∀ l : Fin K,
      |(a l : ℝ) / (P : ℝ) -
        (-1 : ℝ) ^ (l : ℕ) * t /
          (2 * π * (((l : ℕ) + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1))| ≤
        1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1)))
    (q : Fin K → Fin P) :
    (((Finset.Icc (N + 1) M).filter fun n ↦ q ∈ (B n).image modP).card : ℝ) ≤
      (2 : ℝ) ^ (2 * K + 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let α : ℕ → Fin K → ℝ := fun n l ↦ (-1 : ℝ) ^ (l : ℕ) * t /
    (2 * π * (((l : ℕ) + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1))
  let δ : Fin K → ℝ := fun l ↦ 1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))
  set Fq := (Icc (N + 1) M).filter fun n ↦ q ∈ (B n).image modP
  rcases Fq.eq_empty_or_nonempty with hE | hne
  · rw [hE]; simp
  · let n₀ := Fq.min' hne; have hn₀ : n₀ ∈ Fq := Fq.min'_mem hne
    have hbound_n : ∀ n ∈ Fq, n ≤ n₀ + 2 ^ (2 * K) := fun n hn ↦ by
      have hn₀_le : n₀ ≤ n := Fq.min'_le n hn
      have hn₀I : n₀ ∈ Icc (N + 1) M := (mem_filter.mp hn₀).1
      have hnI : n ∈ Icc (N + 1) M := (mem_filter.mp hn).1
      rcases mem_image.mp (mem_filter.mp hn₀).2 with ⟨a₀, ha₀, hqa₀⟩
      rcases mem_image.mp (mem_filter.mp hn).2 with ⟨a₁, ha₁, hqa₁⟩
      let j₀ : Fin K := ⟨j - 1, by omega⟩
      have hj₀_eq : (j₀ : ℕ) + 1 = j := by dsimp only [j₀]; omega
      have hPne : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
      have hmod_eq : a₀ j₀ % (P : ℤ) = a₁ j₀ % (P : ℤ) := by
        have hv := congrArg Fin.val (congrFun (hqa₀.trans hqa₁.symm) j₀)
        rw [hmodP, hmodP] at hv
        have hn1 : 0 ≤ a₀ j₀ % (P : ℤ) := Int.emod_nonneg _ hPne
        have hn2 : 0 ≤ a₁ j₀ % (P : ℤ) := Int.emod_nonneg _ hPne
        omega
      obtain ⟨z, hz⟩ : (P : ℤ) ∣ (a₀ j₀ - a₁ j₀) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
      have hPpos' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
      have hα_sub : |(α n₀ j₀ - α n j₀) - (z : ℝ)| ≤ 2 * δ j₀ := by
        have h1 := hB_close n₀ a₀ ha₀ j₀; have h2 := hB_close n a₁ ha₁ j₀
        have hdiff : (α n₀ j₀ - α n j₀) - (z : ℝ) =
            ((a₁ j₀ : ℝ) / (P : ℝ) - α n j₀) -
              ((a₀ j₀ : ℝ) / (P : ℝ) - α n₀ j₀) := by
          have hz' : (a₀ j₀ : ℝ) - (a₁ j₀ : ℝ) = (P : ℝ) * (z : ℝ) := by
            exact_mod_cast hz
          field_simp [hPpos'.ne']; linarith
        rw [hdiff]; exact (abs_sub _ _).trans (by linarith)
      have hα_abs : |α n₀ j₀ - α n j₀| =
          |t / (2 * π * (j : ℝ) * (n₀ : ℝ) ^ j) -
            t / (2 * π * (j : ℝ) * (n : ℝ) ^ j)| := by
        simp only [α, hj₀_eq]
        rw [show (-1 : ℝ) ^ (j₀ : ℕ) * t / (2 * π * (j : ℝ) * (n₀ : ℝ) ^ j) -
            (-1 : ℝ) ^ (j₀ : ℕ) * t / (2 * π * (j : ℝ) * (n : ℝ) ^ j) =
            (-1 : ℝ) ^ (j₀ : ℕ) * (t / (2 * π * (j : ℝ) * (n₀ : ℝ) ^ j) -
              t / (2 * π * (j : ℝ) * (n : ℝ) ^ j)) by ring,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have ⟨hlo_a, hhi_a⟩ :=
        alpha_diff_bounds (by linarith : 0 < t) hN hj1 hM2N hn₀I hnI hn₀_le
      have hα_small : |α n₀ j₀ - α n j₀| < 1 / 4 := by
        rw [hα_abs]
        have hnn_le : (n : ℝ) - (n₀ : ℝ) ≤ N := by
          have h1 : N + 1 ≤ n₀ := (Finset.mem_Icc.mp hn₀I).1
          have h2 : n ≤ 2 * N := (Finset.mem_Icc.mp hnI).2.trans hM2N
          rw [← Nat.cast_sub hn₀_le]; exact_mod_cast (by omega : n - n₀ ≤ N)
        calc _ ≤ t * ((n : ℝ) - (n₀ : ℝ)) / (2 * π * (N : ℝ) ^ (j + 1)) := hhi_a
          _ ≤ t * (N : ℝ) / (2 * π * (N : ℝ) ^ (j + 1)) := by gcongr
          _ = t / (2 * π * (N : ℝ) ^ j) := by rw [pow_succ]; field_simp [hNpos.ne']
          _ ≤ (N : ℝ) ^ j / (2 * π * (N : ℝ) ^ j) := by gcongr
          _ = 1 / (2 * π) := by field_simp [(pow_pos hNpos j).ne']
          _ < 1 / 4 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
      have hδ_small : 2 * δ j₀ ≤ 1 / 4 := by
        dsimp only [δ]
        have : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK; nlinarith
        have : (1 : ℝ) ≤ (Y : ℝ) ^ ((j₀ : ℕ) + 1) := one_le_pow₀ (by exact_mod_cast hY1)
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hz0 : z = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 := abs_sub (α n₀ j₀ - α n j₀) ((α n₀ j₀ - α n j₀) - (z : ℝ))
        rw [sub_sub_cancel] at h2; linarith
      rw [hz0, Int.cast_zero, sub_zero, hα_abs] at hα_sub
      have hgap : (n : ℝ) - (n₀ : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
        have h1 := hlo_a.trans hα_sub
        have h2 : (n : ℝ) - (n₀ : ℝ) ≤
            (2 * π * (2 * (N : ℝ)) ^ (j + 1)) * (2 * δ j₀) / t := by
          rw [div_le_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by linarith)]; linarith
        have h3 : (2 * π * (2 * (N : ℝ)) ^ (j + 1)) * (2 * δ j₀) / t =
            (π * (2 : ℝ) ^ j / (K : ℝ) ^ 2) * ((N : ℝ) ^ (j + 1) / (t * (Y : ℝ) ^ j)) := by
          dsimp only [δ]; rw [hj₀_eq, mul_pow, pow_succ (2 : ℝ) j]
          field_simp [hKpos.ne', (pow_pos hYpos j).ne']; ring
        have h4 : π * (2 : ℝ) ^ j / (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by
          rw [div_le_iff₀ (by positivity)]
          have : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK; nlinarith
          have : π ≤ 4 := by linarith [Real.pi_lt_d2]
          nlinarith [pow_pos (by positivity : (0 : ℝ) < 2) j]
        have h5 : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * K) := by
          rw [← pow_add, ← two_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
        exact (h2.trans_eq h3).trans
          ((mul_le_mul h4 hQ_ratio (by positivity) (by positivity)).trans h5)
      have hnat : ((n - n₀ : ℕ) : ℝ) ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn₀_le, Nat.cast_pow, Nat.cast_ofNat]; exact hgap
      have : n - n₀ ≤ 2 ^ (2 * K) := by exact_mod_cast hnat
      omega
    have hsub : Fq ⊆ Finset.Icc n₀ (n₀ + 2 ^ (2 * K)) := fun n hn ↦
      Finset.mem_Icc.mpr ⟨Fq.min'_le n hn, hbound_n n hn⟩
    have hcard_Icc : (Finset.Icc n₀ (n₀ + 2 ^ (2 * K))).card = 2 ^ (2 * K) + 1 := by
      rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left]
    have hcard : Fq.card ≤ 2 ^ (2 * K) + 1 := (Finset.card_le_card hsub).trans_eq hcard_Icc
    have hpow : 2 ^ (2 * K) + 1 ≤ 2 ^ (2 * K + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ (2 * K) := Nat.one_le_pow _ _ zero_lt_two; omega
    exact_mod_cast hcard.trans hpow

private lemma norm_sum_cpow_neg_I_vinogradov_core {N M K j r Y : ℕ} {t : ℝ}
    (ht : 1 ≤ t) (hN : 1 ≤ N) (hM2N : M ≤ 2 * N)
    (hK : 2 ≤ K) (hj1 : 1 ≤ j) (hjK : j ≤ K) (hY1 : 1 ≤ Y)
    (ht_le_Nj : t ≤ (N : ℝ) ^ j)
    (hQ_ratio : (N : ℝ) ^ (j + 1) / (t * (Y : ℝ) ^ j) ≤ (2 : ℝ) ^ j)
    (htaylor : t * ((Y : ℝ) / (N : ℝ)) ^ (K + 1) ≤ 1 / (N : ℝ))
    (hr_exp : (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r ≤ 1 / 2) :
    let s : ℕ := 2 * K ^ 2 + r * K
    ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
      1 + 2 * (Y : ℝ) +
        ((2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
          (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)) ^ (1 / (2 * (s : ℝ))) *
          (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) * (Y : ℝ) ^ (1 / (4 * (s : ℝ))) := by
  intro s
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let α : ℕ → Fin K → ℝ := fun n l ↦ (-1 : ℝ) ^ (l : ℕ) * t /
    (2 * π * (((l : ℕ) + 1 : ℕ) : ℝ) * (n : ℝ) ^ ((l : ℕ) + 1))
  have hshift_bound := norm_sum_cpow_shift_taylor ht hN hM2N hY1 htaylor
  let δ : Fin K → ℝ := fun l ↦ 1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))
  let P : ℕ := 16 * K ^ 2 * (2 * s + 1) * Y ^ K
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hP_gt : s * Y ^ K < P := by
    dsimp only [P]
    have h1 : 1 ≤ 16 * K ^ 2 := by nlinarith
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith : s < 16 * K ^ 2 * (2 * s + 1))
      (pow_pos hY1 K)
  let B : ℕ → Finset (Fin K → ℤ) := fun n ↦
    Fintype.piFinset fun l : Fin K ↦
      Icc ⌈(P : ℝ) * (α n l - δ l)⌉ ⌊(P : ℝ) * (α n l + δ l)⌋
  let modP : (Fin K → ℤ) → (Fin K → Fin P) := fun a l ↦
    ⟨(a l % (P : ℤ)).toNat, by
      have h1 : 0 ≤ a l % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP_pos.ne')
      have h2 : a l % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hP_pos)
      omega⟩
  have hB_close :
      ∀ n, ∀ a ∈ B n, ∀ l : Fin K, |(a l : ℝ) / (P : ℝ) - α n l| ≤ δ l := by
    intro n a ha l
    rcases mem_Icc.mp (Fintype.mem_piFinset.mp ha l) with ⟨hlo, hhi⟩
    have hlo' : (P : ℝ) * (α n l - δ l) ≤ (a l : ℝ) :=
      (Int.le_ceil _).trans (Int.cast_le.mpr hlo)
    have hhi' : (a l : ℝ) ≤ (P : ℝ) * (α n l + δ l) :=
      (Int.cast_le.mpr hhi).trans (Int.floor_le _)
    have hPpos' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hPpos']; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hPpos']; linarith
  have hB_inj : ∀ n, Set.InjOn modP (B n : Set (Fin K → ℤ)) := by
    intro n a₁ ha₁ a₂ ha₂ heq; ext l
    have h1 := hB_close n a₁ ha₁ l; have h2 := hB_close n a₂ ha₂ l
    have hmod_eq : a₁ l % (P : ℤ) = a₂ l % (P : ℤ) := by
      have hv := congrArg Fin.val (congrFun heq l); dsimp only [modP] at hv
      have hn1 : 0 ≤ a₁ l % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP_pos.ne')
      have hn2 : 0 ≤ a₂ l % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP_pos.ne')
      omega
    obtain ⟨q, hq⟩ : (P : ℤ) ∣ (a₁ l - a₂ l) := Int.dvd_iff_emod_eq_zero.mpr <| by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod]
    have hPpos' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
    have hq_abs : |(q : ℝ)| < 1 := by
      have hsub : ((a₁ l : ℝ) / (P : ℝ) - α n l) -
          ((a₂ l : ℝ) / (P : ℝ) - α n l) = (q : ℝ) := by
        have hq' : (a₁ l : ℝ) - (a₂ l : ℝ) = (P : ℝ) * (q : ℝ) := by exact_mod_cast hq
        field_simp [hPpos'.ne']; linarith
      rw [← hsub]
      have hδ1 : δ l ≤ 1 / 8 := by
        dsimp only [δ]
        have : (1 : ℝ) ≤ (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1) := by
          have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
          have : (1 : ℝ) ≤ (Y : ℝ) ^ ((l : ℕ) + 1) := one_le_pow₀ (by exact_mod_cast hY1)
          nlinarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc |((a₁ l : ℝ) / (P : ℝ) - α n l) - ((a₂ l : ℝ) / (P : ℝ) - α n l)|
          ≤ |(a₁ l : ℝ) / (P : ℝ) - α n l| +
              |(a₂ l : ℝ) / (P : ℝ) - α n l| := abs_sub _ _
        _ < 1 := by linarith
    have hq0 : q = 0 := by
      by_contra hne; have : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hq0, mul_zero] at hq; omega
  have hB_card : ∀ n, ((B n).card : ℝ) ≥
      (P : ℝ) ^ K / ((8 * (K : ℝ) ^ 2) ^ K * (Y : ℝ) ^ (K * (K + 1) / 2)) := fun n ↦ by
    have hcoord : ∀ l : Fin K, (P : ℝ) * δ l ≤
        ((Icc ⌈(P : ℝ) * (α n l - δ l)⌉ ⌊(P : ℝ) * (α n l + δ l)⌋).card : ℝ) := by
      intro l
      have hlen : (P : ℝ) * (α n l + δ l) - (P : ℝ) * (α n l - δ l) =
          2 * (P : ℝ) * δ l := by ring
      have hge2 : 2 ≤ (P : ℝ) * (α n l + δ l) - (P : ℝ) * (α n l - δ l) := by
        rw [hlen]; dsimp only [P, δ]
        have hYpow : (Y : ℝ) ^ ((l : ℕ) + 1) ≤ (Y : ℝ) ^ K :=
          pow_le_pow_right₀ (by exact_mod_cast hY1) l.isLt
        have h1 : 2 * ((16 * K ^ 2 * (2 * s + 1) * Y ^ K : ℕ) : ℝ) *
            (1 / (8 * (K : ℝ) ^ 2 * (Y : ℝ) ^ ((l : ℕ) + 1))) =
            4 * (2 * (s : ℝ) + 1) * ((Y : ℝ) ^ K / (Y : ℝ) ^ ((l : ℕ) + 1)) := by
          push_cast; field_simp [hKpos.ne', (pow_pos hYpos _).ne']; ring
        rw [h1]
        have h2 : (1 : ℝ) ≤ (Y : ℝ) ^ K / (Y : ℝ) ^ ((l : ℕ) + 1) :=
          (one_le_div (pow_pos hYpos _)).mpr hYpow
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      have hcg := card_grid_interval_ge hge2; rw [hlen] at hcg; linarith
    have hprod : ((B n).card : ℝ) = ∏ l : Fin K,
        ((Icc ⌈(P : ℝ) * (α n l - δ l)⌉ ⌊(P : ℝ) * (α n l + δ l)⌋).card : ℝ) := by
      simp only [B, Fintype.card_piFinset, Nat.cast_prod]
    rw [hprod]
    have hge : ∏ l : Fin K, ((P : ℝ) * δ l) ≤ ∏ l : Fin K,
        ((Icc ⌈(P : ℝ) * (α n l - δ l)⌉ ⌊(P : ℝ) * (α n l + δ l)⌋).card : ℝ) := by
      gcongr with l; exact hcoord l
    have hsum_idx : ∑ l : Fin K, ((l : ℕ) + 1) = K * (K + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i + 1), sum_add_distrib,
        sum_const, card_range, smul_eq_mul, mul_one, sum_range_id]
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self K))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self K))
      have h3 : K * (K - 1) + 2 * K = K * (K + 1) := by
        rcases K with _ | K <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
      omega
    have hprod_eq : ∏ l : Fin K, ((P : ℝ) * δ l) =
        (P : ℝ) ^ K / ((8 * (K : ℝ) ^ 2) ^ K * (Y : ℝ) ^ (K * (K + 1) / 2)) := by
      simp only [δ, mul_one_div, prod_div_distrib, prod_mul_distrib,
        prod_const, card_univ, Fintype.card_fin]
      rw [prod_pow_eq_pow_sum, hsum_idx, mul_pow]
    exact hprod_eq ▸ hge
  let Φ : (Fin K → Fin P) → ℝ := fun q ↦
    ‖weylSum K Y (fun l ↦ ((q l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s) +
      (1 / (Y : ℝ)) * ∑ m ∈ Icc 1 (Y - 1),
        ‖weylSum K m (fun l ↦ ((q l : ℕ) : ℝ) / (P : ℝ))‖ ^ (2 * s)
  have hpt : ∀ n, ∀ a ∈ B n,
      ‖weylSum K Y (α n)‖ ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * Φ (modP a) := by
    intro n a ha
    have hshift_eq : ∀ m : ℕ,
        weylSum K m (fun l ↦ (a l : ℝ) / (P : ℝ)) =
          weylSum K m (fun l ↦ ((modP a l : ℕ) : ℝ) / (P : ℝ)) := fun m ↦ by
      refine weylSum_congr_int_shift fun l ↦ ⟨a l / (P : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (a l) (P : ℤ)
      have hnn : 0 ≤ a l % (P : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP_pos.ne')
      have hcast : ((modP a l : ℕ) : ℝ) = ((a l % (P : ℤ) : ℤ) : ℝ) := by
        dsimp only [modP]; exact_mod_cast Int.toNat_of_nonneg hnn
      have hPpos' : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
      have hdiv' : (P : ℝ) * ((a l / (P : ℤ) : ℤ) : ℝ) +
          ((a l % (P : ℤ) : ℤ) : ℝ) = (a l : ℝ) := by exact_mod_cast hdiv
      rw [hcast]; field_simp [hPpos'.ne']; linarith
    have hpert := norm_weylSum_perturbation_pow_le (by omega) hY1 hs1 (α n)
      (fun l ↦ (a l : ℝ) / (P : ℝ)) fun l ↦ by rw [abs_sub_comm]; exact hB_close n a ha l
    simp_rw [hshift_eq] at hpert; exact hpert
  have hQ_mult : ∀ q : Fin K → Fin P,
      (((Icc (N + 1) M).filter fun n ↦ q ∈ (B n).image modP).card : ℝ) ≤
        (2 : ℝ) ^ (2 * K + 1) :=
    vinogradov_grid_mult_le ht hN hM2N hK hj1 hjK hY1 hP_pos ht_le_Nj hQ_ratio
      (fun _ _ ↦ rfl) hB_close
  have hsum_Φ :
      ∑ q : Fin K → Fin P, Φ q ≤ 2 * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) :=
    vinogradov_sum_Phi_le hY1 hP_pos hP_gt
  have hsum_2s : ∑ n ∈ Icc (N + 1) M, ‖weylSum K Y (α n)‖ ^ (2 * s) ≤
      (2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
        (Y : ℝ) ^ (K * (K + 1) / 2) * (vinogradovCount s K Y : ℝ) := by
    have hstep1 : ∀ n ∈ Icc (N + 1) M,
        ((P : ℝ) ^ K / ((8 * (K : ℝ) ^ 2) ^ K * (Y : ℝ) ^ (K * (K + 1) / 2))) *
          ‖weylSum K Y (α n)‖ ^ (2 * s) ≤
        ∑ q ∈ (B n).image modP, (2 : ℝ) ^ (2 * s) * Φ q := fun n _ ↦ by
      have hcard_im : (((B n).image modP).card : ℝ) = ((B n).card : ℝ) := by
        exact_mod_cast card_image_of_injOn (hB_inj n)
      calc _ ≤ ((B n).card : ℝ) * ‖weylSum K Y (α n)‖ ^ (2 * s) :=
            mul_le_mul_of_nonneg_right (hB_card n) (by positivity)
        _ = ∑ _q ∈ (B n).image modP, ‖weylSum K Y (α n)‖ ^ (2 * s) := by
            rw [sum_const, nsmul_eq_mul, hcard_im]
        _ ≤ ∑ q ∈ (B n).image modP, (2 : ℝ) ^ (2 * s) * Φ q := by
            refine sum_le_sum fun q hq ↦ ?_
            rcases mem_image.mp hq with ⟨a, ha, rfl⟩; exact hpt n a ha
    have hdouble :
        ∑ n ∈ Icc (N + 1) M, ∑ q ∈ (B n).image modP, (2 : ℝ) ^ (2 * s) * Φ q ≤
        (2 : ℝ) ^ (2 * s + 2 * K + 2) * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) := by
      have hswap :
          ∑ n ∈ Icc (N + 1) M, ∑ q ∈ (B n).image modP, (2 : ℝ) ^ (2 * s) * Φ q =
          ∑ q : Fin K → Fin P,
            (((Icc (N + 1) M).filter fun n ↦ q ∈ (B n).image modP).card : ℝ) *
              ((2 : ℝ) ^ (2 * s) * Φ q) := by
        have h1 : ∀ n ∈ Icc (N + 1) M,
            ∑ q ∈ (B n).image modP, (2 : ℝ) ^ (2 * s) * Φ q = ∑ q : Fin K → Fin P,
              if q ∈ (B n).image modP then (2 : ℝ) ^ (2 * s) * Φ q else 0 :=
          fun n _ ↦ by rw [sum_ite_mem, univ_inter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      calc _ ≤ ∑ q : Fin K → Fin P, (2 : ℝ) ^ (2 * K + 1) * ((2 : ℝ) ^ (2 * s) * Φ q) :=
            Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_right (hQ_mult q) (mul_nonneg (by positivity)
                (add_nonneg (by positivity) (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity))))
        _ = (2 : ℝ) ^ (2 * K + 1) * (2 : ℝ) ^ (2 * s) * ∑ q : Fin K → Fin P, Φ q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
        _ ≤ (2 : ℝ) ^ (2 * K + 1) * (2 : ℝ) ^ (2 * s) *
              (2 * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (2 * s + 2 * K + 2) * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) := by
            rw [show (2 : ℝ) ^ (2 * s + 2 * K + 2) =
              (2 : ℝ) ^ (2 * K + 1) * (2 : ℝ) ^ (2 * s) * 2 by
                rw [← pow_add, ← pow_succ]; congr 1; omega]; ring
    have hcomb : ((P : ℝ) ^ K / ((8 * (K : ℝ) ^ 2) ^ K * (Y : ℝ) ^ (K * (K + 1) / 2))) *
        ∑ n ∈ Finset.Icc (N + 1) M, ‖weylSum K Y (α n)‖ ^ (2 * s) ≤
        (2 : ℝ) ^ (2 * s + 2 * K + 2) * (P : ℝ) ^ K * (vinogradovCount s K Y : ℝ) := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hstep1).trans hdouble
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hcomb
    exact le_of_mul_le_mul_left (by linarith :
      (P : ℝ) ^ K * ∑ n ∈ Finset.Icc (N + 1) M, ‖weylSum K Y (α n)‖ ^ (2 * s) ≤
        (P : ℝ) ^ K * ((2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
          (Y : ℝ) ^ (K * (K + 1) / 2) * (vinogradovCount s K Y : ℝ)))
      (pow_pos (Nat.cast_pos.mpr hP_pos) K)
  exact vinogradov_core_finish hN hM2N hK hY1 hr_exp hshift_bound hsum_2s

private lemma vinogradov_logA_bound {L : ℝ} {K r s : ℕ}
    (hL4000 : 4000 ≤ L) (hK10 : 10 ≤ K) (hlogK_le : Real.log K ≤ Real.log L)
    (hr_le : (r : ℝ) ≤ 3 * (K : ℝ) * (Real.log L + 3))
    (hs_ge_K2 : 2 * (K : ℝ) ^ 2 ≤ (s : ℝ)) (h4s_le : 4 * (s : ℝ) ≤ L ^ 2) :
    Real.log ((2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
      (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)) / (2 * (s : ℝ)) ≤
      20 * (K : ℝ) * (Real.log L + 3) ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hK_ge10 : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK10
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by nlinarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hA_log : Real.log ((2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
      (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)) =
      ((2 * s + 2 * K + 2 : ℕ) : ℝ) * Real.log 2 + (K : ℝ) * Real.log (8 * (K : ℝ) ^ 2) +
        ((2 * K ^ 3 + 4 * r * s : ℕ) : ℝ) * Real.log (4 * (s : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4s : Real.log (4 * (s : ℝ)) ≤ 2 * (Real.log L + 3) := by
    calc Real.log (4 * (s : ℝ)) ≤ Real.log (L ^ 2) := Real.log_le_log (by positivity) h4s_le
      _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.log L + 3) := by linarith
  have hlog8K2 : Real.log (8 * (K : ℝ) ^ 2) ≤ 3 * (Real.log L + 3) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    push_cast; linarith
  have h1 : ((2 * s + 2 * K + 2 : ℕ) : ℝ) * Real.log 2 ≤ 4 * (s : ℝ) := by
    have h2K : 2 * (K : ℝ) + 2 ≤ 2 * (s : ℝ) := by nlinarith
    calc ((2 * s + 2 * K + 2 : ℕ) : ℝ) * Real.log 2
        ≤ ((2 * s + 2 * K + 2 : ℕ) : ℝ) * 1 := by gcongr
      _ ≤ 4 * (s : ℝ) := by push_cast; linarith
  have h2 : (K : ℝ) * Real.log (8 * (K : ℝ) ^ 2) ≤ 6 * (s : ℝ) * (Real.log L + 3) := by
    have hK2s : (K : ℝ) ≤ 2 * (s : ℝ) := by nlinarith
    have h8K1 : (1 : ℝ) ≤ 8 * (K : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul hK2s hlog8K2 (Real.log_nonneg h8K1) (by positivity)).trans_eq (by ring)
  have h3 : ((2 * K ^ 3 + 4 * r * s : ℕ) : ℝ) * Real.log (4 * (s : ℝ)) ≤
      28 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) ^ 2 := by
    have hcoeff : ((2 * K ^ 3 + 4 * r * s : ℕ) : ℝ) ≤
        14 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) := by
      push_cast
      have hK3 : 2 * (K : ℝ) ^ 3 ≤ (K : ℝ) * (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs_ge_K2 (by positivity : (0 : ℝ) ≤ K); linarith
      have hKs_le : (K : ℝ) * (s : ℝ) ≤ 2 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) := by
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (Real.log L + 3) by linarith)
          (show (0 : ℝ) ≤ (K : ℝ) * (s : ℝ) by positivity)
        linarith
      have h4rs : 4 * (r : ℝ) * (s : ℝ) ≤ 12 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) := by
        have := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 4 * (s : ℝ) by positivity)
        linarith
      linarith
    have h4s1 : (1 : ℝ) ≤ 4 * (s : ℝ) := by nlinarith
    exact (mul_le_mul hcoeff hlog4s (Real.log_nonneg h4s1) (by positivity)).trans_eq (by ring)
  have h4s' : 4 * (s : ℝ) ≤ 4 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) ^ 2 := by
    have : (1 : ℝ) ≤ (K : ℝ) * (Real.log L + 3) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * (s : ℝ) by positivity); linarith
  have h6s' :
      6 * (s : ℝ) * (Real.log L + 3) ≤ 6 * (K : ℝ) * (s : ℝ) * (Real.log L + 3) ^ 2 := by
    have : (1 : ℝ) ≤ (K : ℝ) * (Real.log L + 3) := by nlinarith
    have := mul_le_mul_of_nonneg_left this
      (show 0 ≤ 6 * (s : ℝ) * (Real.log L + 3) by positivity)
    linarith
  rw [hA_log, div_le_iff₀ h2s_pos]; linarith

private lemma exists_vinogradov_threshold :
    ∃ L₀ ≥ (4000 : ℝ), ∀ L : ℝ, L₀ ≤ L →
      80000 * (Real.log L + 3) ^ 3 ≤ L ^ (1 / 5 : ℝ) ∧
      800 * (Real.log L + 3) ≤ L ^ (2 / 5 : ℝ) ∧
      Real.log 5 + (1 / 5 : ℝ) * Real.log L ≤ Real.log L ∧
      500 * L ^ (3 / 5 : ℝ) ≤ L ^ 2 := by
  have h1 : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L ^ (1 / 15 : ℝ) / 100 := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 15 by norm_num)
    filter_upwards [ho.bound (show (0 : ℝ) < 1 / 100 by norm_num),
      eventually_ge_atTop (1 : ℝ)] with L hL hL1
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hL
    linarith
  have h2 : ∀ᶠ L : ℝ in atTop, (3 : ℝ) ≤ L ^ (1 / 15 : ℝ) / 100 := by
    filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 15 by norm_num)).eventually_ge_atTop
      300] with L hL; linarith
  have h3 : ∀ᶠ L : ℝ in atTop, 4000 ≤ L ∧
      Real.log 5 ≤ (4 / 5 : ℝ) * Real.log L ∧ (500 : ℝ) ≤ L ^ (7 / 5 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4000 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (5 / 4 * Real.log 5),
      (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 5 by norm_num)).eventually_ge_atTop 500]
      with L hL1 hL2 hL3
    exact ⟨hL1, by linarith, hL3⟩
  rcases (Filter.eventually_atTop.mp (h1.and (h2.and h3))) with ⟨M, hM⟩
  refine ⟨max 4000 M, le_max_left _ _, fun L hL ↦ ?_⟩
  rcases hM L ((le_max_right _ _).trans hL) with ⟨hl1, hl2, hL4000, hlog5, hL75⟩
  have hLpos : 0 < L := by linarith
  have hcube : (L ^ (1 / 15 : ℝ)) ^ 3 = L ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
  have h80k : 80000 * (Real.log L + 3) ^ 3 ≤ L ^ (1 / 5 : ℝ) := by
    have ha : Real.log L + 3 ≤ L ^ (1 / 15 : ℝ) / 50 := by linarith
    have hnn : 0 ≤ Real.log L + 3 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)]
    calc 80000 * (Real.log L + 3) ^ 3 ≤ 80000 * (L ^ (1 / 15 : ℝ) / 50) ^ 3 := by gcongr
      _ = (80000 / 125000 : ℝ) * (L ^ (1 / 15 : ℝ)) ^ 3 := by ring
      _ ≤ 1 * L ^ (1 / 5 : ℝ) := by rw [hcube]; gcongr; norm_num
      _ = L ^ (1 / 5 : ℝ) := one_mul _
  have h800 : 800 * (Real.log L + 3) ≤ L ^ (2 / 5 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hsq : 1 ≤ (Real.log L + 3) ^ 2 := by nlinarith
    have hle : 800 * (Real.log L + 3) ≤ 80000 * (Real.log L + 3) ^ 3 := by nlinarith
    have hpow : L ^ (1 / 5 : ℝ) ≤ L ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num)
    linarith
  have h500 : 500 * L ^ (3 / 5 : ℝ) ≤ L ^ 2 := by
    calc 500 * L ^ (3 / 5 : ℝ) ≤ L ^ (7 / 5 : ℝ) * L ^ (3 / 5 : ℝ) := by gcongr
      _ = L ^ ((7 / 5 : ℝ) + 3 / 5) := (Real.rpow_add hLpos _ _).symm
      _ = L ^ 2 := by norm_num
  exact ⟨h80k, h800, by linarith, h500⟩

private lemma vinogradov_term3_bound {L : ℝ} {N K r Y : ℕ}
    (hL4000 : 4000 ≤ L) (hN1 : 1 ≤ N) (hK10 : 10 ≤ K) (hY1 : 1 ≤ Y)
    (h80k : 80000 * (Real.log L + 3) ^ 3 ≤ L ^ (1 / 5 : ℝ))
    (h800 : 800 * (Real.log L + 3) ≤ L ^ (2 / 5 : ℝ))
    (hlog5 : Real.log 5 + (1 / 5 : ℝ) * Real.log L ≤ Real.log L)
    (h500 : 500 * L ^ (3 / 5 : ℝ) ≤ L ^ 2)
    (hlogN_ge : L ^ (4 / 5 : ℝ) ≤ Real.log N)
    (hK_le : (K : ℝ) ≤ 5 * L ^ (1 / 5 : ℝ))
    (hY_le : (Y : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ))
    (hr_def : r = 3 * K * (⌈Real.log K⌉₊ + 2)) :
    let s : ℕ := 2 * K ^ 2 + r * K
    let A : ℝ := (2 : ℝ) ^ (2 * s + 2 * K + 2) * (8 * (K : ℝ) ^ 2) ^ K *
      (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)
    A ^ (1 / (2 * (s : ℝ))) * (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) *
      (Y : ℝ) ^ (1 / (4 * (s : ℝ))) ≤ (N : ℝ) ^ (1 - L ^ (-(4 / 5 : ℝ))) := by
  intro s A
  have hL_pos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN_ge
  have h2s_pos : (0 : ℝ) < 2 * (s : ℝ) := by dsimp only [s]; positivity
  have hA_pos : 0 < A := by dsimp only [A, s]; positivity
  have hK_ge10 : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK10
  have hlogK_le : Real.log K ≤ Real.log L :=
    (Real.log_le_log (by positivity) hK_le).trans <| by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hL_pos]; exact hlog5
  have hr_le : (r : ℝ) ≤ 3 * (K : ℝ) * (Real.log L + 3) := by
    have hceil : (⌈Real.log K⌉₊ : ℝ) < Real.log K + 1 :=
      Nat.ceil_lt_add_one (Real.log_nonneg (by linarith))
    rw [hr_def]; push_cast; nlinarith
  have hs_le : (s : ℝ) ≤ 5 * (K : ℝ) ^ 2 * (Real.log L + 3) := by
    dsimp only [s]; push_cast; nlinarith
  have hs_ge_K2 : 2 * (K : ℝ) ^ 2 ≤ (s : ℝ) := by
    dsimp only [s]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hK2_le : (K : ℝ) ^ 2 ≤ 25 * L ^ (2 / 5 : ℝ) := by
    calc (K : ℝ) ^ 2 ≤ (5 * L ^ (1 / 5 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hK_le 2
      _ = 25 * (L ^ (1 / 5 : ℝ)) ^ 2 := by ring
      _ = 25 * L ^ (2 / 5 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hL_pos.le]; norm_num
  have h4s_le : 4 * (s : ℝ) ≤ L ^ 2 := by
    have hsq : 1 ≤ (Real.log L + 3) ^ 2 := by nlinarith
    have hlog3 : Real.log L + 3 ≤ L ^ (1 / 5 : ℝ) := by nlinarith
    calc 4 * (s : ℝ) ≤ 20 * (K : ℝ) ^ 2 * (Real.log L + 3) := by linarith
      _ ≤ 20 * (25 * L ^ (2 / 5 : ℝ)) * L ^ (1 / 5 : ℝ) := by gcongr
      _ = 500 * (L ^ (2 / 5 : ℝ) * L ^ (1 / 5 : ℝ)) := by ring
      _ = 500 * L ^ (3 / 5 : ℝ) := by rw [← rpow_add hL_pos]; norm_num
      _ ≤ L ^ 2 := h500
  have hlogA_le : Real.log A / (2 * (s : ℝ)) ≤ 20 * (K : ℝ) * (Real.log L + 3) ^ 2 :=
    vinogradov_logA_bound hL4000 hK10 hlogK_le hr_le hs_ge_K2 h4s_le
  have hhalf1 : Real.log A / (2 * (s : ℝ)) ≤ 5 / (32 * (s : ℝ)) * Real.log N := by
    have hK3_le : (K : ℝ) ^ 3 ≤ 125 * L ^ (3 / 5 : ℝ) := by
      calc (K : ℝ) ^ 3 ≤ (5 * L ^ (1 / 5 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hK_le 3
        _ = 125 * (L ^ (1 / 5 : ℝ)) ^ 3 := by ring
        _ = 125 * L ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
    have hK3 : 640 * (K : ℝ) ^ 3 * (Real.log L + 3) ^ 3 ≤ Real.log N := by
      calc 640 * (K : ℝ) ^ 3 * (Real.log L + 3) ^ 3
          ≤ 640 * (125 * L ^ (3 / 5 : ℝ)) * (Real.log L + 3) ^ 3 := by gcongr
        _ = L ^ (3 / 5 : ℝ) * (80000 * (Real.log L + 3) ^ 3) := by ring
        _ ≤ L ^ (3 / 5 : ℝ) * L ^ (1 / 5 : ℝ) := by gcongr
        _ = L ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ Real.log N := hlogN_ge
    have h1 : 20 * (K : ℝ) * (Real.log L + 3) ^ 2 ≤
        Real.log N / (32 * (K : ℝ) ^ 2 * (Real.log L + 3)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.log N / (32 * (K : ℝ) ^ 2 * (Real.log L + 3)) ≤
        5 / (32 * (s : ℝ)) * Real.log N := by
      rw [show 5 / (32 * (s : ℝ)) * Real.log N = Real.log N / (32 / 5 * (s : ℝ)) by
        field_simp [h2s_pos.ne']]
      exact div_le_div_of_nonneg_left hlogN_pos.le (by positivity) (by linarith)
    linarith
  have hhalf2 : L ^ (-(4 / 5 : ℝ)) * Real.log N ≤ 5 / (32 * (s : ℝ)) * Real.log N := by
    have h32s : 32 / 5 * (s : ℝ) ≤ L ^ (4 / 5 : ℝ) := by
      calc 32 / 5 * (s : ℝ) ≤ 32 * (K : ℝ) ^ 2 * (Real.log L + 3) := by linarith
        _ ≤ 32 * (25 * L ^ (2 / 5 : ℝ)) * (Real.log L + 3) := by gcongr
        _ = L ^ (2 / 5 : ℝ) * (800 * (Real.log L + 3)) := by ring
        _ ≤ L ^ (2 / 5 : ℝ) * L ^ (2 / 5 : ℝ) := by gcongr
        _ = L ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    have hinv : L ^ (-(4 / 5 : ℝ)) ≤ 5 / (32 * (s : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le,
        show 5 / (32 * (s : ℝ)) = (32 / 5 * (s : ℝ))⁻¹ by field_simp [h2s_pos.ne']]
      exact inv_anti₀ (by positivity) h32s
    exact mul_le_mul_of_nonneg_right hinv hlogN_pos.le
  have hY_pow : (Y : ℝ) ^ (1 / (4 * (s : ℝ))) ≤ (N : ℝ) ^ (3 / (16 * (s : ℝ))) :=
    (Real.rpow_le_rpow (by positivity) hY_le (by positivity)).trans_eq <| by
      rw [← Real.rpow_mul hNpos.le]; congr 1; ring
  have hcomb_NY : (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) * (Y : ℝ) ^ (1 / (4 * (s : ℝ))) ≤
      (N : ℝ) ^ (1 - 5 / (16 * (s : ℝ))) :=
    (mul_le_mul_of_nonneg_left hY_pow (by positivity)).trans_eq <| by
      rw [← Real.rpow_add hNpos]; congr 1; field_simp [h2s_pos.ne']; ring
  have h516 : 5 / (32 * (s : ℝ)) * Real.log N + 5 / (32 * (s : ℝ)) * Real.log N =
      5 / (16 * (s : ℝ)) * Real.log N := by ring
  calc A ^ (1 / (2 * (s : ℝ))) * (N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) *
        (Y : ℝ) ^ (1 / (4 * (s : ℝ)))
      = A ^ (1 / (2 * (s : ℝ))) *
          ((N : ℝ) ^ (1 - 1 / (2 * (s : ℝ))) * (Y : ℝ) ^ (1 / (4 * (s : ℝ)))) := by ring
    _ ≤ A ^ (1 / (2 * (s : ℝ))) * (N : ℝ) ^ (1 - 5 / (16 * (s : ℝ))) := by gcongr
    _ = Real.exp (Real.log A / (2 * (s : ℝ)) + (1 - 5 / (16 * (s : ℝ))) * Real.log N) := by
        rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hNpos, ← Real.exp_add]
        congr 1; ring
    _ ≤ Real.exp ((1 - L ^ (-(4 / 5 : ℝ))) * Real.log N) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (N : ℝ) ^ (1 - L ^ (-(4 / 5 : ℝ))) := by
        rw [Real.rpow_def_of_pos hNpos]; congr 1; ring

/-- Discrete-grid Vinogradov exponential sum bound for `∑_{N < n ≤ M} n^{-it}` in the range
`exp((log t)^(4/5)) ≤ N ≤ t^(3/5)` with `N < M ≤ 2 N`. -/
theorem exists_norm_sum_cpow_neg_I_le_vinogradov :
    ∃ T₀ ≥ (32 : ℝ), ∀ (t : ℝ) (N M : ℕ), T₀ ≤ t →
      Real.exp ((Real.log t) ^ (4 / 5 : ℝ)) ≤ N → (N : ℝ) ≤ t ^ (3 / 5 : ℝ) →
      N < M → M ≤ 2 * N →
      ‖∑ n ∈ Finset.Icc (N + 1) M, (n : ℂ) ^ (-(I * (t : ℂ)))‖ ≤
        4 * (N : ℝ) ^ (1 - (Real.log t) ^ (-(4 / 5 : ℝ))) := by
  obtain ⟨L₀, hL₀, hthr⟩ := exists_vinogradov_threshold
  refine ⟨max 32 (Real.exp L₀), le_max_left _ _, fun t N M ht hNlo hNhi _ hM2N ↦ ?_⟩
  have ht32 : 32 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := by linarith
  set L : ℝ := Real.log t
  have hL_ge : L₀ ≤ L := by
    have := (le_max_right 32 (Real.exp L₀)).trans ht
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) this
  have ⟨h80k, h800, hlog5, h500⟩ := hthr L hL_ge
  have hL_4000 : 4000 ≤ L := hL₀.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL15_ge : 5 ≤ L ^ (1 / 5 : ℝ) := by
    calc (5 : ℝ) = (3125 : ℝ) ^ (1 / 5 : ℝ) := by
          rw [show (3125 : ℝ) = 5 ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hL45_ge : 10 ≤ L ^ (4 / 5 : ℝ) := by
    have h1 : (5 : ℝ) ^ (4 : ℕ) ≤ (L ^ (1 / 5 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hL15_ge 4
    rw [← Real.rpow_natCast (L ^ (1 / 5 : ℝ)) 4, ← Real.rpow_mul hL_pos.le] at h1
    norm_num at h1; linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNlo
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := (Real.one_le_exp (by linarith)).trans hNlo
    exact_mod_cast this
  have hlogN_ge : L ^ (4 / 5 : ℝ) ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNlo
  have hlogN_le : Real.log N ≤ 3 / 5 * L := by
    have h1 := Real.log_le_log hNpos hNhi; rwa [Real.log_rpow ht_pos] at h1
  have hlogN_pos : 0 < Real.log N := by linarith
  set γ : ℝ := L / Real.log N
  have hγ_lo : 5 / 3 ≤ γ := by dsimp only [γ]; rw [le_div_iff₀ hlogN_pos]; linarith
  have hγ_hi : γ ≤ L ^ (1 / 5 : ℝ) := by
    dsimp only [γ]; rw [div_le_iff₀ hlogN_pos]
    calc L = L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      _ ≤ L ^ (1 / 5 : ℝ) * Real.log N := by gcongr
  set j : ℕ := ⌈γ⌉₊
  have hj2 : 2 ≤ j := by
    have h1 : 1 < j := Nat.lt_ceil.mpr (by norm_num; linarith)
    omega
  have hj_ge : γ ≤ j := Nat.le_ceil γ
  have hj_lt : (j : ℝ) < γ + 1 := Nat.ceil_lt_add_one (by linarith)
  set K : ℕ := ⌈4 * γ⌉₊ + 4
  have hK10 : 10 ≤ K := by
    have h1 : 5 < ⌈4 * γ⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    omega
  have hjK : j ≤ K := by
    have h1 : (j : ℝ) < K := by
      have : 4 * γ ≤ (⌈4 * γ⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    exact_mod_cast h1.le
  have hK_le : (K : ℝ) ≤ 5 * L ^ (1 / 5 : ℝ) := by
    have : (⌈4 * γ⌉₊ : ℝ) < 4 * γ + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [K]; push_cast; linarith
  have hN34_ge : 2 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : Real.exp (3 / 4 * 10) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_le_exp (3 / 4 * 10 : ℝ)]
  set Y : ℕ := ⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have hY1 : 1 ≤ Y := Nat.le_floor (by linarith)
  have hY_le : (Y : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hY_ge : (N : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ Y := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 4 : ℝ)); linarith
  set r : ℕ := 3 * K * (⌈Real.log K⌉₊ + 2)
  have ht_eq_Nγ : t = (N : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos hNpos, show Real.log N * γ = L by
      dsimp only [γ]; field_simp [hlogN_pos.ne'], Real.exp_log ht_pos]
  have ht_le_Nj : t ≤ (N : ℝ) ^ j := by
    rw [ht_eq_Nγ, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hj_ge
  have hQ_ratio : (N : ℝ) ^ (j + 1) / (t * (Y : ℝ) ^ j) ≤ (2 : ℝ) ^ j := by
    have hexp_le : (1 : ℝ) + (j : ℝ) / 4 - γ ≤ 0 := by
      by_cases hγ2 : γ ≤ 2
      · have hj_eq : j = 2 := by
          have : j ≤ 2 := Nat.ceil_le.mpr (by norm_num; exact hγ2); omega
        rw [hj_eq]; push_cast; linarith
      · push Not at hγ2; linarith
    have hYj : (N : ℝ) ^ (3 * (j : ℝ) / 4) / (2 : ℝ) ^ j ≤ (Y : ℝ) ^ j := by
      have h1 := pow_le_pow_left₀ (by positivity) hY_ge j
      rw [div_pow, ← rpow_natCast ((N : ℝ) ^ (3 / 4 : ℝ)), ← rpow_mul hNpos.le] at h1
      exact h1.trans_eq' (by congr 2; ring)
    have hNpow : (N : ℝ) ^ (j + 1) / (t * (N : ℝ) ^ (3 * (j : ℝ) / 4)) ≤ 1 := by
      rw [ht_eq_Nγ, ← rpow_natCast (N : ℝ) (j + 1), ← rpow_add hNpos, ← rpow_sub hNpos]
      refine (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_).trans_eq (rpow_zero _)
      push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hYj (by positivity : 0 ≤ (2 : ℝ) ^ j * t)
    have h2 : (2 : ℝ) ^ j * t * ((N : ℝ) ^ (3 * (j : ℝ) / 4) / (2 : ℝ) ^ j) =
        t * (N : ℝ) ^ (3 * (j : ℝ) / 4) := by field_simp
    rw [h2] at h1
    have h3 : (N : ℝ) ^ (j + 1) ≤ t * (N : ℝ) ^ (3 * (j : ℝ) / 4) := by
      rwa [div_le_one (by positivity)] at hNpow
    linarith
  have htaylor : t * ((Y : ℝ) / (N : ℝ)) ^ (K + 1) ≤ 1 / (N : ℝ) := by
    have hYN : (Y : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [div_le_iff₀ hNpos, ← rpow_add_one hNpos.ne']; norm_num; exact hY_le
    calc t * ((Y : ℝ) / (N : ℝ)) ^ (K + 1)
        ≤ (N : ℝ) ^ γ * ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ (K + 1) := by
          rw [← ht_eq_Nγ]; gcongr
      _ = (N : ℝ) ^ (γ - ((K : ℝ) + 1) / 4) := by
          rw [← rpow_natCast ((N : ℝ) ^ (-(1 / 4 : ℝ))), ← rpow_mul hNpos.le,
            ← rpow_add hNpos]; congr 1; push_cast; ring
      _ ≤ (N : ℝ) ^ (-1 : ℝ) := by
          refine rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) ?_
          have : 4 * γ ≤ (⌈4 * γ⌉₊ : ℝ) := Nat.le_ceil _
          dsimp only [K]; push_cast; linarith
      _ = 1 / (N : ℝ) := by rw [rpow_neg_one, one_div]
  have hr_exp : (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r ≤ 1 / 2 := by
    have hKpos : (0 : ℝ) < K := by positivity
    have h1K : 1 - 1 / (K : ℝ) ≤ Real.exp (-(1 / (K : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (K : ℝ)))]
    have h1K_nn : 0 ≤ 1 - 1 / (K : ℝ) := by
      rw [sub_nonneg, div_le_one hKpos]; exact_mod_cast (by omega : 1 ≤ K)
    have hpow : (1 - 1 / (K : ℝ)) ^ r ≤ Real.exp (-((r : ℝ) / (K : ℝ))) := by
      calc (1 - 1 / (K : ℝ)) ^ r ≤ (Real.exp (-(1 / (K : ℝ)))) ^ r :=
            pow_le_pow_left₀ h1K_nn h1K r
        _ = Real.exp (-((r : ℝ) / (K : ℝ))) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have hrK : 3 * Real.log K ≤ (r : ℝ) / (K : ℝ) := by
      have hdiv : (r : ℝ) / (K : ℝ) = 3 * ((⌈Real.log K⌉₊ : ℝ) + 2) := by
        dsimp only [r]; push_cast; field_simp [hKpos.ne']
      rw [hdiv]; have : Real.log K ≤ (⌈Real.log K⌉₊ : ℝ) := Nat.le_ceil _; linarith
    have hexp_le : Real.exp (-((r : ℝ) / (K : ℝ))) ≤ 1 / (K : ℝ) ^ 3 := by
      calc Real.exp (-((r : ℝ) / (K : ℝ))) ≤ Real.exp (-(3 * Real.log K)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (K : ℝ) ^ 3 := by
            rw [Real.exp_neg, show (3 : ℝ) * Real.log K = (3 : ℕ) * Real.log K by norm_num,
              Real.exp_natCast_mul, Real.exp_log hKpos, one_div]
    calc (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r
        ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 / (K : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp_le) (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have hK10' : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK10
          have hK2 : (K : ℝ) * ((K : ℝ) + 1) ≤ (K : ℝ) ^ 3 := by
            nlinarith [sq_nonneg (K : ℝ)]
          linarith
  have hcore := norm_sum_cpow_neg_I_vinogradov_core (by linarith : 1 ≤ t) hN1 hM2N (by omega)
    (by omega) hjK hY1 ht_le_Nj hQ_ratio htaylor hr_exp
  dsimp only at hcore
  have hL45_inv : L ^ (-(4 / 5 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hL_pos.le, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hterm1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - L ^ (-(4 / 5 : ℝ))) :=
    Real.one_le_rpow (by exact_mod_cast hN1) (by linarith)
  have hterm2 : 2 * (Y : ℝ) ≤ 2 * (N : ℝ) ^ (1 - L ^ (-(4 / 5 : ℝ))) := by
    gcongr; exact hY_le.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith))
  have hterm3 := vinogradov_term3_bound hL_4000 hN1 hK10 hY1 h80k h800 hlog5 h500 hlogN_ge hK_le
    hY_le rfl
  dsimp only at hterm3
  linarith

end RiemannZeta
