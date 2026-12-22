module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.WindowedPerron
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroFreeRegion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

/-!
# Dyadic Zero-Sum Bounds and Asymptotic Chebyshev Lower Bound

This module develops dyadic summation bounds over nontrivial zeros of $\zeta(s)$, fixed-point
upper-bound wrappers (`expNegUp`, `logNatHi`, `zeroCountUp`) for certified zero sums, the low-zero
bound below $T_0 = 4005 / 2$, and the asymptotic Chebyshev lower bound
$\theta(x) \ge x (1 - 19 / (20 \log x))$ for $\log x \ge 2000$.
-/

open Real Complex Set Filter Finset
open MeromorphicOn (divisor)
open TauCeti.LFunctions (zetaEntireCompletion re_mem_Ioo_of_zetaEntireCompletion_eq_zero)

namespace Nat.ExplicitPrimeAbundancy

/-! ### Elementary Zero-Count and Dyadic Summation Bounds -/

private lemma zetaZeroCountPos_le_div_six {T : ℝ} (hT : 2000 ≤ T) :
    (zetaZeroCountPos T : ℝ) ≤ T * Real.log T / 6 := by
  have h1 := zetaZeroCountPos_le (by linarith : (1 : ℝ) ≤ T)
  have hpi : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hratio : (T + 38.15) / (2 * Real.pi) ≤ T / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog6 : (1 : ℝ) < Real.log 6 := by
    have h4 : (4 : ℝ) ≤ 6 := by norm_num
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
  have hlog_le : Real.log ((T + 38.15) / (2 * Real.pi)) - 1 ≤ Real.log T - 2 := by
    have hle := Real.log_le_log (by positivity) hratio
    have hdiv6 : Real.log (T / 6) = Real.log T - Real.log 6 :=
      Real.log_div (by linarith) (by norm_num)
    linarith
  have hT_log : (2 : ℝ) ≤ Real.log T := by
    have hle := Real.log_le_log (by norm_num) (by linarith : (16 : ℝ) ≤ T)
    have hl16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hW_le : T + 38.15 ≤ (615 / 600 : ℝ) * T := by linarith
  have hmul : (T + 38.15) * (Real.log ((T + 38.15) / (2 * Real.pi)) - 1) ≤
      ((615 / 600 : ℝ) * T) * (Real.log T - 2) := by
    calc (T + 38.15) * (Real.log ((T + 38.15) / (2 * Real.pi)) - 1)
        ≤ (T + 38.15) * (Real.log T - 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by linarith)
      _ ≤ ((615 / 600 : ℝ) * T) * (Real.log T - 2) :=
          mul_le_mul_of_nonneg_right hW_le (by linarith)
  have hdiv : (((615 / 600 : ℝ) * T) * (Real.log T - 2) + 23) / 6.15 ≤
      T * Real.log T / 6 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6.15)]
    linarith
  exact h1.trans ((div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans hdiv)

private lemma zetaZeroCountAbs_cast_eq (T : ℝ) :
    (∑ ρ ∈ zetaZeroFinsetAbs T, ((divisor zetaEntireCompletion univ ρ).toNat : ℝ)) =
      2 * (zetaZeroCountPos T : ℝ) := by
  have h1 : (∑ ρ ∈ zetaZeroFinsetAbs T, (divisor zetaEntireCompletion univ ρ).toNat) =
      zetaZeroCountAbs T := rfl
  rw [← Nat.cast_sum, h1, zetaZeroCountAbs_eq_two_mul T, Nat.cast_mul, Nat.cast_ofNat]

private lemma sum_shell_mult {A B : ℝ} (hAB : A ≤ B) :
    (∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A,
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ)) =
      2 * ((zetaZeroCountPos B : ℝ) - (zetaZeroCountPos A : ℝ)) := by
  have hsub : zetaZeroFinsetAbs A ⊆ zetaZeroFinsetAbs B := by
    intro ρ hρ
    rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢
    exact hρ.trans hAB
  have hadd := Finset.sum_sdiff
    (f := fun ρ : zetaZeroSupport ↦ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ)) hsub
  rw [zetaZeroCountAbs_cast_eq A, zetaZeroCountAbs_cast_eq B] at hadd
  linarith

public theorem sum_shell_le {A B C : ℝ} {f : zetaZeroSupport → ℝ} (hAB : A ≤ B)
    (hf : ∀ ρ : zetaZeroSupport, A < |(ρ : ℂ).im| → |(ρ : ℂ).im| ≤ B → f ρ ≤ C) :
    (∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A,
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * f ρ) ≤
      2 * ((zetaZeroCountPos B : ℝ) - (zetaZeroCountPos A : ℝ)) * C := by
  calc (∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A,
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * f ρ)
      ≤ ∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A,
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * C := by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff, not_le] at hρ
        exact mul_le_mul_of_nonneg_left (hf ρ hρ.2 hρ.1) (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A,
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ)) * C := by
        rw [← Finset.sum_mul]
    _ = 2 * ((zetaZeroCountPos B : ℝ) - (zetaZeroCountPos A : ℝ)) * C := by
        rw [sum_shell_mult hAB]

public theorem sum_finset_sdiff_chain {m : ℕ} (T : ℕ → ℝ) (hmono : ∀ k < m, T k ≤ T (k + 1))
    (g : zetaZeroSupport → ℝ) :
    (∑ ρ ∈ zetaZeroFinsetAbs (T m) \ zetaZeroFinsetAbs (T 0), g ρ) =
      ∑ k ∈ Finset.range m,
        ∑ ρ ∈ zetaZeroFinsetAbs (T (k + 1)) \ zetaZeroFinsetAbs (T k), g ρ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle0m : T 0 ≤ T m := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk =>
        exact (ihk fun j hj ↦ hmono j (by omega)).trans (hmono k (by omega))
    have hsub1 : zetaZeroFinsetAbs (T 0) ⊆ zetaZeroFinsetAbs (T m) := by
      intro ρ hρ; rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢; exact hρ.trans hle0m
    have hsub2 : zetaZeroFinsetAbs (T m) ⊆ zetaZeroFinsetAbs (T (m + 1)) := by
      intro ρ hρ; rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢; exact hρ.trans (hmono m (by omega))
    have hsub0 : zetaZeroFinsetAbs (T 0) ⊆ zetaZeroFinsetAbs (T (m + 1)) := hsub1.trans hsub2
    have h1 := Finset.sum_sdiff (f := g) hsub1
    have h2 := Finset.sum_sdiff (f := g) hsub2
    have h0 := Finset.sum_sdiff (f := g) hsub0
    rw [Finset.sum_range_succ, ← ih (fun k hk ↦ hmono k (by omega))]
    linarith

public theorem sum_telescoping_diff {m : ℕ} (a w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), (a (k + 1) - a k) * w k) =
      a (m + 1) * w m - a 0 * w 0 +
        ∑ k ∈ Finset.range m, a (k + 1) * (w k - w (k + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma geom_sum_one_eighth (K : ℕ) :
    (∑ k ∈ Finset.range K, (1 / 8 : ℝ) ^ (k + 1)) ≤ 1 / 7 := by
  have hid : (∑ k ∈ Finset.range K, (1 / 8 : ℝ) ^ (k + 1)) =
      (1 - (1 / 8 : ℝ) ^ K) / 7 := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hid]
  have hpos : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ K := by positivity
  linarith

private lemma geom_weighted_sum_one_eighth (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) ≤ 8 / 49 := by
  have hid : (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) =
      8 / 49 - (7 * (K : ℝ) + 8) / 49 * (1 / 8 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hid]
  have hpos : (0 : ℝ) ≤ (7 * (K : ℝ) + 8) / 49 * (1 / 8 : ℝ) ^ K := by positivity
  linarith

private lemma tsum_split_zetaZero {f : zetaZeroSupport → ℝ} (hf_nn : ∀ ρ, 0 ≤ f ρ)
    (hf_sum : Summable f) (A : ℝ) :
    (∑' ρ : zetaZeroSupport, f ρ) =
      (∑ ρ ∈ zetaZeroFinsetAbs A, f ρ) +
        ∑' ρ : zetaZeroSupport, if A < |(ρ : ℂ).im| then f ρ else 0 := by
  let g1 : zetaZeroSupport → ℝ := fun ρ ↦ if ρ ∈ zetaZeroFinsetAbs A then f ρ else 0
  let g2 : zetaZeroSupport → ℝ := fun ρ ↦ if A < |(ρ : ℂ).im| then f ρ else 0
  have hsplit : f = fun ρ ↦ g1 ρ + g2 ρ := by
    ext ρ
    dsimp [g1, g2]
    by_cases hle : |(ρ : ℂ).im| ≤ A
    · have hm : ρ ∈ zetaZeroFinsetAbs A := mem_zetaZeroFinsetAbs_iff.mpr hle
      have hnot : ¬(A < |(ρ : ℂ).im|) := not_lt.mpr hle
      simp only [hm, ↓reduceIte, hnot, add_zero]
    · have hm : ρ ∉ zetaZeroFinsetAbs A := by rw [mem_zetaZeroFinsetAbs_iff]; exact hle
      have hlt : A < |(ρ : ℂ).im| := lt_of_not_ge hle
      simp [hm, hlt]
  have hg1_sum : Summable g1 :=
    Summable.of_nonneg_of_le (fun ρ ↦ by dsimp [g1]; split_ifs <;> [exact hf_nn ρ; exact le_rfl])
      (fun ρ ↦ by dsimp [g1]; split_ifs <;> [exact le_rfl; exact hf_nn ρ]) hf_sum
  have hg2_sum : Summable g2 :=
    Summable.of_nonneg_of_le (fun ρ ↦ by dsimp [g2]; split_ifs <;> [exact hf_nn ρ; exact le_rfl])
      (fun ρ ↦ by dsimp [g2]; split_ifs <;> [exact le_rfl; exact hf_nn ρ]) hf_sum
  have hg1_eq : (∑' ρ : zetaZeroSupport, g1 ρ) = ∑ ρ ∈ zetaZeroFinsetAbs A, f ρ := by
    rw [tsum_eq_sum (s := zetaZeroFinsetAbs A)]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ by simp only [g1, hρ, ↓reduceIte]
    · intro ρ hρ; simp only [g1, hρ, ↓reduceIte]
  conv_lhs => rw [hsplit]
  rw [hg1_sum.tsum_add hg2_sum, hg1_eq]

public theorem tsum_split_zetaZero_two {f : zetaZeroSupport → ℝ} (hf_nn : ∀ ρ, 0 ≤ f ρ)
    (hf_sum : Summable f) {A B : ℝ} (hAB : A ≤ B) :
    (∑' ρ : zetaZeroSupport, if A < |(ρ : ℂ).im| then f ρ else 0) =
      (∑ ρ ∈ zetaZeroFinsetAbs B \ zetaZeroFinsetAbs A, f ρ) +
        ∑' ρ : zetaZeroSupport, if B < |(ρ : ℂ).im| then f ρ else 0 := by
  have h1 := tsum_split_zetaZero hf_nn hf_sum A
  have h2 := tsum_split_zetaZero hf_nn hf_sum B
  have hsub : zetaZeroFinsetAbs A ⊆ zetaZeroFinsetAbs B := by
    intro ρ hρ; rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢; exact hρ.trans hAB
  have hsdiff := Finset.sum_sdiff (f := f) hsub
  linarith

private lemma summable_tail_inv_pow_four {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : zetaZeroSupport ↦
      if T < |(ρ : ℂ).im| then
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
      else 0) := by
  refine Summable.of_nonneg_of_le (fun ρ ↦ by split_ifs <;> positivity) (fun ρ ↦ ?_)
    summable_zetaZeroMult_div_norm_sq
  split_ifs with hgt
  · have hre := mem_Ioo.mp (re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
    have hnorm_le : ‖(ρ : ℂ)‖ ^ 2 ≤ 2 * |(ρ : ℂ).im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
      have hγ1 : 1 ≤ (ρ : ℂ).im ^ 2 := by nlinarith [sq_abs (ρ : ℂ).im]
      nlinarith
    have h2 : 2 ≤ |(ρ : ℂ).im| ^ 2 := by nlinarith
    have h4 : ‖(ρ : ℂ)‖ ^ 2 ≤ |(ρ : ℂ).im| ^ 4 := by nlinarith
    have hnorm_pos : 0 < ‖(ρ : ℂ)‖ ^ 2 := by
      have : (0 : ℝ) < |(ρ : ℂ).im| := by linarith
      have := lt_of_lt_of_le this (Complex.abs_im_le_norm (ρ : ℂ))
      positivity
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnorm_pos h4
  · positivity

private lemma norm_hannKernel_div_le_tail {h : ℝ} (hh : 0 < h) {ρ : zetaZeroSupport}
    (hγ : 2 * (2 * Real.pi / h) + 2 < |(ρ : ℂ).im|) :
    ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤
      (4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) / |(ρ : ℂ).im| ^ 4 := by
  set w : ℝ := 2 * Real.pi / h
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hρ := mem_Ioo.mp (re_mem_Ioo_of_zetaEntireCompletion_eq_zero
    (mem_zetaZeroSupport_iff.mp ρ.property))
  have him_sq : w ^ 2 + 1 < (ρ : ℂ).im ^ 2 := by
    rw [← sq_abs (ρ : ℂ).im]; nlinarith
  have hkern := norm_hannKernel_div_le_of_im_gt hh hρ.1.le hρ.2.le him_sq
  have hden_ge : (3 / 4 : ℝ) * (ρ : ℂ).im ^ 2 ≤ (ρ : ℂ).im ^ 2 - w ^ 2 - 1 := by
    rw [← sq_abs (ρ : ℂ).im]; nlinarith
  calc ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖
      ≤ (w ^ 3 / Real.pi) / ((ρ : ℂ).im ^ 2 * ((ρ : ℂ).im ^ 2 - w ^ 2 - 1)) := hkern
    _ ≤ (w ^ 3 / Real.pi) / ((ρ : ℂ).im ^ 2 * ((3 / 4 : ℝ) * (ρ : ℂ).im ^ 2)) := by
        have him_pos : 0 < (ρ : ℂ).im ^ 2 := by nlinarith
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)
    _ = (4 / 3 : ℝ) * (w ^ 3 / Real.pi) / |(ρ : ℂ).im| ^ 4 := by
        rw [show |(ρ : ℂ).im| ^ 4 = ((ρ : ℂ).im ^ 2) ^ 2 by rw [← sq_abs (ρ : ℂ).im]; ring]
        ring

public theorem summable_hannKernel_zero_term {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    Summable (fun ρ : zetaZeroSupport ↦
      ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
        x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := by
  set w : ℝ := 2 * Real.pi / h
  set T : ℝ := max 2000 (2 * w + 2)
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_left _ _)
  have hTw : 2 * w + 2 ≤ T := le_max_right _ _
  let f : zetaZeroSupport → ℝ := fun ρ ↦
    ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
      x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
  refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity)
    (f := fun ρ ↦
      (if ρ ∈ zetaZeroFinsetAbs T then f ρ else 0) +
        (x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi))) *
          (if T < |(ρ : ℂ).im| then
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
          else 0))
    (fun ρ ↦ ?_) ((summable_of_ne_finset_zero (s := zetaZeroFinsetAbs T)
      (fun ρ hρ ↦ by simp [hρ])).add ((summable_tail_inv_pow_four hT2).mul_left _))
  by_cases hle : |(ρ : ℂ).im| ≤ T
  · have hm : ρ ∈ zetaZeroFinsetAbs T := mem_zetaZeroFinsetAbs_iff.mpr hle
    have hnot : ¬(T < |(ρ : ℂ).im|) := not_lt.mpr hle
    simp only [hm, ↓reduceIte, hnot, mul_zero, add_zero]
    exact le_rfl
  · have hm : ρ ∉ zetaZeroFinsetAbs T := by rw [mem_zetaZeroFinsetAbs_iff]; exact hle
    have hgt : T < |(ρ : ℂ).im| := lt_of_not_ge hle
    simp only [hm, ↓reduceIte, hgt, zero_add]
    have hρ := mem_Ioo.mp (re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
    have hkern := norm_hannKernel_div_le_tail hh (by linarith : 2 * w + 2 < |(ρ : ℂ).im|)
    have hxr : x ^ (ρ : ℂ).re ≤ x := by
      calc x ^ (ρ : ℂ).re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hρ.2.le
        _ = x := Real.rpow_one x
    calc ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
            x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
        ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
            x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi) / |(ρ : ℂ).im| ^ 4) := by
          gcongr
      _ = x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
            (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4) := by
          ring

private lemma tsum_tail_inv_pow_four_le {T : ℝ} (hT : 2000 ≤ T) :
    (∑' ρ : zetaZeroSupport,
        if T < |(ρ : ℂ).im| then
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
        else 0) ≤
      (5 * Real.log T + 4) / (7 * T ^ 3) := by
  let g : zetaZeroSupport → ℝ := fun ρ ↦
    if T < |(ρ : ℂ).im| then
      ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
    else 0
  have hg_nn : ∀ ρ, 0 ≤ g ρ := fun ρ ↦ by dsimp [g]; split_ifs <;> positivity
  set B : ℝ := (5 * Real.log T + 4) / (7 * T ^ 3)
  have hfin : ∀ s : Finset zetaZeroSupport, (∑ ρ ∈ s, g ρ) ≤ B := by
    intro s
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hTpos : 0 < T := by linarith
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    set M : ℝ := ∑ ρ ∈ s, |(ρ : ℂ).im|
    obtain ⟨K, hK⟩ := exists_nat_gt
      (max 1 (max (M / T) ((16 * (Real.log T + 1) / (3 * T ^ 3)) / ε)))
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      exact_mod_cast this.le
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hpow_ge : (K' + 1 : ℝ) ≤ (2 : ℝ) ^ (K' + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K' + 1)).le
    have hM_le : M ≤ T * (2 : ℝ) ^ (K' + 1) := by
      have h1 : M / T ≤ (K' + 1 : ℝ) := by
        have := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hK
        exact_mod_cast this.le
      calc M = T * (M / T) := by field_simp [hTpos.ne']
        _ ≤ T * (K' + 1 : ℝ) := mul_le_mul_of_nonneg_left h1 hTpos.le
        _ ≤ T * (2 : ℝ) ^ (K' + 1) := mul_le_mul_of_nonneg_left hpow_ge hTpos.le
    let Tk : ℕ → ℝ := fun k ↦ T * (2 : ℝ) ^ k
    have hTk_mono : ∀ k < K' + 1, Tk k ≤ Tk (k + 1) := fun k _ ↦ by
      dsimp [Tk]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hs_le : (∑ ρ ∈ s, g ρ) ≤
        ∑ ρ ∈ zetaZeroFinsetAbs (Tk (K' + 1)) \ zetaZeroFinsetAbs (Tk 0),
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im| ^ 4) := by
      have hsub : s.filter (fun ρ : zetaZeroSupport ↦ T < |(ρ : ℂ).im|) ⊆
          zetaZeroFinsetAbs (Tk (K' + 1)) \ zetaZeroFinsetAbs (Tk 0) := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff, not_le]
        have hleM : |(ρ : ℂ).im| ≤ M :=
          Finset.single_le_sum (f := fun z : zetaZeroSupport ↦ |(z : ℂ).im|)
            (fun _ _ ↦ abs_nonneg _) hρ.1
        exact ⟨hleM.trans hM_le, by simpa [Tk] using hρ.2⟩
      calc (∑ ρ ∈ s, g ρ)
          = ∑ ρ ∈ s.filter (fun ρ : zetaZeroSupport ↦ T < |(ρ : ℂ).im|),
              ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im| ^ 4) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            dsimp [g]; split_ifs <;> ring
        _ ≤ ∑ ρ ∈ zetaZeroFinsetAbs (Tk (K' + 1)) \ zetaZeroFinsetAbs (Tk 0),
              ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im| ^ 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ ↦ by positivity
    rw [sum_finset_sdiff_chain Tk hTk_mono] at hs_le
    let a : ℕ → ℝ := fun k ↦ (zetaZeroCountPos (Tk k) : ℝ)
    let w : ℕ → ℝ := fun k ↦ 1 / (Tk k) ^ 4
    have hshell : (∑ k ∈ Finset.range (K' + 1),
          ∑ ρ ∈ zetaZeroFinsetAbs (Tk (k + 1)) \ zetaZeroFinsetAbs (Tk k),
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im| ^ 4)) ≤
        2 * ∑ k ∈ Finset.range (K' + 1), (a (k + 1) - a k) * w k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hle := sum_shell_le (f := fun ρ ↦ 1 / |(ρ : ℂ).im| ^ 4)
        (hTk_mono k (Finset.mem_range.mp hk)) (C := w k) fun ρ hgt _ ↦ by
          have hTk_pos : 0 < Tk k := by dsimp [Tk]; positivity
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ hTk_pos.le hgt.le 4)
      calc _ ≤ 2 * (a (k + 1) - a k) * w k := hle
        _ = 2 * ((a (k + 1) - a k) * w k) := by ring
    rw [sum_telescoping_diff a w] at hshell
    have ha_le : ∀ k : ℕ, a k ≤ Tk k * (Real.log T + (k : ℝ) * Real.log 2) / 6 := by
      intro k
      have hge : 2000 ≤ Tk k := by
        dsimp [Tk]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have h1 := zetaZeroCountPos_le_div_six hge
      have hlog : Real.log (Tk k) = Real.log T + (k : ℝ) * Real.log 2 := by
        dsimp [Tk]
        rw [Real.log_mul hTpos.ne' (by positivity), Real.log_pow]
      rwa [hlog] at h1
    have hsum_mid : 2 * (∑ k ∈ Finset.range K', a (k + 1) * (w k - w (k + 1))) ≤ B := by
      have hterm : ∀ k ∈ Finset.range K',
          2 * (a (k + 1) * (w k - w (k + 1))) ≤
            (5 * Real.log T / T ^ 3) * (1 / 8 : ℝ) ^ (k + 1) +
            (5 * Real.log 2 / T ^ 3) * (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) := by
        intro k _
        have hdiff : w k - w (k + 1) = 15 / (Tk (k + 1)) ^ 4 := by
          dsimp [w, Tk]; rw [pow_succ]; field_simp [hTpos.ne']; ring
        have hdiff_nn : 0 ≤ w k - w (k + 1) := by rw [hdiff]; dsimp [Tk]; positivity
        have h1 := mul_le_mul_of_nonneg_right (ha_le (k + 1)) hdiff_nn
        have hsim : 2 * ((Tk (k + 1) * (Real.log T + ((k + 1 : ℕ) : ℝ) * Real.log 2) / 6) *
              (15 / (Tk (k + 1)) ^ 4)) =
            (5 * Real.log T / T ^ 3) * (1 / 8 : ℝ) ^ (k + 1) +
            (5 * Real.log 2 / T ^ 3) * (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) := by
          dsimp [Tk]
          have h2pow : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          have h8pow : ((1 / 8 : ℝ) ^ (k + 1)) = 1 / ((2 : ℝ) ^ (k + 1)) ^ 3 := by
            rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h8pow]
          field_simp [hTpos.ne', h2pow]
          ring
        rw [hdiff] at h1 ⊢
        linarith
      calc 2 * (∑ k ∈ Finset.range K', a (k + 1) * (w k - w (k + 1)))
          = ∑ k ∈ Finset.range K', 2 * (a (k + 1) * (w k - w (k + 1))) := by rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ Finset.range K',
              ((5 * Real.log T / T ^ 3) * (1 / 8 : ℝ) ^ (k + 1) +
               (5 * Real.log 2 / T ^ 3) * (((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1))) :=
            Finset.sum_le_sum hterm
        _ = (5 * Real.log T / T ^ 3) * (∑ k ∈ Finset.range K', (1 / 8 : ℝ) ^ (k + 1)) +
            (5 * Real.log 2 / T ^ 3) *
              (∑ k ∈ Finset.range K', ((k + 1 : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (5 * Real.log T / T ^ 3) * (1 / 7) + (5 * Real.log 2 / T ^ 3) * (8 / 49) := by
            gcongr
            · exact geom_sum_one_eighth K'
            · exact geom_weighted_sum_one_eighth K'
        _ ≤ B := by
            dsimp [B]
            have hl2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
            have hT3 : 0 < T ^ 3 := by positivity
            rw [show (5 * Real.log T + 4) / (7 * T ^ 3) =
                (5 * Real.log T / T ^ 3) * (1 / 7) + (4 / 7) / T ^ 3 by ring]
            have hcmp : (5 * Real.log 2 / T ^ 3) * (8 / 49) ≤ (4 / 7) / T ^ 3 := by
              rw [show (5 * Real.log 2 / T ^ 3) * (8 / 49) = (40 / 49 * Real.log 2) / T ^ 3 by ring]
              exact div_le_div_of_nonneg_right (by linarith) hT3.le
            linarith
    have hbdry : 2 * (a (K' + 1) * w K') ≤ ε := by
      have hw_nn : 0 ≤ w K' := by dsimp [w, Tk]; positivity
      have h1 := mul_le_mul_of_nonneg_right (ha_le (K' + 1)) hw_nn
      have h2pow : (2 : ℝ) ^ K' ≠ 0 := by positivity
      have heq : 2 * ((Tk (K' + 1) * (Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2) / 6) *
            w K') =
          (16 / (3 * T ^ 3)) * (Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2) /
            ((2 : ℝ) ^ (K' + 1)) ^ 3 := by
        dsimp [Tk, w]; rw [pow_succ]; field_simp [hTpos.ne', h2pow]; ring
      have hnum_le : Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2 ≤
          (Real.log T + 1) * ((K' + 1 : ℕ) : ℝ) := by
        have hkge : (1 : ℝ) ≤ ((K' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K'
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith
      have hden_ge : ((K' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (K' + 1) ≤ ((2 : ℝ) ^ (K' + 1)) ^ 3 := by
        have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (K' + 1) := one_le_pow₀ (by norm_num)
        have hkp : ((K' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K' + 1) := by push_cast; exact hpow_ge
        have hsq : ((2 : ℝ) ^ (K' + 1)) ^ 2 ≤ ((2 : ℝ) ^ (K' + 1)) ^ 3 := by nlinarith
        calc ((K' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (K' + 1)
            ≤ (2 : ℝ) ^ (K' + 1) * (2 : ℝ) ^ (K' + 1) :=
              mul_le_mul_of_nonneg_right hkp (by positivity)
          _ = ((2 : ℝ) ^ (K' + 1)) ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ (K' + 1)) ^ 3 := hsq
      have hbound1 : (16 / (3 * T ^ 3)) * (Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2) /
            ((2 : ℝ) ^ (K' + 1)) ^ 3 ≤
          (16 * (Real.log T + 1) / (3 * T ^ 3)) / (2 : ℝ) ^ (K' + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h16_eq : 16 * (Real.log T + 1) / (3 * T ^ 3) =
            (16 / (3 * T ^ 3)) * (Real.log T + 1) := by ring
        rw [h16_eq]
        calc (16 / (3 * T ^ 3)) * (Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2) *
              (2 : ℝ) ^ (K' + 1)
            ≤ (16 / (3 * T ^ 3)) * ((Real.log T + 1) * ((K' + 1 : ℕ) : ℝ)) *
                (2 : ℝ) ^ (K' + 1) := by gcongr
          _ = (16 / (3 * T ^ 3)) * (Real.log T + 1) *
                (((K' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (K' + 1)) := by ring
          _ ≤ (16 / (3 * T ^ 3)) * (Real.log T + 1) * ((2 : ℝ) ^ (K' + 1)) ^ 3 := by gcongr
      have hbound2 : (16 * (Real.log T + 1) / (3 * T ^ 3)) / (2 : ℝ) ^ (K' + 1) ≤ ε := by
        have hK_eps : (16 * (Real.log T + 1) / (3 * T ^ 3)) / ε ≤ (K' + 1 : ℝ) := by
          have := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hK
          exact_mod_cast this.le
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hε] at hK_eps
        calc 16 * (Real.log T + 1) / (3 * T ^ 3)
            ≤ ε * (K' + 1 : ℝ) := by linarith
          _ ≤ ε * (2 : ℝ) ^ (K' + 1) := mul_le_mul_of_nonneg_left hpow_ge hε.le
      have hle' : 2 * (a (K' + 1) * w K') ≤
          2 * ((Tk (K' + 1) * (Real.log T + ((K' + 1 : ℕ) : ℝ) * Real.log 2) / 6) * w K') := by
        linarith
      linarith
    have ha0w0 : 0 ≤ a 0 * w 0 := by dsimp [a, w, Tk]; positivity
    linarith
  exact Real.tsum_le_of_sum_le hg_nn hfin

private lemma sum_band_inv_im_le {U : ℝ} (hU : 4005 / 2 ≤ U) :
    (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs (4005 / 2),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im|) ≤
      (Real.log U) ^ 2 := by
  set T0 : ℝ := 4005 / 2
  have hT0pos : 0 < T0 := by dsimp [T0]; norm_num
  have hUpos : 0 < U := by linarith
  set q : ℕ := ⌊U / T0⌋₊
  have hq1 : 1 ≤ q := Nat.le_floor (by simpa using (one_le_div hT0pos).mpr hU)
  set k0 : ℕ := Nat.log 2 q
  let Tk : ℕ → ℝ := fun k ↦ T0 * (2 : ℝ) ^ k
  have hTk_mono : ∀ k < k0 + 1, Tk k ≤ Tk (k + 1) := fun k _ ↦ by
    dsimp [Tk]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  have hTk0_le : Tk k0 ≤ U := by
    have hpow : (2 : ℕ) ^ k0 ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hqle : (q : ℝ) ≤ U / T0 := Nat.floor_le (by positivity)
    have hpowR : (2 : ℝ) ^ k0 ≤ (q : ℝ) := by exact_mod_cast hpow
    calc Tk k0 = T0 * (2 : ℝ) ^ k0 := rfl
      _ ≤ T0 * (U / T0) := mul_le_mul_of_nonneg_left (hpowR.trans hqle) hT0pos.le
      _ = U := by field_simp [hT0pos.ne']
  have hU_le_Tk1 : U ≤ Tk (k0 + 1) := by
    have hlt : q < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hqgt : U / T0 < (q : ℝ) + 1 := Nat.lt_floor_add_one (U / T0)
    have hpowR : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (k0 + 1) := by exact_mod_cast hlt
    calc U = T0 * (U / T0) := by field_simp [hT0pos.ne']
      _ ≤ T0 * ((2 : ℝ) ^ (k0 + 1)) := mul_le_mul_of_nonneg_left (hqgt.le.trans hpowR) hT0pos.le
  have hsub : zetaZeroFinsetAbs U \ zetaZeroFinsetAbs T0 ⊆
      zetaZeroFinsetAbs (Tk (k0 + 1)) \ zetaZeroFinsetAbs (Tk 0) := by
    intro ρ hρ
    rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff] at hρ ⊢
    exact ⟨hρ.1.trans hU_le_Tk1, by simpa [Tk] using hρ.2⟩
  have hstep1 : (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs T0,
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im|) ≤
      ∑ ρ ∈ zetaZeroFinsetAbs (Tk (k0 + 1)) \ zetaZeroFinsetAbs (Tk 0),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im|) := by
    calc (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs T0,
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im|)
        = ∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs T0,
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im|) := by
          refine Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [sum_finset_sdiff_chain Tk hTk_mono] at hstep1
  let a : ℕ → ℝ := fun k ↦ (zetaZeroCountPos (Tk k) : ℝ)
  let w : ℕ → ℝ := fun k ↦ 1 / Tk k
  have hstep2 : (∑ k ∈ Finset.range (k0 + 1),
        ∑ ρ ∈ zetaZeroFinsetAbs (Tk (k + 1)) \ zetaZeroFinsetAbs (Tk k),
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im|)) ≤
      2 * ∑ k ∈ Finset.range (k0 + 1), (a (k + 1) - a k) * w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hle := sum_shell_le (f := fun ρ ↦ 1 / |(ρ : ℂ).im|)
      (hTk_mono k (Finset.mem_range.mp hk)) (C := w k) fun ρ hgt _ ↦ by
        have hTk_pos : 0 < Tk k := by dsimp [Tk]; positivity
        exact one_div_le_one_div_of_le hTk_pos hgt.le
    calc _ ≤ 2 * (a (k + 1) - a k) * w k := hle
      _ = 2 * ((a (k + 1) - a k) * w k) := by ring
  rw [sum_telescoping_diff a w] at hstep2
  have ha_le : ∀ k : ℕ, a k ≤ Tk k * Real.log (Tk k) / 6 := fun k ↦ by
    refine zetaZeroCountPos_le_div_six ?_
    dsimp [Tk, T0]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hlogU_ge : (6.9 : ℝ) ≤ Real.log U := by
    have h1024 : (1024 : ℝ) ≤ U := by dsimp [T0] at hU; linarith
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num) h1024, Real.log_two_gt_d9]
  have hmid : 2 * (∑ k ∈ Finset.range k0, a (k + 1) * (w k - w (k + 1))) ≤
      (1 / 3 : ℝ) * (k0 : ℝ) * Real.log U := by
    calc 2 * (∑ k ∈ Finset.range k0, a (k + 1) * (w k - w (k + 1)))
        = ∑ k ∈ Finset.range k0, 2 * (a (k + 1) * (w k - w (k + 1))) := by rw [Finset.mul_sum]
      _ ≤ ∑ _k ∈ Finset.range k0, ((1 / 3 : ℝ) * Real.log U) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < k0 := Finset.mem_range.mp hk
          have hTk1_le : Tk (k + 1) ≤ U := by
            have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k0 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            calc Tk (k + 1) = T0 * (2 : ℝ) ^ (k + 1) := rfl
              _ ≤ T0 * (2 : ℝ) ^ k0 := mul_le_mul_of_nonneg_left hpow hT0pos.le
              _ = Tk k0 := rfl
              _ ≤ U := hTk0_le
          have hdiff : w k - w (k + 1) = 1 / Tk (k + 1) := by
            dsimp [w, Tk]; rw [pow_succ]; field_simp [hT0pos.ne']; ring
          have hTk1_pos : 0 < Tk (k + 1) := by dsimp [Tk]; positivity
          rw [hdiff]
          have h1 := mul_le_mul_of_nonneg_right (ha_le (k + 1)) (by positivity : 0 ≤ 1 / Tk (k + 1))
          have h2 : Tk (k + 1) * Real.log (Tk (k + 1)) / 6 * (1 / Tk (k + 1)) =
              Real.log (Tk (k + 1)) / 6 := by field_simp [hTk1_pos.ne']
          have h3 : Real.log (Tk (k + 1)) ≤ Real.log U := Real.log_le_log hTk1_pos hTk1_le
          linarith
      _ = (1 / 3 : ℝ) * (k0 : ℝ) * Real.log U := by simp; ring
  have hk0_le : (k0 : ℝ) ≤ (3 / 2 : ℝ) * Real.log U := by
    have hpow : (2 : ℝ) ^ k0 ≤ U := by
      have h1 : (1 : ℝ) ≤ T0 := by dsimp [T0]; norm_num
      have h2 : (2 : ℝ) ^ k0 ≤ T0 * (2 : ℝ) ^ k0 := le_mul_of_one_le_left (by positivity) h1
      exact h2.trans hTk0_le
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9]
  have htop : 2 * (a (k0 + 1) * w k0) ≤ (2 / 3 : ℝ) * (Real.log U + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (ha_le (k0 + 1)) (by positivity : 0 ≤ w k0)
    have h2 : 2 * (Tk (k0 + 1) * Real.log (Tk (k0 + 1)) / 6 * w k0) =
        (2 / 3 : ℝ) * Real.log (Tk (k0 + 1)) := by
      dsimp [Tk, w]; rw [pow_succ]; field_simp [hT0pos.ne']; ring
    have hlog_top : Real.log (Tk (k0 + 1)) ≤ Real.log U + 1 := by
      have hTk1_eq : Tk (k0 + 1) = 2 * Tk k0 := by dsimp [Tk]; rw [pow_succ]; ring
      rw [hTk1_eq, Real.log_mul (by norm_num) (by dsimp [Tk]; positivity)]
      have hlog_k0 : Real.log (Tk k0) ≤ Real.log U :=
        Real.log_le_log (by dsimp [Tk]; positivity) hTk0_le
      linarith [Real.log_two_lt_d9]
    linarith
  have ha0w0 : 0 ≤ a 0 * w 0 := by dsimp [a, w, Tk]; positivity
  have hmid' : (1 / 3 : ℝ) * (k0 : ℝ) * Real.log U ≤ (1 / 2 : ℝ) * (Real.log U) ^ 2 := by
    nlinarith
  have htop' : (2 / 3 : ℝ) * (Real.log U + 1) ≤ (1 / 2 : ℝ) * (Real.log U) ^ 2 := by nlinarith
  exact hstep1.trans (hstep2.trans (by linarith))

/-! ### Difference $\psi(x) - \theta(x)$ for $x \ge 200000$ -/

private lemma log_21_le : Real.log 21 ≤ 3.05 := by
  have h := logFix_sound (a := 21000000000) (by norm_num) (by norm_num)
  have hval : logFix 21000000000 ≤ 3045000000 := by decide
  have harg : ((21000000000 : ℕ) : ℝ) / 1000000000 = 21 := by norm_num
  rw [harg] at h
  have h1 := (abs_le.mp h).1
  have hvalR : ((logFix 21000000000 : ℕ) : ℝ) ≤ 3045000000 := by exact_mod_cast hval
  linarith

private lemma psi_sub_theta_add_three_le {x : ℝ} (hx : 200000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x + 3 ≤ 3 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hlog4 : Real.log 4 < 1.387 := by
    have hl : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_lt_d9]
  have hsqrt_ge : (400 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 400)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hterm1 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤ 1.98 * Real.sqrt x := by
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
    have hpsi := Chebyshev.psi_le (by linarith : 1 ≤ Real.sqrt x)
    set u : ℝ := Real.sqrt (Real.sqrt x)
    have hu_sq : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
    have hu_ge : (21 : ℝ) ≤ u := by
      have h21 : (21 : ℝ) ^ 4 ≤ x := by norm_num; linarith
      have h21_2 : (21 : ℝ) ^ 2 ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (21 : ℝ) ^ 2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21)]
      exact Real.sqrt_le_sqrt h21_2
    have hlog_u : Real.log u ≤ 2.05 + u / 21 := by
      have hdiv : Real.log (u / 21) ≤ u / 21 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at hdiv
      linarith [log_21_le]
    have hlog_sq : Real.log (Real.sqrt x) = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]; ring
    have hrem : 2 * u * Real.log (Real.sqrt x) ≤ 0.59 * Real.sqrt x := by
      rw [hlog_sq, ← hu_sq]
      nlinarith
    nlinarith
  have hterm2 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ 0.78 * Real.sqrt x := by
    have hpsi := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ x ^ (3 : ℝ)⁻¹)
    have hr6 : 7 * x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      have h7 : (7 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ := by
        have hpow : (7 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num; linarith
        calc (7 : ℝ) = ((7 : ℝ) ^ (6 : ℕ)) ^ (6 : ℝ)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ x ^ (6 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      calc 7 * x ^ (3 : ℝ)⁻¹ ≤ x ^ (6 : ℝ)⁻¹ * x ^ (3 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = x ^ ((6 : ℝ)⁻¹ + (3 : ℝ)⁻¹) := (Real.rpow_add hx0 _ _).symm
        _ = x ^ (1 / 2 : ℝ) := by congr 1; norm_num
    nlinarith [Real.rpow_nonneg hx0.le (3 : ℝ)⁻¹]
  have hterm3 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ 0.16 * Real.sqrt x := by
    have hpsi := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ x ^ (5 : ℝ)⁻¹)
    have hr10 : 35 * x ^ (5 : ℝ)⁻¹ ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      have h35 : (35 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
        have hpow : (35 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) := by
          have h3 : (200000 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hx 3
          have hnum : (35 : ℝ) ^ (10 : ℕ) ≤ (200000 : ℝ) ^ (3 : ℕ) := by norm_num
          linarith
        calc (35 : ℝ) = ((35 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (x ^ (3 : ℕ)) ^ (1 / 10 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hpow (by norm_num)
          _ = x ^ (3 / 10 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc 35 * x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 / 10 : ℝ) * x ^ (5 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h35 (by positivity)
        _ = x ^ ((3 / 10 : ℝ) + (5 : ℝ)⁻¹) := (Real.rpow_add hx0 _ _).symm
        _ = x ^ (1 / 2 : ℝ) := by congr 1; norm_num
    nlinarith [Real.rpow_nonneg hx0.le (5 : ℝ)⁻¹]
  linarith

/-! ### Fixed-Point Helpers for Certified Zero-Sum Bounds -/

/-- Fixed-point upper bound on $10^9 \exp(-u / 10^9)$ for $u \in \mathbb{N}$. -/
@[expose] public def expNegUp (u : ℕ) : ℕ :=
  if u ≤ 20000000000 then expNegFix u + 50 else 60

@[simp] public theorem expNegUp_zero : expNegUp 0 = 1000000050 := rfl

public theorem expNegUp_sound (u : ℕ) :
    Real.exp (-((u : ℝ) / 1000000000)) ≤ (expNegUp u : ℝ) / 1000000000 := by
  unfold expNegUp
  split_ifs with hu
  · have h := (abs_le.mp (expNegFix_sound hu)).1
    push_cast
    linarith
  · have hu20 : (20 : ℝ) ≤ (u : ℝ) / 1000000000 := by
      have : (20000000000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 20000000000 ≤ u)
      linarith
    have h20 := (abs_le.mp (expNegFix_sound (x := 20000000000) (by norm_num))).1
    have hval : expNegFix 20000000000 + 50 ≤ 60 := by decide
    have hvalR : ((expNegFix 20000000000 : ℕ) : ℝ) + 50 ≤ 60 := by exact_mod_cast hval
    have harg : ((20000000000 : ℕ) : ℝ) / 1000000000 = 20 := by norm_num
    rw [harg] at h20
    have hmono : Real.exp (-((u : ℝ) / 1000000000)) ≤ Real.exp (-20) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Fixed-point upper bound on $10^9 \log T$ for natural numbers $T \ge 1$. -/
@[expose] public def logNatHi (T : ℕ) : ℕ :=
  if T ≤ 500000 then logFix (T * 1000000000) + 2
  else 16 * 693147181 + logFix ((T / 65536 + 1) * 1000000000) + 2

@[simp] public theorem logNatHi_one : logNatHi 1 = 2 := by decide

public theorem logNatHi_sound {T : ℕ} (hT1 : 1 ≤ T) (hT2 : T ≤ 499999 * 65536) :
    Real.log (T : ℝ) ≤ (logNatHi T : ℝ) / 1000000000 := by
  unfold logNatHi
  split_ifs with hle
  · have ha1 : 1000000000 ≤ T * 1000000000 := by omega
    have ha2 : T * 1000000000 ≤ 500000000000000 := by omega
    have h := (abs_le.mp (logFix_sound ha1 ha2)).1
    have harg : ((T * 1000000000 : ℕ) : ℝ) / 1000000000 = (T : ℝ) := by
      push_cast; ring
    rw [harg] at h
    push_cast; linarith
  · set q : ℕ := T / 65536 + 1
    have hq1 : 1 ≤ q := by omega
    have hq2 : q ≤ 500000 := by dsimp [q]; omega
    have ha1 : 1000000000 ≤ q * 1000000000 := by omega
    have ha2 : q * 1000000000 ≤ 500000000000000 := by omega
    have h := (abs_le.mp (logFix_sound ha1 ha2)).1
    have harg : ((q * 1000000000 : ℕ) : ℝ) / 1000000000 = (q : ℝ) := by
      push_cast; ring
    rw [harg] at h
    have hTle : (T : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * (q : ℝ) := by
      have hN : T ≤ 65536 * q := by dsimp [q]; omega
      have hR : (T : ℝ) ≤ (65536 : ℝ) * (q : ℝ) := by exact_mod_cast hN
      have h2 : (2 : ℝ) ^ (16 : ℕ) = 65536 := by norm_num
      linarith
    have hlogT : Real.log (T : ℝ) ≤ 16 * Real.log 2 + Real.log (q : ℝ) := by
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      have hle' := Real.log_le_log hTpos hTle
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      rw [Real.log_mul (by positivity) hq_pos.ne', Real.log_pow] at hle'
      simpa using hle'
    have hl2 : Real.log 2 ≤ 693147181 / 1000000000 := by linarith [Real.log_two_lt_d9]
    push_cast
    linarith

private lemma log_two_pi_gt : (1.83787 : ℝ) < Real.log (2 * Real.pi) := by
  have h := (abs_le.mp (logFix_sound (a := 6283184000) (by norm_num) (by norm_num))).2
  have hval : 1837876000 ≤ logFix 6283184000 := by decide
  have hvalR : (1837876000 : ℝ) ≤ (logFix 6283184000 : ℝ) := by exact_mod_cast hval
  have harg : ((6283184000 : ℕ) : ℝ) / 1000000000 = 6.283184 := by norm_num
  rw [harg] at h
  have hpi : (6.283184 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d6]
  have hmono := Real.log_le_log (by norm_num) hpi
  linarith

/-- Explicit integer upper bound on the positive-ordinate zero count $N^+(T)$. -/
@[expose] public def zeroCountUp (T : ℕ) : ℕ :=
  ((T + 39) * (logNatHi (T + 39) - 2837870000) + 23000000000) / 6150000000 + 1

@[simp] public theorem zeroCountUp_zero : zeroCountUp 0 = 9 := by decide

public theorem zeroCountUp_sound {T : ℕ} (hT1 : 1 ≤ T) (hT2 : T + 39 ≤ 499999 * 65536) :
    (zetaZeroCountPos (T : ℝ) : ℝ) ≤ (zeroCountUp T : ℝ) := by
  have h1 := zetaZeroCountPos_le (by exact_mod_cast hT1 : (1 : ℝ) ≤ (T : ℝ))
  have hlog_hi := logNatHi_sound (T := T + 39) (by omega) hT2
  have hW_le : (T : ℝ) + 38.15 ≤ ((T + 39 : ℕ) : ℝ) := by push_cast; linarith
  have hlog_le : Real.log (((T : ℝ) + 38.15) / (2 * Real.pi)) - 1 ≤
      ((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000 := by
    have hlog_num : Real.log ((T : ℝ) + 38.15) ≤ (logNatHi (T + 39) : ℝ) / 1000000000 :=
      (Real.log_le_log (by positivity) hW_le).trans hlog_hi
    rw [Real.log_div (by positivity) (by positivity)]
    have hge : 2837870000 ≤ logNatHi (T + 39) := by
      have h40 : Real.log (40 : ℝ) ≤ Real.log ((T + 39 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 40 ≤ T + 39))
      have h32 : (32 : ℝ) ≤ 40 := by norm_num
      have hl32 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
      have hlo : (3 : ℝ) < (logNatHi (T + 39) : ℝ) / 1000000000 := by
        linarith [Real.log_le_log (by norm_num) h32, Real.log_two_gt_d9]
      have hloN : (2837870000 : ℝ) ≤ (logNatHi (T + 39) : ℝ) := by linarith
      exact_mod_cast hloN
    rw [Nat.cast_sub hge]
    push_cast
    linarith [log_two_pi_gt]
  have hlog_nn : 0 ≤ ((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000 := by positivity
  have hmul : ((T : ℝ) + 38.15) * (Real.log (((T : ℝ) + 38.15) / (2 * Real.pi)) - 1) ≤
      ((T + 39 : ℕ) : ℝ) * (((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000) := by
    calc ((T : ℝ) + 38.15) * (Real.log (((T : ℝ) + 38.15) / (2 * Real.pi)) - 1)
        ≤ ((T : ℝ) + 38.15) * (((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ ((T + 39 : ℕ) : ℝ) * (((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000) :=
          mul_le_mul_of_nonneg_right hW_le hlog_nn
  set Nnum : ℕ := (T + 39) * (logNatHi (T + 39) - 2837870000) + 23000000000
  have hnum_eq : ((T + 39 : ℕ) : ℝ) *
        (((logNatHi (T + 39) - 2837870000 : ℕ) : ℝ) / 1000000000) + 23 =
      (Nnum : ℝ) / 1000000000 := by
    dsimp [Nnum]; push_cast; ring
  have hdiv_le : (Nnum : ℝ) / 6150000000 ≤ (Nnum / 6150000000 + 1 : ℕ) := by
    have hlt : Nnum < 6150000000 * (Nnum / 6150000000 + 1) := by omega
    have hltR : (Nnum : ℝ) < 6150000000 * ((Nnum / 6150000000 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    linarith
  have hstep : (((T : ℝ) + 38.15) * (Real.log (((T : ℝ) + 38.15) / (2 * Real.pi)) - 1) + 23) /
      6.15 ≤ (Nnum : ℝ) / 6150000000 := by
    rw [show (Nnum : ℝ) / 6150000000 = ((Nnum : ℝ) / 1000000000) / 6.15 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact h1.trans (hstep.trans hdiv_le)

/-! ### Low-Zero Sum Bound ($|\mathrm{Im}\,\rho| \le 4005 / 2$) -/

private lemma sum_low_zeros_le :
    (∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖) ≤ 10 := by
  let g : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 27 / 2
    | 1 => 20
    | 2 => 30
    | 3 => 50
    | 4 => 80
    | 5 => 120
    | 6 => 200
    | 7 => 350
    | 8 => 600
    | 9 => 1000
    | 10 => 1500
    | _ => 4005 / 2
  have hg_mono : ∀ k < 11, g k ≤ g (k + 1) := by
    intro k hk
    interval_cases k <;> norm_num [g]
  have hempty : zetaZeroFinsetAbs (27 / 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    rw [mem_zetaZeroFinsetAbs_iff] at hρ
    linarith [abs_im_gt_of_zetaZeroSupport ρ]
  have hN0 : zetaZeroCountPos (27 / 2) = 0 := by
    have h0 : zetaZeroCountAbs (27 / 2) = 0 := by
      change ∑ ρ ∈ zetaZeroFinsetAbs (27 / 2), (divisor zetaEntireCompletion univ ρ).toNat = 0
      rw [hempty, Finset.sum_empty]
    have := zetaZeroCountAbs_eq_two_mul (27 / 2)
    omega
  have hsdiff : zetaZeroFinsetAbs (4005 / 2) =
      zetaZeroFinsetAbs (g 11) \ zetaZeroFinsetAbs (g 0) := by
    simp [g, hempty]
  rw [hsdiff]
  have hrew : (∑ ρ ∈ zetaZeroFinsetAbs (g 11) \ zetaZeroFinsetAbs (g 0),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖) =
      ∑ ρ ∈ zetaZeroFinsetAbs (g 11) \ zetaZeroFinsetAbs (g 0),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / ‖(ρ : ℂ)‖) := by
    refine Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [hrew, sum_finset_sdiff_chain g hg_mono]
  let a : ℕ → ℝ := fun k ↦ (zetaZeroCountPos (g k) : ℝ)
  let w : ℕ → ℝ := fun k ↦ 1 / g k
  have hstep : (∑ k ∈ Finset.range 11,
        ∑ ρ ∈ zetaZeroFinsetAbs (g (k + 1)) \ zetaZeroFinsetAbs (g k),
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / ‖(ρ : ℂ)‖)) ≤
      2 * ∑ k ∈ Finset.range 11, (a (k + 1) - a k) * w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk11 : k < 11 := Finset.mem_range.mp hk
    have hgk_pos : 0 < g k := by interval_cases k <;> norm_num [g]
    have hle := sum_shell_le (f := fun ρ ↦ 1 / ‖(ρ : ℂ)‖) (hg_mono k hk11) (C := w k)
      fun ρ hgt _ ↦ one_div_le_one_div_of_le hgk_pos (hgt.le.trans (Complex.abs_im_le_norm _))
    calc _ ≤ 2 * (a (k + 1) - a k) * w k := hle
      _ = 2 * ((a (k + 1) - a k) * w k) := by ring
  rw [sum_telescoping_diff a w] at hstep
  have ha0 : a 0 = 0 := by simp [a, g, hN0]
  have ha11 : a 11 = 1519 := by
    have : g 11 = 4005 / 2 := rfl
    dsimp [a]; rw [this, zetaZeroCountPos_top]; norm_num
  have h1 : a 1 ≤ (zeroCountUp 20 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h2 : a 2 ≤ (zeroCountUp 30 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h3 : a 3 ≤ (zeroCountUp 50 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h4 : a 4 ≤ (zeroCountUp 80 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h5 : a 5 ≤ (zeroCountUp 120 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h6 : a 6 ≤ (zeroCountUp 200 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h7 : a 7 ≤ (zeroCountUp 350 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h8 : a 8 ≤ (zeroCountUp 600 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h9 : a 9 ≤ (zeroCountUp 1000 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have h10 : a 10 ≤ (zeroCountUp 1500 : ℝ) := zeroCountUp_sound (by norm_num) (by norm_num)
  have hnum :
      zeroCountUp 20 ≤ 17 ∧ zeroCountUp 30 ≤ 21 ∧ zeroCountUp 50 ≤ 29 ∧
      zeroCountUp 80 ≤ 43 ∧ zeroCountUp 120 ≤ 63 ∧ zeroCountUp 200 ≤ 108 ∧
      zeroCountUp 350 ≤ 203 ∧ zeroCountUp 600 ≤ 382 ∧ zeroCountUp 1000 ≤ 699 ∧
      zeroCountUp 1500 ≤ 1132 := by decide
  have hr1 : a 1 ≤ 17 := h1.trans (by exact_mod_cast hnum.1)
  have hr2 : a 2 ≤ 21 := h2.trans (by exact_mod_cast hnum.2.1)
  have hr3 : a 3 ≤ 29 := h3.trans (by exact_mod_cast hnum.2.2.1)
  have hr4 : a 4 ≤ 43 := h4.trans (by exact_mod_cast hnum.2.2.2.1)
  have hr5 : a 5 ≤ 63 := h5.trans (by exact_mod_cast hnum.2.2.2.2.1)
  have hr6 : a 6 ≤ 108 := h6.trans (by exact_mod_cast hnum.2.2.2.2.2.1)
  have hr7 : a 7 ≤ 203 := h7.trans (by exact_mod_cast hnum.2.2.2.2.2.2.1)
  have hr8 : a 8 ≤ 382 := h8.trans (by exact_mod_cast hnum.2.2.2.2.2.2.2.1)
  have hr9 : a 9 ≤ 699 := h9.trans (by exact_mod_cast hnum.2.2.2.2.2.2.2.2.1)
  have hr10 : a 10 ≤ 1132 := h10.trans (by exact_mod_cast hnum.2.2.2.2.2.2.2.2.2)
  have hexpand : (∑ k ∈ Finset.range 10, a (k + 1) * (w k - w (k + 1))) =
      a 1 * (w 0 - w 1) + a 2 * (w 1 - w 2) + a 3 * (w 2 - w 3) +
      a 4 * (w 3 - w 4) + a 5 * (w 4 - w 5) + a 6 * (w 5 - w 6) +
      a 7 * (w 6 - w 7) + a 8 * (w 7 - w 8) + a 9 * (w 8 - w 9) +
      a 10 * (w 9 - w 10) := by
    simp [Finset.sum_range_succ]
  have hrhs : 2 * (1519 * w 10 - 0 * w 0 +
      (a 1 * (w 0 - w 1) + a 2 * (w 1 - w 2) + a 3 * (w 2 - w 3) +
       a 4 * (w 3 - w 4) + a 5 * (w 4 - w 5) + a 6 * (w 5 - w 6) +
       a 7 * (w 6 - w 7) + a 8 * (w 7 - w 8) + a 9 * (w 8 - w 9) +
       a 10 * (w 9 - w 10))) ≤ 10 := by
    norm_num [w, g]
    linarith
  rw [hexpand, ha0, ha11] at hstep
  exact hstep.trans hrhs

/-! ### Combined Low-Zero and High-Zero Tail Bounds -/

public theorem theta_ge_of_high_zeros {x h : ℝ} (hx : 200000 ≤ x) (hh : 0 < h)
    (hhx : Real.exp h < x) :
    x * (1 - h / 2 - 13 * Real.exp (-Real.log x / 2)) -
        (∑' ρ : zetaZeroSupport,
          if 4005 / 2 < |(ρ : ℂ).im| then
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * x ^ (ρ : ℂ).re *
              (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
          else 0) ≤
      Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpsi := psi_ge_of_hannKernel hh hhx
  have hdiff := psi_sub_theta_add_three_le hx
  let f : zetaZeroSupport → ℝ := fun ρ ↦
    ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
      x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ ↦ by dsimp [f]; positivity
  have hf_sum : Summable f := summable_hannKernel_zero_term hx1 hh
  rw [tsum_split_zetaZero hf_nn hf_sum (4005 / 2)] at hpsi
  have hlow : (∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2), f ρ) ≤ 10 * Real.sqrt x := by
    calc (∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2), f ρ)
        ≤ ∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2),
            Real.sqrt x * (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hle := mem_zetaZeroFinsetAbs_iff.mp hρ
          have hre := riemannHypothesis_up_to_top hle
          have hker := norm_hannKernel_le_one hh (by linarith [hre.1] : 0 ≤ (ρ : ℂ).re)
          dsimp [f]
          rw [hre.1, ← Real.sqrt_eq_rpow]
          have hdiv : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ 1 / ‖(ρ : ℂ)‖ :=
            div_le_div_of_nonneg_right hker (norm_nonneg _)
          calc ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * Real.sqrt x *
                  (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
              ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * Real.sqrt x *
                  (1 / ‖(ρ : ℂ)‖) :=
                mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = Real.sqrt x *
                  (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖) := by ring
      _ = Real.sqrt x * ∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2),
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖ := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt x * 10 := mul_le_mul_of_nonneg_left sum_low_zeros_le (Real.sqrt_nonneg x)
      _ = 10 * Real.sqrt x := by ring
  have hsqrt_eq : Real.sqrt x = x * Real.exp (-Real.log x / 2) := by
    calc Real.sqrt x = Real.exp (Real.log x * (1 / 2)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
      _ = Real.exp (Real.log x + -Real.log x / 2) := by congr 1; ring
      _ = Real.exp (Real.log x) * Real.exp (-Real.log x / 2) := Real.exp_add _ _
      _ = x * Real.exp (-Real.log x / 2) := by rw [Real.exp_log hx0]
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith

public theorem high_zero_tail_le {x h T : ℝ} (hx : 1 ≤ x) (hh : 0 < h)
    (hT2000 : 2000 ≤ T) (hTw : 2 * (2 * Real.pi / h) + 2 ≤ T) :
    (∑' ρ : zetaZeroSupport,
        if T < |(ρ : ℂ).im| then
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
            x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
        else 0) ≤
      x * ((4 / 3 : ℝ) * ((2 * Real.pi / h) ^ 3 / Real.pi) *
        (5 * Real.log T + 4) / (7 * T ^ 3)) := by
  set w : ℝ := 2 * Real.pi / h
  have hw_pos : 0 < w := by dsimp [w]; positivity
  set C : ℝ := x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hpt : ∀ ρ : zetaZeroSupport,
      (if T < |(ρ : ℂ).im| then
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
            x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
        else 0) ≤
      C * (if T < |(ρ : ℂ).im| then
          ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
        else 0) := by
    intro ρ
    split_ifs with hgt
    · have hρ := mem_Ioo.mp (re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
      have hkern := norm_hannKernel_div_le_tail hh (by linarith : 2 * w + 2 < |(ρ : ℂ).im|)
      have hxr : x ^ (ρ : ℂ).re ≤ x := by
        calc x ^ (ρ : ℂ).re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hρ.2.le
          _ = x := Real.rpow_one x
      dsimp [C]
      calc ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
              x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
          ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
              x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi) / |(ρ : ℂ).im| ^ 4) := by
            gcongr
        _ = x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
              (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4) := by ring
    · simp
  have hsum_inv4 : Summable (fun ρ : zetaZeroSupport ↦
      if T < |(ρ : ℂ).im| then
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
      else 0) :=
    summable_tail_inv_pow_four (by linarith)
  have hsum_lhs : Summable (fun ρ : zetaZeroSupport ↦
      if T < |(ρ : ℂ).im| then
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
          x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
      else 0) :=
    Summable.of_nonneg_of_le (fun ρ ↦ by split_ifs <;> positivity) hpt (hsum_inv4.mul_left C)
  calc (∑' ρ : zetaZeroSupport,
          if T < |(ρ : ℂ).im| then
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
              x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
          else 0)
      ≤ ∑' ρ : zetaZeroSupport,
          C * (if T < |(ρ : ℂ).im| then
              ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
            else 0) :=
        Summable.tsum_le_tsum hpt hsum_lhs (hsum_inv4.mul_left C)
    _ = C * ∑' ρ : zetaZeroSupport,
          (if T < |(ρ : ℂ).im| then
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
          else 0) := by
        rw [tsum_mul_left]
    _ ≤ C * ((5 * Real.log T + 4) / (7 * T ^ 3)) :=
        mul_le_mul_of_nonneg_left (tsum_tail_inv_pow_four_le hT2000) hC_nn
    _ = x * ((4 / 3 : ℝ) * (w ^ 3 / Real.pi) * (5 * Real.log T + 4) / (7 * T ^ 3)) := by
        dsimp [C]; ring

/-! ### Asymptotic Regime: $\log x \ge 2000$ -/

private lemma log_2000_le : Real.log 2000 ≤ 7.61 := by
  have h := logNatHi_sound (T := 2000) (by norm_num) (by norm_num)
  have hval : logNatHi 2000 ≤ 7610000000 := by decide
  have hvalR : (logNatHi 2000 : ℝ) ≤ 7610000000 := by exact_mod_cast hval
  linarith

private lemma log_5_le : Real.log 5 ≤ 1.61 := by
  have h := logNatHi_sound (T := 5) (by norm_num) (by norm_num)
  have hval : logNatHi 5 ≤ 1610000000 := by decide
  have hvalR : (logNatHi 5 : ℝ) ≤ 1610000000 := by exact_mod_cast hval
  linarith

private lemma log_12_le : Real.log 12 ≤ 2.49 := by
  have h := logNatHi_sound (T := 12) (by norm_num) (by norm_num)
  have hval : logNatHi 12 ≤ 2490000000 := by decide
  have hvalR : (logNatHi 12 : ℝ) ≤ 2490000000 := by exact_mod_cast hval
  linarith

private lemma log_26_le : Real.log 26 ≤ 3.26 := by
  have h := logNatHi_sound (T := 26) (by norm_num) (by norm_num)
  have hval : logNatHi 26 ≤ 3260000000 := by decide
  have hvalR : (logNatHi 26 : ℝ) ≤ 3260000000 := by exact_mod_cast hval
  linarith

private lemma log_ge_2000_tail_coeff {L : ℝ} (hL : 2000 ≤ L) :
    (4 / 3 : ℝ) * ((4 * Real.pi * L) ^ 3 / Real.pi) *
      (5 * Real.log (5 * L ^ 2) + 4) / (7 * (5 * L ^ 2) ^ 3) ≤ 1 / 100 / L := by
  have hLpos : 0 < L := by linarith
  have hw3 : (4 * Real.pi * L) ^ 3 / Real.pi ≤ 640 * L ^ 3 := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hrew : (4 * Real.pi * L) ^ 3 / Real.pi = 64 * Real.pi ^ 2 * L ^ 3 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hrew]; nlinarith [pow_nonneg hLpos.le 3]
  have hlogTc_le : Real.log (5 * L ^ 2) ≤ 2 * L / 10 := by
    have hlogL : Real.log L ≤ L / 20 + 3 := by
      have hdiv : Real.log (L / 20) ≤ L / 20 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div hLpos.ne' (by norm_num)] at hdiv
      have hl20 : Real.log 20 ≤ 4 := by
        have : Real.log 20 ≤ Real.log 21 := Real.log_le_log (by norm_num) (by norm_num)
        linarith [log_21_le]
      linarith
    have hlogTc : Real.log (5 * L ^ 2) = Real.log 5 + 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    linarith [log_5_le]
  have hlogTc_nn : 0 ≤ Real.log (5 * L ^ 2) := Real.log_nonneg (by nlinarith)
  have hTc3 : 7 * (5 * L ^ 2) ^ 3 = 875 * L ^ 6 := by ring
  rw [hTc3, div_le_div_iff₀ (by positivity) hLpos]
  have h1 : (4 / 3 : ℝ) * ((4 * Real.pi * L) ^ 3 / Real.pi) *
      (5 * Real.log (5 * L ^ 2) + 4) ≤ (4 / 3 : ℝ) * (640 * L ^ 3) * (L + 4) := by
    have h5 : 5 * Real.log (5 * L ^ 2) + 4 ≤ L + 4 := by linarith
    have h5nn : 0 ≤ 5 * Real.log (5 * L ^ 2) + 4 := by linarith
    calc (4 / 3 : ℝ) * ((4 * Real.pi * L) ^ 3 / Real.pi) * (5 * Real.log (5 * L ^ 2) + 4)
        ≤ (4 / 3 : ℝ) * (640 * L ^ 3) * (5 * Real.log (5 * L ^ 2) + 4) := by gcongr
      _ ≤ (4 / 3 : ℝ) * (640 * L ^ 3) * (L + 4) := by gcongr
  have hquad : (4 / 3 * 640 : ℝ) * (L + 4) ≤ 8.75 * L ^ 2 := by nlinarith
  have hL4_nn : 0 ≤ L ^ 4 := by positivity
  calc (4 / 3 : ℝ) * ((4 * Real.pi * L) ^ 3 / Real.pi) * (5 * Real.log (5 * L ^ 2) + 4) * L
      ≤ (4 / 3 : ℝ) * (640 * L ^ 3) * (L + 4) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
    _ = ((4 / 3 * 640 : ℝ) * (L + 4)) * L ^ 4 := by ring
    _ ≤ (8.75 * L ^ 2) * L ^ 4 := mul_le_mul_of_nonneg_right hquad hL4_nn
    _ = 1 / 100 * (875 * L ^ 6) := by ring

private lemma log_ge_2000_exp_band {L : ℝ} (hL : 2000 ≤ L) :
    L * Real.exp (-L / (7.46 * Real.log (5 * L ^ 2))) * (Real.log L + 4.5) ^ 2 ≤ 0.65 := by
  have hLpos : 0 < L := by linarith
  set Tc : ℝ := 5 * L ^ 2
  set s : ℝ := Real.log L
  set d : ℝ := Real.log (L / 2000)
  have hd_nn : 0 ≤ d := Real.log_nonneg (by rw [one_le_div (by norm_num)]; linarith)
  have hs_eq : s = Real.log 2000 + d := by
    dsimp [s, d]; rw [Real.log_div hLpos.ne' (by norm_num)]; ring
  have hs_le : s ≤ 7.61 + d := by linarith [log_2000_le]
  have hs_nn : 0 ≤ s := Real.log_nonneg (by linarith)
  have hL_ge_quad : 2000 + 2000 * d + 1000 * d ^ 2 ≤ L := by
    have hsum3 : 1 + d + d ^ 2 / 2 ≤ Real.exp d := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hd_nn 3
    have hexp_d : Real.exp d = L / 2000 := Real.exp_log (by positivity)
    rw [hexp_d] at hsum3
    linarith
  have hlogTc_ub : Real.log Tc ≤ 2 * s + 1.61 := by
    have : Real.log Tc = Real.log 5 + 2 * s := by
      dsimp [Tc, s]; rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    linarith [log_5_le]
  have hlogTc_pos : 0 < 7.46 * Real.log Tc := by
    have h1 : Real.log 1024 ≤ Real.log Tc :=
      Real.log_le_log (by norm_num) (by dsimp [Tc]; nlinarith)
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hlog_s45 : Real.log (s + 4.5) ≤ s / 12 + 1.87 := by
    have hdiv : Real.log ((s + 4.5) / 12) ≤ (s + 4.5) / 12 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hdiv
    linarith [log_12_le]
  have hlog_num : Real.log (L * (s + 4.5) ^ 2 / 0.65) ≤ (7 / 6 : ℝ) * s + 4.3 := by
    have h1 : Real.log (L * (s + 4.5) ^ 2 / 0.65) =
        s + 2 * Real.log (s + 4.5) + Real.log (1 / 0.65) := by
      rw [show L * (s + 4.5) ^ 2 / 0.65 = (L * (s + 4.5) ^ 2) * (1 / 0.65) by ring,
        Real.log_mul (by positivity) (by norm_num),
        Real.log_mul hLpos.ne' (by positivity), Real.log_pow]
      push_cast; dsimp [s]
    have hinv65 : Real.log (1 / 0.65 : ℝ) ≤ 0.55 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 0.65)
      linarith
    linarith
  have hmain_log : Real.log (L * (s + 4.5) ^ 2 / 0.65) ≤ L / (7.46 * Real.log Tc) := by
    rw [le_div_iff₀ hlogTc_pos]
    have h1 : Real.log (L * (s + 4.5) ^ 2 / 0.65) * (7.46 * Real.log Tc) ≤
        ((7 / 6 : ℝ) * s + 4.3) * (7.46 * (2 * s + 1.61)) := by
      calc Real.log (L * (s + 4.5) ^ 2 / 0.65) * (7.46 * Real.log Tc)
          ≤ ((7 / 6 : ℝ) * s + 4.3) * (7.46 * Real.log Tc) :=
            mul_le_mul_of_nonneg_right hlog_num hlogTc_pos.le
        _ ≤ ((7 / 6 : ℝ) * s + 4.3) * (7.46 * (2 * s + 1.61)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((7 / 6 : ℝ) * s + 4.3) * (7.46 * (2 * s + 1.61)) ≤
        ((7 / 6 : ℝ) * (7.61 + d) + 4.3) * (7.46 * (2 * (7.61 + d) + 1.61)) := by gcongr
    have h3 : ((7 / 6 : ℝ) * (7.61 + d) + 4.3) * (7.46 * (2 * (7.61 + d) + 1.61)) ≤
        2000 + 2000 * d + 1000 * d ^ 2 := by nlinarith
    linarith
  have hexp_le := Real.exp_le_exp.mpr hmain_log
  rw [Real.exp_log (by positivity)] at hexp_le
  have hmul_e := mul_le_mul_of_nonneg_right hexp_le
    (Real.exp_nonneg (-L / (7.46 * Real.log Tc)))
  rw [← Real.exp_add] at hmul_e
  have hzero : L / (7.46 * Real.log Tc) + -L / (7.46 * Real.log Tc) = 0 := by ring
  rw [hzero, Real.exp_zero] at hmul_e
  have hrew : L * (s + 4.5) ^ 2 / 0.65 * Real.exp (-L / (7.46 * Real.log Tc)) =
      (L * Real.exp (-L / (7.46 * Real.log Tc)) * (s + 4.5) ^ 2) / 0.65 := by ring
  rw [hrew, div_le_one (by norm_num)] at hmul_e
  exact hmul_e

private lemma log_ge_2000_band_unw {L : ℝ} (hL : 2000 ≤ L) :
    (∑ ρ ∈ zetaZeroFinsetAbs (5 * L ^ 2) \ zetaZeroFinsetAbs (4005 / 2),
        ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
          (‖hannKernel (1 / (2 * L)) (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) ≤
      (Real.log L + 4.5) ^ 2 := by
  have hLpos : 0 < L := by linarith only [hL]
  set h : ℝ := 1 / (2 * L)
  have hh0 : 0 < h := by dsimp [h]; positivity
  set w : ℝ := 2 * Real.pi / h
  have hw_eq : w = 4 * Real.pi * L := by dsimp [w, h]; field_simp [hLpos.ne']; ring
  have hw_le : w ≤ 12.6 * L := by rw [hw_eq]; nlinarith only [hL, Real.pi_lt_d4]
  have hw_ge : 12 * L ≤ w := by rw [hw_eq]; nlinarith only [hL, Real.pi_gt_d4]
  set U : ℝ := 2 * w + 2
  set Tc : ℝ := 5 * L ^ 2
  have hT0_le_U : 4005 / 2 ≤ U := by dsimp [U]; linarith only [hL, hw_ge]
  have hU_le_Tc : U ≤ Tc := by dsimp [U, Tc]; nlinarith only [hL, hw_le]
  have hsub1 : zetaZeroFinsetAbs (4005 / 2) ⊆ zetaZeroFinsetAbs U := by
    intro ρ hρ; rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢; exact hρ.trans hT0_le_U
  have hsub2 : zetaZeroFinsetAbs U ⊆ zetaZeroFinsetAbs Tc := by
    intro ρ hρ; rw [mem_zetaZeroFinsetAbs_iff] at hρ ⊢; exact hρ.trans hU_le_Tc
  let g : zetaZeroSupport → ℝ := fun ρ ↦
    ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
  have hsplit_s : (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2), g ρ) =
      (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs (4005 / 2), g ρ) +
      (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U, g ρ) := by
    have ha := Finset.sum_sdiff (f := g) hsub1
    have hb := Finset.sum_sdiff (f := g) hsub2
    have hc := Finset.sum_sdiff (f := g) (hsub1.trans hsub2)
    apply add_right_cancel (b := ∑ ρ ∈ zetaZeroFinsetAbs (4005 / 2), g ρ)
    rw [hc, ← hb, ← ha]
    abel
  change (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2), g ρ) ≤ _
  rw [hsplit_s]
  have hpart1 : (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs (4005 / 2), g ρ) ≤
      (Real.log U) ^ 2 := by
    calc _ ≤ ∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs (4005 / 2),
            ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff,
            not_le] at hρ
          have hre := mem_Ioo.mp (re_mem_Ioo_of_zetaEntireCompletion_eq_zero
            (mem_zetaZeroSupport_iff.mp ρ.property))
          have hker := norm_hannKernel_le_one hh0 hre.1.le
          have h1 : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ 1 / |(ρ : ℂ).im| :=
            (div_le_div_of_nonneg_right hker (norm_nonneg _)).trans
              (one_div_le_one_div_of_le (by linarith only [hρ.2]) (Complex.abs_im_le_norm _))
          calc g ρ ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) * (1 / |(ρ : ℂ).im|) :=
                mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
            _ = ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| := by ring
      _ ≤ (Real.log U) ^ 2 := sum_band_inv_im_le hT0_le_U
  have hpart2 : (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U, g ρ) ≤ Real.log U := by
    have hU2000 : 2000 ≤ U := by linarith only [hT0_le_U]
    have hsum_inv4 := summable_tail_inv_pow_four (by linarith only [hU2000] : 2 ≤ U)
    have hfin_le : (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U, g ρ) ≤
        ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
          ∑' ρ : zetaZeroSupport,
            if U < |(ρ : ℂ).im| then
              ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
            else 0 := by
      calc _ ≤ ∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U,
              ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
                (if U < |(ρ : ℂ).im| then
                  ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
                else 0) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff,
              not_le] at hρ
            simp only [hρ.2, ↓reduceIte]
            have hkern := norm_hannKernel_div_le_tail hh0 hρ.2
            calc g ρ ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                    ((4 / 3 : ℝ) * (w ^ 3 / Real.pi) / |(ρ : ℂ).im| ^ 4) :=
                  mul_le_mul_of_nonneg_left hkern (Nat.cast_nonneg _)
              _ = ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
                    (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4) := by
                  ring
        _ = ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) *
              ∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U,
                (if U < |(ρ : ℂ).im| then
                  ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) / |(ρ : ℂ).im| ^ 4
                else 0) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hsum_inv4.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity) (by positivity)
    have htailU := tsum_tail_inv_pow_four_le hU2000
    have hwU : w ^ 3 / U ^ 3 ≤ 1 / 8 := by
      have h2w : 2 * w ≤ U := by dsimp [U]; linarith only []
      have h8 : 8 * w ^ 3 ≤ U ^ 3 := by
        calc 8 * w ^ 3 = (2 * w) ^ 3 := by ring
          _ ≤ U ^ 3 := pow_le_pow_left₀ (by linarith only [hLpos, hw_ge]) h2w 3
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h8]
    have hlogU_ge : (6.9 : ℝ) ≤ Real.log U := by
      have h1024 : (1024 : ℝ) ≤ U := by linarith only [hU2000]
      have hl : Real.log 1024 = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; ring
      linarith only [hl, Real.log_le_log (by norm_num) h1024, Real.log_two_gt_d9]
    have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d2]
    have hprod : ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) * ((5 * Real.log U + 4) / (7 * U ^ 3)) ≤
        Real.log U := by
      have hrew : ((4 / 3 : ℝ) * (w ^ 3 / Real.pi)) * ((5 * Real.log U + 4) / (7 * U ^ 3)) =
          (4 / (21 * Real.pi)) * (w ^ 3 / U ^ 3) * (5 * Real.log U + 4) := by
        have hU0 : U ≠ 0 := by linarith only [hU2000]
        field_simp [Real.pi_ne_zero, hU0]; ring
      rw [hrew]
      have h421 : 4 / (21 * Real.pi) ≤ 4 / 63 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi3])
      have h1 : (4 / (21 * Real.pi)) * (w ^ 3 / U ^ 3) ≤ (4 / 63) * (1 / 8) := by gcongr
      have h2 : (4 / (21 * Real.pi)) * (w ^ 3 / U ^ 3) * (5 * Real.log U + 4) ≤
          (4 / 63) * (1 / 8) * (5 * Real.log U + 4) :=
        mul_le_mul_of_nonneg_right h1 (by linarith only [hlogU_ge])
      exact h2.trans (by linarith only [hlogU_ge])
    exact hfin_le.trans ((mul_le_mul_of_nonneg_left htailU (by positivity)).trans hprod)
  have hU_le26 : U ≤ 26 * L := by dsimp [U]; linarith only [hw_le, hL]
  have hlogU_le : Real.log U ≤ Real.log L + 3.26 := by
    have hle := Real.log_le_log (by linarith only [hT0_le_U]) hU_le26
    rw [Real.log_mul (by norm_num) hLpos.ne'] at hle
    linarith only [hle, log_26_le]
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hT0_le_U])
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
  have hsq : (Real.log U) ^ 2 ≤ (Real.log L + 3.26) ^ 2 := by
    nlinarith only [hlogU_nn, hlogL_nn, hlogU_le]
  calc (∑ ρ ∈ zetaZeroFinsetAbs U \ zetaZeroFinsetAbs (4005 / 2), g ρ) +
        (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs U, g ρ)
      ≤ (Real.log U) ^ 2 + Real.log U := by gcongr
    _ ≤ (Real.log L + 4.5) ^ 2 := by nlinarith only [hsq, hlogU_le, hlogL_nn]

public theorem theta_ge_of_log_ge_2000 {x : ℝ} (hx : 200000 ≤ x) (hL : 2000 ≤ Real.log x) :
    x * (1 - 19 / 20 / Real.log x) ≤ Chebyshev.theta x := by
  set L : ℝ := Real.log x
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLpos : 0 < L := by linarith
  set h : ℝ := 1 / (2 * L)
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hhx : Real.exp h < x := by
    rw [← Real.exp_log hx0]
    refine Real.exp_lt_exp.mpr ?_
    change h < L
    dsimp [h]
    have h1 : 1 / (2 * L) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase := theta_ge_of_high_zeros hx hh0 hhx
  have hw_eq : 2 * Real.pi / h = 4 * Real.pi * L := by dsimp [h]; field_simp [hLpos.ne']; ring
  set Tc : ℝ := 5 * L ^ 2
  have hT0_le_Tc : 4005 / 2 ≤ Tc := by dsimp [Tc]; nlinarith
  let f : zetaZeroSupport → ℝ := fun ρ ↦
    ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
      x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ ↦ by dsimp [f]; positivity
  have hf_sum : Summable f := summable_hannKernel_zero_term hx1 hh0
  have hsplit := tsum_split_zetaZero_two hf_nn hf_sum hT0_le_Tc
  have hTw : 2 * (2 * Real.pi / h) + 2 ≤ Tc := by
    rw [hw_eq]; dsimp [Tc]; nlinarith [Real.pi_lt_d4]
  have htail_le : (∑' ρ : zetaZeroSupport, if Tc < |(ρ : ℂ).im| then f ρ else 0) ≤
      x * (1 / 100 / L) := by
    have hraw := high_zero_tail_le hx1 hh0 (by dsimp [Tc]; nlinarith) hTw
    rw [hw_eq] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left (log_ge_2000_tail_coeff hL) hx0.le)
  have hband_factor : ∀ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2),
      x ^ (ρ : ℂ).re ≤ x * Real.exp (-L / (7.46 * Real.log Tc)) := by
    intro ρ hρ
    rw [Finset.mem_sdiff, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinsetAbs_iff, not_le] at hρ
    have hzf := zeroFreeRegion_rosserSchoenfeld ρ (by linarith)
    have hlog_le : Real.log |(ρ : ℂ).im| ≤ Real.log Tc := Real.log_le_log (by linarith) hρ.1
    have hden_pos : 0 < 7.46 * Real.log |(ρ : ℂ).im| - 10 := by
      have hl1024 : Real.log 1024 ≤ Real.log |(ρ : ℂ).im| :=
        Real.log_le_log (by norm_num) (by linarith)
      have hl : Real.log 1024 = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_gt_d9]
    have hinv : 1 / (7.46 * Real.log Tc) ≤ 1 - (ρ : ℂ).re :=
      (one_div_le_one_div_of_le hden_pos (by linarith)).trans hzf
    rw [Real.rpow_def_of_pos hx0]
    conv_rhs => rw [← Real.exp_log hx0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    change L * (ρ : ℂ).re ≤ L + -L / (7.46 * Real.log Tc)
    have hmul : L * (1 / (7.46 * Real.log Tc)) ≤ L * (1 - (ρ : ℂ).re) :=
      mul_le_mul_of_nonneg_left hinv hLpos.le
    rw [mul_one_div] at hmul
    rw [neg_div]
    linarith
  have hband_le : (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2), f ρ) ≤
      x * (0.65 / L) := by
    calc (∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2), f ρ)
        ≤ ∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2),
            (x * Real.exp (-L / (7.46 * Real.log Tc))) *
              (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          dsimp [f]
          have hf1 := hband_factor ρ hρ
          calc ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                  x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
              ≤ ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                  (x * Real.exp (-L / (7.46 * Real.log Tc))) *
                  (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) := by gcongr
            _ = (x * Real.exp (-L / (7.46 * Real.log Tc))) *
                  (((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                    (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := by ring
      _ = (x * Real.exp (-L / (7.46 * Real.log Tc))) *
            ∑ ρ ∈ zetaZeroFinsetAbs Tc \ zetaZeroFinsetAbs (4005 / 2),
              ((divisor zetaEntireCompletion univ ρ).toNat : ℝ) *
                (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (x * Real.exp (-L / (7.46 * Real.log Tc))) * (Real.log L + 4.5) ^ 2 :=
          mul_le_mul_of_nonneg_left (log_ge_2000_band_unw hL) (by positivity)
      _ ≤ x * (0.65 / L) := by
          have hexp_band := log_ge_2000_exp_band hL
          have h1 : L * Real.exp (-L / (7.46 * Real.log Tc)) * (Real.log L + 4.5) ^ 2 / L ≤
              0.65 / L := div_le_div_of_nonneg_right hexp_band hLpos.le
          have h2 : L * Real.exp (-L / (7.46 * Real.log Tc)) * (Real.log L + 4.5) ^ 2 / L =
              Real.exp (-L / (7.46 * Real.log Tc)) * (Real.log L + 4.5) ^ 2 := by
            field_simp [hLpos.ne']
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 hx0.le
          linarith
  have hlow_decay : 13 * Real.exp (-L / 2) ≤ 0.01 / L := by
    have hsum4 : 1 + L / 2 + (L / 2) ^ 2 / 2 + (L / 2) ^ 3 / 6 ≤ Real.exp (L / 2) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ L / 2) 4
    have hL2 : (4000000 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL3 : 4000000 * L ≤ L ^ 3 := by nlinarith
    have h1 : 1300 * L ≤ Real.exp (L / 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-L / 2))
    rw [← Real.exp_add, show L / 2 + -L / 2 = 0 by ring, Real.exp_zero] at hmul
    rw [le_div_iff₀ hLpos]
    linarith
  have hh_half : h / 2 = 0.25 / L := by dsimp [h]; ring
  have htot : x * (h / 2 + 13 * Real.exp (-L / 2)) +
      (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0) ≤
      x * (19 / 20 / L) := by
    have hsum_hi : (∑' ρ : zetaZeroSupport, if 4005 / 2 < |(ρ : ℂ).im| then f ρ else 0) ≤
        x * (0.65 / L + 1 / 100 / L) := by rw [hsplit]; linarith
    have hlow_x : x * (h / 2 + 13 * Real.exp (-L / 2)) ≤ x * (0.25 / L + 0.01 / L) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have h092 : (0.25 / L + 0.01 / L) + (0.65 / L + 1 / 100 / L) ≤ 19 / 20 / L := by
      rw [show (0.25 / L + 0.01 / L) + (0.65 / L + 1 / 100 / L) = 0.92 / L by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hLpos.le
    have h92 : x * (0.25 / L + 0.01 / L) + x * (0.65 / L + 1 / 100 / L) ≤ x * (19 / 20 / L) := by
      nlinarith
    linarith
  have hrew : x * (1 - h / 2 - 13 * Real.exp (-L / 2)) =
      x - x * (h / 2 + 13 * Real.exp (-L / 2)) := by ring
  have hrew2 : x * (1 - 19 / 20 / L) = x - x * (19 / 20 / L) := by ring
  rw [hrew2]
  linarith

end Nat.ExplicitPrimeAbundancy
