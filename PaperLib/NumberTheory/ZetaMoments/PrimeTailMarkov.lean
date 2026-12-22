module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.Analytic.HarperSplitting
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal

/-!
# Stirling-Markov Tail Bounds for Soundararajan's Prime Dirichlet Polynomials

Self-contained measure and combinatorial infrastructure for Soundararajan's conditional upper-tail
bounds on `zetaLargeValueSet T V = {t ∈ [T, 2T] : ‖riemannZeta (1 / 2 + t * I)‖ ≥ exp V}`:
1. `RiemannZeta.zetaLargeValueSet` and its `@[simp]`, measurability, and monotonicity API.
2. Stirling's `√n` upper bound `factorial_le_exp_mul_sqrt_mul_div_exp_pow` (`n! ≤ e √n (n/e)^n`)
   and the telescoping bound `sum_Icc_one_div_sqrt_le` (`∑_{1 ≤ n ≤ N} 1 / √n ≤ 2 √N`).
3. Mertens prime-square sum bound `norm_sum_primeSq_le`, `RiemannZeta.soundPrimeCoeff`,
   `RiemannZeta.soundPrimeSum`, and Stirling-Markov tail estimates across Regimes 1 and 2
   (`volume_soundPrimeSum_regime1_le` and `volume_soundPrimeSum_regime2_le`).

## Main declarations

- `RiemannZeta.zetaLargeValueSet`, `RiemannZeta.zetaLargeValueSet_def`,
  `RiemannZeta.mem_zetaLargeValueSet_iff`, `RiemannZeta.zetaLargeValueSet_subset_Icc`,
  `RiemannZeta.measurableSet_zetaLargeValueSet`, `RiemannZeta.zetaLargeValueSet_anti_right`.
- `RiemannZeta.factorial_le_exp_mul_sqrt_mul_div_exp_pow`,
  `RiemannZeta.sum_Icc_one_div_sqrt_le`, `RiemannZeta.norm_sum_primeSq_le`.
- `RiemannZeta.soundPrimeCoeff`, `RiemannZeta.soundPrimeCoeff_def`,
  `RiemannZeta.soundPrimeCoeff_nonneg_and_le_one`, `RiemannZeta.soundPrimeSum`,
  `RiemannZeta.soundPrimeSum_def`, `RiemannZeta.soundPrimeSum_split`,
  `RiemannZeta.volume_norm_sum_prime_le_stirling`,
  `RiemannZeta.volume_zetaLargeValueSet_le_add_of_split`.
- `RiemannZeta.volume_soundPrimeSum_regime1_le`,
  `RiemannZeta.volume_soundPrimeSum_regime2_le`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

/-! ### Large-Value Set API -/

/-- The large-value level set
`S(T, V) = {t ∈ [T, 2T] : Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖}`. -/
noncomputable def zetaLargeValueSet (T V : ℝ) : Set ℝ :=
  {t ∈ Set.Icc T (2 * T) | Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}

/-- Definitional unfolding of `RiemannZeta.zetaLargeValueSet`. -/
lemma zetaLargeValueSet_def (T V : ℝ) :
    zetaLargeValueSet T V =
      {t ∈ Set.Icc T (2 * T) |
        Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} := rfl

@[simp, grind =]
theorem mem_zetaLargeValueSet_iff {T V t : ℝ} :
    t ∈ zetaLargeValueSet T V ↔
      t ∈ Set.Icc T (2 * T) ∧
        Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := Iff.rfl

/-- Every element of `zetaLargeValueSet T V` lies in `[T, 2 * T]`. -/
theorem zetaLargeValueSet_subset_Icc (T V : ℝ) :
    zetaLargeValueSet T V ⊆ Set.Icc T (2 * T) := fun _ ht ↦ ht.1

/-- Measurability of `RiemannZeta.zetaLargeValueSet T V`. -/
theorem measurableSet_zetaLargeValueSet (T V : ℝ) :
    MeasurableSet (zetaLargeValueSet T V) := by
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun t h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero] at hre
    norm_num at hre
  have hlin : Continuous fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hζ : Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
    (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (hne t)).continuousAt hlin.continuousAt).norm
  have heq : zetaLargeValueSet T V =
      Set.Icc T (2 * T) ∩
        {t : ℝ | Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} := by
    ext t; simp [zetaLargeValueSet_def]
  rw [heq]
  exact measurableSet_Icc.inter (isClosed_le continuous_const hζ).measurableSet

/-- Monotonicity of `RiemannZeta.zetaLargeValueSet` in the threshold `V`: larger thresholds
produce smaller level sets. -/
theorem zetaLargeValueSet_anti_right (T : ℝ) {V₁ V₂ : ℝ} (hV : V₁ ≤ V₂) :
    zetaLargeValueSet T V₂ ⊆ zetaLargeValueSet T V₁ := fun _ ⟨ht, hge⟩ ↦
  ⟨ht, (Real.exp_le_exp.mpr hV).trans hge⟩

/-! ### Self-Contained Stirling `√n` Upper Bound and Telescoping `1 / √n` Sum -/

private lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  have hf_deriv : ∀ x ∈ Set.uIcc 0 u,
      HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t)
        (2 * x ^ 2 / (1 - x ^ 2)) x := fun x hx ↦ by
    rw [Set.uIcc_of_le hu0] at hx
    have h1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h2 : 1 - x ≠ 0 := by linarith [hx.2]
    have h3 : 1 - x ^ 2 ≠ 0 := by have : x < 1 := hx.2.trans_lt hu1; nlinarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log h1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-(1 / (1 - x))) x := by
      have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by norm_num)
      simpa [neg_div] using hs.log h2
    have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul 2
    refine ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv ?_
    field_simp [h1, h2, h3]; ring
  have hf_cont : ContinuousOn (fun x : ℝ ↦ 2 * x ^ 2 / (1 - x ^ 2)) (Set.uIcc 0 u) := by
    rw [Set.uIcc_of_le hu0]
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun x hx ↦ by
      have hx_lt1 : x < 1 := hx.2.trans_lt hu1; nlinarith [hx.1]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_cont.intervalIntegrable
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..u, 2 * x ^ 2 / (1 - x ^ 2) :=
    intervalIntegral.integral_nonneg hu0 fun x hx ↦ by
      have hx_lt1 : x < 1 := hx.2.trans_lt hu1
      exact div_nonneg (by positivity) (by nlinarith [hx.1])
  rw [hint] at hnn
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hnn
  linarith

/-- **Stirling `√n` upper bound**: `(n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * (n / e)^n`
for every `1 ≤ n`. -/
theorem factorial_le_exp_mul_sqrt_mul_div_exp_pow :
    ∀ {n : ℕ}, 1 ≤ n →
      (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  let w : ℕ → ℝ := fun n ↦
    (n.factorial : ℝ) / (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n)
  have hw_one : w 1 = Real.exp 1 := by simp [w]
  have hw_step : ∀ m : ℕ, 1 ≤ m → w (m + 1) ≤ w m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hu : 1 ≤ ((m : ℝ) + 1 / 2) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hlog := two_mul_le_log_one_add_div_one_sub
        (u := 1 / (2 * (m : ℝ) + 1)) (by positivity)
        ((div_lt_one (by linarith)).mpr (by linarith))
      have hrat : (1 + 1 / (2 * (m : ℝ) + 1)) / (1 - 1 / (2 * (m : ℝ) + 1)) =
          ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne', (by linarith : 2 * (m : ℝ) + 1 ≠ 0)]; ring
      rw [hrat] at hlog
      have hm2_pos : 0 < 2 * (m : ℝ) + 1 := by linarith
      calc (1 : ℝ) = ((m : ℝ) + 1 / 2) * (2 * (1 / (2 * (m : ℝ) + 1))) := by
            field_simp [hm2_pos.ne']
        _ ≤ ((m : ℝ) + 1 / 2) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
    have hexp_le : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) := by
      rw [Real.rpow_def_of_pos (div_pos hm1_pos hm_pos), mul_comm]
      exact Real.exp_le_exp.mpr hu
    have hpow_rpow : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ ((m : ℝ) + 1 / 2) =
        (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m * Real.sqrt ((m + 1 : ℕ) : ℝ) / Real.sqrt (m : ℝ) := by
      rw [Real.rpow_add (div_pos hm1_pos hm_pos), Real.rpow_natCast,
        Real.div_rpow hm1_pos.le hm_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring
    rw [hpow_rpow, le_div_iff₀ (Real.sqrt_pos.mpr hm_pos)] at hexp_le
    have hcore : Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * ((m + 1 : ℕ) : ℝ) ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le
        (mul_nonneg (pow_nonneg (div_nonneg hm_pos.le he_pos.le) m)
          (div_nonneg hm1_pos.le he_pos.le))
      have h1 : Real.exp 1 * Real.sqrt (m : ℝ) *
            (((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / Real.exp 1)) =
          Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * ((m + 1 : ℕ) : ℝ) := by
        field_simp [he_pos.ne']
      have h2 : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            (((m : ℝ) / Real.exp 1) ^ m * (((m + 1 : ℕ) : ℝ) / Real.exp 1)) =
          Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        rw [div_pow, div_pow, div_pow, pow_succ]
        field_simp [hm_pos.ne', he_pos.ne']; ring
      linarith
    have hden_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
      by positivity
    have hden_m_pos : 0 < Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    dsimp [w]
    rw [div_le_div_iff₀ hden_pos hden_m_pos, Nat.factorial_succ, Nat.cast_mul]
    calc (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m)
        = (m.factorial : ℝ) *
            (Real.sqrt (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (m.factorial : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg _)
  intro n hn
  have hw_le : w n ≤ w 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hw_step m hm).trans ih
  rw [hw_one] at hw_le
  have hden_pos : 0 < Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [show w n = (n.factorial : ℝ) / (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) from rfl,
    div_le_iff₀ hden_pos] at hw_le
  linarith

/-- **Telescoping reciprocal-square-root bound**: `∑ n ∈ Finset.Icc 1 N, 1 / √n ≤ 2 √N`. -/
theorem sum_Icc_one_div_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      have hpos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by positivity
      have hdiff_id : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
        have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hsum_le : Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) ≤
          2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        linarith [Real.sqrt_le_sqrt (by push_cast; linarith : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ))]
      have h0 : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) =
          2 * (1 / (2 * Real.sqrt ((N + 1 : ℕ) : ℝ))) := by ring
      have h1 : 1 / (2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) ≤
          1 / (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) :=
        one_div_le_one_div_of_le hpos hsum_le
      have h2 : 1 / (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) =
          Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ) := by
        rw [div_eq_iff hpos.ne', hdiff_id]
      linarith
    linarith

/-! ### Mertens, Prime-Square, and Stirling-Markov Infrastructure -/

private lemma meisselMertensConstant_lt_two_thirds :
    EulerProduct.meisselMertensConstant < 2 / 3 := by
  have hid := EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect
  have hnn : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    tsum_nonneg EulerProduct.primeLogDefect_nonneg
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Prime-square sum bound for `p ≤ min(√x, log T)` when `e ≤ T` and `15 ≤ log (log T)`. -/
theorem norm_sum_primeSq_le {T x t : ℝ} (hT : Real.exp 1 ≤ T)
    (hL₂ : 15 ≤ Real.log (Real.log T)) :
    ‖∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ ≤
      (1 / 2 : ℝ) * Real.log (Real.log (Real.log T)) + 1 := by
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one
    ((Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT))
  have hlogT : 2 ≤ Real.log T := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    have h2 : Real.exp 1 ≤ Real.exp 15 := Real.exp_le_exp.mpr (by norm_num)
    have h3 : Real.exp 15 ≤ Real.log T :=
      (Real.exp_le_exp.mpr hL₂).trans_eq (Real.exp_log hlogT_pos)
    linarith
  have hsub : Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1) ⊆
      Nat.primesBelow (⌊Real.log T⌋₊ + 1) := fun p hp ↦ by
    simp only [Nat.mem_primesBelow, Nat.lt_succ_iff] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (min_le_right _ _)), hp.2⟩
  have hterm : ∀ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
      ‖((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ =
        (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp ↦ by
    have hp_prime := (Nat.mem_primesBelow.mp hp).2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_natCast_cpow_of_pos hp_prime.pos,
      show ((1 : ℂ) + 2 * (t : ℂ) * Complex.I).re = 1 by simp, Real.rpow_one]
    ring
  have hmert := AnalyticNumberTheory.sum_inv_primes_le hlogT
  have h15 : 15 / Real.log (Real.log T) ≤ 1 := (div_le_one (by linarith)).mpr hL₂
  calc ‖∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1), _‖
      ≤ ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
          ‖((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = (1 / 2 : ℝ) * ∑ p ∈ Nat.primesBelow (⌊min (Real.sqrt x) (Real.log T)⌋₊ + 1),
          (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1), (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.log (Real.log (Real.log T)) + EulerProduct.meisselMertensConstant +
          15 / Real.log (Real.log T)) := mul_le_mul_of_nonneg_left hmert (by norm_num)
    _ ≤ (1 / 2 : ℝ) * Real.log (Real.log (Real.log T)) + 1 := by
        linarith [meisselMertensConstant_lt_two_thirds]

/-- Soundararajan prime weight `p^{-0.492 / log x} * (log(x / p) / log x)`. -/
noncomputable def soundPrimeCoeff (x : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x) * (Real.log (x / (p : ℝ)) / Real.log x)

/-- Definitional unfolding of `RiemannZeta.soundPrimeCoeff`. -/
lemma soundPrimeCoeff_def (x : ℝ) (p : ℕ) :
    soundPrimeCoeff x p =
      (p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x) * (Real.log (x / (p : ℝ)) / Real.log x) := rfl

/-- Soundararajan prime Dirichlet polynomial at `λ = 0.492`. -/
noncomputable def soundPrimeSum (x t : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
    (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + (492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ) +
      (t : ℂ) * Complex.I) *
      ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ)

/-- Definitional unfolding of `RiemannZeta.soundPrimeSum`. -/
lemma soundPrimeSum_def (x t : ℝ) :
    soundPrimeSum x t =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + (492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) *
          ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ) := rfl

/-- Bounds `0 ≤ soundPrimeCoeff x p ≤ 1` for `2 ≤ x` and `1 ≤ p ≤ x`. -/
theorem soundPrimeCoeff_nonneg_and_le_one {x : ℝ} {p : ℕ}
    (hx : 2 ≤ x) (hp1 : 1 ≤ p) (hpx : (p : ℝ) ≤ x) :
    0 ≤ soundPrimeCoeff x p ∧ soundPrimeCoeff x p ≤ 1 := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp_ge1
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow_nn : 0 ≤ (p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x) := Real.rpow_nonneg hp_pos.le _
  have hpow_le1 : (p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x) ≤ 1 := by
    calc (p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x)
        ≤ (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
            hlogx.le)
      _ = 1 := Real.rpow_zero _
  have hlog_nn : 0 ≤ Real.log (x / (p : ℝ)) / Real.log x :=
    div_nonneg (Real.log_nonneg ((one_le_div hp_pos).mpr hpx)) hlogx.le
  have hlog_le1 : Real.log (x / (p : ℝ)) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx]
    exact Real.log_le_log (div_pos (by linarith) hp_pos) (div_le_self (by linarith) hp_ge1)
  rw [soundPrimeCoeff_def]
  exact ⟨mul_nonneg hpow_nn hlog_nn,
    (mul_le_mul_of_nonneg_left hlog_le1 hpow_nn).trans ((mul_one _).trans_le hpow_le1)⟩

/-- Splitting `RiemannZeta.soundPrimeSum x t` at an intermediate prime cutoff `2 ≤ z ≤ x`. -/
theorem soundPrimeSum_split {x z : ℝ} (hz2 : 2 ≤ z) (hzx : z ≤ x) (t : ℝ) :
    soundPrimeSum x t =
      (∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) +
      (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hsub : Nat.primesBelow (⌊z⌋₊ + 1) ⊆ Nat.primesBelow (⌊x⌋₊ + 1) := fun p hp ↦ by
    simp only [Nat.mem_primesBelow, Nat.lt_succ_iff] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hzx), hp.2⟩
  have hterm : ∀ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      (1 : ℂ) / (p : ℂ) ^ (((1 / 2 + (492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ) +
        (t : ℂ) * Complex.I) * ((Real.log (x / (p : ℝ)) / Real.log x : ℝ) : ℂ) =
      ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) :=
    fun p hp ↦ by
    have hp_prime := (Nat.mem_primesBelow.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hcpow : (p : ℂ) ^ (((1 / 2 + (492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ) +
          (t : ℂ) * Complex.I) =
        (p : ℂ) ^ (((492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ) *
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Complex.cpow_add _ _ hp_ne]
      congr 1; push_cast; ring
    have hrpow : (((p : ℝ) ^ (-(492 / 1000 : ℝ) / Real.log x) : ℝ) : ℂ) =
        ((p : ℂ) ^ (((492 / 1000 : ℝ) / Real.log x : ℝ) : ℂ))⁻¹ := by
      rw [Real.rpow_def_of_pos hp_pos, Complex.cpow_def_of_ne_zero hp_ne, ← Complex.exp_neg,
        Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le]
      push_cast; ring_nf
    rw [soundPrimeCoeff_def, Complex.ofReal_mul, hcpow, hrpow, div_mul_eq_div_div, div_eq_mul_inv]
    ring
  rw [soundPrimeSum_def, Finset.sum_congr rfl hterm, ← Finset.sum_sdiff hsub, add_comm]
  congr 1
  have hite : (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
        (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        if z < (p : ℝ) then
          ((soundPrimeCoeff x p : ℝ) : ℂ) / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)
        else 0 := Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hite, ← Finset.sum_filter]
  have hflt : (Nat.primesBelow (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ z < (p : ℝ)) =
      Nat.primesBelow (⌊x⌋₊ + 1) \ Nat.primesBelow (⌊z⌋₊ + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨hpx, hp⟩, hzp⟩
      refine ⟨⟨hpx, hp⟩, fun ⟨hpz, _⟩ ↦ ?_⟩
      linarith [(Nat.cast_le.mpr hpz).trans (Nat.floor_le (by linarith))]
    · rintro ⟨⟨hpx, hp⟩, hnot⟩
      refine ⟨⟨hpx, hp⟩, ?_⟩
      by_contra hle; push Not at hle
      exact hnot ⟨(Nat.le_floor_iff (by linarith)).mpr hle, hp⟩
  rw [hflt]

/-- Stirling-Markov measure bound for prime Dirichlet polynomials on `[T, 2T]`. -/
theorem volume_norm_sum_prime_le_stirling
    {T x V S : ℝ} {k : ℕ} (hT : 0 < T) (hx : 2 ≤ x) (hxk : x ^ k ≤ T)
    (hk : 1 ≤ k) (hV : 0 < V) (c : ℕ → ℂ)
    (hcS : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ) ≤ S) :
    (volume {t ∈ Set.Icc T (2 * T) |
        V ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
          c p / (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k : ℝ) *
        (k * S / (Real.exp 1 * V ^ 2)) ^ k := by
  have hmarkov := AnalyticNumberTheory.volume_norm_sum_prime_div_sqrt_ge_le hT hx hxk hV c
  have hstirl := factorial_le_exp_mul_sqrt_mul_div_exp_pow hk
  have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_pow : (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ k ≤ S ^ k :=
    pow_le_pow_left₀ hsum_nn hcS k
  have hV_eq : V ^ (2 * k) = (V ^ 2) ^ k := by rw [pow_mul]
  refine hmarkov.trans ?_
  rw [hV_eq]
  calc T * (1 + 2 * Real.pi) * (k.factorial : ℝ) *
        (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), ‖c p‖ ^ 2 / (p : ℝ)) ^ k / (V ^ 2) ^ k
      ≤ T * (1 + 2 * Real.pi) *
          (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) * S ^ k / (V ^ 2) ^ k := by
        gcongr
    _ = (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k : ℝ) *
          (k * S / (Real.exp 1 * V ^ 2)) ^ k := by
        rw [div_pow, div_pow]
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hV_ne : V ≠ 0 := hV.ne'
        field_simp [he_ne, hV_ne]
        rw [mul_pow, mul_pow]; ring

/-- Union measure bound for `RiemannZeta.zetaLargeValueSet T V` from a covering by two subsets
of `[T, 2T]`. -/
theorem volume_zetaLargeValueSet_le_add_of_split {T V B₁ B₂ : ℝ} {A₁ A₂ : Set ℝ}
    (hsub : zetaLargeValueSet T V ⊆ A₁ ∪ A₂)
    (hA₁_sub : A₁ ⊆ Set.Icc T (2 * T)) (hA₂_sub : A₂ ⊆ Set.Icc T (2 * T))
    (hB₁ : (volume A₁).toReal ≤ B₁) (hB₂ : (volume A₂).toReal ≤ B₂) :
    (volume (zetaLargeValueSet T V)).toReal ≤ B₁ + B₂ := by
  have hfin₁ : volume A₁ ≠ ⊤ := ne_of_lt ((measure_mono hA₁_sub).trans_lt (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hfin₂ : volume A₂ ≠ ⊤ := ne_of_lt ((measure_mono hA₂_sub).trans_lt (by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
  have hmeas : volume (zetaLargeValueSet T V) ≤ volume A₁ + volume A₂ :=
    (measure_mono hsub).trans (measure_union_le A₁ A₂)
  have hto : (volume (zetaLargeValueSet T V)).toReal ≤ (volume A₁ + volume A₂).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hmeas
  rw [ENNReal.toReal_add hfin₁ hfin₂] at hto
  linarith

/-- Helper upper bound on `∑ ‖soundPrimeCoeff x p‖^2 / p` over `p ≤ z` when `2 ≤ z ≤ x`. -/
theorem sum_soundPrimeCoeff_norm_sq_div_le {x z : ℝ} (hx2 : 2 ≤ x) (hzx : z ≤ x) :
    ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
      ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤
      ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / (p : ℝ) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_mem := Nat.mem_primesBelow.mp hp
  have hp_le_z : (p : ℝ) ≤ z := (Nat.le_floor_iff (by
    by_contra hneg; push Not at hneg
    have hfl : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
    rw [hfl] at hp_mem; have := hp_mem.2.two_le; omega)).mp (Nat.lt_succ_iff.mp hp_mem.1)
  have hbd := soundPrimeCoeff_nonneg_and_le_one hx2 hp_mem.2.one_le (hp_le_z.trans hzx)
  rw [Complex.norm_real, Real.norm_of_nonneg hbd.1]
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

/-- Helper upper bound on `∑ ‖if z < p then soundPrimeCoeff x p else 0‖^2 / p` over `p ≤ x`. -/
theorem sum_if_gt_soundPrimeCoeff_norm_sq_div_le {x z : ℝ} (hx2 : 2 ≤ x) :
    ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
      ∑ p ∈ (Nat.primesBelow (⌊x⌋₊ + 1)).filter (fun p : ℕ ↦ z < (p : ℝ)), (1 : ℝ) / (p : ℝ) := by
  have hterm : ∀ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
        if z < (p : ℝ) then (1 : ℝ) / (p : ℝ) else 0 := fun p hp ↦ by
    by_cases hzp : z < (p : ℝ)
    · rw [ite_eq_left hzp, ite_eq_left hzp]
      have hp_mem := Nat.mem_primesBelow.mp hp
      have hp_le_x : (p : ℝ) ≤ x :=
        (Nat.le_floor_iff (by linarith)).mp (Nat.lt_succ_iff.mp hp_mem.1)
      have hbd := soundPrimeCoeff_nonneg_and_le_one hx2 hp_mem.2.one_le hp_le_x
      rw [Complex.norm_real, Real.norm_of_nonneg hbd.1]
      exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    · rw [ite_eq_right hzp, ite_eq_right hzp, norm_zero, sq, zero_mul, zero_div]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_filter]

private lemma large_scale_facts {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 1000)) ≤ T) :
    let L₂ := Real.log (Real.log T)
    let L₃ := Real.log L₂
    1000 ≤ L₃ ∧ (10 : ℝ) ^ 100 ≤ L₂ ∧ L₃ ^ 4 ≤ 202 * Real.sqrt L₂ ∧
      L₃ ^ 2 ≤ Real.sqrt L₂ / 4000 ∧ 20 * L₂ ≤ Real.exp (L₂ / 2) ∧
      Real.exp (Real.exp 2) < T := by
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
  have hL₃_2 : L₃ ^ 2 ≤ Real.sqrt L₂ / 4000 := by
    have hmul : (1000 : ℝ) ^ 2 * L₃ ^ 2 ≤ L₃ ^ 4 := by
      calc (1000 : ℝ) ^ 2 * L₃ ^ 2 ≤ L₃ ^ 2 * L₃ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL₃_ge 2) (sq_nonneg _)
        _ = L₃ ^ 4 := by ring
    calc L₃ ^ 2 ≤ L₃ ^ 4 / (1000 : ℝ) ^ 2 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
      _ ≤ 202 * Real.sqrt L₂ / (1000 : ℝ) ^ 2 := by gcongr
      _ ≤ Real.sqrt L₂ / 4000 := by
          have hnn := Real.sqrt_nonneg L₂
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
          linarith
  have hexp_L₂ : 20 * L₂ ≤ Real.exp (L₂ / 2) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := L₂ / 2) (by linarith)
    nlinarith
  exact ⟨hL₃_ge, hL₂_100, hL₃_4, hL₃_2, hexp_L₂, hT_gt_e2⟩

private lemma soundPrimeSum_split_set_subset {T x z V E V₁ V₂ : ℝ} (hz2 : 2 ≤ z) (hzx : z ≤ x)
    (hV12 : V₁ + V₂ ≤ V - E) :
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

private lemma volume_union_Icc_subsets_le {T B₁ B₂ : ℝ} {S A₁ A₂ : Set ℝ}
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

private lemma sum_inv_primes_le_L2_of_exp {T x z : ℝ}
    (hx2 : 2 ≤ x) (hz2 : 2 ≤ z) (hzx : z ≤ x) (hlogz : 100 ≤ Real.log z)
    (hlog2z : Real.log (Real.log z) ≤ Real.log (Real.log T) - 1) :
    ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
      ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤ Real.log (Real.log T) := by
  refine (sum_soundPrimeCoeff_norm_sq_div_le hx2 hzx).trans ?_
  have hmert := AnalyticNumberTheory.sum_inv_primes_le hz2
  have h15 : 15 / Real.log z ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith [meisselMertensConstant_lt_two_thirds]

private lemma sum_if_gt_inv_primes_le_L3 {T x z : ℝ} (hz2 : 2 ≤ z) (hzx : z ≤ x)
    (hx2 : 2 ≤ x) (hlogz : 100 ≤ Real.log z)
    (hL₃ : 1000 ≤ Real.log (Real.log (Real.log T)))
    (hrat : Real.log x / Real.log z = Real.log (Real.log T)) :
    ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
      (11 / 10 : ℝ) * Real.log (Real.log (Real.log T)) := by
  refine (sum_if_gt_soundPrimeCoeff_norm_sq_div_le hx2).trans ?_
  have hmert := AnalyticNumberTheory.sum_inv_primes_Ioc_le hz2 hzx
  rw [hrat] at hmert
  have h30 : 30 / Real.log z ≤ (1 / 10 : ℝ) * Real.log (Real.log (Real.log T)) := by
    have h1 : 30 / Real.log z ≤ 1 := (div_le_one (by linarith : 0 < Real.log z)).mpr (by linarith)
    linarith
  linarith

private lemma markov_S1_bound {T x z V V₁ L₂ : ℝ} (hT : 0 < T)
    (hz2 : 2 ≤ z) (hL₂ : 0 < L₂) (hV : 0 < V) (hV₁ : 0 < V₁) (hV₁_le : V₁ ≤ V)
    (hk₁_ge : 1 ≤ Nat.floor (V₁ ^ 2 / L₂)) (hzk₁ : z ^ Nat.floor (V₁ ^ 2 / L₂) ≤ T)
    (hS₁ : ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
      ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤ L₂) :
    (volume {t ∈ Set.Icc T (2 * T) |
        V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
          ((soundPrimeCoeff x p : ℝ) : ℂ) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V₁ ^ 2 / L₂)) := by
  set k₁ : ℕ := Nat.floor (V₁ ^ 2 / L₂)
  have hst := volume_norm_sum_prime_le_stirling hT hz2 hzk₁ hk₁_ge hV₁
    (fun p ↦ ((soundPrimeCoeff x p : ℝ) : ℂ)) hS₁
  have hr₁_le : (k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2) ≤ Real.exp (-1) := by
    have hk₁_le : (k₁ : ℝ) * L₂ ≤ V₁ ^ 2 := (le_div_iff₀ hL₂).mp (Nat.floor_le (by positivity))
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (k₁ : ℝ) * L₂ * Real.exp 1 ≤ V₁ ^ 2 * Real.exp 1 := by
          exact mul_le_mul_of_nonneg_right hk₁_le (Real.exp_pos 1).le
      _ = 1 * (Real.exp 1 * V₁ ^ 2) := by ring
  have hpow_r₁ : ((k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2)) ^ k₁ ≤
      Real.exp 1 * Real.exp (-(V₁ ^ 2 / L₂)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hr₁_le k₁
    rw [← Real.exp_natCast_mul] at h1
    have hk₁_gt := Nat.lt_floor_add_one (V₁ ^ 2 / L₂)
    refine h1.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsqrt_k₁ : Real.sqrt (k₁ : ℝ) ≤ V / Real.sqrt L₂ := by
    have hk₁_le : (k₁ : ℝ) ≤ V₁ ^ 2 / L₂ := Nat.floor_le (by positivity)
    have hle_sq : (k₁ : ℝ) ≤ (V / Real.sqrt L₂) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hL₂.le]
      exact hk₁_le.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hV₁.le hV₁_le 2) hL₂.le)
    exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (by positivity))
  calc (volume _).toReal
      ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k₁ : ℝ) *
          ((k₁ : ℝ) * L₂ / (Real.exp 1 * V₁ ^ 2)) ^ k₁ := hst
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * (V / Real.sqrt L₂) *
          (Real.exp 1 * Real.exp (-(V₁ ^ 2 / L₂))) := by gcongr
    _ = ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
          Real.exp (-(V₁ ^ 2 / L₂)) := by
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring

private lemma coeff_sq_le_exp_frac {c K L : ℝ} (hc : 0 < c) (hL : 1000 ≤ L)
    (hnum : (Nat.factorial 10 : ℝ) * K ≤ c ^ 10 * 1000 ^ 8) :
    K * L ^ 2 ≤ Real.exp (c * L) := by
  have h1 := Real.pow_div_factorial_le_exp (c * L) (by positivity) 10
  rw [div_le_iff₀ (by positivity)] at h1
  have hpow8 : (1000 : ℝ) ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) hL 8
  have h2 : (Nat.factorial 10 : ℝ) * K * L ^ 2 ≤ (c * L) ^ 10 := by
    calc (Nat.factorial 10 : ℝ) * K * L ^ 2 ≤ (c ^ 10 * 1000 ^ 8) * L ^ 2 := by gcongr
      _ ≤ (c ^ 10 * L ^ 8) * L ^ 2 := by gcongr
      _ = (c * L) ^ 10 := by ring
  have hfact_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  exact le_of_mul_le_mul_left (by linarith) hfact_pos

private lemma markov_S2_bound_regime1 {T V x z L₂ L₃ A V₂ : ℝ}
    (hT_pos : 0 < T) (hT_gt_1 : 1 < T) (hL₂_pos : 0 < L₂) (hL₃_pos : 0 < L₃) (hV_pos : 0 < V)
    (hL₃_1000 : 1000 ≤ L₃) (hL₂_100 : (10 : ℝ) ^ 100 ≤ L₂)
    (hV_lo : 10 * Real.sqrt L₂ ≤ V) (hV_hi : V ≤ L₂)
    (hx2 : 2 ≤ x) (hz_ge2 : 2 ≤ z) (hzx : z ≤ x)
    (hx_eq : x = T ^ (A / V)) (hA_pos : 0 < A) (hA_def : A = (2 / 5 : ℝ) * L₃)
    (hV₂_def : V₂ = V / (10 * L₃)) (hV₂_pos : 0 < V₂)
    (hlogz_eq : Real.log z = (1 / L₂) * Real.log x) (hlogz_ge : 100 ≤ Real.log z)
    (hL₃_eq : L₃ = Real.log L₂) (hL₂_eq : L₂ = Real.log (Real.log T)) :
    (volume {t ∈ Set.Icc T (2 * T) |
      V₂ ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
  have hL₃_le_sqrt : L₃ ≤ (5 / 8 : ℝ) * Real.sqrt L₂ := by
    have hsq2 := Real.pow_div_factorial_le_exp (L₃ / 2) (by positivity) 2
    have hexp_half : Real.exp (L₃ / 2) = Real.sqrt L₂ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL₂_pos, hL₃_eq]; ring_nf
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, hexp_half, div_le_iff₀ (by norm_num)] at hsq2
    have hL₃_mul : 1000 * L₃ ≤ L₃ ^ 2 := by nlinarith only [hL₃_1000]
    linarith
  let k₂ : ℕ := Nat.floor (V / A)
  have hk₂_ge : 1 ≤ k₂ := by
    refine Nat.le_floor ?_; rw [Nat.cast_one, le_div_iff₀ hA_pos, one_mul, hA_def]
    linarith
  have hxk₂ : x ^ k₂ ≤ T := by
    rw [← Real.rpow_natCast x k₂, hx_eq, ← Real.rpow_mul hT_pos.le]
    have hexp_le : A / V * (k₂ : ℝ) ≤ 1 := by
      calc A / V * (k₂ : ℝ) ≤ A / V * (V / A) := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = 1 := by field_simp [hA_pos.ne', hV_pos.ne']
    calc T ^ (A / V * (k₂ : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
      _ = T := Real.rpow_one T
  have hS₂_le : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
      (11 / 10 : ℝ) * L₃ := by
    rw [hL₃_eq, hL₂_eq]
    refine sum_if_gt_inv_primes_le_L3 hz_ge2 hzx hx2 hlogz_ge
      (by rw [← hL₂_eq, ← hL₃_eq]; exact hL₃_1000) ?_
    calc Real.log x / Real.log z
        = Real.log x / ((1 / L₂) * Real.log x) := by rw [hlogz_eq]
      _ = L₂ := by
          have hx1 : 1 < x := by linarith
          field_simp [(Real.log_pos hx1).ne', hL₂_pos.ne']
      _ = Real.log (Real.log T) := hL₂_eq
  have hst := volume_norm_sum_prime_le_stirling hT_pos hx2 hxk₂ hk₂_ge hV₂_pos
    (fun p ↦ if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) hS₂_le
  have hr₂_le : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) ≤
      Real.exp (-(45 / 100 : ℝ) * L₃) := by
    have hk₂_le : (k₂ : ℝ) ≤ V / A := Nat.floor_le (by positivity)
    have hV_sq : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) ≤ 275 * L₃ ^ 2 / V := by
      have h1 : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) ≤ (V / A) * ((11 / 10 : ℝ) * L₃) := by gcongr
      have h2 : (V / A) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) =
          (275 / Real.exp 1) * (L₃ ^ 2 / V) := by
        rw [hA_def, hV₂_def]; field_simp [(Real.exp_pos 1).ne', hL₃_pos.ne', hV_pos.ne']; ring
      have h4 : (275 / Real.exp 1) * (L₃ ^ 2 / V) ≤ 275 * L₃ ^ 2 / V := by
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        calc (275 / Real.exp 1) * (L₃ ^ 2 / V) = (275 * L₃ ^ 2 / V) / Real.exp 1 := by ring
          _ ≤ (275 * L₃ ^ 2 / V) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one he1
          _ = 275 * L₃ ^ 2 / V := div_one _
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2 ▸ h4)
    have hL₃_bound : 275 * L₃ ^ 2 / V ≤ 6000 * L₃ ^ 2 * Real.exp (-(L₃ / 2)) := by
      have hV_ge : 10 * Real.exp (L₃ / 2) ≤ V := by
        have hexp : Real.exp (L₃ / 2) = Real.sqrt L₂ := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL₂_pos, hL₃_eq]; ring_nf
        linarith
      rw [Real.exp_neg, ← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hV_ge).trans ?_
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      have hmul : 275 * L₃ ^ 2 ≤ 6000 * L₃ ^ 2 * 10 := by linarith [sq_nonneg L₃]
      calc 275 * L₃ ^ 2 * Real.exp (L₃ / 2) ≤ (6000 * L₃ ^ 2 * 10) * Real.exp (L₃ / 2) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = 6000 * L₃ ^ 2 * (10 * Real.exp (L₃ / 2)) := by ring
    have hexp_bound : 6000 * L₃ ^ 2 ≤ Real.exp ((5 / 100 : ℝ) * L₃) :=
      coeff_sq_le_exp_frac (by norm_num) hL₃_1000 (by norm_num)
    calc (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)
        ≤ 275 * L₃ ^ 2 / V := hV_sq
      _ ≤ 6000 * L₃ ^ 2 * Real.exp (-(L₃ / 2)) := hL₃_bound
      _ ≤ Real.exp ((5 / 100 : ℝ) * L₃) * Real.exp (-(L₃ / 2)) := by gcongr
      _ = Real.exp (-(45 / 100 : ℝ) * L₃) := by rw [← Real.exp_add]; congr 1; ring
  have hpow_r₂ : ((k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ ≤
      Real.exp L₃ * Real.exp (-(9 / 8 : ℝ) * V) := by
    have h1 := pow_le_pow_left₀ (by positivity) hr₂_le k₂
    rw [← Real.exp_natCast_mul] at h1
    have hk₂_gt := Nat.lt_floor_add_one (V / A)
    refine h1.trans ?_; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul : (V / A - 1) * ((45 / 100 : ℝ) * L₃) = (9 / 8 : ℝ) * V - (45 / 100 : ℝ) * L₃ := by
      rw [hA_def]; field_simp [hL₃_pos.ne']; ring
    nlinarith only [hk₂_gt, hmul, hL₃_pos]
  have hsqrt_k₂_exp : Real.sqrt (k₂ : ℝ) * Real.exp L₃ ≤
      (V / Real.sqrt L₂) * Real.exp ((1 / 8 : ℝ) * V) := by
    have hk₂_le : (k₂ : ℝ) ≤ V / A := Nat.floor_le (by positivity)
    have hsqrt_le : Real.sqrt (k₂ : ℝ) ≤ V := by
      have h1 : (k₂ : ℝ) ≤ V ^ 2 := by
        have hA1 : 1 ≤ A := by rw [hA_def]; linarith
        have hV1 : 1 ≤ V := by
          have : 1 ≤ Real.sqrt L₂ := (Real.sqrt_le_sqrt (by linarith : 1 ≤ L₂)).trans' (by norm_num)
          linarith
        have : V / A ≤ V := div_le_self hV_pos.le hA1
        have : V ≤ V ^ 2 := by nlinarith only [hV1]
        linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hV_pos.le)
    have h16 : (5 / 8 : ℝ) * Real.sqrt L₂ ≤ (1 / 16 : ℝ) * V := by linarith
    have hV_exp : V ≤ Real.exp ((1 / 16 : ℝ) * V) * (V / Real.sqrt L₂) := by
      have hL₂_expV : L₂ ≤ Real.exp ((1 / 16 : ℝ) * V) := by
        have hpow4 := Real.pow_div_factorial_le_exp ((1 / 16 : ℝ) * V) (by positivity) 4
        rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hpow4
        have hmono : ((5 / 8 : ℝ) * Real.sqrt L₂) ^ 4 / 24 ≤ ((1 / 16 : ℝ) * V) ^ 4 / 24 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h16 4) (by norm_num)
        have hL₂_4 : L₂ ≤ ((5 / 8 : ℝ) * Real.sqrt L₂) ^ 4 / 24 := by
          have hsq : Real.sqrt L₂ ^ 2 = L₂ := Real.sq_sqrt hL₂_pos.le
          have hpow4_eq : ((5 / 8 : ℝ) * Real.sqrt L₂) ^ 4 = (625 / 4096 : ℝ) * L₂ ^ 2 := by
            rw [mul_pow, show Real.sqrt L₂ ^ 4 = (Real.sqrt L₂ ^ 2) ^ 2 by ring, hsq]; norm_num
          have h1000 : (1000000 : ℝ) ≤ L₂ :=
            (by norm_num : (1000000 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
          rw [hpow4_eq, le_div_iff₀ (by norm_num)]
          nlinarith only [h1000, hL₂_pos]
        exact hL₂_4.trans (hmono.trans hpow4)
      have hsqrt_L₂_le : Real.sqrt L₂ ≤ L₂ := by
        refine Real.sqrt_le_iff.mpr ⟨hL₂_pos.le, ?_⟩
        have h1 : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
        nlinarith only [h1, hL₂_pos]
      calc V = Real.sqrt L₂ * (V / Real.sqrt L₂) := by
            field_simp [(Real.sqrt_pos.mpr hL₂_pos).ne']
        _ ≤ Real.exp ((1 / 16 : ℝ) * V) * (V / Real.sqrt L₂) :=
            mul_le_mul_of_nonneg_right (hsqrt_L₂_le.trans hL₂_expV) (by positivity)
    have hL₃_exp : Real.exp L₃ ≤ Real.exp ((1 / 16 : ℝ) * V) :=
      Real.exp_le_exp.mpr (hL₃_le_sqrt.trans h16)
    calc Real.sqrt (k₂ : ℝ) * Real.exp L₃
        ≤ (Real.exp ((1 / 16 : ℝ) * V) * (V / Real.sqrt L₂)) * Real.exp ((1 / 16 : ℝ) * V) :=
          mul_le_mul (hsqrt_le.trans hV_exp) hL₃_exp (Real.exp_pos _).le (by positivity)
      _ = (V / Real.sqrt L₂) * Real.exp ((1 / 8 : ℝ) * V) := by
          rw [mul_comm (Real.exp ((1 / 16 : ℝ) * V)) (V / Real.sqrt L₂), mul_assoc,
            ← Real.exp_add]; congr 2; ring
  have hexp_cmp : Real.exp ((1 / 8 : ℝ) * V) * Real.exp (-(9 / 8 : ℝ) * V) ≤
      Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : V ^ 2 / L₂ ≤ V := (div_le_iff₀ hL₂_pos).mpr
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hV_hi hV_pos.le)
    have hnn : 0 ≤ (V ^ 2 / L₂) * (4 / L₃) := by positivity
    linarith
  calc (volume _).toReal
      ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k₂ : ℝ) *
          ((k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ := hst
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T *
          ((Real.sqrt (k₂ : ℝ) * Real.exp L₃) * Real.exp (-(9 / 8 : ℝ) * V)) := by
        rw [mul_assoc ((1 + 2 * Real.pi) * Real.exp 1 * T)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc (Real.sqrt (k₂ : ℝ))]
        exact mul_le_mul_of_nonneg_left hpow_r₂ (Real.sqrt_nonneg _)
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T *
          (((V / Real.sqrt L₂) * Real.exp ((1 / 8 : ℝ) * V)) * Real.exp (-(9 / 8 : ℝ) * V)) := by
        gcongr
    _ = (1 + 2 * Real.pi) * Real.exp 1 * T * (V / Real.sqrt L₂) *
          (Real.exp ((1 / 8 : ℝ) * V) * Real.exp (-(9 / 8 : ℝ) * V)) := by ring
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by gcongr
    _ ≤ ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
        have : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num); gcongr

/-! ### Unconditional Regime 1 and Regime 2 Dirichlet-Polynomial Markov Bounds -/

/-- **Regime 1 Markov tail bound**: for `exp(exp(exp 1000)) ≤ T`, `10 √L₂ ≤ V ≤ L₂`, and
`E ≤ (19 / 10) * V / L₃`, the measure of `{t ∈ [T, 2T] : V - E ≤ Re(soundPrimeSum x t)}` at
`x = T ^ (2 * L₃ / (5 * V))` is at most
`2 * ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / √L₂) * exp(-(V^2 / L₂) * (1 - 4 / L₃))`. -/
theorem volume_soundPrimeSum_regime1_le {T V E : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 1000)) ≤ T)
    (hV_lo : 10 * Real.sqrt (Real.log (Real.log T)) ≤ V)
    (hV_hi : V ≤ Real.log (Real.log T))
    (hE : E ≤ (19 / 10 : ℝ) * V / Real.log (Real.log (Real.log T))) :
    let L₂ := Real.log (Real.log T)
    let L₃ := Real.log L₂
    let x := T ^ ((2 / 5 : ℝ) * L₃ / V)
    (volume {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re}).toReal ≤
      2 * ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
  intro L₂ L₃ x
  obtain ⟨hL₃_1000, hL₂_100, hL₃_4, hL₃_2, hexp_L₂, hT_gt_e2⟩ := large_scale_facts hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hT_gt_1 : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hT_gt_e2
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₃_pos : 0 < L₃ := by positivity
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log (Real.log_pos hT_gt_1)).symm
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  set A : ℝ := (2 / 5 : ℝ) * L₃
  set z : ℝ := x ^ (1 / L₂)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hx_eq : x = T ^ (A / V) := rfl
  have hAV_le : A / V ≤ 1 / 20 := by
    have h1 : A ≤ (2 / 5 : ℝ) * (Real.sqrt L₂ / 4000) := by
      dsimp [A]; have : L₃ ≤ L₃ ^ 2 := by nlinarith
      linarith
    rw [div_le_iff₀ hV_pos]; nlinarith [Real.sqrt_pos.mpr hL₂_pos]
  have hlogx_eq : Real.log x = (A / V) * Real.log T := by rw [hx_eq, Real.log_rpow hT_pos]
  have hlogz_eq : Real.log z = (1 / L₂) * Real.log x :=
    Real.log_rpow (Real.rpow_pos_of_pos hT_pos _) _
  have hlogz_ge : 100 ≤ Real.log z := by
    have h1 : (A / (V * L₂)) * Real.log T = (2 * L₃ / (5 * V * L₂)) * Real.exp L₂ := by
      rw [hlogT_eq]; dsimp [A]; ring
    have hexp_cube : L₂ ^ 3 ≤ 6 * Real.exp L₂ := by
      have := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 3
      rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num, div_le_iff₀ (by norm_num)] at this; linarith
    have hVL₂ : V * L₂ ≤ L₂ ^ 2 := by nlinarith
    have hL₂_500k : (500000 : ℝ) ≤ L₂ :=
      (by norm_num : (500000 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
    have h2 : 100 ≤ (2 * L₃ / (5 * V * L₂)) * Real.exp L₂ := by
      rw [← mul_div_right_comm, le_div_iff₀ (by positivity)]
      calc 100 * (5 * V * L₂) ≤ 500 * L₂ ^ 2 := by nlinarith
        _ ≤ (2 * 1000 / 6 : ℝ) * L₂ ^ 3 := by nlinarith [hL₂_500k]
        _ ≤ (2 * L₃ / 6) * L₂ ^ 3 := by gcongr
        _ = (2 * L₃) * (L₂ ^ 3 / 6) := by ring
        _ ≤ 2 * L₃ * Real.exp L₂ := by gcongr; linarith
    rw [hlogz_eq, hlogx_eq,
      show (1 / L₂) * ((A / V) * Real.log T) = (A / (V * L₂)) * Real.log T by ring, h1]
    exact h2
  have hz_ge2 : 2 ≤ z :=
    Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq
      (Real.exp_log (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hT_pos _) _)))
  have hzx : z ≤ x := by
    have hx_gt1 : 1 ≤ x := Real.one_le_rpow hT_gt_1.le (by positivity)
    calc x ^ (1 / L₂) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1 (by rw [div_le_one hL₂_pos]; linarith)
      _ = x := Real.rpow_one x
  have hx2 : 2 ≤ x := hz_ge2.trans hzx
  let V₁ : ℝ := V * (1 - 2 / L₃)
  let V₂ : ℝ := V / (10 * L₃)
  have hV₁_pos : 0 < V₁ := mul_pos hV_pos (by rw [sub_pos, div_lt_one hL₃_pos]; linarith)
  have hV₁_le : V₁ ≤ V := mul_le_of_le_one_right hV_pos.le (by rw [sub_le_self_iff]; positivity)
  have hV₂_pos : 0 < V₂ := by dsimp [V₂]; positivity
  have hV12_le : V₁ + V₂ ≤ V - E := by
    have h12 : V₁ + V₂ = V - (19 / 10 : ℝ) * V / L₃ := by dsimp [V₁, V₂]; ring
    linarith
  have hsub := soundPrimeSum_split_set_subset (T := T) hz_ge2 hzx hV12_le
  have hB₁ : (volume {t ∈ Set.Icc T (2 * T) |
        V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
          ((soundPrimeCoeff x p : ℝ) : ℂ) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
    have hk₁_ge : 1 ≤ Nat.floor (V₁ ^ 2 / L₂) := by
      refine Nat.le_floor ?_; rw [Nat.cast_one, le_div_iff₀ hL₂_pos, one_mul]
      have h9 : 9 * Real.sqrt L₂ ≤ V₁ := by
        have h2_le : 2 / L₃ ≤ 1 / 10 := (div_le_iff₀ hL₃_pos).mpr (by linarith)
        have h1 : (9 / 10 : ℝ) ≤ 1 - 2 / L₃ := by linarith
        have hnn : 0 ≤ 1 - 2 / L₃ := by linarith
        calc 9 * Real.sqrt L₂ = (9 / 10 : ℝ) * (10 * Real.sqrt L₂) := by ring
          _ ≤ (1 - 2 / L₃) * V := mul_le_mul h1 hV_lo (by positivity) hnn
          _ = V₁ := by dsimp [V₁]; ring
      have hsq := pow_le_pow_left₀ (by positivity) h9 2
      rw [mul_pow, Real.sq_sqrt hL₂_pos.le] at hsq; linarith
    have hzk₁ : z ^ Nat.floor (V₁ ^ 2 / L₂) ≤ T := by
      rw [← Real.rpow_natCast z _, show z = T ^ ((A / V) * (1 / L₂)) by
        dsimp [z]; rw [hx_eq, ← Real.rpow_mul hT_pos.le], ← Real.rpow_mul hT_pos.le]
      have hexp_le : (A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ) ≤ 1 := by
        have hk₁_le : (Nat.floor (V₁ ^ 2 / L₂) : ℝ) ≤ V₁ ^ 2 / L₂ := Nat.floor_le (by positivity)
        have hV₁_sq : V₁ ^ 2 ≤ V * L₂ := by
          calc V₁ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hV₁_pos.le hV₁_le 2
            _ = V * V := sq V
            _ ≤ V * L₂ := mul_le_mul_of_nonneg_left hV_hi hV_pos.le
        calc (A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ)
            ≤ (A / V) * (1 / L₂) * (V₁ ^ 2 / L₂) := by gcongr
          _ ≤ (A / V) * (1 / L₂) * (V * L₂ / L₂) := by gcongr
          _ = A / L₂ := by field_simp [hV_pos.ne', hL₂_pos.ne']
          _ ≤ 1 := by
              rw [div_le_one hL₂_pos]
              have h1 : L₃ ≤ L₃ ^ 2 := by nlinarith only [hL₃_1000]
              have h2 : Real.sqrt L₂ ≤ L₂ := by
                have := Real.sq_sqrt hL₂_pos.le
                nlinarith only [this, hL₂_100, Real.sqrt_nonneg L₂]
              dsimp [A]; linarith
      calc T ^ ((A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ)) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
        _ = T := Real.rpow_one T
    have hS₁ : ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤ L₂ := by
      refine sum_inv_primes_le_L2_of_exp hx2 hz_ge2 hzx hlogz_ge ?_
      rw [hlogz_eq, hlogx_eq, hlogT_eq, ← mul_assoc,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hrat_le : (1 / L₂) * (A / V) ≤ Real.exp (-1) := by
        have hexp_ge : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h10 : 10 ≤ V := by
          have : 1 ≤ Real.sqrt L₂ := (Real.sqrt_le_sqrt (by linarith : 1 ≤ L₂)).trans' (by norm_num)
          linarith
        rw [Real.exp_neg, ← one_div, show (1 / L₂) * (A / V) = A / (L₂ * V) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have h3A : 3 * A ≤ L₂ * 10 := by
          have h1 : L₃ ≤ L₃ ^ 2 := by nlinarith only [hL₃_1000]
          have h2 : Real.sqrt L₂ ≤ L₂ := by
            have := Real.sq_sqrt hL₂_pos.le
            nlinarith only [this, hL₂_100, Real.sqrt_nonneg L₂]
          dsimp [A]; linarith
        calc A * Real.exp 1 ≤ A * 3 := mul_le_mul_of_nonneg_left hexp_ge hA_pos.le
          _ = 3 * A := by ring
          _ ≤ L₂ * 10 := h3A
          _ ≤ 1 * (L₂ * V) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h10 hL₂_pos.le
      have hlog_rat := Real.log_le_log (by positivity) hrat_le
      rw [Real.log_exp] at hlog_rat; linarith
    have hmk := markov_S1_bound hT_pos hz_ge2 hL₂_pos hV_pos hV₁_pos hV₁_le hk₁_ge hzk₁ hS₁
    have hexp_cmp : Real.exp (-(V₁ ^ 2 / L₂)) ≤ Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)) := by
      refine Real.exp_le_exp.mpr ?_
      have h14 : 1 - 4 / L₃ ≤ (1 - 2 / L₃) ^ 2 := by
        have hid : (1 - 2 / L₃) ^ 2 = 1 - 4 / L₃ + (2 / L₃) ^ 2 := by ring
        linarith only [sq_nonneg (2 / L₃), hid]
      have hmul : V ^ 2 * (1 - 4 / L₃) ≤ V₁ ^ 2 := by
        calc V ^ 2 * (1 - 4 / L₃) ≤ V ^ 2 * (1 - 2 / L₃) ^ 2 :=
              mul_le_mul_of_nonneg_left h14 (sq_nonneg V)
          _ = V₁ ^ 2 := by dsimp [V₁]; ring
      have hdiv : (V ^ 2 / L₂) * (1 - 4 / L₃) ≤ V₁ ^ 2 / L₂ := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hmul hL₂_pos.le
      linarith
    exact hmk.trans (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
  have hB₂ := markov_S2_bound_regime1 hT_pos hT_gt_1 hL₂_pos hL₃_pos hV_pos hL₃_1000 hL₂_100
    hV_lo hV_hi hx2 hz_ge2 hzx hx_eq hA_pos rfl rfl hV₂_pos hlogz_eq hlogz_ge rfl rfl
  exact (volume_union_Icc_subsets_le hsub (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1) hB₁ hB₂).trans_eq
    (by ring)

private lemma markov_S2_bound_regime2 {T V x z L₂ L₃ A V₂ : ℝ}
    (hT_pos : 0 < T) (hT_gt_1 : 1 < T) (hL₂_pos : 0 < L₂) (hL₃_pos : 0 < L₃) (hV_pos : 0 < V)
    (hL₃_1000 : 1000 ≤ L₃) (hL₃_le : L₃ ≤ L₂ / 2)
    (hV_lo : L₂ < V) (hV_hi : V ≤ (1 / 2 : ℝ) * L₂ * L₃)
    (hx2 : 2 ≤ x) (hz_ge2 : 2 ≤ z) (hzx : z ≤ x)
    (hx_eq : x = T ^ (A / V)) (hA_pos : 0 < A) (hA_def : A = L₂ * L₃ / (2 * V))
    (hV₂_def : V₂ = V ^ 2 / (4 * L₂ * L₃)) (hV₂_pos : 0 < V₂)
    (hlogz_eq : Real.log z = (1 / L₂) * Real.log x) (hlogz_ge : 100 ≤ Real.log z)
    (hL₃_eq : L₃ = Real.log (Real.log (Real.log T))) (hL₂_eq : L₂ = Real.log (Real.log T)) :
    (volume {t ∈ Set.Icc T (2 * T) |
      V₂ ≤ ‖∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
        (if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) /
          (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by
  let k₂ : ℕ := Nat.floor (V / A)
  have hVA_eq : V / A = 2 * V ^ 2 / (L₂ * L₃) := by
    rw [hA_def]; field_simp [hL₂_pos.ne', hL₃_pos.ne']
  have hk₂_ge : 1 ≤ k₂ := by
    refine Nat.le_floor ?_; rw [hVA_eq, Nat.cast_one, le_div_iff₀ (by positivity), one_mul]
    have hV_sq := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
    have h1 : L₂ * L₃ ≤ L₂ ^ 2 := by nlinarith only [hL₃_le, hL₂_pos]
    linarith only [hV_sq, h1, sq_nonneg V]
  have hxk₂ : x ^ k₂ ≤ T := by
    rw [← Real.rpow_natCast x k₂, hx_eq, ← Real.rpow_mul hT_pos.le]
    have hexp_le : A / V * (k₂ : ℝ) ≤ 1 := by
      calc A / V * (k₂ : ℝ) ≤ A / V * (V / A) := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = 1 := by field_simp [hA_pos.ne', hV_pos.ne']
    calc T ^ (A / V * (k₂ : ℝ)) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
      _ = T := Real.rpow_one T
  have hS₂_le : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1),
      ‖if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0‖ ^ 2 / (p : ℝ) ≤
      (11 / 10 : ℝ) * L₃ := by
    rw [hL₃_eq]
    refine sum_if_gt_inv_primes_le_L3 hz_ge2 hzx hx2 hlogz_ge (hL₃_eq ▸ hL₃_1000) ?_
    calc Real.log x / Real.log z
        = Real.log x / ((1 / L₂) * Real.log x) := by rw [hlogz_eq]
      _ = L₂ := by
          have hx1 : 1 < x := by linarith
          field_simp [(Real.log_pos hx1).ne', hL₂_pos.ne']
      _ = Real.log (Real.log T) := hL₂_eq
  have hst := volume_norm_sum_prime_le_stirling hT_pos hx2 hxk₂ hk₂_ge hV₂_pos
    (fun p ↦ if z < (p : ℝ) then ((soundPrimeCoeff x p : ℝ) : ℂ) else 0) hS₂_le
  have hr₂_le : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) ≤
      Real.exp (-(3 / 4 : ℝ) * L₃) := by
    have hk₂_le : (k₂ : ℝ) ≤ V / A := Nat.floor_le (by positivity)
    have hrat_le : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) ≤
        40 * L₃ ^ 2 / L₂ := by
      have h1 : (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) ≤ (V / A) * ((11 / 10 : ℝ) * L₃) := by gcongr
      have h2 : (V / A) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2) =
          (176 / (5 * Real.exp 1)) * (L₂ * L₃ ^ 2 / V ^ 2) := by
        rw [hA_def, hV₂_def]
        field_simp [(Real.exp_pos 1).ne', hL₂_pos.ne', hL₃_pos.ne', hV_pos.ne']; ring
      have h3 : (176 / (5 * Real.exp 1)) * (L₂ * L₃ ^ 2 / V ^ 2) ≤ 40 * L₃ ^ 2 / L₂ := by
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hV_sq := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
        have hL_div : L₂ * L₃ ^ 2 / V ^ 2 ≤ L₃ ^ 2 / L₂ := by
          rw [div_le_div_iff₀ (by positivity) hL₂_pos]
          calc L₂ * L₃ ^ 2 * L₂ = L₃ ^ 2 * L₂ ^ 2 := by ring
            _ ≤ L₃ ^ 2 * V ^ 2 := mul_le_mul_of_nonneg_left hV_sq (sq_nonneg L₃)
        have hc : 176 / (5 * Real.exp 1) ≤ 40 := by rw [div_le_iff₀ (by positivity)]; linarith
        calc (176 / (5 * Real.exp 1)) * (L₂ * L₃ ^ 2 / V ^ 2)
            ≤ 40 * (L₃ ^ 2 / L₂) := mul_le_mul hc hL_div (by positivity) (by norm_num)
          _ = 40 * L₃ ^ 2 / L₂ := by ring
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (h2 ▸ h3)
    have hexp_bound : 40 * L₃ ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * L₃) :=
      coeff_sq_le_exp_frac (by norm_num) hL₃_1000 (by norm_num)
    have hL₂_exp : Real.exp L₃ = L₂ := by rw [hL₃_eq, ← hL₂_eq, Real.exp_log hL₂_pos]
    calc (k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)
        ≤ 40 * L₃ ^ 2 / L₂ := hrat_le
      _ = 40 * L₃ ^ 2 * Real.exp (-L₃) := by rw [Real.exp_neg, ← div_eq_mul_inv, hL₂_exp]
      _ ≤ Real.exp ((1 / 4 : ℝ) * L₃) * Real.exp (-L₃) := by gcongr
      _ = Real.exp (-(3 / 4 : ℝ) * L₃) := by rw [← Real.exp_add]; congr 1; ring
  have hpow_r₂ : ((k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ ≤
      Real.exp ((3 / 4 : ℝ) * L₃) * Real.exp (-(3 / 2 : ℝ) * (V ^ 2 / L₂)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hr₂_le k₂
    rw [← Real.exp_natCast_mul] at h1
    have hk₂_gt := Nat.lt_floor_add_one (V / A)
    refine h1.trans ?_; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul : (V / A - 1) * ((3 / 4 : ℝ) * L₃) =
        (3 / 2 : ℝ) * (V ^ 2 / L₂) - (3 / 4 : ℝ) * L₃ := by
      rw [hVA_eq]; field_simp [hL₂_pos.ne', hL₃_pos.ne']; ring
    nlinarith only [hk₂_gt, hmul, hL₃_pos]
  have hsqrt_k₂ : Real.sqrt (k₂ : ℝ) ≤ V / Real.sqrt L₂ := by
    have hk₂_le : (k₂ : ℝ) ≤ V / A := Nat.floor_le (by positivity)
    have hle_sq : (k₂ : ℝ) ≤ (V / Real.sqrt L₂) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hL₂_pos.le]
      have h1 : 2 * V ^ 2 / (L₂ * L₃) ≤ V ^ 2 / L₂ := by
        rw [div_le_div_iff₀ (by positivity) hL₂_pos]
        have : 2 ≤ L₃ := by linarith
        calc 2 * V ^ 2 * L₂ ≤ L₃ * V ^ 2 * L₂ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right this (sq_nonneg V)) hL₂_pos.le
          _ = V ^ 2 * (L₂ * L₃) := by ring
      linarith [hk₂_le.trans_eq hVA_eq]
    exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hexp_cmp : Real.exp ((3 / 4 : ℝ) * L₃) * Real.exp (-(3 / 2 : ℝ) * (V ^ 2 / L₂)) ≤
      Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h34_le : (3 / 4 : ℝ) * L₃ ≤ (1 / 2 : ℝ) * (V ^ 2 / L₂) := by
      have hV_sq := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
      rw [sq] at hV_sq
      have hL_le : L₂ ≤ V ^ 2 / L₂ := (le_div_iff₀ hL₂_pos).mpr hV_sq
      linarith
    have hsq_le : (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ 7 * V / (4 * L₂ * L₃) := by positivity
      have hle2 : 7 * V / (4 * L₂ * L₃) ≤ 7 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith only [hnn, hle2, sq_nonneg (7 * V / (4 * L₂ * L₃))]
    have hmul : (V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 ≤ V ^ 2 / L₂ :=
      mul_le_of_le_one_right (by positivity) hsq_le
    linarith
  calc (volume _).toReal
      ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * Real.sqrt (k₂ : ℝ) *
          ((k₂ : ℝ) * ((11 / 10 : ℝ) * L₃) / (Real.exp 1 * V₂ ^ 2)) ^ k₂ := hst
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * (V / Real.sqrt L₂) *
          (Real.exp ((3 / 4 : ℝ) * L₃) * Real.exp (-(3 / 2 : ℝ) * (V ^ 2 / L₂))) := by gcongr
    _ ≤ (1 + 2 * Real.pi) * Real.exp 1 * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by gcongr
    _ ≤ ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by
        have : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num); gcongr

/-- **Regime 2 Markov tail bound**: for `exp(exp(exp 1000)) ≤ T`, `L₂ < V ≤ (1 / 2) * L₂ * L₃`,
and `E ≤ (3 / 2) * V^2 / (L₂ * L₃)`, the measure of `{t ∈ [T, 2T] : V - E ≤ Re(soundPrimeSum x t)}`
at `x = T ^ (L₂ * L₃ / (2 * V^2))` is at most
`2 * ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / √L₂) * exp(-(V^2 / L₂) * (1 - 7V / (4 L₂ L₃))^2)`.
-/
theorem volume_soundPrimeSum_regime2_le {T V E : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 1000)) ≤ T)
    (hV_lo : Real.log (Real.log T) < V)
    (hV_hi : V ≤ (1 / 2 : ℝ) * Real.log (Real.log T) * Real.log (Real.log (Real.log T)))
    (hE : E ≤ (3 / 2 : ℝ) * V ^ 2 / (Real.log (Real.log T) * Real.log (Real.log (Real.log T)))) :
    let L₂ := Real.log (Real.log T)
    let L₃ := Real.log L₂
    let x := T ^ (L₂ * L₃ / (2 * V ^ 2))
    (volume {t ∈ Set.Icc T (2 * T) | V - E ≤ (soundPrimeSum x t).re}).toReal ≤
      2 * ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by
  intro L₂ L₃ x
  obtain ⟨hL₃_1000, hL₂_100, hL₃_4, _, _, hT_gt_e2⟩ := large_scale_facts hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hT_gt_1 : 1 < T := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans hT_gt_e2
  have hL₂_pos : 0 < L₂ := by positivity
  have hL₃_pos : 0 < L₃ := by positivity
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log (Real.log_pos hT_gt_1)).symm
  have hV_pos : 0 < V := hL₂_pos.trans hV_lo
  set A : ℝ := L₂ * L₃ / (2 * V)
  set z : ℝ := x ^ (1 / L₂)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hx_eq : x = T ^ (A / V) := by dsimp [x, A]; congr 1; ring
  have hL₃_sq : L₃ ^ 2 ≤ L₂ := by
    have hsq_le : Real.sqrt L₂ ≤ L₂ := Real.sqrt_le_iff.mpr ⟨hL₂_pos.le, by
      have h1 : (1 : ℝ) ≤ L₂ := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
      nlinarith only [h1, hL₂_pos]⟩
    have h202 : 202 * Real.sqrt L₂ ≤ L₂ ^ 2 := by
      have h1 : (202 : ℝ) ≤ L₂ := (by norm_num : (202 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
      nlinarith only [h1, hsq_le, hL₂_pos]
    nlinarith only [hL₃_4, h202, sq_nonneg L₃, hL₂_pos]
  have hL₃_le : L₃ ≤ L₂ / 2 := by nlinarith only [hL₃_sq, hL₃_1000]
  have hAV_le : A / V ≤ 2 := by
    have h1 : A ≤ L₃ / 2 := by
      dsimp [A]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hV_lo, hL₃_pos]
    rw [div_le_iff₀ hV_pos]; linarith
  have hlogx_eq : Real.log x = (A / V) * Real.log T := by rw [hx_eq, Real.log_rpow hT_pos]
  have hlogz_eq : Real.log z = (1 / L₂) * Real.log x :=
    Real.log_rpow (Real.rpow_pos_of_pos hT_pos _) _
  have hlogz_ge : 100 ≤ Real.log z := by
    have h1 : (A / (V * L₂)) * Real.log T = (L₃ / (2 * V ^ 2)) * Real.exp L₂ := by
      rw [hlogT_eq]; dsimp [A]; field_simp [hL₂_pos.ne', hV_pos.ne']
    have hexp_5 : L₂ ^ 5 ≤ 120 * Real.exp L₂ := by
      have := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 5
      rw [show ((5 : ℕ).factorial : ℝ) = 120 by norm_num, div_le_iff₀ (by norm_num)] at this
      linarith
    have hV_le_sq : V ^ 2 ≤ L₂ ^ 2 * L₃ ^ 2 := by
      calc V ^ 2 ≤ ((1 / 2 : ℝ) * L₂ * L₃) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_hi 2
        _ = (1 / 4 : ℝ) * (L₂ ^ 2 * L₃ ^ 2) := by ring
        _ ≤ L₂ ^ 2 * L₃ ^ 2 := by nlinarith only [sq_nonneg L₂, sq_nonneg L₃]
    have h200_le_L₂sq : (200 : ℝ) ≤ L₂ ^ 2 := by
      have : (200 : ℝ) ≤ L₂ := (by norm_num : (200 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
      nlinarith only [this]
    have h2 : 100 ≤ (L₃ / (2 * V ^ 2)) * Real.exp L₂ := by
      rw [← mul_div_right_comm, le_div_iff₀ (by positivity)]
      calc 100 * (2 * V ^ 2) ≤ 200 * (L₂ ^ 2 * L₃ ^ 2) := by nlinarith only [hV_le_sq]
        _ ≤ 200 * (L₂ ^ 2 * L₂) := by gcongr
        _ = 200 * L₂ ^ 3 := by ring
        _ ≤ L₂ ^ 2 * L₂ ^ 3 := by gcongr
        _ = L₂ ^ 5 := by ring
        _ ≤ (L₃ / 120) * L₂ ^ 5 :=
          le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith)
        _ ≤ L₃ * Real.exp L₂ := by nlinarith only [hexp_5, hL₃_pos]
    rw [hlogz_eq, hlogx_eq,
      show (1 / L₂) * ((A / V) * Real.log T) = (A / (V * L₂)) * Real.log T by ring, h1]
    exact h2
  have hz_ge2 : 2 ≤ z :=
    Real.exp_one_gt_two.le.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq
      (Real.exp_log (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hT_pos _) _)))
  have hzx : z ≤ x := by
    have hx_gt1 : 1 ≤ x := Real.one_le_rpow hT_gt_1.le (by positivity)
    calc x ^ (1 / L₂) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1 (by rw [div_le_one hL₂_pos]; linarith)
      _ = x := Real.rpow_one x
  have hx2 : 2 ≤ x := hz_ge2.trans hzx
  let V₁ : ℝ := V * (1 - 7 * V / (4 * L₂ * L₃))
  let V₂ : ℝ := V ^ 2 / (4 * L₂ * L₃)
  have hV₁_ge : V / 8 ≤ V₁ := by
    have h78 : 7 * V / (4 * L₂ * L₃) ≤ 7 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp [V₁]; nlinarith only [h78, hV_pos]
  have hV₁_pos : 0 < V₁ := lt_of_lt_of_le (by positivity) hV₁_ge
  have hV₁_le : V₁ ≤ V := mul_le_of_le_one_right hV_pos.le (by rw [sub_le_self_iff]; positivity)
  have hV₂_pos : 0 < V₂ := by dsimp [V₂]; positivity
  have hV12_le : V₁ + V₂ ≤ V - E := by
    have h12 : V₁ + V₂ = V - (3 / 2 : ℝ) * V ^ 2 / (L₂ * L₃) := by dsimp [V₁, V₂]; ring
    linarith
  have hsub := soundPrimeSum_split_set_subset (T := T) hz_ge2 hzx hV12_le
  have hB₁ : (volume {t ∈ Set.Icc T (2 * T) |
        V₁ ≤ ‖∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
          ((soundPrimeCoeff x p : ℝ) : ℂ) /
            (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal ≤
      ((1 + 2 * Real.pi) * Real.exp 2) * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2) := by
    have hk₁_ge : 1 ≤ Nat.floor (V₁ ^ 2 / L₂) := by
      refine Nat.le_floor ?_; rw [Nat.cast_one, le_div_iff₀ hL₂_pos, one_mul]
      have h1 := pow_le_pow_left₀ (by positivity) hV₁_ge 2
      have h2 := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
      have h64 : (64 : ℝ) ≤ L₂ := (by norm_num : (64 : ℝ) ≤ (10 : ℝ) ^ 100).trans hL₂_100
      calc L₂ = 1 * L₂ := (one_mul _).symm
        _ ≤ (L₂ / 64) * L₂ := mul_le_mul_of_nonneg_right (by linarith) hL₂_pos.le
        _ = L₂ ^ 2 / 64 := by ring
        _ ≤ V ^ 2 / 64 := div_le_div_of_nonneg_right h2 (by norm_num)
        _ = (V / 8) ^ 2 := by ring
        _ ≤ V₁ ^ 2 := h1
    have hzk₁ : z ^ Nat.floor (V₁ ^ 2 / L₂) ≤ T := by
      rw [← Real.rpow_natCast z _, show z = T ^ ((A / V) * (1 / L₂)) by
        dsimp [z]; rw [hx_eq, ← Real.rpow_mul hT_pos.le], ← Real.rpow_mul hT_pos.le]
      have hexp_le : (A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ) ≤ 1 := by
        have hk₁_le : (Nat.floor (V₁ ^ 2 / L₂) : ℝ) ≤ V₁ ^ 2 / L₂ := Nat.floor_le (by positivity)
        calc (A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ)
            ≤ (A / V) * (1 / L₂) * (V₁ ^ 2 / L₂) := by gcongr
          _ ≤ (A / V) * (1 / L₂) * (V ^ 2 / L₂) := by gcongr
          _ = L₃ / (2 * L₂) := by dsimp [A]; field_simp [hV_pos.ne', hL₂_pos.ne']
          _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc T ^ ((A / V) * (1 / L₂) * (Nat.floor (V₁ ^ 2 / L₂) : ℝ)) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT_gt_1.le hexp_le
        _ = T := Real.rpow_one T
    have hS₁ : ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1),
        ‖((soundPrimeCoeff x p : ℝ) : ℂ)‖ ^ 2 / (p : ℝ) ≤ L₂ := by
      refine sum_inv_primes_le_L2_of_exp hx2 hz_ge2 hzx hlogz_ge ?_
      rw [hlogz_eq, hlogx_eq, hlogT_eq, ← mul_assoc,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hrat_le : (1 / L₂) * (A / V) ≤ Real.exp (-1) := by
        have hexp_ge : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hV_sq := pow_le_pow_left₀ hL₂_pos.le hV_lo.le 2
        rw [Real.exp_neg, ← one_div, show (1 / L₂) * (A / V) = L₃ / (2 * V ^ 2) by
            dsimp [A]; field_simp [hL₂_pos.ne', hV_pos.ne'],
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hL₂_6 : (3 / 2 : ℝ) ≤ L₂ := by
          have : (3 / 2 : ℝ) ≤ (10 : ℝ) ^ 100 := by norm_num
          linarith
        calc L₃ * Real.exp 1 ≤ L₃ * 3 := mul_le_mul_of_nonneg_left hexp_ge hL₃_pos.le
          _ ≤ (L₂ / 2) * 3 := by gcongr
          _ = (3 / 2 : ℝ) * L₂ := by ring
          _ ≤ L₂ * L₂ := mul_le_mul_of_nonneg_right hL₂_6 hL₂_pos.le
          _ = L₂ ^ 2 := (sq L₂).symm
          _ ≤ 1 * (2 * V ^ 2) := by linarith only [hV_sq, sq_nonneg V]
      have hlog_rat := Real.log_le_log (by positivity) hrat_le
      rw [Real.log_exp] at hlog_rat; linarith
    have hmk := markov_S1_bound hT_pos hz_ge2 hL₂_pos hV_pos hV₁_pos hV₁_le hk₁_ge hzk₁ hS₁
    have hV₁_eq : V₁ ^ 2 / L₂ = (V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2 := by
      dsimp [V₁]; ring
    rw [hV₁_eq, ← neg_mul] at hmk
    exact hmk
  have hB₂ := markov_S2_bound_regime2 hT_pos hT_gt_1 hL₂_pos hL₃_pos hV_pos hL₃_1000 hL₃_le
    hV_lo hV_hi hx2 hz_ge2 hzx hx_eq hA_pos rfl rfl hV₂_pos hlogz_eq hlogz_ge rfl rfl
  exact (volume_union_Icc_subsets_le hsub (fun _ ht ↦ ht.1) (fun _ ht ↦ ht.1) hB₁ hB₂).trans_eq
    (by ring)

end RiemannZeta
