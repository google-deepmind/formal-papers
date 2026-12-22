module

public import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.ScaleWindow

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Asymptotic Variance, Characteristic-Function Convergence, and High-Frequency Tightness

This module establishes the three main analytic pillars for the Birkhoff sums of the
Kosloff–Volný coboundary series observable `kvObservable T fBar` with asymptotic variance
`σ ^ 2 = (Real.log 2) ^ 2 / 2`:

1. **Exact asymptotic `L²` variance**: decomposing `S_n(f) / √n` into the low window
   `< kvWindowLow n`, the main window `Icc (kvWindowLow n) (kvWindowHigh n)`, and the upper tail
   `> kvWindowHigh n`, and evaluating the quadratic convolution-weight sum across the main window,
   yields `(∫ x, (S_n(f) x) ^ 2 ∂μ) / n → (Real.log 2) ^ 2 / 2`.
2. **Pointwise Gaussian characteristic-function convergence**: at every rescaled frequency
   `s / √n`, the characteristic function of `S_n(f)` converges to
   `exp (-(((Real.log 2) ^ 2 / 2) * s ^ 2 / 2))`.
3. **High-frequency `L¹` tightness**: splitting `{s ∈ [-π √n, π √n] | M ≤ |s|}` at `B = n ^ (1/4)`
   combines a sub-Gaussian bound from the intermediate window `[kvWindowLow n, kvWindowMid n]` on
   `|s| ≤ n ^ (1/4)` with coprime consecutive step-length cancellation `(2 ^ (2m), 2 ^ (2m) + 1)`
   on `n ^ (1/4) < |s| ≤ π √n`.

## Main results

* `PaperLib.Dynamics.tendsto_integral_sq_birkhoffSum_kvObservable_div`: exact asymptotic variance
  `lim_{n → ∞} ‖S_n(f)‖_2 ^ 2 / n = (Real.log 2) ^ 2 / 2`.
* `PaperLib.Dynamics.tendsto_charFun_birkhoffSum_kvObservable`: pointwise convergence of the
  rescaled characteristic function of `S_n(f)` to the centered Gaussian of variance
  `(Real.log 2) ^ 2 / 2`.
* `PaperLib.Dynamics.exists_highFreq_charFun_integral_le_kvObservable`: uniform `L¹` tightness of
  the rescaled characteristic function on `{s ∈ [-π √n, π √n] | M ≤ |s|}`.

## References

* Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*, Ann. Inst. H. Poincaré
  Probab. Statist. **58** (2022), 548–566, doi:10.1214/21-AIHP1169.
* J. Aaronson, *An Introduction to Infinite Ergodic Theory*, AMS, 1997, doi:10.1090/surv/050.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### Elementary Trigonometric and Logarithmic Inequalities -/

private lemma sq_div_two_sub_pow_four_le_one_sub_cos (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 - y ^ 4 / 24 ≤ 1 - Real.cos y by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [even_two.neg_pow, (by decide : Even 4).neg_pow, Real.cos_neg] using
        h (-x) (neg_nonneg.mpr hx)
  intro y hy
  let f : ℝ → ℝ := fun t ↦ (1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hd : deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
      simp (disch := fun_prop) [f]; ring
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset ht))
  have h0 : f 0 ≤ f y := hmono (by simp) hy hy
  simp only [f, Real.cos_zero] at h0
  linarith

private lemma neg_sub_sq_le_log_one_sub {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    -w - w ^ 2 ≤ Real.log (1 - w) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
  have hdf : ∀ t : ℝ, t < 1 → HasDerivAt f ((0 - 1) / (1 - t) + 1 + ((2 : ℕ) * t ^ (2 - 1))) t :=
    fun t ht ↦ (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (by simp; linarith)).add
      (hasDerivAt_id t) |>.add (hasDerivAt_pow 2 t)
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hdf t (by linarith [ht.2])).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht2 : t < 1 / 2 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht).2
        exact (hdf t (by linarith)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht1 : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht).1
    have ht2 : t < 1 / 2 := (interior_Icc (a := (0 : ℝ)) (b := 1 / 2) ▸ ht).2
    rw [(hdf t (by linarith)).deriv]
    have hpos : 0 < 1 - t := by linarith
    have hEq : (0 - 1) / (1 - t) + 1 + ((2 : ℕ) * t ^ (2 - 1)) = t * (1 - 2 * t) / (1 - t) := by
      push_cast; field_simp [hpos.ne']; ring
    rw [hEq]
    exact div_nonneg (mul_nonneg ht1.le (by linarith)) hpos.le
  have h0 : f 0 ≤ f w := hmono ⟨le_rfl, by norm_num⟩ ⟨hw0, hw1⟩ hw0
  simp only [f, sub_zero, Real.log_one] at h0
  linarith

private lemma log_one_sub_le_neg {w : ℝ} (hw : w < 1) : Real.log (1 - w) ≤ -w := by
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hw)]

private lemma sin_sq_half_le_one_sub_cos_pair (N : ℕ) (t : ℝ) :
    Real.sin (t / 2) ^ 2 ≤
      (1 - Real.cos ((N : ℝ) * t)) + (1 - Real.cos (((N + 1 : ℕ) : ℝ) * t)) := by
  have hcos_sum : ∀ a b : ℝ, Real.cos (a - b) + Real.cos (a + b) = 2 * Real.cos a * Real.cos b :=
    fun a b ↦ by rw [Real.cos_sub, Real.cos_add]; ring
  let a := (N : ℝ) * t + t / 2
  let b := t / 2
  have hsum : Real.cos ((N : ℝ) * t) + Real.cos (((N + 1 : ℕ) : ℝ) * t) =
      2 * Real.cos a * Real.cos b := by
    rw [show (N : ℝ) * t = a - b by dsimp [a, b]; ring,
      show ((N + 1 : ℕ) : ℝ) * t = a + b by push_cast; dsimp [a, b]; ring, hcos_sum]
  have hab : Real.cos a * Real.cos b ≤ |Real.cos b| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (abs_nonneg _)).trans_eq (one_mul _)))
  have hsq : Real.sin b ^ 2 = 1 - |Real.cos b| ^ 2 := by
    rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq b]
  linarith [hsum, hsq, sq_nonneg (1 - |Real.cos b|)]

private lemma tendsto_sqrt_div_self_atTop' :
    Tendsto (fun L : ℝ ↦ Real.sqrt L / L) atTop (𝓝 0) := by
  have hEq : (fun L : ℝ ↦ (Real.sqrt L)⁻¹) =ᶠ[atTop] fun L : ℝ ↦ Real.sqrt L / L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    field_simp [hs.ne']
    linarith [Real.sq_sqrt hL.le]
  exact Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' hEq

/-! ### Main-Window Quadratic Sum and Exact Asymptotic Variance -/

private noncomputable def kvMainWindowVarSum (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
    2 * kvScaleAlphaSq k * ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
      (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2

private lemma kvScaleStep_le_rpow_one_third {n k : ℕ} (hn4 : 4 ≤ n) (hk1 : 1 ≤ k)
    (hk_hi : k ≤ kvWindowHigh n) :
    (kvScaleStep k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h3k : 3 * (k : ℝ) ≤ kvLogBaseTwo n := by
    have hk_hi' : k ≤ Nat.floor (kvLogBaseTwo n / 3) := by rwa [← kvWindowHigh_def]
    have hL_nn : 0 ≤ kvLogBaseTwo n := by
      rw [kvLogBaseTwo_def]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        (Real.log_pos (by norm_num)).le
    have : (k : ℝ) ≤ kvLogBaseTwo n / 3 :=
      (by exact_mod_cast hk_hi' : (k : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    linarith
  have hpow3 : (2 ^ k) ^ 3 ≤ n := by
    rw [← pow_mul, mul_comm k 3]
    exact two_pow_le_of_le_kvLogBaseTwo (by omega) (by exact_mod_cast h3k)
  have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_contra! hgt
    have hp3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < ((2 ^ k : ℕ) : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hgt (Real.rpow_nonneg hn_pos.le _) (by decide)
    have hrpow3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hrpow3] at hp3
    exact not_le_of_gt hp3 (by exact_mod_cast hpow3)
  exact (by exact_mod_cast kvScaleStep_le_two_pow hk1 :
    (kvScaleStep k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)).trans h2k_le

private lemma tendsto_kvMainWindowVarSum :
    Tendsto kvMainWindowVarSum atTop (𝓝 ((Real.log 2) ^ 2 / 2)) := by
  let target : ℕ → ℝ := fun n ↦ (Real.log 2 / 2) *
    ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))
  have hwin : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
    simpa only [kvWindowHigh_def] using
      tendsto_sum_kvWindowLow_inv_mul_log (by norm_num : (0 : ℝ) < 3)
  have htarget : Tendsto target atTop (𝓝 ((Real.log 2) ^ 2 / 2)) := by
    have h := hwin.const_mul (Real.log 2 / 2)
    have hEq : (Real.log 2 / 2) * Real.log 2 = (Real.log 2) ^ 2 / 2 := by ring
    exact hEq ▸ h
  have hdiff : Tendsto (fun n ↦ kvMainWindowVarSum n - target n) atTop (𝓝 0) := by
    have hdom : ∀ᶠ n : ℕ in atTop,
        ‖kvMainWindowVarSum n - target n‖ ≤
          (Real.log 2 / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) *
            ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
              1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      dsimp [kvMainWindowVarSum, target]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
          ‖(1 / (n : ℝ)) * (2 * kvScaleAlphaSq k * ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2) -
            (Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))‖ ≤
            (Real.log 2 / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) *
              (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨_, hk_hi⟩
        have hk1 : 1 ≤ k := by have := two_le_kvWindowLow n; omega
        have hp_rpow : (kvScaleStep k : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          kvScaleStep_le_rpow_one_third hn4 hk1 hk_hi
        have hpn : kvScaleStep k ≤ n := by
          have hn_rpow : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
          exact_mod_cast hp_rpow.trans hn_rpow
        have hsum_up : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
            (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
            (n : ℝ) * (kvScaleStep k : ℝ) ^ 2 := by
          have hnat := (sum_kvConvWeight_sq_le hn1 (kvScaleStep_pos k)).trans
            (Nat.mul_le_mul_right _ (min_le_right n (kvScaleStep k)))
          have hcast : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 ≤
              (kvScaleStep k : ℝ) * ((n : ℝ) * (kvScaleStep k : ℝ)) := by exact_mod_cast hnat
          linarith
        have hsum_dn : ((n : ℝ) - (kvScaleStep k : ℝ)) * (kvScaleStep k : ℝ) ^ 2 ≤
            ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 := by
          have hnat : (((n - kvScaleStep k) * kvScaleStep k ^ 2 : ℕ) : ℝ) ≤
              ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 := by
            exact_mod_cast sub_mul_sq_le_sum_kvConvWeight_sq (kvScaleStep_pos k) hpn
          rwa [Nat.cast_mul, Nat.cast_sub hpn, Nat.cast_pow] at hnat
        have htarget_eq : (Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) =
            (1 / (n : ℝ)) * (2 * kvScaleAlphaSq k * ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2)) := by
          calc (Real.log 2 / 2) * (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))
              = 2 * (Real.log 2 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 1))) := by ring
            _ = 2 * (kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2) := by
                rw [← kvScaleAlphaSq_mul_step_sq hk1]
            _ = (1 / (n : ℝ)) * (2 * kvScaleAlphaSq k * ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2)) := by
                field_simp [hn_pos.ne']
        have hrpow_div : (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) ^ (2 / 3 : ℝ) := by
          rw [div_eq_div_iff hn_pos.ne' (by positivity), one_mul, ← Real.rpow_add hn_pos]
          norm_num
        have hlogk : 0 < Real.log ((k : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        rw [htarget_eq, Real.norm_eq_abs,
          show (1 / (n : ℝ)) * (2 * kvScaleAlphaSq k * ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2) -
            (1 / (n : ℝ)) * (2 * kvScaleAlphaSq k * ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2)) =
            -((2 * kvScaleAlphaSq k / (n : ℝ)) *
              ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2 -
                ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                  (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg
            (by have := kvScaleAlphaSq_nonneg k; positivity) (by linarith))]
        calc (2 * kvScaleAlphaSq k / (n : ℝ)) *
                ((n : ℝ) * (kvScaleStep k : ℝ) ^ 2 -
                  ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                    (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2)
            ≤ (2 * kvScaleAlphaSq k / (n : ℝ)) * (kvScaleStep k : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (by nlinarith)
                (by have := kvScaleAlphaSq_nonneg k; positivity)
          _ = (2 / (n : ℝ)) *
                ((kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2) * (kvScaleStep k : ℝ)) := by ring
          _ = (Real.log 2 / (2 * (n : ℝ))) *
                ((kvScaleStep k : ℝ) / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
              rw [kvScaleAlphaSq_mul_step_sq hk1]; ring
          _ ≤ (Real.log 2 / (2 * (n : ℝ))) *
                ((n : ℝ) ^ (1 / 3 : ℝ) / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by gcongr
          _ = (Real.log 2 / 2) * ((n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ)) *
                (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by ring
          _ = (Real.log 2 / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) *
                (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
              rw [hrpow_div]; ring
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hrhs : Tendsto (fun n : ℕ ↦
        (Real.log 2 / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) *
          ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
            1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hf : Tendsto (fun n : ℕ ↦ Real.log 2 / (2 * (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop))
      simpa only [zero_mul] using hf.mul hwin
    exact squeeze_zero_norm' hdom hrhs
  have hsum := hdiff.add htarget
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel (kvMainWindowVarSum n) (target n)

section MainTheorems

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}

private lemma eLpNorm_two_toReal_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  have heq : eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
        (ae_of_all μ fun x ↦ sq_nonneg (f x))]
      refine lintegral_congr fun x ↦ ?_
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hlint, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (f x)) (by norm_num)]
    norm_num
  rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg (f x))]

/-- Exact asymptotic `L²` variance of the Birkhoff sums of `kvObservable T fBar`:
`lim_{n → ∞} (∫ x, (birkhoffSum T (kvObservable T fBar) n x) ^ 2 ∂μ) / n = (Real.log 2) ^ 2 / 2`. -/
theorem tendsto_integral_sq_birkhoffSum_kvObservable_div [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) :
    Tendsto (fun n : ℕ ↦
      (∫ x, ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
      atTop (𝓝 ((Real.log 2) ^ 2 / 2)) := by
  let S : ℕ → X → ℝ := fun n x ↦ ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)
  let M : ℕ → X → ℝ := fun n x ↦ ∑ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
    ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
  have hS_mem : ∀ n, MemLp (S n) 2 μ := fun n ↦ by
    simp only [S, birkhoffSum, Int.cast_sum]
    exact memLp_finsetSum _ fun m _ ↦
      (memLp_kvObservable hT hfBar).comp_measurePreserving (hT.iterate m)
  have hM_mem : ∀ n, MemLp (M n) 2 μ := fun n ↦ memLp_finsetSum _ fun k _ ↦ by
    simp only [birkhoffSum, Int.cast_sum]
    exact memLp_finsetSum _ fun m _ ↦
      (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
  have hlo_hi_ev : ∀ᶠ n : ℕ in atTop, kvWindowLow n ≤ kvWindowHigh n := by
    filter_upwards [
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
      (tendsto_sqrt_div_self_atTop'.comp tendsto_kvLogBaseTwo_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with n hL100 hdiv
    have hdiv' := (div_lt_div_iff₀ (by linarith : 0 < kvLogBaseTwo n)
      (by norm_num : (0 : ℝ) < 12)).mp hdiv
    have hceil : (kvWindowLow n : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) + 3 := by
      rw [kvWindowLow_def]; push_cast
      linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (kvLogBaseTwo n))]
    rw [kvWindowHigh_def]
    exact Nat.le_floor (by linarith : (kvWindowLow n : ℝ) ≤ kvLogBaseTwo n / 3)
  have hM_var : Tendsto (fun n : ℕ ↦ (∫ x, (M n x) ^ 2 ∂μ) / (n : ℝ))
      atTop (𝓝 ((Real.log 2) ^ 2 / 2)) := by
    refine tendsto_kvMainWindowVarSum.congr' ?_
    filter_upwards [eventually_ge_atTop 4, hlo_hi_ev] with n hn4 hlo_hi
    have hn1 : 1 ≤ n := by omega
    have ha2 : 2 ≤ kvWindowLow n := two_le_kvWindowLow n
    have hnd : ∀ k, kvWindowLow n ≤ k → n ≤ kvScaleDelay k := fun k hk ↦ by
      have := four_mul_le_kvScaleDelay_of_kvWindowLow hn1 hk; omega
    dsimp [M, kvMainWindowVarSum]
    rw [integral_sq_sum_Ico_birkhoffSum hT hfBar ha2 hnd (by omega), one_div, div_eq_inv_mul]
    congr 1
    have hIcc : Finset.Icc (kvWindowLow n) (kvWindowHigh n) =
        Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1) := rfl
    rw [hIcc]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Ico.mp hk with ⟨hk_lo, _⟩
    have hk2 : 2 ≤ k := ha2.trans hk_lo
    have hk1 : 1 ≤ k := by omega
    have hnd_k : n + kvScaleStep k - 1 ≤ kvScaleDelay k := by
      have h4 := four_mul_le_kvScaleDelay_of_kvWindowLow hn1 hk_lo
      have hp_le : kvScaleStep k ≤ 2 ^ k := kvScaleStep_le_two_pow hk1
      have hd_eq : kvScaleDelay k = 2 ^ (k ^ 2) := kvScaleDelay_def k
      have h2pow : 2 * 2 ^ k ≤ 2 ^ (k ^ 2) :=
        (pow_succ' 2 k).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
      omega
    exact (integral_birkhoffSum_kvCoboundaryTerm_sq hT hfBar hn1 hk1 hnd_k).symm
  let a : ℕ → ℝ := fun n ↦ (eLpNorm (S n) 2 μ).toReal / Real.sqrt (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ (eLpNorm (M n) 2 μ).toReal / Real.sqrt (n : ℝ)
  have hb_lim : Tendsto b atTop (𝓝 (Real.sqrt ((Real.log 2) ^ 2 / 2))) := by
    have hsqrt := (Real.continuous_sqrt.tendsto ((Real.log 2) ^ 2 / 2)).comp hM_var
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hb_nn : 0 ≤ b n := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    have hbsq : b n ^ 2 = (∫ x, (M n x) ^ 2 ∂μ) / (n : ℝ) := by
      dsimp [b]
      rw [div_pow, eLpNorm_two_toReal_sq (hM_mem n), Real.sq_sqrt hn_pos.le]
    rw [Function.comp_apply, ← hbsq, Real.sqrt_sq hb_nn]
  have hab_diff : Tendsto (fun n : ℕ ↦ a n - b n) atTop (𝓝 0) := by
    have hrem : Tendsto (fun n : ℕ ↦
        (eLpNorm (S n - M n) 2 μ).toReal / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      have hdom_rem : ∀ᶠ n : ℕ in atTop,
          (eLpNorm (S n - M n) 2 μ).toReal / Real.sqrt (n : ℝ) ≤
            (eLpNorm (fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
              ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
                Real.sqrt (n : ℝ) +
            (eLpNorm (fun x ↦
              ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) -
                ∑ k ∈ Finset.range (kvWindowHigh n + 1),
                  ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)) 2 μ).toReal /
                Real.sqrt (n : ℝ) := by
        filter_upwards [hlo_hi_ev] with n hlo_hi
        let L : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
        let U : X → ℝ := fun x ↦ S n x - ∑ k ∈ Finset.range (kvWindowHigh n + 1),
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
        have hsplit : S n - M n = L + U := by
          funext x; simp only [Pi.sub_apply, Pi.add_apply, L, U, M]
          have hsum := Finset.sum_range_add_sum_Ico
            (fun k ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))
            (by omega : kvWindowLow n ≤ kvWindowHigh n + 1)
          linarith
        have hL_mem : MemLp L 2 μ := memLp_finsetSum _ fun k _ ↦ by
          simp only [birkhoffSum, Int.cast_sum]
          exact memLp_finsetSum _ fun m _ ↦
            (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
        have hU_mem : MemLp U 2 μ := (hS_mem n).sub (memLp_finsetSum _ fun k _ ↦ by
          simp only [birkhoffSum, Int.cast_sum]
          exact memLp_finsetSum _ fun m _ ↦
            (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m))
        have htri : (eLpNorm (L + U) 2 μ).toReal ≤
            (eLpNorm L 2 μ).toReal + (eLpNorm U 2 μ).toReal :=
          (ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hL_mem.eLpNorm_ne_top, hU_mem.eLpNorm_ne_top⟩)
            (eLpNorm_add_le one_le_two)).trans_eq
              (ENNReal.toReal_add hL_mem.eLpNorm_ne_top hU_mem.eLpNorm_ne_top)
        rw [hsplit, ← add_div]
        exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using
          ((tendsto_lowWindow_birkhoffSum_eLpNorm_div_sqrt hT hfBar).add
            (tendsto_aboveHighWindow_birkhoffSum_eLpNorm_div_sqrt hT hfBar)))
        (Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
        hdom_rem
    refine squeeze_zero_norm' ?_ hrem
    filter_upwards [eventually_ge_atTop 1] with n _
    let D := S n - M n
    have hD_mem : MemLp D 2 μ := (hS_mem n).sub (hM_mem n)
    have h1 : (eLpNorm (S n) 2 μ).toReal ≤
        (eLpNorm (M n) 2 μ).toReal + (eLpNorm D 2 μ).toReal := by
      have hS_eq : S n = M n + D := by funext x; simp [D]
      rw [hS_eq]
      exact (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hM_mem n).eLpNorm_ne_top, hD_mem.eLpNorm_ne_top⟩)
        (eLpNorm_add_le one_le_two)).trans_eq
          (ENNReal.toReal_add (hM_mem n).eLpNorm_ne_top hD_mem.eLpNorm_ne_top)
    have h2 : (eLpNorm (M n) 2 μ).toReal ≤
        (eLpNorm (S n) 2 μ).toReal + (eLpNorm D 2 μ).toReal := by
      have hM_eq : M n = S n + (-D) := by funext x; simp [D]
      rw [hM_eq]
      have hneg : eLpNorm (-D) 2 μ = eLpNorm D 2 μ := eLpNorm_neg D 2 μ
      exact (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hS_mem n).eLpNorm_ne_top, hneg ▸ hD_mem.eLpNorm_ne_top⟩)
        (eLpNorm_add_le one_le_two)).trans_eq
          ((ENNReal.toReal_add (hS_mem n).eLpNorm_ne_top (hneg ▸ hD_mem.eLpNorm_ne_top)).trans
            (by rw [hneg]))
    have habs : |(eLpNorm (S n) 2 μ).toReal - (eLpNorm (M n) 2 μ).toReal| ≤
        (eLpNorm D 2 μ).toReal := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    dsimp [a, b]
    rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
  have ha_lim : Tendsto a atTop (𝓝 (Real.sqrt ((Real.log 2) ^ 2 / 2))) := by
    have hsum := hb_lim.add hab_diff
    rw [add_zero] at hsum
    exact hsum.congr fun n ↦ add_sub_cancel (b n) (a n)
  have hasq_lim : Tendsto (fun n : ℕ ↦ a n ^ 2) atTop (𝓝 ((Real.log 2) ^ 2 / 2)) := by
    have hpow := ha_lim.pow 2
    rwa [Real.sq_sqrt (by positivity)] at hpow
  refine hasq_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  dsimp [a]
  rw [div_pow, eLpNorm_two_toReal_sq (hS_mem n), Real.sq_sqrt hn_pos.le]

/-! ### Characteristic-Function Convergence and High-Frequency Tightness -/

private lemma norm_charFun_birkhoffSum_kvObservable_le [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) {n : ℕ}
    (hn : 2 ≤ n) (hlow_hi : kvWindowLow n ≤ kvWindowHigh n) (u : ℝ) :
    ‖charFun (μ.map (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) u‖ ≤
      Real.exp (-((n : ℝ) * ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
        kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)))) := by
  let k0 := kvWindowLow n
  let k1 := kvWindowHigh n
  have hk0_ge2 : 2 ≤ k0 := two_le_kvWindowLow n
  have hnd0 : ∀ k, k0 ≤ k → n ≤ kvScaleDelay k := fun k hk ↦ by
    have := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega) hk; omega
  let P : ℝ := ∏ k ∈ Finset.Icc k0 k1,
    ‖charFun (μ.map (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖
  have hnorm_lim : Tendsto (fun M : ℕ ↦ ‖charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range M,
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖) atTop
      (𝓝 ‖charFun (μ.map (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) u‖) :=
    (continuous_norm.tendsto _).comp (tendsto_charFun_birkhoffSum_partialSum hT hfBar n u)
  have hle_P : ‖charFun (μ.map (fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) u‖ ≤ P := by
    refine le_of_tendsto hnorm_lim ?_
    filter_upwards [eventually_ge_atTop (k1 + 1)] with M hM
    rw [charFun_sum_Ico_birkhoffSum_eq_mul_prod hT.measurable hfBar hk0_ge2 hnd0
      (by omega : k0 ≤ M) u, Complex.norm_mul, Complex.norm_prod]
    have h1 : ‖charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range k0,
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ ≤ 1 := by
      have : IsProbabilityMeasure (μ.map (fun x ↦ ∑ k ∈ Finset.range k0,
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) :=
        (Measure.isProbabilityMeasure_map_iff (Finset.measurable_sum _ fun k _ ↦
          measurable_birkhoffSum_kvCoboundaryTerm hT.measurable hfBar n k).aemeasurable).mpr
          inferInstance
      exact norm_charFun_le_one u
    have hsplit_prod : ∏ k ∈ Finset.Ico k0 M,
        ‖charFun (μ.map (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ =
        P * ∏ k ∈ Finset.Ico (k1 + 1) M,
          ‖charFun (μ.map (fun x ↦
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ := by
      have : Finset.Icc k0 k1 = Finset.Ico k0 (k1 + 1) := rfl
      rw [← Finset.prod_Ico_consecutive _ (by omega : k0 ≤ k1 + 1) hM, ← this]
    have htail_le : ∏ k ∈ Finset.Ico (k1 + 1) M,
        ‖charFun (μ.map (fun x ↦
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
        have : IsProbabilityMeasure (μ.map (fun x ↦
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) :=
          (Measure.isProbabilityMeasure_map_iff
            (measurable_birkhoffSum_kvCoboundaryTerm hT.measurable hfBar n k).aemeasurable).mpr
            inferInstance
        exact norm_charFun_le_one u
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have htail_nn : 0 ≤ ∏ k ∈ Finset.Ico (k1 + 1) M,
        ‖charFun (μ.map (fun x ↦
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    rw [hsplit_prod]
    exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg hP_nn htail_nn)).trans
      (by linarith [mul_le_mul_of_nonneg_left htail_le hP_nn])
  refine hle_P.trans ?_
  have hterm_le : ∀ k ∈ Finset.Icc k0 k1,
      ‖charFun (μ.map (fun x ↦ ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ))) u‖ ≤
        Real.exp (-((n : ℝ) *
          (kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u))))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    have hk1_ge1 : 1 ≤ k := by omega
    have hp_pos : 1 ≤ kvScaleStep k := kvScaleStep_pos k
    have hp_two : 2 * kvScaleStep k ≤ n := by
      have h3k : 3 * (k : ℝ) ≤ kvLogBaseTwo n := by
        have hk_hi' : k ≤ Nat.floor (kvLogBaseTwo n / 3) := by
          dsimp [k1] at hk_hi; rwa [← kvWindowHigh_def]
        have hL_nn : 0 ≤ kvLogBaseTwo n := by
          rw [kvLogBaseTwo_def]
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (Real.log_pos (by norm_num)).le
        have : (k : ℝ) ≤ kvLogBaseTwo n / 3 :=
          (by exact_mod_cast hk_hi' : (k : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        linarith
      have hpow : 2 ^ (k + 1) ≤ n := by
        refine two_pow_le_of_le_kvLogBaseTwo (by omega) ?_
        have : (2 : ℝ) ≤ k := by exact_mod_cast (hk0_ge2.trans hk_lo)
        push_cast; linarith
      calc 2 * kvScaleStep k ≤ 2 * 2 ^ k :=
            Nat.mul_le_mul_left 2 (kvScaleStep_le_two_pow hk1_ge1)
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
        _ ≤ n := hpow
    have hnd_k : n + kvScaleStep k - 1 ≤ kvScaleDelay k := by
      have := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega) hk_lo; omega
    rw [charFun_birkhoffSum_kvCoboundaryTerm hT hfBar (by omega) hk1_ge1 hnd_k u,
      ← Finset.prod_pow, Complex.norm_real]
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.range (n + kvScaleStep k - 1),
        (1 - kvScaleAlphaSq k *
          (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u))) ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hprod_nn]
    let w := kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u))
    have hw_le : w ≤ 1 / 2 := by
      have hc : 1 - Real.cos ((kvScaleStep k : ℝ) * u) ≤ 2 := by
        linarith [Real.neg_one_le_cos ((kvScaleStep k : ℝ) * u)]
      calc w ≤ (1 / 4) * 2 := mul_le_mul (kvScaleAlphaSq_le_quarter k) hc
            (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hsub_Ico : Finset.Ico (kvScaleStep k - 1) n ⊆
        Finset.range (n + kvScaleStep k - 1) := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    have hfac_le_one : ∀ r, (1 - kvScaleAlphaSq k *
        (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u))) ^ 2 ≤ 1 := fun r ↦ by
      let wr := kvScaleAlphaSq k *
        (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u))
      have h0 : 0 ≤ wr := mul_nonneg (kvScaleAlphaSq_nonneg k)
        (sub_nonneg.mpr (Real.cos_le_one _))
      have hcr : 1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u) ≤ 2 := by
        linarith [Real.neg_one_le_cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u)]
      have h1 : wr ≤ 1 / 2 :=
        (mul_le_mul (kvScaleAlphaSq_le_quarter k) hcr
          (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)).trans_eq (by norm_num)
      nlinarith
    calc ∏ r ∈ Finset.range (n + kvScaleStep k - 1),
            (1 - kvScaleAlphaSq k *
              (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u))) ^ 2
        ≤ ∏ r ∈ Finset.Ico (kvScaleStep k - 1) n,
            (1 - kvScaleAlphaSq k *
              (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * u))) ^ 2 :=
          Finset.prod_le_prod_of_subset_of_le_one₀ hsub_Ico (fun _ _ ↦ sq_nonneg _)
            fun r _ _ ↦ hfac_le_one r
      _ = ∏ _r ∈ Finset.Ico (kvScaleStep k - 1) n, (1 - w) ^ 2 :=
          Finset.prod_congr rfl fun r hr ↦ by
            rw [kvConvWeight_eq_right (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2]
      _ ≤ ∏ _r ∈ Finset.Ico (kvScaleStep k - 1) n, Real.exp (-2 * w) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun _ _ ↦ ?_
          have h1w : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
          calc (1 - w) ^ 2 ≤ (Real.exp (-w)) ^ 2 := pow_le_pow_left₀ (by linarith) h1w 2
            _ = Real.exp (-2 * w) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ = Real.exp (-(((n - (kvScaleStep k - 1) : ℕ) : ℝ) * (2 * w))) := by
          rw [Finset.prod_const, Nat.card_Ico, ← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-((n : ℝ) * w)) := by
          refine Real.exp_le_exp.mpr ?_
          have hcard : n ≤ 2 * (n - (kvScaleStep k - 1)) := by omega
          have hcard' : (n : ℝ) ≤ 2 * ((n - (kvScaleStep k - 1) : ℕ) : ℝ) := by
            exact_mod_cast hcard
          have hw_nn : 0 ≤ w := mul_nonneg (kvScaleAlphaSq_nonneg k)
            (sub_nonneg.mpr (Real.cos_le_one _))
          nlinarith
  calc P ≤ ∏ k ∈ Finset.Icc k0 k1,
          Real.exp (-((n : ℝ) *
            (kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u))))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hterm_le
    _ = Real.exp (-((n : ℝ) * ∑ k ∈ Finset.Icc k0 k1,
          kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)))) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]

private lemma norm_charFun_map_add_sub_le [IsProbabilityMeasure μ] {Y Z : X → ℝ}
    (hY : Measurable Y) (hZ : MemLp Z 2 μ) (hZ_meas : Measurable Z) (u : ℝ) :
    ‖charFun (μ.map (fun x ↦ Y x + Z x)) u - charFun (μ.map Y) u‖ ≤
      |u| * (eLpNorm Z 2 μ).toReal := by
  have hchar : ∀ g : X → ℝ, Measurable g →
      charFun (μ.map g) u = ∫ x, Complex.exp ((u : ℂ) * (g x : ℂ) * Complex.I) ∂μ := fun g hg ↦ by
    rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop)]
  have hYZ_meas : Measurable (fun x ↦ Y x + Z x) := hY.add hZ_meas
  rw [hchar _ hYZ_meas, hchar _ hY]
  have hint1 : Integrable (fun x ↦ Complex.exp ((u : ℂ) * ((Y x + Z x : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound
      ((by fun_prop : Measurable (fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I))).comp
        hYZ_meas).aestronglyMeasurable 1
      (ae_of_all μ fun x ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hint2 : Integrable (fun x ↦ Complex.exp ((u : ℂ) * (Y x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound
      ((by fun_prop : Measurable (fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I))).comp
        hY).aestronglyMeasurable 1
      (ae_of_all μ fun x ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub hint1 hint2]
  have hpt : ∀ x, ‖Complex.exp ((u : ℂ) * ((Y x + Z x : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((u : ℂ) * (Y x : ℂ) * Complex.I)‖ ≤ |u| * ‖Z x‖ := fun x ↦ by
    have hexp : Complex.exp ((u : ℂ) * ((Y x + Z x : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((u : ℂ) * (Y x : ℂ) * Complex.I) =
        Complex.exp (((u * Y x : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((u * Z x : ℝ) : ℂ)) - 1) := by
      push_cast; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    rw [hexp, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
      (by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs])
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hint1.sub hint2).norm (hZ1.norm.const_mul |u|) hpt).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
  rw [show ∫ x, ‖Z x‖ ∂μ = (eLpNorm Z 1 μ).toReal by
    rw [eLpNorm_one_eq_lintegral_eNorm hZ.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hZ1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]]
  exact ENNReal.toReal_mono hZ.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma norm_loLog_sub_quadSum_le {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (s : ℝ) :
    ‖(∑ r ∈ Finset.range (n + kvScaleStep k - 1),
        2 * Real.log (1 - kvScaleAlphaSq k *
          (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
            (s / Real.sqrt (n : ℝ)))))) -
      ((-kvScaleAlphaSq k * (s ^ 2 / (n : ℝ))) *
        ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2)‖ ≤
      (s ^ 4 * Real.log 2 / (4 * (n : ℝ))) *
        ((kvScaleStep k : ℝ) ^ 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_diff : ∀ r ∈ Finset.range (n + kvScaleStep k - 1),
      ‖2 * Real.log (1 - kvScaleAlphaSq k *
          (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
            (s / Real.sqrt (n : ℝ))))) -
        (-kvScaleAlphaSq k * (s ^ 2 / (n : ℝ)) *
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2)‖ ≤
        kvScaleAlphaSq k * (s ^ 4 / (n : ℝ) ^ 2) *
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 4 := fun r _ ↦ by
    let θ := (kvConvWeight n (kvScaleStep k) r : ℝ) * (s / Real.sqrt (n : ℝ))
    let w := kvScaleAlphaSq k * (1 - Real.cos θ)
    have ha_nn : 0 ≤ kvScaleAlphaSq k := kvScaleAlphaSq_nonneg k
    have ha_le1 : kvScaleAlphaSq k ≤ 1 := (kvScaleAlphaSq_le_quarter k).trans (by norm_num)
    have hw0 : 0 ≤ w := mul_nonneg ha_nn (sub_nonneg.mpr (Real.cos_le_one _))
    have hw_half : w ≤ 1 / 2 := by
      have hc : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
      calc w ≤ (1 / 4) * 2 := mul_le_mul (kvScaleAlphaSq_le_quarter k) hc
            (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hlog_ub : 2 * Real.log (1 - w) ≤ -2 * w := by
      linarith [log_one_sub_le_neg (by linarith : w < 1)]
    have hlog_lb : -2 * w - 2 * w ^ 2 ≤ 2 * Real.log (1 - w) := by
      linarith [neg_sub_sq_le_log_one_sub hw0 hw_half]
    have hw_ub : w ≤ kvScaleAlphaSq k * (θ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]) ha_nn
    have hw_lb : kvScaleAlphaSq k * (θ ^ 2 / 2 - θ ^ 4 / 24) ≤ w :=
      mul_le_mul_of_nonneg_left (sq_div_two_sub_pow_four_le_one_sub_cos θ) ha_nn
    have hw_sq : 2 * w ^ 2 ≤ (1 / 2) * kvScaleAlphaSq k * θ ^ 4 := by
      have h1 : w ^ 2 ≤ (kvScaleAlphaSq k * (θ ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ hw0 hw_ub 2
      have h2 : (kvScaleAlphaSq k) ^ 2 ≤ kvScaleAlphaSq k := by nlinarith
      calc 2 * w ^ 2 ≤ 2 * ((kvScaleAlphaSq k) ^ 2 * (θ ^ 4 / 4)) := by linarith
        _ ≤ 2 * (kvScaleAlphaSq k * (θ ^ 4 / 4)) := by gcongr
        _ = (1 / 2) * kvScaleAlphaSq k * θ ^ 4 := by ring
    have hdiff_ub : 2 * Real.log (1 - w) - (-(kvScaleAlphaSq k * θ ^ 2)) ≤
        kvScaleAlphaSq k * θ ^ 4 := by
      have : 0 ≤ kvScaleAlphaSq k * θ ^ 4 := by positivity
      linarith
    have hdiff_lb : -(kvScaleAlphaSq k * θ ^ 4) ≤
        2 * Real.log (1 - w) - (-(kvScaleAlphaSq k * θ ^ 2)) := by
      have : 0 ≤ kvScaleAlphaSq k * θ ^ 4 := by positivity
      linarith
    have hθ2 : -kvScaleAlphaSq k * (s ^ 2 / (n : ℝ)) *
        (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2 = -(kvScaleAlphaSq k * θ ^ 2) := by
      dsimp [θ]; rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
    have hθ4 : kvScaleAlphaSq k * θ ^ 4 =
        kvScaleAlphaSq k * (s ^ 4 / (n : ℝ) ^ 2) *
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 4 := by
      dsimp [θ]
      have h4 : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
        calc (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      rw [mul_pow, div_pow, h4]; ring
    rw [hθ2, ← hθ4, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hdiff_lb, hdiff_ub⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hr_diff).trans ?_)
  rw [← Finset.mul_sum]
  have hsum4 : ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
      (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 4 ≤
      (n : ℝ) * (kvScaleStep k : ℝ) ^ 4 := by
    exact_mod_cast sum_kvConvWeight_pow_four_le hn (kvScaleStep_pos k)
  calc (kvScaleAlphaSq k * (s ^ 4 / (n : ℝ) ^ 2)) *
          ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
            (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 4
      ≤ (kvScaleAlphaSq k * (s ^ 4 / (n : ℝ) ^ 2)) *
          ((n : ℝ) * (kvScaleStep k : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hsum4 (by have := kvScaleAlphaSq_nonneg k; positivity)
    _ = (s ^ 4 / (n : ℝ)) *
          ((kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2) * (kvScaleStep k : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']
    _ = (s ^ 4 * Real.log 2 / (4 * (n : ℝ))) *
          ((kvScaleStep k : ℝ) ^ 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
        rw [kvScaleAlphaSq_mul_step_sq hk1]; ring

private lemma tendsto_mainWindow_logCharFun (s : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
        ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
          2 * Real.log (1 - kvScaleAlphaSq k *
            (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
              (s / Real.sqrt (n : ℝ))))))
      atTop (𝓝 (-(((Real.log 2) ^ 2 / 2) * s ^ 2 / 2))) := by
  let loLog : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
      ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
        2 * Real.log (1 - kvScaleAlphaSq k *
          (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
            (s / Real.sqrt (n : ℝ)))))
  let quadSum : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
      (-kvScaleAlphaSq k * (s ^ 2 / (n : ℝ))) *
        ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
          (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2
  have hwin : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
      1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
    simpa only [kvWindowHigh_def] using
      tendsto_sum_kvWindowLow_inv_mul_log (by norm_num : (0 : ℝ) < 3)
  have hdiff1 : Tendsto (fun n ↦ loLog n - quadSum n) atTop (𝓝 0) := by
    have hdom1 : ∀ᶠ n : ℕ in atTop,
        ‖loLog n - quadSum n‖ ≤
          (s ^ 4 * Real.log 2 / (4 * (n : ℝ) ^ (1 / 3 : ℝ))) *
            ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
              1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      dsimp [loLog, quadSum]
      rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
          ‖(∑ r ∈ Finset.range (n + kvScaleStep k - 1),
              2 * Real.log (1 - kvScaleAlphaSq k *
                (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
                  (s / Real.sqrt (n : ℝ)))))) -
            ((-kvScaleAlphaSq k * (s ^ 2 / (n : ℝ))) *
              ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
                (kvConvWeight n (kvScaleStep k) r : ℝ) ^ 2)‖ ≤
            (s ^ 4 * Real.log 2 / (4 * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨_, hk_hi⟩
        have hk1 : 1 ≤ k := by have := two_le_kvWindowLow n; omega
        have hp_sq : (kvScaleStep k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
          calc (kvScaleStep k : ℝ) ^ 2
              ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (kvScaleStep_le_rpow_one_third hn4 hk1 hk_hi) 2
            _ = (n : ℝ) ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hrpow_div : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = 1 / (n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [div_eq_div_iff hn_pos.ne' (by positivity), one_mul, ← Real.rpow_add hn_pos]
          norm_num
        have hlogk : 0 < Real.log ((k : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        refine (norm_loLog_sub_quadSum_le hn1 hk1 s).trans ?_
        calc (s ^ 4 * Real.log 2 / (4 * (n : ℝ))) *
                ((kvScaleStep k : ℝ) ^ 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))
            ≤ (s ^ 4 * Real.log 2 / (4 * (n : ℝ))) *
                ((n : ℝ) ^ (2 / 3 : ℝ) / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by gcongr
          _ = (s ^ 4 * Real.log 2 / 4) * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) *
                (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by ring
          _ = (s ^ 4 * Real.log 2 / (4 * (n : ℝ) ^ (1 / 3 : ℝ))) *
                (1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) := by
              rw [hrpow_div]; ring
      exact (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have hrhs1 : Tendsto (fun n : ℕ ↦
        (s ^ 4 * Real.log 2 / (4 * (n : ℝ) ^ (1 / 3 : ℝ))) *
          ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
            1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hf1 : Tendsto (fun n : ℕ ↦ s ^ 4 * Real.log 2 / (4 * (n : ℝ) ^ (1 / 3 : ℝ)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop))
      simpa only [zero_mul] using hf1.mul hwin
    exact squeeze_zero_norm' hdom1 hrhs1
  have hquad_lim : Tendsto quadSum atTop (𝓝 (-(((Real.log 2) ^ 2 / 2) * s ^ 2 / 2))) := by
    have hmul := tendsto_kvMainWindowVarSum.const_mul (-(s ^ 2 / 2))
    have hlim_eq : -(s ^ 2 / 2) * ((Real.log 2) ^ 2 / 2) =
        -(((Real.log 2) ^ 2 / 2) * s ^ 2 / 2) := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr fun n ↦ ?_
    dsimp [quadSum, kvMainWindowVarSum]
    rw [← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum := hdiff1.add hquad_lim
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel (loLog n) (quadSum n)

private lemma tendsto_mainWindow_charFun_birkhoffSum [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (s : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
        charFun (μ.map (fun x ↦
          ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)))
          (s / Real.sqrt (n : ℝ)))
      atTop (𝓝 (Complex.exp (-((((Real.log 2) ^ 2 / 2) * s ^ 2 / 2 : ℝ) : ℂ)))) := by
  suffices hreal : Tendsto (fun n : ℕ ↦
      ∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
        ∏ r ∈ Finset.range (n + kvScaleStep k - 1),
          (1 - kvScaleAlphaSq k *
            (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
              (s / Real.sqrt (n : ℝ))))) ^ 2)
      atTop (𝓝 (Real.exp (-(((Real.log 2) ^ 2 / 2) * s ^ 2 / 2)))) by
    have hEq : (fun n : ℕ ↦
        ∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
          charFun (μ.map (fun x ↦
            ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)))
            (s / Real.sqrt (n : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ ((∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
          ∏ r ∈ Finset.range (n + kvScaleStep k - 1),
            (1 - kvScaleAlphaSq k *
              (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
                (s / Real.sqrt (n : ℝ))))) ^ 2 : ℝ) : ℂ) := by
      filter_upwards [eventually_ge_atTop 4] with n hn4
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Ico.mp hk with ⟨hk_lo, _⟩
      have hk2 : 2 ≤ k := (two_le_kvWindowLow n).trans hk_lo
      have hnd_k : n + kvScaleStep k - 1 ≤ kvScaleDelay k := by
        have h4 := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega : 1 ≤ n) hk_lo
        have hp_le : kvScaleStep k ≤ 2 ^ k := kvScaleStep_le_two_pow (by omega)
        have hd_eq : kvScaleDelay k = 2 ^ (k ^ 2) := kvScaleDelay_def k
        have h2pow : 2 * 2 ^ k ≤ 2 ^ (k ^ 2) :=
          (pow_succ' 2 k).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
        omega
      rw [charFun_birkhoffSum_kvCoboundaryTerm hT hfBar (by omega) (by omega) hnd_k _,
        ← Finset.prod_pow]
    refine Tendsto.congr' hEq.symm ?_
    simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_neg] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hexp_eq : ∀ᶠ n : ℕ in atTop,
      (∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
        ∏ r ∈ Finset.range (n + kvScaleStep k - 1),
          (1 - kvScaleAlphaSq k *
            (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
              (s / Real.sqrt (n : ℝ))))) ^ 2) =
      Real.exp (∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
        ∑ r ∈ Finset.range (n + kvScaleStep k - 1),
          2 * Real.log (1 - kvScaleAlphaSq k *
            (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
              (s / Real.sqrt (n : ℝ)))))) := by
    filter_upwards [eventually_ge_atTop 2] with n _
    have hIcc : Finset.Icc (kvWindowLow n) (kvWindowHigh n) =
        Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1) := rfl
    rw [hIcc, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    let w := kvScaleAlphaSq k *
      (1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) * (s / Real.sqrt (n : ℝ))))
    have hw_le : w ≤ 1 / 2 := by
      have hc : 1 - Real.cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
          (s / Real.sqrt (n : ℝ))) ≤ 2 := by
        linarith [Real.neg_one_le_cos ((kvConvWeight n (kvScaleStep k) r : ℝ) *
          (s / Real.sqrt (n : ℝ)))]
      calc w ≤ (1 / 4) * 2 := mul_le_mul (kvScaleAlphaSq_le_quarter k) hc
            (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hpos : 0 < 1 - w := by linarith
    rw [show (2 : ℝ) * Real.log (1 - w) = ((2 : ℕ) : ℝ) * Real.log (1 - w) by norm_num,
      Real.exp_natCast_mul, Real.exp_log hpos]
  exact (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_mainWindow_logCharFun s)).congr'
    (hexp_eq.mono fun _ h ↦ h.symm)

/-- Pointwise convergence of the rescaled characteristic function of
`birkhoffSum T (kvObservable T fBar) n` to the centered Gaussian characteristic function of
variance `(Real.log 2) ^ 2 / 2`. -/
theorem tendsto_charFun_birkhoffSum_kvObservable [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar) (s : ℝ) :
    Tendsto (fun n : ℕ ↦
      charFun (μ.map (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)))
        (s / Real.sqrt (n : ℝ)))
      atTop (𝓝 (Complex.exp (-((((Real.log 2) ^ 2 / 2) * s ^ 2 / 2 : ℝ) : ℂ)))) := by
  let φ_full : ℕ → ℂ := fun n ↦
    charFun (μ.map (fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)))
      (s / Real.sqrt (n : ℝ))
  let φ_trunc : ℕ → ℂ := fun n ↦
    charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range (kvWindowHigh n + 1),
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)))
      (s / Real.sqrt (n : ℝ))
  let φ_low : ℕ → ℂ := fun n ↦
    charFun (μ.map (fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)))
      (s / Real.sqrt (n : ℝ))
  let φ_mid : ℕ → ℂ := fun n ↦
    ∏ k ∈ Finset.Ico (kvWindowLow n) (kvWindowHigh n + 1),
      charFun (μ.map (fun x ↦
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)))
        (s / Real.sqrt (n : ℝ))
  have h1 : Tendsto (fun n ↦ φ_full n - φ_trunc n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using
        (tendsto_aboveHighWindow_birkhoffSum_eLpNorm_div_sqrt hT hfBar).const_mul |s|)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    let Y : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (kvWindowHigh n + 1),
      ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
    let Z : X → ℝ := fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ) - Y x
    have hY_meas : Measurable Y := Finset.measurable_sum _ fun k _ ↦
      measurable_birkhoffSum_kvCoboundaryTerm hT.measurable hfBar n k
    have hobs_meas : Measurable (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) := by
      simp only [birkhoffSum, Int.cast_sum]
      exact Finset.measurable_sum _ fun m _ ↦ Measurable.of_discrete.comp
        ((measurable_kvObservable hT.measurable hfBar.measurable_fBar).comp
          (hT.measurable.iterate m))
    have hZ_meas : Measurable Z := hobs_meas.sub hY_meas
    have hZ_mem : MemLp Z 2 μ := by
      have hobs_mem : MemLp (fun x ↦
          ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) 2 μ := by
        simp only [birkhoffSum, Int.cast_sum]
        exact memLp_finsetSum _ fun m _ ↦
          (memLp_kvObservable hT hfBar).comp_measurePreserving (hT.iterate m)
      have hY_mem : MemLp Y 2 μ := memLp_finsetSum _ fun k _ ↦ by
        simp only [birkhoffSum, Int.cast_sum]
        exact memLp_finsetSum _ fun m _ ↦
          (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
      exact hobs_mem.sub hY_mem
    have hYZ : (fun x ↦
        ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) =
        fun x ↦ Y x + Z x := by funext x; dsimp [Y, Z]; ring
    dsimp [φ_full, φ_trunc]
    rw [hYZ]
    have hnorm := norm_charFun_map_add_sub_le hY_meas hZ_mem hZ_meas (s / Real.sqrt (n : ℝ))
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    rw [abs_div, abs_of_pos hsqn_pos, div_mul_eq_mul_div, mul_div_assoc] at hnorm
    exact hnorm
  have hlow_one : Tendsto φ_low atTop (𝓝 1) := by
    have hdiff_low : Tendsto (fun n ↦ φ_low n - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [mul_zero] using
          (tendsto_lowWindow_birkhoffSum_eLpNorm_div_sqrt hT hfBar).const_mul |s|)
      filter_upwards [eventually_ge_atTop 1] with n hn1
      let Z : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (kvWindowLow n),
        ((birkhoffSum T (kvCoboundaryTerm T fBar k) n x : ℤ) : ℝ)
      have hZ_meas : Measurable Z := Finset.measurable_sum _ fun k _ ↦
        measurable_birkhoffSum_kvCoboundaryTerm hT.measurable hfBar n k
      have hZ_mem : MemLp Z 2 μ := memLp_finsetSum _ fun k _ ↦ by
        simp only [birkhoffSum, Int.cast_sum]
        exact memLp_finsetSum _ fun m _ ↦
          (memLp_kvCoboundaryTerm hT.measurable hfBar k).comp_measurePreserving (hT.iterate m)
      have h0 : charFun (μ.map (fun _ : X ↦ (0 : ℝ))) (s / Real.sqrt (n : ℝ)) = 1 := by
        rw [charFun_apply_real, integral_map measurable_const.aemeasurable (by fun_prop)]
        simp
      have hnorm := norm_charFun_map_add_sub_le (Y := fun _ ↦ 0) measurable_const
        hZ_mem hZ_meas (s / Real.sqrt (n : ℝ))
      simp only [zero_add, h0] at hnorm
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      rw [abs_div, abs_of_pos hsqn_pos, div_mul_eq_mul_div, mul_div_assoc] at hnorm
      exact hnorm
    have hsum := hdiff_low.add (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ sub_add_cancel (φ_low n) 1
  have hprod : ∀ᶠ n : ℕ in atTop, φ_trunc n = φ_low n * φ_mid n := by
    filter_upwards [eventually_ge_atTop 4,
      tendsto_kvLogBaseTwo_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
      (tendsto_sqrt_div_self_atTop'.comp tendsto_kvLogBaseTwo_atTop).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))] with n hn4 hL100 hdiv
    have hk0_ge2 : 2 ≤ kvWindowLow n := two_le_kvWindowLow n
    have hnd0 : ∀ k, kvWindowLow n ≤ k → n ≤ kvScaleDelay k := fun k hk ↦ by
      have := four_mul_le_kvScaleDelay_of_kvWindowLow (by omega : 1 ≤ n) hk; omega
    have hlo_hi : kvWindowLow n ≤ kvWindowHigh n + 1 := by
      have hdiv' := (div_lt_div_iff₀ (by linarith : 0 < kvLogBaseTwo n)
        (by norm_num : (0 : ℝ) < 12)).mp hdiv
      have hceil : (kvWindowLow n : ℝ) ≤ Real.sqrt (kvLogBaseTwo n) + 3 := by
        rw [kvWindowLow_def]; push_cast
        linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (kvLogBaseTwo n))]
      rw [kvWindowHigh_def]
      exact (Nat.le_floor (by linarith : (kvWindowLow n : ℝ) ≤ kvLogBaseTwo n / 3)).trans
        (Nat.le_succ _)
    exact charFun_sum_Ico_birkhoffSum_eq_mul_prod hT.measurable hfBar hk0_ge2 hnd0 hlo_hi _
  have htrunc_lim : Tendsto φ_trunc atTop
      (𝓝 (Complex.exp (-((((Real.log 2) ^ 2 / 2) * s ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hmul := hlow_one.mul (tendsto_mainWindow_charFun_birkhoffSum hT hfBar s)
    rw [one_mul] at hmul
    exact hmul.congr' (hprod.mono fun _ h ↦ h.symm)
  have hsum := h1.add htrunc_lim
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel (φ_full n) (φ_trunc n)

/-- Uniform high-frequency `L¹` tightness of the rescaled characteristic function of
`birkhoffSum T (kvObservable T fBar) n` on `{s ∈ [-π √n, π √n] | M ≤ |s|}`. -/
theorem exists_highFreq_charFun_integral_le_kvObservable [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hfBar : IsKVBlockSeq μ T fBar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      ∫ s in {s ∈ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) | M ≤ |s|},
        ‖charFun (μ.map (fun x ↦
          ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)))
          (s / Real.sqrt (n : ℝ))‖ ≤ ε := by
  let c0 : ℝ := (Real.log 2) ^ 2 / (4 * Real.pi ^ 2)
  have hc0 : 0 < c0 := by positivity
  have hint_gauss : Integrable (fun s : ℝ ↦ Real.exp (-c0 * s ^ 2)) :=
    integrable_exp_neg_mul_sq hc0
  have hanti_meas : ∀ m : ℕ, MeasurableSet {s : ℝ | (m : ℝ) ≤ |s|} := fun m ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hanti : Antitone (fun m : ℕ ↦ {s : ℝ | (m : ℝ) ≤ |s|}) := fun m1 m2 hm s hs ↦
    Set.mem_ofPred.mpr (le_trans (Nat.cast_le.mpr hm) (Set.mem_ofPred.mp hs))
  have hinter_empty : (⋂ m : ℕ, {s : ℝ | (m : ℝ) ≤ |s|}) = ∅ := by
    ext s; simp only [Set.mem_iInter, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    intro hall; obtain ⟨m, hm⟩ := exists_nat_gt |s|; linarith [hall m]
  have hgauss_tend : Tendsto (fun m : ℕ ↦ ∫ s in {s : ℝ | (m : ℝ) ≤ |s|},
      Real.exp (-c0 * s ^ 2)) atTop (𝓝 0) := by
    simpa [hinter_empty] using tendsto_setIntegral_of_antitone hanti_meas hanti
      ⟨0, hint_gauss.integrableOn⟩
  rcases (hgauss_tend.eventually (gt_mem_nhds (half_pos hε))).exists with ⟨m0, hm0⟩
  let M : ℝ := max (m0 : ℝ) 1
  refine ⟨M, by positivity, ?_⟩
  have hM_tail : ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-c0 * s ^ 2) ≤ ε / 2 := by
    refine (setIntegral_mono_set hint_gauss.integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) ?_).trans hm0.le
    exact Eventually.of_forall fun s hs ↦
      Set.mem_ofPred.mpr (le_trans (le_max_left _ _) (Set.mem_ofPred.mp hs))
  have hwin6 : ∀ᶠ n : ℕ in atTop,
      (Real.log 2) ^ 2 / 2 ≤ Real.log 2 * ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
        1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.log 2 *
        ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
          1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) atTop (𝓝 ((Real.log 2) ^ 2)) := by
      simpa [sq, kvWindowMid_def] using
        (tendsto_sum_kvWindowLow_inv_mul_log (by norm_num : (0 : ℝ) < 6)).const_mul (Real.log 2)
    have hpos : (Real.log 2) ^ 2 / 2 < (Real.log 2) ^ 2 := by
      have : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
      linarith
    exact (hlim.eventually (lt_mem_nhds hpos)).mono fun _ h ↦ h.le
  have hL_ev : ∀ᶠ n : ℕ in atTop,
      16 * ((kvWindowLow n + 2 : ℕ) : ℝ) ≤ kvLogBaseTwo n ∧ 36 ≤ kvLogBaseTwo n := by
    refine (tendsto_kvLogBaseTwo_atTop.eventually
      (p := fun L ↦ 16 * ((Nat.ceil (Real.sqrt L) + 4 : ℕ) : ℝ) ≤ L ∧ 36 ≤ L) ?_).mono
      fun n hn ↦ by rwa [kvWindowLow_def, Nat.add_assoc]
    filter_upwards [
      tendsto_sqrt_div_self_atTop'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)),
      eventually_gt_atTop (200 : ℝ)] with L h1 h2
    have hceil : ((Nat.ceil (Real.sqrt L) + 4 : ℕ) : ℝ) ≤ Real.sqrt L + 5 := by
      push_cast; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg L)]
    have hdiv := (div_lt_div_iff₀ (by linarith : 0 < L) (by norm_num : (0 : ℝ) < 32)).mp h1
    exact ⟨by linarith, by linarith⟩
  have hreg2_tend : Tendsto (fun n : ℕ ↦
      (2 * Real.pi * Real.sqrt (n : ℝ)) *
        Real.exp (-(Real.sqrt (Real.sqrt (n : ℝ)) / Real.pi ^ 2))) atTop (𝓝 0) := by
    let y : ℕ → ℝ := fun n ↦ Real.sqrt (Real.sqrt (n : ℝ)) / Real.pi ^ 2
    have hy : Tendsto y atTop atTop :=
      ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)
    have hEq : (fun n : ℕ ↦ (2 * Real.pi * Real.pi ^ 4) * (y n ^ 2 * Real.exp (-y n))) =
        fun n : ℕ ↦ (2 * Real.pi * Real.sqrt (n : ℝ)) *
          Real.exp (-(Real.sqrt (Real.sqrt (n : ℝ)) / Real.pi ^ 2)) := by
      funext n; simp only [y]
      have hsq : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      rw [div_pow, hsq]; field_simp [Real.pi_pos.ne']
    rw [← hEq]
    simpa only [Function.comp_def, mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hy).const_mul
        (2 * Real.pi * Real.pi ^ 4))
  filter_upwards [eventually_ge_atTop 4, hwin6, hL_ev,
    hreg2_tend.eventually (gt_mem_nhds (half_pos hε))] with n hn4 hwin ⟨h16, hL36⟩ hreg2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let B : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hsqn_pos
  have hB_sq : B ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hsqn_pos.le
  have hB_pow4 : B ^ 4 = (n : ℝ) := by
    calc B ^ 4 = (B ^ 2) ^ 2 := by ring
      _ = (n : ℝ) := by rw [hB_sq, Real.sq_sqrt hn_pos.le]
  let g : ℝ → ℝ := fun s ↦ ‖charFun (μ.map (fun x ↦
    ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) (s / Real.sqrt (n : ℝ))‖
  have hg_nn : ∀ s, 0 ≤ g s := fun _ ↦ norm_nonneg _
  have hm_obs : Measurable (fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ)) := by
    simpa [birkhoffSum, Int.cast_sum] using Finset.measurable_sum (Finset.range n) fun m _ ↦
      Measurable.of_discrete.comp
        ((measurable_kvObservable hT.measurable hfBar.measurable_fBar).comp
          (hT.measurable.iterate m))
  have : IsProbabilityMeasure (μ.map (fun x ↦
      ((birkhoffSum T (kvObservable T fBar) n x : ℤ) : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff hm_obs.aemeasurable).mpr inferInstance
  have hg_cont : Continuous g := continuous_norm.comp
    (continuous_charFun.comp (continuous_id.div_const _))
  have hmid_le_hi : kvWindowMid n ≤ kvWindowHigh n := by
    rw [kvWindowMid_def, kvWindowHigh_def]
    exact Nat.floor_mono (by linarith : kvLogBaseTwo n / 6 ≤ kvLogBaseTwo n / 3)
  have hlo_le_mid : kvWindowLow n ≤ kvWindowMid n := by
    have : ((kvWindowLow n : ℕ) : ℝ) ≤ kvLogBaseTwo n / 6 := by
      have : ((kvWindowLow n : ℕ) : ℝ) ≤ ((kvWindowLow n + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ 2
      linarith
    rw [kvWindowMid_def]; exact Nat.le_floor this
  have hlo_le_hi : kvWindowLow n ≤ kvWindowHigh n := hlo_le_mid.trans hmid_le_hi
  let I : Set ℝ := Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))
  let S : Set ℝ := {s ∈ I | M ≤ |s|}
  let S1 : Set ℝ := {s ∈ I | M ≤ |s| ∧ |s| ≤ B}
  let S2 : Set ℝ := {s ∈ I | B < |s|}
  have hS1_meas : MeasurableSet S1 := measurableSet_Icc.inter
    ((measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const))
  have hS2_meas : MeasurableSet S2 := measurableSet_Icc.inter
    (measurableSet_lt measurable_const continuous_abs.measurable)
  have hg_int_I : IntegrableOn g I := hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hsub_union : S ⊆ S1 ∪ S2 := fun s ⟨hsI, hsM⟩ ↦ by
    rcases le_or_gt |s| B with hle | hgt
    · exact Or.inl ⟨hsI, hsM, hle⟩
    · exact Or.inr ⟨hsI, hgt⟩
  have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_ge hs1.2.2 hs2.2
  have hI1 : ∫ s in S1, g s ≤ ε / 2 := by
    have hpt1 : ∀ s ∈ S1, g s ≤ Real.exp (-c0 * s ^ 2) := by
      intro s ⟨_, _, hsB⟩
      let u := s / Real.sqrt (n : ℝ)
      have hchar_le := norm_charFun_birkhoffSum_kvObservable_le hT hfBar (by omega) hlo_le_hi u
      have hsum_mid : ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
          kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) ≤
          ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
            kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmid_le_hi)
          fun k _ _ ↦ mul_nonneg (kvScaleAlphaSq_nonneg k) (sub_nonneg.mpr (Real.cos_le_one _))
      have hterm_lb : ∀ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
          (1 / (2 * Real.pi ^ 2)) * u ^ 2 *
            (Real.log 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) ≤
          kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨_, hk_mid⟩
        have hk1 : 1 ≤ k := by have := two_le_kvWindowLow n; omega
        have hp_le_B : (kvScaleStep k : ℝ) ≤ B := by
          have h4k : (4 * k : ℝ) ≤ kvLogBaseTwo n := by
            have hk_mid' : k ≤ Nat.floor (kvLogBaseTwo n / 6) := by rwa [← kvWindowMid_def]
            have hk_le6 : (k : ℝ) ≤ kvLogBaseTwo n / 6 :=
              (by exact_mod_cast hk_mid' : (k : ℝ) ≤ _).trans (Nat.floor_le (by linarith))
            linarith
          have hpow4 : (kvScaleStep k) ^ 4 ≤ n :=
            (Nat.pow_le_pow_left (kvScaleStep_le_two_pow hk1) 4).trans
              ((pow_mul 2 k 4).symm.trans_le
                (mul_comm 4 k ▸ two_pow_le_of_le_kvLogBaseTwo hn1 (by exact_mod_cast h4k)))
          have hpow4' : (kvScaleStep k : ℝ) ^ 4 ≤ B ^ 4 := by
            rw [hB_pow4]; exact_mod_cast hpow4
          by_contra! hgt
          have : B ^ 4 < (kvScaleStep k : ℝ) ^ 4 := pow_lt_pow_left₀ hgt hB_pos.le (by decide)
          linarith
        have habs_pu : |(kvScaleStep k : ℝ) * u| ≤ Real.pi := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos hsqn_pos]
          have h1 : (kvScaleStep k : ℝ) * (|s| / Real.sqrt (n : ℝ)) ≤ 1 := by
            rw [← mul_div_assoc, div_le_one hsqn_pos, ← hB_sq, sq]
            exact mul_le_mul hp_le_B hsB (abs_nonneg _) hB_pos.le
          linarith [Real.two_le_pi]
        have hcos := Real.cos_le_one_sub_mul_cos_sq habs_pu
        have h1cos : 2 / Real.pi ^ 2 * ((kvScaleStep k : ℝ) * u) ^ 2 ≤
            1 - Real.cos ((kvScaleStep k : ℝ) * u) := by linarith
        calc (1 / (2 * Real.pi ^ 2)) * u ^ 2 *
              (Real.log 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1)))
            = (2 / Real.pi ^ 2) * u ^ 2 *
                (Real.log 2 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 1))) := by ring
          _ = (2 / Real.pi ^ 2) * u ^ 2 * (kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2) := by
              rw [← kvScaleAlphaSq_mul_step_sq hk1]
          _ = kvScaleAlphaSq k * (2 / Real.pi ^ 2 * ((kvScaleStep k : ℝ) * u) ^ 2) := by ring
          _ ≤ kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) :=
              mul_le_mul_of_nonneg_left h1cos (kvScaleAlphaSq_nonneg k)
      have hsum_lb : c0 * s ^ 2 ≤ (n : ℝ) *
          ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
            kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) := by
        have hmid_lb := (Finset.sum_le_sum hterm_lb).trans hsum_mid
        rw [← Finset.mul_sum] at hmid_lb
        have hnu : (n : ℝ) * ((1 / (2 * Real.pi ^ 2)) * u ^ 2) =
            (1 / (2 * Real.pi ^ 2)) * s ^ 2 := by
          dsimp [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
        have hsum_eq : ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
            Real.log 2 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) =
            Real.log 2 * ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
              1 / ((k : ℝ) * Real.log ((k : ℝ) + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hmul := mul_le_mul_of_nonneg_left hmid_lb hn_pos.le
        rw [← mul_assoc, hnu, hsum_eq] at hmul
        calc c0 * s ^ 2 = (1 / (2 * Real.pi ^ 2) * s ^ 2) * ((Real.log 2) ^ 2 / 2) := by
              dsimp [c0]; ring
          _ ≤ (1 / (2 * Real.pi ^ 2) * s ^ 2) * (Real.log 2 *
                ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowMid n),
                  1 / ((k : ℝ) * Real.log ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hwin (by positivity)
          _ ≤ _ := hmul
      exact hchar_le.trans (Real.exp_le_exp.mpr (by linarith))
    calc ∫ s in S1, g s
        ≤ ∫ s in S1, Real.exp (-c0 * s ^ 2) :=
          setIntegral_mono_on (hg_int_I.mono_set fun _ hs ↦ hs.1) hint_gauss.integrableOn
            hS1_meas hpt1
      _ ≤ ∫ s in {s : ℝ | M ≤ |s|}, Real.exp (-c0 * s ^ 2) :=
          setIntegral_mono_set hint_gauss.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall fun _ hs ↦ hs.2.1)
      _ ≤ ε / 2 := hM_tail
  have hI2 : ∫ s in S2, g s ≤ ε / 2 := by
    let C_n : ℝ := Real.exp (-(B / Real.pi ^ 2))
    have hpt2 : ∀ s ∈ S2, g s ≤ C_n := by
      intro s ⟨hsI, hsB⟩
      let u := s / Real.sqrt (n : ℝ)
      have hchar_le := norm_charFun_birkhoffSum_kvObservable_le hT hfBar (by omega) hlo_le_hi u
      let m := (kvWindowLow n + 1) / 2
      have hm_lo : kvWindowLow n ≤ 2 * m := by omega
      have hm_hi : 2 * m + 1 ≤ kvWindowHigh n := by
        have : ((2 * m + 1 : ℕ) : ℝ) ≤ kvLogBaseTwo n / 3 := by
          have : 2 * m + 1 ≤ kvWindowLow n + 2 := by omega
          have hle : ((2 * m + 1 : ℕ) : ℝ) ≤ ((kvWindowLow n + 2 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        rw [kvWindowHigh_def]; exact Nat.le_floor this
      have hpair_sub : ({2 * m, 2 * m + 1} : Finset ℕ) ⊆
          Finset.Icc (kvWindowLow n) (kvWindowHigh n) := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_Icc.mpr ⟨hm_lo, by omega⟩
        · rw [Finset.mem_singleton.mp hk']; exact Finset.mem_Icc.mpr ⟨by omega, hm_hi⟩
      have halpha_lb : ∀ k ∈ ({2 * m, 2 * m + 1} : Finset ℕ),
           1 / B ≤ kvScaleAlphaSq k := by
        intro k hk
        have hk1 : 1 ≤ k := by
          have hk0_ge2 : 2 ≤ kvWindowLow n := two_le_kvWindowLow n
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · omega
          · rw [Finset.mem_singleton.mp hk']; omega
        have hk_le_lo2 : k ≤ kvWindowLow n + 2 := by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · omega
          · rw [Finset.mem_singleton.mp hk']; omega
        have h16k : (16 * k : ℝ) ≤ kvLogBaseTwo n := by
          have : (k : ℝ) ≤ ((kvWindowLow n + 2 : ℕ) : ℝ) := by exact_mod_cast hk_le_lo2
          linarith
        have hpow16 : (2 ^ (4 * k)) ^ 4 ≤ n := by
          rw [← pow_mul, show 4 * k * 4 = 16 * k by ring]
          exact two_pow_le_of_le_kvLogBaseTwo hn1 (by exact_mod_cast h16k)
        have hpow_B : (2 : ℝ) ^ (4 * k) ≤ B := by
          by_contra! hgt
          have : B ^ 4 < ((2 : ℝ) ^ (4 * k)) ^ 4 :=
            pow_lt_pow_left₀ hgt hB_pos.le (by decide)
          rw [hB_pow4] at this
          exact not_le_of_gt this (by exact_mod_cast hpow16)
        rw [one_div]
        exact (inv_anti₀ (by positivity) hpow_B).trans (inv_two_pow_four_mul_le_kvScaleAlphaSq hk1)
      have hpair_sum : (1 / B) * Real.sin (u / 2) ^ 2 ≤
          ∑ k ∈ Finset.Icc (kvWindowLow n) (kvWindowHigh n),
            kvScaleAlphaSq k * (1 - Real.cos ((kvScaleStep k : ℝ) * u)) := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun k _ _ ↦
          mul_nonneg (kvScaleAlphaSq_nonneg k)
            (sub_nonneg.mpr (Real.cos_le_one ((kvScaleStep k : ℝ) * u)))
        rw [Finset.sum_pair (by omega)] at hsub
        have hp_ev : kvScaleStep (2 * m) = 2 ^ (2 * m) := kvScaleStep_of_even ⟨m, by ring⟩
        have hp_od : kvScaleStep (2 * m + 1) = 2 ^ (2 * m) + 1 := by
          rw [kvScaleStep_two_mul_add_one, hp_ev]
        have ha1 := halpha_lb (2 * m) (by simp)
        have ha2 := halpha_lb (2 * m + 1) (by simp)
        have hsin := sin_sq_half_le_one_sub_cos_pair (2 ^ (2 * m)) u
        rw [hp_ev, hp_od] at hsub
        have hc1 : 0 ≤ 1 - Real.cos (((2 ^ (2 * m) : ℕ) : ℝ) * u) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        have hc2 : 0 ≤ 1 - Real.cos (((2 ^ (2 * m) + 1 : ℕ) : ℝ) * u) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        calc (1 / B) * Real.sin (u / 2) ^ 2
            ≤ (1 / B) * ((1 - Real.cos (((2 ^ (2 * m) : ℕ) : ℝ) * u)) +
                (1 - Real.cos (((2 ^ (2 * m) + 1 : ℕ) : ℝ) * u))) :=
              mul_le_mul_of_nonneg_left hsin (by positivity)
          _ = (1 / B) * (1 - Real.cos (((2 ^ (2 * m) : ℕ) : ℝ) * u)) +
                (1 / B) * (1 - Real.cos (((2 ^ (2 * m) + 1 : ℕ) : ℝ) * u)) := mul_add _ _ _
          _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right ha1 hc1)
                (mul_le_mul_of_nonneg_right ha2 hc2)).trans hsub
      have habs_u : |u| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hsqn_pos, div_le_iff₀ hsqn_pos]
        exact abs_le.mpr ⟨by linarith [hsI.1], hsI.2⟩
      have hsin_lb : u ^ 2 / Real.pi ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
        have h1 : Real.sin (u / 2) ^ 2 = (1 - Real.cos u) / 2 := by
          have := Real.abs_sin_half u
          have hsq := congr_arg (· ^ 2) this
          rwa [sq_abs, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.cos_le_one u))
            (by norm_num))] at hsq
        have hcos_u : 2 * (u ^ 2 / Real.pi ^ 2) ≤ 1 - Real.cos u := by
          have := Real.cos_le_one_sub_mul_cos_sq habs_u
          have hEq : 2 / Real.pi ^ 2 * u ^ 2 = 2 * (u ^ 2 / Real.pi ^ 2) := by ring
          linarith
        rw [h1]; linarith
      have hu_sq : B ^ 2 / (n : ℝ) ≤ u ^ 2 := by
        dsimp [u]; rw [div_pow, Real.sq_sqrt hn_pos.le]
        exact div_le_div_of_nonneg_right
          (by rw [← sq_abs s]; exact pow_le_pow_left₀ hB_pos.le hsB.le 2) hn_pos.le
      have hexp_lb : B / Real.pi ^ 2 ≤ (n : ℝ) * ((1 / B) * Real.sin (u / 2) ^ 2) := by
        calc B / Real.pi ^ 2
            = (n : ℝ) * ((1 / B) * ((B ^ 2 / (n : ℝ)) / Real.pi ^ 2)) := by
              rw [hB_sq, ← hB_sq]; field_simp [hn_pos.ne', hB_pos.ne', Real.pi_pos.ne']
          _ ≤ (n : ℝ) * ((1 / B) * (u ^ 2 / Real.pi ^ 2)) := by gcongr
          _ ≤ (n : ℝ) * ((1 / B) * Real.sin (u / 2) ^ 2) := by gcongr
      have htot := hexp_lb.trans (mul_le_mul_of_nonneg_left hpair_sum hn_pos.le)
      exact hchar_le.trans (Real.exp_le_exp.mpr (by linarith))
    have hvol_I : volume I < ⊤ := by simp [I, Real.volume_Icc]
    have hvol_S2 : volume S2 < ⊤ := lt_of_le_of_lt (measure_mono fun _ hs ↦ hs.1) hvol_I
    calc ∫ s in S2, g s
        ≤ ∫ _ in S2, C_n := setIntegral_mono_on (hg_int_I.mono_set fun _ hs ↦ hs.1)
          (integrableOn_const (hs := hvol_S2.ne)) hS2_meas hpt2
      _ ≤ ∫ _ in I, C_n := setIntegral_mono_set (integrableOn_const (hs := hvol_I.ne))
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ hs ↦ hs.1)
      _ = (2 * Real.pi * Real.sqrt (n : ℝ)) * C_n := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le
            (by linarith [mul_pos Real.pi_pos hsqn_pos])]
          ring
      _ ≤ ε / 2 := hreg2.le
  calc ∫ s in S, g s
      ≤ ∫ s in S1 ∪ S2, g s :=
        setIntegral_mono_set (hg_int_I.mono_set (Set.union_subset (fun _ hs ↦ hs.1)
          fun _ hs ↦ hs.1)) (ae_of_all _ hg_nn) (Eventually.of_forall hsub_union)
    _ = (∫ s in S1, g s) + ∫ s in S2, g s :=
        setIntegral_union hdisj hS2_meas (hg_int_I.mono_set fun _ hs ↦ hs.1)
          (hg_int_I.mono_set fun _ hs ↦ hs.1)
    _ ≤ ε / 2 + ε / 2 := add_le_add hI1 hI2
    _ = ε := add_halves ε

end MainTheorems

end PaperLib.Dynamics
