module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sinh-Type Window Function, Bessel Fourier Transform, and Exponential Tail Decay

This module develops the real-analytic, $L^1 \cap L^2$, and Fourier-analytic theory of the
compactly supported sinh-type regularization window
$$\varphi_{\beta, m}(x) =
  \begin{cases}
    \dfrac{\sinh\bigl(\beta\sqrt{1 - (x / m)^2}\bigr)}{\sinh\beta}, & |x| \le m, \\[6pt]
    0, & |x| > m,
  \end{cases}$$
introduced by Potts and Tasche and analyzed by Kircheis, Potts, and Tasche for nonequispaced fast
Fourier transforms and regularized Shannon and Lagrange sampling series:

1. **Spatial profile and regularity (`Real.sinhWindow`)**: peak value $\varphi_{\beta, m}(0) = 1$,
   evenness, vanishing on $|x| \ge m$, bounds $0 \le \varphi_{\beta, m}(x) \le 1$ (strictly $< 1$
   for $x \ne 0$), global continuity on $\mathbb{R}$, compact support in $[-m, m]$, and membership
   in $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$.
2. **Exact Bessel Fourier transform (`MeasureTheory.bochnerFourier_sinhWindow_eq`)**: for
   $0 < \beta$, $0 < m$, and $\beta < m |w|$, the unitary angular-frequency Bochner–Fourier
   transform evaluates in closed form via $J_1$:
   $$(\mathcal{F}_B \varphi_{\beta, m})(w) =
     \frac{m \sqrt{\pi}}{\sqrt{2}\,\sinh\beta} \cdot
     \frac{J_1\bigl(\beta\sqrt{(m w / \beta)^2 - 1}\bigr)}{\sqrt{(m w / \beta)^2 - 1}}.$$
3. **Spectral $L^1$ integrability, Fourier inversion, and uniform exponential tail decay**:
   tail integrability on $(\beta / m, \infty)$ and $(-\infty, -\beta / m)$, global spectral
   integrability $\mathcal{F}_B \varphi_{\beta, m} \in L^1(\mathbb{R})$ and pointwise Fourier
   inversion for $\beta \ge 1$, uniform $O(\beta e^{-\beta})$ spectral tail $L^1$ bounds
   (`MeasureTheory.exists_integral_norm_bochnerFourier_sinhWindow_tail_le`), non-band-limitedness
   at every bandwidth $\sigma \in \mathbb{R}$, and concrete evaluation/sharpness witnesses.

## Main declarations

* `Real.sinhWindow`, `Real.sinhWindow_def`, `Real.sinhWindow_apply`, `Real.sinhWindow_of_le`,
  `Real.sinhWindow_zero`, `Real.sinhWindow_neg`, `Real.even_sinhWindow`,
  `Real.sinhWindow_eq_zero_of_lt`, `Real.sinhWindow_eq_zero_of_abs_eq`,
  `Real.sinhWindow_nonneg`, `Real.sinhWindow_lt_one_of_ne_zero`, `Real.sinhWindow_le_one`,
  `Real.abs_sinhWindow_le_one`.
* `Real.continuous_sinhWindow`, `Real.hasCompactSupport_sinhWindow`,
  `Real.integrable_sinhWindow`, `Real.memLp_two_sinhWindow`.
* `MeasureTheory.bochnerFourier_sinhWindow_neg`,
  `MeasureTheory.continuous_bochnerFourier_sinhWindow`,
  `MeasureTheory.bochnerFourier_sinhWindow_eq`.
* `MeasureTheory.integrableOn_bochnerFourier_sinhWindow_Ioi`,
  `MeasureTheory.integrableOn_bochnerFourier_sinhWindow_Iio`,
  `MeasureTheory.integrable_bochnerFourier_sinhWindow`,
  `MeasureTheory.bochnerFourierInv_bochnerFourier_sinhWindow`,
  `MeasureTheory.exists_integral_norm_bochnerFourier_sinhWindow_tail_le`.
* `MeasureTheory.not_isBandLimited_sinhWindow`, `MeasureTheory.not_isRealBandLimited_sinhWindow`,
  `Real.sinhWindow_one_one_zero`, `Real.sinhWindow_one_one_one`, `Real.sinhWindow_zero_one_zero`,
  `MeasureTheory.integrable_bochnerFourier_sinhWindow_one_one`.

## References

* Haixin Jiang, Xinyu Chen, Liang Chen, *Sinh regularized Lagrangian nonuniform sampling
  series*, arXiv:2601.17685 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real FourierTransform InnerProductSpace

namespace Real

/-! ### Spatial profile, bounds, continuity, and $L^1 \cap L^2$ regularity -/

/-- The compactly supported sinh-type window function of shape parameter `β` and half-width `m`,
equal to `sinh (β * √(1 - (x / m) ^ 2)) / sinh β` on `|x| ≤ m` and `0` outside `[-m, m]`. -/
def sinhWindow (β m x : ℝ) : ℝ :=
  if |x| ≤ m then Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β else 0

/-- Definitional unfolding of `Real.sinhWindow`. -/
theorem sinhWindow_def (β m x : ℝ) :
    sinhWindow β m x =
      if |x| ≤ m then Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β else 0 := by
  unfold sinhWindow; rfl

/-- Pointwise evaluation formula for `Real.sinhWindow`. -/
theorem sinhWindow_apply (β m x : ℝ) :
    sinhWindow β m x =
      if |x| ≤ m then Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β else 0 := by
  unfold sinhWindow; rfl

/-- Evaluation of `Real.sinhWindow` inside the support interval `|x| ≤ m`. -/
theorem sinhWindow_of_le {β m x : ℝ} (hx : |x| ≤ m) :
    sinhWindow β m x = Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β := by
  rw [sinhWindow_def, ite_eq_left hx]

/-- Peak normalization `sinhWindow β m 0 = 1` for `0 < β` and `0 < m`. -/
@[simp, grind =]
theorem sinhWindow_zero {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) : sinhWindow β m 0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ m := by rw [abs_zero]; exact hm.le
  rw [sinhWindow_of_le h0, zero_div, zero_pow two_ne_zero, sub_zero, sqrt_one, mul_one,
    div_self (sinh_pos_iff.mpr hβ).ne']

/-- Symmetry `sinhWindow β m (-x) = sinhWindow β m x`. -/
@[simp]
theorem sinhWindow_neg (β m x : ℝ) : sinhWindow β m (-x) = sinhWindow β m x := by
  simp only [sinhWindow_def, abs_neg, neg_div, neg_sq]

/-- `Real.sinhWindow β m` is an even function on `ℝ`. -/
theorem even_sinhWindow (β m : ℝ) : Function.Even (sinhWindow β m) :=
  fun x ↦ sinhWindow_neg β m x

/-- `Real.sinhWindow β m` vanishes strictly outside `[-m, m]`. -/
theorem sinhWindow_eq_zero_of_lt {β m x : ℝ} (hx : m < |x|) : sinhWindow β m x = 0 := by
  rw [sinhWindow_def, ite_eq_right (not_le_of_gt hx)]

/-- At the boundary points `|x| = m` (`m ≠ 0`), `Real.sinhWindow β m x = 0`. -/
theorem sinhWindow_eq_zero_of_abs_eq {β m x : ℝ} (hm : m ≠ 0) (hx : |x| = m) :
    sinhWindow β m x = 0 := by
  have hsq : (x / m) ^ 2 = 1 := by
    rw [div_pow, ← sq_abs, hx, div_self (pow_ne_zero 2 hm)]
  rw [sinhWindow_of_le hx.le, hsq, sub_self, sqrt_zero, mul_zero, sinh_zero, zero_div]

/-- Nonnegativity `0 ≤ sinhWindow β m x` for `0 ≤ β` and `0 ≤ m`. -/
theorem sinhWindow_nonneg {β m : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (x : ℝ) :
    0 ≤ sinhWindow β m x := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · by_cases hx : |x| ≤ 0
    · rw [sinhWindow_of_le hx]
      exact div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hβ (sqrt_nonneg _)))
        (sinh_nonneg_iff.mpr hβ)
    · rw [sinhWindow_eq_zero_of_lt (not_le.mp hx)]
  · by_cases hx : |x| ≤ m
    · have hdiv : |x / m| ≤ 1 := by
        rw [abs_div, abs_of_pos hm_pos]; exact (div_le_one hm_pos).mpr hx
      have hrad : 0 ≤ 1 - (x / m) ^ 2 := by
        rw [sub_nonneg, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hdiv
      have hpos_rad : 0 ≤ sqrt (1 - (x / m) ^ 2) := sqrt_zero ▸ sqrt_le_sqrt hrad
      rw [sinhWindow_of_le hx]
      exact div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hβ hpos_rad)) (sinh_nonneg_iff.mpr hβ)
    · rw [sinhWindow_eq_zero_of_lt (not_le.mp hx)]

/-- Strict upper bound `sinhWindow β m x < 1` away from `0` (`x ≠ 0`) when `0 < β` and `0 < m`. -/
theorem sinhWindow_lt_one_of_ne_zero {β m x : ℝ} (hβ : 0 < β) (hm : 0 < m) (hx : x ≠ 0) :
    sinhWindow β m x < 1 := by
  by_cases hle : |x| ≤ m
  · have hq_pos : 0 < (x / m) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hx hm.ne')
    have hsqrt_lt : sqrt (1 - (x / m) ^ 2) < 1 := by
      rcases lt_or_ge (1 - (x / m) ^ 2) 0 with hneg | hnn
      · rw [sqrt_eq_zero_of_nonpos hneg.le]; exact zero_lt_one
      · exact (sqrt_lt_sqrt hnn (by linarith)).trans_eq sqrt_one
    rw [sinhWindow_of_le hle, div_lt_one (sinh_pos_iff.mpr hβ)]
    exact sinh_lt_sinh.mpr (by nlinarith)
  · rw [sinhWindow_eq_zero_of_lt (not_le.mp hle)]; exact zero_lt_one

/-- Global upper bound `sinhWindow β m x ≤ 1` for `0 < β` and `0 < m`. -/
theorem sinhWindow_le_one {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (x : ℝ) : sinhWindow β m x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (sinhWindow_zero hβ hm).le
  · exact (sinhWindow_lt_one_of_ne_zero hβ hm hx).le

/-- Uniform modulus bound `|sinhWindow β m x| ≤ 1` for `0 < β` and `0 < m`. -/
theorem abs_sinhWindow_le_one {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (x : ℝ) :
    |sinhWindow β m x| ≤ 1 := by
  rw [abs_of_nonneg (sinhWindow_nonneg hβ.le hm.le x)]; exact sinhWindow_le_one hβ hm x

/-- `Real.sinhWindow β m` is continuous on all of `ℝ` whenever `0 < m`. -/
@[fun_prop]
theorem continuous_sinhWindow (β : ℝ) {m : ℝ} (hm : 0 < m) : Continuous (sinhWindow β m) := by
  rw [funext (sinhWindow_def β m)]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const ?_
  intro x hx; have hsq : (x / m) ^ 2 = 1 := by
    rw [div_pow, ← sq_abs, hx, div_self (pow_ne_zero 2 hm.ne')]
  rw [hsq, sub_self, sqrt_zero, mul_zero, sinh_zero, zero_div]

/-- `Real.sinhWindow β m` has compact support whenever `0 ≤ m`. -/
theorem hasCompactSupport_sinhWindow (β : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    HasCompactSupport (sinhWindow β m) := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · exact HasCompactSupport.intro isCompact_singleton fun x hx ↦
      sinhWindow_eq_zero_of_lt (abs_pos.mpr (by simpa using hx))
  · refine HasCompactSupport.intro (isCompact_Icc (a := -m) (b := m)) fun x hx ↦ ?_
    have hnot : ¬ |x| < m := fun hlt ↦ hx ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
    rcases (not_lt.mp hnot).eq_or_lt with heq | hgt
    · exact sinhWindow_eq_zero_of_abs_eq hm_pos.ne' heq.symm
    · exact sinhWindow_eq_zero_of_lt hgt

/-- `Real.sinhWindow β m` is integrable on `ℝ` with respect to Lebesgue measure for `0 < m`. -/
theorem integrable_sinhWindow (β : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (sinhWindow β m) volume :=
  (continuous_sinhWindow β hm).integrable_of_hasCompactSupport
    (hasCompactSupport_sinhWindow β hm.le)

/-- `Real.sinhWindow β m` belongs to `L²(ℝ)` (`MemLp (sinhWindow β m) 2 volume`) for `0 < m`. -/
theorem memLp_two_sinhWindow (β : ℝ) {m : ℝ} (hm : 0 < m) :
    MemLp (sinhWindow β m) 2 volume :=
  (continuous_sinhWindow β hm).memLp_of_hasCompactSupport
    (hasCompactSupport_sinhWindow β hm.le)

/-! ### Concrete spatial evaluation and boundary sharpness witnesses -/

/-- Positive evaluation witness: `sinhWindow 1 1 0 = 1`. -/
theorem sinhWindow_one_one_zero : sinhWindow 1 1 0 = 1 :=
  sinhWindow_zero zero_lt_one zero_lt_one

/-- Boundary vanishing witness: `sinhWindow 1 1 1 = 0`. -/
theorem sinhWindow_one_one_one : sinhWindow 1 1 1 = 0 :=
  sinhWindow_eq_zero_of_abs_eq one_ne_zero abs_one

/-- Sharpness witness for `0 < β` in `sinhWindow_zero`: `sinhWindow 0 1 0 = 0` since
`sinh 0 = 0`. -/
theorem sinhWindow_zero_one_zero : sinhWindow 0 1 0 = 0 := by
  rw [sinhWindow_of_le (by norm_num), sinh_zero, div_zero]

end Real

namespace MeasureTheory

/-! ### Bessel Fourier transform identity for `Real.sinhWindow` -/

/-- Evenness of the Bochner–Fourier transform of `Real.sinhWindow β m`. -/
theorem bochnerFourier_sinhWindow_neg (β m w : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) (-w) =
      bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w := by
  rw [bochnerFourier_def, bochnerFourier_def]; congr 1; rw [← integral_neg_eq_self]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [Real.sinhWindow_neg, inner_neg_left, inner_neg_right, neg_neg])

/-- Continuity of `w ↦ bochnerFourier (fun x ↦ (Real.sinhWindow β m x : ℂ)) w` on `ℝ` (`0 < m`). -/
@[fun_prop]
theorem continuous_bochnerFourier_sinhWindow (β : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w) := by
  have hint : Integrable (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) volume :=
    (Real.integrable_sinhWindow β hm).ofReal
  rw [funext (bochnerFourier_eq_smul_fourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)))]
  exact (continuous_const_smul ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)).comp
    (hint.continuous_fourier.comp (continuous_const_smul (2 * Real.pi)⁻¹))

private lemma sqrt_pi_mul_gamma_add_three_halves_div_odd_factorial (k : ℕ) :
    Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 2) / ((2 * k + 1)! : ℝ) =
      Real.pi / (2 ^ (2 * k + 1) * (k ! : ℝ)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
      Nat.factorial_zero, mul_one]
    rw [← mul_assoc, mul_comm (Real.sqrt Real.pi) (1 / 2), mul_assoc,
      Real.mul_self_sqrt Real.pi_pos.le]
    ring
  | succ k ih =>
    have hgam : Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2) =
        ((2 * (k : ℝ) + 3) / 2) * Real.Gamma ((k : ℝ) + 3 / 2) := by
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
      ring
    have hfac : ((2 * (k + 1) + 1)! : ℝ) =
        (2 * (k : ℝ) + 3) * (2 * ((k : ℝ) + 1)) * ((2 * k + 1)! : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hfac_k : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hp : (2 : ℝ) ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]; norm_num
    have h1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((2 * k + 1)! : ℝ) ≠ 0 := by positivity
    have h4 : (k ! : ℝ) ≠ 0 := by positivity
    rw [hgam, hfac, hfac_k, hp]
    calc Real.sqrt Real.pi * ((2 * (k : ℝ) + 3) / 2 * Real.Gamma ((k : ℝ) + 3 / 2)) /
            ((2 * (k : ℝ) + 3) * (2 * ((k : ℝ) + 1)) * ((2 * k + 1)! : ℝ))
        = (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 2) / ((2 * k + 1)! : ℝ)) /
            (4 * ((k : ℝ) + 1)) := by field_simp [h1, h2, h3]; ring
      _ = (Real.pi / (2 ^ (2 * k + 1) * (k ! : ℝ))) / (4 * ((k : ℝ) + 1)) := by rw [ih]
      _ = Real.pi / (4 * 2 ^ (2 * k + 1) * (((k : ℝ) + 1) * (k ! : ℝ))) := by
          field_simp [h2, h4]

private lemma bessel_binomial_series_eq {β a : ℝ} (hβ : 0 < β) (ha : β < a) :
    ∑' k : ℕ, Real.pi * β * (β ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ (k + 1))) *
        Real.besselJ ((k + 1 : ℕ) : ℝ) a =
      Real.pi * β / Real.sqrt (a ^ 2 - β ^ 2) * Real.besselJ 1 (Real.sqrt (a ^ 2 - β ^ 2)) := by
  have ha_pos : 0 < a := hβ.trans ha
  have hdiff_pos : 0 < a ^ 2 - β ^ 2 := by nlinarith
  set s := Real.sqrt (a ^ 2 - β ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hs_sq : s ^ 2 = a ^ 2 - β ^ 2 := Real.sq_sqrt hdiff_pos.le
  let G : ℕ → ℕ → ℝ := fun n k ↦
    if k ≤ n then
      Real.pi * β * ((-1 : ℝ) ^ (n - k) * β ^ (2 * k) * a ^ (2 * (n - k))) /
        (2 ^ (2 * n + 1) * (k ! : ℝ) * ((n - k)! : ℝ) * ((n + 1)! : ℝ))
    else 0
  have hG_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖G p.1 p.2‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
      have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      dsimp only [G]; rw [ite_eq_right hgt, norm_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (((Real.summable_pow_div_factorial ((β ^ 2 + a ^ 2) / 4))).mul_left (Real.pi * β / 2))
      rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
        have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        dsimp only [G]; rw [ite_eq_right hgt, norm_zero]]
      have hbinom : ∑ k ∈ Finset.range (n + 1), ‖G n k‖ =
          Real.pi * β * (β ^ 2 + a ^ 2) ^ n / (2 ^ (2 * n + 1) * (n ! : ℝ) * ((n + 1)! : ℝ)) := by
        rw [add_pow, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [G]; rw [ite_eq_left hkn]
        simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos Real.pi_pos, abs_of_pos hβ, abs_of_pos ha_pos,
          abs_of_pos (by positivity : (0 : ℝ) < 2), Nat.abs_cast]
        rw [Nat.cast_choose ℝ hkn, pow_mul β 2 k, pow_mul a 2 (n - k)]
        field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : ((n - k)! : ℝ) ≠ 0),
          (by positivity : (n ! : ℝ) ≠ 0), (by positivity : ((n + 1)! : ℝ) ≠ 0)]
      rw [hbinom]
      have hfac1 : (1 : ℝ) ≤ ((n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
      have hpow4 : (2 : ℝ) ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', pow_mul]; norm_num
      calc Real.pi * β * (β ^ 2 + a ^ 2) ^ n / (2 ^ (2 * n + 1) * (n ! : ℝ) * ((n + 1)! : ℝ))
          ≤ Real.pi * β * (β ^ 2 + a ^ 2) ^ n / (2 ^ (2 * n + 1) * (n ! : ℝ) * 1) := by gcongr
        _ = Real.pi * β / 2 * (((β ^ 2 + a ^ 2) / 4) ^ n / (n ! : ℝ)) := by
            rw [hpow4, div_pow]; ring
  have hG_uncurry : Summable (Function.uncurry G) := hG_norm_sum.of_norm
  have hG_row (n : ℕ) : Summable (G n) :=
    (hG_norm_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)).of_norm
  have hG_col (k : ℕ) : Summable (fun n ↦ G n k) :=
    (hG_norm_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)).of_norm
  have hrow_eq (n : ℕ) : ∑' k, G n k =
      (Real.pi * β / s) *
        ((-1 : ℝ) ^ n * (s / 2) ^ (2 * n + 1) / ((n ! : ℝ) * ((n + 1)! : ℝ))) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      dsimp only [G]; rw [ite_eq_right hgt]]
    have hbinom : ∑ k ∈ Finset.range (n + 1), G n k =
        Real.pi * β * (β ^ 2 - a ^ 2) ^ n / (2 ^ (2 * n + 1) * (n ! : ℝ) * ((n + 1)! : ℝ)) := by
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [G]
      rw [ite_eq_left hkn, Nat.cast_choose ℝ hkn, show -(a ^ 2) = (-1 : ℝ) * a ^ 2 by ring,
        mul_pow (-1 : ℝ), ← pow_mul β 2 k, ← pow_mul a 2 (n - k)]
      field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : ((n - k)! : ℝ) ≠ 0),
        (by positivity : (n ! : ℝ) ≠ 0), (by positivity : ((n + 1)! : ℝ) ≠ 0)]
    rw [hbinom, show β ^ 2 - a ^ 2 = (-1 : ℝ) * s ^ 2 by linarith [hs_sq], mul_pow,
      ← pow_mul s 2 n, div_pow s 2 (2 * n + 1), pow_succ s (2 * n)]
    field_simp [hs_pos.ne', (by positivity : (n ! : ℝ) ≠ 0), (by positivity : ((n + 1)! : ℝ) ≠ 0)]
  have hcol_eq (k : ℕ) : ∑' n, G n k =
      Real.pi * β * (β ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ (k + 1))) *
        Real.besselJ ((k + 1 : ℕ) : ℝ) a := by
    rw [← (hG_col k).sum_add_tsum_nat_add k]
    have hpref : ∑ n ∈ Finset.range k, G n k = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        dsimp only [G]; exact ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))
    rw [hpref, zero_add, ← ((Real.hasSum_besselJ_natCast (k + 1) a).mul_left
      (Real.pi * β * (β ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ (k + 1))))).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [G]
    rw [ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel, div_pow a 2,
      show 2 * m + (k + 1) = (2 * m) + (k + 1) by omega, pow_add a (2 * m) (k + 1),
      show 2 * (m + k) + 1 = k + (2 * m + (k + 1)) by omega, pow_add (2 : ℝ) k,
      show m + k + 1 = m + (k + 1) by omega]
    field_simp [(by positivity : (k ! : ℝ) ≠ 0), (by positivity : (m ! : ℝ) ≠ 0),
      (by positivity : ((m + (k + 1))! : ℝ) ≠ 0), pow_ne_zero (k + 1) ha_pos.ne']
  simp_rw [← hcol_eq]
  rw [hG_uncurry.tsum_comm' hG_row hG_col]; simp_rw [hrow_eq]
  exact (((Real.hasSum_besselJ_natCast 1 s).mul_left (Real.pi * β / s)).tsum_eq).trans (by simp)

private lemma integral_sinh_sqrt_mul_cos_eq_besselJ_one {β a : ℝ} (hβ : 0 < β) (ha : β < a) :
    ∫ t in (-1 : ℝ)..1, Real.sinh (β * Real.sqrt (1 - t ^ 2)) * Real.cos (a * t) =
      Real.pi * β / Real.sqrt (a ^ 2 - β ^ 2) * Real.besselJ 1 (Real.sqrt (a ^ 2 - β ^ 2)) := by
  have ha_pos : 0 < a := hβ.trans ha
  let F : ℕ → ℝ → ℝ := fun k t ↦
    (β ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) *
      ((1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) * Real.cos (a * t))
  have hpow_eq {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
      (β * Real.sqrt (1 - t ^ 2)) ^ (2 * k + 1) =
        β ^ (2 * k + 1) * (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) := by
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hexp_pos : 0 < (k : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsqrt_pow : Real.sqrt (1 - t ^ 2) ^ (2 * k + 1) =
        (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt h1t, Real.sqrt_eq_rpow]
      rcases h1t.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), mul_zero, Real.zero_rpow hexp_pos.ne']
      · rw [← Real.rpow_natCast (1 - t ^ 2) k, ← Real.rpow_add hpos,
          show (k : ℝ) + 1 / 2 = (k : ℝ) + 1 - 1 / 2 by ring]
    rw [mul_pow, hsqrt_pow]
  have hdom : HasSum (fun k : ℕ ↦ ∫ t in (-1 : ℝ)..1, F k t)
      (∫ t in (-1 : ℝ)..1, Real.sinh (β * Real.sqrt (1 - t ^ 2)) * Real.cos (a * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ β ^ (2 * k + 1) / ((2 * k + 1)! : ℝ))
      (fun k ↦ ?_) (fun k ↦ ae_of_all _ fun t ht ↦ ?_)
      (ae_of_all _ fun _ _ ↦ (Real.hasSum_sinh β).summable)
      intervalIntegrable_const (ae_of_all _ fun t ht ↦ ?_)
    · have hexp_nn : 0 ≤ (k : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (continuous_const.mul (((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2).rpow_const
        fun _ ↦ Or.inr hexp_nn).mul (by fun_prop))).aestronglyMeasurable
    · have ht' : t ∈ Icc (-1 : ℝ) 1 :=
        uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
      have h1t0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have h1t1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      have hexp_nn : 0 ≤ (k : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow_le : (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) ≤ 1 := Real.rpow_le_one h1t0 h1t1 hexp_nn
      have hrpow_nn : 0 ≤ (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) := Real.rpow_nonneg h1t0 _
      have hprod_le : (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) * |Real.cos (a * t)| ≤ 1 :=
        (mul_le_of_le_one_right hrpow_nn (Real.abs_cos_le_one _)).trans hrpow_le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hrpow_nn]
      exact mul_le_of_le_one_right (by positivity) hprod_le
    · have ht' : t ∈ Icc (-1 : ℝ) 1 :=
        uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
      refine ((Real.hasSum_sinh (β * Real.sqrt (1 - t ^ 2))).mul_right
        (Real.cos (a * t))).congr_fun fun k ↦ ?_
      dsimp only [F]; rw [hpow_eq ht' k]; ring
  have hterm (k : ℕ) : ∫ t in (-1 : ℝ)..1, F k t =
      Real.pi * β * (β ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ (k + 1))) *
        Real.besselJ ((k + 1 : ℕ) : ℝ) a := by
    have hpois := Real.besselJ_eq_poisson_integral (ν := ((k + 1 : ℕ) : ℝ)) (x := a)
      (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) ha_pos
    rw [Nat.cast_add, Nat.cast_one] at hpois
    set Ik := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((k : ℝ) + 1 - 1 / 2) * Real.cos (a * t)
    have hfac := sqrt_pi_mul_gamma_add_three_halves_div_odd_factorial k
    have hint : ∫ t in (-1 : ℝ)..1, F k t = (β ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * Ik :=
      intervalIntegral.integral_const_mul _ _
    have hpow_a : (a / 2) ^ ((k : ℝ) + 1) = a ^ (k + 1) / 2 ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow]
    have ha_ne : a ^ (k + 1) ≠ 0 := pow_ne_zero _ ha_pos.ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hgam_ne : Real.Gamma ((k : ℝ) + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hpow_a, show (k : ℝ) + 1 + 1 / 2 = (k : ℝ) + 3 / 2 by ring] at hpois
    have hpois_int : Ik =
        Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 2) * 2 ^ (k + 1) / a ^ (k + 1) *
          Real.besselJ ((k : ℝ) + 1) a := by
      field_simp [ha_ne, hpi_ne, hgam_ne] at hpois ⊢; linarith
    rw [hint, hpois_int, Nat.cast_add, Nat.cast_one]
    have h2 : (2 : ℝ) ^ (2 * k + 1) = 2 ^ k * 2 ^ (k + 1) := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
    calc β ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) *
            (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 2) * 2 ^ (k + 1) / a ^ (k + 1) *
              Real.besselJ ((k : ℝ) + 1) a)
        = (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 3 / 2) / ((2 * k + 1)! : ℝ)) *
            (β ^ (2 * k + 1) * 2 ^ (k + 1) / a ^ (k + 1)) * Real.besselJ ((k : ℝ) + 1) a := by ring
      _ = (Real.pi / (2 ^ (2 * k + 1) * (k ! : ℝ))) *
            (β ^ (2 * k + 1) * 2 ^ (k + 1) / a ^ (k + 1)) * Real.besselJ ((k : ℝ) + 1) a := by
            rw [hfac]
      _ = Real.pi * β * (β ^ (2 * k) / (2 ^ k * (k ! : ℝ) * a ^ (k + 1))) *
            Real.besselJ ((k : ℝ) + 1) a := by
            rw [h2, pow_succ β (2 * k)]; field_simp [ha_ne, (by positivity : (k ! : ℝ) ≠ 0)]
  rw [← hdom.tsum_eq]; simp_rw [hterm]
  exact bessel_binomial_series_eq hβ ha

/-- **Kircheis–Potts–Tasche Bessel Fourier transform identity**: for `0 < β`, `0 < m`, and
`β < m * |w|`, the unitary angular-frequency Bochner–Fourier transform of `Real.sinhWindow β m`
is given by
`(m * √π / (√2 * sinh β)) * J_1(β * √((m * w / β)^2 - 1)) / √((m * w / β)^2 - 1)`. -/
theorem bochnerFourier_sinhWindow_eq {β m w : ℝ} (hβ : 0 < β) (hm : 0 < m) (hw : β < m * |w|) :
    bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w =
      (((m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
        (Real.besselJ 1 (β * Real.sqrt ((m * w / β) ^ 2 - 1)) /
          Real.sqrt ((m * w / β) ^ 2 - 1)) : ℝ) : ℂ) := by
  rw [bochnerFourier_def, Module.finrank_self ℝ]
  -- Reduce the integral on `ℝ` to `[-m, m]` using indicator support.
  have hsupp : (fun x : ℝ ↦ Complex.exp (-(⟪x, w⟫_ℝ : ℂ) * Complex.I) •
      (Real.sinhWindow β m x : ℂ)) =
      (Icc (-m) m).indicator fun x : ℝ ↦
        Complex.exp (-((w * x : ℝ) : ℂ) * Complex.I) *
          ((Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β : ℝ) : ℂ) := by
    ext x
    by_cases hx : x ∈ Icc (-m) m
    · rw [indicator_of_mem hx, Real.sinhWindow_of_le (abs_le.mpr hx), RCLike.inner_apply,
        conj_trivial, smul_eq_mul]
    · have habs : m < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
      rw [indicator_of_notMem hx, Real.sinhWindow_eq_zero_of_lt habs, Complex.ofReal_zero,
        smul_zero]
  rw [hsupp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  -- Split Euler's exponential into even cosine part and odd sine part on `[-m, m]`.
  let gEven : ℝ → ℝ := fun x ↦
    Real.cos (w * x) * (Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β)
  let gOdd : ℝ → ℝ := fun x ↦
    Real.sin (w * x) * (Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β)
  have hgEven_cont : Continuous gEven := by fun_prop
  have hgOdd_cont : Continuous gOdd := by fun_prop
  have heuler : ∀ x : ℝ,
      Complex.exp (-((w * x : ℝ) : ℂ) * Complex.I) *
        ((Real.sinh (β * Real.sqrt (1 - (x / m) ^ 2)) / Real.sinh β : ℝ) : ℂ) =
      (gEven x : ℂ) - Complex.I * (gOdd x : ℂ) := fun x ↦ by
    rw [show -((w * x : ℝ) : ℂ) * Complex.I = ((-(w * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    dsimp only [gEven, gOdd]
    push_cast; ring
  simp_rw [heuler]
  have hiEven : IntervalIntegrable (fun x ↦ (gEven x : ℂ)) volume (-m) m :=
    (Complex.continuous_ofReal.comp hgEven_cont).intervalIntegrable (-m) m
  have hiOdd : IntervalIntegrable (fun x ↦ (gOdd x : ℂ)) volume (-m) m :=
    (Complex.continuous_ofReal.comp hgOdd_cont).intervalIntegrable (-m) m
  rw [intervalIntegral.integral_sub hiEven (hiOdd.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hodd_zero : ∫ x in (-m)..m, gOdd x = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -m) (b := m) gOdd
    rw [neg_neg] at hcomp
    have hneg : ∀ x : ℝ, gOdd (-x) = -gOdd x := fun x ↦ by
      dsimp only [gOdd]; rw [mul_neg, Real.sin_neg, neg_div, neg_sq, neg_mul]
    simp_rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  rw [hodd_zero, Complex.ofReal_zero, mul_zero, sub_zero]
  -- Rescale `x = m * t` on `[-1, 1]` and match `cos (w * (m * t)) = cos ((m * |w|) * t)`.
  have hscale : ∫ x in (-m)..m, gEven x =
      (m / Real.sinh β) *
        ∫ t in (-1 : ℝ)..1, Real.sinh (β * Real.sqrt (1 - t ^ 2)) * Real.cos ((m * |w|) * t) := by
    have hc := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) gEven hm.ne'
    rw [mul_neg, mul_one, smul_eq_mul] at hc
    have hinv_eq : ∫ x in (-m)..m, gEven x = m * ∫ t in (-1 : ℝ)..1, gEven (m * t) := by
      field_simp [hm.ne'] at hc ⊢; linarith
    have hpt : ∀ t : ℝ, gEven (m * t) =
        (Real.sinh β)⁻¹ * (Real.sinh (β * Real.sqrt (1 - t ^ 2)) * Real.cos (m * |w| * t)) :=
      fun t ↦ by
        dsimp only [gEven]
        have hdiv : m * t / m = t := mul_div_cancel_left₀ t hm.ne'
        have hcos : Real.cos (w * (m * t)) = Real.cos (m * |w| * t) := by
          rcases le_or_gt 0 w with hw0 | hw0
          · rw [abs_of_nonneg hw0]; ring_nf
          · rw [abs_of_neg hw0, show m * -w * t = -(w * (m * t)) by ring, Real.cos_neg]
        rw [hdiv, hcos]; ring
    simp_rw [hinv_eq, hpt, intervalIntegral.integral_const_mul]
    ring
  rw [hscale, integral_sinh_sqrt_mul_cos_eq_besselJ_one hβ hw, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 1
  -- Match `√((m * w / β)^2 - 1)` with `√((m * |w|)^2 - β^2) / β`.
  have hv_sq : (m * w / β) ^ 2 - 1 = ((m * |w|) ^ 2 - β ^ 2) / β ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_abs]
    field_simp [hβ.ne']
  have hrad_pos : 0 < (m * |w|) ^ 2 - β ^ 2 := by nlinarith
  set s := Real.sqrt ((m * |w|) ^ 2 - β ^ 2)
  have hv_sqrt : Real.sqrt ((m * w / β) ^ 2 - 1) = s / β := by
    rw [hv_sq, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hβ.le]
  have harg : β * Real.sqrt ((m * w / β) ^ 2 - 1) = s := by
    rw [hv_sqrt, mul_div_cancel₀ _ hβ.ne']
  have h2pi : (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = 1 / (Real.sqrt 2 * Real.sqrt Real.pi) := by
    rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), one_div]
  rw [harg, hv_sqrt, h2pi]
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsh_ne : Real.sinh β ≠ 0 := (Real.sinh_pos_iff.mpr hβ).ne'
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hβ.ne', hs_ne, hpi_ne, h2_ne, hsh_ne]
  linear_combination -Real.besselJ 1 s * hpi_sq

/-! ### Spectral tail integrability, global $L^1$ integrability, and exponential tail decay -/

private lemma integrableOn_and_integral_reduced_tail {C_H : ℝ} (hCH_nn : 0 ≤ C_H)
    (hCH : ∀ x : ℝ, 1 ≤ x → |Real.besselJ 1 x| ≤ C_H * x ^ (-(1 / 2 : ℝ)))
    {β : ℝ} (hβ : 1 ≤ β) :
    let K : ℝ → ℝ := fun v ↦
      |Real.besselJ 1 (β * Real.sqrt (v ^ 2 - 1))| / Real.sqrt (v ^ 2 - 1)
    IntegrableOn K (Ioi 1) ∧ ∫ v in Ioi 1, K v ≤ 1 / 4 + 2 * C_H := by
  intro K
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  set v0 := Real.sqrt (1 + (β ^ 2)⁻¹)
  have hv0_sq : v0 ^ 2 = 1 + (β ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
  have hv0_gt_one : 1 < v0 := by
    have hlt : (1 : ℝ) ^ 2 < v0 ^ 2 := by
      rw [hv0_sq]; linarith [inv_pos.mpr (pow_pos hβ_pos 2)]
    nlinarith [Real.sqrt_nonneg (1 + (β ^ 2)⁻¹)]
  have hsub_cont : Continuous (fun v : ℝ ↦ v ^ 2 - 1) :=
    (continuous_pow 2).sub continuous_const
  have hJ1_cont : Continuous (Real.besselJ 1) := by
    simpa using Real.continuous_besselJ_natCast 1
  have hK_cont : ContinuousOn K (Ioi 1) := by
    refine ContinuousOn.div ?_ ?_ fun v (hv : 1 < v) ↦
      (Real.sqrt_pos.mpr (by nlinarith)).ne'
    · exact (continuous_abs.comp (hJ1_cont.comp
        ((continuous_const_smul β).comp (Real.continuous_sqrt.comp hsub_cont)))).continuousOn
    · exact (Real.continuous_sqrt.comp hsub_cont).continuousOn
  -- Near-threshold region `(1, v0]`: `K v ≤ β / 2` via `Real.abs_besselJ_le_div_Gamma`.
  have hnear_le : ∀ v ∈ Ioc 1 v0, K v ≤ β / 2 := fun v hv ↦ by
    have hrad : 0 < Real.sqrt (v ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hv.1])
    have hx_pos : 0 < β * Real.sqrt (v ^ 2 - 1) := mul_pos hβ_pos hrad
    have hgam := Real.abs_besselJ_le_div_Gamma (ν := 1) (by norm_num) hx_pos
    rw [Real.rpow_one, show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, div_one] at hgam
    dsimp only [K]
    calc |Real.besselJ 1 (β * Real.sqrt (v ^ 2 - 1))| / Real.sqrt (v ^ 2 - 1)
        ≤ (β * Real.sqrt (v ^ 2 - 1) / 2) / Real.sqrt (v ^ 2 - 1) :=
          div_le_div_of_nonneg_right hgam hrad.le
      _ = β / 2 := by field_simp [hrad.ne']
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ β / 2) (Ioc 1 v0) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hnear_int : IntegrableOn K (Ioc 1 v0) := by
    refine hconst_int.mono'
      (hK_cont.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    exact hnear_le v hv
  have hnear_val : ∫ v in Ioc 1 v0, K v ≤ 1 / 4 := by
    have hv0_sub : v0 - 1 ≤ 1 / (2 * β ^ 2) := by
      have hsq : v0 ^ 2 ≤ (1 + 1 / (2 * β ^ 2)) ^ 2 := by
        rw [hv0_sq]
        have : 0 ≤ (1 / (2 * β ^ 2)) ^ 2 := sq_nonneg _
        linarith [show (1 + 1 / (2 * β ^ 2)) ^ 2 =
          1 + (β ^ 2)⁻¹ + (1 / (2 * β ^ 2)) ^ 2 by field_simp [hβ_pos.ne']; ring]
      have hle : v0 ≤ 1 + 1 / (2 * β ^ 2) :=
        (Real.sqrt_sq (by positivity : 0 ≤ v0)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq
            (Real.sqrt_sq (by positivity : 0 ≤ 1 + 1 / (2 * β ^ 2))))
      linarith
    calc ∫ v in Ioc 1 v0, K v
        ≤ ∫ _ in Ioc 1 v0, (β / 2) :=
          setIntegral_mono_on hnear_int hconst_int measurableSet_Ioc hnear_le
      _ = (v0 - 1) * (β / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hv0_gt_one.le]
      _ ≤ (1 / (2 * β ^ 2)) * (β / 2) :=
          mul_le_mul_of_nonneg_right hv0_sub (by positivity)
      _ = 1 / (4 * β) := by field_simp [hβ_pos.ne']; ring
      _ ≤ 1 / 4 := by gcongr; linarith
  let F' : ℝ → ℝ := fun v ↦ v * (v ^ 2 - 1) ^ (-(5 / 4 : ℝ))
  have hF'_int_val : IntegrableOn F' (Ioi v0) ∧ ∫ v in Ioi v0, F' v = 2 * β ^ (1 / 2 : ℝ) := by
    let F : ℝ → ℝ := fun v ↦ -2 * (v ^ 2 - 1) ^ (-(1 / 4 : ℝ))
    have hF_deriv : ∀ v ∈ Ici v0, HasDerivAt F (F' v) v := fun v (hv : v0 ≤ v) ↦ by
      have hv1 : 1 < v := lt_of_lt_of_le hv0_gt_one hv
      have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * v) v := by
        simpa using ((hasDerivAt_pow 2 v).sub_const 1)
      refine ((hq.rpow_const (p := -(1 / 4 : ℝ))
        (Or.inl (by nlinarith : v ^ 2 - 1 ≠ 0))).const_mul (-2)).congr_deriv ?_
      dsimp only [F']; rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring
    have hF'_nn : ∀ v ∈ Ioi v0, 0 ≤ F' v := fun v (hv : v0 < v) ↦ by
      have hv1 : 1 < v := hv0_gt_one.trans hv
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by nlinarith) _)
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have ht1 : Tendsto (fun v : ℝ ↦ v ^ 2 - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) (tendsto_pow_atTop (by norm_num))
      simpa [F, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp ht1).const_mul (-2)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' hF_deriv hF'_nn hF_tend, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hF'_nn hF_tend]; dsimp only [F]
    rw [hv0_sq, add_sub_cancel_left, Real.inv_rpow (sq_nonneg β), ← Real.rpow_natCast β 2,
      ← Real.rpow_mul hβ_pos.le, show (2 : ℕ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) by push_cast; norm_num,
      Real.rpow_neg hβ_pos.le, inv_inv]; ring
  obtain ⟨hF'_int, hF'_val⟩ := hF'_int_val
  have hfar_le : ∀ v ∈ Ioi v0, K v ≤ C_H * β ^ (-(1 / 2 : ℝ)) * F' v := fun v (hv : v0 < v) ↦ by
    have hv1 : 1 < v := hv0_gt_one.trans hv
    have hrad_pos : 0 < v ^ 2 - 1 := by nlinarith
    have hx_ge_one : 1 ≤ β * Real.sqrt (v ^ 2 - 1) := by
      have hsq : β⁻¹ ^ 2 < v ^ 2 - 1 := by
        have hv_sq : v0 ^ 2 < v ^ 2 := by nlinarith [hv0_gt_one]
        rw [inv_pow]; linarith [hv0_sq]
      have hlt := (Real.sqrt_sq (inv_nonneg.mpr hβ_pos.le)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by positivity) hsq)
      exact (mul_inv_cancel₀ hβ_pos.ne').symm.le.trans (mul_le_mul_of_nonneg_left hlt.le hβ_pos.le)
    have hbd := hCH _ hx_ge_one
    have h1_le_v : 1 ≤ v / Real.sqrt (v ^ 2 - 1) := by
      rw [one_le_div (Real.sqrt_pos.mpr hrad_pos)]
      exact (Real.sqrt_lt_sqrt hrad_pos.le (by linarith : v ^ 2 - 1 < v ^ 2)).le.trans_eq
        (Real.sqrt_sq (by linarith))
    dsimp only [K, F']
    calc |Real.besselJ 1 (β * Real.sqrt (v ^ 2 - 1))| / Real.sqrt (v ^ 2 - 1)
        ≤ (C_H * (β * Real.sqrt (v ^ 2 - 1)) ^ (-(1 / 2 : ℝ))) / Real.sqrt (v ^ 2 - 1) :=
          div_le_div_of_nonneg_right hbd (Real.sqrt_nonneg _)
      _ = C_H * β ^ (-(1 / 2 : ℝ)) * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.mul_rpow hβ_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hrad_pos.le, mul_div_assoc, div_eq_mul_inv,
            ← Real.rpow_neg hrad_pos.le, mul_assoc (β ^ _), ← Real.rpow_add hrad_pos, ← mul_assoc]
          congr 2; norm_num
      _ ≤ C_H * β ^ (-(1 / 2 : ℝ)) *
            ((v / Real.sqrt (v ^ 2 - 1)) * (v ^ 2 - 1) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.rpow_nonneg hrad_pos.le _) h1_le_v) (by positivity)
      _ = C_H * β ^ (-(1 / 2 : ℝ)) * (v * (v ^ 2 - 1) ^ (-(5 / 4 : ℝ))) := by
          congr 1; rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hrad_pos.le, mul_assoc,
            ← Real.rpow_add hrad_pos]; congr 2; norm_num
  have hfar_int : IntegrableOn K (Ioi v0) :=
    (hF'_int.const_mul (C_H * β ^ (-(1 / 2 : ℝ)))).mono'
      (hK_cont.mono (Ioi_subset_Ioi hv0_gt_one.le) |>.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
        exact hfar_le v hv)
  have hfar_val : ∫ v in Ioi v0, K v ≤ 2 * C_H := by
    calc ∫ v in Ioi v0, K v
        ≤ ∫ v in Ioi v0, C_H * β ^ (-(1 / 2 : ℝ)) * F' v :=
          setIntegral_mono_on hfar_int (hF'_int.const_mul _) measurableSet_Ioi hfar_le
      _ = C_H * β ^ (-(1 / 2 : ℝ)) * (2 * β ^ (1 / 2 : ℝ)) := by rw [integral_const_mul, hF'_val]
      _ = 2 * C_H := by
          rw [show C_H * β ^ (-(1 / 2 : ℝ)) * (2 * β ^ (1 / 2 : ℝ)) =
            2 * C_H * (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hβ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hunion : Ioc 1 v0 ∪ Ioi v0 = Ioi 1 := Ioc_union_Ioi_eq_Ioi hv0_gt_one.le
  refine ⟨hunion ▸ hnear_int.union hfar_int, ?_⟩
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hnear_int hfar_int]
  linarith

private lemma integrableOn_and_integral_tail_Ioi_le {C_H : ℝ} (hCH_nn : 0 ≤ C_H)
    (hCH : ∀ x : ℝ, 1 ≤ x → |Real.besselJ 1 x| ≤ C_H * x ^ (-(1 / 2 : ℝ)))
    {β m : ℝ} (hβ : 1 ≤ β) (hm : 0 < m) :
    IntegrableOn
        (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w)
        (Ioi (β / m)) ∧
      (∫ w in Ioi (β / m),
          ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖) ≤
        (Real.sqrt (2 * Real.pi) / (1 - Real.exp (-2)) * (1 / 4 + 2 * C_H)) *
          β * Real.exp (-β) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  obtain ⟨hK_int, hK_le⟩ := integrableOn_and_integral_reduced_tail hCH_nn hCH hβ
  set K : ℝ → ℝ := fun v ↦
    |Real.besselJ 1 (β * Real.sqrt (v ^ 2 - 1))| / Real.sqrt (v ^ 2 - 1)
  -- Rescale `K` from `Ioi 1` to `Ioi (β / m)` via `v ↦ (β / m) * v`.
  have himg : (fun v : ℝ ↦ (β / m) * v) '' Ioi (1 : ℝ) = Ioi (β / m) := by
    ext w
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨v, hv, hw⟩ ↦ hw ▸ (lt_mul_iff_one_lt_right (div_pos hβ_pos hm)).mpr hv,
      fun hw ↦ ⟨(m / β) * w, ?_, by field_simp [hm.ne', hβ_pos.ne']⟩⟩
    rwa [div_mul_eq_mul_div, one_lt_div hβ_pos, ← div_lt_iff₀' hm]
  have hinj : InjOn (fun v : ℝ ↦ (β / m) * v) (Ioi 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (div_pos hβ_pos hm).ne' h
  have hderiv : ∀ v ∈ Ioi (1 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ (β / m) * t) (β / m) (Ioi 1) v := fun v _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (β / m) * t) (β / m) v := by
      simpa using (hasDerivAt_id v).const_mul (β / m)
    exact hd.hasDerivWithinAt
  have hK_w_int : IntegrableOn (fun w : ℝ ↦ K (m * w / β)) (Ioi (β / m)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have h1 : IntegrableOn (fun v : ℝ ↦ (β / m) * K v) (Ioi 1) := hK_int.const_mul (β / m)
    refine h1.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (div_pos hβ_pos hm), smul_eq_mul]
    congr 2; field_simp [hm.ne', hβ_pos.ne']
  have hK_w_val : ∫ w in Ioi (β / m), K (m * w / β) = (β / m) * ∫ v in Ioi 1, K v := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [abs_of_pos (div_pos hβ_pos hm), smul_eq_mul]
    congr 2; field_simp [hm.ne', hβ_pos.ne']
  -- Match norm on `Ioi (β / m)` with `(m * √π / (√2 * sinh β)) * K (m * w / β)`.
  set pref := m * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)
  have hpref_pos : 0 < pref := by
    dsimp [pref]; exact div_pos (mul_pos hm (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sinh_pos_iff.mpr hβ_pos))
  have hnorm_eq : ∀ w ∈ Ioi (β / m),
      ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖ =
        pref * K (m * w / β) := fun w (hw : β / m < w) ↦ by
    have hw_pos : 0 < w := (div_pos hβ_pos hm).trans hw
    have hmw : β < m * |w| := by rw [abs_of_pos hw_pos]; exact (div_lt_iff₀' hm).mp hw
    have hrad_nn : 0 ≤ Real.sqrt ((m * w / β) ^ 2 - 1) := Real.sqrt_nonneg _
    rw [bochnerFourier_sinhWindow_eq hβ_pos hm hmw, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hpref_pos, abs_div, abs_of_nonneg hrad_nn]
  have hF_int : IntegrableOn
      (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w)
      (Ioi (β / m)) := by
    refine (hK_w_int.const_mul pref).mono'
      ((continuous_bochnerFourier_sinhWindow β hm).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (hnorm_eq w hw).le
  refine ⟨hF_int, ?_⟩
  have hint_eq : (∫ w in Ioi (β / m),
        ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖) =
      (β * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) * ∫ v in Ioi 1, K v := by
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul, hK_w_val]
    dsimp [pref]; field_simp [hm.ne']
  -- Bound `(sinh β)⁻¹ ≤ (2 / (1 - exp (-2))) * exp (-β)` for `1 ≤ β`.
  have hexp2_pos : 0 < 1 - Real.exp (-2) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hsinh_inv : (Real.sinh β)⁻¹ ≤ 2 / (1 - Real.exp (-2)) * Real.exp (-β) := by
    have hsinh_lb : Real.exp β * (1 - Real.exp (-2)) / 2 ≤ Real.sinh β := by
      have hexp_le : Real.exp (-(2 * β)) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hid : Real.sinh β = Real.exp β * (1 - Real.exp (-(2 * β))) / 2 := by
        rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show β + -(2 * β) = -β by ring]
      rw [hid]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos β).le) zero_le_two
    have hpos_lb : 0 < Real.exp β * (1 - Real.exp (-2)) / 2 := by positivity
    refine (inv_anti₀ hpos_lb hsinh_lb).trans_eq ?_
    rw [inv_div, mul_comm (Real.exp β), ← div_div, div_eq_mul_inv, ← Real.exp_neg]
  rw [hint_eq]
  have hsqrt_rel : Real.sqrt Real.pi / Real.sqrt 2 * 2 = Real.sqrt (2 * Real.pi) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    rw [Real.sqrt_mul two_pos.le]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    linarith
  calc (β * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) * ∫ v in Ioi 1, K v
      = (β * (Real.sqrt Real.pi / Real.sqrt 2)) * (Real.sinh β)⁻¹ * ∫ v in Ioi 1, K v := by ring
    _ ≤ (β * (Real.sqrt Real.pi / Real.sqrt 2)) *
          (2 / (1 - Real.exp (-2)) * Real.exp (-β)) * (1 / 4 + 2 * C_H) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsinh_inv (by positivity)) hK_le
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
            div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = (Real.sqrt (2 * Real.pi) / (1 - Real.exp (-2)) * (1 / 4 + 2 * C_H)) *
          β * Real.exp (-β) := by
        linear_combination (1 / 4 + 2 * C_H) * β * Real.exp (-β) / (1 - Real.exp (-2)) * hsqrt_rel

/-- For `1 ≤ β` and `0 < m`, `bochnerFourier (fun x ↦ (Real.sinhWindow β m x : ℂ))` is integrable
on the upper frequency tail `(β / m, ∞)`. -/
theorem integrableOn_bochnerFourier_sinhWindow_Ioi {β m : ℝ} (hβ : 1 ≤ β) (hm : 0 < m) :
    IntegrableOn (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w)
      (Set.Ioi (β / m)) := by
  obtain ⟨C_H, hCH_nn, hCH⟩ :=
    Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 1) (by norm_num)
  exact (integrableOn_and_integral_tail_Ioi_le hCH_nn hCH hβ hm).1

/-- For `1 ≤ β` and `0 < m`, `bochnerFourier (fun x ↦ (Real.sinhWindow β m x : ℂ))` is integrable
on the lower frequency tail `(-∞, -(β / m))`. -/
theorem integrableOn_bochnerFourier_sinhWindow_Iio {β m : ℝ} (hβ : 1 ≤ β) (hm : 0 < m) :
    IntegrableOn (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w)
      (Set.Iio (-(β / m))) := by
  have himg : Neg.neg '' Ioi (β / m) = Iio (-(β / m)) := by ext w; simp
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
  refine (integrableOn_bochnerFourier_sinhWindow_Ioi hβ hm).congr_fun (fun w _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [abs_neg, abs_one, one_smul, bochnerFourier_sinhWindow_neg]

/-- For `1 ≤ β` and `0 < m`, `bochnerFourier (fun x ↦ (Real.sinhWindow β m x : ℂ))` is globally
integrable on `ℝ`. -/
theorem integrable_bochnerFourier_sinhWindow {β m : ℝ} (hβ : 1 ≤ β) (hm : 0 < m) :
    Integrable (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hle : -(β / m) ≤ β / m := by linarith [div_pos hβ_pos hm]
  have hmid : IntegrableOn
      (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w)
      (Icc (-(β / m)) (β / m)) :=
    (continuous_bochnerFourier_sinhWindow β hm).integrableOn_Icc
  have hunion : Iio (-(β / m)) ∪ Icc (-(β / m)) (β / m) ∪ Ioi (β / m) = univ := by
    rw [Iio_union_Icc_eq_Iic hle, Iic_union_Ioi]
  rw [← integrableOn_univ, ← hunion]
  exact ((integrableOn_bochnerFourier_sinhWindow_Iio hβ hm).union hmid).union
    (integrableOn_bochnerFourier_sinhWindow_Ioi hβ hm)

/-- **Pointwise Bochner–Fourier inversion for `Real.sinhWindow`**: for `1 ≤ β`, `0 < m`, and every
`x : ℝ`, `bochnerFourierInv (bochnerFourier (fun t ↦ (Real.sinhWindow β m t : ℂ))) x =
(Real.sinhWindow β m x : ℂ)`. -/
theorem bochnerFourierInv_bochnerFourier_sinhWindow {β m : ℝ} (hβ : 1 ≤ β) (hm : 0 < m)
    (x : ℝ) :
    bochnerFourierInv
      (bochnerFourier (fun t : ℝ ↦ (Real.sinhWindow β m t : ℂ))) x =
      (Real.sinhWindow β m x : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (Real.sinhWindow β m t : ℂ)
  let fHat : ℝ → ℂ := bochnerFourier f
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (Real.continuous_sinhWindow β hm)
  have hf_int : Integrable f volume := (Real.integrable_sinhWindow β hm).ofReal
  have hf_two : MemLp f 2 volume :=
    hf_cont.memLp_of_hasCompactSupport
      ((Real.hasCompactSupport_sinhWindow β hm.le).comp_left Complex.ofReal_zero)
  have hfHat_int : Integrable fHat volume := integrable_bochnerFourier_sinhWindow hβ hm
  have hfHat_two : MemLp fHat 2 volume := hf_int.memLp_bochnerFourier_two hf_two
  have htoLp : Lp.bochnerPlancherelEquiv ℝ ℂ (hf_two.toLp f) = hfHat_two.toLp fHat :=
    Lp.ext ((hf_int.coeFn_bochnerPlancherelEquiv_toLp hf_two).trans hfHat_two.coeFn_toLp.symm)
  have hsymm : (Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hfHat_two.toLp fHat) = hf_two.toLp f := by
    rw [← htoLp, (Lp.bochnerPlancherelEquiv ℝ ℂ).symm_apply_apply]
  have hae : bochnerFourierInv fHat =ᵐ[volume] f := by
    have h1 := (hfHat_int.coeFn_bochnerPlancherelEquiv_symm_toLp hfHat_two).symm
    rw [hsymm] at h1
    exact h1.trans hf_two.coeFn_toLp
  have hinv_cont : Continuous (bochnerFourierInv fHat) := by
    have heq : bochnerFourierInv fHat = fun y : ℝ ↦
        ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          𝓕⁻ fHat ((2 * Real.pi)⁻¹ • y) :=
      funext fun y ↦ bochnerFourierInv_eq_smul_fourierInv fHat y
    rw [heq]
    exact (continuous_const_smul ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ)).comp
      (hfHat_int.continuous_fourierInv.comp (continuous_const_smul (2 * Real.pi)⁻¹))
  exact congrFun (Measure.eq_of_ae_eq hae hinv_cont hf_cont) x

/-- **Uniform exponential spectral tail decay for `Real.sinhWindow`**: there exists a universal
constant `C > 0` such that for all `1 ≤ β` and `0 < m`, both the upper tail integral on
`(β / m, ∞)` and the lower tail integral on `(-∞, -(β / m))` of
`‖bochnerFourier (fun x ↦ (Real.sinhWindow β m x : ℂ)) w‖` are bounded by `C * β * exp (-β)`. -/
theorem exists_integral_norm_bochnerFourier_sinhWindow_tail_le :
    ∃ C > 0, ∀ {β m : ℝ}, 1 ≤ β → 0 < m →
      (∫ w in Set.Ioi (β / m),
          ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖) ≤
        C * β * Real.exp (-β) ∧
      (∫ w in Set.Iio (-(β / m)),
          ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖) ≤
        C * β * Real.exp (-β) := by
  obtain ⟨C_H, hCH_nn, hCH⟩ :=
    Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 1) (by norm_num)
  have hexp2_pos : 0 < 1 - Real.exp (-2) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  refine ⟨Real.sqrt (2 * Real.pi) / (1 - Real.exp (-2)) * (1 / 4 + 2 * C_H), by positivity,
    fun {β m} hβ hm ↦ ⟨(integrableOn_and_integral_tail_Ioi_le hCH_nn hCH hβ hm).2, ?_⟩⟩
  have himg : Neg.neg '' Ioi (β / m) = Iio (-(β / m)) := by ext w; simp
  have hsym : (∫ w in Iio (-(β / m)),
        ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖) =
      ∫ w in Ioi (β / m),
        ‖bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) w‖ := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w _ ↦ (hasDerivAt_neg w).hasDerivWithinAt) neg_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      rw [abs_neg, abs_one, one_smul, bochnerFourier_sinhWindow_neg]
  rw [hsym]
  exact (integrableOn_and_integral_tail_Ioi_le hCH_nn hCH hβ hm).2

/-! ### Non-band-limitedness and spectral integrability witness -/

/-- For `0 < β` and `0 < m`, `x ↦ (Real.sinhWindow β m x : ℂ)` is not `σ`-band-limited for any
bandwidth `σ : ℝ`. -/
theorem not_isBandLimited_sinhWindow {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (σ : ℝ) :
    ¬ IsBandLimited σ (fun x : ℝ ↦ (Real.sinhWindow β m x : ℂ)) := by
  let f : ℝ → ℂ := fun x ↦ (Real.sinhWindow β m x : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (Real.continuous_sinhWindow β hm)
  have hf_int : Integrable f volume := (Real.integrable_sinhWindow β hm).ofReal
  have hf_two : MemLp f 2 volume :=
    hf_cont.memLp_of_hasCompactSupport
      ((Real.hasCompactSupport_sinhWindow β hm.le).comp_left Complex.ofReal_zero)
  intro hbl
  have hae := (isBandLimited_iff_bochnerFourier hf_int hf_two).mp hbl
  -- Choose a positive zero `y` of `J_0` large enough that `w0 = √(y^2 + β^2) / m > max σ 0`.
  let R : ℝ := m * max σ 0 + β + 1
  have htend : Tendsto (fun k : ℕ ↦ Real.besselJZero (k + 1)) atTop atTop :=
    Real.tendsto_besselJZero_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp htend R).exists
  set y := Real.besselJZero (k + 1)
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have hy_pos : 0 < y := Real.besselJZero_pos hk1
  have hJ1_ne : Real.besselJ 1 y ≠ 0 := by
    have hd_ne := Real.deriv_besselJ_zero_ne_zero_of_eq_zero hy_pos (Real.besselJ_besselJZero hk1)
    rw [Real.deriv_besselJ_zero] at hd_ne
    exact neg_ne_zero.mp hd_ne
  let w0 : ℝ := Real.sqrt (y ^ 2 + β ^ 2) / m
  have hw0_pos : 0 < w0 := div_pos (Real.sqrt_pos.mpr (by positivity)) hm
  have hmw0_gt_y : y < m * w0 := by
    dsimp [w0]; rw [mul_div_cancel₀ _ hm.ne']
    exact (Real.sqrt_sq hy_pos.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ (pow_pos hβ 2)))
  have hmw0_gt_β : β < m * |w0| := by
    rw [abs_of_pos hw0_pos]; dsimp [w0]; rw [mul_div_cancel₀ _ hm.ne']
    exact (Real.sqrt_sq hβ.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (by positivity) (lt_add_of_pos_left _ (pow_pos hy_pos 2)))
  have hw0_gt_σ : max σ 0 < w0 := by
    have h1 : m * max σ 0 < y := by dsimp [R] at hk; linarith
    have h2 : m * max σ 0 < m * w0 := h1.trans hmw0_gt_y
    nlinarith
  have hval_ne : bochnerFourier f w0 ≠ 0 := by
    rw [bochnerFourier_sinhWindow_eq hβ hm hmw0_gt_β]
    have hrad : (m * w0 / β) ^ 2 - 1 = (y / β) ^ 2 := by
      dsimp [w0]
      rw [mul_div_cancel₀ _ hm.ne', div_pow, Real.sq_sqrt (by positivity), div_pow]
      field_simp [hβ.ne']; ring
    have hsqrt : Real.sqrt ((m * w0 / β) ^ 2 - 1) = y / β := by
      rw [hrad, Real.sqrt_sq (by positivity)]
    rw [hsqrt, mul_div_cancel₀ _ hβ.ne', Complex.ofReal_ne_zero]
    refine mul_ne_zero ?_ (div_ne_zero hJ1_ne (div_pos hy_pos hβ).ne')
    exact div_ne_zero (mul_ne_zero hm.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' (Real.sinh_pos_iff.mpr hβ).ne')
  let U : Set ℝ := Ioi (max σ 0) ∩ {w : ℝ | bochnerFourier f w ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_Ioi.inter (isOpen_ne.preimage (continuous_bochnerFourier_sinhWindow β hm))
  have hU_ne : U.Nonempty := ⟨w0, hw0_gt_σ, hval_ne⟩
  have hU_null : volume U = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hae)
    push Not
    refine ⟨?_, hw.2⟩
    have hw_nn : 0 ≤ w := le_trans (le_max_right σ 0) hw.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg hw_nn]
    exact lt_of_le_of_lt (le_max_left σ 0) hw.1
  exact (hU_open.measure_pos volume hU_ne).ne' hU_null

/-- For `0 < β` and `0 < m`, `Real.sinhWindow β m` does not satisfy `IsRealBandLimited σ` for any
bandwidth `σ : ℝ`. -/
theorem not_isRealBandLimited_sinhWindow {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (σ : ℝ) :
    ¬ IsRealBandLimited σ (Real.sinhWindow β m) :=
  mt isRealBandLimited_iff.mp (not_isBandLimited_sinhWindow hβ hm σ)

/-- Concrete spectral integrability witness at `β = 1`, `m = 1`. -/
theorem integrable_bochnerFourier_sinhWindow_one_one :
    Integrable (fun w : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (Real.sinhWindow 1 1 x : ℂ)) w) :=
  integrable_bochnerFourier_sinhWindow le_rfl zero_lt_one

end MeasureTheory

end
