module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Von Bahr–Esseen $L^p$ Inequality ($1 < p \le 2$)

This module proves the elementary scalar inequality of von Bahr–Esseen (1965) for exponents
$1 < p \le 2$ with sharp constant $2^{2 - p}$, together with the conditional and unconditional
$L^p$ inequalities for discrete-time real martingale-difference sequences, the finite-sum
specialization for mutually independent centered random variables, and non-vacuity and sharpness
witnesses over `Bool`.

## Main declarations

* `Real.abs_add_rpow_le_of_one_lt_le_two`: for all $a, b \in \mathbb{R}$ and $1 < p \le 2$,
  $|a + b|^p \le |a|^p + p\,\mathrm{sgn}(a)\,|a|^{p-1} b + 2^{2-p} |b|^p$.
* `MeasureTheory.IsMartingaleDifference.condExp_abs_martingaleSum_rpow_le`: conditional
  von Bahr–Esseen inequality for `MeasureTheory.martingaleSum` given $m_0 \le \mathcal{F}_0$.
* `MeasureTheory.IsMartingaleDifference.integral_abs_martingaleSum_rpow_le`: unconditional
  von Bahr–Esseen $L^p$ moment bound for `MeasureTheory.martingaleSum`.
* `ProbabilityTheory.iIndepFun.integral_abs_sum_rpow_le`: finite-sum specialization for
  mutually independent centered random variables.
* `MeasureTheory.exists_nontrivial_vonBahrEsseen_bool`,
  `MeasureTheory.exists_not_isMartingaleDifference_vonBahrEsseen_fails_bool`,
  `Real.exists_scalar_vonBahrEsseen_fails_of_two_lt`,
  `ProbabilityTheory.exists_iIndepFun_vonBahrEsseen_witness_and_counterexample_bool`:
  non-vacuity and sharpness witnesses on `Bool` and `Fin 2 → Bool`.

## References

* Mingshang Hu, Xiaojuan Li, Xinpeng Li, *A note on the convergence rate of Peng's law of large
  numbers under sublinear expectations*, arXiv:2107.02465 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### Elementary scalar von Bahr–Esseen inequality -/

namespace Real

section ScalarInequality

private lemma rpow_sub_one_add_le_add_rpow {p x : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hx : 0 ≤ x) :
    (1 + x) ^ (p - 1) ≤ 1 + x ^ (p - 1) := by
  have hq1 : p - 1 ≤ 1 := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hu1 : 1 / (1 + x) ≤ (1 / (1 + x)) ^ (p - 1) := by
    calc
      1 / (1 + x) = (1 / (1 + x)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / (1 + x)) ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (div_le_self zero_le_one (by linarith)) hq1
  have hu2 : x / (1 + x) ≤ (x / (1 + x)) ^ (p - 1) := by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · calc
        x / (1 + x) = (x / (1 + x)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / (1 + x)) ^ (p - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity)
            ((div_le_one h1x).mpr (by linarith)) hq1
  have hsum : (1 : ℝ) ≤ (1 / (1 + x)) ^ (p - 1) + (x / (1 + x)) ^ (p - 1) := by
    calc
      (1 : ℝ) = 1 / (1 + x) + x / (1 + x) := by field_simp [h1x.ne']
      _ ≤ (1 / (1 + x)) ^ (p - 1) + (x / (1 + x)) ^ (p - 1) := add_le_add hu1 hu2
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg h1x.le (p - 1))
  rw [one_mul, add_mul, ← Real.mul_rpow (by positivity) h1x.le,
    ← Real.mul_rpow (by positivity) h1x.le, div_mul_cancel₀ _ h1x.ne',
    div_mul_cancel₀ _ h1x.ne', Real.one_rpow] at hmul
  exact hmul

private lemma one_le_sub_rpow_add_rpow {p y : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (1 - y) ^ (p - 1) + y ^ (p - 1) := by
  have hq1 : p - 1 ≤ 1 := by linarith
  have h1 : 1 - y ≤ (1 - y) ^ (p - 1) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hy1) with h | h
    · rw [← h, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · calc
        1 - y = (1 - y) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - y) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge h (by linarith) hq1
  have h2 : y ≤ y ^ (p - 1) := by
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · calc
        y = y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ y ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hq1
  linarith

private lemma one_add_rpow_le_two_rpow_mul {p z : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hz : 0 ≤ z) :
    1 + z ^ (p - 1) ≤ (2 : ℝ) ^ (2 - p) * (1 + z) ^ (p - 1) := by
  have hconc := (Real.concaveOn_rpow (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 1)).2
    (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hz)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  have h2 : 2 * ((1 / 2 : ℝ) * 1 + 1 / 2 * z) ^ (p - 1) =
      (2 : ℝ) ^ (2 - p) * (1 + z) ^ (p - 1) := by
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * z = (1 + z) / 2 by ring,
      Real.div_rpow (by linarith) zero_le_two,
      show (2 : ℝ) * ((1 + z) ^ (p - 1) / (2 : ℝ) ^ (p - 1)) =
        ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (p - 1)) * (1 + z) ^ (p - 1) by
        rw [Real.rpow_one]; ring,
      ← Real.rpow_sub two_pos, show (1 : ℝ) - (p - 1) = 2 - p by ring]
  linarith

private lemma scalar_unit_pos {p x : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hx : 0 ≤ x) :
    (1 + x) ^ p ≤ 1 + p * x + (2 : ℝ) ^ (2 - p) * x ^ p := by
  let f : ℝ → ℝ := fun t ↦ 1 + p * t + (2 : ℝ) ^ (2 - p) * t ^ p - (1 + t) ^ p
  have hf_cont : ContinuousOn f (Ici 0) := by
    have h1 : Continuous (fun t : ℝ ↦ 1 + p * t + (2 : ℝ) ^ (2 - p) * t ^ p) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))
    have h2 : Continuous (fun t : ℝ ↦ (1 + t) ^ p) :=
      (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
    exact (h1.sub h2).continuousOn
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f
      (p * (1 + (2 : ℝ) ^ (2 - p) * t ^ (p - 1) - (1 + t) ^ (p - 1))) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1t0 : 1 + t ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + p * s) p t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul p).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (2 - p) * s ^ p)
        ((2 : ℝ) ^ (2 - p) * (p * t ^ (p - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0)).const_mul _
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add (1 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (Or.inl h1t0)).comp t hid
    convert (hd1.fun_add hd2).fun_sub hd3 using 1; ring
  have hf_mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
    · rw [interior_Ici]
      exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hf_deriv t ht).deriv]
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) :=
        Real.one_le_rpow one_le_two (by linarith)
      have hle : (1 + t) ^ (p - 1) ≤ 1 + (2 : ℝ) ^ (2 - p) * t ^ (p - 1) := by
        calc
          (1 + t) ^ (p - 1) ≤ 1 + t ^ (p - 1) :=
            rpow_sub_one_add_le_add_rpow hp₁ hp₂ (mem_Ioi.mp ht).le
          _ ≤ 1 + (2 : ℝ) ^ (2 - p) * t ^ (p - 1) := by
            gcongr; exact le_mul_of_one_le_left (Real.rpow_nonneg (mem_Ioi.mp ht).le _) h2p
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hle)
  have h0x := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [hf0] at h0x
  dsimp only [f] at h0x
  linarith

private lemma scalar_unit_mid {p x : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    (1 + x) ^ p ≤ 1 + p * x + (2 : ℝ) ^ (2 - p) * (-x) ^ p := by
  let g : ℝ → ℝ := fun y ↦ 1 + p * (y - 1) + (1 - y) ^ p - y ^ p
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h1 : Continuous (fun y : ℝ ↦ 1 + p * (y - 1) + (1 - y) ^ p) :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))
    have h2 : Continuous (fun y : ℝ ↦ y ^ p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    exact (h1.sub h2).continuousOn
  have hg_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g
      (p * (1 - (1 - y) ^ (p - 1) - y ^ (p - 1))) y := fun y hy ↦ by
    have hy0 : y ≠ 0 := ne_of_gt hy.1
    have h1y0 : 1 - y ≠ 0 := by linarith [hy.2]
    have hid1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 y := (hasDerivAt_id' y).sub_const (1 : ℝ)
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + p * (s - 1)) p y := by
      simpa only [mul_one] using (hid1.const_mul p).const_add (1 : ℝ)
    have hid2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y := by
      simpa only [zero_sub] using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ p) (-p * (1 - y) ^ (p - 1)) y := by
      simpa only [Function.comp_def, mul_neg, mul_one, neg_mul] using
        (Real.hasDerivAt_rpow_const (Or.inl h1y0)).comp y hid2
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0)
    convert (hd1.fun_add hd2).fun_sub hd3 using 1; ring
  have hg_anti : AntitoneOn g (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont
    · rw [interior_Icc]
      exact fun y hy ↦ (hg_deriv y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hg_deriv y hy).deriv]
      have h1le := one_le_sub_rpow_add_rpow hp₁ hp₂ hy.1.le hy.2.le
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hmem : 1 + x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hge := hg_anti hmem h1mem (by linarith : 1 + x ≤ 1)
  have hg1 : g 1 = 0 := by simp [g, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [hg1] at hge
  have hg_val : g (1 + x) = 1 + p * x + (-x) ^ p - (1 + x) ^ p := by
    dsimp only [g]; ring_nf
  rw [hg_val] at hge
  have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) := Real.one_le_rpow one_le_two (by linarith)
  have hmul : (-x) ^ p ≤ (2 : ℝ) ^ (2 - p) * (-x) ^ p :=
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) p) h2p
  linarith

private lemma scalar_unit_neg {p x : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hx : x ≤ -1) :
    (-1 - x) ^ p ≤ 1 + p * x + (2 : ℝ) ^ (2 - p) * (-x) ^ p := by
  let h : ℝ → ℝ := fun z ↦ 1 - p * (1 + z) + (2 : ℝ) ^ (2 - p) * (1 + z) ^ p - z ^ p
  have hh_cont : ContinuousOn h (Ici 0) := by
    have h1 : Continuous (fun z : ℝ ↦ 1 - p * (1 + z) + (2 : ℝ) ^ (2 - p) * (1 + z) ^ p) :=
      (continuous_const.sub (continuous_const.mul (continuous_const.add continuous_id))).add
        (continuous_const.mul
          ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)))
    have h2 : Continuous (fun z : ℝ ↦ z ^ p) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    exact (h1.sub h2).continuousOn
  have hh_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt h
      (p * ((2 : ℝ) ^ (2 - p) * (1 + z) ^ (p - 1) - (1 + z ^ (p - 1)))) z := fun z hz ↦ by
    have hz0 : z ≠ 0 := ne_of_gt hz
    have h1z0 : 1 + z ≠ 0 := by linarith [mem_Ioi.mp hz]
    have hid : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 z := (hasDerivAt_id' z).const_add (1 : ℝ)
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - p * (1 + s)) (-p) z := by
      simpa only [zero_sub, mul_one] using (hasDerivAt_const z (1 : ℝ)).fun_sub (hid.const_mul p)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ (2 - p) * (1 + s) ^ p)
        ((2 : ℝ) ^ (2 - p) * (p * (1 + z) ^ (p - 1))) z := by
      simpa only [Function.comp_def, mul_one] using
        ((Real.hasDerivAt_rpow_const (Or.inl h1z0)).comp z hid).const_mul _
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * z ^ (p - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz0)
    convert (hd1.fun_add hd2).fun_sub hd3 using 1; ring
  have hh_mono : MonotoneOn h (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hh_cont
    · rw [interior_Ici]
      exact fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro z hz
      rw [(hh_deriv z hz).deriv]
      have hle := one_add_rpow_le_two_rpow_mul hp₁ hp₂ (mem_Ioi.mp hz).le
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hle)
  have h0 : 0 ≤ h 0 := by
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) := Real.one_le_rpow one_le_two (by linarith)
    simp only [h, add_zero, mul_one, Real.one_rpow, Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
    linarith
  have hz_nn : 0 ≤ -1 - x := by linarith
  have hle := h0.trans (hh_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz_nn) hz_nn)
  have h_val : h (-1 - x) = 1 + p * x + (2 : ℝ) ^ (2 - p) * (-x) ^ p - (-1 - x) ^ p := by
    dsimp only [h]; ring_nf
  rw [h_val] at hle
  linarith

private lemma scalar_unit {p x : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    |1 + x| ^ p ≤ 1 + p * x + (2 : ℝ) ^ (2 - p) * |x| ^ p := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    exact scalar_unit_pos hp₁ hp₂ hx
  · rcases le_or_gt (-1) x with hx1 | hx1
    · rw [abs_of_nonneg (by linarith), abs_of_neg hx]
      exact scalar_unit_mid hp₁ hp₂ hx1 hx.le
    · rw [abs_of_neg (by linarith : 1 + x < 0), abs_of_neg hx, neg_add']
      exact scalar_unit_neg hp₁ hp₂ hx1.le

end ScalarInequality

/-- Elementary scalar von Bahr–Esseen inequality for exponents `1 < p ≤ 2`:
for all `a b : ℝ`,
`|a + b| ^ p ≤ |a| ^ p + p * Real.sign a * |a| ^ (p - 1) * b + 2 ^ (2 - p) * |b| ^ p`. -/
theorem abs_add_rpow_le_of_one_lt_le_two (a b : ℝ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    |a + b| ^ p ≤ |a| ^ p + p * Real.sign a * |a| ^ (p - 1) * b + (2 : ℝ) ^ (2 - p) * |b| ^ p := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), Real.sign_zero]
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - p) := Real.one_le_rpow one_le_two (by linarith)
    nlinarith [le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg b) p) h2p]
  · have hap : 0 < |a| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr ha) p
    have hunit := scalar_unit (x := b / a) hp₁ hp₂
    have hmul := mul_le_mul_of_nonneg_left hunit hap.le
    have h1 : |a| ^ p * |1 + b / a| ^ p = |a + b| ^ p := by
      rw [← Real.mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul,
        mul_add, mul_one, mul_div_cancel₀ b ha]
    have h2 : |a| ^ p * |b / a| ^ p = |b| ^ p := by
      rw [← Real.mul_rpow (abs_nonneg a) (abs_nonneg _), ← abs_mul, mul_div_cancel₀ b ha]
    have hsign : Real.sign a * a = |a| := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
    have h3 : |a| ^ p * (p * (b / a)) = p * Real.sign a * |a| ^ (p - 1) * b := by
      have hp_split : |a| ^ p = |a| * |a| ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add (abs_pos.mpr ha), Real.rpow_one]
      calc
        |a| ^ p * (p * (b / a)) = p * (|a| * |a| ^ (p - 1)) * (b / a) := by
          rw [hp_split]; ring
        _ = p * (Real.sign a * a) * |a| ^ (p - 1) * (b / a) := by rw [hsign]; ring
        _ = p * Real.sign a * |a| ^ (p - 1) * b := by field_simp [ha]
    calc
      |a + b| ^ p = |a| ^ p * |1 + b / a| ^ p := h1.symm
      _ ≤ |a| ^ p * (1 + p * (b / a) + (2 : ℝ) ^ (2 - p) * |b / a| ^ p) := hmul
      _ = |a| ^ p + |a| ^ p * (p * (b / a)) + (2 : ℝ) ^ (2 - p) * (|a| ^ p * |b / a| ^ p) := by
        ring
      _ = |a| ^ p + p * Real.sign a * |a| ^ (p - 1) * b + (2 : ℝ) ^ (2 - p) * |b| ^ p := by
        rw [h2, h3]

end Real

/-! ### Conditional and unconditional martingale-difference von Bahr–Esseen inequalities -/

namespace MeasureTheory

section MartingaleVonBahr

private lemma measurable_real_sign : Measurable Real.sign := by
  have h1 : Measurable (fun r : ℝ ↦ if 0 < r then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const h1

private lemma abs_add_rpow_le_two_rpow_mul {p : ℝ} (hp₁ : 1 < p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have hconv := (convexOn_rpow hp₁.le).2 (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr (abs_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hle : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)
  have hhalf : ((|a| + |b|) / 2) ^ p = (|a| + |b|) ^ p / (2 : ℝ) ^ p := by
    rw [Real.div_rpow (add_nonneg (abs_nonneg a) (abs_nonneg b)) zero_le_two]
  rw [show (1 / 2 : ℝ) * |a| + 1 / 2 * |b| = (|a| + |b|) / 2 by ring, hhalf] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
  rw [mul_div_cancel₀ _ h2pos.ne',
    show (2 : ℝ) ^ p * (1 / 2 * |a| ^ p + 1 / 2 * |b| ^ p) =
      (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) by
      rw [Real.rpow_sub two_pos, Real.rpow_one]; ring] at hmul
  exact hle.trans hmul

private lemma mul_rpow_sub_one_le_young {p u v : ℝ} (hp₁ : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    p * u ^ (p - 1) * v ≤ (p - 1) * u ^ p + v ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp₁
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hu (p - 1)) hv hpq.symm
  have hpow : (u ^ (p - 1)) ^ (p / (p - 1)) = u ^ p := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ _ (by linarith)]
  rw [hpow] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
  have hcoeff1 : p * (u ^ p / (p / (p - 1))) = (p - 1) * u ^ p := by
    field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
  have hcoeff2 : p * (v ^ p / p) = v ^ p := by
    field_simp [show p ≠ 0 by linarith]
  rw [mul_add, hcoeff1, hcoeff2] at hmul
  linarith

private lemma stronglyMeasurable_martingaleSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) (T : ℕ) :
    StronglyMeasurable[ℱ T] (martingaleSum X T) := by
  rw [show martingaleSum X T = ∑ k ∈ Finset.range T, X k by
    ext ω; simp only [martingaleSum_def, Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun k hk ↦
    (hX.stronglyMeasurable_succ k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))

private lemma integrable_abs_martingaleSum_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ) :
    Integrable (fun ω ↦ |martingaleSum X T ω| ^ p) μ := by
  induction T with
  | zero =>
    refine (integrable_zero Ω ℝ μ).congr (.of_forall fun ω ↦ ?_)
    simp [martingaleSum_zero, Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hk := hint k (Nat.lt_succ_self k)
    have hsm : StronglyMeasurable[ℱ (k + 1)] (martingaleSum X (k + 1)) :=
      stronglyMeasurable_martingaleSum hX (k + 1)
    have haesm : AEStronglyMeasurable (fun ω ↦ |martingaleSum X (k + 1) ω| ^ p) μ :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
        (hsm.mono (ℱ.le (k + 1))).measurable).aestronglyMeasurable
    refine ((ih'.add hk).const_mul ((2 : ℝ) ^ (p - 1))).mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), martingaleSum_succ]
    exact abs_add_rpow_le_two_rpow_mul hp₁ (martingaleSum X k ω) (X k ω)

private lemma integrable_sign_abs_rpow_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T + 1, Integrable (fun ω ↦ |X k ω| ^ p) μ) :
    Integrable (fun ω ↦
      p * Real.sign (martingaleSum X T ω) * |martingaleSum X T ω| ^ (p - 1) * X T ω) μ := by
  have hS_int := integrable_abs_martingaleSum_rpow hX hp₁ fun k hk ↦ hint k (Nat.lt_succ_of_lt hk)
  have hX_int := hint T (Nat.lt_succ_self T)
  have hS_meas : Measurable (martingaleSum X T) :=
    ((stronglyMeasurable_martingaleSum hX T).mono (ℱ.le T)).measurable
  have hXT_meas : Measurable (X T) :=
    ((hX.stronglyMeasurable_succ T).mono (ℱ.le (T + 1))).measurable
  have hφ_meas : Measurable (fun ω ↦
      p * Real.sign (martingaleSum X T ω) * |martingaleSum X T ω| ^ (p - 1)) :=
    (measurable_const.mul (measurable_real_sign.comp hS_meas)).mul
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp hS_meas)
  refine ((hS_int.const_mul (p - 1)).add hX_int).mono'
    (hφ_meas.mul hXT_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hsign : |Real.sign (martingaleSum X T ω)| ≤ 1 := by
    rcases Real.sign_apply_eq (martingaleSum X T ω) with h | h | h <;> rw [h] <;> norm_num
  calc
    p * |Real.sign (martingaleSum X T ω)| * |martingaleSum X T ω| ^ (p - 1) * |X T ω|
      ≤ p * 1 * |martingaleSum X T ω| ^ (p - 1) * |X T ω| := by gcongr
    _ = p * |martingaleSum X T ω| ^ (p - 1) * |X T ω| := by ring
    _ ≤ (p - 1) * |martingaleSum X T ω| ^ p + |X T ω| ^ p :=
      mul_rpow_sub_one_le_young hp₁ (abs_nonneg _) (abs_nonneg _)

private lemma condExp_sign_abs_rpow_mul_ae_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) {T : ℕ}
    (hint : ∀ k < T + 1, Integrable (fun ω ↦ |X k ω| ^ p) μ) :
    μ[fun ω ↦ p * Real.sign (martingaleSum X T ω) * |martingaleSum X T ω| ^ (p - 1) * X T ω |
      ℱ T] =ᵐ[μ] 0 := by
  let φ : Ω → ℝ := fun ω ↦ p * Real.sign (martingaleSum X T ω) * |martingaleSum X T ω| ^ (p - 1)
  have hS_meas : Measurable[ℱ T] (martingaleSum X T) :=
    (stronglyMeasurable_martingaleSum hX T).measurable
  have hφ_sm : StronglyMeasurable[ℱ T] φ :=
    ((measurable_const.mul (measurable_real_sign.comp hS_meas)).mul
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable.comp
        hS_meas)).stronglyMeasurable
  have hprod_int := integrable_sign_abs_rpow_mul hX hp₁ hint
  have hpull : μ[φ * X T | ℱ T] =ᵐ[μ] φ * μ[X T | ℱ T] :=
    condExp_mul_of_stronglyMeasurable_left hφ_sm hprod_int (hX.integrable T)
  filter_upwards [hpull, hX.condExp_ae_eq_zero T] with ω hp hz
  change μ[φ * X T | ℱ T] ω = 0
  rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]

/-- Conditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for discrete-time real
martingale-difference sequences: for every sub-$\sigma$-algebra $m_0 \le \mathcal{F}_0$ on a
finite measure space,
$\mathbb{E}[|M_T|^p \mid m_0] \le 2^{2-p} \sum_{k=0}^{T-1} \mathbb{E}[|X_k|^p \mid m_0]$
almost surely. -/
theorem IsMartingaleDifference.condExp_abs_martingaleSum_rpow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} (hX : IsMartingaleDifference X ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ ℱ 0) :
    μ[fun ω ↦ |martingaleSum X T ω| ^ p | m₀] ≤ᵐ[μ]
      fun ω ↦ (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, μ[fun ω' ↦ |X k ω'| ^ p | m₀] ω := by
  induction T with
  | zero =>
    simp only [martingaleSum_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl, condExp_zero]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hS_int := integrable_abs_martingaleSum_rpow hX hp₁ fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk_int := integrable_abs_martingaleSum_rpow hX hp₁ hint
    have hXk_int := hint k (Nat.lt_succ_self k)
    have hcross_int := integrable_sign_abs_rpow_mul hX hp₁ hint
    let cross : Ω → ℝ := fun ω ↦
      p * Real.sign (martingaleSum X k ω) * |martingaleSum X k ω| ^ (p - 1) * X k ω
    have hpt : ∀ ω, |martingaleSum X (k + 1) ω| ^ p ≤
        |martingaleSum X k ω| ^ p + cross ω + (2 : ℝ) ^ (2 - p) * |X k ω| ^ p := fun ω ↦ by
      rw [martingaleSum_succ]
      exact Real.abs_add_rpow_le_of_one_lt_le_two (martingaleSum X k ω) (X k ω) hp₁ hp₂
    have hce_k : μ[fun ω ↦ |martingaleSum X (k + 1) ω| ^ p | ℱ k] ≤ᵐ[μ]
        μ[fun ω ↦ |martingaleSum X k ω| ^ p | ℱ k] +
          (2 : ℝ) ^ (2 - p) • μ[fun ω ↦ |X k ω| ^ p | ℱ k] := by
      have hm1 := condExp_mono (m := ℱ k) hSk_int
        ((hS_int.add hcross_int).add (hXk_int.smul ((2 : ℝ) ^ (2 - p)))) (ae_of_all _ hpt)
      have ha1 := condExp_add (hS_int.add hcross_int) (hXk_int.smul ((2 : ℝ) ^ (2 - p))) (ℱ k)
      have ha2 := condExp_add hS_int hcross_int (ℱ k)
      have hsm := condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p)) (fun ω ↦ |X k ω| ^ p) (ℱ k)
      have hzero := condExp_sign_abs_rpow_mul_ae_eq_zero hX hp₁ hint
      filter_upwards [hm1, ha1, ha2, hsm, hzero] with ω h1 h2 h3 h4 h5
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
      linarith
    have hm₀_k : m₀ ≤ ℱ k := hm₀.trans (ℱ.mono (Nat.zero_le k))
    have hce_m₀ : μ[fun ω ↦ |martingaleSum X (k + 1) ω| ^ p | m₀] ≤ᵐ[μ]
        μ[fun ω ↦ |martingaleSum X k ω| ^ p | m₀] +
          (2 : ℝ) ^ (2 - p) • μ[fun ω ↦ |X k ω| ^ p | m₀] := by
      have hm := condExp_mono integrable_condExp
        (integrable_condExp.add (integrable_condExp.smul _)) hce_k (m := m₀)
      have htower_lhs := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ |martingaleSum X (k + 1) ω| ^ p)
      have htower_S := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ |martingaleSum X k ω| ^ p)
      have htower_X := condExp_condExp_of_le (μ := μ) hm₀_k (ℱ.le k)
        (f := fun ω ↦ |X k ω| ^ p)
      have hadd := condExp_add
        (integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ |martingaleSum X k ω| ^ p))
        ((integrable_condExp (m := ℱ k) (μ := μ) (f := fun ω ↦ |X k ω| ^ p)).smul
          ((2 : ℝ) ^ (2 - p))) m₀
      have hsm := condExp_smul (μ := μ) ((2 : ℝ) ^ (2 - p)) (μ[fun ω ↦ |X k ω| ^ p | ℱ k]) m₀
      filter_upwards [hm, htower_lhs, htower_S, htower_X, hadd, hsm] with ω h1 h2 h3 h4 h5 h6
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 ⊢
      rw [h2] at h1; rw [h5, h3, h6, h4] at h1; exact h1
    filter_upwards [hce_m₀, ih'] with ω hstep hih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hstep hih
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- Unconditional von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for discrete-time real
martingale-difference sequences:
`∫ ω, |martingaleSum X T ω| ^ p ∂μ ≤ 2 ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ`. -/
theorem IsMartingaleDifference.integral_abs_martingaleSum_rpow_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    (hX : IsMartingaleDifference X ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {T : ℕ}
    (hint : ∀ k < T, Integrable (fun ω ↦ |X k ω| ^ p) μ) :
    ∫ ω, |martingaleSum X T ω| ^ p ∂μ ≤
      (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ := by
  induction T with
  | zero => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hS_int := integrable_abs_martingaleSum_rpow hX hp₁ fun j hj ↦ hint j (Nat.lt_succ_of_lt hj)
    have hSk_int := integrable_abs_martingaleSum_rpow hX hp₁ hint
    have hXk_int := hint k (Nat.lt_succ_self k)
    have hcross_int := integrable_sign_abs_rpow_mul hX hp₁ hint
    let cross : Ω → ℝ := fun ω ↦
      p * Real.sign (martingaleSum X k ω) * |martingaleSum X k ω| ^ (p - 1) * X k ω
    have hpt : ∀ ω, |martingaleSum X (k + 1) ω| ^ p ≤
        |martingaleSum X k ω| ^ p + cross ω + (2 : ℝ) ^ (2 - p) * |X k ω| ^ p := fun ω ↦ by
      rw [martingaleSum_succ]
      exact Real.abs_add_rpow_le_of_one_lt_le_two (martingaleSum X k ω) (X k ω) hp₁ hp₂
    have hcross_zero : ∫ ω, cross ω ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le k),
        integral_congr_ae (condExp_sign_abs_rpow_mul_ae_eq_zero hX hp₁ hint)]
      simp only [Pi.zero_apply, integral_zero]
    have hint_le : ∫ ω, |martingaleSum X (k + 1) ω| ^ p ∂μ ≤
        (∫ ω, |martingaleSum X k ω| ^ p ∂μ + ∫ ω, cross ω ∂μ) +
          (2 : ℝ) ^ (2 - p) * ∫ ω, |X k ω| ^ p ∂μ := by
      calc
        ∫ ω, |martingaleSum X (k + 1) ω| ^ p ∂μ
          ≤ ∫ ω, ((|martingaleSum X k ω| ^ p + cross ω) +
              (2 : ℝ) ^ (2 - p) * |X k ω| ^ p) ∂μ :=
            integral_mono hSk_int ((hS_int.add hcross_int).add (hXk_int.const_mul _)) hpt
        _ = ∫ ω, (|martingaleSum X k ω| ^ p + cross ω) ∂μ +
              ∫ ω, (2 : ℝ) ^ (2 - p) * |X k ω| ^ p ∂μ :=
            integral_add (hS_int.add hcross_int) (hXk_int.const_mul _)
        _ = (∫ ω, |martingaleSum X k ω| ^ p ∂μ + ∫ ω, cross ω ∂μ) +
              (2 : ℝ) ^ (2 - p) * ∫ ω, |X k ω| ^ p ∂μ := by
            rw [integral_add hS_int hcross_int, integral_const_mul]
    rw [hcross_zero, add_zero] at hint_le
    rw [Finset.sum_range_succ, mul_add]
    linarith

end MartingaleVonBahr

end MeasureTheory

/-! ### Independent finite-sum specialization -/

namespace ProbabilityTheory

section IndependentVonBahr

private lemma iIndepFun.integral_abs_sum_rpow_le_univ {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (s : Finset ι)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_int : ∀ i, Integrable (fun ω ↦ |X i ω| ^ p) μ)
    (h_mean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hsum_int : ∀ t : Finset ι, Integrable (fun ω ↦ |∑ i ∈ t, X i ω| ^ p) μ := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      refine (integrable_zero Ω ℝ μ).congr (.of_forall fun ω ↦ ?_)
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    | cons j t hj iht =>
      have haesm :
          AEStronglyMeasurable (fun ω ↦ |∑ i ∈ Finset.cons j t hj, X i ω| ^ p) μ := by
        have hsum : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.cons j t hj, X i ω) μ := by
          convert Finset.aemeasurable_sum (Finset.cons j t hj) fun i _ ↦ h_meas i
          simp only [Finset.sum_apply]
        exact ((continuous_abs.rpow_const fun _ ↦
          Or.inr (by linarith)).aemeasurable.comp_aemeasurable hsum).aestronglyMeasurable
      refine ((iht.add (h_int j)).const_mul ((2 : ℝ) ^ (p - 1))).mono' haesm
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), Finset.sum_cons, add_comm]
      exact MeasureTheory.abs_add_rpow_le_two_rpow_mul hp₁ (∑ i ∈ t, X i ω) (X j ω)
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | cons j t hj iht =>
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ t, X i ω
    have hS_eq : S = ∑ i ∈ t, X i := by ext ω; simp [S]
    let φ : Ω → ℝ := fun ω ↦ p * Real.sign (S ω) * |S ω| ^ (p - 1)
    have hS_meas : AEMeasurable S μ := hS_eq ▸ Finset.aemeasurable_sum t fun i _ ↦ h_meas i
    have hφ_meas : AEMeasurable φ μ :=
      ((measurable_const.mul MeasureTheory.measurable_real_sign).mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable).comp_aemeasurable
        hS_meas
    have hS_int : Integrable (fun ω ↦ |S ω| ^ p) μ := hsum_int t
    have hSj_int : Integrable (fun ω ↦ |S ω + X j ω| ^ p) μ := by
      simpa only [Finset.sum_cons, add_comm] using hsum_int (Finset.cons j t hj)
    have hcross_int : Integrable (fun ω ↦ φ ω * X j ω) μ := by
      refine (((hS_int.const_mul (p - 1)).add (h_int j)).mono'
        (hφ_meas.mul (h_meas j)).aestronglyMeasurable (.of_forall fun ω ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < p),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hsign : |Real.sign (S ω)| ≤ 1 := by
        rcases Real.sign_apply_eq (S ω) with h | h | h <;> rw [h] <;> norm_num
      calc
        p * |Real.sign (S ω)| * |S ω| ^ (p - 1) * |X j ω|
          ≤ p * 1 * |S ω| ^ (p - 1) * |X j ω| := by gcongr
        _ = p * |S ω| ^ (p - 1) * |X j ω| := by ring
        _ ≤ (p - 1) * |S ω| ^ p + |X j ω| ^ p :=
          MeasureTheory.mul_rpow_sub_one_le_young hp₁ (abs_nonneg _) (abs_nonneg _)
    have hind_SX : S ⟂ᵢ[μ] X j := hS_eq ▸ h_indep.indepFun_finsetSum_of_notMem₀ h_meas hj
    have hind_φX : φ ⟂ᵢ[μ] X j :=
      hind_SX.comp₀ hS_meas (h_meas j)
        (((measurable_const.mul MeasureTheory.measurable_real_sign).mul
          (continuous_abs.rpow_const fun _ ↦
            Or.inr (by linarith)).measurable).aemeasurable)
        measurable_id.aemeasurable
    have hcross_zero : ∫ ω, φ ω * X j ω ∂μ = 0 := by
      rw [hind_φX.integral_fun_mul_eq_mul_integral hφ_meas.aestronglyMeasurable
        (h_meas j).aestronglyMeasurable, h_mean j, mul_zero]
    have hpt : ∀ ω, |S ω + X j ω| ^ p ≤ |S ω| ^ p + φ ω * X j ω + (2 : ℝ) ^ (2 - p) * |X j ω| ^ p :=
      fun ω ↦ Real.abs_add_rpow_le_of_one_lt_le_two (S ω) (X j ω) hp₁ hp₂
    have hint_le : ∫ ω, |S ω + X j ω| ^ p ∂μ ≤
        (∫ ω, |S ω| ^ p ∂μ + ∫ ω, φ ω * X j ω ∂μ) +
          (2 : ℝ) ^ (2 - p) * ∫ ω, |X j ω| ^ p ∂μ := by
      calc
        ∫ ω, |S ω + X j ω| ^ p ∂μ
          ≤ ∫ ω, ((|S ω| ^ p + φ ω * X j ω) + (2 : ℝ) ^ (2 - p) * |X j ω| ^ p) ∂μ :=
            integral_mono hSj_int ((hS_int.add hcross_int).add ((h_int j).const_mul _)) hpt
        _ = ∫ ω, (|S ω| ^ p + φ ω * X j ω) ∂μ + ∫ ω, (2 : ℝ) ^ (2 - p) * |X j ω| ^ p ∂μ :=
            integral_add (hS_int.add hcross_int) ((h_int j).const_mul _)
        _ = (∫ ω, |S ω| ^ p ∂μ + ∫ ω, φ ω * X j ω ∂μ) +
              (2 : ℝ) ^ (2 - p) * ∫ ω, |X j ω| ^ p ∂μ := by
            rw [integral_add hS_int hcross_int, integral_const_mul]
    rw [hcross_zero, add_zero] at hint_le
    simp only [Finset.sum_cons]
    rw [show (fun ω ↦ |X j ω + ∑ i ∈ t, X i ω| ^ p) = fun ω ↦ |S ω + X j ω| ^ p by
      ext ω; rw [add_comm]]
    rw [mul_add]
    linarith

/-- Von Bahr–Esseen $L^p$ inequality ($1 < p \le 2$) for finite sums of mutually independent
centered real random variables:
`∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤ 2 ^ (2 - p) * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ`. -/
theorem iIndepFun.integral_abs_sum_rpow_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ |X i ω| ^ p) μ)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤ (2 : ℝ) ^ (2 - p) * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ := by
  have h_sub : iIndepFun (fun i : s ↦ X i.val) μ := h_indep.precomp Subtype.val_injective
  have hle := h_sub.integral_abs_sum_rpow_le_univ hp₁ hp₂ Finset.univ
    (fun i ↦ h_meas i.val i.property) (fun i ↦ h_int i.val i.property)
        (fun i ↦ h_mean i.val i.property)
  have h1 : (fun ω ↦ |∑ i : s, X i.val ω| ^ p) = fun ω ↦ |∑ i ∈ s, X i ω| ^ p := by
    ext ω; rw [Finset.sum_coe_sort s (fun i ↦ X i ω)]
  have h2 : ∑ i : s, ∫ ω, |X i.val ω| ^ p ∂μ = ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ :=
    Finset.sum_coe_sort s (fun i ↦ ∫ ω, |X i ω| ^ p ∂μ)
  rw [h1, h2] at hle
  exact hle

end IndependentVonBahr

end ProbabilityTheory

/-! ### Nontrivial non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def vbeFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def vbeFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_vbeFairCoinMeasure :
    IsProbabilityMeasure vbeFairCoinMeasure where
  measure_univ := by
    simp only [vbeFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_vbeFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂vbeFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [vbeFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def vbeRademacherDiff : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private lemma isMartingaleDifference_vbeRademacherDiff :
    MeasureTheory.IsMartingaleDifference vbeRademacherDiff vbeFairCoinFiltration
      vbeFairCoinMeasure := by
  let : IsProbabilityMeasure vbeFairCoinMeasure := isProbabilityMeasure_vbeFairCoinMeasure
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
    fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  cases n with
  | zero =>
    change vbeFairCoinMeasure[vbeRademacherDiff 0 | ⊥] =ᵐ[vbeFairCoinMeasure] 0
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by
      rw [integral_vbeFairCoinMeasure]; simp only [vbeRademacherDiff, Pi.zero_apply]; norm_num
  | succ k => rw [show vbeRademacherDiff (k + 1) = 0 by ext; rfl, condExp_zero]

private lemma not_isMartingaleDifference_vbeConstOne :
    ¬ MeasureTheory.IsMartingaleDifference (fun _ _ ↦ (1 : ℝ)) vbeFairCoinFiltration
      vbeFairCoinMeasure := by
  let : IsProbabilityMeasure vbeFairCoinMeasure := isProbabilityMeasure_vbeFairCoinMeasure
  intro hmd
  have h0 := hmd.condExp_ae_eq_zero 0
  rw [condExp_const (vbeFairCoinFiltration.le 0) (1 : ℝ)] at h0
  have hint1 : ∫ _b, (1 : ℝ) ∂vbeFairCoinMeasure = ∫ _b, (0 : ℝ) ∂vbeFairCoinMeasure :=
    integral_congr_ae h0
  rw [integral_vbeFairCoinMeasure, integral_zero] at hint1; norm_num at hint1

namespace MeasureTheory

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: the Rademacher
martingale-difference sequence `X_0(false) = -1`, `X_0(true) = 1`, `X_{n+1} = 0` satisfies
`IsMartingaleDifference X ℱ μ`, has nonzero `L^p` norm `∫ ω, |martingaleSum X T ω| ^ p ∂μ = 1`
for every `T ≥ 1` and `1 < p ≤ 2`, and attains equality in `integral_abs_martingaleSum_rpow_le`
at `p = 2`. -/
theorem exists_nontrivial_vonBahrEsseen_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ IsMartingaleDifference X ℱ μ ∧ X ≠ 0 ∧
      (∀ T ≥ 1, ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∫ ω, |martingaleSum X T ω| ^ p ∂μ = 1 ∧
        ∫ ω, |martingaleSum X T ω| ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ) ∧
      ∀ T ≥ 1,
        ∫ ω, |martingaleSum X T ω| ^ (2 : ℝ) ∂μ =
          (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ (2 : ℝ) ∂μ := by
  let : IsProbabilityMeasure vbeFairCoinMeasure := isProbabilityMeasure_vbeFairCoinMeasure
  have hne : vbeRademacherDiff ≠ 0 := by
    intro h0
    have h1 : vbeRademacherDiff 0 true = 0 := by rw [h0]; rfl
    norm_num [vbeRademacherDiff] at h1
  have hsum_val : ∀ T ≥ 1, ∀ b : Bool,
      martingaleSum vbeRademacherDiff T b = if b then 1 else -1 := fun T hT b ↦ by
    cases T with
    | zero => omega
    | succ m =>
      induction m with
      | zero => cases b <;> simp [martingaleSum_succ, vbeRademacherDiff]
      | succ k ih =>
        rw [martingaleSum_succ, ih (Nat.succ_pos _), vbeRademacherDiff, add_zero]
  have hint_sum : ∀ T ≥ 1, ∀ p : ℝ,
      ∫ ω, |martingaleSum vbeRademacherDiff T ω| ^ p ∂vbeFairCoinMeasure = 1 := fun T hT p ↦ by
    have hpt : ∀ b : Bool, |martingaleSum vbeRademacherDiff T b| ^ p = 1 := fun b ↦ by
      rw [hsum_val T hT b]; cases b <;> norm_num
    simp_rw [hpt]; rw [integral_vbeFairCoinMeasure]; norm_num
  have hint_term : ∀ p : ℝ,
      ∑ k ∈ Finset.range 1, ∫ ω, |vbeRademacherDiff k ω| ^ p ∂vbeFairCoinMeasure = 1 := by
    intro p
    have h0 : ∀ b : Bool, |vbeRademacherDiff 0 b| ^ p = 1 := fun b ↦ by
      cases b <;> simp [vbeRademacherDiff]
    simp_rw [Finset.range_one, Finset.sum_singleton, h0]
    rw [integral_vbeFairCoinMeasure]; norm_num
  have hint_range : ∀ T ≥ 1, ∀ p : ℝ, 1 < p →
      ∑ k ∈ Finset.range T, ∫ ω, |vbeRademacherDiff k ω| ^ p ∂vbeFairCoinMeasure = 1 := by
    intro T hT p hp₁
    cases T with
    | zero => omega
    | succ m =>
      induction m with
      | zero => exact hint_term p
      | succ k ih =>
        have hzero : ∀ ω : Bool, |vbeRademacherDiff (k + 1) ω| ^ p = 0 := fun ω ↦ by
          simp [vbeRademacherDiff, Real.zero_rpow (by linarith : p ≠ 0)]
        rw [Finset.sum_range_succ, ih (Nat.succ_pos _)]
        simp_rw [hzero]
        rw [integral_zero, add_zero]
  refine ⟨vbeFairCoinMeasure, vbeFairCoinFiltration, vbeRademacherDiff, inferInstance,
    isProbabilityMeasure_vbeFairCoinMeasure, isMartingaleDifference_vbeRademacherDiff, hne,
    fun T hT p hp₁ hp₂ ↦ ⟨hint_sum T hT p,
      isMartingaleDifference_vbeRademacherDiff.integral_abs_martingaleSum_rpow_le hp₁ hp₂
        fun _ _ ↦ Integrable.of_finite⟩,
    fun T hT ↦ ?_⟩
  rw [hint_sum T hT 2, hint_range T hT 2 one_lt_two]; norm_num

/-- Sharpness witness on `Bool` for the martingale-difference condition: the adapted integrable
constant process `X _ _ = 1` violates `IsMartingaleDifference`, and for every `1 < p ≤ 2` there
exists a horizon `T : ℕ` where `∫ ω, |martingaleSum X T ω| ^ p ∂μ` strictly exceeds
`2 ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ`. -/
theorem exists_not_isMartingaleDifference_vonBahrEsseen_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ X ∧
      (∀ (k : ℕ) (p : ℝ), Integrable (fun ω ↦ |X k ω| ^ p) μ) ∧ ¬ IsMartingaleDifference X ℱ μ ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        ∃ T : ℕ, (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂μ <
          ∫ ω, |martingaleSum X T ω| ^ p ∂μ := by
  let : IsProbabilityMeasure vbeFairCoinMeasure := isProbabilityMeasure_vbeFairCoinMeasure
  let X : ℕ → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨vbeFairCoinMeasure, vbeFairCoinFiltration, X, inferInstance,
    isProbabilityMeasure_vbeFairCoinMeasure, fun _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ Integrable.of_finite, not_isMartingaleDifference_vbeConstOne, fun p hp₁ _ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT1, hT⟩ := (htend.eventually (eventually_gt_atTop ((2 : ℝ) ^ (2 - p)))).and
    (Filter.eventually_ge_atTop (1 : ℕ)) |>.exists
  refine ⟨T, ?_⟩
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hlhs : ∑ k ∈ Finset.range T, ∫ ω, |X k ω| ^ p ∂vbeFairCoinMeasure = (T : ℝ) := by
    simp only [X, abs_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrhs : ∫ ω, |martingaleSum X T ω| ^ p ∂vbeFairCoinMeasure = (T : ℝ) ^ p := by
    have hsum : ∀ ω : Bool, |martingaleSum X T ω| ^ p = (T : ℝ) ^ p := fun ω ↦ by
      simp [martingaleSum_def, X]
    simp_rw [hsum, integral_vbeFairCoinMeasure]; ring
  rw [hlhs, hrhs]
  have hmul : (2 : ℝ) ^ (2 - p) * (T : ℝ) < (T : ℝ) ^ (p - 1) * (T : ℝ) :=
    mul_lt_mul_of_pos_right hT1 hTpos
  rwa [← Real.rpow_add_one hTpos.ne', sub_add_cancel] at hmul

end MeasureTheory

namespace Real

/-- Sharpness witness for the exponent upper bound `p ≤ 2` in
`Real.abs_add_rpow_le_of_one_lt_le_two`: for every `p > 2`, the scalar inequality fails at
`a = 1`, `b = 1`. -/
theorem exists_scalar_vonBahrEsseen_fails_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ a b : ℝ, |a| ^ p + p * Real.sign a * |a| ^ (p - 1) * b + (2 : ℝ) ^ (2 - p) * |b| ^ p <
      |a + b| ^ p := by
  refine ⟨1, 1, ?_⟩
  simp only [abs_one, Real.one_rpow, Real.sign_one, mul_one, one_add_one_eq_two,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hexp : Real.exp 1 < 4 := by
    have hle : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hinv : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      rw [Real.exp_neg] at hle
      have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      rw [inv_eq_one_div, le_div_iff₀ hpos] at hle
      linarith
    have hpow : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
    rw [← exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [div_lt_iff₀ zero_lt_two, mul_comm, ← Real.log_rpow zero_lt_two,
      Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num [hexp]
  have h2p : 4 * (1 + (p - 2) * Real.log 2) ≤ (2 : ℝ) ^ p := by
    have hsplit : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      calc
        (2 : ℝ) ^ p = (2 : ℝ) ^ ((2 : ℝ) + (p - 2)) := by ring_nf
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (p - 2) := Real.rpow_add two_pos _ _
        _ = 4 * (2 : ℝ) ^ (p - 2) := by norm_num
    rw [hsplit, Real.rpow_def_of_pos two_pos]
    have hlog_mul : Real.log 2 * (p - 2) = (p - 2) * Real.log 2 := mul_comm _ _
    have hexp_le : 1 + (p - 2) * Real.log 2 ≤ Real.exp (Real.log 2 * (p - 2)) := by
      rw [← hlog_mul, add_comm]
      exact Real.add_one_le_exp _
    exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hbound : 1 + p + (2 : ℝ) ^ (2 - p) < 4 * (1 + (p - 2) * Real.log 2) := by
    nlinarith
  exact hbound.trans_le h2p

end Real

namespace ProbabilityTheory

/-- Non-vacuity and `p ≤ 2`-sharpness witness on the nontrivial product fair-coin space
`Fin 2 → Bool`: two independent centered Rademacher variables satisfy `iIndepFun` and the bound
`iIndepFun.integral_abs_sum_rpow_le` for all `1 < p ≤ 2` (attaining equality at `p = 2`), while
for every `p > 2` their sum strictly violates the `2 ^ (2 - p)` bound. -/
theorem exists_iIndepFun_vonBahrEsseen_witness_and_counterexample_bool :
    ∃ (μ : Measure (Fin 2 → Bool)) (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure μ ∧ iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧ (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        0 < ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ ∧
        ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ ≤
          (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, |X i ω| ^ p ∂μ) ∧
      (∫ ω, |∑ i : Fin 2, X i ω| ^ (2 : ℝ) ∂μ =
        (2 : ℝ) ^ ((2 : ℝ) - 2) * ∑ i : Fin 2, ∫ ω, |X i ω| ^ (2 : ℝ) ∂μ) ∧
      ∀ p : ℝ, 2 < p →
        (2 : ℝ) ^ (2 - p) * ∑ i : Fin 2, ∫ ω, |X i ω| ^ p ∂μ <
          ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ := by
  let : IsProbabilityMeasure vbeFairCoinMeasure := isProbabilityMeasure_vbeFairCoinMeasure
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ vbeFairCoinMeasure)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ r (ω i)
  have hr_meas : Measurable r := Measurable.of_discrete
  have hind : iIndepFun X μ := iIndepFun.comp (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun _ ↦ r) (fun _ ↦ hr_meas)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hr_meas.comp (measurable_pi_apply i)
  have hX_mean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ by
    have hmap : Measure.map (fun ω : Fin 2 → Bool ↦ ω i) μ = vbeFairCoinMeasure :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ vbeFairCoinMeasure) i).map_eq
    change ∫ ω, r (ω i) ∂μ = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable hr_meas.aestronglyMeasurable, hmap,
      integral_vbeFairCoinMeasure]
    simp [r]
  have h_eval : ∀ p : ℝ, 0 < p → ∫ ω, |∑ i : Fin 2, X i ω| ^ p ∂μ = (2 : ℝ) ^ (p - 1) :=
    fun p hp ↦ by
    rw [integral_fintype Integrable.of_finite]
    have hpt : ∀ ω : Fin 2 → Bool, μ.real {ω} = 1 / 4 := fun ω ↦ by
      rw [Measure.real_def, Measure.pi_singleton]
      simp only [Fin.prod_univ_two, vbeFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases h0 : ω 0 <;> cases h1 : ω 1 <;>
        simp [Measure.dirac_apply', ENNReal.toReal_mul, ENNReal.toReal_inv] <;> norm_num
    simp_rw [hpt, smul_eq_mul, Fin.sum_univ_two]
    let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
      { toFun := fun q ↦ ![q.1, q.2]
        invFun := fun ω ↦ (ω 0, ω 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
    have h0 : ∀ q : Bool × Bool, e q 0 = q.1 := fun _ ↦ rfl
    have h1 : ∀ q : Bool × Bool, e q 1 = q.2 := fun _ ↦ rfl
    rw [← Fintype.sum_equiv e
      (fun q : Bool × Bool ↦ (1 / 4 : ℝ) * |X 0 (e q) + X 1 (e q)| ^ p)
      (fun ω : Fin 2 → Bool ↦ (1 / 4 : ℝ) * |X 0 ω + X 1 ω| ^ p)
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, X, r, h0, h1]
    norm_num [Real.zero_rpow hp.ne']
    rw [show (1 / 4 : ℝ) * (2 : ℝ) ^ p + (1 / 4 : ℝ) * (2 : ℝ) ^ p =
        (2 : ℝ) ^ p * (2 : ℝ) ^ (-1 : ℝ) by ring,
      ← Real.rpow_add two_pos, show p + -1 = p - 1 by ring]
  have h_sum_terms : ∀ p : ℝ, ∑ i : Fin 2, ∫ ω, |X i ω| ^ p ∂μ = 2 := fun p ↦ by
    have hterm : ∀ i : Fin 2, ∫ ω, |X i ω| ^ p ∂μ = 1 := fun i ↦ by
      have h1 : ∀ ω, |X i ω| ^ p = 1 := fun ω ↦ by cases hω : ω i <;> simp [X, r, hω]
      simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp [hterm]
  refine ⟨μ, X, inferInstance, inferInstance, hind, hX_meas, hX_mean,
    fun p hp₁ hp₂ ↦ ⟨?_, ?_⟩, ?_, fun p hp ↦ ?_⟩
  · rw [h_eval p (by linarith)]; exact Real.rpow_pos_of_pos two_pos _
  · exact hind.integral_abs_sum_rpow_le hp₁ hp₂ (fun i _ ↦ (hX_meas i).aemeasurable)
      (fun _ _ ↦ Integrable.of_finite) (fun i _ ↦ hX_mean i)
  · rw [h_eval 2 zero_lt_two, h_sum_terms 2]; norm_num
  · rw [h_eval p (by linarith), h_sum_terms p, show (2 : ℝ) ^ (2 - p) * 2 = (2 : ℝ) ^ (3 - p) by
      conv_rhs => rw [show (3 - p : ℝ) = (2 - p) + 1 by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

end ProbabilityTheory

end Witnesses
