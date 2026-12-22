module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Scaled Gaussian Moments, Symmetric Truncations, and Tail Bounds

This module develops scaled real and complex Gaussian moments on $\mathbb{R}$, $(0, \infty)$, and
symmetric intervals $[-\delta, \delta]$, together with the Gaussian tail moment function
`Real.gaussianTailMoment` ($I_{j,\delta}(n) = \int_\delta^\infty e^{-n u^2} u^{2j}\,\mathrm{d}u$),
its integration-by-parts recurrence, explicit exponential tail bounds, the elementary
polynomial-exponential maximum inequality `Real.pow_mul_exp_neg_mul_le`, and concrete evaluation
and sharpness witnesses.

## Main declarations

- `Real.integrable_exp_neg_mul_sq_mul_pow`, `Real.integrable_cexp_neg_mul_sq_mul_pow`:
  integrability of `u ↦ exp (-n * u ^ 2) * u ^ k` and its complex lift on `ℝ` for `0 < n`.
- `Real.integral_exp_neg_mul_sq_mul_pow_odd`, `Real.integral_Ioi_exp_neg_mul_sq_mul_pow_even`,
  `Real.integral_exp_neg_mul_sq_mul_pow_even`, `Real.integral_cexp_neg_mul_sq_mul_pow_odd`,
  `Real.integral_cexp_neg_mul_sq_mul_pow_even`: odd vanishing and Gamma evaluations on `(0, ∞)`
  and `ℝ`.
- `Real.gaussianTailMoment`, `Real.gaussianTailMoment_def`, `Real.gaussianTailMoment_zero`,
  `Real.gaussianTailMoment_nonneg`, `Real.gaussianTailMoment_pos`,
  `Real.gaussianTailMoment_le_full`, `Real.gaussianTailMoment_le_zero`,
  `Real.gaussianTailMoment_antitone`, `Real.gaussianTailMoment_strictAnti`:
  Gaussian tail moment $I_{j,\delta}(n)$, positivity, monotonicity, and full/half-line bounds.
- `Real.integral_neg_to_self_exp_neg_mul_sq_mul_pow_odd`,
  `Real.integral_neg_to_self_exp_neg_mul_sq_mul_pow_even`,
  `Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_odd`,
  `Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_even`,
  `Real.tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow`,
  `Real.tendsto_integral_neg_to_self_cexp_neg_mul_sq_mul_pow`,
  `Real.tendsto_gaussianTailMoment_atTop`:
  symmetric truncated Gaussian moments on $[-\delta, \delta]$ and convergence as $M \to +\infty$.
- `Real.gaussianTailMoment_succ`, `Real.gaussianTailMoment_zero_le`,
  `Real.gaussianTailMoment_le_of_le`, `Real.pow_mul_exp_neg_mul_le`,
  `Real.pow_mul_exp_neg_mul_self`:
  integration-by-parts recurrence, exponential tail bounds, and polynomial-exponential maximum.
- `Real.integral_exp_neg_mul_sq_mul_pow_zero`, `Real.integral_exp_neg_mul_sq_mul_sq`,
  `Real.gaussianTailMoment_zero_at_zero`, `Real.gaussianTailMoment_one_at_zero`,
  `Real.gaussianTailMoment_one_zero_zero`, `Real.gaussianTailMoment_one_one_zero`,
  `Real.exists_gaussianTailMoment_gt_of_lt`, `Real.exists_gaussianTailMoment_gt_of_lt_nat`:
  concrete moment evaluations at `j = 0, 1` and threshold sharpness witnesses.

## References

* Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang, R. Wong, *Error bounds for the asymptotic expansions
  of the Jacobi polynomials*, arXiv:2508.04520 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### Integrability and scaled full-line / half-line Gaussian moments -/

/-- For `0 < n` and `k : ℕ`, `u ↦ Real.exp (-n * u ^ 2) * u ^ k` is Lebesgue integrable on
`ℝ`. -/
theorem integrable_exp_neg_mul_sq_mul_pow {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Integrable (fun u : ℝ ↦ Real.exp (-n * u ^ 2) * u ^ k) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hn (s := (k : ℝ))
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] : (-1 : ℝ) < (k : ℝ))
  refine h.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [rpow_natCast, mul_comm]

/-- For `0 < n` and `k : ℕ`, `u ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k` is
Lebesgue integrable on `ℝ`. -/
theorem integrable_cexp_neg_mul_sq_mul_pow {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Integrable (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) := by
  have h : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k) =
      fun u : ℝ ↦ ((Real.exp (-n * u ^ 2) * u ^ k : ℝ) : ℂ) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [h]
  exact (integrable_exp_neg_mul_sq_mul_pow hn k).ofReal

/-- Every odd scaled Gaussian moment vanishes on `ℝ` for all `n : ℝ` and `k : ℕ`. -/
theorem integral_exp_neg_mul_sq_mul_pow_odd (n : ℝ) (k : ℕ) :
    ∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * k + 1) = 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-n * u ^ 2) * u ^ (2 * k + 1)
  have hneg : ∀ u : ℝ, f (-u) = -f u := fun u ↦ by
    dsimp [f]
    rw [neg_sq, (odd_two_mul_add_one k).neg_pow u]
    ring
  have hsym : (∫ u : ℝ, f u) = -∫ u : ℝ, f u := by
    calc
      ∫ u : ℝ, f u = ∫ u : ℝ, f (-u) := (integral_neg_eq_self f volume).symm
      _ = ∫ u : ℝ, -f u := integral_congr_ae (ae_of_all _ hneg)
      _ = -∫ u : ℝ, f u := integral_neg f
  linarith

/-- Half-line even scaled Gaussian moment on `(0, ∞)` for `0 < n`:
`∫ u in Set.Ioi 0, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / (2 * n ^ (j + 1 / 2))`. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_pow_even {n : ℝ} (hn : 0 < n) (j : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-n * u ^ 2) * u ^ (2 * j) =
      Real.Gamma ((j : ℝ) + 1 / 2) / (2 * n ^ ((j : ℝ) + 1 / 2)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * j : ℕ) : ℝ)) (b := n)
    two_pos (by linarith [(Nat.cast_nonneg (2 * j) : (0 : ℝ) ≤ (2 * j : ℕ))] :
      (-1 : ℝ) < ((2 * j : ℕ) : ℝ)) hn
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-n * u ^ 2) * u ^ (2 * j) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ ((2 * j : ℕ) : ℝ) * Real.exp (-n * u ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [rpow_natCast, rpow_two, mul_comm]
  have hexp : (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 := by
    push_cast
    ring
  have hneg_exp : -(((2 * j : ℕ) : ℝ) + 1) / 2 = -((j : ℝ) + 1 / 2) := by
    push_cast
    ring
  rw [hcongr, h, hexp, hneg_exp, rpow_neg hn.le]
  ring

/-- Full-line even scaled Gaussian moment on `ℝ` for `0 < n`:
`∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / n ^ (j + 1 / 2)`. -/
theorem integral_exp_neg_mul_sq_mul_pow_even {n : ℝ} (hn : 0 < n) (j : ℕ) :
    ∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * j) =
      Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j)
  have habs : ∀ u : ℝ, f |u| = f u := fun u ↦ by
    dsimp [f]
    rw [sq_abs, pow_mul, pow_mul, sq_abs]
  have htwo : ∫ u : ℝ, f u = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := by
    calc
      ∫ u : ℝ, f u = ∫ u : ℝ, f |u| := integral_congr_ae (ae_of_all _ fun u ↦ (habs u).symm)
      _ = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := integral_comp_abs
  rw [htwo, integral_Ioi_exp_neg_mul_sq_mul_pow_even hn j]
  ring

/-- Complex-valued odd scaled Gaussian moment on `ℝ` for all `n : ℝ` and `k : ℕ`. -/
theorem integral_cexp_neg_mul_sq_mul_pow_odd (n : ℝ) (k : ℕ) :
    ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * k + 1) = 0 := by
  have h : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * k + 1)) =
      fun u : ℝ ↦ ((Real.exp (-n * u ^ 2) * u ^ (2 * k + 1) : ℝ) : ℂ) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [h, integral_complex_ofReal, integral_exp_neg_mul_sq_mul_pow_odd n k, Complex.ofReal_zero]

/-- Complex-valued even scaled Gaussian moment on `ℝ` for `0 < n`. -/
theorem integral_cexp_neg_mul_sq_mul_pow_even {n : ℝ} (hn : 0 < n) (j : ℕ) :
    ∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j) =
      (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / ((n ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have h : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j)) =
      fun u : ℝ ↦ ((Real.exp (-n * u ^ 2) * u ^ (2 * j) : ℝ) : ℂ) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [h, integral_complex_ofReal, integral_exp_neg_mul_sq_mul_pow_even hn j, Complex.ofReal_div]

/-! ### Symmetric truncated Gaussian moments and tail integral -/

/-- The Gaussian tail moment `I_{j, δ}(n) = ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u ^ (2 * j)`.
-/
def gaussianTailMoment (n : ℝ) (j : ℕ) (δ : ℝ) : ℝ :=
  ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u ^ (2 * j)

/-- Defining formula for `Real.gaussianTailMoment`. -/
theorem gaussianTailMoment_def (n : ℝ) (j : ℕ) (δ : ℝ) :
    gaussianTailMoment n j δ = ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u ^ (2 * j) :=
  rfl

/-- At `δ = 0` with `0 < n`, `gaussianTailMoment n j 0` equals half the full-line moment. -/
@[simp]
theorem gaussianTailMoment_zero {n : ℝ} (hn : 0 < n) (j : ℕ) :
    gaussianTailMoment n j 0 = Real.Gamma ((j : ℝ) + 1 / 2) / (2 * n ^ ((j : ℝ) + 1 / 2)) := by
  rw [gaussianTailMoment_def, integral_Ioi_exp_neg_mul_sq_mul_pow_even hn j]

/-- Nonnegativity of `Real.gaussianTailMoment` for all `n`, `j`, and `δ`. -/
theorem gaussianTailMoment_nonneg (n : ℝ) (j : ℕ) (δ : ℝ) :
    0 ≤ gaussianTailMoment n j δ := by
  rw [gaussianTailMoment_def]
  refine setIntegral_nonneg measurableSet_Ioi fun u _ ↦ ?_
  have hsq : 0 ≤ u ^ (2 * j) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) j
  exact mul_nonneg (exp_pos _).le hsq

/-- Strict positivity of `Real.gaussianTailMoment` for `0 < n` and every `j : ℕ`, `δ : ℝ`. -/
theorem gaussianTailMoment_pos {n : ℝ} (hn : 0 < n) (j : ℕ) (δ : ℝ) :
    0 < gaussianTailMoment n j δ := by
  rw [gaussianTailMoment_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrable_exp_neg_mul_sq_mul_pow hn (2 * j)).integrableOn).2 ?_
  · filter_upwards with u
    rw [pow_mul]
    exact mul_nonneg (exp_pos _).le (pow_nonneg (sq_nonneg u) j)
  · let a : ℝ := max δ 0 + 1
    have hsub : Set.Ioo a (a + 1) ⊆
        Function.support (fun u : ℝ ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j)) ∩ Set.Ioi δ := by
      intro u hu
      have hu_pos : 0 < u := lt_of_le_of_lt (by dsimp [a]; positivity) hu.1
      have hu_gt : δ < u := lt_of_le_of_lt (by dsimp [a]; linarith [le_max_left δ 0]) hu.1
      exact ⟨Function.mem_support.2 (mul_ne_zero (exp_pos _).ne' (pow_ne_zero _ hu_pos.ne')),
        hu_gt⟩
    have hvol : (0 : ENNReal) < volume (Set.Ioo a (a + 1)) := by
      rw [Real.volume_Ioo]
      simp
    exact lt_of_lt_of_le hvol (measure_mono hsub)

/-- Full-line upper bound on `Real.gaussianTailMoment`: for `0 < n`, `j : ℕ`, and any `δ : ℝ`,
`gaussianTailMoment n j δ ≤ Γ(j + 1 / 2) / n ^ (j + 1 / 2)`. -/
theorem gaussianTailMoment_le_full {n : ℝ} (hn : 0 < n) (j : ℕ) (δ : ℝ) :
    gaussianTailMoment n j δ ≤ Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) := by
  rw [gaussianTailMoment_def, ← integral_exp_neg_mul_sq_mul_pow_even hn j]
  refine setIntegral_le_integral (integrable_exp_neg_mul_sq_mul_pow hn (2 * j))
    (ae_of_all _ fun u ↦ show 0 ≤ Real.exp (-n * u ^ 2) * u ^ (2 * j) from ?_)
  rw [pow_mul]
  exact mul_nonneg (exp_pos _).le (pow_nonneg (sq_nonneg u) j)

/-- Antitonicity of `δ ↦ gaussianTailMoment n j δ` on `ℝ` for `0 < n`. -/
theorem gaussianTailMoment_antitone {n : ℝ} (hn : 0 < n) (j : ℕ) :
    Antitone (gaussianTailMoment n j) := by
  intro δ₁ δ₂ hδ
  rw [gaussianTailMoment_def, gaussianTailMoment_def]
  refine setIntegral_mono_set (integrable_exp_neg_mul_sq_mul_pow hn (2 * j)).integrableOn
    (ae_of_all _ fun u ↦ show 0 ≤ Real.exp (-n * u ^ 2) * u ^ (2 * j) from ?_)
    (Filter.Eventually.of_forall (Ioi_subset_Ioi hδ))
  rw [pow_mul]
  exact mul_nonneg (exp_pos _).le (pow_nonneg (sq_nonneg u) j)

/-- Strict antitonicity of `δ ↦ gaussianTailMoment n j δ` on `ℝ` for `0 < n`. -/
theorem gaussianTailMoment_strictAnti {n : ℝ} (hn : 0 < n) (j : ℕ) :
    StrictAnti (gaussianTailMoment n j) := by
  intro δ₁ δ₂ hδ
  rw [gaussianTailMoment_def, gaussianTailMoment_def]
  have hint := (integrable_exp_neg_mul_sq_mul_pow hn (2 * j)).integrableOn (s := Set.Ioi δ₁)
  have hsplit : ∫ u in Set.Ioi δ₁, Real.exp (-n * u ^ 2) * u ^ (2 * j) =
      (∫ u in Set.Ioc δ₁ δ₂, Real.exp (-n * u ^ 2) * u ^ (2 * j)) +
        ∫ u in Set.Ioi δ₂, Real.exp (-n * u ^ 2) * u ^ (2 * j) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hδ.le)),
      Ioc_union_Ioi_eq_Ioi hδ.le]
  have hpos : 0 < ∫ u in Set.Ioc δ₁ δ₂, Real.exp (-n * u ^ 2) * u ^ (2 * j) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hint.mono_set Ioc_subset_Ioi_self)).2 ?_
    · filter_upwards with u
      rw [pow_mul]
      exact mul_nonneg (exp_pos _).le (pow_nonneg (sq_nonneg u) j)
    · have hsub : Set.Ioc δ₁ δ₂ \ {0} ⊆
          Function.support (fun u : ℝ ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j)) ∩ Set.Ioc δ₁ δ₂ := by
        intro u hu
        exact ⟨Function.mem_support.2 (mul_ne_zero (exp_pos _).ne' (pow_ne_zero _ hu.2)), hu.1⟩
      have hvol : volume (Set.Ioc δ₁ δ₂ \ ({0} : Set ℝ)) = volume (Set.Ioc δ₁ δ₂) :=
        measure_sdiff_null (measure_singleton 0)
      have hpos_vol : (0 : ENNReal) < volume (Set.Ioc δ₁ δ₂) := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_pos.2 (sub_pos.2 hδ)
      exact lt_of_lt_of_le (hvol ▸ hpos_vol) (measure_mono hsub)
  linarith

/-- Half-line upper bound on `Real.gaussianTailMoment`: for `0 < n` and `0 ≤ δ`,
`gaussianTailMoment n j δ ≤ Γ(j + 1 / 2) / (2 * n ^ (j + 1 / 2))`. -/
theorem gaussianTailMoment_le_zero {n : ℝ} (hn : 0 < n) (j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    gaussianTailMoment n j δ ≤ Real.Gamma ((j : ℝ) + 1 / 2) / (2 * n ^ ((j : ℝ) + 1 / 2)) :=
  (gaussianTailMoment_antitone hn j hδ).trans_eq (gaussianTailMoment_zero hn j)

/-- Symmetric truncated odd Gaussian moment vanishes on `(-δ)..δ` for all `n`, `j`, and `δ`. -/
theorem integral_neg_to_self_exp_neg_mul_sq_mul_pow_odd (n : ℝ) (j : ℕ) (δ : ℝ) :
    ∫ u in (-δ)..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j + 1) = 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j + 1)
  have hneg : ∀ u : ℝ, f (-u) = -f u := fun u ↦ by
    dsimp [f]
    rw [neg_sq, (odd_two_mul_add_one j).neg_pow u]
    ring
  have hcomp : ∫ u in (-δ)..δ, f u = ∫ u in (-δ)..δ, f (-u) := by
    simp [intervalIntegral.integral_comp_neg f]
  have hneg_int : ∫ u in (-δ)..δ, f (-u) = -∫ u in (-δ)..δ, f u := by
    rw [intervalIntegral.integral_congr (fun u _ ↦ hneg u), intervalIntegral.integral_neg]
  linarith

/-- Symmetric truncated even Gaussian moment on `(-δ)..δ` for `0 < n` and `0 ≤ δ`:
`∫ u in (-δ)..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / n ^ (j + 1 / 2) -
2 * gaussianTailMoment n j δ`. -/
theorem integral_neg_to_self_exp_neg_mul_sq_mul_pow_even {n : ℝ} (hn : 0 < n) (j : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ u in (-δ)..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j) =
      Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) - 2 * gaussianTailMoment n j δ := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j)
  have hint := integrable_exp_neg_mul_sq_mul_pow hn (2 * j)
  have h_even : ∀ u : ℝ, f (-u) = f u := fun u ↦ by
    dsimp [f]
    rw [neg_sq, pow_mul, pow_mul, neg_sq]
  have h_left : ∫ u in Set.Iic (-δ), f u = gaussianTailMoment n j δ := by
    calc
      ∫ u in Set.Iic (-δ), f u = ∫ u in Set.Ioi δ, f (-u) := (integral_comp_neg_Ioi δ f).symm
      _ = ∫ u in Set.Ioi δ, f u := setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ h_even u
      _ = gaussianTailMoment n j δ := rfl
  have h_right : ∫ u in Set.Ioi (-δ), f u =
      (∫ u in (-δ)..δ, f u) + gaussianTailMoment n j δ := by
    have hle : -δ ≤ δ := by linarith
    rw [← Ioc_union_Ioi_eq_Ioi hle, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.integrableOn.mono_set Ioc_subset_Ioi_self)
      (hint.integrableOn.mono_set (Ioi_subset_Ioi hle)),
      ← intervalIntegral.integral_of_le hle]
    rfl
  have h_split : ∫ u : ℝ, f u =
      (∫ u in Set.Ioi (-δ), f u) + ∫ u in Set.Iic (-δ), f u := by
    simpa only [compl_Ioi] using
      (integral_add_compl (s := Set.Ioi (-δ)) measurableSet_Ioi hint).symm
  have h_full := integral_exp_neg_mul_sq_mul_pow_even hn j
  change ∫ u : ℝ, f u = Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) at h_full
  linarith

/-- Complex-valued symmetric truncated odd Gaussian moment on `(-δ)..δ`. -/
theorem integral_neg_to_self_cexp_neg_mul_sq_mul_pow_odd (n : ℝ) (j : ℕ) (δ : ℝ) :
    ∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j + 1) = 0 := by
  have h : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j + 1)) =
      fun u : ℝ ↦ ((Real.exp (-n * u ^ 2) * u ^ (2 * j + 1) : ℝ) : ℂ) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [h, intervalIntegral.integral_ofReal,
    integral_neg_to_self_exp_neg_mul_sq_mul_pow_odd n j δ, Complex.ofReal_zero]

/-- Complex-valued symmetric truncated even Gaussian moment on `(-δ)..δ` for `0 < n` and
`0 ≤ δ`. -/
theorem integral_neg_to_self_cexp_neg_mul_sq_mul_pow_even {n : ℝ} (hn : 0 < n) (j : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ u in (-δ)..δ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j) =
      (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) / ((n ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) -
        2 * (gaussianTailMoment n j δ : ℂ) := by
  have h : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ (2 * j)) =
      fun u : ℝ ↦ ((Real.exp (-n * u ^ 2) * u ^ (2 * j) : ℝ) : ℂ) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [h, intervalIntegral.integral_ofReal,
    integral_neg_to_self_exp_neg_mul_sq_mul_pow_even hn j hδ]
  simp [Complex.ofReal_div]

/-- Convergence of the symmetric truncated Gaussian moments on `(-M)..M` to the full-line
Gaussian moment as `M → atTop` for `0 < n` and any `k : ℕ`. -/
theorem tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Tendsto (fun M : ℝ ↦ ∫ u in (-M)..M, Real.exp (-n * u ^ 2) * u ^ k)
      atTop (𝓝 (∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ k)) :=
  intervalIntegral_tendsto_integral (integrable_exp_neg_mul_sq_mul_pow hn k)
    tendsto_neg_atTop_atBot tendsto_id

/-- Complex counterpart of `Real.tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow`. -/
theorem tendsto_integral_neg_to_self_cexp_neg_mul_sq_mul_pow {n : ℝ} (hn : 0 < n) (k : ℕ) :
    Tendsto
      (fun M : ℝ ↦ ∫ u in (-M)..M, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k)
      atTop
      (𝓝 (∫ u : ℝ, Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k)) :=
  intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq_mul_pow hn k)
    tendsto_neg_atTop_atBot tendsto_id

/-- The Gaussian tail moment `gaussianTailMoment n j δ` vanishes as `δ → atTop` for `0 < n`. -/
theorem tendsto_gaussianTailMoment_atTop {n : ℝ} (hn : 0 < n) (j : ℕ) :
    Tendsto (gaussianTailMoment n j) atTop (𝓝 0) := by
  have hlim := tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow hn (2 * j)
  rw [integral_exp_neg_mul_sq_mul_pow_even hn j] at hlim
  have hcongr : ∀ᶠ M : ℝ in atTop,
      (Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) -
        ∫ u in (-M)..M, Real.exp (-n * u ^ 2) * u ^ (2 * j)) / 2 =
      gaussianTailMoment n j M := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [integral_neg_to_self_exp_neg_mul_sq_mul_pow_even hn j hM]
    ring
  have hsub : Tendsto
      (fun M : ℝ ↦ (Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) -
        ∫ u in (-M)..M, Real.exp (-n * u ^ 2) * u ^ (2 * j)) / 2)
      atTop (𝓝 ((Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2) -
        Real.Gamma ((j : ℝ) + 1 / 2) / n ^ ((j : ℝ) + 1 / 2)) / 2)) :=
    (tendsto_const_nhds.sub hlim).div_const 2
  rw [sub_self, zero_div] at hsub
  exact hsub.congr' hcongr

/-! ### Integration-by-parts recursion and tail bounds -/

/-- Integration-by-parts recursion for `Real.gaussianTailMoment`: for `0 < n`, `j : ℕ`, and
any `δ : ℝ`,
`gaussianTailMoment n (j + 1) δ = Real.exp (-n * δ ^ 2) * δ ^ (2 * j + 1) / (2 * n) +
((2 * j + 1) / (2 * n)) * gaussianTailMoment n j δ`. -/
theorem gaussianTailMoment_succ {n : ℝ} (hn : 0 < n) (j : ℕ) (δ : ℝ) :
    gaussianTailMoment n (j + 1) δ =
      Real.exp (-n * δ ^ 2) * δ ^ (2 * j + 1) / (2 * n) +
        ((2 * (j : ℝ) + 1) / (2 * n)) * gaussianTailMoment n j δ := by
  let F : ℝ → ℝ := fun u ↦ -(1 / (2 * n)) * (Real.exp (-n * u ^ 2) * u ^ (2 * j + 1))
  let f : ℝ → ℝ := fun u ↦ Real.exp (-n * u ^ 2) * u ^ (2 * (j + 1)) -
    ((2 * (j : ℝ) + 1) / (2 * n)) * (Real.exp (-n * u ^ 2) * u ^ (2 * j))
  have hderiv : ∀ u ∈ Set.Ici δ, HasDerivAt F (f u) u := fun u _ ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * j + 1))
        (((2 * j + 1 : ℕ) : ℝ) * u ^ (2 * j)) u := by
      simpa using hasDerivAt_pow (2 * j + 1) u
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-n * x ^ 2))
        (Real.exp (-n * u ^ 2) * (-n * (2 * u))) u := by
      simpa [mul_assoc] using (((hasDerivAt_pow 2 u).const_mul (-n)).exp)
    refine ((hexp.mul hpow).const_mul (-(1 / (2 * n)))).congr_deriv ?_
    dsimp [f]
    push_cast
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ u (2 * j + 1)]
    field_simp [hn.ne']
    ring
  have hint1 := (integrable_exp_neg_mul_sq_mul_pow hn (2 * (j + 1))).integrableOn (s := Set.Ioi δ)
  have hint2 := (integrable_exp_neg_mul_sq_mul_pow hn (2 * j)).integrableOn (s := Set.Ioi δ)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h_o := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hn ((2 * j + 1 : ℕ) : ℝ)
    have h_exp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0)))
    have h_prod : Tendsto (fun u : ℝ ↦ Real.exp (-n * u ^ 2) * u ^ (2 * j + 1)) atTop (𝓝 0) := by
      refine (h_o.tendsto_zero_of_tendsto h_exp0).congr fun u ↦ ?_
      rw [rpow_natCast, mul_comm]
    simpa [F] using h_prod.const_mul (-(1 / (2 * n)))
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hint1.sub (hint2.const_mul _)) htop
  rw [MeasureTheory.integral_sub hint1 (hint2.const_mul _),
    MeasureTheory.integral_const_mul] at heq
  change gaussianTailMoment n (j + 1) δ -
      ((2 * (j : ℝ) + 1) / (2 * n)) * gaussianTailMoment n j δ =
    0 - F δ at heq
  have hFδ : 0 - F δ = Real.exp (-n * δ ^ 2) * δ ^ (2 * j + 1) / (2 * n) := by
    dsimp [F]
    ring
  linarith

/-- Explicit exponential upper bound for the zeroth Gaussian tail moment: for `0 < n` and `0 < δ`,
`gaussianTailMoment n 0 δ ≤ Real.exp (-n * δ ^ 2) / (2 * n * δ)`. -/
theorem gaussianTailMoment_zero_le {n : ℝ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    gaussianTailMoment n 0 δ ≤ Real.exp (-n * δ ^ 2) / (2 * n * δ) := by
  let F : ℝ → ℝ := fun u ↦ -(1 / (2 * n)) * Real.exp (-n * u ^ 2)
  have hderiv : ∀ u ∈ Set.Ici δ, HasDerivAt F (Real.exp (-n * u ^ 2) * u) u := fun u _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-n * x ^ 2))
        (Real.exp (-n * u ^ 2) * (-n * (2 * u))) u := by
      simpa [mul_assoc] using (((hasDerivAt_pow 2 u).const_mul (-n)).exp)
    refine (hexp.const_mul (-(1 / (2 * n)))).congr_deriv ?_
    field_simp [hn.ne']
  have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-n * u ^ 2) * u) (Set.Ioi δ) := by
    simpa using (integrable_exp_neg_mul_sq_mul_pow hn 1).integrableOn (s := Set.Ioi δ)
  have hint0 := (integrable_exp_neg_mul_sq_mul_pow hn 0).integrableOn (s := Set.Ioi δ)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h_exp : Tendsto (fun u : ℝ ↦ Real.exp (-n * u ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (n := 2) (by norm_num)).const_mul_atTop_of_neg (neg_lt_zero.2 hn))
    simpa [F] using h_exp.const_mul (-(1 / (2 * n)))
  have heq : ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u =
      Real.exp (-n * δ ^ 2) / (2 * n) := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint1 htop
    simpa [F, neg_mul, neg_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hmono : gaussianTailMoment n 0 δ ≤
      δ⁻¹ * ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u := by
    rw [gaussianTailMoment_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hint0 (hint1.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
    have h_le : 1 ≤ δ⁻¹ * u := by
      rw [← div_eq_inv_mul, one_le_div hδ]
      exact hu.le
    calc
      Real.exp (-n * u ^ 2) * u ^ (2 * 0) = Real.exp (-n * u ^ 2) := by simp
      _ ≤ (δ⁻¹ * u) * Real.exp (-n * u ^ 2) := le_mul_of_one_le_left (exp_pos _).le h_le
      _ = δ⁻¹ * (Real.exp (-n * u ^ 2) * u) := by ring
  calc
    gaussianTailMoment n 0 δ ≤ δ⁻¹ * (Real.exp (-n * δ ^ 2) / (2 * n)) := heq ▸ hmono
    _ = Real.exp (-n * δ ^ 2) / (2 * n * δ) := by ring

/-- Inductive tail bound for `Real.gaussianTailMoment`: for `0 < δ < 1`, `j : ℕ`, and `n : ℝ`
satisfying `(j : ℝ) ≤ n` and `1 / (2 * δ) ≤ n`,
`gaussianTailMoment n j δ ≤ ((j : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2)`. -/
theorem gaussianTailMoment_le_of_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {j : ℕ} {n : ℝ}
    (hjn : (j : ℝ) ≤ n) (hnδ : 1 / (2 * δ) ≤ n) :
    gaussianTailMoment n j δ ≤ ((j : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hnδ
  induction j with
  | zero =>
    have hmul : 1 ≤ 2 * n * δ := by
      have h1 : 1 ≤ n * (2 * δ) := (div_le_iff₀ (by positivity : 0 < 2 * δ)).1 hnδ
      linarith
    have hdiv : Real.exp (-n * δ ^ 2) / (2 * n * δ) ≤ Real.exp (-n * δ ^ 2) :=
      div_le_self (exp_pos _).le hmul
    simpa using (gaussianTailMoment_zero_le hn_pos hδ0).trans hdiv
  | succ k ih =>
    have hk_le : (k : ℝ) ≤ n := le_trans (by exact_mod_cast Nat.le_succ k) hjn
    have hih := ih hk_le
    have hn_ge_one : (1 : ℝ) ≤ n :=
      le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) hjn
    have hrec := gaussianTailMoment_succ hn_pos k δ
    have hpow_le : δ ^ (2 * k + 1) ≤ δ := by
      calc
        δ ^ (2 * k + 1) = δ ^ (2 * k) * δ := by rw [pow_succ]
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ0.le hδ1.le) hδ0.le
        _ = δ := one_mul δ
    have hfirst : Real.exp (-n * δ ^ 2) * δ ^ (2 * k + 1) / (2 * n) ≤
        δ * Real.exp (-n * δ ^ 2) := by
      have h1 : δ ^ (2 * k + 1) / (2 * n) ≤ δ := by
        calc
          δ ^ (2 * k + 1) / (2 * n) ≤ δ / (2 * n) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
          _ ≤ δ := div_le_self hδ0.le (by linarith)
      calc
        Real.exp (-n * δ ^ 2) * δ ^ (2 * k + 1) / (2 * n) =
            (δ ^ (2 * k + 1) / (2 * n)) * Real.exp (-n * δ ^ 2) := by ring
        _ ≤ δ * Real.exp (-n * δ ^ 2) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    have hcoeff_le : (2 * (k : ℝ) + 1) / (2 * n) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 2 * n)]
      have h2 : 2 * ((k : ℝ) + 1) ≤ 2 * n := by
        push_cast at hjn
        linarith
      linarith
    have hsecond : ((2 * (k : ℝ) + 1) / (2 * n)) * gaussianTailMoment n k δ ≤
        ((k : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) := by
      have hstep : ((2 * (k : ℝ) + 1) / (2 * n)) * gaussianTailMoment n k δ ≤
          1 * (((k : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2)) :=
        mul_le_mul hcoeff_le hih (gaussianTailMoment_nonneg n k δ) zero_le_one
      linarith
    calc
      gaussianTailMoment n (k + 1) δ =
          Real.exp (-n * δ ^ 2) * δ ^ (2 * k + 1) / (2 * n) +
            ((2 * (k : ℝ) + 1) / (2 * n)) * gaussianTailMoment n k δ := hrec
      _ ≤ δ * Real.exp (-n * δ ^ 2) + ((k : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) :=
          add_le_add hfirst hsecond
      _ = (((k + 1 : ℕ) : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) := by
          push_cast
          ring

/-- Sharp global upper bound on `t ^ p * Real.exp (-a * t)` for `p : ℕ`, `0 < a`, and `0 ≤ t`:
`t ^ p * Real.exp (-a * t) ≤ (p / (a * Real.exp 1)) ^ p`. -/
theorem pow_mul_exp_neg_mul_le (p : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ p * Real.exp (-a * t) ≤ ((p : ℝ) / (a * Real.exp 1)) ^ p := by
  cases p with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
    exact Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg ha.le ht))
  | succ m =>
    let p : ℕ := m + 1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    let y : ℝ := a * t / (p : ℝ)
    have hy_nonneg : 0 ≤ y := by positivity
    have hy_le : y * Real.exp (-y) ≤ Real.exp (-1) := mul_exp_neg_le_exp_neg_one y
    have hpow : (y * Real.exp (-y)) ^ p ≤ (Real.exp (-1)) ^ p :=
      pow_le_pow_left₀ (mul_nonneg hy_nonneg (exp_pos _).le) hy_le p
    have hexp_pow : (Real.exp (-y)) ^ p = Real.exp (-a * t) := by
      rw [← exp_natCast_mul]
      congr 1
      dsimp [y]
      field_simp [hp_pos.ne']
    have hy_pow : y ^ p = (a / (p : ℝ)) ^ p * t ^ p := by
      rw [show y = (a / (p : ℝ)) * t by dsimp [y]; ring, mul_pow]
    rw [mul_pow, hy_pow, hexp_pow, mul_assoc] at hpow
    have hscale : 0 < ((p : ℝ) / a) ^ p := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow hscale.le
    have hcancel : ((p : ℝ) / a) ^ p * (a / (p : ℝ)) ^ p = 1 := by
      rw [← mul_pow]
      have h1 : ((p : ℝ) / a) * (a / (p : ℝ)) = 1 := by field_simp [ha.ne', hp_pos.ne']
      rw [h1, one_pow]
    calc
      t ^ p * Real.exp (-a * t) =
          ((p : ℝ) / a) ^ p * ((a / (p : ℝ)) ^ p * (t ^ p * Real.exp (-a * t))) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ((p : ℝ) / a) ^ p * (Real.exp (-1)) ^ p := hmul
      _ = ((p : ℝ) / (a * Real.exp 1)) ^ p := by
        rw [← mul_pow, exp_neg, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

/-- Exact attainment of `Real.pow_mul_exp_neg_mul_le` at `t = p / a` for `p : ℕ` and `0 < a`. -/
theorem pow_mul_exp_neg_mul_self (p : ℕ) {a : ℝ} (ha : 0 < a) :
    ((p : ℝ) / a) ^ p * Real.exp (-a * ((p : ℝ) / a)) = ((p : ℝ) / (a * Real.exp 1)) ^ p := by
  cases p with
  | zero => simp
  | succ m =>
    have harg : -a * (((m + 1 : ℕ) : ℝ) / a) = -((m + 1 : ℕ) : ℝ) := by
      field_simp [ha.ne']
    rw [harg, ← neg_one_mul (((m + 1 : ℕ) : ℝ)), mul_comm (-1 : ℝ), exp_natCast_mul, ← mul_pow,
      exp_neg, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

/-! ### Concrete moment evaluations and sharpness witnesses -/

/-- Positive full-line moment evaluation at `j = 0` for `0 < n`:
`∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * 0) = √π / √n`. -/
theorem integral_exp_neg_mul_sq_mul_pow_zero {n : ℝ} (hn : 0 < n) :
    ∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * 0) = Real.sqrt Real.pi / Real.sqrt n := by
  rw [integral_exp_neg_mul_sq_mul_pow_even hn 0]
  simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]

/-- Positive full-line moment evaluation at `j = 1` for `0 < n`:
`∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ 2 = √π / (2 * n * √n)`. -/
theorem integral_exp_neg_mul_sq_mul_sq {n : ℝ} (hn : 0 < n) :
    ∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ 2 = Real.sqrt Real.pi / (2 * n * Real.sqrt n) := by
  have h := integral_exp_neg_mul_sq_mul_pow_even hn 1
  simp only [Nat.mul_one, Nat.cast_one] at h
  have hG : Real.Gamma ((1 : ℝ) + 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hn_pow : n ^ ((1 : ℝ) + 1 / 2) = n * Real.sqrt n := by
    rw [Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h, hG, hn_pow]
  ring

/-- Half-line tail moment evaluation at `j = 0`, `δ = 0` for `0 < n`. -/
theorem gaussianTailMoment_zero_at_zero {n : ℝ} (hn : 0 < n) :
    gaussianTailMoment n 0 0 = Real.sqrt Real.pi / (2 * Real.sqrt n) := by
  rw [gaussianTailMoment_zero hn 0]
  simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]

/-- Half-line tail moment evaluation at `j = 1`, `δ = 0` for `0 < n`. -/
theorem gaussianTailMoment_one_at_zero {n : ℝ} (hn : 0 < n) :
    gaussianTailMoment n 1 0 = Real.sqrt Real.pi / (4 * n * Real.sqrt n) := by
  rw [gaussianTailMoment_zero hn 1]
  have hG : Real.Gamma ((1 : ℝ) + 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hn_pow : n ^ ((1 : ℝ) + 1 / 2) = n * Real.sqrt n := by
    rw [Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]
  simp only [Nat.cast_one]
  rw [hG, hn_pow]
  ring

/-- Unit-parameter evaluation at `j = 0`, `δ = 0`: `gaussianTailMoment 1 0 0 = √π / 2`. -/
theorem gaussianTailMoment_one_zero_zero :
    gaussianTailMoment 1 0 0 = Real.sqrt Real.pi / 2 := by
  simpa using gaussianTailMoment_zero_at_zero one_pos

/-- Unit-parameter evaluation at `j = 1`, `δ = 0`: `gaussianTailMoment 1 1 0 = √π / 4`. -/
theorem gaussianTailMoment_one_one_zero :
    gaussianTailMoment 1 1 0 = Real.sqrt Real.pi / 4 := by
  simpa using gaussianTailMoment_one_at_zero one_pos

/-- Sharpness witness for the threshold `1 / (2 * δ) ≤ n` in `Real.gaussianTailMoment_le_of_le`:
when `n < 1 / (2 * δ)`, the bound `gaussianTailMoment n j δ ≤ ((j : ℝ) * δ + 1) * exp (-n * δ ^ 2)`
can fail (witnessed at `n = 1 / 16`, `j = 0`, `δ = 1 / 2`). -/
theorem exists_gaussianTailMoment_gt_of_lt :
    ∃ (n : ℝ) (j : ℕ) (δ : ℝ),
      0 < n ∧ 0 < δ ∧ δ < 1 ∧ (j : ℝ) ≤ n ∧ n < 1 / (2 * δ) ∧
        ((j : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) < gaussianTailMoment n j δ := by
  refine ⟨1 / 16, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hint := (integrable_exp_neg_mul_sq_mul_pow (n := (1 / 16 : ℝ)) (by norm_num) 0).integrableOn
    (s := Set.Ioi (1 / 2 : ℝ))
  have hsub : Set.Ioc (1 / 2 : ℝ) (5 / 2) ⊆ Set.Ioi (1 / 2 : ℝ) :=
    fun u hu ↦ hu.1
  have hconst : (39 / 64 : ℝ) * (volume.real (Set.Ioc (1 / 2 : ℝ) (5 / 2))) ≤
      ∫ u in Set.Ioc (1 / 2 : ℝ) (5 / 2), Real.exp (-(1 / 16 : ℝ) * u ^ 2) * u ^ (2 * 0) := by
    refine setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne (fun u hu ↦ ?_)
      (hint.mono_set hsub)
    simp only [Nat.mul_zero, pow_zero, mul_one]
    have hu2 : u ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
    have harg : -(25 / 64 : ℝ) ≤ -(1 / 16 : ℝ) * u ^ 2 := by linarith
    have hexp : (39 / 64 : ℝ) ≤ Real.exp (-(25 / 64 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(25 / 64 : ℝ))]
    exact hexp.trans (Real.exp_le_exp.2 harg)
  have hvol : volume.real (Set.Ioc (1 / 2 : ℝ) (5 / 2)) = 2 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have h_le : (∫ u in Set.Ioc (1 / 2 : ℝ) (5 / 2),
        Real.exp (-(1 / 16 : ℝ) * u ^ 2) * u ^ (2 * 0)) ≤
      gaussianTailMoment (1 / 16) 0 (1 / 2) := by
    rw [gaussianTailMoment_def]
    refine setIntegral_mono_set hint (ae_of_all _ fun u ↦ ?_) hsub.eventuallySubset
    simp only [Nat.mul_zero, pow_zero, mul_one]
    exact (exp_pos _).le
  have hrhs : ((0 : ℝ) * (1 / 2) + 1) * Real.exp (-(1 / 16 : ℝ) * (1 / 2) ^ 2) ≤ 1 := by
    simp only [zero_mul, zero_add, one_mul]
    exact Real.exp_le_one_iff.2 (by norm_num)
  rw [hvol] at hconst
  linarith

/-- Sharpness witness for the threshold `(j : ℝ) ≤ n` in `Real.gaussianTailMoment_le_of_le`:
even when `1 / (2 * δ) ≤ n`, the bound can fail if `n < (j : ℝ)` (witnessed at `n = 1`, `j = 10`,
`δ = 1 / 2`). -/
theorem exists_gaussianTailMoment_gt_of_lt_nat :
    ∃ (n : ℝ) (j : ℕ) (δ : ℝ),
      0 < n ∧ 0 < δ ∧ δ < 1 ∧ 1 / (2 * δ) ≤ n ∧ n < (j : ℝ) ∧
        ((j : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2) < gaussianTailMoment n j δ := by
  refine ⟨1, 10, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hint := (integrable_exp_neg_mul_sq_mul_pow (n := (1 : ℝ)) one_pos 20).integrableOn
    (s := Set.Ioi (1 / 2 : ℝ))
  have hsub : Set.Ioc (3 / 2 : ℝ) 2 ⊆ Set.Ioi (1 / 2 : ℝ) :=
    fun _ hu ↦ lt_trans (by norm_num) hu.1
  let c : ℝ := (1 / 256 : ℝ) * (3 / 2 : ℝ) ^ 20
  have hexp4 : (1 / 256 : ℝ) ≤ Real.exp (-4) := by
    have h4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hpow16 : (3 / 4 : ℝ) ^ 16 ≤ Real.exp (-4) := by
      calc
        (3 / 4 : ℝ) ^ 16 ≤ (Real.exp (-(1 / 4 : ℝ))) ^ 16 := pow_le_pow_left₀ (by norm_num) h4 16
        _ = Real.exp (-4) := by
          rw [← exp_natCast_mul]
          norm_num
    have hnum : (1 / 256 : ℝ) ≤ (3 / 4 : ℝ) ^ 16 := by norm_num
    exact hnum.trans hpow16
  have hconst : c * (volume.real (Set.Ioc (3 / 2 : ℝ) 2)) ≤
      ∫ u in Set.Ioc (3 / 2 : ℝ) 2, Real.exp (-(1 : ℝ) * u ^ 2) * u ^ (2 * 10) := by
    refine setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne (fun u hu ↦ ?_)
      (hint.mono_set hsub)
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    have hexp_le : (1 / 256 : ℝ) ≤ Real.exp (-(1 : ℝ) * u ^ 2) :=
      hexp4.trans (Real.exp_le_exp.2 (by linarith))
    have hpow_le : (3 / 2 : ℝ) ^ 20 ≤ u ^ (2 * 10) :=
      pow_le_pow_left₀ (by norm_num) hu.1.le 20
    exact mul_le_mul hexp_le hpow_le (by positivity) (by positivity)
  have hvol : volume.real (Set.Ioc (3 / 2 : ℝ) 2) = 1 / 2 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have h_le : (∫ u in Set.Ioc (3 / 2 : ℝ) 2, Real.exp (-(1 : ℝ) * u ^ 2) * u ^ (2 * 10)) ≤
      gaussianTailMoment 1 10 (1 / 2) := by
    rw [gaussianTailMoment_def]
    refine setIntegral_mono_set hint
      (ae_of_all _ fun u ↦ show 0 ≤ Real.exp (-(1 : ℝ) * u ^ 2) * u ^ (2 * 10) from ?_)
      hsub.eventuallySubset
    rw [pow_mul]
    exact mul_nonneg (exp_pos _).le (pow_nonneg (sq_nonneg u) 10)
  have hc_gt : (6 : ℝ) < c * (1 / 2) := by
    dsimp [c]
    norm_num
  have hrhs : (((10 : ℕ) : ℝ) * (1 / 2) + 1) * Real.exp (-(1 : ℝ) * (1 / 2) ^ 2) ≤ 6 := by
    have hexp_le : Real.exp (-(1 : ℝ) * (1 / 2) ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  rw [hvol] at hconst
  linarith

end Real

end
