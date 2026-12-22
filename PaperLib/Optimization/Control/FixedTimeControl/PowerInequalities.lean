/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Inequalities and Radial Basis Feature Bounds for Fixed-Time Control

Elementary real-power difference bounds, mean-value integral inequalities, finite-sum `L^p` norm
comparisons, odd-denominator signed powers, radial basis function (RBF) neural network kernel
bounds, and sharpness witnesses:

1. **Power difference bounds**: `PaperLib.Real.abs_rpow_sub_ge_abs_rpow_sub` and
   `PaperLib.Real.rpow_sub_ge_rpow_sub` establishing `|x₂| ^ p - x₁ ^ p ≤ |x₁ - x₂| ^ p` and
   `x₂ ^ p - x₁ ^ p ≤ (x₁ - x₂) ^ p` for `0 < x₁`, `x₂ ≤ x₁`, and `1 < p`.
2. **Mean-value power integral inequality**: `PaperLib.Real.mul_sub_le_div_rpow_sub_nonneg` and
   `PaperLib.Real.mul_sub_le_div_rpow_sub` establishing
   `x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p))` for `0 < p`,
   `0 ≤ x₁`, and `0 ≤ x₂` (or `0 < x₂`).
3. **Finite-sum power comparisons**: `PaperLib.Real.sum_abs_rpow_le` and
   `PaperLib.Fin.sum_abs_rpow_le` bounding `(∑ i ∈ s, |x i|) ^ p` by
   `max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p` for all `0 < p`.
4. **Odd-denominator signed power**: `PaperLib.Real.signedRpow`, `PaperLib.Real.signedRpow_def`,
   `@[simp]` evaluation lemmas (`PaperLib.Real.signedRpow_zero`, `PaperLib.Real.signedRpow_neg`,
   `PaperLib.Real.signedRpow_nonneg`, `PaperLib.Real.signedRpow_nonpos`),
   `PaperLib.Real.mul_signedRpow_eq_abs_rpow`, `PaperLib.Real.rpow_sub_ge_signedRpow_sub`,
   `PaperLib.Real.mul_sub_signedRpow_le`, `PaperLib.Real.sub_rpow_mul_signedRpow_le`, and
   `PaperLib.Real.mul_sub_abs_rpow_le`.
5. **RBF neural network feature bounds**: `PaperLib.Optimization.rbfKernel`,
   `PaperLib.Optimization.rbfFeatureVec`, `PaperLib.Optimization.rbfKernel_pos`,
   `PaperLib.Optimization.rbfKernel_le_one`, `PaperLib.Optimization.norm_rbfFeatureVec_le`, and
   `PaperLib.Optimization.abs_inner_rbfFeatureVec_add_le`.
6. **Sharpness results**: positive and negative witnesses demonstrating sharpness of `1 < p` in
   `PaperLib.Real.rpow_sub_ge_rpow_sub`, `0 ≤ x₁` in `PaperLib.Real.mul_sub_le_div_rpow_sub`, and
   `max ((s.card : ℝ) ^ (p - 1)) 1` in `PaperLib.Real.sum_abs_rpow_le`.

## Main definitions

- `PaperLib.Real.signedRpow`: odd-denominator signed power `x ↦ sign(x) * |x| ^ (m / n)`.
- `PaperLib.Optimization.rbfKernel`: Gaussian radial basis function kernel.
- `PaperLib.Optimization.rbfFeatureVec`: Gaussian RBF neural network feature vector in
  `EuclideanSpace ℝ (Fin N)`.

## Main results

- `PaperLib.Real.abs_rpow_sub_ge_abs_rpow_sub`, `PaperLib.Real.rpow_sub_ge_rpow_sub`.
- `PaperLib.Real.mul_sub_le_div_rpow_sub_nonneg`, `PaperLib.Real.mul_sub_le_div_rpow_sub`.
- `PaperLib.Real.sum_abs_rpow_le`, `PaperLib.Fin.sum_abs_rpow_le`.
- `PaperLib.Real.signedRpow_def`, `PaperLib.Real.signedRpow_zero`, `PaperLib.Real.signedRpow_neg`,
  `PaperLib.Real.signedRpow_nonneg`, `PaperLib.Real.signedRpow_nonpos`,
  `PaperLib.Real.mul_signedRpow_eq_abs_rpow`, `PaperLib.Real.rpow_sub_ge_signedRpow_sub`,
  `PaperLib.Real.mul_sub_signedRpow_le`, `PaperLib.Real.sub_rpow_mul_signedRpow_le`,
  `PaperLib.Real.mul_sub_abs_rpow_le`.
- `PaperLib.Optimization.rbfKernel_def`, `PaperLib.Optimization.rbfKernel_pos`,
  `PaperLib.Optimization.rbfKernel_le_one`, `PaperLib.Optimization.rbfFeatureVec_def`,
  `PaperLib.Optimization.rbfFeatureVec_apply`, `PaperLib.Optimization.norm_rbfFeatureVec_le`,
  `PaperLib.Optimization.abs_inner_rbfFeatureVec_add_le`.
- `PaperLib.Real.rpow_sub_ge_rpow_sub_sharp_pos`, `PaperLib.Real.rpow_sub_ge_rpow_sub_sharp_neg`,
  `PaperLib.Real.mul_sub_le_div_rpow_sub_sharp_pos`,
  `PaperLib.Real.mul_sub_le_div_rpow_sub_sharp_neg`,
  `PaperLib.Real.sum_abs_rpow_le_sharp_pos_gt_one`,
  `PaperLib.Real.sum_abs_rpow_le_sharp_pos_lt_one`,
  `PaperLib.Real.sum_abs_rpow_le_sharp_neg_one`,
  `PaperLib.Real.sum_abs_rpow_le_sharp_neg_card_rpow`.

## References

- S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM Journal on Control and Optimization **38** (2000), 751–766.
  DOI: `10.1137/s0363012997321358`.
- S. E. Parsegov, A. E. Polyakov, and P. S. Shcherbakov, *Nonlinear fixed-time control protocol
  for uniform allocation of agents on a segment*, Doklady Mathematics **87** (2013), 133–136.
  DOI: `10.1134/s106456241301033x`.
- B. Xu, Y. Liang, Y.-X. Li, and Z. Hou, *Adaptive command filtered fixed-time control of
  nonlinear systems with input quantization*, Applied Mathematics and Computation **427** (2022),
  127186. DOI: `10.1016/j.amc.2022.127186`.
- S. Sastry, *Nonlinear Systems*, Springer, New York, 1999. DOI: `10.1007/978-1-4757-3108-8`.
- F. H. Clarke, Yu. S. Ledyaev, R. J. Stern, and P. R. Wolenski, *Nonsmooth Analysis and Control
  Theory*, Springer, New York, 1998. DOI: `10.1007/b97650`.
- A. C. J. Luo, *Discontinuous Dynamical Systems*, Springer-Verlag, Berlin, 2012.
  DOI: `10.1007/978-3-642-22461-4`.
* Chaoqun Guo, Jiangping Hu, Jiasheng Hao, Sergej Celikovsky, Xiaoming Hu, *Fixed-time safe
  tracking control of uncertain high-order nonlinear pure-feedback systems via unified
  transformation functions*, arXiv:2305.00505 (2023) (source licensed under CC BY 4.0).

## Tags

power inequalities, signed power, radial basis functions, fixed-time control
-/

public section

namespace PaperLib

namespace Real

/-! ### Power Difference Bounds -/

/-- For `0 < x₁`, `x₂ ≤ x₁`, and `1 < p`, the `p`-th power of the gap bounds the difference of
absolute-value powers: `|x₂| ^ p - x₁ ^ p ≤ |x₁ - x₂| ^ p`. -/
theorem abs_rpow_sub_ge_abs_rpow_sub {x₁ x₂ p : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ ≤ x₁)
    (hp : 1 < p) : |x₂| ^ p - x₁ ^ p ≤ |x₁ - x₂| ^ p := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  have hx₁_nn : 0 ≤ x₁ ^ p := _root_.Real.rpow_nonneg hx₁.le p
  have hgap_nn : 0 ≤ |x₁ - x₂| ^ p := _root_.Real.rpow_nonneg (abs_nonneg _) p
  rcases le_or_gt 0 x₂ with hx₂_nn | hx₂_neg
  · have hle : |x₂| ^ p ≤ x₁ ^ p := by
      rw [abs_of_nonneg hx₂_nn]
      exact _root_.Real.rpow_le_rpow hx₂_nn hx₂ hp₀
    linarith
  · have habs : |x₂| ≤ |x₁ - x₂| := by
      rw [abs_of_neg hx₂_neg, abs_of_nonneg (sub_nonneg.mpr hx₂)]
      linarith
    have hpow : |x₂| ^ p ≤ |x₁ - x₂| ^ p := _root_.Real.rpow_le_rpow (abs_nonneg x₂) habs hp₀
    linarith

/-- For `0 < x₁`, `x₂ ≤ x₁`, and `1 < p`, `x₂ ^ p - x₁ ^ p ≤ (x₁ - x₂) ^ p`. -/
theorem rpow_sub_ge_rpow_sub {x₁ x₂ p : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ ≤ x₁) (hp : 1 < p) :
    x₂ ^ p - x₁ ^ p ≤ (x₁ - x₂) ^ p := by
  have hle_abs : x₂ ^ p ≤ |x₂| ^ p :=
    (le_abs_self _).trans (_root_.Real.abs_rpow_le_abs_rpow x₂ p)
  have habs := abs_rpow_sub_ge_abs_rpow_sub hx₁ hx₂ hp
  rw [abs_of_nonneg (sub_nonneg.mpr hx₂)] at habs
  linarith

/-! ### Mean-Value Power Integral Inequality -/

/-- For `0 < p`, `0 ≤ x₁`, and `0 ≤ x₂`,
`x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p))`. -/
theorem mul_sub_le_div_rpow_sub_nonneg {p x₁ x₂ : ℝ} (hp : 0 < p) (hx₁ : 0 ≤ x₁)
    (hx₂ : 0 ≤ x₂) :
    x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p)) := by
  let f : ℝ → ℝ := fun t ↦ (1 + p)⁻¹ * t ^ (1 + p)
  have hp1 : 1 ≤ 1 + p := by linarith
  have hne : 1 + p ≠ 0 := by linarith
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ p) t := fun t ↦ by
    have h := (_root_.Real.hasDerivAt_rpow_const (Or.inr hp1) (x := t)).const_mul (1 + p)⁻¹
    simpa [f, inv_mul_cancel_left₀ hne, add_sub_cancel_left] using h
  have hcont : ∀ a b : ℝ, ContinuousOn f (Set.Icc a b) :=
    fun a b t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hdiff : ∀ a b : ℝ, ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ p) t :=
    fun a b t _ ↦ hderiv t
  have hrhs : (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p)) = f x₂ - f x₁ := by
    simp only [f, one_div]
    ring
  rw [hrhs]
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope f (fun t ↦ t ^ p) hlt (hcont x₁ x₂) (hdiff x₁ x₂)
    have hxp : x₁ ^ p ≤ c ^ p := _root_.Real.rpow_le_rpow hx₁ hc.1.le hp.le
    have hsub : 0 < x₂ - x₁ := sub_pos.mpr hlt
    calc x₁ ^ p * (x₂ - x₁)
        ≤ c ^ p * (x₂ - x₁) := mul_le_mul_of_nonneg_right hxp hsub.le
      _ = f x₂ - f x₁ := by rw [hslope, div_mul_cancel₀ _ hsub.ne']
  · simp
  · obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope f (fun t ↦ t ^ p) hgt (hcont x₂ x₁) (hdiff x₂ x₁)
    have hxp : c ^ p ≤ x₁ ^ p := _root_.Real.rpow_le_rpow (hx₂.trans hc.1.le) hc.2.le hp.le
    have hsub : 0 < x₁ - x₂ := sub_pos.mpr hgt
    have hle : f x₁ - f x₂ ≤ x₁ ^ p * (x₁ - x₂) := by
      calc f x₁ - f x₂
          = c ^ p * (x₁ - x₂) := by rw [hslope, div_mul_cancel₀ _ hsub.ne']
        _ ≤ x₁ ^ p * (x₁ - x₂) := mul_le_mul_of_nonneg_right hxp hsub.le
    linarith

/-- For `0 < p`, `0 ≤ x₁`, and `0 < x₂`,
`x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p))`. -/
theorem mul_sub_le_div_rpow_sub {p x₁ x₂ : ℝ} (hp : 0 < p) (hx₁ : 0 ≤ x₁) (hx₂ : 0 < x₂) :
    x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p)) :=
  mul_sub_le_div_rpow_sub_nonneg hp hx₁ hx₂.le

/-! ### Finite-Sum Power Comparisons -/

private lemma rpow_sum_le_sum_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp [_root_.Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (_root_.Real.rpow_add_le_add_rpow hfa hfs hp₀.le hp₁).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

/-- For any finite set `s : Finset ι`, `x : ι → ℝ`, and `0 < p`,
`(∑ i ∈ s, |x i|) ^ p ≤ max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p`. -/
theorem sum_abs_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, |x i|) ^ p ≤ max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ _root_.Real.rpow_nonneg (abs_nonneg _) p
  rcases le_or_gt 1 p with hp1 | hp1
  · exact (_root_.Real.rpow_sum_le_const_mul_sum_rpow s x hp1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn)
  · have hsub := rpow_sum_le_sum_rpow_of_nonneg s (fun i _ ↦ abs_nonneg (x i)) hp hp1.le
    calc (∑ i ∈ s, |x i|) ^ p
        ≤ ∑ i ∈ s, |x i| ^ p := hsub
      _ = 1 * ∑ i ∈ s, |x i| ^ p := (one_mul _).symm
      _ ≤ max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn

end Real

namespace Fin

/-- For any `x : Fin n → ℝ` and `0 < p`,
`(∑ i, |x i|) ^ p ≤ max ((n : ℝ) ^ (p - 1)) 1 * ∑ i, |x i| ^ p`. -/
theorem sum_abs_rpow_le {n : ℕ} (x : Fin n → ℝ) {p : ℝ} (hp : 0 < p) :
    (∑ i, |x i|) ^ p ≤ max ((n : ℝ) ^ (p - 1)) 1 * ∑ i, |x i| ^ p := by
  simpa only [Finset.card_univ, Fintype.card_fin] using Real.sum_abs_rpow_le Finset.univ x hp

end Fin

namespace Real

/-! ### Odd-Denominator Signed Power -/

/-- Odd-denominator signed power `x ↦ sign(x) * |x| ^ (m / n)`, defined as
`x ^ ((m : ℝ) / n)` when `0 ≤ x` and `-((-x) ^ ((m : ℝ) / n))` when `x < 0`. -/
noncomputable def signedRpow (x : ℝ) (m n : ℕ) : ℝ :=
  if 0 ≤ x then x ^ ((m : ℝ) / n) else -((-x) ^ ((m : ℝ) / n))

/-- Definitional unfolding of `PaperLib.Real.signedRpow`. -/
theorem signedRpow_def (x : ℝ) (m n : ℕ) :
    signedRpow x m n = if 0 ≤ x then x ^ ((m : ℝ) / n) else -((-x) ^ ((m : ℝ) / n)) := by
  rfl

@[simp, grind =]
lemma signedRpow_nonneg {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) :
    signedRpow x m n = x ^ ((m : ℝ) / n) := by
  simp [signedRpow, hx]

@[simp, grind =]
lemma signedRpow_neg {x : ℝ} (hx : x < 0) (m n : ℕ) :
    signedRpow x m n = -((-x) ^ ((m : ℝ) / n)) := by
  simp [signedRpow, not_le.mpr hx]

@[simp high, grind =]
lemma signedRpow_zero {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    signedRpow 0 m n = 0 := by
  rw [signedRpow_nonneg le_rfl,
    _root_.Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn))]

@[simp, grind =]
lemma signedRpow_nonpos {x : ℝ} (hx : x ≤ 0) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    signedRpow x m n = -((-x) ^ ((m : ℝ) / n)) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [signedRpow_zero hm hn, neg_zero,
      _root_.Real.zero_rpow (div_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)),
      neg_zero]
  · exact signedRpow_neg hlt m n

private lemma signedRpow_le_abs_rpow (x : ℝ) (m n : ℕ) :
    signedRpow x m n ≤ |x| ^ ((m : ℝ) / n) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedRpow_nonneg hx, abs_of_nonneg hx]
  · rw [signedRpow_neg hx, abs_of_neg hx]
    exact neg_le_self (_root_.Real.rpow_nonneg (neg_pos.mpr hx).le _)

/-- For `n ≠ 0`, `x * signedRpow x m n = |x| ^ (1 + (m : ℝ) / n)`. -/
theorem mul_signedRpow_eq_abs_rpow (x : ℝ) (m n : ℕ) (hn : n ≠ 0) :
    x * signedRpow x m n = |x| ^ (1 + (m : ℝ) / n) := by
  have _ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hexp : 1 + (m : ℝ) / n ≠ 0 := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [signedRpow_nonneg hx, abs_of_nonneg hx, _root_.Real.rpow_add' hx hexp,
      _root_.Real.rpow_one]
  · have hnx : 0 < -x := neg_pos.mpr hx
    rw [signedRpow_neg hx, abs_of_neg hx, _root_.Real.rpow_add hnx, _root_.Real.rpow_one]
    ring

/-- For odd `m` and `n`, `0 < x₁`, and `x₂ ≤ x₁`,
`(x₁ - x₂) ^ (((m + n : ℕ) : ℝ) / n) ≥ signedRpow x₂ (m + n) n - x₁ ^ (((m + n : ℕ) : ℝ) / n)`. -/
theorem rpow_sub_ge_signedRpow_sub {m n : ℕ} (hm : Odd m) (hn : Odd n)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ ≤ x₁) :
    (x₁ - x₂) ^ (((m + n : ℕ) : ℝ) / n) ≥
      signedRpow x₂ (m + n) n - x₁ ^ (((m + n : ℕ) : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.pos
  have hp : 1 < ((m + n : ℕ) : ℝ) / n := by
    rw [one_lt_div hn_pos]
    exact Nat.cast_lt.mpr (Nat.lt_add_of_pos_left hm.pos)
  have habs := abs_rpow_sub_ge_abs_rpow_sub hx₁ hx₂ hp
  rw [abs_of_nonneg (sub_nonneg.mpr hx₂)] at habs
  exact (sub_le_sub_right (signedRpow_le_abs_rpow x₂ (m + n) n) _).trans habs

/-- For `0 < p`, `0 ≤ x₁`, and `0 < x₂`,
`x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (2 * x₂ ^ (1 + p) - |x₂ - x₁| ^ (1 + p))`. -/
theorem mul_sub_abs_rpow_le {p x₁ x₂ : ℝ} (hp : 0 < p) (hx₁ : 0 ≤ x₁) (hx₂ : 0 < x₂) :
    x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (2 * x₂ ^ (1 + p) - |x₂ - x₁| ^ (1 + p)) := by
  have hmul := mul_sub_le_div_rpow_sub hp hx₁ hx₂
  have habs := abs_rpow_sub_ge_abs_rpow_sub hx₂ (sub_le_self x₂ hx₁) (by linarith : 1 < 1 + p)
  have hsub_abs : |x₂ - (x₂ - x₁)| = x₁ := by
    rw [sub_sub_cancel, abs_of_nonneg hx₁]
  rw [hsub_abs] at habs
  have hcoeff : 0 ≤ 1 / (1 + p) := by positivity
  have hstep : x₂ ^ (1 + p) - x₁ ^ (1 + p) ≤ 2 * x₂ ^ (1 + p) - |x₂ - x₁| ^ (1 + p) := by
    linarith
  exact hmul.trans (mul_le_mul_of_nonneg_left hstep hcoeff)

/-- For odd `m` and `n`, `0 ≤ x₁`, and `0 < x₂`,
`x₁ ^ ((m : ℝ) / n) * (x₂ - x₁) ≤ (1 / (1 + (m : ℝ) / n)) * (2 * x₂ ^ (((m + n : ℕ) : ℝ) / n) -`
`signedRpow (x₂ - x₁) (m + n) n)`. -/
theorem mul_sub_signedRpow_le {m n : ℕ} (hm : Odd m) (hn : Odd n)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 < x₂) :
    x₁ ^ ((m : ℝ) / n) * (x₂ - x₁) ≤
      (1 / (1 + (m : ℝ) / n)) *
        (2 * x₂ ^ (((m + n : ℕ) : ℝ) / n) - signedRpow (x₂ - x₁) (m + n) n) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.pos
  have hp : 0 < (m : ℝ) / n := div_pos hm_pos hn_pos
  have hexp : 1 + (m : ℝ) / n = ((m + n : ℕ) : ℝ) / n := by
    rw [Nat.cast_add]
    field_simp
    ring
  have habs : x₁ ^ ((m : ℝ) / n) * (x₂ - x₁) ≤
      (1 / (1 + (m : ℝ) / n)) *
        (2 * x₂ ^ (((m + n : ℕ) : ℝ) / n) - |x₂ - x₁| ^ (((m + n : ℕ) : ℝ) / n)) := by
    simpa only [← hexp] using mul_sub_abs_rpow_le hp hx₁ hx₂
  have hle := signedRpow_le_abs_rpow (x₂ - x₁) (m + n) n
  calc x₁ ^ ((m : ℝ) / n) * (x₂ - x₁)
      ≤ (1 / (1 + (m : ℝ) / n)) *
          (2 * x₂ ^ (((m + n : ℕ) : ℝ) / n) - |x₂ - x₁| ^ (((m + n : ℕ) : ℝ) / n)) := habs
    _ ≤ (1 / (1 + (m : ℝ) / n)) *
          (2 * x₂ ^ (((m + n : ℕ) : ℝ) / n) - signedRpow (x₂ - x₁) (m + n) n) := by
      gcongr

/-- For odd `m` and `n`, `0 < x₁`, and `x₂ ≤ x₁`,
`(x₁ - x₂) ^ ((m : ℝ) / n) * x₂ ≤ (1 / (1 + (m : ℝ) / n)) * (2 * x₁ ^ (((m + n : ℕ) : ℝ) / n) -`
`signedRpow x₂ (m + n) n)`. -/
theorem sub_rpow_mul_signedRpow_le {m n : ℕ} (hm : Odd m) (hn : Odd n)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ ≤ x₁) :
    (x₁ - x₂) ^ ((m : ℝ) / n) * x₂ ≤
      (1 / (1 + (m : ℝ) / n)) *
        (2 * x₁ ^ (((m + n : ℕ) : ℝ) / n) - signedRpow x₂ (m + n) n) := by
  have h := mul_sub_signedRpow_le hm hn (sub_nonneg.mpr hx₂) hx₁
  simpa only [sub_sub_cancel] using h

end Real

/-! ### Radial Basis Function Kernel and Feature Bounds -/

namespace Optimization

open scoped InnerProductSpace

/-- Gaussian radial basis function (RBF) kernel `exp (-‖x - τ‖ ^ 2 / ψ ^ 2)` with center `τ : E`
and width `ψ : ℝ`. -/
noncomputable def rbfKernel (E : Type*) [NormedAddCommGroup E] (τ : E) (ψ : ℝ) (x : E) : ℝ :=
  _root_.Real.exp (-‖x - τ‖ ^ 2 / ψ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.rbfKernel`. -/
theorem rbfKernel_def (E : Type*) [NormedAddCommGroup E] (τ : E) (ψ : ℝ) (x : E) :
    rbfKernel E τ ψ x = _root_.Real.exp (-‖x - τ‖ ^ 2 / ψ ^ 2) := by
  rfl

/-- Every Gaussian RBF kernel evaluation `PaperLib.Optimization.rbfKernel E τ ψ x` is strictly
positive. -/
theorem rbfKernel_pos (E : Type*) [NormedAddCommGroup E] (τ : E) (ψ : ℝ) (x : E) :
    0 < rbfKernel E τ ψ x :=
  _root_.Real.exp_pos _

/-- Every Gaussian RBF kernel evaluation `PaperLib.Optimization.rbfKernel E τ ψ x` is at most
`1`. -/
theorem rbfKernel_le_one (E : Type*) [NormedAddCommGroup E] (τ : E) (ψ : ℝ) (x : E) :
    rbfKernel E τ ψ x ≤ 1 := by
  rw [rbfKernel_def, _root_.Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Radial basis function neural network feature vector `S(x) ∈ EuclideanSpace ℝ (Fin N)` with
`i`-th coordinate `PaperLib.Optimization.rbfKernel E (τ i) (ψ i) x`. -/
noncomputable def rbfFeatureVec {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (τ : Fin N → E) (ψ : Fin N → ℝ) (x : E) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ rbfKernel E (τ i) (ψ i) x)

/-- Definitional unfolding of `PaperLib.Optimization.rbfFeatureVec`. -/
theorem rbfFeatureVec_def {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (τ : Fin N → E) (ψ : Fin N → ℝ) (x : E) :
    rbfFeatureVec τ ψ x = WithLp.toLp 2 (fun i ↦ rbfKernel E (τ i) (ψ i) x) := by
  rfl

@[simp, grind =]
lemma rbfFeatureVec_apply {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (τ : Fin N → E) (ψ : Fin N → ℝ) (x : E) (i : Fin N) :
    rbfFeatureVec τ ψ x i = rbfKernel E (τ i) (ψ i) x := by
  rfl

/-- The Euclidean norm of an `N`-node RBF feature vector `PaperLib.Optimization.rbfFeatureVec` is
at most `Real.sqrt N`. -/
theorem norm_rbfFeatureVec_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (τ : Fin N → E) (ψ : Fin N → ℝ) (x : E) :
    ‖rbfFeatureVec τ ψ x‖ ≤ _root_.Real.sqrt N := by
  rw [EuclideanSpace.norm_eq]
  refine _root_.Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ‖rbfFeatureVec τ ψ x i‖ ^ 2
      ≤ ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [rbfFeatureVec_apply, _root_.Real.norm_of_nonneg (rbfKernel_pos E (τ i) (ψ i) x).le]
        exact (sq_le_one_iff_abs_le_one _).mpr
          (abs_le.mpr ⟨by linarith [rbfKernel_pos E (τ i) (ψ i) x],
            rbfKernel_le_one E (τ i) (ψ i) x⟩)
    _ = N := by simp

/-- Linear-parameterization RBF neural network upper bound: if `‖W‖ ≤ Wbar` and `|ε| ≤ εbar`,
then `|⟪W, rbfFeatureVec τ ψ x⟫_ℝ + ε| ≤ max Wbar εbar * (‖rbfFeatureVec τ ψ x‖ + 1)`. -/
theorem abs_inner_rbfFeatureVec_add_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (W : EuclideanSpace ℝ (Fin N)) (τ : Fin N → E) (ψ : Fin N → ℝ) (x : E)
    {ε Wbar εbar : ℝ} (hW : ‖W‖ ≤ Wbar) (hε : |ε| ≤ εbar) :
    |⟪W, rbfFeatureVec τ ψ x⟫_ℝ + ε| ≤ max Wbar εbar * (‖rbfFeatureVec τ ψ x‖ + 1) := by
  have hcs : |⟪W, rbfFeatureVec τ ψ x⟫_ℝ| ≤ ‖W‖ * ‖rbfFeatureVec τ ψ x‖ :=
    abs_real_inner_le_norm W (rbfFeatureVec τ ψ x)
  have h1 : ‖W‖ * ‖rbfFeatureVec τ ψ x‖ ≤ max Wbar εbar * ‖rbfFeatureVec τ ψ x‖ :=
    mul_le_mul_of_nonneg_right (hW.trans (le_max_left Wbar εbar)) (norm_nonneg _)
  have h2 : |ε| ≤ max Wbar εbar := hε.trans (le_max_right Wbar εbar)
  calc |⟪W, rbfFeatureVec τ ψ x⟫_ℝ + ε|
      ≤ |⟪W, rbfFeatureVec τ ψ x⟫_ℝ| + |ε| := abs_add_le _ _
    _ ≤ ‖W‖ * ‖rbfFeatureVec τ ψ x‖ + |ε| := add_le_add hcs le_rfl
    _ ≤ max Wbar εbar * ‖rbfFeatureVec τ ψ x‖ + max Wbar εbar := add_le_add h1 h2
    _ = max Wbar εbar * (‖rbfFeatureVec τ ψ x‖ + 1) := by ring

end Optimization

/-! ### Sharpness Witnesses -/

namespace Real

/-- Positive boundary witness for `PaperLib.Real.rpow_sub_ge_rpow_sub`: at the boundary `p = 1`
with `0 < x₁` and `x₂ ≤ x₁`, the inequality holds and achieves equality (`0 = 0`) when
`x₁ = x₂ = 2`. -/
theorem rpow_sub_ge_rpow_sub_sharp_pos :
    ∃ x₁ x₂ p : ℝ, 0 < x₁ ∧ x₂ ≤ x₁ ∧ p = 1 ∧ x₂ ^ p - x₁ ^ p = (x₁ - x₂) ^ p :=
  ⟨2, 2, 1, by norm_num, le_rfl, rfl, by norm_num⟩

/-- Negative sharpness witness for `PaperLib.Real.rpow_sub_ge_rpow_sub`: when `1 < p` is violated
(`p = -1`), there exist `0 < x₁` and `x₂ ≤ x₁` such that `¬ (x₂ ^ p - x₁ ^ p ≤ (x₁ - x₂) ^ p)`. -/
theorem rpow_sub_ge_rpow_sub_sharp_neg :
    ∃ x₁ x₂ p : ℝ, 0 < x₁ ∧ x₂ ≤ x₁ ∧ p < 1 ∧ ¬ (x₂ ^ p - x₁ ^ p ≤ (x₁ - x₂) ^ p) := by
  refine ⟨3, 1, -1, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Positive boundary witness for `PaperLib.Real.mul_sub_le_div_rpow_sub`: at the boundary `x₁ = 0`
with `0 < p` and `0 < x₂`, the inequality holds (`x₁ = 0, x₂ = 3, p = 2`). -/
theorem mul_sub_le_div_rpow_sub_sharp_pos :
    ∃ p x₁ x₂ : ℝ, 0 < p ∧ x₁ = 0 ∧ 0 < x₂ ∧
      x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p)) := by
  refine ⟨2, 0, 3, by norm_num, rfl, by norm_num, ?_⟩
  norm_num

/-- Negative sharpness witness for `PaperLib.Real.mul_sub_le_div_rpow_sub`: when `0 ≤ x₁` is
violated (`x₁ = -1 < 0`), there exist `0 < p` and `0 < x₂` violating the inequality. -/
theorem mul_sub_le_div_rpow_sub_sharp_neg :
    ∃ p x₁ x₂ : ℝ, 0 < p ∧ x₁ < 0 ∧ 0 < x₂ ∧
      ¬ (x₁ ^ p * (x₂ - x₁) ≤ (1 / (1 + p)) * (x₂ ^ (1 + p) - x₁ ^ (1 + p))) := by
  refine ⟨2, -1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Positive sharpness witness for `PaperLib.Real.sum_abs_rpow_le` in the `1 < p` regime: equality
holds on `Fin 2` with `x = fun _ ↦ 1` and `p = 2`, achieving `(2 : ℝ) ^ (2 - 1) = 2`. -/
theorem sum_abs_rpow_le_sharp_pos_gt_one :
    ∃ (s : Finset (Fin 2)) (x : Fin 2 → ℝ) (p : ℝ), 1 < p ∧
      (∑ i ∈ s, |x i|) ^ p = max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p := by
  refine ⟨Finset.univ, fun _ ↦ 1, 2, by norm_num, ?_⟩
  norm_num

/-- Positive sharpness witness for `PaperLib.Real.sum_abs_rpow_le` in the `0 < p < 1` regime:
equality holds on `Fin 2` with `x = ![1, 0]` and `p = 1 / 2`, achieving
`max ((2 : ℝ) ^ (-1 / 2)) 1 = 1`. -/
theorem sum_abs_rpow_le_sharp_pos_lt_one :
    ∃ (s : Finset (Fin 2)) (x : Fin 2 → ℝ) (p : ℝ), 0 < p ∧ p < 1 ∧
      (∑ i ∈ s, |x i|) ^ p = max ((s.card : ℝ) ^ (p - 1)) 1 * ∑ i ∈ s, |x i| ^ p := by
  refine ⟨Finset.univ, ![1, 0], 1 / 2, by norm_num, by norm_num, ?_⟩
  have hle : ((2 : ℝ) ^ ((2⁻¹ : ℝ) - 1)) ≤ 1 := by
    rw [show (2⁻¹ : ℝ) - 1 = -(2⁻¹ : ℝ) by ring, _root_.Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (_root_.Real.one_le_rpow (by norm_num) (by norm_num))
  simp [_root_.Fin.sum_univ_two, hle]

/-- Negative sharpness witness for `PaperLib.Real.sum_abs_rpow_le` in the `1 < p` regime: no
constant `c < max ((s.card : ℝ) ^ (p - 1)) 1` (in particular, not `c = 1`) suffices on `Fin 2`. -/
theorem sum_abs_rpow_le_sharp_neg_one :
    ∃ (s : Finset (Fin 2)) (x : Fin 2 → ℝ) (p : ℝ), 1 < p ∧
      ∀ c < max ((s.card : ℝ) ^ (p - 1)) 1,
        ¬ ((∑ i ∈ s, |x i|) ^ p ≤ c * ∑ i ∈ s, |x i| ^ p) := by
  refine ⟨Finset.univ, fun _ ↦ 1, 2, by norm_num, fun c hc ↦ ?_⟩
  have hmax : max (((Finset.univ : Finset (Fin 2)).card : ℝ) ^ ((2 : ℝ) - 1)) 1 = 2 := by
    norm_num
  rw [hmax] at hc
  have h1 : (∑ _i : Fin 2, |(1 : ℝ)|) ^ (2 : ℝ) = 4 := by norm_num
  have h2 : ∑ _i : Fin 2, |(1 : ℝ)| ^ (2 : ℝ) = 2 := by norm_num
  rw [h1, h2]
  linarith

/-- Negative sharpness witness for `PaperLib.Real.sum_abs_rpow_le` in the `0 < p < 1` regime: no
constant `c < max ((s.card : ℝ) ^ (p - 1)) 1` (in particular, not `(s.card : ℝ) ^ (p - 1)`)
suffices. -/
theorem sum_abs_rpow_le_sharp_neg_card_rpow :
    ∃ (s : Finset (Fin 2)) (x : Fin 2 → ℝ) (p : ℝ), 0 < p ∧ p < 1 ∧
      ∀ c < max ((s.card : ℝ) ^ (p - 1)) 1,
        ¬ ((∑ i ∈ s, |x i|) ^ p ≤ c * ∑ i ∈ s, |x i| ^ p) := by
  refine ⟨Finset.univ, ![1, 0], 1 / 2, by norm_num, by norm_num, fun c hc ↦ ?_⟩
  have hle : ((2 : ℝ) ^ ((2⁻¹ : ℝ) - 1)) ≤ 1 := by
    rw [show (2⁻¹ : ℝ) - 1 = -(2⁻¹ : ℝ) by ring, _root_.Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (_root_.Real.one_le_rpow (by norm_num) (by norm_num))
  have hmax : max (((Finset.univ : Finset (Fin 2)).card : ℝ) ^ ((1 / 2 : ℝ) - 1)) 1 = 1 := by
    simpa using max_eq_right hle
  rw [hmax] at hc
  have h1 : (∑ i : Fin 2, |(![1, 0] : Fin 2 → ℝ) i|) ^ (1 / 2 : ℝ) = 1 := by
    simp [_root_.Fin.sum_univ_two]
  have h2 : ∑ i : Fin 2, |(![1, 0] : Fin 2 → ℝ) i| ^ (1 / 2 : ℝ) = 1 := by
    simp [_root_.Fin.sum_univ_two]
  rw [h1, h2, mul_one]
  linarith

end Real

end PaperLib
