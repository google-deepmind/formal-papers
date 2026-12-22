/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachLocalTheory.WeakParallelogram
public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper Weak Parallelogram Spaces and Cheng--Ross Pythagorean Inequalities

This module develops upper `p`-weak parallelogram spaces (`p`-UWP(`C`), Cheng & Ross 2015),
geometric consequences of lower and upper weak parallelogram inequalities, and the Cheng--Ross
Pythagorean inequalities for Birkhoff--James orthogonal vectors:

1. **Upper `p`-weak parallelogram spaces (`BanachSpace.IsUpperWeakParallelogram`):** A seminormed
   additive commutative group `X` is `p`-UWP(`C`) (`1 < p`, `0 < C`) if
   `2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x + y‖ ^ p + C * ‖x - y‖ ^ p` for all `x, y : X`.
   Every `InnerProductSpaceable` normed group satisfies the exact parallelogram identity and is
   therefore `2`-UWP(`1`). Evaluating at `(x, 0)` yields `2 ^ (p - 1) - 1 ≤ C` on nontrivial
   normed spaces (dual to `C ≤ 2 ^ (p - 1) - 1` for `p`-LWP(`C`)).
2. **Geometric consequences:** Every `p`-LWP(`C`) real normed space is strictly convex
   (`BanachSpace.IsLowerWeakParallelogram.strictConvexSpace`), and every `p`-UWP(`C`) real
   seminormed space has a smooth norm (`BanachSpace.IsUpperWeakParallelogram.isSmoothNorm`).
3. **Cheng--Ross Pythagorean inequalities:** For Birkhoff--James orthogonal vectors `x ⊥_B y` over
   `ℝ` (or over `[RCLike 𝕜]` via `NormedSpace.IsBirkhoffOrthogonal.restrictScalars`),
   `IsLowerWeakParallelogram X r C` implies
   `‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r`, while
   `IsUpperWeakParallelogram X r C` implies
   `‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r`. In inner product spaces (`r = 2`,
   `C = 1`), both inequalities coincide and give exact equality, witnessed nontrivially on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `BanachSpace.IsUpperWeakParallelogram`, `BanachSpace.isUpperWeakParallelogram_iff`,
  `BanachSpace.isUpperWeakParallelogram_def`,
  `BanachSpace.isUpperWeakParallelogram_two_one_of_innerProductSpaceable`,
  `BanachSpace.IsUpperWeakParallelogram.one_le_const_div_two_rpow_sub_one`,
  `BanachSpace.IsUpperWeakParallelogram.two_rpow_sub_one_le_const`,
  `BanachSpace.IsLowerWeakParallelogram.const_div_two_rpow_sub_one_mul_le`: upper weak
  parallelogram spaces, inner-product base case, and sharp constant bounds.
- `BanachSpace.IsLowerWeakParallelogram.strictConvexSpace`,
  `BanachSpace.IsUpperWeakParallelogram.isSmoothNorm`: strict convexity and smoothness of the norm
  from weak parallelogram inequalities.
- `NormedSpace.IsBirkhoffOrthogonal.restrictScalars`,
  `BanachSpace.IsLowerWeakParallelogram.birkhoffOrthogonal_pythagorean`,
  `BanachSpace.IsLowerWeakParallelogram.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal`,
  `BanachSpace.IsUpperWeakParallelogram.birkhoffOrthogonal_pythagorean`,
  `BanachSpace.IsUpperWeakParallelogram.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal`:
  Cheng--Ross Pythagorean inequalities over `ℝ` and `[RCLike 𝕜]`.
- `BanachSpace.isUpperWeakParallelogram_two_one_real`,
  `BanachSpace.birkhoffOrthogonal_pythagorean_eq_of_innerProductSpace`,
  `BanachSpace.exists_birkhoffOrthogonal_pythagorean_eq_euclidean_fin_two`: concrete witnesses and
  Pythagorean sharpness in inner product spaces and `EuclideanSpace ℝ (Fin 2)`.

## References

* Raymond Cheng, Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$*,
  arXiv:2111.02558 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

/-! ### Upper weak parallelogram spaces and elementary bounds -/

namespace BanachSpace

/-- A seminormed additive commutative group `X` is an *upper `p`-weak parallelogram space with
constant `C`* (`p`-UWP(`C`)) if `0 < C`, `1 < p`, and
`2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x + y‖ ^ p + C * ‖x - y‖ ^ p` for all `x, y : X`. -/
def IsUpperWeakParallelogram (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) : Prop :=
  0 < C ∧ 1 < p ∧ ∀ x y : X, 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x + y‖ ^ p + C * ‖x - y‖ ^ p

/-- Characterization of `BanachSpace.IsUpperWeakParallelogram`. -/
theorem isUpperWeakParallelogram_iff {X : Type*} [SeminormedAddCommGroup X] {p C : ℝ} :
    IsUpperWeakParallelogram X p C ↔
      0 < C ∧ 1 < p ∧
        ∀ x y : X, 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x + y‖ ^ p + C * ‖x - y‖ ^ p :=
  Iff.rfl

/-- Unfolding lemma for `BanachSpace.IsUpperWeakParallelogram`. -/
theorem isUpperWeakParallelogram_def (X : Type*) [SeminormedAddCommGroup X] (p C : ℝ) :
    IsUpperWeakParallelogram X p C =
      (0 < C ∧ 1 < p ∧
        ∀ x y : X, 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) ≤ ‖x + y‖ ^ p + C * ‖x - y‖ ^ p) :=
  propext isUpperWeakParallelogram_iff

/-- Every `InnerProductSpaceable` normed additive commutative group is an upper `2`-weak
parallelogram space with constant `1`. -/
theorem isUpperWeakParallelogram_two_one_of_innerProductSpaceable
    (X : Type*) [NormedAddCommGroup X] [InnerProductSpaceable X] :
    IsUpperWeakParallelogram X 2 1 := by
  refine ⟨zero_lt_one, one_lt_two, fun x y ↦ ?_⟩
  have hpar := InnerProductSpaceable.parallelogram_identity x y
  simp only [Real.rpow_two, sq, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  linarith

private lemma two_rpow_sub_one_pos {r : ℝ} (hr : 1 < r) : 0 < (2 : ℝ) ^ (r - 1) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow one_lt_two (sub_pos.mpr hr))

/-- Evaluating the upper weak parallelogram inequality at `(x, 0)` bounds `‖x‖ ^ r` by
`(C / (2 ^ (r - 1) - 1)) * ‖x‖ ^ r`. -/
theorem IsUpperWeakParallelogram.one_le_const_div_two_rpow_sub_one
    {X : Type*} [SeminormedAddCommGroup X] {r C : ℝ}
    (h : IsUpperWeakParallelogram X r C) (x : X) :
    ‖x‖ ^ r ≤ (C / (2 ^ (r - 1) - 1)) * ‖x‖ ^ r := by
  obtain ⟨_, hr, hineq⟩ := isUpperWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hden : 0 < (2 : ℝ) ^ (r - 1) - 1 := two_rpow_sub_one_pos hr
  have h0 := hineq x 0
  simp only [norm_zero, Real.zero_rpow hr0.ne', add_zero, sub_zero] at h0
  rw [mul_comm (C / _), ← mul_div_assoc, le_div_iff₀ hden]
  linarith

/-- In any nontrivial upper `r`-weak parallelogram normed space with constant `C`,
`2 ^ (r - 1) - 1 ≤ C`. -/
theorem IsUpperWeakParallelogram.two_rpow_sub_one_le_const
    {X : Type*} [NormedAddCommGroup X] [Nontrivial X] {r C : ℝ}
    (h : IsUpperWeakParallelogram X r C) :
    2 ^ (r - 1) - 1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hr : 1 < r := (isUpperWeakParallelogram_iff.mp h).2.1
  have hx_pos : 0 < ‖x‖ ^ r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) r
  have hden : 0 < (2 : ℝ) ^ (r - 1) - 1 := two_rpow_sub_one_pos hr
  have hle := h.one_le_const_div_two_rpow_sub_one x
  have hdiv : 1 ≤ C / (2 ^ (r - 1) - 1) := by
    have hmul : 1 * ‖x‖ ^ r ≤ (C / (2 ^ (r - 1) - 1)) * ‖x‖ ^ r := by simpa using hle
    exact le_of_mul_le_mul_right hmul hx_pos
  exact (one_le_div hden).mp hdiv

/-- Evaluating the lower weak parallelogram inequality at `(x, 0)` bounds
`(C / (2 ^ (r - 1) - 1)) * ‖x‖ ^ r` by `‖x‖ ^ r`. -/
theorem IsLowerWeakParallelogram.const_div_two_rpow_sub_one_mul_le
    {X : Type*} [SeminormedAddCommGroup X] {r C : ℝ}
    (h : IsLowerWeakParallelogram X r C) (x : X) :
    (C / (2 ^ (r - 1) - 1)) * ‖x‖ ^ r ≤ ‖x‖ ^ r := by
  obtain ⟨_, hr, hineq⟩ := isLowerWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hden : 0 < (2 : ℝ) ^ (r - 1) - 1 := two_rpow_sub_one_pos hr
  have h0 := hineq x 0
  simp only [norm_zero, Real.zero_rpow hr0.ne', add_zero, sub_zero] at h0
  rw [mul_comm (C / _), ← mul_div_assoc, div_le_iff₀ hden]
  linarith

/-! ### Geometric consequences: strict convexity and smoothness -/

/-- Every lower `r`-weak parallelogram real normed space is strictly convex. -/
theorem IsLowerWeakParallelogram.strictConvexSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r C : ℝ}
    (h : IsLowerWeakParallelogram X r C) : StrictConvexSpace ℝ X := by
  obtain ⟨hC, hr, hineq⟩ := isLowerWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hxy ↦ hne ?_
  have hpar := hineq x y
  rw [hx, hy, hxy, Real.one_rpow] at hpar
  have hpow : (2 : ℝ) ^ (r - 1) * (1 + 1) = (2 : ℝ) ^ r := by
    rw [show (1 : ℝ) + 1 = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← Real.rpow_add two_pos,
      sub_add_cancel]
  rw [hpow] at hpar
  have hmul : C * ‖x - y‖ ^ r ≤ 0 := by linarith
  have hnonneg : 0 ≤ C * ‖x - y‖ ^ r := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) r)
  have hzero : ‖x - y‖ ^ r = 0 :=
    (mul_eq_zero.mp (le_antisymm hmul hnonneg)).resolve_left hC.ne'
  have hnorm0 : ‖x - y‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hr0.ne').mp hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Every upper `r`-weak parallelogram real seminormed space has a smooth norm. -/
theorem IsUpperWeakParallelogram.isSmoothNorm
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {r C : ℝ}
    (h : IsUpperWeakParallelogram X r C) : NormedSpace.IsSmoothNorm X := by
  classical
  obtain ⟨_, hr, hineq⟩ := isUpperWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rw [NormedSpace.isSmoothNorm_iff]
  intro x
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx
  · intro f₁ hf₁ f₂ hf₂
    have hf₁n : ‖f₁‖ = 0 := (TauCeti.mem_dualitySet_iff.mp hf₁).2.trans hx0.symm
    have hf₂n : ‖f₂‖ = 0 := (TauCeti.mem_dualitySet_iff.mp hf₂).2.trans hx0.symm
    ext w
    have h1 : ‖f₁ w‖ ≤ 0 := by simpa [hf₁n] using f₁.le_opNorm w
    have h2 : ‖f₂ w‖ ≤ 0 := by simpa [hf₂n] using f₂.le_opNorm w
    rw [norm_le_zero_iff.mp h1, norm_le_zero_iff.mp h2]
  · rw [NormedSpace.dualitySet_subsingleton_iff_normTangentNeg_eq_normTangentPos hx]
    intro y
    refine le_antisymm (NormedSpace.normTangentNeg_le_normTangentPos x y) ?_
    let d : ℝ := r * ‖x‖ ^ (r - 1)
    have hd_pos : 0 < d := mul_pos hr0 (Real.rpow_pos_of_pos hx _)
    let Q : ℝ → ℝ := Function.update (slope (fun s : ℝ ↦ s ^ r) ‖x‖) ‖x‖ d
    have hQ_cont : ContinuousAt Q ‖x‖ :=
      continuousAt_update_same.mpr <|
        hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
    have hQ_eq : ∀ s : ℝ, s ^ r - ‖x‖ ^ r = Q s * (s - ‖x‖) := by
      intro s
      rcases eq_or_ne s ‖x‖ with rfl | hs
      · simp
      · simp [Q, Function.update_of_ne hs, slope_def_field,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hs)]
    have hpos_lim :
        Tendsto (fun t : ℝ ↦ (‖x + t • y‖ ^ r - ‖x‖ ^ r) / t) (𝓝[>] 0)
          (𝓝 (d * NormedSpace.normTangentPos x y)) := by
      have hnorm : Tendsto (fun t : ℝ ↦ ‖x + t • y‖) (𝓝[>] 0) (𝓝 ‖x‖) := by
        have hcont : Continuous (fun t : ℝ ↦ ‖x + t • y‖) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have heq :
          (fun t : ℝ ↦ Q ‖x + t • y‖ * ((‖x + t • y‖ - ‖x‖) / t)) =
            fun t : ℝ ↦ (‖x + t • y‖ ^ r - ‖x‖ ^ r) / t := by
        ext t
        rw [mul_div_assoc', ← hQ_eq]
      have hQ0 : Q ‖x‖ = d := by
        simp only [Q, Function.update_self]
      rw [← heq, ← hQ0]
      exact (hQ_cont.tendsto.comp hnorm).mul (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero x y)
    have hneg_lim :
        Tendsto (fun t : ℝ ↦ (‖x‖ ^ r - ‖x - t • y‖ ^ r) / t) (𝓝[>] 0)
          (𝓝 (d * NormedSpace.normTangentNeg x y)) := by
      have hnorm : Tendsto (fun t : ℝ ↦ ‖x - t • y‖) (𝓝[>] 0) (𝓝 ‖x‖) := by
        have hcont : Continuous (fun t : ℝ ↦ ‖x - t • y‖) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have heq :
          (fun t : ℝ ↦ Q ‖x - t • y‖ * ((‖x‖ - ‖x - t • y‖) / t)) =
            fun t : ℝ ↦ (‖x‖ ^ r - ‖x - t • y‖ ^ r) / t := by
        ext t
        have hq := hQ_eq ‖x - t • y‖
        have hneg : ‖x‖ ^ r - ‖x - t • y‖ ^ r = Q ‖x - t • y‖ * (‖x‖ - ‖x - t • y‖) := by
          linarith
        rw [mul_div_assoc', ← hneg]
      have hQ0 : Q ‖x‖ = d := by
        simp only [Q, Function.update_self]
      rw [← heq, ← hQ0]
      exact (hQ_cont.tendsto.comp hnorm).mul
        (NormedSpace.tendsto_norm_sub_norm_sub_div_nhdsGT_zero x y)
    have hrhs_lim :
        Tendsto (fun t : ℝ ↦ 2 * C * ‖y‖ ^ r * t ^ (r - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hpow_cont : Continuous (fun t : ℝ ↦ t ^ (r - 1)) :=
        Real.continuous_rpow_const hr1.le
      have h0 : Tendsto (fun t : ℝ ↦ t ^ (r - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hr1.ne'] using (hpow_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (2 * C * ‖y‖ ^ r)
    have hbound :
        (fun t : ℝ ↦ (‖x + t • y‖ ^ r - ‖x‖ ^ r) / t - (‖x‖ ^ r - ‖x - t • y‖ ^ r) / t) ≤ᶠ[𝓝[>] 0]
          fun t : ℝ ↦ 2 * C * ‖y‖ ^ r * t ^ (r - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      let u : X := (2 : ℝ)⁻¹ • (x + t • y)
      let v : X := (2 : ℝ)⁻¹ • (x - t • y)
      have huv_add : u + v = x := by
        dsimp [u, v]
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      have huv_sub : u - v = t • y := by
        dsimp [u, v]
        rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (t • y), smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      have hu_norm : ‖u‖ ^ r = (2 : ℝ) ^ (-r) * ‖x + t • y‖ ^ r := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le]
      have hv_norm : ‖v‖ ^ r = (2 : ℝ) ^ (-r) * ‖x - t • y‖ ^ r := by
        dsimp [v]
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le]
      have h2exp : (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-r) = (2 : ℝ)⁻¹ := by
        rw [← Real.rpow_add two_pos, show (r - 1) + -r = (-1 : ℝ) by ring, Real.rpow_neg_one]
      have hsm_y : ‖t • y‖ ^ r = t ^ r * ‖y‖ ^ r := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg y)]
      have hstep := hineq u v
      rw [huv_add, huv_sub, hu_norm, hv_norm, ← mul_add, ← mul_assoc, h2exp, hsm_y] at hstep
      have hnum : (‖x + t • y‖ ^ r - ‖x‖ ^ r) - (‖x‖ ^ r - ‖x - t • y‖ ^ r) ≤
          2 * C * ‖y‖ ^ r * t ^ r := by linarith
      rw [← sub_div, div_le_iff₀ ht, mul_assoc, ← Real.rpow_add_one ht.ne' (r - 1),
        sub_add_cancel]
      exact hnum
    have hlim_le : d * NormedSpace.normTangentPos x y - d * NormedSpace.normTangentNeg x y ≤ 0 :=
      le_of_tendsto_of_tendsto (hpos_lim.sub hneg_lim) hrhs_lim hbound
    exact le_of_mul_le_mul_left (sub_nonpos.mp hlim_le) hd_pos

end BanachSpace

/-! ### Scalar restriction of Birkhoff--James orthogonality -/

namespace NormedSpace

/-- Birkhoff--James orthogonality over an `ℝ`-algebra `𝕜` implies real Birkhoff--James
orthogonality. -/
theorem IsBirkhoffOrthogonal.restrictScalars {𝕜 X : Type*} [Semiring 𝕜] [Algebra ℝ 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {x y : X} (h : IsBirkhoffOrthogonal 𝕜 x y) : IsBirkhoffOrthogonal ℝ x y := by
  rw [isBirkhoffOrthogonal_def] at h ⊢
  intro c
  simpa only [algebraMap_smul] using h (algebraMap ℝ 𝕜 c)

end NormedSpace

/-! ### Cheng--Ross Pythagorean inequalities -/

namespace BanachSpace

section PythagoreanHelpers

private lemma two_rpow_one_sub_lt_one {r : ℝ} (hr : 1 < r) : (2 : ℝ) ^ (1 - r) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hr)

private lemma two_rpow_sub_one_mul_inv_one_sub {C r : ℝ} (hr : 1 < r) :
    (C / (2 : ℝ) ^ (r - 1)) * (1 - (2 : ℝ) ^ (1 - r))⁻¹ = C / (2 ^ (r - 1) - 1) := by
  have h1 : (2 : ℝ) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2 : 1 - (2 : ℝ) ^ (1 - r) ≠ 0 := (sub_pos.mpr (two_rpow_one_sub_lt_one hr)).ne'
  have h3 : (2 : ℝ) ^ (r - 1) - 1 ≠ 0 := (two_rpow_sub_one_pos hr).ne'
  have hprod : (2 : ℝ) ^ (r - 1) * (1 - (2 : ℝ) ^ (1 - r)) = 2 ^ (r - 1) - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add two_pos, show (r - 1) + (1 - r) = 0 by ring,
      Real.rpow_zero]
  rw [← hprod]
  field_simp

private lemma two_pow_mul_inv_rpow {r : ℝ} (k : ℕ) :
    (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ r = ((2 : ℝ) ^ (1 - r)) ^ k := by
  have h1 : ((2 : ℝ)⁻¹ ^ k) ^ r = ((2 : ℝ)⁻¹ ^ r) ^ k := by
    rw [← Real.rpow_natCast (2 : ℝ)⁻¹ k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) r,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ r = (2 : ℝ) ^ (1 - r) := by
    rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos, ← sub_eq_add_neg]
  rw [h1, ← mul_pow, h2]

private lemma sum_telescope_le {f g : ℕ → ℝ} (hstep : ∀ k : ℕ, f (k + 1) + g k ≤ f k) (n : ℕ) :
    f n + ∑ k ∈ range n, g k ≤ f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih, hstep n]

private lemma le_sum_telescope {f g : ℕ → ℝ} (hstep : ∀ k : ℕ, f k ≤ f (k + 1) + g k) (n : ℕ) :
    f 0 ≤ f n + ∑ k ∈ range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih, hstep n]

private lemma pythagorean_step_identity {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (r : ℝ) (k : ℕ) :
    ‖(x + (2 : ℝ)⁻¹ ^ k • y) + x‖ ^ r = 2 ^ r * ‖x + (2 : ℝ)⁻¹ ^ (k + 1) • y‖ ^ r ∧
      ‖(x + (2 : ℝ)⁻¹ ^ k • y) - x‖ ^ r = ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r := by
  have hadd : (x + (2 : ℝ)⁻¹ ^ k • y) + x = (2 : ℝ) • (x + (2 : ℝ)⁻¹ ^ (k + 1) • y) := by
    rw [smul_add, smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      two_smul]
    abel
  have hsub : (x + (2 : ℝ)⁻¹ ^ k • y) - x = (2 : ℝ)⁻¹ ^ k • y := add_sub_cancel_left x _
  refine ⟨?_, ?_⟩
  · rw [hadd, norm_smul, Real.norm_of_nonneg zero_le_two,
      Real.mul_rpow zero_le_two (norm_nonneg _)]
  · rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]

private lemma tendsto_geom_sum_const {C r : ℝ} (hr : 1 < r) (a : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ) ^ (1 - r)) ^ k * a)
      atTop (𝓝 ((C / (2 ^ (r - 1) - 1)) * a)) := by
  have hgeom : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, ((2 : ℝ) ^ (1 - r)) ^ k) atTop
      (𝓝 (1 - (2 : ℝ) ^ (1 - r))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _)
      (two_rpow_one_sub_lt_one hr)).tendsto_sum_nat
  have hlim : Tendsto
      (fun n : ℕ ↦ (C / (2 : ℝ) ^ (r - 1)) * (∑ k ∈ range n, ((2 : ℝ) ^ (1 - r)) ^ k) * a)
      atTop (𝓝 ((C / (2 ^ (r - 1) - 1)) * a)) := by
    have h1 := (hgeom.const_mul (C / (2 : ℝ) ^ (r - 1))).mul_const a
    rwa [two_rpow_sub_one_mul_inv_one_sub hr] at h1
  refine hlim.congr fun n ↦ ?_
  rw [mul_sum, sum_mul]

end PythagoreanHelpers

/-- **Cheng--Ross Pythagorean inequality (lower weak parallelogram case)**: if `X` is a lower
`r`-weak parallelogram space with constant `C` and `x` is Birkhoff--James orthogonal to `y` over
`ℝ`, then `‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r`. -/
theorem IsLowerWeakParallelogram.birkhoffOrthogonal_pythagorean
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {r C : ℝ}
    (h : IsLowerWeakParallelogram X r C) {x y : X}
    (horth : NormedSpace.IsBirkhoffOrthogonal ℝ x y) :
    ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r := by
  obtain ⟨_, hr, hineq⟩ := isLowerWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h2r_pos : 0 < (2 : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos two_pos _
  have h2div : (2 : ℝ) ^ r / (2 : ℝ) ^ (r - 1) = 2 := by
    rw [← Real.rpow_sub two_pos, sub_sub_cancel, Real.rpow_one]
  let D : ℕ → ℝ := fun k ↦ ‖x + (2 : ℝ)⁻¹ ^ k • y‖ ^ r - ‖x‖ ^ r
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * D k
  let g : ℕ → ℝ := fun k ↦ (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ) ^ (1 - r)) ^ k * ‖y‖ ^ r
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact Real.rpow_le_rpow (norm_nonneg x)
      ((NormedSpace.isBirkhoffOrthogonal_def.mp horth) ((2 : ℝ)⁻¹ ^ k)) hr0.le
  have hstep : ∀ k : ℕ, f (k + 1) + g k ≤ f k := by
    intro k
    obtain ⟨hadd, hsub⟩ := pythagorean_step_identity x y r k
    have hpar := hineq (x + (2 : ℝ)⁻¹ ^ k • y) x
    rw [hadd, hsub] at hpar
    have hdiv := div_le_div_of_nonneg_right hpar h2r_pos.le
    rw [add_div, mul_div_right_comm, h2div, mul_div_cancel_left₀ _ h2r_pos.ne'] at hdiv
    have hcoeff : C * (((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r) / (2 : ℝ) ^ (r - 1) =
        (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r := by ring
    have hD : 2 * D (k + 1) + (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r ≤ D k := by
      dsimp only [D]
      linarith [hdiv, hcoeff]
    have hmul := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hg_eq :
        (2 : ℝ) ^ k * ((C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r) = g k := by
      dsimp only [g]
      rw [← two_pow_mul_inv_rpow (r := r) k]
      ring
    have hf_eq : (2 : ℝ) ^ k * (2 * D (k + 1)) = f (k + 1) := by
      dsimp only [f]
      rw [pow_succ']
      ring
    rw [mul_add, hf_eq, hg_eq] at hmul
    exact hmul
  have hfin : ∀ n : ℕ, ∑ k ∈ range n, g k ≤ ‖x + y‖ ^ r - ‖x‖ ^ r := fun n ↦ by
    have ht := sum_telescope_le hstep n
    have h0 : f 0 = ‖x + y‖ ^ r - ‖x‖ ^ r := by simp [f, D]
    linarith [hf_nonneg n]
  have hlim : (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r - ‖x‖ ^ r :=
    le_of_tendsto (tendsto_geom_sum_const hr (‖y‖ ^ r)) (Eventually.of_forall hfin)
  linarith

/-- Complex/RCLike scalar convenience form of the lower weak parallelogram Cheng--Ross Pythagorean
inequality. -/
theorem IsLowerWeakParallelogram.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal
    {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] {r C : ℝ}
    (h : IsLowerWeakParallelogram X r C) {x y : X}
    (horth : NormedSpace.IsBirkhoffOrthogonal 𝕜 x y) :
    ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r ≤ ‖x + y‖ ^ r :=
  h.birkhoffOrthogonal_pythagorean horth.restrictScalars

/-- **Cheng--Ross Pythagorean inequality (upper weak parallelogram case)**: if `X` is an upper
`r`-weak parallelogram space with constant `C` and `x` is Birkhoff--James orthogonal to `y` over
`ℝ`, then `‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r`. -/
theorem IsUpperWeakParallelogram.birkhoffOrthogonal_pythagorean
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {r C : ℝ}
    (h : IsUpperWeakParallelogram X r C) {x y : X}
    (horth : NormedSpace.IsBirkhoffOrthogonal ℝ x y) :
    ‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r := by
  obtain ⟨_, hr, hineq⟩ := isUpperWeakParallelogram_iff.mp h
  have hr0 : 0 < r := zero_lt_one.trans hr
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx
  · have hxy_norm : ‖x + y‖ = ‖y‖ := by
      refine le_antisymm ?_ ?_
      · exact (norm_add_le x y).trans_eq (by rw [← hx0, zero_add])
      · have hsub := norm_sub_le (x + y) x
        rw [add_sub_cancel_left, ← hx0, add_zero] at hsub
        exact hsub
    have hzero : ‖x‖ ^ r = 0 := by rw [← hx0, Real.zero_rpow hr0.ne']
    rw [hzero, zero_add, hxy_norm]
    exact h.one_le_const_div_two_rpow_sub_one y
  · have hsmooth : NormedSpace.IsSmoothNorm X := h.isSmoothNorm
    obtain ⟨φ, hφ⟩ :=
      (NormedSpace.dualitySet_subsingleton_iff_exists_hasDerivAt hx).mp
        (hsmooth.dualitySet_subsingleton x)
    have hmin : IsLocalMin (fun t : ℝ ↦ ‖x + t • y‖) 0 :=
      Eventually.of_forall fun t ↦ by simpa using (NormedSpace.isBirkhoffOrthogonal_def.mp horth) t
    have hφy0 : φ y = 0 := hmin.hasDerivAt_eq_zero (hφ y)
    have hderiv_rpow : HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖ ^ r) 0 0 := by
      have h0 : ‖x + (0 : ℝ) • y‖ ≠ 0 := by simpa using hx.ne'
      have hd := (hφy0 ▸ hφ y).rpow_const (p := r) (Or.inl h0)
      simpa using hd
    let D : ℕ → ℝ := fun k ↦ ‖x + (2 : ℝ)⁻¹ ^ k • y‖ ^ r - ‖x‖ ^ r
    let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * D k
    let g : ℕ → ℝ := fun k ↦ (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ) ^ (1 - r)) ^ k * ‖y‖ ^ r
    have hf_tendsto : Tendsto f atTop (𝓝 0) := by
      have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * (‖x + t • y‖ ^ r - ‖x‖ ^ r)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hderiv_rpow.tendsto_slope_zero
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨?_, Eventually.of_forall fun n ↦ pow_ne_zero n (by norm_num)⟩
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      refine (hsl.comp hpow).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, f, D]
      rw [inv_pow, inv_inv]
    have h2r_pos : 0 < (2 : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos two_pos _
    have h2div : (2 : ℝ) ^ r / (2 : ℝ) ^ (r - 1) = 2 := by
      rw [← Real.rpow_sub two_pos, sub_sub_cancel, Real.rpow_one]
    have hstep : ∀ k : ℕ, f k ≤ f (k + 1) + g k := by
      intro k
      obtain ⟨hadd, hsub⟩ := pythagorean_step_identity x y r k
      have hpar := hineq (x + (2 : ℝ)⁻¹ ^ k • y) x
      rw [hadd, hsub] at hpar
      have hdiv := div_le_div_of_nonneg_right hpar h2r_pos.le
      rw [add_div, mul_div_cancel_left₀ _ h2r_pos.ne', mul_div_right_comm, h2div] at hdiv
      have hcoeff : C * (((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r) / (2 : ℝ) ^ (r - 1) =
          (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r := by ring
      have hD :
          D k ≤ 2 * D (k + 1) + (C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r := by
        dsimp only [D]
        linarith [hdiv, hcoeff]
      have hmul := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
      have hg_eq :
          (2 : ℝ) ^ k * ((C / (2 : ℝ) ^ (r - 1)) * ((2 : ℝ)⁻¹ ^ k) ^ r * ‖y‖ ^ r) = g k := by
        dsimp only [g]
        rw [← two_pow_mul_inv_rpow (r := r) k]
        ring
      have hf_eq : (2 : ℝ) ^ k * (2 * D (k + 1)) = f (k + 1) := by
        dsimp only [f]
        rw [pow_succ']
        ring
      rw [mul_add, hf_eq, hg_eq] at hmul
      exact hmul
    have hfin : ∀ n : ℕ, ‖x + y‖ ^ r - ‖x‖ ^ r ≤ f n + ∑ k ∈ range n, g k := fun n ↦ by
      have ht := le_sum_telescope hstep n
      have h0 : f 0 = ‖x + y‖ ^ r - ‖x‖ ^ r := by simp [f, D]
      linarith
    have hlim : ‖x + y‖ ^ r - ‖x‖ ^ r ≤ 0 + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (hf_tendsto.add (tendsto_geom_sum_const hr (‖y‖ ^ r))) (Eventually.of_forall hfin)
    linarith

/-- Complex/RCLike scalar convenience form of the upper weak parallelogram Cheng--Ross Pythagorean
inequality. -/
theorem IsUpperWeakParallelogram.birkhoffOrthogonal_pythagorean_of_isBirkhoffOrthogonal
    {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] {r C : ℝ}
    (h : IsUpperWeakParallelogram X r C) {x y : X}
    (horth : NormedSpace.IsBirkhoffOrthogonal 𝕜 x y) :
    ‖x + y‖ ^ r ≤ ‖x‖ ^ r + (C / (2 ^ (r - 1) - 1)) * ‖y‖ ^ r :=
  h.birkhoffOrthogonal_pythagorean horth.restrictScalars

/-! ### Sharpness and nontriviality witnesses -/

/-- `ℝ` is an upper `2`-weak parallelogram space with constant `1`. -/
theorem isUpperWeakParallelogram_two_one_real : IsUpperWeakParallelogram ℝ 2 1 :=
  isUpperWeakParallelogram_two_one_of_innerProductSpaceable ℝ

/-- In any inner product space over `[RCLike 𝕜]`, the `2`-LWP(`1`) and `2`-UWP(`1`) Cheng--Ross
Pythagorean inequalities coincide and hold with equality whenever `x` is Birkhoff--James
orthogonal to `y`. -/
theorem birkhoffOrthogonal_pythagorean_eq_of_innerProductSpace
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    {x y : X} (horth : NormedSpace.IsBirkhoffOrthogonal 𝕜 x y) :
    ‖x + y‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) + (1 / (2 ^ ((2 : ℝ) - 1) - 1)) * ‖y‖ ^ (2 : ℝ) := by
  have hinner : @inner 𝕜 X _ x y = 0 := NormedSpace.isBirkhoffOrthogonal_iff_inner_eq_zero.mp horth
  have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜) x y, hinner, map_zero, mul_zero, add_zero]
  rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
  norm_num
  exact hsq

/-- Nontriviality and sharpness witness on `EuclideanSpace ℝ (Fin 2)`: there exist nonzero
Birkhoff--James orthogonal vectors achieving equality in both Cheng--Ross Pythagorean bounds. -/
theorem exists_birkhoffOrthogonal_pythagorean_eq_euclidean_fin_two :
    ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ 0 ∧ y ≠ 0 ∧
      NormedSpace.IsBirkhoffOrthogonal ℝ x y ∧
      ‖x + y‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) + (1 / (2 ^ ((2 : ℝ) - 1) - 1)) * ‖y‖ ^ (2 : ℝ) := by
  let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hx : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x] at h1
  have hy : y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [y] at h1
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ x y = 0 := by
    simp [x, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have horth : NormedSpace.IsBirkhoffOrthogonal ℝ x y :=
    NormedSpace.isBirkhoffOrthogonal_iff_inner_eq_zero.mpr hinner
  exact ⟨x, y, hx, hy, horth, birkhoffOrthogonal_pythagorean_eq_of_innerProductSpace horth⟩

end BanachSpace
