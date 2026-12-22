/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Pólya's Triangle Space-Filling Curve and Dyadic Borel Partitions of Disks

Construction of Pólya's continuous space-filling curve mapping $[0, 1]$ onto the right-isosceles
triangle $\{z \in \mathbb{C} \mid 0 \le \mathrm{Im}\, z \text{ and } |\mathrm{Re}\, z| +
\mathrm{Im}\, z \le 1\}$, together with affine rescalings covering arbitrary closed disks
$\{z \in \mathbb{C} \mid \|z\| \le R\}$ and their nested dyadic prefix sets and Borel slices.

## Main declarations

* `PolyaCurve.polyaTriangle`, `PolyaCurve.isCompact_polyaTriangle`,
  `PolyaCurve.convex_polyaTriangle`, `PolyaCurve.square_subset_polyaTriangle`,
  `PolyaCurve.neg_one_notMem_upperStrip`
* `PolyaCurve.f₀`, `PolyaCurve.f₁`, `PolyaCurve.polyaTriangle_eq_image_f₀_union_image_f₁`
* `PolyaCurve.approxCurve`, `PolyaCurve.continuous_approxCurve`,
  `PolyaCurve.norm_approxCurve_succ_sub_le`
* `PolyaCurve.curve`, `PolyaCurve.continuous_curve`, `PolyaCurve.surjOn_curve_polyaTriangle`,
  `PolyaCurve.norm_curve_sub_le_of_mem_dyadic`
* `PolyaCurve.scaledCurve`, `PolyaCurve.closedDisk_subset_image_scaledCurve`,
  `PolyaCurve.lt_norm_scaledCurve_zero`, `PolyaCurve.prefixSet`, `PolyaCurve.sliceSet`

## References

* Zlatko Drmač, Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational
  Analysis of Nonlinear Dynamics*, arXiv:2312.15837 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex Function

namespace PolyaCurve

/-! ### 1. The right-isosceles Pólya triangle -/

/-- The right-isosceles Pólya triangle in `ℂ` with vertices `-1`, `1`, and `I`. -/
def polyaTriangle : Set ℂ :=
  {z : ℂ | 0 ≤ z.im ∧ |z.re| + z.im ≤ 1}

theorem polyaTriangle_def :
    polyaTriangle = {z : ℂ | 0 ≤ z.im ∧ |z.re| + z.im ≤ 1} := rfl

@[simp, grind =] theorem mem_polyaTriangle {z : ℂ} :
    z ∈ polyaTriangle ↔ 0 ≤ z.im ∧ |z.re| + z.im ≤ 1 := Iff.rfl

theorem neg_one_mem_polyaTriangle : (-1 : ℂ) ∈ polyaTriangle := by
  simp [polyaTriangle]

theorem one_mem_polyaTriangle : (1 : ℂ) ∈ polyaTriangle := by
  simp [polyaTriangle]

theorem I_mem_polyaTriangle : (I : ℂ) ∈ polyaTriangle := by
  simp [polyaTriangle]

theorem zero_mem_polyaTriangle : (0 : ℂ) ∈ polyaTriangle := by
  simp [polyaTriangle]

/-- Every point of `polyaTriangle` lies in the closed unit disk of `ℂ`. -/
theorem norm_le_one_of_mem_polyaTriangle {z : ℂ} (hz : z ∈ polyaTriangle) : ‖z‖ ≤ 1 := by
  rcases hz with ⟨him0, hsum⟩
  have hre_abs : |z.re| ≤ 1 - z.im := by linarith
  have him1 : z.im ≤ 1 := by linarith [abs_nonneg z.re]
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : z.re ^ 2 ≤ (1 - z.im) ^ 2 := by
      have habs : |z.re| ^ 2 ≤ (1 - z.im) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg z.re) hre_abs 2
      simpa [sq_abs] using habs
    nlinarith
  rw [Complex.norm_def, Real.sqrt_le_one]
  simpa [Complex.normSq_apply, sq] using hsq

/-- The diameter of `polyaTriangle` is bounded by `2`. -/
theorem norm_sub_le_two_of_mem_polyaTriangle {z w : ℂ}
    (hz : z ∈ polyaTriangle) (hw : w ∈ polyaTriangle) : ‖z - w‖ ≤ 2 :=
  (norm_sub_le z w).trans <| by
    linarith [norm_le_one_of_mem_polyaTriangle hz, norm_le_one_of_mem_polyaTriangle hw]

/-- `polyaTriangle` is closed in `ℂ`. -/
theorem isClosed_polyaTriangle : IsClosed polyaTriangle :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le ((continuous_abs.comp Complex.continuous_re).add Complex.continuous_im)
      continuous_const)

/-- `polyaTriangle` is compact in `ℂ`. -/
theorem isCompact_polyaTriangle : IsCompact polyaTriangle :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1) isClosed_polyaTriangle
    fun z hz ↦ by simpa using norm_le_one_of_mem_polyaTriangle hz

/-- `polyaTriangle` is convex over `ℝ`. -/
theorem convex_polyaTriangle : Convex ℝ polyaTriangle := by
  intro z hz w hw a b ha hb hab
  rcases hz with ⟨hz0, hz1⟩
  rcases hw with ⟨hw0, hw1⟩
  refine ⟨?_, ?_⟩
  · simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    positivity
  · simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, sub_zero,
      zero_mul, add_zero]
    have habs : |a * z.re + b * w.re| ≤ a * |z.re| + b * |w.re| :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc |a * z.re + b * w.re| + (a * z.im + b * w.im)
        ≤ a * |z.re| + b * |w.re| + (a * z.im + b * w.im) := by linarith
      _ = a * (|z.re| + z.im) + b * (|w.re| + w.im) := by ring
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith

/-- `polyaTriangle` contains the closed axis-aligned rectangle `[-1/3, 1/3] × [1/6, 1/2]`. -/
theorem square_subset_polyaTriangle :
    {z : ℂ | z.re ∈ Icc (-1 / 3 : ℝ) (1 / 3) ∧ z.im ∈ Icc (1 / 6 : ℝ) (1 / 2)} ⊆
      polyaTriangle := by
  rintro z ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
  refine ⟨by linarith, ?_⟩
  have habs : |z.re| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, hre2⟩
  linarith

/-- The closed disk of radius `1 / 6` centered at `I / 3` lies inside the inscribed rectangle and
hence inside `polyaTriangle`. -/
theorem closedBall_subset_polyaTriangle :
    Metric.closedBall (I / 3 : ℂ) (1 / 6) ⊆ polyaTriangle := by
  intro z hz
  apply square_subset_polyaTriangle
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hre : |z.re| ≤ 1 / 6 := by
    have h1 := Complex.abs_re_le_norm (z - I / 3)
    simpa using h1.trans hz
  have him : |z.im - 1 / 3| ≤ 1 / 6 := by
    have h1 := Complex.abs_im_le_norm (z - I / 3)
    simpa [div_eq_mul_inv] using h1.trans hz
  rw [abs_le] at hre him
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The left vertex `-1` of `polyaTriangle` lies strictly outside the strip `{z | 1/6 ≤ z.im}`. -/
theorem neg_one_notMem_upperStrip : (-1 : ℂ) ∉ {z : ℂ | (1 / 6 : ℝ) ≤ z.im} := by
  simp

/-! ### 2. Contractive reflection-similitudes `f₀` and `f₁` -/

/-- Left contractive affine reflection-similitude subdividing `polyaTriangle`. -/
def f₀ (z : ℂ) : ℂ :=
  (-1 + I) / 2 + ((1 + I) / 2) * star z

/-- Right contractive affine reflection-similitude subdividing `polyaTriangle`. -/
def f₁ (z : ℂ) : ℂ :=
  (1 + I) / 2 + ((1 - I) / 2) * star z

private lemma f₀_def (z : ℂ) : f₀ z = (-1 + I) / 2 + ((1 + I) / 2) * star z := rfl

private lemma f₁_def (z : ℂ) : f₁ z = (1 + I) / 2 + ((1 - I) / 2) * star z := rfl

@[simp] theorem f₀_re (z : ℂ) : (f₀ z).re = (z.re + z.im - 1) / 2 := by
  simp [f₀, add_div, sub_div]; ring

@[simp] theorem f₀_im (z : ℂ) : (f₀ z).im = (z.re - z.im + 1) / 2 := by
  simp [f₀, add_div, sub_div]; ring

@[simp] theorem f₁_re (z : ℂ) : (f₁ z).re = (1 + z.re - z.im) / 2 := by
  simp [f₁, add_div, sub_div]; ring

@[simp] theorem f₁_im (z : ℂ) : (f₁ z).im = (1 - z.re - z.im) / 2 := by
  simp [f₁, add_div, sub_div]; ring

@[simp] theorem f₀_neg_one : f₀ (-1) = -1 := by
  apply Complex.ext <;> simp; norm_num

@[simp] theorem f₀_one : f₀ 1 = I := by
  apply Complex.ext <;> simp

@[simp] theorem f₀_I : f₀ I = 0 := by
  apply Complex.ext <;> simp

@[simp] theorem f₁_neg_one : f₁ (-1) = I := by
  apply Complex.ext <;> simp

@[simp] theorem f₁_one : f₁ 1 = 1 := by
  apply Complex.ext <;> simp

@[simp] theorem f₁_I : f₁ I = 0 := by
  apply Complex.ext <;> simp

/-- `f₀` is continuous on `ℂ`. -/
theorem continuous_f₀ : Continuous f₀ :=
  continuous_const.add (continuous_const.mul continuous_star)

/-- `f₁` is continuous on `ℂ`. -/
theorem continuous_f₁ : Continuous f₁ :=
  continuous_const.add (continuous_const.mul continuous_star)

private lemma norm_one_add_I_div_two : ‖((1 + I) / 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, Complex.norm_two, Complex.norm_def, Complex.normSq_apply]
  simp only [add_re, one_re, I_re, add_zero, add_im, one_im, I_im, zero_add, mul_one]
  rw [show (1 + 1 : ℝ) = 2 by norm_num,
    div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr two_pos).ne']
  simp [one_mul]

private lemma norm_one_sub_I_div_two : ‖((1 - I) / 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, Complex.norm_two, Complex.norm_def, Complex.normSq_apply]
  simp only [sub_re, one_re, I_re, sub_zero, sub_im, one_im, I_im, zero_sub, mul_neg, mul_one,
    neg_neg]
  rw [show (1 + 1 : ℝ) = 2 by norm_num,
    div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr two_pos).ne']
  simp [one_mul]

/-- `f₀` scales Euclidean distances by `1 / √2`. -/
theorem norm_f₀_sub_eq (z w : ℂ) : ‖f₀ z - f₀ w‖ = (1 / Real.sqrt 2) * ‖z - w‖ := by
  have hsub : f₀ z - f₀ w = ((1 + I) / 2) * star (z - w) := by simp [f₀]; ring
  rw [hsub, norm_mul, norm_star, norm_one_add_I_div_two]

/-- Contraction bound for `f₀` with ratio `1 / √2`. -/
theorem norm_f₀_sub_le (z w : ℂ) : ‖f₀ z - f₀ w‖ ≤ (1 / Real.sqrt 2) * ‖z - w‖ :=
  (norm_f₀_sub_eq z w).le

/-- `f₁` scales Euclidean distances by `1 / √2`. -/
theorem norm_f₁_sub_eq (z w : ℂ) : ‖f₁ z - f₁ w‖ = (1 / Real.sqrt 2) * ‖z - w‖ := by
  have hsub : f₁ z - f₁ w = ((1 - I) / 2) * star (z - w) := by simp [f₁]; ring
  rw [hsub, norm_mul, norm_star, norm_one_sub_I_div_two]

/-- Contraction bound for `f₁` with ratio `1 / √2`. -/
theorem norm_f₁_sub_le (z w : ℂ) : ‖f₁ z - f₁ w‖ ≤ (1 / Real.sqrt 2) * ‖z - w‖ :=
  (norm_f₁_sub_eq z w).le

/-- `f₀` maps `polyaTriangle` into itself. -/
theorem f₀_mem_polyaTriangle {z : ℂ} (hz : z ∈ polyaTriangle) : f₀ z ∈ polyaTriangle := by
  rcases hz with ⟨him, hsum⟩
  have hre1 : -z.re ≤ |z.re| := neg_le_abs z.re
  have hre2 : z.re ≤ |z.re| := le_abs_self z.re
  refine ⟨by simp; linarith, ?_⟩
  simp only [f₀_re, f₀_im]
  have hneg : (z.re + z.im - 1) / 2 ≤ 0 := by linarith
  rw [abs_of_nonpos hneg]
  linarith

/-- Image inclusion `f₀ '' polyaTriangle ⊆ polyaTriangle`. -/
theorem image_f₀_subset_polyaTriangle : f₀ '' polyaTriangle ⊆ polyaTriangle := by
  rintro _ ⟨z, hz, rfl⟩; exact f₀_mem_polyaTriangle hz

/-- `f₁` maps `polyaTriangle` into itself. -/
theorem f₁_mem_polyaTriangle {z : ℂ} (hz : z ∈ polyaTriangle) : f₁ z ∈ polyaTriangle := by
  rcases hz with ⟨him, hsum⟩
  have hre1 : -z.re ≤ |z.re| := neg_le_abs z.re
  have hre2 : z.re ≤ |z.re| := le_abs_self z.re
  refine ⟨by simp; linarith, ?_⟩
  simp only [f₁_re, f₁_im]
  have hpos : 0 ≤ (1 + z.re - z.im) / 2 := by linarith
  rw [abs_of_nonneg hpos]
  linarith

/-- Image inclusion `f₁ '' polyaTriangle ⊆ polyaTriangle`. -/
theorem image_f₁_subset_polyaTriangle : f₁ '' polyaTriangle ⊆ polyaTriangle := by
  rintro _ ⟨z, hz, rfl⟩; exact f₁_mem_polyaTriangle hz

/-- Self-similar decomposition `polyaTriangle = f₀ '' polyaTriangle ∪ f₁ '' polyaTriangle`. -/
theorem polyaTriangle_eq_image_f₀_union_image_f₁ :
    polyaTriangle = f₀ '' polyaTriangle ∪ f₁ '' polyaTriangle := by
  apply Subset.antisymm
  · intro w ⟨hw_im, hw_sum⟩
    rcases le_total w.re 0 with hw_re | hw_re
    · left
      have habs : |w.re| = -w.re := abs_of_nonpos hw_re
      refine ⟨⟨w.re + w.im, 1 + w.re - w.im⟩, ⟨by dsimp; linarith, ?_⟩, ?_⟩
      · dsimp
        rcases le_total 0 (w.re + w.im) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      · apply Complex.ext <;> simp <;> ring
    · right
      have habs : |w.re| = w.re := abs_of_nonneg hw_re
      refine ⟨⟨w.re - w.im, 1 - w.re - w.im⟩, ⟨by dsimp; linarith, ?_⟩, ?_⟩
      · dsimp
        rcases le_total 0 (w.re - w.im) with h | h
        · rw [abs_of_nonneg h]; linarith
        · rw [abs_of_nonpos h]; linarith
      · apply Complex.ext <;> simp <;> ring
  · exact union_subset image_f₀_subset_polyaTriangle image_f₁_subset_polyaTriangle

/-! ### 3. Piecewise-linear approximations `approxCurve` -/

/-- Recursive piecewise-linear approximations to Pólya's curve on `ℝ` (clamped outside `[0, 1]`). -/
def approxCurve : ℕ → ℝ → ℂ
  | 0, t => ((2 * min (max t 0) 1 - 1 : ℝ) : ℂ)
  | n + 1, t => if t ≤ 1 / 2 then f₀ (approxCurve n (2 * t)) else f₁ (approxCurve n (2 * t - 1))

theorem approxCurve_zero (t : ℝ) :
    approxCurve 0 t = ((2 * min (max t 0) 1 - 1 : ℝ) : ℂ) := rfl

theorem approxCurve_succ (n : ℕ) (t : ℝ) :
    approxCurve (n + 1) t =
      if t ≤ 1 / 2 then f₀ (approxCurve n (2 * t)) else f₁ (approxCurve n (2 * t - 1)) := rfl

/-- `approxCurve n` is constant `-1` on `(-∞, 0]`. -/
theorem approxCurve_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : approxCurve n t = -1 := by
  induction n generalizing t with
  | zero => simp [approxCurve, max_eq_right ht]
  | succ n ih =>
    have ht2 : t ≤ 1 / 2 := by linarith
    rw [approxCurve_succ, ite_eq_left_iff.mpr fun h ↦ (h ht2).elim,
      ih (by linarith : 2 * t ≤ 0), f₀_neg_one]

/-- `approxCurve n` is constant `1` on `[1, ∞)`. -/
theorem approxCurve_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : approxCurve n t = 1 := by
  induction n generalizing t with
  | zero =>
    have h0 : 0 ≤ t := by linarith
    simp [approxCurve, max_eq_left h0, min_eq_right ht]; norm_num
  | succ n ih =>
    have ht2 : ¬ t ≤ 1 / 2 := by linarith
    rw [approxCurve_succ, ite_eq_right_iff.mpr fun h ↦ (ht2 h).elim,
      ih (by linarith : 1 ≤ 2 * t - 1), f₁_one]

@[simp] theorem approxCurve_apply_zero (n : ℕ) : approxCurve n 0 = -1 :=
  approxCurve_of_nonpos n le_rfl

@[simp] theorem approxCurve_apply_one (n : ℕ) : approxCurve n 1 = 1 :=
  approxCurve_of_one_le n le_rfl

/-- Every approximation `approxCurve n` is continuous on `ℝ`. -/
theorem continuous_approxCurve (n : ℕ) : Continuous (approxCurve n) := by
  induction n with
  | zero =>
    change Continuous fun t : ℝ ↦ ((2 * min (max t 0) 1 - 1 : ℝ) : ℂ)
    fun_prop
  | succ n ih =>
    change Continuous fun t : ℝ ↦
      if t ≤ 1 / 2 then f₀ (approxCurve n (2 * t)) else f₁ (approxCurve n (2 * t - 1))
    refine Continuous.if_le (continuous_f₀.comp (ih.comp (continuous_const.mul continuous_id)))
      (continuous_f₁.comp (ih.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      continuous_id continuous_const fun t ht ↦ ?_
    subst ht
    norm_num

/-- Every approximation `approxCurve n` takes values in `polyaTriangle`. -/
theorem approxCurve_mem_polyaTriangle (n : ℕ) (t : ℝ) : approxCurve n t ∈ polyaTriangle := by
  induction n generalizing t with
  | zero =>
    simp only [approxCurve, mem_polyaTriangle, ofReal_im, le_refl, ofReal_re, add_zero, true_and]
    have h0 : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
    have h1 : min (max t 0) 1 ≤ 1 := min_le_right _ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ n ih =>
    rw [approxCurve_succ]
    split_ifs
    · exact f₀_mem_polyaTriangle (ih (2 * t))
    · exact f₁_mem_polyaTriangle (ih (2 * t - 1))

/-- Uniform Cauchy step bound `‖approxCurve (n + 1) t - approxCurve n t‖ ≤ 2 * (1 / √2) ^ n`. -/
theorem norm_approxCurve_succ_sub_le (n : ℕ) (t : ℝ) :
    ‖approxCurve (n + 1) t - approxCurve n t‖ ≤ 2 * (1 / Real.sqrt 2) ^ n := by
  induction n generalizing t with
  | zero =>
    simpa using norm_sub_le_two_of_mem_polyaTriangle
      (approxCurve_mem_polyaTriangle 1 t) (approxCurve_mem_polyaTriangle 0 t)
  | succ n ih =>
    rw [approxCurve_succ (n + 1) t, approxCurve_succ n t, pow_succ']
    split_ifs
    · calc ‖f₀ (approxCurve (n + 1) (2 * t)) - f₀ (approxCurve n (2 * t))‖
          ≤ (1 / Real.sqrt 2) * ‖approxCurve (n + 1) (2 * t) - approxCurve n (2 * t)‖ :=
            norm_f₀_sub_le _ _
        _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ n) := by
            gcongr; exact ih (2 * t)
        _ = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by ring
    · calc ‖f₁ (approxCurve (n + 1) (2 * t - 1)) - f₁ (approxCurve n (2 * t - 1))‖
          ≤ (1 / Real.sqrt 2) * ‖approxCurve (n + 1) (2 * t - 1) - approxCurve n (2 * t - 1)‖ :=
            norm_f₁_sub_le _ _
        _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ n) := by
            gcongr; exact ih (2 * t - 1)
        _ = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by ring

/-! ### 4. Uniform limit `curve`, surjectivity, and dyadic Hölder/diameter bounds -/

private lemma one_div_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact div_lt_one (by positivity) |>.mpr h1

private lemma one_div_sqrt_two_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity

/-- Pólya's continuous space-filling curve `ℝ → ℂ`, defined as the limit of `approxCurve n`. -/
def curve (t : ℝ) : ℂ :=
  limUnder atTop (fun n ↦ approxCurve n t)

theorem curve_def (t : ℝ) : curve t = limUnder atTop (fun n ↦ approxCurve n t) := rfl

private lemma cauchySeq_approxCurve (t : ℝ) : CauchySeq (fun n ↦ approxCurve n t) :=
  cauchySeq_of_le_geometric (1 / Real.sqrt 2) 2 one_div_sqrt_two_lt_one fun n ↦ by
    rw [dist_comm, dist_eq_norm]
    exact norm_approxCurve_succ_sub_le n t

/-- Pointwise convergence `approxCurve n t → curve t`. -/
theorem tendsto_approxCurve (t : ℝ) :
    Tendsto (fun n ↦ approxCurve n t) atTop (𝓝 (curve t)) :=
  (cauchySeq_approxCurve t).tendsto_limUnder

/-- Uniform tail estimate `‖approxCurve n t - curve t‖` via the geometric contraction ratio. -/
theorem norm_approxCurve_sub_curve_le (n : ℕ) (t : ℝ) :
    ‖approxCurve n t - curve t‖ ≤
      2 * (1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2) := by
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto (1 / Real.sqrt 2) 2 one_div_sqrt_two_lt_one
    (fun k ↦ by rw [dist_comm, dist_eq_norm]; exact norm_approxCurve_succ_sub_le k t)
    (tendsto_approxCurve t) n

/-- Uniform convergence of `approxCurve` to `curve` on `ℝ`. -/
theorem tendstoUniformly_approxCurve : TendstoUniformly approxCurve curve atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hpos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr one_div_sqrt_two_lt_one
  have htend : Tendsto (fun n : ℕ ↦ 2 * (1 / Real.sqrt 2) ^ n / (1 - 1 / Real.sqrt 2))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one one_div_sqrt_two_nonneg
      one_div_sqrt_two_lt_one).const_mul 2).div_const (1 - 1 / Real.sqrt 2)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_comm, dist_eq_norm]
  exact (norm_approxCurve_sub_curve_le n t).trans_lt hn

/-- Pólya's curve `curve` is continuous on `ℝ`. -/
theorem continuous_curve : Continuous curve :=
  tendstoUniformly_approxCurve.continuous
    ((Eventually.of_forall continuous_approxCurve).frequently (f := atTop))

/-- Every value of `curve` lies in `polyaTriangle`. -/
theorem curve_mem_polyaTriangle (t : ℝ) : curve t ∈ polyaTriangle :=
  isClosed_polyaTriangle.mem_of_tendsto (tendsto_approxCurve t)
    (Eventually.of_forall fun n ↦ approxCurve_mem_polyaTriangle n t)

/-- `curve` is constant `-1` on `(-∞, 0]`. -/
theorem curve_of_nonpos {t : ℝ} (ht : t ≤ 0) : curve t = -1 :=
  tendsto_nhds_unique (tendsto_approxCurve t)
    (tendsto_const_nhds.congr fun n ↦ (approxCurve_of_nonpos n ht).symm)

/-- `curve` is constant `1` on `[1, ∞)`. -/
theorem curve_of_one_le {t : ℝ} (ht : 1 ≤ t) : curve t = 1 :=
  tendsto_nhds_unique (tendsto_approxCurve t)
    (tendsto_const_nhds.congr fun n ↦ (approxCurve_of_one_le n ht).symm)

@[simp] theorem curve_zero : curve 0 = -1 := curve_of_nonpos le_rfl

@[simp] theorem curve_one : curve 1 = 1 := curve_of_one_le le_rfl

/-- Left self-similarity `curve t = f₀ (curve (2 * t))` for `t ≤ 1 / 2`. -/
theorem curve_eq_f₀_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) : curve t = f₀ (curve (2 * t)) := by
  have h1 : Tendsto (fun n ↦ approxCurve (n + 1) t) atTop (𝓝 (curve t)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_approxCurve t)
  have h2 : Tendsto (fun n ↦ f₀ (approxCurve n (2 * t))) atTop (𝓝 (f₀ (curve (2 * t)))) :=
    continuous_f₀.continuousAt.tendsto.comp (tendsto_approxCurve (2 * t))
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  rw [approxCurve_succ, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- At the midpoint `2⁻¹`, `curve 2⁻¹ = I`. -/
@[simp] theorem curve_inv_two : curve 2⁻¹ = I := by
  rw [curve_eq_f₀_of_le_half (by norm_num), show (2 : ℝ) * 2⁻¹ = 1 by norm_num, curve_one, f₀_one]

/-- Midpoint evaluation `curve (1 / 2) = I`. -/
theorem curve_half : curve (1 / 2) = I := by
  simp [one_div]

/-- Right self-similarity `curve t = f₁ (curve (2 * t - 1))` for `1 / 2 ≤ t`. -/
theorem curve_eq_f₁_of_half_le {t : ℝ} (ht : 1 / 2 ≤ t) : curve t = f₁ (curve (2 * t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [curve_half, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, curve_zero, f₁_neg_one]
  · have hnot : ¬ t ≤ 1 / 2 := not_le.mpr hlt
    have h1 : Tendsto (fun n ↦ approxCurve (n + 1) t) atTop (𝓝 (curve t)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_approxCurve t)
    have h2 : Tendsto (fun n ↦ f₁ (approxCurve n (2 * t - 1))) atTop
        (𝓝 (f₁ (curve (2 * t - 1)))) :=
      continuous_f₁.continuousAt.tendsto.comp (tendsto_approxCurve (2 * t - 1))
    refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
    rw [approxCurve_succ, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- **Surjectivity of Pólya's curve**: `curve` maps `[0, 1]` onto `polyaTriangle`. -/
theorem surjOn_curve_polyaTriangle : SurjOn curve (Icc 0 1) polyaTriangle := by
  have hf₀_im : ∀ w ∈ curve '' Icc (0 : ℝ) 1, f₀ w ∈ curve '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [curve_eq_f₀_of_le_half (by linarith), show 2 * (t / 2) = t by ring]
  have hf₁_im : ∀ w ∈ curve '' Icc (0 : ℝ) 1, f₁ w ∈ curve '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [curve_eq_f₁_of_half_le (by linarith), show 2 * ((t + 1) / 2) - 1 = t by ring]
  have rapprox : ∀ (m : ℕ) (z : ℂ), z ∈ polyaTriangle →
      ∃ w ∈ curve '' Icc (0 : ℝ) 1, ‖z - w‖ ≤ 2 * (1 / Real.sqrt 2) ^ m := by
    intro m
    induction m with
    | zero =>
      intro z hz
      refine ⟨-1, ⟨0, ⟨le_rfl, zero_le_one⟩, curve_zero⟩, ?_⟩
      simpa using norm_sub_le_two_of_mem_polyaTriangle hz neg_one_mem_polyaTriangle
    | succ m ih =>
      intro z hz
      rw [polyaTriangle_eq_image_f₀_union_image_f₁] at hz
      rcases hz with ⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩
      · obtain ⟨w', hw', hdist⟩ := ih z' hz'
        refine ⟨f₀ w', hf₀_im w' hw', ?_⟩
        calc ‖f₀ z' - f₀ w'‖ ≤ (1 / Real.sqrt 2) * ‖z' - w'‖ := norm_f₀_sub_le z' w'
          _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ m) := by gcongr
          _ = 2 * (1 / Real.sqrt 2) ^ (m + 1) := by rw [pow_succ']; ring
      · obtain ⟨w', hw', hdist⟩ := ih z' hz'
        refine ⟨f₁ w', hf₁_im w' hw', ?_⟩
        calc ‖f₁ z' - f₁ w'‖ ≤ (1 / Real.sqrt 2) * ‖z' - w'‖ := norm_f₁_sub_le z' w'
          _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ m) := by gcongr
          _ = 2 * (1 / Real.sqrt 2) ^ (m + 1) := by rw [pow_succ']; ring
  intro z hz
  have hclosed : IsClosed (curve '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image continuous_curve).isClosed
  have htend : Tendsto (fun m : ℕ ↦ (rapprox m z hz).choose) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ 2 * (1 / Real.sqrt 2) ^ m) (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [norm_sub_rev]; exact (rapprox m z hz).choose_spec.2) ?_
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one one_div_sqrt_two_nonneg
      one_div_sqrt_two_lt_one).const_mul 2
  exact hclosed.mem_of_tendsto htend
    (Eventually.of_forall fun m ↦ (rapprox m z hz).choose_spec.1)

/-- Exact image identity `curve '' Icc 0 1 = polyaTriangle`. -/
@[simp] theorem image_curve_Icc : curve '' Icc (0 : ℝ) 1 = polyaTriangle :=
  Subset.antisymm (by rintro _ ⟨t, _, rfl⟩; exact curve_mem_polyaTriangle t)
    surjOn_curve_polyaTriangle

/-- Dyadic oscillation bound on `[k / 2^n, (k + 1) / 2^n]` with sharp constant `2`. -/
theorem norm_curve_sub_le_of_mem_dyadic (n : ℕ) {k : ℕ} (hk : k < 2 ^ n)
    {s t : ℝ} (hs : s ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n))
    (ht : t ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :
    ‖curve s - curve t‖ ≤ 2 * (1 / Real.sqrt 2) ^ n := by
  induction n generalizing k s t with
  | zero =>
    simpa using norm_sub_le_two_of_mem_polyaTriangle
      (curve_mem_polyaTriangle s) (curve_mem_polyaTriangle t)
  | succ n ih =>
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow1 : ((2 : ℝ) ^ (n + 1)) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
    by_cases hlt : k < 2 ^ n
    · have hk1 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hs_half : s ≤ 1 / 2 := by
        calc s ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := hs.2
          _ ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) := by
              rw [hpow1]; push_cast; gcongr
          _ = 1 / 2 := by field_simp
      have ht_half : t ≤ 1 / 2 := by
        calc t ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ (n + 1) := ht.2
          _ ≤ (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) := by
              rw [hpow1]; push_cast; gcongr
          _ = 1 / 2 := by field_simp
      have h2s : 2 * s ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
        rcases hs with ⟨hs1, hs2⟩
        rw [hpow1] at hs1 hs2
        refine ⟨?_, ?_⟩ <;> [have := mul_le_mul_of_nonneg_left hs1 zero_le_two;
          have := mul_le_mul_of_nonneg_left hs2 zero_le_two] <;> field_simp at this ⊢ <;> linarith
      have h2t : 2 * t ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
        rcases ht with ⟨ht1, ht2⟩
        rw [hpow1] at ht1 ht2
        refine ⟨?_, ?_⟩ <;> [have := mul_le_mul_of_nonneg_left ht1 zero_le_two;
          have := mul_le_mul_of_nonneg_left ht2 zero_le_two] <;> field_simp at this ⊢ <;> linarith
      rw [curve_eq_f₀_of_le_half hs_half, curve_eq_f₀_of_le_half ht_half, pow_succ']
      calc ‖f₀ (curve (2 * s)) - f₀ (curve (2 * t))‖
          ≤ (1 / Real.sqrt 2) * ‖curve (2 * s) - curve (2 * t)‖ := norm_f₀_sub_le _ _
        _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ n) := by
            gcongr; exact ih hlt h2s h2t
        _ = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by ring
    · have hge : 2 ^ n ≤ k := le_of_not_gt hlt
      let j : ℕ := k - 2 ^ n
      have hj_eq : k = 2 ^ n + j := (Nat.add_sub_of_le hge).symm
      have hj_lt : j < 2 ^ n := by omega
      have hk_cast : (k : ℝ) = (2 : ℝ) ^ n + (j : ℝ) := by rw [hj_eq]; push_cast; ring
      have hs_half : 1 / 2 ≤ s := by
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) := by field_simp
          _ ≤ (k : ℝ) / 2 ^ (n + 1) := by
              rw [hpow1, hk_cast]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
          _ ≤ s := hs.1
      have ht_half : 1 / 2 ≤ t := by
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ n / (2 * (2 : ℝ) ^ n) := by field_simp
          _ ≤ (k : ℝ) / 2 ^ (n + 1) := by
              rw [hpow1, hk_cast]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
          _ ≤ t := ht.1
      have h2s : 2 * s - 1 ∈ Icc ((j : ℝ) / 2 ^ n) (((j + 1 : ℕ) : ℝ) / 2 ^ n) := by
        rcases hs with ⟨hs1, hs2⟩
        rw [hpow1, hk_cast] at hs1
        have hs2' : s ≤ ((2 : ℝ) ^ n + (j : ℝ) + 1) / (2 * (2 : ℝ) ^ n) := by
          simpa [hpow1, hk_cast, add_assoc] using hs2
        refine ⟨?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left hs1 zero_le_two
          field_simp at this ⊢; linarith
        · have := mul_le_mul_of_nonneg_left hs2' zero_le_two
          push_cast; field_simp at this ⊢; linarith
      have h2t : 2 * t - 1 ∈ Icc ((j : ℝ) / 2 ^ n) (((j + 1 : ℕ) : ℝ) / 2 ^ n) := by
        rcases ht with ⟨ht1, ht2⟩
        rw [hpow1, hk_cast] at ht1
        have ht2' : t ≤ ((2 : ℝ) ^ n + (j : ℝ) + 1) / (2 * (2 : ℝ) ^ n) := by
          simpa [hpow1, hk_cast, add_assoc] using ht2
        refine ⟨?_, ?_⟩
        · have := mul_le_mul_of_nonneg_left ht1 zero_le_two
          field_simp at this ⊢; linarith
        · have := mul_le_mul_of_nonneg_left ht2' zero_le_two
          push_cast; field_simp at this ⊢; linarith
      rw [curve_eq_f₁_of_half_le hs_half, curve_eq_f₁_of_half_le ht_half, pow_succ']
      calc ‖f₁ (curve (2 * s - 1)) - f₁ (curve (2 * t - 1))‖
          ≤ (1 / Real.sqrt 2) * ‖curve (2 * s - 1) - curve (2 * t - 1)‖ := norm_f₁_sub_le _ _
        _ ≤ (1 / Real.sqrt 2) * (2 * (1 / Real.sqrt 2) ^ n) := by
            gcongr; exact ih hj_lt h2s h2t
        _ = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2) ^ n) := by ring

/-! ### 5. Rescaled disk-filling curve `scaledCurve` and dyadic Borel slices -/

/-- Affine-rescaled Pólya curve covering `{z : ℂ | ‖z‖ ≤ R}` for `0 ≤ R` while starting strictly
outside `{z : ℂ | ‖z‖ ≤ R}` at `t = 0`. -/
def scaledCurve (R : ℝ) (t : ℝ) : ℂ :=
  ((6 * (R + 1) : ℝ) : ℂ) * (curve t - I / 3)

theorem scaledCurve_def (R : ℝ) (t : ℝ) :
    scaledCurve R t = ((6 * (R + 1) : ℝ) : ℂ) * (curve t - I / 3) := rfl

/-- `scaledCurve R` is continuous on `ℝ`. -/
theorem continuous_scaledCurve (R : ℝ) : Continuous (scaledCurve R) :=
  continuous_const.mul (continuous_curve.sub continuous_const)

/-- For `0 ≤ R`, `scaledCurve R` maps `[0, 1]` onto a compact set containing `{z | ‖z‖ ≤ R}`. -/
theorem closedDisk_subset_image_scaledCurve {R : ℝ} (hR : 0 ≤ R) :
    {z : ℂ | ‖z‖ ≤ R} ⊆ scaledCurve R '' Icc 0 1 := by
  intro z hz
  have hpos : (0 : ℝ) < 6 * (R + 1) := by positivity
  let w : ℂ := z / ((6 * (R + 1) : ℝ) : ℂ) + I / 3
  have hw_ball : w ∈ Metric.closedBall (I / 3 : ℂ) (1 / 6) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show w - I / 3 = z / ((6 * (R + 1) : ℝ) : ℂ) by ring,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith [show ‖z‖ ≤ R from hz]
  obtain ⟨t, ht, hct⟩ := surjOn_curve_polyaTriangle (closedBall_subset_polyaTriangle hw_ball)
  refine ⟨t, ht, ?_⟩
  rw [scaledCurve_def, hct]
  have hne : ((6 * (R + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  dsimp [w]
  field_simp [hne]
  ring

/-- For `0 ≤ R`, the initial point `scaledCurve R 0` satisfies `R < ‖scaledCurve R 0‖`. -/
theorem lt_norm_scaledCurve_zero {R : ℝ} (hR : 0 ≤ R) : R < ‖scaledCurve R 0‖ := by
  have hre : (scaledCurve R 0).re = -6 * (R + 1) := by
    simp [scaledCurve]
  have habs : 6 * (R + 1) ≤ ‖scaledCurve R 0‖ := by
    calc 6 * (R + 1) = |(scaledCurve R 0).re| := by
          rw [hre, show -6 * (R + 1) = -(6 * (R + 1)) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
      _ ≤ ‖scaledCurve R 0‖ := Complex.abs_re_le_norm _
  linarith

/-- For `0 ≤ R`, `scaledCurve R 0` lies strictly outside `{z : ℂ | ‖z‖ ≤ R}`. -/
theorem scaledCurve_zero_notMem_closedDisk {R : ℝ} (hR : 0 ≤ R) :
    scaledCurve R 0 ∉ {z : ℂ | ‖z‖ ≤ R} :=
  fun h ↦ (lt_norm_scaledCurve_zero hR).not_ge h

/-- Uniform norm bound `‖scaledCurve R t‖ ≤ 12 * (R + 1)` for all `0 ≤ R` and `t : ℝ`. -/
theorem norm_scaledCurve_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖scaledCurve R t‖ ≤ 12 * (R + 1) := by
  rw [scaledCurve_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsub : ‖curve t - I / 3‖ ≤ 2 := by
    calc ‖curve t - I / 3‖ ≤ ‖curve t‖ + ‖(I / 3 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 3 := by
          gcongr
          · exact norm_le_one_of_mem_polyaTriangle (curve_mem_polyaTriangle t)
          · simp
      _ ≤ 2 := by norm_num
  nlinarith

/-- Dyadic oscillation bound for `scaledCurve R` on `[k / 2^n, (k + 1) / 2^n]`. -/
theorem norm_scaledCurve_sub_le_of_mem_dyadic {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {k : ℕ}
    (hk : k < 2 ^ n) {s t : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n))
    (ht : t ∈ Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n)) :
    ‖scaledCurve R s - scaledCurve R t‖ ≤ 12 * (R + 1) * (1 / Real.sqrt 2) ^ n := by
  have hsub : scaledCurve R s - scaledCurve R t =
      ((6 * (R + 1) : ℝ) : ℂ) * (curve s - curve t) := by
    simp [scaledCurve]; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 6 * (R + 1) * ‖curve s - curve t‖
      ≤ 6 * (R + 1) * (2 * (1 / Real.sqrt 2) ^ n) := by
        gcongr; exact norm_curve_sub_le_of_mem_dyadic n hk hs ht
    _ = 12 * (R + 1) * (1 / Real.sqrt 2) ^ n := by ring

/-- Compact dyadic prefix image `scaledCurve R '' [0, k / 2^n]`. -/
def prefixSet (R : ℝ) (n k : ℕ) : Set ℂ :=
  scaledCurve R '' Icc 0 ((k : ℝ) / 2 ^ n)

theorem prefixSet_def (R : ℝ) (n k : ℕ) :
    prefixSet R n k = scaledCurve R '' Icc 0 ((k : ℝ) / 2 ^ n) := rfl

/-- Every `prefixSet R n k` is compact. -/
theorem isCompact_prefixSet (R : ℝ) (n k : ℕ) : IsCompact (prefixSet R n k) :=
  isCompact_Icc.image (continuous_scaledCurve R)

/-- Every `prefixSet R n k` is closed. -/
theorem isClosed_prefixSet (R : ℝ) (n k : ℕ) : IsClosed (prefixSet R n k) :=
  (isCompact_prefixSet R n k).isClosed

/-- Every `prefixSet R n k` is Borel measurable. -/
theorem measurableSet_prefixSet (R : ℝ) (n k : ℕ) : MeasurableSet (prefixSet R n k) :=
  (isClosed_prefixSet R n k).measurableSet

@[simp] theorem prefixSet_zero_right (R : ℝ) (n : ℕ) :
    prefixSet R n 0 = {scaledCurve R 0} := by
  simp [prefixSet]

theorem prefixSet_two_pow (R : ℝ) (n : ℕ) :
    prefixSet R n (2 ^ n) = scaledCurve R '' Icc 0 1 := by
  simp [prefixSet]

/-- Dyadic refinement identity `prefixSet R n k = prefixSet R (n + 1) (2 * k)`. -/
theorem prefixSet_eq_succ_two_mul (R : ℝ) (n k : ℕ) :
    prefixSet R n k = prefixSet R (n + 1) (2 * k) := by
  have hdiv : ((2 * k : ℕ) : ℝ) / 2 ^ (n + 1) = (k : ℝ) / 2 ^ n := by
    rw [pow_succ']
    push_cast
    have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [hne]
  rw [prefixSet, prefixSet, hdiv]

/-- Iterated dyadic refinement `prefixSet R n k = prefixSet R (n + d) (2 ^ d * k)`. -/
theorem prefixSet_eq_add_two_pow_mul (R : ℝ) (n d k : ℕ) :
    prefixSet R n k = prefixSet R (n + d) (2 ^ d * k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, prefixSet_eq_succ_two_mul, Nat.add_assoc, pow_succ', Nat.mul_assoc]

/-- Monotonicity of `prefixSet R n k` in `k`. -/
theorem prefixSet_mono (R : ℝ) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSet R n k₁ ⊆ prefixSet R n k₂ := by
  refine image_mono (Icc_subset_Icc_right ?_)
  gcongr

/-- Set difference of continuous-time prefix images lies inside the intermediate arc image. -/
theorem image_scaledCurve_Icc_sdiff_subset (R s t : ℝ) :
    (scaledCurve R '' Icc 0 t) \ (scaledCurve R '' Icc 0 s) ⊆ scaledCurve R '' Icc s t := by
  rintro z ⟨⟨u, ⟨hu0, hut⟩, rfl⟩, hnot⟩
  refine ⟨u, ⟨?_, hut⟩, rfl⟩
  by_contra hlt
  exact hnot ⟨u, ⟨hu0, le_of_not_ge hlt⟩, rfl⟩

/-- Half-open Borel slice `prefixSet R n (k + 1) \ prefixSet R n k`. -/
def sliceSet (R : ℝ) (n k : ℕ) : Set ℂ :=
  prefixSet R n (k + 1) \ prefixSet R n k

theorem sliceSet_def (R : ℝ) (n k : ℕ) :
    sliceSet R n k = prefixSet R n (k + 1) \ prefixSet R n k := rfl

/-- Every `sliceSet R n k` is Borel measurable. -/
theorem measurableSet_sliceSet (R : ℝ) (n k : ℕ) : MeasurableSet (sliceSet R n k) :=
  (measurableSet_prefixSet R n (k + 1)).diff (measurableSet_prefixSet R n k)

/-- `prefixSet R n k` and `sliceSet R n k` are disjoint. -/
theorem disjoint_prefixSet_sliceSet (R : ℝ) (n k : ℕ) :
    Disjoint (prefixSet R n k) (sliceSet R n k) :=
  disjoint_sdiff_self_right

/-- `prefixSet R n k ∪ sliceSet R n k = prefixSet R n (k + 1)`. -/
theorem prefixSet_union_sliceSet (R : ℝ) (n k : ℕ) :
    prefixSet R n k ∪ sliceSet R n k = prefixSet R n (k + 1) :=
  union_sdiff_cancel (prefixSet_mono R n (Nat.le_succ k))

/-- For fixed `R` and `n`, the Borel slices `sliceSet R n k` are pairwise disjoint in `k`. -/
theorem pairwise_disjoint_sliceSet (R : ℝ) (n : ℕ) :
    Pairwise (Disjoint on sliceSet R n) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Disjoint.mono_left ?_ (disjoint_prefixSet_sliceSet R n j)
  exact sdiff_subset.trans (prefixSet_mono R n (Nat.succ_le_of_lt hlt))

/-- Every `sliceSet R n k` lies inside the dyadic arc image
`scaledCurve R '' [k / 2^n, (k + 1) / 2^n]`. -/
theorem sliceSet_subset_image_dyadic (R : ℝ) (n k : ℕ) :
    sliceSet R n k ⊆
      scaledCurve R '' Icc ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by
  rintro z ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hnot⟩
  refine ⟨t, ⟨?_, ht1⟩, rfl⟩
  by_contra hlt
  exact hnot ⟨t, ⟨ht0, le_of_not_ge hlt⟩, rfl⟩

/-- Anchor-point deviation bound on `sliceSet R n k` relative to `scaledCurve R (k / 2^n)`. -/
theorem norm_sub_anchor_le_of_mem_sliceSet {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {k : ℕ}
    (hk : k < 2 ^ n) {z : ℂ} (hz : z ∈ sliceSet R n k) :
    ‖z - scaledCurve R ((k : ℝ) / 2 ^ n)‖ ≤ 12 * (R + 1) * (1 / Real.sqrt 2) ^ n := by
  obtain ⟨t, ht, rfl⟩ := sliceSet_subset_image_dyadic R n k hz
  refine norm_scaledCurve_sub_le_of_mem_dyadic hR n hk ht ⟨le_rfl, ?_⟩
  gcongr
  exact Nat.le_succ k

/-- Diameter bound on `sliceSet R n k`. -/
theorem norm_sub_le_of_mem_sliceSet {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n)
    {z w : ℂ} (hz : z ∈ sliceSet R n k) (hw : w ∈ sliceSet R n k) :
    ‖z - w‖ ≤ 12 * (R + 1) * (1 / Real.sqrt 2) ^ n := by
  obtain ⟨s, hs, rfl⟩ := sliceSet_subset_image_dyadic R n k hz
  obtain ⟨t, ht, rfl⟩ := sliceSet_subset_image_dyadic R n k hw
  exact norm_scaledCurve_sub_le_of_mem_dyadic hR n hk hs ht

/-! ### 6. Concrete positive and negative benchmarks -/

/-- Positive interior benchmark: `I / 3 ∈ polyaTriangle`. -/
theorem I_div_three_mem_polyaTriangle : (I / 3 : ℂ) ∈ polyaTriangle :=
  closedBall_subset_polyaTriangle (Metric.mem_closedBall_self (by norm_num))

/-- Negative benchmark: `-I ∉ polyaTriangle` (violates nonnegativity of the imaginary part). -/
theorem neg_I_notMem_polyaTriangle : (-I : ℂ) ∉ polyaTriangle := by
  simp [polyaTriangle]

/-- Negative benchmark: `1 + I ∉ polyaTriangle` (violates `|z.re| + z.im ≤ 1`). -/
theorem one_add_I_notMem_polyaTriangle : (1 + I : ℂ) ∉ polyaTriangle := by
  simp [polyaTriangle]

/-- Non-injectivity benchmark (Netto self-intersection): `curve (1 / 4) = 0` and
`curve (3 / 4) = 0`. -/
theorem curve_quarter_eq_zero_and_three_quarters_eq_zero :
    curve (1 / 4) = 0 ∧ curve (3 / 4) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [curve_eq_f₀_of_le_half (by norm_num), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      curve_half, f₀_I]
  · rw [curve_eq_f₁_of_half_le (by norm_num), show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num,
      curve_half, f₁_I]

end PolyaCurve

end
