/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar Secant Convergence Theory: One-Sided Monotone, Golden-Ratio, and Power-Root Rates

Reusable scalar root-finding convergence theory built on `Optimization.secantStep`,
`Optimization.secantIter`, and `Optimization.newtonStep1D`
(`PaperLib.Optimization.FirstOrder.ExactLineSearch`): divided differences and clamped secant
operators; nonsmooth chord-ratio contraction and smooth one-sided derivative-magnitude monotonicity
(`|x - a| < |y - a| → |φ' x| < |φ' y|`) with Darboux constant sign, root uniqueness, global
monotone convergence of `secantIter` and `newtonStep1D`, and a `0 < φ'' x * φ x` criterion; local
`C²` superlinear convergence of order `Real.goldenRatio`; linear convergence of `x ^ m` (`m ≥ 2`)
at `Optimization.secantPowerRate m`; and positive/sharpness witnesses.

## Main declarations

- **Divided differences & clamped secant**: `Optimization.dividedDiff`,
  `Optimization.dividedDiff_def`, `Optimization.dividedDiff_symm`, `Optimization.dividedDiff_self`,
  `Optimization.secantStep_eq_sub_div_dividedDiff`, `Optimization.secantStep_sub_root_div`,
  `Optimization.exists_hasDerivAt_eq_dividedDiff`, `Optimization.clampedSecantStep`,
  `Optimization.clampedSecantStep_def`, `Optimization.clampedSecantStep_mem_Icc`,
  `Optimization.clampedSecantStep_eq_secantStep`, `Optimization.clampedSecantIter`,
  `Optimization.clampedSecantIter_zero`, `Optimization.clampedSecantIter_one`,
  `Optimization.clampedSecantIter_add_two`, `Optimization.clampedSecantIter_mem_Icc`,
  `Optimization.clampedSecantIter_eq_secantIter`.
- **One-sided monotone secant & Newton**: `Optimization.secantStep_contraction_of_chord_ratio`,
  `Optimization.deriv_const_sign_of_oneSided_abs_deriv_strictMono`,
  `Optimization.strictMonoOn_or_strictAntiOn_of_oneSided_abs_deriv_strictMono`,
  `Optimization.eq_root_of_oneSided_abs_deriv_strictMono`,
  `Optimization.dividedDiff_ratio_of_oneSided_abs_deriv_strictMono`,
  `Optimization.secantStep_contraction_of_oneSided_abs_deriv_strictMono`,
  `Optimization.secantIter_global_convergence_of_oneSided_abs_deriv_strictMono`,
  `Optimization.oneSided_abs_deriv_strictMono_of_second_deriv_mul_pos`,
  `Optimization.secantIter_global_convergence_of_second_deriv_mul_pos`,
  `Optimization.newtonStep1D_contraction_of_oneSided_abs_deriv_strictMono`,
  `Optimization.newtonIter_global_convergence_of_oneSided_abs_deriv_strictMono`.
- **Local `C²` golden-ratio superlinear convergence**: `Optimization.secantStep_add_sub`,
  `Optimization.tendsto_div_rpow_goldenRatio`, `Optimization.tendsto_secantStep_sub_div_mul`,
  `Optimization.tendsto_secantIter_goldenRatio_of_tendsto`,
  `Optimization.exists_ball_secantIter_tendsto_and_goldenRatio`.
- **Power-root linear convergence**: `Optimization.exists_secantPowerRate`,
  `Optimization.secantPowerRate`, `Optimization.secantPowerRate_mem_Ioo`,
  `Optimization.secantPowerRate_spec`, `Optimization.secantPowerRate_unique`,
  `Optimization.secantIter_pow_geometric`, `Optimization.secantIter_pow_linear_convergence`.
- **Witnesses**: `Optimization.secantConvergence_sq_sub_one_witness`,
  `Optimization.secantConvergence_neg_sqrt_sharpness`,
  `Optimization.secantPowerRate_two_eq_inv_goldenRatio`.

## References

* Deborah Hendrych, Sebastian Pokutta, Mathieu Besançon, David Martínez-Rubio, *Secant Line
  Search for Frank-Wolfe Algorithms*, arXiv:2501.18775 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

section DividedDiffAndClampedSecant

/-! ### Divided differences and clamped secant operators -/

/-- First-order divided difference `(φ x - φ y) / (x - y)` of `φ : ℝ → ℝ`. (Follows totalized
real division `· / 0 = 0`; nondegeneracy lemmas guard `x ≠ y` explicitly.) -/
@[expose]
noncomputable def dividedDiff (φ : ℝ → ℝ) (x y : ℝ) : ℝ := (φ x - φ y) / (x - y)

/-- Definitional unfolding of `dividedDiff`. -/
theorem dividedDiff_def (φ : ℝ → ℝ) (x y : ℝ) : dividedDiff φ x y = (φ x - φ y) / (x - y) := rfl

/-- Unconditional symmetry of `dividedDiff`. -/
theorem dividedDiff_symm (φ : ℝ → ℝ) (x y : ℝ) : dividedDiff φ x y = dividedDiff φ y x := by
  rw [dividedDiff_def, dividedDiff_def, ← neg_div_neg_eq, neg_sub, neg_sub]

@[simp, grind =]
theorem dividedDiff_self (φ : ℝ → ℝ) (x : ℝ) : dividedDiff φ x x = 0 := by simp [dividedDiff_def]

/-- Divided-difference representation of `secantStep` when `x ≠ y` and `φ x ≠ φ y`. -/
theorem secantStep_eq_sub_div_dividedDiff {φ : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y) (hφ : φ x ≠ φ y) :
    secantStep φ y x = x - φ x / dividedDiff φ x y := by
  rw [secantStep_def, dividedDiff_def]
  have hx := sub_ne_zero.mpr hxy; have hf := sub_ne_zero.mpr hφ; field_simp [hx, hf]

/-- Relative-error formula `(secantStep φ y x - a) / (x - a) = 1 - dividedDiff φ x a /
dividedDiff φ x y` at a root `φ a = 0` when `x ≠ a`, `x ≠ y`, and `φ x ≠ φ y`. -/
theorem secantStep_sub_root_div {φ : ℝ → ℝ} {a x y : ℝ}
    (hφa : φ a = 0) (hxa : x ≠ a) (hxy : x ≠ y) (hφ : φ x ≠ φ y) :
    (secantStep φ y x - a) / (x - a) = 1 - dividedDiff φ x a / dividedDiff φ x y := by
  have hdd : dividedDiff φ x y ≠ 0 := div_ne_zero (sub_ne_zero.mpr hφ) (sub_ne_zero.mpr hxy)
  rw [secantStep_eq_sub_div_dividedDiff hxy hφ]; rw [dividedDiff_def] at hdd ⊢
  rw [dividedDiff_def, hφa, sub_zero]
  field_simp [sub_ne_zero.mpr hxa, sub_ne_zero.mpr hxy, sub_ne_zero.mpr hφ, hdd]; ring

/-- Mean Value Theorem in unordered divided-difference form: if `x ≠ y`, `φ` is continuous on
`uIcc x y`, and `φ` has derivative `φ' t` on `Ioo (min x y) (max x y)`, then `dividedDiff φ x y`
equals `φ' c` at some interior point `c ∈ Ioo (min x y) (max x y)`. -/
theorem exists_hasDerivAt_eq_dividedDiff {φ φ' : ℝ → ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hcont : ContinuousOn φ (uIcc x y))
    (hderiv : ∀ t ∈ Ioo (min x y) (max x y), HasDerivAt φ (φ' t) t) :
    ∃ c ∈ Ioo (min x y) (max x y), φ' c = dividedDiff φ x y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hderiv ⊢
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (uIcc_of_le hlt.le ▸ hcont) hderiv
    exact ⟨c, hc, by rw [hceq, dividedDiff_symm, dividedDiff_def]⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hderiv ⊢
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ φ' hgt (uIcc_of_ge hgt.le ▸ hcont) hderiv
    exact ⟨c, hc, by rw [hceq, dividedDiff_def]⟩

/-- Interval-clamped scalar secant step `max lo (min (secantStep φ x₀ x₁) hi)`. -/
@[expose]
noncomputable def clampedSecantStep (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) : ℝ :=
  max lo (min (secantStep φ x₀ x₁) hi)

/-- Definitional unfolding of `clampedSecantStep`. -/
theorem clampedSecantStep_def (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) :
    clampedSecantStep φ lo hi x₀ x₁ = max lo (min (secantStep φ x₀ x₁) hi) := rfl

/-- Whenever `lo ≤ hi`, `clampedSecantStep` lies in `Set.Icc lo hi`. -/
theorem clampedSecantStep_mem_Icc {φ : ℝ → ℝ} {lo hi x₀ x₁ : ℝ} (hle : lo ≤ hi) :
    clampedSecantStep φ lo hi x₀ x₁ ∈ Icc lo hi := ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩

/-- Whenever the unclamped secant step lies in `Set.Icc lo hi`, `clampedSecantStep` coincides with
`secantStep`. -/
theorem clampedSecantStep_eq_secantStep {φ : ℝ → ℝ} {lo hi x₀ x₁ : ℝ}
    (h : secantStep φ x₀ x₁ ∈ Icc lo hi) :
    clampedSecantStep φ lo hi x₀ x₁ = secantStep φ x₀ x₁ := by
  rw [clampedSecantStep_def, min_eq_left h.2, max_eq_right h.1]

/-- Interval-clamped two-point secant iteration initialized at `(x₀, x₁)`. -/
@[expose]
noncomputable def clampedSecantIter (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀ | 1 => x₁
  | n + 2 => clampedSecantStep φ lo hi
      (clampedSecantIter φ lo hi x₀ x₁ n) (clampedSecantIter φ lo hi x₀ x₁ (n + 1))

@[simp, grind =] theorem clampedSecantIter_zero (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) :
    clampedSecantIter φ lo hi x₀ x₁ 0 = x₀ := rfl

@[simp, grind =] theorem clampedSecantIter_one (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) :
    clampedSecantIter φ lo hi x₀ x₁ 1 = x₁ := rfl

@[simp, grind =] theorem clampedSecantIter_add_two (φ : ℝ → ℝ) (lo hi x₀ x₁ : ℝ) (n : ℕ) :
    clampedSecantIter φ lo hi x₀ x₁ (n + 2) = clampedSecantStep φ lo hi
      (clampedSecantIter φ lo hi x₀ x₁ n) (clampedSecantIter φ lo hi x₀ x₁ (n + 1)) := rfl

/-- If `lo ≤ hi` and `x₀, x₁ ∈ Set.Icc lo hi`, every iterate of `clampedSecantIter` stays in
`Set.Icc lo hi`. -/
theorem clampedSecantIter_mem_Icc {φ : ℝ → ℝ} {lo hi x₀ x₁ : ℝ}
    (hle : lo ≤ hi) (h₀ : x₀ ∈ Icc lo hi) (h₁ : x₁ ∈ Icc lo hi) :
    ∀ n, clampedSecantIter φ lo hi x₀ x₁ n ∈ Icc lo hi
  | 0 => h₀ | 1 => h₁ | _ + 2 => clampedSecantStep_mem_Icc hle

/-- If every unclamped `secantIter` iterate lies in `Set.Icc lo hi`, `clampedSecantIter` agrees
with `secantIter` at every index. -/
theorem clampedSecantIter_eq_secantIter {φ : ℝ → ℝ} {lo hi x₀ x₁ : ℝ}
    (h : ∀ n, secantIter φ x₀ x₁ n ∈ Icc lo hi) :
    ∀ n, clampedSecantIter φ lo hi x₀ x₁ n = secantIter φ x₀ x₁ n
  | 0 => rfl | 1 => rfl
  | n + 2 => by
      rw [clampedSecantIter_add_two, secantIter_add_two,
        clampedSecantIter_eq_secantIter h n, clampedSecantIter_eq_secantIter h (n + 1)]
      exact clampedSecantStep_eq_secantStep (h (n + 2))

end DividedDiffAndClampedSecant

section OneSidedGlobalConvergence

/-! ### One-sided curvature contraction and global monotone convergence -/

private lemma oneSided_same_sign_div {U : Set ℝ} {a x y : ℝ}
    (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a)) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxa : x ≠ a) (hya : y ≠ a) : (y - a) / (x - a) = |y - a| / |x - a| := by
  rcases hside with hge | hle
  · rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_ne (hge x hxU) hxa.symm)),
      abs_of_pos (sub_pos.mpr (lt_of_le_of_ne (hge y hyU) hya.symm))]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (hle x hxU) hxa)),
      abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (hle y hyU) hya)), neg_div_neg_eq]

private lemma oneSided_abs_sub_ne {U : Set ℝ} {a x y : ℝ}
    (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a)) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) :
    |x - a| ≠ |y - a| := by
  rcases hside with hge | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (hge x hxU)), abs_of_nonneg (sub_nonneg.mpr (hge y hyU))]
    exact fun heq ↦ hxy (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr (hle x hxU)), abs_of_nonpos (sub_nonpos.mpr (hle y hyU))]
    exact fun heq ↦ hxy (by linarith)

private lemma mem_convex_of_ratio_mem_Ioo {U : Set ℝ} (hU : Convex ℝ U) {a x s : ℝ}
    (haU : a ∈ U) (hxU : x ∈ U) (hxa : x ≠ a)
    (h0 : 0 < (s - a) / (x - a)) (h1 : (s - a) / (x - a) < 1) : s ∈ U ∧ s ≠ a := by
  set θ := (s - a) / (x - a)
  have hs : s = (1 - θ) • a + θ • x := by
    simp only [smul_eq_mul, θ]; field_simp [sub_ne_zero.mpr hxa]; ring
  refine ⟨hs ▸ hU haU hxU (by linarith) h0.le (by ring), fun hsa ↦ ?_⟩
  have : θ = 0 := by simp [θ, hsa]
  linarith

private lemma oneSided_Ioo_subset_diff {U : Set ℝ} (hU : Convex ℝ U) {a x y : ℝ}
    (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a)) (hxU : x ∈ U) (hyU : y ∈ U) :
    ∀ t ∈ Ioo (min x y) (max x y), t ∈ U ∧ t ≠ a := fun t ht ↦ by
  refine ⟨hU.ordConnected.uIcc_subset hxU hyU ⟨ht.1.le, ht.2.le⟩, ?_⟩
  rcases hside with hge | hle
  · linarith [ht.1, le_min (hge x hxU) (hge y hyU)]
  · linarith [ht.2, max_le (hle x hxU) (hle y hyU)]

private lemma oneSided_Ioo_abs_sub_lt {U : Set ℝ} {a x y t : ℝ}
    (hside : (∀ u ∈ U, a ≤ u) ∨ (∀ u ∈ U, u ≤ a)) (hxU : x ∈ U) (hyU : y ∈ U)
    (ht : t ∈ Ioo (min x y) (max x y)) : |t - a| < max |x - a| |y - a| := by
  rcases hside with hge | hle
  · rw [abs_of_nonneg (by linarith [ht.1, le_min (hge x hxU) (hge y hyU)]),
      abs_of_nonneg (sub_nonneg.mpr (hge x hxU)), abs_of_nonneg (sub_nonneg.mpr (hge y hyU))]
    exact lt_max_iff.mpr ((lt_max_iff.mp ht.2).imp (fun h ↦ by linarith) (fun h ↦ by linarith))
  · rw [abs_of_nonpos (by linarith [ht.2, max_le (hle x hxU) (hle y hyU)]),
      abs_of_nonpos (sub_nonpos.mpr (hle x hxU)), abs_of_nonpos (sub_nonpos.mpr (hle y hyU))]
    exact lt_max_iff.mpr ((min_lt_iff.mp ht.1).imp (fun h ↦ by linarith) (fun h ↦ by linarith))

private lemma oneSided_mvt_dividedDiff {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x y : ℝ}
    (hU : Convex ℝ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) :
    ∃ c ∈ U, c ≠ a ∧ c ∈ Ioo (min x y) (max x y) ∧
      |c - a| < max |x - a| |y - a| ∧ φ' c = dividedDiff φ x y := by
  obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_dividedDiff hxy
    (fun t ht ↦ (hderiv t (hU.ordConnected.uIcc_subset hxU hyU ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (hU.ordConnected.uIcc_subset hxU hyU ⟨ht.1.le, ht.2.le⟩))
  have hc := oneSided_Ioo_subset_diff hU hside hxU hyU c hcIoo
  exact ⟨c, hc.1, hc.2, hcIoo, oneSided_Ioo_abs_sub_lt hside hxU hyU hcIoo, hceq⟩

private lemma div_mem_Ioo_of_same_sign_abs_lt {u v : ℝ}
    (hsign : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) (habs : |u| < |v|) :
    0 < u / v ∧ u / v < 1 := by
  rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_pos hu, abs_of_pos hv] at habs; exact ⟨div_pos hu hv, (div_lt_one hv).mpr habs⟩
  · rw [abs_of_neg hu, abs_of_neg hv] at habs; rw [← neg_div_neg_eq]
    exact ⟨div_pos (neg_pos.mpr hu) (neg_pos.mpr hv), (div_lt_one (neg_pos.mpr hv)).mpr habs⟩

private lemma oneSided_mvt_pos_or_neg {U : Set ℝ} {a : ℝ} (hU : Convex ℝ U)
    (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a)) {g g' : ℝ → ℝ}
    (hgd : ∀ t ∈ U, HasDerivAt g (g' t) t) (hgpos : ∀ t ∈ U, t ≠ a → 0 < g' t) :
    StrictMonoOn g U := fun x hxU y hyU hxy ↦ by
  obtain ⟨c, hcU, hca, _, _, hceq⟩ := oneSided_mvt_dividedDiff hU hside hgd hxU hyU hxy.ne
  have hdd_pos : 0 < (g y - g x) / (y - x) := by
    rw [← dividedDiff_def, dividedDiff_symm, ← hceq]; exact hgpos c hcU hca
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hdd_pos]

private lemma secantStep_contraction_of_chord_ratio_lt {U : Set ℝ} {φ : ℝ → ℝ} {a x y : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hφa : φ a = 0) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxa : x ≠ a) (hxy : x ≠ y) (hlt : |x - a| < |y - a|)
    (hchord : ∀ z ∈ U, ∀ w ∈ U, 0 < |z - a| → |z - a| < |w - a| →
      0 < dividedDiff φ a z / dividedDiff φ z w ∧ dividedDiff φ a z / dividedDiff φ z w < 1) :
    (0 < (secantStep φ y x - a) / (x - a) ∧ (secantStep φ y x - a) / (x - a) < 1) ∧
      (secantStep φ y x ∈ U ∧ secantStep φ y x ≠ a) ∧
      |secantStep φ y x - a| < |x - a| ∧ φ x ≠ φ y := by
  obtain ⟨hr0, hr1⟩ := hchord x hxU y hyU (abs_pos.mpr (sub_ne_zero.mpr hxa)) hlt
  have hdd_ne : dividedDiff φ x y ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr0; exact lt_irrefl 0 hr0
  have hφ_ne : φ x ≠ φ y := fun h0 ↦ hdd_ne (by rw [dividedDiff_def, h0, sub_self, zero_div])
  have hrel := secantStep_sub_root_div hφa hxa hxy hφ_ne
  rw [dividedDiff_symm φ x a] at hrel
  have h0 : 0 < (secantStep φ y x - a) / (x - a) := by linarith
  have h1 : (secantStep φ y x - a) / (x - a) < 1 := by linarith
  have hdist : |secantStep φ y x - a| < |x - a| := by
    rw [← div_mul_cancel₀ |secantStep φ y x - a| (abs_ne_zero.mpr (sub_ne_zero.mpr hxa)),
      ← abs_div, abs_of_pos h0]; nlinarith [abs_pos.mpr (sub_ne_zero.mpr hxa)]
  exact ⟨⟨h0, h1⟩, mem_convex_of_ratio_mem_Ioo hU haU hxU hxa h0 h1, hdist, hφ_ne⟩

/-- Nonsmooth one-sided chord-ratio contraction: on a one-sided convex neighborhood `U` of a root
`a` of `φ`, if every ordered pair `0 < |z - a| < |w - a|` in `U` satisfies
`0 < dividedDiff φ a z / dividedDiff φ z w < 1`, then for any distinct `x, y ∈ U \ {a}` the
secant step contracts strictly toward `a` inside `U \ {a}`. -/
theorem secantStep_contraction_of_chord_ratio {U : Set ℝ} {φ : ℝ → ℝ} {a x y : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hxU : x ∈ U) (hyU : y ∈ U) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y)
    (hchord : ∀ z ∈ U, ∀ w ∈ U, 0 < |z - a| → |z - a| < |w - a| →
      0 < dividedDiff φ a z / dividedDiff φ z w ∧ dividedDiff φ a z / dividedDiff φ z w < 1) :
    (0 < (secantStep φ y x - a) / (x - a) ∧ (secantStep φ y x - a) / (x - a) < 1) ∧
      (secantStep φ y x ∈ U ∧ secantStep φ y x ≠ a) ∧
      |secantStep φ y x - a| < min |x - a| |y - a| := by
  rcases lt_or_gt_of_ne (oneSided_abs_sub_ne hside hxU hyU hxy) with hlt | hgt
  · obtain ⟨hr, hm, hdist, _⟩ :=
      secantStep_contraction_of_chord_ratio_lt hU haU hφa hxU hyU hxa hxy hlt hchord
    exact ⟨hr, hm, by rwa [min_eq_left hlt.le]⟩
  · obtain ⟨⟨hy0, hy1⟩, hm, hdist, hφ_ne⟩ :=
      secantStep_contraction_of_chord_ratio_lt hU haU hφa hyU hxU hya hxy.symm hgt hchord
    rw [secantStep_symm hφ_ne] at hy0 hy1 hm hdist
    have hratio := oneSided_same_sign_div hside hxU hyU hxa hya
    have hxpos := abs_pos.mpr (sub_ne_zero.mpr hxa)
    have hρ0 : 0 < (y - a) / (x - a) := hratio ▸ div_pos (abs_pos.mpr (sub_ne_zero.mpr hya)) hxpos
    have hρ1 : (y - a) / (x - a) < 1 := hratio ▸ (div_lt_one hxpos).mpr hgt
    have hprod : (secantStep φ y x - a) / (x - a) =
        ((secantStep φ y x - a) / (y - a)) * ((y - a) / (x - a)) := by
      field_simp [sub_ne_zero.mpr hya]
    exact ⟨⟨hprod ▸ mul_pos hy0 hρ0, hprod ▸ by nlinarith⟩, hm, by rwa [min_eq_right hgt.le]⟩

/-- Under smooth one-sided strict monotonicity of `|φ'|` away from `a`, `φ'` has constant strict
sign on `U \ {a}` (by Darboux's intermediate value theorem for derivatives). -/
theorem deriv_const_sign_of_oneSided_abs_deriv_strictMono {U : Set ℝ} {φ φ' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ x ∈ U, a ≤ x) ∨ (∀ x ∈ U, x ≤ a))
    (hderiv : ∀ x ∈ U, HasDerivAt φ (φ' x) x)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, |x - a| < |y - a| → |φ' x| < |φ' y|) :
    (∀ x ∈ U, x ≠ a → 0 < φ' x) ∨ (∀ x ∈ U, x ≠ a → φ' x < 0) := by
  have hne : ∀ x ∈ U, x ≠ a → φ' x ≠ 0 := fun x hxU hxa h0 ↦ by
    have hlt := hmono a haU x hxU (by simpa [sub_self] using abs_pos.mpr (sub_ne_zero.mpr hxa))
    rw [h0, abs_zero] at hlt; linarith [abs_nonneg (φ' a)]
  by_contra hnot; push Not at hnot
  obtain ⟨⟨x, hxU, hxa, hxle⟩, ⟨y, hyU, hya, hyge⟩⟩ := hnot
  have hxneg : φ' x < 0 := lt_of_le_of_ne hxle (hne x hxU hxa)
  have hypos : 0 < φ' y := lt_of_le_of_ne hyge (hne y hyU hya).symm
  rcases lt_or_gt_of_ne (by rintro rfl; linarith : x ≠ y) with hlt | hgt
  · obtain ⟨c, hcIoo, hc0⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hlt.le
      (fun t ht ↦ (hderiv t (hU.ordConnected.out hxU hyU ht)).hasDerivWithinAt) hxneg hypos
    have hc := oneSided_Ioo_subset_diff hU hside hxU hyU c
      (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    exact hne c hc.1 hc.2 hc0
  · obtain ⟨c, hcIoo, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hgt.le
      (fun t ht ↦ (hderiv t (hU.ordConnected.out hyU hxU ht)).hasDerivWithinAt) hypos hxneg
    have hc := oneSided_Ioo_subset_diff hU hside hxU hyU c
      (by rwa [min_eq_right hgt.le, max_eq_left hgt.le])
    exact hne c hc.1 hc.2 hc0

/-- Under smooth one-sided strict monotonicity of `|φ'|` away from `a`, `φ` is either strictly
increasing or strictly decreasing on `U`. -/
theorem strictMonoOn_or_strictAntiOn_of_oneSided_abs_deriv_strictMono
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ x ∈ U, a ≤ x) ∨ (∀ x ∈ U, x ≤ a))
    (hderiv : ∀ x ∈ U, HasDerivAt φ (φ' x) x)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, |x - a| < |y - a| → |φ' x| < |φ' y|) :
    StrictMonoOn φ U ∨ StrictAntiOn φ U := by
  rcases deriv_const_sign_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono with
    hpos | hneg
  · exact Or.inl (oneSided_mvt_pos_or_neg hU hside hderiv hpos)
  · right; have hm := oneSided_mvt_pos_or_neg hU hside (fun t ht ↦ (hderiv t ht).neg)
      (fun t ht hta ↦ neg_pos.mpr (hneg t ht hta))
    exact fun x hxU y hyU hxy ↦ neg_lt_neg_iff.mp (hm hxU hyU hxy)

/-- Uniqueness of the root `a` on `U` under smooth one-sided strict monotonicity of `|φ'|`. -/
theorem eq_root_of_oneSided_abs_deriv_strictMono {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|)
    (hxU : x ∈ U) (hφx : φ x = 0) : x = a := by
  rcases strictMonoOn_or_strictAntiOn_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono
    with hm | ha
  · exact hm.injOn hxU haU (hφx.trans hφa.symm)
  · exact ha.injOn hxU haU (hφx.trans hφa.symm)

/-- Smooth one-sided strict monotonicity of `|φ'|` implies the strict chord-ratio inequality
`0 < dividedDiff φ a z / dividedDiff φ z w < 1` whenever `z, w ∈ U` satisfy
`0 < |z - a| < |w - a|`. -/
theorem dividedDiff_ratio_of_oneSided_abs_deriv_strictMono {U : Set ℝ} {φ φ' : ℝ → ℝ} {a z w : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|)
    (hzU : z ∈ U) (hwU : w ∈ U) (hz0 : 0 < |z - a|) (hzw : |z - a| < |w - a|) :
    0 < dividedDiff φ a z / dividedDiff φ z w ∧ dividedDiff φ a z / dividedDiff φ z w < 1 := by
  obtain ⟨c₁, hc₁U, hc₁a, _, hlt₁, hc₁eq⟩ :=
    oneSided_mvt_dividedDiff hU hside hderiv haU hzU (fun h ↦ by simp [h] at hz0)
  obtain ⟨c₂, hc₂U, hc₂a, hc₂Ioo, _, hc₂eq⟩ :=
    oneSided_mvt_dividedDiff hU hside hderiv hzU hwU (fun h ↦ by simp [h] at hzw)
  have hlt_abs : |c₁ - a| < |c₂ - a| := by
    have hlt₁' : |c₁ - a| < |z - a| := by simpa [sub_self] using hlt₁
    have hlt₂ : |z - a| < |c₂ - a| := by
      rcases hside with hge | hle
      · have hzw' : z < w := by
          rwa [abs_of_nonneg (sub_nonneg.mpr (hge z hzU)),
            abs_of_nonneg (sub_nonneg.mpr (hge w hwU)), sub_lt_sub_iff_right] at hzw
        rw [min_eq_left hzw'.le, max_eq_right hzw'.le] at hc₂Ioo
        rw [abs_of_nonneg (sub_nonneg.mpr (hge z hzU)),
          abs_of_nonneg (sub_nonneg.mpr (hge c₂ hc₂U))]
        linarith [hc₂Ioo.1]
      · have hwz : w < z := by
          rwa [abs_of_nonpos (sub_nonpos.mpr (hle z hzU)),
            abs_of_nonpos (sub_nonpos.mpr (hle w hwU)), neg_sub, neg_sub,
            sub_lt_sub_iff_left] at hzw
        rw [min_eq_right hwz.le, max_eq_left hwz.le] at hc₂Ioo
        rw [abs_of_nonpos (sub_nonpos.mpr (hle z hzU)),
          abs_of_nonpos (sub_nonpos.mpr (hle c₂ hc₂U))]
        linarith [hc₂Ioo.2]
    exact lt_trans hlt₁' hlt₂
  rw [← hc₁eq, ← hc₂eq]
  exact div_mem_Ioo_of_same_sign_abs_lt
    ((deriv_const_sign_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono).imp
      (fun h ↦ ⟨h c₁ hc₁U hc₁a, h c₂ hc₂U hc₂a⟩) (fun h ↦ ⟨h c₁ hc₁U hc₁a, h c₂ hc₂U hc₂a⟩))
    (hmono c₁ hc₁U c₂ hc₂U hlt_abs)

/-- One-step secant contraction under smooth one-sided strict monotonicity of `|φ'|`. -/
theorem secantStep_contraction_of_oneSided_abs_deriv_strictMono
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x y : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|)
    (hxU : x ∈ U) (hyU : y ∈ U) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) :
    (0 < (secantStep φ y x - a) / (x - a) ∧ (secantStep φ y x - a) / (x - a) < 1) ∧
      (secantStep φ y x ∈ U ∧ secantStep φ y x ≠ a) ∧
      |secantStep φ y x - a| < min |x - a| |y - a| :=
  secantStep_contraction_of_chord_ratio hU haU hside hφa hxU hyU hxa hya hxy
    fun _ hzU _ hwU hz0 hzw ↦
      dividedDiff_ratio_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono hzU hwU hz0 hzw

private lemma oneSided_monotone_limit_mem {U : Set ℝ} (hU : Convex ℝ U) {a x₁ : ℝ}
    (haU : a ∈ U) (hx₁U : x₁ ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    {s : ℕ → ℝ} (hsU : ∀ n, s n ∈ U) (hs1 : s 0 = x₁) (hanti : Antitone (fun n ↦ |s n - a|)) :
    ∃ b ∈ U, Tendsto s atTop (𝓝 b) := by
  have hbdd : BddBelow (range fun n ↦ |s n - a|) := ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  set L := ⨅ n, |s n - a|; have hL_tend := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun _ ↦ abs_nonneg _
  have hL_le : L ≤ |x₁ - a| := hs1 ▸ ciInf_le hbdd 0
  rcases hside with hge | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (hge x₁ hx₁U))] at hL_le
    refine ⟨a + L, hU.ordConnected.out haU hx₁U ⟨by linarith, by linarith⟩, ?_⟩
    have heq : (fun n ↦ a + |s n - a|) = s := funext fun n ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hge (s n) (hsU n)))]; ring
    simpa [heq] using hL_tend.const_add a
  · rw [abs_of_nonpos (sub_nonpos.mpr (hle x₁ hx₁U))] at hL_le
    refine ⟨a - L, hU.ordConnected.out hx₁U haU ⟨by linarith, by linarith⟩, ?_⟩
    have heq : (fun n ↦ a - |s n - a|) = s := funext fun n ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (hle (s n) (hsU n)))]; ring
    simpa [heq] using (tendsto_const_nhds (x := a) (f := atTop)).sub hL_tend

/-- Global monotone convergence of `secantIter` under smooth one-sided strict monotonicity of
`|φ'|`: for any distinct `x₀, x₁ ∈ U \ {a}`, all iterates remain in `U \ {a}`, the error
`|s (n + 2) - a|` strictly contracts below `min |s (n + 1) - a| |s n - a|`, every consecutive
divided difference is strictly bounded by `max |φ' x₀| |φ' x₁|`, consecutive steps and function
values tend to `0`, and `secantIter φ x₀ x₁` converges to `a`. -/
theorem secantIter_global_convergence_of_oneSided_abs_deriv_strictMono
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x₀ x₁ : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|)
    (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U) (hx₀a : x₀ ≠ a) (hx₁a : x₁ ≠ a) (hx₀₁ : x₀ ≠ x₁) :
    (∀ n, secantIter φ x₀ x₁ n ∈ U ∧ secantIter φ x₀ x₁ n ≠ a) ∧
      (∀ n, |secantIter φ x₀ x₁ (n + 2) - a| <
        min |secantIter φ x₀ x₁ (n + 1) - a| |secantIter φ x₀ x₁ n - a|) ∧
      (∀ n, |dividedDiff φ (secantIter φ x₀ x₁ (n + 1)) (secantIter φ x₀ x₁ n)| <
        max |φ' x₀| |φ' x₁|) ∧
      Tendsto (fun n ↦ secantIter φ x₀ x₁ (n + 1) - secantIter φ x₀ x₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ φ (secantIter φ x₀ x₁ n)) atTop (𝓝 0) ∧
      Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) := by
  set s := secantIter φ x₀ x₁
  have hstep : ∀ x ∈ U, ∀ y ∈ U, x ≠ a → y ≠ a → x ≠ y →
      (secantStep φ y x ∈ U ∧ secantStep φ y x ≠ a) ∧
        |secantStep φ y x - a| < min |x - a| |y - a| := fun _ hx _ hy hxa hya hxy ↦
    (secantStep_contraction_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono
      hx hy hxa hya hxy).2
  have hinv : ∀ n, s n ∈ U ∧ s n ≠ a ∧ s (n + 1) ∈ U ∧ s (n + 1) ≠ a ∧ s (n + 1) ≠ s n :=
    fun n ↦ by induction n with
    | zero => exact ⟨hx₀U, hx₀a, hx₁U, hx₁a, hx₀₁.symm⟩
    | succ n ih =>
        obtain ⟨hnU, hna, hn1U, hn1a, hne⟩ := ih
        obtain ⟨⟨hn2U, hn2a⟩, hlt⟩ := hstep _ hn1U _ hnU hn1a hna hne
        exact ⟨hn1U, hn1a, hn2U, hn2a, fun heq ↦ by
          have : |s (n + 2) - a| < |s (n + 1) - a| := lt_of_lt_of_le hlt (min_le_left _ _)
          rw [heq] at this; exact lt_irrefl _ this⟩
  have hmem : ∀ n, s n ∈ U ∧ s n ≠ a := fun n ↦ ⟨(hinv n).1, (hinv n).2.1⟩
  have hne : ∀ n, s (n + 1) ≠ s n := fun n ↦ (hinv n).2.2.2.2
  have hcontract : ∀ n, |s (n + 2) - a| < min |s (n + 1) - a| |s n - a| := fun n ↦
    (hstep _ (hmem (n + 1)).1 _ (hmem n).1 (hmem (n + 1)).2 (hmem n).2 (hne n)).2
  have hbound : ∀ n, |s n - a| ≤ max |x₀ - a| |x₁ - a| := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih => match n with
      | 0 => exact le_max_left _ _
      | 1 => exact le_max_right _ _
      | k + 2 =>
          exact le_trans (lt_of_lt_of_le (hcontract k) (min_le_left _ _)).le
            (ih (k + 1) (by omega))
  have hdd_bound : ∀ n, |dividedDiff φ (s (n + 1)) (s n)| < max |φ' x₀| |φ' x₁| := fun n ↦ by
    obtain ⟨c, hcU, _, _, hlt1, hceq⟩ :=
      oneSided_mvt_dividedDiff hU hside hderiv (hmem (n + 1)).1 (hmem n).1 (hne n)
    have hlt2 := lt_of_lt_of_le hlt1 (max_le (hbound (n + 1)) (hbound n))
    rw [← hceq]; rcases lt_max_iff.mp hlt2 with h | h
    · exact lt_max_of_lt_left (hmono c hcU x₀ hx₀U h)
    · exact lt_max_of_lt_right (hmono c hcU x₁ hx₁U h)
  have hanti : Antitone (fun k ↦ |s (k + 1) - a|) :=
    antitone_nat_of_succ_le fun k ↦ (lt_of_lt_of_le (hcontract k) (min_le_left _ _)).le
  obtain ⟨b, hbU, hb_tend1⟩ := oneSided_monotone_limit_mem hU haU hx₁U hside
    (fun k ↦ (hmem (k + 1)).1) rfl hanti
  have hb_tend : Tendsto s atTop (𝓝 b) := (tendsto_add_atTop_iff_nat 1).mp hb_tend1
  have hstep_zero : Tendsto (fun n ↦ s (n + 1) - s n) atTop (𝓝 0) := by
    simpa [sub_self] using hb_tend1.sub hb_tend
  have hφ_ne : ∀ n, φ (s (n + 1)) ≠ φ (s n) := fun n ↦ by
    rcases strictMonoOn_or_strictAntiOn_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono
      with hm | ha
    · exact fun heq ↦ hne n (hm.injOn (hmem (n + 1)).1 (hmem n).1 heq)
    · exact fun heq ↦ hne n (ha.injOn (hmem (n + 1)).1 (hmem n).1 heq)
  have hφ_zero : Tendsto (fun n ↦ φ (s n)) atTop (𝓝 0) := by
    set M := max |φ' x₀| |φ' x₁|
    have hφ1_zero : Tendsto (fun n ↦ φ (s (n + 1))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ M * |s (n + 1) - s (n + 2)|) (fun n ↦ ?_) ?_
      · have hstep : s (n + 2) = s (n + 1) - φ (s (n + 1)) / dividedDiff φ (s (n + 1)) (s n) :=
          secantStep_eq_sub_div_dividedDiff (hne n) (hφ_ne n)
        have hdd_ne : dividedDiff φ (s (n + 1)) (s n) ≠ 0 :=
          div_ne_zero (sub_ne_zero.mpr (hφ_ne n)) (sub_ne_zero.mpr (hne n))
        have hφ_eq : φ (s (n + 1)) =
            dividedDiff φ (s (n + 1)) (s n) * (s (n + 1) - s (n + 2)) := by
          rw [hstep]; field_simp [hdd_ne]; ring
        rw [Real.norm_eq_abs, hφ_eq, abs_mul]
        exact mul_le_mul_of_nonneg_right (hdd_bound n).le (abs_nonneg _)
      · have hdiff : Tendsto (fun n ↦ s (n + 1) - s (n + 2)) atTop (𝓝 0) := by
          simpa [sub_self] using hb_tend1.sub ((tendsto_add_atTop_iff_nat 2).mpr hb_tend)
        simpa [mul_zero] using hdiff.abs.const_mul M
    exact (tendsto_add_atTop_iff_nat 1).mp hφ1_zero
  have hba : b = a := eq_root_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono hbU
    (tendsto_nhds_unique ((hderiv b hbU).continuousAt.tendsto.comp hb_tend) hφ_zero)
  exact ⟨hmem, hcontract, hdd_bound, hstep_zero, hφ_zero, hba ▸ hb_tend⟩

private lemma oneSided_abs_deriv_strictMono_of_pos {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv1 : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hderiv2 : ∀ t ∈ U, HasDerivAt φ' (φ'' t) t)
    (hφ_pos : ∀ t ∈ U, t ≠ a → 0 < φ t) (hφ''_pos : ∀ t ∈ U, t ≠ a → 0 < φ'' t) :
    ∀ x ∈ U, ∀ y ∈ U, |x - a| < |y - a| → |φ' x| < |φ' y| := by
  have hmono' : StrictMonoOn φ' U := oneSided_mvt_pos_or_neg hU hside hderiv2 hφ''_pos
  intro x hxU y hyU hxy
  have hya : y ≠ a := fun h ↦ by rw [h, sub_self, abs_zero] at hxy; linarith [abs_nonneg (x - a)]
  have hslope : ∀ {s : Set ℝ}, s ⊆ {a}ᶜ →
      Tendsto (fun t ↦ (φ t - φ a) / (t - a)) (𝓝[s] a) (𝓝 (φ' a)) := fun hs ↦
    ((hasDerivAt_iff_tendsto_slope.mp (hderiv1 a haU)).mono_left (nhdsWithin_mono a hs)).congr
      fun t ↦ slope_def_field φ a t
  rcases hside with hge | hle
  · have hφ'a_nonneg : 0 ≤ φ' a := by
      by_contra hneg; push Not at hneg
      obtain ⟨t, ht1, ht2⟩ := ((hslope (fun t (ht : t ∈ Ioi a) ↦ ne_of_gt ht)).eventually
        (gt_mem_nhds hneg) |>.and (Ioo_mem_nhdsGT (lt_of_le_of_ne (hge y hyU) hya.symm))).exists
      rw [hφa, sub_zero] at ht1
      exact not_lt_of_gt (div_pos (hφ_pos t (hU.ordConnected.out haU hyU ⟨ht2.1.le, ht2.2.le⟩)
        ht2.1.ne') (sub_pos.mpr ht2.1)) ht1
    have hlt : x < y := by
      rwa [abs_of_nonneg (sub_nonneg.mpr (hge x hxU)),
        abs_of_nonneg (sub_nonneg.mpr (hge y hyU)), sub_lt_sub_iff_right] at hxy
    have hx0 : 0 ≤ φ' x := le_trans hφ'a_nonneg (hmono'.monotoneOn haU hxU (hge x hxU))
    rw [abs_of_nonneg hx0, abs_of_pos (lt_of_le_of_lt hx0 (hmono' hxU hyU hlt))]
    exact hmono' hxU hyU hlt
  · have hφ'a_nonpos : φ' a ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨t, ht1, ht2⟩ := ((hslope (fun t (ht : t ∈ Iio a) ↦ ne_of_lt ht)).eventually
        (lt_mem_nhds hpos) |>.and (Ioo_mem_nhdsLT (lt_of_le_of_ne (hle y hyU) hya))).exists
      rw [hφa, sub_zero] at ht1
      exact not_lt_of_gt (div_neg_of_pos_of_neg (hφ_pos t (hU.ordConnected.out hyU haU
        ⟨ht2.1.le, ht2.2.le⟩) ht2.2.ne) (sub_neg.mpr ht2.2)) ht1
    have hlt : y < x := by
      rwa [abs_of_nonpos (sub_nonpos.mpr (hle x hxU)),
        abs_of_nonpos (sub_nonpos.mpr (hle y hyU)), neg_sub, neg_sub,
        sub_lt_sub_iff_left] at hxy
    have hx0 : φ' x ≤ 0 := le_trans (hmono'.monotoneOn hxU haU (hle x hxU)) hφ'a_nonpos
    rw [abs_of_nonpos hx0, abs_of_neg (lt_of_lt_of_le (hmono' hyU hxU hlt) hx0)]
    exact neg_lt_neg (hmono' hyU hxU hlt)

/-- Second-derivative sufficient criterion for one-sided derivative-magnitude monotonicity: on a
one-sided convex neighborhood `U` of a root `a` of `φ`, if `0 < φ'' x * φ x` for all
`x ∈ U \ {a}`, then `|φ'|` is strictly increasing in `|x - a|` on `U`. -/
theorem oneSided_abs_deriv_strictMono_of_second_deriv_mul_pos
    {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ} {a : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ x ∈ U, a ≤ x) ∨ (∀ x ∈ U, x ≤ a))
    (hφa : φ a = 0) (hderiv1 : ∀ x ∈ U, HasDerivAt φ (φ' x) x)
    (hderiv2 : ∀ x ∈ U, HasDerivAt φ' (φ'' x) x) (hpos : ∀ x ∈ U, x ≠ a → 0 < φ'' x * φ x) :
    ∀ x ∈ U, ∀ y ∈ U, |x - a| < |y - a| → |φ' x| < |φ' y| := by
  have hφ_ne : ∀ x ∈ U, x ≠ a → φ x ≠ 0 := fun x hxU hxa h0 ↦ by
    have := hpos x hxU hxa; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hφ_sign : (∀ x ∈ U, x ≠ a → 0 < φ x) ∨ (∀ x ∈ U, x ≠ a → φ x < 0) := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨x, hxU, hxa, hxle⟩, ⟨y, hyU, hya, hyge⟩⟩ := hnot
    have hxneg : φ x < 0 := lt_of_le_of_ne hxle (hφ_ne x hxU hxa)
    have hypos : 0 < φ y := lt_of_le_of_ne hyge (hφ_ne y hyU hya).symm
    have h0mem : (0 : ℝ) ∈ uIcc (φ x) (φ y) := by
      rw [uIcc_of_le (le_trans hxneg.le hypos.le)]; exact ⟨hxneg.le, hypos.le⟩
    obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_uIcc (fun t ht ↦
      (hderiv1 t (hU.ordConnected.uIcc_subset hxU hyU ht)).continuousAt.continuousWithinAt) h0mem
    have hca : c ≠ a := by
      rcases hside with hge | hle
      · linarith [hcIcc.1, lt_min (lt_of_le_of_ne (hge x hxU) hxa.symm)
          (lt_of_le_of_ne (hge y hyU) hya.symm)]
      · linarith [hcIcc.2, max_lt (lt_of_le_of_ne (hle x hxU) hxa)
          (lt_of_le_of_ne (hle y hyU) hya)]
    exact hφ_ne c (hU.ordConnected.uIcc_subset hxU hyU hcIcc) hca hc0
  rcases hφ_sign with hφ_pos | hφ_neg
  · exact oneSided_abs_deriv_strictMono_of_pos hU haU hside hφa hderiv1 hderiv2 hφ_pos
      fun t htU hta ↦ pos_of_mul_pos_left (hpos t htU hta) (hφ_pos t htU hta).le
  · have h := oneSided_abs_deriv_strictMono_of_pos hU haU hside (φ := fun t ↦ -φ t)
      (φ' := fun t ↦ -φ' t) (φ'' := fun t ↦ -φ'' t) (by simp [hφa])
      (fun t ht ↦ (hderiv1 t ht).neg) (fun t ht ↦ (hderiv2 t ht).neg)
      (fun t htU hta ↦ neg_pos.mpr (hφ_neg t htU hta))
      (fun t htU hta ↦ neg_pos.mpr (neg_of_mul_pos_left (hpos t htU hta) (hφ_neg t htU hta).le))
    exact fun x hxU y hyU hxy ↦ by simpa [abs_neg] using h x hxU y hyU hxy

/-- Global monotone convergence of `secantIter` under the second-derivative sufficient condition
`0 < φ'' x * φ x` on `U \ {a}`. -/
theorem secantIter_global_convergence_of_second_deriv_mul_pos
    {U : Set ℝ} {φ φ' φ'' : ℝ → ℝ} {a x₀ x₁ : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ x ∈ U, a ≤ x) ∨ (∀ x ∈ U, x ≤ a))
    (hφa : φ a = 0) (hderiv1 : ∀ x ∈ U, HasDerivAt φ (φ' x) x)
    (hderiv2 : ∀ x ∈ U, HasDerivAt φ' (φ'' x) x) (hpos : ∀ x ∈ U, x ≠ a → 0 < φ'' x * φ x)
    (hx₀U : x₀ ∈ U) (hx₁U : x₁ ∈ U) (hx₀a : x₀ ≠ a) (hx₁a : x₁ ≠ a) (hx₀₁ : x₀ ≠ x₁) :
    (∀ n, secantIter φ x₀ x₁ n ∈ U ∧ secantIter φ x₀ x₁ n ≠ a) ∧
      (∀ n, |secantIter φ x₀ x₁ (n + 2) - a| <
        min |secantIter φ x₀ x₁ (n + 1) - a| |secantIter φ x₀ x₁ n - a|) ∧
      (∀ n, |dividedDiff φ (secantIter φ x₀ x₁ (n + 1)) (secantIter φ x₀ x₁ n)| <
        max |φ' x₀| |φ' x₁|) ∧
      Tendsto (fun n ↦ secantIter φ x₀ x₁ (n + 1) - secantIter φ x₀ x₁ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ φ (secantIter φ x₀ x₁ n)) atTop (𝓝 0) ∧
      Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) :=
  secantIter_global_convergence_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv1
    (oneSided_abs_deriv_strictMono_of_second_deriv_mul_pos hU haU hside hφa hderiv1 hderiv2 hpos)
    hx₀U hx₁U hx₀a hx₁a hx₀₁

/-- One-step contraction of `newtonStep1D` under smooth one-sided strict monotonicity of `|φ'|`. -/
theorem newtonStep1D_contraction_of_oneSided_abs_deriv_strictMono
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|)
    (hxU : x ∈ U) (hxa : x ≠ a) :
    (0 < (newtonStep1D φ φ' x - a) / (x - a) ∧ (newtonStep1D φ φ' x - a) / (x - a) < 1) ∧
      (newtonStep1D φ φ' x ∈ U ∧ newtonStep1D φ φ' x ≠ a) ∧
      |newtonStep1D φ φ' x - a| < |x - a| := by
  obtain ⟨c, hcU, hca, _, hlt, hceq⟩ := oneSided_mvt_dividedDiff hU hside hderiv haU hxU hxa.symm
  have hr : 0 < φ' c / φ' x ∧ φ' c / φ' x < 1 := div_mem_Ioo_of_same_sign_abs_lt
    ((deriv_const_sign_of_oneSided_abs_deriv_strictMono hU haU hside hderiv hmono).imp
      (fun h ↦ ⟨h c hcU hca, h x hxU hxa⟩) (fun h ↦ ⟨h c hcU hca, h x hxU hxa⟩))
    (hmono c hcU x hxU (by simpa [sub_self] using hlt))
  have hφ'x_ne : φ' x ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hr; exact lt_irrefl 0 hr.1
  have hrel : (newtonStep1D φ φ' x - a) / (x - a) = 1 - φ' c / φ' x := by
    rw [hceq, dividedDiff_symm, dividedDiff_def, hφa, sub_zero, newtonStep1D_def]
    field_simp [sub_ne_zero.mpr hxa, hφ'x_ne]; ring
  have h0 : 0 < (newtonStep1D φ φ' x - a) / (x - a) := by linarith [hr.2]
  have h1 : (newtonStep1D φ φ' x - a) / (x - a) < 1 := by linarith [hr.1]
  have hdist : |newtonStep1D φ φ' x - a| < |x - a| := by
    rw [← div_mul_cancel₀ |newtonStep1D φ φ' x - a| (abs_ne_zero.mpr (sub_ne_zero.mpr hxa)),
      ← abs_div, abs_of_pos h0]; nlinarith [abs_pos.mpr (sub_ne_zero.mpr hxa)]
  exact ⟨⟨h0, h1⟩, mem_convex_of_ratio_mem_Ioo hU haU hxU hxa h0 h1, hdist⟩

/-- Global monotone convergence of one-dimensional Newton iteration `(newtonStep1D φ φ')^[n] x₀`
for any `x₀ ∈ U` under smooth one-sided strict monotonicity of `|φ'|`. -/
theorem newtonIter_global_convergence_of_oneSided_abs_deriv_strictMono
    {U : Set ℝ} {φ φ' : ℝ → ℝ} {a x₀ : ℝ}
    (hU : Convex ℝ U) (haU : a ∈ U) (hside : (∀ t ∈ U, a ≤ t) ∨ (∀ t ∈ U, t ≤ a))
    (hφa : φ a = 0) (hderiv : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hmono : ∀ u ∈ U, ∀ v ∈ U, |u - a| < |v - a| → |φ' u| < |φ' v|) (hx₀U : x₀ ∈ U) :
    Tendsto (fun n ↦ (newtonStep1D φ φ')^[n] x₀) atTop (𝓝 a) := by
  by_cases hx₀a : x₀ = a
  · subst hx₀a; simp [Function.iterate_fixed (newtonStep1D_of_eq_zero hφa)]
  · set u : ℕ → ℝ := fun n ↦ (newtonStep1D φ φ')^[n] x₀
    have hstep : ∀ x ∈ U, x ≠ a → (newtonStep1D φ φ' x ∈ U ∧ newtonStep1D φ φ' x ≠ a) ∧
        |newtonStep1D φ φ' x - a| < |x - a| := fun x hx hxa ↦
      (newtonStep1D_contraction_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv
        hmono hx hxa).2
    have hmem : ∀ n, u n ∈ U ∧ u n ≠ a := fun n ↦ by induction n with
      | zero => exact ⟨hx₀U, hx₀a⟩
      | succ n ih => simpa [u, Function.iterate_succ_apply'] using (hstep _ ih.1 ih.2).1
    have hstep_lt : ∀ n, |u (n + 1) - a| < |u n - a| := fun n ↦ by
      simpa [u, Function.iterate_succ_apply'] using (hstep _ (hmem n).1 (hmem n).2).2
    have hanti : Antitone (fun n ↦ |u n - a|) := antitone_nat_of_succ_le fun n ↦ (hstep_lt n).le
    obtain ⟨b, hbU, hb_tend⟩ := oneSided_monotone_limit_mem hU haU hx₀U hside
      (fun n ↦ (hmem n).1) rfl hanti
    have hφ'_bound : ∀ n, |φ' (u n)| ≤ |φ' x₀| := fun n ↦
      (hanti (Nat.zero_le n)).eq_or_lt.elim
        (fun heq ↦ by rw [by_contra fun hne ↦ oneSided_abs_sub_ne hside (hmem n).1 hx₀U hne heq])
        (fun hlt ↦ (hmono (u n) (hmem n).1 x₀ hx₀U hlt).le)
    have hφ_zero : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ |φ' x₀| * |u n - u (n + 1)|) (fun n ↦ ?_)
        (by simpa [sub_self, mul_zero] using
          (hb_tend.sub ((tendsto_add_atTop_iff_nat 1).mpr hb_tend)).abs.const_mul |φ' x₀|)
      have hφ'n_ne : φ' (u n) ≠ 0 := fun h0 ↦ by
        have hlt := hmono a haU (u n) (hmem n).1
          (by simpa [sub_self] using abs_pos.mpr (sub_ne_zero.mpr (hmem n).2))
        rw [h0, abs_zero] at hlt; linarith [abs_nonneg (φ' a)]
      have hφ_eq : φ (u n) = φ' (u n) * (u n - u (n + 1)) := by
        rw [show u (n + 1) = u n - φ (u n) / φ' (u n) by
          simp [u, Function.iterate_succ_apply', newtonStep1D_def]]; field_simp [hφ'n_ne]; ring
      rw [Real.norm_eq_abs, hφ_eq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hφ'_bound n) (abs_nonneg _)
    exact eq_root_of_oneSided_abs_deriv_strictMono hU haU hside hφa hderiv hmono hbU
      (tendsto_nhds_unique ((hderiv b hbU).continuousAt.tendsto.comp hb_tend) hφ_zero) ▸ hb_tend

end OneSidedGlobalConvergence

section LocalSuperlinearConvergence

/-! ### Local `C²` superlinear convergence of order `Real.goldenRatio` -/

/-- Exact shifted error recursion identity for `secantStep`. -/
theorem secantStep_add_sub (φ : ℝ → ℝ) (a ε₀ ε₁ : ℝ) : secantStep φ (a + ε₀) (a + ε₁) - a =
      ε₁ - φ (a + ε₁) * (ε₁ - ε₀) / (φ (a + ε₁) - φ (a + ε₀)) := by
  rw [secantStep_def, show (a + ε₁) - (a + ε₀) = ε₁ - ε₀ by ring]; ring

private lemma tendsto_of_abs_sub_le_pow {s : ℕ → ℝ} {a q C : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (h : ∀ n, |s n - a| ≤ q ^ n * C) :
    Tendsto s atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using h n) ?_
  simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C

private lemma tendsto_zero_of_contractive_linear_rec {q : ℝ} (hq : |q| < 1)
    {w η : ℕ → ℝ} (hrec : ∀ n, w (n + 1) = q * w n + η n) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have h1q : 0 < 1 - |q| := sub_pos.mpr hq; set δ := ε * (1 - |q|) / 2
  have hδ : 0 < δ := div_pos (mul_pos hε h1q) two_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hη) δ hδ
  have hind : ∀ k : ℕ, |w (N + k)| ≤ |q| ^ k * |w N| + δ / (1 - |q|) := fun k ↦ by
    induction k with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith [div_pos hδ h1q]
    | succ k ih =>
        have hηk : |η (N + k)| < δ := by
          simpa [Real.dist_eq, sub_zero] using hN (N + k) (Nat.le_add_right N k)
        have htri : |w (N + (k + 1))| ≤ |q| * |w (N + k)| + |η (N + k)| := by
          simpa [← add_assoc, hrec, abs_mul] using abs_add_le (q * w (N + k)) (η (N + k))
        have hpow : |q| * (|q| ^ k * |w N| + δ / (1 - |q|)) + δ =
            |q| ^ (k + 1) * |w N| + δ / (1 - |q|) := by rw [pow_succ']; field_simp [h1q.ne']; ring
        nlinarith [abs_nonneg q]
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp
    (by simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).mul_const |w N|))
    (ε / 2) (half_pos hε)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  have h1 : |q| ^ (n - N) * |w N| < ε / 2 := by
    have hk := hK (n - N) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg q) _)
      (abs_nonneg _))] at hk
  have h2 : δ / (1 - |q|) = ε / 2 := by simp only [δ]; field_simp [h1q.ne']
  rw [Real.dist_eq, sub_zero, show n = N + (n - N) by omega]; linarith [hind (n - N)]

/-- Golden-ratio log-recursion theorem: if `c > 0`, `∀ n, e n ≠ 0`, and
`|e (n + 2)| / (|e (n + 1)| * |e n|) → c`, then
`|e (n + 1)| / |e n| ^ Real.goldenRatio → c ^ (Real.goldenRatio - 1)`. -/
theorem tendsto_div_rpow_goldenRatio {e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (he_ne : ∀ n, e n ≠ 0)
    (hlim : Tendsto (fun n ↦ |e (n + 2)| / (|e (n + 1)| * |e n|)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ |e (n + 1)| / |e n| ^ Real.goldenRatio) atTop
      (𝓝 (c ^ (Real.goldenRatio - 1))) := by
  set φg := Real.goldenRatio; set ψg := Real.goldenConj
  set u : ℕ → ℝ := fun n ↦ Real.log (c * |e n|)
  set w : ℕ → ℝ := fun n ↦ u (n + 1) - φg * u n
  set η : ℕ → ℝ := fun n ↦ Real.log ((|e (n + 2)| / (|e (n + 1)| * |e n|)) / c)
  have hrec : ∀ n, w (n + 1) = ψg * w n + η n := fun n ↦ by
    have hpos : ∀ k, 0 < c * |e k| := fun k ↦ mul_pos hc (abs_pos.mpr (he_ne k))
    have hη_eq : η n = u (n + 2) - u (n + 1) - u n := by
      have harg : (|e (n + 2)| / (|e (n + 1)| * |e n|)) / c =
          (c * |e (n + 2)|) / ((c * |e (n + 1)|) * (c * |e n|)) := by
        field_simp [hc.ne', abs_ne_zero.mpr (he_ne (n + 1)), abs_ne_zero.mpr (he_ne n)]
      simp only [η, u, harg]
      rw [Real.log_div (hpos (n + 2)).ne' (mul_pos (hpos (n + 1)) (hpos n)).ne',
        Real.log_mul (hpos (n + 1)).ne' (hpos n).ne']; ring
    have hadd := Real.goldenRatio_add_goldenConj; have hmul := Real.goldenConj_mul_goldenRatio
    simp only [w, hη_eq]; linear_combination -(u (n + 1) * hadd) + u n * hmul
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one, η] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa [div_self hc.ne'] using hlim.div_const c)
  have hψ_lt : |ψg| < 1 := by
    rw [abs_of_neg Real.goldenConj_neg]; linarith [Real.neg_one_lt_goldenConj]
  have hw_zero := tendsto_zero_of_contractive_linear_rec hψ_lt hrec hη_zero
  have hexp_tend : Tendsto (fun n ↦ c ^ (φg - 1) * Real.exp (w n)) atTop (𝓝 (c ^ (φg - 1))) := by
    simpa [Real.exp_zero, mul_one] using
      (Real.continuous_exp.tendsto 0 |>.comp hw_zero).const_mul _
  refine hexp_tend.congr fun n ↦ ?_
  have he0 : 0 < |e n| := abs_pos.mpr (he_ne n)
  have hexp : Real.exp (w n) = (c * |e (n + 1)|) / (c * |e n|) ^ φg := by
    rw [show w n = u (n + 1) - φg * u n from rfl, Real.exp_sub,
      Real.exp_log (mul_pos hc (abs_pos.mpr (he_ne (n + 1)))),
      Real.rpow_def_of_pos (mul_pos hc he0), mul_comm φg]
  rw [hexp, Real.mul_rpow hc.le he0.le]
  have hcrpow : c ^ (φg - 1) * c = c ^ φg := by
    rw [Real.rpow_sub hc, Real.rpow_one, div_mul_cancel₀ _ hc.ne']
  rw [← mul_div_assoc, ← mul_assoc, hcrpow]
  field_simp [(Real.rpow_pos_of_pos hc φg).ne', (Real.rpow_pos_of_pos he0 φg).ne']

private lemma exists_ball_hasDerivAt_eq_dividedDiff {φ φ' : ℝ → ℝ} {a δ x y : ℝ}
    (hdφ : ∀ t ∈ Metric.ball a δ, HasDerivAt φ (φ' t) t)
    (hx : x ∈ Metric.ball a δ) (hy : y ∈ Metric.ball a δ) (hxy : x ≠ y) :
    ∃ c ∈ Metric.ball a δ, φ' c = dividedDiff φ x y := by
  have hsub : uIcc x y ⊆ Metric.ball a δ := (convex_ball a δ).ordConnected.uIcc_subset hx hy
  obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_dividedDiff hxy
    (fun t ht ↦ (hdφ t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdφ t (hsub ⟨ht.1.le, ht.2.le⟩))
  exact ⟨c, hsub ⟨hcIoo.1.le, hcIoo.2.le⟩, hceq⟩

private lemma exists_ball_quad_remainder_bounds {φ φ' : ℝ → ℝ} {a M₂ : ℝ}
    (hφa : φ a = 0) (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x)
    (hderiv2 : HasDerivAt φ' M₂ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, (∀ t ∈ Metric.ball a δ, HasDerivAt φ (φ' t) t) ∧
      (∀ t ∈ Metric.ball a δ, |φ' t - φ' a - M₂ * (t - a)| ≤ ε * |t - a|) ∧
      (∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball a δ, x ≠ a → y ≠ a → x ≠ y →
        |((φ y - φ' a * (y - a) - (M₂ / 2) * (y - a) ^ 2) / (y - a) -
          (φ x - φ' a * (x - a) - (M₂ / 2) * (x - a) ^ 2) / (x - a)) / (y - x)| ≤ 2 * ε) := by
  set R : ℝ → ℝ := fun t ↦ φ t - φ' a * (t - a) - (M₂ / 2) * (t - a) ^ 2
  set R' : ℝ → ℝ := fun t ↦ φ' t - φ' a - M₂ * (t - a)
  set g : ℝ → ℝ := fun t ↦ if t = a then 0 else R t / (t - a)
  set g' : ℝ → ℝ := fun t ↦ if t = a then 0 else (R' t * (t - a) - R t) / (t - a) ^ 2
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hderiv1
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hderiv2).bound hε)
  set δ := min r₁ r₂; have hδ : 0 < δ := lt_min hr₁ hr₂
  have hdφ : ∀ t ∈ Metric.ball a δ, HasDerivAt φ (φ' t) t := fun t ht ↦
    hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
  have hR'bd : ∀ t ∈ Metric.ball a δ, |R' t| ≤ ε * |t - a| := fun t ht ↦ by
    simpa [R', Real.norm_eq_abs, smul_eq_mul, mul_comm] using
      hball₂ (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
  have hdR : ∀ t ∈ Metric.ball a δ, HasDerivAt R (R' t) t := fun t ht ↦
    ((hdφ t ht).sub (by simpa using ((hasDerivAt_id t).sub_const a).const_mul (φ' a))).sub
      ((by ring : M₂ / 2 * (((2 : ℕ) : ℝ) * (t - a) ^ (2 - 1) * 1) = M₂ * (t - a)) ▸
        (((hasDerivAt_id' t).sub_const a).fun_pow 2).const_mul (M₂ / 2))
  have hR_mvt : ∀ {r c : ℝ}, 0 < r → r ≤ δ →
      (∀ s ∈ Metric.ball a r, |R' s| ≤ c * |s - a|) → 0 ≤ c →
      ∀ t ∈ Metric.ball a r, |R t| ≤ c * |t - a| ^ 2 := fun {r c} hr0 hrδ hbd hc0 t ht ↦ by
    by_cases hta : t = a
    · simp [R, hta, hφa]
    · have hsub : uIcc a t ⊆ Metric.ball a r :=
        (convex_ball a r).ordConnected.uIcc_subset (Metric.mem_ball_self hr0) ht
      obtain ⟨ξ, hξIoo, hξeq⟩ := exists_hasDerivAt_eq_dividedDiff (Ne.symm hta)
        (fun s hs ↦ (hdR s (Metric.ball_subset_ball hrδ (hsub hs))).continuousAt
          |>.continuousWithinAt)
        (fun s hs ↦ hdR s (Metric.ball_subset_ball hrδ (hsub ⟨hs.1.le, hs.2.le⟩)))
      have hξdist : |ξ - a| ≤ |t - a| := by
        rcases lt_or_gt_of_ne hta with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξIoo
          rw [abs_of_neg (sub_neg.mpr hξIoo.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξIoo.1]
        · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hξIoo
          rw [abs_of_pos (sub_pos.mpr hξIoo.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξIoo.2]
      have hξbd := hbd ξ (hsub ⟨hξIoo.1.le, hξIoo.2.le⟩)
      rw [show R t = R' ξ * (t - a) by rw [hξeq, dividedDiff_symm, dividedDiff_def,
        show R a = 0 by simp [R, hφa], sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hta)],
        abs_mul, sq]
      nlinarith [mul_le_mul_of_nonneg_left hξdist hc0, abs_nonneg (t - a)]
  have hdg : ∀ t ∈ Metric.ball a δ, HasDerivAt g (g' t) t := fun t ht ↦ by
    by_cases hta : t = a
    · subst hta; simp only [g', ↓reduceIte]
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
      obtain ⟨r₃, hr₃, hball₃⟩ := Metric.eventually_nhds_iff.mp
        ((hasDerivAt_iff_isLittleO.mp hderiv2).bound hc)
      refine Metric.eventually_nhds_iff.mpr ⟨min δ r₃, lt_min hδ hr₃, fun s hs ↦ ?_⟩
      by_cases hsa : s = t
      · simp [g, hsa]
      · simp only [g, hsa, ↓reduceIte, sub_zero, smul_zero, Real.norm_eq_abs]
        rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsa))]
        have hbd := hR_mvt (lt_min hδ hr₃) (min_le_left _ _) (fun z hz ↦ by
          simpa [R', Real.norm_eq_abs, smul_eq_mul, mul_comm] using
            hball₃ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)))
          hc.le s (Metric.mem_ball.mpr hs)
        rwa [sq, ← mul_assoc] at hbd
    · have hdiv : HasDerivAt (fun s ↦ R s / (s - a))
          ((R' t * (t - a) - R t * 1) / (t - a) ^ 2) t :=
        (hdR t ht).div ((hasDerivAt_id t).sub_const a) (sub_ne_zero.mpr hta)
      have hcongr : (fun s ↦ R s / (s - a)) =ᶠ[𝓝 t] g :=
        Filter.Eventually.mono (isOpen_ne.mem_nhds hta) fun s hs ↦ by simp [g, hs]
      simpa [g', hta, mul_one] using hdiv.congr_of_eventuallyEq hcongr.symm
  have hg'_bound : ∀ t ∈ Metric.ball a δ, |g' t| ≤ 2 * ε := fun t ht ↦ by
    by_cases hta : t = a
    · simp [g', hta]; linarith
    · simp only [g', hta, ↓reduceIte, abs_div, abs_pow]
      rw [div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hta)))]
      have h1 : |R' t * (t - a) - R t| ≤ |R' t| * |t - a| + |R t| := by
        simpa [abs_mul] using abs_sub (R' t * (t - a)) (R t)
      nlinarith [hR'bd t ht, hR_mvt hδ le_rfl hR'bd hε.le t ht, abs_nonneg (t - a)]
  refine ⟨δ, hδ, hdφ, hR'bd, fun x hx y hy hxa hya hxy ↦ ?_⟩
  obtain ⟨c, hc, hceq⟩ := exists_ball_hasDerivAt_eq_dividedDiff hdg hx hy hxy
  have hdd : (R y / (y - a) - R x / (x - a)) / (y - x) = g' c := by
    rw [← show g x = R x / (x - a) by simp [g, hxa],
      ← show g y = R y / (y - a) by simp [g, hya], ← dividedDiff_def, dividedDiff_symm, ← hceq]
  simpa only [R] using hdd.symm ▸ hg'_bound c hc

private lemma secantStep_quad_quotient_eq {φ : ℝ → ℝ} {a φ'a M₂ x y : ℝ}
    (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) (hφ : φ y ≠ φ x) :
    let R := fun t ↦ φ t - φ'a * (t - a) - (M₂ / 2) * (t - a) ^ 2
    (secantStep φ x y - a) / ((x - a) * (y - a)) =
      (M₂ / 2 + (R y / (y - a) - R x / (x - a)) / (y - x)) / dividedDiff φ y x := by
  intro R
  have hdd_ne : dividedDiff φ y x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hφ) (sub_ne_zero.mpr hxy.symm)
  rw [secantStep_def, dividedDiff_def]; simp only [R]
  field_simp [sub_ne_zero.mpr hxa, sub_ne_zero.mpr hya, sub_ne_zero.mpr hxy.symm,
    sub_ne_zero.mpr hφ, hdd_ne]; ring

/-- Analytic `C²` secant quotient limit: if `φ a = 0`, `φ' a ≠ 0`, `HasDerivAt φ (φ' x) x` near
`a`, and `HasDerivAt φ' M₂ a`, then for any sequences `x, y → a` eventually distinct and avoiding
`a`, `(secantStep φ (x n) (y n) - a) / ((x n - a) * (y n - a)) → M₂ / (2 * φ' a)`. -/
theorem tendsto_secantStep_sub_div_mul {φ φ' : ℝ → ℝ} {a M₂ : ℝ}
    (hφa : φ a = 0) (hφ'a : φ' a ≠ 0) (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x)
    (hderiv2 : HasDerivAt φ' M₂ a)
    {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a))
    (hneq : ∀ᶠ n in atTop, x n ≠ a ∧ y n ≠ a ∧ x n ≠ y n) :
    Tendsto (fun n ↦ (secantStep φ (x n) (y n) - a) / ((x n - a) * (y n - a)))
      atTop (𝓝 (M₂ / (2 * φ' a))) := by
  set R : ℝ → ℝ := fun t ↦ φ t - φ' a * (t - a) - (M₂ / 2) * (t - a) ^ 2
  have hrem_zero : Tendsto (fun n ↦ (R (y n) / (y n - a) - R (x n) / (x n - a)) / (y n - x n))
      atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, _, _, hbd⟩ :=
      exists_ball_quad_remainder_bounds hφa hderiv1 hderiv2 (by positivity : 0 < ε / 4)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hx.eventually (Metric.ball_mem_nhds a hδ)).and
      ((hy.eventually (Metric.ball_mem_nhds a hδ)).and hneq))
    exact ⟨N, fun n hn ↦ by
      obtain ⟨hxb, hyb, hxa, hya, hxy⟩ := hN n hn
      rw [Real.dist_eq, sub_zero]; linarith [hbd (x n) hxb (y n) hyb hxa hya hxy]⟩
  have hdd_tend : Tendsto (fun n ↦ dividedDiff φ (y n) (x n)) atTop (𝓝 (φ' a)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hderiv1
      obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
        (hderiv2.continuousAt.eventually (Metric.ball_mem_nhds (φ' a) hε))
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hx.eventually (Metric.ball_mem_nhds a
        (lt_min hr₁ hr₂))).and ((hy.eventually (Metric.ball_mem_nhds a (lt_min hr₁ hr₂))).and hneq))
      exact ⟨N, fun n hn ↦ by
        obtain ⟨hxb, hyb, _, _, hxy⟩ := hN n hn
        obtain ⟨c, hc, hceq⟩ := exists_ball_hasDerivAt_eq_dividedDiff
          (fun t ht ↦ hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _)))
          hyb hxb hxy.symm
        exact hceq ▸ hball₂ (lt_of_lt_of_le (Metric.mem_ball.mp hc) (min_le_right _ _))⟩
  have hquot : Tendsto
      (fun n ↦ (M₂ / 2 + (R (y n) / (y n - a) - R (x n) / (x n - a)) / (y n - x n)) /
        dividedDiff φ (y n) (x n)) atTop (𝓝 (M₂ / (2 * φ' a))) := by
    have h := (hrem_zero.const_add (M₂ / 2)).div hdd_tend hφ'a
    exact (by ring : (M₂ / 2 + 0) / φ' a = M₂ / (2 * φ' a)) ▸ h
  have hdd_ne : ∀ᶠ n in atTop, dividedDiff φ (y n) (x n) ≠ 0 :=
    hdd_tend.eventually (isOpen_ne.mem_nhds hφ'a)
  refine hquot.congr' ?_
  filter_upwards [hneq, hdd_ne] with n ⟨hxa, hya, hxy⟩ hdd
  have hφ_ne : φ (y n) ≠ φ (x n) := fun h0 ↦ hdd (by rw [dividedDiff_def, h0, sub_self, zero_div])
  exact (secantStep_quad_quotient_eq hxa hya hxy hφ_ne).symm

/-- Asymptotic golden-ratio superlinear convergence for any convergent `secantIter` trajectory
avoiding `a` and having consecutive distinct iterates, under the `C²` hypotheses at `a`. -/
theorem tendsto_secantIter_goldenRatio_of_tendsto {φ φ' : ℝ → ℝ} {a M₂ x₀ x₁ : ℝ}
    (hφa : φ a = 0) (hφ'a : φ' a ≠ 0) (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x)
    (hderiv2 : HasDerivAt φ' M₂ a) (htend : Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a))
    (hne_a : ∀ n, secantIter φ x₀ x₁ n ≠ a)
    (hne_step : ∀ n, secantIter φ x₀ x₁ (n + 1) ≠ secantIter φ x₀ x₁ n) :
    Tendsto (fun n ↦ (secantIter φ x₀ x₁ (n + 2) - a) /
        ((secantIter φ x₀ x₁ (n + 1) - a) * (secantIter φ x₀ x₁ n - a)))
        atTop (𝓝 (M₂ / (2 * φ' a))) ∧ (M₂ ≠ 0 → Tendsto (fun n ↦ |secantIter φ x₀ x₁ (n + 1) - a| /
        |secantIter φ x₀ x₁ n - a| ^ Real.goldenRatio)
        atTop (𝓝 (|M₂ / (2 * φ' a)| ^ (Real.goldenRatio - 1)))) := by
  set s := secantIter φ x₀ x₁
  have hq0 := tendsto_secantStep_sub_div_mul hφa hφ'a hderiv1 hderiv2 htend
    ((tendsto_add_atTop_iff_nat 1).mpr htend)
    (Eventually.of_forall fun n ↦ ⟨hne_a n, hne_a (n + 1), (hne_step n).symm⟩)
  have hq : Tendsto (fun n ↦ (s (n + 2) - a) / ((s (n + 1) - a) * (s n - a)))
      atTop (𝓝 (M₂ / (2 * φ' a))) :=
    hq0.congr fun n ↦ by simp only [s, secantIter_add_two, mul_comm]
  exact ⟨hq, fun hM₂ ↦ tendsto_div_rpow_goldenRatio
    (abs_pos.mpr (div_ne_zero hM₂ (mul_ne_zero two_ne_zero hφ'a)))
    (fun n ↦ sub_ne_zero.mpr (hne_a n)) (hq.abs.congr fun n ↦ by rw [abs_div, abs_mul])⟩

private lemma secantStep_local_quad_est {φ φ' : ℝ → ℝ} {a M₂ r₁ δ : ℝ}
    (hφa : φ a = 0) (hφ'a : φ' a ≠ 0) (hδ : 0 < δ) (hδ_r₁ : δ ≤ r₁)
    (hdφ : ∀ t ∈ Metric.ball a r₁, HasDerivAt φ (φ' t) t)
    (hrem : ∀ x ∈ Metric.ball a r₁, ∀ y ∈ Metric.ball a r₁, x ≠ a → y ≠ a → x ≠ y →
      |((φ y - φ' a * (y - a) - (M₂ / 2) * (y - a) ^ 2) / (y - a) -
        (φ x - φ' a * (x - a) - (M₂ / 2) * (x - a) ^ 2) / (x - a)) / (y - x)| ≤ 1)
    (hφ'_ball : ∀ t ∈ Metric.ball a δ, |φ' t - φ' a| < |φ' a| / 2)
    (hCδ : ((|M₂| / 2 + 1) / (|φ' a| / 2)) * δ ≤ 1 / 2)
    {u v : ℝ} (hu : u ∈ Metric.ball a δ) (hv : v ∈ Metric.ball a δ) (huv_eq : u = v → u = a) :
    secantStep φ u v ∈ Metric.ball a δ ∧
      |secantStep φ u v - a| ≤ (1 / 2) * min |v - a| |u - a| ∧ (v = secantStep φ u v → v = a) := by
  have hφ'a_pos : 0 < |φ' a| := abs_pos.mpr hφ'a; set C := (|M₂| / 2 + 1) / (|φ' a| / 2)
  have hC : 0 < C := div_pos (by positivity) (half_pos hφ'a_pos)
  have hdd_lb : ∀ x ∈ Metric.ball a δ, ∀ y ∈ Metric.ball a δ, x ≠ y →
      |φ' a| / 2 ≤ |dividedDiff φ y x| := fun x hx y hy hxy ↦ by
    obtain ⟨c, hc, hceq⟩ := exists_ball_hasDerivAt_eq_dividedDiff
      (fun t ht ↦ hdφ t (Metric.ball_subset_ball hδ_r₁ ht)) hy hx hxy.symm
    have hc2 := hφ'_ball c hc
    rw [← hceq]; linarith [abs_sub_abs_le_abs_sub (φ' a) (φ' c), abs_sub_comm (φ' a) (φ' c)]
  by_cases hva : v = a
  · subst hva; rw [secantStep_root_right hφa]
    exact ⟨Metric.mem_ball_self hδ, by simp [abs_nonneg], fun _ ↦ rfl⟩
  · by_cases hua : u = a
    · have hdd := hdd_lb a (Metric.mem_ball_self hδ) v hv (Ne.symm hva)
      have hφv : φ v ≠ 0 := fun h0 ↦ by
        have : dividedDiff φ v a = 0 := by rw [dividedDiff_def, h0, hφa, sub_self, zero_div]
        rw [this, abs_zero] at hdd; linarith
      rw [hua, secantStep_root_left hφa hφv]
      exact ⟨Metric.mem_ball_self hδ, by simp [abs_nonneg], fun h ↦ absurd h hva⟩
    · have huv : u ≠ v := fun h ↦ hua (huv_eq h)
      have hdd := hdd_lb u hu v hv huv
      have hdd_pos : 0 < |dividedDiff φ v u| := lt_of_lt_of_le (half_pos hφ'a_pos) hdd
      have hφ_ne : φ v ≠ φ u := fun h0 ↦ by
        have : dividedDiff φ v u = 0 := by rw [dividedDiff_def, h0, sub_self, zero_div]
        rw [this, abs_zero] at hdd_pos; exact lt_irrefl 0 hdd_pos
      have hrem_uv := hrem u (Metric.ball_subset_ball hδ_r₁ hu)
        v (Metric.ball_subset_ball hδ_r₁ hv) hua hva huv
      have hq_le : |(secantStep φ u v - a) / ((u - a) * (v - a))| ≤ C := by
        rw [secantStep_quad_quotient_eq (φ'a := φ' a) (M₂ := M₂) hua hva huv hφ_ne, abs_div]
        have hnum : |M₂ / 2 + ((φ v - φ' a * (v - a) - M₂ / 2 * (v - a) ^ 2) / (v - a) -
            (φ u - φ' a * (u - a) - M₂ / 2 * (u - a) ^ 2) / (u - a)) / (v - u)| ≤
            |M₂| / 2 + 1 := by
          have := abs_add_le (M₂ / 2) (((φ v - φ' a * (v - a) - M₂ / 2 * (v - a) ^ 2) / (v - a) -
            (φ u - φ' a * (u - a) - M₂ / 2 * (u - a) ^ 2) / (u - a)) / (v - u))
          rw [abs_div, abs_two] at this; linarith
        exact le_trans (div_le_div_of_nonneg_right hnum hdd_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (half_pos hφ'a_pos) hdd)
      have hprod_le : |secantStep φ u v - a| ≤ C * (|u - a| * |v - a|) := by
        rwa [abs_div, abs_mul, div_le_iff₀
          (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hua)) (abs_pos.mpr (sub_ne_zero.mpr hva)))]
          at hq_le
      have hu_lt : |u - a| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hu
      have hv_lt : |v - a| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at hv
      have hmin_le : |secantStep φ u v - a| ≤ (1 / 2) * min |v - a| |u - a| := by
        have h1 : C * |u - a| * |v - a| ≤ (1 / 2) * |v - a| :=
          mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hu_lt.le hC.le) hCδ)
            (abs_nonneg _)
        have h2 : C * |v - a| * |u - a| ≤ (1 / 2) * |u - a| :=
          mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hv_lt.le hC.le) hCδ)
            (abs_nonneg _)
        rcases min_cases |v - a| |u - a| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> [rw [hm]; rw [hm]] <;> linarith
      have hlt_v : |secantStep φ u v - a| < |v - a| := by
        have hvpos : 0 < |v - a| := abs_pos.mpr (sub_ne_zero.mpr hva)
        linarith [le_trans hmin_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))]
      exact ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact lt_trans hlt_v hv_lt), hmin_le,
        fun heq ↦ by rw [← heq] at hlt_v; exact absurd hlt_v (lt_irrefl _)⟩

/-- Local convergence and golden-ratio superlinear rate for the scalar secant method at a simple
root `φ a = 0`, `φ' a ≠ 0` with `HasDerivAt φ' M₂ a`: there exists `δ > 0` such that for all
distinct `x₀, x₁ ∈ Metric.ball a δ`, `secantIter φ x₀ x₁` stays in `Metric.ball a δ` and converges
to `a`, and whenever the trajectory never lands exactly on `a` (which automatically keeps
consecutive iterates distinct), the product quotient converges to `M₂ / (2 * φ' a)` and, for
`M₂ ≠ 0`, `|s (n + 1) - a| / |s n - a| ^ Real.goldenRatio → |M₂ / (2 * φ' a)| ^ (φ - 1)`. -/
theorem exists_ball_secantIter_tendsto_and_goldenRatio
    {φ φ' : ℝ → ℝ} {a M₂ : ℝ} (hφa : φ a = 0) (hφ'a : φ' a ≠ 0)
    (hderiv1 : ∀ᶠ x in 𝓝 a, HasDerivAt φ (φ' x) x) (hderiv2 : HasDerivAt φ' M₂ a) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball a δ, ∀ x₁ ∈ Metric.ball a δ, x₀ ≠ x₁ →
      (∀ n, secantIter φ x₀ x₁ n ∈ Metric.ball a δ) ∧ Tendsto (secantIter φ x₀ x₁) atTop (𝓝 a) ∧
      ((∀ n, secantIter φ x₀ x₁ n ≠ a) →
        Tendsto (fun n ↦ (secantIter φ x₀ x₁ (n + 2) - a) /
          ((secantIter φ x₀ x₁ (n + 1) - a) * (secantIter φ x₀ x₁ n - a)))
          atTop (𝓝 (M₂ / (2 * φ' a))) ∧
        (M₂ ≠ 0 → Tendsto (fun n ↦ |secantIter φ x₀ x₁ (n + 1) - a| /
          |secantIter φ x₀ x₁ n - a| ^ Real.goldenRatio)
          atTop (𝓝 (|M₂ / (2 * φ' a)| ^ (Real.goldenRatio - 1))))) := by
  obtain ⟨r₁, hr₁, hdφ, _, hrem⟩ :=
    exists_ball_quad_remainder_bounds hφa hderiv1 hderiv2 (by norm_num : (0 : ℝ) < 1 / 2)
  have hφ'a_pos : 0 < |φ' a| := abs_pos.mpr hφ'a
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hderiv2.continuousAt.eventually (Metric.ball_mem_nhds (φ' a) (half_pos hφ'a_pos)))
  set C := (|M₂| / 2 + 1) / (|φ' a| / 2)
  have hC : 0 < C := div_pos (by positivity) (half_pos hφ'a_pos)
  set δ := min (min r₁ r₂) (1 / (2 * C)); have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) (by positivity)
  have hstep_est : ∀ u ∈ Metric.ball a δ, ∀ v ∈ Metric.ball a δ, (u = v → u = a) →
      secantStep φ u v ∈ Metric.ball a δ ∧ |secantStep φ u v - a| ≤ (1 / 2) * min |v - a| |u - a| ∧
      (v = secantStep φ u v → v = a) := fun u hu v hv huv ↦
    secantStep_local_quad_est hφa hφ'a hδ (le_trans (min_le_left _ _) (min_le_left _ _)) hdφ
      (fun x hx y hy hxa hya hxy ↦ by simpa [mul_comm] using hrem x hx y hy hxa hya hxy)
      (fun t ht ↦ by simpa [Real.dist_eq] using hball₂ (lt_of_lt_of_le (Metric.mem_ball.mp ht)
        (le_trans (min_le_left _ _) (min_le_right _ _))))
      (by calc C * δ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
        _ = 1 / 2 := by field_simp [hC.ne'])
      hu hv huv
  refine ⟨δ, hδ, fun x₀ hx₀ x₁ hx₁ hx₀₁ ↦ ?_⟩
  set s := secantIter φ x₀ x₁
  have hinv : ∀ n, s n ∈ Metric.ball a δ ∧ s (n + 1) ∈ Metric.ball a δ ∧
      (s n = s (n + 1) → s n = a) := fun n ↦ by induction n with
    | zero => exact ⟨hx₀, hx₁, fun h ↦ absurd h hx₀₁⟩
    | succ n ih =>
        obtain ⟨hn2, _, hneq2⟩ := hstep_est (s n) ih.1 (s (n + 1)) ih.2.1 ih.2.2
        exact ⟨ih.2.1, hn2, hneq2⟩
  have hmem : ∀ n, s n ∈ Metric.ball a δ := fun n ↦ (hinv n).1
  have hdecay : ∀ n, |s n - a| ≤ (1 / 2 : ℝ) ^ (n / 2) * δ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih => match n with
      | 0 => simpa [s, Real.dist_eq] using (Metric.mem_ball.mp hx₀).le
      | 1 => simpa [s, Real.dist_eq, show 1 / 2 = 0 by rfl] using (Metric.mem_ball.mp hx₁).le
      | k + 2 =>
          have hle := (hstep_est (s k) (hmem k) (s (k + 1)) (hmem (k + 1)) (hinv k).2.2).2.1
          rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ', mul_assoc]
          exact le_trans hle (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _)
            (ih k (by omega))) (by norm_num))
  have htend : Tendsto s atTop (𝓝 a) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using hdecay n) ?_)
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * δ) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const δ
    exact (hpow.comp (tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 * b, fun n hn ↦ (Nat.le_div_iff_mul_le two_pos).mpr (by linarith)⟩)).congr
        fun n ↦ by simp [one_div, inv_pow]
  exact ⟨hmem, htend, fun hne_a ↦ tendsto_secantIter_goldenRatio_of_tendsto hφa hφ'a hderiv1
    hderiv2 htend hne_a (fun n heq ↦ hne_a n ((hinv n).2.2 heq.symm))⟩

end LocalSuperlinearConvergence

section PowerRootLinearConvergence

/-! ### Linear convergence for higher-order power roots `φ(x) = x ^ m` (`m ≥ 2`) -/

/-- Existence of a positive root `r ∈ (0, 1)` of `r ^ m + r ^ (m - 1) = 1` for `m ≥ 2`. -/
theorem exists_secantPowerRate {m : ℕ} (hm : 2 ≤ m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, r ^ m + r ^ (m - 1) = 1 := by
  set p : ℝ → ℝ := fun r ↦ r ^ m + r ^ (m - 1)
  have hcont : ContinuousOn p (Icc 0 1) :=
    ((continuous_pow m).add (continuous_pow (m - 1))).continuousOn
  have hp0 : p 0 = 0 := by
    simp only [p, zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0), add_zero]
  have hp1 : p 1 = 2 := by simp only [p, one_pow]; norm_num
  obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    (by rw [hp0, hp1]; norm_num : (1 : ℝ) ∈ Icc (p 0) (p 1))
  exact ⟨r, ⟨lt_of_le_of_ne hrIcc.1 (fun h ↦ by rw [← h] at hreq; linarith [hp0]),
    lt_of_le_of_ne hrIcc.2 (fun h ↦ by rw [h] at hreq; linarith [hp1])⟩, hreq⟩

/-- Asymptotic linear convergence rate of the scalar secant method for the higher-order power root
`φ(x) = x ^ m` (`m ≥ 2`): the unique `r ∈ (0, 1)` solving `r ^ m + r ^ (m - 1) = 1` (defaulting to
`0` for `m < 2`). -/
noncomputable def secantPowerRate (m : ℕ) : ℝ :=
  if hm : 2 ≤ m then (exists_secantPowerRate hm).choose else 0

/-- For `m ≥ 2`, `secantPowerRate m` lies strictly in `(0, 1)`. -/
theorem secantPowerRate_mem_Ioo {m : ℕ} (hm : 2 ≤ m) : secantPowerRate m ∈ Ioo (0 : ℝ) 1 := by
  simp only [secantPowerRate, hm, ↓reduceDIte]
  exact (exists_secantPowerRate hm).choose_spec.1

/-- Characteristic equation `secantPowerRate m ^ m + secantPowerRate m ^ (m - 1) = 1` for
`m ≥ 2`. -/
theorem secantPowerRate_spec {m : ℕ} (hm : 2 ≤ m) :
    secantPowerRate m ^ m + secantPowerRate m ^ (m - 1) = 1 := by
  simp only [secantPowerRate, hm, ↓reduceDIte]
  exact (exists_secantPowerRate hm).choose_spec.2

/-- Uniqueness of `secantPowerRate m` among nonnegative solutions (and in particular solutions in
`(0, 1)`) of `r ^ m + r ^ (m - 1) = 1`. -/
theorem secantPowerRate_unique {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (heq : r ^ m + r ^ (m - 1) = 1) : r = secantPowerRate m := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ t ^ m + t ^ (m - 1)) (Ici 0) :=
    (pow_left_strictMonoOn₀ (by omega : m ≠ 0)).add (pow_left_strictMonoOn₀ (by omega : m - 1 ≠ 0))
  exact hmono.injOn hr (secantPowerRate_mem_Ioo hm).1.le (heq.trans (secantPowerRate_spec hm).symm)

private def geomSum (k : ℕ) (r : ℝ) : ℝ := ∑ j ∈ Finset.range k, r ^ j

private noncomputable def powerRatioMap (m : ℕ) (r : ℝ) : ℝ := geomSum (m - 1) r / geomSum m r

private lemma geomSum_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) : 0 < geomSum k r := by
  have hle : (1 : ℝ) ≤ geomSum k r := by
    simpa [geomSum] using Finset.single_le_sum (f := fun j ↦ r ^ j)
      (fun j _ ↦ pow_nonneg hr j) (Finset.mem_range.mpr hk)
  linarith

private lemma secantStep_pow_eq_mul_powerRatioMap {m : ℕ} (hm : 2 ≤ m) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr1 : r ≠ 1) :
    secantStep (fun x : ℝ ↦ x ^ m) a (r * a) = r * a * powerRatioMap m r := by
  have hr_m1 : r ^ m - 1 ≠ 0 := fun h0 ↦
    hr1 ((pow_left_strictMonoOn₀ (by omega : m ≠ 0)).injOn hr.le zero_le_one
      (by simpa [one_pow] using sub_eq_zero.mp h0))
  have hS1 : geomSum m r * (r - 1) = r ^ m - 1 := by simpa [geomSum] using geom_sum_mul r m
  have hS2 : geomSum (m - 1) r * (r - 1) = r ^ (m - 1) - 1 := by
    simpa [geomSum] using geom_sum_mul r (m - 1)
  have hpow : r * r ^ (m - 1) = r ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hSm_ne : geomSum m r ≠ 0 := (geomSum_pos (by omega) hr.le).ne'
  rw [secantStep_def, powerRatioMap, show (r * a) ^ m - a ^ m = a ^ m * (r ^ m - 1) by
    rw [mul_pow]; ring, show (r * a) ^ m * (r * a - a) = a ^ m * a * r ^ m * (r - 1) by
    rw [mul_pow]; ring, show r * a - a ^ m * a * r ^ m * (r - 1) / (a ^ m * (r ^ m - 1)) =
    r * a * (r ^ (m - 1) - 1) / (r ^ m - 1) by field_simp [(pow_pos ha m).ne', hr_m1]; nlinarith,
    ← hS2, ← hS1]; field_simp [hSm_ne, sub_ne_zero.mpr hr1]

private lemma powerRatioMap_fixed {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (hspec : r ^ m + r ^ (m - 1) = 1) : powerRatioMap m r = r := by
  rw [powerRatioMap, div_eq_iff (geomSum_pos (by omega) hr).ne']
  have h1 : geomSum m r = geomSum (m - 1) r + r ^ (m - 1) := by
    simpa [geomSum, show m - 1 + 1 = m by omega] using Finset.sum_range_succ (fun j ↦ r ^ j) (m - 1)
  have h2 : r * geomSum (m - 1) r + 1 = geomSum m r := by
    have := Finset.sum_range_succ' (fun j ↦ r ^ j) (m - 1)
    rw [show m - 1 + 1 = m by omega, pow_zero] at this; simp only [geomSum, this, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']
  have h4 : r * r ^ (m - 1) = r ^ m := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  nlinarith [show r * geomSum m r = r * geomSum (m - 1) r + r * r ^ (m - 1) by rw [h1]; ring]

/-- Exact geometric trajectory of `secantIter` on `φ(x) = x ^ m` (`m ≥ 2`): initializing at
`(x₀, secantPowerRate m * x₀)` with `x₀ > 0` yields `(secantPowerRate m) ^ n * x₀` at every
step `n`. -/
theorem secantIter_pow_geometric {m : ℕ} (hm : 2 ≤ m) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∀ n, secantIter (fun x : ℝ ↦ x ^ m) x₀ (secantPowerRate m * x₀) n = secantPowerRate m ^ n * x₀
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      set r := secantPowerRate m; have hrIoo := secantPowerRate_mem_Ioo hm
      rw [secantIter_add_two, secantIter_pow_geometric hm hx₀ n,
        secantIter_pow_geometric hm hx₀ (n + 1),
        show r ^ (n + 1) * x₀ = r * (r ^ n * x₀) by rw [pow_succ']; ring,
        secantStep_pow_eq_mul_powerRatioMap hm (mul_pos (pow_pos hrIoo.1 n) hx₀)
          hrIoo.1 hrIoo.2.ne, powerRatioMap_fixed hm hrIoo.1.le (secantPowerRate_spec hm),
        pow_succ', pow_succ']; ring

private lemma sum_weighted_pow_le_geomSum_sq {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    r ^ (m - 2) * ∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : ℝ) * r ^ j ≤ geomSum (m - 1) r ^ 2 := by
  classical
  set n := m - 1; have hn : 1 ≤ n := by omega
  have hdrop : ∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : ℝ) * r ^ j =
      ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * r ^ j := by
    simpa [show n + 1 = m by omega, n] using
      Finset.sum_range_succ (fun j ↦ ((m - 1 - j : ℕ) : ℝ) * r ^ j) n
  rw [show m - 2 = n - 1 by omega, hdrop, Finset.mul_sum]
  set S := (Finset.range n).sigma (fun k ↦ Finset.range (n - k))
  set T := Finset.range n ×ˢ Finset.range n
  have hlhs : ∑ j ∈ Finset.range n, r ^ (n - 1) * (((n - j : ℕ) : ℝ) * r ^ j) =
      ∑ x ∈ S, r ^ (n - 1 + x.1) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]; ring
  have hrhs : geomSum n r ^ 2 = ∑ p ∈ T, r ^ (p.1 + p.2) := by
    rw [sq, geomSum, Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
  rw [hlhs, hrhs]
  let f : (k : ℕ) × ℕ → ℕ × ℕ := fun x ↦ (x.1 + x.2, n - 1 - x.2)
  have hmap : ∀ x ∈ S, f x ∈ T := fun ⟨k, t⟩ hx ↦ by
    have : k < n ∧ t < n - k := by simpa [S] using hx
    simp only [T, f, Finset.mem_product, Finset.mem_range]; omega
  have hinj : Set.InjOn f S := fun ⟨k₁, t₁⟩ hx₁ ⟨k₂, t₂⟩ hx₂ hpair ↦ by
    have : k₁ < n ∧ t₁ < n - k₁ := by simpa [S] using hx₁
    have : k₂ < n ∧ t₂ < n - k₂ := by simpa [S] using hx₂
    simp only [f, Prod.mk.injEq] at hpair
    have ht : t₁ = t₂ := by omega
    have hk : k₁ = k₂ := by omega
    subst hk ht; rfl
  calc ∑ x ∈ S, r ^ (n - 1 + x.1)
      = ∑ x ∈ S, r ^ ((f x).1 + (f x).2) := Finset.sum_congr rfl fun ⟨k, t⟩ hx ↦ by
          have : k < n ∧ t < n - k := by simpa [S] using hx
          simp only [f, show n - 1 + k = k + t + (n - 1 - t) by omega]
    _ = ∑ p ∈ S.image f, r ^ (p.1 + p.2) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ ↦ r ^ (p.1 + p.2))
          fun x hx y hy h ↦ hinj hx hy h).symm
    _ ≤ ∑ p ∈ T, r ^ (p.1 + p.2) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmap) (fun _ _ _ ↦ pow_nonneg hr _)

private lemma hasDerivAt_powerRatioMap_bound {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : ℝ, HasDerivAt (powerRatioMap m) d r ∧ d ≤ 0 ∧ |d| ≤ (powerRatioMap m r) ^ 2 := by
  have hSm_pos : 0 < geomSum m r := geomSum_pos (by omega) hr
  have hS_deriv : HasDerivAt (geomSum m) (∑ j ∈ Finset.range m, (j : ℝ) * r ^ (j - 1)) r :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_pow j r
  have hpow_deriv : HasDerivAt (fun x : ℝ ↦ x ^ (m - 1))
      (((m - 1 : ℕ) : ℝ) * r ^ (m - 2)) r := by
    simpa [show m - 1 - 1 = m - 2 by omega] using hasDerivAt_pow (m - 1) r
  have hratio_eq : powerRatioMap m =ᶠ[𝓝 r] fun x ↦ 1 - x ^ (m - 1) / geomSum m x := by
    refine (hS_deriv.continuousAt.eventually (isOpen_ne.mem_nhds hSm_pos.ne')).mono fun x hx ↦ ?_
    have hsplit : geomSum m x = geomSum (m - 1) x + x ^ (m - 1) := by
      simpa [geomSum, show m - 1 + 1 = m by omega] using
        Finset.sum_range_succ (fun j ↦ x ^ j) (m - 1)
    rw [powerRatioMap]; field_simp [hx]; linarith
  have hd := ((hasDerivAt_const r (1 : ℝ)).sub
    (hpow_deriv.div hS_deriv hSm_pos.ne')).congr_of_eventuallyEq hratio_eq
  set N := r ^ (m - 2) * ∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : ℝ) * r ^ j
  have hnum_eq : ((m - 1 : ℕ) : ℝ) * r ^ (m - 2) * geomSum m r -
      r ^ (m - 1) * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ (j - 1) = N := by
    have hterm : r * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ (j - 1) =
        ∑ j ∈ Finset.range m, (j : ℝ) * r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases j with _ | j <;> [simp; (simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring)]
    have h1 : ((m - 1 : ℕ) : ℝ) * r ^ (m - 2) * geomSum m r =
        r ^ (m - 2) * ∑ j ∈ Finset.range m, ((m - 1 : ℕ) : ℝ) * r ^ j := by
      rw [geomSum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : r ^ (m - 1) * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ (j - 1) =
        r ^ (m - 2) * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ j := by
      rw [show r ^ (m - 1) = r ^ (m - 2) * r by rw [show m - 1 = (m - 2) + 1 by omega, pow_succ],
        mul_assoc, hterm, Finset.mul_sum]
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ m - 1 := by simp only [Finset.mem_range] at hj; omega
    rw [Nat.cast_sub hjle]; ring
  have hN_nonneg : 0 ≤ N := mul_nonneg (pow_nonneg hr _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
  refine ⟨-(N / geomSum m r ^ 2), ?_, neg_nonpos.mpr (div_nonneg hN_nonneg (sq_nonneg _)), ?_⟩
  · simpa [zero_sub, hnum_eq] using hd
  · rw [abs_neg, abs_of_nonneg (div_nonneg hN_nonneg (sq_nonneg _)), powerRatioMap, div_pow]
    exact div_le_div_of_nonneg_right (sum_weighted_pow_le_geomSum_sq hm hr) (sq_nonneg _)

private lemma powerRatioMap_contraction {m : ℕ} (hm : 2 ≤ m) :
    let lo : ℝ := ((m - 1 : ℕ) : ℝ) / (m : ℝ)
    0 < lo ∧ (∀ t ∈ Icc (0 : ℝ) 1, powerRatioMap m t ∈ Icc lo 1) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ t ∈ Icc lo 1, |powerRatioMap m t - secantPowerRate m| ≤ q * |t - secantPowerRate m| := by
  intro lo
  let f' : ℝ → ℝ := fun x ↦ if hx : 0 ≤ x then (hasDerivAt_powerRatioMap_bound hm hx).choose else 0
  have hf_deriv : ∀ {x : ℝ} (hx : 0 ≤ x), HasDerivAt (powerRatioMap m) (f' x) x := fun {x} hx ↦ by
    simpa [f', hx] using (hasDerivAt_powerRatioMap_bound hm hx).choose_spec.1
  have hf_anti : AntitoneOn (powerRatioMap m) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun x hx ↦ (hf_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := interior_subset hx; rw [(hf_deriv hx0).deriv]
        have hdef : f' x = (hasDerivAt_powerRatioMap_bound hm hx0).choose := by simp [f', hx0]
        rw [hdef]; exact (hasDerivAt_powerRatioMap_bound hm hx0).choose_spec.2.1
  have hlo_pos : 0 < lo := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hlo_le1 : lo ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast Nat.sub_le m 1)
  have hf1 : powerRatioMap m 1 = lo := by simp [powerRatioMap, geomSum, lo]
  have hf_lt1 : ∀ {t : ℝ}, 0 < t → powerRatioMap m t < 1 := fun {t} ht ↦ by
    rw [powerRatioMap, div_lt_one (geomSum_pos (by omega) ht.le),
      show geomSum m t = geomSum (m - 1) t + t ^ (m - 1) by
        simpa [geomSum, show m - 1 + 1 = m by omega] using
          Finset.sum_range_succ (fun j ↦ t ^ j) (m - 1)]
    linarith [pow_pos ht (m - 1)]
  have hf_maps : ∀ t ∈ Icc (0 : ℝ) 1, powerRatioMap m t ∈ Icc lo 1 := fun t ht ↦ by
    refine ⟨hf1 ▸ hf_anti ht.1 zero_le_one ht.2, ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : ∀ k, 1 ≤ k → geomSum k 0 = 1 := fun k hk ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp [geomSum, Finset.sum_range_succ']
      rw [powerRatioMap, h0 (m - 1) (by omega), h0 m (by omega), div_one]
    · exact (hf_lt1 (lt_of_le_of_ne ht.1 (Ne.symm ht0))).le
  set lam := secantPowerRate m
  have hlamIoo := secantPowerRate_mem_Ioo hm
  have hlam_fix : powerRatioMap m lam = lam :=
    powerRatioMap_fixed hm hlamIoo.1.le (secantPowerRate_spec hm)
  have hlam_mem : lam ∈ Icc lo 1 := by
    simpa [hlam_fix] using hf_maps lam ⟨hlamIoo.1.le, hlamIoo.2.le⟩
  set q := (powerRatioMap m lo) ^ 2
  have hq_lt1 : q < 1 := by
    have h0 := le_trans hlo_pos.le (hf_maps lo ⟨hlo_pos.le, hlo_le1⟩).1
    have h1 := hf_lt1 hlo_pos; nlinarith
  refine ⟨hlo_pos, hf_maps, q, sq_nonneg _, hq_lt1, fun t ht ↦ ?_⟩
  by_cases htl : t = lam
  · simp [htl, hlam_fix]
  · have hsub : uIcc t lam ⊆ Icc lo 1 := (convex_Icc lo 1).ordConnected.uIcc_subset ht hlam_mem
    obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_dividedDiff htl
      (fun x hx ↦ (hf_deriv (le_trans hlo_pos.le (hsub hx).1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf_deriv (le_trans hlo_pos.le (hsub ⟨hx.1.le, hx.2.le⟩).1))
    have hcIcc : c ∈ Icc lo 1 := hsub ⟨hcIoo.1.le, hcIoo.2.le⟩
    have hc0 : 0 ≤ c := le_trans hlo_pos.le hcIcc.1
    have h1 : |f' c| ≤ (powerRatioMap m c) ^ 2 := by
      have hdef : f' c = (hasDerivAt_powerRatioMap_bound hm hc0).choose := by simp [f', hc0]
      rw [hdef]; exact (hasDerivAt_powerRatioMap_bound hm hc0).choose_spec.2.2
    have hcd_le : |f' c| ≤ q := le_trans h1 (by
      nlinarith [hf_anti hlo_pos.le hc0 hcIcc.1, le_trans hlo_pos.le (hf_maps c ⟨hc0, hcIcc.2⟩).1])
    rw [show powerRatioMap m t - lam = f' c * (t - lam) by
      rw [hceq, dividedDiff_def, hlam_fix, div_mul_cancel₀ _ (sub_ne_zero.mpr htl)], abs_mul]
    exact mul_le_mul_of_nonneg_right hcd_le (abs_nonneg _)

/-- General linear ratio convergence of `secantIter` on `φ(x) = x ^ m` (`m ≥ 2`): for any distinct
`x₀, x₁ > 0`, the iterates stay positive, decrease monotonically to `0`, and their consecutive
ratios `s (n + 1) / s n` converge to `secantPowerRate m`. -/
theorem secantIter_pow_linear_convergence {m : ℕ} (hm : 2 ≤ m) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₀₁ : x₀ ≠ x₁) :
    (∀ n, 0 < secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n) ∧
      (∀ n, secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 2) <
        min (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 1))
          (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n)) ∧
      Tendsto (secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ (n + 1) /
        secantIter (fun x : ℝ ↦ x ^ m) x₀ x₁ n) atTop (𝓝 (secantPowerRate m)) := by
  set φ : ℝ → ℝ := fun x ↦ x ^ m; set φ' : ℝ → ℝ := fun x ↦ (m : ℝ) * x ^ (m - 1)
  have hmono : ∀ u ∈ Ici (0 : ℝ), ∀ v ∈ Ici (0 : ℝ), |u - 0| < |v - 0| → |φ' u| < |φ' v| :=
    fun u hu v hv huv ↦ by
      have hlt : u < v := by rwa [sub_zero, sub_zero, abs_of_nonneg hu, abs_of_nonneg hv] at huv
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      rw [abs_of_nonneg (mul_nonneg hm_pos.le (pow_nonneg hu _)),
        abs_of_nonneg (mul_nonneg hm_pos.le (pow_nonneg hv _))]
      exact mul_lt_mul_of_pos_left (pow_left_strictMonoOn₀ (by omega : m - 1 ≠ 0) hu hv hlt) hm_pos
  obtain ⟨hmem, hcontract, _, _, _, htend⟩ :=
    secantIter_global_convergence_of_oneSided_abs_deriv_strictMono
      (convex_Ici 0) self_mem_Ici (Or.inl fun _ ht ↦ ht)
      (zero_pow (by omega : m ≠ 0)) (fun x _ ↦ hasDerivAt_pow m x) hmono
      hx₀.le hx₁.le hx₀.ne' hx₁.ne' hx₀₁
  set s := secantIter φ x₀ x₁
  have hs_pos : ∀ n, 0 < s n := fun n ↦ lt_of_le_of_ne (hmem n).1 (hmem n).2.symm
  have hs_dec : ∀ n, s (n + 2) < min (s (n + 1)) (s n) := fun n ↦ by
    have h : |s (n + 2) - 0| < min |s (n + 1) - 0| |s n - 0| := hcontract n
    rwa [sub_zero, sub_zero, sub_zero, abs_of_pos (hs_pos (n + 2)),
      abs_of_pos (hs_pos (n + 1)), abs_of_pos (hs_pos n)] at h
  refine ⟨hs_pos, hs_dec, htend, ?_⟩
  set r : ℕ → ℝ := fun n ↦ s (n + 1) / s n; set lam := secantPowerRate m
  have hr_rec : ∀ n, r (n + 2) = powerRatioMap m (r (n + 1)) := fun n ↦ by
    have hr1_lt := (div_lt_one (hs_pos (n + 1))).mpr (lt_of_lt_of_le (hs_dec n) (min_le_left _ _))
    have hmul : s (n + 2) = r (n + 1) * s (n + 1) := (div_mul_cancel₀ _ (hs_pos (n + 1)).ne').symm
    have hstep : s (n + 3) = s (n + 2) * powerRatioMap m (r (n + 1)) := by
      rw [show s (n + 3) = secantStep φ (s (n + 1)) (s (n + 2)) from rfl, hmul]
      exact secantStep_pow_eq_mul_powerRatioMap hm (hs_pos (n + 1))
        (div_pos (hs_pos (n + 2)) (hs_pos (n + 1))) hr1_lt.ne
    simp only [r, hstep]; rw [mul_div_cancel_left₀ _ (hs_pos (n + 2)).ne']
  obtain ⟨hlo_pos, hf_maps, q, hq_nonneg, hq_lt1, hf_lip⟩ := powerRatioMap_contraction hm
  have hr2_mem : ∀ k, r (k + 2) ∈ Icc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) 1 := fun k ↦ by
    induction k with
    | zero => exact hr_rec 0 ▸ hf_maps (r 1) ⟨(div_pos (hs_pos 2) (hs_pos 1)).le,
        ((div_lt_one (hs_pos 1)).mpr (lt_of_lt_of_le (hs_dec 0) (min_le_left _ _))).le⟩
    | succ k ih => exact hr_rec (k + 1) ▸ hf_maps (r (k + 2)) ⟨le_trans hlo_pos.le ih.1, ih.2⟩
  have hgeom : ∀ k, |r (k + 2) - lam| ≤ q ^ k * |r 2 - lam| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show k + 1 + 2 = (k + 1) + 2 from rfl, hr_rec (k + 1), pow_succ']
        nlinarith [hf_lip (r (k + 2)) (hr2_mem k)]
  exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_of_abs_sub_le_pow hq_nonneg hq_lt1 hgeom)

end PowerRootLinearConvergence

section Witnesses

/-! ### Nontrivial positive witnesses and hypothesis-sharpness counterexamples -/

/-- Positive witness on `φ(x) = x ^ 2 - 1` over `[1, ∞)`: verifies the second-derivative
criterion (`φ''(x) * φ(x) = 2 * (x ^ 2 - 1) > 0` on `(1, ∞)`), global monotone convergence of both
`secantIter` from `(3, 2)` and `newtonStep1D` iteration from `3` to `1`, and golden-ratio
superlinear convergence with asymptotic constant `1 / 2`. -/
theorem secantConvergence_sq_sub_one_witness :
    (∀ n, 1 < secantIter (fun x : ℝ ↦ x ^ 2 - 1) 3 2 n) ∧
      Tendsto (secantIter (fun x : ℝ ↦ x ^ 2 - 1) 3 2) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ |secantIter (fun x : ℝ ↦ x ^ 2 - 1) 3 2 (n + 1) - 1| /
        |secantIter (fun x : ℝ ↦ x ^ 2 - 1) 3 2 n - 1| ^ Real.goldenRatio)
        atTop (𝓝 ((1 / 2 : ℝ) ^ (Real.goldenRatio - 1))) ∧
      Tendsto (fun n ↦ (newtonStep1D (fun x : ℝ ↦ x ^ 2 - 1) (fun x : ℝ ↦ 2 * x))^[n] 3)
        atTop (𝓝 1) := by
  set φ : ℝ → ℝ := fun x ↦ x ^ 2 - 1; set φ' : ℝ → ℝ := fun x ↦ 2 * x
  have hd1 : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦ by
    simpa [φ, φ'] using (hasDerivAt_pow 2 x).sub_const 1
  have hd2 : ∀ x : ℝ, HasDerivAt φ' 2 x := fun x ↦ by simpa [φ'] using (hasDerivAt_id x).const_mul 2
  have hmono := oneSided_abs_deriv_strictMono_of_second_deriv_mul_pos
    (convex_Ici 1) self_mem_Ici (Or.inl fun _ ht ↦ ht) (by norm_num [φ])
    (fun x _ ↦ hd1 x) (fun x _ ↦ hd2 x) fun x hx hne ↦ by
      have : 1 < x := lt_of_le_of_ne hx hne.symm; simp only [φ]; nlinarith
  obtain ⟨hmem, hcontract, _, _, _, htend⟩ :=
    secantIter_global_convergence_of_oneSided_abs_deriv_strictMono
      (convex_Ici 1) self_mem_Ici (Or.inl fun _ ht ↦ ht) (by norm_num [φ])
      (fun x _ ↦ hd1 x) hmono (by norm_num : (3 : ℝ) ∈ Ici 1) (by norm_num : (2 : ℝ) ∈ Ici 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hne_step : ∀ n, secantIter φ 3 2 (n + 1) ≠ secantIter φ 3 2 n := fun n ↦ by
    rcases n with _ | k
    · norm_num
    · exact fun heq ↦ lt_irrefl _ (heq ▸ lt_of_lt_of_le (hcontract k) (min_le_left _ _))
  have hgold := (tendsto_secantIter_goldenRatio_of_tendsto (a := 1) (M₂ := 2)
    (by norm_num [φ]) (by norm_num [φ']) (Eventually.of_forall hd1) (hd2 1)
    htend (fun n ↦ (hmem n).2) hne_step).2 (by norm_num)
  exact ⟨fun n ↦ lt_of_le_of_ne (hmem n).1 (hmem n).2.symm, htend,
    (show |2 / (2 * φ' 1)| = (1 / 2 : ℝ) by norm_num [φ']) ▸ hgold,
    newtonIter_global_convergence_of_oneSided_abs_deriv_strictMono (convex_Ici 1) self_mem_Ici
      (Or.inl fun _ ht ↦ ht) (by norm_num [φ]) (fun x _ ↦ hd1 x) hmono (by norm_num)⟩

/-- Hypothesis-sharpness witness on `φ(x) = -√x` over `[0, 1]`: `φ 0 = 0` and the derivative
magnitude `|φ'(x)| = 1 / (2 √x)` is strictly decreasing on `(0, 1]`, breaking the one-sided
secant contraction since `secantStep φ 1 (1 / 4) = -1 / 2 ∉ [0, 1]` and
`(secantStep φ 1 (1 / 4) - 0) / (1 / 4 - 0) = -2 < 0`. -/
theorem secantConvergence_neg_sqrt_sharpness :
    (fun x : ℝ ↦ -Real.sqrt x) 0 = 0 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ -Real.sqrt x) (-(1 / (2 * Real.sqrt t))) t) ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, u < v →
        |-(1 / (2 * Real.sqrt v))| < |-(1 / (2 * Real.sqrt u))|) ∧
      secantStep (fun x : ℝ ↦ -Real.sqrt x) 1 (1 / 4) = -1 / 2 ∧
      secantStep (fun x : ℝ ↦ -Real.sqrt x) 1 (1 / 4) ∉ Icc (0 : ℝ) 1 ∧
      ¬ (0 < (secantStep (fun x : ℝ ↦ -Real.sqrt x) 1 (1 / 4) - 0) / (1 / 4 - 0) ∧
        (secantStep (fun x : ℝ ↦ -Real.sqrt x) 1 (1 / 4) - 0) / (1 / 4 - 0) < 1) := by
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hstep : secantStep (fun x : ℝ ↦ -Real.sqrt x) 1 (1 / 4) = -1 / 2 := by
    rw [secantStep_def, Real.sqrt_one, hsqrt4]; norm_num
  refine ⟨by simp, fun t ht ↦ (Real.hasDerivAt_sqrt ht.1.ne').neg, fun u hu v hv huv ↦ ?_,
    hstep, by rw [hstep]; simp only [mem_Icc]; norm_num, by rw [hstep]; norm_num⟩
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv.1
  rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.sqrt_lt_sqrt hu.1.le huv])

/-- Exact evaluation at `m = 2`: the double-root linear convergence rate `secantPowerRate 2`
equals `Real.goldenRatio⁻¹`. -/
theorem secantPowerRate_two_eq_inv_goldenRatio : secantPowerRate 2 = Real.goldenRatio⁻¹ := by
  refine (secantPowerRate_unique (by norm_num : 2 ≤ 2) (inv_nonneg.mpr Real.goldenRatio_pos.le)
    ?_).symm
  rw [Real.inv_goldenRatio, show 2 - 1 = 1 by rfl, pow_one, neg_sq, Real.goldenConj_sq]
  ring

end Witnesses

end Optimization

