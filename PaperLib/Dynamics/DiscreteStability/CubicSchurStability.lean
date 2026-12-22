/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.DiscreteStability.CubicBifurcation
public import PaperLib.Dynamics.DiscreteStability.Jury

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Cubic Schur Stability Triangle and Five-Region Multiplier Classification

This module develops the `3 × 3` Schur stability triangle criterion and the five-region
complex-root classification for `Polynomial.cubicBifPoly` and `3 × 3` discrete-time systems on
`Fin 3 → ℝ`, building on `PaperLib.Dynamics.DiscreteStability.CubicBifurcation`,
`PaperLib.Dynamics.DiscreteStability.Jury`, and
`PaperLib.Analysis.Complex.UnitDiskStability`:

1. **Cubic Schur triangle (`Polynomial`, `Matrix`, `Dynamics`)**:
   `Polynomial.forall_norm_lt_one_of_cubicBifPoly_iff_triangle`,
   `Matrix.isSchurStable_fin_three_iff_triangle`,
   `Dynamics.isDiscreteAttracting_fin_three_iff_triangle`, and
   `Dynamics.isDiscreteAttractingPt_fin_three_of_hasFDerivAt_triangle`.
2. **Five-region multiplier classification for `0 ≤ d < 1`**:
   `Polynomial.cubicBifPoly_region_counts_of_nonneg_lt_one` and
   `Dynamics.isDiscreteSaddle_fin_three_of_regions`.

## Main declarations

* `Polynomial.forall_norm_lt_one_of_cubicBifPoly_iff_triangle`
* `Polynomial.cubicBifPoly_region_counts_of_nonneg_lt_one`
* `Matrix.isSchurStable_fin_three_iff_triangle`
* `Dynamics.isDiscreteAttracting_fin_three_iff_triangle`
* `Dynamics.isDiscreteAttractingPt_fin_three_of_hasFDerivAt_triangle`
* `Dynamics.isDiscreteSaddle_fin_three_of_regions`

## References

* Amanda E Hampton, James D Meiss, *Visualizing Attractors of the Three-Dimensional Generalized
  H\'{e}non Map*, arXiv:2206.07855 (2022) (source licensed under CC0 1.0).
-/

public section

open Matrix Polynomial Filter

/-! ### Section 1: Cubic Schur Stability Triangle and Five-Region Classification -/

namespace Polynomial

section SchurTriangleAndRegions

private lemma abs_det_lt_one_triangle_equiv (t s d : ℝ) :
    (0 < 1 - t + s - d ∧ 0 < 1 + t + s + d ∧ |d| < 1 ∧ |d * t - s| < 1 - d ^ 2) ↔
      t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1 ∧ |d| < 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hupper := (abs_lt.mp h4).1
    exact ⟨by linarith, by linarith, by linarith, h3⟩
  · rintro ⟨hsn, hpd, hns, hd⟩
    obtain ⟨hdl, hdu⟩ := abs_lt.mp hd
    have hpos : 0 < (1 + d) * (s - t - d + 1) + (1 - d) * (s + t + d + 1) :=
      add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    have hcomb : 0 < s - d * t + 1 - d ^ 2 := by
      have hid : 2 * (s - d * t + 1 - d ^ 2) =
          (1 + d) * (s - t - d + 1) + (1 - d) * (s + t + d + 1) := by ring
      linarith
    exact ⟨by linarith, by linarith, hd, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Cubic Schur stability triangle**: all complex roots of `z ^ 3 - t z ^ 2 + s z - d = 0` lie
strictly inside the open unit disk if and only if `|d| < 1` and `(t, s)` lies in the open
triangle bounded by `SN` (`s = t + d - 1`), `PD` (`s = -t - d - 1`), and `NS`
(`s = d * (t - d) + 1`). -/
theorem forall_norm_lt_one_of_cubicBifPoly_iff_triangle (t s d : ℝ) :
    (∀ z : ℂ, z ^ 3 - (t : ℂ) * z ^ 2 + (s : ℂ) * z - (d : ℂ) = 0 → ‖z‖ < 1) ↔
      t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1 ∧ |d| < 1 := by
  have heq : ∀ z : ℂ,
      z ^ 3 - (t : ℂ) * z ^ 2 + (s : ℂ) * z - (d : ℂ) =
        z ^ 3 + ((-t : ℝ) : ℂ) * z ^ 2 + (s : ℂ) * z + ((-d : ℝ) : ℂ) := fun z ↦ by
    push_cast; ring
  simp_rw [heq]
  rw [forall_norm_lt_one_of_cubic_iff (-t) s (-d),
    show 1 + -t + s + -d = 1 - t + s - d by ring,
    show -1 + -t - s + -d = -1 - t - s - d by ring,
    abs_neg, show |-d * -t - s| = |d * t - s| by ring_nf,
    show 1 - (-d) ^ 2 = 1 - d ^ 2 by ring,
    show (-1 - t - s - d < 0 ↔ 0 < 1 + t + s + d) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
  exact abs_det_lt_one_triangle_equiv t s d

private lemma exists_real_root_cubicBifPoly_gt_one {t s d : ℝ} (h1 : s < t + d - 1) :
    ∃ r : ℝ, 1 < r ∧ (cubicBifPoly t s d).IsRoot r := by
  let p := cubicBifPoly t s d
  have hp1 : p.eval 1 < 0 := by rw [eval_cubicBifPoly]; linarith
  have htend : Tendsto (fun x : ℝ ↦ p.eval x) atTop atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [Polynomial.degree_eq_natDegree (cubicBifPoly_monic t s d).ne_zero,
        natDegree_cubicBifPoly]; norm_num)
      (by rw [(cubicBifPoly_monic t s d).leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hbp, hb1⟩ := ((tendsto_atTop.mp htend 0).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hb1 p.continuous.continuousOn ⟨hp1.le, hbp⟩
  refine ⟨r, lt_of_le_of_ne hr_mem.1 fun h1r ↦ ?_, IsRoot.def.mpr hr0⟩
  rw [← h1r] at hr0; linarith

private lemma exists_real_root_cubicBifPoly_lt_neg_one {t s d : ℝ} (h2 : s < -t - d - 1) :
    ∃ r : ℝ, r < -1 ∧ (cubicBifPoly t s d).IsRoot r := by
  obtain ⟨u, hu1, hu0⟩ :=
    exists_real_root_cubicBifPoly_gt_one (t := -t) (s := s) (d := -d) (by linarith)
  refine ⟨-u, by linarith, ?_⟩
  rw [IsRoot.def, eval_cubicBifPoly] at hu0 ⊢
  linear_combination -hu0

private lemma exists_real_root_cubicBifPoly_in_Ico_det {t s d : ℝ} (hd0 : 0 ≤ d)
    (hsn : t + d - 1 < s) (hns : d * (t - d) + 1 < s) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ d ∧ (cubicBifPoly t s d).IsRoot r := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · exact ⟨0, le_rfl, le_rfl, by simp [IsRoot.def]⟩
  · let p := cubicBifPoly t s d
    have hp0 : p.eval 0 ≤ 0 := by rw [eval_cubicBifPoly]; linarith
    have hpd : 0 ≤ p.eval d := by
      rw [eval_cubicBifPoly_det]
      exact (mul_pos hd_pos (by linarith)).le
    obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc hd_pos.le p.continuous.continuousOn ⟨hp0, hpd⟩
    exact ⟨r, hr_mem.1, hr_mem.2, IsRoot.def.mpr hr0⟩

private lemma multiset_roots_cubicBifPoly_of_factor {t s d r : ℝ}
    (hr : (cubicBifPoly t s d).IsRoot r) {z₁ z₂ : ℂ}
    (hq : X ^ 2 + C ((r - t : ℝ) : ℂ) * X + C ((r ^ 2 - t * r + s : ℝ) : ℂ) =
      (X - C z₁) * (X - C z₂)) :
    ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).roots = {(r : ℂ), z₁, z₂} := by
  have hfac := cubicBifPoly_factor_of_isRoot hr
  have hmap : (cubicBifPoly t s d).map (algebraMap ℝ ℂ) =
      (X - C (r : ℂ)) * (X - C z₁) * (X - C z₂) := by
    rw [hfac]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
    rw [hq, mul_assoc]
  rw [hmap, Polynomial.roots_mul, Polynomial.roots_mul]
  · simp [Multiset.insert_eq_cons]
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)

private lemma exists_quad_complex_roots (b c : ℝ) :
    ∃ z₁ z₂ : ℂ,
      (X ^ 2 + C (b : ℂ) * X + C (c : ℂ)) = (X - C z₁) * (X - C z₂) ∧
      z₁ ^ 2 + (b : ℂ) * z₁ + (c : ℂ) = 0 ∧
      z₂ ^ 2 + (b : ℂ) * z₂ + (c : ℂ) = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (k := ℂ) ((b : ℂ) ^ 2 - 4 * (c : ℂ))
  let z₁ : ℂ := (-(b : ℂ) + w) / 2
  let z₂ : ℂ := (-(b : ℂ) - w) / 2
  have hsum : z₁ + z₂ = -(b : ℂ) := by dsimp [z₁, z₂]; ring
  have hprod : z₁ * z₂ = (c : ℂ) := by
    calc z₁ * z₂ = ((b : ℂ) ^ 2 - w * w) / 4 := by dsimp [z₁, z₂]; ring
      _ = (c : ℂ) := by rw [← hw]; ring
  have hfac : X ^ 2 + C (b : ℂ) * X + C (c : ℂ) = (X - C z₁) * (X - C z₂) := by
    have hs : C (b : ℂ) = -(C z₁ + C z₂) := by rw [← map_add, hsum, map_neg, neg_neg]
    have hp : C (c : ℂ) = C z₁ * C z₂ := by rw [← map_mul, hprod]
    rw [hs, hp]; ring
  exact ⟨z₁, z₂, hfac,
    by simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using congrArg (eval z₁) hfac,
    by simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using congrArg (eval z₂) hfac⟩

private lemma quad_eval_at_pm_one {t s d r x : ℝ} (hr : (cubicBifPoly t s d).IsRoot r) :
    (cubicBifPoly t s d).eval x = (x - r) * (x ^ 2 + (r - t) * x + (r ^ 2 - t * r + s)) := by
  have hev := congrArg (eval x) (cubicBifPoly_factor_of_isRoot hr)
  simpa only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C] using hev

private lemma abs_real_ofReal_gt_one {r : ℝ} (hr : 1 < |r|) : 1 < ‖(r : ℂ)‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using hr

private lemma abs_real_ofReal_lt_one {r : ℝ} (hr : |r| < 1) : ‖(r : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using hr

private lemma countP_three_roots_one_stable {a b c : ℂ} (ha : ‖a‖ < 1) (hb : 1 < ‖b‖)
    (hc : 1 < ‖c‖) :
    ({a, b, c} : Multiset ℂ).countP (fun z ↦ ‖z‖ < 1) = 1 ∧
    ({a, b, c} : Multiset ℂ).countP (fun z ↦ 1 < ‖z‖) = 2 ∧
    ∀ z ∈ ({a, b, c} : Multiset ℂ), ‖z‖ ≠ 1 := by
  have ha_ngt : ¬ (1 < ‖a‖) := not_lt_of_gt ha
  have hb_nlt : ¬ (‖b‖ < 1) := not_lt_of_gt hb
  have hc_nlt : ¬ (‖c‖ < 1) := not_lt_of_gt hc
  refine ⟨?_, ?_, ?_⟩
  · have hcc : ({c} : Multiset ℂ).countP (fun z ↦ ‖z‖ < 1) = 0 :=
      Multiset.countP_eq_zero.mpr fun z hz ↦ by
        rw [Multiset.mem_singleton.mp hz]; exact hc_nlt
    simp [Multiset.insert_eq_cons, ha, hb_nlt, hcc]
  · have hcc : ({c} : Multiset ℂ).countP (fun z ↦ 1 < ‖z‖) = 1 :=
      (Multiset.countP_eq_card.mpr fun z hz ↦ by
        rw [Multiset.mem_singleton.mp hz]; exact hc).trans (Multiset.card_singleton c)
    simp [Multiset.insert_eq_cons, ha_ngt, hb, hcc]
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro z (rfl | rfl | rfl)
    · exact ha.ne
    · exact hb.ne'
    · exact hc.ne'

private lemma countP_three_roots_two_stable {a b c : ℂ} (ha : 1 < ‖a‖) (hb : ‖b‖ < 1)
    (hc : ‖c‖ < 1) :
    ({a, b, c} : Multiset ℂ).countP (fun z ↦ ‖z‖ < 1) = 2 ∧
    ({a, b, c} : Multiset ℂ).countP (fun z ↦ 1 < ‖z‖) = 1 ∧
    ∀ z ∈ ({a, b, c} : Multiset ℂ), ‖z‖ ≠ 1 := by
  have ha_nlt : ¬ (‖a‖ < 1) := not_lt_of_gt ha
  have hb_ngt : ¬ (1 < ‖b‖) := not_lt_of_gt hb
  have hc_ngt : ¬ (1 < ‖c‖) := not_lt_of_gt hc
  refine ⟨?_, ?_, ?_⟩
  · have hcc : ({c} : Multiset ℂ).countP (fun z ↦ ‖z‖ < 1) = 1 :=
      (Multiset.countP_eq_card.mpr fun z hz ↦ by
        rw [Multiset.mem_singleton.mp hz]; exact hc).trans (Multiset.card_singleton c)
    simp [Multiset.insert_eq_cons, ha_nlt, hb, hcc]
  · have hcc : ({c} : Multiset ℂ).countP (fun z ↦ 1 < ‖z‖) = 0 :=
      Multiset.countP_eq_zero.mpr fun z hz ↦ by
        rw [Multiset.mem_singleton.mp hz]; exact hc_ngt
    simp [Multiset.insert_eq_cons, ha, hb_ngt, hcc]
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro z (rfl | rfl | rfl)
    · exact ha.ne'
    · exact hb.ne
    · exact hc.ne

private lemma region_two_stable_one_unstable {t s d r₁ : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hr_abs : 1 < |r₁|) (hroot : (cubicBifPoly t s d).IsRoot r₁)
    (h1 : 0 < 1 + (r₁ - t) + (r₁ ^ 2 - t * r₁ + s))
    (h2 : 0 < 1 - (r₁ - t) + (r₁ ^ 2 - t * r₁ + s)) :
    let roots := ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).roots
    roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 2 ∧
    roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 1 ∧ ∀ z ∈ roots, ‖z‖ ≠ 1 := by
  let b : ℝ := r₁ - t
  let c : ℝ := r₁ ^ 2 - t * r₁ + s
  obtain ⟨z₁, z₂, hq, hz₁, hz₂⟩ := exists_quad_complex_roots b c
  have hroots := multiset_roots_cubicBifPoly_of_factor hroot hq
  have hrC : r₁ * c = d := by
    have hrv : r₁ ^ 3 - t * r₁ ^ 2 + s * r₁ - d = 0 := by
      simpa [IsRoot.def, eval_cubicBifPoly] using hroot
    dsimp [c]; linear_combination hrv
  have hC_abs : |c| < 1 := by
    have habs_eq : |r₁| * |c| = d := by rw [← abs_mul, hrC, abs_of_nonneg hd0]
    have hmul_lt : |c| * |r₁| < 1 * |r₁| := by
      rw [mul_comm, habs_eq, one_mul]; exact hd1.trans hr_abs
    exact lt_of_mul_lt_mul_right hmul_lt (abs_nonneg r₁)
  have hz1_norm : ‖z₁‖ < 1 := (forall_norm_lt_one_of_quadratic_iff b c).mpr ⟨h1, h2, hC_abs⟩ z₁ hz₁
  have hz2_norm : ‖z₂‖ < 1 := (forall_norm_lt_one_of_quadratic_iff b c).mpr ⟨h1, h2, hC_abs⟩ z₂ hz₂
  have hr1_norm : 1 < ‖(r₁ : ℂ)‖ := abs_real_ofReal_gt_one hr_abs
  intro roots
  dsimp [roots]
  rw [hroots]
  exact countP_three_roots_two_stable hr1_norm hz1_norm hz2_norm

/-- **Five-region multiplier stability classification for `0 ≤ d < 1`**:
Outside the `SN`, `PD`, and `NS` bifurcation loci, the complex roots of `cubicBifPoly t s d`
(counted with multiplicity) have:
1. `(3 stable, 0 unstable)` inside the triangle
   `t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1`.
2. `(1 stable, 2 unstable)` above `NS`: `t + d - 1 < s ∧ -t - d - 1 < s ∧ d * (t - d) + 1 < s`.
3. `(1 stable, 2 unstable)` in the bottom quadrant `s < t + d - 1 ∧ s < -t - d - 1`.
4. `(2 stable, 1 unstable)` in the right quadrant `s < t + d - 1 ∧ -t - d - 1 < s`.
5. `(2 stable, 1 unstable)` in the left quadrant `t + d - 1 < s ∧ s < -t - d - 1`. -/
theorem cubicBifPoly_region_counts_of_nonneg_lt_one {t s d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    let roots := ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).roots
    (t + d - 1 < s ∧ -t - d - 1 < s ∧ s < d * (t - d) + 1 →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 3 ∧ roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 0) ∧
    (t + d - 1 < s ∧ -t - d - 1 < s ∧ d * (t - d) + 1 < s →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 1 ∧ roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 2 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (s < t + d - 1 ∧ s < -t - d - 1 →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 1 ∧ roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 2 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (s < t + d - 1 ∧ -t - d - 1 < s →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 2 ∧ roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 1 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) ∧
    (t + d - 1 < s ∧ s < -t - d - 1 →
      roots.countP (fun z : ℂ ↦ ‖z‖ < 1) = 2 ∧ roots.countP (fun z : ℂ ↦ 1 < ‖z‖) = 1 ∧
      ∀ z ∈ roots, ‖z‖ ≠ 1) := by
  intro roots
  have hd_abs : |d| < 1 := abs_lt.mpr ⟨by linarith, hd1⟩
  have hcard : roots.card = 3 := by
    have hP : ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    have hdeg : ((cubicBifPoly t s d).map (algebraMap ℝ ℂ)).natDegree = 3 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
        natDegree_cubicBifPoly]
    rw [← hdeg, hP.natDegree_eq_card_roots]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hsn, hpd, hns⟩
    have hall : ∀ z ∈ roots, ‖z‖ < 1 := by
      intro z hz
      have hrt := Polynomial.isRoot_of_mem_roots hz
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hrt
      change Polynomial.aeval z (cubicBifPoly t s d) = 0 at hrt
      rw [aeval_cubicBifPoly] at hrt
      exact (forall_norm_lt_one_of_cubicBifPoly_iff_triangle t s d).mpr
        ⟨hsn, hpd, hns, hd_abs⟩ z (by simpa using hrt)
    exact ⟨(Multiset.countP_eq_card.mpr fun z hz ↦ by simpa using hall z hz).trans hcard,
      Multiset.countP_eq_zero.mpr fun z hz ↦ by simp [(hall z hz).not_gt]⟩
  · rintro ⟨hsn, hpd, hns⟩
    obtain ⟨r, hr0, hrd, hroot⟩ := exists_real_root_cubicBifPoly_in_Ico_det hd0 hsn hns
    have hr_lt1 : r < 1 := hrd.trans_lt hd1
    let b : ℝ := r - t
    let c : ℝ := r ^ 2 - t * r + s
    obtain ⟨z₁, z₂, hq, hz₁, hz₂⟩ := exists_quad_complex_roots b c
    have hroots := multiset_roots_cubicBifPoly_of_factor hroot hq
    have h1 : 0 < 1 + b + c := by
      have hev := quad_eval_at_pm_one hroot (x := 1)
      rw [eval_cubicBifPoly] at hev
      nlinarith [show 0 < 1 - r by linarith]
    have h2 : 0 < 1 - b + c := by
      have hev := quad_eval_at_pm_one hroot (x := -1)
      rw [eval_cubicBifPoly] at hev
      nlinarith [show -1 - r < 0 by linarith]
    have hC_gt : 1 < c := by
      have hrC : r * c = d := by
        have hrv : r ^ 3 - t * r ^ 2 + s * r - d = 0 := by
          simpa [IsRoot.def, eval_cubicBifPoly] using hroot
        dsimp [c]; linear_combination hrv
      rcases eq_or_lt_of_le hd0 with rfl | hd_pos
      · have hr_eq : r = 0 := by linarith
        subst hr_eq; dsimp [c]; linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ by rw [← h0, zero_mul] at hrC; linarith
        have hr_lt_d : r < d := lt_of_le_of_ne hrd fun hrd_eq ↦ by
          have hpd_val : (cubicBifPoly t s d).eval d = 0 := hrd_eq ▸ hroot
          rw [eval_cubicBifPoly_det] at hpd_val
          rcases mul_eq_zero.mp hpd_val with h0 | h0 <;> linarith
        rw [show c = d / r by field_simp [hr_pos.ne']; linarith]
        exact (one_lt_div hr_pos).mpr hr_lt_d
    have hquad_gt : ∀ z : ℂ, z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 → 1 < ‖z‖ := by
      let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-b, -c], ![1, 0]]
      have htr : A2.trace = -b := by rw [Matrix.trace_fin_two]; simp [A2]
      have hdet : A2.det = c := by rw [Matrix.det_fin_two]; simp [A2]
      have hrep := Dynamics.twoD_isDiscreteRepelling_of_det_gt_one A2 (by rw [htr, hdet]; linarith)
        (by rw [htr, hdet]; linarith) (by rw [hdet]; exact hC_gt)
      intro z hz
      refine hrep z ((Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly A2 z).mpr ?_)
      have hchar : A2.charpoly = X ^ 2 + C b * X + C c := by
        apply Polynomial.funext; intro x
        rw [Matrix.eval_charpoly, Matrix.det_fin_two]; simp [A2]; ring
      rw [hchar]; simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using hz
    have hr_norm : ‖(r : ℂ)‖ < 1 := abs_real_ofReal_lt_one (abs_lt.mpr ⟨by linarith, hr_lt1⟩)
    dsimp [roots]
    rw [hroots]
    exact countP_three_roots_one_stable hr_norm (hquad_gt z₁ hz₁) (hquad_gt z₂ hz₂)
  · rintro ⟨hsn, hpd⟩
    obtain ⟨rp, hrp, hrootp⟩ := exists_real_root_cubicBifPoly_gt_one hsn
    obtain ⟨rm, hrm, hrootm⟩ := exists_real_root_cubicBifPoly_lt_neg_one hpd
    let p := cubicBifPoly t s d
    have hp1 : p.eval 1 < 0 := by rw [eval_cubicBifPoly]; linarith
    have hpm1 : 0 < p.eval (-1) := by rw [eval_cubicBifPoly]; linarith
    obtain ⟨r0, hr0_mem, hr0_val⟩ := intermediate_value_Icc'
      (by norm_num : (-1 : ℝ) ≤ 1) p.continuous.continuousOn ⟨hp1.le, hpm1.le⟩
    have hr0_gt : -1 < r0 := lt_of_le_of_ne hr0_mem.1 fun h ↦ by rw [← h] at hr0_val; linarith
    have hr0_lt : r0 < 1 := lt_of_le_of_ne hr0_mem.2 fun h ↦ by rw [h] at hr0_val; linarith
    let q : ℝ[X] := X ^ 2 + C (rp - t) * X + C (rp ^ 2 - t * rp + s)
    have hfac : p = (X - C rp) * q := cubicBifPoly_factor_of_isRoot hrootp
    have hq_root : ∀ x : ℝ, p.eval x = 0 → x ≠ rp → q.eval x = 0 := fun x hx hne ↦ by
      have hev := congrArg (eval x) hfac
      rw [hx, eval_mul, eval_sub, eval_X, eval_C] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hne)
    have hqm : q.eval rm = 0 := hq_root rm hrootm (by linarith)
    have hq0 : q.eval r0 = 0 := hq_root r0 hr0_val (by linarith)
    have hq_fac : q = (X - C rm) * (X - C r0) := by
      have hdiv : q = (X - C rm) * (X + C (rp - t + rm)) := by
        have h0 : rm ^ 2 + (rp - t) * rm + (rp ^ 2 - t * rp + s) = 0 := by
          simpa [q] using hqm
        have hs : rp ^ 2 - t * rp + s = -rm ^ 2 - (rp - t) * rm := by linear_combination h0
        rw [show q = X ^ 2 + C (rp - t) * X + C (-rm ^ 2 - (rp - t) * rm) by dsimp [q]; rw [hs]]
        simp only [map_add, map_sub, map_neg, map_mul, map_pow]; ring
      have hev0 := congrArg (eval r0) hdiv
      rw [hq0, eval_mul, eval_sub, eval_add, eval_X, eval_C, eval_C] at hev0
      have hlin : r0 + (rp - t + rm) = 0 := (mul_eq_zero.mp hev0.symm).resolve_left (by linarith)
      rw [hdiv, show rp - t + rm = -r0 by linear_combination hlin, map_neg,
        ← sub_eq_add_neg X (C r0)]
    have hroots : roots = {(r0 : ℂ), (rp : ℂ), (rm : ℂ)} := by
      have h1 := multiset_roots_cubicBifPoly_of_factor hrootp (by
        have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hq_fac
        simpa only [q, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Complex.coe_algebraMap] using hmap)
      dsimp [roots]
      rw [h1]
      ext z
      simp only [show ∀ x : ℂ, ({x} : Multiset ℂ) = x ::ₘ 0 from fun _ ↦ rfl,
        Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_zero]
      ring
    have hrp_norm : 1 < ‖(rp : ℂ)‖ :=
      abs_real_ofReal_gt_one (by rw [abs_of_pos (by linarith)]; exact hrp)
    have hrm_norm : 1 < ‖(rm : ℂ)‖ :=
      abs_real_ofReal_gt_one (by rw [abs_of_neg (by linarith)]; linarith)
    have hr0_norm : ‖(r0 : ℂ)‖ < 1 := abs_real_ofReal_lt_one (abs_lt.mpr ⟨hr0_gt, hr0_lt⟩)
    rw [hroots]
    exact countP_three_roots_one_stable hr0_norm hrp_norm hrm_norm
  · rintro ⟨hsn, hpd⟩
    obtain ⟨r₁, hr1, hroot1⟩ := exists_real_root_cubicBifPoly_gt_one hsn
    have h1 : 0 < 1 + (r₁ - t) + (r₁ ^ 2 - t * r₁ + s) := by
      have hev := quad_eval_at_pm_one hroot1 (x := 1)
      rw [eval_cubicBifPoly] at hev; nlinarith [show 1 - r₁ < 0 by linarith]
    have h2 : 0 < 1 - (r₁ - t) + (r₁ ^ 2 - t * r₁ + s) := by
      have hev := quad_eval_at_pm_one hroot1 (x := -1)
      rw [eval_cubicBifPoly] at hev; nlinarith [show -1 - r₁ < 0 by linarith]
    exact region_two_stable_one_unstable hd0 hd1 (by rw [abs_of_pos (by linarith)]; exact hr1)
      hroot1 h1 h2
  · rintro ⟨hsn, hpd⟩
    obtain ⟨r₁, hr1, hroot1⟩ := exists_real_root_cubicBifPoly_lt_neg_one hpd
    have h1 : 0 < 1 + (r₁ - t) + (r₁ ^ 2 - t * r₁ + s) := by
      have hev := quad_eval_at_pm_one hroot1 (x := 1)
      rw [eval_cubicBifPoly] at hev; nlinarith [show 0 < 1 - r₁ by linarith]
    have h2 : 0 < 1 - (r₁ - t) + (r₁ ^ 2 - t * r₁ + s) := by
      have hev := quad_eval_at_pm_one hroot1 (x := -1)
      rw [eval_cubicBifPoly] at hev; nlinarith [show 0 < -1 - r₁ by linarith]
    exact region_two_stable_one_unstable hd0 hd1 (by rw [abs_of_neg (by linarith)]; linarith)
      hroot1 h1 h2

end SchurTriangleAndRegions

end Polynomial

/-! ### Section 2: Matrix and Discrete-System Stability Criteria -/

namespace Matrix

/-- **Matrix `3 × 3` Schur stability triangle**: `M : Matrix (Fin 3) (Fin 3) ℝ` is Schur stable
iff `|M.det| < 1` and `(M.trace, M.principalMinorSum 2)` lies inside the open triangle bounded
by `SN`, `PD`, and `NS`. -/
theorem isSchurStable_fin_three_iff_triangle (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsSchurStable ↔
      M.trace + M.det - 1 < M.principalMinorSum 2 ∧
      -M.trace - M.det - 1 < M.principalMinorSum 2 ∧
      M.principalMinorSum 2 < M.det * (M.trace - M.det) + 1 ∧
      |M.det| < 1 := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff,
    charpoly_fin_three_eq_cubicBifPoly]
  simp_rw [Polynomial.aeval_cubicBifPoly, Complex.coe_algebraMap]
  exact Polynomial.forall_norm_lt_one_of_cubicBifPoly_iff_triangle
    M.trace (M.principalMinorSum 2) M.det

end Matrix

namespace Dynamics

/-- **`3 × 3` discrete-time attracting criterion**: `Matrix.toLin' M` on `Fin 3 → ℝ` is
discrete-time attracting iff `|M.det| < 1` and `(M.trace, M.principalMinorSum 2)` lies in the
open `SN`–`PD`–`NS` stability triangle. -/
theorem isDiscreteAttracting_fin_three_iff_triangle (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsDiscreteAttracting (Matrix.toLin' M) ↔
      M.trace + M.det - 1 < M.principalMinorSum 2 ∧
      -M.trace - M.det - 1 < M.principalMinorSum 2 ∧
      M.principalMinorSum 2 < M.det * (M.trace - M.det) + 1 ∧
      |M.det| < 1 :=
  (isDiscreteAttracting_toLin'_iff_isSchurStable M).trans M.isSchurStable_fin_three_iff_triangle

/-- Nonlinear fixed-point `3 × 3` stability triangle criterion: a fixed point `p` of
`F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` with Fréchet derivative `Matrix.toLin' J` is discrete-time
attracting (hence locally asymptotically stable) whenever `J` satisfies the three triangle
inequalities and `|J.det| < 1`. -/
theorem isDiscreteAttractingPt_fin_three_of_hasFDerivAt_triangle
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hfp : Function.IsFixedPt F p)
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap p)
    (hsn : J.trace + J.det - 1 < J.principalMinorSum 2)
    (hpd : -J.trace - J.det - 1 < J.principalMinorSum 2)
    (hns : J.principalMinorSum 2 < J.det * (J.trace - J.det) + 1) (hdet : |J.det| < 1) :
    IsDiscreteAttractingPt F p ∧ IsDiscreteLocallyAsymptoticallyStable F p := by
  have hat : IsDiscreteAttractingPt F p := ⟨hfp, hf.differentiableAt, by
    rw [hf.fderiv]
    exact (isDiscreteAttracting_fin_three_iff_triangle J).mpr ⟨hsn, hpd, hns, hdet⟩⟩
  exact ⟨hat, hat.isDiscreteLocallyAsymptoticallyStable⟩

private lemma isDiscreteSaddle_of_root_counts {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hc1 : 0 < ((Polynomial.cubicBifPoly M.trace (M.principalMinorSum 2) M.det).map
      (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ ‖z‖ < 1))
    (hc2 : 0 < ((Polynomial.cubicBifPoly M.trace (M.principalMinorSum 2) M.det).map
      (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ 1 < ‖z‖))
    (hnh : ∀ z ∈ ((Polynomial.cubicBifPoly M.trace (M.principalMinorSum 2) M.det).map
      (algebraMap ℝ ℂ)).roots, ‖z‖ ≠ 1) :
    IsDiscreteSaddle (Matrix.toLin' M) := by
  have hp_ne : (M.charpoly.map (algebraMap ℝ ℂ)) ≠ 0 :=
    (M.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hmem : ∀ z : ℂ, z ∈ complexifiedSpectrum (Matrix.toLin' M) ↔
      z ∈ ((Polynomial.cubicBifPoly M.trace (M.principalMinorSum 2) M.det).map
        (algebraMap ℝ ℂ)).roots := fun z ↦ by
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
      ← Matrix.charpoly_fin_three_eq_cubicBifPoly, Polynomial.mem_roots hp_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  obtain ⟨z, hz_mem, hz_lt⟩ := Multiset.countP_pos.mp hc1
  obtain ⟨w, hw_mem, hw_gt⟩ := Multiset.countP_pos.mp hc2
  exact ⟨fun u hu ↦ hnh u ((hmem u).mp hu), ⟨z, (hmem z).mpr hz_mem, by simpa using hz_lt⟩,
    ⟨w, (hmem w).mpr hw_mem, by simpa using hw_gt⟩⟩

/-- **Saddle regions in the `(t, s)`-plane for `0 ≤ M.det < 1`**: in all four open saddle regions
outside the stability triangle (above `NS`, bottom quadrant, right quadrant, left quadrant),
`Matrix.toLin' M` is a discrete-time saddle. -/
theorem isDiscreteSaddle_fin_three_of_regions (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hd0 : 0 ≤ M.det) (hd1 : M.det < 1)
    (hreg :
      (M.trace + M.det - 1 < M.principalMinorSum 2 ∧
        -M.trace - M.det - 1 < M.principalMinorSum 2 ∧
        M.det * (M.trace - M.det) + 1 < M.principalMinorSum 2) ∨
      (M.principalMinorSum 2 < M.trace + M.det - 1 ∧
        M.principalMinorSum 2 < -M.trace - M.det - 1) ∨
      (M.principalMinorSum 2 < M.trace + M.det - 1 ∧
        -M.trace - M.det - 1 < M.principalMinorSum 2) ∨
      (M.trace + M.det - 1 < M.principalMinorSum 2 ∧
        M.principalMinorSum 2 < -M.trace - M.det - 1)) :
    IsDiscreteSaddle (Matrix.toLin' M) := by
  have hcls := Polynomial.cubicBifPoly_region_counts_of_nonneg_lt_one (t := M.trace)
    (s := M.principalMinorSum 2) hd0 hd1
  rcases hreg with h | h | h | h
  · obtain ⟨hc1, hc2, hnh⟩ := hcls.2.1 h
    exact isDiscreteSaddle_of_root_counts (by omega) (by omega) hnh
  · obtain ⟨hc1, hc2, hnh⟩ := hcls.2.2.1 h
    exact isDiscreteSaddle_of_root_counts (by omega) (by omega) hnh
  · obtain ⟨hc1, hc2, hnh⟩ := hcls.2.2.2.1 h
    exact isDiscreteSaddle_of_root_counts (by omega) (by omega) hnh
  · obtain ⟨hc1, hc2, hnh⟩ := hcls.2.2.2.2 h
    exact isDiscreteSaddle_of_root_counts (by omega) (by omega) hnh

end Dynamics

end
