module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Uniform Convexity of Squared Norms on Closed Balls

This module establishes the general midpoint-to-segment uniform convexity transfer for convex real
functions and proves Zălinescu's quantitative uniform convexity theorem for the squared norm
`x ↦ ‖x‖ ^ 2` on centered closed balls of a uniformly convex real seminormed space.

## Main declarations

- `ConvexOn.uniformlyConvex_of_midpoint`, `ConvexOn.uniformConvexOn_of_midpoint`:
  midpoint-to-segment uniform convexity transfer for convex functions.
- `NormedSpace.ballModulus`, `NormedSpace.ballModulus_def`, `NormedSpace.ballModulus_zero`,
  `NormedSpace.ballModulus_nonneg`, `NormedSpace.ballModulus_pos`,
  `NormedSpace.strictMonoOn_ballModulus`, `NormedSpace.ballModulus_zero_radius`: explicit
  closed-ball quadratic modulus `32⁻¹ * (TauCeti.modulusOfConvexity E (min 2 (t / R))) ^ 2 * t ^ 2`
  and its monotonicity and positivity API.
- `NormedSpace.convexOn_norm_sq`: convexity of `x ↦ ‖x‖ ^ 2` on any convex subset.
- `UniformConvexSpace.norm_sq_midpoint_le_closedBall`,
  `UniformConvexSpace.norm_sq_uniformConvex_closedBall`,
  `UniformConvexSpace.uniformConvexOn_norm_sq_closedBall`,
  `UniformConvexSpace.strictConvexOn_norm_sq_closedBall`,
  `UniformConvexSpace.exists_strictMono_norm_sq_le_closedBall`: Zălinescu's quadratic uniform
  convexity on `Metric.closedBall (0 : E) R` and its existential strictly monotone modulus form.
- `NormedSpace.ballModulus_real_pos`, `NormedSpace.ballModulus_euclideanFinTwo_ortho_pos`,
  `UniformConvexSpace.norm_sq_uniformConvex_closedBall_euclideanFinTwo_witness`,
  `NormedSpace.not_exists_strictMono_norm_sq_le_closedBall_piFinTwo`,
  `NormedSpace.not_uniformConvexSpace_piFinTwo`: concrete positive witnesses on `ℝ` and
  `EuclideanSpace ℝ (Fin 2)` together with the `Fin 2 → ℝ` ($\ell^\infty_2$) sharpness
  counterexample.

## References

* R. I. Bot, C. Zalinescu, *On a variant of Schu's lemma*, arXiv:2406.16378 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace ConvexOn

/-- **Midpoint-to-segment uniform convexity transfer.** If `f : E → ℝ` is convex on `s` and
satisfies the midpoint deficit bound
`f ((2⁻¹ : ℝ) • (x + y)) ≤ (f x + f y) / 2 - 4⁻¹ * φ ‖x - y‖` with `0 ≤ φ ‖x - y‖` for all
`x, y ∈ s`, then for every `lam ∈ [0, 1]`,
`f (lam • x + (1 - lam) • y) ≤ lam * f x + (1 - lam) * f y - lam * (1 - lam) * (φ ‖x - y‖ / 2)`. -/
theorem uniformlyConvex_of_midpoint {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) {φ : ℝ → ℝ}
    (hmid : ∀ x ∈ s, ∀ y ∈ s, f ((2⁻¹ : ℝ) • (x + y)) ≤ (f x + f y) / 2 - 4⁻¹ * φ ‖x - y‖)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ φ ‖x - y‖) {x y : E} (hx : x ∈ s) (hy : y ∈ s) {lam : ℝ}
    (hlam : lam ∈ Icc (0 : ℝ) 1) :
    f (lam • x + (1 - lam) • y) ≤
      lam * f x + (1 - lam) * f y - lam * (1 - lam) * (φ ‖x - y‖ / 2) := by
  wlog hhalf : lam ≤ (2⁻¹ : ℝ) generalizing x y lam
  · have hlam' : 1 - lam ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hlam.2, sub_le_self _ hlam.1⟩
    have hhalf' : 1 - lam ≤ (2⁻¹ : ℝ) := by linarith
    have hswap := this hy hx hlam' hhalf'
    have hpt : (1 - lam) • y + (1 - (1 - lam)) • x = lam • x + (1 - lam) • y := by
      rw [sub_sub_cancel, add_comm]
    rw [hpt, norm_sub_rev] at hswap
    linarith
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : lam ≤ 1 := hlam.2
  have hm_mem : (2⁻¹ : ℝ) • (x + y) ∈ s := by
    rw [smul_add]
    exact hf.1 hx hy (by positivity) (by positivity) (by norm_num)
  have hpt : (1 - 2 * lam) • y + (2 * lam) • ((2⁻¹ : ℝ) • (x + y)) =
      lam • x + (1 - lam) • y := by
    rw [smul_smul, show (2 * lam) * (2⁻¹ : ℝ) = lam by ring, smul_add]
    module
  have hconv : f (lam • x + (1 - lam) • y) ≤
      (1 - 2 * lam) * f y + (2 * lam) * f ((2⁻¹ : ℝ) • (x + y)) := by
    rw [← hpt]
    exact hf.2 hy hm_mem (by linarith) (by linarith) (by ring)
  have hm := hmid x hx y hy
  have hφ_nonneg : 0 ≤ φ ‖x - y‖ := hφ x hx y hy
  have hmul : (2 * lam) * f ((2⁻¹ : ℝ) • (x + y)) ≤
      (2 * lam) * ((f x + f y) / 2 - 4⁻¹ * φ ‖x - y‖) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have hquad : lam * (1 - lam) * (φ ‖x - y‖ / 2) ≤ lam * 1 * (φ ‖x - y‖ / 2) := by
    gcongr
    linarith
  linarith

/-- Package `ConvexOn.uniformlyConvex_of_midpoint` as Mathlib's `UniformConvexOn` predicate with
half the midpoint modulus. -/
theorem uniformConvexOn_of_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) {φ : ℝ → ℝ}
    (hmid : ∀ x ∈ s, ∀ y ∈ s, f ((2⁻¹ : ℝ) • (x + y)) ≤ (f x + f y) / 2 - 4⁻¹ * φ ‖x - y‖)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ φ ‖x - y‖) :
    UniformConvexOn s (fun t ↦ φ t / 2) f := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simpa only [smul_eq_mul] using
    hf.uniformlyConvex_of_midpoint hmid hφ hx hy ⟨ha, sub_nonneg.1 hb⟩

end ConvexOn

namespace NormedSpace

section BallModulus

variable (E : Type*) [SeminormedAddCommGroup E]

/-- Explicit closed-ball quadratic modulus of convexity associated with radius `R` and separation
`t`, defined by `32⁻¹ * (TauCeti.modulusOfConvexity E (min 2 (t / R))) ^ 2 * t ^ 2`. -/
noncomputable def ballModulus (R t : ℝ) : ℝ :=
  32⁻¹ * (TauCeti.modulusOfConvexity E (min 2 (t / R))) ^ 2 * t ^ 2

/-- Definitional unfolding of `NormedSpace.ballModulus`. -/
theorem ballModulus_def (R t : ℝ) :
    ballModulus E R t = 32⁻¹ * (TauCeti.modulusOfConvexity E (min 2 (t / R))) ^ 2 * t ^ 2 := by
  rw [ballModulus]

/-- At separation zero, `ballModulus` vanishes. -/
@[simp, grind =]
theorem ballModulus_zero (R : ℝ) : ballModulus E R 0 = 0 := by
  simp [ballModulus]

/-- `ballModulus` is always nonnegative. -/
theorem ballModulus_nonneg (R t : ℝ) : 0 ≤ ballModulus E R t := by
  rw [ballModulus_def]
  positivity

/-- For `R = 0`, `ballModulus` vanishes identically in any space with a nonzero seminorm. -/
theorem ballModulus_zero_radius [NormedSpace ℝ E] [NontrivialTopology E] (t : ℝ) :
    ballModulus E 0 t = 0 := by
  simp [ballModulus_def, TauCeti.modulusOfConvexity_zero]

section UniformConvex

variable [NormedSpace ℝ E] [UniformConvexSpace E]

/-- In a uniformly convex real seminormed space, `ballModulus E R t` is strictly positive for every
`R > 0` and `t > 0`. -/
theorem ballModulus_pos {R t : ℝ} (hR : 0 < R) (ht : 0 < t) : 0 < ballModulus E R t := by
  rw [ballModulus_def]
  have hmin : 0 < min 2 (t / R) := lt_min zero_lt_two (div_pos ht hR)
  have hδ : 0 < TauCeti.modulusOfConvexity E (min 2 (t / R)) :=
    TauCeti.modulusOfConvexity_pos E hmin
  positivity

/-- For `R > 0` in a uniformly convex real seminormed space, `ballModulus E R` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_ballModulus {R : ℝ} (hR : 0 < R) :
    StrictMonoOn (ballModulus E R) (Ici 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hs0
  · rw [ballModulus_zero]
    exact ballModulus_pos E hR hst
  · rw [ballModulus_def, ballModulus_def]
    have hδs : 0 < TauCeti.modulusOfConvexity E (min 2 (s / R)) :=
      TauCeti.modulusOfConvexity_pos E (lt_min zero_lt_two (div_pos hs0 hR))
    have hδ_le : TauCeti.modulusOfConvexity E (min 2 (s / R)) ≤
        TauCeti.modulusOfConvexity E (min 2 (t / R)) :=
      TauCeti.monotone_modulusOfConvexity E
        (min_le_min le_rfl (div_le_div_of_nonneg_right hst.le hR.le))
    have hsq_lt : s ^ 2 < t ^ 2 := by nlinarith
    have hδsq_le : TauCeti.modulusOfConvexity E (min 2 (s / R)) ^ 2 ≤
        TauCeti.modulusOfConvexity E (min 2 (t / R)) ^ 2 := by nlinarith
    have hδsq_pos : 0 < TauCeti.modulusOfConvexity E (min 2 (s / R)) ^ 2 := sq_pos_of_pos hδs
    calc
      32⁻¹ * TauCeti.modulusOfConvexity E (min 2 (s / R)) ^ 2 * s ^ 2
          < 32⁻¹ * TauCeti.modulusOfConvexity E (min 2 (s / R)) ^ 2 * t ^ 2 := by
            gcongr
      _ ≤ 32⁻¹ * TauCeti.modulusOfConvexity E (min 2 (t / R)) ^ 2 * t ^ 2 := by
            gcongr

end UniformConvex

end BallModulus

/-- The squared norm `x ↦ ‖x‖ ^ 2` is convex on any convex subset of a real seminormed space. -/
theorem convexOn_norm_sq (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  have hquad : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  simpa only [smul_eq_mul] using hsq.trans hquad

end NormedSpace

namespace UniformConvexSpace

open NormedSpace

private lemma norm_sq_midpoint_le_closedBall_aux {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) {x y : E}
    (hx : ‖x‖ ≤ R) (hyx : ‖y‖ ≤ ‖x‖) :
    ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - 2⁻¹ * ballModulus E R ‖x - y‖ := by
  set t := ‖x - y‖
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with ht0 | ht
  · have ht_zero : t = 0 := ht0.symm
    rw [ht_zero, ballModulus_zero, mul_zero, sub_zero]
    have hconv := (convexOn_norm_sq E convex_univ).2 (mem_univ x) (mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    rw [← smul_add] at hconv
    simpa only [smul_eq_mul] using hconv.trans_eq (by ring)
  · have hx_ge : t / 2 ≤ ‖x‖ := by
      have htri : t ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      linarith
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos ht) hx_ge
    have ht_le : t / R ≤ 2 := by
      rw [div_le_iff₀ hR]
      linarith
    have hmin : min 2 (t / R) = t / R := min_eq_right ht_le
    set δ := TauCeti.modulusOfConvexity E (min 2 (t / R))
    have hδ_pos : 0 < δ :=
      TauCeti.modulusOfConvexity_pos E (lt_min zero_lt_two (div_pos ht hR))
    have hδ_le : δ ≤ 1 := TauCeti.modulusOfConvexity_le_one E (min 2 (t / R))
    have hmod_eq : 2⁻¹ * ballModulus E R t = 64⁻¹ * δ ^ 2 * t ^ 2 := by
      rw [ballModulus_def]
      ring
    rw [hmod_eq]
    by_cases hgap : 2⁻¹ * δ * ‖x‖ ≤ ‖x‖ - ‖y‖
    · have hmid_norm : ‖(2⁻¹ : ℝ) • (x + y)‖ ≤ (‖x‖ + ‖y‖) / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le x y]
      have hmid_sq : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤ ((‖x‖ + ‖y‖) / 2) ^ 2 := by
        nlinarith [norm_nonneg ((2⁻¹ : ℝ) • (x + y))]
      have hdiff_id : (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ((‖x‖ + ‖y‖) / 2) ^ 2 =
          (‖x‖ - ‖y‖) ^ 2 / 4 := by ring
      have hgap_sq : (2⁻¹ * δ * ‖x‖) ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) hδ_pos.le) hx_pos.le]
      have hnorm_sq : (t / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      nlinarith
    · push Not at hgap
      have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hv : ‖‖x‖⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_le_iff₀ hx_pos,
          mul_one]
        exact hyx
      have huv : min 2 (t / R) ≤ ‖‖x‖⁻¹ • x - ‖x‖⁻¹ • y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le),
          le_inv_mul_iff₀ hx_pos, hmin]
        calc
          ‖x‖ * (t / R) ≤ R * (t / R) := by gcongr
          _ = t := mul_div_cancel₀ t hR.ne'
      have huc := TauCeti.modulusOfConvexity_le E hu hv huv
      have hadd_bound : ‖(2⁻¹ : ℝ) • (x + y)‖ ≤ (1 - δ) * ‖x‖ := by
        have hsum_half : ‖‖x‖⁻¹ • x + ‖x‖⁻¹ • y‖ / 2 ≤ 1 - δ := by linarith
        have hmul : ‖x‖ * (‖‖x‖⁻¹ • (x + y)‖ / 2) ≤ ‖x‖ * (1 - δ) := by
          rw [smul_add]
          exact mul_le_mul_of_nonneg_left hsum_half hx_pos.le
        have hnorm_eq : ‖x‖ * (‖‖x‖⁻¹ • (x + y)‖ / 2) = ‖(2⁻¹ : ℝ) • (x + y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hcalc : ‖x‖ * (‖x‖⁻¹ * ‖x + y‖ / 2) = 2⁻¹ * ‖x + y‖ := by
            field_simp [hx_pos.ne']
          exact hcalc
        linarith
      have hmid_sq : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤ ((1 - δ) * ‖x‖) ^ 2 := by
        nlinarith [norm_nonneg ((2⁻¹ : ℝ) • (x + y)), mul_nonneg (sub_nonneg.2 hδ_le) hx_pos.le]
      have hy_lower : (1 - 2⁻¹ * δ) * ‖x‖ ≤ ‖y‖ := by linarith
      have hy_sq : ((1 - 2⁻¹ * δ) * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2⁻¹ * δ) hx_pos.le]
      have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
      have hnorm_sq : (t / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      have hx_diff : (1 + (1 - 2⁻¹ * δ) ^ 2) / 2 - (1 - δ) ^ 2 =
          3 / 2 * δ - 7 / 8 * δ ^ 2 := by ring
      have hcoef : 5 / 8 * δ ^ 2 ≤ 3 / 2 * δ - 7 / 8 * δ ^ 2 := by linarith
      have hquad_step : 5 / 8 * δ ^ 2 * ‖x‖ ^ 2 ≤
          ((1 + (1 - 2⁻¹ * δ) ^ 2) / 2 - (1 - δ) ^ 2) * ‖x‖ ^ 2 := by
        rw [hx_diff]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      have hfinal_step : 64⁻¹ * δ ^ 2 * t ^ 2 ≤ 5 / 8 * δ ^ 2 * ‖x‖ ^ 2 := by
        nlinarith [sq_nonneg δ]
      nlinarith

/-- Midpoint quadratic uniform convexity estimate for `x ↦ ‖x‖ ^ 2` on `Metric.closedBall (0 : E) R`
in a uniformly convex real seminormed space. -/
theorem norm_sq_midpoint_le_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - 4⁻¹ * (2 * ballModulus E R ‖x - y‖) := by
  have hgoal : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - 2⁻¹ * ballModulus E R ‖x - y‖ := by
    rcases le_total ‖y‖ ‖x‖ with h | h
    · exact norm_sq_midpoint_le_closedBall_aux hR hx h
    · have hswap := norm_sq_midpoint_le_closedBall_aux hR hy h
      rwa [add_comm y x, norm_sub_rev y x, add_comm (‖y‖ ^ 2) (‖x‖ ^ 2)] at hswap
  linarith

/-- **Zălinescu's Theorem (2002, Theorem 4.1(ii)) for `‖·‖ ^ 2` on closed balls.** In any
uniformly convex real seminormed space `E`, for every `R > 0`, `x, y ∈ closedBall (0 : E) R`, and
`lam ∈ [0, 1]`,
`‖lam • x + (1 - lam) • y‖ ^ 2 ≤ lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 -
  lam * (1 - lam) * ballModulus E R ‖x - y‖`. -/
theorem norm_sq_uniformConvex_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ‖lam • x + (1 - lam) • y‖ ^ 2 ≤
      lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 -
        lam * (1 - lam) * ballModulus E R ‖x - y‖ := by
  have hconv := convexOn_norm_sq E (convex_closedBall (0 : E) R)
  have hx' : x ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.2 hx
  have hy' : y ∈ closedBall (0 : E) R := mem_closedBall_zero_iff.2 hy
  have hmid : ∀ u ∈ closedBall (0 : E) R, ∀ v ∈ closedBall (0 : E) R,
      ‖(2⁻¹ : ℝ) • (u + v)‖ ^ 2 ≤
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - 4⁻¹ * (2 * ballModulus E R ‖u - v‖) :=
    fun u hu v hv ↦
      norm_sq_midpoint_le_closedBall hR (mem_closedBall_zero_iff.1 hu)
        (mem_closedBall_zero_iff.1 hv)
  have hφ : ∀ u ∈ closedBall (0 : E) R, ∀ v ∈ closedBall (0 : E) R,
      0 ≤ 2 * ballModulus E R ‖u - v‖ :=
    fun _ _ _ _ ↦ mul_nonneg zero_le_two (ballModulus_nonneg E R _)
  have huc := hconv.uniformlyConvex_of_midpoint (φ := fun t ↦ 2 * ballModulus E R t)
    hmid hφ hx' hy' hlam
  rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at huc

/-- Connection of Zălinescu's closed-ball quadratic inequality to Mathlib's `UniformConvexOn`:
for `R > 0` in a uniformly convex real normed space, `x ↦ ‖x‖ ^ 2` is uniformly convex on
`Metric.closedBall (0 : E) R` with modulus `NormedSpace.ballModulus E R`. -/
theorem uniformConvexOn_norm_sq_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) :
    UniformConvexOn (closedBall (0 : E) R) (ballModulus E R) (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_closedBall (0 : E) R, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simpa only [smul_eq_mul] using
    norm_sq_uniformConvex_closedBall hR (mem_closedBall_zero_iff.1 hx)
      (mem_closedBall_zero_iff.1 hy) ⟨ha, sub_nonneg.1 hb⟩

/-- In a uniformly convex real normed space, `x ↦ ‖x‖ ^ 2` is strictly convex on every centered
closed ball `Metric.closedBall (0 : E) R` (`R > 0`). -/
theorem strictConvexOn_norm_sq_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) :
    StrictConvexOn ℝ (closedBall (0 : E) R) (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_closedBall (0 : E) R, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have huc := norm_sq_uniformConvex_closedBall hR (mem_closedBall_zero_iff.1 hx)
    (mem_closedBall_zero_iff.1 hy) ⟨ha.le, sub_nonneg.1 hb.le⟩
  have hmod : 0 < ballModulus E R ‖x - y‖ :=
    ballModulus_pos E hR (norm_sub_pos_iff.2 hxy)
  have hpen : 0 < a * (1 - a) * ballModulus E R ‖x - y‖ := by positivity
  simpa only [smul_eq_mul] using huc.trans_lt (sub_lt_self _ hpen)

/-- Existential strictly monotone modulus form of Zălinescu's Theorem 4.1(ii): for `R > 0` in
a uniformly convex real seminormed space, there exists `ρ : ℝ → ℝ` strictly increasing on `[0, ∞)`
with `ρ 0 = 0` satisfying the closed-ball quadratic uniform convexity inequality. -/
theorem exists_strictMono_norm_sq_le_closedBall (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ∀ lam ∈ Icc (0 : ℝ) 1,
        ‖lam • x + (1 - lam) • y‖ ^ 2 ≤
          lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ρ ‖x - y‖ :=
  ⟨ballModulus E R, strictMonoOn_ballModulus E hR, ballModulus_zero E R,
    fun _ _ hx hy _ hlam ↦ norm_sq_uniformConvex_closedBall hR hx hy hlam⟩

end UniformConvexSpace

/-! ### Witnesses and Sharpness Counterexample -/

namespace NormedSpace

/-- On `ℝ`, the closed-ball modulus `ballModulus ℝ 1 1` is strictly positive. -/
theorem ballModulus_real_pos : 0 < ballModulus ℝ 1 1 :=
  ballModulus_pos ℝ zero_lt_one zero_lt_one

/-- On `EuclideanSpace ℝ (Fin 2)`, the closed-ball modulus at orthogonal unit vectors
`!₂[1, 0]` and `!₂[0, 1]` is strictly positive. -/
theorem ballModulus_euclideanFinTwo_ortho_pos :
    0 < ballModulus (EuclideanSpace ℝ (Fin 2)) 1 ‖!₂[(1 : ℝ), 0] - !₂[(0 : ℝ), 1]‖ := by
  refine ballModulus_pos (EuclideanSpace ℝ (Fin 2)) zero_lt_one (norm_sub_pos_iff.2 ?_)
  intro h
  have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = !₂[(0 : ℝ), 1] 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  norm_num at h0

/-- On `Fin 2 → ℝ` (the $\ell^\infty_2$ supremum plane), no function `ρ : ℝ → ℝ` strictly increasing
on `[0, ∞)` with `ρ 0 = 0` can satisfy Zălinescu's closed-unit-ball quadratic inequality. -/
theorem not_exists_strictMono_norm_sq_le_closedBall_piFinTwo :
    ¬ ∃ ρ : ℝ → ℝ, StrictMonoOn ρ (Ici 0) ∧ ρ 0 = 0 ∧
      ∀ x y : Fin 2 → ℝ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ lam ∈ Icc (0 : ℝ) 1,
        ‖lam • x + (1 - lam) • y‖ ^ 2 ≤
          lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ρ ‖x - y‖ := by
  rintro ⟨ρ, hmono, h0, hineq⟩
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1, -1]
  have hx : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [x]
  have hy : ‖y‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp [y]
  have hmid : (2⁻¹ : ℝ) • x + (1 - (2⁻¹ : ℝ)) • y = ![1, 0] := by
    ext i
    fin_cases i <;> norm_num [x, y]
  have hmid_norm : ‖(2⁻¹ : ℝ) • x + (1 - (2⁻¹ : ℝ)) • y‖ = 1 := by
    rw [hmid]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hsub_eq : x - y = ![0, 2] := by
    ext i
    fin_cases i <;> norm_num [x, y]
  have hsub_norm : ‖x - y‖ = 2 := by
    rw [hsub_eq]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_two]
      intro i
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![0, 2] : Fin 2 → ℝ) 1
  have hbound := hineq x y hx hy (2⁻¹ : ℝ) ⟨by norm_num, by norm_num⟩
  rw [hmid_norm, hsub_norm] at hbound
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hρ_nonpos : ρ 2 ≤ 0 := by nlinarith
  have hρ_pos : 0 < ρ 2 := by
    rw [← h0]
    exact hmono (by simp : (0 : ℝ) ∈ Ici 0) (by simp : (2 : ℝ) ∈ Ici 0) zero_lt_two
  linarith

/-- As a consequence of Zălinescu's Theorem 4.1(ii), the supremum plane `Fin 2 → ℝ` is not
uniformly convex. -/
theorem not_uniformConvexSpace_piFinTwo : ¬ UniformConvexSpace (Fin 2 → ℝ) := fun _ ↦
  not_exists_strictMono_norm_sq_le_closedBall_piFinTwo
    (UniformConvexSpace.exists_strictMono_norm_sq_le_closedBall (Fin 2 → ℝ) zero_lt_one)

end NormedSpace

namespace UniformConvexSpace

/-- Positive non-collinear witness for `norm_sq_uniformConvex_closedBall` on
`EuclideanSpace ℝ (Fin 2)` at orthogonal unit vectors `!₂[1, 0]` and `!₂[0, 1]`. -/
theorem norm_sq_uniformConvex_closedBall_euclideanFinTwo_witness :
    ‖(2⁻¹ : ℝ) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 - (2⁻¹ : ℝ)) • !₂[(0 : ℝ), 1]‖ ^ 2 ≤
      (2⁻¹ : ℝ) * ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
        (1 - (2⁻¹ : ℝ)) * ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
        (2⁻¹ : ℝ) * (1 - (2⁻¹ : ℝ)) *
          NormedSpace.ballModulus (EuclideanSpace ℝ (Fin 2)) 1
            ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(0 : ℝ), 1]‖ := by
  have hx : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hy : ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  exact norm_sq_uniformConvex_closedBall zero_lt_one hx hy ⟨by norm_num, by norm_num⟩

/-- Positive witness for `uniformConvexOn_norm_sq_closedBall` on `ℝ`. -/
theorem uniformConvexOn_norm_sq_closedBall_real {R : ℝ} (hR : 0 < R) :
    UniformConvexOn (closedBall (0 : ℝ) R) (NormedSpace.ballModulus ℝ R)
      (fun x : ℝ ↦ ‖x‖ ^ 2) :=
  uniformConvexOn_norm_sq_closedBall hR

end UniformConvexSpace
