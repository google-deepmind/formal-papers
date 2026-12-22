/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MetricMeasure.MaximalFunction
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Doubling Arc Measures and Layer-Cake Poisson-by-Maximal Bounds on `Circle`

Global doubling property of normalized Haar measure `circleLebesgueMeasure` on `Circle` and on
closed subarcs $G = \{\xi \in \mathbb{T} : \mathrm{dist}(\xi, \zeta) \le R\}$ ($0 < R \le 1$)
with weak-type $(1, 1)$ maximal bounds, together with the layer-cake Poisson-by-maximal estimate
on $G$.

## Main declarations

* `MeasureTheory.isDoublingMeasureWith_four_circleLebesgueMeasure`: `circleLebesgueMeasure` on
  `Circle` is globally doubling with constant `4`.
* `MeasureTheory.circleArcMeasure`, `MeasureTheory.circleArcMeasure_def`,
  `MeasureTheory.isProbabilityMeasure_circleArcMeasure`,
  `MeasureTheory.isFiniteMeasure_circleArcMeasure`,
  `MeasureTheory.isDoublingMeasureWith_circleArcMeasure`,
  `MeasureTheory.mul_measure_lt_maximalFunction_circleArcMeasure_le`: normalized probability measure
  on a closed arc $G = \{\xi \in \mathbb{T} : \mathrm{dist}(\xi, \zeta) \le R\}$ ($0 < R \le 1$),
  universal doubling constant `64`, and weak-type $(1, 1)$ maximal inequality on $G$.
* `MeasureTheory.ofReal_setIntegral_mul_poissonKernel_le_maximalFunction_circleArcMeasure`,
  `MeasureTheory.setIntegral_mul_poissonKernel_le_toReal_maximalFunction_circleArcMeasure`, and
  `MeasureTheory.ae_forall_setIntegral_mul_poissonKernel_le_toReal_maximalFunction_circleArcMeasure`
  give the layer-cake Poisson-by-maximal estimate on $G$ (both unconditionally in
  $\mathbb{R}_{\ge 0}^\infty$ and almost everywhere in $\mathbb{R}$).

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal NNReal

namespace MeasureTheory

section CircleAndArcDoubling

private lemma dist_circle_eq_norm (x y : Circle) :
    dist x y = ‖(x : ℂ) - (y : ℂ)‖ :=
  Complex.dist_eq (x : ℂ) (y : ℂ)

private lemma dist_exp_one_eq (θ : ℝ) :
    dist (Circle.exp θ) (1 : Circle) = 2 * |Real.sin (θ / 2)| := by
  rw [dist_circle_eq_norm, Circle.coe_one, Complex.norm_circleExp_sub_one]

private lemma circleLebesgueMeasure_mul_preimage (ξ : Circle) {s : Set Circle}
    (hs : MeasurableSet s) :
    circleLebesgueMeasure ((fun u ↦ ξ * u) ⁻¹' s) = circleLebesgueMeasure s :=
  (measurePreserving_mul_circleLebesgueMeasure ξ).measure_preimage hs.nullMeasurableSet

private lemma circleLebesgueMeasure_closedBall_exact (ξ : Circle) {r : ℝ} (hr0 : 0 ≤ r) :
    (r ≤ 2 →
      circleLebesgueMeasure (closedBall ξ r) = ENNReal.ofReal (2 * Real.arcsin (r / 2) / π)) ∧
    (2 ≤ r → circleLebesgueMeasure (closedBall ξ r) = 1) := by
  have hinv : closedBall ξ r = (fun u ↦ ξ⁻¹ * u) ⁻¹' closedBall (1 : Circle) r := by
    ext u
    simp only [mem_closedBall, mem_preimage]
    have heq : (ξ : ℂ)⁻¹ * (u : ℂ) - 1 = (ξ : ℂ)⁻¹ * ((u : ℂ) - (ξ : ℂ)) := by
      rw [mul_sub, inv_mul_cancel₀ ξ.coe_ne_zero]
    rw [dist_circle_eq_norm (ξ⁻¹ * u) 1, dist_circle_eq_norm u ξ,
      Circle.coe_mul, Circle.coe_inv, Circle.coe_one, heq, norm_mul, norm_inv, ξ.norm_coe,
      inv_one, one_mul]
  rw [hinv, circleLebesgueMeasure_mul_preimage ξ⁻¹ isClosed_closedBall.measurableSet]
  constructor
  · intro hr2
    set α : ℝ := 2 * Real.arcsin (r / 2)
    have hr_half_le : r / 2 ≤ 1 := by linarith
    have hr_half_nn : 0 ≤ r / 2 := by positivity
    have hα_nn : 0 ≤ α := mul_nonneg two_pos.le (Real.arcsin_nonneg.mpr hr_half_nn)
    have hα_le : α ≤ π := by
      calc α = 2 * Real.arcsin (r / 2) := rfl
        _ ≤ 2 * (π / 2) := mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two _) two_pos.le
        _ = π := by ring
    have hsin_α : Real.sin (α / 2) = r / 2 := by
      rw [show α / 2 = Real.arcsin (r / 2) by dsimp [α]; ring]
      exact Real.sin_arcsin (by linarith) hr_half_le
    have hcb_eq : closedBall (1 : Circle) r = Circle.exp '' Icc (-α) α := by
      ext u
      simp only [mem_closedBall, mem_image, mem_Icc]
      constructor
      · intro hu
        let θ : ℝ := Complex.arg (u : ℂ)
        have hθ1 : -π < θ := Complex.neg_pi_lt_arg _
        have hθ2 : θ ≤ π := Complex.arg_le_pi _
        have hsin : 2 * |Real.sin (θ / 2)| ≤ r := by
          rw [← dist_exp_one_eq θ, Circle.exp_arg u]; exact hu
        have hhalf : |θ / 2| ≤ π / 2 := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hθ1.le, hθ2⟩) two_pos.le
        have hsin_le : |Real.sin (θ / 2)| ≤ Real.sin (α / 2) := by linarith [hsin_α]
        have habs : |θ / 2| ≤ α / 2 := by
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])] at hsin_le
          by_contra hgt
          push Not at hgt
          linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg (θ / 2)])
            hhalf hgt]
        have hdiv : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact ⟨θ, abs_le.mp (by linarith), Circle.exp_arg u⟩
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
        have habs : |θ / 2| ≤ α / 2 := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h1, h2⟩) two_pos.le
        have hsin_le : Real.sin |θ / 2| ≤ Real.sin (α / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, abs_nonneg (θ / 2)])
            (by linarith) habs
        rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])] at hsin_le
        rw [dist_exp_one_eq θ]
        linarith [hsin_α]
    rw [hcb_eq, circleLebesgueMeasure_exp_image_Icc hα_nn hα_le]
  · intro hr2
    have huniv : closedBall (1 : Circle) r = univ := by
      ext u
      simp only [mem_closedBall, mem_univ, iff_true]
      calc dist u 1 = ‖(u : ℂ) - 1‖ := by rw [dist_circle_eq_norm u 1, Circle.coe_one]
        _ ≤ ‖(u : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [u.norm_coe, norm_one]; norm_num
        _ ≤ r := hr2
    rw [huniv, measure_univ]

private lemma arcsin_two_mul_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ 1) :
    Real.arcsin (2 * t) ≤ 4 * Real.arcsin t := by
  have h2 : Real.arcsin (2 * t) ≤ π / 2 * (2 * t) := by
    have hj := Real.mul_le_sin (Real.arcsin_nonneg.mpr (by linarith))
      (Real.arcsin_le_pi_div_two (2 * t))
    rw [Real.sin_arcsin (by linarith) (by linarith)] at hj
    calc Real.arcsin (2 * t) = (π / 2) * ((2 / π) * Real.arcsin (2 * t)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (π / 2) * (2 * t) := mul_le_mul_of_nonneg_left hj (by positivity)
  have h3 : t ≤ Real.arcsin t := by
    have hle : Real.sin (Real.arcsin t) ≤ Real.arcsin t :=
      Real.sin_le (Real.arcsin_nonneg.mpr ht0)
    rwa [Real.sin_arcsin (by linarith) (by linarith)] at hle
  calc Real.arcsin (2 * t) ≤ π / 2 * (2 * t) := h2
    _ = π * t := by ring
    _ ≤ 4 * t := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) ht0
    _ ≤ 4 * Real.arcsin t := mul_le_mul_of_nonneg_left h3 (by norm_num)

private lemma self_le_arcsin (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ Real.arcsin t := by
  have h := Real.sin_le (Real.arcsin_nonneg.mpr ht0)
  rwa [Real.sin_arcsin (by linarith) ht1] at h

/-- The normalized Haar measure `circleLebesgueMeasure` on `Circle` is globally doubling with
constant `4`. -/
theorem isDoublingMeasureWith_four_circleLebesgueMeasure :
    IsDoublingMeasureWith 4 circleLebesgueMeasure := by
  intro ξ r hr
  rcases le_or_gt 2 r with hr2 | hr2
  · rw [(circleLebesgueMeasure_closedBall_exact ξ hr.le).2 hr2,
      (circleLebesgueMeasure_closedBall_exact ξ (by positivity)).2 (by linarith), mul_one]
    norm_num
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [(circleLebesgueMeasure_closedBall_exact ξ hr.le).1 hr2.le,
      (circleLebesgueMeasure_closedBall_exact ξ (by positivity)).2 (by linarith)]
    have hlow : (1 : ℝ) / 4 ≤ 2 * Real.arcsin (r / 2) / π := by
      have harc : (1 : ℝ) / 2 ≤ Real.arcsin (r / 2) :=
        (by linarith : (1 : ℝ) / 2 ≤ r / 2).trans
          (self_le_arcsin (r / 2) (by positivity) (by linarith))
      calc (1 : ℝ) / 4 = 2 * (1 / 2) / 4 := by norm_num
        _ ≤ 2 * Real.arcsin (r / 2) / π := by gcongr; linarith [Real.pi_lt_four]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (4 * (1 / 4 : ℝ)) := by norm_num
      _ ≤ ENNReal.ofReal (4 * (2 * Real.arcsin (r / 2) / π)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlow (by norm_num))
      _ = ((4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.arcsin (r / 2) / π) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  · rw [(circleLebesgueMeasure_closedBall_exact ξ hr.le).1 hr2.le,
      (circleLebesgueMeasure_closedBall_exact ξ (by positivity)).1 (by linarith),
      show (2 * r) / 2 = 2 * (r / 2) by ring]
    have harc := arcsin_two_mul_le (r / 2) (by positivity) (by linarith)
    calc ENNReal.ofReal (2 * Real.arcsin (2 * (r / 2)) / π)
      _ ≤ ENNReal.ofReal (4 * (2 * Real.arcsin (r / 2) / π)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 2 * Real.arcsin (2 * (r / 2)) / π ≤ 2 * (4 * Real.arcsin (r / 2)) / π := by gcongr
          _ = 4 * (2 * Real.arcsin (r / 2) / π) := by ring
      _ = ((4 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.arcsin (r / 2) / π) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Normalized probability measure on the closed arc `G = closedBall ζ R`
(`{ξ : Circle | dist ξ ζ ≤ R}`) for `ζ : Circle` and `0 < R ≤ 1`. -/
def circleArcMeasure (ζ : Circle) (R : ℝ) :
    Measure {ξ : Circle // ξ ∈ closedBall ζ R} :=
  (circleLebesgueMeasure (closedBall ζ R))⁻¹ • circleLebesgueMeasure.comap Subtype.val

/-- Definitional unfolding of `MeasureTheory.circleArcMeasure`. -/
theorem circleArcMeasure_def (ζ : Circle) (R : ℝ) :
    circleArcMeasure ζ R =
      (circleLebesgueMeasure (closedBall ζ R))⁻¹ • circleLebesgueMeasure.comap Subtype.val := rfl

private lemma circleArcMeasure_apply (ζ : Circle) (R : ℝ)
    (s : Set {ξ : Circle // ξ ∈ closedBall ζ R}) :
    circleArcMeasure ζ R s =
      (circleLebesgueMeasure (closedBall ζ R))⁻¹ * circleLebesgueMeasure (Subtype.val '' s) := by
  have hemb : MeasurableEmbedding (Subtype.val : {ξ : Circle // ξ ∈ closedBall ζ R} → Circle) :=
    MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet
  rw [circleArcMeasure_def, smul_apply, smul_eq_mul, hemb.comap_apply]

private lemma circleLebesgueMeasure_closedBall_pos_ne_top (ζ : Circle) {R : ℝ} (hR0 : 0 < R) :
    0 < circleLebesgueMeasure (closedBall ζ R) ∧
      circleLebesgueMeasure (closedBall ζ R) ≠ ⊤ := by
  refine ⟨?_, measure_ne_top _ _⟩
  exact isDoublingMeasureWith_four_circleLebesgueMeasure.measure_closedBall_pos
    ⟨1, 2, by norm_num, by
      rw [(circleLebesgueMeasure_closedBall_exact 1 (by norm_num)).2 le_rfl]; exact zero_lt_one⟩
    ζ hR0

/-- `circleArcMeasure ζ R` is a probability measure whenever `0 < R`. -/
theorem isProbabilityMeasure_circleArcMeasure (ζ : Circle) {R : ℝ} (hR0 : 0 < R) :
    IsProbabilityMeasure (circleArcMeasure ζ R) := by
  obtain ⟨hpos, htop⟩ := circleLebesgueMeasure_closedBall_pos_ne_top ζ hR0
  refine ⟨?_⟩
  rw [circleArcMeasure_apply, Subtype.coe_image_univ, ENNReal.inv_mul_cancel hpos.ne' htop]

/-- `circleArcMeasure ζ R` is a finite measure whenever `0 < R`. -/
theorem isFiniteMeasure_circleArcMeasure (ζ : Circle) {R : ℝ} (hR0 : 0 < R) :
    IsFiniteMeasure (circleArcMeasure ζ R) :=
  have := isProbabilityMeasure_circleArcMeasure ζ hR0
  inferInstance

private lemma exists_closedBall_quarter_subset_arc_inter (ζ : Circle) {R : ℝ} (hR1 : R ≤ 1)
    (x : {ξ : Circle // ξ ∈ closedBall ζ R}) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2 * R) :
    ∃ y : Circle, closedBall y (r / 4) ⊆ closedBall (x : Circle) r ∩ closedBall ζ R := by
  have hdx : dist (x : Circle) ζ ≤ R := mem_closedBall.mp x.property
  rcases le_or_gt (dist (x : Circle) ζ) (R - r / 4) with hinside | hnear
  · refine ⟨(x : Circle), fun u hu ↦ ?_⟩
    rw [mem_closedBall] at hu
    refine ⟨mem_closedBall.mpr (hu.trans (by linarith)), mem_closedBall.mpr ?_⟩
    exact (dist_triangle u (x : Circle) ζ).trans (by linarith)
  · set φ : ℝ := ((ζ⁻¹ * x : Circle) : ℂ).arg
    have hφ_exp : Circle.exp φ = ζ⁻¹ * x := Circle.exp_arg _
    have hφ_lo : -π < φ := Complex.neg_pi_lt_arg _
    have hφ_hi : φ ≤ π := Complex.arg_le_pi _
    have hdist_x : dist (Circle.exp φ) 1 = dist (x : Circle) ζ := by
      rw [hφ_exp, dist_circle_eq_norm (ζ⁻¹ * (x : Circle)) 1, dist_circle_eq_norm (x : Circle) ζ,
        Circle.coe_mul, Circle.coe_inv, Circle.coe_one,
        show (ζ : ℂ)⁻¹ * (x : ℂ) - 1 = (ζ : ℂ)⁻¹ * ((x : ℂ) - (ζ : ℂ)) by
          rw [mul_sub, inv_mul_cancel₀ ζ.coe_ne_zero],
        norm_mul, norm_inv, ζ.norm_coe, inv_one, one_mul]
    have hsin_φ : 2 * |Real.sin (φ / 2)| = dist (x : Circle) ζ := by
      rw [← hdist_x, dist_exp_one_eq]
    have hφ_le_half_pi : |φ / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsin_le_half : |Real.sin (φ / 2)| ≤ 1 / 2 := by linarith
    have hφ_abs_le : |φ| ≤ π / 3 := by
      have habs : |φ / 2| ≤ π / 6 := by
        by_contra hgt
        push Not at hgt
        have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 6) hφ_le_half_pi hgt
        rw [Real.sin_pi_div_six,
          ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])] at hlt
        linarith
      have hdiv_φ : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hdiv_φ] at habs
      linarith
    have hsin_sub : ∀ b : ℝ, 2 * |Real.sin (b / 2)| = dist (ζ * Circle.exp b) ζ := fun b ↦ by
      rw [← dist_exp_one_eq b]
      rw [dist_circle_eq_norm (Circle.exp b) 1, dist_circle_eq_norm (ζ * Circle.exp b) ζ,
        Circle.coe_mul, Circle.coe_one,
        show (ζ : ℂ) * (Circle.exp b : ℂ) - (ζ : ℂ) =
          (ζ : ℂ) * ((Circle.exp b : ℂ) - 1) by ring,
        norm_mul, ζ.norm_coe, one_mul]
    have hdist_rot : ∀ b : ℝ, dist (ζ * Circle.exp b) (x : Circle) =
        2 * |Real.sin ((φ - b) / 2)| := fun b ↦ by
      have hx_eq : (x : Circle) = ζ * Circle.exp φ := by rw [hφ_exp, mul_inv_cancel_left]
      have hd := dist_exp_one_eq (b - φ)
      rw [dist_circle_eq_norm (Circle.exp (b - φ)) 1, Circle.coe_one] at hd
      rw [hx_eq, dist_circle_eq_norm (ζ * Circle.exp b) (ζ * Circle.exp φ),
        Circle.coe_mul, Circle.coe_mul,
        show (ζ : ℂ) * (Circle.exp b : ℂ) - (ζ : ℂ) * (Circle.exp φ : ℂ) =
          (ζ : ℂ) * (Circle.exp φ : ℂ) * ((Circle.exp (b - φ) : ℂ) - 1) by
          rw [Circle.exp_sub, Circle.coe_div]; field_simp [(Circle.exp φ).coe_ne_zero],
        norm_mul, norm_mul, ζ.norm_coe, (Circle.exp φ).norm_coe, one_mul, one_mul, hd,
        show (b - φ) / 2 = -((φ - b) / 2) by ring, Real.sin_neg, abs_neg]
    rcases lt_or_ge (3 * r / 4) |φ| with hlarge | hsmall
    · set δ : ℝ := 3 * r / 4
      have hδ_pos : 0 < δ := by positivity
      set ψ : ℝ := if 0 ≤ φ then φ - δ else φ + δ
      have hψ_abs : |ψ| = |φ| - δ := by
        dsimp [ψ]
        split_ifs with h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [abs_of_nonneg h0] at hlarge; linarith)]
        · have hneg : φ < 0 := lt_of_not_ge h0
          rw [abs_of_neg hneg] at hlarge ⊢
          rw [abs_of_neg (by linarith)]; ring
      have hφ_sub_ψ : |φ - ψ| = δ := by
        dsimp [ψ]
        split_ifs with h0
        · rw [show φ - (φ - δ) = δ by ring, abs_of_pos hδ_pos]
        · rw [show φ - (φ + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      have hcos_ge : 3 / 4 ≤ Real.cos ((|φ| + |ψ|) / 4) := by
        have harg_le : (|φ| + |ψ|) / 4 ≤ π / 6 := by linarith [hψ_abs]
        have hcos_mono : Real.cos (π / 6) ≤ Real.cos ((|φ| + |ψ|) / 4) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
        rw [Real.cos_pi_div_six] at hcos_mono
        have hsqrt3 : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hsin_gap : 2 * |Real.sin (φ / 2)| - 2 * |Real.sin (ψ / 2)| =
          4 * Real.cos ((|φ| + |ψ|) / 4) * Real.sin (δ / 4) := by
        have hdiv_φ : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hdiv_ψ : |ψ / 2| = |ψ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hφ_sign : |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := by
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hdiv_φ]; linarith [Real.pi_pos]),
            hdiv_φ]
        have hψ_sign : |Real.sin (ψ / 2)| = Real.sin (|ψ| / 2) := by
          have hψ_le : |ψ| ≤ π := by linarith [abs_nonneg ψ]
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hdiv_ψ]; linarith [Real.pi_pos]),
            hdiv_ψ]
        rw [hφ_sign, hψ_sign, show |φ| / 2 = (|φ| + |ψ|) / 4 + δ / 4 by linarith,
          show |ψ| / 2 = (|φ| + |ψ|) / 4 - δ / 4 by linarith, Real.sin_add, Real.sin_sub]
        ring
      have hsin_δ_ge : (2 / π) * (δ / 4) ≤ Real.sin (δ / 4) :=
        Real.mul_le_sin (by positivity) (by dsimp [δ]; linarith [Real.two_le_pi])
      have hgap_ge : r / 4 ≤ dist (x : Circle) ζ - dist (ζ * Circle.exp ψ) ζ := by
        rw [← hsin_φ, ← hsin_sub ψ, hsin_gap]
        have hprod : 4 * (3 / 4) * ((2 / π) * (δ / 4)) ≤
            4 * Real.cos ((|φ| + |ψ|) / 4) * Real.sin (δ / 4) := by
          gcongr
        have hpi_lt : r / 4 ≤ 9 * r / (8 * π) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [Real.pi_lt_four]
        calc r / 4 ≤ 9 * r / (8 * π) := hpi_lt
          _ = 4 * (3 / 4) * ((2 / π) * (δ / 4)) := by dsimp [δ]; ring
          _ ≤ 4 * Real.cos ((|φ| + |ψ|) / 4) * Real.sin (δ / 4) := hprod
      refine ⟨ζ * Circle.exp ψ, fun u hu ↦ ?_⟩
      rw [mem_closedBall] at hu
      have hdyx : dist (ζ * Circle.exp ψ) (x : Circle) ≤ 3 * r / 4 := by
        rw [hdist_rot ψ]
        have hsin_le := Real.abs_sin_le_abs (x := (φ - ψ) / 2)
        have hdiv_sub : |(φ - ψ) / 2| = |φ - ψ| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv_sub, hφ_sub_ψ] at hsin_le
        dsimp [δ] at hsin_le
        linarith
      refine ⟨mem_closedBall.mpr ((dist_triangle u _ _).trans (by linarith)),
        mem_closedBall.mpr ((dist_triangle u _ ζ).trans (by linarith))⟩
    · refine ⟨ζ, fun u hu ↦ ?_⟩
      rw [mem_closedBall] at hu
      have hdxζ : dist (x : Circle) ζ ≤ 3 * r / 4 := by
        rw [← hsin_φ]
        have hsin_le := Real.abs_sin_le_abs (x := φ / 2)
        have hdiv_φ : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiv_φ] at hsin_le
        linarith
      refine ⟨mem_closedBall.mpr ((dist_triangle u ζ (x : Circle)).trans
        (by linarith [dist_comm (x : Circle) ζ])), mem_closedBall.mpr (hu.trans (by linarith))⟩

/-- `circleArcMeasure ζ R` is globally doubling with universal constant `64` whenever `R ≤ 1`
(for `0 < R ≤ 1` it is a doubling probability measure; for `R ≤ 0` it vanishes). -/
theorem isDoublingMeasureWith_circleArcMeasure (ζ : Circle) {R : ℝ} (hR1 : R ≤ 1) :
    IsDoublingMeasureWith 64 (circleArcMeasure ζ R) := by
  let μ := circleLebesgueMeasure
  intro x r hr
  have himg : ∀ s : ℝ, Subtype.val '' (closedBall x s) =
      closedBall (x : Circle) s ∩ closedBall ζ R := fun s ↦ by
    ext u
    simp only [mem_image, mem_closedBall, Subtype.exists, mem_inter_iff]
    exact ⟨fun ⟨a, ha, ha1, ha2⟩ ↦ ⟨ha2 ▸ ha1, ha2 ▸ ha⟩,
      fun ⟨hu1, hu2⟩ ↦ ⟨u, hu2, hu1, rfl⟩⟩
  rw [circleArcMeasure_apply, circleArcMeasure_apply, himg (2 * r), himg r,
    ← mul_assoc, mul_comm ((64 : ℝ≥0) : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  rcases le_or_gt r (2 * R) with hr2R | hr2R
  · obtain ⟨y, hy⟩ := exists_closedBall_quarter_subset_arc_inter ζ hR1 x hr hr2R
    have h64 : μ (closedBall (x : Circle) (2 * r)) ≤
        ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall (x : Circle) (r / 4)) := by
      have h3 :=
        isDoublingMeasureWith_four_circleLebesgueMeasure.measure_closedBall_two_pow_mul_le
          3 (x : Circle) (by positivity : 0 < r / 4)
      rw [show (2 : ℝ) ^ 3 * (r / 4) = 2 * r by ring] at h3
      have h4eq : (((4 : ℝ≥0) : ℝ≥0∞) ^ 3) = ((64 : ℝ≥0) : ℝ≥0∞) := by norm_num
      exact h3.trans_eq (by rw [h4eq])
    have hyx : μ (closedBall (x : Circle) (r / 4)) = μ (closedBall y (r / 4)) := by
      have hpre : closedBall (x : Circle) (r / 4) =
          (fun u ↦ (y * (x : Circle)⁻¹) * u) ⁻¹' closedBall y (r / 4) := by
        ext u
        simp only [mem_closedBall, mem_preimage]
        have heq : (y : ℂ) * (x : ℂ)⁻¹ * (u : ℂ) - (y : ℂ) =
            ((y : ℂ) * (x : ℂ)⁻¹) * ((u : ℂ) - (x : ℂ)) := by
          rw [mul_sub, show (y : ℂ) * (x : ℂ)⁻¹ * (x : ℂ) = (y : ℂ) * ((x : ℂ)⁻¹ * (x : ℂ))
            by ring, inv_mul_cancel₀ (x : Circle).coe_ne_zero, mul_one]
        rw [dist_circle_eq_norm u (x : Circle), dist_circle_eq_norm (y * (x : Circle)⁻¹ * u) y,
          Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, heq,
          norm_mul, norm_mul, norm_inv, y.norm_coe, (x : Circle).norm_coe, inv_one,
          mul_one, one_mul]
      rw [hpre]
      exact circleLebesgueMeasure_mul_preimage (y * (x : Circle)⁻¹)
        isClosed_closedBall.measurableSet
    calc μ (closedBall (x : Circle) (2 * r) ∩ closedBall ζ R)
      _ ≤ μ (closedBall (x : Circle) (2 * r)) := measure_mono inter_subset_left
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall (x : Circle) (r / 4)) := h64
      _ = ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall y (r / 4)) := by rw [hyx]
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall (x : Circle) r ∩ closedBall ζ R) :=
        mul_le_mul_right (measure_mono hy) _
  · have hsub : closedBall ζ R ⊆ closedBall (x : Circle) r ∩ closedBall ζ R := fun u hu ↦
      ⟨mem_closedBall.mpr ((dist_triangle u ζ (x : Circle)).trans (by
        linarith [mem_closedBall.mp hu, mem_closedBall.mp x.property,
          dist_comm ζ (x : Circle)])), hu⟩
    have hge1 : (1 : ℝ≥0∞) ≤ ((64 : ℝ≥0) : ℝ≥0∞) := by norm_num
    calc μ (closedBall (x : Circle) (2 * r) ∩ closedBall ζ R)
      _ ≤ μ (closedBall ζ R) := measure_mono inter_subset_right
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall ζ R) := by
        simpa only [one_mul] using mul_le_mul_left hge1 (μ (closedBall ζ R))
      _ ≤ ((64 : ℝ≥0) : ℝ≥0∞) * μ (closedBall (x : Circle) r ∩ closedBall ζ R) :=
        mul_le_mul_right (measure_mono hsub) _

/-- Weak-type `(1, 1)` Hardy–Littlewood maximal inequality on the closed arc `G = closedBall ζ R`
equipped with `circleArcMeasure ζ R` (`R ≤ 1`). -/
theorem mul_measure_lt_maximalFunction_circleArcMeasure_le (ζ : Circle) {R : ℝ} (hR1 : R ≤ 1)
    {F : Type*} [ENorm F] (f : {ξ : Circle // ξ ∈ closedBall ζ R} → F) (t : ℝ≥0∞) :
    t * circleArcMeasure ζ R {x | t < TauCeti.maximalFunction (circleArcMeasure ζ R) f x} ≤
      ((64 : ℝ≥0) : ℝ≥0∞) ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂(circleArcMeasure ζ R) :=
  (isDoublingMeasureWith_circleArcMeasure ζ hR1).mul_measure_lt_maximalFunction_le f t

end CircleAndArcDoubling

section LayerCakePoissonMaximal

private lemma poissonKernel_circle_eq (u ξ : Circle) {ρ : ℝ} (hρ0 : 0 ≤ ρ) :
    poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) =
      (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(u : ℂ) - (ξ : ℂ)‖ ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, u.norm_coe, one_pow, norm_mul, norm_real,
    Real.norm_of_nonneg hρ0, ξ.norm_coe, mul_one, Complex.norm_sub_r_smul_sq]

/-- **Layer-cake Poisson-by-maximal estimate on closed arcs (`ℝ≥0∞` form)**:
for `h : Circle → ℝ` nonnegative and `circleLebesgueMeasure`-integrable,
`ζ : Circle`, `0 < R ≤ 1`, `ξ ∈ closedBall ζ R`, and `ρ ∈ Ico 0 1`,
`ENNReal.ofReal (∫ u in closedBall ζ R, h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ)
  ∂circleLebesgueMeasure) ≤
  TauCeti.maximalFunction (circleArcMeasure ζ R) (fun x ↦ h x.val) ⟨ξ, hξ⟩`. -/
theorem ofReal_setIntegral_mul_poissonKernel_le_maximalFunction_circleArcMeasure
    (ζ : Circle) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {h : Circle → ℝ} (hh0 : ∀ u, 0 ≤ h u)
    (hh_int : Integrable h circleLebesgueMeasure)
    {ξ : Circle} (hξ : ξ ∈ closedBall ζ R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (∫ u in closedBall ζ R,
        h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ∂circleLebesgueMeasure) ≤
      TauCeti.maximalFunction (circleArcMeasure ζ R)
        (fun x : {u : Circle // u ∈ closedBall ζ R} ↦ h x.val) ⟨ξ, hξ⟩ := by
  let μ := circleLebesgueMeasure
  let ν := circleArcMeasure ζ R
  let G := {u : Circle // u ∈ closedBall ζ R}
  let x₀ : G := ⟨ξ, hξ⟩
  let K : Circle → ℝ := fun u ↦ poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ)
  have hK_cont : Continuous K := by
    have hw : (ρ : ℂ) * (ξ : ℂ) ∉ sphere (0 : ℂ) 1 := by
      intro hw
      have hn := mem_sphere_zero_iff_norm.mp hw
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0, ξ.norm_coe, mul_one] at hn
      linarith
    exact (TauCeti.continuousOn_poissonKernel hw).comp_continuous
      continuous_subtypeVal fun u ↦ mem_sphere_zero_iff_norm.mpr u.norm_coe
  have hK_nn : ∀ u : Circle, 0 ≤ K u := fun u ↦
    TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, norm_mul, norm_real, Real.norm_of_nonneg hρ0, ξ.norm_coe,
        u.norm_coe, mul_one]; exact hρ1.le)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_circleArcMeasure ζ hR0
  have hK_int : ∫ u : Circle, K u ∂μ = 1 :=
    integral_poissonKernel_circleLebesgueMeasure (by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0, ξ.norm_coe, mul_one]; exact hρ1)
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hK_cont.continuousOn
  have h_prod_int : Integrable (fun u : Circle ↦ h u * K u) μ := by
    refine (hh_int.norm.const_mul (max B 0)).mono'
      (hh_int.aestronglyMeasurable.mul hK_cont.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hh0 u) (hK_nn u)), Real.norm_of_nonneg (hh0 u), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (hB u (mem_univ u))).trans (le_max_left _ _)) (hh0 u)
  have h_eq_lintegral :
      ENNReal.ofReal (∫ u in closedBall ζ R, h u * K u ∂μ) =
        ∫⁻ u in closedBall ζ R, ENNReal.ofReal (h u * K u) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal h_prod_int.integrableOn
      (ae_of_all _ fun u ↦ mul_nonneg (hh0 u) (hK_nn u))
  rw [h_eq_lintegral]
  have hemb : MeasurableEmbedding (Subtype.val : G → Circle) :=
    MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet
  have h_pull : ∀ g : Circle → ℝ≥0∞,
      ∫⁻ u in closedBall ζ R, g u ∂μ = μ (closedBall ζ R) * ∫⁻ x : G, g x.val ∂ν := fun g ↦ by
    obtain ⟨hpos, htop⟩ := circleLebesgueMeasure_closedBall_pos_ne_top ζ hR0
    have hc : ∫⁻ x : G, g x.val ∂(μ.comap Subtype.val) = ∫⁻ u in closedBall ζ R, g u ∂μ := by
      rw [← hemb.lintegral_map, map_comap_subtypeVal isClosed_closedBall.measurableSet]
    dsimp [ν]
    rw [circleArcMeasure_def, lintegral_smul_measure, hc, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hpos.ne' htop, one_mul]
  have hK_lint_le : μ (closedBall ζ R) * ∫⁻ x : G, ENNReal.ofReal (K x.val) ∂ν ≤ 1 := by
    rw [← h_pull (fun u ↦ ENNReal.ofReal (K u))]
    have hK_int_one : Integrable K μ :=
      hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫⁻ u : Circle, ENNReal.ofReal (K u) ∂μ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hK_int_one (ae_of_all _ hK_nn), hK_int,
        ENNReal.ofReal_one]
    exact (setLIntegral_le_lintegral _ _).trans_eq h1
  have h_aem_hG : AEMeasurable (fun x : G ↦ h x.val) ν := by
    have h1 : AEMeasurable h (μ.restrict (closedBall ζ R)) := hh_int.aemeasurable.restrict
    rw [← map_comap_subtypeVal isClosed_closedBall.measurableSet] at h1
    have hcomap : AEMeasurable (fun x : G ↦ h x.val) (μ.comap Subtype.val) :=
      h1.comp_measurable hemb.measurable
    dsimp [ν]
    rw [circleArcMeasure_def]
    exact hcomap.smul_measure _
  have h_fubini : ∫⁻ x : G, ENNReal.ofReal (h x.val * K x.val) ∂ν =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : G in {x : G | t < K x.val}, ENNReal.ofReal (h x.val) ∂ν := by
    let S : Set (G × ℝ) := {p | p.2 < K p.1.val}
    have hS_open : IsOpen S :=
      isOpen_lt continuous_snd (hK_cont.comp (continuous_subtypeVal.comp continuous_fst))
    let Φ : G → ℝ → ℝ≥0∞ := fun x t ↦ if t < K x.val then ENNReal.ofReal (h x.val) else 0
    have hΦ_meas : AEMeasurable (Function.uncurry Φ) (ν.prod (volume.restrict (Ioi 0))) := by
      have heq : Function.uncurry Φ =
          S.indicator fun p : G × ℝ ↦ ENNReal.ofReal (h p.1.val) := by
        ext ⟨x, t⟩; simp [Φ, S, indicator]
      rw [heq]
      exact ((h_aem_hG.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).ennreal_ofReal).indicator hS_open.measurableSet
    have h_swap := lintegral_lintegral_swap hΦ_meas
    have hlhs : ∫⁻ x : G, ∫⁻ t : ℝ in Ioi 0, Φ x t ∂volume ∂ν =
        ∫⁻ x : G, ENNReal.ofReal (h x.val * K x.val) ∂ν := by
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have h_ind : (fun t : ℝ ↦ Φ x t) =
          (Iio (K x.val)).indicator fun _ ↦ ENNReal.ofReal (h x.val) := by
        ext t; simp [Φ, indicator]
      change ∫⁻ t : ℝ in Ioi 0, Φ x t = ENNReal.ofReal (h x.val * K x.val)
      rw [h_ind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi, setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (hh0 x.val), mul_comm]
    have hrhs : ∫⁻ t : ℝ in Ioi 0, ∫⁻ x : G, Φ x t ∂ν ∂volume =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : G in {x : G | t < K x.val}, ENNReal.ofReal (h x.val) ∂ν := by
      refine lintegral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have h_ind : (fun x : G ↦ Φ x t) =
          {x : G | t < K x.val}.indicator fun x ↦ ENNReal.ofReal (h x.val) := by
        ext x; simp [Φ, indicator]
      have hset : MeasurableSet {x : G | t < K x.val} :=
        (isOpen_lt continuous_const (hK_cont.comp continuous_subtypeVal)).measurableSet
      change ∫⁻ x : G, Φ x t ∂ν =
        ∫⁻ x : G in {x : G | t < K x.val}, ENNReal.ofReal (h x.val) ∂ν
      rw [h_ind, lintegral_indicator hset]
    rw [← hlhs, h_swap, hrhs]
  have h_fubini_K : ∫⁻ x : G, ENNReal.ofReal (K x.val) ∂ν =
      ∫⁻ t in Ioi (0 : ℝ), ν {x : G | t < K x.val} :=
    MeasureTheory.lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun x ↦ hK_nn x.val)
      (hK_cont.comp continuous_subtypeVal).measurable.aemeasurable
  have h_ball_le : ∀ s : ℝ, 0 < s → ν (ball x₀ s) ≠ 0 →
      ∫⁻ x : G in ball x₀ s, ENNReal.ofReal (h x.val) ∂ν ≤
        ν (ball x₀ s) * TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ := fun s hs hν0 ↦ by
    calc ∫⁻ x in ball x₀ s, ENNReal.ofReal (h x.val) ∂ν
      _ = ν (ball x₀ s) * ⨍⁻ x in ball x₀ s, ‖h x.val‖ₑ ∂ν := by
        rw [MeasureTheory.setLAverage_eq, ENNReal.mul_div_cancel' (fun h0 ↦ absurd h0 hν0)
          (fun htop ↦ absurd htop (measure_ne_top _ _))]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change ENNReal.ofReal (h x.val) = ‖h x.val‖ₑ
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh0 x.val)]
      _ ≤ ν (ball x₀ s) * TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ :=
        mul_le_mul_right (TauCeti.setLAverage_le_maximalFunction ν (fun x : G ↦ h x.val) x₀ hs) _
  have hν_ball_pos : ∀ s : ℝ, 0 < s → ν (ball x₀ s) ≠ 0 := fun s hs ↦
    ((isDoublingMeasureWith_circleArcMeasure ζ hR1).measure_ball_pos
      ⟨x₀, 3, by norm_num, by
        rw [show closedBall x₀ 3 = univ by
          ext x; simp only [mem_closedBall, mem_univ, iff_true]
          calc dist x x₀ = dist (x : Circle) ξ := Subtype.dist_eq x x₀
            _ = ‖((x : Circle) : ℂ) - (ξ : ℂ)‖ := dist_circle_eq_norm (x : Circle) ξ
            _ ≤ ‖((x : Circle) : ℂ)‖ + ‖(ξ : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [x.val.norm_coe, ξ.norm_coe]; norm_num
            _ ≤ 3 := by norm_num, (isProbabilityMeasure_circleArcMeasure ζ hR0).measure_univ]
        exact zero_lt_one⟩ x₀ hs).ne'
  have h_superlevel : ∀ t : ℝ, 0 < t →
      ∫⁻ x : G in {x : G | t < K x.val}, ENNReal.ofReal (h x.val) ∂ν ≤
        ν {x : G | t < K x.val} * TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ := by
    intro t ht
    by_cases hempty : {x : G | t < K x.val} = ∅
    · rw [hempty, Measure.restrict_empty, lintegral_zero_measure, measure_empty, zero_mul]
    obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hempty
    have hy' : t < K y.val := hy
    rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
    · have hK1 : ∀ u : Circle, K u = 1 := fun u ↦ by simp [K, poissonKernel_def]
      have hall : {x : G | t < K x.val} = ball x₀ 3 := by
        ext x
        simp only [mem_ofPred_eq, hK1, mem_ball]
        have hlt3 : dist x x₀ < 3 := by
          calc dist x x₀ = dist (x : Circle) ξ := Subtype.dist_eq x x₀
            _ = ‖((x : Circle) : ℂ) - (ξ : ℂ)‖ := dist_circle_eq_norm (x : Circle) ξ
            _ ≤ ‖((x : Circle) : ℂ)‖ + ‖(ξ : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [x.val.norm_coe, ξ.norm_coe]; norm_num
            _ < 3 := by norm_num
        exact ⟨fun _ ↦ hlt3, fun _ ↦ by simpa [hK1] using hy'⟩
      rw [hall]
      exact h_ball_le 3 (by norm_num) (hν_ball_pos 3 (by norm_num))
    · have h_num_pos : 0 < (1 - ρ ^ 2) / t - (1 - ρ) ^ 2 := by
        have hKy := poissonKernel_circle_eq y.val ξ hρ0
        have hy_lt : t < (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(y.val : ℂ) - (ξ : ℂ)‖ ^ 2) := by
          simpa [K, hKy] using hy'
        have hden : 0 < (1 - ρ) ^ 2 + ρ * ‖(y.val : ℂ) - (ξ : ℂ)‖ ^ 2 := by positivity
        have h1 : (1 - ρ) ^ 2 + ρ * ‖(y.val : ℂ) - (ξ : ℂ)‖ ^ 2 < (1 - ρ ^ 2) / t :=
          (lt_div_iff₀ ht).mpr ((mul_comm _ t) ▸ (lt_div_iff₀ hden).mp hy_lt)
        nlinarith [mul_nonneg hρ_pos.le (sq_nonneg ‖(y.val : ℂ) - (ξ : ℂ)‖)]
      set s2 : ℝ := ((1 - ρ ^ 2) / t - (1 - ρ) ^ 2) / ρ
      have hs2_pos : 0 < s2 := div_pos h_num_pos hρ_pos
      set s : ℝ := Real.sqrt s2
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hs2_pos
      have hs_sq : s ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
      have hball_eq : {x : G | t < K x.val} = ball x₀ s := by
        ext x
        simp only [mem_ofPred_eq, mem_ball]
        have hKx := poissonKernel_circle_eq x.val ξ hρ0
        have hden : 0 < (1 - ρ) ^ 2 + ρ * ‖(x.val : ℂ) - (ξ : ℂ)‖ ^ 2 := by positivity
        have hdx : dist x x₀ = ‖(x.val : ℂ) - (ξ : ℂ)‖ := by
          rw [Subtype.dist_eq x x₀, dist_circle_eq_norm (x : Circle) ξ]
        rw [show K x.val = (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(x.val : ℂ) - (ξ : ℂ)‖ ^ 2) from hKx]
        have h_eq : t < (1 - ρ ^ 2) / ((1 - ρ) ^ 2 + ρ * ‖(x.val : ℂ) - (ξ : ℂ)‖ ^ 2) ↔
            dist x x₀ ^ 2 < s ^ 2 := by
          rw [lt_div_iff₀ hden, mul_comm, ← lt_div_iff₀ ht, hs_sq, hdx]
          have hs2_mul : ρ * s2 = (1 - ρ ^ 2) / t - (1 - ρ) ^ 2 :=
            mul_div_cancel₀ _ hρ_pos.ne'
          constructor <;> intro h <;> nlinarith
        rw [h_eq]
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          have : s ^ 2 ≤ dist x x₀ ^ 2 := pow_le_pow_left₀ hs_pos.le hge 2
          linarith
        · intro hlt
          exact pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
      rw [hball_eq]
      exact h_ball_le s hs_pos (hν_ball_pos s hs_pos)
  rw [h_pull (fun u ↦ ENNReal.ofReal (h u * K u)), h_fubini]
  calc μ (closedBall ζ R) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : G in {x : G | t < K x.val}, ENNReal.ofReal (h x.val) ∂ν
    _ ≤ μ (closedBall ζ R) *
        ∫⁻ t in Ioi (0 : ℝ),
          ν {x : G | t < K x.val} * TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ := by
      refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi
        (ae_of_all _ fun t ht ↦ h_superlevel t ht)) _
    _ = μ (closedBall ζ R) *
        ((∫⁻ t in Ioi (0 : ℝ), ν {x : G | t < K x.val}) *
          TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀) := by
      rw [lintegral_mul_const'' _ (Antitone.measurable (fun _ _ hst ↦
        measure_mono fun _ h ↦ lt_of_le_of_lt hst h)).aemeasurable]
    _ = (μ (closedBall ζ R) * ∫⁻ x : G, ENNReal.ofReal (K x.val) ∂ν) *
          TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ := by
      rw [h_fubini_K, mul_assoc]
    _ ≤ 1 * TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ :=
      mul_le_mul_left hK_lint_le _
    _ = TauCeti.maximalFunction ν (fun x : G ↦ h x.val) x₀ := one_mul _

/-- **Layer-cake Poisson-by-maximal estimate on closed arcs (`ℝ` form, assuming finiteness of the
maximal function)**: for `h : Circle → ℝ` nonnegative and integrable, `ζ : Circle`, `0 < R ≤ 1`,
`ξ ∈ closedBall ζ R`, and `ρ ∈ Ico 0 1`, whenever `maximalFunction (circleArcMeasure ζ R)
(fun x ↦ h x.val) ⟨ξ, hξ⟩ ≠ ⊤`,
`∫ u in closedBall ζ R, h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ)
  ∂circleLebesgueMeasure ≤
  ENNReal.toReal (TauCeti.maximalFunction (circleArcMeasure ζ R) (fun x ↦ h x.val) ⟨ξ, hξ⟩)`. -/
theorem setIntegral_mul_poissonKernel_le_toReal_maximalFunction_circleArcMeasure
    (ζ : Circle) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {h : Circle → ℝ} (hh0 : ∀ u, 0 ≤ h u)
    (hh_int : Integrable h circleLebesgueMeasure)
    {ξ : Circle} (hξ : ξ ∈ closedBall ζ R) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hfin : TauCeti.maximalFunction (circleArcMeasure ζ R)
      (fun x : {u : Circle // u ∈ closedBall ζ R} ↦ h x.val) ⟨ξ, hξ⟩ ≠ ⊤) :
    ∫ u in closedBall ζ R,
        h u * poissonKernel 0 ((ρ : ℂ) * (ξ : ℂ)) (u : ℂ) ∂circleLebesgueMeasure ≤
      ENNReal.toReal (TauCeti.maximalFunction (circleArcMeasure ζ R)
        (fun x : {u : Circle // u ∈ closedBall ζ R} ↦ h x.val) ⟨ξ, hξ⟩) :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_setIntegral_mul_poissonKernel_le_maximalFunction_circleArcMeasure
      ζ hR0 hR1 hh0 hh_int hξ hρ0 hρ1)

/-- **Almost-everywhere uniform Poisson-by-maximal estimate on closed arcs**:
for `h : Circle → ℝ` nonnegative and integrable, `ζ : Circle`, and `0 < R ≤ 1`, for
`(circleArcMeasure ζ R)`-almost every `x : {u : Circle // u ∈ closedBall ζ R}` and EVERY
`ρ ∈ Ico 0 1`,
`∫ u in closedBall ζ R, h u * poissonKernel 0 ((ρ : ℂ) * (x.val : ℂ)) (u : ℂ)
  ∂circleLebesgueMeasure ≤
  ENNReal.toReal (TauCeti.maximalFunction (circleArcMeasure ζ R) (fun y ↦ h y.val) x)`. -/
theorem ae_forall_setIntegral_mul_poissonKernel_le_toReal_maximalFunction_circleArcMeasure
    (ζ : Circle) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {h : Circle → ℝ} (hh0 : ∀ u, 0 ≤ h u)
    (hh_int : Integrable h circleLebesgueMeasure) :
    ∀ᵐ x ∂(circleArcMeasure ζ R), ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      ∫ u in closedBall ζ R,
          h u * poissonKernel 0 ((ρ : ℂ) * (x.val : ℂ)) (u : ℂ) ∂circleLebesgueMeasure ≤
        ENNReal.toReal (TauCeti.maximalFunction (circleArcMeasure ζ R)
          (fun y : {u : Circle // u ∈ closedBall ζ R} ↦ h y.val) x) := by
  let μ := circleLebesgueMeasure
  let ν := circleArcMeasure ζ R
  let G := {u : Circle // u ∈ closedBall ζ R}
  obtain ⟨hpos, _⟩ := circleLebesgueMeasure_closedBall_pos_ne_top ζ hR0
  have hemb : MeasurableEmbedding (Subtype.val : G → Circle) :=
    MeasurableEmbedding.subtypeVal isClosed_closedBall.measurableSet
  have h_lint_fin : ∫⁻ y : G, ‖h y.val‖ₑ ∂ν ≠ ⊤ := by
    have hc : ∫⁻ y : G, ‖h y.val‖ₑ ∂(μ.comap Subtype.val) =
        ∫⁻ u in closedBall ζ R, ‖h u‖ₑ ∂μ := by
      have h1 := (hemb.lintegral_map (f := fun u : Circle ↦ ‖h u‖ₑ)
        (μ := μ.comap Subtype.val)).symm
      rw [map_comap_subtypeVal isClosed_closedBall.measurableSet] at h1
      exact h1
    dsimp [ν]
    rw [circleArcMeasure_def, lintegral_smul_measure, hc]
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.inv_ne_top.mpr hpos.ne'
    · exact ne_top_of_le_ne_top hh_int.hasFiniteIntegral.ne (setLIntegral_le_lintegral _ _)
  have hae := (isDoublingMeasureWith_circleArcMeasure ζ hR1).ae_maximalFunction_lt_top
    h_lint_fin
  filter_upwards [hae] with x hx ρ hρ0 hρ1
  exact setIntegral_mul_poissonKernel_le_toReal_maximalFunction_circleArcMeasure
    ζ hR0 hR1 hh0 hh_int x.property hρ0 hρ1 hx.ne

end LayerCakePoissonMaximal

end MeasureTheory
