/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.BAPairHomeomorph
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.BeurlingAhlfors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Derivative of the scaled Beurling–Ahlfors extension

The averaging homeomorphism is differentiable off the real axis for continuous boundary
data. We compute the inverse derivative using an explicit linear inverse.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/
public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Interval

namespace PaperLib.EuclideanSpace.KovalevLine

private noncomputable def baCoordinateHomeomorph : ℂ ≃ₜ ℂ where
  toFun w := (((w.re + w.im) / 2 : ℝ) : ℂ) + ((2 * (w.re - w.im) : ℝ) : ℂ) * I
  invFun w := ((w.re + w.im / 4 : ℝ) : ℂ) + ((w.re - w.im / 4 : ℝ) : ℂ) * I
  left_inv w := by apply Complex.ext <;> simp <;> ring
  right_inv w := by
    apply Complex.ext <;> simp
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The Beurling–Ahlfors map with imaginary coordinate rescaled by four. -/
noncomputable def scaledBA (ψ : ℝ → ℝ) (w : ℂ) : ℂ :=
  (((baAverage ψ w.re w.im + baAverage ψ w.re (-w.im)) / 2 : ℝ) : ℂ)+
    ((2 * (baAverage ψ w.re w.im - baAverage ψ w.re (-w.im)) : ℝ) : ℂ) * I

theorem exists_scaledBA_homeomorph {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hm : StrictMono ψ) (hsurj : Function.Surjective ψ) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ w, e w = scaledBA ψ w := by
  obtain ⟨e, he⟩ := exists_baPair_homeomorph hψ hm hsurj
  refine ⟨e.trans baCoordinateHomeomorph, ?_⟩
  intro w
  change baCoordinateHomeomorph (e w) = scaledBA ψ w
  rw [he]
  simp [baCoordinateHomeomorph, scaledBA, baPair_re, baPair_im]

lemma scaledBA_real {ψ : ℝ → ℝ} (x : ℝ) :
    scaledBA ψ (x : ℂ) = (ψ x : ℂ) := by simp [scaledBA, baAverage_zero]

lemma scaledBA_im_pos_iff {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ) (w : ℂ) :
    0 < (scaledBA ψ w).im ↔ 0 < w.im := by
  simp only [scaledBA, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), sub_pos,
    (baAverage_strictMono_right hψ hm w.re).lt_iff_lt]
  constructor <;> intro h <;> linarith

lemma scaledBA_im_zero_iff {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ) (w : ℂ) :
    (scaledBA ψ w).im = 0 ↔ w.im = 0 := by
  simp only [scaledBA, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [mul_eq_zero, sub_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · intro h
    have hh := (baAverage_strictMono_right hψ hm w.re).injective h
    linarith
  · intro h
    simp [h]

private noncomputable def primitive (ψ : ℝ → ℝ) (x : ℝ) := ∫ t in 0..x, ψ t

private lemma primitive_hasDerivAt {ψ : ℝ → ℝ} (hψ : Continuous ψ) (x : ℝ) :
    HasDerivAt (primitive ψ) (ψ x) x :=
  intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
    hψ.stronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt

private lemma baAverage_primitive {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {x y : ℝ} (hy : y ≠ 0) : baAverage ψ x y = (primitive ψ (x + y) - primitive ψ x) / y := by
  rw [baAverage_def]
  have he := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) ψ hy x
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at he
  have hf : (∫ t in 0..1, ψ (x + t * y)) = ∫ t in 0..1, ψ (x + y * t) := by
    congr 1
    funext t
    rw [mul_comm]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hψ.intervalIntegrable 0 x) (hψ.intervalIntegrable x (x + y))
  change primitive ψ x + (∫ t in x..x + y, ψ t) = primitive ψ (x + y) at hadd
  rw [hf, he, show (∫ t in x..x + y, ψ t) = primitive ψ (x + y) - primitive ψ x by linarith]
  ring

private lemma baAverage_hasFDerivAt {ψ : ℝ → ℝ} (hψ : Continuous ψ) {z : ℂ} (hy : z.im ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ baAverage ψ w.re w.im)
      (((ψ (z.re + z.im) - ψ z.re) / z.im) • Complex.reCLM +
       ((ψ (z.re + z.im) - baAverage ψ z.re z.im) / z.im) • Complex.imCLM) z := by
  let P := primitive ψ
  let A := baAverage ψ z.re z.im
  let N : ℂ → ℝ := fun w ↦ P (w.re + w.im) - P w.re
  have hN := ((primitive_hasDerivAt hψ (z.re + z.im)).comp_hasFDerivAt z
    (Complex.reCLM + Complex.imCLM).hasFDerivAt).sub
      ((primitive_hasDerivAt hψ z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  have hY := (hasDerivAt_inv hy).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
  have hm := hN.mul hY
  have he : (fun w : ℂ ↦ N w * (w.im)⁻¹) =ᶠ[𝓝 z]
      fun w ↦ baAverage ψ w.re w.im := by
    filter_upwards [(continuous_im.continuousAt.eventually_ne hy)] with w hw
    rw [baAverage_primitive hψ hw]
    rfl
  have h := hm.congr_of_eventuallyEq he.symm
  have hAz := baAverage_primitive (x := z.re) hψ hy
  have hnum : N z = z.im * A := by
    dsimp [A, N, P]
    rw [hAz]
    field_simp [hy]
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [FunLike.coe_add, Pi.sub_apply, Function.comp_apply, Pi.add_apply, reCLM_apply,
    imCLM_apply, neg_smul, smul_neg, smul_add, add_apply, neg_apply, smul_apply, smul_eq_mul,
    sub_apply]
  change primitive ψ (z.re + z.im) - primitive ψ z.re = z.im * baAverage ψ z.re z.im at hnum
  rw [hnum]
  field_simp [hy]
  ring

private lemma baAverage_negative_hasFDerivAt {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {z : ℂ} (hy : 0 < z.im) :
    HasFDerivAt (fun w : ℂ ↦ baAverage ψ w.re (-w.im))
      (((ψ z.re - ψ (z.re - z.im)) / z.im) • Complex.reCLM -
        ((baAverage ψ z.re (-z.im) - ψ (z.re - z.im)) / z.im) • Complex.imCLM) z := by
  have h := (baAverage_hasFDerivAt hψ
      (z := star z) (by simpa using hy.ne')).comp z Complex.conjCLE.hasFDerivAt
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [sub_eq_add_neg, smul_eq_mul]
  field_simp [hy.ne']
  ring

/-- A real linear map encoded by its four coefficients. -/
private noncomputable def rows (a b c d : ℝ) : ℂ →L[ℝ] ℂ :=
  (a • Complex.reCLM + b • Complex.imCLM).smulRight (1 : ℂ) +
    (c • Complex.reCLM + d • Complex.imCLM).smulRight I

private lemma rows_re (a b c d : ℝ) (w : ℂ) :
    (rows a b c d w).re = a * w.re + b * w.im := by simp [rows, Complex.real_smul]

private lemma rows_im (a b c d : ℝ) (w : ℂ) :
    (rows a b c d w).im = c * w.re + d * w.im := by simp [rows, Complex.real_smul]

private noncomputable def baForward (a b g d y : ℝ) :=
  rows ((a + b) / (2 * y)) ((g - d) / (2 * y)) (4 * (a - b) / (2 * y)) (4 * (g + d) / (2 * y))

private noncomputable def baBackward (a b g d y : ℝ) :=
  rows (y * (g + d) / (a * d + b * g)) (-y * (g - d) / (4 * (a * d + b * g)))
    (-y * (a - b) / (a * d + b * g)) (y * (a + b) / (4 * (a * d + b * g)))

private lemma baBackward_leftInverse {a b g d y : ℝ}
    (hD : a * d + b * g ≠ 0) (hy : y ≠ 0) :
    Function.LeftInverse (baBackward a b g d y) (baForward a b g d y) := by
  intro w
  have hD' : g * b + d * a ≠ 0 := by
    intro h
    apply hD
    calc
      a * d + b * g = g * b + d * a := by ring
      _ = 0 := h
  apply Complex.ext <;> simp only [baBackward, baForward, rows_re, rows_im]
  · field_simp [hD, hy]
    ring_nf
    field_simp [hD']
  · field_simp [hD, hy]
    ring

private lemma baAverage_gap {p : ℝ → ℝ} (hp : Continuous p) (hm : StrictMono p) :
    0 < p 1 - (∫ t in 0..1, p t) ∧
      p 1 - (∫ t in 0..1, p t) ≤ p 1 - p 0 ∧
      (p 1 - p (1 / 4)) / 4 ≤ p 1 - (∫ t in 0..1, p t) := by
  have hlow : p 0 ≤ ∫ t in 0..1, p t := by
    have hh : (∫ _ in (0 : ℝ)..1, p 0) ≤ ∫ t in 0..1, p t :=
      intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
        (hp.intervalIntegrable _ _) (fun t ht ↦ hm.monotone ht.1)
    simpa using hh
  have hhi : (∫ t in 0..1, p t) < p 1 := by
    have hh : (∫ t in 0..1, p t) < ∫ _ in (0 : ℝ)..1, p 1 :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one hp.continuousOn continuousOn_const
        (fun t ht ↦ hm.monotone ht.2) ⟨0, by simp, hm zero_lt_one⟩
    simpa using hh
  have hQ : (∫ t in 0..(1 / 4 : ℝ), p t) ≤ (∫ _ in 0..(1 / 4 : ℝ), p (1 / 4)) :=
    intervalIntegral.integral_mono_on (by norm_num) (hp.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t ht ↦ hm.monotone ht.2)
  have hRest : (∫ t in (1 / 4 : ℝ)..1, p t) ≤ (∫ _ in (1 / 4 : ℝ)..1, p 1) :=
    intervalIntegral.integral_mono_on (by norm_num) (hp.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t ht ↦ hm.monotone ht.2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hp.intervalIntegrable 0 (1 / 4)) (hp.intervalIntegrable (1 / 4) 1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hQ hRest
  exact ⟨sub_pos.mpr hhi, by linarith, by linarith⟩

private lemma ba_gaps {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ)
    {x y : ℝ} (hy : 0 < y) :
    let a := ψ (x + y) - ψ x
    let b := ψ x - ψ (x - y)
    let g := ψ (x + y) - baAverage ψ x y
    let d := baAverage ψ x (-y) - ψ (x - y)
    0 < a ∧ 0 < b ∧ 0 < g ∧ 0 < d ∧ g ≤ a ∧ d ≤ b ∧
      (ψ (x + y) - ψ (x + y / 4)) / 4 ≤ g ∧ (ψ (x - y / 4) - ψ (x - y)) / 4 ≤ d := by
  dsimp only
  let p := fun t : ℝ ↦ ψ (x + t * y)
  let q := fun t : ℝ ↦ -ψ (x - t * y)
  have hp : Continuous p := hψ.comp (by fun_prop)
  have hpm : StrictMono p := fun s t h ↦ hm (by linarith [mul_lt_mul_of_pos_right h hy])
  have hq : Continuous q := (hψ.comp (by fun_prop)).neg
  have hqm : StrictMono q := fun s t h ↦ neg_lt_neg (hm
    (by linarith [mul_lt_mul_of_pos_right h hy]))
  obtain ⟨hp0, hpa, hp4⟩ := baAverage_gap hp hpm
  obtain ⟨hq0, hqa, hq4⟩ := baAverage_gap hq hqm
  have hqInt : (∫ t in 0..1, q t) = -baAverage ψ x (-y) := by
    unfold q
    rw [baAverage_def]
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext t
    congr 2
    ring
  rw [hqInt] at hq0 hqa hq4
  simp only [p, q, one_mul, zero_mul, add_zero, sub_zero] at hp0 hpa hp4 hq0 hqa hq4
  have hpa' : (∫ t in 0..1, ψ (x + t * y)) = baAverage ψ x y := (baAverage_def ψ x y).symm
  rw [hpa'] at hp0 hpa hp4
  refine ⟨sub_pos.mpr (hm (by linarith)), sub_pos.mpr (hm (by linarith)),
    hp0, by linarith, hpa, by linarith, ?_, ?_⟩
  · convert hp4 using 2; ring
  · have hh : x - (1 / 4 : ℝ) * y = x - y / 4 := by ring
    rw [hh] at hq4
    linarith

private lemma scaledBA_hasFDerivAt {ψ : ℝ → ℝ} (hψ : Continuous ψ) {z : ℂ}
    (hy : 0 < z.im) :
    let x := z.re; let y := z.im
    let a := ψ (x + y) - ψ x; let b := ψ x - ψ (x - y)
    let g := ψ (x + y) - baAverage ψ x y; let d := baAverage ψ x (-y) - ψ (x - y)
    HasFDerivAt (scaledBA ψ) (baForward a b g d y) z := by
  dsimp only
  have hA := baAverage_hasFDerivAt hψ hy.ne'
  have hB := baAverage_negative_hasFDerivAt hψ hy
  have hU := (Complex.ofRealCLM.hasFDerivAt.comp z
    ((hA.add hB).const_smul (1 / 2 : ℝ)))
  have hV := (Complex.ofRealCLM.hasFDerivAt.comp z
    ((hA.sub hB).const_smul (2 : ℝ))).mul_const I
  convert hU.add hV using 1
  · funext w
    simp [scaledBA, Function.comp_apply, smul_eq_mul]
    ring
  · ext w
    apply Complex.ext <;>
      simp [baForward, rows_re, rows_im, ContinuousLinearMap.comp_apply, smul_eq_mul,
        Complex.real_smul] <;> field_simp [hy.ne'] <;> ring

private lemma baForward_opNorm {a b g d y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hd : 0 < d) (hga : g ≤ a) (hdb : d ≤ b) (hy : 0 < y) :
    ‖baForward a b g d y‖ ≤ 4 * (a + b) / y := by
  apply ContinuousLinearMap.opNorm_le_bound (baForward a b g d y) (by positivity)
  intro w
  have h := ba_forward_sq_bound (x := w.re) (t := w.im) ha hb hg hd hga hdb hy
  have h' : ‖baForward a b g d y w‖ ^ 2 ≤ (4 * (a + b) / y * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm w, Complex.normSq_apply,
      Complex.normSq_apply, baForward, rows_re, rows_im]
    convert h using 1 <;> field_simp [hy.ne']
  nlinarith [norm_nonneg (baForward a b g d y w),
    show 0 ≤ 4 * (a + b) / y * ‖w‖ by positivity]

private lemma baBackward_opNorm {a b g d y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hd : 0 < d) (hga : g ≤ a) (hdb : d ≤ b) (hy : 0 < y) :
    ‖baBackward a b g d y‖ ≤ 3 * y / (2 * min g d) := by
  have hD : 0 < a * d + b * g := add_pos (mul_pos ha hd) (mul_pos hb hg)
  have hm : 0 < min g d := lt_min hg hd
  apply ContinuousLinearMap.opNorm_le_bound (baBackward a b g d y) (by positivity)
  intro w
  have h := ba_inverse_scaled_sq_bound (y := y) (p := w.re) (q := w.im) ha hb hg hd hga hdb
  have h' : ‖baBackward a b g d y w‖ ^ 2 ≤ (3 * y / (2 * min g d) * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm w, Complex.normSq_apply,
      Complex.normSq_apply, baBackward, rows_re, rows_im]
    convert h using 1 <;> field_simp [hD.ne', hm.ne']
    ring
  nlinarith [norm_nonneg (baBackward a b g d y w),
    show 0 ≤ 3 * y / (2 * min g d) * ‖w‖ by positivity]

/-- Both actual differentials of the BA homeomorphism. The bounds are
expressed in terms of ψ increments, ready for the conformal estimates. -/
theorem scaledBA_derivative_pair {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : StrictMono ψ)
    (e : ℂ ≃ₜ ℂ) (he : ∀ w, e w = scaledBA ψ w) {z : ℂ}
    (hy : 0 < z.im) :
    let x := z.re; let y := z.im
    let a := ψ (x + y) - ψ x; let b := ψ x - ψ (x - y)
    let g := ψ (x + y) - baAverage ψ x y; let d := baAverage ψ x (-y) - ψ (x - y)
    ∃ A B : ℂ →L[ℝ] ℂ, HasFDerivAt e A z ∧ HasFDerivAt e.symm B (e z) ∧
      ‖A‖ ≤ 4 * (a + b) / y ∧ ‖B‖ ≤ 3 * y / (2 * min g d) ∧
      (ψ (x + y) - ψ (x + y / 4)) / 4 ≤ g ∧ (ψ (x - y / 4) - ψ (x - y)) / 4 ≤ d ∧ 0 < min g d := by
  dsimp only
  let x := z.re; let y := z.im
  let a := ψ (x + y) - ψ x; let b := ψ x - ψ (x - y)
  let g := ψ (x + y) - baAverage ψ x y; let d := baAverage ψ x (-y) - ψ (x - y)
  obtain ⟨ha, hb, hg, hd, hga, hdb, hg4, hd4⟩ := ba_gaps hψ hm hy
  let A := baForward a b g d y
  let B := baBackward a b g d y
  have hA : HasFDerivAt e A z :=
    (scaledBA_hasFDerivAt hψ hy).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ he w)
  have hA' : HasFDerivAt e A (e.symm (e z)) := by simpa using hA
  have hLeft : Function.LeftInverse B A :=
    baBackward_leftInverse (add_pos (mul_pos ha hd) (mul_pos hb hg)).ne' hy.ne'
  have hB := HasFDerivAt.of_comp_of_leftInverse (e.symm.continuous.continuousAt)
    hA' (hasFDerivAt_id (e z)) (Eventually.of_forall fun w ↦ e.apply_symm_apply w) hLeft
  have hB' : HasFDerivAt e.symm B (e z) := by simpa using hB
  exact ⟨A, B, hA, hB', baForward_opNorm ha hb hg hd hga hdb hy,
    baBackward_opNorm ha hb hg hd hga hdb hy, hg4, hd4, lt_min hg hd⟩

end PaperLib.EuclideanSpace.KovalevLine
