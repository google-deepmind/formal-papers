module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Calculus for Constant-Curvature Space Forms

Unified radial calculus for supporting `λ`-spheres tangent to a geodesic ball of radius `s`
in a constant-curvature space form `Mⁿ(c)` (`c ∈ ℝ`, `λ > 0`, `n ≥ 2`).

## References

* Kostiantyn Drach, Kateryna Tatarko, *A complete solution to the reverse isoperimetric problem
  for $λ$-convex bodies*, arXiv:2610.40291 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SpaceForm

open Filter MeasureTheory Real Set TauCeti
open scoped Topology

private lemma cosh_sub_sinh (x : ℝ) : Real.cosh x - Real.sinh x = Real.exp (-x) := by
  rw [Real.cosh_eq, Real.sinh_eq]; ring
private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  linarith [cosh_sub_sinh x, Real.exp_pos (-x)]
private lemma monotone_tanh : Monotone Real.tanh := by
  have hd : ∀ x : ℝ, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := fun x ↦ by
    rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
    exact ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
      (by have := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith)
  exact monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ by
    rw [(hd x).deriv]; positivity
private lemma pi_div_two_sqrt_lt {c : ℝ} (hc : 0 < c) :
    Real.pi / (2 * Real.sqrt c) < Real.pi / Real.sqrt c := by
  have hk := Real.sqrt_pos.mpr hc; rw [div_lt_div_iff₀ (by positivity) hk]; nlinarith [Real.pi_pos]
private lemma sqrt_one_sub_div_sq_neg {c lam : ℝ} (hc : c < 0) (hdiff : 0 < -c - lam ^ 2) :
    Real.sqrt (1 - (lam / Real.sqrt (-c)) ^ 2) = Real.sqrt (-c - lam ^ 2) / Real.sqrt (-c) := by
  rw [← Real.sqrt_div hdiff.le, div_pow, Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  congr 1; field_simp [hc.ne]; ring

/-! ### Section 1: Fundamental Radial Parameters and Critical Radii -/

/-- First radial parameter `a(s) = cn_c(s) - λ sn_c(s)`. -/
def radialA (c lam s : ℝ) : ℝ := curvatureCosine c s - lam * curvatureSine c s
/-- Unfolding lemma for `SpaceForm.radialA`. -/
theorem radialA_def (c lam s : ℝ) :
    radialA c lam s = curvatureCosine c s - lam * curvatureSine c s := by rfl
/-- Second radial parameter `b(s) = λ cn_c(s) + c sn_c(s)`. -/
def radialB (c lam s : ℝ) : ℝ := lam * curvatureCosine c s + c * curvatureSine c s
/-- Unfolding lemma for `SpaceForm.radialB`. -/
theorem radialB_def (c lam s : ℝ) :
    radialB c lam s = lam * curvatureCosine c s + c * curvatureSine c s := by rfl
@[simp, grind =] theorem radialA_zero (c lam : ℝ) : radialA c lam 0 = 1 := by simp [radialA_def]
@[simp, grind =] theorem radialB_zero (c lam : ℝ) : radialB c lam 0 = lam := by simp [radialB_def]
/-- `a'(s) = -b(s)`. -/
theorem hasDerivAt_radialA (c lam s : ℝ) : HasDerivAt (radialA c lam) (-radialB c lam s) s :=
  ((hasDerivAt_curvatureCosine c s).sub ((hasDerivAt_curvatureSine c s).const_mul lam)).congr_deriv
    (by rw [radialB_def]; ring)
/-- `b'(s) = c a(s)`. -/
theorem hasDerivAt_radialB (c lam s : ℝ) : HasDerivAt (radialB c lam) (c * radialA c lam s) s :=
  (((hasDerivAt_curvatureCosine c s).const_mul lam).add
    ((hasDerivAt_curvatureSine c s).const_mul c)).congr_deriv (by rw [radialA_def]; ring)
/-- Continuity of `radialA c lam`. -/
theorem continuous_radialA (c lam : ℝ) : Continuous (radialA c lam) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_radialA c lam s).continuousAt
/-- Continuity of `radialB c lam`. -/
theorem continuous_radialB (c lam : ℝ) : Continuous (radialB c lam) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_radialB c lam s).continuousAt
/-- Fundamental quadratic invariant `b(s)² + c a(s)² = λ² + c`. -/
theorem radialB_sq_add_c_mul_radialA_sq (c lam s : ℝ) :
    radialB c lam s ^ 2 + c * radialA c lam s ^ 2 = lam ^ 2 + c := by
  rw [radialA_def, radialB_def]
  linear_combination (lam ^ 2 + c) * curvatureCosine_sq_add_mul_curvatureSine_sq c s

/-- Geodesic `λ`-ball radius `R_λ` when `λ² + c > 0`, characterized by `cn_c(R_λ) = λ sn_c(R_λ)`. -/
def lambdaBallRadius (c lam : ℝ) : ℝ := if 0 < c then Real.arctan (Real.sqrt c / lam) / Real.sqrt c
  else if c = 0 then 1 / lam else Real.artanh (Real.sqrt (-c) / lam) / Real.sqrt (-c)
/-- Unfolding lemma for `SpaceForm.lambdaBallRadius`. -/
theorem lambdaBallRadius_def (c lam : ℝ) :
    lambdaBallRadius c lam = if 0 < c then Real.arctan (Real.sqrt c / lam) / Real.sqrt c
      else if c = 0 then 1 / lam else Real.artanh (Real.sqrt (-c) / lam) / Real.sqrt (-c) := by rfl
/-- `0 < R_λ` whenever `λ > 0` and `λ² + c > 0`. -/
theorem lambdaBallRadius_pos {c lam : ℝ} (hlam : 0 < lam) (h : 0 < lam ^ 2 + c) :
    0 < lambdaBallRadius c lam := by
  rw [lambdaBallRadius_def]; rcases lt_trichotomy 0 c with hc | rfl | hc
  · rw [ite_eq_left hc]
    exact div_pos (Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr hc) hlam)) (Real.sqrt_pos.mpr hc)
  · simp [hlam]
  · rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne]; have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    exact div_pos (Real.artanh_pos ⟨div_pos hk hlam, (div_lt_one hlam).mpr
      ((Real.sqrt_lt' hlam).mpr (by linarith))⟩) hk
/-- In positive curvature `c > 0`, `R_λ < π / (2 √c)`. -/
theorem lambdaBallRadius_lt_pi_div_two_sqrt {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    lambdaBallRadius c lam < Real.pi / (2 * Real.sqrt c) := by
  rw [lambdaBallRadius_def, ite_eq_left hc, ← div_div]
  exact div_lt_div_of_pos_right (Real.arctan_lt_pi_div_two _) (Real.sqrt_pos.mpr hc)
/-- `a(R_λ) = 0` when `λ > 0` and `λ² + c > 0`. -/
theorem radialA_lambdaBallRadius {c lam : ℝ} (hlam : 0 < lam) (h : 0 < lam ^ 2 + c) :
    radialA c lam (lambdaBallRadius c lam) = 0 := by
  rw [radialA_def, lambdaBallRadius_def]; rcases lt_trichotomy 0 c with hc | rfl | hc
  · have hk := Real.sqrt_pos.mpr hc
    rw [ite_eq_left hc, curvatureCosine_of_pos hc, curvatureSine_of_pos hc,
      mul_div_cancel₀ _ hk.ne', Real.cos_arctan, Real.sin_arctan]
    field_simp [hk.ne', hlam.ne', (Real.sqrt_pos.mpr (by positivity)).ne']; ring
  · simp [hlam.ne']
  · have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hx : Real.sqrt (-c) / lam ∈ Ioo (-1) 1 := ⟨by linarith [div_pos hk hlam],
      (div_lt_one hlam).mpr ((Real.sqrt_lt' hlam).mpr (by linarith))⟩
    rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne, curvatureCosine_of_neg hc,
      curvatureSine_of_neg hc, mul_div_cancel₀ _ hk.ne', Real.cosh_artanh hx, Real.sinh_artanh hx]
    have hs := (Real.sqrt_pos.mpr (by have := div_pos hk hlam; have := hx.2; nlinarith)).ne'
    field_simp [hk.ne', hlam.ne', hs]; ring
/-- In the geodesic-sphere regime (`λ² + c > 0`, `λ > 0`), `a(s) = sn_c(R_λ - s) / sn_c(R_λ)`. -/
theorem radialA_eq_curvatureSine_sub_div {c lam : ℝ} (hlam : 0 < lam) (h : 0 < lam ^ 2 + c)
    (s : ℝ) : radialA c lam s =
      curvatureSine c (lambdaBallRadius c lam - s) / curvatureSine c (lambdaBallRadius c lam) := by
  have hsub : ∀ x y, curvatureSine c (x - y) =
      curvatureSine c x * curvatureCosine c y - curvatureCosine c x * curvatureSine c y := by
    intro x y; rcases lt_trichotomy 0 c with hc | rfl | hc
    · simp only [curvatureSine_of_pos hc, curvatureCosine_of_pos hc, mul_sub, Real.sin_sub]; ring
    · simp
    · simp only [curvatureSine_of_neg hc, curvatureCosine_of_neg hc, mul_sub, Real.sinh_sub]; ring
  have hSpos := curvatureSine_pos (lambdaBallRadius_pos hlam h)
    fun hc ↦ (lambdaBallRadius_lt_pi_div_two_sqrt hc lam).trans (pi_div_two_sqrt_lt hc)
  rw [hsub, sub_eq_zero.mp (radialA_lambdaBallRadius hlam h), radialA_def]; field_simp [hSpos.ne']

/-- Characteristic equidistant radius `r_λ = artanh(λ / √(-c)) / √(-c)`. -/
def equidistantCritRadius (c lam : ℝ) : ℝ := Real.artanh (lam / Real.sqrt (-c)) / Real.sqrt (-c)
/-- Unfolding lemma for `SpaceForm.equidistantCritRadius`. -/
theorem equidistantCritRadius_def (c lam : ℝ) :
    equidistantCritRadius c lam = Real.artanh (lam / Real.sqrt (-c)) / Real.sqrt (-c) := by rfl
/-- `0 < r_λ` for `c < 0` and `0 < λ < √(-c)`. -/
theorem equidistantCritRadius_pos {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) : 0 < equidistantCritRadius c lam :=
  div_pos (Real.artanh_pos ⟨div_pos hlam (Real.sqrt_pos.mpr (neg_pos.mpr hc)),
    (div_lt_one (Real.sqrt_pos.mpr (neg_pos.mpr hc))).mpr hlt⟩) (Real.sqrt_pos.mpr (neg_pos.mpr hc))
/-- Explicit hyperbolic formulas for `a(s)` and `b(s)` in the equidistant regime. -/
theorem radialA_radialB_equidistant {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) (s : ℝ) :
    radialA c lam s = Real.sqrt (-c - lam ^ 2) / Real.sqrt (-c) *
        Real.cosh (Real.sqrt (-c) * (s - equidistantCritRadius c lam)) ∧
    radialB c lam s = -Real.sqrt (-c - lam ^ 2) *
        Real.sinh (Real.sqrt (-c) * (s - equidistantCritRadius c lam)) := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hsq := Real.sq_sqrt (neg_nonneg.mpr hc.le)
  have hdiff : 0 < -c - lam ^ 2 := by nlinarith [hsq]
  have hx : lam / Real.sqrt (-c) ∈ Ioo (-1) 1 :=
    ⟨by linarith [div_pos hlam hk], (div_lt_one hk).mpr hlt⟩
  have hsd := (Real.sqrt_pos.mpr hdiff).ne'
  refine ⟨?_, ?_⟩
  · rw [radialA_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc, equidistantCritRadius_def,
      mul_sub, mul_div_cancel₀ _ hk.ne', Real.cosh_sub, Real.cosh_artanh hx, Real.sinh_artanh hx,
      sqrt_one_sub_div_sq_neg hc hdiff]; field_simp [hk.ne', hsd]
  · rw [radialB_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc, equidistantCritRadius_def,
      mul_sub, mul_div_cancel₀ _ hk.ne', Real.sinh_sub, Real.cosh_artanh hx, Real.sinh_artanh hx,
      sqrt_one_sub_div_sq_neg hc hdiff]
    field_simp [hk.ne', hsd]; linear_combination Real.sinh (Real.sqrt (-c) * s) * hsq
/-- `b(r_λ) = 0` in the equidistant regime. -/
theorem radialB_equidistantCritRadius {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) : radialB c lam (equidistantCritRadius c lam) = 0 := by
  rw [(radialA_radialB_equidistant hc hlam hlt _).2, sub_self, mul_zero, Real.sinh_zero, mul_zero]
/-- `a(r_λ) = √(-c - λ²) / √(-c)` in the equidistant regime. -/
theorem radialA_equidistantCritRadius {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) :
    radialA c lam (equidistantCritRadius c lam) = Real.sqrt (-c - lam ^ 2) / Real.sqrt (-c) := by
  rw [(radialA_radialB_equidistant hc hlam hlt _).1, sub_self, mul_zero, Real.cosh_zero, mul_one]
/-- In the equidistant regime, `0 < b(s)` for `s < r_λ`. -/
theorem radialB_pos_of_lt_equidistantCritRadius {c lam s : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) (hs : s < equidistantCritRadius c lam) : 0 < radialB c lam s := by
  rw [(radialA_radialB_equidistant hc hlam hlt s).2]
  have hdiff : 0 < -c - lam ^ 2 := by nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  have := Real.sinh_neg_iff.mpr
    (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (neg_pos.mpr hc)) (sub_neg.mpr hs))
  nlinarith [Real.sqrt_pos.mpr hdiff]
/-- In the equidistant regime, `b(s) < 0` for `s > r_λ`. -/
theorem radialB_neg_of_gt_equidistantCritRadius {c lam s : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) (hs : equidistantCritRadius c lam < s) : radialB c lam s < 0 := by
  rw [(radialA_radialB_equidistant hc hlam hlt s).2]
  have hdiff : 0 < -c - lam ^ 2 := by nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  have := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hc)) (sub_pos.mpr hs))
  nlinarith [Real.sqrt_pos.mpr hdiff]

/-- Admissible inradius predicate: `0 < s`, and `s < R_λ` when `λ² + c > 0`. -/
def AdmissibleRadius (c lam s : ℝ) : Prop := 0 < s ∧ (0 < lam ^ 2 + c → s < lambdaBallRadius c lam)
@[simp, grind =] theorem admissibleRadius_iff (c lam s : ℝ) :
    AdmissibleRadius c lam s ↔ 0 < s ∧ (0 < lam ^ 2 + c → s < lambdaBallRadius c lam) := Iff.rfl
/-- Any positive radius `s ≤ r` below an admissible radius `r` is admissible. -/
theorem admissibleRadius_of_le {c lam s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : AdmissibleRadius c lam r) : AdmissibleRadius c lam s :=
  ⟨hs, fun h ↦ lt_of_le_of_lt hsr (hr.2 h)⟩
/-- Every `(c, λ)` with `λ > 0` admits an admissible radius. -/
theorem exists_admissibleRadius {c lam : ℝ} (hlam : 0 < lam) : ∃ s, AdmissibleRadius c lam s := by
  by_cases h : 0 < lam ^ 2 + c
  · exact ⟨lambdaBallRadius c lam / 2, half_pos (lambdaBallRadius_pos hlam h),
      fun _ ↦ half_lt_self (lambdaBallRadius_pos hlam h)⟩
  · exact ⟨1, one_pos, fun h' ↦ absurd h' h⟩
/-- Non-positive radii fail `AdmissibleRadius`, witnessing non-tautology. -/
theorem exists_not_admissibleRadius (c lam : ℝ) : ∃ s, ¬ AdmissibleRadius c lam s :=
  ⟨0, fun h ↦ lt_irrefl 0 h.1⟩
/-- For every admissible `s` with `λ > 0`, `a(s) > 0`. -/
theorem radialA_pos {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) :
    0 < radialA c lam s := by
  rcases lt_trichotomy 0 (lam ^ 2 + c) with hpos | heq | hneg
  · rw [radialA_eq_curvatureSine_sub_div hlam hpos]
    exact div_pos (curvatureSine_pos (sub_pos.mpr (hs.2 hpos)) fun hc ↦ by
        linarith [lambdaBallRadius_lt_pi_div_two_sqrt hc lam, pi_div_two_sqrt_lt hc, hs.1])
      (curvatureSine_pos (lambdaBallRadius_pos hlam hpos) fun hc ↦
        (lambdaBallRadius_lt_pi_div_two_sqrt hc lam).trans (pi_div_two_sqrt_lt hc))
  · have hc : c < 0 := by nlinarith
    have hk : Real.sqrt (-c) = lam := by rw [show -c = lam ^ 2 by linarith, Real.sqrt_sq hlam.le]
    rw [radialA_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc, hk,
      mul_div_cancel₀ _ hlam.ne', cosh_sub_sinh]; exact Real.exp_pos _
  · have hc : c < 0 := by nlinarith
    rw [(radialA_radialB_equidistant hc hlam ((Real.lt_sqrt hlam.le).mpr (by linarith)) s).1]
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_pos.mpr (neg_pos.mpr hc))) (Real.cosh_pos _)
/-- When `λ² + c ≥ 0`, `b(s) > 0` for every admissible `s`. -/
theorem radialB_pos_of_add_nonneg {c lam s : ℝ} (hlam : 0 < lam) (h : 0 ≤ lam ^ 2 + c)
    (hs : AdmissibleRadius c lam s) : 0 < radialB c lam s := by
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · have hlt := (hs.2 (by positivity)).trans (lambdaBallRadius_lt_pi_div_two_sqrt hc lam)
    rw [radialB_def]; have := curvatureCosine_pos hs.1.le (fun _ ↦ hlt)
    have := curvatureSine_pos hs.1 fun _ ↦ hlt.trans (pi_div_two_sqrt_lt hc); positivity
  · simp [radialB_def, hlam]
  · rw [radialB_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc]
    have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hle : Real.sqrt (-c) ≤ lam := (Real.sqrt_le_left hlam.le).mpr (by linarith)
    have hmul : c * (Real.sinh (Real.sqrt (-c) * s) / Real.sqrt (-c)) =
        -Real.sqrt (-c) * Real.sinh (Real.sqrt (-c) * s) := by
      field_simp [hk.ne']
      linear_combination Real.sinh (Real.sqrt (-c) * s) * Real.sq_sqrt (neg_nonneg.mpr hc.le)
    rw [hmul]; have := Real.sinh_pos_iff.mpr (mul_pos hk hs.1)
    nlinarith [cosh_sub_sinh (Real.sqrt (-c) * s), Real.exp_pos (-(Real.sqrt (-c) * s))]
/-- If `b(s) ≤ 0` at an admissible `s`, then `c < 0`, `λ < √(-c)`, and `r_λ ≤ s`. -/
theorem equidistant_of_radialB_nonpos {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : radialB c lam s ≤ 0) :
    c < 0 ∧ lam < Real.sqrt (-c) ∧ equidistantCritRadius c lam ≤ s := by
  have hneg : lam ^ 2 + c < 0 :=
    lt_of_not_ge fun h ↦ (radialB_pos_of_add_nonneg hlam h hs).not_ge hb
  have hc : c < 0 := by nlinarith
  have hlt : lam < Real.sqrt (-c) := (Real.lt_sqrt hlam.le).mpr (by linarith)
  exact ⟨hc, hlt, le_of_not_gt fun h ↦
    (radialB_pos_of_lt_equidistantCritRadius hc hlam hlt h).not_ge hb⟩
/-- Whenever `b(s) ≥ 0` at an admissible `s`, `a(s) < 1`. -/
theorem radialA_lt_one_of_radialB_nonneg {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) : radialA c lam s < 1 := by
  have hstrict : StrictAntiOn (radialA c lam) (Icc 0 s) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 s) (continuous_radialA c lam).continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_radialA c lam t).deriv, neg_lt_zero]
      rcases le_or_gt 0 (lam ^ 2 + c) with hge | hneg
      · exact radialB_pos_of_add_nonneg hlam hge (admissibleRadius_of_le ht.1 ht.2.le hs)
      · have hc : c < 0 := by nlinarith
        have hlt : lam < Real.sqrt (-c) := (Real.lt_sqrt hlam.le).mpr (by linarith)
        exact radialB_pos_of_lt_equidistantCritRadius hc hlam hlt
          (ht.2.trans_le (le_of_not_gt fun h ↦
            (radialB_neg_of_gt_equidistantCritRadius hc hlam hlt h).not_ge hb))
  simpa only [radialA_zero] using
    hstrict (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
/-- In negative curvature `c < 0`, `b` is strictly decreasing on `[0, r]`. -/
theorem radialB_strictAnti_of_neg {c lam r : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hr : AdmissibleRadius c lam r) : StrictAntiOn (radialB c lam) (Icc 0 r) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 r) (continuous_radialB c lam).continuousOn fun t ht ↦ by
    rw [interior_Icc] at ht; rw [(hasDerivAt_radialB c lam t).deriv]
    exact mul_neg_of_neg_of_pos hc (radialA_pos hlam (admissibleRadius_of_le ht.1 ht.2.le hr))
/-- For `0 < s < r` with `r` admissible and `0 ≤ b(r)`, `0 < b(s)`. -/
theorem radialB_pos_of_lt {c lam s r : ℝ} (hlam : 0 < lam) (hs0 : 0 < s) (hsr : s < r)
    (hr : AdmissibleRadius c lam r) (hbr : 0 ≤ radialB c lam r) : 0 < radialB c lam s := by
  rcases le_or_gt 0 (lam ^ 2 + c) with hge | hneg
  · exact radialB_pos_of_add_nonneg hlam hge (admissibleRadius_of_le hs0 hsr.le hr)
  · linarith [radialB_strictAnti_of_neg (by nlinarith) hlam hr ⟨hs0.le, hsr.le⟩
      (right_mem_Icc.mpr hr.1.le) hsr]

/-- Angular horizon `θ_∞(s)`: `π / 2` when `b(s) ≥ 0`, else `arccos(-b(s)/(√(-c) a(s)))`. -/
def thetaMax (c lam s : ℝ) : ℝ := if radialB c lam s < 0 then
  Real.arccos (-radialB c lam s / (Real.sqrt (-c) * radialA c lam s)) else Real.pi / 2
/-- Unfolding lemma for `SpaceForm.thetaMax`. -/
theorem thetaMax_def (c lam s : ℝ) : thetaMax c lam s = if radialB c lam s < 0 then
    Real.arccos (-radialB c lam s / (Real.sqrt (-c) * radialA c lam s)) else Real.pi / 2 := by rfl
/-- When `b(s) ≥ 0`, `thetaMax c lam s = π / 2`. -/
theorem thetaMax_of_radialB_nonneg {c lam s : ℝ} (hb : 0 ≤ radialB c lam s) :
    thetaMax c lam s = Real.pi / 2 := by rw [thetaMax_def, ite_eq_right hb.not_gt]
private lemma neg_radialB_div_eq_tanh {c lam s : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) :
    -radialB c lam s / (Real.sqrt (-c) * radialA c lam s) =
      Real.tanh (Real.sqrt (-c) * (s - equidistantCritRadius c lam)) := by
  have hdiff : 0 < -c - lam ^ 2 := by nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  rw [(radialA_radialB_equidistant hc hlam hlt s).1, (radialA_radialB_equidistant hc hlam hlt s).2,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne', (Real.sqrt_pos.mpr hdiff).ne',
    (Real.cosh_pos _).ne']
/-- In the supercritical equidistant regime (`s ≥ r_λ`),
`thetaMax c lam s = arccos(tanh(√(-c) (s - r_λ)))`. -/
theorem thetaMax_equidistant {c lam s : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) (hs : equidistantCritRadius c lam ≤ s) :
    thetaMax c lam s =
      Real.arccos (Real.tanh (Real.sqrt (-c) * (s - equidistantCritRadius c lam))) := by
  rw [thetaMax_def]; rcases eq_or_lt_of_le hs with rfl | hgt
  · rw [radialB_equidistantCritRadius hc hlam hlt, ite_eq_right (lt_irrefl _)]
    simp [Real.arccos_zero]
  · rw [ite_eq_left (radialB_neg_of_gt_equidistantCritRadius hc hlam hlt hgt),
      neg_radialB_div_eq_tanh hc hlam hlt]
/-- `0 < thetaMax c lam s` for every admissible `s`. -/
theorem thetaMax_pos {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) :
    0 < thetaMax c lam s := by
  rw [thetaMax_def]; split_ifs with hb
  · obtain ⟨hc, hlt, _⟩ := equidistant_of_radialB_nonpos hlam hs hb.le
    rw [neg_radialB_div_eq_tanh hc hlam hlt]; exact Real.arccos_pos.mpr (tanh_lt_one _)
  · positivity
/-- `thetaMax c lam s ≤ π / 2` for every admissible `s`. -/
theorem thetaMax_le_pi_div_two {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) :
    thetaMax c lam s ≤ Real.pi / 2 := by
  rw [thetaMax_def]; split_ifs with hb
  · obtain ⟨hc, hlt, hsge⟩ := equidistant_of_radialB_nonpos hlam hs hb.le
    rw [neg_radialB_div_eq_tanh hc hlam hlt, Real.arccos_le_pi_div_two, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hsge))) (Real.cosh_pos _).le
  · exact le_rfl
/-- In the equidistant regime, `thetaMax c lam` is antitone on `[r_λ, ∞)`. -/
theorem thetaMax_antitone_equidistant {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hlt : lam < Real.sqrt (-c)) :
    AntitoneOn (thetaMax c lam) (Ici (equidistantCritRadius c lam)) := fun _ hs₁ _ hs₂ hle ↦ by
  rw [thetaMax_equidistant hc hlam hlt hs₁, thetaMax_equidistant hc hlam hlt hs₂]
  exact Real.arccos_le_arccos (monotone_tanh
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (Real.sqrt_nonneg _)))
/-- Cosine of `thetaMax c lam s` when `b(s) ≤ 0`. -/
theorem cos_thetaMax_of_radialB_nonpos {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : radialB c lam s ≤ 0) :
    Real.cos (thetaMax c lam s) = -radialB c lam s / (Real.sqrt (-c) * radialA c lam s) := by
  obtain ⟨hc, hlt, hsge⟩ := equidistant_of_radialB_nonpos hlam hs hb
  rw [thetaMax_equidistant hc hlam hlt hsge, neg_radialB_div_eq_tanh hc hlam hlt]
  have : 0 ≤ Real.tanh (Real.sqrt (-c) * (s - equidistantCritRadius c lam)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr
      (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hsge))) (Real.cosh_pos _).le
  exact Real.cos_arccos (by linarith) (tanh_lt_one _).le
private lemma sqrt_neg_mul_radialA_cos_add_radialB_pos {c lam s θ : ℝ} (hc : c < 0) (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    0 < Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have ha := radialA_pos hlam hs
  rcases lt_or_ge 0 (radialB c lam s) with hb | hb
  · have := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hθ.trans (thetaMax_le_pi_div_two hlam hs)⟩
    nlinarith [mul_nonneg (mul_pos hk ha).le this]
  · have hlt := hθ_lt hb; have htm_le : thetaMax c lam s ≤ Real.pi :=
      (thetaMax_le_pi_div_two hlam hs).trans (by linarith [Real.pi_pos])
    have hcos_gt := Real.strictAntiOn_cos ⟨hθ0, hlt.le.trans htm_le⟩
      ⟨(thetaMax_pos hlam hs).le, htm_le⟩ hlt
    rw [cos_thetaMax_of_radialB_nonpos hlam hs hb] at hcos_gt
    have := mul_lt_mul_of_pos_left hcos_gt (mul_pos hk ha)
    rw [mul_div_cancel₀ _ (mul_pos hk ha).ne'] at this; linarith

/-! ### Section 2: Radial Angle Cosine, Radial Length, and Fundamental Identities -/

/-- Radial angle cosine `cos φ_s(θ) = √(1 - a(s)² sin² θ)`. -/
def cosPhi (c lam s θ : ℝ) : ℝ := Real.sqrt (1 - radialA c lam s ^ 2 * Real.sin θ ^ 2)
/-- Unfolding lemma for `SpaceForm.cosPhi`. -/
theorem cosPhi_def (c lam s θ : ℝ) :
    cosPhi c lam s θ = Real.sqrt (1 - radialA c lam s ^ 2 * Real.sin θ ^ 2) := by rfl
@[simp, grind =] theorem cosPhi_zero (c lam s : ℝ) : cosPhi c lam s 0 = 1 := by simp [cosPhi_def]
private lemma continuous_cosPhi_uncurry (c lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ cosPhi c lam p.1 p.2) :=
  Real.continuous_sqrt.comp (continuous_const.sub
    ((((continuous_radialA c lam).comp continuous_fst).pow 2).mul
      ((Real.continuous_sin.comp continuous_snd).pow 2)))
private lemma one_sub_radialA_sq_mul_sin_sq_pos {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) :
    0 < 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2 := by
  have ha := radialA_pos hlam hs; rcases le_or_gt 0 (radialB c lam s) with hb | hb
  · have := radialA_lt_one_of_radialB_nonneg hlam hs hb
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  · obtain ⟨hc, _, _⟩ := equidistant_of_radialB_nonpos hlam hs hb.le
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (thetaMax_le_pi_div_two hlam hs) hθ
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      (hθ.trans ((thetaMax_le_pi_div_two hlam hs).trans (by linarith [Real.pi_pos])))
    have hsin_sq : Real.sin θ ^ 2 ≤ Real.sin (thetaMax c lam s) ^ 2 := by nlinarith
    have hval : 1 - radialA c lam s ^ 2 * Real.sin (thetaMax c lam s) ^ 2 = lam ^ 2 / (-c) := by
      rw [Real.sin_sq, cos_thetaMax_of_radialB_nonpos hlam hs hb.le, div_pow, mul_pow,
        Real.sq_sqrt (neg_nonneg.mpr hc.le)]
      field_simp [hc.ne, ha.ne']; linear_combination -radialB_sq_add_c_mul_radialA_sq c lam s
    nlinarith [sq_nonneg (radialA c lam s), div_pos (sq_pos_of_pos hlam) (neg_pos.mpr hc)]
/-- `0 < cosPhi c lam s θ` on `[0, θ_∞(s)]`. -/
theorem cosPhi_pos {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) : 0 < cosPhi c lam s θ :=
  Real.sqrt_pos.mpr (one_sub_radialA_sq_mul_sin_sq_pos hlam hs hθ0 hθ)
/-- `cosPhi c lam s θ ≤ 1`. -/
theorem cosPhi_le_one (c lam s θ : ℝ) : cosPhi c lam s θ ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (radialA c lam s * Real.sin θ)])
/-- `cosPhi c lam s θ ^ 2 = 1 - a(s)² sin² θ` on `[0, θ_∞(s)]`. -/
theorem cosPhi_sq {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) :
    cosPhi c lam s θ ^ 2 = 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2 :=
  Real.sq_sqrt (one_sub_radialA_sq_mul_sin_sq_pos hlam hs hθ0 hθ).le

/-- Closed-form radial length `ℓ_s(θ)` of a supporting `λ`-sphere at inradius `s`. -/
def radialLen (c lam s θ : ℝ) : ℝ := if 0 < c then Real.arccos
    ((c * radialA c lam s * Real.cos θ * cosPhi c lam s θ + lam * radialB c lam s) /
      (c * cosPhi c lam s θ ^ 2 + lam ^ 2)) / Real.sqrt c
  else if c = 0 then (cosPhi 0 lam s θ - radialA 0 lam s * Real.cos θ) / lam
  else Real.log ((Real.sqrt (-c) * cosPhi c lam s θ + lam) /
    (Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s)) / Real.sqrt (-c)
/-- Unfolding lemma for `SpaceForm.radialLen`. -/
theorem radialLen_def (c lam s θ : ℝ) : radialLen c lam s θ = if 0 < c then Real.arccos
      ((c * radialA c lam s * Real.cos θ * cosPhi c lam s θ + lam * radialB c lam s) /
        (c * cosPhi c lam s θ ^ 2 + lam ^ 2)) / Real.sqrt c
    else if c = 0 then (cosPhi 0 lam s θ - radialA 0 lam s * Real.cos θ) / lam
    else Real.log ((Real.sqrt (-c) * cosPhi c lam s θ + lam) /
      (Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s)) / Real.sqrt (-c) := by rfl
private def InRadialDomain (c lam s θ : ℝ) : Prop :=
  0 < 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2 ∧
  (0 < c → 0 < c * radialA c lam s * Real.cos θ * cosPhi c lam s θ + lam * radialB c lam s ∧
    0 < radialB c lam s * cosPhi c lam s θ - lam * radialA c lam s * Real.cos θ) ∧
  (c < 0 → 0 < Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s)
private lemma isOpen_inRadialDomain (c lam : ℝ) :
    IsOpen {p : ℝ × ℝ | InRadialDomain c lam p.1 p.2} := by
  have hA := (continuous_radialA c lam).comp (continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1)
  have hB := (continuous_radialB c lam).comp (continuous_fst : Continuous fun p : ℝ × ℝ ↦ p.1)
  have hC := Real.continuous_cos.comp (continuous_snd : Continuous fun p : ℝ × ℝ ↦ p.2)
  have hP := continuous_cosPhi_uncurry c lam; simp only [InRadialDomain, ofPred_and]
  refine (isOpen_lt continuous_const (continuous_const.sub ((hA.pow 2).mul
    ((Real.continuous_sin.comp continuous_snd).pow 2)))).inter (IsOpen.inter ?_ ?_)
  · by_cases hc : 0 < c
    · simp only [hc, true_imp_iff, ofPred_and]
      exact (isOpen_lt continuous_const
          (((((continuous_const.mul hA).mul hC).mul hP).add (continuous_const.mul hB)))).inter
        (isOpen_lt continuous_const ((hB.mul hP).sub ((continuous_const.mul hA).mul hC)))
    · simp [hc]
  · by_cases hc : c < 0
    · simp only [hc, true_imp_iff]
      exact isOpen_lt continuous_const (((continuous_const.mul hA).mul hC).add hB)
    · simp [hc]
private lemma c_mul_cosPhi_sq_add_lam_sq_of_pos {c lam s θ : ℝ}
    (h : 0 < 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2) :
    c * cosPhi c lam s θ ^ 2 + lam ^ 2 =
      radialB c lam s ^ 2 + c * radialA c lam s ^ 2 * Real.cos θ ^ 2 := by
  rw [show cosPhi c lam s θ ^ 2 = 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2 from Real.sq_sqrt h.le]
  linear_combination -radialB_sq_add_c_mul_radialA_sq c lam s -
    c * radialA c lam s ^ 2 * Real.sin_sq_add_cos_sq θ
private lemma inRadialDomain_of_admissible {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) : InRadialDomain c lam s θ := by
  have hrad := one_sub_radialA_sq_mul_sin_sq_pos hlam hs hθ0 hθ
  refine ⟨hrad, fun hc ↦ ?_, fun hc ↦
    sqrt_neg_mul_radialA_cos_add_radialB_pos hc hlam hs hθ0 hθ hθ_lt⟩
  have hp : 0 < cosPhi c lam s θ := Real.sqrt_pos.mpr hrad
  have hp2 : cosPhi c lam s θ ^ 2 = 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hrad.le
  have ha := radialA_pos hlam hs; have hb := radialB_pos_of_add_nonneg hlam (by positivity) hs
  have ha1 := radialA_lt_one_of_radialB_nonneg hlam hs hb.le
  have hcos := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hθ.trans (thetaMax_le_pi_div_two hlam hs)⟩
  refine ⟨by nlinarith [mul_nonneg (mul_pos (mul_pos hc ha) hp).le hcos], ?_⟩
  have hdiff : (radialB c lam s * cosPhi c lam s θ) ^ 2 - (lam * radialA c lam s * Real.cos θ) ^ 2 =
      (1 - radialA c lam s ^ 2) * (c * cosPhi c lam s θ ^ 2 + lam ^ 2) := by
    rw [c_mul_cosPhi_sq_add_lam_sq_of_pos (c := c) (lam := lam) hrad]
    linear_combination radialB c lam s ^ 2 * hp2 +
      radialA c lam s ^ 2 * Real.cos θ ^ 2 * radialB_sq_add_c_mul_radialA_sq c lam s -
      radialB c lam s ^ 2 * radialA c lam s ^ 2 * Real.sin_sq_add_cos_sq θ
  have : 0 < (1 - radialA c lam s ^ 2) * (c * cosPhi c lam s θ ^ 2 + lam ^ 2) :=
    mul_pos (by nlinarith) (by positivity)
  nlinarith [mul_pos hb hp, show 0 ≤ lam * radialA c lam s * Real.cos θ by positivity]
private lemma curvatureCosine_sine_radialLen_of_pos_dom {c lam s θ : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (hdom : InRadialDomain c lam s θ) :
    let p := cosPhi c lam s θ; let Δ := c * p ^ 2 + lam ^ 2
    let C := (c * radialA c lam s * Real.cos θ * p + lam * radialB c lam s) / Δ
    let S := (radialB c lam s * p - lam * radialA c lam s * Real.cos θ) / Δ
    0 < C ∧ C < 1 ∧ 0 < S ∧ curvatureCosine c (radialLen c lam s θ) = C ∧
      curvatureSine c (radialLen c lam s θ) = S := by
  intro p Δ C S; have hk := Real.sqrt_pos.mpr hc; have hΔ : 0 < Δ := by positivity
  have hC : 0 < C := div_pos (hdom.2.1 hc).1 hΔ; have hS : 0 < S := div_pos (hdom.2.1 hc).2 hΔ
  have hCS : C ^ 2 + c * S ^ 2 = 1 := by
    dsimp only [C, S]; field_simp [hΔ.ne']
    have := c_mul_cosPhi_sq_add_lam_sq_of_pos hdom.1; dsimp only [Δ, p] at *; nlinarith
  have hClt : C < 1 := by nlinarith [sq_pos_of_pos hS]
  have hlen : Real.sqrt c * radialLen c lam s θ = Real.arccos C := by
    rw [radialLen_def, ite_eq_left hc, mul_div_cancel₀ _ hk.ne']
  exact ⟨hC, hClt, hS,
    by rw [curvatureCosine_of_pos hc, hlen, Real.cos_arccos (by linarith) hClt.le],
    by rw [curvatureSine_of_pos hc, hlen, Real.sin_arccos,
      show 1 - C ^ 2 = (Real.sqrt c * S) ^ 2 by nlinarith [hCS, Real.sq_sqrt hc.le],
      Real.sqrt_sq (mul_pos hk hS).le, mul_div_cancel_left₀ _ hk.ne']⟩
private lemma radialLen_identities_of_dom {c lam s θ : ℝ} (hlam : 0 < lam)
    (hdom : InRadialDomain c lam s θ) :
    (curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
        lam * curvatureSine c (radialLen c lam s θ) = radialA c lam s * Real.cos θ) ∧
    (lam * curvatureCosine c (radialLen c lam s θ) +
        c * curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ = radialB c lam s) ∧
    (radialA c lam s * curvatureCosine c (radialLen c lam s θ) * Real.cos θ +
        radialB c lam s * curvatureSine c (radialLen c lam s θ) = cosPhi c lam s θ) := by
  have h12 : (curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
        lam * curvatureSine c (radialLen c lam s θ) = radialA c lam s * Real.cos θ) ∧
      (lam * curvatureCosine c (radialLen c lam s θ) +
        c * curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ = radialB c lam s) := by
    rcases lt_trichotomy 0 c with hc | rfl | hc
    · obtain ⟨_, _, _, hC, hS⟩ := curvatureCosine_sine_radialLen_of_pos_dom hc hlam hdom
      have hΔ : (c * cosPhi c lam s θ ^ 2 + lam ^ 2) ≠ 0 := by positivity
      exact ⟨by rw [hC, hS]; field_simp [hΔ]; ring, by rw [hC, hS]; field_simp [hΔ]; ring⟩
    · refine ⟨?_, by simp [radialB_def]⟩
      rw [radialLen_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        curvatureCosine_zero_left, curvatureSine_zero_left]; field_simp [hlam.ne']; ring
    · have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hsq := Real.sq_sqrt (neg_nonneg.mpr hc.le)
      have hp : 0 < cosPhi c lam s θ := Real.sqrt_pos.mpr hdom.1
      set k := Real.sqrt (-c); set p := cosPhi c lam s θ; set a := radialA c lam s
      set b := radialB c lam s; set N := k * p + lam; set D := k * a * Real.cos θ + b
      have hN : 0 < N := by positivity
      have hD : 0 < D := hdom.2.2 hc
      set E := N / D
      have hlen : k * radialLen c lam s θ = Real.log E := by
        rw [radialLen_def, ite_eq_right hc.not_gt, ite_eq_right hc.ne, mul_div_cancel₀ _ hk.ne']
      have hND : (k * p - lam) * E = k * a * Real.cos θ - b := by
        rw [← mul_div_assoc, div_eq_iff hD.ne']
        have := c_mul_cosPhi_sq_add_lam_sq_of_pos (c := c) (lam := lam) hdom.1
        dsimp only [N, D]; nlinarith [hsq]
      have hDN : (k * p + lam) * E⁻¹ = D := by
        rw [inv_div, show k * p + lam = N from rfl, mul_div_cancel₀ _ hN.ne']
      have hck : c / k = -k := by rw [div_eq_iff hk.ne']; linarith [hsq]
      rw [curvatureCosine_of_neg hc, curvatureSine_of_neg hc, hlen,
        Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hN hD)]
      refine ⟨?_, ?_⟩
      · rw [show (E + E⁻¹) / 2 * p - lam * ((E - E⁻¹) / 2 / k) =
            ((k * p - lam) * E + (k * p + lam) * E⁻¹) / (2 * k) by field_simp [hk.ne']; ring,
          hND, hDN]; dsimp only [D]; field_simp [hk.ne']; ring
      · rw [show lam * ((E + E⁻¹) / 2) + c * ((E - E⁻¹) / 2 / k) * p =
            (-(k * p - lam) * E + (k * p + lam) * E⁻¹) / 2 by
              rw [show c * ((E - E⁻¹) / 2 / k) * p = (c / k) * ((E - E⁻¹) / 2) * p by ring, hck]
              ring, neg_mul, hND, hDN]; dsimp only [D]; ring
  exact ⟨h12.1, h12.2, by
    linear_combination -curvatureCosine c (radialLen c lam s θ) * h12.1 -
      curvatureSine c (radialLen c lam s θ) * h12.2 +
      cosPhi c lam s θ * curvatureCosine_sq_add_mul_curvatureSine_sq c (radialLen c lam s θ)⟩
/-- At `θ = 0`, `ℓ_s(0) = s`. -/
theorem radialLen_zero {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) :
    radialLen c lam s 0 = s := by
  rw [radialLen_def, cosPhi_zero, Real.cos_zero]; rcases lt_trichotomy 0 c with hc | rfl | hc
  · rw [ite_eq_left hc]; have hk := Real.sqrt_pos.mpr hc
    have hnum : (c * radialA c lam s * 1 * 1 + lam * radialB c lam s) /
        (c * (1 : ℝ) ^ 2 + lam ^ 2) = Real.cos (Real.sqrt c * s) := by
      rw [radialA_def, radialB_def, curvatureCosine_of_pos hc]
      field_simp [(by positivity : (0 : ℝ) < c * 1 ^ 2 + lam ^ 2).ne']; ring
    have hks := (lt_div_iff₀ (mul_pos two_pos hk)).mp
      ((hs.2 (by positivity)).trans (lambdaBallRadius_lt_pi_div_two_sqrt hc lam))
    rw [hnum, Real.arccos_cos (mul_nonneg hk.le hs.1.le) (by linarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ hk.ne']
  · simp [radialA_def, hlam.ne']
  · rw [ite_eq_right hc.not_gt, ite_eq_right hc.ne]; have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hden : Real.sqrt (-c) * radialA c lam s * 1 + radialB c lam s =
        (Real.sqrt (-c) + lam) * Real.exp (-(Real.sqrt (-c) * s)) := by
      rw [radialA_def, radialB_def, curvatureCosine_of_neg hc, curvatureSine_of_neg hc,
        ← cosh_sub_sinh]; field_simp [hk.ne']
      linear_combination Real.sinh (Real.sqrt (-c) * s) * Real.sq_sqrt (neg_nonneg.mpr hc.le)
    rw [hden, mul_one, div_mul_eq_div_div, div_self (by positivity : Real.sqrt (-c) + lam ≠ 0),
      one_div, ← Real.exp_neg, neg_neg, Real.log_exp, mul_div_cancel_left₀ _ hk.ne']
/-- In positive curvature `c > 0`, `ℓ_s(θ) < π / (2 √c)`. -/
theorem radialLen_lt_pi_div_two_sqrt {c lam s θ : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) :
    radialLen c lam s θ < Real.pi / (2 * Real.sqrt c) := by
  have hdom := inRadialDomain_of_admissible hlam hs hθ0 hθ
    fun hb ↦ absurd (radialB_pos_of_add_nonneg hlam (by positivity) hs) hb.not_gt
  obtain ⟨hCpos, _, _, _, _⟩ := curvatureCosine_sine_radialLen_of_pos_dom hc hlam hdom
  rw [radialLen_def, ite_eq_left hc, ← div_div]
  exact div_lt_div_of_pos_right (Real.arccos_lt_pi_div_two.mpr hCpos) (Real.sqrt_pos.mpr hc)

section RadialIdentities
variable {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
  (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s)
include hlam hs hθ0 hθ hθ_lt
/-- First radial identity: `cn_c(ℓ_s(θ)) cos φ_s(θ) - λ sn_c(ℓ_s(θ)) = a(s) cos θ`. -/
theorem radialLen_identity_one :
    curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
      lam * curvatureSine c (radialLen c lam s θ) = radialA c lam s * Real.cos θ :=
  (radialLen_identities_of_dom hlam (inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt)).1
/-- Second radial identity: `λ cn_c(ℓ_s(θ)) + c sn_c(ℓ_s(θ)) cos φ_s(θ) = b(s)`. -/
theorem radialLen_identity_two :
    lam * curvatureCosine c (radialLen c lam s θ) +
      c * curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ = radialB c lam s :=
  (radialLen_identities_of_dom hlam (inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt)).2.1
/-- Third radial identity: `a(s) cn_c(ℓ_s(θ)) cos θ + b(s) sn_c(ℓ_s(θ)) = cos φ_s(θ)`. -/
theorem radialLen_identity_three :
    radialA c lam s * curvatureCosine c (radialLen c lam s θ) * Real.cos θ +
      radialB c lam s * curvatureSine c (radialLen c lam s θ) = cosPhi c lam s θ :=
  (radialLen_identities_of_dom hlam (inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt)).2.2
/-- Positivity `0 < ℓ_s(θ)` on the admissible domain. -/
theorem radialLen_pos : 0 < radialLen c lam s θ := by
  have hdom := inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · obtain ⟨_, hClt1, _, _, _⟩ := curvatureCosine_sine_radialLen_of_pos_dom hc hlam hdom
    rw [radialLen_def, ite_eq_left hc]
    exact div_pos (Real.arccos_pos.mpr hClt1) (Real.sqrt_pos.mpr hc)
  · rw [radialLen_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have := radialA_pos hlam hs; have := cosPhi_pos hlam hs hθ0 hθ
    have := radialA_lt_one_of_radialB_nonneg hlam hs
      (radialB_pos_of_add_nonneg hlam (by positivity) hs).le
    have := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hθ.trans (thetaMax_le_pi_div_two hlam hs)⟩
    have := cosPhi_sq hlam hs hθ0 hθ; have := Real.sin_sq_add_cos_sq θ
    exact div_pos (by nlinarith) hlam
  · rw [radialLen_def, ite_eq_right hc.not_gt, ite_eq_right hc.ne]
    have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hp := cosPhi_pos hlam hs hθ0 hθ
    have hD := hdom.2.2 hc
    have hblt : radialB c lam s < lam := by
      simpa only [radialB_zero] using radialB_strictAnti_of_neg hc hlam hs
        (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
    have hdiff : (Real.sqrt (-c) * cosPhi c lam s θ) ^ 2 -
        (Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s - lam) ^ 2 =
        2 * (lam - radialB c lam s) *
          (Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s) := by
      nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le),
        c_mul_cosPhi_sq_add_lam_sq_of_pos (c := c) (lam := lam) hdom.1]
    have : 0 < 2 * (lam - radialB c lam s) *
        (Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s) := by positivity
    exact div_pos (Real.log_pos ((one_lt_div hD).mpr (by nlinarith [mul_pos hk hp]))) hk
/-- `0 < sn_c(ℓ_s(θ))` on the admissible domain. -/
theorem curvatureSine_radialLen_pos : 0 < curvatureSine c (radialLen c lam s θ) :=
  curvatureSine_pos (radialLen_pos hlam hs hθ0 hθ hθ_lt) fun hc ↦
    (radialLen_lt_pi_div_two_sqrt hc hlam hs hθ0 hθ).trans (pi_div_two_sqrt_lt hc)
/-- `0 < cn_c(ℓ_s(θ))` on the admissible domain. -/
theorem curvatureCosine_radialLen_pos : 0 < curvatureCosine c (radialLen c lam s θ) :=
  curvatureCosine_pos (radialLen_pos hlam hs hθ0 hθ hθ_lt).le
    fun hc ↦ radialLen_lt_pi_div_two_sqrt hc hlam hs hθ0 hθ
end RadialIdentities

/-- At `b(s) = 0`, `sn_c(ℓ_s(θ)) = sn_c(s) / cos θ` for `θ ∈ [0, π / 2)`. -/
theorem curvatureSine_radialLen_of_radialB_eq_zero {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : radialB c lam s = 0)
    (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2) :
    curvatureSine c (radialLen c lam s θ) = curvatureSine c s / Real.cos θ := by
  have htm := thetaMax_of_radialB_nonneg hb.ge
  have hθle : θ ≤ thetaMax c lam s := by rw [htm]; exact hθ.le
  have hθlt : radialB c lam s ≤ 0 → θ < thetaMax c lam s := fun _ ↦ by rw [htm]; exact hθ
  have h2 := radialLen_identity_two hlam hs hθ0 hθle hθlt
  have h3 := radialLen_identity_three hlam hs hθ0 hθle hθlt
  rw [hb, zero_mul, add_zero] at h3; rw [hb] at h2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hp := cosPhi_pos hlam hs hθ0 hθle; have ha := radialA_pos hlam hs
  obtain ⟨hc, _, _⟩ := equidistant_of_radialB_nonpos hlam hs hb.le
  have h30 := radialLen_identity_three hlam hs le_rfl (thetaMax_pos hlam hs).le
    (fun _ ↦ thetaMax_pos hlam hs)
  rw [radialLen_zero hlam hs, Real.cos_zero, mul_one, hb, zero_mul, add_zero, cosPhi_zero] at h30
  have hprod : (-c) * radialA c lam s * curvatureSine c (radialLen c lam s θ) * Real.cos θ = lam :=
    mul_right_cancel₀ hp.ne' (by linear_combination -radialA c lam s * Real.cos θ * h2 + lam * h3)
  have h20 : lam * curvatureCosine c s + c * curvatureSine c s = 0 := by rwa [← radialB_def]
  field_simp [hcos.ne']
  exact mul_left_cancel₀ (mul_pos (neg_pos.mpr hc) ha).ne'
    (by linear_combination hprod + radialA c lam s * h20 - lam * h30)

/-! ### Section 3: Derivatives in `θ` and `s`, Monotonicity, and Horizon Blow-Up -/

/-- Derivative of `θ ↦ cos φ_s(θ)`. -/
theorem hasDerivAt_cosPhi_theta {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) :
    HasDerivAt (cosPhi c lam s)
      (-(radialA c lam s ^ 2 * Real.sin θ * Real.cos θ) / cosPhi c lam s θ) θ := by
  have h := one_sub_radialA_sq_mul_sin_sq_pos hlam hs hθ0 hθ
  refine ((Real.hasDerivAt_sqrt h.ne').comp θ (((hasDerivAt_const θ (1 : ℝ)).sub
    (((Real.hasDerivAt_sin θ).pow 2).const_mul (radialA c lam s ^ 2))))).congr_deriv ?_
  rw [cosPhi_def]; field_simp [(Real.sqrt_pos.mpr h).ne']; ring
private lemma hasDerivAt_cosPhi_s_of_dom {c lam s θ : ℝ}
    (h : 0 < 1 - radialA c lam s ^ 2 * Real.sin θ ^ 2) :
    HasDerivAt (fun s' ↦ cosPhi c lam s' θ)
      (radialA c lam s * radialB c lam s * Real.sin θ ^ 2 / cosPhi c lam s θ) s := by
  refine ((Real.hasDerivAt_sqrt h.ne').comp s (((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_radialA c lam s).pow 2).mul_const (Real.sin θ ^ 2))))).congr_deriv ?_
  rw [cosPhi_def]; field_simp [(Real.sqrt_pos.mpr h).ne']; ring
/-- Derivative of `s ↦ cos φ_s(θ)`. -/
theorem hasDerivAt_cosPhi_s {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) :
    HasDerivAt (fun s' ↦ cosPhi c lam s' θ)
      (radialA c lam s * radialB c lam s * Real.sin θ ^ 2 / cosPhi c lam s θ) s :=
  hasDerivAt_cosPhi_s_of_dom (one_sub_radialA_sq_mul_sin_sq_pos hlam hs hθ0 hθ)
private lemma continuousAt_radialLen_uncurry_of_dom {c lam s θ : ℝ} (hlam : 0 < lam)
    (hdom : InRadialDomain c lam s θ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ radialLen c lam p.1 p.2) (s, θ) := by
  have hA : Continuous (fun p : ℝ × ℝ ↦ radialA c lam p.1) :=
    (continuous_radialA c lam).comp continuous_fst
  have hB : Continuous (fun p : ℝ × ℝ ↦ radialB c lam p.1) :=
    (continuous_radialB c lam).comp continuous_fst
  have hC : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hP := continuous_cosPhi_uncurry c lam
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · simp only [radialLen_def, ite_eq_left hc]
    have hq : ContinuousAt (fun p : ℝ × ℝ ↦ (c * radialA c lam p.1 * Real.cos p.2 *
        cosPhi c lam p.1 p.2 + lam * radialB c lam p.1) / (c * cosPhi c lam p.1 p.2 ^ 2 + lam ^ 2))
        (s, θ) :=
      (((((continuous_const.mul hA).mul hC).mul hP).add (continuous_const.mul hB)).continuousAt.div
        ((continuous_const.mul (hP.pow 2)).add continuous_const).continuousAt
        (by positivity : 0 < c * cosPhi c lam s θ ^ 2 + lam ^ 2).ne')
    exact (ContinuousAt.comp (g := Real.arccos) Real.continuous_arccos.continuousAt hq).div_const _
  · simp only [radialLen_def, ite_eq_right (lt_irrefl _)]
    exact ((hP.sub (hA.mul hC)).div_const lam).continuousAt
  · simp only [radialLen_def, ite_eq_right hc.not_gt, ite_eq_right hc.ne]
    have hp : 0 < cosPhi c lam s θ := Real.sqrt_pos.mpr hdom.1
    have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hq : ContinuousAt (fun p : ℝ × ℝ ↦ (Real.sqrt (-c) * cosPhi c lam p.1 p.2 + lam) /
        (Real.sqrt (-c) * radialA c lam p.1 * Real.cos p.2 + radialB c lam p.1)) (s, θ) :=
      (((continuous_const.mul hP).add continuous_const).continuousAt.div
        (((continuous_const.mul hA).mul hC).add hB).continuousAt (hdom.2.2 hc).ne')
    exact (hq.log (div_pos (by positivity) (hdom.2.2 hc)).ne').div_const _
private lemma differentiableAt_radialLen_comp_of_dom {c lam t₀ : ℝ} {fs fθ : ℝ → ℝ}
    (hlam : 0 < lam) (hdom : InRadialDomain c lam (fs t₀) (fθ t₀))
    (hfs : DifferentiableAt ℝ fs t₀) (hfθ : DifferentiableAt ℝ fθ t₀) :
    DifferentiableAt ℝ (fun t ↦ radialLen c lam (fs t) (fθ t)) t₀ := by
  have hA := (hasDerivAt_radialA c lam (fs t₀)).differentiableAt.comp t₀ hfs
  have hB := (hasDerivAt_radialB c lam (fs t₀)).differentiableAt.comp t₀ hfs
  have hC := Real.differentiableAt_cos.comp t₀ hfθ
  have hP : DifferentiableAt ℝ (fun t ↦ cosPhi c lam (fs t) (fθ t)) t₀ :=
    (Real.hasDerivAt_sqrt hdom.1.ne').differentiableAt.comp t₀ ((differentiableAt_const (1 : ℝ)).sub
      ((hA.pow 2).mul ((Real.differentiableAt_sin.comp t₀ hfθ).pow 2)))
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · simp only [radialLen_def, ite_eq_left hc]
    obtain ⟨hCpos, hClt1, _, _, _⟩ := curvatureCosine_sine_radialLen_of_pos_dom hc hlam hdom
    have hq := ((((hA.const_mul c).mul hC).mul hP).add (hB.const_mul lam)).div
      (((hP.pow 2).const_mul c).add_const _)
      (by positivity : 0 < c * cosPhi c lam (fs t₀) (fθ t₀) ^ 2 + lam ^ 2).ne'
    exact ((Real.differentiableAt_arccos.mpr ⟨by linarith, hClt1.ne⟩).comp t₀ hq).div_const _
  · simp only [radialLen_def, ite_eq_right (lt_irrefl _)]
    exact (hP.sub (hA.mul hC)).div_const lam
  · simp only [radialLen_def, ite_eq_right hc.not_gt, ite_eq_right hc.ne]
    have hp : 0 < cosPhi c lam (fs t₀) (fθ t₀) := Real.sqrt_pos.mpr hdom.1
    have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    exact ((((hP.const_mul _).add_const _).div (((hA.const_mul _).mul hC).add hB)
      (hdom.2.2 hc).ne').log (div_pos (by positivity) (hdom.2.2 hc)).ne').div_const _
private lemma hasDerivAt_radialLen_s_of_dom {c lam s θ : ℝ} (hlam : 0 < lam)
    (hdom : InRadialDomain c lam s θ) :
    HasDerivAt (fun s' ↦ radialLen c lam s' θ)
      (Real.cos θ + radialA c lam s * curvatureCosine c (radialLen c lam s θ) *
        Real.sin θ ^ 2 / cosPhi c lam s θ) s := by
  have hl' : HasDerivAt (fun s' ↦ radialLen c lam s' θ)
      (deriv (fun s' ↦ radialLen c lam s' θ) s) s := by
    simpa only [id_eq] using (differentiableAt_radialLen_comp_of_dom (fs := id) (fθ := fun _ ↦ θ)
      hlam hdom differentiableAt_id (differentiableAt_const θ)).hasDerivAt
  have heq := (((((hasDerivAt_radialA c lam s).mul
      ((hasDerivAt_curvatureCosine c _).comp s hl')).mul_const (Real.cos θ)).add
      ((hasDerivAt_radialB c lam s).mul ((hasDerivAt_curvatureSine c _).comp s hl')))).unique
      ((hasDerivAt_cosPhi_s_of_dom hdom.1).congr_of_eventuallyEq (Filter.eventually_of_mem
        (((isOpen_inRadialDomain c lam).preimage (continuous_id.prodMk continuous_const)).mem_nhds
          hdom) fun _ hs' ↦ (radialLen_identities_of_dom hlam hs').2.2))
  simp only [Function.comp_apply] at heq
  obtain ⟨h1, h2, h3⟩ := radialLen_identities_of_dom hlam hdom
  have hp : 0 < cosPhi c lam s θ := Real.sqrt_pos.mpr hdom.1
  have hmul := congrArg (· * cosPhi c lam s θ) heq; rw [div_mul_cancel₀ _ hp.ne'] at hmul
  set C := curvatureCosine c (radialLen c lam s θ); set S := curvatureSine c (radialLen c lam s θ)
  set a := radialA c lam s; set b := radialB c lam s; set p := cosPhi c lam s θ
  have hderiv : deriv (fun s' ↦ radialLen c lam s' θ) s =
      Real.cos θ + a * C * Real.sin θ ^ 2 / p := by
    have hdp := mul_left_cancel₀ hlam.ne' (show lam * (deriv (fun s' ↦ radialLen c lam s' θ) s *
        p) = lam * (Real.cos θ * p + a * C * Real.sin θ ^ 2) by
        linear_combination hmul + deriv (fun s' ↦ radialLen c lam s' θ) s * p *
          (C * h2 - c * S * h1 - lam * curvatureCosine_sq_add_mul_curvatureSine_sq c _) +
          b * Real.cos θ * h1 - a * h2 + a * b * Real.sin_sq_add_cos_sq θ +
          lam * Real.cos θ * h3 - lam * a * C * Real.sin_sq_add_cos_sq θ)
    field_simp [hp.ne']; linarith
  rwa [← hderiv]

section RadialDerivs
variable {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
  (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s)
include hlam hs hθ0 hθ hθ_lt
/-- Derivative of `θ ↦ ℓ_s(θ)`: `ℓ_s'(θ) = a(s) sn_c(ℓ_s(θ)) sin θ / cos φ_s(θ)`. -/
theorem hasDerivAt_radialLen_theta :
    HasDerivAt (radialLen c lam s)
      (radialA c lam s * curvatureSine c (radialLen c lam s θ) * Real.sin θ /
        cosPhi c lam s θ) θ := by
  have hdom := inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt
  have hl' : HasDerivAt (radialLen c lam s) (deriv (radialLen c lam s) θ) θ := by
    simpa only [id_eq] using (differentiableAt_radialLen_comp_of_dom (fs := fun _ ↦ s) (fθ := id)
      hlam hdom (differentiableAt_const s) differentiableAt_id).hasDerivAt
  have heq := (((((hasDerivAt_curvatureCosine c _).comp θ hl').const_mul (radialA c lam s)).mul
      (Real.hasDerivAt_cos θ)).add (((hasDerivAt_curvatureSine c _).comp θ hl').const_mul
      (radialB c lam s))).unique ((hasDerivAt_cosPhi_theta hlam hs hθ0 hθ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (((isOpen_inRadialDomain c lam).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hdom)
        fun _ ht ↦ (radialLen_identities_of_dom hlam ht).2.2))
  simp only [Function.comp_apply] at heq
  obtain ⟨h1, h2, _⟩ := radialLen_identities_of_dom hlam hdom; have hp := cosPhi_pos hlam hs hθ0 hθ
  have hmul := congrArg (· * cosPhi c lam s θ) heq; rw [div_mul_cancel₀ _ hp.ne'] at hmul
  have hderiv : deriv (radialLen c lam s) θ =
      radialA c lam s * curvatureSine c (radialLen c lam s θ) * Real.sin θ / cosPhi c lam s θ :=
    (eq_div_iff hp.ne').mpr (mul_left_cancel₀ hlam.ne' (by
      linear_combination hmul + deriv (radialLen c lam s) θ * cosPhi c lam s θ *
        (curvatureCosine c (radialLen c lam s θ) * h2 -
          c * curvatureSine c (radialLen c lam s θ) * h1 -
          lam * curvatureCosine_sq_add_mul_curvatureSine_sq c (radialLen c lam s θ)) +
        radialA c lam s * Real.sin θ * h1))
  rwa [← hderiv]
/-- Derivative of `s ↦ ℓ_s(θ)`: `∂_s ℓ_s(θ) = cos θ + a(s) cn_c(ℓ_s(θ)) sin² θ / cos φ_s(θ)`. -/
theorem hasDerivAt_radialLen_s :
    HasDerivAt (fun s' ↦ radialLen c lam s' θ)
      (Real.cos θ + radialA c lam s * curvatureCosine c (radialLen c lam s θ) *
        Real.sin θ ^ 2 / cosPhi c lam s θ) s :=
  hasDerivAt_radialLen_s_of_dom hlam (inRadialDomain_of_admissible hlam hs hθ0 hθ hθ_lt)
end RadialDerivs

private lemma deriv_radialLen_theta_pos {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 < θ) (hθ : θ < thetaMax c lam s) :
    0 < deriv (radialLen c lam s) θ := by
  rw [(hasDerivAt_radialLen_theta hlam hs hθ0.le hθ.le (fun _ ↦ hθ)).deriv]
  have := Real.sin_pos_of_pos_of_lt_pi hθ0
    (hθ.trans_le ((thetaMax_le_pi_div_two hlam hs).trans (by linarith [Real.pi_pos])))
  have := radialA_pos hlam hs; have := cosPhi_pos hlam hs hθ0.le hθ.le
  have := curvatureSine_radialLen_pos hlam hs hθ0.le hθ.le (fun _ ↦ hθ); positivity
/-- Strict monotonicity of `θ ↦ ℓ_s(θ)` on `[0, θ_∞(s))`. -/
theorem radialLen_strictMono_theta_Ico {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) :
    StrictMonoOn (radialLen c lam s) (Ico 0 (thetaMax c lam s)) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 (thetaMax c lam s))
    (fun _ hθ ↦ (hasDerivAt_radialLen_theta hlam hs hθ.1 hθ.2.le
      (fun _ ↦ hθ.2)).continuousAt.continuousWithinAt)
    fun _ hθ ↦ by rw [interior_Ico] at hθ; exact deriv_radialLen_theta_pos hlam hs hθ.1 hθ.2
/-- Strict monotonicity of `θ ↦ ℓ_s(θ)` on `[0, π / 2]` when `b(s) > 0`. -/
theorem radialLen_strictMono_theta {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s) :
    StrictMonoOn (radialLen c lam s) (Icc 0 (Real.pi / 2)) := by
  have htm := thetaMax_of_radialB_nonneg hb.le
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun _ hθ ↦ (hasDerivAt_radialLen_theta hlam hs hθ.1 (by rw [htm]; exact hθ.2)
      (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt) fun _ hθ ↦ by
    rw [interior_Icc] at hθ; exact deriv_radialLen_theta_pos hlam hs hθ.1 (by rw [htm]; exact hθ.2)
/-- `s ≤ ℓ_s(θ)` everywhere on the admissible domain. -/
theorem radialLen_ge {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) : s ≤ radialLen c lam s θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · rw [radialLen_zero hlam hs]
  · refine (radialLen_zero hlam hs).symm.trans_le ?_
    rcases lt_or_ge 0 (radialB c lam s) with hb | hb
    · exact (radialLen_strictMono_theta hlam hs hb ⟨le_rfl, by positivity⟩
        ⟨hθ0, by rwa [← thetaMax_of_radialB_nonneg hb.le]⟩ hpos).le
    · exact (radialLen_strictMono_theta_Ico hlam hs ⟨le_rfl, thetaMax_pos hlam hs⟩
        ⟨hθ0, hθ_lt hb⟩ hpos).le
/-- Blow-up at the angular horizon: when `b(s) ≤ 0`, `ℓ_s(θ) → +∞` as `θ → θ_∞(s)⁻`. -/
theorem tendsto_radialLen_thetaMax {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : radialB c lam s ≤ 0) :
    Tendsto (radialLen c lam s) (𝓝[<] (thetaMax c lam s)) atTop := by
  obtain ⟨hc, _, _⟩ := equidistant_of_radialB_nonpos hlam hs hb
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have ha := radialA_pos hlam hs
  have htm := thetaMax_pos hlam hs
  have hN_pos : 0 < Real.sqrt (-c) * cosPhi c lam s (thetaMax c lam s) + lam := by
    have := cosPhi_pos hlam hs htm.le le_rfl; positivity
  have hD_val : Real.sqrt (-c) * radialA c lam s * Real.cos (thetaMax c lam s) +
      radialB c lam s = 0 := by
    rw [cos_thetaMax_of_radialB_nonpos hlam hs hb, mul_div_cancel₀ _ (mul_pos hk ha).ne']; ring
  have hD_zero : Tendsto (fun θ ↦ Real.sqrt (-c) * radialA c lam s * Real.cos θ + radialB c lam s)
      (𝓝[<] (thetaMax c lam s)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      simpa only [hD_val] using ((show Continuous (fun θ ↦ Real.sqrt (-c) * radialA c lam s *
        Real.cos θ + radialB c lam s) from (continuous_const.mul Real.continuous_cos).add
        continuous_const).continuousAt (x := thetaMax c lam s)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT htm) fun θ hθ ↦
        sqrt_neg_mul_radialA_cos_add_radialB_pos hc hlam hs hθ.1.le hθ.2.le (fun _ ↦ hθ.2))
  have hN_lim : Tendsto (fun θ ↦ Real.sqrt (-c) * cosPhi c lam s θ + lam)
      (𝓝[<] (thetaMax c lam s)) (𝓝 (Real.sqrt (-c) * cosPhi c lam s (thetaMax c lam s) + lam)) :=
    (((continuous_const.mul ((continuous_cosPhi_uncurry c lam).comp
      (continuous_const.prodMk continuous_id))).add continuous_const).continuousAt
      (x := thetaMax c lam s)).tendsto.mono_left nhdsWithin_le_nhds
  exact ((Real.tendsto_log_atTop.comp (hN_lim.pos_mul_atTop hN_pos
    (tendsto_inv_nhdsGT_zero.comp hD_zero))).atTop_div_const hk).congr fun θ ↦ by
    simp only [Function.comp_apply, radialLen_def, ite_eq_right hc.not_gt, ite_eq_right hc.ne,
      div_eq_mul_inv]

/-! ### Section 4: Area Density, Volume Density, and Ratio Monotonicity -/

/-- Boundary area density `A_s(θ) = sn_c(ℓ_s(θ))^{n - 1} / cos φ_s(θ)`. -/
def areaDensity (n : ℕ) (c lam s θ : ℝ) : ℝ :=
  curvatureSine c (radialLen c lam s θ) ^ (n - 1) / cosPhi c lam s θ
/-- Unfolding lemma for `SpaceForm.areaDensity`. -/
theorem areaDensity_def (n : ℕ) (c lam s θ : ℝ) : areaDensity n c lam s θ =
    curvatureSine c (radialLen c lam s θ) ^ (n - 1) / cosPhi c lam s θ := by rfl
/-- At `θ = 0`, `A_s(0) = sn_c(s)^{n - 1}`. -/
theorem areaDensity_zero {n : ℕ} {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) : areaDensity n c lam s 0 = curvatureSine c s ^ (n - 1) := by
  rw [areaDensity_def, radialLen_zero hlam hs, cosPhi_zero, div_one]
/-- Positivity of `areaDensity`. -/
theorem areaDensity_pos {n : ℕ} {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) : 0 < areaDensity n c lam s θ :=
  div_pos (pow_pos (curvatureSine_radialLen_pos hlam hs hθ0 hθ hθ_lt) _)
    (cosPhi_pos hlam hs hθ0 hθ)
/-- Volume density `V_s(θ) = ∫_0^{ℓ_s(θ)} sn_c(t)^{n - 1} dt`. -/
def volDensity (n : ℕ) (c lam s θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(radialLen c lam s θ), curvatureSine c t ^ (n - 1)
/-- Unfolding lemma for `SpaceForm.volDensity`. -/
theorem volDensity_def (n : ℕ) (c lam s θ : ℝ) : volDensity n c lam s θ =
    ∫ t in (0 : ℝ)..(radialLen c lam s θ), curvatureSine c t ^ (n - 1) := by rfl
private lemma hasDerivAt_volIntegral (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, curvatureSine c t ^ (n - 1))
      (curvatureSine c x ^ (n - 1)) x := by
  have hcont := (contDiff_curvatureSine c).continuous.pow (n - 1)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
/-- Derivative ratio
`R_s(θ) = sn_c(ℓ_s(θ)) cos² φ_s(θ) / (n cn_c(ℓ_s(θ)) cos φ_s(θ) - λ sn_c(ℓ_s(θ)))`. -/
def ratioFn (n : ℕ) (c lam s θ : ℝ) : ℝ :=
  curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ ^ 2 /
    ((n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
      lam * curvatureSine c (radialLen c lam s θ))
/-- Unfolding lemma for `SpaceForm.ratioFn`. -/
theorem ratioFn_def (n : ℕ) (c lam s θ : ℝ) :
    ratioFn n c lam s θ = curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ ^ 2 /
      ((n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
        lam * curvatureSine c (radialLen c lam s θ)) := by rfl
/-- Derivative of `θ ↦ V_s(θ)`. -/
theorem hasDerivAt_volDensity_theta {n : ℕ} (hn : 1 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    HasDerivAt (volDensity n c lam s)
      (radialA c lam s * curvatureSine c (radialLen c lam s θ) ^ n * Real.sin θ /
        cosPhi c lam s θ) θ := by
  refine ((hasDerivAt_volIntegral n c _).comp θ
    (hasDerivAt_radialLen_theta hlam hs hθ0 hθ hθ_lt)).congr_deriv ?_
  field_simp [(cosPhi_pos hlam hs hθ0 hθ).ne']
  linear_combination radialA c lam s * Real.sin θ *
    pow_sub_one_mul (by omega : n ≠ 0) (curvatureSine c (radialLen c lam s θ))

section RatioDom
variable {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s)
  (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s) (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s)
include hn hlam hs hθ0 hθ hθ_lt
/-- Positivity of the denominator of `ratioFn` for `n ≥ 2`. -/
theorem ratioDenom_pos :
    0 < (n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
      lam * curvatureSine c (radialLen c lam s θ) := by
  have h1 := radialLen_identity_one hlam hs hθ0 hθ hθ_lt
  have hC := curvatureCosine_radialLen_pos hlam hs hθ0 hθ hθ_lt
  have hp := cosPhi_pos hlam hs hθ0 hθ; have ha := radialA_pos hlam hs
  have hcos := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], hθ.trans (thetaMax_le_pi_div_two hlam hs)⟩
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [mul_pos hC hp, mul_nonneg ha.le hcos]
/-- Positivity of `ratioFn` for `n ≥ 2`. -/
theorem ratioFn_pos : 0 < ratioFn n c lam s θ :=
  div_pos (mul_pos (curvatureSine_radialLen_pos hlam hs hθ0 hθ hθ_lt)
    (sq_pos_of_pos (cosPhi_pos hlam hs hθ0 hθ))) (ratioDenom_pos hn hlam hs hθ0 hθ hθ_lt)
/-- Derivative of `θ ↦ A_s(θ)`. -/
theorem hasDerivAt_areaDensity_theta :
    HasDerivAt (areaDensity n c lam s)
      (radialA c lam s * curvatureSine c (radialLen c lam s θ) ^ (n - 1) * Real.sin θ /
        cosPhi c lam s θ ^ 3 *
        ((n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
          lam * curvatureSine c (radialLen c lam s θ))) θ := by
  have hp := (cosPhi_pos hlam hs hθ0 hθ).ne'
  refine ((((hasDerivAt_curvatureSine c _).comp θ
    (hasDerivAt_radialLen_theta hlam hs hθ0 hθ hθ_lt)).pow (n - 1)).div
    (hasDerivAt_cosPhi_theta hlam hs hθ0 hθ) hp).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hp]
  linear_combination ((n : ℝ) - 1) * curvatureCosine c (radialLen c lam s θ) * radialA c lam s *
      Real.sin θ * cosPhi c lam s θ *
      pow_sub_one_mul (by omega : n - 1 ≠ 0) (curvatureSine c (radialLen c lam s θ)) -
    radialA c lam s * curvatureSine c (radialLen c lam s θ) ^ (n - 1) * Real.sin θ *
      radialLen_identity_one hlam hs hθ0 hθ hθ_lt
/-- Identity `V_s'(θ) = R_s(θ) A_s'(θ)`. -/
theorem volDensity_deriv_eq_ratioFn_mul_areaDensity_deriv :
    deriv (volDensity n c lam s) θ = ratioFn n c lam s θ * deriv (areaDensity n c lam s) θ := by
  rw [(hasDerivAt_volDensity_theta (by omega) hlam hs hθ0 hθ hθ_lt).deriv,
    (hasDerivAt_areaDensity_theta hn hlam hs hθ0 hθ hθ_lt).deriv, ratioFn_def]
  set D := (n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
    lam * curvatureSine c (radialLen c lam s θ)
  have hD : D ≠ 0 := (ratioDenom_pos hn hlam hs hθ0 hθ hθ_lt).ne'
  field_simp [(cosPhi_pos hlam hs hθ0 hθ).ne', hD]
  linear_combination -radialA c lam s * Real.sin θ *
    pow_sub_one_mul (by omega : n ≠ 0) (curvatureSine c (radialLen c lam s θ))
/-- Derivative of `θ ↦ R_s(θ)`. -/
theorem hasDerivAt_ratioFn_theta :
    HasDerivAt (ratioFn n c lam s)
      (radialA c lam s * curvatureSine c (radialLen c lam s θ) ^ 2 * Real.sin θ /
        ((n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
          lam * curvatureSine c (radialLen c lam s θ)) ^ 2 *
        ((n : ℝ) * radialB c lam s * cosPhi c lam s θ +
          2 * lam * radialA c lam s * Real.cos θ)) θ := by
  have hl' := hasDerivAt_radialLen_theta hlam hs hθ0 hθ hθ_lt
  have hp' := hasDerivAt_cosPhi_theta hlam hs hθ0 hθ
  have hS' := (hasDerivAt_curvatureSine c _).comp θ hl'
  have hden := (ratioDenom_pos hn hlam hs hθ0 hθ hθ_lt).ne'
  refine ((hS'.mul (hp'.pow 2)).div
    (((((hasDerivAt_curvatureCosine c _).comp θ hl').const_mul (n : ℝ)).mul hp').sub
      (hS'.const_mul lam)) hden).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
  set D := (n : ℝ) * curvatureCosine c (radialLen c lam s θ) * cosPhi c lam s θ -
    lam * curvatureSine c (radialLen c lam s θ)
  have hD : D ≠ 0 := hden
  field_simp [(cosPhi_pos hlam hs hθ0 hθ).ne', hD]
  linear_combination (n : ℝ) * radialA c lam s * curvatureSine c (radialLen c lam s θ) *
      cosPhi c lam s θ ^ 3 * Real.sin θ * curvatureCosine_sq_add_mul_curvatureSine_sq c _ -
    (n : ℝ) * radialA c lam s * curvatureSine c (radialLen c lam s θ) * cosPhi c lam s θ ^ 2 *
      Real.sin θ * radialLen_identity_three hlam hs hθ0 hθ hθ_lt
/-- Derivative of `s ↦ A_s(θ)`. -/
theorem hasDerivAt_areaDensity_s :
    HasDerivAt (fun s' ↦ areaDensity n c lam s' θ)
      (((n : ℝ) - 1) * curvatureCosine c (radialLen c lam s θ) *
          curvatureSine c (radialLen c lam s θ) ^ (n - 2) / cosPhi c lam s θ * Real.cos θ +
        radialA c lam s * curvatureSine c (radialLen c lam s θ) ^ (n - 2) *
          Real.sin θ ^ 2 / cosPhi c lam s θ ^ 2 *
          (((n : ℝ) - 1) * curvatureCosine c (radialLen c lam s θ) ^ 2 -
            radialB c lam s * curvatureSine c (radialLen c lam s θ) / cosPhi c lam s θ)) s := by
  have hp := (cosPhi_pos hlam hs hθ0 hθ).ne'
  refine ((((hasDerivAt_curvatureSine c _).comp s
    (hasDerivAt_radialLen_s hlam hs hθ0 hθ hθ_lt)).pow (n - 1)).div
    (hasDerivAt_cosPhi_s hlam hs hθ0 hθ) hp).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_one, show n - 2 = n - 1 - 1 by omega]; field_simp [hp]
  linear_combination radialA c lam s * radialB c lam s * Real.sin θ ^ 2 *
    pow_sub_one_mul (by omega : n - 1 ≠ 0) (curvatureSine c (radialLen c lam s θ))
end RatioDom

/-- Positivity of `A_s'(θ)` for `0 < θ`. -/
theorem deriv_areaDensity_pos {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 < θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    0 < deriv (areaDensity n c lam s) θ := by
  rw [(hasDerivAt_areaDensity_theta hn hlam hs hθ0.le hθ hθ_lt).deriv]
  have := radialA_pos hlam hs; have := curvatureSine_radialLen_pos hlam hs hθ0.le hθ hθ_lt
  have := cosPhi_pos hlam hs hθ0.le hθ; have := ratioDenom_pos hn hlam hs hθ0.le hθ hθ_lt
  have := Real.sin_pos_of_pos_of_lt_pi hθ0
    (hθ.trans_lt ((thetaMax_le_pi_div_two hlam hs).trans_lt (by linarith [Real.pi_pos])))
  positivity
private lemma deriv_ratioFn_pos {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < deriv (ratioFn n c lam s) θ := by
  have htm := thetaMax_of_radialB_nonneg hb
  have hle : θ ≤ thetaMax c lam s := by rw [htm]; exact hθ.2.le
  have hlt : radialB c lam s ≤ 0 → θ < thetaMax c lam s := fun _ ↦ by rw [htm]; exact hθ.2
  rw [(hasDerivAt_ratioFn_theta hn hlam hs hθ.1.le hle hlt).deriv]
  have := radialA_pos hlam hs; have := cosPhi_pos hlam hs hθ.1.le hle
  have := curvatureSine_radialLen_pos hlam hs hθ.1.le hle hlt
  have := ratioDenom_pos hn hlam hs hθ.1.le hle hlt
  have := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩; positivity
/-- Strict monotonicity of `θ ↦ R_s(θ)` on `[0, π / 2]` when `b(s) > 0`. -/
theorem strictMonoOn_ratioFn {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s) :
    StrictMonoOn (ratioFn n c lam s) (Icc 0 (Real.pi / 2)) := by
  have htm := thetaMax_of_radialB_nonneg hb.le
  exact strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun _ hθ ↦ (hasDerivAt_ratioFn_theta hn hlam hs hθ.1 (by rw [htm]; exact hθ.2)
      (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt)
    fun _ hθ ↦ by rw [interior_Icc] at hθ; exact deriv_ratioFn_pos hn hlam hs hb.le hθ
/-- Strict monotonicity of `θ ↦ R_s(θ)` on `[0, π / 2)` when `b(s) ≥ 0`. -/
theorem strictMonoOn_ratioFn_Ico {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) :
    StrictMonoOn (ratioFn n c lam s) (Ico 0 (Real.pi / 2)) := by
  have htm := thetaMax_of_radialB_nonneg hb
  exact strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
    (fun _ hθ ↦ (hasDerivAt_ratioFn_theta hn hlam hs hθ.1 (by rw [htm]; exact hθ.2.le)
      (fun _ ↦ by rw [htm]; exact hθ.2)).continuousAt.continuousWithinAt)
    fun _ hθ ↦ by rw [interior_Ico] at hθ; exact deriv_ratioFn_pos hn hlam hs hb hθ

/-! ### Section 5: Threshold Variation, Cutoff Functionals, and Volume Monotonicity -/

/-- Derivative of `s ↦ V_s(θ)`. -/
theorem hasDerivAt_volDensity_s {n : ℕ} {c lam s θ : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ thetaMax c lam s)
    (hθ_lt : radialB c lam s ≤ 0 → θ < thetaMax c lam s) :
    HasDerivAt (fun s' ↦ volDensity n c lam s' θ)
      (curvatureSine c (radialLen c lam s θ) ^ (n - 1) *
        (Real.cos θ + radialA c lam s * curvatureCosine c (radialLen c lam s θ) *
          Real.sin θ ^ 2 / cosPhi c lam s θ)) s :=
  (hasDerivAt_volIntegral n c _).comp s (hasDerivAt_radialLen_s hlam hs hθ0 hθ hθ_lt)
/-- When `b(s) ≤ 0`, `∂_s A_s(θ) > 0` for every `θ ∈ [0, θ_∞(s))`. -/
theorem deriv_areaDensity_s_pos_of_radialB_nonpos {n : ℕ} (hn : 2 ≤ n) {c lam s θ : ℝ}
    (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) (hb : radialB c lam s ≤ 0)
    (hθ0 : 0 ≤ θ) (hθ : θ < thetaMax c lam s) :
    0 < deriv (fun s' ↦ areaDensity n c lam s' θ) s := by
  rw [(hasDerivAt_areaDensity_s hn hlam hs hθ0 hθ.le (fun _ ↦ hθ)).deriv]
  have := radialA_pos hlam hs; have hp := cosPhi_pos hlam hs hθ0 hθ.le
  have := curvatureCosine_radialLen_pos hlam hs hθ0 hθ.le (fun _ ↦ hθ)
  have hS := curvatureSine_radialLen_pos hlam hs hθ0 hθ.le (fun _ ↦ hθ)
  have := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], hθ.trans_le (thetaMax_le_pi_div_two hlam hs)⟩
  have : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have : 0 ≤ ((n : ℝ) - 1) * curvatureCosine c (radialLen c lam s θ) ^ 2 -
      radialB c lam s * curvatureSine c (radialLen c lam s θ) / cosPhi c lam s θ :=
    sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hb hS.le)
      hp.le).trans (by positivity))
  positivity
/-- Equidistant threshold slope bound: `0 < R_{r_λ}(T) < λ / ((n - 1) (-c))` for `T ∈ [0, π/2)`. -/
theorem ratioFn_equidistantCritRadius_lt {n : ℕ} (hn : 2 ≤ n) {c lam T : ℝ} (hc : c < 0)
    (hlam : 0 < lam) (hlt : lam < Real.sqrt (-c)) (hT0 : 0 ≤ T) (hT : T < Real.pi / 2) :
    0 < ratioFn n c lam (equidistantCritRadius c lam) T ∧
      ratioFn n c lam (equidistantCritRadius c lam) T < lam / (((n : ℝ) - 1) * (-c)) := by
  have hsq := Real.sq_sqrt (neg_nonneg.mpr hc.le); have hdiff : 0 < -c - lam ^ 2 := by nlinarith
  have hr_adm : AdmissibleRadius c lam (equidistantCritRadius c lam) :=
    ⟨equidistantCritRadius_pos hc hlam hlt, fun h ↦ by linarith⟩
  have hb0 := radialB_equidistantCritRadius hc hlam hlt
  have htm := thetaMax_of_radialB_nonneg hb0.ge
  have hTle : T ≤ thetaMax c lam (equidistantCritRadius c lam) := by rw [htm]; exact hT.le
  have hTlt : radialB c lam (equidistantCritRadius c lam) ≤ 0 →
      T < thetaMax c lam (equidistantCritRadius c lam) := fun _ ↦ by rw [htm]; exact hT
  refine ⟨ratioFn_pos hn hlam hr_adm hT0 hTle hTlt, ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hden := ratioDenom_pos hn hlam hr_adm hT0 hTle hTlt
  have hS := curvatureSine_radialLen_pos hlam hr_adm hT0 hTle hTlt
  have h2 := radialLen_identity_two hlam hr_adm hT0 hTle hTlt; rw [hb0] at h2
  have hp2 : (-c) * cosPhi c lam (equidistantCritRadius c lam) T ^ 2 - lam ^ 2 =
      (-c - lam ^ 2) * Real.cos T ^ 2 := by
    rw [cosPhi_sq hlam hr_adm hT0 hTle, radialA_equidistantCritRadius hc hlam hlt, div_pow,
      Real.sq_sqrt hdiff.le, hsq]; field_simp [hc.ne]
    linear_combination -((-c - lam ^ 2) * Real.sin_sq_add_cos_sq T)
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hT⟩
  rw [ratioFn_def, div_lt_div_iff₀ hden (mul_pos hn1 (neg_pos.mpr hc))]
  have hpos : 0 < curvatureSine c (radialLen c lam (equidistantCritRadius c lam) T) *
      ((-c) * cosPhi c lam (equidistantCritRadius c lam) T ^ 2 - lam ^ 2) := by rw [hp2]; positivity
  linear_combination hpos - (n : ℝ) * cosPhi c lam (equidistantCritRadius c lam) T * h2
/-- Equidistant threshold variation: for `c < 0`, `0 < λ < √(-c)`, `r_λ ≤ r`, `T ∈ [0, π/2)`,
and `θ ∈ [0, θ_∞(r))`, `s ↦ V_s(θ) - R_{r_λ}(T) A_s(θ)` is strictly increasing on `[r_λ, r]`. -/
theorem strictMonoOn_volDensity_sub_ratioFn_mul_areaDensity {n : ℕ} (hn : 2 ≤ n)
    {c lam r T θ : ℝ} (hc : c < 0) (hlam : 0 < lam) (hlt : lam < Real.sqrt (-c))
    (hr : equidistantCritRadius c lam ≤ r) (hT0 : 0 ≤ T) (hT : T < Real.pi / 2)
    (hθ0 : 0 ≤ θ) (hθ : θ < thetaMax c lam r) :
    StrictMonoOn (fun s ↦ volDensity n c lam s θ -
      ratioFn n c lam (equidistantCritRadius c lam) T * areaDensity n c lam s θ)
      (Icc (equidistantCritRadius c lam) r) := by
  have hsq := Real.sq_sqrt (neg_nonneg.mpr hc.le)
  have hRlt := (ratioFn_equidistantCritRadius_lt hn hc hlam hlt hT0 hT).2
  set R := ratioFn n c lam (equidistantCritRadius c lam) T; set K := lam / (((n : ℝ) - 1) * (-c))
  have hadm : ∀ s ∈ Icc (equidistantCritRadius c lam) r,
      AdmissibleRadius c lam s ∧ radialB c lam s ≤ 0 ∧ θ < thetaMax c lam s := fun s hs ↦
    ⟨⟨(equidistantCritRadius_pos hc hlam hlt).trans_le hs.1, fun h ↦ by nlinarith [hsq]⟩,
      (eq_or_lt_of_le hs.1).elim (fun h ↦ h ▸ (radialB_equidistantCritRadius hc hlam hlt).le)
        (fun h ↦ (radialB_neg_of_gt_equidistantCritRadius hc hlam hlt h).le),
      hθ.trans_le (thetaMax_antitone_equidistant hc hlam hlt hs.1 hr hs.2)⟩
  have hderiv : ∀ s ∈ Icc (equidistantCritRadius c lam) r,
      HasDerivAt (fun s' ↦ volDensity n c lam s' θ - R * areaDensity n c lam s' θ)
        (deriv (fun s' ↦ volDensity n c lam s' θ) s -
          R * deriv (fun s' ↦ areaDensity n c lam s' θ) s) s := fun s hs ↦ by
    obtain ⟨hs_adm, _, hθs⟩ := hadm s hs
    have hV := hasDerivAt_volDensity_s (n := n) hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs)
    have hA := hasDerivAt_areaDensity_s hn hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs)
    rw [hV.deriv, hA.deriv]; exact hV.sub (hA.const_mul R)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hsIcc : s ∈ Icc (equidistantCritRadius c lam) r := ⟨hs.1.le, hs.2.le⟩
  rw [(hderiv s hsIcc).deriv]; obtain ⟨hs_adm, hbs, hθs⟩ := hadm s hsIcc
  have hda := deriv_areaDensity_s_pos_of_radialB_nonpos hn hlam hs_adm hbs hθ0 hθs
  have hK : 0 ≤ deriv (fun s' ↦ volDensity n c lam s' θ) s -
      K * deriv (fun s' ↦ areaDensity n c lam s' θ) s := by
    rw [(hasDerivAt_volDensity_s hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs)).deriv,
      (hasDerivAt_areaDensity_s hn hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs)).deriv]
    have ha := radialA_pos hlam hs_adm; have hp := cosPhi_pos hlam hs_adm hθ0 hθs.le
    have hS := curvatureSine_radialLen_pos hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs)
    have := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hθs.trans_le (thetaMax_le_pi_div_two hlam hs_adm)⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    set C := curvatureCosine c (radialLen c lam s θ); set S := curvatureSine c (radialLen c lam s θ)
    set a := radialA c lam s; set b := radialB c lam s; set p := cosPhi c lam s θ
    have hpow : S ^ (n - 2) * S = S ^ (n - 1) := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have heq : S ^ (n - 1) * (Real.cos θ + a * C * Real.sin θ ^ 2 / p) -
        K * (((n : ℝ) - 1) * C * S ^ (n - 2) / p * Real.cos θ +
          a * S ^ (n - 2) * Real.sin θ ^ 2 / p ^ 2 * (((n : ℝ) - 1) * C ^ 2 - b * S / p)) =
        (-b) * S ^ (n - 2) / ((-c) * p ^ 3) *
          (Real.cos θ + ((n : ℝ) - 2) / ((n : ℝ) - 1) * lam * a * S * Real.sin θ ^ 2) := by
      dsimp only [K]; have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hc.ne, hn1]
      linear_combination
        ((n : ℝ) - 1) * (-c) * p ^ 2 * (p * Real.cos θ + a * C * Real.sin θ ^ 2) * hpow +
        ((n : ℝ) - 1) * S ^ (n - 2) * p * (p * Real.cos θ + a * C * Real.sin θ ^ 2) *
          radialLen_identity_two hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs) -
        ((n : ℝ) - 1) * (-b) * a * S ^ (n - 2) * Real.sin θ ^ 2 *
          radialLen_identity_one hlam hs_adm hθ0 hθs.le (fun _ ↦ hθs) -
        ((n : ℝ) - 1) * (-b) * S ^ (n - 2) * Real.cos θ * cosPhi_sq hlam hs_adm hθ0 hθs.le
    rw [heq]; have : 0 ≤ -b := neg_nonneg.mpr hbs; have : 0 < -c := neg_pos.mpr hc
    have : 0 ≤ (n : ℝ) - 2 := by linarith
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  nlinarith

/-- Cutoff surface area functional `A(s, T)`. -/
def cutoffArea (n : ℕ) (c lam s T : ℝ) : ℝ := 2 * roundSphereVolume (n - 2) *
  ((∫ θ in (0 : ℝ)..T, areaDensity n c lam s θ * Real.sin θ ^ (n - 2)) +
    areaDensity n c lam s T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))
/-- Unfolding lemma for `SpaceForm.cutoffArea`. -/
theorem cutoffArea_def (n : ℕ) (c lam s T : ℝ) : cutoffArea n c lam s T =
    2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..T, areaDensity n c lam s θ * Real.sin θ ^ (n - 2)) +
        areaDensity n c lam s T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) := by rfl
/-- Cutoff volume functional `V(s, T)`. -/
def cutoffVol (n : ℕ) (c lam s T : ℝ) : ℝ := 2 * roundSphereVolume (n - 2) *
  ((∫ θ in (0 : ℝ)..T, volDensity n c lam s θ * Real.sin θ ^ (n - 2)) +
    volDensity n c lam s T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))
/-- Unfolding lemma for `SpaceForm.cutoffVol`. -/
theorem cutoffVol_def (n : ℕ) (c lam s T : ℝ) : cutoffVol n c lam s T =
    2 * roundSphereVolume (n - 2) *
      ((∫ θ in (0 : ℝ)..T, volDensity n c lam s θ * Real.sin θ ^ (n - 2)) +
        volDensity n c lam s T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2)) := by rfl
/-- At `T = 0`, `A(s, 0)` equals the surface area of the geodesic `s`-ball. -/
theorem cutoffArea_zero {n : ℕ} {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) :
    cutoffArea n c lam s 0 = 2 * roundSphereVolume (n - 2) *
      (curvatureSine c s ^ (n - 1) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n - 2)) := by
  rw [cutoffArea_def, intervalIntegral.integral_same, zero_add, areaDensity_zero hlam hs]
/-- At `T = π / 2`, `A(s, π / 2)` is the surface area of the `λ`-convex lens of inradius `s`. -/
theorem cutoffArea_pi_div_two (n : ℕ) (c lam s : ℝ) :
    cutoffArea n c lam s (Real.pi / 2) = 2 * roundSphereVolume (n - 2) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), areaDensity n c lam s θ * Real.sin θ ^ (n - 2) := by
  rw [cutoffArea_def, intervalIntegral.integral_same, mul_zero, add_zero]
private lemma sinPow_integral_pos {n : ℕ} {T : ℝ} (hT0 : 0 ≤ T) (hT : T < Real.pi / 2) :
    0 < ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2) :=
  intervalIntegral.integral_pos hT (Real.continuous_sin.pow _).continuousOn
    (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hT0.trans hθ.1.le)
      (hθ.2.trans (by linarith [Real.pi_pos]))) _) ⟨Real.pi / 2, right_mem_Icc.mpr hT.le, by simp⟩
private lemma continuousAt_areaDensity_uncurry_of_dom {n : ℕ} {c lam s θ : ℝ} (hlam : 0 < lam)
    (hdom : InRadialDomain c lam s θ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ areaDensity n c lam p.1 p.2) (s, θ) :=
  (((contDiff_curvatureSine c).continuous.pow (n - 1)).continuousAt.comp
      (continuousAt_radialLen_uncurry_of_dom hlam hdom)).div
    (continuous_cosPhi_uncurry c lam).continuousAt (Real.sqrt_pos.mpr hdom.1).ne'
private lemma continuousAt_volDensity_uncurry_of_dom {n : ℕ} {c lam s θ : ℝ} (hlam : 0 < lam)
    (hdom : InRadialDomain c lam s θ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ volDensity n c lam p.1 p.2) (s, θ) :=
  (hasDerivAt_volIntegral n c _).continuousAt.comp (continuousAt_radialLen_uncurry_of_dom hlam hdom)
private lemma continuousOn_areaDensity_mul_sinPow {n : ℕ} {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s) :
    ContinuousOn (fun θ ↦ areaDensity n c lam s θ * Real.sin θ ^ (n - 2)) (Icc 0 T) :=
  ContinuousOn.mul (fun _ hθ ↦ ((continuousAt_areaDensity_uncurry_of_dom hlam
    (inRadialDomain_of_admissible hlam hs hθ.1 (hθ.2.trans hT)
      (fun hb ↦ hθ.2.trans_lt (hT_lt hb)))).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt)
    (Real.continuous_sin.pow _).continuousOn
private lemma continuousAt_areaIntegral_s {n : ℕ} {c lam s₀ T : ℝ} (hlam : 0 < lam)
    (hT0 : 0 ≤ T) (hdom : ∀ θ ∈ Icc 0 T, InRadialDomain c lam s₀ θ) :
    ContinuousAt (fun s ↦ ∫ θ in (0 : ℝ)..T,
      areaDensity n c lam s θ * Real.sin θ ^ (n - 2)) s₀ := by
  obtain ⟨U, V, hUo, _, hsU, hTV, hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_inRadialDomain c lam) (by rintro ⟨s, θ⟩ ⟨rfl, hθ⟩; exact hdom θ hθ)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo s₀ (hsU rfl)
  set K : Set ℝ := Icc (s₀ - δ / 2) (s₀ + δ / 2)
  have hcontF : ContinuousOn (fun p : ℝ × ℝ ↦ areaDensity n c lam p.1 p.2 * Real.sin p.2 ^ (n - 2))
      (K ×ˢ Icc 0 T) := fun p hp ↦ ((continuousAt_areaDensity_uncurry_of_dom hlam
    (hUV ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
      linarith [hp.1.1, hp.1.2]), hTV hp.2⟩)).mul
    ((Real.continuous_sin.pow _).comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcontF
  have hKnhds : K ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hu : uIoc 0 T ⊆ Icc 0 T := by rw [uIoc_of_le hT0]; exact Ioc_subset_Icc_self
  exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ ↦ C)
    (Filter.eventually_of_mem hKnhds fun s hs ↦ ((hcontF.comp (continuous_const.prodMk
      continuous_id).continuousOn fun _ hθ ↦ ⟨hs, hθ⟩).intervalIntegrable_of_Icc
        hT0).aestronglyMeasurable_restrict_uIoc)
    (Filter.eventually_of_mem hKnhds fun s hs ↦ Filter.Eventually.of_forall fun θ hθ ↦
      hC (s, θ) ⟨hs, hu hθ⟩) intervalIntegrable_const (Filter.Eventually.of_forall fun θ hθ ↦
      ((continuousAt_areaDensity_uncurry_of_dom hlam (hdom θ (hu hθ))).comp (f := fun x ↦ (x, θ))
        (continuous_id.prodMk continuous_const).continuousAt).mul_const _)
private lemma hasDerivAt_cutoff_of_dom {n : ℕ} {c lam s T f' : ℝ} {f : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) (hT0 : 0 ≤ T) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s)
    (hfc : ∀ θ, InRadialDomain c lam s θ → ContinuousAt (fun p : ℝ × ℝ ↦ f p.1 p.2) (s, θ))
    (hf : HasDerivAt (f s) f' T) :
    HasDerivAt (fun t ↦ 2 * roundSphereVolume (n - 2) *
        ((∫ θ in (0 : ℝ)..t, f s θ * Real.sin θ ^ (n - 2)) +
          f s t * ∫ θ in t..(Real.pi / 2), Real.sin θ ^ (n - 2)))
      (2 * roundSphereVolume (n - 2) * (deriv (f s) T *
        ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))) T := by
  have hsin : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (n - 2)) := Real.continuous_sin.pow (n - 2)
  have huo : IsOpen {θ | InRadialDomain c lam s θ} :=
    (isOpen_inRadialDomain c lam).preimage (continuous_const.prodMk continuous_id)
  have hfu : ContinuousOn (f s) {θ | InRadialDomain c lam s θ} := fun _ hθ ↦
    ((hfc _ hθ).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hsub : Icc 0 T ⊆ {θ | InRadialDomain c lam s θ} := fun _ hθ ↦
    inRadialDomain_of_admissible hlam hs hθ.1 (hθ.2.trans hT) (fun hb ↦ hθ.2.trans_lt (hT_lt hb))
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (((hfu.mono hsub).mul hsin.continuousOn).intervalIntegrable_of_Icc hT0)
    ((hfu.mul hsin.continuousOn).stronglyMeasurableAtFilter huo T (hsub (right_mem_Icc.mpr hT0)))
    (hf.continuousAt.mul hsin.continuousAt)
  have h2 := intervalIntegral.integral_hasDerivAt_left (a := T) (b := Real.pi / 2)
    (hsin.intervalIntegrable _ _) (hsin.stronglyMeasurableAtFilter _ _) hsin.continuousAt
  rw [hf.deriv]
  exact ((h1.add (hf.mul h2)).congr_deriv (by simp only [Pi.mul_apply]; ring)).const_mul _
/-- Derivative of `T ↦ A(s, T)`. -/
theorem hasDerivAt_cutoffArea_T {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hT0 : 0 ≤ T) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s) :
    HasDerivAt (cutoffArea n c lam s) (2 * roundSphereVolume (n - 2) *
      (deriv (areaDensity n c lam s) T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))) T :=
  hasDerivAt_cutoff_of_dom hlam hs hT0 hT hT_lt
    (fun _ hθ ↦ continuousAt_areaDensity_uncurry_of_dom hlam hθ)
    (hasDerivAt_areaDensity_theta hn hlam hs hT0 hT hT_lt)
/-- Derivative of `T ↦ V(s, T)`. -/
theorem hasDerivAt_cutoffVol_T {n : ℕ} (hn : 1 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hT0 : 0 ≤ T) (hT : T ≤ thetaMax c lam s)
    (hT_lt : radialB c lam s ≤ 0 → T < thetaMax c lam s) :
    HasDerivAt (cutoffVol n c lam s) (2 * roundSphereVolume (n - 2) *
      (deriv (volDensity n c lam s) T * ∫ θ in T..(Real.pi / 2), Real.sin θ ^ (n - 2))) T :=
  hasDerivAt_cutoff_of_dom hlam hs hT0 hT hT_lt
    (fun _ hθ ↦ continuousAt_volDensity_uncurry_of_dom hlam hθ)
    (hasDerivAt_volDensity_theta hn hlam hs hT0 hT hT_lt)
private lemma deriv_cutoffArea_T_pos {n : ℕ} (hn : 2 ≤ n) {c lam s T : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) (hT : T ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (cutoffArea n c lam s) T := by
  have htm := thetaMax_of_radialB_nonneg hb
  rw [(hasDerivAt_cutoffArea_T hn hlam hs hT.1.le (by rw [htm]; exact hT.2.le)
    (fun _ ↦ by rw [htm]; exact hT.2)).deriv]
  have := roundSphereVolume_pos (n - 2); have := sinPow_integral_pos (n := n) hT.1.le hT.2
  have := deriv_areaDensity_pos hn hlam hs hT.1 (by rw [htm]; exact hT.2.le)
    (fun _ ↦ by rw [htm]; exact hT.2); positivity
/-- Strict monotonicity of `T ↦ A(s, T)` on `[0, π / 2]` when `b(s) > 0`. -/
theorem strictMonoOn_cutoffArea_T {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 < radialB c lam s) :
    StrictMonoOn (cutoffArea n c lam s) (Icc 0 (Real.pi / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (fun _ hT ↦ (hasDerivAt_cutoffArea_T hn hlam hs hT.1
      (by rw [thetaMax_of_radialB_nonneg hb.le]; exact hT.2)
      (fun h ↦ absurd h hb.not_ge)).continuousAt.continuousWithinAt)
    fun _ hT ↦ by rw [interior_Icc] at hT; exact deriv_cutoffArea_T_pos hn hlam hs hb.le hT
/-- Strict monotonicity of `T ↦ A(s, T)` on `[0, π / 2)` when `b(s) ≥ 0`. -/
theorem strictMonoOn_cutoffArea_T_Ico {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (hb : 0 ≤ radialB c lam s) :
    StrictMonoOn (cutoffArea n c lam s) (Ico 0 (Real.pi / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
    (fun _ hT ↦ (hasDerivAt_cutoffArea_T hn hlam hs hT.1
      (by rw [thetaMax_of_radialB_nonneg hb]; exact hT.2.le)
      (fun _ ↦ by rw [thetaMax_of_radialB_nonneg hb]; exact hT.2)).continuousAt.continuousWithinAt)
    fun _ hT ↦ by rw [interior_Ico] at hT; exact deriv_cutoffArea_T_pos hn hlam hs hb hT
private lemma integral_areaDensity_nonneg {n : ℕ} {c lam s a b : ℝ} (hlam : 0 < lam)
    (hs : AdmissibleRadius c lam s) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ thetaMax c lam s)
    (hb_lt : radialB c lam s ≤ 0 → b < thetaMax c lam s) :
    0 ≤ ∫ θ in a..b, areaDensity n c lam s θ * Real.sin θ ^ (n - 2) :=
  intervalIntegral.integral_nonneg hab fun _ hθ ↦ mul_nonneg
    (areaDensity_pos hlam hs (ha.trans hθ.1) (hθ.2.trans hb) (fun h ↦ hθ.2.trans_lt (hb_lt h))).le
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (ha.trans hθ.1)
      ((hθ.2.trans (hb.trans (thetaMax_le_pi_div_two hlam hs))).trans
        (by linarith [Real.pi_pos]))) _)
private lemma tendsto_integral_areaDensity_pi_div_two_of_radialB_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {c lam s : ℝ} (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) (hb : radialB c lam s = 0) :
    Tendsto (fun T ↦ 2 * roundSphereVolume (n - 2) *
      ∫ θ in (0 : ℝ)..T, areaDensity n c lam s θ * Real.sin θ ^ (n - 2))
      (𝓝[<] (Real.pi / 2)) atTop := by
  obtain ⟨hc, _, _⟩ := equidistant_of_radialB_nonpos hlam hs hb.le
  have hS0 : 0 < curvatureSine c s := curvatureSine_pos hs.1 fun h ↦ absurd h hc.not_gt
  have hsin4 := Real.sin_pos_of_pos_of_lt_pi (by positivity : (0 : ℝ) < Real.pi / 4)
    (by linarith [Real.pi_pos])
  set C₀ := 2 * roundSphereVolume (n - 2) *
    (curvatureSine c s ^ (n - 1) * Real.sin (Real.pi / 4) ^ (n - 2))
  have hsub : Tendsto (fun T ↦ Real.pi / 2 - T) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using
      ((show Continuous (fun T : ℝ ↦ Real.pi / 2 - T) from continuous_const.sub
        continuous_id).continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset self_mem_nhdsWithin fun _ hT ↦ sub_pos.mpr hT)
  refine tendsto_atTop_mono' _ (Filter.mem_of_superset
    (Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)) fun T hT ↦ ?_)
    ((tendsto_atTop_add_const_left _ (Real.log (Real.pi / 4))
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub))).const_mul_atTop
        (by have := roundSphereVolume_pos (n - 2); positivity : 0 < C₀))
  have htm := thetaMax_of_radialB_nonneg hb.ge
  have hcontA := continuousOn_areaDensity_mul_sinPow (n := n) (T := T) hlam hs
    (by rw [htm]; exact hT.2.le) (fun _ ↦ by rw [htm]; exact hT.2)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcontA.mono (Icc_subset_Icc_right hT.1.le)).intervalIntegrable_of_Icc (by positivity))
    ((hcontA.mono (Icc_subset_Icc_left (by positivity))).intervalIntegrable_of_Icc hT.1.le)
  have h04 := integral_areaDensity_nonneg (n := n) hlam hs le_rfl (by positivity : 0 ≤ Real.pi / 4)
    (by rw [htm]; linarith [Real.pi_pos]) (fun _ ↦ by rw [htm]; linarith [Real.pi_pos])
  have hinv_c : ContinuousOn (fun θ ↦ (Real.pi / 2 - θ)⁻¹) (Icc (Real.pi / 4) T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun _ hθ ↦
      sub_ne_zero.mpr (hθ.2.trans_lt hT.2).ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ ↦ -Real.log (Real.pi / 2 - θ)) (f' := fun θ ↦ (Real.pi / 2 - θ)⁻¹) (fun θ hθ ↦ by
      rw [uIcc_of_le hT.1.le] at hθ; have hpos : 0 < Real.pi / 2 - θ := by linarith [hθ.2, hT.2]
      exact (((hasDerivAt_const θ (Real.pi / 2)).sub (hasDerivAt_id θ)).log
        hpos.ne').neg.congr_deriv (by simp [div_eq_mul_inv]))
    (hinv_c.intervalIntegrable_of_Icc hT.1.le)
  have hge := intervalIntegral.integral_mono_on (μ := volume) hT.1.le
    ((hinv_c.const_mul (curvatureSine c s ^ (n - 1) *
      Real.sin (Real.pi / 4) ^ (n - 2))).intervalIntegrable_of_Icc hT.1.le)
    ((hcontA.mono (Icc_subset_Icc_left (by positivity))).intervalIntegrable_of_Icc hT.1.le)
    fun θ hθ ↦ by
      have hθ0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
      have hθlt : θ < Real.pi / 2 := hθ.2.trans_lt hT.2
      have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθlt⟩
      rw [mul_right_comm]
      refine mul_le_mul ?_ (pow_le_pow_left₀ hsin4.le
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθlt.le hθ.1) _)
        (by positivity) (areaDensity_pos hlam hs hθ0 (by rw [htm]; exact hθlt.le)
          (fun _ ↦ by rw [htm]; exact hθlt)).le
      rw [areaDensity_def, curvatureSine_radialLen_of_radialB_eq_zero hlam hs hb hθ0 hθlt,
        div_pow, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left (by positivity) hcos
        (by rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith))).trans
        ((div_le_div_of_nonneg_left (by positivity) (pow_pos hcos _) (by
          simpa using pow_le_pow_of_le_one hcos.le (Real.cos_le_one θ) (show 1 ≤ n - 1 by omega)))
          |>.trans ((le_div_iff₀ (cosPhi_pos hlam hs hθ0 (by rw [htm]; exact hθlt.le))).mpr
            (mul_le_of_le_one_right (by positivity) (cosPhi_le_one c lam s θ))))
  rw [intervalIntegral.integral_const_mul, hFTC,
    show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hge
  change C₀ * (Real.log (Real.pi / 4) + -Real.log (Real.pi / 2 - T)) ≤
    2 * roundSphereVolume (n - 2) *
      ∫ θ in (0 : ℝ)..T, areaDensity n c lam s θ * Real.sin θ ^ (n - 2)
  rw [← hsplit]; dsimp only [C₀]; have := roundSphereVolume_pos (n - 2); nlinarith
/-- Blow-up of `cutoffArea` as `T → (π/2)⁻` when `b(s) = 0`. -/
theorem tendsto_cutoffArea_pi_div_two_of_radialB_eq_zero {n : ℕ} (hn : 2 ≤ n) {c lam s : ℝ}
    (hlam : 0 < lam) (hs : AdmissibleRadius c lam s) (hb : radialB c lam s = 0) :
    Tendsto (cutoffArea n c lam s) (𝓝[<] (Real.pi / 2)) atTop := by
  have htm := thetaMax_of_radialB_nonneg hb.ge
  refine tendsto_atTop_mono' _ (Filter.mem_of_superset
    (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)) fun T hT ↦ ?_)
    (tendsto_integral_areaDensity_pi_div_two_of_radialB_eq_zero hn hlam hs hb)
  have htail := mul_nonneg (areaDensity_pos (n := n) hlam hs hT.1.le (by rw [htm]; exact hT.2.le)
    (fun _ ↦ by rw [htm]; exact hT.2)).le (sinPow_integral_pos (n := n) hT.1.le hT.2).le
  change 2 * roundSphereVolume (n - 2) *
    (∫ θ in (0 : ℝ)..T, areaDensity n c lam s θ * Real.sin θ ^ (n - 2)) ≤ cutoffArea n c lam s T
  rw [cutoffArea_def]; have := roundSphereVolume_pos (n - 2); nlinarith
/-- Blow-up of `s ↦ A(s, π / 2)` as `s → r_λ⁻` in the equidistant regime. -/
theorem tendsto_cutoffArea_pi_div_two_equidistantCritRadius {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ}
    (hc : c < 0) (hlam : 0 < lam) (hlt : lam < Real.sqrt (-c)) :
    Tendsto (fun s ↦ cutoffArea n c lam s (Real.pi / 2))
      (𝓝[<] (equidistantCritRadius c lam)) atTop := by
  set r := equidistantCritRadius c lam; have hr_pos := equidistantCritRadius_pos hc hlam hlt
  have hneg : lam ^ 2 + c < 0 := by nlinarith [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
  have hr_adm : AdmissibleRadius c lam r := ⟨hr_pos, fun h ↦ absurd h hneg.not_gt⟩
  have hb0 := radialB_equidistantCritRadius hc hlam hlt
  have htmr := thetaMax_of_radialB_nonneg hb0.ge; rw [tendsto_atTop]; intro M
  obtain ⟨T, hTM, hT0, hTlt⟩ := ((tendsto_atTop.mp
    (tendsto_integral_areaDensity_pi_div_two_of_radialB_eq_zero hn hlam hr_adm hb0) (M + 1)).and
    (Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
  have hcont := (continuousAt_areaIntegral_s (n := n) hlam hT0.le fun θ hθ ↦
    inRadialDomain_of_admissible hlam hr_adm hθ.1 (by rw [htmr]; exact hθ.2.trans hTlt.le)
      (fun _ ↦ by rw [htmr]; exact hθ.2.trans_lt hTlt)).const_mul (2 * roundSphereVolume (n - 2))
  filter_upwards [nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (by linarith : M < _))),
    Ioo_mem_nhdsLT hr_pos] with s hMs hs
  have hs_adm : AdmissibleRadius c lam s := ⟨hs.1, fun h ↦ absurd h hneg.not_gt⟩
  have hbs := radialB_pos_of_lt_equidistantCritRadius hc hlam hlt hs.2
  have htm := thetaMax_of_radialB_nonneg hbs.le
  have hcontA := continuousOn_areaDensity_mul_sinPow (n := n) (T := Real.pi / 2) hlam hs_adm htm.ge
    (fun h ↦ absurd h hbs.not_ge)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcontA.mono (Icc_subset_Icc_right hTlt.le)).intervalIntegrable_of_Icc hT0.le)
    ((hcontA.mono (Icc_subset_Icc_left hT0.le)).intervalIntegrable_of_Icc hTlt.le)
  have htail := integral_areaDensity_nonneg (n := n) hlam hs_adm hT0.le hTlt.le htm.ge
    (fun h ↦ absurd h hbs.not_ge)
  rw [cutoffArea_pi_div_two, ← hsplit]; have := roundSphereVolume_pos (n - 2); nlinarith
/-- Blow-up of `s ↦ A(s, π / 2)` as `s → +∞` in the horosphere regime (`c < 0`, `λ² + c = 0`). -/
theorem tendsto_cutoffArea_pi_div_two_atTop_of_horosphere {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ}
    (hc : c < 0) (hlam : 0 < lam) (heq : lam ^ 2 + c = 0) :
    Tendsto (fun s ↦ cutoffArea n c lam s (Real.pi / 2)) atTop atTop := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc); have hvol := roundSphereVolume_pos (n - 2)
  have hsin := sinPow_integral_pos (n := n) le_rfl (by positivity)
  set C := 2 * roundSphereVolume (n - 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n - 2)
  refine tendsto_atTop_mono' _ (Filter.eventually_atTop.mpr ⟨2, fun s hs2 ↦ ?_⟩)
    (tendsto_id.const_mul_atTop (by positivity : 0 < C / 2))
  have hs : AdmissibleRadius c lam s := ⟨by linarith, fun h ↦ absurd h heq.not_gt⟩
  have hle := (strictMonoOn_cutoffArea_T hn hlam hs
    (radialB_pos_of_add_nonneg hlam heq.ge hs)).monotoneOn
    (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity)
  have hS : s / 2 ≤ curvatureSine c s := by
    rw [curvatureSine_of_neg hc, Real.sinh_eq, div_le_div_iff₀ two_pos hk]
    have := Real.exp_le_one_iff.mpr (show -(Real.sqrt (-c) * s) ≤ 0 by nlinarith)
    linarith [Real.add_one_le_exp (Real.sqrt (-c) * s)]
  have hSpow := (le_self_pow₀ (by linarith : 1 ≤ s / 2) (show n - 1 ≠ 0 by omega)).trans
    (pow_le_pow_left₀ (by linarith) hS _)
  change C / 2 * s ≤ cutoffArea n c lam s (Real.pi / 2)
  rw [cutoffArea_zero hlam hs] at hle; dsimp only [C]; nlinarith [mul_pos hvol hsin]

end SpaceForm

end
