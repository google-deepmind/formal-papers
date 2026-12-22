module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.Geometry.Metric.ComparisonAngle.CATZero
public import PaperLib.Topology.MetricSpace.GromovHyperbolic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# $\mathrm{CAT}(-1)$ Spaces and Hyperbolic Comparison Angles

Hyperbolic (curvature $-1$) comparison cosines and angles, exponential decay and almost-geodesic
estimates, $\mathrm{CAT}(-1)$ geodesic spaces, Alexandrov angle bounds, Gromov
$\mathrm{arcosh}(3 / 2)$-hyperbolicity, and canonical witnesses ($\mathbb{R}$,
`PaperLib.Geometry.Hyperbolic.HyperboloidSpace E`, `EuclideanSpace ℝ (Fin 2)`).

## Main declarations

- `Metric.hypComparisonCos`, `Metric.hypComparisonAngle`,
  `Metric.cosh_dist_eq_of_hypComparisonAngle`, `Metric.sin_sq_hypComparisonAngle_div_two`,
  `Metric.cos_sq_hypComparisonAngle_div_two`, `Metric.hypComparisonAngle_le_comparisonAngle`,
  `Metric.hypComparisonAngle_le_exp_of_dist_le`, `Metric.hypComparisonAngle_le_of_almost_geodesic`,
  `Metric.pi_sub_hypComparisonAngle_le_of_almost_between`.
- `Metric.IsCATNegOneSpace`, `Metric.IsCATNegOneSpace.sinh_mul_cosh_dist_le`,
  `Metric.IsCATNegOneSpace.toIsCATZeroSpace`, `Metric.hypComparisonAngle_mono_of_isCATNegOneSpace`,
  `Metric.alexandrovAngle_le_hypComparisonAngle_endpoints_of_isCATNegOneSpace`,
  `Metric.alexandrovAngle_exp_decay_of_isCATNegOneSpace`,
  `Metric.alexandrovAngle_eq_pi_of_geodesic`, `Metric.IsCATNegOneSpace.isGromovHyperbolicWith`.
- `Metric.instIsCATNegOneSpaceReal`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instIsGeodesicSpace`,
  `PaperLib.Geometry.Hyperbolic.HyperboloidSpace.instIsCATNegOneSpace`,
  `Metric.not_isCATNegOneSpace_euclideanSpace_fin_two`.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Set
open scoped Topology

namespace Metric

/-! ### Private analytic helpers -/

section AnalyticHelpers
private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (f := fun u : ℝ ↦ u * Real.cosh u - Real.sinh u) (by fun_prop) (by fun_prop) fun u hu ↦ by
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      rw [(show HasDerivAt (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (u * Real.sinh u) u by
        simpa [one_mul, add_sub_cancel_left] using
          ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
            (Real.hasDerivAt_sinh u)).deriv]
      exact mul_nonneg hu0 (Real.sinh_nonneg_iff.2 hu0)
  simpa using hm (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht

private lemma monotoneOn_sinh_div_self : MonotoneOn (fun t : ℝ ↦ Real.sinh t / t) (Ioi 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (Real.continuous_sinh.continuousOn.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
    (fun t ht ↦ ((Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id t)
      (ne_of_gt (by simpa [interior_Ioi] using ht))).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht0 : 0 < t := by simpa [interior_Ioi] using ht
      rw [(show HasDerivAt (fun x : ℝ ↦ Real.sinh x / x)
          ((Real.cosh t * t - Real.sinh t) / t ^ 2) t by
        simpa [mul_one] using (Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id t) ht0.ne').deriv]
      exact div_nonneg (by linarith [sinh_le_mul_cosh ht0.le]) (sq_nonneg t)

private lemma real_comparison_cos_le_hyp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc1 : |a - b| ≤ c) (hc2 : c ≤ a + b) :
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ≤
      (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) := by
  set S := Real.sinh a * Real.sinh b
  have hS : 0 < S := mul_pos (Real.sinh_pos_iff.2 ha) (Real.sinh_pos_iff.2 hb)
  let f : ℝ → ℝ := fun t ↦
    (Real.cosh a * Real.cosh b - Real.cosh t) / S - (a ^ 2 + b ^ 2 - t ^ 2) / (2 * a * b)
  suffices hf : 0 ≤ f c from sub_nonneg.1 hf
  have hfab : f |a - b| = 0 := by
    simp only [f, S, Real.cosh_abs, Real.cosh_sub, sq_abs]
    field_simp [hS.ne', ha.ne', hb.ne']; ring
  have hfadd : f (a + b) = 0 := by
    simp only [f, S, Real.cosh_add]; field_simp [hS.ne', ha.ne', hb.ne']; ring
  rcases eq_or_lt_of_le hc1 with rfl | hc1'; · linarith
  rcases eq_or_lt_of_le hc2 with rfl | hc2'; · linarith
  have hc0 : 0 < c := (abs_nonneg _).trans_lt hc1'
  have hd (t : ℝ) : HasDerivAt f (t / (a * b) - Real.sinh t / S) t := by
    convert (((hasDerivAt_const t _).fun_sub (Real.hasDerivAt_cosh t)).div_const S).fun_sub
      (((hasDerivAt_const t _).fun_sub (hasDerivAt_pow 2 t)).div_const (2 * a * b)) using 1
    have : a * b ≠ 0 := (mul_pos ha hb).ne'; field_simp; ring
  have hmul {t : ℝ} (ht0 : 0 < t) :
      t * (Real.sinh t / t / S) = Real.sinh t / S ∧ t * (1 / (a * b)) = t / (a * b) :=
    ⟨by field_simp [ht0.ne'], by ring⟩
  rcases le_or_gt (Real.sinh c / c / S) (1 / (a * b)) with hsign | hsign
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc |a - b| c) (by fun_prop)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; have ht0 := (abs_nonneg _).trans_lt ht.1; rw [(hd t).deriv]
        have h := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
          (monotoneOn_sinh_div_self ht0 hc0 ht.2.le) hS.le).trans hsign) ht0.le
        rw [(hmul ht0).1, (hmul ht0).2] at h; linarith
    linarith [hm (left_mem_Icc.2 hc1) (right_mem_Icc.2 hc1) hc1]
  · have ha' := antitoneOn_of_deriv_nonpos (convex_Icc c (a + b)) (by fun_prop)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; have ht0 := hc0.trans ht.1; rw [(hd t).deriv]
        have h := mul_le_mul_of_nonneg_left (hsign.le.trans (div_le_div_of_nonneg_right
          (monotoneOn_sinh_div_self hc0 ht0 ht.1.le) hS.le)) ht0.le
        rw [(hmul ht0).1, (hmul ht0).2] at h; linarith
    linarith [ha' (left_mem_Icc.2 hc2) (right_mem_Icc.2 hc2) hc2]

private lemma half_sq_sub_le_cosh_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v ^ 2 - u ^ 2) / 2 ≤ Real.cosh v - Real.cosh u := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (f := fun t : ℝ ↦ Real.cosh t - t ^ 2 / 2) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(show HasDerivAt (fun x : ℝ ↦ Real.cosh x - x ^ 2 / 2) (Real.sinh t - t) t by
        convert (Real.hasDerivAt_cosh t).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring).deriv]
      simpa only [Real.sinh_zero, sub_zero] using Real.sinh_sub_id_strictMono.monotone ht0
  linarith [hm hu (hu.trans huv) huv]

private lemma exp_add_div_sixteen_le_sinh_mul {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.exp (a + b) / 16 ≤ Real.sinh a * Real.sinh b := by
  have hq {t : ℝ} (ht : 1 ≤ t) : Real.exp t / 4 ≤ Real.sinh t := by
    have : Real.exp (-t) ≤ Real.exp t / 2 := by
      rw [Real.exp_neg, le_div_iff₀ zero_lt_two, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos t),
        ← Real.exp_add, ← two_mul]
      exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.2 (by linarith))
    rw [Real.sinh_eq]; linarith
  rw [Real.exp_add]
  linarith [mul_le_mul (hq ha) (hq hb) (by positivity) (Real.sinh_nonneg_iff.2 (by linarith))]

private lemma two_mul_sinh_mul_sinh_le_sinh_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sinh u * Real.sinh v ≤ Real.sinh (u + v) := by
  have hle (t : ℝ) : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  rw [Real.sinh_add]; nlinarith [hle u, hle v, Real.sinh_nonneg_iff.2 hu, Real.sinh_nonneg_iff.2 hv]

private lemma cosh_add_sub_cosh_le {u ε : ℝ} (hε : 0 ≤ ε) :
    Real.cosh (u + ε) - Real.cosh u ≤ (Real.exp ε - 1) / 2 * Real.exp u := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hε), Real.exp_pos (-u)]

private lemma angle_le_of_sin_sq_le {θ B : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) (hB : 0 ≤ B)
    (hsq : Real.sin (θ / 2) ^ 2 ≤ B ^ 2) : θ ≤ Real.pi * B := by
  have hnn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg h0 zero_le_two)
    ((div_le_div_of_nonneg_right hpi zero_le_two).trans (by linarith [Real.pi_pos]))
  have hm := mul_le_mul_of_nonneg_left ((Real.mul_le_sin (div_nonneg h0 zero_le_two)
    (div_le_div_of_nonneg_right hpi zero_le_two)).trans
    (by nlinarith [sq_nonneg (Real.sin (θ / 2) - B)] : Real.sin (θ / 2) ≤ B)) Real.pi_pos.le
  rwa [show Real.pi * (2 / Real.pi * (θ / 2)) = θ by field_simp [Real.pi_pos.ne']] at hm

private lemma tendsto_self_div_sinh : Tendsto (fun u : ℝ ↦ u / Real.sinh u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hs : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[>] 0) (𝓝 1) :=
    (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun _ ↦ by
      simp [slope_def_field]
  simpa [inv_div] using hs.inv₀ one_ne_zero
end AnalyticHelpers

/-! ### Hyperbolic Comparison Cosine and Comparison Angle -/

section PseudoMetricSpace
variable {X : Type*} [PseudoMetricSpace X]

/-- Hyperbolic (curvature $-1$) comparison cosine at $p$ between $x$ and $y$. -/
noncomputable def hypComparisonCos (p x y : X) : ℝ :=
  (Real.cosh (dist p x) * Real.cosh (dist p y) - Real.cosh (dist x y)) /
    (Real.sinh (dist p x) * Real.sinh (dist p y))

lemma hypComparisonCos_def (p x y : X) :
    hypComparisonCos p x y = (Real.cosh (dist p x) * Real.cosh (dist p y) - Real.cosh (dist x y)) /
      (Real.sinh (dist p x) * Real.sinh (dist p y)) := by rfl

/-- Hyperbolic (curvature $-1$) comparison angle $\tilde{\angle}^{(-1)}_p(x, y) \in [0, \pi]$. -/
noncomputable def hypComparisonAngle (p x y : X) : ℝ := Real.arccos (hypComparisonCos p x y)

lemma hypComparisonAngle_def (p x y : X) :
    hypComparisonAngle p x y = Real.arccos (hypComparisonCos p x y) := by rfl

lemma hypComparisonCos_comm (p x y : X) : hypComparisonCos p x y = hypComparisonCos p y x := by
  rw [hypComparisonCos_def, hypComparisonCos_def, dist_comm x y]; ring

lemma hypComparisonAngle_comm (p x y : X) :
    hypComparisonAngle p x y = hypComparisonAngle p y x := by
  rw [hypComparisonAngle_def, hypComparisonAngle_def, hypComparisonCos_comm]

@[simp, grind =] lemma hypComparisonCos_left_self (p y : X) : hypComparisonCos p p y = 0 := by
  simp [hypComparisonCos_def]

@[simp, grind =] lemma hypComparisonCos_right_self (p x : X) : hypComparisonCos p x p = 0 := by
  simp [hypComparisonCos_def]

@[simp, grind =] lemma hypComparisonAngle_left_self (p y : X) :
    hypComparisonAngle p p y = Real.pi / 2 := by simp [hypComparisonAngle_def]

@[simp, grind =] lemma hypComparisonAngle_right_self (p x : X) :
    hypComparisonAngle p x p = Real.pi / 2 := by simp [hypComparisonAngle_def]

lemma neg_one_le_hypComparisonCos (p x y : X) : -1 ≤ hypComparisonCos p x y := by
  rw [hypComparisonCos_def]
  rcases eq_or_lt_of_le (mul_nonneg (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := x)))
    (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := y)))) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  rw [le_div_iff₀ hpos]
  have hle : Real.cosh (dist x y) ≤ Real.cosh (dist p x + dist p y) := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
    simpa only [dist_comm x p] using dist_triangle x p y)
  rw [Real.cosh_add] at hle; linarith

lemma hypComparisonCos_le_one (p x y : X) : hypComparisonCos p x y ≤ 1 := by
  rw [hypComparisonCos_def]
  rcases eq_or_lt_of_le (mul_nonneg (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := x)))
    (Real.sinh_nonneg_iff.2 (dist_nonneg (x := p) (y := y)))) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  rw [div_le_iff₀ hpos]
  have hle : Real.cosh (dist p x - dist p y) ≤ Real.cosh (dist x y) := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg dist_nonneg]
    simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p)
  rw [Real.cosh_sub] at hle; linarith

lemma hypComparisonCos_mem_Icc (p x y : X) : hypComparisonCos p x y ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_one_le_hypComparisonCos p x y, hypComparisonCos_le_one p x y⟩

lemma hypComparisonAngle_nonneg (p x y : X) : 0 ≤ hypComparisonAngle p x y := Real.arccos_nonneg _

lemma hypComparisonAngle_le_pi (p x y : X) : hypComparisonAngle p x y ≤ Real.pi :=
  Real.arccos_le_pi _

lemma hypComparisonAngle_mem_Icc (p x y : X) : hypComparisonAngle p x y ∈ Icc 0 Real.pi :=
  ⟨hypComparisonAngle_nonneg p x y, hypComparisonAngle_le_pi p x y⟩

lemma cos_hypComparisonAngle (p x y : X) :
    Real.cos (hypComparisonAngle p x y) = hypComparisonCos p x y :=
  Real.cos_arccos (neg_one_le_hypComparisonCos p x y) (hypComparisonCos_le_one p x y)

/-- Hyperbolic law of cosines for `Metric.hypComparisonAngle`. -/
theorem cosh_dist_eq_of_hypComparisonAngle (p x y : X) :
    Real.cosh (dist x y) = Real.cosh (dist p x) * Real.cosh (dist p y) -
      Real.sinh (dist p x) * Real.sinh (dist p y) * Real.cos (hypComparisonAngle p x y) := by
  rw [cos_hypComparisonAngle, hypComparisonCos_def]
  have h0 {u v : X} (hu : 0 = dist p u) : dist u v = dist p v := le_antisymm
    (by simpa [dist_comm u p, ← hu] using dist_triangle u p v)
    (by simpa [← hu] using dist_triangle p u v)
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · simp [← hpx, h0 hpx]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
  · rw [dist_comm x y, h0 hpy]; simp [← hpy]
  have hne := (mul_pos (Real.sinh_pos_iff.2 hpx) (Real.sinh_pos_iff.2 hpy)).ne'; field_simp; ring

/-- Half-angle sine-squared formula for `Metric.hypComparisonAngle`. -/
theorem sin_sq_hypComparisonAngle_div_two {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    Real.sin (hypComparisonAngle p x y / 2) ^ 2 =
      (Real.cosh (dist x y) - Real.cosh (dist p x - dist p y)) /
        (2 * Real.sinh (dist p x) * Real.sinh (dist p y)) := by
  have hcos2 : Real.cos (hypComparisonAngle p x y) =
      1 - 2 * Real.sin (hypComparisonAngle p x y / 2) ^ 2 := by
    have h := Real.cos_two_mul' (hypComparisonAngle p x y / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (hypComparisonAngle p x y / 2)]
  have hden := (mul_pos (Real.sinh_pos_iff.2 hx) (Real.sinh_pos_iff.2 hy)).ne'
  rw [cos_hypComparisonAngle, hypComparisonCos_def] at hcos2
  rw [Real.cosh_sub]; field_simp at hcos2 ⊢; linarith

theorem sin_sq_hypComparisonAngle_div_two_le {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    Real.sin (hypComparisonAngle p x y / 2) ^ 2 ≤
      (Real.cosh (dist x y) - 1) / (2 * Real.sinh (dist p x) * Real.sinh (dist p y)) := by
  rw [sin_sq_hypComparisonAngle_div_two hx hy]
  exact div_le_div_of_nonneg_right (by linarith [Real.one_le_cosh (dist p x - dist p y)])
    (mul_pos (mul_pos two_pos (Real.sinh_pos_iff.2 hx)) (Real.sinh_pos_iff.2 hy)).le

/-- Half-angle cosine-squared formula for `Metric.hypComparisonAngle`. -/
theorem cos_sq_hypComparisonAngle_div_two {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y) :
    Real.cos (hypComparisonAngle p x y / 2) ^ 2 =
      (Real.cosh (dist p x + dist p y) - Real.cosh (dist x y)) /
        (2 * Real.sinh (dist p x) * Real.sinh (dist p y)) := by
  have h := Real.cos_two_mul (hypComparisonAngle p x y / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, cos_hypComparisonAngle, hypComparisonCos_def] at h
  have hden := (mul_pos (Real.sinh_pos_iff.2 hx) (Real.sinh_pos_iff.2 hy)).ne'
  rw [Real.cosh_add]; field_simp at h ⊢; linarith

theorem comparisonCos_le_hypComparisonCos (p x y : X) :
    comparisonCos p x y ≤ hypComparisonCos p x y := by
  rw [comparisonCos_def, hypComparisonCos_def]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx; · simp [← hpx]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy; · simp [← hpy]
  exact real_comparison_cos_le_hyp hpx hpy
    (by simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p)
    (by simpa only [dist_comm x p] using dist_triangle x p y)

/-- The hyperbolic comparison angle is never greater than the Euclidean comparison angle. -/
theorem hypComparisonAngle_le_comparisonAngle (p x y : X) :
    hypComparisonAngle p x y ≤ comparisonAngle p x y := by
  rw [hypComparisonAngle_def, comparisonAngle_def]
  exact Real.arccos_le_arccos (comparisonCos_le_hypComparisonCos p x y)

theorem one_sub_comparisonCos_mul_le_one_sub_hypComparisonCos {p x y : X}
    (hx : 0 < dist p x) (hy : 0 < dist p y) :
    (dist p x / Real.sinh (dist p x)) * (dist p y / Real.sinh (dist p y)) *
        (1 - comparisonCos p x y) ≤
      1 - hypComparisonCos p x y := by
  have hshx := Real.sinh_pos_iff.2 hx; have hshy := Real.sinh_pos_iff.2 hy
  have hcosh : (dist x y ^ 2 - (dist p x - dist p y) ^ 2) / 2 ≤
      Real.cosh (dist x y) - Real.cosh (dist p x - dist p y) := by
    simpa only [sq_abs, Real.cosh_abs] using half_sq_sub_le_cosh_sub (abs_nonneg _)
      (by simpa only [dist_comm x p, dist_comm y p] using abs_dist_sub_le x y p)
  rw [show (dist p x / Real.sinh (dist p x)) * (dist p y / Real.sinh (dist p y)) *
      (1 - comparisonCos p x y) = ((dist x y ^ 2 - (dist p x - dist p y) ^ 2) / 2) /
        (Real.sinh (dist p x) * Real.sinh (dist p y)) by
      rw [comparisonCos_def]; field_simp [hx.ne', hy.ne', hshx.ne', hshy.ne']; ring,
    show 1 - hypComparisonCos p x y = (Real.cosh (dist x y) - Real.cosh (dist p x - dist p y)) /
        (Real.sinh (dist p x) * Real.sinh (dist p y)) by
      rw [hypComparisonCos_def, Real.cosh_sub]; field_simp [hshx.ne', hshy.ne']; ring]
  exact div_le_div_of_nonneg_right hcosh (mul_pos hshx hshy).le

theorem _root_.Isometry.hypComparisonCos_eq {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (p x y : X) : hypComparisonCos (f p) (f x) (f y) = hypComparisonCos p x y :=
  by simp only [hypComparisonCos_def, hf.dist_eq]

theorem _root_.Isometry.hypComparisonAngle_eq {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (p x y : X) :
    hypComparisonAngle (f p) (f x) (f y) = hypComparisonAngle p x y := by
  rw [hypComparisonAngle_def, hypComparisonAngle_def, hf.hypComparisonCos_eq]

@[simp, grind =] theorem _root_.IsometryEquiv.hypComparisonCos_map {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (p x y : X) : hypComparisonCos (e p) (e x) (e y) = hypComparisonCos p x y :=
  e.isometry.hypComparisonCos_eq p x y

@[simp, grind =] theorem _root_.IsometryEquiv.hypComparisonAngle_map {Y : Type*}
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (p x y : X) :
    hypComparisonAngle (e p) (e x) (e y) = hypComparisonAngle p x y :=
  e.isometry.hypComparisonAngle_eq p x y
end PseudoMetricSpace

/-! ### Metric Space Alignment Characterizations -/

section MetricSpace
variable {X : Type*} [MetricSpace X]

@[simp, grind =] lemma hypComparisonCos_self {p x : X} (hx : x ≠ p) :
    hypComparisonCos p x x = 1 := by
  have hsh : Real.sinh (dist p x) ≠ 0 := (Real.sinh_pos_iff.2 (dist_pos.2 hx.symm)).ne'
  rw [hypComparisonCos_def, dist_self, Real.cosh_zero, div_eq_one_iff_eq (mul_ne_zero hsh hsh)]
  nlinarith [Real.cosh_sq_sub_sinh_sq (dist p x)]

@[simp, grind =] lemma hypComparisonAngle_self {p x : X} (hx : x ≠ p) :
    hypComparisonAngle p x x = 0 := by
  rw [hypComparisonAngle_def, hypComparisonCos_self hx, Real.arccos_one]

theorem hypComparisonCos_eq_neg_one_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    hypComparisonCos p x y = -1 ↔ dist x y = dist x p + dist p y := by
  have hpx := dist_pos.2 hx.symm; have hpy := dist_pos.2 hy.symm
  rw [hypComparisonCos_def, div_eq_iff (mul_pos (Real.sinh_pos_iff.2 hpx)
    (Real.sinh_pos_iff.2 hpy)).ne', dist_comm x p]
  exact ⟨fun h ↦ Real.cosh_injOn dist_nonneg (add_nonneg hpx.le hpy.le)
      (by rw [Real.cosh_add]; linarith), fun h ↦ by rw [h, Real.cosh_add]; ring⟩

theorem hypComparisonAngle_eq_pi_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    hypComparisonAngle p x y = Real.pi ↔ dist x y = dist x p + dist p y := by
  rw [hypComparisonAngle_def, Real.arccos_eq_pi, ← hypComparisonCos_eq_neg_one_iff hx hy]
  exact ⟨fun h ↦ le_antisymm h (neg_one_le_hypComparisonCos p x y), fun h ↦ h.le⟩

theorem hypComparisonCos_eq_one_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    hypComparisonCos p x y = 1 ↔ dist x y = |dist p x - dist p y| := by
  rw [hypComparisonCos_def, div_eq_iff (mul_pos (Real.sinh_pos_iff.2 (dist_pos.2 hx.symm))
    (Real.sinh_pos_iff.2 (dist_pos.2 hy.symm))).ne']
  exact ⟨fun h ↦ Real.cosh_injOn dist_nonneg (abs_nonneg _)
      (by rw [Real.cosh_abs, Real.cosh_sub]; linarith),
    fun h ↦ by rw [h, Real.cosh_abs, Real.cosh_sub]; ring⟩

theorem hypComparisonAngle_eq_zero_iff {p x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    hypComparisonAngle p x y = 0 ↔ dist x y = |dist p x - dist p y| := by
  rw [hypComparisonAngle_def, Real.arccos_eq_zero, ← hypComparisonCos_eq_one_iff hx hy]
  exact ⟨fun h ↦ le_antisymm (hypComparisonCos_le_one p x y) h, fun h ↦ h.ge⟩

theorem hypComparisonAngle_eq_zero_of_between {p z x : X} (hz : z ≠ p) (hx : x ≠ p)
    (hbet : dist p z + dist z x = dist p x) : hypComparisonAngle p z x = 0 := by
  rw [hypComparisonAngle_eq_zero_iff hz hx,
    abs_of_nonpos (sub_nonpos.2 (by linarith [dist_nonneg (x := z) (y := x)]))]; linarith
end MetricSpace

/-! ### Exponential Decay and Almost-Geodesic Angle Bounds -/

section ExponentialDecay
variable {X : Type*} [PseudoMetricSpace X]

/-- Exponential decay when $d(x, y) \le C$ and $d(p, x), d(p, y) \ge 1$. -/
theorem hypComparisonAngle_le_exp_of_dist_le_of_one_le {p x y : X} {C : ℝ}
    (hxy : dist x y ≤ C) (hx : 1 ≤ dist p x) (hy : 1 ≤ dist p y) :
    hypComparisonAngle p x y ≤
      4 * Real.pi * Real.sinh (C / 2) * Real.exp (-min (dist p x) (dist p y)) := by
  have hcosh : Real.cosh (dist x y) - 1 = 2 * Real.sinh (dist x y / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (dist x y / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h2
    linarith [Real.cosh_sq_sub_sinh_sq (dist x y / 2)]
  have hsh := Real.sinh_nonneg_iff.2 (div_nonneg (dist_nonneg.trans hxy) zero_le_two)
  have hsin_sq : Real.sin (hypComparisonAngle p x y / 2) ^ 2 ≤
      (4 * Real.sinh (C / 2) * Real.exp (-(dist p x + dist p y) / 2)) ^ 2 :=
    (sin_sq_hypComparisonAngle_div_two_le (by linarith) (by linarith)).trans <|
      (by rw [hcosh]; ring : _ = Real.sinh (dist x y / 2) ^ 2 / _).trans_le <|
        (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by positivity))
            (Real.sinh_le_sinh.2 (div_le_div_of_nonneg_right hxy zero_le_two)) 2) (by positivity)
          (exp_add_div_sixteen_le_sinh_mul hx hy)).trans_eq <| by
            rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, show (2 : ℕ) * (-(dist p x +
                dist p y) / 2) =
              -(dist p x + dist p y) by push_cast; ring, Real.exp_neg]; field_simp; ring
  have h1 := angle_le_of_sin_sq_le (hypComparisonAngle_nonneg p x y)
    (hypComparisonAngle_le_pi p x y) (by positivity) hsin_sq
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    linarith [min_le_left (dist p x) (dist p y), min_le_right (dist p x) (dist p y)] :
      -(dist p x + dist p y) / 2 ≤ -min (dist p x) (dist p y)))
    (show 0 ≤ 4 * Real.pi * Real.sinh (C / 2) by positivity)
  linarith

/-- Uniform exponential decay in $\min(d(p, x), d(p, y))$. -/
theorem hypComparisonAngle_le_exp_min_of_dist_le {p x y : X} {C : ℝ} (hxy : dist x y ≤ C) :
    hypComparisonAngle p x y ≤
      Real.pi * Real.exp (C / 2 + 1) * Real.exp (-min (dist p x) (dist p y)) := by
  have hC0 : 0 ≤ C := dist_nonneg.trans hxy
  rcases le_or_gt (min (dist p x) (dist p y)) 1 with hm | hm
  · have : 1 ≤ Real.exp (C / 2 + 1) * Real.exp (-min (dist p x) (dist p y)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith [hypComparisonAngle_le_pi p x y, Real.pi_pos]
  have hsh : 4 * Real.sinh (C / 2) ≤ Real.exp (C / 2 + 1) := by
    rw [Real.sinh_eq, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (C / 2), Real.exp_pos (-(C / 2))]
  exact (hypComparisonAngle_le_exp_of_dist_le_of_one_le hxy (hm.le.trans (min_le_left _ _))
    (hm.le.trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hsh Real.pi_pos.le]) (Real.exp_pos _).le)

/-- Uniform exponential decay in $d(p, x)$: whenever $d(x, y) \le C$,
$\tilde{\angle}^{(-1)}_p(x, y) \le \pi e^{3 C / 2 + 1} e^{-d(p, x)}$. -/
theorem hypComparisonAngle_le_exp_of_dist_le {p x y : X} {C : ℝ} (hxy : dist x y ≤ C) :
    hypComparisonAngle p x y ≤ Real.pi * Real.exp (3 * C / 2 + 1) * Real.exp (-dist p x) := by
  have htri : dist p x - C ≤ min (dist p x) (dist p y) :=
    le_min (by linarith [dist_nonneg (x := x) (y := y)])
      (by have := dist_triangle p y x; rw [dist_comm y x] at this; linarith)
  refine (hypComparisonAngle_le_exp_min_of_dist_le hxy).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Real.pi_pos.le

/-- Almost-geodesic hyperbolic comparison angle bound when $d(p, z), d(p, x) \ge 1$. -/
theorem hypComparisonAngle_le_of_almost_geodesic {p z x : X} {ε : ℝ}
    (halm : dist p z + dist z x ≤ dist p x + ε) (hz : 1 ≤ dist p z) (hx : 1 ≤ dist p x) :
    hypComparisonAngle p z x ≤
      2 * Real.pi * Real.sqrt (Real.exp ε - 1) * Real.exp (-dist p z) := by
  have hε : 0 ≤ ε := by linarith [dist_triangle p z x]
  have h1e : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 (Real.one_le_exp hε)
  have hnum : Real.cosh (dist z x) - Real.cosh (dist p z - dist p x) ≤
      (Real.exp ε - 1) / 2 * Real.exp (dist p x - dist p z) := by
    rw [show Real.cosh (dist p z - dist p x) = Real.cosh (dist p x - dist p z) by
      rw [← Real.cosh_neg, neg_sub]]
    exact (sub_le_sub_right (Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith [dist_nonneg (x := z) (y := x)])]
      linarith)) _).trans (cosh_add_sub_cosh_le hε)
  have hsin_sq : Real.sin (hypComparisonAngle p z x / 2) ^ 2 ≤
      (2 * Real.sqrt (Real.exp ε - 1) * Real.exp (-dist p z)) ^ 2 := by
    rw [sin_sq_hypComparisonAngle_div_two (by linarith) (by linarith)]
    refine (div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) <
      Real.exp (dist p z + dist p x) / 8)
      (by linarith [exp_add_div_sixteen_le_sinh_mul hz hx])).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt h1e, Real.exp_sub, Real.exp_add, Real.exp_neg, inv_pow]
    field_simp [(Real.exp_pos (dist p z)).ne', (Real.exp_pos (dist p x)).ne']; ring
  linarith [angle_le_of_sin_sq_le (hypComparisonAngle_nonneg p z x)
    (hypComparisonAngle_le_pi p z x) (by positivity) hsin_sq]

/-- Almost-geodesic bound requiring only $\varepsilon + 1 \le d(p, z)$. -/
theorem hypComparisonAngle_le_of_almost_geodesic_of_add_le {p z x : X} {ε : ℝ}
    (halm : dist p z + dist z x ≤ dist p x + ε) (hz : ε + 1 ≤ dist p z) :
    hypComparisonAngle p z x ≤
      2 * Real.pi * Real.sqrt (Real.exp ε - 1) * Real.exp (-dist p z) :=
  hypComparisonAngle_le_of_almost_geodesic halm
    (by linarith [dist_triangle p z x]) (by linarith [dist_nonneg (x := z) (y := x)])

/-- Almost-betweenness lower bound: $\pi - \tilde{\angle}^{(-1)}_p(x, y) \le
2 \pi \sqrt{1 - e^{-\varepsilon}}$. -/
theorem pi_sub_hypComparisonAngle_le_of_almost_between {p x y : X} {ε : ℝ}
    (hbet : dist x p + dist p y ≤ dist x y + ε) (hx : 1 ≤ dist p x) (hy : 1 ≤ dist p y)
    (hε_le : ε ≤ dist p x + dist p y) :
    Real.pi - hypComparisonAngle p x y ≤ 2 * Real.pi * Real.sqrt (1 - Real.exp (-ε)) := by
  have hε : 0 ≤ ε := by linarith [dist_triangle x p y]
  have h1e : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hε))
  have hnum : Real.cosh (dist p x + dist p y) - Real.cosh (dist x y) ≤
      (1 - Real.exp (-ε)) / 2 * Real.exp (dist p x + dist p y) := by
    have h1 := cosh_add_sub_cosh_le (u := dist p x + dist p y - ε) hε; rw [sub_add_cancel] at h1
    have h2 : (Real.exp ε - 1) / 2 * Real.exp (dist p x + dist p y - ε) =
        (1 - Real.exp (-ε)) / 2 * Real.exp (dist p x + dist p y) := by
      rw [Real.exp_sub, Real.exp_neg]; field_simp [(Real.exp_pos ε).ne']
    have hcl : Real.cosh (dist p x + dist p y - ε) ≤ Real.cosh (dist x y) := Real.cosh_le_cosh.2
      (by rw [abs_of_nonneg (sub_nonneg.2 hε_le), abs_of_nonneg dist_nonneg, dist_comm p x]
          linarith)
    linarith
  have hsin_sq : Real.sin ((Real.pi - hypComparisonAngle p x y) / 2) ^ 2 ≤
      (2 * Real.sqrt (1 - Real.exp (-ε))) ^ 2 := by
    rw [sub_div, Real.sin_pi_div_two_sub, cos_sq_hypComparisonAngle_div_two (by linarith)
      (by linarith)]
    refine (div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) <
      Real.exp (dist p x + dist p y) / 8)
      (by linarith [exp_add_div_sixteen_le_sinh_mul hx hy])).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt h1e]; field_simp [(Real.exp_pos (dist p x + dist p y)).ne']; ring
  linarith [angle_le_of_sin_sq_le (sub_nonneg.2 (hypComparisonAngle_le_pi p x y))
    (by linarith [hypComparisonAngle_nonneg p x y]) (by positivity) hsin_sq]
end ExponentialDecay

/-! ### $\mathrm{CAT}(-1)$ Geodesic Spaces -/

section CATNegOne
/-- A $\mathrm{CAT}(-1)$ space: a geodesic pseudometric space in which every midpoint $m$ of $x, y$
satisfies $2 \cosh(d(x, y) / 2) \cosh d(z, m) \le \cosh d(z, x) + \cosh d(z, y)$. -/
class IsCATNegOneSpace (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Hyperbolic median comparison inequality at a metric midpoint $m$ of $x$ and $y$. -/
  cosh_dist_le_of_dist_eq_half {x y m : X} (hx : dist x m = dist x y / 2)
    (hy : dist m y = dist x y / 2) (z : X) :
    2 * Real.cosh (dist x y / 2) * Real.cosh (dist z m) ≤
      Real.cosh (dist z x) + Real.cosh (dist z y)

variable {X : Type*} [PseudoMetricSpace X]

theorem IsCATNegOneSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [IsCATNegOneSpace X] {f : Y → X} (hf : Isometry f) :
    IsCATNegOneSpace Y where
  toIsGeodesicSpace := ‹_›
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    simpa only [hf.dist_eq] using IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half (x := f x)
      (y := f y) (m := f m) (by simpa only [hf.dist_eq] using hx)
      (by simpa only [hf.dist_eq] using hy) (f z)

theorem IsCATNegOneSpace.of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    [IsCATNegOneSpace X] (e : X ≃ᵢ Y) : IsCATNegOneSpace Y :=
  have := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  IsCATNegOneSpace.of_isometry e.symm.isometry

/-- **Geodesic segment hyperbolic comparison inequality in a $\mathrm{CAT}(-1)$ space**. -/
theorem IsCATNegOneSpace.sinh_mul_cosh_dist_le [IsCATNegOneSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh (dist x y) * Real.cosh (dist z (γ t)) ≤
      Real.sinh ((1 - t) * dist x y) * Real.cosh (dist z x) +
        Real.sinh (t * dist x y) * Real.cosh (dist z y) := by
  set L := dist x y
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hL0 | hL
  · change (0 : ℝ) = L at hL0; simp [← hL0]
  let g : ℝ → ℝ := fun u ↦ Real.sinh L * Real.cosh (dist z (γ u)) -
    (Real.sinh ((1 - u) * L) * Real.cosh (dist z x) + Real.sinh (u * L) * Real.cosh (dist z y))
  suffices hg : g t ≤ 0 from sub_nonpos.1 hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.mul (Real.continuous_cosh.comp_continuousOn
      ((continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn))).sub
    (((Real.continuous_sinh.comp_continuousOn (by fun_prop)).mul continuousOn_const).add
      ((Real.continuous_sinh.comp_continuousOn (by fun_prop)).mul continuousOn_const))
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hgc
  suffices hu₀_le : g u₀ ≤ 0 from (hmax ht).trans hu₀_le
  by_contra! hpos
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 fun h ↦ by simp [g, hγ.source, ← h] at hpos
  have hu₀_lt : u₀ < 1 := lt_of_le_of_ne hu₀.2 fun h ↦ by simp [g, hγ.target, h] at hpos
  set δ := min u₀ (1 - u₀); have hδ : 0 < δ := lt_min hu₀_pos (sub_pos.2 hu₀_lt)
  have haI : u₀ - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left u₀ (1 - u₀)], by linarith⟩
  have hbI : u₀ + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [min_le_right u₀ (1 - u₀)]⟩
  have hcat := IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half
    (hγ.dist_apply_apply_midpoint haI hbI) (hγ.dist_apply_midpoint_apply haI hbI) z
  rw [show midpoint ℝ (u₀ - δ) (u₀ + δ) = u₀ by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring,
    hγ.dist_eq _ haI _ hbI, show u₀ - δ - (u₀ + δ) = -(2 * δ) by ring, abs_neg,
    abs_of_pos (by positivity), show 2 * δ * L / 2 = δ * L by ring] at hcat
  have hid (w : ℝ) : 2 * Real.cosh (δ * L) * Real.sinh (w * L) =
      Real.sinh ((w - δ) * L) + Real.sinh ((w + δ) * L) := by
    rw [sub_mul, add_mul, Real.sinh_sub, Real.sinh_add]; ring
  have hid1 := hid (1 - u₀); have hid2 := hid u₀
  rw [show 1 - u₀ - δ = 1 - (u₀ + δ) by ring, show 1 - u₀ + δ = 1 - (u₀ - δ) by ring] at hid1
  have hlin : 2 * Real.cosh (δ * L) * g u₀ - (g (u₀ - δ) + g (u₀ + δ)) =
      Real.sinh L * (2 * Real.cosh (δ * L) * Real.cosh (dist z (γ u₀)) -
        (Real.cosh (dist z (γ (u₀ - δ))) + Real.cosh (dist z (γ (u₀ + δ))))) := by
    dsimp only [g]; linear_combination -Real.cosh (dist z x) * hid1 - Real.cosh (dist z y) * hid2
  have hga : g (u₀ - δ) ≤ g u₀ := hmax haI; have hgb : g (u₀ + δ) ≤ g u₀ := hmax hbI
  nlinarith [mul_le_mul_of_nonneg_left hcat (Real.sinh_pos_iff.2 hL).le,
    Real.one_lt_cosh.2 (mul_pos hδ hL).ne']

/-- Every $\mathrm{CAT}(-1)$ pseudometric space is a $\mathrm{CAT}(0)$ space. -/
instance (priority := 50) IsCATNegOneSpace.toIsCATZeroSpace [IsCATNegOneSpace X] :
    TauCeti.IsCATZeroSpace X where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    set ℓ := dist x y / 2; have hmx : dist m x = ℓ := by rw [dist_comm, hx]
    rcases eq_or_lt_of_le (dist_nonneg (x := z) (y := m)) with hzm | hzm
    · have := dist_triangle x z y; rw [dist_comm x z] at this
      rw [← hzm]; nlinarith [dist_nonneg (x := x) (y := y), sq_nonneg (dist z x - dist z y)]
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hxy0 | hxy
    · have h0 (u : X) (hu : dist u m = 0) : dist z m = dist z u := le_antisymm
        (by simpa [hu] using dist_triangle z u m)
        (by simpa [hu, dist_comm m u] using dist_triangle z m u)
      rw [← hxy0, h0 x (by rw [hx]; simp [ℓ, ← hxy0]),
        ← h0 y (by rw [dist_comm, hy]; simp [ℓ, ← hxy0]),
        h0 x (by rw [hx]; simp [ℓ, ← hxy0])]; ring_nf; exact le_rfl
    have hℓ := half_pos hxy; have hmz : 0 < dist m z := by rwa [dist_comm]
    have hcat := IsCATNegOneSpace.cosh_dist_le_of_dist_eq_half hx hy z
    have hhyp : hypComparisonCos m z x + hypComparisonCos m z y ≤ 0 := by
      rw [hypComparisonCos_def, hypComparisonCos_def, hmx, hy, ← add_div, div_nonpos_iff]
      right; exact ⟨by rw [dist_comm m z]; linarith,
        (mul_pos (Real.sinh_pos_iff.2 hmz) (Real.sinh_pos_iff.2 hℓ)).le⟩
    have heuc := (add_le_add (comparisonCos_le_hypComparisonCos m z x)
      (comparisonCos_le_hypComparisonCos m z y)).trans hhyp
    rw [comparisonCos_def, comparisonCos_def, hmx, hy, ← add_div, div_nonpos_iff] at heuc
    rcases heuc with ⟨_, hle0⟩ | ⟨hnum, _⟩
    · exact absurd hle0 (not_le_of_gt (mul_pos (mul_pos two_pos hmz) hℓ))
    · rw [dist_comm m z] at hnum; dsimp only [ℓ] at hnum; linarith
end CATNegOne

/-! ### Comparison Angle Monotonicity, Alexandrov Angles, and Gromov Hyperbolicity -/

section AnglesAndHyperbolicity
variable {X : Type*} [MetricSpace X]

private lemma hypComparisonCos_anti_left_of_isCATNegOneSpace [IsCATNegOneSpace X]
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    {s s' t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hss' : s ≤ s') :
    hypComparisonCos p (γ s') (σ t) ≤ hypComparisonCos p (γ s) (σ t) := by
  have ha := dist_pos.2 hx.symm; have hb := dist_pos.2 hy.symm
  have hsI := Ioc_subset_Icc_self hs; have hs'I := Ioc_subset_Icc_self hs'
  have htI := Ioc_subset_Icc_self ht
  set r := s / s'; have hsr : r * s' = s := div_mul_cancel₀ s hs'.1.ne'
  have hτ := hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) hs'I; rw [hγ.source] at hτ
  have hcat := IsCATNegOneSpace.sinh_mul_cosh_dist_le hτ (σ t)
    ⟨(div_pos hs.1 hs'.1).le, (div_le_one hs'.1).2 hss'⟩
  rw [show AffineMap.lineMap (0 : ℝ) s' r = s by rw [AffineMap.lineMap_apply_ring', ← hsr]; ring,
    dist_comm (σ t) (γ s), dist_comm (σ t) p, dist_comm (σ t) (γ s'),
    hγ.dist_source_apply hs'I, hσ.dist_source_apply htI,
    show (1 - r) * (s' * dist p x) = s' * dist p x - s * dist p x by
      rw [sub_mul, one_mul, ← mul_assoc, hsr],
    show r * (s' * dist p x) = s * dist p x by rw [← mul_assoc, hsr], Real.sinh_sub] at hcat
  have hsh_b := Real.sinh_pos_iff.2 (mul_pos ht.1 hb)
  rw [hypComparisonCos_def, hypComparisonCos_def, hγ.dist_source_apply hs'I,
    hγ.dist_source_apply hsI, hσ.dist_source_apply htI,
    div_le_div_iff₀ (mul_pos (Real.sinh_pos_iff.2 (mul_pos hs'.1 ha)) hsh_b)
      (mul_pos (Real.sinh_pos_iff.2 (mul_pos hs.1 ha)) hsh_b)]
  nlinarith

/-- In a $\mathrm{CAT}(-1)$ space, `Metric.hypComparisonCos` along geodesic segments from $p$ is
coordinatewise nonincreasing on $(0, 1]^2$. -/
theorem hypComparisonCos_anti_of_isCATNegOneSpace [IsCATNegOneSpace X] {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    hypComparisonCos p (γ s') (σ t') ≤ hypComparisonCos p (γ s) (σ t) := by
  rw [hypComparisonCos_comm p (γ s') (σ t')]
  refine (hypComparisonCos_anti_left_of_isCATNegOneSpace hy hx hσ hγ ht ht' hs' htt').trans ?_
  rw [hypComparisonCos_comm]
  exact hypComparisonCos_anti_left_of_isCATNegOneSpace hx hy hγ hσ hs hs' ht hss'

/-- In a $\mathrm{CAT}(-1)$ space, `Metric.hypComparisonAngle` along geodesic segments from $p$ is
coordinatewise nondecreasing on $(0, 1]^2$. -/
theorem hypComparisonAngle_mono_of_isCATNegOneSpace [IsCATNegOneSpace X] {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s s' t t' : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (hss' : s ≤ s') (htt' : t ≤ t') :
    hypComparisonAngle p (γ s) (σ t) ≤ hypComparisonAngle p (γ s') (σ t') :=
  Real.arccos_le_arccos
    (hypComparisonCos_anti_of_isCATNegOneSpace hx hy hγ hσ hs hs' ht ht' hss' htt')

/-- In a $\mathrm{CAT}(-1)$ space, `Metric.hypComparisonAngle` along geodesic segments starting at
$p$ converges to `Metric.alexandrovAngle γ σ`. -/
theorem tendsto_hypComparisonAngle_of_isCATNegOneSpace [IsCATNegOneSpace X] {p x y : X}
    {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y) :
    Tendsto (fun q : ℝ × ℝ ↦ hypComparisonAngle p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (alexandrovAngle γ σ)) := by
  have hhas := hasAlexandrovAngle_of_isCATZeroSpace hx hy hγ hσ
  have hcos_euc : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ σ))) :=
    (Real.continuous_cos.continuousAt.tendsto.comp hhas.tendsto_alexandrovAngle).congr fun q ↦ by
      simp only [Function.comp_apply, hγ.source, cos_comparisonAngle]
  have ha := dist_pos.2 hx.symm; have hb := dist_pos.2 hy.symm
  have hr (c : ℝ) (hc : 0 < c) : Tendsto (fun u : ℝ ↦ u * c / Real.sinh (u * c)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_self_div_sinh.comp (tendsto_nhdsWithin_iff.2 ⟨by
      simpa only [zero_mul] using
        (Continuous.tendsto (f := fun u : ℝ ↦ u * c) (by fun_prop) 0).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hu hc⟩)
  have h1 := (hr (dist p x) ha).comp (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h2 := (hr (dist p y) hb).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hlim : Tendsto (fun q : ℝ × ℝ ↦ 1 - (q.1 * dist p x / Real.sinh (q.1 * dist p x)) *
      (q.2 * dist p y / Real.sinh (q.2 * dist p y)) * (1 - comparisonCos p (γ q.1) (σ q.2)))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ σ))) := by
    simpa only [Function.comp_apply, one_mul, sub_sub_cancel] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((h1.mul h2).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos_euc))
  have hcos_hyp : Tendsto (fun q : ℝ × ℝ ↦ hypComparisonCos p (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ σ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcos_euc hlim
      (Eventually.of_forall fun q ↦ comparisonCos_le_hypComparisonCos p (γ q.1) (σ q.2)) ?_
    filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
      with q hq
    have hd1 := hγ.dist_source_apply ⟨hq.1.1.le, hq.1.2.le⟩
    have hd2 := hσ.dist_source_apply ⟨hq.2.1.le, hq.2.2.le⟩
    have hbd := one_sub_comparisonCos_mul_le_one_sub_hypComparisonCos
      (p := p) (x := γ q.1) (y := σ q.2) (by rw [hd1]; exact mul_pos hq.1.1 ha)
      (by rw [hd2]; exact mul_pos hq.2.1 hb)
    rw [hd1, hd2] at hbd; linarith
  have harc := Real.continuous_arccos.continuousAt.tendsto.comp hcos_hyp
  rw [Real.arccos_cos hhas.alexandrovAngle_nonneg hhas.alexandrovAngle_le_pi] at harc
  exact harc.congr fun _ ↦ rfl

/-- In a $\mathrm{CAT}(-1)$ space, `Metric.alexandrovAngle γ σ` is bounded above by
$\tilde{\angle}^{(-1)}_p(\gamma(s), \sigma(t))$ for all $s, t \in (0, 1]$. -/
theorem alexandrovAngle_le_hypComparisonAngle_of_isCATNegOneSpace [IsCATNegOneSpace X]
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) : alexandrovAngle γ σ ≤ hypComparisonAngle p (γ s) (σ t) := by
  have : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Filter.prod_neBot.2 ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
  refine le_of_tendsto (tendsto_hypComparisonAngle_of_isCATNegOneSpace hx hy hγ hσ) ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT hs.1) (Ioo_mem_nhdsGT ht.1)] with q hq
  exact hypComparisonAngle_mono_of_isCATNegOneSpace hx hy hγ hσ
    ⟨hq.1.1, hq.1.2.le.trans hs.2⟩ hs ⟨hq.2.1, hq.2.2.le.trans ht.2⟩ ht hq.1.2.le hq.2.2.le

/-- In a $\mathrm{CAT}(-1)$ space, `Metric.alexandrovAngle γ σ ≤ hypComparisonAngle p x y`. -/
theorem alexandrovAngle_le_hypComparisonAngle_endpoints_of_isCATNegOneSpace [IsCATNegOneSpace X]
    {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) : alexandrovAngle γ σ ≤ hypComparisonAngle p x y := by
  simpa only [hγ.target, hσ.target] using alexandrovAngle_le_hypComparisonAngle_of_isCATNegOneSpace
    hx hy hγ hσ ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩

/-- Exponential decay of Alexandrov angles in a $\mathrm{CAT}(-1)$ space. -/
theorem alexandrovAngle_exp_decay_of_isCATNegOneSpace [IsCATNegOneSpace X]
    {p x y : X} {γ σ : ℝ → X} {C : ℝ} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    (hxy : dist x y ≤ C) :
    alexandrovAngle γ σ ≤ Real.pi * Real.exp (3 * C / 2 + 1) * Real.exp (-dist p x) :=
  (alexandrovAngle_le_hypComparisonAngle_endpoints_of_isCATNegOneSpace hx hy hγ hσ).trans
    (hypComparisonAngle_le_exp_of_dist_le hxy)

/-- Almost-geodesic Alexandrov angle bound in a $\mathrm{CAT}(-1)$ space. -/
theorem alexandrovAngle_le_of_almost_geodesic_of_isCATNegOneSpace [IsCATNegOneSpace X]
    {p z x : X} {γ σ : ℝ → X} {ε : ℝ} (hz : z ≠ p) (hx : x ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p z) (hσ : TauCeti.IsGeodesicSegment σ p x)
    (halm : dist p z + dist z x ≤ dist p x + ε) (hdist : ε + 1 ≤ dist p z) :
    alexandrovAngle γ σ ≤ 2 * Real.pi * Real.sqrt (Real.exp ε - 1) * Real.exp (-dist p z) :=
  (alexandrovAngle_le_hypComparisonAngle_endpoints_of_isCATNegOneSpace hz hx hγ hσ).trans
    (hypComparisonAngle_le_of_almost_geodesic_of_add_le halm hdist)

private lemma tendsto_comparisonAngle_pi_of_dist_eq_add {p x y : X} {γ σ : ℝ → X}
    (hx : x ≠ p) (hy : y ≠ p) (hγ : TauCeti.IsGeodesicSegment γ p x)
    (hσ : TauCeti.IsGeodesicSegment σ p y) (hbet : dist x y = dist x p + dist p y) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 Real.pi) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)] with q hq
  have hsI : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.le⟩
  have htI : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
  have hne1 : γ q.1 ≠ p := fun h ↦
    (mul_pos hq.1.1 (dist_pos.2 hx.symm)).ne' (by simpa [h] using (hγ.dist_source_apply hsI).symm)
  have hne2 : σ q.2 ≠ p := fun h ↦
    (mul_pos hq.2.1 (dist_pos.2 hy.symm)).ne' (by simpa [h] using (hσ.dist_source_apply htI).symm)
  rw [hγ.source, eq_comm, comparisonAngle_eq_pi_iff hne1 hne2]
  have h1 := dist_triangle (γ q.1) p (σ q.2); have h2 := dist_triangle4 x (γ q.1) (σ q.2) y
  rw [dist_comm x (γ q.1)] at h2; rw [dist_comm x p] at hbet; rw [dist_comm (γ q.1) p] at h1 ⊢
  linarith [hγ.dist_source_apply hsI, hγ.dist_apply_target hsI,
    hσ.dist_source_apply htI, hσ.dist_apply_target htI]

theorem hasAlexandrovAngle_of_dist_eq_add {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    (hbet : dist x y = dist x p + dist p y) : HasAlexandrovAngle γ σ :=
  hasAlexandrovAngle_iff.2 ⟨Real.pi, tendsto_comparisonAngle_pi_of_dist_eq_add hx hy hγ hσ hbet⟩

theorem alexandrovAngle_eq_pi_of_dist_eq_add {p x y : X} {γ σ : ℝ → X} (hx : x ≠ p) (hy : y ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hσ : TauCeti.IsGeodesicSegment σ p y)
    (hbet : dist x y = dist x p + dist p y) : alexandrovAngle γ σ = Real.pi :=
  alexandrovAngle_eq_of_tendsto (tendsto_comparisonAngle_pi_of_dist_eq_add hx hy hγ hσ hbet)

/-- At an interior point of a nondegenerate geodesic segment, the Alexandrov angle is $\pi$. -/
theorem alexandrovAngle_eq_pi_of_geodesic {x y : X} {γ : ℝ → X} (hxy : x ≠ y)
    (hγ : TauCeti.IsGeodesicSegment γ x y) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    alexandrovAngle (fun s ↦ γ (AffineMap.lineMap t₀ 0 s))
        (fun s ↦ γ (AffineMap.lineMap t₀ 1 s)) = Real.pi := by
  have ht₀I := Ioo_subset_Icc_self ht₀
  have hγ₁ : TauCeti.IsGeodesicSegment (fun s ↦ γ (AffineMap.lineMap t₀ 0 s)) (γ t₀) x := by
    simpa only [hγ.source] using hγ.comp_lineMap ht₀I (left_mem_Icc.2 zero_le_one)
  have hγ₂ : TauCeti.IsGeodesicSegment (fun s ↦ γ (AffineMap.lineMap t₀ 1 s)) (γ t₀) y := by
    simpa only [hγ.target] using hγ.comp_lineMap ht₀I (right_mem_Icc.2 zero_le_one)
  have hxne : x ≠ γ t₀ := fun h ↦
    (mul_pos ht₀.1 (dist_pos.2 hxy)).ne' (by simpa [← h] using (hγ.dist_source_apply ht₀I).symm)
  have hyne : y ≠ γ t₀ := fun h ↦ (mul_pos (sub_pos.2 ht₀.2) (dist_pos.2 hxy)).ne'
    (by simpa [← h] using (hγ.dist_apply_target ht₀I).symm)
  exact alexandrovAngle_eq_pi_of_dist_eq_add hxne hyne hγ₁ hγ₂
    (by rw [hγ.dist_source_apply ht₀I, hγ.dist_apply_target ht₀I]; ring)

private lemma dist_le_arcosh_three_div_two_of_le_gromovProduct [IsCATNegOneSpace X]
    {w x y : X} {γ₁ γ₂ : ℝ → X} {r : ℝ} (hr : 0 < r) (hrxy : r ≤ gromovProduct w x y)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ w x) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ w y) :
    dist (γ₁ (r / dist w x)) (γ₂ (r / dist w y)) ≤ Real.arcosh (3 / 2) := by
  set a := dist w x; set b := dist w y; set c := dist x y
  have hra := hrxy.trans (gromovProduct_le_dist_left w x y)
  have hrb := hrxy.trans (gromovProduct_le_dist_right w x y)
  have ha : 0 < a := hr.trans_le hra; have hb : 0 < b := hr.trans_le hrb
  have hsI : r / a ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr ha, (div_le_one ha).2 hra⟩
  have htI : r / b ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hr hb, (div_le_one hb).2 hrb⟩
  set px := γ₁ (r / a); set py := γ₂ (r / b)
  have hpx : dist w px = r := by
    rw [hγ₁.dist_source_apply (Ioc_subset_Icc_self hsI), div_mul_cancel₀ _ ha.ne']
  have hpy : dist w py = r := by
    rw [hγ₂.dist_source_apply (Ioc_subset_Icc_self htI), div_mul_cancel₀ _ hb.ne']
  have hanti := hypComparisonCos_anti_of_isCATNegOneSpace (dist_pos.1 ha).symm (dist_pos.1 hb).symm
    hγ₁ hγ₂ hsI ⟨zero_lt_one, le_rfl⟩ htI ⟨zero_lt_one, le_rfl⟩ hsI.2 htI.2
  rw [hγ₁.target, hγ₂.target] at hanti
  have hsh_r := Real.sinh_pos_iff.2 hr; have hsh_a : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  have hsh_b : 0 < Real.sinh b := Real.sinh_pos_iff.2 hb
  have h1 : 1 - hypComparisonCos w px py = (Real.cosh (dist px py) - 1) / Real.sinh r ^ 2 := by
    rw [hypComparisonCos_def, hpx, hpy]; field_simp [hsh_r.ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have h2 : 1 - hypComparisonCos w x y =
      (Real.cosh c - Real.cosh (a - b)) / (Real.sinh a * Real.sinh b) := by
    rw [hypComparisonCos_def, Real.cosh_sub]
    change 1 - (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b) = _
    field_simp [hsh_a.ne', hsh_b.ne']; ring
  have hcosh_c : Real.cosh c - Real.cosh (a - b) ≤ 2 * Real.sinh (a - r) * Real.sinh (b - r) := by
    have hc : Real.cosh c ≤ Real.cosh (a + b - 2 * r) := Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)]; rw [gromovProduct_eq] at hrxy
      linarith)
    have h1' := Real.cosh_add (a - r) (b - r); have h2' := Real.cosh_sub (a - r) (b - r)
    rw [show a - r + (b - r) = a + b - 2 * r by ring] at h1'
    rw [show a - r - (b - r) = a - b by ring] at h2'; linarith
  have hba : 2 * Real.sinh (a - r) * Real.sinh r ≤ Real.sinh a := by
    simpa [sub_add_cancel] using two_mul_sinh_mul_sinh_le_sinh_add (sub_nonneg.2 hra) hr.le
  have hbb : 2 * Real.sinh (b - r) * Real.sinh r ≤ Real.sinh b := by
    simpa [sub_add_cancel] using two_mul_sinh_mul_sinh_le_sinh_add (sub_nonneg.2 hrb) hr.le
  have hcosh_le : Real.cosh (dist px py) ≤ 3 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith :
      (Real.cosh (dist px py) - 1) / Real.sinh r ^ 2 ≤
        (Real.cosh c - Real.cosh (a - b)) / (Real.sinh a * Real.sinh b)) (sq_nonneg (Real.sinh r))
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hsh_r.ne')] at hmul
    have hprod := mul_le_mul hba hbb (by positivity) hsh_a.le
    have hfrac : (Real.cosh c - Real.cosh (a - b)) / (Real.sinh a * Real.sinh b) *
        Real.sinh r ^ 2 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hsh_a hsh_b)]
      linarith [mul_le_mul_of_nonneg_right hcosh_c (sq_nonneg (Real.sinh r))]
    linarith
  simpa only [Real.arcosh_cosh dist_nonneg] using (Real.arcosh_le_arcosh
    (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)) (by norm_num : (0 : ℝ) < 3 / 2)).2 hcosh_le

/-- Every $\mathrm{CAT}(-1)$ metric space is Gromov $\mathrm{arcosh}(3 / 2)$-hyperbolic. -/
theorem IsCATNegOneSpace.isGromovHyperbolicWith [IsCATNegOneSpace X] :
    IsGromovHyperbolicWith (Real.arcosh (3 / 2)) X := by
  refine isGromovHyperbolicWith_iff.2 ⟨Real.arcosh_nonneg (by norm_num), fun w x y z ↦ ?_⟩
  set r := min (gromovProduct w x y) (gromovProduct w y z)
  rcases le_or_gt r 0 with hr0 | hr
  · linarith [gromovProduct_nonneg w x z, Real.arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2)]
  obtain ⟨γx, hγx⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w x
  obtain ⟨γy, hγy⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w y
  obtain ⟨γz, hγz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w z
  have hrl : r ≤ gromovProduct w x y := min_le_left _ _
  have hrr : r ≤ gromovProduct w y z := min_le_right _ _
  have h1 := dist_le_arcosh_three_div_two_of_le_gromovProduct hr hrl hγx hγy
  have h2 := dist_le_arcosh_three_div_two_of_le_gromovProduct hr hrr hγy hγz
  have hra := hrl.trans (gromovProduct_le_dist_left w x y)
  have hrc := hrr.trans (gromovProduct_le_dist_right w y z)
  have ha := hr.trans_le hra; have hc := hr.trans_le hrc
  have hdx : dist x (γx (r / dist w x)) = dist w x - r := by
    rw [dist_comm, hγx.dist_apply_target ⟨(div_pos hr ha).le, (div_le_one ha).2 hra⟩,
      sub_mul, one_mul, div_mul_cancel₀ _ ha.ne']
  have hdz : dist (γz (r / dist w z)) z = dist w z - r := by
    rw [hγz.dist_apply_target ⟨(div_pos hr hc).le, (div_le_one hc).2 hrc⟩,
      sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
  rw [gromovProduct_eq]; linarith [dist_triangle4 x (γx (r / dist w x)) (γy (r / dist w y)) z,
    dist_triangle (γy (r / dist w y)) (γz (r / dist w z)) z]

/-- Every $\mathrm{CAT}(-1)$ metric space is Gromov hyperbolic. -/
theorem IsCATNegOneSpace.isGromovHyperbolic [IsCATNegOneSpace X] : IsGromovHyperbolic X :=
  IsCATNegOneSpace.isGromovHyperbolicWith.isGromovHyperbolic
end AnglesAndHyperbolicity

/-! ### Concrete Canonical Witnesses -/

section Witnesses
/-- The real line $\mathbb{R}$ is a $\mathrm{CAT}(-1)$ metric space. -/
instance instIsCATNegOneSpaceReal : IsCATNegOneSpace ℝ where
  toIsGeodesicSpace := inferInstance
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    have hm : m = (x + y) / 2 := by
      rw [eq_midpoint_of_dist_eq_half hx hy, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring
    simp only [Real.dist_eq, Real.cosh_abs]
    rw [show |x - y| / 2 = |(x - y) / 2| by rw [abs_div, abs_of_pos (zero_lt_two (α := ℝ))],
      Real.cosh_abs, show z - x = (z - m) - (x - y) / 2 by linarith,
      show z - y = (z - m) + (x - y) / 2 by linarith]
    linarith [Real.cosh_add (z - m) ((x - y) / 2), Real.cosh_sub (z - m) ((x - y) / 2)]

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not a $\mathrm{CAT}(-1)$ metric space. -/
theorem not_isCATNegOneSpace_euclideanSpace_fin_two :
    ¬ IsCATNegOneSpace (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_isGromovHyperbolic_euclideanSpace_fin_two h.isGromovHyperbolic
end Witnesses
end Metric

namespace PaperLib.Geometry.Hyperbolic.HyperboloidSpace
open TauCeti PaperLib.Geometry.Hyperbolic
section CATNegOne
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperboloid model `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a geodesic metric
  space. -/
instance instIsGeodesicSpace : TauCeti.IsGeodesicSpace (HyperboloidSpace E) where
  exists_isGeodesicSegment x y := by
    by_cases hxy : x = y
    · subst hxy; exact ⟨fun _ ↦ x, TauCeti.isGeodesicSegment_const x⟩
    set L := dist x y
    have hL := dist_pos.2 hxy; have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.2 hL
    have hlxy : lorentzForm (x.toHyperboloid : ℝ × E) y.toHyperboloid = -Real.cosh L := by
      linarith [cosh_dist x y]
    let w := Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid
    have hw_sq : lorentzForm (w : ℝ × E) w = Real.sinh L ^ 2 := by
      have h1 := Hyperboloid.lorentzForm_tangentProjection_self x.toHyperboloid y.toHyperboloid
      rw [Hyperboloid.lorentzForm_self_eq_neg_one, hlxy, neg_sq] at h1
      change lorentzForm (Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid : ℝ × E)
        (Hyperboloid.tangentProjection x.toHyperboloid y.toHyperboloid) = _
      linarith [Real.cosh_sq_sub_sinh_sq L]
    let v : Hyperboloid.tangent x.toHyperboloid := (Real.sinh L)⁻¹ • w
    have hv : lorentzForm (v : ℝ × E) v = 1 := by
      change lorentzForm ((Real.sinh L)⁻¹ • (w : ℝ × E)) ((Real.sinh L)⁻¹ • (w : ℝ × E)) = 1
      simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
    refine ⟨fun t ↦ geodesicLine x v hv (t * L), by simp only [zero_mul, geodesicLine_zero], ?_,
      fun s _ t _ ↦ by rw [dist_geodesicLine, ← sub_mul, abs_mul, abs_of_pos hL]⟩
    apply ext; rw [one_mul, val_geodesicLine]
    change Real.cosh L • (x.toHyperboloid : ℝ × E) +
        Real.sinh L • ((Real.sinh L)⁻¹ • (w : ℝ × E)) = (y.toHyperboloid : ℝ × E)
    rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul,
      show (w : ℝ × E) = _ from Hyperboloid.coe_tangentProjection _ _, hlxy, neg_smul]; abel

/-- The hyperboloid model `PaperLib.Geometry.Hyperbolic.HyperboloidSpace E` is a
  $\mathrm{CAT}(-1)$ metric space. -/
instance instIsCATNegOneSpace : Metric.IsCATNegOneSpace (HyperboloidSpace E) where
  toIsGeodesicSpace := inferInstance
  cosh_dist_le_of_dist_eq_half {x y m} hx hy z := by
    set m₀ := midpoint x y; have hden : 0 < 2 * Real.cosh (dist x y / 2) := by positivity
    have hmid_eq : m = m₀ := dist_eq_zero.1 <| Real.cosh_injOn dist_nonneg le_rfl <| by
      rw [Real.cosh_zero, cosh_dist, val_midpoint, hyperboloidNormalize_def,
        sqrt_minkowskiNormSq_add]; simp only [map_add, map_smul, smul_eq_mul]
      have h1 := cosh_dist m x; have h2 := cosh_dist m y; rw [dist_comm, hx] at h1; rw [hy] at h2
      field_simp [hden.ne']; linarith
    rw [hmid_eq, cosh_dist, val_midpoint, hyperboloidNormalize_def, sqrt_minkowskiNormSq_add]
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp [hden.ne']; linarith [cosh_dist z x, cosh_dist z y]
end CATNegOne
end PaperLib.Geometry.Hyperbolic.HyperboloidSpace
end
