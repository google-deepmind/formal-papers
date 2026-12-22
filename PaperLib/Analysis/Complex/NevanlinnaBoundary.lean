/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Boundary
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# Open-Set Stieltjes–Perron Vanishing and Differentiation of Nevanlinna Integrals

This module extends `TauCeti.Analysis.Complex.Pick.Boundary` and
`TauCeti.Analysis.Complex.Pick.Nevanlinna` in three directions needed for spectral and
boundary-value analysis of Pick/Herglotz–Nevanlinna functions:

1. **Open-set Stieltjes–Perron vanishing**: covering an open subset `E ⊆ ℝ` by countably many
   compact rational intervals `[p, q]` lifts the compact-interval vanishing theorem
   `TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add` to arbitrary open subsets `E` on
   which the imaginary part extends continuously (or holomorphically, locally or globally) to `0`
   along `E`.
2. **Differentiation and holomorphic continuation off the support**: the Nevanlinna kernel
   `z ↦ (1 + t * z) / (t - z)` differentiates under the integral sign both off the real axis
   (with explicit uniform derivative bounds on `UpperHalfPlane.upperHalfPlaneSet` and on the
   imaginary axis `i * y`) and across any open zero-measure subset `U ⊆ ℝ` (`mu U = 0`).
   Coupled with the identity theorem on a small disk, any holomorphic continuation across `x₀ ∈ U`
   has real value and real derivative `beta + ∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu` at `x₀`.
3. **Non-vacuity and sharpness witnesses**: explicit computations for the Dirac mass
   `Measure.dirac 0` (`z ↦ -z⁻¹`), verifying vanishing on `(0, ∞)` and `(-∞, 0)`, exact
   derivative `1` at `x₀ = 1`, and failure of continuity, differentiability, and holomorphic
   continuation at the atom `x₀ = 0`.

## Main declarations

* `Complex.measure_eq_zero_of_isOpen_of_eq_nevanlinnaKernel_add`: open-set Stieltjes–Perron
  vanishing via local rectangle continuity and zero boundary imaginary part.
* `Complex.measure_eq_zero_of_local_differentiableOn_of_eq_nevanlinnaKernel_add`: local
  holomorphic-continuation Stieltjes–Perron vanishing.
* `Complex.measure_eq_zero_of_differentiableOn_of_eq_nevanlinnaKernel_add`: global open-domain
  holomorphic-continuation Stieltjes–Perron vanishing.
* `Complex.hasDerivAt_nevanlinnaKernel`,
  `Complex.integrable_nevanlinnaKernel_of_im_ne_zero`: complex derivative
  `(1 + t ^ 2) / (t - z) ^ 2` and nonreal kernel integrability.
* `Complex.integrable_deriv_nevanlinnaKernel_upperHalfPlane`,
  `Complex.hasDerivAt_integral_nevanlinnaKernel_upperHalfPlane`,
  `Complex.norm_deriv_integral_nevanlinnaKernel_I_mul_le`: differentiation under the integral on
  the upper half-plane and derivative norm estimate on the imaginary axis.
* `Complex.hasDerivAt_integral_nevanlinnaKernel_of_measure_eq_zero`,
  `Complex.differentiableOn_integral_nevanlinnaKernel_of_measure_eq_zero`,
  `Complex.analyticOnNhd_integral_nevanlinnaKernel_of_measure_eq_zero`,
  `Complex.integrable_one_add_sq_div_sub_sq_of_measure_eq_zero`,
  `Complex.integral_deriv_nevanlinnaKernel_ofReal_eq`: differentiation, holomorphicity, and
  real-valued derivative formula across an open null set `U ⊆ ℝ`.
* `Complex.eqOn_ball_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel`,
  `Complex.eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel`,
  `Complex.deriv_eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel`: holomorphic continuation,
  boundary value, and derivative formula for a continuation across `x₀ ∈ U`.
* `Complex.integral_nevanlinnaKernel_dirac_zero`,
  `Complex.hasDerivAt_integral_nevanlinnaKernel_dirac_zero`,
  `Complex.deriv_integral_nevanlinnaKernel_dirac_zero_one`,
  `Complex.dirac_zero_nonvacuity_witness`,
  `Complex.not_continuousAt_integral_nevanlinnaKernel_dirac_zero_at_zero`,
  `Complex.not_exists_differentiableOn_ball_dirac_zero`: Dirac-mass non-vacuity and sharpness
  witnesses.

## References

* N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*,
  Oliver & Boyd, 1965, Section 3.1.
* W. F. Donoghue, Jr., *Monotone Matrix Functions and Analytic Continuation*,
  Springer, 1974, Chapter II.
* R. Schilling, R. Song, Z. Vondraček, *Bernstein Functions: Theory and Applications*,
  2nd ed., de Gruyter, 2012, Chapter 6.
* Paata Ivanisvili, *The Hayman--Wu constant is $π^2$*, arXiv:2608.12844 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology

namespace Complex

/-! ### Section 1: Open-set Stieltjes–Perron vanishing -/

/-- A subset of `ℝ` covered at every point by an open interval whose closed hull is `mu`-null
has `mu`-measure zero, via a countable rational interval covering. -/
private theorem measure_eq_zero_of_forall_mem_exists_Icc_eq_zero {mu : Measure ℝ} {E : Set ℝ}
    (hloc : ∀ x ∈ E, ∃ a b : ℝ, a < x ∧ x < b ∧ mu (Icc a b) = 0) :
    mu E = 0 := by
  let S : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) < pq.2 ∧ mu (Icc (pq.1 : ℝ) pq.2) = 0}
  have hcov : E ⊆ ⋃ pq ∈ S, Icc (pq.1 : ℝ) pq.2 := by
    intro x hx
    obtain ⟨a, b, hax, hxb, hmu⟩ := hloc x hx
    obtain ⟨p, hap, hpx⟩ := exists_rat_btwn hax
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn hxb
    refine mem_iUnion₂.2 ⟨(p, q), ⟨hpx.trans hxq, ?_⟩, hpx.le, hxq.le⟩
    exact measure_mono_null (Icc_subset_Icc hap.le hqb.le) hmu
  exact measure_mono_null hcov
    ((measure_biUnion_null_iff (Set.to_countable S)).2 fun pq hpq => hpq.2)

/-- **Open-set Stieltjes–Perron vanishing theorem.** If `F` has a Nevanlinna representation on the
upper half-plane with finite measure `mu`, and around every point of an open set `E ⊆ ℝ` there is
a closed rectangle `[a, b] × [0, d]` with `a < x < b` and `[a, b] ⊆ E` on which `Im F` is
continuous and vanishes on `[a, b]`, then `mu E = 0`. -/
theorem measure_eq_zero_of_isOpen_of_eq_nevanlinnaKernel_add
    {mu : Measure ℝ} [IsFiniteMeasure mu] {F : ℂ → ℂ} {beta c : ℝ}
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (beta : ℂ) * z + ∫ x, nevanlinnaKernel z x ∂mu + c)
    {E : Set ℝ} (hE : IsOpen E)
    (hloc : ∀ x ∈ E, ∃ a b d : ℝ, a < x ∧ x < b ∧ Icc a b ⊆ E ∧ 0 < d ∧
      ContinuousOn (fun z => (F z).im) (Icc a b ×ℂ Icc 0 d) ∧
      ∀ u ∈ Icc a b, (F (u : ℂ)).im = 0) :
    mu E = 0 := by
  refine measure_eq_zero_of_forall_mem_exists_Icc_eq_zero fun x hx => ?_
  obtain ⟨r, hr, _⟩ := Metric.isOpen_iff.mp hE x hx
  obtain ⟨a, b, d, hax, hxb, _, hd, hcont, hzero⟩ := hloc x hx
  set a' : ℝ := max a (x - r / 2)
  set b' : ℝ := min b (x + r / 2)
  have ha'x : a' < x := max_lt hax (by linarith)
  have hxb' : x < b' := lt_min hxb (by linarith)
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hrect : (Icc a' b' ×ℂ Icc 0 d : Set ℂ) ⊆ (Icc a b ×ℂ Icc 0 d : Set ℂ) :=
    fun _ hz => ⟨hsub hz.1, hz.2⟩
  exact ⟨a', b', ha'x, hxb',
    measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep (ha'x.trans hxb') hd
      (hcont.mono hrect) fun u hu => hzero u (hsub hu)⟩

private lemma reProdIm_Icc_subset_ball {x δ r : ℝ} (hδ : 0 < δ) (h2 : 2 * δ < r) :
    (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ : Set ℂ) ⊆ Metric.ball (x : ℂ) r := by
  intro z hz
  rw [Complex.mem_reProdIm] at hz
  obtain ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩ := hz
  have hr : 0 < r := by linarith
  rw [Metric.mem_ball, Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hr.le,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hz2),
    mul_nonneg hz3 (sub_nonneg.mpr hz4)]

/-- **Local holomorphic-continuation Stieltjes–Perron vanishing.** If `F` has a Nevanlinna
representation on the upper half-plane with finite measure `mu`, and near every `x ∈ E` there is
a holomorphic function `G` on `ball (x : ℂ) r` agreeing with `F` on the upper half-ball and having
zero imaginary part on the real diameter, then `mu E = 0`. -/
theorem measure_eq_zero_of_local_differentiableOn_of_eq_nevanlinnaKernel_add
    {mu : Measure ℝ} [IsFiniteMeasure mu] {F : ℂ → ℂ} {beta c : ℝ}
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (beta : ℂ) * z + ∫ x, nevanlinnaKernel z x ∂mu + c)
    {E : Set ℝ}
    (hloc : ∀ x ∈ E, ∃ r > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Metric.ball (x : ℂ) r) ∧
      EqOn G F (Metric.ball (x : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) ∧
      ∀ u ∈ Metric.ball (x : ℂ) r ∩ {z : ℂ | z.im = 0}, (G u).im = 0) :
    mu E = 0 := by
  refine measure_eq_zero_of_forall_mem_exists_Icc_eq_zero fun x hx => ?_
  obtain ⟨r, hr, G, hG, hEq, hGim⟩ := hloc x hx
  set δ : ℝ := r / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have hrect : (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ : Set ℂ) ⊆ Metric.ball (x : ℂ) r :=
    reProdIm_Icc_subset_ball hδ (by linarith)
  let H : ℂ → ℂ := fun z => if z.im = 0 then G z else F z
  have hHrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      H z = (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c := by
    intro z hz
    have hzim : z.im ≠ 0 := ne_of_gt hz
    simp only [H, hzim, ↓reduceIte]
    exact hrep z hz
  have hHEq : EqOn (fun z => (H z).im) (fun z => (G z).im) (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ) := by
    intro z hz
    have hzB : z ∈ Metric.ball (x : ℂ) r := hrect hz
    rw [Complex.mem_reProdIm] at hz
    by_cases hzim : z.im = 0
    · simp [H, hzim]
    · have hzpos : 0 < z.im := lt_of_le_of_ne hz.2.1 (Ne.symm hzim)
      simp only [H, hzim, ↓reduceIte]
      rw [hEq ⟨hzB, hzpos⟩]
  have hGcont : ContinuousOn (fun z => (G z).im) (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ) :=
    (Complex.continuous_im.comp_continuousOn hG.continuousOn).mono hrect
  have hHcont : ContinuousOn (fun z => (H z).im) (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ) :=
    hGcont.congr hHEq
  have hHzero : ∀ u ∈ Icc (x - δ) (x + δ), (H (u : ℂ)).im = 0 := by
    intro u hu
    have huB : (u : ℂ) ∈ Metric.ball (x : ℂ) r :=
      hrect (Complex.mem_reProdIm.mpr ⟨by simpa using hu, by simpa using hδ.le⟩)
    simp only [H, Complex.ofReal_im, ↓reduceIte]
    exact hGim (u : ℂ) ⟨huB, by simp⟩
  exact ⟨x - δ, x + δ, by linarith, by linarith,
    measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hHrep (by linarith) hδ hHcont hHzero⟩

/-- **Global holomorphic-continuation Stieltjes–Perron vanishing.** If `F` has a Nevanlinna
representation on the upper half-plane with finite measure `mu`, continues holomorphically to an
open set `W ⊆ ℂ` containing an open real set `E ⊆ ℝ`, and is real on `E`, then `mu E = 0`. -/
theorem measure_eq_zero_of_differentiableOn_of_eq_nevanlinnaKernel_add
    {mu : Measure ℝ} [IsFiniteMeasure mu] {F : ℂ → ℂ} {beta c : ℝ}
    (hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      F z = (beta : ℂ) * z + ∫ x, nevanlinnaKernel z x ∂mu + c)
    {E : Set ℝ} (hE : IsOpen E) {W : Set ℂ} (hW : IsOpen W)
    (hEW : ((↑) : ℝ → ℂ) '' E ⊆ W)
    (hF : DifferentiableOn ℂ F W)
    (him : ∀ u ∈ E, (F (u : ℂ)).im = 0) :
    mu E = 0 := by
  refine measure_eq_zero_of_isOpen_of_eq_nevanlinnaKernel_add hrep hE fun x hx => ?_
  obtain ⟨δ₁, hδ₁, hballE⟩ := Metric.isOpen_iff.mp hE x hx
  obtain ⟨δ₂, hδ₂, hballW⟩ := Metric.isOpen_iff.mp hW (x : ℂ) (hEW (mem_image_of_mem _ hx))
  set δ : ℝ := min δ₁ δ₂ / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have hIccE : Icc (x - δ) (x + δ) ⊆ E := fun u hu => hballE <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left δ₁ δ₂]
  have hrectW : (Icc (x - δ) (x + δ) ×ℂ Icc 0 δ : Set ℂ) ⊆ W :=
    (reProdIm_Icc_subset_ball hδ (by linarith [min_le_right δ₁ δ₂])).trans hballW
  refine ⟨x - δ, x + δ, δ, by linarith, by linarith, hIccE, hδ, ?_, ?_⟩
  · exact (Complex.continuous_im.comp_continuousOn hF.continuousOn).mono hrectW
  · exact fun u hu => him u (hIccE hu)

/-! ### Section 2: Differentiation & holomorphic continuation off `supp mu` -/

/-- Complex derivative of the Nevanlinna kernel `w ↦ (1 + t * w) / (t - w)` away from its
pole `w = t`. -/
theorem hasDerivAt_nevanlinnaKernel {t : ℝ} {z : ℂ} (hz : (t : ℂ) - z ≠ 0) :
    HasDerivAt (fun w : ℂ => nevanlinnaKernel w t)
      ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2) z := by
  have hfun : (fun w : ℂ => nevanlinnaKernel w t) =
      fun w : ℂ => (1 + (t : ℂ) * w) / ((t : ℂ) - w) :=
    funext fun w => nevanlinnaKernel_def w t
  rw [hfun]
  have hnum : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) * w) (t : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_add (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => (t : ℂ) - w) (-1 : ℂ) z := by
    simpa using (hasDerivAt_id z).const_sub (t : ℂ)
  refine (hnum.div hden hz).congr_deriv ?_
  ring

private lemma one_add_sq_le_two_add (t u : ℝ) :
    1 + t ^ 2 ≤ 1 + 2 * u ^ 2 + 2 * (t - u) ^ 2 := by
  nlinarith [sq_nonneg (t - 2 * u)]

private lemma norm_nevanlinnaKernel_le_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    ‖nevanlinnaKernel z t‖ ≤ ‖z‖ + (1 + ‖z‖ ^ 2) / |z.im| := by
  have hden : |z.im| ≤ ‖(t : ℂ) - z‖ := by
    have him : |((t : ℂ) - z).im| ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
    simpa [Complex.sub_im] using him
  have hden_pos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le (abs_pos.mpr hz) hden
  have hne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp hden_pos
  rw [nevanlinnaKernel_eq_add_div hne]
  calc
    ‖z + (1 + z ^ 2) / ((t : ℂ) - z)‖
        ≤ ‖z‖ + ‖(1 + z ^ 2) / ((t : ℂ) - z)‖ := norm_add_le _ _
    _ = ‖z‖ + ‖1 + z ^ 2‖ / ‖(t : ℂ) - z‖ := by rw [norm_div]
    _ ≤ ‖z‖ + (1 + ‖z‖ ^ 2) / |z.im| := by
      gcongr
      exact (norm_add_le (1 : ℂ) (z ^ 2)).trans (by simp [norm_pow])

/-- The Nevanlinna kernel at any nonreal complex parameter is integrable against any finite
measure on `ℝ`. -/
theorem integrable_nevanlinnaKernel_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0)
    (mu : Measure ℝ) [IsFiniteMeasure mu] :
    Integrable (nevanlinnaKernel z) mu :=
  Integrable.of_bound (continuous_nevanlinnaKernel hz).aestronglyMeasurable _
    (Eventually.of_forall (norm_nevanlinnaKernel_le_of_im_ne_zero hz))

private lemma norm_deriv_nevanlinnaKernel_le_of_ball_im_ne_zero
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball z₀ (|z₀.im| / 2)) (t : ℝ) :
    ‖(1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2‖ ≤
      2 + (1 + 2 * (‖z₀‖ + |z₀.im| / 2) ^ 2) / (|z₀.im| / 2) ^ 2 := by
  set δ : ℝ := |z₀.im| / 2 with hδ_def
  have hδ : 0 < δ := div_pos (abs_pos.mpr hz₀) two_pos
  have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have him_diff : |z.im - z₀.im| < δ :=
    (Complex.abs_im_le_norm (z - z₀)).trans_lt (by simpa [Complex.sub_im] using hdist)
  have hzim : δ ≤ |z.im| := by
    have := abs_sub_abs_le_abs_sub z₀.im z.im
    rw [abs_sub_comm] at this
    linarith
  have hzre : |z.re| ≤ ‖z₀‖ + δ := by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_norm_add_norm_sub' z z₀
    linarith
  have hnum_eq : ‖(1 + (t : ℂ) ^ 2)‖ = 1 + t ^ 2 := by
    have : (1 + (t : ℂ) ^ 2) = (((1 + t ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden_eq : ‖((t : ℂ) - z) ^ 2‖ = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    ring
  have hsq_im : δ ^ 2 ≤ z.im ^ 2 := by
    have hpow := pow_le_pow_left₀ hδ.le hzim 2
    rwa [sq_abs] at hpow
  have hden_low : (t - z.re) ^ 2 + δ ^ 2 ≤ (t - z.re) ^ 2 + z.im ^ 2 := by linarith
  have hden_pos : 0 < (t - z.re) ^ 2 + z.im ^ 2 := by
    have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    linarith [sq_nonneg (t - z.re)]
  rw [norm_div, hnum_eq, hden_eq, div_le_iff₀ hden_pos]
  have h1 : 1 + t ^ 2 ≤ 1 + 2 * (‖z₀‖ + δ) ^ 2 + 2 * (t - z.re) ^ 2 := by
    have hsq : z.re ^ 2 ≤ (‖z₀‖ + δ) ^ 2 := by
      rw [← sq_abs z.re]
      exact pow_le_pow_left₀ (abs_nonneg _) hzre 2
    linarith [one_add_sq_le_two_add t z.re]
  have h2 : 1 + 2 * (‖z₀‖ + δ) ^ 2 + 2 * (t - z.re) ^ 2 ≤
      (2 + (1 + 2 * (‖z₀‖ + δ) ^ 2) / δ ^ 2) * ((t - z.re) ^ 2 + δ ^ 2) := by
    have hmul : (1 + 2 * (‖z₀‖ + δ) ^ 2) / δ ^ 2 * (t - z.re) ^ 2 ≥ 0 := by positivity
    have hdiv : (1 + 2 * (‖z₀‖ + δ) ^ 2) / δ ^ 2 * δ ^ 2 = 1 + 2 * (‖z₀‖ + δ) ^ 2 := by
      field_simp
    nlinarith [sq_nonneg δ]
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hden_low (by positivity)))

private lemma hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero_aux
    {mu : Measure ℝ} [IsFiniteMeasure mu] {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu ∧
      HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
        (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) ∂mu) z₀ := by
  set δ : ℝ := |z₀.im| / 2 with hδ_def
  have hδ : 0 < δ := div_pos (abs_pos.mpr hz₀) two_pos
  set C : ℝ := 2 + (1 + 2 * (‖z₀‖ + δ) ^ 2) / δ ^ 2
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℝ => nevanlinnaKernel z t) mu :=
    Eventually.of_forall fun z => (measurable_nevanlinnaKernel z).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_const.add (Complex.measurable_ofReal.pow_const 2)).div
      ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => nevanlinnaKernel z t)
    (F' := fun z t => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2)
    (bound := fun _ => C) (μ := mu)
    (Metric.ball_mem_nhds z₀ hδ) hmeas_F
    (integrable_nevanlinnaKernel_of_im_ne_zero hz₀ mu) hmeas_F'
    (Eventually.of_forall fun t z hz => norm_deriv_nevanlinnaKernel_le_of_ball_im_ne_zero hz₀ hz t)
    (integrable_const C)
    (Eventually.of_forall fun t z hz => ?_)
  have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have him_diff : |z.im - z₀.im| < δ :=
    (Complex.abs_im_le_norm (z - z₀)).trans_lt (by simpa [Complex.sub_im] using hdist)
  have hzim : z.im ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg] at him_diff
    linarith [abs_pos.mpr hz₀]
  refine hasDerivAt_nevanlinnaKernel fun h => hzim ?_
  have := congrArg Complex.im h
  simpa [Complex.sub_im] using this

/-- The differentiated Nevanlinna kernel `t ↦ (1 + t ^ 2) / (t - z₀) ^ 2` is integrable against
any finite measure on `ℝ` whenever `z₀.im ≠ 0`. -/
theorem integrable_deriv_nevanlinnaKernel_of_im_ne_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu :=
  (hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero_aux hz₀).1

/-- At any nonreal complex parameter `z₀`, the Nevanlinna integral differentiates under the
integral sign with derivative `∫ t, (1 + t ^ 2) / (t - z₀) ^ 2 ∂mu`. -/
theorem hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z₀ : ℂ} (hz₀ : z₀.im ≠ 0) :
    HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) ∂mu) z₀ :=
  (hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero_aux hz₀).2

/-- On the upper half-plane, the differentiated Nevanlinna kernel `t ↦ (1 + t ^ 2) / (t - z₀) ^ 2`
is integrable against any finite measure `mu`. -/
theorem integrable_deriv_nevanlinnaKernel_upperHalfPlane {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu :=
  integrable_deriv_nevanlinnaKernel_of_im_ne_zero (ne_of_gt hz₀)

/-- On the upper half-plane, the Nevanlinna integral is complex differentiable with derivative
`∫ t, (1 + t ^ 2) / (t - z₀) ^ 2 ∂mu`. -/
theorem hasDerivAt_integral_nevanlinnaKernel_upperHalfPlane {mu : Measure ℝ} [IsFiniteMeasure mu]
    {z₀ : ℂ} (hz₀ : z₀ ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) ∂mu) z₀ :=
  hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero (ne_of_gt hz₀)

/-- The Nevanlinna integral of a finite measure is holomorphic on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_integral_nevanlinnaKernel_upperHalfPlane
    (mu : Measure ℝ) [IsFiniteMeasure mu] :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      UpperHalfPlane.upperHalfPlaneSet := fun _ hz =>
  (hasDerivAt_integral_nevanlinnaKernel_upperHalfPlane hz).differentiableAt
    |>.differentiableWithinAt

/-- For `0 < y`, the real kernel `t ↦ (1 + t ^ 2) / (t ^ 2 + y ^ 2)` is uniformly bounded by
`1 + 1 / y ^ 2` and hence integrable against any finite measure on `ℝ`. -/
theorem integrable_one_add_sq_div_sq_add_sq {mu : Measure ℝ} [IsFiniteMeasure mu]
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => (1 + t ^ 2) / (t ^ 2 + y ^ 2)) mu := by
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2) / (t ^ 2 + y ^ 2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
  refine Integrable.of_bound hcont.aestronglyMeasurable (1 + 1 / y ^ 2)
    (Eventually.of_forall fun t => ?_)
  have hpos : 0 < t ^ 2 + y ^ 2 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hpos.le), div_le_iff₀ hpos]
  have h1 : 1 / y ^ 2 * y ^ 2 = 1 := by field_simp
  nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / y ^ 2) (sq_nonneg t), sq_nonneg y]

/-- On the positive imaginary axis `z = i y` (`0 < y`), the norm of the derivative of the
Nevanlinna integral is bounded by `∫ t, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂mu`. -/
theorem norm_deriv_integral_nevanlinnaKernel_I_mul_le {mu : Measure ℝ} [IsFiniteMeasure mu]
    {y : ℝ} (hy : 0 < y) :
    ‖∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - (y : ℂ) * I) ^ 2) ∂mu‖ ≤
      ∫ t, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂mu := by
  refine norm_integral_le_of_norm_le (integrable_one_add_sq_div_sq_add_sq hy)
    (Eventually.of_forall fun t => ?_)
  have hnum : ‖1 + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
    have : (1 + (t : ℂ) ^ 2) = (((1 + t ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden : ‖((t : ℂ) - (y : ℂ) * I) ^ 2‖ = t ^ 2 + y ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im]
    ring
  rw [norm_div, hnum, hden]

private lemma ball_mem_notMem_dist {U : Set ℝ} {x₀ δ : ℝ}
    (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U) {t : ℝ} (ht : t ∉ U) :
    2 * δ ≤ |t - x₀| := by
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  exact ht (hsub ⟨by linarith, by linarith⟩)

private lemma dist_complex_ge_of_notMem_Ioo {x₀ δ : ℝ} {t : ℝ} (ht : 2 * δ ≤ |t - x₀|)
    {z : ℂ} (hz : z ∈ Metric.ball (x₀ : ℂ) δ) :
    δ ≤ ‖(t : ℂ) - z‖ ∧ |t - x₀| / 2 ≤ ‖(t : ℂ) - z‖ := by
  have hzx : ‖z - (x₀ : ℂ)‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  have htx : ‖(t : ℂ) - (x₀ : ℂ)‖ = |t - x₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsub : ((t : ℂ) - (x₀ : ℂ)) - (z - (x₀ : ℂ)) = (t : ℂ) - z := by ring
  have htri : |t - x₀| - ‖z - (x₀ : ℂ)‖ ≤ ‖(t : ℂ) - z‖ := by
    have h := norm_sub_norm_le ((t : ℂ) - (x₀ : ℂ)) (z - (x₀ : ℂ))
    rwa [htx, hsub] at h
  exact ⟨by linarith, by linarith⟩

private lemma integrable_nevanlinnaKernel_of_mem_ball {mu : Measure ℝ} [IsFiniteMeasure mu]
    {U : Set ℝ} (hmu : mu U = 0) {x₀ δ : ℝ} (hδ : 0 < δ)
    (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U) {z : ℂ} (hz : z ∈ Metric.ball (x₀ : ℂ) δ) :
    Integrable (nevanlinnaKernel z) mu := by
  have hnot : ∀ᵐ t ∂mu, t ∉ U := measure_eq_zero_iff_ae_notMem.mp hmu
  refine Integrable.of_bound (measurable_nevanlinnaKernel z).aestronglyMeasurable
    ((|x₀| + δ) + (1 + (|x₀| + δ) ^ 2) / δ) ?_
  filter_upwards [hnot] with t ht
  have hge := (dist_complex_ge_of_notMem_Ioo (ball_mem_notMem_dist hsub ht) hz).1
  have hne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hge)
  have hznorm : ‖z‖ ≤ |x₀| + δ := by
    have h1 : ‖z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := norm_le_norm_add_norm_sub' z (x₀ : ℂ)
    have h2 : ‖z - (x₀ : ℂ)‖ < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  rw [nevanlinnaKernel_eq_add_div hne]
  calc
    ‖z + (1 + z ^ 2) / ((t : ℂ) - z)‖
        ≤ ‖z‖ + ‖1 + z ^ 2‖ / ‖(t : ℂ) - z‖ := by
      rw [← norm_div]
      exact norm_add_le _ _
    _ ≤ (|x₀| + δ) + (1 + (|x₀| + δ) ^ 2) / δ := by
      gcongr
      calc
        ‖1 + z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_add_le (1 : ℂ) (z ^ 2)
        _ = 1 + ‖z‖ ^ 2 := by simp [norm_pow]
        _ ≤ 1 + (|x₀| + δ) ^ 2 := by
          gcongr

private lemma norm_deriv_nevanlinnaKernel_le_of_notMem {x₀ δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : 2 * δ ≤ |t - x₀|) {z : ℂ} (hz : z ∈ Metric.ball (x₀ : ℂ) δ) :
    ‖(1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2‖ ≤ (1 + 2 * x₀ ^ 2) / δ ^ 2 + 8 := by
  obtain ⟨h1, h2⟩ := dist_complex_ge_of_notMem_Ioo ht hz
  have hnum : ‖1 + (t : ℂ) ^ 2‖ = 1 + t ^ 2 := by
    have : (1 + (t : ℂ) ^ 2) = (((1 + t ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_pos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le hδ h1
  have hden_pos : 0 < ‖(t : ℂ) - z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsq1 : δ ^ 2 ≤ ‖(t : ℂ) - z‖ ^ 2 := pow_le_pow_left₀ hδ.le h1 2
  have hsq2 : (t - x₀) ^ 2 / 4 ≤ ‖(t : ℂ) - z‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ |t - x₀| / 2) h2 2
    rwa [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
  rw [norm_div, norm_pow, hnum, div_le_iff₀ hden_pos]
  have hpoly : 1 + t ^ 2 ≤ (1 + 2 * x₀ ^ 2) + 2 * (t - x₀) ^ 2 := one_add_sq_le_two_add t x₀
  have hterm1 : 1 + 2 * x₀ ^ 2 ≤ (1 + 2 * x₀ ^ 2) / δ ^ 2 * ‖(t : ℂ) - z‖ ^ 2 := by
    calc
      1 + 2 * x₀ ^ 2 = (1 + 2 * x₀ ^ 2) / δ ^ 2 * δ ^ 2 := by field_simp
      _ ≤ (1 + 2 * x₀ ^ 2) / δ ^ 2 * ‖(t : ℂ) - z‖ ^ 2 := by gcongr
  have hterm2 : 2 * (t - x₀) ^ 2 ≤ 8 * ‖(t : ℂ) - z‖ ^ 2 := by nlinarith
  linarith

private lemma hasDerivAt_integral_nevanlinnaKernel_ball_aux
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hmu : mu U = 0)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (x₀ : ℂ) δ) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu ∧
      HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
        (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) ∂mu) z₀ := by
  have hnot : ∀ᵐ t ∂mu, t ∉ U := measure_eq_zero_iff_ae_notMem.mp hmu
  set ε : ℝ := δ - dist z₀ (x₀ : ℂ) with hε_def
  have hε : 0 < ε := sub_pos.mpr (Metric.mem_ball.mp hz₀)
  have hball_sub : Metric.ball z₀ ε ⊆ Metric.ball (x₀ : ℂ) δ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z z₀ (x₀ : ℂ)]
  set C : ℝ := (1 + 2 * x₀ ^ 2) / δ ^ 2 + 8
  have hmeas_F : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℝ => nevanlinnaKernel z t) mu :=
    Eventually.of_forall fun z => (measurable_nevanlinnaKernel z).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) mu :=
    ((measurable_const.add (Complex.measurable_ofReal.pow_const 2)).div
      ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)).aestronglyMeasurable
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => nevanlinnaKernel z t)
    (F' := fun z t => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z) ^ 2)
    (bound := fun _ => C) (μ := mu)
    (Metric.ball_mem_nhds z₀ hε) hmeas_F
    (integrable_nevanlinnaKernel_of_mem_ball hmu hδ hsub hz₀) hmeas_F'
    (?_) (integrable_const C) (?_)
  · filter_upwards [hnot] with t ht z hz
    exact norm_deriv_nevanlinnaKernel_le_of_notMem hδ
      (ball_mem_notMem_dist hsub ht) (hball_sub hz)
  · filter_upwards [hnot] with t ht z hz
    have hge := (dist_complex_ge_of_notMem_Ioo
      (ball_mem_notMem_dist hsub ht) (hball_sub hz)).1
    exact hasDerivAt_nevanlinnaKernel (norm_pos_iff.mp (lt_of_lt_of_le hδ hge))

/-- On `ball (x₀ : ℂ) δ` with `Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U` and `mu U = 0`, the Nevanlinna
integral differentiates under the integral sign at every `z₀ ∈ ball (x₀ : ℂ) δ`. -/
theorem hasDerivAt_integral_nevanlinnaKernel_ball_of_measure_eq_zero
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hmu : mu U = 0)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (x₀ : ℂ) δ) :
    HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - z₀) ^ 2) ∂mu) z₀ :=
  (hasDerivAt_integral_nevanlinnaKernel_ball_aux hmu hδ hsub hz₀).2

/-- On `ball (x₀ : ℂ) δ` with `Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U` and `mu U = 0`, the Nevanlinna
integral is complex differentiable. -/
theorem differentiableOn_integral_nevanlinnaKernel_ball_of_measure_eq_zero
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hmu : mu U = 0)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu) (Metric.ball (x₀ : ℂ) δ) :=
  fun _ hz =>
    (hasDerivAt_integral_nevanlinnaKernel_ball_of_measure_eq_zero hmu hδ hsub hz).differentiableAt
      |>.differentiableWithinAt

private lemma exists_half_ball_subset_Ioo {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    ∃ δ > 0, Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨ε / 2, half_pos hε, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- At a point `x₀` of an open `mu`-null set `U ⊆ ℝ`, the Nevanlinna kernel `nevanlinnaKernel x₀`
is `mu`-integrable. -/
theorem integrable_nevanlinnaKernel_of_measure_eq_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    Integrable (nevanlinnaKernel (x₀ : ℂ)) mu := by
  obtain ⟨δ, hδ, hsub⟩ := exists_half_ball_subset_Ioo hU hx₀
  exact integrable_nevanlinnaKernel_of_mem_ball hmu hδ hsub (Metric.mem_ball_self hδ)

/-- At a point `x₀` of an open `mu`-null set `U ⊆ ℝ`, the complex derivative kernel
`t ↦ (1 + t ^ 2) / (t - x₀) ^ 2` is `mu`-integrable. -/
theorem integrable_deriv_nevanlinnaKernel_of_measure_eq_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2) mu := by
  obtain ⟨δ, hδ, hsub⟩ := exists_half_ball_subset_Ioo hU hx₀
  exact (hasDerivAt_integral_nevanlinnaKernel_ball_aux hmu hδ hsub (Metric.mem_ball_self hδ)).1

/-- At a point `x₀` of an open `mu`-null set `U ⊆ ℝ`, the real kernel
`t ↦ (1 + t ^ 2) / (t - x₀) ^ 2` is `mu`-integrable. -/
theorem integrable_one_add_sq_div_sub_sq_of_measure_eq_zero {mu : Measure ℝ} [IsFiniteMeasure mu]
    {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    Integrable (fun t : ℝ => (1 + t ^ 2) / (t - x₀) ^ 2) mu := by
  have hint := integrable_deriv_nevanlinnaKernel_of_measure_eq_zero hU hmu hx₀
  have hre : (fun t : ℝ => (1 + t ^ 2) / (t - x₀) ^ 2) =
      fun t : ℝ => ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2).re := by
    ext t
    have hcast : (1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2 =
        (((1 + t ^ 2) / (t - x₀) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre]
  exact hint.re

/-- At any real parameter `x₀`, the integral of the complex derivative kernel
`t ↦ (1 + t ^ 2) / (t - x₀) ^ 2` equals the coercion of the corresponding real integral. -/
theorem integral_deriv_nevanlinnaKernel_ofReal_eq (mu : Measure ℝ) (x₀ : ℝ) :
    (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2) ∂mu) =
      ((∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  push_cast
  ring

/-- At any real parameter `x₀`, the integral of the Nevanlinna kernel `nevanlinnaKernel (x₀ : ℂ)`
equals the coercion of the real integral `∫ t, (1 + t * x₀) / (t - x₀) ∂mu`. -/
theorem integral_nevanlinnaKernel_ofReal_eq (mu : Measure ℝ) (x₀ : ℝ) :
    (∫ t, nevanlinnaKernel (x₀ : ℂ) t ∂mu) =
      ((∫ t, (1 + t * x₀) / (t - x₀) ∂mu : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact nevanlinnaKernel_ofReal x₀ t

/-- The real derivative integral `∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu` is nonnegative. -/
theorem integral_one_add_sq_div_sub_sq_nonneg (mu : Measure ℝ) (x₀ : ℝ) :
    0 ≤ ∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu :=
  integral_nonneg fun t => div_nonneg (by positivity) (sq_nonneg _)

/-- **Differentiation across an open null set.** If `U ⊆ ℝ` is open with `mu U = 0` and `x₀ ∈ U`,
then the Nevanlinna integral is complex differentiable at `(x₀ : ℂ)` with derivative
`∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu`. -/
theorem hasDerivAt_integral_nevanlinnaKernel_of_measure_eq_zero
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    HasDerivAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      (∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2) ∂mu) (x₀ : ℂ) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_half_ball_subset_Ioo hU hx₀
  exact hasDerivAt_integral_nevanlinnaKernel_ball_of_measure_eq_zero hmu hδ hsub
    (Metric.mem_ball_self hδ)

/-- If `U ⊆ ℝ` is open with `mu U = 0`, then the Nevanlinna integral is complex differentiable on
the open domain `(ℂ \ ℝ) ∪ U`. -/
theorem differentiableOn_integral_nevanlinnaKernel_of_measure_eq_zero
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      {z : ℂ | z.im ≠ 0 ∨ z.re ∈ U} := by
  intro z hz
  by_cases him : z.im = 0
  · have hzU : z.re ∈ U := hz.resolve_left (not_not.mpr him)
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
    rw [← hz_eq]
    exact (hasDerivAt_integral_nevanlinnaKernel_of_measure_eq_zero hU hmu hzU).differentiableAt
      |>.differentiableWithinAt
  · exact (hasDerivAt_integral_nevanlinnaKernel_of_im_ne_zero him).differentiableAt
      |>.differentiableWithinAt

/-- If `U ⊆ ℝ` is open with `mu U = 0`, then the Nevanlinna integral is complex analytic on
the open domain `(ℂ \ ℝ) ∪ U`. -/
theorem analyticOnNhd_integral_nevanlinnaKernel_of_measure_eq_zero
    {mu : Measure ℝ} [IsFiniteMeasure mu] {U : Set ℝ} (hU : IsOpen U) (hmu : mu U = 0) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂mu)
      {z : ℂ | z.im ≠ 0 ∨ z.re ∈ U} := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re ∈ U} :=
    (isOpen_compl_singleton.preimage Complex.continuous_im).union
      (hU.preimage Complex.continuous_re)
  exact (differentiableOn_integral_nevanlinnaKernel_of_measure_eq_zero hU hmu).analyticOnNhd hopen

/-- **Holomorphic continuation of a Nevanlinna representation across an open null set.** If `G` is
holomorphic on `ball (x₀ : ℂ) r` (`0 < r`), agrees with a Nevanlinna representation on the upper
half-ball, and `mu U = 0` on an open set `U` containing `x₀`, then `G` agrees with the Nevanlinna
integral formula on `ball (x₀ : ℂ) (min r δ)` whenever `Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U`. -/
theorem eqOn_ball_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel
    {mu : Measure ℝ} [IsFiniteMeasure mu] {G : ℂ → ℂ} {beta c : ℝ}
    {x₀ r δ : ℝ} {U : Set ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) r))
    (hEq : EqOn G (fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c)
      (Metric.ball (x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet))
    (hmu : mu U = 0) (hsub : Ioo (x₀ - 2 * δ) (x₀ + 2 * δ) ⊆ U) :
    EqOn G (fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c)
      (Metric.ball (x₀ : ℂ) (min r δ)) := by
  let N : ℂ → ℂ := fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c
  set ρ : ℝ := min r δ with hρ_def
  have hρ : 0 < ρ := lt_min hr hδ
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (x₀ : ℂ) ρ) :=
    (hG.mono (Metric.ball_subset_ball (min_le_left r δ))).analyticOnNhd Metric.isOpen_ball
  have hN_diff : DifferentiableOn ℂ N (Metric.ball (x₀ : ℂ) ρ) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => (beta : ℂ) * z) (Metric.ball (x₀ : ℂ) ρ) := by
      fun_prop
    have h2 :=
      (differentiableOn_integral_nevanlinnaKernel_ball_of_measure_eq_zero hmu hδ hsub).mono
        (Metric.ball_subset_ball (min_le_right r δ))
    exact (h1.add h2).add (differentiableOn_const _)
  have hN_an : AnalyticOnNhd ℂ N (Metric.ball (x₀ : ℂ) ρ) :=
    hN_diff.analyticOnNhd Metric.isOpen_ball
  set z₁ : ℂ := (x₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I with hz₁_def
  have hz₁_ball : z₁ ∈ Metric.ball (x₀ : ℂ) ρ := by
    rw [Metric.mem_ball, Complex.dist_eq, hz₁_def, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz₁_open : z₁ ∈ Metric.ball (x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet := by
    refine ⟨Metric.ball_subset_ball (min_le_left r δ) hz₁_ball, ?_⟩
    simp [UpperHalfPlane.upperHalfPlaneSet, hz₁_def, hρ]
  have hopen : IsOpen (Metric.ball (x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
    Metric.isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hev : G =ᶠ[𝓝 z₁] N := hEq.eventuallyEq_of_mem (hopen.mem_nhds hz₁_open)
  exact hG_an.eqOn_of_preconnected_of_eventuallyEq hN_an
    (convex_ball (x₀ : ℂ) ρ).isPreconnected hz₁_ball hev

/-- Value of a holomorphic continuation of a Nevanlinna representation at a real point `x₀ ∈ U`
of an open `mu`-null set `U`. -/
theorem eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel
    {mu : Measure ℝ} [IsFiniteMeasure mu] {G : ℂ → ℂ} {beta c : ℝ}
    {x₀ r : ℝ} {U : Set ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) r))
    (hEq : EqOn G (fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c)
      (Metric.ball (x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet))
    (hU : IsOpen U) (hmu : mu U = 0) (hx₀ : x₀ ∈ U) :
    G (x₀ : ℂ) = ((beta * x₀ + ∫ t, (1 + t * x₀) / (t - x₀) ∂mu + c : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_half_ball_subset_Ioo hU hx₀
  have hEq_ball := eqOn_ball_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel hr hδ hG hEq hmu hsub
  have hx₀_ball : (x₀ : ℂ) ∈ Metric.ball (x₀ : ℂ) (min r δ) :=
    Metric.mem_ball_self (lt_min hr hδ)
  rw [hEq_ball hx₀_ball]
  dsimp only
  rw [integral_nevanlinnaKernel_ofReal_eq]
  push_cast
  rfl

/-- **Derivative of a holomorphic continuation of a Nevanlinna representation across an open null
set.** If `G` is holomorphic on `ball (x₀ : ℂ) r` (`0 < r`), agrees with a Nevanlinna
representation on the upper half-ball, and `x₀ ∈ U` for an open `mu`-null set `U`, then
`deriv G x₀ = beta + ∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu`. -/
theorem deriv_eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel
    {mu : Measure ℝ} [IsFiniteMeasure mu] {G : ℂ → ℂ} {beta c : ℝ}
    {x₀ r : ℝ} {U : Set ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (Metric.ball (x₀ : ℂ) r))
    (hEq : EqOn G (fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c)
      (Metric.ball (x₀ : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet))
    (hU : IsOpen U) (hmu : mu U = 0) (hx₀ : x₀ ∈ U) :
    deriv G (x₀ : ℂ) = ((beta + ∫ t, (1 + t ^ 2) / (t - x₀) ^ 2 ∂mu : ℝ) : ℂ) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_half_ball_subset_Ioo hU hx₀
  have hEq_ball := eqOn_ball_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel hr hδ hG hEq hmu hsub
  have hρ : 0 < min r δ := lt_min hr hδ
  have hev : G =ᶠ[𝓝 (x₀ : ℂ)] fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c :=
    hEq_ball.eventuallyEq_of_mem (Metric.ball_mem_nhds (x₀ : ℂ) hρ)
  have hd_int := hasDerivAt_integral_nevanlinnaKernel_of_measure_eq_zero hU hmu hx₀
  have hd_N : HasDerivAt (fun z => (beta : ℂ) * z + ∫ t, nevanlinnaKernel z t ∂mu + c)
      ((beta : ℂ) + ∫ t, ((1 + (t : ℂ) ^ 2) / ((t : ℂ) - (x₀ : ℂ)) ^ 2) ∂mu) (x₀ : ℂ) := by
    have hlin : HasDerivAt (fun z : ℂ => (beta : ℂ) * z) (beta : ℂ) (x₀ : ℂ) := by
      simpa using (hasDerivAt_id (x₀ : ℂ)).const_mul (beta : ℂ)
    exact (hlin.add hd_int).add_const (c : ℂ)
  rw [hev.deriv_eq, hd_N.deriv, integral_deriv_nevanlinnaKernel_ofReal_eq]
  push_cast
  rfl

/-! ### Section 3: Non-vacuity and sharpness witnesses (`mu = Measure.dirac 0`) -/

/-- The Dirac mass at `0` vanishes on `(0, ∞)`. -/
theorem dirac_zero_measure_Ioi : (Measure.dirac (0 : ℝ)) (Ioi 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Ioi]
  simp

/-- The Dirac mass at `0` vanishes on `(-∞, 0)`. -/
theorem dirac_zero_measure_Iio : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Iio]
  simp

/-- The Nevanlinna integral of `Measure.dirac 0` is `z ↦ -z⁻¹`. -/
theorem integral_nevanlinnaKernel_dirac_zero (z : ℂ) :
    ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ)) = -z⁻¹ := by
  rw [integral_dirac, nevanlinnaKernel_def]
  simp [div_eq_mul_inv]

/-- Away from `0`, the Nevanlinna integral of `Measure.dirac 0` has complex derivative
`(z ^ 2)⁻¹`. -/
theorem hasDerivAt_integral_nevanlinnaKernel_dirac_zero {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => ∫ t, nevanlinnaKernel w t ∂(Measure.dirac (0 : ℝ)))
      (z ^ 2)⁻¹ z := by
  have hfun : (fun w : ℂ => ∫ t, nevanlinnaKernel w t ∂(Measure.dirac (0 : ℝ))) =
      fun w : ℂ => -w⁻¹ :=
    funext integral_nevanlinnaKernel_dirac_zero
  rw [hfun]
  exact ((hasDerivAt_inv hz).fun_neg).congr_deriv (neg_neg _)

/-- At `x₀ = 1`, the derivative of the Nevanlinna integral of `Measure.dirac 0` is `1`. -/
theorem deriv_integral_nevanlinnaKernel_dirac_zero_one :
    deriv (fun w : ℂ => ∫ t, nevanlinnaKernel w t ∂(Measure.dirac (0 : ℝ))) 1 = 1 := by
  simpa using (hasDerivAt_integral_nevanlinnaKernel_dirac_zero one_ne_zero).deriv

/-- Non-vacuity witness: applying `measure_eq_zero_of_differentiableOn_of_eq_nevanlinnaKernel_add`
and `deriv_eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel` to `F z = z - z⁻¹ + 2` with
`mu = Measure.dirac 0`, `beta = 1`, `c = 2`, on `Ioi 0` and `Iio 0` at `x₀ = 1`. -/
theorem dirac_zero_nonvacuity_witness :
    (Measure.dirac (0 : ℝ)) (Ioi 0) = 0 ∧ (Measure.dirac (0 : ℝ)) (Iio 0) = 0 ∧
      deriv (fun z : ℂ => z - z⁻¹ + 2) 1 = 2 := by
  have hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      (z - z⁻¹ + 2 : ℂ) = ((1 : ℝ) : ℂ) * z +
        ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ)) + (2 : ℝ) := by
    intro z _
    rw [integral_nevanlinnaKernel_dirac_zero]
    push_cast
    ring
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z - z⁻¹ + 2) ({(0 : ℂ)}ᶜ) := by
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_inv hz)).add_const 2).differentiableWithinAt
  have hIoi : (Measure.dirac (0 : ℝ)) (Ioi 0) = 0 := by
    refine measure_eq_zero_of_differentiableOn_of_eq_nevanlinnaKernel_add hrep isOpen_Ioi
      isOpen_compl_singleton (fun _ ⟨u, hu, heq⟩ => ?_) hdiff (fun u _ => by simp)
    rw [← heq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hu)
  have hIio : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
    refine measure_eq_zero_of_differentiableOn_of_eq_nevanlinnaKernel_add hrep isOpen_Iio
      isOpen_compl_singleton (fun _ ⟨u, hu, heq⟩ => ?_) hdiff (fun u _ => by simp)
    rw [← heq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_lt hu)
  have hderiv : deriv (fun z : ℂ => z - z⁻¹ + 2) 1 = 2 := by
    have hball : Metric.ball (1 : ℂ) 1 ⊆ ({(0 : ℂ)}ᶜ) := fun z hz h0 => by
      rw [h0, Metric.mem_ball, dist_zero_left, norm_one] at hz
      exact lt_irrefl 1 hz
    have hd := deriv_eq_of_eqOn_upperHalfPlaneSet_nevanlinnaKernel (x₀ := 1) (r := 1)
      (U := Ioi 0) one_pos (hdiff.mono hball) (fun z hz => hrep z hz.2) isOpen_Ioi hIoi
      (mem_Ioi.mpr one_pos)
    rw [integral_dirac] at hd
    exact hd.trans (by norm_num)
  exact ⟨hIoi, hIio, hderiv⟩

/-- Sharpness at the atom `x₀ = 0`: the Nevanlinna integral of `Measure.dirac 0` fails to be
continuous at `0`. -/
theorem not_continuousAt_integral_nevanlinnaKernel_dirac_zero_at_zero :
    ¬ ContinuousAt (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ))) 0 := by
  intro hc
  have hfun : (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ))) =
      fun z : ℂ => -z⁻¹ :=
    funext integral_nevanlinnaKernel_dirac_zero
  rw [hfun] at hc
  have ht : Tendsto (fun n : ℕ => ((((n : ℝ) + 1 : ℝ) : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1
  have hlim : Tendsto (fun n : ℕ => -(((((n : ℝ) + 1 : ℝ) : ℂ)⁻¹)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hc.tendsto.comp ht
  have hnorm : Tendsto (fun n : ℕ => ‖-(((((n : ℝ) + 1 : ℝ) : ℂ)⁻¹)⁻¹)‖) atTop (𝓝 0) := by
    simpa using hlim.norm
  have hnorm_eq :
      (fun n : ℕ => ‖-(((((n : ℝ) + 1 : ℝ) : ℂ)⁻¹)⁻¹)‖) = fun n : ℕ => (n : ℝ) + 1 := by
    ext n
    rw [norm_neg, inv_inv]
    norm_cast
  rw [hnorm_eq] at hnorm
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨n, hn1, hn2⟩ :=
    ((hnorm.eventually (Metric.ball_mem_nhds 0 one_pos)).and
      (htop.eventually (eventually_gt_atTop 1))).exists
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn1
  linarith

/-- Sharpness at the atom `x₀ = 0`: the Nevanlinna integral of `Measure.dirac 0` is not complex
differentiable at `0`. -/
theorem not_differentiableAt_integral_nevanlinnaKernel_dirac_zero_at_zero :
    ¬ DifferentiableAt ℂ (fun z : ℂ => ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ))) 0 :=
  fun hd => not_continuousAt_integral_nevanlinnaKernel_dirac_zero_at_zero hd.continuousAt

/-- Sharpness at the atom `x₀ = 0`: no holomorphic function on any disk around `0` agrees with
the Nevanlinna integral of `Measure.dirac 0` on the upper half-disk. -/
theorem not_exists_differentiableOn_ball_dirac_zero :
    ¬ ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r) ∧
      EqOn G (fun z => ∫ t, nevanlinnaKernel z t ∂(Measure.dirac (0 : ℝ)))
        (Metric.ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
  rintro ⟨r, hr, G, hG, hEq⟩
  let P : ℂ → ℂ := fun z => z * G z + 1
  have hP_an : AnalyticOnNhd ℂ P (Metric.ball (0 : ℂ) r) :=
    ((differentiableOn_id.mul hG).add (differentiableOn_const 1)).analyticOnNhd Metric.isOpen_ball
  set z₁ : ℂ := ((r / 2 : ℝ) : ℂ) * I with hz₁_def
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hz₁_def, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz₁_open : z₁ ∈ Metric.ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet := by
    refine ⟨hz₁_ball, ?_⟩
    simp [UpperHalfPlane.upperHalfPlaneSet, hz₁_def, hr]
  have hP_eq : EqOn P (fun _ => 0) (Metric.ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      have him : 0 < z.im := hz.2
      rw [h0, Complex.zero_im] at him
      exact lt_irrefl 0 him
    simp only [P, hEq hz, integral_nevanlinnaKernel_dirac_zero, mul_neg, mul_inv_cancel₀ hz0,
      neg_add_cancel]
  have hopen : IsOpen (Metric.ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :=
    Metric.isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hP_zero := hP_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) r).isPreconnected hz₁_ball
    (hP_eq.eventuallyEq_of_mem (hopen.mem_nhds hz₁_open))
  have h0 := hP_zero (Metric.mem_ball_self hr)
  simp [P] at h0

end Complex

end
