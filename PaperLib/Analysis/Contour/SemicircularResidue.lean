module

public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic

import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding

/-!
# Left-Semicircular Contour and Residue Theorem

For a real abscissa `c : ℝ` and radius `R > 0`, the affine map `z ↦ (c : ℂ) + Complex.I * z`
transports `halfDiscBoundary R` counterclockwise onto `leftHalfDiscBoundary c R`, bounding
`closedLeftHalfDisc c R = {z : ℂ | z.re ≤ c ∧ ‖z - (c : ℂ)‖ ≤ R}`:
- for `t ∈ [-R, R]`, the diameter maps to `t ↦ c + t * i` (upward from `c - iR` to `c + iR`),
  contributing `verticalSegmentIntegral c R f`;
- for `t ∈ [R, R + π]`, the upper arc maps to `θ ↦ c + R * exp (θ * i)`
  (`θ = t - R + π / 2 ∈ [π / 2, 3π / 2]`), contributing `leftSemicircleIntegral c R f`.

By affine invariance (`windingNumber_affine_preimage`), `leftHalfDiscBoundary c R` has winding
number `+1` on `openLeftHalfDisc c R` and `0` outside `closedLeftHalfDisc c R`, so it is
null-homologous in every open neighborhood `U` of `closedLeftHalfDisc c R`. Applying
`classicalResidueTheorem_nullHomologous` yields `(2 * π * i) * ∑ s ∈ S, residue f s`.

## Main declarations

- `openLeftHalfDisc`, `closedLeftHalfDisc`: open/closed left half-discs and topological API.
- `leftHalfDiscBoundary`: positively oriented piecewise-`C¹` immersion on `[-R, R + π]`.
- `verticalSegmentIntegral`, `leftSemicircleIntegral`: vertical segment and arc integrals.
- `windingNumber_leftHalfDiscBoundary_eq_one`,
  `windingNumber_leftHalfDiscBoundary_eq_zero_of_notMem_closedLeftHalfDisc`,
  `isNullHomologous_leftHalfDiscBoundary`: winding numbers and null-homology.
- `integral_leftHalfDiscBoundary_segment`, `integral_leftHalfDiscBoundary_arc`,
  `integral_leftHalfDiscBoundary_eq_add`: exact splitting of the contour integral.
- `leftSemicircular_contour_residue_theorem`, `leftSemicircular_contour_residue_theorem_div`,
  `leftSemicircular_contour_integral_eq_zero`: residue theorem and Cauchy vanishing corollary.
- `leftSemicircular_witness_interior_pole`, `leftSemicircular_witness_interior_pole_div`,
  `leftSemicircular_witness_exterior_pole`, `leftSemicircular_witness_exterior_pole_div`,
  `leftSemicircular_witness_unit_interior`, `leftSemicircular_witness_unit_exterior`: non-vacuity
  witnesses separating interior (`1`) and exterior (`0`) simple poles.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set
open scoped Interval Real

namespace TauCeti.Contour

/-! ### Open and Closed Left Half-Discs -/

section HalfDiscSets

/-- The **open left half-disc** `{z : ℂ | z.re < c ∧ ‖z - (c : ℂ)‖ < R}` (empty when `R ≤ 0`). -/
def openLeftHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | z.re < c ∧ ‖z - (c : ℂ)‖ < R}

theorem openLeftHalfDisc_def (c R : ℝ) :
    openLeftHalfDisc c R = {z : ℂ | z.re < c ∧ ‖z - (c : ℂ)‖ < R} := by rfl

@[simp, grind =] theorem mem_openLeftHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ openLeftHalfDisc c R ↔ z.re < c ∧ ‖z - (c : ℂ)‖ < R := by rfl

/-- `openLeftHalfDisc c R` is open in `ℂ`. -/
theorem isOpen_openLeftHalfDisc (c R : ℝ) : IsOpen (openLeftHalfDisc c R) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- The **closed left half-disc** `{z : ℂ | z.re ≤ c ∧ ‖z - (c : ℂ)‖ ≤ R}`. -/
def closedLeftHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | z.re ≤ c ∧ ‖z - (c : ℂ)‖ ≤ R}

theorem closedLeftHalfDisc_def (c R : ℝ) :
    closedLeftHalfDisc c R = {z : ℂ | z.re ≤ c ∧ ‖z - (c : ℂ)‖ ≤ R} := by rfl

@[simp, grind =] theorem mem_closedLeftHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ closedLeftHalfDisc c R ↔ z.re ≤ c ∧ ‖z - (c : ℂ)‖ ≤ R := by rfl

theorem notMem_closedLeftHalfDisc_iff {c R : ℝ} {z : ℂ} :
    z ∉ closedLeftHalfDisc c R ↔ c < z.re ∨ R < ‖z - (c : ℂ)‖ := by
  simp only [mem_closedLeftHalfDisc, not_and_or, not_le]

/-- `closedLeftHalfDisc c R` is closed in `ℂ`. -/
theorem isClosed_closedLeftHalfDisc (c R : ℝ) : IsClosed (closedLeftHalfDisc c R) :=
  (isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- `closedLeftHalfDisc c R` is contained in `Metric.closedBall (c : ℂ) R`. -/
theorem closedLeftHalfDisc_subset_closedBall (c R : ℝ) :
    closedLeftHalfDisc c R ⊆ closedBall (c : ℂ) R :=
  fun _ hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2

/-- `closedLeftHalfDisc c R` is compact in `ℂ`. -/
theorem isCompact_closedLeftHalfDisc (c R : ℝ) : IsCompact (closedLeftHalfDisc c R) :=
  (isCompact_closedBall (c : ℂ) R).of_isClosed_subset
    (isClosed_closedLeftHalfDisc c R) (closedLeftHalfDisc_subset_closedBall c R)

/-- `openLeftHalfDisc c R` is contained in `closedLeftHalfDisc c R`. -/
theorem openLeftHalfDisc_subset_closedLeftHalfDisc (c R : ℝ) :
    openLeftHalfDisc c R ⊆ closedLeftHalfDisc c R :=
  fun _ ⟨hre, hnorm⟩ ↦ ⟨hre.le, hnorm.le⟩

/-- For `0 < R`, the midpoint `(c - R / 2 : ℝ)` lies in `openLeftHalfDisc c R`. -/
theorem sub_half_radius_mem_openLeftHalfDisc {c R : ℝ} (hR : 0 < R) :
    ((c - R / 2 : ℝ) : ℂ) ∈ openLeftHalfDisc c R := by
  refine ⟨by simp [hR], ?_⟩
  have hsub : ((c - R / 2 : ℝ) : ℂ) - (c : ℂ) = (-(R / 2) : ℝ) := by push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hR)]; linarith

/-- For `0 < R`, `openLeftHalfDisc c R` is nonempty. -/
theorem nonempty_openLeftHalfDisc {c R : ℝ} (hR : 0 < R) : (openLeftHalfDisc c R).Nonempty :=
  ⟨((c - R / 2 : ℝ) : ℂ), sub_half_radius_mem_openLeftHalfDisc hR⟩

/-- For `0 < R`, `(c + R / 2 : ℝ)` lies outside `closedLeftHalfDisc c R`. -/
theorem add_half_radius_notMem_closedLeftHalfDisc {c R : ℝ} (hR : 0 < R) :
    ((c + R / 2 : ℝ) : ℂ) ∉ closedLeftHalfDisc c R := by
  rw [notMem_closedLeftHalfDisc_iff]; exact Or.inl (by simp; linarith)

end HalfDiscSets

/-! ### Left Half-Disc Boundary Contour -/

section Boundary

private lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi : ℂ) / 2) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp

private lemma I_mul_circleMap_zero (R θ : ℝ) :
    Complex.I * circleMap 0 R θ =
      (R : ℂ) * Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [circleMap, zero_add]
  have hexp : Complex.exp (((θ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
    push_cast; rw [add_mul, Complex.exp_add, exp_pi_div_two_mul_I]
  rw [hexp]; ring

private lemma preimage_im_eq (c : ℝ) (z : ℂ) :
    (Complex.I⁻¹ * (z - (c : ℂ))).im = c - z.re := by simp [Complex.inv_I]

private lemma preimage_norm_eq (c : ℝ) (z : ℂ) :
    ‖Complex.I⁻¹ * (z - (c : ℂ))‖ = ‖z - (c : ℂ)‖ := by simp

/-- The **positively oriented boundary of the left half-disc** of radius `R` centered at `(c : ℂ)`,
parametrized on `[-R, R + π]` as `t ↦ (c : ℂ) + i * halfDiscBoundary R t`: the upward vertical
segment `t ↦ c + t * i` for `t ≤ R`, followed by the left semicircular arc
`t ↦ c + R * exp ((t - R + π / 2) * i)` for `R < t`. -/
def leftHalfDiscBoundary (c R : ℝ) : ℝ → ℂ := fun t ↦ (c : ℂ) + Complex.I * halfDiscBoundary R t

theorem leftHalfDiscBoundary_def (c R : ℝ) :
    leftHalfDiscBoundary c R = fun t ↦ (c : ℂ) + Complex.I * halfDiscBoundary R t := by rfl

@[simp, grind =] theorem leftHalfDiscBoundary_apply (c R t : ℝ) :
    leftHalfDiscBoundary c R t = (c : ℂ) + Complex.I * halfDiscBoundary R t := by rfl

/-- On the vertical segment (`t ≤ R`), `leftHalfDiscBoundary c R t = c + t * i`. -/
theorem leftHalfDiscBoundary_of_le {c R t : ℝ} (ht : t ≤ R) :
    leftHalfDiscBoundary c R t = (c : ℂ) + (t : ℂ) * Complex.I := by
  rw [leftHalfDiscBoundary_apply, halfDiscBoundary_of_le ht, mul_comm]

/-- On the open semicircular arc (`R < t`), `leftHalfDiscBoundary c R t` equals
`c + R * exp ((t - R + π / 2) * i)`. -/
theorem leftHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    leftHalfDiscBoundary c R t =
      (c : ℂ) + (R : ℂ) * Complex.exp (((t - R + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [leftHalfDiscBoundary_apply, halfDiscBoundary_of_lt ht, I_mul_circleMap_zero]

/-- For `0 ≤ R`, `leftHalfDiscBoundary c R` starts at `c - R * i`. -/
theorem leftHalfDiscBoundary_left {c R : ℝ} (hR : 0 ≤ R) :
    leftHalfDiscBoundary c R (-R) = (c : ℂ) - (R : ℂ) * Complex.I := by
  rw [leftHalfDiscBoundary_of_le (by linarith : -R ≤ R)]; push_cast; ring

/-- `leftHalfDiscBoundary c R` ends at `c - R * i`. -/
theorem leftHalfDiscBoundary_right (c R : ℝ) :
    leftHalfDiscBoundary c R (R + Real.pi) = (c : ℂ) - (R : ℂ) * Complex.I := by
  rw [leftHalfDiscBoundary_apply, halfDiscBoundary_right]; push_cast; ring

/-- For `0 ≤ R`, `leftHalfDiscBoundary c R` is closed on `[-R, R + π]`. -/
theorem leftHalfDiscBoundary_closed {c R : ℝ} (hR : 0 ≤ R) :
    leftHalfDiscBoundary c R (-R) = leftHalfDiscBoundary c R (R + Real.pi) :=
  (leftHalfDiscBoundary_left hR).trans (leftHalfDiscBoundary_right c R).symm

/-- For `0 ≤ R` and `t ≤ R + π`, `(leftHalfDiscBoundary c R t).re ≤ c`. -/
theorem leftHalfDiscBoundary_re_le {c R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R + Real.pi) :
    (leftHalfDiscBoundary c R t).re ≤ c := by
  have him : 0 ≤ (halfDiscBoundary R t).im := im_halfDiscBoundary_nonneg hR ht
  rw [leftHalfDiscBoundary_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub]
  linarith

/-- For `0 ≤ R` and `-R ≤ t`, `‖leftHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R`. -/
theorem norm_leftHalfDiscBoundary_sub_le {c R t : ℝ} (hR : 0 ≤ R) (ht : -R ≤ t) :
    ‖leftHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R := by
  rw [leftHalfDiscBoundary_apply, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  exact norm_halfDiscBoundary_le hR ht

/-- For `0 ≤ R`, every point of `leftHalfDiscBoundary c R` on `uIcc (-R) (R + π)` lies in
`closedLeftHalfDisc c R`. -/
theorem leftHalfDiscBoundary_mem_closedLeftHalfDisc {c R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Set.uIcc (-R) (R + Real.pi)) :
    leftHalfDiscBoundary c R t ∈ closedLeftHalfDisc c R := by
  have hpi := Real.pi_pos; rw [uIcc_of_le (by linarith)] at ht
  exact ⟨leftHalfDiscBoundary_re_le hR ht.2, norm_leftHalfDiscBoundary_sub_le hR ht.1⟩

/-- For `0 ≤ R`, the trace `leftHalfDiscBoundary c R '' Icc (-R) (R + π)` lies in
`closedLeftHalfDisc c R`. -/
theorem leftHalfDiscBoundary_image_subset_closedLeftHalfDisc {c R : ℝ} (hR : 0 ≤ R) :
    leftHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ closedLeftHalfDisc c R := by
  rintro z ⟨t, ht, rfl⟩; have hpi := Real.pi_pos
  exact leftHalfDiscBoundary_mem_closedLeftHalfDisc hR (by rwa [uIcc_of_le (by linarith)])

/-- `leftHalfDiscBoundary c R` avoids every point of `openLeftHalfDisc c R`. -/
theorem leftHalfDiscBoundary_ne_of_mem_openLeftHalfDisc {c R : ℝ} {z : ℂ}
    (hz : z ∈ openLeftHalfDisc c R) (t : ℝ) : leftHalfDiscBoundary c R t ≠ z := by
  intro heq
  refine halfDiscBoundary_ne_of_im_pos_of_norm_lt (s := Complex.I⁻¹ * (z - (c : ℂ)))
    (by rw [preimage_im_eq]; linarith [hz.1]) (by rw [preimage_norm_eq]; exact hz.2) t ?_
  have hsub : Complex.I * halfDiscBoundary R t = z - (c : ℂ) := by
    rw [← heq, leftHalfDiscBoundary_apply, add_sub_cancel_left]
  rw [← hsub, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]

/-- The range of `leftHalfDiscBoundary c R` is disjoint from `openLeftHalfDisc c R`. -/
theorem disjoint_leftHalfDiscBoundary_openLeftHalfDisc (c R : ℝ) :
    Disjoint (Set.range (leftHalfDiscBoundary c R)) (openLeftHalfDisc c R) :=
  Set.disjoint_left.mpr fun _ ⟨t, ht⟩ hz ↦ leftHalfDiscBoundary_ne_of_mem_openLeftHalfDisc hz t ht

/-- `leftHalfDiscBoundary c R` is continuous on `ℝ`. -/
theorem continuous_leftHalfDiscBoundary (c R : ℝ) : Continuous (leftHalfDiscBoundary c R) :=
  continuous_const.add (continuous_const.mul (continuous_halfDiscBoundary R))

/-- For `0 < R`, `leftHalfDiscBoundary c R` is a piecewise-`C¹` immersion on `[-R, R + π]`. -/
theorem isPwC1ImmersionOn_leftHalfDiscBoundary {c R : ℝ} (hR : 0 < R) :
    IsPwC1ImmersionOn (leftHalfDiscBoundary c R) (-R) (R + Real.pi) := by
  obtain ⟨p, hp, hpieces⟩ := (isPwC1ImmersionOn_halfDiscBoundary hR).exists_breakpoints
  refine IsPwC1ImmersionOn.of_breakpoints (continuous_leftHalfDiscBoundary c R).continuousOn p hp
    fun a b hab hsub hdisj ↦ ?_
  obtain ⟨hcd, hne⟩ := hpieces a b hab hsub hdisj
  have hdiff : DifferentiableOn ℝ (halfDiscBoundary R) (Icc a b) := hcd.differentiableOn one_ne_zero
  refine ⟨contDiffOn_const.add (contDiffOn_const.mul hcd), fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (leftHalfDiscBoundary c R)
      (Complex.I * derivWithin (halfDiscBoundary R) (Icc a b) t) (Icc a b) t :=
    ((hdiff t ht).hasDerivWithinAt.const_mul Complex.I).const_add (c : ℂ)
  rw [hderiv.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact mul_ne_zero Complex.I_ne_zero (hne t ht)

/-- Strictly before `t = R`, the derivative of `leftHalfDiscBoundary c R` is `i`. -/
theorem deriv_leftHalfDiscBoundary_of_lt_radius {c R t : ℝ} (ht : t < R) :
    deriv (leftHalfDiscBoundary c R) t = Complex.I := by
  have hev : leftHalfDiscBoundary c R =ᶠ[nhds t] fun s : ℝ ↦ (c : ℂ) + (s : ℂ) * Complex.I := by
    filter_upwards [Iio_mem_nhds ht] with s hs; exact leftHalfDiscBoundary_of_le (le_of_lt hs)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  exact (by simpa using (h1.mul_const Complex.I).const_add (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) + (s : ℂ) * Complex.I) Complex.I t).deriv

/-- Strictly beyond `t = R`, the derivative of `leftHalfDiscBoundary c R` is
`R * i * exp ((t - R + π / 2) * i)`. -/
theorem deriv_leftHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    deriv (leftHalfDiscBoundary c R) t =
      (R : ℂ) * Complex.I * Complex.exp (((t - R + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hev : leftHalfDiscBoundary c R =ᶠ[nhds t]
      fun s : ℝ ↦ (c : ℂ) + (R : ℂ) *
        Complex.exp (((s - R + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact leftHalfDiscBoundary_of_lt hs
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((s - R + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      Complex.I t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ s - R + Real.pi / 2) 1 t := by
      simpa using ((hasDerivAt_id t).sub_const R).add_const (Real.pi / 2)
    simpa using hreal.ofReal_comp.mul_const Complex.I
  rw [(((hlin.cexp).const_mul (R : ℂ)).const_add (c : ℂ)).deriv]; ring

end Boundary

/-! ### Vertical Segment and Left Semicircle Integrals -/

section PieceIntegrals

/-- The **upward vertical segment integral** of `f : ℂ → ℂ` along `t ↦ c + t * i` on `[-R, R]`. -/
def verticalSegmentIntegral (c R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I

theorem verticalSegmentIntegral_def (c R : ℝ) :
    verticalSegmentIntegral c R =
      fun f ↦ ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by rfl

@[grind =] theorem verticalSegmentIntegral_apply (c R : ℝ) (f : ℂ → ℂ) :
    verticalSegmentIntegral c R f =
      ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.I := by rfl

@[simp] theorem verticalSegmentIntegral_zero (c R : ℝ) :
    verticalSegmentIntegral c R (fun _ ↦ 0) = 0 := by simp [verticalSegmentIntegral_apply]

@[simp] theorem verticalSegmentIntegral_radius_zero (c : ℝ) (f : ℂ → ℂ) :
    verticalSegmentIntegral c 0 f = 0 := by simp [verticalSegmentIntegral_apply]

/-- Scalar homogeneity of `verticalSegmentIntegral`. -/
theorem verticalSegmentIntegral_const_mul (c R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    verticalSegmentIntegral c R (fun z ↦ a * f z) = a * verticalSegmentIntegral c R f := by
  rw [verticalSegmentIntegral_apply, verticalSegmentIntegral_apply,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Pointwise congruence for `verticalSegmentIntegral` on `Set.uIcc (-R) R`. -/
theorem verticalSegmentIntegral_congr {c R : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t ∈ Set.uIcc (-R) R,
      f ((c : ℂ) + (t : ℂ) * Complex.I) = g ((c : ℂ) + (t : ℂ) * Complex.I)) :
    verticalSegmentIntegral c R f = verticalSegmentIntegral c R g := by
  rw [verticalSegmentIntegral_apply, verticalSegmentIntegral_apply]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [h t ht]

/-- The **left semicircle integral** of `f : ℂ → ℂ` along `θ ↦ c + R * exp (θ * i)` on
`[π / 2, 3π / 2]`. -/
def leftSemicircleIntegral (c R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
    f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

theorem leftSemicircleIntegral_def (c R : ℝ) :
    leftSemicircleIntegral c R =
      fun f ↦ ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

@[grind =] theorem leftSemicircleIntegral_apply (c R : ℝ) (f : ℂ → ℂ) :
    leftSemicircleIntegral c R f =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

@[simp] theorem leftSemicircleIntegral_zero (c R : ℝ) :
    leftSemicircleIntegral c R (fun _ ↦ 0) = 0 := by simp [leftSemicircleIntegral_apply]

@[simp] theorem leftSemicircleIntegral_radius_zero (c : ℝ) (f : ℂ → ℂ) :
    leftSemicircleIntegral c 0 f = 0 := by simp [leftSemicircleIntegral_apply]

/-- Scalar homogeneity of `leftSemicircleIntegral`. -/
theorem leftSemicircleIntegral_const_mul (c R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    leftSemicircleIntegral c R (fun z ↦ a * f z) = a * leftSemicircleIntegral c R f := by
  rw [leftSemicircleIntegral_apply, leftSemicircleIntegral_apply,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Pointwise congruence for `leftSemicircleIntegral` on `Set.uIcc (π / 2) (3π / 2)`. -/
theorem leftSemicircleIntegral_congr {c R : ℝ} {f g : ℂ → ℂ}
    (h : ∀ θ ∈ Set.uIcc (Real.pi / 2) (3 * Real.pi / 2),
      f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        g ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    leftSemicircleIntegral c R f = leftSemicircleIntegral c R g := by
  rw [leftSemicircleIntegral_apply, leftSemicircleIntegral_apply]
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h θ hθ]

end PieceIntegrals

/-! ### Winding Numbers and Null-Homology -/

section Winding

private lemma windingNumber_leftHalfDiscBoundary_eq_preimage (c R : ℝ) (z : ℂ) :
    windingNumber (leftHalfDiscBoundary c R) (-R) (R + Real.pi) z =
      windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) (Complex.I⁻¹ * (z - (c : ℂ))) := by
  have hfun : leftHalfDiscBoundary c R =
      fun t ↦ Complex.I * halfDiscBoundary R t + (c : ℂ) := by
    funext t; rw [leftHalfDiscBoundary_apply, add_comm]
  rw [hfun]; exact windingNumber_affine_preimage Complex.I_ne_zero

/-- The winding number of `leftHalfDiscBoundary c R` about any point of `openLeftHalfDisc c R` is
`1`. -/
theorem windingNumber_leftHalfDiscBoundary_eq_one {c R : ℝ} {z : ℂ}
    (hz : z ∈ openLeftHalfDisc c R) :
    windingNumber (leftHalfDiscBoundary c R) (-R) (R + Real.pi) z = 1 := by
  rw [windingNumber_leftHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_one
    (by rw [preimage_im_eq]; linarith [hz.1]) (by rw [preimage_norm_eq]; exact hz.2)

/-- For `0 < R`, the winding number about any point strictly right of `Re z = c` is `0`. -/
theorem windingNumber_leftHalfDiscBoundary_eq_zero_of_re_gt {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : c < z.re) :
    windingNumber (leftHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rw [windingNumber_leftHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_zero_of_im_neg hR (by rw [preimage_im_eq]; linarith)

/-- For `0 < R`, the winding number about any point outside `closedBall (c : ℂ) R` is `0`. -/
theorem windingNumber_leftHalfDiscBoundary_eq_zero_of_lt_norm {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : R < ‖z - (c : ℂ)‖) :
    windingNumber (leftHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rw [windingNumber_leftHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hR (by rw [preimage_norm_eq]; exact hz)

/-- For `0 < R`, the winding number about any point outside `closedLeftHalfDisc c R` is `0`. -/
theorem windingNumber_leftHalfDiscBoundary_eq_zero_of_notMem_closedLeftHalfDisc {c R : ℝ}
    (hR : 0 < R) {z : ℂ} (hz : z ∉ closedLeftHalfDisc c R) :
    windingNumber (leftHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rcases notMem_closedLeftHalfDisc_iff.mp hz with hre | hnorm
  · exact windingNumber_leftHalfDiscBoundary_eq_zero_of_re_gt hR hre
  · exact windingNumber_leftHalfDiscBoundary_eq_zero_of_lt_norm hR hnorm

/-- For `0 < R`, `leftHalfDiscBoundary c R` is null-homologous in any set `U` containing
`closedLeftHalfDisc c R`. -/
theorem isNullHomologous_leftHalfDiscBoundary {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hsub : closedLeftHalfDisc c R ⊆ U) :
    IsNullHomologous (leftHalfDiscBoundary c R) (-R) (R + Real.pi) U :=
  isNullHomologous_iff.mpr fun _ hz ↦
    windingNumber_leftHalfDiscBoundary_eq_zero_of_notMem_closedLeftHalfDisc hR
      fun hmem ↦ hz (hsub hmem)

end Winding

/-! ### Splitting the Contour Integral -/

section Splitting

/-- For `0 ≤ R`, the `[-R, R]` piece of the contour integral equals `verticalSegmentIntegral`. -/
theorem integral_leftHalfDiscBoundary_segment {c R : ℝ} (hR : 0 ≤ R) (f : ℂ → ℂ) :
    (∫ t in (-R)..R, f (leftHalfDiscBoundary c R t) * deriv (leftHalfDiscBoundary c R) t) =
      verticalSegmentIntegral c R f := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [verticalSegmentIntegral_radius_zero]
  · rw [verticalSegmentIntegral_apply]
    refine intervalIntegral.integral_congr_ae' ?_
      (Filter.Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith))
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ R := by rw [ae_iff]; simp
    filter_upwards [hne] with t htne ht
    have hlt : t < R := lt_of_le_of_ne ht.2 htne
    rw [leftHalfDiscBoundary_of_le hlt.le, deriv_leftHalfDiscBoundary_of_lt_radius hlt]

/-- The `[R, R + π]` piece of the contour integral equals `leftSemicircleIntegral`. -/
theorem integral_leftHalfDiscBoundary_arc (c R : ℝ) (f : ℂ → ℂ) :
    (∫ t in R..(R + Real.pi),
        f (leftHalfDiscBoundary c R t) * deriv (leftHalfDiscBoundary c R) t) =
      leftSemicircleIntegral c R f := by
  let g (θ : ℝ) : ℂ :=
    f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
  have hshift : (∫ t in R..(R + Real.pi), g (t + (Real.pi / 2 - R))) =
      leftSemicircleIntegral c R f := by
    rw [leftSemicircleIntegral_apply]
    convert intervalIntegral.integral_comp_add_right g (a := R) (b := R + Real.pi)
      (Real.pi / 2 - R) using 2 <;> ring
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae' (Filter.Eventually.of_forall fun t ht ↦ ?_)
    (Filter.Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith [Real.pi_pos]))
  have heq : t - R + Real.pi / 2 = t + (Real.pi / 2 - R) := by ring
  rw [leftHalfDiscBoundary_of_lt ht.1, deriv_leftHalfDiscBoundary_of_lt ht.1, heq]

/-- For `0 ≤ R` and `f` continuous on `leftHalfDiscBoundary c R '' Icc (-R) (R + π)`, the contour
integral over `[-R, R + π]` splits as `verticalSegmentIntegral + leftSemicircleIntegral`. -/
theorem integral_leftHalfDiscBoundary_eq_add {c R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (leftHalfDiscBoundary c R '' Icc (-R) (R + Real.pi))) :
    (∫ t in (-R)..(R + Real.pi),
        f (leftHalfDiscBoundary c R t) * deriv (leftHalfDiscBoundary c R) t) =
      verticalSegmentIntegral c R f + leftSemicircleIntegral c R f := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp only [neg_zero, verticalSegmentIntegral_radius_zero,
      leftSemicircleIntegral_radius_zero, add_zero]
    rw [integral_leftHalfDiscBoundary_arc, leftSemicircleIntegral_radius_zero]
  · have hpi := Real.pi_pos
    have hpc1 := (isPwC1ImmersionOn_leftHalfDiscBoundary (c := c) hRpos).isPiecewiseC1On
    have hcomp : ContinuousOn (fun t ↦ f (leftHalfDiscBoundary c R t))
        (uIcc (-R) (R + Real.pi)) := by
      rw [uIcc_of_le (by linarith)]
      exact hf.comp (continuous_leftHalfDiscBoundary c R).continuousOn fun t ht ↦ ⟨t, ht, rfl⟩
    have hint := hpc1.intervalIntegrable_deriv.continuousOn_mul hcomp
    have hsub₁ : uIcc (-R) R ⊆ uIcc (-R) (R + Real.pi) :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
    have hsub₂ : uIcc R (R + Real.pi) ⊆ uIcc (-R) (R + Real.pi) :=
      uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith)) right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set hsub₁) (hint.mono_set hsub₂),
      integral_leftHalfDiscBoundary_segment hRpos.le f, integral_leftHalfDiscBoundary_arc c R f]

end Splitting

/-! ### Left-Semicircular Contour Residue Theorem -/

section ResidueTheorem

/-- **Left-semicircular contour residue theorem.** For `0 < R`, an open neighborhood `U` of
`closedLeftHalfDisc c R`, a finite set `S` inside `openLeftHalfDisc c R`, and `f : ℂ → ℂ`
holomorphic on `U \ S` and meromorphic at each `s ∈ S`,
`verticalSegmentIntegral c R f + leftSemicircleIntegral c R f = (2πi) * ∑ s ∈ S, residue f s`. -/
theorem leftSemicircular_contour_residue_theorem {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLeftHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openLeftHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (_hmero : ∀ s ∈ S, MeromorphicAt f s) :
    verticalSegmentIntegral c R f + leftSemicircleIntegral c R f =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, residue f s := by
  have hpi := Real.pi_pos
  have hγU : ∀ t ∈ uIcc (-R) (R + Real.pi), leftHalfDiscBoundary c R t ∈ U :=
    fun _ ht ↦ hsub (leftHalfDiscBoundary_mem_closedLeftHalfDisc hR.le ht)
  have hoff : ∀ t ∈ uIcc (-R) (R + Real.pi), leftHalfDiscBoundary c R t ∉ (S : Set ℂ) :=
    fun t _ hmem ↦ leftHalfDiscBoundary_ne_of_mem_openLeftHalfDisc
      (hS _ (Finset.mem_coe.mp hmem)) t rfl
  have htrace : leftHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ U \ (S : Set ℂ) := by
    rintro z ⟨t, ht, rfl⟩
    have htu : t ∈ uIcc (-R) (R + Real.pi) := by rwa [uIcc_of_le (by linarith)]
    exact ⟨hγU t htu, hoff t htu⟩
  rw [← integral_leftHalfDiscBoundary_eq_add hR.le (hf.continuousOn.mono htrace),
    intervalIntegral.integral_congr (g := fun t ↦
      deriv (leftHalfDiscBoundary c R) t • f (leftHalfDiscBoundary c R t))
      (fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]),
    classicalResidueTheorem_nullHomologous hU hf
      (isPwC1ImmersionOn_leftHalfDiscBoundary hR).isPiecewiseC1On.absolutelyContinuousOnInterval
      hγU (leftHalfDiscBoundary_closed hR.le) hoff (isNullHomologous_leftHalfDiscBoundary hR hsub)]
  exact congrArg _ (Finset.sum_congr rfl fun s hs ↦ by
    rw [windingNumber_leftHalfDiscBoundary_eq_one (hS s hs), one_smul])

/-- **Normalized left-semicircular contour residue theorem.** Dividing both sides of
`leftSemicircular_contour_residue_theorem` by `2 * π * i` recovers `∑ s ∈ S, residue f s`. -/
theorem leftSemicircular_contour_residue_theorem_div {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLeftHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openLeftHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, MeromorphicAt f s) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (verticalSegmentIntegral c R f + leftSemicircleIntegral c R f) =
      ∑ s ∈ S, residue f s := by
  rw [leftSemicircular_contour_residue_theorem hR hU hsub hS hf hmero, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **Pole-free Cauchy corollary on the left half-disc.** If `f` is holomorphic on an open
neighborhood `U` of `closedLeftHalfDisc c R` (`0 < R`), then the contour integral vanishes. -/
theorem leftSemicircular_contour_integral_eq_zero {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLeftHalfDisc c R ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    verticalSegmentIntegral c R f + leftSemicircleIntegral c R f = 0 := by
  simpa using leftSemicircular_contour_residue_theorem hR hU hsub (S := ∅)
    (fun s hs ↦ absurd hs (Finset.notMem_empty s))
    (by simpa using hf) (fun s hs ↦ absurd hs (Finset.notMem_empty s))

end ResidueTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive witness (interior simple pole).** For `c : ℝ` and `0 < R`, the pole `c - R / 2` lies
in `openLeftHalfDisc c R`, so `(z - (c - R / 2))⁻¹` integrates to `2 * π * i`. -/
theorem leftSemicircular_witness_interior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    verticalSegmentIntegral c R (fun z ↦ (z - ((c - R / 2 : ℝ) : ℂ))⁻¹) +
        leftSemicircleIntegral c R (fun z ↦ (z - ((c - R / 2 : ℝ) : ℂ))⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  set p : ℂ := ((c - R / 2 : ℝ) : ℂ)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - p)⁻¹) (univ \ ({p} : Finset ℂ)) := fun z hz ↦
    ((differentiableAt_id.sub (differentiableAt_const p)).inv
      (sub_ne_zero.mpr (by simpa using hz.2))).differentiableWithinAt
  have hmero : ∀ s ∈ ({p} : Finset ℂ), MeromorphicAt (fun z : ℂ ↦ (z - p)⁻¹) s := fun s hs ↦ by
    rw [Finset.mem_singleton.mp hs]; fun_prop
  have hres : residue (fun z : ℂ ↦ (z - p)⁻¹) p = 1 := by
    simpa [one_div] using residue_const_div_sub_pow (1 : ℂ) p 0
  simpa [hres] using leftSemicircular_contour_residue_theorem hR isOpen_univ (subset_univ _)
    (S := {p}) (fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs]; exact sub_half_radius_mem_openLeftHalfDisc hR) hdiff hmero

/-- **Normalized positive witness (interior simple pole)** yielding `1`. -/
theorem leftSemicircular_witness_interior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (verticalSegmentIntegral c R (fun z ↦ (z - ((c - R / 2 : ℝ) : ℂ))⁻¹) +
          leftSemicircleIntegral c R (fun z ↦ (z - ((c - R / 2 : ℝ) : ℂ))⁻¹)) = 1 := by
  rw [leftSemicircular_witness_interior_pole c hR, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- **Negative witness (exterior simple pole).** For `c : ℝ` and `0 < R`, the pole `c + R / 2` lies
outside `closedLeftHalfDisc c R`, so `(z - (c + R / 2))⁻¹` integrates to `0`. -/
theorem leftSemicircular_witness_exterior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    verticalSegmentIntegral c R (fun z ↦ (z - ((c + R / 2 : ℝ) : ℂ))⁻¹) +
        leftSemicircleIntegral c R (fun z ↦ (z - ((c + R / 2 : ℝ) : ℂ))⁻¹) = 0 := by
  set q : ℂ := ((c + R / 2 : ℝ) : ℂ)
  have hsub : closedLeftHalfDisc c R ⊆ ({q}ᶜ : Set ℂ) := fun z hz hzq ↦
    add_half_radius_notMem_closedLeftHalfDisc hR (by rwa [mem_singleton_iff.mp hzq] at hz)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - q)⁻¹) ({q}ᶜ : Set ℂ) := fun z hz ↦
    ((differentiableAt_id.sub (differentiableAt_const q)).inv
      (sub_ne_zero.mpr (by simpa using hz))).differentiableWithinAt
  exact leftSemicircular_contour_integral_eq_zero hR isClosed_singleton.isOpen_compl hsub hdiff

/-- **Normalized negative witness (exterior simple pole)** yielding `0`. -/
theorem leftSemicircular_witness_exterior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (verticalSegmentIntegral c R (fun z ↦ (z - ((c + R / 2 : ℝ) : ℂ))⁻¹) +
          leftSemicircleIntegral c R (fun z ↦ (z - ((c + R / 2 : ℝ) : ℂ))⁻¹)) = 0 := by
  rw [leftSemicircular_witness_exterior_pole c hR, mul_zero]

/-- Concrete unit-radius (`c = 0`, `R = 1`) interior-pole witness yielding `1 ≠ 0`. -/
theorem leftSemicircular_witness_unit_interior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (verticalSegmentIntegral 0 1 (fun z ↦ (z + 1 / 2)⁻¹) +
          leftSemicircleIntegral 0 1 (fun z ↦ (z + 1 / 2)⁻¹)) = 1 := by
  have hfun : (fun z : ℂ ↦ (z - (((0 : ℝ) - 1 / 2 : ℝ) : ℂ))⁻¹) =
      fun z : ℂ ↦ (z + 1 / 2)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using leftSemicircular_witness_interior_pole_div 0 (R := 1) zero_lt_one

/-- Concrete unit-radius (`c = 0`, `R = 1`) exterior-pole witness yielding `0`. -/
theorem leftSemicircular_witness_unit_exterior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (verticalSegmentIntegral 0 1 (fun z ↦ (z - 1 / 2)⁻¹) +
          leftSemicircleIntegral 0 1 (fun z ↦ (z - 1 / 2)⁻¹)) = 0 := by
  have hfun : (fun z : ℂ ↦ (z - (((0 : ℝ) + 1 / 2 : ℝ) : ℂ))⁻¹) =
      fun z : ℂ ↦ (z - 1 / 2)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using leftSemicircular_witness_exterior_pole_div 0 (R := 1) zero_lt_one

end Witnesses
end TauCeti.Contour
end
end
