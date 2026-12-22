module

public import TauCeti.Analysis.Contour.JordanLemma
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic

import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding

/-!
# Upper and Lower Half-Disc Contours, Residue Theorems, and Jordan Decay

For a real center `c : ℝ` and radius `R > 0`, translating and conjugating `halfDiscBoundary R`
yields two closed piecewise-`C¹` boundary contours sharing the **same** left-to-right horizontal
diameter `t ↦ c + t` (`t ∈ [-R, R]`):
- `upperHalfDiscBoundary c R t := (c : ℂ) + halfDiscBoundary R t`, closing counterclockwise
  via `θ ↦ c + R * exp (θ * i)` (`θ ∈ [0, π]`) around `closedUpperHalfDisc c R`;
- `lowerHalfDiscBoundary c R t := (c : ℂ) + star (halfDiscBoundary R t)`, closing **clockwise**
  via `θ ↦ c + R * exp (-θ * i)` (`θ ∈ [0, π]`) around `closedLowerHalfDisc c R`.

Because both contours traverse `[c - R, c + R]` in the same direction, their horizontal segment
integrals coincide (`horizSegmentIntegral c R f`), enabling contour cancellation along the real
axis. By translation invariance and complex conjugation of the Cauchy index integral,
`upperHalfDiscBoundary c R` has winding number `+1` on `openUpperHalfDisc c R` (giving
`2 * π * i * ∑ s ∈ S, residue f s`), while `lowerHalfDiscBoundary c R` has winding number `-1`
on `openLowerHalfDisc c R` (giving `-(2 * π * i) * ∑ s ∈ S, residue f s`), and both have winding
number `0` outside their respective closed half-discs.

We also transfer `JordanLemma` to both shifted upper (`a > 0`) and lower (`a < 0`) semicircular
integrals, together with explicit `ML` norm estimates and arc-vanishing criteria.

## Main declarations

- `openUpperHalfDisc`, `closedUpperHalfDisc`, `openLowerHalfDisc`, `closedLowerHalfDisc`:
  open and closed upper/lower half-discs and topological API.
- `upperHalfDiscBoundary`, `lowerHalfDiscBoundary`: upper (counterclockwise) and lower
  (clockwise) piecewise-`C¹` boundary immersions on `[-R, R + π]`.
- `horizSegmentIntegral`, `upperSemicircleIntegral`, `lowerSemicircleIntegral`: shared horizontal
  segment integral and upper/lower semicircle integrals.
- `windingNumber_upperHalfDiscBoundary_eq_one`, `isNullHomologous_upperHalfDiscBoundary`,
  `windingNumber_lowerHalfDiscBoundary_eq_neg_one`, `isNullHomologous_lowerHalfDiscBoundary`:
  winding numbers and null-homology.
- `integral_upperHalfDiscBoundary_eq_add`, `integral_lowerHalfDiscBoundary_eq_add`: exact splitting.
- `upperSemicircular_contour_residue_theorem`, `upperSemicircular_contour_residue_theorem_div`,
  `upperSemicircular_contour_integral_eq_zero`, `lowerSemicircular_contour_residue_theorem`,
  `lowerSemicircular_contour_residue_theorem_div`, `lowerSemicircular_contour_integral_eq_zero`:
  upper and lower half-disc residue theorems and pole-free corollaries.
- `norm_upperSemicircleIntegral_exp_mul_le`, `tendsto_upperSemicircleIntegral_exp_mul_nhds_zero`,
  `norm_lowerSemicircleIntegral_exp_mul_le`, `tendsto_lowerSemicircleIntegral_exp_mul_nhds_zero`,
  `norm_upperSemicircleIntegral_le`, `norm_lowerSemicircleIntegral_le`,
  `tendsto_upperSemicircleIntegral_of_tendsto_mul_atTop`,
  `tendsto_lowerSemicircleIntegral_of_tendsto_mul_atTop`: Jordan decay and `ML` arc vanishing.
- `upperSemicircular_witness_interior_pole`, `upperSemicircular_witness_exterior_pole`,
  `lowerSemicircular_witness_interior_pole`, `lowerSemicircular_witness_exterior_pole`,
  `upperSemicircleIntegral_exp_div_tendsto_zero`, `lowerSemicircleIntegral_exp_div_tendsto_zero`,
  `upperSemicircleIntegral_inv_sub_eq_pi_mul_I`: interior/exterior and Jordan separation witnesses.

## References

* Jared Weed, Lingyun Ding, Jingfang Huang, Min Hyung Cho, *Quadrature by Two Expansions for
  Evaluating Helmholtz Layer Potentials*, arXiv:2207.13762 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace TauCeti.Contour

/-! ### Open and Closed Upper and Lower Half-Discs -/

section HalfDiscSets

/-- The **open upper half-disc** `{z : ℂ | 0 < z.im ∧ ‖z - (c : ℂ)‖ < R}`. -/
def openUpperHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | 0 < z.im ∧ ‖z - (c : ℂ)‖ < R}

theorem openUpperHalfDisc_def (c R : ℝ) :
    openUpperHalfDisc c R = {z : ℂ | 0 < z.im ∧ ‖z - (c : ℂ)‖ < R} := by rfl

@[simp, grind =] theorem mem_openUpperHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ openUpperHalfDisc c R ↔ 0 < z.im ∧ ‖z - (c : ℂ)‖ < R := by rfl

/-- `openUpperHalfDisc c R` is open in `ℂ`. -/
theorem isOpen_openUpperHalfDisc (c R : ℝ) : IsOpen (openUpperHalfDisc c R) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- The **closed upper half-disc** `{z : ℂ | 0 ≤ z.im ∧ ‖z - (c : ℂ)‖ ≤ R}`. -/
def closedUpperHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ ‖z - (c : ℂ)‖ ≤ R}

theorem closedUpperHalfDisc_def (c R : ℝ) :
    closedUpperHalfDisc c R = {z : ℂ | 0 ≤ z.im ∧ ‖z - (c : ℂ)‖ ≤ R} := by rfl

@[simp, grind =] theorem mem_closedUpperHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ closedUpperHalfDisc c R ↔ 0 ≤ z.im ∧ ‖z - (c : ℂ)‖ ≤ R := by rfl

theorem notMem_closedUpperHalfDisc_iff {c R : ℝ} {z : ℂ} :
    z ∉ closedUpperHalfDisc c R ↔ z.im < 0 ∨ R < ‖z - (c : ℂ)‖ := by
  simp only [mem_closedUpperHalfDisc, not_and_or, not_le]

/-- `closedUpperHalfDisc c R` is closed in `ℂ`. -/
theorem isClosed_closedUpperHalfDisc (c R : ℝ) : IsClosed (closedUpperHalfDisc c R) :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- `closedUpperHalfDisc c R` is contained in `Metric.closedBall (c : ℂ) R`. -/
theorem closedUpperHalfDisc_subset_closedBall (c R : ℝ) :
    closedUpperHalfDisc c R ⊆ closedBall (c : ℂ) R :=
  fun _ hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2

/-- `closedUpperHalfDisc c R` is compact in `ℂ`. -/
theorem isCompact_closedUpperHalfDisc (c R : ℝ) : IsCompact (closedUpperHalfDisc c R) :=
  (isCompact_closedBall (c : ℂ) R).of_isClosed_subset
    (isClosed_closedUpperHalfDisc c R) (closedUpperHalfDisc_subset_closedBall c R)

/-- `openUpperHalfDisc c R` is contained in `closedUpperHalfDisc c R`. -/
theorem openUpperHalfDisc_subset_closedUpperHalfDisc (c R : ℝ) :
    openUpperHalfDisc c R ⊆ closedUpperHalfDisc c R := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- The **open lower half-disc** `{z : ℂ | z.im < 0 ∧ ‖z - (c : ℂ)‖ < R}`. -/
def openLowerHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | z.im < 0 ∧ ‖z - (c : ℂ)‖ < R}

theorem openLowerHalfDisc_def (c R : ℝ) :
    openLowerHalfDisc c R = {z : ℂ | z.im < 0 ∧ ‖z - (c : ℂ)‖ < R} := by rfl

@[simp, grind =] theorem mem_openLowerHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ openLowerHalfDisc c R ↔ z.im < 0 ∧ ‖z - (c : ℂ)‖ < R := by rfl

/-- `openLowerHalfDisc c R` is open in `ℂ`. -/
theorem isOpen_openLowerHalfDisc (c R : ℝ) : IsOpen (openLowerHalfDisc c R) :=
  (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- The **closed lower half-disc** `{z : ℂ | z.im ≤ 0 ∧ ‖z - (c : ℂ)‖ ≤ R}`. -/
def closedLowerHalfDisc (c R : ℝ) : Set ℂ := {z : ℂ | z.im ≤ 0 ∧ ‖z - (c : ℂ)‖ ≤ R}

theorem closedLowerHalfDisc_def (c R : ℝ) :
    closedLowerHalfDisc c R = {z : ℂ | z.im ≤ 0 ∧ ‖z - (c : ℂ)‖ ≤ R} := by rfl

@[simp, grind =] theorem mem_closedLowerHalfDisc {c R : ℝ} {z : ℂ} :
    z ∈ closedLowerHalfDisc c R ↔ z.im ≤ 0 ∧ ‖z - (c : ℂ)‖ ≤ R := by rfl

theorem notMem_closedLowerHalfDisc_iff {c R : ℝ} {z : ℂ} :
    z ∉ closedLowerHalfDisc c R ↔ 0 < z.im ∨ R < ‖z - (c : ℂ)‖ := by
  simp only [mem_closedLowerHalfDisc, not_and_or, not_le]

/-- `closedLowerHalfDisc c R` is closed in `ℂ`. -/
theorem isClosed_closedLowerHalfDisc (c R : ℝ) : IsClosed (closedLowerHalfDisc c R) :=
  (isClosed_le Complex.continuous_im continuous_const).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)

/-- `closedLowerHalfDisc c R` is contained in `Metric.closedBall (c : ℂ) R`. -/
theorem closedLowerHalfDisc_subset_closedBall (c R : ℝ) :
    closedLowerHalfDisc c R ⊆ closedBall (c : ℂ) R :=
  fun _ hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2

/-- `closedLowerHalfDisc c R` is compact in `ℂ`. -/
theorem isCompact_closedLowerHalfDisc (c R : ℝ) : IsCompact (closedLowerHalfDisc c R) :=
  (isCompact_closedBall (c : ℂ) R).of_isClosed_subset
    (isClosed_closedLowerHalfDisc c R) (closedLowerHalfDisc_subset_closedBall c R)

/-- `openLowerHalfDisc c R` is contained in `closedLowerHalfDisc c R`. -/
theorem openLowerHalfDisc_subset_closedLowerHalfDisc (c R : ℝ) :
    openLowerHalfDisc c R ⊆ closedLowerHalfDisc c R := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- For `0 < R`, `c + (R / 2) * i` lies in `openUpperHalfDisc c R`. -/
theorem add_half_radius_mul_I_mem_openUpperHalfDisc {c R : ℝ} (hR : 0 < R) :
    (c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I ∈ openUpperHalfDisc c R := by
  refine ⟨by simp [hR], ?_⟩
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_pos (half_pos hR)]
  linarith

/-- For `0 < R`, `openUpperHalfDisc c R` is nonempty. -/
theorem nonempty_openUpperHalfDisc {c R : ℝ} (hR : 0 < R) : (openUpperHalfDisc c R).Nonempty :=
  ⟨(c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I, add_half_radius_mul_I_mem_openUpperHalfDisc hR⟩

/-- For `0 < R`, `c - (R / 2) * i` lies outside `closedUpperHalfDisc c R`. -/
theorem sub_half_radius_mul_I_notMem_closedUpperHalfDisc {c R : ℝ} (hR : 0 < R) :
    (c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I ∉ closedUpperHalfDisc c R := by
  rw [notMem_closedUpperHalfDisc_iff]; exact Or.inl (by simp [hR])

/-- For `0 < R`, `c - (R / 2) * i` lies in `openLowerHalfDisc c R`. -/
theorem sub_half_radius_mul_I_mem_openLowerHalfDisc {c R : ℝ} (hR : 0 < R) :
    (c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I ∈ openLowerHalfDisc c R := by
  refine ⟨by simp [hR], ?_⟩
  rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_of_pos (half_pos hR)]
  linarith

/-- For `0 < R`, `openLowerHalfDisc c R` is nonempty. -/
theorem nonempty_openLowerHalfDisc {c R : ℝ} (hR : 0 < R) : (openLowerHalfDisc c R).Nonempty :=
  ⟨(c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I, sub_half_radius_mul_I_mem_openLowerHalfDisc hR⟩

/-- For `0 < R`, `c + (R / 2) * i` lies outside `closedLowerHalfDisc c R`. -/
theorem add_half_radius_mul_I_notMem_closedLowerHalfDisc {c R : ℝ} (hR : 0 < R) :
    (c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I ∉ closedLowerHalfDisc c R := by
  rw [notMem_closedLowerHalfDisc_iff]; exact Or.inl (by simp [hR])

end HalfDiscSets

/-! ### Upper and Lower Half-Disc Boundary Contours -/

section Boundary

private lemma star_sub_ofReal (c : ℝ) (z : ℂ) :
    (star (z - (c : ℂ))).im = -z.im ∧ ‖star (z - (c : ℂ))‖ = ‖z - (c : ℂ)‖ := by
  refine ⟨?_, norm_star _⟩
  simp [Complex.conj_im]

private lemma star_circleMap_zero (R θ : ℝ) :
    star (circleMap 0 R θ) = (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [circleMap, zero_add, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
  ring

/-- The **positively oriented boundary of the upper half-disc** of radius `R` centered at `(c : ℂ)`,
parametrized on `[-R, R + π]` as `t ↦ (c : ℂ) + halfDiscBoundary R t`: the left-to-right horizontal
segment `t ↦ c + t` for `t ≤ R`, followed counterclockwise by the upper semicircular arc
`t ↦ c + R * exp ((t - R) * i)` for `R < t`. -/
def upperHalfDiscBoundary (c R : ℝ) : ℝ → ℂ := fun t ↦ (c : ℂ) + halfDiscBoundary R t

theorem upperHalfDiscBoundary_def (c R : ℝ) :
    upperHalfDiscBoundary c R = fun t ↦ (c : ℂ) + halfDiscBoundary R t := by rfl

@[simp, grind =] theorem upperHalfDiscBoundary_apply (c R t : ℝ) :
    upperHalfDiscBoundary c R t = (c : ℂ) + halfDiscBoundary R t := by rfl

/-- On the horizontal segment (`t ≤ R`), `upperHalfDiscBoundary c R t = c + t`. -/
theorem upperHalfDiscBoundary_of_le {c R t : ℝ} (ht : t ≤ R) :
    upperHalfDiscBoundary c R t = (c : ℂ) + (t : ℂ) := by
  rw [upperHalfDiscBoundary_apply, halfDiscBoundary_of_le ht]

/-- On the open upper semicircular arc (`R < t`),
`upperHalfDiscBoundary c R t = c + R * exp ((t - R) * i)`. -/
theorem upperHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    upperHalfDiscBoundary c R t =
      (c : ℂ) + (R : ℂ) * Complex.exp (((t - R : ℝ) : ℂ) * Complex.I) := by
  rw [upperHalfDiscBoundary_apply, halfDiscBoundary_of_lt ht, circleMap, zero_add]

/-- For `0 ≤ R`, `upperHalfDiscBoundary c R` starts at `c - R`. -/
theorem upperHalfDiscBoundary_left {c R : ℝ} (hR : 0 ≤ R) :
    upperHalfDiscBoundary c R (-R) = (c : ℂ) - (R : ℂ) := by
  rw [upperHalfDiscBoundary_of_le (by linarith : -R ≤ R)]; push_cast; ring

/-- `upperHalfDiscBoundary c R` ends at `c - R`. -/
theorem upperHalfDiscBoundary_right (c R : ℝ) :
    upperHalfDiscBoundary c R (R + Real.pi) = (c : ℂ) - (R : ℂ) := by
  rw [upperHalfDiscBoundary_apply, halfDiscBoundary_right]; push_cast; ring

/-- For `0 ≤ R`, `upperHalfDiscBoundary c R` is closed on `[-R, R + π]`. -/
theorem upperHalfDiscBoundary_closed {c R : ℝ} (hR : 0 ≤ R) :
    upperHalfDiscBoundary c R (-R) = upperHalfDiscBoundary c R (R + Real.pi) :=
  (upperHalfDiscBoundary_left hR).trans (upperHalfDiscBoundary_right c R).symm

/-- For `0 ≤ R` and `t ≤ R + π`, `0 ≤ (upperHalfDiscBoundary c R t).im`. -/
theorem upperHalfDiscBoundary_im_nonneg {c R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R + Real.pi) :
    0 ≤ (upperHalfDiscBoundary c R t).im := by
  rw [upperHalfDiscBoundary_apply, Complex.add_im, Complex.ofReal_im, zero_add]
  exact im_halfDiscBoundary_nonneg hR ht

/-- For `0 ≤ R` and `-R ≤ t`, `‖upperHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R`. -/
theorem norm_upperHalfDiscBoundary_sub_le {c R t : ℝ} (hR : 0 ≤ R) (ht : -R ≤ t) :
    ‖upperHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R := by
  rw [upperHalfDiscBoundary_apply, add_sub_cancel_left]
  exact norm_halfDiscBoundary_le hR ht

/-- For `0 ≤ R`, every point of `upperHalfDiscBoundary c R` on `uIcc (-R) (R + π)` lies in
`closedUpperHalfDisc c R`. -/
theorem upperHalfDiscBoundary_mem_closedUpperHalfDisc {c R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Set.uIcc (-R) (R + Real.pi)) :
    upperHalfDiscBoundary c R t ∈ closedUpperHalfDisc c R := by
  have hpi := Real.pi_pos; rw [uIcc_of_le (by linarith)] at ht
  exact ⟨upperHalfDiscBoundary_im_nonneg hR ht.2, norm_upperHalfDiscBoundary_sub_le hR ht.1⟩

/-- For `0 ≤ R`, the trace `upperHalfDiscBoundary c R '' Icc (-R) (R + π)` lies in
`closedUpperHalfDisc c R`. -/
theorem upperHalfDiscBoundary_image_subset_closedUpperHalfDisc {c R : ℝ} (hR : 0 ≤ R) :
    upperHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ closedUpperHalfDisc c R := by
  rintro z ⟨t, ht, rfl⟩; have hpi := Real.pi_pos
  exact upperHalfDiscBoundary_mem_closedUpperHalfDisc hR (by rwa [uIcc_of_le (by linarith)])

/-- `upperHalfDiscBoundary c R` avoids every point of `openUpperHalfDisc c R`. -/
theorem upperHalfDiscBoundary_ne_of_mem_openUpperHalfDisc {c R : ℝ} {z : ℂ}
    (hz : z ∈ openUpperHalfDisc c R) (t : ℝ) : upperHalfDiscBoundary c R t ≠ z := by
  intro heq
  refine halfDiscBoundary_ne_of_im_pos_of_norm_lt (s := z - (c : ℂ))
    (by simpa using hz.1) hz.2 t ?_
  rw [← heq, upperHalfDiscBoundary_apply, add_sub_cancel_left]

/-- The range of `upperHalfDiscBoundary c R` is disjoint from `openUpperHalfDisc c R`. -/
theorem disjoint_upperHalfDiscBoundary_openUpperHalfDisc (c R : ℝ) :
    Disjoint (Set.range (upperHalfDiscBoundary c R)) (openUpperHalfDisc c R) :=
  Set.disjoint_left.mpr fun _ ⟨t, ht⟩ hz ↦
    upperHalfDiscBoundary_ne_of_mem_openUpperHalfDisc hz t ht

/-- `upperHalfDiscBoundary c R` is continuous on `ℝ`. -/
theorem continuous_upperHalfDiscBoundary (c R : ℝ) : Continuous (upperHalfDiscBoundary c R) :=
  continuous_const.add (continuous_halfDiscBoundary R)

/-- For `0 < R`, `upperHalfDiscBoundary c R` is a piecewise-`C¹` immersion on `[-R, R + π]`. -/
theorem isPwC1ImmersionOn_upperHalfDiscBoundary {c R : ℝ} (hR : 0 < R) :
    IsPwC1ImmersionOn (upperHalfDiscBoundary c R) (-R) (R + Real.pi) := by
  obtain ⟨p, hp, hpieces⟩ := (isPwC1ImmersionOn_halfDiscBoundary hR).exists_breakpoints
  refine IsPwC1ImmersionOn.of_breakpoints (continuous_upperHalfDiscBoundary c R).continuousOn p hp
    fun a b hab hsub hdisj ↦ ?_
  obtain ⟨hcd, hne⟩ := hpieces a b hab hsub hdisj
  have hdiff : DifferentiableOn ℝ (halfDiscBoundary R) (Icc a b) := hcd.differentiableOn one_ne_zero
  refine ⟨contDiffOn_const.add hcd, fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (upperHalfDiscBoundary c R)
      (derivWithin (halfDiscBoundary R) (Icc a b) t) (Icc a b) t :=
    (hdiff t ht).hasDerivWithinAt.const_add (c : ℂ)
  rw [hderiv.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact hne t ht

/-- Strictly before `t = R`, the derivative of `upperHalfDiscBoundary c R` is `1`. -/
theorem deriv_upperHalfDiscBoundary_of_lt_radius {c R t : ℝ} (ht : t < R) :
    deriv (upperHalfDiscBoundary c R) t = 1 := by
  have hev : upperHalfDiscBoundary c R =ᶠ[nhds t] fun s : ℝ ↦ (c : ℂ) + (s : ℂ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs; exact upperHalfDiscBoundary_of_le (le_of_lt hs)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  exact (by simpa using h1.const_add (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) + (s : ℂ)) 1 t).deriv

/-- Strictly beyond `t = R`, the derivative of `upperHalfDiscBoundary c R` is
`R * i * exp ((t - R) * i)`. -/
theorem deriv_upperHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    deriv (upperHalfDiscBoundary c R) t =
      (R : ℂ) * Complex.I * Complex.exp (((t - R : ℝ) : ℂ) * Complex.I) := by
  have hev : upperHalfDiscBoundary c R =ᶠ[nhds t]
      fun s : ℝ ↦ (c : ℂ) + (R : ℂ) * Complex.exp (((s - R : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact upperHalfDiscBoundary_of_lt hs
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((s - R : ℝ) : ℂ) * Complex.I) Complex.I t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ s - R) 1 t := by
      simpa using (hasDerivAt_id t).sub_const R
    simpa using hreal.ofReal_comp.mul_const Complex.I
  rw [((hlin.cexp.const_mul (R : ℂ)).const_add (c : ℂ)).deriv]; ring

/-- The **clockwise boundary of the lower half-disc** of radius `R` centered at `(c : ℂ)`,
parametrized on `[-R, R + π]` as `t ↦ (c : ℂ) + star (halfDiscBoundary R t)`: the same
left-to-right horizontal segment `t ↦ c + t` for `t ≤ R`, followed clockwise by the lower
semicircular arc `t ↦ c + R * exp (-(t - R) * i)` for `R < t`. -/
def lowerHalfDiscBoundary (c R : ℝ) : ℝ → ℂ := fun t ↦ (c : ℂ) + star (halfDiscBoundary R t)

theorem lowerHalfDiscBoundary_def (c R : ℝ) :
    lowerHalfDiscBoundary c R = fun t ↦ (c : ℂ) + star (halfDiscBoundary R t) := by rfl

@[simp, grind =] theorem lowerHalfDiscBoundary_apply (c R t : ℝ) :
    lowerHalfDiscBoundary c R t = (c : ℂ) + star (halfDiscBoundary R t) := by rfl

/-- On the horizontal segment (`t ≤ R`), `lowerHalfDiscBoundary c R t = c + t`. -/
theorem lowerHalfDiscBoundary_of_le {c R t : ℝ} (ht : t ≤ R) :
    lowerHalfDiscBoundary c R t = (c : ℂ) + (t : ℂ) := by
  rw [lowerHalfDiscBoundary_apply, halfDiscBoundary_of_le ht, Complex.star_def, Complex.conj_ofReal]

/-- On the open lower semicircular arc (`R < t`),
`lowerHalfDiscBoundary c R t = c + R * exp (-(t - R) * i)`. -/
theorem lowerHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    lowerHalfDiscBoundary c R t =
      (c : ℂ) + (R : ℂ) * Complex.exp (-((t - R : ℝ) : ℂ) * Complex.I) := by
  rw [lowerHalfDiscBoundary_apply, halfDiscBoundary_of_lt ht, star_circleMap_zero]

/-- For `0 ≤ R`, `lowerHalfDiscBoundary c R` starts at `c - R`. -/
theorem lowerHalfDiscBoundary_left {c R : ℝ} (hR : 0 ≤ R) :
    lowerHalfDiscBoundary c R (-R) = (c : ℂ) - (R : ℂ) := by
  rw [lowerHalfDiscBoundary_of_le (by linarith : -R ≤ R)]; push_cast; ring

/-- `lowerHalfDiscBoundary c R` ends at `c - R`. -/
theorem lowerHalfDiscBoundary_right (c R : ℝ) :
    lowerHalfDiscBoundary c R (R + Real.pi) = (c : ℂ) - (R : ℂ) := by
  rw [lowerHalfDiscBoundary_apply, halfDiscBoundary_right, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; ring

/-- For `0 ≤ R`, `lowerHalfDiscBoundary c R` is closed on `[-R, R + π]`. -/
theorem lowerHalfDiscBoundary_closed {c R : ℝ} (hR : 0 ≤ R) :
    lowerHalfDiscBoundary c R (-R) = lowerHalfDiscBoundary c R (R + Real.pi) :=
  (lowerHalfDiscBoundary_left hR).trans (lowerHalfDiscBoundary_right c R).symm

/-- For `0 ≤ R` and `t ≤ R + π`, `(lowerHalfDiscBoundary c R t).im ≤ 0`. -/
theorem lowerHalfDiscBoundary_im_nonpos {c R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R + Real.pi) :
    (lowerHalfDiscBoundary c R t).im ≤ 0 := by
  rw [lowerHalfDiscBoundary_apply, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.star_def, Complex.conj_im]
  linarith [im_halfDiscBoundary_nonneg hR ht]

/-- For `0 ≤ R` and `-R ≤ t`, `‖lowerHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R`. -/
theorem norm_lowerHalfDiscBoundary_sub_le {c R t : ℝ} (hR : 0 ≤ R) (ht : -R ≤ t) :
    ‖lowerHalfDiscBoundary c R t - (c : ℂ)‖ ≤ R := by
  rw [lowerHalfDiscBoundary_apply, add_sub_cancel_left, norm_star]
  exact norm_halfDiscBoundary_le hR ht

/-- For `0 ≤ R`, every point of `lowerHalfDiscBoundary c R` on `uIcc (-R) (R + π)` lies in
`closedLowerHalfDisc c R`. -/
theorem lowerHalfDiscBoundary_mem_closedLowerHalfDisc {c R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Set.uIcc (-R) (R + Real.pi)) :
    lowerHalfDiscBoundary c R t ∈ closedLowerHalfDisc c R := by
  have hpi := Real.pi_pos; rw [uIcc_of_le (by linarith)] at ht
  exact ⟨lowerHalfDiscBoundary_im_nonpos hR ht.2, norm_lowerHalfDiscBoundary_sub_le hR ht.1⟩

/-- For `0 ≤ R`, the trace `lowerHalfDiscBoundary c R '' Icc (-R) (R + π)` lies in
`closedLowerHalfDisc c R`. -/
theorem lowerHalfDiscBoundary_image_subset_closedLowerHalfDisc {c R : ℝ} (hR : 0 ≤ R) :
    lowerHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ closedLowerHalfDisc c R := by
  rintro z ⟨t, ht, rfl⟩; have hpi := Real.pi_pos
  exact lowerHalfDiscBoundary_mem_closedLowerHalfDisc hR (by rwa [uIcc_of_le (by linarith)])

/-- `lowerHalfDiscBoundary c R` avoids every point of `openLowerHalfDisc c R`. -/
theorem lowerHalfDiscBoundary_ne_of_mem_openLowerHalfDisc {c R : ℝ} {z : ℂ}
    (hz : z ∈ openLowerHalfDisc c R) (t : ℝ) : lowerHalfDiscBoundary c R t ≠ z := by
  intro heq
  obtain ⟨him, hnorm⟩ := star_sub_ofReal c z
  refine halfDiscBoundary_ne_of_im_pos_of_norm_lt (s := star (z - (c : ℂ)))
    (by rw [him]; linarith [hz.1]) (by rw [hnorm]; exact hz.2) t ?_
  have hsub : star (halfDiscBoundary R t) = z - (c : ℂ) := by
    rw [← heq, lowerHalfDiscBoundary_apply, add_sub_cancel_left]
  rw [← hsub, star_star]

/-- The range of `lowerHalfDiscBoundary c R` is disjoint from `openLowerHalfDisc c R`. -/
theorem disjoint_lowerHalfDiscBoundary_openLowerHalfDisc (c R : ℝ) :
    Disjoint (Set.range (lowerHalfDiscBoundary c R)) (openLowerHalfDisc c R) :=
  Set.disjoint_left.mpr fun _ ⟨t, ht⟩ hz ↦
    lowerHalfDiscBoundary_ne_of_mem_openLowerHalfDisc hz t ht

/-- `lowerHalfDiscBoundary c R` is continuous on `ℝ`. -/
theorem continuous_lowerHalfDiscBoundary (c R : ℝ) : Continuous (lowerHalfDiscBoundary c R) :=
  continuous_const.add (continuous_star.comp (continuous_halfDiscBoundary R))

/-- For `0 < R`, `lowerHalfDiscBoundary c R` is a piecewise-`C¹` immersion on `[-R, R + π]`. -/
theorem isPwC1ImmersionOn_lowerHalfDiscBoundary {c R : ℝ} (hR : 0 < R) :
    IsPwC1ImmersionOn (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) := by
  obtain ⟨p, hp, hpieces⟩ := (isPwC1ImmersionOn_halfDiscBoundary hR).exists_breakpoints
  refine IsPwC1ImmersionOn.of_breakpoints (continuous_lowerHalfDiscBoundary c R).continuousOn p hp
    fun a b hab hsub hdisj ↦ ?_
  obtain ⟨hcd, hne⟩ := hpieces a b hab hsub hdisj
  have hdiff : DifferentiableOn ℝ (halfDiscBoundary R) (Icc a b) := hcd.differentiableOn one_ne_zero
  let L : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hL_eq : lowerHalfDiscBoundary c R = fun t ↦ (c : ℂ) + L (halfDiscBoundary R t) := by
    funext t; simp [L, lowerHalfDiscBoundary_apply]
  rw [hL_eq]
  refine ⟨contDiffOn_const.add (L.contDiff.comp_contDiffOn hcd), fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (fun u ↦ (c : ℂ) + L (halfDiscBoundary R u))
      (L (derivWithin (halfDiscBoundary R) (Icc a b) t)) (Icc a b) t :=
    (L.hasFDerivAt.comp_hasDerivWithinAt t (hdiff t ht).hasDerivWithinAt).const_add (c : ℂ)
  rw [hderiv.derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact fun h0 ↦ hne t ht (Complex.conjCLE.injective (by simpa [L] using h0))

/-- Strictly before `t = R`, the derivative of `lowerHalfDiscBoundary c R` is `1`. -/
theorem deriv_lowerHalfDiscBoundary_of_lt_radius {c R t : ℝ} (ht : t < R) :
    deriv (lowerHalfDiscBoundary c R) t = 1 := by
  have hev : lowerHalfDiscBoundary c R =ᶠ[nhds t] fun s : ℝ ↦ (c : ℂ) + (s : ℂ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs; exact lowerHalfDiscBoundary_of_le (le_of_lt hs)
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  exact (by simpa using h1.const_add (c : ℂ) :
    HasDerivAt (fun s : ℝ ↦ (c : ℂ) + (s : ℂ)) 1 t).deriv

/-- Strictly beyond `t = R`, the derivative of `lowerHalfDiscBoundary c R` is
`-(R * i) * exp (-(t - R) * i)`. -/
theorem deriv_lowerHalfDiscBoundary_of_lt {c R t : ℝ} (ht : R < t) :
    deriv (lowerHalfDiscBoundary c R) t =
      -(R : ℂ) * Complex.I * Complex.exp (-((t - R : ℝ) : ℂ) * Complex.I) := by
  have hev : lowerHalfDiscBoundary c R =ᶠ[nhds t]
      fun s : ℝ ↦ (c : ℂ) + (R : ℂ) * Complex.exp (-((s - R : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact lowerHalfDiscBoundary_of_lt hs
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun s : ℝ ↦ -((s - R : ℝ) : ℂ) * Complex.I) (-Complex.I) t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ -(s - R)) (-1) t := by
      simpa using ((hasDerivAt_id t).sub_const R).fun_neg
    simpa [Complex.ofReal_neg] using hreal.ofReal_comp.mul_const Complex.I
  rw [((hlin.cexp.const_mul (R : ℂ)).const_add (c : ℂ)).deriv]; ring

end Boundary

/-! ### Horizontal Segment and Upper/Lower Semicircle Integrals -/

section PieceIntegrals

/-- The **left-to-right horizontal segment integral** of `f : ℂ → ℂ` along `t ↦ c + t` on
`[-R, R]`. -/
def horizSegmentIntegral (c R : ℝ) (f : ℂ → ℂ) : ℂ := ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ))

theorem horizSegmentIntegral_def (c R : ℝ) :
    horizSegmentIntegral c R = fun f ↦ ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ)) := by rfl

@[grind =] theorem horizSegmentIntegral_apply (c R : ℝ) (f : ℂ → ℂ) :
    horizSegmentIntegral c R f = ∫ t in (-R)..R, f ((c : ℂ) + (t : ℂ)) := by rfl

@[simp] theorem horizSegmentIntegral_zero (c R : ℝ) :
    horizSegmentIntegral c R (fun _ ↦ 0) = 0 := by simp [horizSegmentIntegral_apply]

@[simp] theorem horizSegmentIntegral_radius_zero (c : ℝ) (f : ℂ → ℂ) :
    horizSegmentIntegral c 0 f = 0 := by simp [horizSegmentIntegral_apply]

/-- Scalar homogeneity of `horizSegmentIntegral`. -/
theorem horizSegmentIntegral_const_mul (c R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    horizSegmentIntegral c R (fun z ↦ a * f z) = a * horizSegmentIntegral c R f := by
  rw [horizSegmentIntegral_apply, horizSegmentIntegral_apply, ← intervalIntegral.integral_const_mul]

/-- Pointwise congruence for `horizSegmentIntegral` on `Set.uIcc (-R) R`. -/
theorem horizSegmentIntegral_congr {c R : ℝ} {f g : ℂ → ℂ}
    (h : ∀ t ∈ Set.uIcc (-R) R, f ((c : ℂ) + (t : ℂ)) = g ((c : ℂ) + (t : ℂ))) :
    horizSegmentIntegral c R f = horizSegmentIntegral c R g := by
  rw [horizSegmentIntegral_apply, horizSegmentIntegral_apply]
  exact intervalIntegral.integral_congr fun t ht ↦ h t ht

/-- The **counterclockwise upper semicircle integral** of `f : ℂ → ℂ` along
`θ ↦ c + R * exp (θ * i)` on `[0, π]`. -/
def upperSemicircleIntegral (c R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
    ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))

theorem upperSemicircleIntegral_def (c R : ℝ) :
    upperSemicircleIntegral c R = fun f ↦ ∫ θ in (0 : ℝ)..Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

@[grind =] theorem upperSemicircleIntegral_apply (c R : ℝ) (f : ℂ → ℂ) :
    upperSemicircleIntegral c R f = ∫ θ in (0 : ℝ)..Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by rfl

@[simp] theorem upperSemicircleIntegral_zero (c R : ℝ) :
    upperSemicircleIntegral c R (fun _ ↦ 0) = 0 := by simp [upperSemicircleIntegral_apply]

@[simp] theorem upperSemicircleIntegral_radius_zero (c : ℝ) (f : ℂ → ℂ) :
    upperSemicircleIntegral c 0 f = 0 := by simp [upperSemicircleIntegral_apply]

/-- Scalar homogeneity of `upperSemicircleIntegral`. -/
theorem upperSemicircleIntegral_const_mul (c R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    upperSemicircleIntegral c R (fun z ↦ a * f z) = a * upperSemicircleIntegral c R f := by
  rw [upperSemicircleIntegral_apply, upperSemicircleIntegral_apply,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Pointwise congruence for `upperSemicircleIntegral` on `Set.uIcc 0 Real.pi`. -/
theorem upperSemicircleIntegral_congr {c R : ℝ} {f g : ℂ → ℂ}
    (h : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        g ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    upperSemicircleIntegral c R f = upperSemicircleIntegral c R g := by
  rw [upperSemicircleIntegral_apply, upperSemicircleIntegral_apply]
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h θ hθ]

/-- The **clockwise lower semicircle integral** of `f : ℂ → ℂ` along
`θ ↦ c + R * exp (-θ * i)` on `[0, π]`. -/
def lowerSemicircleIntegral (c R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
    (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))

theorem lowerSemicircleIntegral_def (c R : ℝ) :
    lowerSemicircleIntegral c R = fun f ↦ ∫ θ in (0 : ℝ)..Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
        (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I)) := by rfl

@[grind =] theorem lowerSemicircleIntegral_apply (c R : ℝ) (f : ℂ → ℂ) :
    lowerSemicircleIntegral c R f = ∫ θ in (0 : ℝ)..Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
        (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I)) := by rfl

@[simp] theorem lowerSemicircleIntegral_zero (c R : ℝ) :
    lowerSemicircleIntegral c R (fun _ ↦ 0) = 0 := by simp [lowerSemicircleIntegral_apply]

@[simp] theorem lowerSemicircleIntegral_radius_zero (c : ℝ) (f : ℂ → ℂ) :
    lowerSemicircleIntegral c 0 f = 0 := by simp [lowerSemicircleIntegral_apply]

/-- Scalar homogeneity of `lowerSemicircleIntegral`. -/
theorem lowerSemicircleIntegral_const_mul (c R : ℝ) (a : ℂ) (f : ℂ → ℂ) :
    lowerSemicircleIntegral c R (fun z ↦ a * f z) = a * lowerSemicircleIntegral c R f := by
  rw [lowerSemicircleIntegral_apply, lowerSemicircleIntegral_apply,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Pointwise congruence for `lowerSemicircleIntegral` on `Set.uIcc 0 Real.pi`. -/
theorem lowerSemicircleIntegral_congr {c R : ℝ} {f g : ℂ → ℂ}
    (h : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) =
        g ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) :
    lowerSemicircleIntegral c R f = lowerSemicircleIntegral c R g := by
  rw [lowerSemicircleIntegral_apply, lowerSemicircleIntegral_apply]
  exact intervalIntegral.integral_congr fun θ hθ ↦ by rw [h θ hθ]

end PieceIntegrals

/-! ### Winding Numbers and Null-Homology -/

section Winding

private lemma windingNumber_upperHalfDiscBoundary_eq_preimage (c R : ℝ) (z : ℂ) :
    windingNumber (upperHalfDiscBoundary c R) (-R) (R + Real.pi) z =
      windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) (z - (c : ℂ)) := by
  have hfun : upperHalfDiscBoundary c R =
      fun t ↦ (1 : ℂ) * halfDiscBoundary R t + (c : ℂ) := by
    funext t; rw [upperHalfDiscBoundary_apply, one_mul, add_comm]
  rw [hfun, windingNumber_affine_preimage one_ne_zero, inv_one, one_mul]

/-- The winding number of `upperHalfDiscBoundary c R` about any point of `openUpperHalfDisc c R`
is `1`. -/
theorem windingNumber_upperHalfDiscBoundary_eq_one {c R : ℝ} {z : ℂ}
    (hz : z ∈ openUpperHalfDisc c R) :
    windingNumber (upperHalfDiscBoundary c R) (-R) (R + Real.pi) z = 1 := by
  rw [windingNumber_upperHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_one (by simpa using hz.1) hz.2

/-- For `0 < R`, the winding number of `upperHalfDiscBoundary c R` about any point strictly below
the real axis is `0`. -/
theorem windingNumber_upperHalfDiscBoundary_eq_zero_of_im_neg {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : z.im < 0) :
    windingNumber (upperHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rw [windingNumber_upperHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_zero_of_im_neg hR (by simpa using hz)

/-- For `0 < R`, the winding number of `upperHalfDiscBoundary c R` about any point outside
`closedBall (c : ℂ) R` is `0`. -/
theorem windingNumber_upperHalfDiscBoundary_eq_zero_of_lt_norm {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : R < ‖z - (c : ℂ)‖) :
    windingNumber (upperHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rw [windingNumber_upperHalfDiscBoundary_eq_preimage]
  exact windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hR hz

/-- For `0 < R`, the winding number of `upperHalfDiscBoundary c R` about any point outside
`closedUpperHalfDisc c R` is `0`. -/
theorem windingNumber_upperHalfDiscBoundary_eq_zero_of_notMem_closedUpperHalfDisc {c R : ℝ}
    (hR : 0 < R) {z : ℂ} (hz : z ∉ closedUpperHalfDisc c R) :
    windingNumber (upperHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rcases notMem_closedUpperHalfDisc_iff.mp hz with him | hnorm
  · exact windingNumber_upperHalfDiscBoundary_eq_zero_of_im_neg hR him
  · exact windingNumber_upperHalfDiscBoundary_eq_zero_of_lt_norm hR hnorm

/-- For `0 < R`, `upperHalfDiscBoundary c R` is null-homologous in any set `U` containing
`closedUpperHalfDisc c R`. -/
theorem isNullHomologous_upperHalfDiscBoundary {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hsub : closedUpperHalfDisc c R ⊆ U) :
    IsNullHomologous (upperHalfDiscBoundary c R) (-R) (R + Real.pi) U :=
  isNullHomologous_iff.mpr fun _ hz ↦
    windingNumber_upperHalfDiscBoundary_eq_zero_of_notMem_closedUpperHalfDisc hR
      fun hmem ↦ hz (hsub hmem)

private lemma deriv_lowerHalfDiscBoundary_eq_star {c R t : ℝ} (ht : t ≠ R) :
    deriv (lowerHalfDiscBoundary c R) t = star (deriv (halfDiscBoundary R) t) := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [deriv_lowerHalfDiscBoundary_of_lt_radius hlt, deriv_halfDiscBoundary_of_lt_radius hlt]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    rw [h1.deriv, star_one]
  · rw [deriv_lowerHalfDiscBoundary_of_lt hgt, deriv_halfDiscBoundary_of_lt hgt, deriv_circleMap,
      star_mul, star_circleMap_zero, Complex.star_def, Complex.conj_I]
    ring

private lemma windingNumber_lowerHalfDiscBoundary_eq_neg_star {c R : ℝ} (hR : 0 < R) {z : ℂ}
    (havoid : ∀ t ∈ uIcc (-R) (R + Real.pi), lowerHalfDiscBoundary c R t ≠ z) :
    windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) z =
      -star (windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) (star (z - (c : ℂ)))) := by
  have havoid_half : ∀ t ∈ uIcc (-R) (R + Real.pi),
      halfDiscBoundary R t ≠ star (z - (c : ℂ)) := by
    intro t ht heq
    apply havoid t ht
    rw [lowerHalfDiscBoundary_apply, heq, star_star, add_sub_cancel]
  have hcont_lo : ContinuousOn (lowerHalfDiscBoundary c R) (uIcc (-R) (R + Real.pi)) :=
    (continuous_lowerHalfDiscBoundary c R).continuousOn
  have hcont_hi : ContinuousOn (halfDiscBoundary R) (uIcc (-R) (R + Real.pi)) :=
    (continuous_halfDiscBoundary R).continuousOn
  have hint_lo : IntervalIntegrable
      (fun t ↦ (lowerHalfDiscBoundary c R t - z)⁻¹ * deriv (lowerHalfDiscBoundary c R) t)
      volume (-R) (R + Real.pi) :=
    intervalIntegrable_inv_sub_mul_deriv hcont_lo havoid
      (isPwC1ImmersionOn_lowerHalfDiscBoundary hR).isPiecewiseC1On.intervalIntegrable_deriv
  have hint_hi : IntervalIntegrable
      (fun t ↦ (halfDiscBoundary R t - star (z - (c : ℂ)))⁻¹ * deriv (halfDiscBoundary R) t)
      volume (-R) (R + Real.pi) :=
    intervalIntegrable_inv_sub_mul_deriv hcont_hi havoid_half
      (isPwC1ImmersionOn_halfDiscBoundary hR).isPiecewiseC1On.intervalIntegrable_deriv
  rw [windingNumber_eq_integral_of_avoidance hcont_lo havoid hint_lo,
    windingNumber_eq_integral_of_avoidance hcont_hi havoid_half hint_hi]
  have hae : (∫ t in (-R)..(R + Real.pi),
      (lowerHalfDiscBoundary c R t - z)⁻¹ * deriv (lowerHalfDiscBoundary c R) t) =
      ∫ t in (-R)..(R + Real.pi),
        star ((halfDiscBoundary R t - star (z - (c : ℂ)))⁻¹ * deriv (halfDiscBoundary R) t) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ R := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht _
    have hsub : lowerHalfDiscBoundary c R t - z =
        star (halfDiscBoundary R t - star (z - (c : ℂ))) := by
      rw [lowerHalfDiscBoundary_apply, star_sub, star_star]; ring
    rw [hsub, deriv_lowerHalfDiscBoundary_eq_star ht, ← star_inv₀, ← star_mul, mul_comm]
  have hconj_int : (∫ t in (-R)..(R + Real.pi),
      star ((halfDiscBoundary R t - star (z - (c : ℂ)))⁻¹ * deriv (halfDiscBoundary R) t)) =
      star (∫ t in (-R)..(R + Real.pi),
        (halfDiscBoundary R t - star (z - (c : ℂ)))⁻¹ * deriv (halfDiscBoundary R) t) := by
    simpa [Complex.star_def, Complex.conjCLE_apply] using
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_hi
  have hpiI : star ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
    rw [star_inv₀, star_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      map_ofNat, Complex.conj_I]
    ring
  rw [hae, hconj_int, star_mul, hpiI, mul_neg, neg_neg, mul_comm]

/-- The winding number of `lowerHalfDiscBoundary c R` about any point of `openLowerHalfDisc c R`
is `-1`. -/
theorem windingNumber_lowerHalfDiscBoundary_eq_neg_one {c R : ℝ} {z : ℂ}
    (hz : z ∈ openLowerHalfDisc c R) :
    windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) z = -1 := by
  have hR : 0 < R := (norm_nonneg (z - (c : ℂ))).trans_lt hz.2
  rw [windingNumber_lowerHalfDiscBoundary_eq_neg_star hR
    fun t _ ↦ lowerHalfDiscBoundary_ne_of_mem_openLowerHalfDisc hz t]
  obtain ⟨him, hnorm⟩ := star_sub_ofReal c z
  rw [windingNumber_halfDiscBoundary_eq_one (by rw [him]; linarith [hz.1])
    (by rw [hnorm]; exact hz.2), star_one]

/-- For `0 < R`, the winding number of `lowerHalfDiscBoundary c R` about any point strictly above
the real axis is `0`. -/
theorem windingNumber_lowerHalfDiscBoundary_eq_zero_of_im_pos {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : 0 < z.im) :
    windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  have havoid : ∀ t ∈ uIcc (-R) (R + Real.pi), lowerHalfDiscBoundary c R t ≠ z := by
    intro t ht heq
    have him := (lowerHalfDiscBoundary_mem_closedLowerHalfDisc (c := c) hR.le ht).1
    rw [heq] at him; linarith
  rw [windingNumber_lowerHalfDiscBoundary_eq_neg_star hR havoid]
  obtain ⟨him, _⟩ := star_sub_ofReal c z
  rw [windingNumber_halfDiscBoundary_eq_zero_of_im_neg hR (by rw [him]; linarith),
    star_zero, neg_zero]

/-- For `0 < R`, the winding number of `lowerHalfDiscBoundary c R` about any point outside
`closedBall (c : ℂ) R` is `0`. -/
theorem windingNumber_lowerHalfDiscBoundary_eq_zero_of_lt_norm {c R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : R < ‖z - (c : ℂ)‖) :
    windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  have havoid : ∀ t ∈ uIcc (-R) (R + Real.pi), lowerHalfDiscBoundary c R t ≠ z := by
    intro t ht heq
    have hle := (lowerHalfDiscBoundary_mem_closedLowerHalfDisc (c := c) hR.le ht).2
    rw [heq] at hle; linarith
  rw [windingNumber_lowerHalfDiscBoundary_eq_neg_star hR havoid]
  obtain ⟨_, hnorm⟩ := star_sub_ofReal c z
  rw [windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hR (by rw [hnorm]; exact hz),
    star_zero, neg_zero]

/-- For `0 < R`, the winding number of `lowerHalfDiscBoundary c R` about any point outside
`closedLowerHalfDisc c R` is `0`. -/
theorem windingNumber_lowerHalfDiscBoundary_eq_zero_of_notMem_closedLowerHalfDisc {c R : ℝ}
    (hR : 0 < R) {z : ℂ} (hz : z ∉ closedLowerHalfDisc c R) :
    windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) z = 0 := by
  rcases notMem_closedLowerHalfDisc_iff.mp hz with him | hnorm
  · exact windingNumber_lowerHalfDiscBoundary_eq_zero_of_im_pos hR him
  · exact windingNumber_lowerHalfDiscBoundary_eq_zero_of_lt_norm hR hnorm

/-- For `0 < R`, `lowerHalfDiscBoundary c R` is null-homologous in any set `U` containing
`closedLowerHalfDisc c R`. -/
theorem isNullHomologous_lowerHalfDiscBoundary {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hsub : closedLowerHalfDisc c R ⊆ U) :
    IsNullHomologous (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) U :=
  isNullHomologous_iff.mpr fun _ hz ↦
    windingNumber_lowerHalfDiscBoundary_eq_zero_of_notMem_closedLowerHalfDisc hR
      fun hmem ↦ hz (hsub hmem)

end Winding

/-! ### Splitting the Contour Integrals -/

section Splitting

private lemma integral_segment_eq_horiz {γ : ℝ → ℂ} {c R : ℝ} (hR : 0 ≤ R) (f : ℂ → ℂ)
    (hval : ∀ t, t < R → γ t = (c : ℂ) + (t : ℂ))
    (hderiv : ∀ t, t < R → deriv γ t = 1) :
    (∫ t in (-R)..R, f (γ t) * deriv γ t) = horizSegmentIntegral c R f := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [horizSegmentIntegral_radius_zero]
  · rw [horizSegmentIntegral_apply]
    refine intervalIntegral.integral_congr_ae' ?_
      (Filter.Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith))
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ R := by rw [ae_iff]; simp
    filter_upwards [hne] with t htne ht
    have hlt : t < R := lt_of_le_of_ne ht.2 htne
    rw [hval t hlt, hderiv t hlt, mul_one]

private lemma integral_boundary_eq_add_of_pieces {γ : ℝ → ℂ} {c R : ℝ} (hR : 0 ≤ R)
    {f : ℂ → ℂ} (hcontγ : Continuous γ)
    (hpc1 : 0 < R → IsPiecewiseC1On γ (-R) (R + Real.pi))
    (hseg : (∫ t in (-R)..R, f (γ t) * deriv γ t) = horizSegmentIntegral c R f)
    {arcInt : ℂ} (harc0 : R = 0 → arcInt = 0)
    (harc : (∫ t in R..(R + Real.pi), f (γ t) * deriv γ t) = arcInt)
    (hf : ContinuousOn f (γ '' Icc (-R) (R + Real.pi))) :
    (∫ t in (-R)..(R + Real.pi), f (γ t) * deriv γ t) = horizSegmentIntegral c R f + arcInt := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simpa [horizSegmentIntegral_radius_zero, harc0 rfl] using harc
  · have hpi := Real.pi_pos
    have hcomp : ContinuousOn (fun t ↦ f (γ t)) (uIcc (-R) (R + Real.pi)) := by
      rw [uIcc_of_le (by linarith)]
      exact hf.comp hcontγ.continuousOn fun t ht ↦ ⟨t, ht, rfl⟩
    have hint := (hpc1 hRpos).intervalIntegrable_deriv.continuousOn_mul hcomp
    have hsub₁ : uIcc (-R) R ⊆ uIcc (-R) (R + Real.pi) :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (by linarith) (by linarith))
    have hsub₂ : uIcc R (R + Real.pi) ⊆ uIcc (-R) (R + Real.pi) :=
      uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) (by linarith)) right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub₁) (hint.mono_set hsub₂), hseg, harc]

/-- For `0 ≤ R`, the `[-R, R]` piece of `upperHalfDiscBoundary c R` equals
`horizSegmentIntegral c R f`. -/
theorem integral_upperHalfDiscBoundary_segment {c R : ℝ} (hR : 0 ≤ R) (f : ℂ → ℂ) :
    (∫ t in (-R)..R, f (upperHalfDiscBoundary c R t) * deriv (upperHalfDiscBoundary c R) t) =
      horizSegmentIntegral c R f :=
  integral_segment_eq_horiz hR f (fun _ ht ↦ upperHalfDiscBoundary_of_le ht.le)
    fun _ ht ↦ deriv_upperHalfDiscBoundary_of_lt_radius ht

/-- The `[R, R + π]` piece of `upperHalfDiscBoundary c R` equals
`upperSemicircleIntegral c R f`. -/
theorem integral_upperHalfDiscBoundary_arc (c R : ℝ) (f : ℂ → ℂ) :
    (∫ t in R..(R + Real.pi),
        f (upperHalfDiscBoundary c R t) * deriv (upperHalfDiscBoundary c R) t) =
      upperSemicircleIntegral c R f := by
  let g (θ : ℝ) : ℂ :=
    f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
  have hshift : (∫ t in R..(R + Real.pi), g (t - R)) = upperSemicircleIntegral c R f := by
    rw [upperSemicircleIntegral_apply, intervalIntegral.integral_comp_sub_right g R,
      sub_self, add_sub_cancel_left]
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae' (Filter.Eventually.of_forall fun t ht ↦ ?_)
    (Filter.Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith [Real.pi_pos]))
  rw [upperHalfDiscBoundary_of_lt ht.1, deriv_upperHalfDiscBoundary_of_lt ht.1]

/-- For `0 ≤ R` and `f` continuous on `upperHalfDiscBoundary c R '' Icc (-R) (R + π)`, the contour
integral over `[-R, R + π]` splits as `horizSegmentIntegral + upperSemicircleIntegral`. -/
theorem integral_upperHalfDiscBoundary_eq_add {c R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (upperHalfDiscBoundary c R '' Icc (-R) (R + Real.pi))) :
    (∫ t in (-R)..(R + Real.pi),
        f (upperHalfDiscBoundary c R t) * deriv (upperHalfDiscBoundary c R) t) =
      horizSegmentIntegral c R f + upperSemicircleIntegral c R f :=
  integral_boundary_eq_add_of_pieces hR (continuous_upperHalfDiscBoundary c R)
    (fun hRpos ↦ (isPwC1ImmersionOn_upperHalfDiscBoundary hRpos).isPiecewiseC1On)
    (integral_upperHalfDiscBoundary_segment hR f)
    (fun h ↦ by subst h; exact upperSemicircleIntegral_radius_zero c f)
    (integral_upperHalfDiscBoundary_arc c R f) hf

/-- For `0 ≤ R`, the `[-R, R]` piece of `lowerHalfDiscBoundary c R` equals
`horizSegmentIntegral c R f`. -/
theorem integral_lowerHalfDiscBoundary_segment {c R : ℝ} (hR : 0 ≤ R) (f : ℂ → ℂ) :
    (∫ t in (-R)..R, f (lowerHalfDiscBoundary c R t) * deriv (lowerHalfDiscBoundary c R) t) =
      horizSegmentIntegral c R f :=
  integral_segment_eq_horiz hR f (fun _ ht ↦ lowerHalfDiscBoundary_of_le ht.le)
    fun _ ht ↦ deriv_lowerHalfDiscBoundary_of_lt_radius ht

/-- The `[R, R + π]` piece of `lowerHalfDiscBoundary c R` equals
`lowerSemicircleIntegral c R f`. -/
theorem integral_lowerHalfDiscBoundary_arc (c R : ℝ) (f : ℂ → ℂ) :
    (∫ t in R..(R + Real.pi),
        f (lowerHalfDiscBoundary c R t) * deriv (lowerHalfDiscBoundary c R) t) =
      lowerSemicircleIntegral c R f := by
  let g (θ : ℝ) : ℂ :=
    f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
      (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))
  have hshift : (∫ t in R..(R + Real.pi), g (t - R)) = lowerSemicircleIntegral c R f := by
    rw [lowerSemicircleIntegral_apply, intervalIntegral.integral_comp_sub_right g R,
      sub_self, add_sub_cancel_left]
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae' (Filter.Eventually.of_forall fun t ht ↦ ?_)
    (Filter.Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans_le ht.2) (by linarith [Real.pi_pos]))
  rw [lowerHalfDiscBoundary_of_lt ht.1, deriv_lowerHalfDiscBoundary_of_lt ht.1]

/-- For `0 ≤ R` and `f` continuous on `lowerHalfDiscBoundary c R '' Icc (-R) (R + π)`, the contour
integral over `[-R, R + π]` splits as `horizSegmentIntegral + lowerSemicircleIntegral`. -/
theorem integral_lowerHalfDiscBoundary_eq_add {c R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (lowerHalfDiscBoundary c R '' Icc (-R) (R + Real.pi))) :
    (∫ t in (-R)..(R + Real.pi),
        f (lowerHalfDiscBoundary c R t) * deriv (lowerHalfDiscBoundary c R) t) =
      horizSegmentIntegral c R f + lowerSemicircleIntegral c R f :=
  integral_boundary_eq_add_of_pieces hR (continuous_lowerHalfDiscBoundary c R)
    (fun hRpos ↦ (isPwC1ImmersionOn_lowerHalfDiscBoundary hRpos).isPiecewiseC1On)
    (integral_lowerHalfDiscBoundary_segment hR f)
    (fun h ↦ by subst h; exact lowerSemicircleIntegral_radius_zero c f)
    (integral_lowerHalfDiscBoundary_arc c R f) hf

end Splitting

/-! ### Upper and Lower Half-Disc Residue Theorems -/

section ResidueTheorem

/-- **Upper semicircular contour residue theorem.** For `0 < R`, an open neighborhood `U` of
`closedUpperHalfDisc c R`, a finite set `S` inside `openUpperHalfDisc c R`, and `f : ℂ → ℂ`
holomorphic on `U \ S` and meromorphic at each `s ∈ S`,
`horizSegmentIntegral c R f + upperSemicircleIntegral c R f = (2πi) * ∑ s ∈ S, residue f s`. -/
theorem upperSemicircular_contour_residue_theorem {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedUpperHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openUpperHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (_hmero : ∀ s ∈ S, MeromorphicAt f s) :
    horizSegmentIntegral c R f + upperSemicircleIntegral c R f =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, residue f s := by
  have hpi := Real.pi_pos
  have hγU : ∀ t ∈ uIcc (-R) (R + Real.pi), upperHalfDiscBoundary c R t ∈ U :=
    fun _ ht ↦ hsub (upperHalfDiscBoundary_mem_closedUpperHalfDisc hR.le ht)
  have hoff : ∀ t ∈ uIcc (-R) (R + Real.pi), upperHalfDiscBoundary c R t ∉ (S : Set ℂ) :=
    fun t _ hmem ↦ upperHalfDiscBoundary_ne_of_mem_openUpperHalfDisc
      (hS _ (Finset.mem_coe.mp hmem)) t rfl
  have htrace : upperHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ U \ (S : Set ℂ) := by
    rintro z ⟨t, ht, rfl⟩
    have htu : t ∈ uIcc (-R) (R + Real.pi) := by rwa [uIcc_of_le (by linarith)]
    exact ⟨hγU t htu, hoff t htu⟩
  rw [← integral_upperHalfDiscBoundary_eq_add hR.le (hf.continuousOn.mono htrace),
    intervalIntegral.integral_congr (g := fun t ↦
      deriv (upperHalfDiscBoundary c R) t • f (upperHalfDiscBoundary c R t))
      (fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]),
    classicalResidueTheorem_nullHomologous hU hf
      (isPwC1ImmersionOn_upperHalfDiscBoundary hR).isPiecewiseC1On.absolutelyContinuousOnInterval
      hγU (upperHalfDiscBoundary_closed hR.le) hoff
        (isNullHomologous_upperHalfDiscBoundary hR hsub)]
  exact congrArg _ (Finset.sum_congr rfl fun s hs ↦ by
    rw [windingNumber_upperHalfDiscBoundary_eq_one (hS s hs), one_smul])

/-- **Normalized upper semicircular contour residue theorem.** Dividing both sides of
`upperSemicircular_contour_residue_theorem` by `2 * π * i` recovers `∑ s ∈ S, residue f s`. -/
theorem upperSemicircular_contour_residue_theorem_div {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedUpperHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openUpperHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, MeromorphicAt f s) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R f + upperSemicircleIntegral c R f) =
      ∑ s ∈ S, residue f s := by
  rw [upperSemicircular_contour_residue_theorem hR hU hsub hS hf hmero, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **Pole-free Cauchy corollary on the upper half-disc.** If `f` is holomorphic on an open
neighborhood `U` of `closedUpperHalfDisc c R` (`0 < R`), then the contour integral vanishes. -/
theorem upperSemicircular_contour_integral_eq_zero {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedUpperHalfDisc c R ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    horizSegmentIntegral c R f + upperSemicircleIntegral c R f = 0 := by
  simpa using upperSemicircular_contour_residue_theorem hR hU hsub (S := ∅)
    (fun s hs ↦ absurd hs (Finset.notMem_empty s))
    (by simpa using hf) (fun s hs ↦ absurd hs (Finset.notMem_empty s))

/-- **Lower semicircular contour residue theorem.** For `0 < R`, an open neighborhood `U` of
`closedLowerHalfDisc c R`, a finite set `S` inside `openLowerHalfDisc c R`, and `f : ℂ → ℂ`
holomorphic on `U \ S` and meromorphic at each `s ∈ S`,
`horizSegmentIntegral c R f + lowerSemicircleIntegral c R f = -(2πi) * ∑ s ∈ S, residue f s`. -/
theorem lowerSemicircular_contour_residue_theorem {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLowerHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openLowerHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (_hmero : ∀ s ∈ S, MeromorphicAt f s) :
    horizSegmentIntegral c R f + lowerSemicircleIntegral c R f =
      -(2 * (Real.pi : ℂ) * Complex.I) * ∑ s ∈ S, residue f s := by
  have hpi := Real.pi_pos
  have hγU : ∀ t ∈ uIcc (-R) (R + Real.pi), lowerHalfDiscBoundary c R t ∈ U :=
    fun _ ht ↦ hsub (lowerHalfDiscBoundary_mem_closedLowerHalfDisc hR.le ht)
  have hoff : ∀ t ∈ uIcc (-R) (R + Real.pi), lowerHalfDiscBoundary c R t ∉ (S : Set ℂ) :=
    fun t _ hmem ↦ lowerHalfDiscBoundary_ne_of_mem_openLowerHalfDisc
      (hS _ (Finset.mem_coe.mp hmem)) t rfl
  have htrace : lowerHalfDiscBoundary c R '' Icc (-R) (R + Real.pi) ⊆ U \ (S : Set ℂ) := by
    rintro z ⟨t, ht, rfl⟩
    have htu : t ∈ uIcc (-R) (R + Real.pi) := by rwa [uIcc_of_le (by linarith)]
    exact ⟨hγU t htu, hoff t htu⟩
  rw [← integral_lowerHalfDiscBoundary_eq_add hR.le (hf.continuousOn.mono htrace),
    intervalIntegral.integral_congr (g := fun t ↦
      deriv (lowerHalfDiscBoundary c R) t • f (lowerHalfDiscBoundary c R t))
      (fun _ _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]),
    classicalResidueTheorem_nullHomologous hU hf
      (isPwC1ImmersionOn_lowerHalfDiscBoundary hR).isPiecewiseC1On.absolutelyContinuousOnInterval
      hγU (lowerHalfDiscBoundary_closed hR.le) hoff
        (isNullHomologous_lowerHalfDiscBoundary hR hsub)]
  have hsum : (∑ s ∈ S, windingNumber (lowerHalfDiscBoundary c R) (-R) (R + Real.pi) s •
      residue f s) = -∑ s ∈ S, residue f s := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [windingNumber_lowerHalfDiscBoundary_eq_neg_one (hS s hs), neg_one_smul]
  rw [hsum, smul_eq_mul, mul_neg, neg_mul]

/-- **Normalized lower semicircular contour residue theorem.** Dividing both sides of
`lowerSemicircular_contour_residue_theorem` by `2 * π * i` recovers `-∑ s ∈ S, residue f s`. -/
theorem lowerSemicircular_contour_residue_theorem_div {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLowerHalfDisc c R ⊆ U) {S : Finset ℂ}
    (hS : ∀ s ∈ S, s ∈ openLowerHalfDisc c R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ))) (hmero : ∀ s ∈ S, MeromorphicAt f s) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R f + lowerSemicircleIntegral c R f) =
      -∑ s ∈ S, residue f s := by
  rw [lowerSemicircular_contour_residue_theorem hR hU hsub hS hf hmero, neg_mul, mul_neg,
    ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- **Pole-free Cauchy corollary on the lower half-disc.** If `f` is holomorphic on an open
neighborhood `U` of `closedLowerHalfDisc c R` (`0 < R`), then the contour integral vanishes. -/
theorem lowerSemicircular_contour_integral_eq_zero {c R : ℝ} (hR : 0 < R) {U : Set ℂ}
    (hU : IsOpen U) (hsub : closedLowerHalfDisc c R ⊆ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    horizSegmentIntegral c R f + lowerSemicircleIntegral c R f = 0 := by
  simpa using lowerSemicircular_contour_residue_theorem hR hU hsub (S := ∅)
    (fun s hs ↦ absurd hs (Finset.notMem_empty s))
    (by simpa using hf) (fun s hs ↦ absurd hs (Finset.notMem_empty s))

end ResidueTheorem

/-! ### Jordan Decay and ML Arc Vanishing -/

section JordanAndML

private lemma norm_exp_I_mul_ofReal (a c : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (c : ℂ))‖ = 1 := by
  have hre : (Complex.I * (a : ℂ) * (c : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- **Shifted upper Jordan estimate.** For `a > 0`, `R ≥ 0`, and `‖f (c + R e^{iθ})‖ ≤ M` on
`[0, π]`, the upper semicircle integral of `e^{iaz} f(z)` has norm at most `π M / a`. -/
theorem norm_upperSemicircleIntegral_exp_mul_le {c a R M : ℝ} {f : ℂ → ℂ} (ha : 0 < a)
    (hR : 0 ≤ R) (hM : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M) :
    ‖upperSemicircleIntegral c R (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)‖ ≤
      Real.pi * M / a := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * (a : ℂ) * (c : ℂ)) * f ((c : ℂ) + w)
  have heq : upperSemicircleIntegral c R (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z) =
      ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (a : ℂ) * circleMap 0 R θ) *
        deriv (circleMap 0 R) θ) • g (circleMap 0 R θ) := by
    rw [upperSemicircleIntegral_apply]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [g, circleMap, zero_add, deriv_circleMap, smul_eq_mul, mul_add, Complex.exp_add]
    ring
  rw [heq]
  refine norm_integral_semicircle_exp_mul_le ha hR fun θ hθ ↦ ?_
  simpa [g, circleMap, zero_add, norm_mul, norm_exp_I_mul_ofReal a c] using hM θ hθ

/-- **Upper Jordan arc vanishing.** Along any filter `l` on which `0 ≤ R` eventually and
`‖f (c + R e^{iθ})‖ ≤ M R → 0`, the upper semicircle integral of `e^{iaz} f(z)` (`a > 0`)
tends to `0`. -/
theorem tendsto_upperSemicircleIntegral_exp_mul_nhds_zero {c a : ℝ} {f : ℂ → ℂ}
    {l : Filter ℝ} {M : ℝ → ℝ} (ha : 0 < a) (hpos : ∀ᶠ (R : ℝ) in l, 0 ≤ R)
    (hM : ∀ᶠ (R : ℝ) in l, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + ((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M R)
    (hM0 : Tendsto M l (𝓝 0)) :
    Tendsto (fun R ↦ upperSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)) l (𝓝 0) := by
  have hb : ∀ᶠ R in l, ‖upperSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)‖ ≤ Real.pi * M R / a := by
    filter_upwards [hpos, hM] with R hR hMR
    exact norm_upperSemicircleIntegral_exp_mul_le ha hR hMR
  exact squeeze_zero_norm' hb (by simpa using (hM0.const_mul Real.pi).div_const a)

/-- **Shifted lower Jordan estimate.** For `a < 0`, `R ≥ 0`, and `‖f (c + R e^{-iθ})‖ ≤ M` on
`[0, π]`, the lower semicircle integral of `e^{iaz} f(z)` has norm at most `π M / (-a)`. -/
theorem norm_lowerSemicircleIntegral_exp_mul_le {c a R M : ℝ} {f : ℂ → ℂ} (ha : a < 0)
    (hR : 0 ≤ R) (hM : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))‖ ≤ M) :
    ‖lowerSemicircleIntegral c R (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)‖ ≤
      Real.pi * M / (-a) := by
  let b : ℝ := -a
  have hb : 0 < b := neg_pos.mpr ha
  let g : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.I * (b : ℂ) * (c : ℂ)) * star (f ((c : ℂ) + star w))
  have hstar : star (lowerSemicircleIntegral c R
        (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)) =
      ∫ θ in (0 : ℝ)..Real.pi, (Complex.exp (Complex.I * (b : ℂ) * circleMap 0 R θ) *
        deriv (circleMap 0 R) θ) • g (circleMap 0 R θ) := by
    rw [lowerSemicircleIntegral_apply, Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hce : (starRingEnd ℂ) (Complex.exp (-(θ : ℂ) * Complex.I)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; simp [neg_mul]
    have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * (a : ℂ) *
        ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)))) =
        Complex.exp (Complex.I * (b : ℂ) * circleMap 0 R θ) *
          Complex.exp (Complex.I * (b : ℂ) * (c : ℂ)) := by
      rw [← Complex.exp_conj]
      have harg : (starRingEnd ℂ) (Complex.I * (a : ℂ) *
          ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) =
          Complex.I * (b : ℂ) * circleMap 0 R θ + Complex.I * (b : ℂ) * (c : ℂ) := by
        simp only [b, Complex.ofReal_neg, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal,
          hce, circleMap, zero_add]
        ring
      rw [harg, Complex.exp_add]
    have hderiv : (starRingEnd ℂ) (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I)) =
        deriv (circleMap 0 R) θ := by
      rw [deriv_circleMap, circleMap, zero_add]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, hce]
      ring
    have hfstar : (starRingEnd ℂ) (f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))) =
        star (f ((c : ℂ) + star (circleMap 0 R θ))) := by
      rw [star_circleMap_zero, Complex.star_def]
    rw [map_mul, map_mul, hexp, hderiv, hfstar, smul_eq_mul]
    dsimp only [g]; ring
  rw [← norm_star, hstar]
  refine norm_integral_semicircle_exp_mul_le hb hR fun θ hθ ↦ ?_
  dsimp only [g]
  rw [norm_mul, norm_exp_I_mul_ofReal b c, one_mul, norm_star, star_circleMap_zero]
  exact hM θ hθ

/-- **Lower Jordan arc vanishing.** Along any filter `l` on which `0 ≤ R` eventually and
`‖f (c + R e^{-iθ})‖ ≤ M R → 0`, the lower semicircle integral of `e^{iaz} f(z)` (`a < 0`)
tends to `0`. -/
theorem tendsto_lowerSemicircleIntegral_exp_mul_nhds_zero {c a : ℝ} {f : ℂ → ℂ}
    {l : Filter ℝ} {M : ℝ → ℝ} (ha : a < 0) (hpos : ∀ᶠ (R : ℝ) in l, 0 ≤ R)
    (hM : ∀ᶠ (R : ℝ) in l, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + ((R : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))‖ ≤ M R)
    (hM0 : Tendsto M l (𝓝 0)) :
    Tendsto (fun R ↦ lowerSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)) l (𝓝 0) := by
  have hb : ∀ᶠ R in l, ‖lowerSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * (a : ℂ) * z) * f z)‖ ≤ Real.pi * M R / (-a) := by
    filter_upwards [hpos, hM] with R hR hMR
    exact norm_lowerSemicircleIntegral_exp_mul_le ha hR hMR
  exact squeeze_zero_norm' hb (by simpa using (hM0.const_mul Real.pi).div_const (-a))

/-- **`ML` estimate on the upper semicircle.** For `0 ≤ R` and `‖f (c + R e^{iθ})‖ ≤ M` on
`[0, π]`, `‖upperSemicircleIntegral c R f‖ ≤ π * R * M`. -/
theorem norm_upperSemicircleIntegral_le {c R M : ℝ} {f : ℂ → ℂ} (hR : 0 ≤ R)
    (hM : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M) :
    ‖upperSemicircleIntegral c R f‖ ≤ Real.pi * R * M := by
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ioc (0 : ℝ) Real.pi →
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ R * M := by
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
      Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM θ ⟨hθ.1.le, hθ.2⟩) hR
  calc ‖upperSemicircleIntegral c R f‖
      ≤ ∫ _ in (0 : ℝ)..Real.pi, R * M :=
        intervalIntegral.norm_integral_le_of_norm_le Real.pi_nonneg hbound intervalIntegrable_const
    _ = Real.pi * R * M := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc]

/-- **`ML` estimate on the lower semicircle.** For `0 ≤ R` and `‖f (c + R e^{-iθ})‖ ≤ M` on
`[0, π]`, `‖lowerSemicircleIntegral c R f‖ ≤ π * R * M`. -/
theorem norm_lowerSemicircleIntegral_le {c R M : ℝ} {f : ℂ → ℂ} (hR : 0 ≤ R)
    (hM : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))‖ ≤ M) :
    ‖lowerSemicircleIntegral c R f‖ ≤ Real.pi * R * M := by
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ioc (0 : ℝ) Real.pi →
      ‖f ((c : ℂ) + (R : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
        (-(R : ℂ) * Complex.I * Complex.exp (-(θ : ℂ) * Complex.I))‖ ≤ R * M := by
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hR, Complex.norm_I, mul_one, hexp, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM θ ⟨hθ.1.le, hθ.2⟩) hR
  calc ‖lowerSemicircleIntegral c R f‖
      ≤ ∫ _ in (0 : ℝ)..Real.pi, R * M :=
        intervalIntegral.norm_integral_le_of_norm_le Real.pi_nonneg hbound intervalIntegrable_const
    _ = Real.pi * R * M := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc]

/-- **`ML` arc vanishing on the upper semicircle.** If `0 ≤ R` eventually along `l`,
`‖f (c + R e^{iθ})‖ ≤ M R`, and `R * M R → 0`, then `upperSemicircleIntegral c R f → 0`. -/
theorem tendsto_upperSemicircleIntegral_of_tendsto_mul_atTop {c : ℝ} {f : ℂ → ℂ}
    {l : Filter ℝ} {M : ℝ → ℝ} (hpos : ∀ᶠ (R : ℝ) in l, 0 ≤ R)
    (hM : ∀ᶠ (R : ℝ) in l, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + ((R : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M R)
    (hM0 : Tendsto (fun R ↦ R * M R) l (𝓝 0)) :
    Tendsto (fun R ↦ upperSemicircleIntegral c R f) l (𝓝 0) := by
  have hb : ∀ᶠ R in l, ‖upperSemicircleIntegral c R f‖ ≤ Real.pi * (R * M R) := by
    filter_upwards [hpos, hM] with R hR hMR
    simpa [mul_assoc] using norm_upperSemicircleIntegral_le (c := c) hR hMR
  exact squeeze_zero_norm' hb (by simpa using hM0.const_mul Real.pi)

/-- **`ML` arc vanishing on the lower semicircle.** If `0 ≤ R` eventually along `l`,
`‖f (c + R e^{-iθ})‖ ≤ M R`, and `R * M R → 0`, then `lowerSemicircleIntegral c R f → 0`. -/
theorem tendsto_lowerSemicircleIntegral_of_tendsto_mul_atTop {c : ℝ} {f : ℂ → ℂ}
    {l : Filter ℝ} {M : ℝ → ℝ} (hpos : ∀ᶠ (R : ℝ) in l, 0 ≤ R)
    (hM : ∀ᶠ (R : ℝ) in l, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ‖f ((c : ℂ) + ((R : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))‖ ≤ M R)
    (hM0 : Tendsto (fun R ↦ R * M R) l (𝓝 0)) :
    Tendsto (fun R ↦ lowerSemicircleIntegral c R f) l (𝓝 0) := by
  have hb : ∀ᶠ R in l, ‖lowerSemicircleIntegral c R f‖ ≤ Real.pi * (R * M R) := by
    filter_upwards [hpos, hM] with R hR hMR
    simpa [mul_assoc] using norm_lowerSemicircleIntegral_le (c := c) hR hMR
  exact squeeze_zero_norm' hb (by simpa using hM0.const_mul Real.pi)

end JordanAndML

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma differentiableOn_inv_sub_univ_sdiff (p : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - p)⁻¹) (univ \ ({p} : Finset ℂ)) := fun z hz ↦
  ((differentiableAt_id.sub (differentiableAt_const p)).inv
    (sub_ne_zero.mpr (by simpa using hz.2))).differentiableWithinAt

private lemma differentiableOn_inv_sub_compl (p : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - p)⁻¹) ({p}ᶜ : Set ℂ) := fun z hz ↦
  ((differentiableAt_id.sub (differentiableAt_const p)).inv
    (sub_ne_zero.mpr (by simpa using hz))).differentiableWithinAt

private lemma meromorphicAt_inv_sub_singleton (p : ℂ) :
    ∀ s ∈ ({p} : Finset ℂ), MeromorphicAt (fun z : ℂ ↦ (z - p)⁻¹) s := fun s hs ↦ by
  rw [Finset.mem_singleton.mp hs]; fun_prop

private lemma residue_inv_sub_self (p : ℂ) : residue (fun z : ℂ ↦ (z - p)⁻¹) p = 1 := by
  simpa [one_div] using residue_const_div_sub_pow (1 : ℂ) p 0

/-- **Positive witness on the upper half-disc (interior simple pole).** For `c : ℝ` and `0 < R`,
the pole `c + (R / 2) * i` lies in `openUpperHalfDisc c R`, so `(z - (c + (R / 2) * i))⁻¹`
integrates to `2 * π * i`. -/
theorem upperSemicircular_witness_interior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
        upperSemicircleIntegral c R
          (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  set p : ℂ := (c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I
  simpa [residue_inv_sub_self p] using upperSemicircular_contour_residue_theorem hR isOpen_univ
    (subset_univ _) (S := {p}) (fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs]; exact add_half_radius_mul_I_mem_openUpperHalfDisc hR)
    (differentiableOn_inv_sub_univ_sdiff p) (meromorphicAt_inv_sub_singleton p)

/-- **Normalized positive witness on the upper half-disc (interior simple pole)** yielding `1`. -/
theorem upperSemicircular_witness_interior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
          upperSemicircleIntegral c R
            (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹)) = 1 := by
  rw [upperSemicircular_witness_interior_pole c hR, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- **Negative witness on the upper half-disc (exterior simple pole).** For `c : ℝ` and `0 < R`,
the pole `c - (R / 2) * i` lies outside `closedUpperHalfDisc c R`, so `(z - (c - (R / 2) * i))⁻¹`
integrates to `0`. -/
theorem upperSemicircular_witness_exterior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
        upperSemicircleIntegral c R
          (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) = 0 := by
  set q : ℂ := (c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I
  have hsub : closedUpperHalfDisc c R ⊆ ({q}ᶜ : Set ℂ) := fun z hz hzq ↦
    sub_half_radius_mul_I_notMem_closedUpperHalfDisc hR (by rwa [mem_singleton_iff.mp hzq] at hz)
  exact upperSemicircular_contour_integral_eq_zero hR isClosed_singleton.isOpen_compl hsub
    (differentiableOn_inv_sub_compl q)

/-- **Normalized negative witness on the upper half-disc (exterior simple pole)** yielding `0`. -/
theorem upperSemicircular_witness_exterior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
          upperSemicircleIntegral c R
            (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹)) = 0 := by
  rw [upperSemicircular_witness_exterior_pole c hR, mul_zero]

/-- Concrete unit-radius (`c = 0`, `R = 1`) upper interior-pole witness yielding `1`. -/
theorem upperSemicircular_witness_unit_interior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral 0 1 (fun z ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹) +
          upperSemicircleIntegral 0 1 (fun z ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹)) = 1 := by
  have hfun : (fun z : ℂ ↦ (z - ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      fun z : ℂ ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using upperSemicircular_witness_interior_pole_div 0 (R := 1) zero_lt_one

/-- Concrete unit-radius (`c = 0`, `R = 1`) upper exterior-pole witness yielding `0`. -/
theorem upperSemicircular_witness_unit_exterior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral 0 1 (fun z ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹) +
          upperSemicircleIntegral 0 1 (fun z ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹)) = 0 := by
  have hfun : (fun z : ℂ ↦ (z - ((0 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      fun z : ℂ ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using upperSemicircular_witness_exterior_pole_div 0 (R := 1) zero_lt_one

/-- **Positive witness on the lower half-disc (interior simple pole).** For `c : ℝ` and `0 < R`,
the pole `c - (R / 2) * i` lies in `openLowerHalfDisc c R`, so `(z - (c - (R / 2) * i))⁻¹`
integrates to `-(2 * π * i)`. -/
theorem lowerSemicircular_witness_interior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
        lowerSemicircleIntegral c R
          (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
  set q : ℂ := (c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I
  simpa [residue_inv_sub_self q] using lowerSemicircular_contour_residue_theorem hR isOpen_univ
    (subset_univ _) (S := {q}) (fun s hs ↦ by
      rw [Finset.mem_singleton.mp hs]; exact sub_half_radius_mul_I_mem_openLowerHalfDisc hR)
    (differentiableOn_inv_sub_univ_sdiff q) (meromorphicAt_inv_sub_singleton q)

/-- **Normalized positive witness on the lower half-disc (interior simple pole)** yielding `-1`. -/
theorem lowerSemicircular_witness_interior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
          lowerSemicircleIntegral c R
            (fun z ↦ (z - ((c : ℂ) - ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹)) = -1 := by
  rw [lowerSemicircular_witness_interior_pole c hR, mul_neg,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- **Negative witness on the lower half-disc (exterior simple pole).** For `c : ℝ` and `0 < R`,
the pole `c + (R / 2) * i` lies outside `closedLowerHalfDisc c R`, so `(z - (c + (R / 2) * i))⁻¹`
integrates to `0`. -/
theorem lowerSemicircular_witness_exterior_pole (c : ℝ) {R : ℝ} (hR : 0 < R) :
    horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
        lowerSemicircleIntegral c R
          (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) = 0 := by
  set p : ℂ := (c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I
  have hsub : closedLowerHalfDisc c R ⊆ ({p}ᶜ : Set ℂ) := fun z hz hzp ↦
    add_half_radius_mul_I_notMem_closedLowerHalfDisc hR (by rwa [mem_singleton_iff.mp hzp] at hz)
  exact lowerSemicircular_contour_integral_eq_zero hR isClosed_singleton.isOpen_compl hsub
    (differentiableOn_inv_sub_compl p)

/-- **Normalized negative witness on the lower half-disc (exterior simple pole)** yielding `0`. -/
theorem lowerSemicircular_witness_exterior_pole_div (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral c R (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹) +
          lowerSemicircleIntegral c R
            (fun z ↦ (z - ((c : ℂ) + ((R / 2 : ℝ) : ℂ) * Complex.I))⁻¹)) = 0 := by
  rw [lowerSemicircular_witness_exterior_pole c hR, mul_zero]

/-- Concrete unit-radius (`c = 0`, `R = 1`) lower interior-pole witness yielding `-1`. -/
theorem lowerSemicircular_witness_unit_interior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral 0 1 (fun z ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹) +
          lowerSemicircleIntegral 0 1 (fun z ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹)) = -1 := by
  have hfun : (fun z : ℂ ↦ (z - ((0 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      fun z : ℂ ↦ (z + (1 / 2 : ℂ) * Complex.I)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using lowerSemicircular_witness_interior_pole_div 0 (R := 1) zero_lt_one

/-- Concrete unit-radius (`c = 0`, `R = 1`) lower exterior-pole witness yielding `0`. -/
theorem lowerSemicircular_witness_unit_exterior :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (horizSegmentIntegral 0 1 (fun z ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹) +
          lowerSemicircleIntegral 0 1 (fun z ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹)) = 0 := by
  have hfun : (fun z : ℂ ↦ (z - ((0 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))⁻¹) =
      fun z : ℂ ↦ (z - (1 / 2 : ℂ) * Complex.I)⁻¹ := funext fun z ↦ by congr 1; push_cast; ring
  simpa [hfun] using lowerSemicircular_witness_exterior_pole_div 0 (R := 1) zero_lt_one

/-- **Jordan decay witness (`a = 1`).** On the upper semicircle around `(c : ℂ)`, the integral of
`exp (i * z) * (z - c)⁻¹` tends to `0` as `R → ∞`, with `M R = 1 / R → 0` (even though `R * M R = 1`
prevents naive `ML` vanishing). -/
theorem upperSemicircleIntegral_exp_div_tendsto_zero (c : ℝ) :
    Tendsto (fun R ↦ upperSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * z) * (z - (c : ℂ))⁻¹)) atTop (𝓝 0) := by
  have hfun : (fun z : ℂ ↦ Complex.exp (Complex.I * z) * (z - (c : ℂ))⁻¹) =
      fun z : ℂ ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * (z - (c : ℂ))⁻¹ := by
    funext z; simp
  rw [hfun]
  refine tendsto_upperSemicircleIntegral_exp_mul_nhds_zero (M := fun R ↦ 1 / R) zero_lt_one ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hR
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR θ _
    rw [add_sub_cancel_left, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
  · simpa [one_div] using tendsto_inv_atTop_zero

/-- **Lower Jordan decay witness (`a = -1`).** On the lower semicircle around `(c : ℂ)`, the
integral of `exp (-i * z) * (z - c)⁻¹` tends to `0` as `R → ∞`. -/
theorem lowerSemicircleIntegral_exp_div_tendsto_zero (c : ℝ) :
    Tendsto (fun R ↦ lowerSemicircleIntegral c R
      (fun z ↦ Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * z) * (z - (c : ℂ))⁻¹)) atTop (𝓝 0) := by
  refine tendsto_lowerSemicircleIntegral_exp_mul_nhds_zero (M := fun R ↦ 1 / R)
    (by norm_num) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hR
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR θ _
    have hexp : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
      simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-θ)
    rw [add_sub_cancel_left, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, hexp, mul_one, one_div]
  · simpa [one_div] using tendsto_inv_atTop_zero

/-- **Negative separation witness (oscillatory factor is essential).** Without `exp (i * z)`, the
upper semicircle integral of `(z - c)⁻¹` equals `π * i ≠ 0` for every `R > 0`. -/
theorem upperSemicircleIntegral_inv_sub_eq_pi_mul_I (c : ℝ) {R : ℝ} (hR : 0 < R) :
    upperSemicircleIntegral c R (fun z ↦ (z - (c : ℂ))⁻¹) = (Real.pi : ℂ) * Complex.I := by
  rw [upperSemicircleIntegral_apply]
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
      ((c : ℂ) + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (c : ℂ))⁻¹ *
        ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ _ in (0 : ℝ)..Real.pi, Complex.I := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [add_sub_cancel_left]
    calc ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
          ((R : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
        = ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
            ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I := by ring
      _ = Complex.I := by rw [inv_mul_cancel₀ (mul_ne_zero hR0 hexp0), one_mul]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul]

end Witnesses
end TauCeti.Contour
end
end
