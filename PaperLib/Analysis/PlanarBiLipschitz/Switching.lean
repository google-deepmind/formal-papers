module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Simultaneous Point Switching in Disjoint Planar Segment Thickenings

This module develops open segment thickenings (`B([x, y], r)`), the radial disk twist homeomorphism
on `ℂ`, and single-pair and simultaneous point-switching bi-Lipschitz homeomorphisms in pairwise
disjoint open segment thickenings on `ℝ²` under standard Lean axioms.

## Main declarations

- `Metric.segmentThickening`: open `r`-tubular neighborhood of `segment ℝ x y`, with openness,
  symmetry, endpoint membership, convexity, and `Metric.thickening` bridge lemmas.
- `Complex.diskTwistAngle`, `Complex.diskTwist`, `Complex.diskTwistInv`,
  `Complex.diskTwistHomeomorph`, `Complex.symmBiLipschitzWith_diskTwist`: piecewise-linear radial
  angle profile and explicit `(1 + π (s + 1))`-bi-Lipschitz disk twist homeomorphism on `ℂ`.
- `Metric.exists_singlePairSwitch`: single-pair point-switching `(4 ‖y - x‖² / r²)`-bi-Lipschitz
  homeomorphism supported inside `Metric.segmentThickening x y r`.
- `Metric.exists_homeomorph_glue_disjoint_isOpen`, `Metric.exists_simultaneousSwitch_family`,
  `Metric.exists_simultaneousSwitch`, `Metric.exists_simultaneousSwitch_sSup`: simultaneous
  point-switching bi-Lipschitz homeomorphisms in pairwise disjoint open segment thickenings.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Open Segment Thickenings -/

namespace Metric

section SegmentThickening

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open `r`-tubular neighborhood `B([x, y], r)` of the closed line segment `segment ℝ x y`,
consisting of all points at distance strictly less than `r` from some point of `segment ℝ x y`. -/
def segmentThickening (x y : E) (r : ℝ) : Set E :=
  {z : E | ∃ p ∈ segment ℝ x y, dist z p < r}

/-- Definitional unfolding of `Metric.segmentThickening`. -/
theorem segmentThickening_def (x y : E) (r : ℝ) :
    segmentThickening x y r = {z : E | ∃ p ∈ segment ℝ x y, dist z p < r} :=
  rfl

/-- Membership characterization for `Metric.segmentThickening`. -/
@[simp, grind =]
theorem mem_segmentThickening_iff {x y z : E} {r : ℝ} :
    z ∈ segmentThickening x y r ↔ ∃ p ∈ segment ℝ x y, dist z p < r :=
  Iff.rfl

/-- `Metric.segmentThickening x y r` is the union of open `r`-balls over `segment ℝ x y`. -/
theorem segmentThickening_eq_biUnion (x y : E) (r : ℝ) :
    segmentThickening x y r = ⋃ p ∈ segment ℝ x y, ball p r := by
  ext z
  simp

/-- `Metric.segmentThickening x y r` agrees with `Metric.thickening r (segment ℝ x y)`. -/
theorem segmentThickening_eq_thickening (x y : E) (r : ℝ) :
    segmentThickening x y r = thickening r (segment ℝ x y) := by
  ext z
  simp [mem_thickening_iff]

/-- Every open segment thickening is an open set. -/
theorem isOpen_segmentThickening {x y : E} {r : ℝ} : IsOpen (segmentThickening x y r) := by
  rw [segmentThickening_eq_biUnion]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- Symmetry of `Metric.segmentThickening` in the endpoints `x` and `y`. -/
theorem segmentThickening_comm (x y : E) (r : ℝ) :
    segmentThickening x y r = segmentThickening y x r := by
  simp only [segmentThickening_def, segment_symm]

/-- For `0 < r`, the closed segment `segment ℝ x y` is contained in `segmentThickening x y r`. -/
theorem segment_subset_segmentThickening {x y : E} {r : ℝ} (hr : 0 < r) :
    segment ℝ x y ⊆ segmentThickening x y r :=
  fun z hz ↦ ⟨z, hz, by simpa using hr⟩

/-- For `0 < r`, the left endpoint `x` belongs to `segmentThickening x y r`. -/
theorem left_mem_segmentThickening {x y : E} {r : ℝ} (hr : 0 < r) :
    x ∈ segmentThickening x y r :=
  segment_subset_segmentThickening hr (left_mem_segment ℝ x y)

/-- For `0 < r`, the right endpoint `y` belongs to `segmentThickening x y r`. -/
theorem right_mem_segmentThickening {x y : E} {r : ℝ} (hr : 0 < r) :
    y ∈ segmentThickening x y r :=
  segment_subset_segmentThickening hr (right_mem_segment ℝ x y)

/-- Degenerate segment thickening at a single point `x` equals the open ball `ball x r`. -/
@[simp]
theorem segmentThickening_self (x : E) (r : ℝ) : segmentThickening x x r = ball x r := by
  ext z
  simp [segment_same]

/-- For `r ≤ 0`, `segmentThickening x y r` is empty. -/
theorem segmentThickening_of_nonpos {x y : E} {r : ℝ} (hr : r ≤ 0) :
    segmentThickening x y r = ∅ := by
  rw [segmentThickening_eq_thickening, thickening_of_nonpos hr]

/-- Open segment thickenings in real seminormed spaces are convex. -/
theorem convex_segmentThickening (x y : E) (r : ℝ) : Convex ℝ (segmentThickening x y r) := by
  intro z₁ ⟨p₁, hp₁, hd₁⟩ z₂ ⟨p₂, hp₂, hd₂⟩ a b ha hb hab
  refine ⟨a • p₁ + b • p₂, convex_segment x y hp₁ hp₂ ha hb hab, ?_⟩
  rw [dist_eq_norm] at hd₁ hd₂ ⊢
  have hsub : (a • z₁ + b • z₂) - (a • p₁ + b • p₂) = a • (z₁ - p₁) + b • (z₂ - p₂) := by module
  rw [hsub]
  calc ‖a • (z₁ - p₁) + b • (z₂ - p₂)‖
      ≤ ‖a • (z₁ - p₁)‖ + ‖b • (z₂ - p₂)‖ := norm_add_le _ _
    _ = a * ‖z₁ - p₁‖ + b * ‖z₂ - p₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hd₂
        · have h1 : a * ‖z₁ - p₁‖ < a * r := mul_lt_mul_of_pos_left hd₁ ha_pos
          have h2 : b * ‖z₂ - p₂‖ ≤ b * r := mul_le_mul_of_nonneg_left hd₂.le hb
          have hab_r : a * r + b * r = r := by linear_combination r * hab
          linarith

/-- Every point of `segmentThickening x y r` lies within distance `‖y - x‖ + r` of `x`. -/
theorem segmentThickening_subset_ball_left (x y : E) (r : ℝ) :
    segmentThickening x y r ⊆ ball x (‖y - x‖ + r) := by
  rintro z ⟨p, hp, hzp⟩
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have hpx : ‖((1 - t) • x + t • y) - x‖ ≤ ‖y - x‖ := by
    have hsub : ((1 - t) • x + t • y) - x = t • (y - x) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hzp
  calc ‖z - x‖
      ≤ ‖z - ((1 - t) • x + t • y)‖ + ‖((1 - t) • x + t • y) - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < r + ‖y - x‖ := add_lt_add_of_lt_of_le hzp hpx
    _ = ‖y - x‖ + r := add_comm _ _

end SegmentThickening

/-- Upgrades a left-invertible `L`-Lipschitz map with `L`-Lipschitz left inverse to
`SymmBiLipschitzWith L`. -/
private lemma symmBiLipschitzWith_of_leftInverse {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {L : ℝ} (hL : 0 < L) {f : E → F} {g : F → E}
    (hleft : LeftInverse g f) (hf : ∀ x y : E, ‖f x - f y‖ ≤ L * ‖x - y‖)
    (hg : ∀ u v : F, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    SymmBiLipschitzWith L f := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL, fun x y ↦ ⟨(inv_mul_le_iff₀ hL).mpr ?_, hf x y⟩⟩
  simpa only [hleft x, hleft y] using hg (f x) (f y)

end Metric

/-! ### Radial Disk Twist Homeomorphism on `ℂ` -/

namespace Complex

/-- Piecewise-linear radial angle profile `θ_s(ρ)` for the disk twist homeomorphism:
equals `π` on `(-∞, s / (s + 1)]`, `π (s + 1) (1 - ρ)` on `(s / (s + 1), 1)`, and `0` on
`[1, ∞)`. -/
noncomputable def diskTwistAngle (s ρ : ℝ) : ℝ :=
  if ρ ≤ s / (s + 1) then Real.pi
  else if ρ < 1 then Real.pi * (s + 1) * (1 - ρ)
  else 0

/-- Definitional unfolding of `Complex.diskTwistAngle`. -/
theorem diskTwistAngle_def (s ρ : ℝ) :
    diskTwistAngle s ρ =
      if ρ ≤ s / (s + 1) then Real.pi
      else if ρ < 1 then Real.pi * (s + 1) * (1 - ρ)
      else 0 :=
  rfl

/-- On `ρ ≤ s / (s + 1)`, `diskTwistAngle s ρ` evaluates to `π`. -/
theorem diskTwistAngle_of_le {s ρ : ℝ} (hρ : ρ ≤ s / (s + 1)) :
    diskTwistAngle s ρ = Real.pi := by
  simp [diskTwistAngle, hρ]

/-- On `s / (s + 1) < ρ < 1`, `diskTwistAngle s ρ` evaluates to `π * (s + 1) * (1 - ρ)`. -/
theorem diskTwistAngle_of_lt_of_lt {s ρ : ℝ} (ha : s / (s + 1) < ρ) (h1 : ρ < 1) :
    diskTwistAngle s ρ = Real.pi * (s + 1) * (1 - ρ) := by
  simp [diskTwistAngle, not_le.mpr ha, h1]

/-- For `0 ≤ s` and `1 ≤ ρ`, `diskTwistAngle s ρ` vanishes. -/
theorem diskTwistAngle_of_one_le {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 1 ≤ ρ) :
    diskTwistAngle s ρ = 0 := by
  have ha : s / (s + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  simp [diskTwistAngle, not_le.mpr (ha.trans_le hρ), not_lt.mpr hρ]

/-- Clamped representation of `diskTwistAngle` for `0 ≤ s`. -/
private lemma diskTwistAngle_eq_min_max {s : ℝ} (hs : 0 ≤ s) (ρ : ℝ) :
    diskTwistAngle s ρ = min Real.pi (max 0 (Real.pi * (s + 1) * (1 - ρ))) := by
  have hs1 : 0 < s + 1 := by linarith
  have hpi_s : 0 < Real.pi * (s + 1) := mul_pos Real.pi_pos hs1
  have hsum : s / (s + 1) + 1 / (s + 1) = 1 := by field_simp
  by_cases hle : ρ ≤ s / (s + 1)
  · rw [diskTwistAngle_of_le hle]
    have hge_pi : Real.pi ≤ Real.pi * (s + 1) * (1 - ρ) := by
      calc Real.pi = Real.pi * (s + 1) * (1 / (s + 1)) := by field_simp
        _ ≤ Real.pi * (s + 1) * (1 - ρ) := mul_le_mul_of_nonneg_left (by linarith) hpi_s.le
    rw [max_eq_right (Real.pi_pos.le.trans hge_pi), min_eq_left hge_pi]
  · push Not at hle
    by_cases hlt1 : ρ < 1
    · rw [diskTwistAngle_of_lt_of_lt hle hlt1]
      have hpos : 0 < Real.pi * (s + 1) * (1 - ρ) := mul_pos hpi_s (sub_pos.mpr hlt1)
      have hlt_pi : Real.pi * (s + 1) * (1 - ρ) < Real.pi := by
        calc Real.pi * (s + 1) * (1 - ρ)
            < Real.pi * (s + 1) * (1 / (s + 1)) := mul_lt_mul_of_pos_left (by linarith) hpi_s
          _ = Real.pi := by field_simp
      rw [max_eq_right hpos.le, min_eq_right hlt_pi.le]
    · push Not at hlt1
      rw [diskTwistAngle_of_one_le hs hlt1]
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hpi_s.le (sub_nonpos.mpr hlt1)),
        min_eq_right Real.pi_pos.le]

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> cases le_max_iff.mp (le_rfl : max 0 a ≤ max 0 a) <;>
    cases le_max_iff.mp (le_rfl : max 0 b ≤ max 0 b) <;>
    linarith [le_max_left 0 a, le_max_right 0 a, le_max_left 0 b, le_max_right 0 b,
      le_abs_self (a - b), neg_le_abs (a - b)]

private lemma abs_min_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  constructor <;> cases min_le_iff.mp (le_rfl : min c a ≤ min c a) <;>
    cases min_le_iff.mp (le_rfl : min c b ≤ min c b) <;>
    linarith [min_le_left c a, min_le_right c a, min_le_left c b, min_le_right c b,
      le_abs_self (a - b), neg_le_abs (a - b)]

/-- For `0 ≤ s`, `diskTwistAngle s` is `(π * (s + 1))`-Lipschitz on `ℝ`
(`lem:pbl-sw-disk-twist`). -/
theorem abs_diskTwistAngle_sub_le {s : ℝ} (hs : 0 ≤ s) (ρ₁ ρ₂ : ℝ) :
    |diskTwistAngle s ρ₁ - diskTwistAngle s ρ₂| ≤ Real.pi * (s + 1) * |ρ₁ - ρ₂| := by
  rw [diskTwistAngle_eq_min_max hs ρ₁, diskTwistAngle_eq_min_max hs ρ₂]
  have hpi_s : 0 ≤ Real.pi * (s + 1) := mul_nonneg Real.pi_pos.le (by linarith)
  calc |min Real.pi (max 0 (Real.pi * (s + 1) * (1 - ρ₁))) -
          min Real.pi (max 0 (Real.pi * (s + 1) * (1 - ρ₂)))|
      ≤ |max 0 (Real.pi * (s + 1) * (1 - ρ₁)) - max 0 (Real.pi * (s + 1) * (1 - ρ₂))| :=
        abs_min_sub_le _ _ _
    _ ≤ |Real.pi * (s + 1) * (1 - ρ₁) - Real.pi * (s + 1) * (1 - ρ₂)| :=
        abs_max_zero_sub_le _ _
    _ = |-(Real.pi * (s + 1) * (ρ₁ - ρ₂))| := by congr 1; ring
    _ = Real.pi * (s + 1) * |ρ₁ - ρ₂| := by rw [abs_neg, abs_mul, abs_of_nonneg hpi_s]

/-- Radial disk twist map `R_s(z) = z * exp (i * θ_s(‖z‖))` on `ℂ` (`lem:pbl-sw-disk-twist`). -/
noncomputable def diskTwist (s : ℝ) (z : ℂ) : ℂ :=
  z * exp (I * diskTwistAngle s ‖z‖)

/-- Definitional unfolding of `Complex.diskTwist`. -/
theorem diskTwist_def (s : ℝ) (z : ℂ) :
    diskTwist s z = z * exp (I * diskTwistAngle s ‖z‖) :=
  rfl

/-- Explicit inverse radial disk twist map `R_s⁻¹(z) = z * exp (-i * θ_s(‖z‖))` on `ℂ`. -/
noncomputable def diskTwistInv (s : ℝ) (z : ℂ) : ℂ :=
  z * exp (-(I * diskTwistAngle s ‖z‖))

/-- Definitional unfolding of `Complex.diskTwistInv`. -/
theorem diskTwistInv_def (s : ℝ) (z : ℂ) :
    diskTwistInv s z = z * exp (-(I * diskTwistAngle s ‖z‖)) :=
  rfl

/-- `diskTwist s` preserves the complex modulus `‖z‖`. -/
@[simp]
theorem norm_diskTwist (s : ℝ) (z : ℂ) : ‖diskTwist s z‖ = ‖z‖ := by
  rw [diskTwist_def, norm_mul, norm_exp_I_mul_ofReal, mul_one]

/-- `diskTwistInv s` preserves the complex modulus `‖z‖`. -/
@[simp]
theorem norm_diskTwistInv (s : ℝ) (z : ℂ) : ‖diskTwistInv s z‖ = ‖z‖ := by
  have hneg : -(I * (diskTwistAngle s ‖z‖ : ℂ)) = I * ((-diskTwistAngle s ‖z‖ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [diskTwistInv_def, hneg, norm_mul, norm_exp_I_mul_ofReal, mul_one]

/-- `diskTwistInv s` is a left inverse to `diskTwist s`. -/
@[simp]
theorem diskTwistInv_diskTwist (s : ℝ) (z : ℂ) : diskTwistInv s (diskTwist s z) = z := by
  rw [diskTwistInv_def, norm_diskTwist, diskTwist_def, mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, mul_one]

/-- `diskTwistInv s` is a right inverse to `diskTwist s`. -/
@[simp]
theorem diskTwist_diskTwistInv (s : ℝ) (z : ℂ) : diskTwist s (diskTwistInv s z) = z := by
  rw [diskTwist_def, norm_diskTwistInv, diskTwistInv_def, mul_assoc, ← exp_add, neg_add_cancel,
    exp_zero, mul_one]

/-- For `0 ≤ s`, `diskTwist s` fixes every `z : ℂ` with `1 ≤ ‖z‖`. -/
theorem diskTwist_of_one_le_norm {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    diskTwist s z = z := by
  rw [diskTwist_def, diskTwistAngle_of_one_le hs hz, ofReal_zero, mul_zero, exp_zero, mul_one]

/-- For `0 ≤ s`, `diskTwistInv s` fixes every `z : ℂ` with `1 ≤ ‖z‖`. -/
theorem diskTwistInv_of_one_le_norm {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    diskTwistInv s z = z := by
  rw [diskTwistInv_def, diskTwistAngle_of_one_le hs hz, ofReal_zero, mul_zero, neg_zero, exp_zero,
    mul_one]

/-- On `‖z‖ ≤ s / (s + 1)`, `diskTwist s` acts as antipodal negation `z ↦ -z`. -/
theorem diskTwist_of_norm_le {s : ℝ} {z : ℂ} (hz : ‖z‖ ≤ s / (s + 1)) :
    diskTwist s z = -z := by
  rw [diskTwist_def, diskTwistAngle_of_le hz, mul_comm I, exp_pi_mul_I, mul_neg_one]

/-- For `0 ≤ s`, `diskTwist s` maps `-(s / (s + 1))` to `s / (s + 1)`. -/
theorem diskTwist_neg_div {s : ℝ} (hs : 0 ≤ s) :
    diskTwist s (-(s / (s + 1) : ℝ)) = (s / (s + 1) : ℝ) := by
  have hdiv_nonneg : 0 ≤ s / (s + 1) := div_nonneg hs (by linarith)
  have hnorm : ‖(-(s / (s + 1) : ℝ) : ℂ)‖ ≤ s / (s + 1) := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]
  rw [diskTwist_of_norm_le hnorm, neg_neg]

/-- For `0 ≤ s`, `diskTwist s` maps `s / (s + 1)` to `-(s / (s + 1))`. -/
theorem diskTwist_div {s : ℝ} (hs : 0 ≤ s) :
    diskTwist s (s / (s + 1) : ℝ) = -(s / (s + 1) : ℝ) := by
  have hdiv_nonneg : 0 ≤ s / (s + 1) := div_nonneg hs (by linarith)
  have hnorm : ‖((s / (s + 1) : ℝ) : ℂ)‖ ≤ s / (s + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]
  rw [diskTwist_of_norm_le hnorm]

private lemma norm_exp_I_sub_le (α β : ℝ) :
    ‖exp (I * (α : ℂ)) - exp (I * (β : ℂ))‖ ≤ |α - β| := by
  have hsum : I * (β : ℂ) + I * ((α - β : ℝ) : ℂ) = I * (α : ℂ) := by push_cast; ring
  have hfac : exp (I * (α : ℂ)) - exp (I * (β : ℂ)) =
      exp (I * (β : ℂ)) * (exp (I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add, hsum]
  rw [hfac, norm_mul, norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)

/-- Shared Lipschitz estimate for radial phase twists `z ↦ z * exp (I * φ ‖z‖)` vanishing on
`[1, ∞)`. -/
private lemma norm_radialPhase_sub_le (φ : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hφ_one : ∀ ρ : ℝ, 1 ≤ ρ → φ ρ = 0)
    (hφ_lip : ∀ ρ₁ ρ₂ : ℝ, |φ ρ₁ - φ ρ₂| ≤ K * |ρ₁ - ρ₂|) (z w : ℂ) :
    ‖z * exp (I * (φ ‖z‖ : ℂ)) - w * exp (I * (φ ‖w‖ : ℂ))‖ ≤ (1 + K) * ‖z - w‖ := by
  have haux : ∀ u v : ℂ, ‖v‖ ≤ ‖u‖ →
      ‖u * exp (I * (φ ‖u‖ : ℂ)) - v * exp (I * (φ ‖v‖ : ℂ))‖ ≤ (1 + K) * ‖u - v‖ := by
    intro u v huv
    by_cases hv1 : 1 ≤ ‖v‖
    · rw [hφ_one ‖u‖ (hv1.trans huv), hφ_one ‖v‖ hv1]
      simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    · push Not at hv1
      have hdecomp : u * exp (I * (φ ‖u‖ : ℂ)) - v * exp (I * (φ ‖v‖ : ℂ)) =
          (u - v) * exp (I * (φ ‖u‖ : ℂ)) +
            v * (exp (I * (φ ‖u‖ : ℂ)) - exp (I * (φ ‖v‖ : ℂ))) := by ring
      rw [hdecomp]
      calc ‖(u - v) * exp (I * (φ ‖u‖ : ℂ)) +
              v * (exp (I * (φ ‖u‖ : ℂ)) - exp (I * (φ ‖v‖ : ℂ)))‖
          ≤ ‖u - v‖ * ‖exp (I * (φ ‖u‖ : ℂ))‖ +
              ‖v‖ * ‖exp (I * (φ ‖u‖ : ℂ)) - exp (I * (φ ‖v‖ : ℂ))‖ := by
              simpa [norm_mul] using norm_add_le ((u - v) * exp (I * (φ ‖u‖ : ℂ)))
                (v * (exp (I * (φ ‖u‖ : ℂ)) - exp (I * (φ ‖v‖ : ℂ))))
        _ ≤ ‖u - v‖ + 1 * |φ ‖u‖ - φ ‖v‖| := by
              rw [norm_exp_I_mul_ofReal, mul_one]
              exact add_le_add le_rfl
                (mul_le_mul hv1.le (norm_exp_I_sub_le _ _) (norm_nonneg _) zero_le_one)
        _ ≤ ‖u - v‖ + 1 * (K * ‖u - v‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left
              ((hφ_lip ‖u‖ ‖v‖).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) hK))
              zero_le_one)
        _ = (1 + K) * ‖u - v‖ := by ring
  rcases le_total ‖w‖ ‖z‖ with hwz | hzw
  · exact haux z w hwz
  · rw [norm_sub_rev (z * _), norm_sub_rev z w]
    exact haux w z hzw

/-- For `0 ≤ s`, `diskTwist s` is `(1 + π * (s + 1))`-Lipschitz on `ℂ` (`lem:pbl-sw-disk-twist`). -/
theorem norm_diskTwist_sub_le {s : ℝ} (hs : 0 ≤ s) (z w : ℂ) :
    ‖diskTwist s z - diskTwist s w‖ ≤ (1 + Real.pi * (s + 1)) * ‖z - w‖ :=
  norm_radialPhase_sub_le (diskTwistAngle s) (mul_nonneg Real.pi_pos.le (by linarith))
    (fun _ hρ ↦ diskTwistAngle_of_one_le hs hρ) (abs_diskTwistAngle_sub_le hs) z w

/-- For `0 ≤ s`, `diskTwistInv s` is `(1 + π * (s + 1))`-Lipschitz on `ℂ`
(`lem:pbl-sw-disk-twist`). -/
theorem norm_diskTwistInv_sub_le {s : ℝ} (hs : 0 ≤ s) (z w : ℂ) :
    ‖diskTwistInv s z - diskTwistInv s w‖ ≤ (1 + Real.pi * (s + 1)) * ‖z - w‖ := by
  have hrew : ∀ u : ℂ, diskTwistInv s u = u * exp (I * ((-diskTwistAngle s ‖u‖ : ℝ) : ℂ)) := by
    intro u
    rw [diskTwistInv_def]
    congr 2
    push_cast
    ring
  rw [hrew z, hrew w]
  refine norm_radialPhase_sub_le (fun ρ ↦ -diskTwistAngle s ρ)
    (mul_nonneg Real.pi_pos.le (by linarith))
    (fun ρ hρ ↦ by simp [diskTwistAngle_of_one_le hs hρ]) (fun ρ₁ ρ₂ ↦ ?_) z w
  have heq : -diskTwistAngle s ρ₁ - -diskTwistAngle s ρ₂ =
      -(diskTwistAngle s ρ₁ - diskTwistAngle s ρ₂) := by ring
  rw [heq, abs_neg]
  exact abs_diskTwistAngle_sub_le hs ρ₁ ρ₂

/-- For `0 ≤ s`, `diskTwist s` is globally symmetrically `(1 + π * (s + 1))`-bi-Lipschitz on `ℂ`
(`lem:pbl-sw-disk-twist`). -/
theorem symmBiLipschitzWith_diskTwist {s : ℝ} (hs : 0 ≤ s) :
    Metric.SymmBiLipschitzWith (1 + Real.pi * (s + 1)) (diskTwist s) :=
  have hpos : 0 ≤ Real.pi * (s + 1) := mul_nonneg Real.pi_pos.le (by linarith)
  Metric.symmBiLipschitzWith_of_leftInverse (by linarith) (diskTwistInv_diskTwist s)
    (norm_diskTwist_sub_le hs) (norm_diskTwistInv_sub_le hs)

/-- For `0 ≤ s`, `diskTwistInv s` is globally symmetrically `(1 + π * (s + 1))`-bi-Lipschitz on
`ℂ`. -/
theorem symmBiLipschitzWith_diskTwistInv {s : ℝ} (hs : 0 ≤ s) :
    Metric.SymmBiLipschitzWith (1 + Real.pi * (s + 1)) (diskTwistInv s) :=
  Metric.symmBiLipschitzWith_of_leftInverse (symmBiLipschitzWith_diskTwist hs).pos
    (diskTwist_diskTwistInv s) (norm_diskTwistInv_sub_le hs) (norm_diskTwist_sub_le hs)

/-- Explicit radial disk twist homeomorphism `ℂ ≃ₜ ℂ` with forward map `diskTwist s` and inverse
`diskTwistInv s` (`lem:pbl-sw-disk-twist`). -/
noncomputable def diskTwistHomeomorph (s : ℝ) (hs : 0 ≤ s) : ℂ ≃ₜ ℂ where
  toFun := diskTwist s
  invFun := diskTwistInv s
  left_inv := diskTwistInv_diskTwist s
  right_inv := diskTwist_diskTwistInv s
  continuous_toFun := (symmBiLipschitzWith_diskTwist hs).continuous
  continuous_invFun := (symmBiLipschitzWith_diskTwistInv hs).continuous

/-- Forward application of `Complex.diskTwistHomeomorph`. -/
@[simp]
theorem diskTwistHomeomorph_apply (s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    diskTwistHomeomorph s hs z = diskTwist s z :=
  rfl

/-- Inverse application of `Complex.diskTwistHomeomorph`. -/
@[simp]
theorem diskTwistHomeomorph_symm_apply (s : ℝ) (hs : 0 ≤ s) (z : ℂ) :
    (diskTwistHomeomorph s hs).symm z = diskTwistInv s z :=
  rfl

end Complex

/-! ### Single-Pair and Simultaneous Point Switching in Segment Thickenings -/

namespace Metric

section SinglePairSwitching

private noncomputable def ellipseCompress (s : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re / (s + 1), z.im⟩

private noncomputable def ellipseStretch (s : ℝ) (z : ℂ) : ℂ :=
  ⟨(s + 1) * z.re, z.im⟩

private lemma ellipseCompress_stretch {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ellipseCompress s (ellipseStretch s z) = z := by
  have hs1 : s + 1 ≠ 0 := by linarith
  apply Complex.ext <;> simp [ellipseCompress, ellipseStretch, hs1]

private lemma ellipseStretch_compress {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ellipseStretch s (ellipseCompress s z) = z := by
  have hs1 : s + 1 ≠ 0 := by linarith
  apply Complex.ext <;> simp [ellipseCompress, ellipseStretch, mul_div_cancel₀ _ hs1]

private lemma norm_ellipseCompress_sub_le {s : ℝ} (hs : 0 ≤ s) (z w : ℂ) :
    ‖ellipseCompress s z - ellipseCompress s w‖ ≤ ‖z - w‖ := by
  have hs1 : 1 ≤ s + 1 := by linarith
  have hsq : ‖ellipseCompress s z - ellipseCompress s w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [ellipseCompress, Complex.sub_re, Complex.sub_im]
    have hdiv : (z.re / (s + 1) - w.re / (s + 1)) ^ 2 ≤ (z.re - w.re) ^ 2 := by
      rw [← sub_div, div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ hs1)
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_ellipseStretch_sub_le {s : ℝ} (hs : 0 ≤ s) (z w : ℂ) :
    ‖ellipseStretch s z - ellipseStretch s w‖ ≤ (s + 1) * ‖z - w‖ := by
  have hs1 : 1 ≤ s + 1 := by linarith
  have hsq : ‖ellipseStretch s z - ellipseStretch s w‖ ^ 2 ≤ ((s + 1) * ‖z - w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [ellipseStretch, Complex.sub_re, Complex.sub_im]
    have h1 : 1 ≤ (s + 1) ^ 2 := one_le_pow₀ hs1
    nlinarith [sq_nonneg (z.im - w.im)]
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def ellipseTwist (s : ℝ) (z : ℂ) : ℂ :=
  ellipseStretch s (Complex.diskTwist s (ellipseCompress s z))

private noncomputable def ellipseTwistInv (s : ℝ) (z : ℂ) : ℂ :=
  ellipseStretch s (Complex.diskTwistInv s (ellipseCompress s z))

private lemma ellipseTwist_left_inv {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ellipseTwistInv s (ellipseTwist s z) = z := by
  simp [ellipseTwist, ellipseTwistInv, ellipseCompress_stretch hs, ellipseStretch_compress hs]

private lemma ellipseTwist_right_inv {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    ellipseTwist s (ellipseTwistInv s z) = z := by
  simp [ellipseTwist, ellipseTwistInv, ellipseCompress_stretch hs, ellipseStretch_compress hs]

private lemma ellipseTwist_neg_self {s : ℝ} (hs : 0 ≤ s) :
    ellipseTwist s (-(s : ℂ)) = (s : ℂ) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hcomp : ellipseCompress s (-(s : ℂ)) = -(s / (s + 1) : ℝ) := by
    apply Complex.ext
    · simp only [ellipseCompress, Complex.neg_re, Complex.ofReal_re, neg_div]
    · simp only [ellipseCompress, Complex.neg_im, Complex.ofReal_im, neg_zero]
  rw [ellipseTwist, hcomp, Complex.diskTwist_neg_div hs]
  apply Complex.ext
  · change (s + 1) * (((s / (s + 1) : ℝ) : ℂ)).re = s
    rw [Complex.ofReal_re, mul_div_cancel₀ _ hs1]
  · rfl

private lemma ellipseTwist_self {s : ℝ} (hs : 0 ≤ s) :
    ellipseTwist s (s : ℂ) = -(s : ℂ) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hcomp : ellipseCompress s (s : ℂ) = (s / (s + 1) : ℝ) := by
    apply Complex.ext
    · simp only [ellipseCompress, Complex.ofReal_re]
    · simp only [ellipseCompress, Complex.ofReal_im]
  rw [ellipseTwist, hcomp, Complex.diskTwist_div hs]
  apply Complex.ext
  · change (s + 1) * (-(s / (s + 1) : ℝ) : ℂ).re = -s
    rw [Complex.neg_re, Complex.ofReal_re]
    field_simp [hs1]
  · simp only [ellipseStretch, Complex.neg_im, Complex.ofReal_im, neg_zero]

private lemma norm_ellipseConj_sub_le {s : ℝ} (hs : 1 ≤ s) {F : ℂ → ℂ}
    (hF : ∀ z w : ℂ, ‖F z - F w‖ ≤ (1 + Real.pi * (s + 1)) * ‖z - w‖) (z w : ℂ) :
    ‖ellipseStretch s (F (ellipseCompress s z)) - ellipseStretch s (F (ellipseCompress s w))‖ ≤
      16 * s ^ 2 * ‖z - w‖ := by
  have hs0 : 0 ≤ s := by linarith
  have hconst : (s + 1) * (1 + Real.pi * (s + 1)) ≤ 16 * s ^ 2 := by
    have hstep1 : (s + 1) * (1 + Real.pi * (s + 1)) ≤ (2 * s) * (s + Real.pi * (2 * s)) :=
      mul_le_mul (by linarith) (by nlinarith [Real.pi_pos]) (by positivity) (by positivity)
    have hpi : 4 * Real.pi + 2 ≤ 16 := by linarith [Real.pi_lt_d2]
    nlinarith [sq_nonneg s]
  calc ‖ellipseStretch s (F (ellipseCompress s z)) - ellipseStretch s (F (ellipseCompress s w))‖
      ≤ (s + 1) * ‖F (ellipseCompress s z) - F (ellipseCompress s w)‖ :=
        norm_ellipseStretch_sub_le hs0 _ _
    _ ≤ (s + 1) * ((1 + Real.pi * (s + 1)) * ‖ellipseCompress s z - ellipseCompress s w‖) :=
        mul_le_mul_of_nonneg_left (hF _ _) (by linarith)
    _ ≤ (s + 1) * ((1 + Real.pi * (s + 1)) * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_ellipseCompress_sub_le hs0 z w) (by positivity))
          (by linarith)
    _ = (s + 1) * (1 + Real.pi * (s + 1)) * ‖z - w‖ := by ring
    _ ≤ 16 * s ^ 2 * ‖z - w‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg _)

/-- Every point in the open ellipse `{z : ℂ | ‖ellipseCompress s z‖ < 1}` lies within distance `1`
of `segment ℝ (-(s : ℂ)) (s : ℂ)`. -/
private lemma mem_segmentThickening_of_norm_ellipseCompress_lt {s : ℝ} (hs : 1 ≤ s) {z : ℂ}
    (hz : ‖ellipseCompress s z‖ < 1) : z ∈ segmentThickening (-(s : ℂ)) (s : ℂ) 1 := by
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  set u : ℝ := z.re
  set v : ℝ := z.im
  set t : ℝ := u / (s + 1)
  have hsq : t ^ 2 + v ^ 2 < 1 := by
    have h1 : ‖ellipseCompress s z‖ ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hz)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [ellipseCompress, u, v, t, sq] using h1
  have ht_lt : t < 1 := by nlinarith [sq_nonneg v, sq_nonneg (t + 1)]
  have ht_gt : -1 < t := by nlinarith [sq_nonneg v, sq_nonneg (t - 1)]
  have hu_eq : u = (s + 1) * t := (mul_div_cancel₀ u hs1_pos.ne').symm
  set p : ℝ := max (-s) (min s u)
  have hp_lo : -s ≤ p := le_max_left _ _
  have hp_hi : p ≤ s := max_le (by linarith) (min_le_left _ _)
  have hp_seg : (p : ℂ) ∈ segment ℝ (-(s : ℂ)) (s : ℂ) := by
    rw [segment_eq_image]
    let θ : ℝ := (p + s) / (2 * s)
    refine ⟨θ, ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    have hθ : (1 - θ) * (-s) + θ * s = p := by
      simp only [θ]
      field_simp [hs_pos.ne']
      ring
    calc (1 - θ) • (-(s : ℂ)) + θ • (s : ℂ)
        = (((1 - θ) * (-s) + θ * s : ℝ) : ℂ) := by push_cast [Complex.real_smul]; rfl
      _ = (p : ℂ) := by rw [hθ]
  refine ⟨(p : ℂ), hp_seg, ?_⟩
  rw [dist_eq_norm]
  have hdist_sq : ‖z - (p : ℂ)‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (z - (p : ℂ)).re = u - p := by simp [u]
    have him : (z - (p : ℂ)).im = v := by simp [v]
    rw [hre, him]
    by_cases hu_hi : s < u
    · have hp_eq : p = s := by simp [p, min_eq_left hu_hi.le, max_eq_right (by linarith : -s ≤ s)]
      rw [hp_eq]
      have hus_pos : 0 < u - s := sub_pos.mpr hu_hi
      have hus_lt_t : u - s < t := by linarith [hu_eq, mul_pos hs_pos (sub_pos.mpr ht_lt)]
      have hus_sq : (u - s) * (u - s) < t ^ 2 := by
        rw [← sq]
        refine sq_lt_sq.mpr ?_
        rw [abs_of_pos hus_pos, abs_of_pos (hus_pos.trans hus_lt_t)]
        exact hus_lt_t
      linarith [show v * v = v ^ 2 by ring]
    · push Not at hu_hi
      by_cases hu_lo : -s ≤ u
      · rw [show p = u by simp [p, min_eq_right hu_hi, max_eq_right hu_lo]]
        nlinarith [sq_nonneg t]
      · push Not at hu_lo
        rw [show p = -s by simp [p, min_eq_right hu_hi, max_eq_left hu_lo.le]]
        have hus_neg : u - -s < 0 := by linarith
        have hus_gt : t < u - -s := by linarith [hu_eq, mul_pos hs_pos (by linarith : 0 < t + 1)]
        have hus_sq : (u - -s) * (u - -s) < t ^ 2 := by
          rw [← sq]
          refine sq_lt_sq.mpr ?_
          rw [abs_of_neg hus_neg, abs_of_neg (hus_gt.trans hus_neg)]
          linarith
        linarith [show v * v = v ^ 2 by ring]
  nlinarith [norm_nonneg (z - (p : ℂ))]

private lemma ellipseTwist_of_notMem {s : ℝ} (hs : 1 ≤ s) {z : ℂ}
    (hz : z ∉ segmentThickening (-(s : ℂ)) (s : ℂ) 1) :
    ellipseTwist s z = z ∧ ellipseTwistInv s z = z := by
  have hs0 : 0 ≤ s := by linarith
  have hge1 : 1 ≤ ‖ellipseCompress s z‖ := by
    by_contra hlt
    exact hz (mem_segmentThickening_of_norm_ellipseCompress_lt hs (not_le.mp hlt))
  exact ⟨by rw [ellipseTwist, Complex.diskTwist_of_one_le_norm hs0 hge1,
      ellipseStretch_compress hs0],
    by rw [ellipseTwistInv, Complex.diskTwistInv_of_one_le_norm hs0 hge1,
      ellipseStretch_compress hs0]⟩

/-- General set-invariance helper: if an equivalence fixes `Uᶜ` pointwise, then its inverse also
fixes `Uᶜ` pointwise and the forward image of `U` equals `U`. -/
private lemma image_eq_self_of_compl_fixed {α : Type*} (e : α ≃ α) {U : Set α}
    (hfix : ∀ z ∉ U, e z = z) :
    (∀ z ∉ U, e.symm z = z) ∧ e '' U = U := by
  have hsymm : ∀ z ∉ U, e.symm z = z := fun z hz ↦ by
    simpa [hfix z hz] using e.symm_apply_apply z
  refine ⟨hsymm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    by_contra hnot
    have heq : z = e z := by simpa [hsymm (e z) hnot] using (e.symm_apply_apply z).symm
    exact hnot (heq ▸ hz)
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    by_contra hnot
    have heq : w = e.symm w := by simpa [hfix (e.symm w) hnot] using (e.apply_symm_apply w).symm
    exact hnot (heq ▸ hw)

/-- Orthogonal norm identity on `EuclideanSpace ℝ (Fin 2)` for a unit vector `e` and its `+90°`
rotation `!₂[-e 1, e 0]`. -/
private lemma norm_linComb_ortho_sq {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (u v : ℝ) :
    ‖u • e + v • (!₂[-e 1, e 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  linear_combination (u ^ 2 + v ^ 2) * he_sq

private noncomputable def orthoFrameMap (e : EuclideanSpace ℝ (Fin 2)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 2) :=
  z.re • e + z.im • (!₂[-e 1, e 0] : EuclideanSpace ℝ (Fin 2))

private noncomputable def orthoFrameInv (e : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨p 0 * e 0 + p 1 * e 1, -p 0 * e 1 + p 1 * e 0⟩

private lemma orthoFrame_left_inv {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (z : ℂ) :
    orthoFrameInv e (orthoFrameMap e z) = z := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  apply Complex.ext
  · simp only [orthoFrameInv, orthoFrameMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination z.re * he_sq
  · simp only [orthoFrameInv, orthoFrameMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination z.im * he_sq

private lemma orthoFrame_right_inv {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1)
    (p : EuclideanSpace ℝ (Fin 2)) : orthoFrameMap e (orthoFrameInv e p) = p := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  ext i
  fin_cases i
  · simp only [orthoFrameMap, orthoFrameInv, Fin.zero_eta, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linear_combination p 0 * he_sq
  · simp only [orthoFrameMap, orthoFrameInv, Fin.mk_one, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination p 1 * he_sq

private lemma orthoFrame_norm_sub {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (z w : ℂ) :
    ‖orthoFrameMap e z - orthoFrameMap e w‖ = ‖z - w‖ := by
  have hdiff : orthoFrameMap e z - orthoFrameMap e w =
      (z - w).re • e + (z - w).im • (!₂[-e 1, e 0] : EuclideanSpace ℝ (Fin 2)) := by
    simp only [orthoFrameMap, Complex.sub_re, Complex.sub_im]
    module
  have hsq : ‖orthoFrameMap e z - orthoFrameMap e w‖ ^ 2 = ‖z - w‖ ^ 2 := by
    rw [hdiff, norm_linComb_ortho_sq he, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- **Single-pair point switching inside an open segment thickening**
(`lem:pbl-sw-single-pair`). For any `x, y ∈ ℝ²` and `0 < r ≤ ‖y - x‖ / 2`,
`16 ≤ 4 * ‖y - x‖ ^ 2 / r ^ 2` and there exists a homeomorphism `Ψ : ℝ² ≃ₜ ℝ²` swapping `x` and
`y`, preserving `segmentThickening x y r`, fixing its complement pointwise, and satisfying
`SymmBiLipschitzWith (4 * ‖y - x‖ ^ 2 / r ^ 2) Ψ` (and likewise for `Ψ.symm`). -/
theorem exists_singlePairSwitch {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hr_le : r ≤ ‖y - x‖ / 2) :
    16 ≤ 4 * ‖y - x‖ ^ 2 / r ^ 2 ∧
      ∃ Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
        Ψ x = y ∧ Ψ y = x ∧
        Ψ '' segmentThickening x y r = segmentThickening x y r ∧
        (∀ z ∉ segmentThickening x y r, Ψ z = z ∧ Ψ.symm z = z) ∧
        SymmBiLipschitzWith (4 * ‖y - x‖ ^ 2 / r ^ 2) Ψ ∧
        SymmBiLipschitzWith (4 * ‖y - x‖ ^ 2 / r ^ 2) Ψ.symm := by
  set d : ℝ := ‖y - x‖
  have hd_pos : 0 < d := by linarith
  set s : ℝ := d / (2 * r)
  have hs : 1 ≤ s := (one_le_div (by positivity)).mpr (by linarith)
  have hs0 : 0 ≤ s := by linarith
  have hM_eq : 4 * d ^ 2 / r ^ 2 = 16 * s ^ 2 := by
    simp only [s]
    field_simp
    ring
  have h16 : 16 ≤ 4 * d ^ 2 / r ^ 2 := by rw [hM_eq]; nlinarith
  refine ⟨h16, ?_⟩
  let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ)⁻¹ • (x + y)
  let e₁ : EuclideanSpace ℝ (Fin 2) := d⁻¹ • (y - x)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  let L : ℂ → EuclideanSpace ℝ (Fin 2) := orthoFrameMap e₁
  let Linv : EuclideanSpace ℝ (Fin 2) → ℂ := orthoFrameInv e₁
  have hL_left : ∀ z : ℂ, Linv (L z) = z := orthoFrame_left_inv he₁_norm
  have hL_right : ∀ p : EuclideanSpace ℝ (Fin 2), L (Linv p) = p := orthoFrame_right_inv he₁_norm
  have hL_norm : ∀ z w : ℂ, ‖L z - L w‖ = ‖z - w‖ := orthoFrame_norm_sub he₁_norm
  let A : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦ m + r • L z
  let Ainv : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ r⁻¹ • Linv (q - m)
  have hL_smul : ∀ (c : ℝ) (z : ℂ), L (c • z) = c • L z := by
    intro c z
    simp only [L, orthoFrameMap, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    module
  have hA_left : ∀ z : ℂ, Ainv (A z) = z := fun z ↦ by
    simp only [Ainv, A, add_sub_cancel_left, ← hL_smul, hL_left, inv_smul_smul₀ hr.ne']
  have hA_right : ∀ q : EuclideanSpace ℝ (Fin 2), A (Ainv q) = q := fun q ↦ by
    simp only [A, Ainv, hL_smul, smul_inv_smul₀ hr.ne', hL_right, add_sub_cancel]
  have hA_dist : ∀ z w : ℂ, ‖A z - A w‖ = r * ‖z - w‖ := by
    intro z w
    have hsub : A z - A w = r • (L z - L w) := by simp only [A]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, hL_norm]
  have hAinv_dist : ∀ p q : EuclideanSpace ℝ (Fin 2), ‖Ainv p - Ainv q‖ = r⁻¹ * ‖p - q‖ := by
    intro p q
    have h1 := hA_dist (Ainv p) (Ainv q)
    rw [hA_right, hA_right] at h1
    calc ‖Ainv p - Ainv q‖ = r⁻¹ * (r * ‖Ainv p - Ainv q‖) := by field_simp [hr.ne']
      _ = r⁻¹ * ‖p - q‖ := by rw [← h1]
  have hA_neg_s : A (-(s : ℂ)) = x := by
    have hr_s : r * (-s * d⁻¹) = -(2 : ℝ)⁻¹ := by
      simp only [s]
      field_simp [hr.ne', hd_pos.ne']
    simp only [A, L, orthoFrameMap, m, e₁, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_smul, add_zero, smul_smul]
    rw [hr_s]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hA_pos_s : A (s : ℂ) = y := by
    have hr_s : r * (s * d⁻¹) = (2 : ℝ)⁻¹ := by
      simp only [s]
      field_simp [hr.ne', hd_pos.ne']
    simp only [A, L, orthoFrameMap, m, e₁, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
      add_zero, smul_smul]
    rw [hr_s]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hA_affine : ∀ (a b : ℝ) (z₁ z₂ : ℂ), a + b = 1 →
      A (a • z₁ + b • z₂) = a • A z₁ + b • A z₂ := by
    intro a b z₁ z₂ hab
    have hL_add : L (a • z₁ + b • z₂) = a • L z₁ + b • L z₂ := by
      simp only [L, orthoFrameMap, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im,
        add_zero]
      module
    have hm : m = a • m + b • m := by rw [← add_smul, hab, one_smul]
    simp only [A, hL_add]
    nth_rw 1 [hm]
    module
  have hmem_thick : ∀ q : EuclideanSpace ℝ (Fin 2),
      q ∈ segmentThickening x y r ↔ Ainv q ∈ segmentThickening (-(s : ℂ)) (s : ℂ) 1 := by
    intro q
    constructor
    · rintro ⟨p, hp, hqp⟩
      rw [segment_eq_image] at hp
      obtain ⟨t, ht, rfl⟩ := hp
      let p' : ℂ := (1 - t) • (-(s : ℂ)) + t • (s : ℂ)
      have hAp' : A p' = (1 - t) • x + t • y := by
        rw [hA_affine (1 - t) t _ _ (sub_add_cancel 1 t), hA_neg_s, hA_pos_s]
      refine ⟨p', by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← hA_left p', hAinv_dist, hAp', ← dist_eq_norm]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa [mul_comm] using hqp)
    · rintro ⟨p', hp', hqp'⟩
      rw [segment_eq_image] at hp'
      obtain ⟨t, ht, rfl⟩ := hp'
      have hAp' : A ((1 - t) • (-(s : ℂ)) + t • (s : ℂ)) = (1 - t) • x + t • y := by
        rw [hA_affine (1 - t) t _ _ (sub_add_cancel 1 t), hA_neg_s, hA_pos_s]
      refine ⟨(1 - t) • x + t • y, by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← hA_right q, ← hAp', hA_dist]
      rw [dist_eq_norm] at hqp'
      simpa using mul_lt_mul_of_pos_left hqp' hr
  have hconj_lip : ∀ {G : ℂ → ℂ}, (∀ z w : ℂ, ‖G z - G w‖ ≤ 16 * s ^ 2 * ‖z - w‖) →
      ∀ p q : EuclideanSpace ℝ (Fin 2),
        ‖A (G (Ainv p)) - A (G (Ainv q))‖ ≤ (4 * d ^ 2 / r ^ 2) * ‖p - q‖ := by
    intro G hG p q
    rw [hM_eq, hA_dist]
    calc r * ‖G (Ainv p) - G (Ainv q)‖
        ≤ r * (16 * s ^ 2 * ‖Ainv p - Ainv q‖) := mul_le_mul_of_nonneg_left (hG _ _) hr.le
      _ = r * (16 * s ^ 2 * (r⁻¹ * ‖p - q‖)) := by rw [hAinv_dist]
      _ = 16 * s ^ 2 * ‖p - q‖ := by field_simp [hr.ne']
  let Ψfun : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ A (ellipseTwist s (Ainv q))
  let Ψinv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ A (ellipseTwistInv s (Ainv q))
  have hΨ_left : LeftInverse Ψinv Ψfun := fun q ↦ by
    simp only [Ψfun, Ψinv, hA_left, ellipseTwist_left_inv hs0, hA_right]
  have hΨ_right : RightInverse Ψinv Ψfun := fun q ↦ by
    simp only [Ψfun, Ψinv, hA_left, ellipseTwist_right_inv hs0, hA_right]
  have hΨ_lip := hconj_lip (norm_ellipseConj_sub_le hs (Complex.norm_diskTwist_sub_le hs0))
  have hΨinv_lip := hconj_lip (norm_ellipseConj_sub_le hs (Complex.norm_diskTwistInv_sub_le hs0))
  have hΨ_biLip : SymmBiLipschitzWith (4 * d ^ 2 / r ^ 2) Ψfun :=
    symmBiLipschitzWith_of_leftInverse (by linarith) hΨ_left hΨ_lip hΨinv_lip
  have hΨinv_biLip : SymmBiLipschitzWith (4 * d ^ 2 / r ^ 2) Ψinv :=
    symmBiLipschitzWith_of_leftInverse (by linarith) hΨ_right hΨinv_lip hΨ_lip
  let Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := Ψfun
      invFun := Ψinv
      left_inv := hΨ_left
      right_inv := hΨ_right
      continuous_toFun := hΨ_biLip.continuous
      continuous_invFun := hΨinv_biLip.continuous }
  have hΨ_x : Ψ x = y := by
    change A (ellipseTwist s (Ainv x)) = y
    rw [← hA_neg_s, hA_left, ellipseTwist_neg_self hs0, hA_pos_s]
  have hΨ_y : Ψ y = x := by
    change A (ellipseTwist s (Ainv y)) = x
    rw [← hA_pos_s, hA_left, ellipseTwist_self hs0, hA_neg_s]
  have hΨ_fix : ∀ z ∉ segmentThickening x y r, Ψ z = z := by
    intro z hz
    have hz' : Ainv z ∉ segmentThickening (-(s : ℂ)) (s : ℂ) 1 :=
      fun h ↦ hz ((hmem_thick z).mpr h)
    change A (ellipseTwist s (Ainv z)) = z
    rw [(ellipseTwist_of_notMem hs hz').1, hA_right]
  obtain ⟨hΨsymm_fix, hΨ_img⟩ := image_eq_self_of_compl_fixed Ψ.toEquiv hΨ_fix
  exact ⟨Ψ, hΨ_x, hΨ_y, hΨ_img, fun z hz ↦ ⟨hΨ_fix z hz, hΨsymm_fix z hz⟩,
    hΨ_biLip, hΨinv_biLip⟩

end SinglePairSwitching

section SimultaneousSwitching

/-- Segment exit-point lemma for an open set `V` in a real seminormed space: if `u ∈ V` and
`v ∉ V`, there exists `p ∈ closure V \ V` with `‖u - p‖ + ‖p - v‖ = ‖u - v‖`. -/
private lemma exists_mem_closure_diff_open_norm_add_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V) {u v : E} (hu : u ∈ V) (hv : v ∉ V) :
    ∃ p ∈ closure V \ V, ‖u - p‖ + ‖p - v‖ = ‖u - v‖ := by
  let γ : ℝ → E := fun t ↦ (1 - t) • v + t • u
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := γ ⁻¹' Vᶜ ∩ Icc 0 1
  have hS_closed : IsClosed S := (hV.isClosed_compl.preimage hγ_cont).inter isClosed_Icc
  have h0S : (0 : ℝ) ∈ S := ⟨by simpa [γ] using hv, left_mem_Icc.mpr zero_le_one⟩
  have h1S : (1 : ℝ) ∉ S := fun h1 ↦ h1.1 (by simpa [γ] using hu)
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.2.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.2.2 fun heq ↦ h1S (heq ▸ htStar_mem)
  have htStar_nonneg : 0 ≤ tStar := htStar_mem.2.1
  let p : E := γ tStar
  have hp_cl : p ∈ closure V := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ γ (tStar + (1 - tStar) / (k + 2 : ℝ)), fun k ↦ ?_, ?_⟩
    · by_contra hnotV
      have hposk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hdiv_pos : 0 < (1 - tStar) / (k + 2 : ℝ) := div_pos (sub_pos.mpr htStar_lt) hposk
      have hdiv_le : (1 - tStar) / (k + 2 : ℝ) ≤ 1 - tStar :=
        div_le_self (sub_pos.mpr htStar_lt).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hle := le_csSup hS_bdd ⟨hnotV, by linarith, by linarith⟩
      linarith
    · have htend : Tendsto (fun k : ℕ ↦ tStar + (1 - tStar) / (k + 2 : ℝ)) atTop (𝓝 tStar) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      exact hγ_cont.continuousAt.tendsto.comp htend
  refine ⟨p, ⟨hp_cl, htStar_mem.1⟩, ?_⟩
  have hup : u - p = (1 - tStar) • (u - v) := by simp only [p, γ]; module
  have hpv : p - v = tStar • (u - v) := by simp only [p, γ]; module
  rw [hup, hpv, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr htStar_lt.le),
    Real.norm_of_nonneg htStar_nonneg]
  ring

/-- Global `M`-Lipschitz estimate for a map glued across pairwise disjoint open sets `(U i)_{i : ι}`
from global `M`-Lipschitz maps fixing `(U i)ᶜ` pointwise. -/
private lemma norm_glueFamily_disjoint_isOpen_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {U : ι → Set E} (hU_open : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) {f : ι → E → E} {M : ℝ} (hM : 1 ≤ M)
    (hf_fix : ∀ i, ∀ z ∉ U i, f i z = z)
    (hf_lip : ∀ i, ∀ u v : E, ‖f i u - f i v‖ ≤ M * ‖u - v‖) (u v : E) :
    ‖glueFamily U f id u - glueFamily U f id v‖ ≤ M * ‖u - v‖ := by
  classical
  have hcompat : PairwiseEqOn U f := pairwiseEqOn_iff.mpr fun i j _ hzi hzj ↦
    if hij : i = j then hij ▸ rfl else absurd hzj (disjoint_left.mp (hdisj hij) hzi)
  have hcl_notMem : ∀ i, ∀ p ∈ closure (U i) \ U i, p ∉ ⋃ k, U k := by
    intro i p hp hU
    obtain ⟨k, hpk⟩ := mem_iUnion.mp hU
    exact if hik : i = k then hp.2 (hik ▸ hpk)
      else disjoint_left.mp ((hdisj hik).closure_left (hU_open k)) hp.1 hpk
  have hout : ∀ p ∉ ⋃ k, U k, ∀ w : E,
      ‖glueFamily U f id p - glueFamily U f id w‖ ≤ M * ‖p - w‖ := by
    intro p hp w
    by_cases hw : w ∈ ⋃ k, U k
    · obtain ⟨j, hwj⟩ := mem_iUnion.mp hw
      have hp_not_j : p ∉ U j := fun hpj ↦ hp (mem_iUnion.mpr ⟨j, hpj⟩)
      obtain ⟨q, hq_cl, hnorm_add⟩ :=
        exists_mem_closure_diff_open_norm_add_eq (hU_open j) hwj hp_not_j
      have hq_not_U : q ∉ ⋃ k, U k := hcl_notMem j q hq_cl
      calc ‖glueFamily U f id p - glueFamily U f id w‖
          ≤ ‖glueFamily U f id p - glueFamily U f id q‖ +
              ‖glueFamily U f id q - glueFamily U f id w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖p - q‖ + ‖f j q - f j w‖ := by
            rw [glueFamily_of_notMem hp, glueFamily_of_notMem hq_not_U,
              glueFamily_of_mem hcompat hwj]
            dsimp only [id]
            rw [hf_fix j q hq_cl.2]
        _ ≤ M * ‖p - q‖ + M * ‖q - w‖ := add_le_add
            (le_mul_of_one_le_left (norm_nonneg _) hM) (hf_lip j q w)
        _ = M * (‖w - q‖ + ‖q - p‖) := by rw [norm_sub_rev p q, norm_sub_rev q w]; ring
        _ = M * ‖p - w‖ := by rw [hnorm_add, norm_sub_rev w p]
    · rw [glueFamily_of_notMem hp, glueFamily_of_notMem hw]
      exact le_mul_of_one_le_left (norm_nonneg _) hM
  by_cases hu : u ∈ ⋃ k, U k
  · obtain ⟨i, hui⟩ := mem_iUnion.mp hu
    by_cases hvi : v ∈ U i
    · rw [glueFamily_of_mem hcompat hui, glueFamily_of_mem hcompat hvi]
      exact hf_lip i u v
    · obtain ⟨p, hp_cl, hnorm_add⟩ :=
        exists_mem_closure_diff_open_norm_add_eq (hU_open i) hui hvi
      have hp_not_U : p ∉ ⋃ k, U k := hcl_notMem i p hp_cl
      calc ‖glueFamily U f id u - glueFamily U f id v‖
          ≤ ‖glueFamily U f id u - glueFamily U f id p‖ +
              ‖glueFamily U f id p - glueFamily U f id v‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖f i u - f i p‖ + ‖p - glueFamily U f id v‖ := by
            rw [glueFamily_of_mem hcompat hui, glueFamily_of_notMem hp_not_U]
            dsimp only [id]
            rw [hf_fix i p hp_cl.2]
        _ ≤ M * ‖u - p‖ + M * ‖p - v‖ := add_le_add (hf_lip i u p)
            (by simpa only [glueFamily_of_notMem hp_not_U, id_eq] using hout p hp_not_U v)
        _ = M * (‖u - p‖ + ‖p - v‖) := by ring
        _ = M * ‖u - v‖ := by rw [hnorm_add]
  · exact hout u hu v

/-- **Gluing symmetrically `M`-bi-Lipschitz homeomorphisms supported in pairwise disjoint open
sets** on a real normed space `E`. -/
theorem exists_homeomorph_glue_disjoint_isOpen {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : ι → Set E} (hU_open : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) {Ψ : ι → E ≃ₜ E} {M : ℝ} (hM : 1 ≤ M)
    (hΨ_biLip : ∀ i, SymmBiLipschitzWith M (Ψ i))
    (hΨ_fix : ∀ i, ∀ z ∉ U i, Ψ i z = z) :
    ∃ Φ : E ≃ₜ E,
      SymmBiLipschitzWith M Φ ∧
      SymmBiLipschitzWith M Φ.symm ∧
      (∀ i, EqOn Φ (Ψ i) (U i)) ∧
      (∀ i, Φ '' U i = U i) ∧
      (∀ z ∉ ⋃ i, U i, Φ z = z ∧ Φ.symm z = z) := by
  classical
  have hΨ_inv_fix : ∀ i, ∀ z ∉ U i, (Ψ i).symm z = z := fun i ↦
    (image_eq_self_of_compl_fixed (Ψ i).toEquiv (hΨ_fix i)).1
  have hΨ_img : ∀ i, Ψ i '' U i = U i := fun i ↦
    (image_eq_self_of_compl_fixed (Ψ i).toEquiv (hΨ_fix i)).2
  have hΨ_symm_biLip : ∀ i, SymmBiLipschitzWith M (Ψ i).symm := fun i ↦
    (Ψ i).toEquiv.symmBiLipschitzWith_symm (hΨ_biLip i)
  let f : ι → E → E := fun i z ↦ Ψ i z
  let finv : ι → E → E := fun i z ↦ (Ψ i).symm z
  have hcompat_f : PairwiseEqOn U f := pairwiseEqOn_iff.mpr fun i j _ hzi hzj ↦
    if hij : i = j then hij ▸ rfl else absurd hzj (disjoint_left.mp (hdisj hij) hzi)
  have hcompat_finv : PairwiseEqOn U finv := pairwiseEqOn_iff.mpr fun i j _ hzi hzj ↦
    if hij : i = j then hij ▸ rfl else absurd hzj (disjoint_left.mp (hdisj hij) hzi)
  let Φfun : E → E := glueFamily U f id
  let Φinv : E → E := glueFamily U finv id
  have hΦ_left : LeftInverse Φinv Φfun := by
    intro z
    by_cases hz : z ∈ ⋃ i, U i
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      have hfz_mem : Ψ i z ∈ U i := hΨ_img i ▸ mem_image_of_mem (Ψ i) hzi
      change glueFamily U finv id (glueFamily U f id z) = z
      rw [glueFamily_of_mem hcompat_f hzi, glueFamily_of_mem hcompat_finv hfz_mem]
      exact (Ψ i).symm_apply_apply z
    · simp only [Φinv, Φfun, glueFamily_of_notMem hz, id_eq]
  have hΦ_right : RightInverse Φinv Φfun := by
    intro z
    by_cases hz : z ∈ ⋃ i, U i
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      have himg_symm := (image_eq_self_of_compl_fixed (Ψ i).symm.toEquiv (hΨ_inv_fix i)).2
      have hfz_mem : (Ψ i).symm z ∈ U i := himg_symm ▸ mem_image_of_mem (Ψ i).symm hzi
      change glueFamily U f id (glueFamily U finv id z) = z
      rw [glueFamily_of_mem hcompat_finv hzi, glueFamily_of_mem hcompat_f hfz_mem]
      exact (Ψ i).apply_symm_apply z
    · simp only [Φfun, Φinv, glueFamily_of_notMem hz, id_eq]
  have hΦ_lip : ∀ u v : E, ‖Φfun u - Φfun v‖ ≤ M * ‖u - v‖ :=
    norm_glueFamily_disjoint_isOpen_sub_le hU_open hdisj hM hΨ_fix
      (fun i u v ↦ by simpa [dist_eq_norm] using (hΨ_biLip i).dist_le_mul u v)
  have hΦinv_lip : ∀ u v : E, ‖Φinv u - Φinv v‖ ≤ M * ‖u - v‖ :=
    norm_glueFamily_disjoint_isOpen_sub_le hU_open hdisj hM hΨ_inv_fix
      (fun i u v ↦ by simpa [dist_eq_norm] using (hΨ_symm_biLip i).dist_le_mul u v)
  have hΦ_biLip : SymmBiLipschitzWith M Φfun :=
    symmBiLipschitzWith_of_leftInverse (zero_lt_one.trans_le hM) hΦ_left hΦ_lip hΦinv_lip
  have hΦinv_biLip : SymmBiLipschitzWith M Φinv :=
    symmBiLipschitzWith_of_leftInverse (zero_lt_one.trans_le hM) hΦ_right hΦinv_lip hΦ_lip
  let Φ : E ≃ₜ E :=
    { toFun := Φfun
      invFun := Φinv
      left_inv := hΦ_left
      right_inv := hΦ_right
      continuous_toFun := hΦ_biLip.continuous
      continuous_invFun := hΦinv_biLip.continuous }
  refine ⟨Φ, hΦ_biLip, hΦinv_biLip, fun i _ hzi ↦ glueFamily_of_mem hcompat_f hzi, ?_,
    fun z hz ↦ ⟨glueFamily_of_notMem hz, glueFamily_of_notMem hz⟩⟩
  intro i
  change Φfun '' U i = U i
  rw [image_congr (fun z hzi ↦ glueFamily_of_mem hcompat_f hzi)]
  exact hΨ_img i

/-- **Indexed-family simultaneous point switching in pairwise disjoint open segment thickenings**
(`thm:pbl-sw-simultaneous`). Given `(x i, y i, r i)_{i : ι}` with `0 < r i`, pairwise
disjoint `segmentThickening (x i) (y i) (r i)`, `r i ≤ ‖y i - x i‖ / 2` whenever `y i ≠ x i`, and
`1 ≤ M` bounding `4 * ‖y i - x i‖ ^ 2 / (r i) ^ 2` for all active indices `y i ≠ x i`, there exists
a symmetrically `M`-bi-Lipschitz homeomorphism `Φ : ℝ² ≃ₜ ℝ²` swapping `x i` and `y i` for all `i`,
preserving every active `segmentThickening (x i) (y i) (r i)`, and fixing points outside the active
thickenings. -/
theorem exists_simultaneousSwitch_family {ι : Type*}
    {x y : ι → EuclideanSpace ℝ (Fin 2)} {r : ι → ℝ} {M : ℝ}
    (hr_pos : ∀ i, 0 < r i)
    (hdisj : Pairwise (Disjoint on fun i ↦ segmentThickening (x i) (y i) (r i)))
    (hr_le : ∀ i, y i ≠ x i → r i ≤ ‖y i - x i‖ / 2)
    (hM_one : 1 ≤ M)
    (hM : ∀ i, y i ≠ x i → 4 * ‖y i - x i‖ ^ 2 / (r i) ^ 2 ≤ M) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith M Φ ∧
      SymmBiLipschitzWith M Φ.symm ∧
      (∀ i, Φ (x i) = y i ∧ Φ (y i) = x i) ∧
      (∀ i, y i ≠ x i →
        Φ '' segmentThickening (x i) (y i) (r i) = segmentThickening (x i) (y i) (r i)) ∧
      (∀ z ∉ ⋃ (i : ι) (_ : y i ≠ x i), segmentThickening (x i) (y i) (r i), Φ z = z) ∧
      (∀ z ∉ ⋃ i, segmentThickening (x i) (y i) (r i), Φ z = z) := by
  let ι' := {i : ι // y i ≠ x i}
  let U : ι' → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ segmentThickening (x j.val) (y j.val) (r j.val)
  have hsingle : ∀ j : ι', ∃ Ψ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      Ψ (x j.val) = y j.val ∧ Ψ (y j.val) = x j.val ∧
      (∀ z ∉ U j, Ψ z = z) ∧ SymmBiLipschitzWith M Ψ := by
    intro j
    obtain ⟨_, Ψ, hx_eq, hy_eq, _, hfix, hbiLip, -⟩ :=
      exists_singlePairSwitch (hr_pos j.val) (hr_le j.val j.property)
    exact ⟨Ψ, hx_eq, hy_eq, fun z hz ↦ (hfix z hz).1, hbiLip.mono (hM j.val j.property)⟩
  choose Ψ hΨ_x hΨ_y hΨ_fix hΨ_biLip using hsingle
  have hU_disj : Pairwise (Disjoint on U) := fun _ _ hj ↦
    hdisj (fun hval ↦ hj (Subtype.ext hval))
  obtain ⟨Φ, hΦ_biLip, hΦsymm_biLip, hΦ_eqOn, hΦ_img, hΦ_fix⟩ :=
    exists_homeomorph_glue_disjoint_isOpen (fun _ ↦ isOpen_segmentThickening) hU_disj hM_one
      hΨ_biLip hΨ_fix
  have hunion_eq : (⋃ j : ι', U j) =
      ⋃ (i : ι) (_ : y i ≠ x i), segmentThickening (x i) (y i) (r i) := by
    ext z; simp [ι', U]
  refine ⟨Φ, hΦ_biLip, hΦsymm_biLip, ?_, fun i hne ↦ hΦ_img ⟨i, hne⟩,
    fun z hz ↦ (hΦ_fix z (hunion_eq.symm ▸ hz)).1, ?_⟩
  · intro i
    by_cases hne : y i ≠ x i
    · let j : ι' := ⟨i, hne⟩
      exact ⟨(hΦ_eqOn j (left_mem_segmentThickening (hr_pos i))).trans (hΨ_x j),
        (hΦ_eqOn j (right_mem_segmentThickening (hr_pos i))).trans (hΨ_y j)⟩
    · push Not at hne
      have hxi_not : x i ∉ ⋃ j : ι', U j := by
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        have hji : j.val ≠ i := fun heq ↦ j.property (by rwa [heq])
        exact disjoint_left.mp (hdisj hji) hj (left_mem_segmentThickening (hr_pos i))
      rw [hne, (hΦ_fix (x i) hxi_not).1]
      exact ⟨rfl, rfl⟩
  · intro z hz
    refine (hΦ_fix z fun hmem ↦ hz ?_).1
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨j.val, hj⟩

/-- **Simultaneous point switching in pairwise disjoint open segment thickenings**
(`thm:pbl-sw-simultaneous`). For `X ⊆ ℝ²`, target family `y : ℝ² → ℝ²`, and positive radii
`r : ℝ² → ℝ` with pairwise disjoint open segment thickenings `segmentThickening x (y x) (r x)` over
`x ∈ X`, `r x ≤ ‖y x - x‖ / 2` for `x ∈ X` with `y x ≠ x`, and `1 ≤ M` bounding
`4 * ‖y x - x‖ ^ 2 / (r x) ^ 2` on `{x ∈ X | y x ≠ x}`, there exists a symmetrically
`M`-bi-Lipschitz homeomorphism `Φ : ℝ² ≃ₜ ℝ²` swapping `x` and `y x` for every `x ∈ X`, preserving
each active segment thickening, and fixing points outside the active thickenings. -/
theorem exists_simultaneousSwitch {X : Set (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hdisj : X.PairwiseDisjoint (fun x ↦ segmentThickening x (y x) (r x)))
    (hr_le : ∀ x ∈ X, y x ≠ x → r x ≤ ‖y x - x‖ / 2)
    (hM_one : 1 ≤ M)
    (hM : ∀ x ∈ X, y x ≠ x → 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2 ≤ M) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith M Φ ∧
      SymmBiLipschitzWith M Φ.symm ∧
      (∀ x ∈ X, Φ x = y x ∧ Φ (y x) = x) ∧
      (∀ x ∈ X, y x ≠ x →
        Φ '' segmentThickening x (y x) (r x) = segmentThickening x (y x) (r x)) ∧
      (∀ z ∉ ⋃ x ∈ {x ∈ X | y x ≠ x}, segmentThickening x (y x) (r x), Φ z = z) ∧
      (∀ z ∉ ⋃ x ∈ X, segmentThickening x (y x) (r x), Φ z = z) := by
  have hdisj' : Pairwise (Disjoint on fun p : X ↦ segmentThickening p.val (y p.val) (r p.val)) :=
    fun p₁ p₂ hp ↦ hdisj p₁.property p₂.property (fun hval ↦ hp (Subtype.ext hval))
  obtain ⟨Φ, hΦ_biLip, hΦsymm_biLip, hswap, himg, hfix_act, hfix_all⟩ :=
    exists_simultaneousSwitch_family (ι := X) (x := Subtype.val) (y := fun p ↦ y p.val)
      (r := fun p ↦ r p.val) (fun p ↦ hr_pos p.val p.property) hdisj'
      (fun p hp ↦ hr_le p.val p.property hp) hM_one (fun p hp ↦ hM p.val p.property hp)
  refine ⟨Φ, hΦ_biLip, hΦsymm_biLip, fun x hx ↦ hswap ⟨x, hx⟩,
    fun x hx hne ↦ himg ⟨x, hx⟩ hne, ?_, ?_⟩
  · intro z hz
    refine hfix_act z fun hmem ↦ hz ?_
    obtain ⟨⟨x, hx⟩, hx'⟩ := mem_iUnion.mp hmem
    obtain ⟨hne, hzx⟩ := mem_iUnion.mp hx'
    exact mem_biUnion ⟨hx, hne⟩ hzx
  · intro z hz
    refine hfix_all z fun hmem ↦ hz ?_
    obtain ⟨⟨x, hx⟩, hzx⟩ := mem_iUnion.mp hmem
    exact mem_biUnion hx hzx

/-- **Supremum-bound simultaneous point switching in pairwise disjoint open segment thickenings**
(`thm:pbl-sw-simultaneous`). Under `BddAbove` of the active ratio image
`(fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x}`, the simultaneous switching homeomorphism `Φ`
achieves symmetric bi-Lipschitz constant
`max 1 (4 * (sSup ((fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x})) ^ 2)` (which equals `1` when no
point moves and is at least `16` whenever `{x ∈ X | y x ≠ x}` is nonempty). -/
theorem exists_simultaneousSwitch_sSup {X : Set (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hr_pos : ∀ x ∈ X, 0 < r x)
    (hdisj : X.PairwiseDisjoint (fun x ↦ segmentThickening x (y x) (r x)))
    (hr_le : ∀ x ∈ X, y x ≠ x → r x ≤ ‖y x - x‖ / 2)
    (hbdd : BddAbove ((fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x})) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith
        (max 1 (4 * (sSup ((fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x})) ^ 2)) Φ ∧
      SymmBiLipschitzWith
        (max 1 (4 * (sSup ((fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x})) ^ 2)) Φ.symm ∧
      (∀ x ∈ X, Φ x = y x ∧ Φ (y x) = x) ∧
      (∀ x ∈ X, y x ≠ x →
        Φ '' segmentThickening x (y x) (r x) = segmentThickening x (y x) (r x)) ∧
      (∀ z ∉ ⋃ x ∈ {x ∈ X | y x ≠ x}, segmentThickening x (y x) (r x), Φ z = z) ∧
      (∀ z ∉ ⋃ x ∈ X, segmentThickening x (y x) (r x), Φ z = z) := by
  let S : Set ℝ := (fun x ↦ ‖y x - x‖ / r x) '' {x ∈ X | y x ≠ x}
  refine exists_simultaneousSwitch hr_pos hdisj hr_le (le_max_left 1 _) fun x hx hne ↦ ?_
  have hrx : 0 < r x := hr_pos x hx
  have hle_sup : ‖y x - x‖ / r x ≤ sSup S := le_csSup hbdd (mem_image_of_mem _ ⟨hx, hne⟩)
  have hsq : 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2 ≤ 4 * (sSup S) ^ 2 := by
    rw [show 4 * ‖y x - x‖ ^ 2 / (r x) ^ 2 = 4 * (‖y x - x‖ / r x) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hrx.le) hle_sup 2) (by positivity)
  exact hsq.trans (le_max_right 1 _)

end SimultaneousSwitching

end Metric
