module

public import PaperLib.Geometry.Euclidean.AnnularSector

import PaperLib.Geometry.Euclidean.PlanarTrilateration.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Planar Circle Lenses, Circular Caps, and Tangent Linearizations

This module develops the Euclidean geometry and planar Lebesgue measure of symmetric circle lenses
formed by intersecting two closed disks of equal radius in `EuclideanSpace ℝ (Fin 2)`:

* **Circle lens sets and symmetries**: `EuclideanGeometry.circleLens` with `_def`/`@[simp, grind =]`
  APIs, symmetry, coincidence, closedness, compactness, measurability, disjointness regimes, and
  translation/rotation equivariance reducing any lens to canonical horizontal-axis placement.
* **Exact planar Lebesgue area of lenses and lunar crescents**: `EuclideanGeometry.circleLensArea`,
  `EuclideanGeometry.circleCrescentArea`, `EuclideanGeometry.volume_circleLens`,
  `EuclideanGeometry.measureReal_circleLens`, and `EuclideanGeometry.volume_real_sdiff_circleLens`,
  proving that two closed disks of radius `r ≥ 0` whose centers lie at Euclidean distance
  `d ≤ 2 * r` intersect in planar Lebesgue area
  `2 * r ^ 2 * Real.arccos (d / (2 * r)) - d / 2 * Real.sqrt (4 * r ^ 2 - d ^ 2)`.
* **Derivative, monotonicity, and first-order tangent bound**:
  `EuclideanGeometry.circleLensLinearApprox`, `EuclideanGeometry.hasDerivAt_circleLensArea`,
  `EuclideanGeometry.antitoneOn_circleLensArea`,
  `EuclideanGeometry.circleLensLinearApprox_le_circleLensArea`, and
  `EuclideanGeometry.circleCrescentArea_le_two_mul`, establishing
  `π * r ^ 2 * (1 - 2 * d / (π * r)) ≤ circleLensArea r d` for `0 < r` and `0 ≤ d ≤ 2 * r`.
* **Concrete geometric witnesses**: concentric, tangent, half-radius (`d = r`), and
  orthogonal-midpoint (`d = r * √5 / 2`) evaluations.

## Main declarations

* `EuclideanGeometry.circleLens`, `EuclideanGeometry.circleLens_def`,
  `EuclideanGeometry.mem_circleLens_iff`, `EuclideanGeometry.circleLens_self`,
  `EuclideanGeometry.circleLens_comm`, `EuclideanGeometry.circleLens_vadd`,
  `EuclideanGeometry.planarRot_image_circleLens`, `EuclideanGeometry.isClosed_circleLens`,
  `EuclideanGeometry.measurableSet_circleLens`, `EuclideanGeometry.isCompact_circleLens`,
  `EuclideanGeometry.circleLens_eq_empty_of_lt_zero`,
  `EuclideanGeometry.circleLens_eq_empty_of_two_mul_lt`.
* `EuclideanGeometry.circleLensArea`, `EuclideanGeometry.circleCrescentArea`,
  `EuclideanGeometry.circleLensLinearApprox`, `EuclideanGeometry.circleLensArea_zero_right`,
  `EuclideanGeometry.circleLensArea_two_mul`, `EuclideanGeometry.circleLensArea_nonneg`,
  `EuclideanGeometry.circleLensArea_le_pi_mul_sq`.
* `EuclideanGeometry.volume_circleLens`, `EuclideanGeometry.measureReal_circleLens`,
  `EuclideanGeometry.volume_real_sdiff_circleLens`.
* `EuclideanGeometry.hasDerivAt_circleLensArea`, `EuclideanGeometry.antitoneOn_circleLensArea`,
  `EuclideanGeometry.circleLensLinearApprox_le_circleLensArea`,
  `EuclideanGeometry.circleCrescentArea_le_two_mul`.
* `EuclideanGeometry.measureReal_circleLens_eq_distance`,
  `EuclideanGeometry.measureReal_circleLens_half`,
  `EuclideanGeometry.measureReal_circleLens_orthogonal_midpoint`.

## References

* Charles Wiame, Luc Vandendorpe, Claude Oestges, *Stochastic geometry analysis of a
  distance-based JT scheme in C-RAN*, arXiv:2104.06807 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Pointwise Real

namespace EuclideanGeometry

/-! ### Definitions and Basic Topological / Metric Properties -/

section Basic

/-- Symmetric planar circle lens formed by intersecting two closed disks of equal radius `r`
centered at `c₁` and `c₂` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall c₁ r ∩ Metric.closedBall c₂ r

/-- Definitional unfolding of `EuclideanGeometry.circleLens`. -/
theorem circleLens_def (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleLens c₁ c₂ r = Metric.closedBall c₁ r ∩ Metric.closedBall c₂ r :=
  rfl

/-- Membership characterization for `EuclideanGeometry.circleLens`. -/
@[simp, grind =]
theorem mem_circleLens_iff {c₁ c₂ p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    p ∈ circleLens c₁ c₂ r ↔ dist p c₁ ≤ r ∧ dist p c₂ ≤ r :=
  Iff.rfl

/-- A circle lens with coinciding centers reduces to a single closed disk. -/
@[simp, grind =]
theorem circleLens_self (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleLens c c r = Metric.closedBall c r :=
  Set.inter_self _

/-- Symmetry of `EuclideanGeometry.circleLens` in its two centers. -/
theorem circleLens_comm (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleLens c₁ c₂ r = circleLens c₂ c₁ r :=
  Set.inter_comm _ _

/-- Every `EuclideanGeometry.circleLens` is closed in `ℝ²`. -/
theorem isClosed_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsClosed (circleLens c₁ c₂ r) :=
  Metric.isClosed_closedBall.inter Metric.isClosed_closedBall

/-- Every `EuclideanGeometry.circleLens` is Borel measurable. -/
theorem measurableSet_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    MeasurableSet (circleLens c₁ c₂ r) :=
  (isClosed_circleLens c₁ c₂ r).measurableSet

/-- Every `EuclideanGeometry.circleLens` is compact in `ℝ²`. -/
theorem isCompact_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact (circleLens c₁ c₂ r) :=
  (isCompact_closedBall c₁ r).inter_right Metric.isClosed_closedBall

private lemma volume_closedBall_ne_top (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (Metric.closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

/-- Every `EuclideanGeometry.circleLens` has finite planar Lebesgue measure. -/
theorem volume_circleLens_ne_top (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (circleLens c₁ c₂ r) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_closedBall_ne_top c₁ r) (measure_mono Set.inter_subset_left)

/-- For negative radius `r < 0`, `EuclideanGeometry.circleLens` is empty. -/
theorem circleLens_eq_empty_of_lt_zero (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r < 0) :
    circleLens c₁ c₂ r = ∅ := by
  rw [circleLens_def, Metric.closedBall_eq_empty.mpr hr, Set.empty_inter]

/-- When the center separation exceeds `2 * r`, `EuclideanGeometry.circleLens` is empty. -/
theorem circleLens_eq_empty_of_two_mul_lt {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hd : 2 * r < dist c₁ c₂) : circleLens c₁ c₂ r = ∅ := by
  ext p
  simp only [mem_circleLens_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hp₁
  have htri : dist c₁ c₂ ≤ dist p c₁ + dist p c₂ := by
    rw [dist_comm p c₁]
    exact dist_triangle c₁ p c₂
  linarith

/-- Translation equivariance of `EuclideanGeometry.circleLens`. -/
theorem circleLens_vadd (v c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleLens (v +ᵥ c₁) (v +ᵥ c₂) r = v +ᵥ circleLens c₁ c₂ r := by
  ext p
  simp only [mem_circleLens_iff, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · intro hp
    refine ⟨p - v, ?_, add_sub_cancel v p⟩
    simpa [dist_eq_norm, show p - v - c₁ = p - (v + c₁) by abel,
      show p - v - c₂ = p - (v + c₂) by abel] using hp
  · rintro ⟨q, hq, rfl⟩
    simpa [dist_eq_norm] using hq

/-- Expressing `circleLens c₁ c₂ r` as the `c₁`-translate of `circleLens 0 (c₂ - c₁) r`. -/
theorem circleLens_eq_vadd_zero (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleLens c₁ c₂ r = c₁ +ᵥ circleLens 0 (c₂ - c₁) r := by
  simpa using circleLens_vadd c₁ 0 (c₂ - c₁) r

/-- Planar rotation equivariance of `EuclideanGeometry.circleLens`. -/
theorem planarRot_image_circleLens (α : ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planarRot α '' circleLens c₁ c₂ r = circleLens (planarRot α c₁) (planarRot α c₂) r := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_circleLens_iff, (planarRot α).isometry.dist_eq, (planarRot α).isometry.dist_eq]
    exact hp
  · intro hq
    refine ⟨(planarRot α).symm q, ?_, (planarRot α).apply_symm_apply q⟩
    rw [mem_circleLens_iff] at hq ⊢
    have hd1 : dist ((planarRot α).symm q) c₁ = dist q (planarRot α c₁) := by
      rw [← (planarRot α).isometry.dist_eq, (planarRot α).apply_symm_apply]
    have hd2 : dist ((planarRot α).symm q) c₂ = dist q (planarRot α c₂) := by
      rw [← (planarRot α).isometry.dist_eq, (planarRot α).apply_symm_apply]
    rw [hd1, hd2]
    exact hq

end Basic

/-! ### Area Formulas and Rigid-Motion Reduction -/

section AreaDefinitions

/-- Closed-form area `2 r^2 arccos(d / (2r)) - (d / 2) √(4 r^2 - d^2)` of the intersection of
two planar disks of radius `r` at center distance `d`. -/
noncomputable def circleLensArea (r d : ℝ) : ℝ :=
  2 * r ^ 2 * Real.arccos (d / (2 * r)) - d / 2 * Real.sqrt (4 * r ^ 2 - d ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.circleLensArea`. -/
theorem circleLensArea_def (r d : ℝ) :
    circleLensArea r d =
      2 * r ^ 2 * Real.arccos (d / (2 * r)) - d / 2 * Real.sqrt (4 * r ^ 2 - d ^ 2) :=
  rfl

/-- Area `π r^2 - circleLensArea r d` of the lunar crescent `closedBall c₁ r \ closedBall c₂ r`
for `0 ≤ r` and `dist c₁ c₂ = d ≤ 2 * r`. -/
noncomputable def circleCrescentArea (r d : ℝ) : ℝ :=
  Real.pi * r ^ 2 - circleLensArea r d

/-- Definitional unfolding of `EuclideanGeometry.circleCrescentArea`. -/
theorem circleCrescentArea_def (r d : ℝ) :
    circleCrescentArea r d = Real.pi * r ^ 2 - circleLensArea r d :=
  rfl

/-- First-order tangent linearization `π r^2 (1 - 2 d / (π r))` of `circleLensArea r d`
at `d = 0`. -/
noncomputable def circleLensLinearApprox (r d : ℝ) : ℝ :=
  Real.pi * r ^ 2 * (1 - 2 * d / (Real.pi * r))

/-- Definitional unfolding of `EuclideanGeometry.circleLensLinearApprox`. -/
theorem circleLensLinearApprox_def (r d : ℝ) :
    circleLensLinearApprox r d = Real.pi * r ^ 2 * (1 - 2 * d / (Real.pi * r)) :=
  rfl

/-- For `0 < r`, `circleLensLinearApprox r d` simplifies to `π r^2 - 2 r d`. -/
theorem circleLensLinearApprox_eq_sub {r : ℝ} (hr : 0 < r) (d : ℝ) :
    circleLensLinearApprox r d = Real.pi * r ^ 2 - 2 * r * d := by
  rw [circleLensLinearApprox_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hpi, hr0]

/-- At `d = 0`, `circleLensArea r 0` equals the full disk area `π r^2`. -/
@[simp, grind =]
theorem circleLensArea_zero_right (r : ℝ) :
    circleLensArea r 0 = Real.pi * r ^ 2 := by
  rw [circleLensArea_def]
  simp only [zero_div, Real.arccos_zero]
  ring

/-- At `d = 2 * r`, `circleLensArea r (2 * r)` vanishes for any `r ≥ 0`. -/
@[simp, grind =]
theorem circleLensArea_two_mul {r : ℝ} (hr : 0 ≤ r) :
    circleLensArea r (2 * r) = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [circleLensArea_def]
  · rw [circleLensArea_def, div_self (by positivity), Real.arccos_one, mul_zero,
      show 4 * r ^ 2 - (2 * r) ^ 2 = 0 by ring, Real.sqrt_zero, mul_zero, sub_self]

private lemma volume_circleLens_eq_horizontal (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (circleLens c₁ c₂ r) = volume (circleLens 0 (planarPoint (dist c₁ c₂) 0) r) := by
  obtain ⟨v, θ, hv0, hv1, hv0_coord⟩ := exists_planarRotAffine_map_zero_and_apply_one_eq_zero c₁ c₂
  have hc₂ : planarRotAffine v θ c₂ = planarPoint (dist c₁ c₂) 0 := by
    rw [← hv0_coord, ← hv1, planarPoint_eta]
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarRotAffine v θ p) ⁻¹'
      circleLens 0 (planarPoint (dist c₁ c₂) 0) r = circleLens c₁ c₂ r := by
    ext p
    simp only [Set.mem_preimage, mem_circleLens_iff, ← hv0, ← hc₂,
      (planarRotAffine v θ).isometry.dist_eq]
  have hm : MeasurableSet (circleLens 0 (planarPoint (dist c₁ c₂) 0) r) :=
    measurableSet_circleLens _ _ _
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarRotAffine v θ p)
      volume volume := by
    have hcomp : (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarRotAffine v θ p) =
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ v + q) ∘ planarRot θ :=
      funext fun p ↦ planarRotAffine_apply v θ p
    rw [hcomp]
    exact (measurePreserving_add_left volume v).comp (planarRot θ).measurePreserving
  rw [← hpre, hmp.measure_preimage hm.nullMeasurableSet]

private lemma volume_circleLens_horizontal_eq_symmetric (r a : ℝ) :
    volume (circleLens 0 (planarPoint (2 * a) 0) r) =
      volume (circleLens (planarPoint (-a) 0) (planarPoint a 0) r) := by
  have heq : circleLens 0 (planarPoint (2 * a) 0) r =
      planarPoint a 0 +ᵥ circleLens (planarPoint (-a) 0) (planarPoint a 0) r := by
    rw [← circleLens_vadd]
    have h1 : planarPoint a 0 +ᵥ planarPoint (-a) 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
      ext i; fin_cases i <;> simp [vadd_eq_add]
    have h2 : planarPoint a 0 +ᵥ planarPoint a 0 = planarPoint (2 * a) 0 := by
      ext i; fin_cases i <;> simp [vadd_eq_add, two_mul]
    rw [h1, h2]
  rw [heq, measure_vadd]

private lemma volume_eq_of_subset_diff_null {A B N : Set (EuclideanSpace ℝ (Fin 2))}
    (hAB : A ⊆ B) (hdiff : B \ A ⊆ N) (hN : volume N = 0) :
    volume A = volume B := by
  refine le_antisymm (measure_mono hAB) ?_
  calc volume B ≤ volume (A ∪ (B \ A)) := measure_mono fun p hp ↦
        (em (p ∈ A)).elim Or.inl fun hna ↦ Or.inr ⟨hp, hna⟩
    _ ≤ volume A + volume (B \ A) := measure_union_le _ _
    _ ≤ volume A + volume N := add_le_add_right (measure_mono hdiff) _
    _ = volume A := by rw [hN, add_zero]

private noncomputable def circularCap (r a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 r ∩ {p | a ≤ p 0}

private lemma volume_real_circleLens_symmetric {r a : ℝ} (ha : 0 ≤ a) :
    volume.real (circleLens (planarPoint (-a) 0) (planarPoint a 0) r) =
      2 * volume.real (circularCap r a) := by
  let L := circleLens (planarPoint (-a) 0) (planarPoint a 0) r
  let L₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (planarPoint (-a) 0) r ∩ {p | 0 ≤ p 0}
  let L₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (planarPoint a 0) r ∩ {p | p 0 < 0}
  have hL₂_meas : MeasurableSet L₂ :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const)
  have hL_eq : L = L₁ ∪ L₂ := by
    ext p
    simp only [L, L₁, L₂, mem_circleLens_iff, Metric.mem_closedBall, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, hp2⟩
      rcases le_or_gt 0 (p 0) with hx | hx
      · exact Or.inl ⟨hp1, hx⟩
      · exact Or.inr ⟨hp2, hx⟩
    · rintro (⟨hp1, hx⟩ | ⟨hp2, hx⟩)
      · refine ⟨hp1, ?_⟩
        have hsq : dist p (planarPoint a 0) ^ 2 ≤ dist p (planarPoint (-a) 0) ^ 2 := by
          rw [dist_sq_eq, dist_sq_eq]
          simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_neg_eq_add]
          nlinarith [mul_nonneg ha hx]
        nlinarith [dist_nonneg (x := p) (y := planarPoint a 0),
          dist_nonneg (x := p) (y := planarPoint (-a) 0)]
      · refine ⟨?_, hp2⟩
        have hsq : dist p (planarPoint (-a) 0) ^ 2 ≤ dist p (planarPoint a 0) ^ 2 := by
          rw [dist_sq_eq, dist_sq_eq]
          simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_neg_eq_add]
          nlinarith [mul_nonneg ha (neg_nonneg.mpr hx.le)]
        nlinarith [dist_nonneg (x := p) (y := planarPoint a 0),
          dist_nonneg (x := p) (y := planarPoint (-a) 0)]
  have hdisj : Disjoint L₁ L₂ :=
    Set.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_ge (Set.mem_ofPred_eq.mp h1.2) (Set.mem_ofPred_eq.mp h2.2)
  have hL₁_cap : volume L₁ = volume (circularCap r a) := by
    have htr : L₁ = planarPoint (-a) 0 +ᵥ circularCap r a := by
      ext p
      simp only [L₁, circularCap, Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_ofPred_eq,
        Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨hp1, hx⟩
        refine ⟨p - planarPoint (-a) 0, ⟨?_, ?_⟩, add_sub_cancel _ p⟩
        · simpa [dist_eq_norm] using hp1
        · simp [hx]
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · simpa [dist_eq_norm] using hq1
        · simp only [PiLp.add_apply, planarPoint_apply_zero]
          linarith
    rw [htr, measure_vadd]
  have hL₂_cap : volume L₂ = volume (circularCap r a) := by
    let L₂_cl : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (planarPoint a 0) r ∩ {p | p 0 ≤ 0}
    have hL₂_cl_meas : MeasurableSet L₂_cl :=
      Metric.isClosed_closedBall.measurableSet.inter
        (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
          measurable_const)
    have hnull : volume L₂ = volume L₂_cl := by
      refine volume_eq_of_subset_diff_null (fun p hp ↦ ⟨hp.1, (Set.mem_ofPred_eq.mp hp.2).le⟩)
        (fun p hp ↦ le_antisymm hp.1.2 (not_lt.mp fun hlt ↦ hp.2 ⟨hp.1.1, hlt⟩))
        (volume_vertical_line 0)
    have hpre : squareSymmetry 6 ⁻¹' L₂_cl = L₁ := by
      ext p
      simp only [L₂_cl, L₁, Set.mem_preimage, squareSymmetry_six_apply, Set.mem_inter_iff,
        Metric.mem_closedBall, Set.mem_ofPred_eq, planarPoint_apply_zero]
      have hd : dist (planarPoint (-p 0) (p 1)) (planarPoint a 0) =
          dist p (planarPoint (-a) 0) := by
        have hsq : dist (planarPoint (-p 0) (p 1)) (planarPoint a 0) ^ 2 =
            dist p (planarPoint (-a) 0) ^ 2 := by
          rw [dist_sq_eq, dist_sq_eq]
          simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_neg_eq_add]
          ring
        nlinarith [dist_nonneg (x := planarPoint (-p 0) (p 1)) (y := planarPoint a 0),
          dist_nonneg (x := p) (y := planarPoint (-a) 0)]
      rw [hd]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hnull, ← (volume_preserving_squareSymmetry 6).measure_preimage
      hL₂_cl_meas.nullMeasurableSet, hpre, hL₁_cap]
  have hL₁_fin : volume L₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ r) (measure_mono Set.inter_subset_left)
  have hL₂_fin : volume L₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ r) (measure_mono Set.inter_subset_left)
  change volume.real L = 2 * volume.real (circularCap r a)
  rw [hL_eq, measureReal_union hdisj hL₂_meas hL₁_fin hL₂_fin, measureReal_def, measureReal_def,
    hL₁_cap, hL₂_cap, ← measureReal_def, two_mul]

private def triangleCap (a m : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 < a ∧ |p 1| ≤ m * p 0}

private lemma measurableSet_triangleCap (a m : ℝ) : MeasurableSet (triangleCap a m) := by
  have hp0 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hp1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  exact (measurableSet_le measurable_const hp0).inter
    ((measurableSet_lt hp0 measurable_const).inter
      (measurableSet_le hp1.norm (measurable_const.mul hp0)))

private lemma volume_triangleCap {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    volume (triangleCap a m) = ENNReal.ofReal (m * a ^ 2) := by
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Set.Ico 0 a ∧ q.2 ∈ Set.Icc (-(m * q.1)) (m * q.1)}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ico.preimage measurable_fst).inter
      ((measurableSet_le (measurable_const.mul measurable_fst).neg measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)))
  have hpre : planarMeasurableEquiv ⁻¹' T = triangleCap a m := by
    ext p
    simp only [T, triangleCap, Set.mem_preimage, planarMeasurableEquiv_apply, Set.mem_ofPred_eq,
      Set.mem_Ico, Set.mem_Icc, abs_le]
    tauto
  rw [← hpre, volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  have hsec : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' T)) =
      (Set.Ico 0 a).indicator fun x : ℝ ↦ ENNReal.ofReal (2 * m * x) := by
    ext x
    by_cases hx : x ∈ Set.Ico 0 a
    · have hsub : Prod.mk x ⁻¹' T = Set.Icc (-(m * x)) (m * x) := by
        ext y
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and]
      rw [Set.indicator_of_mem hx, hsub, Real.volume_Icc]
      congr 1
      ring
    · have hsub : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, hx, false_and, Set.mem_empty_iff_false]
      rw [Set.indicator_of_notMem hx, hsub, measure_empty]
  rw [hsec, lintegral_indicator measurableSet_Ico]
  have hae : (volume.restrict (Set.Ico 0 a)) = (volume.restrict (Set.Ioc 0 a)) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hae]
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc 0 a))] fun x : ℝ ↦ 2 * m * x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (mul_nonneg zero_le_two hm) hx.1.le
  have hint : IntegrableOn (fun x : ℝ ↦ 2 * m * x) (Set.Ioc 0 a) volume :=
    ((continuous_const.mul continuous_id).integrableOn_Ioc).congr_fun
      (fun x _ ↦ by dsimp) measurableSet_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le ha.le]
  have hderiv : ∀ x ∈ Set.uIcc 0 a, HasDerivAt (fun t : ℝ ↦ m * t ^ 2) (2 * m * x) x := by
    intro x _
    convert (hasDerivAt_pow 2 x).const_mul m using 1
    ring
  have hftc : ∫ x in (0 : ℝ)..a, 2 * m * x = m * a ^ 2 - m * 0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 a)
  rw [hftc]
  congr 1
  ring

private lemma annularSector_eq_circularCap_union_triangleCap {r a : ℝ}
    (ha0 : 0 < a) (har : a < r) :
    annularSector 0 0 r 0 (2 * Real.arccos (a / r)) =
      circularCap r a ∪ triangleCap a (Real.tan (Real.arccos (a / r))) := by
  set φ : ℝ := Real.arccos (a / r)
  set m : ℝ := Real.tan φ
  have hr0 : 0 < r := ha0.trans har
  have har_pos : 0 < a / r := div_pos ha0 hr0
  have har_lt : a / r < 1 := (div_lt_one hr0).mpr har
  have hcos : Real.cos φ = a / r := Real.cos_arccos (by linarith) har_lt.le
  have hcos_pos : 0 < Real.cos φ := by rw [hcos]; exact har_pos
  have hhalf : 2 * φ / 2 = φ := by ring
  have htan_sq : 1 + m ^ 2 = (Real.cos φ)⁻¹ ^ 2 := by
    dsimp only [m]
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
      Real.cos_sq_add_sin_sq, one_div, inv_pow]
  ext p
  simp only [mem_annularSector_iff, dist_zero_right, hhalf, unitDir_zero, sub_zero,
    Set.mem_union, circularCap, triangleCap, Set.mem_inter_iff, Metric.mem_closedBall,
    Set.mem_ofPred_eq]
  have hinner : ⟪planarPoint 1 0, p⟫_ℝ = p 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  rw [hinner]
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    have := dist_sq_eq p 0
    simpa [dist_zero_right] using this
  constructor
  · rintro ⟨_, hpr, hang⟩
    rcases le_or_gt a (p 0) with hpa | hpa
    · exact Or.inl ⟨hpr, hpa⟩
    · refine Or.inr ⟨?_, hpa, ?_⟩
      · have h0 : 0 ≤ ‖p‖ * Real.cos φ := mul_nonneg (norm_nonneg p) hcos_pos.le
        linarith
      · have h0 : 0 ≤ ‖p‖ * Real.cos φ := mul_nonneg (norm_nonneg p) hcos_pos.le
        have hp0_nn : 0 ≤ p 0 := h0.trans hang
        have hsq1 : (‖p‖ * Real.cos φ) ^ 2 ≤ p 0 ^ 2 :=
          pow_le_pow_left₀ h0 hang 2
        have hsq2 : p 1 ^ 2 ≤ (m * p 0) ^ 2 := by
          have hcos2 : 0 < Real.cos φ ^ 2 := sq_pos_of_pos hcos_pos
          have h1 : ‖p‖ ^ 2 * Real.cos φ ^ 2 ≤ p 0 ^ 2 := by
            rw [← mul_pow]
            exact hsq1
          have h2 : (p 0 ^ 2 + p 1 ^ 2) * Real.cos φ ^ 2 ≤ p 0 ^ 2 := by
            rw [← hnorm_sq]
            exact h1
          have h3 : m ^ 2 * Real.cos φ ^ 2 = 1 - Real.cos φ ^ 2 := by
            have := congrArg (· * Real.cos φ ^ 2) htan_sq
            field_simp [hcos_pos.ne'] at this
            linarith
          nlinarith
        have hφ_le : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr har_pos.le
        nlinarith [sq_abs (p 1), abs_nonneg (p 1),
          mul_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (Real.arccos_nonneg _) hφ_le)
            hp0_nn]
  · rintro (⟨hpr, hpa⟩ | ⟨hp0_nn, hpa, hp1⟩)
    · refine ⟨norm_nonneg p, hpr, ?_⟩
      calc ‖p‖ * Real.cos φ ≤ r * Real.cos φ := mul_le_mul_of_nonneg_right hpr hcos_pos.le
        _ = r * (a / r) := by rw [hcos]
        _ = a := mul_div_cancel₀ a hr0.ne'
        _ ≤ p 0 := hpa
    · have hp1_sq : p 1 ^ 2 ≤ (m * p 0) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg (p 1)) hp1 2
        rwa [sq_abs] at this
      have hnorm_le : ‖p‖ ^ 2 ≤ (p 0 * (Real.cos φ)⁻¹) ^ 2 := by
        rw [hnorm_sq, mul_pow, ← htan_sq]
        nlinarith
      have hnorm_bound : ‖p‖ ≤ p 0 * (Real.cos φ)⁻¹ := by
        nlinarith [norm_nonneg p, mul_nonneg hp0_nn (inv_nonneg.mpr hcos_pos.le)]
      have hang : ‖p‖ * Real.cos φ ≤ p 0 := by
        have := mul_le_mul_of_nonneg_right hnorm_bound hcos_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ hcos_pos.ne', mul_one] at this
      have hpr : ‖p‖ ≤ r := by
        calc ‖p‖ ≤ p 0 * (Real.cos φ)⁻¹ := hnorm_bound
          _ ≤ a * (Real.cos φ)⁻¹ := mul_le_mul_of_nonneg_right hpa.le (inv_nonneg.mpr hcos_pos.le)
          _ = a * (a / r)⁻¹ := by rw [hcos]
          _ = r := by field_simp [ha0.ne', hr0.ne']
      exact ⟨norm_nonneg p, hpr, hang⟩

private lemma volume_real_circularCap {r a : ℝ} (ha0 : 0 ≤ a) (har : a ≤ r) :
    volume.real (circularCap r a) =
      r ^ 2 * Real.arccos (a / r) - a * Real.sqrt (r ^ 2 - a ^ 2) := by
  have hr0 : 0 ≤ r := ha0.trans har
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have ha_eq : a = 0 := le_antisymm har ha0
    subst ha_eq
    have hsub : circularCap 0 0 ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp
      simpa [circularCap] using hp.1
    have hzero : volume.real (circularCap 0 0) = 0 := by
      rw [measureReal_def, measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero]
    simp [hzero]
  · rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · have heq : circularCap r 0 =
          Metric.closedBall 0 r ∩ {p | (0 : EuclideanSpace ℝ (Fin 2)) 0 ≤ p 0} := by
        simp [circularCap]
      rw [heq, volume_real_closedBall_inter_halfPlane_right 0 hr0]
      simp only [zero_div, Real.arccos_zero, zero_mul, sub_zero]
      ring
    · rcases eq_or_lt_of_le har with rfl | har_lt
      · have hsub : circularCap a a ⊆ ({planarPoint a 0} : Set (EuclideanSpace ℝ (Fin 2))) := by
          intro p hp
          rcases hp with ⟨hp1, hp2⟩
          have hp2' : a ≤ p 0 := hp2
          have hp1_dist : dist p 0 ≤ a := hp1
          have hnorm_sq : p 0 ^ 2 + p 1 ^ 2 ≤ a ^ 2 := by
            have h0 : p 0 ^ 2 + p 1 ^ 2 = dist p 0 ^ 2 := by
              have h := dist_sq_eq p 0
              simpa [dist_zero_right] using h.symm
            rw [h0]
            exact pow_le_pow_left₀ dist_nonneg hp1_dist 2
          have hp0_eq : p 0 = a := by nlinarith [sq_nonneg (p 1)]
          have hp1_eq : p 1 = 0 := by nlinarith [sq_nonneg (p 1)]
          rw [Set.mem_singleton_iff, ← planarPoint_eta p, hp0_eq, hp1_eq]
        have hzero : volume.real (circularCap a a) = 0 := by
          rw [measureReal_def, measure_mono_null hsub (measure_singleton _), ENNReal.toReal_zero]
        rw [hzero, div_self ha_pos.ne', Real.arccos_one, mul_zero, sub_self, Real.sqrt_zero,
          mul_zero, sub_zero]
      · set φ : ℝ := Real.arccos (a / r)
        set m : ℝ := Real.tan φ
        have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
        have hφ_hi : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (div_pos ha_pos hr_pos).le
        have h2φ0 : 0 ≤ 2 * φ := by linarith
        have h2φ_pi : 2 * φ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
        have hsec_vol : volume.real (annularSector 0 0 r 0 (2 * φ)) = r ^ 2 * φ := by
          rw [measureReal_annularSector 0 le_rfl hr0 h2φ0 h2φ_pi]
          ring
        have hdisj : Disjoint (circularCap r a) (triangleCap a m) :=
          Set.disjoint_left.mpr fun p h1 h2 ↦ not_lt_of_ge h1.2 h2.2.1
        have hcap_fin : volume (circularCap r a) ≠ ⊤ :=
          ne_top_of_le_ne_top (volume_closedBall_ne_top 0 r) (measure_mono Set.inter_subset_left)
        have htri_vol : volume (triangleCap a m) = ENNReal.ofReal (m * a ^ 2) :=
          volume_triangleCap ha_pos (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ0 hφ_hi)
        have htri_fin : volume (triangleCap a m) ≠ ⊤ := by
          rw [htri_vol]
          exact ENNReal.ofReal_ne_top
        have hunion_vol : volume.real (annularSector 0 0 r 0 (2 * φ)) =
            volume.real (circularCap r a) + volume.real (triangleCap a m) := by
          rw [annularSector_eq_circularCap_union_triangleCap ha_pos har_lt,
            measureReal_union hdisj (measurableSet_triangleCap a m) hcap_fin htri_fin]
        have htri_real : volume.real (triangleCap a m) = m * a ^ 2 := by
          rw [measureReal_def, htri_vol, ENNReal.toReal_ofReal
            (mul_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hφ0 hφ_hi) (sq_nonneg a))]
        have hcos : Real.cos φ = a / r :=
          Real.cos_arccos (by linarith [div_pos ha_pos hr_pos]) ((div_le_one hr_pos).mpr har)
        have hsin : Real.sin φ = Real.sqrt (1 - (a / r) ^ 2) := Real.sin_arccos _
        have hm_eq : m * a ^ 2 = a * Real.sqrt (r ^ 2 - a ^ 2) := by
          have hsqrt : Real.sqrt (1 - (a / r) ^ 2) = Real.sqrt (r ^ 2 - a ^ 2) / r := by
            have h1 : 1 - (a / r) ^ 2 = (r ^ 2 - a ^ 2) / r ^ 2 := by
              field_simp [hr_pos.ne']
            rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hr0]
          rw [show m = Real.tan φ from rfl, Real.tan_eq_sin_div_cos, hsin, hcos, hsqrt]
          field_simp [ha_pos.ne', hr_pos.ne']
        linarith

/-- **Exact real planar Lebesgue measure of a symmetric circle lens**: for `dist c₁ c₂ ≤ 2 * r`,
`volume.real (circleLens c₁ c₂ r) = circleLensArea r (dist c₁ c₂)`. -/
theorem measureReal_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hd : dist c₁ c₂ ≤ 2 * r) :
    volume.real (circleLens c₁ c₂ r) = circleLensArea r (dist c₁ c₂) := by
  set d : ℝ := dist c₁ c₂
  have hd0 : 0 ≤ d := dist_nonneg
  set a : ℝ := d / 2
  have ha0 : 0 ≤ a := div_nonneg hd0 zero_le_two
  have har : a ≤ r := by dsimp only [a]; linarith
  have hvol_eq : volume (circleLens c₁ c₂ r) =
      volume (circleLens (planarPoint (-a) 0) (planarPoint a 0) r) := by
    rw [volume_circleLens_eq_horizontal]
    change volume (circleLens 0 (planarPoint d 0) r) = _
    rw [show d = 2 * a by simp only [a]; ring, volume_circleLens_horizontal_eq_symmetric]
  rw [measureReal_def, hvol_eq, ← measureReal_def, volume_real_circleLens_symmetric ha0,
    volume_real_circularCap ha0 har, circleLensArea_def]
  have ha_div : a / r = d / (2 * r) := by simp only [a]; ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt : 2 * (a * Real.sqrt (r ^ 2 - a ^ 2)) = d / 2 * Real.sqrt (4 * r ^ 2 - d ^ 2) := by
    have h1 : 4 * r ^ 2 - d ^ 2 = 4 * (r ^ 2 - a ^ 2) := by simp only [a]; ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    simp only [a]
    ring
  rw [ha_div]
  linarith

/-- **Exact extended planar Lebesgue measure of a symmetric circle lens**: for
`dist c₁ c₂ ≤ 2 * r`,
`volume (circleLens c₁ c₂ r) = ENNReal.ofReal (circleLensArea r (dist c₁ c₂))`. -/
theorem volume_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hd : dist c₁ c₂ ≤ 2 * r) :
    volume (circleLens c₁ c₂ r) = ENNReal.ofReal (circleLensArea r (dist c₁ c₂)) := by
  rw [← measureReal_circleLens c₁ c₂ hd, ofReal_measureReal (volume_circleLens_ne_top c₁ c₂ r)]

/-- **Exact real planar Lebesgue measure of a lunar crescent**: for `dist c₁ c₂ ≤ 2 * r`,
`volume.real (Metric.closedBall c₁ r \ Metric.closedBall c₂ r)` equals
`circleCrescentArea r (dist c₁ c₂)`. -/
theorem volume_real_sdiff_circleLens (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hd : dist c₁ c₂ ≤ 2 * r) :
    volume.real (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) =
      circleCrescentArea r (dist c₁ c₂) := by
  have hr : 0 ≤ r := by linarith [dist_nonneg (x := c₁) (y := c₂)]
  have hunion : circleLens c₁ c₂ r ∪ (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) =
      Metric.closedBall c₁ r :=
    Set.inter_union_sdiff _ _
  have hdisj : Disjoint (circleLens c₁ c₂ r) (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hp2.2 hp1.2
  have hsdiff_meas : MeasurableSet (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) :=
    Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hsdiff_fin : volume (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top c₁ r) (measure_mono Set.sdiff_subset)
  have hsum : volume.real (circleLens c₁ c₂ r) +
      volume.real (Metric.closedBall c₁ r \ Metric.closedBall c₂ r) = Real.pi * r ^ 2 := by
    rw [← measureReal_union hdisj hsdiff_meas (volume_circleLens_ne_top c₁ c₂ r) hsdiff_fin,
      hunion, volume_real_closedBall_fin_two c₁ hr]
  rw [circleCrescentArea_def, ← measureReal_circleLens c₁ c₂ hd]
  linarith

private lemma dist_zero_planarPoint_zero {d : ℝ} (hd0 : 0 ≤ d) :
    dist (0 : EuclideanSpace ℝ (Fin 2)) (planarPoint d 0) = d := by
  rw [dist_zero_left]
  have hsq : ‖planarPoint d 0‖ ^ 2 = d ^ 2 := by
    have := dist_sq_eq (planarPoint d 0) 0
    simpa [dist_zero_right] using this
  nlinarith [norm_nonneg (planarPoint d 0)]

/-- Nonnegativity of `circleLensArea r d` for `0 ≤ d ≤ 2 * r`. -/
theorem circleLensArea_nonneg {r d : ℝ} (hd0 : 0 ≤ d) (hdr : d ≤ 2 * r) :
    0 ≤ circleLensArea r d := by
  have hdist := dist_zero_planarPoint_zero hd0
  rw [← hdist, ← measureReal_circleLens 0 (planarPoint d 0) (by rwa [hdist])]
  exact measureReal_nonneg

/-- Upper bound `circleLensArea r d ≤ π r^2` for `0 ≤ d ≤ 2 * r`. -/
theorem circleLensArea_le_pi_mul_sq {r d : ℝ} (hd0 : 0 ≤ d) (hdr : d ≤ 2 * r) :
    circleLensArea r d ≤ Real.pi * r ^ 2 := by
  have hr : 0 ≤ r := by linarith
  have hdist := dist_zero_planarPoint_zero hd0
  rw [← hdist, ← measureReal_circleLens 0 (planarPoint d 0) (by rwa [hdist]),
    ← volume_real_closedBall_fin_two 0 hr]
  exact measureReal_mono Set.inter_subset_left (volume_closedBall_ne_top 0 r)

end AreaDefinitions

/-! ### Derivative, Monotonicity, and Tangent Linearization Inequality -/

section Linearization

/-- **Radial derivative of `circleLensArea`**: for `0 < r` and `0 ≤ d < 2 * r`,
`d ↦ circleLensArea r d` is differentiable at `d` with derivative `-√(4 r^2 - d^2)`. -/
theorem hasDerivAt_circleLensArea {r d : ℝ} (hr : 0 < r) (hd0 : 0 ≤ d) (hdr : d < 2 * r) :
    HasDerivAt (circleLensArea r) (-Real.sqrt (4 * r ^ 2 - d ^ 2)) d := by
  set s : ℝ := Real.sqrt (4 * r ^ 2 - d ^ 2)
  have hpos : 0 < 4 * r ^ 2 - d ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 4 * r ^ 2 - d ^ 2 := Real.sq_sqrt hpos.le
  have hdiv_nn : 0 ≤ d / (2 * r) := div_nonneg hd0 (by positivity)
  have hdiv_lt : d / (2 * r) < 1 := (div_lt_one (by positivity)).mpr hdr
  have hne_neg1 : d / (2 * r) ≠ -1 := by linarith
  have hne_one : d / (2 * r) ≠ 1 := hdiv_lt.ne
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (2 * r)) (1 / (2 * r)) d := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id d).mul_const (2 * r)⁻¹
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (d / (2 * r)) ^ 2))) (d / (2 * r)) :=
    Real.hasDerivAt_arccos hne_neg1 hne_one
  have h1 := harc.comp d hdiv
  have h2 := h1.const_mul (2 * r ^ 2)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * d) d := by
    simpa using hasDerivAt_pow 2 d
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * r ^ 2 - t ^ 2) (0 - 2 * d) d :=
    (hasDerivAt_const d (4 * r ^ 2)).sub hpow
  have h4 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 * r ^ 2 - t ^ 2)) ((0 - 2 * d) / (2 * s)) d :=
    h3.sqrt hpos.ne'
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) d := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id d).mul_const (2 : ℝ)⁻¹
  have h5 : HasDerivAt (fun t : ℝ ↦ t / 2 * Real.sqrt (4 * r ^ 2 - t ^ 2))
      ((1 / 2) * s + (d / 2) * ((0 - 2 * d) / (2 * s))) d :=
    hhalf.mul h4
  have hsqrt_div : Real.sqrt (1 - (d / (2 * r)) ^ 2) = s / (2 * r) := by
    have hrew : 1 - (d / (2 * r)) ^ 2 = (4 * r ^ 2 - d ^ 2) / (2 * r) ^ 2 := by
      field_simp [hr.ne']
      ring
    rw [hrew, Real.sqrt_div hpos.le, Real.sqrt_sq (by positivity)]
  have hval : 2 * r ^ 2 * (-(1 / Real.sqrt (1 - (d / (2 * r)) ^ 2)) * (1 / (2 * r))) -
      ((1 / 2) * s + (d / 2) * ((0 - 2 * d) / (2 * s))) = -s := by
    rw [hsqrt_div]
    have h2r : (2 * r : ℝ) ≠ 0 := by positivity
    field_simp [h2r, hs_ne]
    nlinarith [hs_sq]
  rw [← hval]
  exact h2.sub h5

private lemma continuousOn_circleLensArea (r : ℝ) :
    ContinuousOn (circleLensArea r) (Set.Icc 0 (2 * r)) := by
  unfold circleLensArea
  fun_prop

/-- **Monotonicity in separation distance**: for `0 < r`, `d ↦ circleLensArea r d` is antitone
on `Set.Icc 0 (2 * r)`. -/
theorem antitoneOn_circleLensArea {r : ℝ} (hr : 0 < r) :
    AntitoneOn (circleLensArea r) (Set.Icc 0 (2 * r)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x ↦ -Real.sqrt (4 * r ^ 2 - x ^ 2))
    (convex_Icc 0 (2 * r)) (continuousOn_circleLensArea r)
    (fun x hx ↦ ?_) (fun x _ ↦ neg_nonpos.mpr (Real.sqrt_nonneg _))
  rw [interior_Icc] at hx
  exact (hasDerivAt_circleLensArea hr hx.1.le hx.2).hasDerivWithinAt

/-- **First-order tangent lower bound on lens area**: for `0 < r` and `0 ≤ d ≤ 2 * r`,
`π r^2 (1 - 2 d / (π r)) ≤ circleLensArea r d`. -/
theorem circleLensLinearApprox_le_circleLensArea {r d : ℝ} (hr : 0 < r)
    (hd0 : 0 ≤ d) (hdr : d ≤ 2 * r) :
    circleLensLinearApprox r d ≤ circleLensArea r d := by
  let g : ℝ → ℝ := fun t ↦ circleLensArea r t - (Real.pi * r ^ 2 - 2 * r * t)
  have hcont : ContinuousOn g (Set.Icc 0 (2 * r)) :=
    (continuousOn_circleLensArea r).sub
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  have hmono : MonotoneOn g (Set.Icc 0 (2 * r)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x ↦ -Real.sqrt (4 * r ^ 2 - x ^ 2) - (0 - 2 * r * 1))
      (convex_Icc 0 (2 * r)) hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have h1 := hasDerivAt_circleLensArea hr hx.1.le hx.2
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * r ^ 2 - 2 * r * t) (0 - 2 * r * 1) x :=
        (hasDerivAt_const x (Real.pi * r ^ 2)).sub ((hasDerivAt_id x).const_mul (2 * r))
      exact (h1.sub h2).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hsqrt_le : Real.sqrt (4 * r ^ 2 - x ^ 2) ≤ 2 * r := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
        exact Real.sqrt_le_sqrt (by nlinarith [hx.1])
      linarith
  have hg0 : g 0 = 0 := by
    simp only [g, circleLensArea_zero_right]
    ring
  have hle : g 0 ≤ g d :=
    hmono ⟨le_rfl, by positivity⟩ ⟨hd0, hdr⟩ hd0
  rw [hg0] at hle
  dsimp only [g] at hle
  rw [circleLensLinearApprox_eq_sub hr d]
  linarith

/-- **Tangent upper bound on lunar crescent area**: for `0 < r` and `0 ≤ d ≤ 2 * r`,
`circleCrescentArea r d ≤ 2 * r * d`. -/
theorem circleCrescentArea_le_two_mul {r d : ℝ} (hr : 0 < r) (hd0 : 0 ≤ d) (hdr : d ≤ 2 * r) :
    circleCrescentArea r d ≤ 2 * r * d := by
  have hlin := circleLensLinearApprox_le_circleLensArea hr hd0 hdr
  rw [circleLensLinearApprox_eq_sub hr d] at hlin
  rw [circleCrescentArea_def]
  linarith

end Linearization

/-! ### Concrete Geometric Witnesses -/

section Witnesses

/-- Horizontal axis lens evaluation at distance `d ∈ [0, 2 * r]`. -/
theorem measureReal_circleLens_eq_distance {r d : ℝ} (hd0 : 0 ≤ d)
    (hdr : d ≤ 2 * r) :
    volume.real (circleLens 0 (planarPoint d 0) r) = circleLensArea r d := by
  have hdist := dist_zero_planarPoint_zero hd0
  have h := measureReal_circleLens 0 (planarPoint d 0) (by rwa [hdist])
  rwa [hdist] at h

/-- Half-radius overlap witness (`d = r ≥ 0`): two disks of radius `r` at distance `r` intersect
in planar area `(2 * π / 3 - √3 / 2) * r ^ 2`. -/
theorem measureReal_circleLens_half {r : ℝ} (hr : 0 ≤ r) :
    volume.real (circleLens 0 (planarPoint r 0) r) =
      (2 * Real.pi / 3 - Real.sqrt 3 / 2) * r ^ 2 := by
  rw [measureReal_circleLens_eq_distance hr (by linarith)]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [circleLensArea_def]
    have hdiv : r / (2 * r) = 1 / 2 := by field_simp [hr_pos.ne']
    have harccos : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    have hsqrt : Real.sqrt (4 * r ^ 2 - r ^ 2) = Real.sqrt 3 * r := by
      rw [show 4 * r ^ 2 - r ^ 2 = 3 * r ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hr]
    rw [hdiv, harccos, hsqrt]
    ring

/-- Orthogonal-midpoint overlap witness (`c₁ = (0, 0)`, `c₂ = (r, r / 2)` with `r > 0`, so
`dist c₁ c₂ = r * √5 / 2`): planar lens area equals
`(2 * arccos(√5 / 4) - (√5 / 4) * √(4 - 5 / 4)) * r ^ 2`. -/
theorem measureReal_circleLens_orthogonal_midpoint {r : ℝ} (hr : 0 < r) :
    volume.real (circleLens 0 (planarPoint r (r / 2)) r) =
      (2 * Real.arccos (Real.sqrt 5 / 4) - Real.sqrt 5 / 4 * Real.sqrt (4 - 5 / 4)) * r ^ 2 := by
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) (planarPoint r (r / 2)) =
      r * Real.sqrt 5 / 2 := by
    rw [dist_zero_left]
    have hsq : ‖planarPoint r (r / 2)‖ ^ 2 = (r * Real.sqrt 5 / 2) ^ 2 := by
      have h1 : ‖planarPoint r (r / 2)‖ ^ 2 = r ^ 2 + (r / 2) ^ 2 := by
        have := dist_sq_eq (planarPoint r (r / 2)) 0
        simpa [dist_zero_right] using this
      rw [h1, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hrhs_nn : 0 ≤ r * Real.sqrt 5 / 2 := by positivity
    nlinarith [norm_nonneg (planarPoint r (r / 2))]
  have hd_le : dist (0 : EuclideanSpace ℝ (Fin 2)) (planarPoint r (r / 2)) ≤ 2 * r := by
    rw [hdist]
    have hsqrt5 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  rw [measureReal_circleLens 0 (planarPoint r (r / 2)) hd_le, hdist, circleLensArea_def]
  have hdiv : r * Real.sqrt 5 / 2 / (2 * r) = Real.sqrt 5 / 4 := by
    field_simp [hr.ne']
    ring
  have hsqrt : Real.sqrt (4 * r ^ 2 - (r * Real.sqrt 5 / 2) ^ 2) =
      r * Real.sqrt (4 - 5 / 4) := by
    have hrew : 4 * r ^ 2 - (r * Real.sqrt 5 / 2) ^ 2 = r ^ 2 * (4 - 5 / 4) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hrew, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [hdiv, hsqrt]
  ring

end Witnesses

end EuclideanGeometry
