module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.CarlesonEmbedding
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Vanishing Half-Plane Carleson Measures and Compactness of the Carleson Embedding

Defines the boundary-infinity region `Complex.vanishingCarlesonRegion` near the imaginary axis and
infinity in the open right half-plane, introduces vanishing half-plane Carleson measures
(`Complex.IsVanishingHalfPlaneCarlesonMeasure`), proves the compact-exhaustion equivalence and the
unconditional half-plane Carleson bound, establishes the Pang–Perälä–Wang characterization of
compactness of `Complex.HalfPlaneH2Space.carlesonEmbedding` via Cauchy reproducing kernels and
Arzelà–Ascoli precompactness on compact interior subsets, and provides positive and negative
witnesses separating vanishing from general half-plane Carleson measures.

## Main declarations

- Boundary-infinity region & vanishing Carleson measures:
  `Complex.vanishingCarlesonRegion`, `Complex.vanishingCarlesonRegion_def`,
  `Complex.mem_vanishingCarlesonRegion_iff`,
  `Complex.vanishingCarlesonRegion_subset_openRightHalfPlane`,
  `Complex.isOpen_vanishingCarlesonRegion`, `Complex.vanishingCarlesonRegion_mono`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure`,
  `Complex.isVanishingHalfPlaneCarlesonMeasure_def`,
  `Complex.isVanishingHalfPlaneCarlesonMeasure_iff`,
  `Complex.isVanishingHalfPlaneCarlesonMeasure_zero`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.support_compl_eq_zero`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.mono_measure`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.smul`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.add`.
- Compact-exhaustion equivalence, unconditional Carleson bound & embedding compactness:
  `Complex.isVanishingHalfPlaneCarlesonMeasure_iff_forall_isCompact`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.isHalfPlaneCarlesonMeasure`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.isLocallyFiniteMeasure`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.measure_compact_lt_top`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.of_isCompactOperator_carlesonEmbedding`,
  `Complex.HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_restrict_of_isCompact`,
  `Complex.IsVanishingHalfPlaneCarlesonMeasure.isCompactOperator_carlesonEmbedding`,
  `Complex.HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_iff`.
- Concrete witnesses:
  `Complex.isVanishingHalfPlaneCarlesonMeasure_restrict_of_isCompact`,
  `Complex.isVanishingHalfPlaneCarlesonMeasure_dirac_of_mem_openRightHalfPlane`,
  `Complex.HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_dirac`,
  `Complex.exists_isVanishingHalfPlaneCarlesonMeasure`,
  `Complex.not_isVanishingHalfPlaneCarlesonMeasure_imagAxisMeasure`,
  `Complex.HalfPlaneH2Space.not_isCompactOperator_carlesonEmbedding_imagAxisMeasure`,
  `Complex.exists_isHalfPlaneCarlesonMeasure_and_not_isVanishingHalfPlaneCarlesonMeasure`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal InnerProductSpace

namespace Complex

/-! ### 1. Boundary-Infinity Region and Vanishing Carleson Measures -/

section VanishingRegion

/-- The boundary-infinity region `S_r = {z ∈ openRightHalfPlane | z.re < r ∨ 1 / r < ‖z‖}` in the
open right half-plane near `iℝ` and `∞`. -/
def vanishingCarlesonRegion (r : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ openRightHalfPlane ∧ (z.re < r ∨ 1 / r < ‖z‖)}

/-- Definitional unfolding of `Complex.vanishingCarlesonRegion`. -/
theorem vanishingCarlesonRegion_def (r : ℝ) :
    vanishingCarlesonRegion r =
      {z : ℂ | z ∈ openRightHalfPlane ∧ (z.re < r ∨ 1 / r < ‖z‖)} := by
  rw [vanishingCarlesonRegion]

/-- Membership characterization for `Complex.vanishingCarlesonRegion`. -/
@[simp, grind =]
theorem mem_vanishingCarlesonRegion_iff {r : ℝ} {z : ℂ} :
    z ∈ vanishingCarlesonRegion r ↔ z ∈ openRightHalfPlane ∧ (z.re < r ∨ 1 / r < ‖z‖) :=
  Iff.rfl

/-- Every boundary-infinity region `vanishingCarlesonRegion r` lies inside `openRightHalfPlane`. -/
theorem vanishingCarlesonRegion_subset_openRightHalfPlane (r : ℝ) :
    vanishingCarlesonRegion r ⊆ openRightHalfPlane :=
  fun _ hz ↦ (mem_vanishingCarlesonRegion_iff.mp hz).1

/-- Every boundary-infinity region `vanishingCarlesonRegion r` is open in `ℂ`. -/
theorem isOpen_vanishingCarlesonRegion (r : ℝ) :
    IsOpen (vanishingCarlesonRegion r) :=
  isOpen_openRightHalfPlane.inter
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const continuous_norm))

/-- Monotonicity of `vanishingCarlesonRegion` on `(0, ∞)`: if `0 < r₁ ≤ r₂`, then
`vanishingCarlesonRegion r₁ ⊆ vanishingCarlesonRegion r₂`. -/
theorem vanishingCarlesonRegion_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    vanishingCarlesonRegion r₁ ⊆ vanishingCarlesonRegion r₂ := by
  intro z hz
  rcases mem_vanishingCarlesonRegion_iff.mp hz with ⟨hz_open, hre | hnorm⟩
  · exact mem_vanishingCarlesonRegion_iff.mpr ⟨hz_open, Or.inl (hre.trans_le hle)⟩
  · exact mem_vanishingCarlesonRegion_iff.mpr
      ⟨hz_open, Or.inr ((one_div_le_one_div_of_le hr₁ hle).trans_lt hnorm)⟩

end VanishingRegion

section VanishingPredicate

/-- A Borel measure `μ` on `ℂ` is a *vanishing half-plane Carleson measure* if it vanishes outside
`closedRightHalfPlane` and for every `ε > 0` there exists `r ∈ (0, 1)` such that
`μ (halfPlaneCarlesonSquare t L) ≤ ENNReal.ofReal (ε * (2 * L))` whenever `0 < L` and
`(L : ℂ) + I * (t : ℂ) ∈ vanishingCarlesonRegion r`. -/
def IsVanishingHalfPlaneCarlesonMeasure (μ : Measure ℂ) : Prop :=
  μ closedRightHalfPlaneᶜ = 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (t : ℝ) {L : ℝ}, 0 < L →
      (L : ℂ) + I * (t : ℂ) ∈ vanishingCarlesonRegion r →
        μ (halfPlaneCarlesonSquare t L) ≤ ENNReal.ofReal (ε * (2 * L))

/-- Definitional unfolding of `Complex.IsVanishingHalfPlaneCarlesonMeasure`. -/
theorem isVanishingHalfPlaneCarlesonMeasure_def (μ : Measure ℂ) :
    IsVanishingHalfPlaneCarlesonMeasure μ =
      (μ closedRightHalfPlaneᶜ = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (t : ℝ) {L : ℝ}, 0 < L →
          (L : ℂ) + I * (t : ℂ) ∈ vanishingCarlesonRegion r →
            μ (halfPlaneCarlesonSquare t L) ≤ ENNReal.ofReal (ε * (2 * L))) := by
  rw [IsVanishingHalfPlaneCarlesonMeasure]

/-- Equivalence characterization for `Complex.IsVanishingHalfPlaneCarlesonMeasure`. -/
theorem isVanishingHalfPlaneCarlesonMeasure_iff {μ : Measure ℂ} :
    IsVanishingHalfPlaneCarlesonMeasure μ ↔
      μ closedRightHalfPlaneᶜ = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (t : ℝ) {L : ℝ}, 0 < L →
          (L : ℂ) + I * (t : ℂ) ∈ vanishingCarlesonRegion r →
            μ (halfPlaneCarlesonSquare t L) ≤ ENNReal.ofReal (ε * (2 * L)) :=
  Iff.rfl

/-- The zero measure on `ℂ` is a vanishing half-plane Carleson measure. -/
theorem isVanishingHalfPlaneCarlesonMeasure_zero :
    IsVanishingHalfPlaneCarlesonMeasure (0 : Measure ℂ) :=
  ⟨by simp, fun _ _ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ _ _ ↦ by simp⟩⟩

/-- Every vanishing half-plane Carleson measure vanishes outside `closedRightHalfPlane`. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.support_compl_eq_zero {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) : μ closedRightHalfPlaneᶜ = 0 :=
  h.1

/-- Monotonicity of `IsVanishingHalfPlaneCarlesonMeasure` under measure domination (`μ₁ ≤ μ₂`). -/
theorem IsVanishingHalfPlaneCarlesonMeasure.mono_measure {μ₁ μ₂ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ₂) (hle : μ₁ ≤ μ₂) :
    IsVanishingHalfPlaneCarlesonMeasure μ₁ := by
  refine ⟨nonpos_iff_eq_zero.mp ((hle _).trans_eq h.1), fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hbound⟩ := h.2 ε hε
  exact ⟨r, hr, fun t _ hL hz ↦ (hle _).trans (hbound t hL hz)⟩

/-- Scaling a vanishing half-plane Carleson measure by `a : ℝ≥0` preserves
`IsVanishingHalfPlaneCarlesonMeasure`. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.smul {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) (a : ℝ≥0) :
    IsVanishingHalfPlaneCarlesonMeasure (a • μ) := by
  by_cases ha : a = 0
  · subst ha
    simpa using isVanishingHalfPlaneCarlesonMeasure_zero
  · have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    refine ⟨by simp [h.1], fun ε hε ↦ ?_⟩
    obtain ⟨r, hr, hbound⟩ := h.2 (ε / a) (div_pos hε ha_pos)
    refine ⟨r, hr, fun t L hL hz ↦ ?_⟩
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    calc (a : ℝ≥0∞) * μ (halfPlaneCarlesonSquare t L)
        ≤ (a : ℝ≥0∞) * ENNReal.ofReal ((ε / a) * (2 * L)) :=
          mul_le_mul_right (hbound t hL hz) (a : ℝ≥0∞)
      _ = ENNReal.ofReal ((a : ℝ) * ((ε / a) * (2 * L))) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ha_pos.le]
      _ = ENNReal.ofReal (ε * (2 * L)) := by
          rw [← mul_assoc, mul_div_cancel₀ ε ha_pos.ne']

/-- The sum of two vanishing half-plane Carleson measures is a vanishing half-plane Carleson
measure. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.add {μ₁ μ₂ : Measure ℂ}
    (h₁ : IsVanishingHalfPlaneCarlesonMeasure μ₁)
    (h₂ : IsVanishingHalfPlaneCarlesonMeasure μ₂) :
    IsVanishingHalfPlaneCarlesonMeasure (μ₁ + μ₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun ε hε ↦ ?_⟩
  obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hb₁⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hb₂⟩ := h₂.2 (ε / 2) (half_pos hε)
  let r : ℝ := min r₁ r₂
  have hr0 : 0 < r := lt_min hr₁0 hr₂0
  refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt hr₁1⟩, fun t L hL hz ↦ ?_⟩
  have hz₁ := vanishingCarlesonRegion_mono hr0 (min_le_left _ _) hz
  have hz₂ := vanishingCarlesonRegion_mono hr0 (min_le_right _ _) hz
  simp only [FunLike.coe_add, Pi.add_apply]
  calc μ₁ (halfPlaneCarlesonSquare t L) + μ₂ (halfPlaneCarlesonSquare t L)
      ≤ ENNReal.ofReal ((ε / 2) * (2 * L)) + ENNReal.ofReal ((ε / 2) * (2 * L)) :=
        add_le_add (hb₁ t hL hz₁) (hb₂ t hL hz₂)
    _ = ENNReal.ofReal (ε * (2 * L)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- **Compact-exhaustion characterization of vanishing half-plane Carleson measures**: `μ` is a
vanishing half-plane Carleson measure if and only if `μ closedRightHalfPlaneᶜ = 0` and for every
`ε > 0` there is a compact subset `K ⊆ openRightHalfPlane` outside which Carleson squares have
measure at most `ε * (2 * L)`. -/
theorem isVanishingHalfPlaneCarlesonMeasure_iff_forall_isCompact {μ : Measure ℂ} :
    IsVanishingHalfPlaneCarlesonMeasure μ ↔
      μ closedRightHalfPlaneᶜ = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ openRightHalfPlane ∧
          ∀ (t : ℝ) {L : ℝ}, 0 < L → (L : ℂ) + I * (t : ℂ) ∉ K →
            μ (halfPlaneCarlesonSquare t L) ≤ ENNReal.ofReal (ε * (2 * L)) := by
  refine ⟨fun h ↦ ⟨h.1, fun ε hε ↦ ?_⟩, fun ⟨hsupp, hK⟩ ↦ ⟨hsupp, fun ε hε ↦ ?_⟩⟩
  · obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := h.2 ε hε
    let K : Set ℂ := {z : ℂ | r ≤ z.re ∧ ‖z‖ ≤ 1 / r}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)
    have hK_comp : IsCompact K :=
      IsCompact.of_isClosed_subset (isCompact_closedBall 0 (1 / r)) hK_closed fun z hz ↦ by
        simpa [mem_closedBall, dist_zero_right] using hz.2
    have hK_sub : K ⊆ openRightHalfPlane := fun z hz ↦
      mem_openRightHalfPlane_iff.mpr (hr0.trans_le hz.1)
    refine ⟨K, hK_comp, hK_sub, fun t L hL hz ↦ hbound t hL ?_⟩
    have hz_open : (L : ℂ) + I * (t : ℂ) ∈ openRightHalfPlane := by
      simp [mem_openRightHalfPlane_iff, hL]
    have hnot : ¬ (r ≤ ((L : ℂ) + I * (t : ℂ)).re ∧ ‖(L : ℂ) + I * (t : ℂ)‖ ≤ 1 / r) := hz
    rw [not_and_or, not_le, not_le] at hnot
    exact mem_vanishingCarlesonRegion_iff.mpr ⟨hz_open, hnot⟩
  · obtain ⟨K, hK_comp, hK_sub, hbound⟩ := hK ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t _ hL _ ↦ hbound t hL (notMem_empty _)⟩
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        hK_comp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, _, hz₁_max⟩ :=
        hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_pos : 0 < z₀.re := mem_openRightHalfPlane_iff.mp (hK_sub hz₀_mem)
      let r : ℝ := min (1 / 2) (min z₀.re ((‖z₁‖ + 1)⁻¹))
      have hr0 : 0 < r := by positivity
      refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt (by norm_num)⟩, fun t L hL hz ↦ hbound t hL ?_⟩
      intro hzK
      rcases (mem_vanishingCarlesonRegion_iff.mp hz).2 with hre | hnorm
      · have hr_le : r ≤ z₀.re := (min_le_right _ _).trans (min_le_left _ _)
        have hmin : z₀.re ≤ ((L : ℂ) + I * (t : ℂ)).re := hz₀_min hzK
        linarith
      · have hr_le : r ≤ (‖z₁‖ + 1)⁻¹ :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hinv : ‖z₁‖ + 1 ≤ 1 / r := by
          rw [one_div, le_inv_comm₀ (by positivity) hr0]
          exact hr_le
        have hmax : ‖(L : ℂ) + I * (t : ℂ)‖ ≤ ‖z₁‖ := hz₁_max hzK
        linarith

/-- **Unconditional half-plane Carleson bound**: every vanishing half-plane Carleson measure is a
half-plane Carleson measure. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.isHalfPlaneCarlesonMeasure {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) : IsHalfPlaneCarlesonMeasure μ := by
  obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := h.2 1 zero_lt_one
  let M₀ : ℝ := 2 / r
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_mem : (M₀ : ℂ) + I * ((0 : ℝ) : ℂ) ∈ vanishingCarlesonRegion r := by
    rw [mem_vanishingCarlesonRegion_iff]
    refine ⟨by simp [mem_openRightHalfPlane_iff, hM₀_pos], Or.inr ?_⟩
    simp only [ofReal_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg hM₀_pos.le]
    exact div_lt_div_of_pos_right one_lt_two hr0
  have hQ₀ : μ (halfPlaneCarlesonSquare 0 M₀) ≤ ENNReal.ofReal (4 / r) := by
    simpa [M₀, show (1 : ℝ) * (2 * (2 / r)) = 4 / r by ring] using hbound 0 hM₀_pos hM₀_mem
  let C : ℝ≥0 := max 1 (Real.toNNReal (2 / r ^ 2))
  rw [isHalfPlaneCarlesonMeasure_iff]
  refine ⟨C, isHalfPlaneCarlesonMeasureWith_iff.mpr ⟨h.1, fun t L hL ↦ ?_⟩⟩
  let z : ℂ := (L : ℂ) + I * (t : ℂ)
  by_cases hz : z ∈ vanishingCarlesonRegion r
  · calc μ (halfPlaneCarlesonSquare t L)
        ≤ ENNReal.ofReal (1 * (2 * L)) := hbound t hL hz
      _ = (1 : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by rw [one_mul, one_mul]
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L) :=
          mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _
  · have hz_open : z ∈ openRightHalfPlane := by
      simp [z, mem_openRightHalfPlane_iff, hL]
    have hnot : ¬ (z.re < r ∨ 1 / r < ‖z‖) := fun hor ↦
      hz (mem_vanishingCarlesonRegion_iff.mpr ⟨hz_open, hor⟩)
    rw [not_or, not_lt, not_lt] at hnot
    have hz_re : z.re = L := by simp [z]
    have hz_im : z.im = t := by simp [z]
    have hL_ge : r ≤ L := by linarith [hnot.1]
    have hL_le : L ≤ 1 / r := by
      have := Complex.re_le_norm z
      linarith [hnot.2]
    have ht_le : |t| ≤ 1 / r := by
      have := Complex.abs_im_le_norm z
      rw [hz_im] at this
      exact this.trans hnot.2
    have hsub : halfPlaneCarlesonSquare t L ⊆ halfPlaneCarlesonSquare 0 M₀ := by
      intro s hs
      rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨hs0, hs_re, hs_im1, hs_im2⟩
      refine mem_halfPlaneCarlesonSquare_iff.mpr ⟨hs0, ?_, ?_, ?_⟩
      · have : 1 / r ≤ M₀ := by
          dsimp [M₀]
          exact div_le_div_of_nonneg_right one_le_two hr0.le
        linarith
      · have ht1 : -(1 / r) ≤ t := (abs_le.mp ht_le).1
        have hM : M₀ = 1 / r + 1 / r := by dsimp [M₀]; ring
        linarith
      · have ht2 : t ≤ 1 / r := (abs_le.mp ht_le).2
        have hM : M₀ = 1 / r + 1 / r := by dsimp [M₀]; ring
        linarith
    have h4r : 4 / r ≤ (2 / r ^ 2) * (2 * L) := by
      calc 4 / r = (2 / r ^ 2) * (2 * r) := by field_simp [hr0.ne']; ring
        _ ≤ (2 / r ^ 2) * (2 * L) := by gcongr
    calc μ (halfPlaneCarlesonSquare t L)
        ≤ μ (halfPlaneCarlesonSquare 0 M₀) := measure_mono hsub
      _ ≤ ENNReal.ofReal (4 / r) := hQ₀
      _ ≤ ENNReal.ofReal ((2 / r ^ 2) * (2 * L)) := ENNReal.ofReal_le_ofReal h4r
      _ = (Real.toNNReal (2 / r ^ 2) : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
          rw [ENNReal.ofReal_mul (by positivity)]; rfl
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L) :=
          mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _

/-- Every vanishing half-plane Carleson measure is locally finite on `ℂ`. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.isLocallyFiniteMeasure {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) : IsLocallyFiniteMeasure μ :=
  let ⟨_, hC⟩ := isHalfPlaneCarlesonMeasure_iff.mp h.isHalfPlaneCarlesonMeasure
  hC.isLocallyFiniteMeasure

/-- Every compact subset of `ℂ` has finite measure under a vanishing half-plane Carleson measure. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.measure_compact_lt_top {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) {K : Set ℂ} (hK : IsCompact K) :
    μ K < ⊤ := by
  have := h.isLocallyFiniteMeasure
  exact hK.measure_lt_top

end VanishingPredicate

/-! ### 2. Pang–Perälä–Wang Compactness Characterization of `carlesonEmbedding` -/

section Necessity

private lemma normalizedReproducingKernel_canonicalExt {w s : ℂ} (hw : w ∈ openRightHalfPlane)
    (hs : s ∈ closedRightHalfPlane) :
    HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.normalizedReproducingKernel w) s =
      ((Real.sqrt (2 * w.re) : ℝ) : ℂ) * (s + star w)⁻¹ := by
  have hne : ∀ z ∈ closedRightHalfPlane, z + star w ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, Complex.star_def, conj_re, zero_re] at hre
    linarith [mem_closedRightHalfPlane_iff.mp hz, mem_openRightHalfPlane_iff.mp hw]
  refine HalfPlaneH2Space.canonicalExt_eq_of_continuousOn _
    (G := fun z : ℂ ↦ ((Real.sqrt (2 * w.re) : ℝ) : ℂ) * (z + star w)⁻¹)
    (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).inv₀ hne))
    (fun z hz ↦ ?_) hs
  rw [← HalfPlaneH2Space.inner_reproducingKernel_left hz, ← inner_conj_symm,
    HalfPlaneH2Space.inner_normalizedReproducingKernel_left hw,
    HalfPlaneH2Space.reproducingKernel_eval hz hw]
  simp [add_comm]

private lemma exists_vanishingCarlesonRegion_finset_lt {α : Type*} (s : Finset α)
    (G : α → HalfPlaneH2Space) {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ a ∈ s, ∀ w ∈ vanishingCarlesonRegion r,
      ‖⟪HalfPlaneH2Space.normalizedReproducingKernel w, G a⟫_ℂ‖ < η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | @insert a₀ s' _ ih =>
    obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hb₁⟩ :=
      HalfPlaneH2Space.exists_norm_inner_normalizedReproducingKernel_lt (G a₀) hη
    obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hb₂⟩ := ih
    let r : ℝ := min r₁ r₂
    have hr0 : 0 < r := lt_min hr₁0 hr₂0
    refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt hr₁1⟩, fun a ha w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has'
    · have hw₁ := vanishingCarlesonRegion_mono hr0 (min_le_left _ _) hw
      rcases mem_vanishingCarlesonRegion_iff.mp hw₁ with ⟨hw_open, hhor⟩
      exact hb₁ w hw_open hhor
    · exact hb₂ a has' w (vanishingCarlesonRegion_mono hr0 (min_le_right _ _) hw)

/-- **Necessity in the Pang–Perälä–Wang compactness theorem**: if `μ` is a half-plane Carleson
measure whose Carleson embedding `HalfPlaneH2Space.carlesonEmbedding hμ` is a compact linear
operator, then `μ` is a vanishing half-plane Carleson measure. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.of_isCompactOperator_carlesonEmbedding {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ)
    (hcomp : IsCompactOperator (HalfPlaneH2Space.carlesonEmbedding hμ)) :
    IsVanishingHalfPlaneCarlesonMeasure μ := by
  classical
  refine ⟨hμ.support_compl_eq_zero, fun ε hε ↦ ?_⟩
  let J := HalfPlaneH2Space.carlesonEmbedding hμ
  let δ : ℝ := min 1 (ε / (68 * (‖J‖ + 1)))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hJK⟩ := hcomp.image_closedBall_subset_compact 1
  have htb : TotallyBounded (J '' closedBall 0 1) := hK_comp.totallyBounded.subset hJK
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ_pos
  have hlift : ∀ y : t, ∃ F ∈ closedBall (0 : HalfPlaneH2Space) 1, J F = y.val :=
    fun y ↦ ht_sub y.property
  choose F _ hF_eq using hlift
  obtain ⟨r₀, ⟨hr₀0, hr₀1⟩, hr₀_bound⟩ :=
    exists_vanishingCarlesonRegion_finset_lt (ht_fin.toFinset)
      (fun y : Lp ℂ 2 μ ↦ if hy : y ∈ t then J.adjoint (J (F ⟨y, hy⟩)) else 0)
      (by positivity : 0 < ε / 34)
  have hnorm_J_lt : ∀ w ∈ vanishingCarlesonRegion r₀,
      ‖J (HalfPlaneH2Space.normalizedReproducingKernel w)‖ ^ 2 < ε / 17 := by
    intro w hw
    have hw_open : w ∈ openRightHalfPlane := vanishingCarlesonRegion_subset_openRightHalfPlane r₀ hw
    let u := HalfPlaneH2Space.normalizedReproducingKernel w
    have hu_norm : ‖u‖ = 1 := HalfPlaneH2Space.norm_normalizedReproducingKernel hw_open
    have hu_mem : J u ∈ J '' closedBall 0 1 :=
      ⟨u, by simp [mem_closedBall, dist_zero_right, hu_norm], rfl⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := mem_iUnion₂.mp (ht_cov hu_mem)
    have hy_fin : y ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hy_mem
    let F_y := F ⟨y, hy_mem⟩
    have hJF : J F_y = y := hF_eq ⟨y, hy_mem⟩
    have hdiff_lt : ‖J u - J F_y‖ < δ := by
      simpa [dist_eq_norm, hJF] using hy_dist
    have hinner_lt : ‖⟪u, J.adjoint (J F_y)⟫_ℂ‖ < ε / 34 := by
      have := hr₀_bound y hy_fin w hw
      simpa [hy_mem, F_y] using this
    have hsq_eq : ‖J u‖ ^ 2 = ‖⟪J u, J u⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.norm_real, ← Complex.ofReal_pow]
    have hsplit : ⟪J u, J u⟫_ℂ = ⟪J u, J u - J F_y⟫_ℂ + ⟪J u, J F_y⟫_ℂ := by
      rw [← inner_add_right, sub_add_cancel]
    have hterm1 : ‖⟪J u, J u - J F_y⟫_ℂ‖ ≤ ε / 68 := by
      have hJu : ‖J u‖ ≤ ‖J‖ := by
        simpa [hu_norm] using J.le_opNorm u
      have hδ_le : δ ≤ ε / (68 * (‖J‖ + 1)) := min_le_right _ _
      calc ‖⟪J u, J u - J F_y⟫_ℂ‖
          ≤ ‖J u‖ * ‖J u - J F_y‖ := norm_inner_le_norm _ _
        _ ≤ (‖J‖ + 1) * δ := by
            refine mul_le_mul (by linarith) hdiff_lt.le (norm_nonneg _) (by positivity)
        _ ≤ (‖J‖ + 1) * (ε / (68 * (‖J‖ + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = ε / 68 := by
            have hJ1 : ‖J‖ + 1 ≠ 0 := by positivity
            field_simp [hJ1]
    have hterm2 : ‖⟪J u, J F_y⟫_ℂ‖ < ε / 34 := by
      rwa [← ContinuousLinearMap.adjoint_inner_right]
    rw [hsq_eq, hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  let r : ℝ := r₀ / 2
  refine ⟨r, ⟨by positivity, by dsimp [r]; linarith⟩, fun t L hL hz ↦ ?_⟩
  let w : ℂ := ((2 * L : ℝ) : ℂ) + I * (t : ℂ)
  have hw_re : w.re = 2 * L := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hw_open : w ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff, hw_re]
    positivity
  have hw_mem : w ∈ vanishingCarlesonRegion r₀ := by
    rw [mem_vanishingCarlesonRegion_iff]
    refine ⟨hw_open, ?_⟩
    rcases (mem_vanishingCarlesonRegion_iff.mp hz).2 with hre | hnorm
    · left
      have hz_re : ((L : ℂ) + I * (t : ℂ)).re = L := by simp
      linarith [show r = r₀ / 2 from rfl]
    · right
      have hnorm_le : ‖(L : ℂ) + I * (t : ℂ)‖ ≤ ‖w‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [Complex.normSq_apply, Complex.normSq_apply, hw_re, hw_im]
        have hz_re : ((L : ℂ) + I * (t : ℂ)).re = L := by simp
        have hz_im : ((L : ℂ) + I * (t : ℂ)).im = t := by simp
        rw [hz_re, hz_im]
        nlinarith
      have hinv_lt : 1 / r₀ < 1 / r :=
        one_div_lt_one_div_of_lt (by positivity) (by dsimp [r]; linarith)
      exact (hinv_lt.trans hnorm).trans_le hnorm_le
  let u := HalfPlaneH2Space.normalizedReproducingKernel w
  have hint_lt : ∫ s : ℂ, ‖HalfPlaneH2Space.canonicalExt u s‖ ^ 2 ∂μ < ε / 17 := by
    rw [← HalfPlaneH2Space.norm_carlesonEmbedding_sq_eq_integral hμ u]
    exact hnorm_J_lt w hw_mem
  have hlower : ∀ s ∈ halfPlaneCarlesonSquare t L,
      ENNReal.ofReal (4 / (17 * L)) ≤
        ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt u s‖ ^ 2) := by
    intro s hs
    have hs_closed : s ∈ closedRightHalfPlane :=
      halfPlaneCarlesonSquare_subset_closedRightHalfPlane t L hs
    rw [show u = HalfPlaneH2Space.normalizedReproducingKernel w from rfl,
      normalizedReproducingKernel_canonicalExt hw_open hs_closed]
    rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨hs0, hs_re, hs_im1, hs_im2⟩
    have hre_bound : 0 ≤ (s + star w).re ∧ (s + star w).re ≤ 4 * L := by
      simp only [add_re, Complex.star_def, conj_re, hw_re]
      exact ⟨by linarith, by linarith⟩
    have him_bound : |(s + star w).im| ≤ L := by
      simp only [add_im, Complex.star_def, conj_im, hw_im]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnsq_le : Complex.normSq (s + star w) ≤ 17 * L ^ 2 := by
      rw [Complex.normSq_apply]
      have h1 : (s + star w).re * (s + star w).re ≤ (4 * L) ^ 2 := by
        rw [← sq]; exact pow_le_pow_left₀ hre_bound.1 hre_bound.2 2
      have h2 : (s + star w).im * (s + star w).im ≤ L ^ 2 := by
        rw [← sq, ← sq_abs (s + star w).im]
        exact pow_le_pow_left₀ (abs_nonneg _) him_bound 2
      linarith
    have hnsq_pos : 0 < Complex.normSq (s + star w) := by
      rw [Complex.normSq_pos]
      intro h0
      have hre0' := congrArg Complex.re h0
      simp only [add_re, Complex.star_def, conj_re, hw_re, zero_re] at hre0'
      linarith
    have hval : ‖((Real.sqrt (2 * w.re) : ℝ) : ℂ) * (s + star w)⁻¹‖ ^ 2 =
        (4 * L) * (Complex.normSq (s + star w))⁻¹ := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by rw [hw_re]; positivity), hw_re, show 2 * (2 * L) = 4 * L by ring,
        norm_inv, inv_pow, Complex.sq_norm]
    rw [hval]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 4 / (17 * L)
        = (4 * L) * (17 * L ^ 2)⁻¹ := by field_simp [hL.ne']
      _ ≤ (4 * L) * (Complex.normSq (s + star w))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hnsq_pos hnsq_le) (by positivity)
  have hint_sq := HalfPlaneH2Space.integrable_canonicalExt_sq_of_isHalfPlaneCarlesonMeasure hμ u
  have hprod_le : ENNReal.ofReal (4 / (17 * L)) * μ (halfPlaneCarlesonSquare t L) ≤
      ENNReal.ofReal (ε / 17) := by
    calc ENNReal.ofReal (4 / (17 * L)) * μ (halfPlaneCarlesonSquare t L)
        = ∫⁻ _ in halfPlaneCarlesonSquare t L, ENNReal.ofReal (4 / (17 * L)) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ s in halfPlaneCarlesonSquare t L,
            ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt u s‖ ^ 2) ∂μ :=
          setLIntegral_mono_ae' (measurableSet_halfPlaneCarlesonSquare t L) (ae_of_all _ hlower)
      _ ≤ ∫⁻ s : ℂ, ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt u s‖ ^ 2) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ s : ℂ, ‖HalfPlaneH2Space.canonicalExt u s‖ ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (ε / 17) := ENNReal.ofReal_le_ofReal hint_lt.le
  have hmul := mul_le_mul_right hprod_le (ENNReal.ofReal ((17 * L) / 4))
  have hpos : (0 : ℝ) < 4 / (17 * L) := by positivity
  have hpos' : (0 : ℝ) < (17 * L) / 4 := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpos'.le,
    show ((17 * L) / 4) * (4 / (17 * L)) = 1 by field_simp [hL.ne'],
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hpos'.le] at hmul
  exact hmul.trans (ENNReal.ofReal_le_ofReal (by nlinarith))

end Necessity

section Sufficiency

private lemma norm_Lp_sq_eq_integral {μ : Measure ℂ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ z : ℂ, ‖f z‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun z : ℂ ↦ ⟪f z, f z⟫_ℂ) =
      fun z : ℂ ↦ ((‖f z‖ ^ 2 : ℝ) : ℂ) by ext z; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h

private lemma norm_reproducingKernel_sub_sq_le {s s' : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ s.re) (hs' : δ ≤ s'.re) :
    ‖HalfPlaneH2Space.reproducingKernel s - HalfPlaneH2Space.reproducingKernel s'‖ ^ 2 ≤
      (2 * δ ^ 3)⁻¹ * ‖s - s'‖ ^ 2 := by
  have hs_open : s ∈ openRightHalfPlane := mem_openRightHalfPlane_iff.mpr (hδ.trans_le hs)
  have hs'_open : s' ∈ openRightHalfPlane := mem_openRightHalfPlane_iff.mpr (hδ.trans_le hs')
  let k := HalfPlaneH2Space.reproducingKernel s - HalfPlaneH2Space.reproducingKernel s'
  have hinner : ((‖k‖ ^ 2 : ℝ) : ℂ) =
      ((s + star s)⁻¹ + (s' + star s')⁻¹) - ((s + star s')⁻¹ + (s' + star s)⁻¹) := by
    have h0 : ((‖k‖ ^ 2 : ℝ) : ℂ) = ⟪k, k⟫_ℂ := by
      simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rw [h0]
    simp only [k, inner_sub_left, inner_sub_right,
      HalfPlaneH2Space.inner_reproducingKernel_left hs_open,
      HalfPlaneH2Space.inner_reproducingKernel_left hs'_open,
      HalfPlaneH2Space.reproducingKernel_eval hs_open hs_open,
      HalfPlaneH2Space.reproducingKernel_eval hs_open hs'_open,
      HalfPlaneH2Space.reproducingKernel_eval hs'_open hs_open,
      HalfPlaneH2Space.reproducingKernel_eval hs'_open hs'_open]
    ring
  set a : ℂ := s + star s with ha_def
  set b : ℂ := s' + star s' with hb_def
  set c : ℂ := s + star s' with hc_def
  set d : ℂ := s' + star s with hd_def
  have ha_norm : 2 * δ ≤ ‖a‖ := by
    have hre : 2 * δ ≤ a.re := by simp only [ha_def, add_re, Complex.star_def, conj_re]; linarith
    exact hre.trans (Complex.re_le_norm a)
  have hb_norm : 2 * δ ≤ ‖b‖ := by
    have hre : 2 * δ ≤ b.re := by simp only [hb_def, add_re, Complex.star_def, conj_re]; linarith
    exact hre.trans (Complex.re_le_norm b)
  have hc_norm : 2 * δ ≤ ‖c‖ := by
    have hre : 2 * δ ≤ c.re := by simp only [hc_def, add_re, Complex.star_def, conj_re]; linarith
    exact hre.trans (Complex.re_le_norm c)
  have hd_norm : 2 * δ ≤ ‖d‖ := by
    have hre : 2 * δ ≤ d.re := by simp only [hd_def, add_re, Complex.star_def, conj_re]; linarith
    exact hre.trans (Complex.re_le_norm d)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
  have halg : (a⁻¹ + b⁻¹) - (c⁻¹ + d⁻¹) =
      ((a + b) * (s - s') * (star s - star s')) / (a * b * c * d) := by
    field_simp [ha0, hb0, hc0, hd0]
    rw [ha_def, hb_def, hc_def, hd_def]
    ring
  have hab_norm : ‖a + b‖ ≤ 2 * ‖c‖ := by
    have hab_eq : a + b = ((2 * c.re : ℝ) : ℂ) := by
      rw [ha_def, hb_def, hc_def]
      apply Complex.ext <;> simp; ring
    have hc_re_pos : 0 ≤ c.re := by
      simp only [hc_def, add_re, Complex.star_def, conj_re]; linarith
    rw [hab_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Complex.re_le_norm c]
  have hstar_norm : ‖star s - star s'‖ = ‖s - s'‖ := by
    rw [← star_sub, norm_star]
  have hnorm_lhs : ‖((‖k‖ ^ 2 : ℝ) : ℂ)‖ = ‖k‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hbound := congrArg Norm.norm hinner
  rw [hnorm_lhs, show ((s + star s)⁻¹ + (s' + star s')⁻¹) - ((s + star s')⁻¹ + (s' + star s)⁻¹) =
      (a⁻¹ + b⁻¹) - (c⁻¹ + d⁻¹) from rfl, halg, norm_div, norm_mul, norm_mul,
    hstar_norm, norm_mul, norm_mul, norm_mul] at hbound
  have hnum : ‖a + b‖ * ‖s - s'‖ * ‖s - s'‖ ≤ 2 * ‖c‖ * ‖s - s'‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab_norm (norm_nonneg _)) (norm_nonneg _)
  have hden : (2 * δ) ^ 3 * ‖c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
    have h1 : (2 * δ) * (2 * δ) ≤ ‖a‖ * ‖b‖ :=
      mul_le_mul ha_norm hb_norm (by positivity) (norm_nonneg _)
    have h2 : (2 * δ) ^ 3 ≤ ‖a‖ * ‖b‖ * ‖d‖ := by
      calc (2 * δ) ^ 3 = ((2 * δ) * (2 * δ)) * (2 * δ) := by ring
        _ ≤ (‖a‖ * ‖b‖) * ‖d‖ := mul_le_mul h1 hd_norm (by positivity) (by positivity)
    calc (2 * δ) ^ 3 * ‖c‖ ≤ (‖a‖ * ‖b‖ * ‖d‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by ring
  rw [hbound]
  calc (‖a + b‖ * ‖s - s'‖ * ‖s - s'‖) / (‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
      ≤ (2 * ‖c‖ * ‖s - s'‖ ^ 2) / ((2 * δ) ^ 3 * ‖c‖) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (4 * δ ^ 3)⁻¹ * ‖s - s'‖ ^ 2 := by
        have hc_pos : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
        field_simp [hc_pos, hδ.ne']
        ring
    _ ≤ (2 * δ ^ 3)⁻¹ * ‖s - s'‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (sq_nonneg _)
        nlinarith [pow_pos hδ 3]

private lemma norm_eval_le_of_re_ge {E : Set ℂ} (hE_sub : E ⊆ openRightHalfPlane) {δ : ℝ}
    (hδ : 0 < δ) (hδ_le : ∀ s ∈ E, δ ≤ s.re) (F : HalfPlaneH2Space) (s : E) :
    ‖HalfPlaneH2Space.eval F s.val‖ ≤ (Real.sqrt (2 * δ))⁻¹ * ‖F‖ := by
  have hs_open : s.val ∈ openRightHalfPlane := hE_sub s.property
  rw [← HalfPlaneH2Space.evalCLM_apply hs_open F]
  calc ‖HalfPlaneH2Space.evalCLM s.val F‖
      ≤ ‖HalfPlaneH2Space.evalCLM s.val‖ * ‖F‖ := (HalfPlaneH2Space.evalCLM s.val).le_opNorm F
    _ = (Real.sqrt (2 * s.val.re))⁻¹ * ‖F‖ := by rw [HalfPlaneH2Space.norm_evalCLM hs_open]
    _ ≤ (Real.sqrt (2 * δ))⁻¹ * ‖F‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by linarith [hδ_le s.val s.property]))

private def compactEvalBCF {E : Set ℂ} (hE_sub : E ⊆ openRightHalfPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : ∀ s ∈ E, δ ≤ s.re) : HalfPlaneH2Space →L[ℂ] (E →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s : E ↦ HalfPlaneH2Space.eval F s.val)
        ((HalfPlaneH2Space.differentiableOn_eval F).continuousOn.mono hE_sub |>.comp_continuous
          continuous_subtypeVal fun s ↦ s.property)
        ((Real.sqrt (2 * δ))⁻¹ * ‖F‖)
        (norm_eval_le_of_re_ge hE_sub hδ hδ_le F)
      map_add' := fun F G ↦ by
        ext s
        simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          HalfPlaneH2Space.eval_add _ _ (hE_sub s.property)]
      map_smul' := fun c F ↦ by
        ext s
        simp [BoundedContinuousFunction.coe_ofNormedAddCommGroup,
          HalfPlaneH2Space.eval_smul] }
    ((Real.sqrt (2 * δ))⁻¹) fun F ↦
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity)
        (norm_eval_le_of_re_ge hE_sub hδ hδ_le F)

private lemma isCompactOperator_compactEvalBCF {E : Set ℂ} (hE : IsCompact E)
    (hE_sub : E ⊆ openRightHalfPlane) {δ : ℝ} (hδ : 0 < δ) (hδ_le : ∀ s ∈ E, δ ≤ s.re) :
    IsCompactOperator (compactEvalBCF hE_sub hδ hδ_le) := by
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let R := compactEvalBCF hE_sub hδ hδ_le
  rw [show IsCompactOperator R ↔ IsCompact (closure (R '' closedBall 0 1)) from
    isCompactOperator_iff_isCompact_closure_image_closedBall (R : HalfPlaneH2Space →ₗ[ℂ] E →ᵇ ℂ)
      zero_lt_one]
  let Q : Set ℂ := closedBall 0 ((Real.sqrt (2 * δ))⁻¹)
  refine BoundedContinuousFunction.arzela_ascoli Q (isCompact_closedBall _ _)
    (R '' closedBall 0 1) ?_ ?_
  · rintro _ s ⟨F, hF, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hF ⊢
    exact (BoundedContinuousFunction.norm_coe_le_norm (R F) s).trans
      ((R.le_opNorm F).trans
        (by
          have hnorm : ‖R‖ ≤ (Real.sqrt (2 * δ))⁻¹ :=
            LinearMap.mkContinuous_norm_le _ (by positivity) _
          calc ‖R‖ * ‖F‖ ≤ (Real.sqrt (2 * δ))⁻¹ * 1 :=
                mul_le_mul hnorm hF (norm_nonneg _) (by positivity)
            _ = (Real.sqrt (2 * δ))⁻¹ := mul_one _))
  · let L : ℝ := (Real.sqrt (2 * δ ^ 3))⁻¹
    have hL_pos : 0 < L := by positivity
    have hlip : ∀ g : ↥(R '' closedBall 0 1), ∀ s s' : E,
        dist (g.val s) (g.val s') ≤ L * dist s s' := by
      rintro ⟨_, F, hF, rfl⟩ s s'
      rw [mem_closedBall, dist_zero_right] at hF
      have hs_open : s.val ∈ openRightHalfPlane := hE_sub s.property
      have hs'_open : s'.val ∈ openRightHalfPlane := hE_sub s'.property
      have heval : (R F) s - (R F) s' =
          ⟪HalfPlaneH2Space.reproducingKernel s.val -
            HalfPlaneH2Space.reproducingKernel s'.val, F⟫_ℂ := by
        change HalfPlaneH2Space.eval F s.val - HalfPlaneH2Space.eval F s'.val = _
        rw [inner_sub_left, HalfPlaneH2Space.inner_reproducingKernel_left hs_open,
          HalfPlaneH2Space.inner_reproducingKernel_left hs'_open]
      rw [dist_eq_norm, heval]
      have hcs : ‖⟪HalfPlaneH2Space.reproducingKernel s.val -
          HalfPlaneH2Space.reproducingKernel s'.val, F⟫_ℂ‖ ≤
          ‖HalfPlaneH2Space.reproducingKernel s.val -
            HalfPlaneH2Space.reproducingKernel s'.val‖ := by
        calc ‖⟪HalfPlaneH2Space.reproducingKernel s.val -
              HalfPlaneH2Space.reproducingKernel s'.val, F⟫_ℂ‖
            ≤ ‖HalfPlaneH2Space.reproducingKernel s.val -
                HalfPlaneH2Space.reproducingKernel s'.val‖ * ‖F‖ := norm_inner_le_norm _ _
          _ ≤ ‖HalfPlaneH2Space.reproducingKernel s.val -
                HalfPlaneH2Space.reproducingKernel s'.val‖ * 1 :=
              mul_le_mul_of_nonneg_left hF (norm_nonneg _)
          _ = _ := mul_one _
      have hsq := norm_reproducingKernel_sub_sq_le hδ
        (hδ_le s.val s.property) (hδ_le s'.val s'.property)
      have hrt : ‖HalfPlaneH2Space.reproducingKernel s.val -
          HalfPlaneH2Space.reproducingKernel s'.val‖ ≤ L * ‖s.val - s'.val‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]
      exact hcs.trans (by simpa [Subtype.dist_eq, dist_eq_norm] using hrt)
    intro s
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [Metric.nhds_basis_ball.eventually_iff]
    refine ⟨ε / L, div_pos hε hL_pos, fun s' hs' g ↦ ?_⟩
    rw [mem_ball, dist_comm] at hs'
    calc dist (g.val s) (g.val s')
        ≤ L * dist s s' := hlip g s s'
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hs' hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private def extendZeroFun {E : Set ℂ} (g : E →ᵇ ℂ) : ℂ → ℂ :=
  Function.extend (Subtype.val : E → ℂ) g (fun _ ↦ 0)

private lemma extendZeroFun_of_mem {E : Set ℂ} (g : E →ᵇ ℂ) {z : ℂ} (hz : z ∈ E) :
    extendZeroFun g z = g ⟨z, hz⟩ :=
  Subtype.val_injective.extend_apply g (fun _ ↦ 0) ⟨z, hz⟩

private lemma extendZeroFun_of_notMem {E : Set ℂ} (g : E →ᵇ ℂ) {z : ℂ} (hz : z ∉ E) :
    extendZeroFun g z = 0 :=
  Function.extend_apply' g (fun _ ↦ 0) z (by rintro ⟨x, rfl⟩; exact hz x.property)

private lemma measurable_extendZeroFun {E : Set ℂ} (hE : IsCompact E) (g : E →ᵇ ℂ) :
    Measurable (extendZeroFun g) :=
  (MeasurableEmbedding.subtypeVal hE.isClosed.measurableSet).measurable_extend
    g.continuous.measurable measurable_const

private lemma memLp_extendZeroFun {μ : Measure ℂ} {E : Set ℂ} (hE : IsCompact E) (hμE : μ E < ⊤)
    (g : E →ᵇ ℂ) : MemLp (extendZeroFun g) 2 μ := by
  have hE_meas : MeasurableSet E := hE.isClosed.measurableSet
  have hfin : IsFiniteMeasure (μ.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hind : extendZeroFun g = E.indicator (extendZeroFun g) := by
    ext z
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, extendZeroFun_of_notMem g hz]
  rw [hind, memLp_indicator_iff_restrict hE_meas.nullMeasurableSet]
  refine MemLp.of_bound (measurable_extendZeroFun hE g).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ E
  · rw [extendZeroFun_of_mem g hz]
    exact BoundedContinuousFunction.norm_coe_le_norm g ⟨z, hz⟩
  · rw [extendZeroFun_of_notMem g hz, norm_zero]
    exact norm_nonneg g

private def extendBCFToLp (μ : Measure ℂ) {E : Set ℂ} (hE : IsCompact E) (hμE : μ E < ⊤) :
    (E →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_extendZeroFun hE hμE g).toLp (extendZeroFun g)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [(memLp_extendZeroFun hE hμE (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendZeroFun hE hμE f).toLp _)
            ((memLp_extendZeroFun hE hμE g).toLp _),
          (memLp_extendZeroFun hE hμE f).coeFn_toLp,
          (memLp_extendZeroFun hE hμE g).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hz : z ∈ E
        · simp [extendZeroFun_of_mem _ hz]
        · simp [extendZeroFun_of_notMem _ hz]
      map_smul' := fun c g ↦ by
        ext1
        rw [RingHom.id_apply]
        filter_upwards [(memLp_extendZeroFun hE hμE (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendZeroFun hE hμE g).toLp _),
          (memLp_extendZeroFun hE hμE g).coeFn_toLp] with z h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hz : z ∈ E
        · simp [extendZeroFun_of_mem _ hz]
        · simp [extendZeroFun_of_notMem _ hz] }
    (Real.sqrt (μ E).toReal) fun g ↦ by
      have hE_meas : MeasurableSet E := hE.isClosed.measurableSet
      have hnorm_sq : ‖(memLp_extendZeroFun hE hμE g).toLp (extendZeroFun g)‖ ^ 2 ≤
          (Real.sqrt (μ E).toReal * ‖g‖) ^ 2 := by
        rw [norm_Lp_sq_eq_integral]
        have heq_int : ∫ z : ℂ,
            ‖((memLp_extendZeroFun hE hμE g).toLp (extendZeroFun g)) z‖ ^ 2 ∂μ =
            ∫ z : ℂ, ‖extendZeroFun g z‖ ^ 2 ∂μ :=
          integral_congr_ae
            ((memLp_extendZeroFun hE hμE g).coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])
        rw [heq_int]
        have hind_sq : (fun z : ℂ ↦ ‖extendZeroFun g z‖ ^ 2) =
            E.indicator (fun z : ℂ ↦ ‖extendZeroFun g z‖ ^ 2) := by
          ext z
          by_cases hz : z ∈ E
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz, extendZeroFun_of_notMem g hz, norm_zero, sq, mul_zero]
        rw [hind_sq, integral_indicator hE_meas]
        have hint : IntegrableOn (fun z : ℂ ↦ ‖extendZeroFun g z‖ ^ 2) E μ :=
          ((memLp_two_iff_integrable_sq_norm
            (measurable_extendZeroFun hE g).aestronglyMeasurable).mp
              (memLp_extendZeroFun hE hμE g)).integrableOn
        calc ∫ z in E, ‖extendZeroFun g z‖ ^ 2 ∂μ
            ≤ ∫ _ in E, ‖g‖ ^ 2 ∂μ := by
              refine setIntegral_mono_on hint (integrableOn_const hμE.ne) hE_meas fun z hz ↦ ?_
              rw [extendZeroFun_of_mem g hz]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (BoundedContinuousFunction.norm_coe_le_norm g ⟨z, hz⟩) 2
          _ = (μ E).toReal * ‖g‖ ^ 2 := by
              rw [setIntegral_const, Measure.real, smul_eq_mul]
          _ = (Real.sqrt (μ E).toReal * ‖g‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      exact Real.le_sqrt_of_sq_le hnorm_sq |>.trans_eq (Real.sqrt_sq (by positivity))

private lemma extendBCFToLp_coeFn_ae (μ : Measure ℂ) {E : Set ℂ} (hE : IsCompact E)
    (hμE : μ E < ⊤) (g : E →ᵇ ℂ) :
    ((extendBCFToLp μ hE hμE g : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ] extendZeroFun g := by
  rw [extendBCFToLp, LinearMap.mkContinuous_apply]
  exact (memLp_extendZeroFun hE hμE g).coeFn_toLp

private lemma measure_compact_lt_top_of_carleson {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    {E : Set ℂ} (hE : IsCompact E) : μ E < ⊤ := by
  obtain ⟨_, hC⟩ := isHalfPlaneCarlesonMeasure_iff.mp hμ
  have := hC.isLocallyFiniteMeasure
  exact hE.measure_lt_top

private def indicatorCarlesonNonempty {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    {E : Set ℂ} (hE : IsCompact E) (hE_sub : E ⊆ openRightHalfPlane) (hne : E.Nonempty) :
    HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ :=
  let hz₀ := Classical.choose_spec (hE.exists_isMinOn hne Complex.continuous_re.continuousOn)
  (extendBCFToLp μ hE (measure_compact_lt_top_of_carleson hμ hE)).comp
    (compactEvalBCF hE_sub (mem_openRightHalfPlane_iff.mp (hE_sub hz₀.1)) fun _ hs ↦ hz₀.2 hs)

private def indicatorCarlesonCLM {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ) {E : Set ℂ}
    (hE : IsCompact E) (hE_sub : E ⊆ openRightHalfPlane) :
    HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ :=
  let _ := Classical.propDecidable
  if hne : E.Nonempty then indicatorCarlesonNonempty hμ hE hE_sub hne else 0

private lemma isCompactOperator_indicatorCarlesonCLM {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) {E : Set ℂ} (hE : IsCompact E)
    (hE_sub : E ⊆ openRightHalfPlane) :
    IsCompactOperator (indicatorCarlesonCLM hμ hE hE_sub) := by
  classical
  unfold indicatorCarlesonCLM
  split_ifs with hne
  · exact (isCompactOperator_compactEvalBCF hE hE_sub _ _).clm_comp
      (extendBCFToLp μ hE (measure_compact_lt_top_of_carleson hμ hE))
  · exact isCompactOperator_zero

private lemma indicatorCarlesonCLM_coeFn_ae {μ : Measure ℂ} (hμ : IsHalfPlaneCarlesonMeasure μ)
    {E : Set ℂ} (hE : IsCompact E) (hE_sub : E ⊆ openRightHalfPlane) (F : HalfPlaneH2Space) :
    ((indicatorCarlesonCLM hμ hE hE_sub F : Lp ℂ 2 μ) : ℂ → ℂ) =ᵐ[μ]
      E.indicator (HalfPlaneH2Space.canonicalExt F) := by
  classical
  unfold indicatorCarlesonCLM
  split_ifs with hne
  · unfold indicatorCarlesonNonempty
    rw [ContinuousLinearMap.comp_apply]
    let hz₀ := Classical.choose_spec (hE.exists_isMinOn hne Complex.continuous_re.continuousOn)
    let g := compactEvalBCF hE_sub (mem_openRightHalfPlane_iff.mp (hE_sub hz₀.1))
      (fun _ hs ↦ hz₀.2 hs) F
    refine (extendBCFToLp_coeFn_ae μ hE (measure_compact_lt_top_of_carleson hμ hE) g).mono
      fun z hz ↦ ?_
    change ((extendBCFToLp μ hE (measure_compact_lt_top_of_carleson hμ hE) g : Lp ℂ 2 μ) :
      ℂ → ℂ) z = _
    rw [hz]
    by_cases hzE : z ∈ E
    · rw [indicator_of_mem hzE,
        HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F (hE_sub hzE),
        extendZeroFun_of_mem g hzE]
      rfl
    · rw [indicator_of_notMem hzE, extendZeroFun_of_notMem g hzE]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, indicator_empty]
    exact Lp.coeFn_zero ℂ 2 μ

/-- For any compact subset `E ⊆ openRightHalfPlane`, if `μ.restrict E` is a half-plane Carleson
measure, then its Carleson embedding operator `HalfPlaneH2Space.carlesonEmbedding` is compact. -/
theorem HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_restrict_of_isCompact
    {μ : Measure ℂ} {E : Set ℂ} (hE : IsCompact E) (hE_sub : E ⊆ openRightHalfPlane)
    (hμ : IsHalfPlaneCarlesonMeasure (μ.restrict E)) :
    IsCompactOperator (HalfPlaneH2Space.carlesonEmbedding hμ) := by
  have heq : indicatorCarlesonCLM hμ hE hE_sub = HalfPlaneH2Space.carlesonEmbedding hμ := by
    refine HalfPlaneH2Space.eq_carlesonEmbedding_of_coeFn_ae hμ _ fun F ↦ ?_
    refine (indicatorCarlesonCLM_coeFn_ae hμ hE hE_sub F).trans ?_
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with z hz
    exact indicator_of_mem hz _
  rw [← heq]
  exact isCompactOperator_indicatorCarlesonCLM hμ hE hE_sub

private lemma isHalfPlaneCarlesonMeasureWith_tail_of_vanishing {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℂ, IsCompact E ∧ E ⊆ openRightHalfPlane ∧
      IsHalfPlaneCarlesonMeasureWith (Real.toNNReal (2 * ε)) (μ.restrict Eᶜ) := by
  obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hbound⟩ := h.2 ε hε
  let η : ℝ := r₁ / 3
  have hη0 : 0 < η := by positivity
  let R : ℝ := 4 / r₁
  have hR_eq : R = 4 * (1 / r₁) := by dsimp [R]; ring
  have hinv_pos : 0 < 1 / r₁ := by positivity
  let E : Set ℂ := {s : ℂ | η ≤ s.re ∧ s.re ≤ R ∧ -R ≤ s.im ∧ s.im ≤ R}
  have hE_closed : IsClosed E :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  have hE_comp : IsCompact E :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 (2 * R)) hE_closed fun s hs ↦ by
      rcases hs with ⟨h1, h2, h3, h4⟩
      rw [mem_closedBall, dist_zero_right]
      have hre_abs : |s.re| ≤ R := abs_le.mpr ⟨by linarith, h2⟩
      have him_abs : |s.im| ≤ R := abs_le.mpr ⟨h3, h4⟩
      exact (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith)
  have hE_sub : E ⊆ openRightHalfPlane := fun s hs ↦
    mem_openRightHalfPlane_iff.mpr (hη0.trans_le hs.1)
  refine ⟨E, hE_comp, hE_sub, isHalfPlaneCarlesonMeasureWith_iff.mpr ⟨?_, fun t L hL ↦ ?_⟩⟩
  · exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq h.1)
  · let z : ℂ := (L : ℂ) + I * (t : ℂ)
    by_cases hz : z ∈ vanishingCarlesonRegion r₁
    · calc (μ.restrict Eᶜ) (halfPlaneCarlesonSquare t L)
          ≤ μ (halfPlaneCarlesonSquare t L) := Measure.restrict_le_self _
        _ ≤ ENNReal.ofReal (ε * (2 * L)) := hbound t hL hz
        _ ≤ ENNReal.ofReal ((2 * ε) * (2 * L)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = (Real.toNNReal (2 * ε) : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
            rw [ENNReal.ofReal_mul (by positivity)]; rfl
    · have hz_open : z ∈ openRightHalfPlane := by
        simp [z, mem_openRightHalfPlane_iff, hL]
      have hnot : ¬ (z.re < r₁ ∨ 1 / r₁ < ‖z‖) := fun hor ↦
        hz (mem_vanishingCarlesonRegion_iff.mpr ⟨hz_open, hor⟩)
      rw [not_or, not_lt, not_lt] at hnot
      have hz_re : z.re = L := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hL_ge : r₁ ≤ L := by linarith [hnot.1]
      have hL_le : L ≤ 1 / r₁ := by
        have := Complex.re_le_norm z
        linarith [hnot.2]
      have ht_le : |t| ≤ 1 / r₁ := by
        have := Complex.abs_im_le_norm z
        rw [hz_im] at this
        exact this.trans hnot.2
      let N : ℕ := ⌈L / η⌉₊
      have hL_div_ge : 3 ≤ L / η := by
        rw [le_div_iff₀ hη0]
        dsimp [η]
        linarith
      have hN_pos : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := by linarith [Nat.le_ceil (L / η)]
        exact_mod_cast this
      have hN_le : (N : ℝ) ≤ 2 * (L / η) := by
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / η)
        linarith
      let u : ℕ → ℝ := fun j ↦ (t - L) + (2 * (j : ℝ) + 1) * η
      have hcov : halfPlaneCarlesonSquare t L ∩ Eᶜ ⊆
          ⋃ j ∈ Finset.range N, halfPlaneCarlesonSquare (u j) η := by
        intro s ⟨hsQ, hsE⟩
        rcases mem_halfPlaneCarlesonSquare_iff.mp hsQ with ⟨hs0, hs_re, hs_im1, hs_im2⟩
        have hs_re4 : s.re ≤ R := by linarith
        have hs_im_ge4 : -R ≤ s.im := by
          have ht1 : -(1 / r₁) ≤ t := (abs_le.mp ht_le).1
          linarith
        have hs_im_le4 : s.im ≤ R := by
          have ht2 : t ≤ 1 / r₁ := (abs_le.mp ht_le).2
          linarith
        have hs_re_lt : s.re < η := by
          by_contra hge
          exact hsE ⟨not_lt.mp hge, hs_re4, hs_im_ge4, hs_im_le4⟩
        let y : ℝ := s.im - (t - L)
        have hy0 : 0 ≤ y := by dsimp [y]; linarith
        have hy_le : y ≤ 2 * L := by dsimp [y]; linarith
        let j : ℕ := min (N - 1) ⌊y / (2 * η)⌋₊
        have hj_mem : j ∈ Finset.range N :=
          Finset.mem_range.mpr ((min_le_left _ _).trans_lt (Nat.sub_lt hN_pos zero_lt_one))
        refine mem_iUnion₂.mpr ⟨j, hj_mem, mem_halfPlaneCarlesonSquare_iff.mpr ⟨hs0, ?_, ?_, ?_⟩⟩
        · linarith
        · have hj_le : (j : ℝ) ≤ y / (2 * η) := by
            have h1 : j ≤ ⌊y / (2 * η)⌋₊ := min_le_right _ _
            exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
          have hmul : (j : ℝ) * (2 * η) ≤ y := (le_div_iff₀ (by positivity)).mp hj_le
          dsimp [u, y] at hmul ⊢
          linarith
        · rcases min_cases (N - 1) ⌊y / (2 * η)⌋₊ with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have hj1 : (j : ℝ) + 1 = (N : ℝ) := by
              dsimp [j]
              rw [hmin, Nat.cast_sub hN_pos, Nat.cast_one, sub_add_cancel]
            have h2L : 2 * L ≤ (N : ℝ) * (2 * η) := by
              have hceil : L ≤ (N : ℝ) * η := (div_le_iff₀ hη0).mp (Nat.le_ceil (L / η))
              linarith
            dsimp [u, y] at hy_le ⊢
            nlinarith
          · have hlt : y / (2 * η) < (j : ℝ) + 1 := by
              dsimp [j]
              rw [hmin]
              exact Nat.lt_floor_add_one _
            have hmul : y ≤ ((j : ℝ) + 1) * (2 * η) :=
              (div_lt_iff₀ (by positivity)).mp hlt |>.le
            dsimp [u, y] at hmul ⊢
            linarith
      rw [Measure.restrict_apply (measurableSet_halfPlaneCarlesonSquare t L)]
      have hterm : ∀ j ∈ Finset.range N,
          μ (halfPlaneCarlesonSquare (u j) η) ≤ ENNReal.ofReal (ε * (2 * η)) := by
        intro j _
        refine hbound (u j) hη0 (mem_vanishingCarlesonRegion_iff.mpr ⟨?_, Or.inl ?_⟩)
        · simp [mem_openRightHalfPlane_iff, hη0]
        · simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, zero_mul, sub_zero, I_im,
            one_mul, add_zero]
          dsimp [η]; linarith
      calc μ (halfPlaneCarlesonSquare t L ∩ Eᶜ)
          ≤ μ (⋃ j ∈ Finset.range N, halfPlaneCarlesonSquare (u j) η) := measure_mono hcov
        _ ≤ ∑ j ∈ Finset.range N, μ (halfPlaneCarlesonSquare (u j) η) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal (ε * (2 * η)) := Finset.sum_le_sum hterm
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (ε * (2 * η)) := by simp
        _ = ENNReal.ofReal ((N : ℝ) * (ε * (2 * η))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ ≤ ENNReal.ofReal ((2 * (L / η)) * (ε * (2 * η))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN_le (by positivity))
        _ = ENNReal.ofReal ((2 * ε) * (2 * L)) := by
            congr 1
            field_simp [hη0.ne']
        _ = (Real.toNNReal (2 * ε) : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
            rw [ENNReal.ofReal_mul (by positivity)]; rfl

/-- **Sufficiency in the Pang–Perälä–Wang compactness theorem**: every vanishing half-plane
Carleson measure induces a compact Carleson embedding operator
`HalfPlaneH2Space.carlesonEmbedding`. -/
theorem IsVanishingHalfPlaneCarlesonMeasure.isCompactOperator_carlesonEmbedding {μ : Measure ℂ}
    (h : IsVanishingHalfPlaneCarlesonMeasure μ) :
    IsCompactOperator (HalfPlaneH2Space.carlesonEmbedding h.isHalfPlaneCarlesonMeasure) := by
  let hμ := h.isHalfPlaneCarlesonMeasure
  let J := HalfPlaneH2Space.carlesonEmbedding hμ
  have hex : ∀ n : ℕ, ∃ E : Set ℂ, IsCompact E ∧ E ⊆ openRightHalfPlane ∧
      IsHalfPlaneCarlesonMeasureWith (Real.toNNReal (2 * (1 / ((n : ℝ) + 1)))) (μ.restrict Eᶜ) :=
    fun n ↦ isHalfPlaneCarlesonMeasureWith_tail_of_vanishing h (by positivity)
  choose E hE_comp hE_sub hE_tail using hex
  let T : ℕ → HalfPlaneH2Space →L[ℂ] Lp ℂ 2 μ :=
    fun n ↦ indicatorCarlesonCLM hμ (hE_comp n) (hE_sub n)
  have hT_comp : ∀ n : ℕ, IsCompactOperator (T n) :=
    fun n ↦ isCompactOperator_indicatorCarlesonCLM hμ (hE_comp n) (hE_sub n)
  have hT_norm : ∀ n : ℕ, ‖T n - J‖ ≤ (2 : ℝ) ^ 11 * Real.sqrt (2 * (1 / ((n : ℝ) + 1))) := by
    intro n
    let C_n : ℝ≥0 := Real.toNNReal (2 * (1 / ((n : ℝ) + 1)))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
    have hsq : ‖(T n - J) F‖ ^ 2 ≤
        ((2 : ℝ) ^ 11 * Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * ‖F‖) ^ 2 := by
      rw [norm_Lp_sq_eq_integral ((T n - J) F)]
      have hae : (fun z : ℂ ↦ ‖((T n - J) F) z‖ ^ 2) =ᵐ[μ]
          (E n)ᶜ.indicator (fun z : ℂ ↦ ‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2) := by
        filter_upwards [Lp.coeFn_sub (T n F) (J F),
          indicatorCarlesonCLM_coeFn_ae hμ (hE_comp n) (hE_sub n) F,
          HalfPlaneH2Space.carlesonEmbedding_coeFn_ae hμ F] with z h1 h2 h3
        rw [sub_apply, h1, Pi.sub_apply, h2, h3]
        by_cases hz : z ∈ E n
        · simp [hz]
        · simp [hz]
      rw [integral_congr_ae hae, integral_indicator (hE_comp n).isClosed.measurableSet.compl]
      calc ∫ z in (E n)ᶜ, ‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2 ∂μ
          ≤ (2 : ℝ) ^ 22 * (C_n : ℝ) * ‖F‖ ^ 2 :=
            HalfPlaneH2Space.integral_canonicalExt_sq_le_of_isHalfPlaneCarlesonMeasureWith
              (hE_tail n) F
        _ = ((2 : ℝ) ^ 11 * Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * ‖F‖) ^ 2 := by
            have hCn : (C_n : ℝ) = 2 * (1 / ((n : ℝ) + 1)) :=
              Real.coe_toNNReal _ (by positivity)
            rw [hCn, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
    exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (by positivity))
  have htend : Tendsto T atTop (𝓝 J) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_eq_norm (T n) J).le.trans (hT_norm n)) ?_)
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h0
    have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ 11 * Real.sqrt (2 * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 ((2 : ℝ) ^ 11 * Real.sqrt 0)) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    simpa using h1
  exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hT_comp)

/-- **Pang–Perälä–Wang Vanishing Carleson Compactness Equivalence**: for any half-plane Carleson
measure `μ`, its Carleson embedding operator `HalfPlaneH2Space.carlesonEmbedding hμ` is compact
if and only if `μ` is a vanishing half-plane Carleson measure. -/
theorem HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_iff {μ : Measure ℂ}
    (hμ : IsHalfPlaneCarlesonMeasure μ) :
    IsCompactOperator (HalfPlaneH2Space.carlesonEmbedding hμ) ↔
      IsVanishingHalfPlaneCarlesonMeasure μ :=
  ⟨IsVanishingHalfPlaneCarlesonMeasure.of_isCompactOperator_carlesonEmbedding hμ,
    fun h ↦ h.isCompactOperator_carlesonEmbedding⟩

end Sufficiency

/-! ### 3. Concrete Non-Vacuity and Counterexample Witnesses -/

section Witnesses

/-- Any Borel measure `μ` on `ℂ` restricted to a compact subset `E ⊆ openRightHalfPlane` of finite
`μ`-measure is a vanishing half-plane Carleson measure. -/
theorem isVanishingHalfPlaneCarlesonMeasure_restrict_of_isCompact {μ : Measure ℂ} {E : Set ℂ}
    (hE : IsCompact E) (hE_sub : E ⊆ openRightHalfPlane) (hμE : μ E < ⊤) :
    IsVanishingHalfPlaneCarlesonMeasure (μ.restrict E) := by
  rw [isVanishingHalfPlaneCarlesonMeasure_iff_forall_isCompact]
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [Measure.restrict_apply isClosed_closedRightHalfPlane.isOpen_compl.measurableSet]
    have hdisj : closedRightHalfPlaneᶜ ∩ E = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      intro hnot hzE
      exact hnot (openRightHalfPlane_subset_closedRightHalfPlane (hE_sub hzE))
    simp [hdisj]
  · rcases E.eq_empty_or_nonempty with rfl | hEne
    · exact ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ _ ↦ by simp⟩
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        hE.exists_isMinOn hEne Complex.continuous_re.continuousOn
      obtain ⟨z₁, _, hz₁_max⟩ :=
        hE.exists_isMaxOn hEne continuous_norm.continuousOn
      have hz₀_pos : 0 < z₀.re := mem_openRightHalfPlane_iff.mp (hE_sub hz₀_mem)
      let L_max : ℝ := max 1 ((μ E).toReal / (2 * ε) + 1)
      have hL_max_pos : 0 < L_max := by positivity
      let M : ℝ := ‖z₁‖ + L_max
      let K : Set ℂ := {z : ℂ | z₀.re / 2 ≤ z.re ∧ z.re ≤ L_max ∧ -M ≤ z.im ∧ z.im ≤ M}
      have hK_closed : IsClosed K :=
        (isClosed_le continuous_const Complex.continuous_re).inter
          ((isClosed_le Complex.continuous_re continuous_const).inter
            ((isClosed_le continuous_const Complex.continuous_im).inter
              (isClosed_le Complex.continuous_im continuous_const)))
      have hK_comp : IsCompact K :=
        IsCompact.of_isClosed_subset (isCompact_closedBall 0 (L_max + M)) hK_closed fun z hz ↦ by
          rcases hz with ⟨h1, h2, h3, h4⟩
          rw [mem_closedBall, dist_zero_right]
          have hre_abs : |z.re| ≤ L_max := abs_le.mpr ⟨by linarith, h2⟩
          have him_abs : |z.im| ≤ M := abs_le.mpr ⟨by linarith, h4⟩
          exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre_abs him_abs)
      have hK_sub : K ⊆ openRightHalfPlane := fun z hz ↦
        mem_openRightHalfPlane_iff.mpr (by linarith [hz.1])
      refine ⟨K, hK_comp, hK_sub, fun t L hL hz ↦ ?_⟩
      by_cases hL_big : L_max < L
      · have htoReal : (μ E).toReal ≤ ε * (2 * L) := by
          have h1 : (μ E).toReal / (2 * ε) + 1 ≤ L_max := le_max_right _ _
          have h2 : (μ E).toReal / (2 * ε) < L := by linarith
          exact ((div_lt_iff₀ (by positivity)).mp h2).le.trans_eq (by ring)
        calc (μ.restrict E) (halfPlaneCarlesonSquare t L)
            ≤ (μ.restrict E) univ := measure_mono (subset_univ _)
          _ = μ E := Measure.restrict_apply_univ E
          _ = ENNReal.ofReal (μ E).toReal := (ENNReal.ofReal_toReal hμE.ne).symm
          _ ≤ ENNReal.ofReal (ε * (2 * L)) := ENNReal.ofReal_le_ofReal htoReal
      · push Not at hL_big
        have hdisj : halfPlaneCarlesonSquare t L ∩ E = ∅ := by
          ext s
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hsQ hsE
          rcases mem_halfPlaneCarlesonSquare_iff.mp hsQ with ⟨_, hs_re, hs_im1, hs_im2⟩
          by_cases hL_small : L < z₀.re / 2
          · have hmin : z₀.re ≤ s.re := hz₀_min hsE
            linarith
          · push Not at hL_small
            have ht_out : ¬ (-M ≤ t ∧ t ≤ M) := fun ⟨ht1, ht2⟩ ↦
              hz ⟨by simpa using hL_small, by simpa using hL_big,
                by simpa using ht1, by simpa using ht2⟩
            have hs_im_abs : |s.im| ≤ ‖z₁‖ :=
              (Complex.abs_im_le_norm s).trans (hz₁_max hsE)
            rw [not_and_or, not_le, not_le] at ht_out
            rcases ht_out with ht_lt | ht_gt
            · have : s.im < -‖z₁‖ := by dsimp [M] at ht_lt; linarith
              linarith [(abs_le.mp hs_im_abs).1]
            · have : ‖z₁‖ < s.im := by dsimp [M] at ht_gt; linarith
              linarith [(abs_le.mp hs_im_abs).2]
        rw [Measure.restrict_apply (measurableSet_halfPlaneCarlesonSquare t L), hdisj,
          measure_empty]
        positivity

/-- Positive interior witness: for every `w ∈ openRightHalfPlane`, `Measure.dirac w` is a
vanishing half-plane Carleson measure. -/
theorem isVanishingHalfPlaneCarlesonMeasure_dirac_of_mem_openRightHalfPlane {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    IsVanishingHalfPlaneCarlesonMeasure (Measure.dirac w) := by
  have heq : (Measure.dirac w).restrict {w} = Measure.dirac w := by
    ext s hs
    rw [Measure.restrict_apply hs]
    by_cases hws : w ∈ s <;> simp [hws]
  rw [← heq]
  exact isVanishingHalfPlaneCarlesonMeasure_restrict_of_isCompact isCompact_singleton
    (singleton_subset_iff.mpr hw) (by simp)

/-- Positive compactness witness: for every `w ∈ openRightHalfPlane`, the Carleson embedding into
`L²(Measure.dirac w)` is a compact linear operator. -/
theorem HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_dirac {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    IsCompactOperator (HalfPlaneH2Space.carlesonEmbedding
      ((isHalfPlaneCarlesonMeasureWith_dirac_of_mem_openRightHalfPlane hw)
        |>.isHalfPlaneCarlesonMeasure)) :=
  (isVanishingHalfPlaneCarlesonMeasure_dirac_of_mem_openRightHalfPlane hw)
    |>.isCompactOperator_carlesonEmbedding

/-- Nontrivial positive witness: there exists a nonzero vanishing half-plane Carleson measure on
`ℂ`. -/
theorem exists_isVanishingHalfPlaneCarlesonMeasure :
    ∃ μ : Measure ℂ, μ ≠ 0 ∧ IsVanishingHalfPlaneCarlesonMeasure μ :=
  ⟨Measure.dirac (1 : ℂ),
    fun h0 ↦ by have := congrArg (fun m : Measure ℂ ↦ m univ) h0; simp at this,
    isVanishingHalfPlaneCarlesonMeasure_dirac_of_mem_openRightHalfPlane
      (by simp [mem_openRightHalfPlane_iff])⟩

/-- Boundary counterexample witness: `imagAxisMeasure` is a half-plane Carleson measure that is
**not** a vanishing half-plane Carleson measure. -/
theorem not_isVanishingHalfPlaneCarlesonMeasure_imagAxisMeasure :
    ¬ IsVanishingHalfPlaneCarlesonMeasure imagAxisMeasure := by
  intro h
  obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := h.2 (4 * Real.pi)⁻¹ (by positivity)
  let L : ℝ := r / 2
  have hL : 0 < L := by positivity
  have hz : (L : ℂ) + I * ((0 : ℝ) : ℂ) ∈ vanishingCarlesonRegion r := by
    rw [mem_vanishingCarlesonRegion_iff]
    refine ⟨by simp [mem_openRightHalfPlane_iff, hL], Or.inl ?_⟩
    simp only [ofReal_zero, mul_zero, add_zero, ofReal_re]
    dsimp [L]; linarith
  have hle := hbound 0 hL hz
  rw [imagAxisMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurableEmbedding_imagAxisParam.measurable
      (measurableSet_halfPlaneCarlesonSquare 0 L)] at hle
  have hpre : imagAxisParam ⁻¹' halfPlaneCarlesonSquare 0 L = Icc (0 - L) (0 + L) := by
    ext ω
    simp [mem_halfPlaneCarlesonSquare_iff, imagAxisParam_re, imagAxisParam_im, hL.le]
  rw [hpre, Real.volume_Icc, show (0 + L) - (0 - L) = 2 * L by ring,
    ← ENNReal.ofReal_mul (by positivity)] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hmul : (2 * Real.pi)⁻¹ ≤ (4 * Real.pi)⁻¹ :=
    le_of_mul_le_mul_right hreal (by positivity : 0 < 2 * L)
  have hpi : 4 * Real.pi ≤ 2 * Real.pi :=
    (inv_le_inv₀ (by positivity) (by positivity)).mp hmul
  linarith [Real.pi_pos]

/-- Non-compactness witness: the Carleson embedding for `imagAxisMeasure` is bounded but not a
compact linear operator. -/
theorem HalfPlaneH2Space.not_isCompactOperator_carlesonEmbedding_imagAxisMeasure :
    ¬ IsCompactOperator
        (HalfPlaneH2Space.carlesonEmbedding isHalfPlaneCarlesonMeasure_imagAxisMeasure) := by
  rw [HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_iff]
  exact not_isVanishingHalfPlaneCarlesonMeasure_imagAxisMeasure

/-- Strict separation witness: there exists a half-plane Carleson measure on `ℂ` that is not a
vanishing half-plane Carleson measure. -/
theorem exists_isHalfPlaneCarlesonMeasure_and_not_isVanishingHalfPlaneCarlesonMeasure :
    ∃ μ : Measure ℂ, IsHalfPlaneCarlesonMeasure μ ∧ ¬ IsVanishingHalfPlaneCarlesonMeasure μ :=
  ⟨imagAxisMeasure, isHalfPlaneCarlesonMeasure_imagAxisMeasure,
    not_isVanishingHalfPlaneCarlesonMeasure_imagAxisMeasure⟩

end Witnesses

end Complex

end
