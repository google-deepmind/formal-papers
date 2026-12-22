module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords
public import TauCeti.MeasureTheory.Measure.Measurability

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Compactness.Compact

/-!
# Planar Record Projections, Measurability, and Box Localization

This module develops the deterministic point-process geometry of planar records on the open right
half-plane `Set.Ioi (0 : ℝ) × ℝ`, following Resnick (§4.1–4.4). Given a measure `ξ` on
`(0, ∞) × ℝ`, a point `p = (t, z)` is unblocked if `ξ` assigns zero mass to the strict-earlier
blocking quadrant `{(s, w) | s < t ∧ z ≤ w}`. Restricting `ξ` to its unblocked locus yields the
record submeasure `recordSubmeasure ξ`, whose coordinate pushforwards are the record-time measure
`recordTimeMeasure ξ` on `(0, ∞)` and the record-value measure `recordValueMeasure ξ` on `ℝ`.

## Main declarations

- `ProbabilityTheory.blockingQuadrant`, `ProbabilityTheory.recordSubmeasure`,
  `ProbabilityTheory.recordTimeMeasure`, `ProbabilityTheory.recordValueMeasure`: strict-earlier
  blocking quadrant and planar record submeasure / coordinate projections.
- `ProbabilityTheory.measurableSet_blockingQuadrant_eq_zero`,
  `ProbabilityTheory.measurableSet_uncurry_blockingQuadrant_eq_zero`,
  `ProbabilityTheory.recordSubmeasureLoc`, `ProbabilityTheory.measurable_recordSubmeasureLoc`,
  `ProbabilityTheory.recordTimeMeasureLoc`, `ProbabilityTheory.measurable_recordTimeMeasureLoc`,
  `ProbabilityTheory.recordValueMeasureLoc`, `ProbabilityTheory.measurable_recordValueMeasureLoc`,
  `ProbabilityTheory.measurable_recordSubmeasure_of_isLocallyFiniteMeasure`,
  `ProbabilityTheory.measurable_recordTimeMeasure_of_isLocallyFiniteMeasure`,
  `ProbabilityTheory.measurable_recordValueMeasure_of_isLocallyFiniteMeasure`: Borel measurability
  of the unblocked locus and Giry measurability of the planar record projections on locally finite
  measures.
- `ProbabilityTheory.recordSubmeasure_map_strictMono`,
  `ProbabilityTheory.recordTimeMeasure_map_strictMono`,
  `ProbabilityTheory.recordValueMeasure_map_strictMono`,
  `ProbabilityTheory.flipExpLog`, `ProbabilityTheory.recordSubmeasure_map_flipExpLog`:
  functoriality under strictly increasing coordinate transformations and exponential-logarithmic
  time-value duality.
- `ProbabilityTheory.recordSubmeasure_sum_dirac_seq`,
  `ProbabilityTheory.recordTimeMeasure_sum_dirac_seq`,
  `ProbabilityTheory.recordValueMeasure_sum_dirac_seq`: pathwise identification of discrete record
  times and values for empirical planar point measures.
- `ProbabilityTheory.recordBox`, `ProbabilityTheory.recordTimeBoxMeasure`,
  `ProbabilityTheory.recordValueBoxMeasure`,
  `ProbabilityTheory.recordTimeBoxMeasure_restrict_eq`,
  `ProbabilityTheory.recordValueBoxMeasure_restrict_eq`: box-localized record projections and their
  deterministic coincidence with the global projections inside the box.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

private def ratPos (q : {q : ℚ // 0 < q}) : Set.Ioi (0 : ℝ) :=
  ⟨(q.val : ℝ), show (0 : ℝ) < (q.val : ℝ) by exact_mod_cast q.property⟩

private lemma compact_Icc_Ioi (a b : Set.Ioi (0 : ℝ)) : IsCompact (Icc a b) := by
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Icc a b = Icc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [mem_image, mem_Icc, Subtype.exists]
    constructor
    · rintro ⟨y, _, hy, rfl⟩; exact hy
    · intro hx; exact ⟨x, lt_of_lt_of_le a.property hx.1, hx, rfl⟩
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
  exact isCompact_Icc

/-- The open positive half-line `Set.Ioi (0 : ℝ)` is locally compact. -/
theorem locallyCompactSpace_Ioi_zero : LocallyCompactSpace (Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.locallyCompactSpace

/-- The open positive half-line `Set.Ioi (0 : ℝ)` is σ-compact. -/
theorem sigmaCompactSpace_Ioi_zero : SigmaCompactSpace (Set.Ioi (0 : ℝ)) := by
  refine ⟨⟨fun n ↦ Icc (⟨1 / ((n : ℝ) + 1), show (0 : ℝ) < _ by positivity⟩ : Set.Ioi (0 : ℝ))
    (⟨(n : ℝ) + 1, show (0 : ℝ) < _ by positivity⟩ : Set.Ioi (0 : ℝ)),
    fun n ↦ compact_Icc_Ioi _ _, ?_⟩⟩
  ext ⟨t, ht⟩
  simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt t
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / t)
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · change 1 / ((max n₁ n₂ : ℕ) + 1 : ℝ) ≤ t
    have hpos : (0 : ℝ) < (max n₁ n₂ : ℕ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have hlt : 1 / t < (max n₁ n₂ : ℕ) + 1 := by
      have h1 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
      linarith
    have h2 : 1 < ((max n₁ n₂ : ℕ) + 1 : ℝ) * t := by
      have := (div_lt_iff₀ ht).mp hlt
      linarith
    linarith
  · change t ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1
    have h1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
    linarith

section Definitions

/-- The strict-earlier blocking quadrant of a point `p = (t, z) ∈ (0, ∞) × ℝ`, consisting of all
points `(s, w)` arriving strictly before `t` with level at least `z`. -/
def blockingQuadrant (p : Set.Ioi (0 : ℝ) × ℝ) : Set (Set.Ioi (0 : ℝ) × ℝ) :=
  {q | q.1 < p.1 ∧ p.2 ≤ q.2}

/-- Defining formula for `blockingQuadrant`. -/
theorem blockingQuadrant_def (p : Set.Ioi (0 : ℝ) × ℝ) :
    blockingQuadrant p = {q | q.1 < p.1 ∧ p.2 ≤ q.2} := (rfl)

/-- Membership in `blockingQuadrant p`. -/
@[simp, grind =]
theorem mem_blockingQuadrant {p q : Set.Ioi (0 : ℝ) × ℝ} :
    q ∈ blockingQuadrant p ↔ q.1 < p.1 ∧ p.2 ≤ q.2 := (Iff.rfl)

/-- `blockingQuadrant p` is the Cartesian product `Iio p.1 ×ˢ Ici p.2`. -/
theorem blockingQuadrant_eq_prod (p : Set.Ioi (0 : ℝ) × ℝ) :
    blockingQuadrant p = Iio p.1 ×ˢ Ici p.2 := (rfl)

/-- Every `blockingQuadrant p` is Borel measurable. -/
theorem measurableSet_blockingQuadrant (p : Set.Ioi (0 : ℝ) × ℝ) :
    MeasurableSet (blockingQuadrant p) :=
  measurableSet_Iio.prod measurableSet_Ici

/-- The planar record submeasure of a measure `ξ` on `(0, ∞) × ℝ`, obtained by restricting `ξ` to
the unblocked locus `{p | ξ (blockingQuadrant p) = 0}`. -/
def recordSubmeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
  ξ.restrict {p | ξ (blockingQuadrant p) = 0}

/-- Defining formula for `recordSubmeasure`. -/
theorem recordSubmeasure_def (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordSubmeasure ξ = ξ.restrict {p | ξ (blockingQuadrant p) = 0} := (rfl)

/-- The record-time point measure on `(0, ∞)` obtained by projecting `recordSubmeasure ξ` onto the
first coordinate. -/
def recordTimeMeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure (Set.Ioi (0 : ℝ)) :=
  (recordSubmeasure ξ).map Prod.fst

/-- Defining formula for `recordTimeMeasure`. -/
theorem recordTimeMeasure_def (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordTimeMeasure ξ = (recordSubmeasure ξ).map Prod.fst := (rfl)

/-- The record-value point measure on `ℝ` obtained by projecting `recordSubmeasure ξ` onto the
second coordinate. -/
def recordValueMeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure ℝ :=
  (recordSubmeasure ξ).map Prod.snd

/-- Defining formula for `recordValueMeasure`. -/
theorem recordValueMeasure_def (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordValueMeasure ξ = (recordSubmeasure ξ).map Prod.snd := (rfl)

/-- The record submeasure of the zero measure is zero. -/
@[simp, grind =]
theorem recordSubmeasure_zero : recordSubmeasure 0 = 0 := by
  simp [recordSubmeasure_def]

/-- The record-time measure of the zero measure is zero. -/
@[simp, grind =]
theorem recordTimeMeasure_zero : recordTimeMeasure 0 = 0 := by
  simp [recordTimeMeasure_def]

/-- The record-value measure of the zero measure is zero. -/
@[simp, grind =]
theorem recordValueMeasure_zero : recordValueMeasure 0 = 0 := by
  simp [recordValueMeasure_def]

/-- The record submeasure is bounded above by the ambient measure. -/
theorem recordSubmeasure_le (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordSubmeasure ξ ≤ ξ :=
  Measure.restrict_le_self

/-- A single point mass is always unblocked and therefore equals its own record submeasure. -/
@[simp]
theorem recordSubmeasure_dirac (p : Set.Ioi (0 : ℝ) × ℝ) :
    recordSubmeasure (Measure.dirac p) = Measure.dirac p := by
  have hp : p ∈ {q | Measure.dirac p (blockingQuadrant q) = 0} := by simp
  ext s hs
  rw [recordSubmeasure_def, Measure.restrict_apply hs, Measure.dirac_apply p (s ∩ _),
    Measure.dirac_apply p s]
  by_cases hps : p ∈ s <;> simp [hps]

/-- The record-time measure of a single point mass at `(t, z)` is `δ_t`. -/
@[simp]
theorem recordTimeMeasure_dirac (p : Set.Ioi (0 : ℝ) × ℝ) :
    recordTimeMeasure (Measure.dirac p) = Measure.dirac p.1 := by
  rw [recordTimeMeasure_def, recordSubmeasure_dirac, Measure.map_dirac' measurable_fst]

/-- The record-value measure of a single point mass at `(t, z)` is `δ_z`. -/
@[simp]
theorem recordValueMeasure_dirac (p : Set.Ioi (0 : ℝ) × ℝ) :
    recordValueMeasure (Measure.dirac p) = Measure.dirac p.2 := by
  rw [recordValueMeasure_def, recordSubmeasure_dirac, Measure.map_dirac' measurable_snd]

end Definitions

section Measurability

private lemma iUnion_rat_Iio (t : Set.Ioi (0 : ℝ)) :
    Iio t = ⋃ (q : {q : ℚ // 0 < q}) (_ : ratPos q < t), Iio (ratPos q) := by
  ext s
  simp only [mem_Iio, mem_iUnion]
  constructor
  · intro hst
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s : ℝ) < t by exact hst)
    have hqpos : (0 : ℚ) < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_trans s.property hsq
      exact_mod_cast this
    exact ⟨⟨q, hqpos⟩, hqt, hsq⟩
  · rintro ⟨q, hqt, hsq⟩
    exact lt_trans hsq hqt

private lemma blockingQuadrant_eq_zero_iff_rat (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    (p : Set.Ioi (0 : ℝ) × ℝ) :
    ξ (blockingQuadrant p) = 0 ↔
      ∀ q : {q : ℚ // 0 < q}, ratPos q < p.1 → ξ (Iio (ratPos q) ×ˢ Ici p.2) = 0 := by
  have hcov : blockingQuadrant p =
      ⋃ (q : {q : ℚ // 0 < q}) (_ : ratPos q < p.1), Iio (ratPos q) ×ˢ Ici p.2 := by
    rw [blockingQuadrant_eq_prod, iUnion_rat_Iio p.1]
    ext ⟨s, w⟩
    simp only [mem_prod, mem_iUnion, mem_Iio, mem_Ici]
    exact ⟨fun ⟨⟨q, hqt, hsq⟩, hw⟩ ↦ ⟨q, hqt, hsq, hw⟩, fun ⟨q, hqt, hsq, hw⟩ ↦ ⟨⟨q, hqt, hsq⟩, hw⟩⟩
  rw [hcov, measure_iUnion_null_iff]
  refine forall_congr' fun q ↦ ?_
  rw [measure_iUnion_null_iff]

/-- For every measure `ξ` on `(0, ∞) × ℝ`, the unblocked locus `{p | ξ (blockingQuadrant p) = 0}`
is Borel measurable. No finiteness or regularity assumption on `ξ` is needed. -/
theorem measurableSet_blockingQuadrant_eq_zero (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    MeasurableSet {p | ξ (blockingQuadrant p) = 0} := by
  have heq : {p | ξ (blockingQuadrant p) = 0} =
      ⋂ q : {q : ℚ // 0 < q},
        ((Iic (ratPos q) ×ˢ (univ : Set ℝ)) ∪
          ((univ : Set (Set.Ioi (0 : ℝ))) ×ˢ {z : ℝ | ξ (Iio (ratPos q) ×ˢ Ici z) = 0})) := by
    ext ⟨t, z⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_prod, mem_Iic, mem_univ, and_true,
      true_and, blockingQuadrant_eq_zero_iff_rat]
    refine forall_congr' fun q ↦ ?_
    rw [← not_lt, or_iff_not_imp_left, not_not]
  rw [heq]
  refine MeasurableSet.iInter fun q ↦
    (measurableSet_Iic.prod MeasurableSet.univ).union (MeasurableSet.univ.prod ?_)
  have hant : Antitone fun z : ℝ ↦ ξ (Iio (ratPos q) ×ˢ Ici z) :=
    fun _ _ h ↦ measure_mono (prod_mono Subset.rfl (Ici_subset_Ici.mpr h))
  exact hant.measurable (measurableSet_singleton 0)

private lemma iUnion_Icc_Iio (t : Set.Ioi (0 : ℝ)) :
    Iio t = ⋃ (a : {q : ℚ // 0 < q}) (b : {q : ℚ // 0 < q}) (_ : ratPos b < t),
      Icc (ratPos a) (ratPos b) := by
  ext s
  simp only [mem_Iio, mem_iUnion, mem_Icc]
  constructor
  · intro hst
    obtain ⟨a, ha0, has⟩ := exists_rat_btwn s.property
    obtain ⟨b, hsb, hbt⟩ := exists_rat_btwn (show (s : ℝ) < t by exact hst)
    have ha_pos : (0 : ℚ) < a := by exact_mod_cast ha0
    have hb_pos : (0 : ℚ) < b := by exact_mod_cast (lt_trans s.property hsb)
    exact ⟨⟨a, ha_pos⟩, ⟨b, hb_pos⟩, hbt, has.le, hsb.le⟩
  · rintro ⟨_, _, hbt, _, hsb⟩
    exact lt_of_le_of_lt hsb hbt

private lemma iUnion_Icc_Ici_int (z : ℝ) : Ici z = ⋃ M : ℤ, Icc z (M : ℝ) := by
  ext w
  simp only [mem_Ici, mem_iUnion, mem_Icc]
  exact ⟨fun hzw ↦ ⟨⌈w⌉, hzw, Int.le_ceil w⟩, fun ⟨_, hzw, _⟩ ↦ hzw⟩

private lemma blockingQuadrant_eq_zero_iff_dyadic
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) [IsLocallyFiniteMeasure ξ]
    (p : Set.Ioi (0 : ℝ) × ℝ) :
    ξ (blockingQuadrant p) = 0 ↔
      ∀ (a b : {q : ℚ // 0 < q}), ratPos b < p.1 → ∀ M : ℤ,
        ⨅ n : ℕ,
          ξ (Icc (ratPos a) (ratPos b) ×ˢ
            Icc ((⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n) (M : ℝ)) = 0 := by
  let box (a b : {q : ℚ // 0 < q}) (M : ℤ) (w : ℝ) : Set (Set.Ioi (0 : ℝ) × ℝ) :=
    Icc (ratPos a) (ratPos b) ×ˢ Icc w (M : ℝ)
  have hcov : blockingQuadrant p =
      ⋃ (a : {q : ℚ // 0 < q}) (b : {q : ℚ // 0 < q}) (_ : ratPos b < p.1) (M : ℤ),
        box a b M p.2 := by
    rw [blockingQuadrant_eq_prod, iUnion_Icc_Iio p.1, iUnion_Icc_Ici_int p.2]
    ext ⟨s, w⟩
    simp only [mem_prod, mem_iUnion, mem_Icc, box]
    exact ⟨fun ⟨⟨a, b, hb, has, hsb⟩, M, hpw, hwM⟩ ↦ ⟨a, b, hb, M, ⟨has, hsb⟩, hpw, hwM⟩,
      fun ⟨a, b, hb, M, ⟨has, hsb⟩, hpw, hwM⟩ ↦ ⟨⟨a, b, hb, has, hsb⟩, M, hpw, hwM⟩⟩
  rw [hcov, measure_iUnion_null_iff]
  refine forall_congr' fun a ↦ ?_
  rw [measure_iUnion_null_iff]
  refine forall_congr' fun b ↦ ?_
  rw [measure_iUnion_null_iff]
  refine forall_congr' fun _ ↦ ?_
  rw [measure_iUnion_null_iff]
  refine forall_congr' fun M ↦ ?_
  let d : ℕ → ℝ := fun n ↦ (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n
  have hd_le (n : ℕ) : d n ≤ p.2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    simpa [mul_comm] using Int.floor_le ((2 : ℝ) ^ n * p.2)
  have hd_gt (n : ℕ) : p.2 - 1 / (2 : ℝ) ^ n < d n := by
    have h1 : (2 : ℝ) ^ n * p.2 - 1 < (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) := Int.sub_one_lt_floor _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [lt_div_iff₀ hpos]
    linarith [mul_sub p.2 (1 / (2 : ℝ) ^ n) ((2 : ℝ) ^ n), div_mul_cancel₀ (1 : ℝ) hpos.ne']
  have hd_mono : Monotone d := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfloor : 2 * ⌊(2 : ℝ) ^ n * p.2⌋ ≤ ⌊(2 : ℝ) ^ (n + 1) * p.2⌋ := by
      rw [Int.le_floor]
      have hle := Int.floor_le ((2 : ℝ) ^ n * p.2)
      push_cast; rw [pow_succ']; linarith
    have hfloorR : (2 : ℝ) * (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) ≤ (⌊(2 : ℝ) ^ (n + 1) * p.2⌋ : ℝ) := by
      exact_mod_cast hfloor
    dsimp only [d]
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hmul : (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) * (2 : ℝ) ^ (n + 1) =
        ((2 : ℝ) * (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ)) * (2 : ℝ) ^ n := by
      rw [pow_succ']; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hfloorR hpos.le
  have hinter : ⋂ n : ℕ, box a b M (d n) = box a b M p.2 := by
    ext ⟨s, w⟩
    simp only [mem_iInter, box, mem_prod, mem_Icc]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_, (h 0).2.2⟩
      by_contra hlt
      have hpos : 0 < p.2 - w := sub_pos.mpr (lt_of_not_ge hlt)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (p.2 - w))
      have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hinv : 1 / (2 : ℝ) ^ n < p.2 - w := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (n : ℝ) * (p.2 - w) := (div_lt_iff₀ hpos).mp hn
        nlinarith
      linarith [hd_gt n, (h n).2.1]
    · intro h n
      exact ⟨h.1, le_trans (hd_le n) h.2.1, h.2.2⟩
  have hanti : Antitone fun n : ℕ ↦ box a b M (d n) :=
    fun _ _ hmn ↦ prod_mono Subset.rfl (Icc_subset_Icc_left (hd_mono hmn))
  have hfin0 : ξ (box a b M (d 0)) ≠ ∞ :=
    ((compact_Icc_Ioi _ _).prod isCompact_Icc).measure_lt_top.ne
  have hmeas (n : ℕ) : NullMeasurableSet (box a b M (d n)) ξ :=
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin0⟩
  have hiInf : ξ (⋂ n : ℕ, box a b M (d n)) = ⨅ n : ℕ, ξ (box a b M (d n)) :=
    tendsto_nhds_unique htend
      (tendsto_atTop_iInf fun _ _ hmn ↦ measure_mono (hanti hmn))
  rw [← hinter, hiInf]

private lemma measurable_dyadic_box_eval (a b : {q : ℚ // 0 < q}) (M : ℤ) (n : ℕ) :
    Measurable fun q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) ↦
      q.1 (Icc (ratPos a) (ratPos b) ×ˢ
        Icc ((⌊(2 : ℝ) ^ n * q.2.2⌋ : ℝ) / (2 : ℝ) ^ n) (M : ℝ)) := by
  let idx : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) → ℤ :=
    fun q ↦ ⌊(2 : ℝ) ^ n * q.2.2⌋
  have hidx : Measurable idx :=
    Int.measurable_floor.comp (measurable_const.mul (measurable_snd.comp measurable_snd))
  have hpiece (m : ℤ) : Measurable fun q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) ↦
      q.1 (Icc (ratPos a) (ratPos b) ×ˢ Icc ((m : ℝ) / (2 : ℝ) ^ n) (M : ℝ)) :=
    (Measure.measurable_coe (measurableSet_Icc.prod measurableSet_Icc)).comp measurable_fst
  have hsum :
      (fun q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) ↦
        q.1 (Icc (ratPos a) (ratPos b) ×ˢ
          Icc ((⌊(2 : ℝ) ^ n * q.2.2⌋ : ℝ) / (2 : ℝ) ^ n) (M : ℝ))) =
      fun q ↦ ∑' m : ℤ,
        (idx ⁻¹' {m}).indicator
          (fun r ↦ r.1 (Icc (ratPos a) (ratPos b) ×ˢ Icc ((m : ℝ) / (2 : ℝ) ^ n) (M : ℝ))) q := by
    funext q
    rw [tsum_eq_single (idx q)]
    · simp [idx]
    · intro m hm
      simp [Set.indicator_of_notMem, hm.symm]
  rw [hsum]
  exact Measurable.tsum fun m ↦ (hpiece m).indicator (hidx (measurableSet_singleton m))

/-- The joint unblocked locus `{(ξ, p) | IsLocallyFiniteMeasure ξ ∧ ξ (blockingQuadrant p) = 0}`
is measurable in the product of the Giry σ-algebra on `Measure (Set.Ioi (0 : ℝ) × ℝ)` with the
Borel σ-algebra on `Set.Ioi (0 : ℝ) × ℝ`. -/
theorem measurableSet_uncurry_blockingQuadrant_eq_zero :
    MeasurableSet
      {q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure q.1 ∧ q.1 (blockingQuadrant q.2) = 0} := by
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  have hlf : MeasurableSet
      {q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure q.1} :=
    measurable_fst measurableSet_isLocallyFiniteMeasure
  have heq :
      {q : Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ) |
        IsLocallyFiniteMeasure q.1 ∧ q.1 (blockingQuadrant q.2) = 0} =
      {q | IsLocallyFiniteMeasure q.1} ∩
      ⋂ (a : {q : ℚ // 0 < q}) (b : {q : ℚ // 0 < q}) (M : ℤ),
        ({q | q.2.1 ≤ ratPos b} ∪
          {q | ⨅ n : ℕ,
            q.1 (Icc (ratPos a) (ratPos b) ×ˢ
              Icc ((⌊(2 : ℝ) ^ n * q.2.2⌋ : ℝ) / (2 : ℝ) ^ n) (M : ℝ)) = 0}) := by
    ext ⟨ξ, p⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
    refine and_congr_right fun hξ ↦ ?_
    let : IsLocallyFiniteMeasure ξ := hξ
    rw [blockingQuadrant_eq_zero_iff_dyadic ξ p]
    refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
    constructor
    · intro h M
      by_cases hbp : ratPos b < p.1
      · exact Or.inr (h hbp M)
      · exact Or.inl (not_lt.mp hbp)
    · intro h hbp M
      exact (h M).resolve_left (not_le.mpr hbp)
  rw [heq]
  refine hlf.inter (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun M ↦ ?_)
  refine (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).union ?_
  exact (Measurable.iInf fun n ↦ measurable_dyadic_box_eval a b M n) (measurableSet_singleton 0)

/-- The locally-finite guarded record submeasure: equals `recordSubmeasure ξ` when `ξ` is locally
finite and `0` otherwise. -/
def recordSubmeasureLoc (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure (Set.Ioi (0 : ℝ) × ℝ) := by
  classical exact if IsLocallyFiniteMeasure ξ then recordSubmeasure ξ else 0

/-- On every locally finite measure `ξ`, `recordSubmeasureLoc ξ = recordSubmeasure ξ`. -/
@[simp]
theorem recordSubmeasureLoc_of_isLocallyFiniteMeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    [hξ : IsLocallyFiniteMeasure ξ] : recordSubmeasureLoc ξ = recordSubmeasure ξ := by
  classical simp [recordSubmeasureLoc, hξ]

/-- The map `recordSubmeasureLoc` is Giry-measurable on `Measure (Set.Ioi (0 : ℝ) × ℝ)`. -/
@[fun_prop]
theorem measurable_recordSubmeasureLoc : Measurable recordSubmeasureLoc := by
  classical
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let K := CompactExhaustion.choice (Set.Ioi (0 : ℝ) × ℝ)
  let L : Set (Measure (Set.Ioi (0 : ℝ) × ℝ)) := {ξ | IsLocallyFiniteMeasure ξ}
  have hL : MeasurableSet L := measurableSet_isLocallyFiniteMeasure
  let U : Set (Measure (Set.Ioi (0 : ℝ) × ℝ) × (Set.Ioi (0 : ℝ) × ℝ)) :=
    {q | IsLocallyFiniteMeasure q.1 ∧ q.1 (blockingQuadrant q.2) = 0}
  have hU : MeasurableSet U := measurableSet_uncurry_blockingQuadrant_eq_zero
  let D (n : ℕ) : Set (Set.Ioi (0 : ℝ) × ℝ) := disjointed (fun k ↦ (K k : Set _)) n
  have hD_meas (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (K.isCompact k).measurableSet) n
  have hD_fin (n : ℕ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) (hξ : ξ ∈ L) : ξ (D n) < ∞ := by
    let : IsLocallyFiniteMeasure ξ := hξ
    exact (measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top
  let κ (n : ℕ) : Kernel (Measure (Set.Ioi (0 : ℝ) × ℝ)) (Set.Ioi (0 : ℝ) × ℝ) :=
    { toFun := fun ξ ↦ if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite hL ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact Measure.measurable_coe (hs.inter (hD_meas n)) }
  have hκ_apply (n : ℕ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      κ n ξ = if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0 := rfl
  have hκ_fin (n : ℕ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : IsFiniteMeasure (κ n ξ) := by
    rw [hκ_apply]
    split_ifs with hξ
    · exact isFiniteMeasure_restrict.mpr (hD_fin n ξ hξ).ne
    · infer_instance
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heval (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      recordSubmeasureLoc ξ s =
        ∑' n : ℕ, κ n ξ (Prod.mk ξ ⁻¹' (U ∩ ((univ : Set _) ×ˢ s))) := by
    by_cases hξ : IsLocallyFiniteMeasure ξ
    · simp only [recordSubmeasureLoc, hξ, ↓reduceIte, recordSubmeasure_def,
        Measure.restrict_apply hs]
      have hsec : Prod.mk ξ ⁻¹' (U ∩ ((univ : Set _) ×ˢ s)) =
          {p | ξ (blockingQuadrant p) = 0} ∩ s := by
        ext p; simp [U, hξ]
      have hcov : ({p | ξ (blockingQuadrant p) = 0} ∩ s) =
          ⋃ n : ℕ, ({p | ξ (blockingQuadrant p) = 0} ∩ s) ∩ D n := by
        rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
      rw [inter_comm, hcov, measure_iUnion]
      · refine tsum_congr fun n ↦ ?_
        simp only [hκ_apply, hξ, ↓reduceIte, hsec]
        rw [Measure.restrict_apply ((measurableSet_blockingQuadrant_eq_zero ξ).inter hs)]
      · exact fun m n hmn ↦ (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
      · exact fun n ↦ ((measurableSet_blockingQuadrant_eq_zero ξ).inter hs).inter (hD_meas n)
    · simp [recordSubmeasureLoc, hκ_apply, hξ]
  simp_rw [heval]
  refine Measurable.tsum fun n ↦ ?_
  exact Kernel.measurable_kernel_prodMk_left_of_finite (hU.inter (MeasurableSet.univ.prod hs))
    (hκ_fin n)

/-- If `N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)` is Giry-measurable and every realization `N ω` is
locally finite, then `ω ↦ recordSubmeasure (N ω)` is Giry-measurable. -/
theorem measurable_recordSubmeasure_of_isLocallyFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} (hN : Measurable N)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    Measurable fun ω ↦ recordSubmeasure (N ω) := by
  have heq : (fun ω ↦ recordSubmeasure (N ω)) = recordSubmeasureLoc ∘ N := by
    funext ω; let := hlf ω; simp
  rw [heq]
  exact measurable_recordSubmeasureLoc.comp hN

/-- If `N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)` is Giry-measurable and every realization `N ω` is
locally finite, then `ω ↦ recordTimeMeasure (N ω)` is Giry-measurable. -/
theorem measurable_recordTimeMeasure_of_isLocallyFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} (hN : Measurable N)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    Measurable fun ω ↦ recordTimeMeasure (N ω) :=
  (Measure.measurable_map Prod.fst measurable_fst).comp
    (measurable_recordSubmeasure_of_isLocallyFiniteMeasure hN hlf)

/-- If `N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)` is Giry-measurable and every realization `N ω` is
locally finite, then `ω ↦ recordValueMeasure (N ω)` is Giry-measurable. -/
theorem measurable_recordValueMeasure_of_isLocallyFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} (hN : Measurable N)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (N ω)) :
    Measurable fun ω ↦ recordValueMeasure (N ω) :=
  (Measure.measurable_map Prod.snd measurable_snd).comp
    (measurable_recordSubmeasure_of_isLocallyFiniteMeasure hN hlf)

/-- Locally-finite guarded record-time projection: equals `recordTimeMeasure ξ` when `ξ` is locally
finite and `0` otherwise. -/
def recordTimeMeasureLoc (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure (Set.Ioi (0 : ℝ)) :=
  (recordSubmeasureLoc ξ).map Prod.fst

/-- On every locally finite measure `ξ`, `recordTimeMeasureLoc ξ = recordTimeMeasure ξ`. -/
@[simp]
theorem recordTimeMeasureLoc_of_isLocallyFiniteMeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    [IsLocallyFiniteMeasure ξ] : recordTimeMeasureLoc ξ = recordTimeMeasure ξ := by
  simp [recordTimeMeasureLoc, recordTimeMeasure_def]

/-- `recordTimeMeasureLoc` is Giry-measurable. -/
@[fun_prop]
theorem measurable_recordTimeMeasureLoc : Measurable recordTimeMeasureLoc :=
  (Measure.measurable_map Prod.fst measurable_fst).comp measurable_recordSubmeasureLoc

/-- Locally-finite guarded record-value projection: equals `recordValueMeasure ξ` when `ξ` is
locally finite and `0` otherwise. -/
def recordValueMeasureLoc (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure ℝ :=
  (recordSubmeasureLoc ξ).map Prod.snd

/-- On every locally finite measure `ξ`, `recordValueMeasureLoc ξ = recordValueMeasure ξ`. -/
@[simp]
theorem recordValueMeasureLoc_of_isLocallyFiniteMeasure (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    [IsLocallyFiniteMeasure ξ] : recordValueMeasureLoc ξ = recordValueMeasure ξ := by
  simp [recordValueMeasureLoc, recordValueMeasure_def]

/-- `recordValueMeasureLoc` is Giry-measurable. -/
@[fun_prop]
theorem measurable_recordValueMeasureLoc : Measurable recordValueMeasureLoc :=
  (Measure.measurable_map Prod.snd measurable_snd).comp measurable_recordSubmeasureLoc

end Measurability

section CoordinateFunctoriality

/-- Pushing a measure `ξ` forward along a coordinatewise strictly increasing measurable map
`Prod.map φ ψ` commutes with `recordSubmeasure`. -/
theorem recordSubmeasure_map_strictMono (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    {φ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    recordSubmeasure (ξ.map (Prod.map φ ψ)) = (recordSubmeasure ξ).map (Prod.map φ ψ) := by
  have hfm : Measurable (Prod.map φ ψ) := hφ.monotone.measurable.prodMap hψ.monotone.measurable
  ext s hs
  rw [recordSubmeasure_def, Measure.restrict_apply hs,
    Measure.map_apply hfm (hs.inter (measurableSet_blockingQuadrant_eq_zero _)),
    Measure.map_apply hfm hs, recordSubmeasure_def,
    Measure.restrict_apply (hfm hs)]
  congr 1
  ext p
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  rw [Measure.map_apply hfm (measurableSet_blockingQuadrant _)]
  have hpre : Prod.map φ ψ ⁻¹' blockingQuadrant (Prod.map φ ψ p) = blockingQuadrant p := by
    ext q
    simp [blockingQuadrant_def, hφ.lt_iff_lt, hψ.le_iff_le]
  rw [hpre]

/-- Pushing `ξ` forward along `Prod.map φ ψ` with strictly increasing `φ, ψ` pushes
`recordTimeMeasure ξ` forward along `φ`. -/
theorem recordTimeMeasure_map_strictMono (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    {φ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    recordTimeMeasure (ξ.map (Prod.map φ ψ)) = (recordTimeMeasure ξ).map φ := by
  have hfm : Measurable (Prod.map φ ψ) := hφ.monotone.measurable.prodMap hψ.monotone.measurable
  rw [recordTimeMeasure_def, recordSubmeasure_map_strictMono ξ hφ hψ,
    Measure.map_map measurable_fst hfm, recordTimeMeasure_def,
    Measure.map_map hφ.monotone.measurable measurable_fst]
  rfl

/-- Pushing `ξ` forward along `Prod.map φ ψ` with strictly increasing `φ, ψ` pushes
`recordValueMeasure ξ` forward along `ψ`. -/
theorem recordValueMeasure_map_strictMono (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    {φ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)} {ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    recordValueMeasure (ξ.map (Prod.map φ ψ)) = (recordValueMeasure ξ).map ψ := by
  have hfm : Measurable (Prod.map φ ψ) := hφ.monotone.measurable.prodMap hψ.monotone.measurable
  rw [recordValueMeasure_def, recordSubmeasure_map_strictMono ξ hφ hψ,
    Measure.map_map measurable_snd hfm, recordValueMeasure_def,
    Measure.map_map hψ.monotone.measurable measurable_snd]
  rfl

/-- The exponential-logarithmic involution `(t, z) ↦ (e^{-z}, -log t)` on `(0, ∞) × ℝ`, which
interchanges time and value coordinates and preserves the canonical intensity `dt ⊗ e^{-z} dz`. -/
def flipExpLog (p : Set.Ioi (0 : ℝ) × ℝ) : Set.Ioi (0 : ℝ) × ℝ :=
  (⟨Real.exp (-p.2), show (0 : ℝ) < Real.exp (-p.2) from Real.exp_pos _⟩, -Real.log (p.1 : ℝ))

/-- Defining formula for `flipExpLog`. -/
theorem flipExpLog_def (p : Set.Ioi (0 : ℝ) × ℝ) :
    flipExpLog p =
      (⟨Real.exp (-p.2), show (0 : ℝ) < Real.exp (-p.2) from Real.exp_pos _⟩,
        -Real.log (p.1 : ℝ)) := (rfl)

/-- `flipExpLog` is an involution. -/
@[simp]
theorem flipExpLog_involutive : Involutive flipExpLog := fun ⟨⟨t, ht⟩, z⟩ ↦ by
  ext <;> simp [flipExpLog, Real.exp_log ht]

/-- `flipExpLog` is continuous. -/
theorem continuous_flipExpLog : Continuous flipExpLog := by
  refine Continuous.prodMk ?_ ?_
  · exact (Real.continuous_exp.comp continuous_snd.neg).subtype_mk _
  · exact Continuous.neg (Continuous.log (continuous_subtypeVal.comp continuous_fst)
      fun p ↦ p.1.property.ne')

/-- `flipExpLog` is Borel measurable. -/
@[fun_prop]
theorem measurable_flipExpLog : Measurable flipExpLog :=
  continuous_flipExpLog.measurable

/-- If `ξ` assigns zero mass to both the strict-earlier horizontal ray `Iio p.1 ×ˢ {p.2}` and the
strict-above vertical ray `{p.1} ×ˢ Ioi p.2` for `ξ`-almost every point `p`, then the
exponential-logarithmic involution `flipExpLog` commutes with `recordSubmeasure`. -/
theorem recordSubmeasure_map_flipExpLog (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    (hhor : ∀ᵐ p ∂ξ, ξ (Iio p.1 ×ˢ {p.2}) = 0)
    (hvert : ∀ᵐ p ∂ξ, ξ ({p.1} ×ˢ Ioi p.2) = 0) :
    recordSubmeasure (ξ.map flipExpLog) = (recordSubmeasure ξ).map flipExpLog := by
  have hpre (p : Set.Ioi (0 : ℝ) × ℝ) :
      flipExpLog ⁻¹' blockingQuadrant (flipExpLog p) = Iic p.1 ×ˢ Ioi p.2 := by
    ext ⟨⟨s, hs⟩, w⟩
    simp only [mem_preimage, mem_blockingQuadrant, flipExpLog_def, neg_le_neg_iff,
      mem_prod, mem_Iic, mem_Ioi]
    change Real.exp (-w) < Real.exp (-p.2) ∧ Real.log s ≤ Real.log (p.1 : ℝ) ↔
      s ≤ (p.1 : ℝ) ∧ p.2 < w
    rw [Real.exp_lt_exp, neg_lt_neg_iff, Real.log_le_log_iff hs p.1.property, and_comm]
  have hiff : ∀ᵐ p ∂ξ,
      (ξ.map flipExpLog) (blockingQuadrant (flipExpLog p)) = 0 ↔ ξ (blockingQuadrant p) = 0 := by
    filter_upwards [hhor, hvert] with p hp_hor hp_vert
    rw [Measure.map_apply measurable_flipExpLog (measurableSet_blockingQuadrant _), hpre]
    have hsplit1 : Iic p.1 ×ˢ Ioi p.2 = (Iio p.1 ×ˢ Ioi p.2) ∪ ({p.1} ×ˢ Ioi p.2) := by
      ext ⟨s, w⟩; simp [le_iff_lt_or_eq, or_and_right]
    have hsplit2 : blockingQuadrant p = (Iio p.1 ×ˢ Ioi p.2) ∪ (Iio p.1 ×ˢ {p.2}) := by
      ext ⟨s, w⟩
      simp only [mem_blockingQuadrant, mem_union, mem_prod, mem_Iio, mem_Ioi, mem_singleton_iff]
      rw [le_iff_lt_or_eq, and_or_left, eq_comm]
    rw [hsplit1, hsplit2, measure_union_null_iff, measure_union_null_iff, hp_vert, hp_hor]
  have hset_ae :
      (flipExpLog ⁻¹' {q | (ξ.map flipExpLog) (blockingQuadrant q) = 0}) =ᵐ[ξ]
        {p | ξ (blockingQuadrant p) = 0} := by
    filter_upwards [hiff] with p hp
    exact hp
  ext s hs
  rw [recordSubmeasure_def, Measure.restrict_apply hs,
    Measure.map_apply measurable_flipExpLog (hs.inter (measurableSet_blockingQuadrant_eq_zero _)),
    Measure.map_apply measurable_flipExpLog hs, recordSubmeasure_def,
    Measure.restrict_apply (measurable_flipExpLog hs), preimage_inter]
  exact measure_congr (Filter.EventuallyEqSet.inter .rfl hset_ae)

end CoordinateFunctoriality

section DiscreteSequence

private def seqTime (j n : ℕ) (hn : 0 < n) : Set.Ioi (0 : ℝ) :=
  ⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < ((j : ℝ) + 1) / (n : ℝ) by positivity⟩

/-- **Pathwise discrete record submeasure identity.** For an arbitrary real sequence `Y : ℕ → ℝ`,
time-scale `n ≥ 1`, and level shift `c : ℝ`, the planar record submeasure of the empirical point
measure `∑ j, δ_{((j+1)/n, Y j - c)}` retains exactly the strict record indices
`IsStrictRecord Y j`. -/
theorem recordSubmeasure_sum_dirac_seq (Y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    let emp : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      Measure.sum fun j : ℕ ↦
        Measure.dirac (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩, Y j - c)
    recordSubmeasure emp =
      Measure.sum fun j : ℕ ↦
        by classical exact if IsStrictRecord Y j then
          Measure.dirac (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩, Y j - c)
        else 0 := by
  classical
  intro emp
  let pt (j : ℕ) : Set.Ioi (0 : ℝ) × ℝ := (seqTime j n hn, Y j - c)
  have hrec_iff (j : ℕ) :
      emp (blockingQuadrant (pt j)) = 0 ↔ IsStrictRecord Y j := by
    rw [Measure.sum_apply _ (measurableSet_blockingQuadrant _),
      tsum_eq_zero_iff, isStrictRecord_def]
    refine forall_congr' fun m ↦ ?_
    rw [Measure.dirac_apply' _ (measurableSet_blockingQuadrant _)]
    change (blockingQuadrant (pt j)).indicator (1 : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0∞) (pt m) = 0 ↔
      m < j → Y m < Y j
    by_cases hmem : pt m ∈ blockingQuadrant (pt j)
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hmj : m < j := by
        have hlt : ((m : ℝ) + 1) / (n : ℝ) < ((j : ℝ) + 1) / (n : ℝ) := hmem.1
        have h1 : (m : ℝ) + 1 < (j : ℝ) + 1 :=
          (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hlt
        exact_mod_cast (by linarith : (m : ℝ) < (j : ℝ))
      have hle : Y j ≤ Y m := by linarith [hmem.2]
      exact iff_of_false one_ne_zero (fun h ↦ (h hmj).not_ge hle)
    · rw [Set.indicator_of_notMem hmem]
      refine iff_of_true rfl fun hmj ↦ ?_
      by_contra hnot
      have hle : Y j ≤ Y m := le_of_not_gt hnot
      have hlt : ((m : ℝ) + 1) / (n : ℝ) < ((j : ℝ) + 1) / (n : ℝ) := by
        rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
        have : (m : ℝ) < (j : ℝ) := by exact_mod_cast hmj
        linarith
      exact hmem ⟨hlt, by linarith⟩
  ext s hs
  rw [recordSubmeasure_def, Measure.restrict_apply hs,
    Measure.sum_apply _ (hs.inter (measurableSet_blockingQuadrant_eq_zero emp)),
    Measure.sum_apply _ hs]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : IsStrictRecord Y j
  · simp only [hj, ↓reduceIte]
    rw [Measure.dirac_apply' _ (hs.inter (measurableSet_blockingQuadrant_eq_zero emp)),
      Measure.dirac_apply' _ hs]
    change (s ∩ {p | emp (blockingQuadrant p) = 0}).indicator 1 (pt j) = s.indicator 1 (pt j)
    by_cases hjs : pt j ∈ s
    · have hmem : pt j ∈ s ∩ {p | emp (blockingQuadrant p) = 0} := ⟨hjs, (hrec_iff j).mpr hj⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hjs]
    · have hnot : pt j ∉ s ∩ {p | emp (blockingQuadrant p) = 0} := fun h ↦ hjs h.1
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hjs]
  · simp only [hj, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply]
    rw [Measure.dirac_apply' _ (hs.inter (measurableSet_blockingQuadrant_eq_zero emp))]
    have hnot : pt j ∉ s ∩ {p | emp (blockingQuadrant p) = 0} := fun h ↦ hj ((hrec_iff j).mp h.2)
    exact Set.indicator_of_notMem hnot (1 : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0∞)

/-- **Pathwise discrete record-time identity.** The record-time projection of the empirical planar
point measure `∑ j, δ_{((j+1)/n, Y j - c)}` equals `∑ j, 1_{IsStrictRecord Y j} δ_{(j+1)/n}`. -/
theorem recordTimeMeasure_sum_dirac_seq (Y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    let emp : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      Measure.sum fun j : ℕ ↦
        Measure.dirac (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩, Y j - c)
    recordTimeMeasure emp =
      Measure.sum fun j : ℕ ↦
        by classical exact if IsStrictRecord Y j then
          Measure.dirac (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩ : Set.Ioi _)
        else 0 := by
  classical
  intro emp
  rw [recordTimeMeasure_def, recordSubmeasure_sum_dirac_seq Y hn c]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.sum_apply _ (measurable_fst hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun j ↦ ?_
  split_ifs
  · rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
    by_cases h :
        (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩ : Set.Ioi (0 : ℝ)) ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ Prod.fst ⁻¹' s from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ Prod.fst ⁻¹' s from h)]
  · simp

/-- **Pathwise discrete record-value identity.** The record-value projection of the empirical planar
point measure `∑ j, δ_{((j+1)/n, Y j - c)}` equals `∑ j, 1_{IsStrictRecord Y j} δ_{Y j - c}`. -/
theorem recordValueMeasure_sum_dirac_seq (Y : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    let emp : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      Measure.sum fun j : ℕ ↦
        Measure.dirac (⟨((j : ℝ) + 1) / (n : ℝ), show (0 : ℝ) < _ by positivity⟩, Y j - c)
    recordValueMeasure emp =
      Measure.sum fun j : ℕ ↦
        by classical exact if IsStrictRecord Y j then Measure.dirac (Y j - c) else 0 := by
  classical
  intro emp
  rw [recordValueMeasure_def, recordSubmeasure_sum_dirac_seq Y hn c]
  ext s hs
  rw [Measure.map_apply measurable_snd hs, Measure.sum_apply _ (measurable_snd hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun j ↦ ?_
  split_ifs
  · rw [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
    by_cases h : Y j - c ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ Prod.snd ⁻¹' s from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ Prod.snd ⁻¹' s from h)]
  · simp

end DiscreteSequence

section BoxLocalization

/-- The compact box `[t₀, T] × [a, M]` inside `(0, ∞) × ℝ`. -/
def recordBox (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) : Set (Set.Ioi (0 : ℝ) × ℝ) :=
  Icc t₀ T ×ˢ Icc a M

/-- Defining formula for `recordBox`. -/
theorem recordBox_def (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    recordBox t₀ T a M = Icc t₀ T ×ˢ Icc a M := (rfl)

/-- Every `recordBox` is compact. -/
theorem isCompact_recordBox (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    IsCompact (recordBox t₀ T a M) :=
  (compact_Icc_Ioi t₀ T).prod isCompact_Icc

/-- Every `recordBox` is Borel measurable. -/
theorem measurableSet_recordBox (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    MeasurableSet (recordBox t₀ T a M) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Box-localized record-time projection: restricts `ξ` to `recordBox t₀ T a M` before applying
`recordTimeMeasure`. -/
def recordTimeBoxMeasure (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ)
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure (Set.Ioi (0 : ℝ)) :=
  recordTimeMeasure (ξ.restrict (recordBox t₀ T a M))

/-- Defining formula for `recordTimeBoxMeasure`. -/
theorem recordTimeBoxMeasure_def (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ)
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordTimeBoxMeasure t₀ T a M ξ = recordTimeMeasure (ξ.restrict (recordBox t₀ T a M)) := (rfl)

/-- Box-localized record-value projection: restricts `ξ` to `recordBox t₀ T a M` before applying
`recordValueMeasure`. -/
def recordValueBoxMeasure (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ)
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : Measure ℝ :=
  recordValueMeasure (ξ.restrict (recordBox t₀ T a M))

/-- Defining formula for `recordValueBoxMeasure`. -/
theorem recordValueBoxMeasure_def (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ)
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    recordValueBoxMeasure t₀ T a M ξ = recordValueMeasure (ξ.restrict (recordBox t₀ T a M)) := (rfl)

private lemma recordSubmeasure_restrict_box_eq {t₀ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hupper : ξ (Iic T ×ˢ Ioi M) = 0)
    (hleft : ξ (Iio t₀ ×ˢ Ici a) = 0) :
    (recordSubmeasure (ξ.restrict (recordBox t₀ T a M))).restrict (recordBox t₀ T a M) =
      (recordSubmeasure ξ).restrict (recordBox t₀ T a M) := by
  have hB : MeasurableSet (recordBox t₀ T a M) := measurableSet_recordBox t₀ T a M
  have heq_block : ∀ p ∈ recordBox t₀ T a M,
      (ξ.restrict (recordBox t₀ T a M)) (blockingQuadrant p) = ξ (blockingQuadrant p) := by
    intro p hp
    rw [Measure.restrict_apply (measurableSet_blockingQuadrant p)]
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : blockingQuadrant p ⊆
        (blockingQuadrant p ∩ recordBox t₀ T a M) ∪ (Iio t₀ ×ˢ Ici a) ∪ (Iic T ×ˢ Ioi M) := by
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      by_cases hst0 : s < t₀
      · exact Or.inl (Or.inr ⟨hst0, le_trans hp.2.1 hw⟩)
      · by_cases hwM : M < w
        · exact Or.inr ⟨le_trans hs.le hp.1.2, hwM⟩
        · exact Or.inl (Or.inl ⟨⟨hs, hw⟩,
            ⟨not_lt.mp hst0, le_trans hs.le hp.1.2⟩, ⟨le_trans hp.2.1 hw, not_lt.mp hwM⟩⟩)
    calc
      ξ (blockingQuadrant p)
          ≤ ξ (((blockingQuadrant p ∩ recordBox t₀ T a M) ∪ (Iio t₀ ×ˢ Ici a)) ∪
              (Iic T ×ˢ Ioi M)) := measure_mono hsub
      _ ≤ ξ ((blockingQuadrant p ∩ recordBox t₀ T a M) ∪ (Iio t₀ ×ˢ Ici a)) +
            ξ (Iic T ×ˢ Ioi M) := measure_union_le _ _
      _ ≤ ξ (blockingQuadrant p ∩ recordBox t₀ T a M) + ξ (Iio t₀ ×ˢ Ici a) +
            ξ (Iic T ×ˢ Ioi M) := add_le_add_left (measure_union_le _ _) _
      _ = ξ (blockingQuadrant p ∩ recordBox t₀ T a M) := by simp [hleft, hupper]
  ext s hs
  rw [Measure.restrict_apply hs, recordSubmeasure_def,
    Measure.restrict_apply (hs.inter hB),
    Measure.restrict_apply ((hs.inter hB).inter (measurableSet_blockingQuadrant_eq_zero _)),
    Measure.restrict_apply hs, recordSubmeasure_def, Measure.restrict_apply (hs.inter hB)]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hps, hpB⟩, hzero⟩, _⟩
    exact ⟨⟨hps, hpB⟩, (heq_block p hpB).symm.trans hzero⟩
  · rintro ⟨⟨hps, hpB⟩, hzero⟩
    exact ⟨⟨⟨hps, hpB⟩, (heq_block p hpB).trans hzero⟩, hpB⟩

/-- **Deterministic box coincidence for record times.** Suppose `ξ` has:
(1) a point in `[t₀, t₁) × [a, ∞)` (so every record after `t₁` lies at level `≥ a`),
(2) no point above `M` before or at `T`, and
(3) no point at level `≥ a` strictly before `t₀`.
Then `recordTimeBoxMeasure t₀ T a M ξ` and `recordTimeMeasure ξ` coincide on `Icc t₁ T`. -/
theorem recordTimeBoxMeasure_restrict_eq {t₀ t₁ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)} (ht01 : t₀ ≤ t₁)
    (hanchor : 0 < ξ (Ico t₀ t₁ ×ˢ Ici a))
    (hupper : ξ (Iic T ×ˢ Ioi M) = 0)
    (hleft : ξ (Iio t₀ ×ˢ Ici a) = 0) :
    (recordTimeBoxMeasure t₀ T a M ξ).restrict (Icc t₁ T) =
      (recordTimeMeasure ξ).restrict (Icc t₁ T) := by
  by_cases h1T : t₁ ≤ T
  · have hbox := recordSubmeasure_restrict_box_eq (ξ := ξ) hupper hleft
    have hno_below (μ : Measure (Set.Ioi (0 : ℝ) × ℝ))
        (hμ : 0 < μ (Ico t₀ t₁ ×ˢ Ici a)) :
        (recordSubmeasure μ) (Icc t₁ T ×ˢ Iio a) = 0 := by
      rw [recordSubmeasure_def, Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Iio)]
      have hempty : (Icc t₁ T ×ˢ Iio a) ∩ {p | μ (blockingQuadrant p) = 0} = ∅ := by
        ext ⟨t, z⟩
        simp only [mem_inter_iff, mem_prod, mem_Icc, mem_Iio, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro htz hzero
        have hsub : Ico t₀ t₁ ×ˢ Ici a ⊆ blockingQuadrant (t, z) := by
          rintro ⟨s, w⟩ ⟨⟨_, hs1⟩, hwa⟩
          exact ⟨lt_of_lt_of_le hs1 htz.1.1, le_trans htz.2.le hwa⟩
        exact hμ.ne' (le_antisymm (hzero ▸ measure_mono hsub) zero_le)
      rw [hempty, measure_empty]
    have hno_above (μ : Measure (Set.Ioi (0 : ℝ) × ℝ)) (hμ : μ (Iic T ×ˢ Ioi M) = 0) :
        (recordSubmeasure μ) (Icc t₁ T ×ˢ Ioi M) = 0 :=
      le_antisymm
        ((recordSubmeasure_le μ _).trans
          ((measure_mono (Set.prod_mono (fun _ (h : _ ∈ Icc t₁ T) ↦ h.2) Subset.rfl)).trans_eq hμ))
        zero_le
    have hrec_eq (s : Set (Set.Ioi (0 : ℝ))) (hs : MeasurableSet s)
        (μ : Measure (Set.Ioi (0 : ℝ) × ℝ))
        (hμ_below : (recordSubmeasure μ) (Icc t₁ T ×ˢ Iio a) = 0)
        (hμ_above : (recordSubmeasure μ) (Icc t₁ T ×ˢ Ioi M) = 0) :
        (recordSubmeasure μ) (Prod.fst ⁻¹' (s ∩ Icc t₁ T)) =
          ((recordSubmeasure μ).restrict (recordBox t₀ T a M)) (Prod.fst ⁻¹' (s ∩ Icc t₁ T)) := by
      rw [Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Icc))]
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      have hsub : Prod.fst ⁻¹' (s ∩ Icc t₁ T) ⊆
          (Prod.fst ⁻¹' (s ∩ Icc t₁ T) ∩ recordBox t₀ T a M) ∪
            (Icc t₁ T ×ˢ Iio a) ∪ (Icc t₁ T ×ˢ Ioi M) := by
        rintro ⟨t, z⟩ ⟨hts, ht1, htT⟩
        by_cases hza : z < a
        · exact Or.inl (Or.inr ⟨⟨ht1, htT⟩, hza⟩)
        · by_cases hzM : M < z
          · exact Or.inr ⟨⟨ht1, htT⟩, hzM⟩
          · exact Or.inl (Or.inl ⟨⟨hts, ht1, htT⟩,
              ⟨le_trans ht01 ht1, htT⟩, ⟨not_lt.mp hza, not_lt.mp hzM⟩⟩)
      calc
        (recordSubmeasure μ) (Prod.fst ⁻¹' (s ∩ Icc t₁ T))
            ≤ (recordSubmeasure μ)
                (((Prod.fst ⁻¹' (s ∩ Icc t₁ T) ∩ recordBox t₀ T a M) ∪
                  (Icc t₁ T ×ˢ Iio a)) ∪ (Icc t₁ T ×ˢ Ioi M)) := measure_mono hsub
        _ ≤ (recordSubmeasure μ)
              ((Prod.fst ⁻¹' (s ∩ Icc t₁ T) ∩ recordBox t₀ T a M) ∪ (Icc t₁ T ×ˢ Iio a)) +
              (recordSubmeasure μ) (Icc t₁ T ×ˢ Ioi M) := measure_union_le _ _
        _ ≤ (recordSubmeasure μ) (Prod.fst ⁻¹' (s ∩ Icc t₁ T) ∩ recordBox t₀ T a M) +
              (recordSubmeasure μ) (Icc t₁ T ×ˢ Iio a) +
              (recordSubmeasure μ) (Icc t₁ T ×ˢ Ioi M) :=
            add_le_add_left (measure_union_le _ _) _
        _ = (recordSubmeasure μ) (Prod.fst ⁻¹' (s ∩ Icc t₁ T) ∩ recordBox t₀ T a M) := by
            simp [hμ_below, hμ_above]
    have hres_below :
        (recordSubmeasure (ξ.restrict (recordBox t₀ T a M))) (Icc t₁ T ×ˢ Iio a) = 0 := by
      refine le_antisymm ((recordSubmeasure_le _ _).trans ?_) zero_le
      rw [Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Iio)]
      have hempty : (Icc t₁ T ×ˢ Iio a) ∩ recordBox t₀ T a M = ∅ := by
        ext ⟨t, z⟩
        simp only [mem_inter_iff, mem_prod, mem_Icc, mem_Iio, recordBox_def,
          mem_empty_iff_false, iff_false, not_and]
        intro htz _ hza _
        exact htz.2.not_ge hza
      rw [hempty, measure_empty]
    have hres_above :
        (recordSubmeasure (ξ.restrict (recordBox t₀ T a M))) (Icc t₁ T ×ˢ Ioi M) = 0 :=
      hno_above _ (le_antisymm ((Measure.restrict_le_self _).trans_eq hupper) zero_le)
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, recordTimeBoxMeasure_def,
      recordTimeMeasure_def, recordTimeMeasure_def,
      Measure.map_apply measurable_fst (hs.inter measurableSet_Icc),
      Measure.map_apply measurable_fst (hs.inter measurableSet_Icc),
      hrec_eq s hs (ξ.restrict (recordBox t₀ T a M)) hres_below hres_above,
      hrec_eq s hs ξ (hno_below ξ hanchor) (hno_above ξ hupper), hbox]
  · have hempty : Icc t₁ T = ∅ := Icc_eq_empty h1T
    simp [hempty]

/-- **Deterministic box coincidence for record values.** Suppose `ξ` has:
(1) no point at level `≥ a` strictly before `t₀`,
(2) a point in `(0, T] × (b, ∞)` (so no record after `T` can lie in `[a, b]`), and
(3) no point above `M` on `(0, T]`.
Then `recordValueBoxMeasure t₀ T a M ξ` and `recordValueMeasure ξ` coincide on `Icc a b`. -/
theorem recordValueBoxMeasure_restrict_eq {t₀ T : Set.Ioi (0 : ℝ)} {a b M : ℝ}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)} (hbM : b ≤ M)
    (hleft : ξ (Iio t₀ ×ˢ Ici a) = 0)
    (hright : 0 < ξ (Iic T ×ˢ Ioi b))
    (hupper : ξ (Iic T ×ˢ Ioi M) = 0) :
    (recordValueBoxMeasure t₀ T a M ξ).restrict (Icc a b) =
      (recordValueMeasure ξ).restrict (Icc a b) := by
  have hbox := recordSubmeasure_restrict_box_eq (ξ := ξ) hupper hleft
  have hno_after (μ : Measure (Set.Ioi (0 : ℝ) × ℝ)) (hμ : 0 < μ (Iic T ×ˢ Ioi b)) :
      (recordSubmeasure μ) (Ioi T ×ˢ Icc a b) = 0 := by
    rw [recordSubmeasure_def, Measure.restrict_apply (measurableSet_Ioi.prod measurableSet_Icc)]
    have hempty : (Ioi T ×ˢ Icc a b) ∩ {p | μ (blockingQuadrant p) = 0} = ∅ := by
      ext ⟨t, z⟩
      simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Icc, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_and]
      intro htz hzero
      have hsub : Iic T ×ˢ Ioi b ⊆ blockingQuadrant (t, z) := by
        rintro ⟨s, w⟩ ⟨hsT, hwb⟩
        exact ⟨lt_of_le_of_lt hsT htz.1, le_trans htz.2.2 hwb.le⟩
      exact hμ.ne' (le_antisymm (hzero ▸ measure_mono hsub) zero_le)
    rw [hempty, measure_empty]
  have hno_before (μ : Measure (Set.Ioi (0 : ℝ) × ℝ)) (hμ : μ (Iio t₀ ×ˢ Ici a) = 0) :
      (recordSubmeasure μ) (Iio t₀ ×ˢ Icc a b) = 0 :=
    le_antisymm
      ((recordSubmeasure_le μ _).trans
        ((measure_mono (Set.prod_mono Subset.rfl (fun _ (h : _ ∈ Icc a b) ↦ h.1))).trans_eq hμ))
      zero_le
  have hrec_eq (s : Set ℝ) (hs : MeasurableSet s) (μ : Measure (Set.Ioi (0 : ℝ) × ℝ))
      (hμ_before : (recordSubmeasure μ) (Iio t₀ ×ˢ Icc a b) = 0)
      (hμ_after : (recordSubmeasure μ) (Ioi T ×ˢ Icc a b) = 0) :
      (recordSubmeasure μ) (Prod.snd ⁻¹' (s ∩ Icc a b)) =
        ((recordSubmeasure μ).restrict (recordBox t₀ T a M)) (Prod.snd ⁻¹' (s ∩ Icc a b)) := by
    rw [Measure.restrict_apply (measurable_snd (hs.inter measurableSet_Icc))]
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    have hsub : Prod.snd ⁻¹' (s ∩ Icc a b) ⊆
        (Prod.snd ⁻¹' (s ∩ Icc a b) ∩ recordBox t₀ T a M) ∪
          (Iio t₀ ×ˢ Icc a b) ∪ (Ioi T ×ˢ Icc a b) := by
      rintro ⟨t, z⟩ ⟨hzs, hza, hzb⟩
      by_cases htt0 : t < t₀
      · exact Or.inl (Or.inr ⟨htt0, hza, hzb⟩)
      · by_cases hTt : T < t
        · exact Or.inr ⟨hTt, hza, hzb⟩
        · exact Or.inl (Or.inl ⟨⟨hzs, hza, hzb⟩,
            ⟨not_lt.mp htt0, not_lt.mp hTt⟩, ⟨hza, le_trans hzb hbM⟩⟩)
    calc
      (recordSubmeasure μ) (Prod.snd ⁻¹' (s ∩ Icc a b))
          ≤ (recordSubmeasure μ)
              (((Prod.snd ⁻¹' (s ∩ Icc a b) ∩ recordBox t₀ T a M) ∪
                (Iio t₀ ×ˢ Icc a b)) ∪ (Ioi T ×ˢ Icc a b)) := measure_mono hsub
      _ ≤ (recordSubmeasure μ)
            ((Prod.snd ⁻¹' (s ∩ Icc a b) ∩ recordBox t₀ T a M) ∪ (Iio t₀ ×ˢ Icc a b)) +
            (recordSubmeasure μ) (Ioi T ×ˢ Icc a b) := measure_union_le _ _
      _ ≤ (recordSubmeasure μ) (Prod.snd ⁻¹' (s ∩ Icc a b) ∩ recordBox t₀ T a M) +
            (recordSubmeasure μ) (Iio t₀ ×ˢ Icc a b) +
            (recordSubmeasure μ) (Ioi T ×ˢ Icc a b) :=
          add_le_add_left (measure_union_le _ _) _
      _ = (recordSubmeasure μ) (Prod.snd ⁻¹' (s ∩ Icc a b) ∩ recordBox t₀ T a M) := by
          simp [hμ_before, hμ_after]
  have hres_before :
      (recordSubmeasure (ξ.restrict (recordBox t₀ T a M))) (Iio t₀ ×ˢ Icc a b) = 0 :=
    hno_before _ (le_antisymm ((Measure.restrict_le_self _).trans_eq hleft) zero_le)
  have hres_after :
      (recordSubmeasure (ξ.restrict (recordBox t₀ T a M))) (Ioi T ×ˢ Icc a b) = 0 := by
    refine le_antisymm ((recordSubmeasure_le _ _).trans ?_) zero_le
    rw [Measure.restrict_apply (measurableSet_Ioi.prod measurableSet_Icc)]
    have hempty : (Ioi T ×ˢ Icc a b) ∩ recordBox t₀ T a M = ∅ := by
      ext ⟨t, z⟩
      simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Icc, recordBox_def,
        mem_empty_iff_false, iff_false, not_and]
      intro htz hB1 _
      exact (not_lt.mpr hB1.2 htz.1).elim
    rw [hempty, measure_empty]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, recordValueBoxMeasure_def,
    recordValueMeasure_def, recordValueMeasure_def,
    Measure.map_apply measurable_snd (hs.inter measurableSet_Icc),
    Measure.map_apply measurable_snd (hs.inter measurableSet_Icc),
    hrec_eq s hs (ξ.restrict (recordBox t₀ T a M)) hres_before hres_after,
    hrec_eq s hs ξ (hno_before ξ hleft) (hno_after ξ hright), hbox]

end BoxLocalization

end ProbabilityTheory
