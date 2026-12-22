module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ParametricSubordinator

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Blumenthal–Getoor Index of Lévy Measures and Small-Time Jump Tail Bounds

This module defines the Blumenthal–Getoor activity index `blumenthalGetoorIndex` of a measure on
a normed additive commutative group, establishes universal upper and lower bounds (`0 ≤ β ≤ 2`
for Lévy measures, `β ≤ 1` for finite-variation and subordinator Lévy measures), proves small-jump
moment integrability strictly above `β`, evaluates `β` for finite-small-jump and finite measures,
measure sums (`max`), gamma subordinators (`0`), and inverse Gaussian subordinators (`1 / 2`),
and proves the Blumenthal–Getoor (1961) Theorem 3.1 small-time jump tail bound for zero-drift
subordinators under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.blumenthalGetoorIndex`, `ProbabilityTheory.blumenthalGetoorIndex_def`:
  Blumenthal–Getoor activity index and defining equation.
- `ProbabilityTheory.blumenthalGetoorIndex_nonneg`,
  `ProbabilityTheory.IsLevyMeasure.blumenthalGetoorIndex_le_two`,
  `ProbabilityTheory.IsFiniteVariationLevyMeasure.blumenthalGetoorIndex_le_one`,
  `ProbabilityTheory.IsSubordinatorLevyMeasure.blumenthalGetoorIndex_le_one`: universal bounds.
- `ProbabilityTheory.IsLevyMeasure.lintegral_rpow_lt_top_of_blumenthalGetoorIndex_lt`,
  `ProbabilityTheory.IsSubordinatorLevyMeasure.lintegral_Ioo_rpow_lt_top`,
  `ProbabilityTheory.IsSubordinatorLevyMeasure.integrableOn_Ioo_rpow`,
  `ProbabilityTheory.IsSubordinatorLevyMeasure.integrableOn_Ioc_rpow`: moment integrability
  above the Blumenthal–Getoor index.
- `ProbabilityTheory.blumenthalGetoorIndex_eq_zero_of_measure_lt_top`,
  `ProbabilityTheory.blumenthalGetoorIndex_eq_zero_of_isFiniteMeasure`,
  `ProbabilityTheory.IsLevyMeasure.blumenthalGetoorIndex_add`,
  `ProbabilityTheory.blumenthalGetoorIndex_gammaLevyMeasure`,
  `ProbabilityTheory.blumenthalGetoorIndex_inverseGaussianLevyMeasure`: structural evaluations.
- `ProbabilityTheory.HasZeroDriftSubordinatorLaw.probReal_gt_rpow_le`: Blumenthal–Getoor (1961)
  Theorem 3.1 small-time jump tail bound for driftless subordinators.
- `ProbabilityTheory.lintegral_Ioo_rpow_inverseGaussianLevyMeasure_eq_top_of_le_half`,
  `ProbabilityTheory.blumenthalGetoorIndex_gamma_inverseGaussian_add_witness`,
  `ProbabilityTheory.blumenthalGetoorIndex_dirac_witness`,
  `ProbabilityTheory.inverseGaussianProcess_probReal_gt_rpow_le_witness`: sharpness and
  non-vacuity witnesses.

## References

* Dennis Nieman, Michel Mandjes, Liron Ravner, *Input estimation from discrete workload
  observations in a L\'evy-driven storage system*, arXiv:2205.09980 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory
  (gammaLevyDensity gammaLevyDensity_of_pos gammaLevyMeasure gammaLevyMeasure_def
    hasZeroDriftSubordinatorLaw_inverseGaussianProcess inverseGaussianLevyDensity
    inverseGaussianLevyDensity_of_pos inverseGaussianLevyMeasure inverseGaussianLevyMeasure_def
    inverseGaussianProcess isSubordinatorLevyMeasure_gammaLevyMeasure
    isSubordinatorLevyMeasure_inverseGaussianLevyMeasure measurable_gammaLevyDensity
    measurable_inverseGaussianLevyDensity)

section DefinitionAndBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- The **Blumenthal–Getoor index** of a measure `Q` on a normed additive commutative group `E`:
`inf {b > 0 : ∫⁻_{0 < ‖x‖ < 1} ‖x‖^b dQ < ⊤}`. -/
def blumenthalGetoorIndex (Q : Measure E) : ℝ :=
  sInf {b : ℝ | 0 < b ∧
    ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤}

/-- Defining equation for `ProbabilityTheory.blumenthalGetoorIndex`. -/
theorem blumenthalGetoorIndex_def (Q : Measure E) :
    blumenthalGetoorIndex Q =
      sInf {b : ℝ | 0 < b ∧
        ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤} := (rfl)

private lemma measurableSet_norm_pos_lt_one [OpensMeasurableSpace E] :
    MeasurableSet {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} :=
  ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

private lemma bddBelow_blumenthalGetoorSet (Q : Measure E) :
    BddBelow {b : ℝ | 0 < b ∧
      ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤} :=
  ⟨0, fun _ hb ↦ hb.1.le⟩

private lemma blumenthalGetoorIndex_le_of_lt_top {Q : Measure E} {b : ℝ} (hb0 : 0 < b)
    (hint : ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤) :
    blumenthalGetoorIndex Q ≤ b := by
  rw [blumenthalGetoorIndex_def]
  exact csInf_le (bddBelow_blumenthalGetoorSet Q) ⟨hb0, hint⟩

private lemma two_lintegral_rpow_lt_top [OpensMeasurableSpace E] {Q : Measure E}
    (hQ : IsLevyMeasure Q) :
    ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂Q < ⊤ := by
  have hle : ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ (2 : ℝ)) ∂Q ≤
      ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q := by
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem measurableSet_norm_pos_lt_one] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    exact le_min le_rfl (by nlinarith [hx.1, hx.2])
  exact hle.trans_lt hQ.2

/-- The Blumenthal–Getoor index of any measure is nonnegative. -/
theorem blumenthalGetoorIndex_nonneg (Q : Measure E) : 0 ≤ blumenthalGetoorIndex Q := by
  rw [blumenthalGetoorIndex_def]
  exact Real.sInf_nonneg fun _ hb ↦ hb.1.le

/-- Every Lévy measure on a normed group has Blumenthal–Getoor index at most `2`. -/
theorem IsLevyMeasure.blumenthalGetoorIndex_le_two [OpensMeasurableSpace E] {Q : Measure E}
    (hQ : IsLevyMeasure Q) : blumenthalGetoorIndex Q ≤ 2 :=
  blumenthalGetoorIndex_le_of_lt_top two_pos (two_lintegral_rpow_lt_top hQ)

/-- Every finite-variation Lévy measure on a normed group has Blumenthal–Getoor index at most `1`.
-/
theorem IsFiniteVariationLevyMeasure.blumenthalGetoorIndex_le_one [OpensMeasurableSpace E]
    {Q : Measure E} (hQ : IsFiniteVariationLevyMeasure Q) : blumenthalGetoorIndex Q ≤ 1 := by
  refine blumenthalGetoorIndex_le_of_lt_top one_pos ?_
  have hle : ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ (1 : ℝ)) ∂Q ≤
      ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂Q := by
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_mem measurableSet_norm_pos_lt_one] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_one]
    exact le_min le_rfl hx.2.le
  exact hle.trans_lt hQ.2

/-- Every subordinator Lévy measure on `ℝ` has Blumenthal–Getoor index at most `1`. -/
theorem IsSubordinatorLevyMeasure.blumenthalGetoorIndex_le_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) : blumenthalGetoorIndex Q ≤ 1 :=
  (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2.blumenthalGetoorIndex_le_one

end DefinitionAndBounds

section MomentIntegrability

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

private lemma lintegral_norm_rpow_mono [OpensMeasurableSpace E] (Q : Measure E)
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q ≤
      ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ a) ∂Q := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_norm_pos_lt_one] with x hx
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hab)

/-- Every Lévy measure integrates `‖x‖ ^ b` on `{0 < ‖x‖ < 1}` for any
`b > blumenthalGetoorIndex Q`. -/
theorem IsLevyMeasure.lintegral_rpow_lt_top_of_blumenthalGetoorIndex_lt [OpensMeasurableSpace E]
    {Q : Measure E} (hQ : IsLevyMeasure Q) {b : ℝ} (hb : blumenthalGetoorIndex Q < b)
    (_ : 0 < b) :
    ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤ := by
  have hne : {a : ℝ | 0 < a ∧
      ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ a) ∂Q < ⊤}.Nonempty :=
    ⟨2, two_pos, two_lintegral_rpow_lt_top hQ⟩
  rw [blumenthalGetoorIndex_def] at hb
  obtain ⟨a, ha, hab⟩ := (csInf_lt_iff (bddBelow_blumenthalGetoorSet Q) hne).mp hb
  exact (lintegral_norm_rpow_mono Q hab.le).trans_lt ha.2

private lemma lintegral_Ioo_rpow_eq_lintegral_norm_pos_lt_one {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) (b : ℝ) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ b) ∂Q =
      ∫⁻ x in {x : ℝ | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q := by
  have hsub1 : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | 0 < ‖x‖ ∧ ‖x‖ < 1} := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx
  have hsub2 : {x : ℝ | 0 < ‖x‖ ∧ ‖x‖ < 1} ⊆ Iic (0 : ℝ) ∪ Ioo 0 1 := fun x hx ↦ by
    rw [mem_ofPred_eq, Real.norm_eq_abs] at hx
    rcases le_or_gt x 0 with hx0 | hx0
    · exact Or.inl hx0
    · rw [abs_of_pos hx0] at hx
      exact Or.inr ⟨hx0, hx.2⟩
  refine le_antisymm ?_ ?_
  · refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans_le
        (lintegral_mono_set hsub1)
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
  · refine (lintegral_mono_set hsub2).trans ?_
    refine (lintegral_union_le _ _ _).trans_eq ?_
    rw [Measure.restrict_eq_zero.mpr hQ.1.2, lintegral_zero_measure, zero_add]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]

/-- Every subordinator Lévy measure integrates `x ^ b` on `(0, 1)` in `ℝ≥0∞` whenever
`blumenthalGetoorIndex Q < b`. -/
theorem IsSubordinatorLevyMeasure.lintegral_Ioo_rpow_lt_top {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {b : ℝ} (hb : blumenthalGetoorIndex Q < b) (hb0 : 0 < b) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ b) ∂Q < ⊤ := by
  rw [lintegral_Ioo_rpow_eq_lintegral_norm_pos_lt_one hQ]
  exact hQ.1.1.lintegral_rpow_lt_top_of_blumenthalGetoorIndex_lt hb hb0

/-- Every subordinator Lévy measure integrates `x ↦ x ^ b` on `(0, 1)` whenever
`blumenthalGetoorIndex Q < b`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_Ioo_rpow {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {b : ℝ} (hb : blumenthalGetoorIndex Q < b) (hb0 : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ b) (Ioo 0 1) Q := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ ↦ x ^ b).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)).trans_lt
    (hQ.lintegral_Ioo_rpow_lt_top hb hb0)

/-- Every subordinator Lévy measure integrates `x ↦ x ^ b` on `(0, 1]` whenever
`blumenthalGetoorIndex Q < b`. -/
theorem IsSubordinatorLevyMeasure.integrableOn_Ioc_rpow {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) {b : ℝ} (hb : blumenthalGetoorIndex Q < b) (hb0 : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ b) (Ioc 0 1) Q := by
  have h1 : Q {1} < ∞ :=
    (measure_mono (singleton_subset_iff.mpr (by norm_num : (1 : ℝ) ≤ ‖(1 : ℝ)‖))).trans_lt
      (hQ.1.1.measure_norm_ge_lt_top one_pos)
  rw [← Ioo_union_right zero_lt_one]
  exact (hQ.integrableOn_Ioo_rpow hb hb0).union (integrableOn_singleton (hx := h1))

end MomentIntegrability

section StructuralEvaluations

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- Any measure assigning finite mass to `{0 < ‖x‖ < 1}` has Blumenthal–Getoor index `0`. -/
theorem blumenthalGetoorIndex_eq_zero_of_measure_lt_top {Q : Measure E}
    (hQ : Q {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1} < ⊤) : blumenthalGetoorIndex Q = 0 := by
  refine le_antisymm ?_ (blumenthalGetoorIndex_nonneg Q)
  let S : Set ℝ := {b : ℝ | 0 < b ∧
    ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤}
  rw [blumenthalGetoorIndex_def]
  change sInf S ≤ 0
  rcases S.eq_empty_or_nonempty with hS | ⟨b₀, hb₀⟩
  · rw [hS, Real.sInf_empty]
  · refine le_of_not_gt fun hpos ↦ ?_
    let b : ℝ := min (sInf S / 2) b₀
    have hb_pos : 0 < b := lt_min (half_pos hpos) hb₀.1
    have hbb₀ : b ≤ b₀ := min_le_right _ _
    have hle_pt : ∀ x : E,
        ENNReal.ofReal (‖x‖ ^ b) ≤ 1 + ENNReal.ofReal (‖x‖ ^ b₀) := fun x ↦ by
      rcases le_or_gt ‖x‖ 1 with hx1 | hx1
      · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg x) hx1 hb_pos.le)).trans
          (by simp)
      · refine (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le hx1.le hbb₀)).trans ?_
        exact le_add_self
    have hfin : ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q < ⊤ := by
      refine (lintegral_mono hle_pt).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨hQ, hb₀.2⟩
    have hbS : sInf S ≤ b := csInf_le (bddBelow_blumenthalGetoorSet Q) ⟨hb_pos, hfin⟩
    linarith [min_le_left (sInf S / 2) b₀]

/-- Every finite measure has Blumenthal–Getoor index `0`. -/
theorem blumenthalGetoorIndex_eq_zero_of_isFiniteMeasure (Q : Measure E) [IsFiniteMeasure Q] :
    blumenthalGetoorIndex Q = 0 :=
  blumenthalGetoorIndex_eq_zero_of_measure_lt_top (measure_lt_top Q _)

/-- The Blumenthal–Getoor index of a sum of two Lévy measures is the maximum of their indices. -/
theorem IsLevyMeasure.blumenthalGetoorIndex_add [OpensMeasurableSpace E]
    {Q₁ Q₂ : Measure E} (hQ₁ : IsLevyMeasure Q₁) (hQ₂ : IsLevyMeasure Q₂) :
    blumenthalGetoorIndex (Q₁ + Q₂) =
      max (blumenthalGetoorIndex Q₁) (blumenthalGetoorIndex Q₂) := by
  have hQadd : IsLevyMeasure (Q₁ + Q₂) :=
    ⟨by simp [hQ₁.1, hQ₂.1],
      by rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hQ₁.2, hQ₂.2⟩⟩
  have hS_ne : {b : ℝ | 0 < b ∧
      ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂(Q₁ + Q₂) < ⊤}.Nonempty :=
    ⟨2, two_pos, two_lintegral_rpow_lt_top hQadd⟩
  have hsplit (b : ℝ) :
      ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂(Q₁ + Q₂) =
        (∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q₁) +
          ∫⁻ x in {x : E | 0 < ‖x‖ ∧ ‖x‖ < 1}, ENNReal.ofReal (‖x‖ ^ b) ∂Q₂ := by
    rw [Measure.restrict_add, lintegral_add_measure]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb1 : blumenthalGetoorIndex Q₁ < b := (le_max_left _ _).trans_lt hb
    have hb2 : blumenthalGetoorIndex Q₂ < b := (le_max_right _ _).trans_lt hb
    have hb0 : 0 < b := (blumenthalGetoorIndex_nonneg Q₁).trans_lt hb1
    refine blumenthalGetoorIndex_le_of_lt_top hb0 ?_
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr
      ⟨hQ₁.lintegral_rpow_lt_top_of_blumenthalGetoorIndex_lt hb1 hb0,
        hQ₂.lintegral_rpow_lt_top_of_blumenthalGetoorIndex_lt hb2 hb0⟩
  · apply max_le
    · rw [blumenthalGetoorIndex_def, blumenthalGetoorIndex_def]
      refine csInf_le_csInf (bddBelow_blumenthalGetoorSet Q₁) hS_ne fun b hb ↦ ?_
      rw [mem_ofPred_eq, hsplit, ENNReal.add_lt_top] at hb
      exact ⟨hb.1, hb.2.1⟩
    · rw [blumenthalGetoorIndex_def, blumenthalGetoorIndex_def]
      refine csInf_le_csInf (bddBelow_blumenthalGetoorSet Q₂) hS_ne fun b hb ↦ ?_
      rw [mem_ofPred_eq, hsplit, ENNReal.add_lt_top] at hb
      exact ⟨hb.1, hb.2.2⟩

/-- Every gamma Lévy measure (`a > 0`, `b > 0`) has Blumenthal–Getoor index `0`. -/
theorem blumenthalGetoorIndex_gammaLevyMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    blumenthalGetoorIndex (gammaLevyMeasure a b) = 0 := by
  have hsub := isSubordinatorLevyMeasure_gammaLevyMeasure ha hb
  refine le_antisymm ?_ (blumenthalGetoorIndex_nonneg _)
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
  refine blumenthalGetoorIndex_le_of_lt_top hε ?_
  rw [← lintegral_Ioo_rpow_eq_lintegral_norm_pos_lt_one hsub, gammaLevyMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_gammaLevyDensity a b).ennreal_ofReal (by fun_prop) measurableSet_Ioo]
  have hint : IntegrableOn (fun x : ℝ ↦ a * x ^ (ε - 1)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul a
  refine (setLIntegral_mono_ae (by fun_prop)
      ((ae_restrict_iff' measurableSet_Ioo).mp ?_)).trans_lt hint.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  change ENNReal.ofReal (gammaLevyDensity a b x) * ENNReal.ofReal (x ^ ε) ≤ ‖a * x ^ (ε - 1)‖ₑ
  rw [gammaLevyDensity_of_pos ha hb hx0, ← ENNReal.ofReal_mul (by positivity),
    Real.eNorm_eq_ofReal (mul_nonneg ha.le (Real.rpow_nonneg hx0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : x⁻¹ * x ^ ε = x ^ (ε - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0, add_comm, sub_eq_add_neg]
  calc a / x * Real.exp (-(x / b)) * x ^ ε
      = a * (x⁻¹ * x ^ ε) * Real.exp (-(x / b)) := by ring
    _ ≤ a * (x⁻¹ * x ^ ε) :=
        mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx0.le hb.le)))
    _ = a * x ^ (ε - 1) := by rw [hpow]

/-- Sharpness witness for the inverse Gaussian Lévy measure: for any `δ > 0`, `γ > 0`, and
`b ≤ 1 / 2`, the `b`-moment on `(0, 1)` diverges to `⊤`. -/
theorem lintegral_Ioo_rpow_inverseGaussianLevyMeasure_eq_top_of_le_half {δ γ b : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hb : b ≤ 1 / 2) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ b) ∂inverseGaussianLevyMeasure δ γ = ⊤ := by
  let c : ℝ := (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * γ ^ 2)
  have hc_pos : 0 < c := by positivity
  have hdiv : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) = ⊤ := by
    by_contra hne
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [HasFiniteIntegral]
      exact (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)).trans_lt (lt_top_iff_ne_top.mpr hne)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hint
    linarith
  have hle : ENNReal.ofReal c * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ b) ∂inverseGaussianLevyMeasure δ γ := by
    rw [inverseGaussianLevyMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_inverseGaussianLevyDensity δ γ).ennreal_ofReal (by fun_prop)
      measurableSet_Ioo, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    change ENNReal.ofReal c * ENNReal.ofReal (x ^ (-1 : ℝ)) ≤
      ENNReal.ofReal (inverseGaussianLevyDensity δ γ x) * ENNReal.ofReal (x ^ b)
    rw [inverseGaussianLevyDensity_of_pos hδ hγ hx0, ← ENNReal.ofReal_mul hc_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq3 : Real.sqrt (2 * Real.pi * x ^ 3) =
        Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
      rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
    have hpow : (x * Real.sqrt x)⁻¹ * x ^ b = x ^ (b - 3 / 2) := by
      rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one x, ← Real.rpow_neg hx0.le,
        mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1; ring
    have hexp : Real.exp (-(1 / 2) * γ ^ 2) ≤ Real.exp (-(1 / 2) * γ ^ 2 * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.2, sq_nonneg γ])
    have hrpow : x ^ (-1 : ℝ) ≤ x ^ (b - 3 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx.2.le (by linarith)
    calc c * x ^ (-1 : ℝ)
        ≤ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * γ ^ 2) * x ^ (b - 3 / 2) :=
          mul_le_mul_of_nonneg_left hrpow hc_pos.le
      _ ≤ (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * γ ^ 2 * x) * x ^ (b - 3 / 2) := by
          gcongr
      _ = δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x) * x ^ b := by
          rw [hsq3, ← hpow, div_mul_eq_div_div, div_eq_mul_inv (δ / Real.sqrt (2 * Real.pi))]; ring
  rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
  exact top_unique hle

/-- Every inverse Gaussian Lévy measure (`δ > 0`, `γ > 0`) has Blumenthal–Getoor index `1 / 2`.
-/
theorem blumenthalGetoorIndex_inverseGaussianLevyMeasure {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    blumenthalGetoorIndex (inverseGaussianLevyMeasure δ γ) = 1 / 2 := by
  have hsub := isSubordinatorLevyMeasure_inverseGaussianLevyMeasure hδ hγ
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb0 : 0 < b := lt_trans (by norm_num) hb
    refine blumenthalGetoorIndex_le_of_lt_top hb0 ?_
    rw [← lintegral_Ioo_rpow_eq_lintegral_norm_pos_lt_one hsub, inverseGaussianLevyMeasure_def,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_inverseGaussianLevyDensity δ γ).ennreal_ofReal (by fun_prop) measurableSet_Ioo]
    have hint : IntegrableOn
        (fun x : ℝ ↦ (δ / Real.sqrt (2 * Real.pi)) * x ^ (b - 3 / 2)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by linarith)).const_mul _
    refine (setLIntegral_mono_ae (by fun_prop)
        ((ae_restrict_iff' measurableSet_Ioo).mp ?_)).trans_lt hint.2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    change ENNReal.ofReal (inverseGaussianLevyDensity δ γ x) * ENNReal.ofReal (x ^ b) ≤
      ‖(δ / Real.sqrt (2 * Real.pi)) * x ^ (b - 3 / 2)‖ₑ
    rw [inverseGaussianLevyDensity_of_pos hδ hγ hx0, ← ENNReal.ofReal_mul (by positivity),
      Real.eNorm_eq_ofReal (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq3 : Real.sqrt (2 * Real.pi * x ^ 3) =
        Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by
      rw [Real.sqrt_mul (by positivity), show x ^ 3 = x ^ 2 * x by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
    have hpow : (x * Real.sqrt x)⁻¹ * x ^ b = x ^ (b - 3 / 2) := by
      rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one x, ← Real.rpow_neg hx0.le,
        mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 1; ring
    have hexp : Real.exp (-(1 / 2) * γ ^ 2 * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hx0.le, sq_nonneg γ])
    calc δ / Real.sqrt (2 * Real.pi * x ^ 3) * Real.exp (-(1 / 2) * γ ^ 2 * x) * x ^ b
        = (δ / Real.sqrt (2 * Real.pi)) * x ^ (b - 3 / 2) *
            Real.exp (-(1 / 2) * γ ^ 2 * x) := by
          rw [hsq3, ← hpow, div_mul_eq_div_div, div_eq_mul_inv (δ / Real.sqrt (2 * Real.pi))]; ring
      _ ≤ (δ / Real.sqrt (2 * Real.pi)) * x ^ (b - 3 / 2) :=
          mul_le_of_le_one_right (by positivity) hexp
  · have hne : {b : ℝ | 0 < b ∧
        ∫⁻ x in {x : ℝ | 0 < ‖x‖ ∧ ‖x‖ < 1},
          ENNReal.ofReal (‖x‖ ^ b) ∂inverseGaussianLevyMeasure δ γ < ⊤}.Nonempty :=
      ⟨2, two_pos, two_lintegral_rpow_lt_top hsub.1.1⟩
    rw [blumenthalGetoorIndex_def]
    refine le_csInf hne fun b hb ↦ ?_
    by_contra hlt
    push Not at hlt
    have htop := lintegral_Ioo_rpow_inverseGaussianLevyMeasure_eq_top_of_le_half hδ hγ hlt.le
    rw [lintegral_Ioo_rpow_eq_lintegral_norm_pos_lt_one hsub] at htop
    exact absurd hb.2 (by rw [htop]; exact not_lt_of_ge le_rfl)

end StructuralEvaluations

section SmallTimeJumpTail

private lemma one_sub_exp_neg_le_rpow {y ε : ℝ} (hy : 0 ≤ y) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - Real.exp (-y) ≤ y ^ ε := by
  have hmin : 1 - Real.exp (-y) ≤ min y 1 :=
    le_min (by linarith [Real.add_one_le_exp (-y)]) (by linarith [Real.exp_pos (-y)])
  have hu0 : 0 ≤ min y 1 := le_min hy zero_le_one
  have hu_le : min y 1 ≤ (min y 1) ^ ε := by
    rcases eq_or_lt_of_le hu0 with h0 | hu_pos
    · rw [← h0, Real.zero_rpow hε0.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hu_pos (min_le_right y 1) hε1
  exact hmin.trans (hu_le.trans (Real.rpow_le_rpow hu0 (min_le_left y 1) hε0.le))

/-- **Blumenthal–Getoor (1961) Theorem 3.1 small-time jump tail bound**: for a zero-drift
subordinator `J` with Lévy measure `Q` and `blumenthalGetoorIndex Q < ε ≤ 1`, and any `δ > 0`,
there exists `C > 0` such that `P(J s > s^(1/δ)) ≤ C * s^(1 - ε/δ)` for all `s ∈ (0, 1]`. -/
theorem HasZeroDriftSubordinatorLaw.probReal_gt_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P J Q) {ε δ : ℝ}
    (hε : blumenthalGetoorIndex Q < ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      P.real {ω | s ^ (1 / δ) < J s ω} ≤ C * s ^ (1 - ε / δ) := by
  have hP : IsProbabilityMeasure P := h.1.1.isProbabilityMeasure
  have hQ : IsSubordinatorLevyMeasure Q := h.2.1
  have hIoo_int : IntegrableOn (fun x : ℝ ↦ x ^ ε) (Ioo 0 1) Q :=
    hQ.integrableOn_Ioo_rpow hε hε0
  have hIci_lt : Q (Ici (1 : ℝ)) < ⊤ :=
    (measure_mono (show Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ ‖x‖} from fun x hx ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx)).trans_lt
      (hQ.1.1.measure_norm_ge_lt_top one_pos)
  let M : ℝ := max ((∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q) + (Q (Ici (1 : ℝ))).toReal) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdenom_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨M / (1 - Real.exp (-1)), div_pos hM_pos hdenom_pos, fun s hs ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2
  let lam : ℝ := (s ^ (1 / δ))⁻¹
  have hspow_pos : 0 < s ^ (1 / δ) := Real.rpow_pos_of_pos hs0 _
  have hlam_ge : 1 ≤ lam := (one_le_inv₀ hspow_pos).mpr
    (Real.rpow_le_one hs0.le hs1 (by positivity))
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam_ge
  have hIoo_exp : IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ioo 0 1) Q := by
    refine (hIoo_int.const_mul (lam ^ ε)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hnn : 0 ≤ 1 - Real.exp (-lam * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.1]))
    rw [Real.norm_of_nonneg hnn, neg_mul, ← Real.mul_rpow hlam0 hx.1.le]
    exact one_sub_exp_neg_le_rpow (mul_nonneg hlam0 hx.1.le) hε0 hε1
  have hIci_exp : IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ici 1) Q := by
    have hfin : IsFiniteMeasure (Q.restrict (Ici (1 : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hIci_lt⟩
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : 1 ≤ x)
    have hnn : 0 ≤ 1 - Real.exp (-lam * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [Real.norm_of_nonneg hnn]
    linarith [Real.exp_pos (-lam * x)]
  have hΦ_le : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q ≤ M * lam ^ ε := by
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one,
      setIntegral_union hdisj measurableSet_Ici hIoo_exp hIci_exp]
    have h1 : ∫ x in Ioo (0 : ℝ) 1, (1 - Real.exp (-lam * x)) ∂Q ≤
        lam ^ ε * ∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hIoo_exp (hIoo_int.const_mul _) measurableSet_Ioo fun x hx ↦ ?_
      rw [neg_mul, ← Real.mul_rpow hlam0 hx.1.le]
      exact one_sub_exp_neg_le_rpow (mul_nonneg hlam0 hx.1.le) hε0 hε1
    have h2 : ∫ x in Ici (1 : ℝ), (1 - Real.exp (-lam * x)) ∂Q ≤
        lam ^ ε * (Q (Ici (1 : ℝ))).toReal := by
      have hconst : lam ^ ε * (Q (Ici (1 : ℝ))).toReal =
          ∫ _ in Ici (1 : ℝ), lam ^ ε ∂Q := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      rw [hconst]
      have hfin : IsFiniteMeasure (Q.restrict (Ici (1 : ℝ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hIci_lt⟩
      refine setIntegral_mono_on hIci_exp (integrable_const _) measurableSet_Ici fun x _ ↦ ?_
      have h1pow : 1 ≤ lam ^ ε := Real.one_le_rpow hlam_ge hε0.le
      linarith [Real.exp_pos (-lam * x)]
    calc (∫ x in Ioo (0 : ℝ) 1, (1 - Real.exp (-lam * x)) ∂Q) +
          ∫ x in Ici (1 : ℝ), (1 - Real.exp (-lam * x)) ∂Q
        ≤ lam ^ ε * ∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q + lam ^ ε * (Q (Ici (1 : ℝ))).toReal :=
          add_le_add h1 h2
      _ = ((∫ x in Ioo (0 : ℝ) 1, x ^ ε ∂Q) + (Q (Ici (1 : ℝ))).toReal) * lam ^ ε := by ring
      _ ≤ M * lam ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam0 _)
  have hpow_eq : s * lam ^ ε = s ^ (1 - ε / δ) := by
    calc s * lam ^ ε = s ^ (1 : ℝ) * (s ^ (-(1 / δ))) ^ ε := by
          rw [Real.rpow_one, Real.rpow_neg hs0.le]
      _ = s ^ (1 : ℝ) * s ^ (-(ε / δ)) := by
          rw [← Real.rpow_mul hs0.le]; congr 2; ring
      _ = s ^ ((1 : ℝ) + -(ε / δ)) := (Real.rpow_add hs0 _ _).symm
      _ = s ^ (1 - ε / δ) := by rw [sub_eq_add_neg]
  let A : Set Ω := {ω | s ^ (1 / δ) < J s ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (h.1.1.measurable_eval hs0.le)
  have hint_exp : Integrable (fun ω ↦ Real.exp (-lam * J s ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (h.1.1.measurable_eval hs0.le))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [h.1.nonneg ω hs0.le])
  have hint_sub : Integrable (fun ω ↦ 1 - Real.exp (-lam * J s ω)) P :=
    (integrable_const 1).sub hint_exp
  have hmarkov : (1 - Real.exp (-1)) * P.real A ≤
      ∫ ω, (1 - Real.exp (-lam * J s ω)) ∂P := by
    have hconst : (1 - Real.exp (-1)) * P.real A = ∫ _ in A, (1 - Real.exp (-1)) ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine (setIntegral_mono_on (integrable_const _).integrableOn hint_sub.integrableOn hA
      fun ω (hω : s ^ (1 / δ) < J s ω) ↦ ?_).trans
      (setIntegral_le_integral hint_sub (ae_of_all _ fun ω ↦
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [h.1.nonneg ω hs0.le]))))
    have hmul : 1 ≤ lam * J s ω := by
      rw [← mul_inv_cancel₀ hspow_pos.ne', mul_comm (s ^ (1 / δ)) lam]
      exact mul_le_mul_of_nonneg_left hω.le hlam0
    linarith [Real.exp_le_exp.mpr (by linarith : -lam * J s ω ≤ -1)]
  have hexp_bound : ∫ ω, (1 - Real.exp (-lam * J s ω)) ∂P ≤
      s * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q := by
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
      mul_one, h.2.2 hs0.le hlam0]
    linarith [Real.add_one_le_exp (-s * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q)]
  have hfinal : (1 - Real.exp (-1)) * P.real A ≤ M * s ^ (1 - ε / δ) :=
    hmarkov.trans (hexp_bound.trans (by
      calc s * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Q
          ≤ s * (M * lam ^ ε) := mul_le_mul_of_nonneg_left hΦ_le hs0.le
        _ = M * (s * lam ^ ε) := by ring
        _ = M * s ^ (1 - ε / δ) := by rw [hpow_eq]))
  exact (le_div_iff₀' hdenom_pos).mpr hfinal |>.trans_eq (by ring)

end SmallTimeJumpTail

section Witnesses

/-- Non-vacuity and superposition witness: the sum of the gamma and inverse Gaussian Lévy
measures has Blumenthal–Getoor index `1 / 2`. -/
theorem blumenthalGetoorIndex_gamma_inverseGaussian_add_witness :
    blumenthalGetoorIndex (gammaLevyMeasure 1 1 + inverseGaussianLevyMeasure 1 1) = 1 / 2 := by
  have h1 := (isSubordinatorLevyMeasure_gammaLevyMeasure one_pos one_pos).1.1
  have h2 := (isSubordinatorLevyMeasure_inverseGaussianLevyMeasure one_pos one_pos).1.1
  rw [h1.blumenthalGetoorIndex_add h2, blumenthalGetoorIndex_gammaLevyMeasure one_pos one_pos,
    blumenthalGetoorIndex_inverseGaussianLevyMeasure one_pos one_pos]
  norm_num

/-- Non-vacuity witness for finite measures: the Dirac measure at `1 / 2` has Blumenthal–Getoor
index `0`. -/
theorem blumenthalGetoorIndex_dirac_witness :
    blumenthalGetoorIndex (Measure.dirac (1 / 2 : ℝ)) = 0 :=
  blumenthalGetoorIndex_eq_zero_of_isFiniteMeasure _

/-- Non-vacuity witness for `HasZeroDriftSubordinatorLaw.probReal_gt_rpow_le`: the canonical
inverse Gaussian subordinator (`δ = 1`, `γ = 1`, Blumenthal–Getoor index `1 / 2`) satisfies
a uniform small-time tail bound at exponent `ε = 3 / 4`, `δ = 1`. -/
theorem inverseGaussianProcess_probReal_gt_rpow_le_witness :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ((volume.restrict (Ioi (0 : ℝ))).prod (inverseGaussianLevyMeasure 1 1)).poissonLaw.real
          {ω | s < inverseGaussianProcess 1 1 s ω} ≤
        C * s ^ (1 - (3 / 4 : ℝ) / 1) := by
  have h := (hasZeroDriftSubordinatorLaw_inverseGaussianProcess one_pos one_pos).probReal_gt_rpow_le
    (ε := 3 / 4) (δ := 1)
    (by rw [blumenthalGetoorIndex_inverseGaussianLevyMeasure one_pos one_pos]; norm_num)
    (by norm_num) (by norm_num) one_pos
  simpa using h

end Witnesses

end ProbabilityTheory
