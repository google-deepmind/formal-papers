/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PaperLib.Topology.MetricSpace.BoxDimension

/-!
# Upper Capacity of Probability Measures in Pseudometric Spaces

This module formalizes the $\delta$-relaxed ball covering numbers
`PaperLib.MeasureTheory.measureBallCovCard`, the $\delta$-scale upper capacity
`PaperLib.MeasureTheory.scaleUpperCapacity`, and the upper capacity
`PaperLib.MeasureTheory.upperCapacity` of a probability measure on a pseudometric space, together
with Fathi's scale-discretization lemma and exact evaluations on Dirac measures and the unit
circle. While the definitions accept an arbitrary `Measure X` for convenience, total mass `1` is
built into the coverage threshold $1 - \delta$, so the geometric interpretation and dimension
bounds apply to probability measures (`IsProbabilityMeasure μ`).

## Main definitions

- `PaperLib.MeasureTheory.measureBallCovCard`: minimal cardinality in `ℕ∞` of a finite open
  $\beta$-ball cover capturing at least $\mu$-mass $1 - \delta$.
- `PaperLib.MeasureTheory.scaleUpperCapacity`: $\delta$-scale upper capacity as $\beta \to 0^+$.
- `PaperLib.MeasureTheory.upperCapacity`: upper capacity
  $\sup_{\delta > 0} \overline{\mathrm{Cap}}_\delta(\mu)$.

## Main results

- `PaperLib.MeasureTheory.measureBallCovCard_eq_iInf_subset`,
  `PaperLib.MeasureTheory.measureBallCovCard_eq_zero_of_one_le`,
  `PaperLib.MeasureTheory.measureBallCovCard_pos_of_lt_one`,
  `PaperLib.MeasureTheory.measureBallCovCard_anti_radius`,
  `PaperLib.MeasureTheory.measureBallCovCard_anti_delta`,
  `PaperLib.MeasureTheory.measureBallCovCard_dirac_le_one`,
  `PaperLib.MeasureTheory.measureBallCovCard_le_coveringNumber`:
  subset-cover characterization, boundary values, monotonicity, and internal covering-number bound.
- `PaperLib.MeasureTheory.scaleUpperCapacity_eq_toENNReal_limsup_ereal`,
  `PaperLib.MeasureTheory.scaleUpperCapacity_anti_delta`,
  `PaperLib.MeasureTheory.scaleUpperCapacity_eq_zero_of_one_le`,
  `PaperLib.MeasureTheory.scaleUpperCapacity_dirac`:
  `EReal` characterization, monotonicity in $\delta$, vanishing for $\delta \ge 1$, and vanishing
  on Dirac masses.
- `PaperLib.MeasureTheory.scaleUpperCapacity_le_upperCapacity`,
  `PaperLib.MeasureTheory.upperCapacity_eq_iSup_Ioo`,
  `PaperLib.MeasureTheory.tendsto_scaleUpperCapacity_eq_upperCapacity`,
  `PaperLib.MeasureTheory.tendsto_scaleUpperCapacity_ofReal_eq_upperCapacity`:
  $(0, 1)$-supremum reduction and $\delta \to 0^+$ limit characterization of upper capacity.
- `PaperLib.MeasureTheory.limsup_log_div_negLog_comp_inv_pow_eq`,
  `PaperLib.MeasureTheory.limsup_log_div_negLog_comp_inv_pow_sub_one_eq`,
  `PaperLib.MeasureTheory.scaleUpperCapacity_eq_limsup_inv_pow`:
  Fathi's scale-discretization lemma along geometric progressions $k^{-n}\gamma$ ($k > 1$,
  $\gamma > 0$) for antitone functions on $(0, \infty)$ and its specialization to
  `PaperLib.MeasureTheory.scaleUpperCapacity`.
- `PaperLib.MeasureTheory.upperCapacity_dirac`,
  `PaperLib.MeasureTheory.upperCapacity_le_upperBoxDim`,
  `PaperLib.MeasureTheory.upperBoxDim_univ_unitAddCircle`,
  `PaperLib.MeasureTheory.upperCapacity_volume_unitAddCircle`:
  vanishing on Dirac measures, domination by ambient upper box-counting dimension for probability
  measures, and exact evaluation on `UnitAddCircle`.

## References

- A. Fathi, *Expansiveness, hyperbolicity and Hausdorff dimension*, Comm. Math. Phys. **126**
  (1989), 249–262, `doi:10.1007/bf02125125`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`,
  `ISBN 0-521-46576-1`.
- Y. B. Pesin, *Dimension Theory in Dynamical Systems*, Chicago Lectures in Mathematics,
  University of Chicago Press, 1997, `doi:10.7208/chicago/9780226662237.001.0001`.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  John Wiley & Sons, 2014, `ISBN 978-1-119-94239-9`.
* C. A. Morales, *A measure-theoretic expansion exponent*, arXiv:2504.16456 (2025) (source
  licensed under CC BY 4.0).

## Tags

upper capacity, box-counting dimension, ball covering number, scale discretization,
pseudometric space
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Measure Ball Covering Numbers -/

section MeasureBallCovCard

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The minimal cardinality in $\mathbb{N}_\infty$ of a finite subset $S \subseteq X$ whose open
$\beta$-balls capture at least $\mu$-mass $1 - \delta$. Intended for probability measures
(`IsProbabilityMeasure μ`), since total mass `1` is built into the threshold $1 - \delta$. -/
@[expose] noncomputable def measureBallCovCard (μ : Measure X) (β : ℝ) (δ : ℝ≥0∞) : ℕ∞ :=
  ⨅ (S : Finset X) (_ : 1 - δ ≤ μ (⋃ x ∈ S, Metric.ball x β)), (S.card : ℕ∞)

/-- Definitional unfolding of `PaperLib.MeasureTheory.measureBallCovCard`. -/
theorem measureBallCovCard_def (μ : Measure X) (β : ℝ) (δ : ℝ≥0∞) :
    measureBallCovCard μ β δ =
      ⨅ (S : Finset X) (_ : 1 - δ ≤ μ (⋃ x ∈ S, Metric.ball x β)), (S.card : ℕ∞) :=
  rfl

/-- Any finite center set `S` whose open $\beta$-balls capture at least mass $1 - \delta$ bounds
`PaperLib.MeasureTheory.measureBallCovCard μ β δ` above by `S.card`. -/
theorem measureBallCovCard_le_card {μ : Measure X} {β : ℝ} {δ : ℝ≥0∞} {S : Finset X}
    (hS : 1 - δ ≤ μ (⋃ x ∈ S, Metric.ball x β)) :
    measureBallCovCard μ β δ ≤ S.card :=
  iInf₂_le S hS

/-- Characterization of `PaperLib.MeasureTheory.measureBallCovCard` via finite center sets
`F : Set X` whose open $\beta$-balls cover some subset `A : Set X` of $\mu$-measure at least
$1 - \delta$. -/
theorem measureBallCovCard_eq_iInf_subset (μ : Measure X) (β : ℝ) (δ : ℝ≥0∞) :
    measureBallCovCard μ β δ =
      ⨅ (F : Set X) (_ : F.Finite) (A : Set X) (_ : 1 - δ ≤ μ A)
        (_ : A ⊆ ⋃ x ∈ F, Metric.ball x β), F.encard := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun F ↦ le_iInf fun hF ↦ le_iInf fun A ↦ le_iInf fun hA ↦
      le_iInf fun hcov ↦ ?_
    let S : Finset X := hF.toFinset
    have hball_eq : (⋃ x ∈ S, Metric.ball x β) = ⋃ x ∈ F, Metric.ball x β := by
      ext y
      simp [S, hF.mem_toFinset]
    have hS : 1 - δ ≤ μ (⋃ x ∈ S, Metric.ball x β) := by
      rw [hball_eq]
      exact hA.trans (measure_mono hcov)
    exact (measureBallCovCard_le_card hS).trans_eq hF.encard_eq_coe_toFinset_card.symm
  · refine le_iInf₂ fun S hS ↦ ?_
    refine iInf_le_of_le (S : Set X) <| iInf_le_of_le S.finite_toSet <|
      iInf_le_of_le (⋃ x ∈ S, Metric.ball x β) <| iInf_le_of_le hS ?_
    have hcov : (⋃ x ∈ S, Metric.ball x β) ⊆ ⋃ x ∈ (S : Set X), Metric.ball x β := by
      intro y hy
      simpa using hy
    exact (iInf_le _ hcov).trans_eq (Set.encard_coe_eq_coe_finsetCard S)

/-- If $1 \le \delta$, then $1 - \delta = 0$ and
`PaperLib.MeasureTheory.measureBallCovCard μ β δ = 0`. -/
theorem measureBallCovCard_eq_zero_of_one_le (μ : Measure X) (β : ℝ) {δ : ℝ≥0∞}
    (hδ : 1 ≤ δ) : measureBallCovCard μ β δ = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using measureBallCovCard_le_card (μ := μ) (β := β) (δ := δ) (S := ∅)
    (by simp [tsub_eq_zero_of_le hδ])

@[simp]
theorem measureBallCovCard_one (μ : Measure X) (β : ℝ) :
    measureBallCovCard μ β 1 = 0 :=
  measureBallCovCard_eq_zero_of_one_le μ β le_rfl

/-- For $\delta < 1$, any covering capturing mass at least $1 - \delta > 0$ must be nonempty, so
$1 \le \mathrm{measureBallCovCard}\ \mu\ \beta\ \delta$. -/
theorem measureBallCovCard_pos_of_lt_one (μ : Measure X) (β : ℝ) {δ : ℝ≥0∞}
    (hδ : δ < 1) : 1 ≤ measureBallCovCard μ β δ := by
  refine le_iInf₂ fun S hS ↦ ?_
  by_cases hSne : S.Nonempty
  · exact Nat.one_le_cast.mpr hSne.card_pos
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne] at hS
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measure_empty,
      nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at hS
    exact absurd hS hδ.not_ge

/-- `PaperLib.MeasureTheory.measureBallCovCard` is antitone in the ball radius $\beta$. -/
@[gcongr]
theorem measureBallCovCard_anti_radius (μ : Measure X) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (δ : ℝ≥0∞) : measureBallCovCard μ β₂ δ ≤ measureBallCovCard μ β₁ δ := by
  refine le_iInf₂ fun S hS ↦ measureBallCovCard_le_card (hS.trans (measure_mono ?_))
  exact iUnion₂_mono fun x _ ↦ Metric.ball_subset_ball hβ

/-- `PaperLib.MeasureTheory.measureBallCovCard` is antitone in the neglected mass parameter
$\delta$. -/
@[gcongr]
theorem measureBallCovCard_anti_delta (μ : Measure X) (β : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (hδ : δ₁ ≤ δ₂) : measureBallCovCard μ β δ₂ ≤ measureBallCovCard μ β δ₁ :=
  le_iInf₂ fun _ hS ↦ measureBallCovCard_le_card ((tsub_le_tsub_left hδ 1).trans hS)

/-- For every point $x \in X$ and positive radius $\beta > 0$,
`PaperLib.MeasureTheory.measureBallCovCard (Measure.dirac x) β δ ≤ 1`. -/
theorem measureBallCovCard_dirac_le_one (x : X) {β : ℝ} (hβ : 0 < β) (δ : ℝ≥0∞) :
    measureBallCovCard (Measure.dirac x) β δ ≤ 1 := by
  have hS : 1 - δ ≤ Measure.dirac x (⋃ y ∈ ({x} : Finset X), Metric.ball y β) := by
    have hmem : x ∈ (⋃ y ∈ ({x} : Finset X), Metric.ball y β) := by
      simp [Metric.mem_ball, dist_self, hβ]
    rw [Measure.dirac_apply_of_mem hmem]
    exact tsub_le_self
  simpa using measureBallCovCard_le_card hS

/-- For a probability measure $\mu$ and $\beta > 0$,
`PaperLib.MeasureTheory.measureBallCovCard μ β δ` is bounded above by the internal
$(\beta / 2)$-covering number of `Set.univ`. -/
theorem measureBallCovCard_le_coveringNumber (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) (δ : ℝ≥0∞) :
    measureBallCovCard μ β δ ≤ Metric.coveringNumber (β / 2).toNNReal (Set.univ : Set X) := by
  by_cases htop : Metric.coveringNumber (β / 2).toNNReal (Set.univ : Set X) = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨C, _, hCfin, hCcov, hCcard⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    let S : Finset X := hCfin.toFinset
    have huniv : (⋃ x ∈ S, Metric.ball x β) = Set.univ := by
      refine eq_univ_iff_forall.mpr fun y ↦ ?_
      obtain ⟨x, hxC, hyx⟩ := mem_iUnion₂.mp (hCcov.subset_iUnion_closedBall (mem_univ y))
      refine mem_iUnion₂.mpr ⟨x, hCfin.mem_toFinset.mpr hxC, Metric.mem_ball.mpr ?_⟩
      have hle : dist y x ≤ ((β / 2).toNNReal : ℝ) := Metric.mem_closedBall.mp hyx
      rw [Real.coe_toNNReal _ (half_pos hβ).le] at hle
      linarith
    have hS : 1 - δ ≤ μ (⋃ x ∈ S, Metric.ball x β) := by
      rw [huniv, measure_univ]
      exact tsub_le_self
    calc
      measureBallCovCard μ β δ ≤ (S.card : ℕ∞) := measureBallCovCard_le_card hS
      _ = C.encard := hCfin.encard_eq_coe_toFinset_card.symm
      _ = Metric.coveringNumber (β / 2).toNNReal (Set.univ : Set X) := hCcard

end MeasureBallCovCard

/-! ### Scale Upper Capacity and Upper Capacity -/

section UpperCapacityDef

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- The $\delta$-scale upper capacity $\overline{\mathrm{Cap}}_\delta(\mu) \in [0, \infty]$ of a
probability measure $\mu$, defined as the upper limit as $\beta \to 0^+$ of
$(\log N_\delta(\mu, \beta))_+ / (-\log \beta)$. Because `measureBallCovCard` uses total mass `1`
in the threshold $1 - \delta$, this definition is intended for probability measures. -/
@[expose] noncomputable def scaleUpperCapacity (μ : Measure X) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  Filter.limsup (fun β : ℝ ↦
    (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal / ENNReal.ofReal (-Real.log β))
    (𝓝[>] 0)

/-- Definitional unfolding of `PaperLib.MeasureTheory.scaleUpperCapacity`. -/
theorem scaleUpperCapacity_def (μ : Measure X) (δ : ℝ≥0∞) :
    scaleUpperCapacity μ δ =
      Filter.limsup (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal / ENNReal.ofReal (-Real.log β))
        (𝓝[>] 0) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.scaleUpperCapacity` as the nonnegative part
`.toENNReal` of the `EReal`-valued `Filter.limsup` of
`ENNReal.log (measureBallCovCard μ β δ) / (-Real.log β)`. -/
theorem scaleUpperCapacity_eq_toENNReal_limsup_ereal (μ : Measure X) (δ : ℝ≥0∞) :
    scaleUpperCapacity μ δ =
      (Filter.limsup (fun β : ℝ ↦
        ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) / ((-Real.log β : ℝ) : EReal))
        (𝓝[>] 0)).toENNReal := by
  have hcongr :
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal / ENNReal.ofReal (-Real.log β))
        =ᶠ[𝓝[>] 0]
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) /
          ((-Real.log β : ℝ) : EReal)).toENNReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    have hnlog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ.1 hβ.2)
    have hinv_nonneg : (0 : EReal) ≤ (((-Real.log β)⁻¹ : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (inv_pos.mpr hnlog_pos).le
    rw [div_eq_mul_inv,
      show ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) / ((-Real.log β : ℝ) : EReal) =
        ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) * (((-Real.log β)⁻¹ : ℝ) : EReal) from rfl,
      EReal.toENNReal_mul' hinv_nonneg, EReal.real_coe_toENNReal,
      ENNReal.ofReal_inv_of_pos hnlog_pos]
  rw [scaleUpperCapacity_def, Filter.limsup_congr hcongr]
  have hmono : Monotone EReal.toENNReal := fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  exact (hmono.map_limsup_of_continuousAt
    (fun β : ℝ ↦ ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) / ((-Real.log β : ℝ) : EReal))
    EReal.continuous_toENNReal.continuousAt).symm

/-- `PaperLib.MeasureTheory.scaleUpperCapacity` is antitone in the neglected mass parameter
$\delta$. -/
@[gcongr]
theorem scaleUpperCapacity_anti_delta (μ : Measure X) {δ₁ δ₂ : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) :
    scaleUpperCapacity μ δ₂ ≤ scaleUpperCapacity μ δ₁ := by
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with β _
  exact ENNReal.div_le_div_right
    (EReal.toENNReal_le_toENNReal
      (ENNReal.log_le_log (ENat.toENNReal_mono (measureBallCovCard_anti_delta μ β hδ))))
    _

/-- For $1 \le \delta$, `PaperLib.MeasureTheory.scaleUpperCapacity μ δ = 0`. -/
theorem scaleUpperCapacity_eq_zero_of_one_le (μ : Measure X) {δ : ℝ≥0∞} (hδ : 1 ≤ δ) :
    scaleUpperCapacity μ δ = 0 := by
  have hzero :
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal / ENNReal.ofReal (-Real.log β))
        =ᶠ[𝓝[>] 0] (fun _ : ℝ ↦ (0 : ℝ≥0∞)) :=
    Filter.Eventually.of_forall fun β ↦ by
      simp [measureBallCovCard_eq_zero_of_one_le μ β hδ]
  rw [scaleUpperCapacity_def, Filter.limsup_congr hzero, Filter.limsup_const]

@[simp]
theorem scaleUpperCapacity_one (μ : Measure X) :
    scaleUpperCapacity μ 1 = 0 :=
  scaleUpperCapacity_eq_zero_of_one_le μ le_rfl

/-- Every Dirac mass `Measure.dirac x` satisfies
`PaperLib.MeasureTheory.scaleUpperCapacity (Measure.dirac x) δ = 0` at every scale $\delta$. -/
theorem scaleUpperCapacity_dirac (x : X) (δ : ℝ≥0∞) :
    scaleUpperCapacity (Measure.dirac x) δ = 0 := by
  have hzero :
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard (Measure.dirac x) β δ : ℝ≥0∞)).toENNReal /
          ENNReal.ofReal (-Real.log β))
        =ᶠ[𝓝[>] 0] (fun _ : ℝ ↦ (0 : ℝ≥0∞)) := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have hcard : (measureBallCovCard (Measure.dirac x) β δ : ℝ≥0∞) ≤ 1 := by
      simpa using ENat.toENNReal_mono (measureBallCovCard_dirac_le_one x hβ δ)
    have hlog : ENNReal.log (measureBallCovCard (Measure.dirac x) β δ : ℝ≥0∞) ≤ 0 :=
      (ENNReal.log_le_log hcard).trans_eq ENNReal.log_one
    simp [EReal.toENNReal_of_nonpos hlog]
  rw [scaleUpperCapacity_def, Filter.limsup_congr hzero, Filter.limsup_const]

/-- The upper capacity $\overline{\mathrm{Cap}}(\mu) \in [0, \infty]$ of a probability measure
$\mu$, defined as $\sup_{\delta > 0} \overline{\mathrm{Cap}}_\delta(\mu)$. Because total mass `1`
is built into `measureBallCovCard`, this definition is intended for probability measures. -/
@[expose] noncomputable def upperCapacity (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), scaleUpperCapacity μ δ

/-- Definitional unfolding of `PaperLib.MeasureTheory.upperCapacity`. -/
theorem upperCapacity_def (μ : Measure X) :
    upperCapacity μ = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), scaleUpperCapacity μ δ :=
  rfl

/-- For every $\delta > 0$, `scaleUpperCapacity μ δ ≤ upperCapacity μ`. -/
theorem scaleUpperCapacity_le_upperCapacity (μ : Measure X) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    scaleUpperCapacity μ δ ≤ upperCapacity μ :=
  le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ scaleUpperCapacity μ δ) δ hδ

/-- Since `scaleUpperCapacity μ δ = 0` for $1 \le \delta$,
`PaperLib.MeasureTheory.upperCapacity μ` equals the supremum over $0 < \delta < 1$. -/
theorem upperCapacity_eq_iSup_Ioo (μ : Measure X) :
    upperCapacity μ = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ ∧ δ < 1), scaleUpperCapacity μ δ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ↦ ?_
    rcases lt_or_ge δ 1 with hlt | hge
    · exact le_iSup₂ (f := fun δ (_ : 0 < δ ∧ δ < 1) ↦ scaleUpperCapacity μ δ) δ ⟨hδ, hlt⟩
    · rw [scaleUpperCapacity_eq_zero_of_one_le μ hge]
      exact zero_le
  · exact iSup₂_le fun δ hδ ↦ scaleUpperCapacity_le_upperCapacity μ hδ.1

/-- As $\delta \to 0^+$ in $\mathbb{R}_{\ge 0\infty}$, `scaleUpperCapacity μ δ` converges to
`upperCapacity μ`. -/
theorem tendsto_scaleUpperCapacity_eq_upperCapacity (μ : Measure X) :
    Filter.Tendsto (scaleUpperCapacity μ) (𝓝[>] 0) (𝓝 (upperCapacity μ)) := by
  have hanti : Antitone (scaleUpperCapacity μ) := fun _ _ h ↦ scaleUpperCapacity_anti_delta μ h
  have ht := hanti.tendsto_nhdsGT 0
  have hsup : sSup (scaleUpperCapacity μ '' Ioi 0) = upperCapacity μ := by
    rw [sSup_image, upperCapacity_def]
    rfl
  rwa [hsup] at ht

/-- As $d \to 0^+$ in $\mathbb{R}$, `scaleUpperCapacity μ (ENNReal.ofReal d)` converges to
`upperCapacity μ`. -/
theorem tendsto_scaleUpperCapacity_ofReal_eq_upperCapacity (μ : Measure X) :
    Filter.Tendsto (fun d : ℝ ↦ scaleUpperCapacity μ (ENNReal.ofReal d)) (𝓝[>] 0)
      (𝓝 (upperCapacity μ)) := by
  have hofReal : Filter.Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0∞)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      exact ENNReal.ofReal_pos.mpr hd
  exact (tendsto_scaleUpperCapacity_eq_upperCapacity μ).comp hofReal

end UpperCapacityDef

/-! ### Fathi's Scale-Discretization Lemma -/

section ScaleDiscretization

private lemma tendsto_inv_pow_mul_nhdsGT_zero {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) :
    Filter.Tendsto (fun n : ℕ ↦ k ^ (-(n : ℝ)) * γ) Filter.atTop (𝓝[>] 0) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hpow : Filter.Tendsto (fun n : ℕ ↦ k ^ (-(n : ℝ))) Filter.atTop (𝓝 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hk_pos.le) (inv_lt_one_of_one_lt₀ hk)
      refine ht.congr fun n ↦ ?_
      rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hk_pos.le]
    simpa using hpow.mul_const γ
  · exact Filter.Eventually.of_forall fun n ↦ mul_pos (Real.rpow_pos_of_pos hk_pos _) hγ

/-- **Fathi's Scale-Discretization Lemma.** For any function $\varphi : \mathbb{R} \to
\mathbb{R}_{\ge 0\infty}$ that is antitone on $(0, \infty)$ and any geometric sequence
$\beta_n = k^{-n}\gamma$ ($k > 1$, $\gamma > 0$), the sequential `Filter.limsup` of
$(\log \varphi(\beta_n))_+ / (-\log \beta_n)$ as $n \to \infty$ coincides with the continuous
`Filter.limsup` as $\beta \to 0^+$. -/
theorem limsup_log_div_negLog_comp_inv_pow_eq {φ : ℝ → ℝ≥0∞}
    (hφ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → φ b ≤ φ a) {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) :
    Filter.limsup (fun n : ℕ ↦
      (ENNReal.log (φ (k ^ (-(n : ℝ)) * γ))).toENNReal /
        ENNReal.ofReal (-Real.log (k ^ (-(n : ℝ)) * γ))) Filter.atTop =
      Filter.limsup (fun β : ℝ ↦
        (ENNReal.log (φ β)).toENNReal / ENNReal.ofReal (-Real.log β)) (𝓝[>] 0) := by
  -- Step 1: Establish the sequential upper bound via `r n = k ^ (-(n : ℝ)) * γ → 0⁺`.
  have hk_pos : 0 < k := zero_lt_one.trans hk
  let r : ℕ → ℝ := fun n ↦ k ^ (-(n : ℝ)) * γ
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ mul_pos (Real.rpow_pos_of_pos hk_pos _) hγ
  have hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
    tendsto_inv_pow_mul_nhdsGT_zero hk hγ
  refine le_antisymm
    (hr_tendsto.limsup_comp_le_limsup
      (u := fun β : ℝ ↦ (ENNReal.log (φ β)).toENNReal / ENNReal.ofReal (-Real.log β))) ?_
  -- Step 2: Reduce the reverse bound to showing `limsup_{β→0⁺} ≤ b` for any `b > L` (`a ∈ (L, b)`).
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with rfl | hb_top
  · exact le_top
  obtain ⟨a, haL, hab⟩ := exists_between hb
  have ha_pos : 0 < a := lt_of_le_of_lt zero_le haL
  have ha_top : a < ⊤ := hab.trans hb_top
  have hba_gt_one : 1 < b / a := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl ha_pos.ne') (Or.inl ha_top.ne), one_mul]
    exact hab
  have hba_ne_top : b / a ≠ ⊤ := ENNReal.div_ne_top hb_top.ne ha_pos.ne'
  let c : ℝ := (b / a).toReal
  have hc_gt_one : 1 < c := by
    have hc_pos : 0 < c := ENNReal.toReal_pos (zero_lt_one.trans hba_gt_one).ne' hba_ne_top
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hba_ne_top] at hba_gt_one
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hba_gt_one
  have hc_ofReal : ENNReal.ofReal c = b / a := ENNReal.ofReal_toReal hba_ne_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt haL)
  have hlog_div_atTop :
      Filter.Tendsto (fun β : ℝ ↦ Real.log (γ / β) / Real.log k) (𝓝[>] 0) Filter.atTop := by
    have hdiv : Filter.Tendsto (fun β : ℝ ↦ γ / β) (𝓝[>] 0) Filter.atTop := by
      simpa only [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop hγ tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_log_atTop.comp hdiv).atTop_div_const (Real.log_pos hk)
  have hratio_tendsto :
      Filter.Tendsto (fun β : ℝ ↦ 1 + Real.log k / (-Real.log β)) (𝓝[>] 0) (𝓝 1) := by
    have hnlog : Filter.Tendsto (fun β : ℝ ↦ -Real.log β) (𝓝[>] 0) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hnlog)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hγ zero_lt_one),
    hlog_div_atTop.eventually_ge_atTop (N : ℝ),
    hratio_tendsto.eventually (Iic_mem_nhds hc_gt_one)] with β hβ hβN hβc
  -- Step 3: Bracket `β` between `r (n + 1)` and `r n` for `n = ⌊log(γ / β) / log k⌋₊ ≥ N`.
  have hβ_pos : 0 < β := hβ.1
  have hβ_lt_γ : β < γ := hβ.2.trans_le (min_le_left _ _)
  have hβ_lt_one : β < 1 := hβ.2.trans_le (min_le_right _ _)
  have hlog_k_pos : 0 < Real.log k := Real.log_pos hk
  have hlog_ratio_nonneg : 0 ≤ Real.log (γ / β) / Real.log k :=
    div_nonneg (Real.log_nonneg ((one_le_div hβ_pos).mpr hβ_lt_γ.le)) hlog_k_pos.le
  let n : ℕ := ⌊Real.log (γ / β) / Real.log k⌋₊
  have hn_ge : N ≤ n := Nat.le_floor hβN
  have hfloor_lt : Real.log (γ / β) < ((n + 1 : ℕ) : ℝ) * Real.log k := by
    have hlt := (div_lt_iff₀ hlog_k_pos).mp (Nat.lt_floor_add_one (Real.log (γ / β) / Real.log k))
    simpa [n, Nat.cast_add, Nat.cast_one] using hlt
  have hle_floor : (n : ℝ) * Real.log k ≤ Real.log (γ / β) :=
    (le_div_iff₀ hlog_k_pos).mp (Nat.floor_le hlog_ratio_nonneg)
  have hr_succ_lt : r (n + 1) < β := by
    have hexp := Real.exp_lt_exp.mpr hfloor_lt
    rw [Real.exp_log (div_pos hγ hβ_pos), ← Real.log_rpow hk_pos,
      Real.exp_log (Real.rpow_pos_of_pos hk_pos _)] at hexp
    have hlt : γ < k ^ ((n + 1 : ℕ) : ℝ) * β := (div_lt_iff₀ hβ_pos).mp hexp
    have hpow_pos : 0 < k ^ ((n + 1 : ℕ) : ℝ) := Real.rpow_pos_of_pos hk_pos _
    calc
      r (n + 1) = (k ^ ((n + 1 : ℕ) : ℝ))⁻¹ * γ := by
        simp only [r, Real.rpow_neg hk_pos.le]
      _ < β := by
        rw [inv_mul_lt_iff₀ hpow_pos]
        exact hlt
  have hβ_le_rn : β ≤ r n := by
    have hexp := Real.exp_le_exp.mpr hle_floor
    rw [Real.exp_log (div_pos hγ hβ_pos), ← Real.log_rpow hk_pos,
      Real.exp_log (Real.rpow_pos_of_pos hk_pos _)] at hexp
    have hle : k ^ (n : ℝ) * β ≤ γ := (le_div_iff₀ hβ_pos).mp hexp
    have hpow_pos : 0 < k ^ (n : ℝ) := Real.rpow_pos_of_pos hk_pos _
    calc
      β ≤ (k ^ (n : ℝ))⁻¹ * γ := by
        rw [le_inv_mul_iff₀ hpow_pos]
        exact hle
      _ = r n := by simp only [r, Real.rpow_neg hk_pos.le]
  have hk_inv_le : k⁻¹ * β ≤ r (n + 1) := by
    have hr_eq : r (n + 1) = k⁻¹ * r n := by
      dsimp [r]
      rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, Real.rpow_add hk_pos,
        Real.rpow_neg_one, mul_assoc]
    rw [hr_eq]
    exact mul_le_mul_of_nonneg_left hβ_le_rn (inv_nonneg.mpr hk_pos.le)
  -- Step 4: Combine antitonicity of `φ` with `-log(r (n + 1)) ≤ c * (-log β)` to conclude `≤ b`.
  have hr_succ_lt_one : r (n + 1) < 1 := hr_succ_lt.trans hβ_lt_one
  have hnlog_β_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt_one)
  have hnlog_r_pos : 0 < -Real.log (r (n + 1)) :=
    neg_pos.mpr (Real.log_neg (hr_pos (n + 1)) hr_succ_lt_one)
  have hnlog_r_le : -Real.log (r (n + 1)) ≤ c * (-Real.log β) := by
    have h1 : -Real.log (r (n + 1)) ≤ -Real.log (k⁻¹ * β) :=
      neg_le_neg (Real.log_le_log (mul_pos (inv_pos.mpr hk_pos) hβ_pos) hk_inv_le)
    have h2 : -Real.log (k⁻¹ * β) = (1 + Real.log k / (-Real.log β)) * (-Real.log β) := by
      rw [Real.log_mul (inv_ne_zero hk_pos.ne') hβ_pos.ne', Real.log_inv,
        add_mul, one_mul, div_mul_cancel₀ _ hnlog_β_pos.ne']
      ring
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hβc hnlog_β_pos.le)
  have hφ_le : φ β ≤ φ (r (n + 1)) := hφ (hr_pos (n + 1)) hr_succ_lt.le
  have hlog_φ_le : (ENNReal.log (φ β)).toENNReal ≤ (ENNReal.log (φ (r (n + 1)))).toENNReal :=
    EReal.toENNReal_le_toENNReal (ENNReal.log_le_log hφ_le)
  let u : ℝ≥0∞ := ENNReal.ofReal (-Real.log β)
  let v : ℝ≥0∞ := ENNReal.ofReal (-Real.log (r (n + 1)))
  have hu_pos : 0 < u := ENNReal.ofReal_pos.mpr hnlog_β_pos
  have hv_pos : 0 < v := ENNReal.ofReal_pos.mpr hnlog_r_pos
  have hv_le : v ≤ (b / a) * u := by
    rw [← hc_ofReal, ← ENNReal.ofReal_mul (zero_le_one.trans hc_gt_one.le)]
    exact ENNReal.ofReal_le_ofReal hnlog_r_le
  have hdiv_le :
      (ENNReal.log (φ β)).toENNReal / u ≤
        ((ENNReal.log (φ (r (n + 1)))).toENNReal / v) * (b / a) := by
    rw [ENNReal.div_le_iff hu_pos.ne' ENNReal.ofReal_ne_top, mul_assoc]
    exact hlog_φ_le.trans
      ((ENNReal.div_mul_cancel hv_pos.ne' ENNReal.ofReal_ne_top).symm.trans_le
        (mul_le_mul_of_nonneg_left hv_le zero_le))
  have hN_le : (ENNReal.log (φ (r (n + 1)))).toENNReal / v ≤ a :=
    (hN (n + 1) (Nat.le_trans hn_ge (Nat.le_succ n))).le
  calc
    (ENNReal.log (φ β)).toENNReal / u
      ≤ ((ENNReal.log (φ (r (n + 1)))).toENNReal / v) * (b / a) := hdiv_le
    _ ≤ a * (b / a) := mul_le_mul_of_nonneg_right hN_le zero_le
    _ = b := ENNReal.mul_div_cancel ha_pos.ne' ha_top.ne

/-- Indexed-from-one variant of Fathi's scale-discretization lemma along
$\beta_n = k^{-(n - 1)}\gamma$. -/
theorem limsup_log_div_negLog_comp_inv_pow_sub_one_eq {φ : ℝ → ℝ≥0∞}
    (hφ : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → φ b ≤ φ a) {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) :
    Filter.limsup (fun n : ℕ ↦
      (ENNReal.log (φ (k ^ (-((n : ℝ) - 1)) * γ))).toENNReal /
        ENNReal.ofReal (-Real.log (k ^ (-((n : ℝ) - 1)) * γ))) Filter.atTop =
      Filter.limsup (fun β : ℝ ↦
        (ENNReal.log (φ β)).toENNReal / ENNReal.ofReal (-Real.log β)) (𝓝[>] 0) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hrewrite : ∀ n : ℕ, k ^ (-((n : ℝ) - 1)) * γ = k ^ (-(n : ℝ)) * (k * γ) := fun n ↦ by
    rw [show -((n : ℝ) - 1) = -(n : ℝ) + 1 by ring, Real.rpow_add hk_pos, Real.rpow_one, mul_assoc]
  simp_rw [hrewrite]
  exact limsup_log_div_negLog_comp_inv_pow_eq hφ hk (mul_pos hk_pos hγ)

/-- Discretized characterization of `PaperLib.MeasureTheory.scaleUpperCapacity μ δ` along any
geometric progression $k^{-n}\gamma$ with $k > 1$ and $\gamma > 0$. -/
theorem scaleUpperCapacity_eq_limsup_inv_pow {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : Measure X) (δ : ℝ≥0∞) {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) :
    scaleUpperCapacity μ δ =
      Filter.limsup (fun n : ℕ ↦
        (ENNReal.log (measureBallCovCard μ (k ^ (-(n : ℝ)) * γ) δ : ℝ≥0∞)).toENNReal /
          ENNReal.ofReal (-Real.log (k ^ (-(n : ℝ)) * γ))) Filter.atTop :=
  (limsup_log_div_negLog_comp_inv_pow_eq
    (fun _ _ _ hab ↦ ENat.toENNReal_mono (measureBallCovCard_anti_radius μ hab δ)) hk hγ).symm

end ScaleDiscretization

/-! ### Benchmarks and Comparison with Box-Counting Dimension -/

section BenchmarksAndBounds

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Every Dirac measure has upper capacity `0`. -/
theorem upperCapacity_dirac (x : X) : upperCapacity (Measure.dirac x) = 0 := by
  simp [upperCapacity_def, scaleUpperCapacity_dirac]

private lemma tendsto_ofReal_add_div_neg_log (a b : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ ENNReal.ofReal (a + b / (-Real.log β)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) := by
  have h0 : Filter.Tendsto (fun β : ℝ ↦ b / (-Real.log β)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hreal : Filter.Tendsto (fun β : ℝ ↦ a + b / (-Real.log β)) (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  simpa only [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto a).comp hreal

/-- For every probability measure $\mu$ on a pseudometric space $X$,
$\overline{\mathrm{Cap}}(\mu) \le \overline{\dim}_{\mathrm{B}}(X)$. -/
theorem upperCapacity_le_upperBoxDim (μ : Measure X) [IsProbabilityMeasure μ] :
    upperCapacity μ ≤ Metric.upperBoxDim (Set.univ : Set X) := by
  rw [Metric.upperBoxDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  rw [upperCapacity_def]
  refine iSup₂_le fun δ _ ↦ ?_
  rw [scaleUpperCapacity_def]
  -- Step 1: Bound `measureBallCovCard μ β δ` by `(C' * β ^ (-s))` via `(β / 2)`-covering.
  let C' : ℝ := max ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'1
  have hbound :
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal / ENNReal.ofReal (-Real.log β))
        ≤ᶠ[𝓝[>] 0]
      (fun β : ℝ ↦ ENNReal.ofReal ((s : ℝ) + Real.log C' / (-Real.log β))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
    have hβ_pos : 0 < β := hβ.1
    have hβ_lt_one : β < 1 := hβ.2
    have hnlog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt_one)
    let ε : ℝ≥0 := (β / 2).toNNReal
    have hε_pos : 0 < ε := Real.toNNReal_pos.mpr (half_pos hβ_pos)
    have hε_le : ε ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr (by norm_num; linarith)
    have hcov1 : (measureBallCovCard μ β δ : ℝ≥0∞) ≤
        Metric.coveringNumber ε (Set.univ : Set X) :=
      ENat.toENNReal_mono (measureBallCovCard_le_coveringNumber μ hβ_pos δ)
    have hcov2 : (Metric.coveringNumber ε (Set.univ : Set X) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
      (Metric.hasBoxScaling_iff.mp hC).2 hε_pos hε_le
    have hscale : ((C * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) ≤ C' * β ^ (-(s : ℝ)) := by
      have hε_real : (ε : ℝ) = β / 2 := Real.coe_toNNReal _ (half_pos hβ_pos).le
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hε_real, inv_div, div_eq_mul_inv,
        mul_comm (2 : ℝ) β⁻¹, Real.mul_rpow (inv_nonneg.mpr hβ_pos.le) (by norm_num),
        Real.inv_rpow hβ_pos.le, ← Real.rpow_neg hβ_pos.le]
      calc
        (C : ℝ) * (β ^ (-(s : ℝ)) * (2 : ℝ) ^ (s : ℝ))
          = ((C : ℝ) * (2 : ℝ) ^ (s : ℝ)) * β ^ (-(s : ℝ)) := by ring
        _ ≤ C' * β ^ (-(s : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ_pos.le _)
    have hcard_le : (measureBallCovCard μ β δ : ℝ≥0∞) ≤ ENNReal.ofReal (C' * β ^ (-(s : ℝ))) := by
      refine (hcov1.trans hcov2).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hscale
    have hlog_le :
        ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞) ≤
          ((Real.log C' + (s : ℝ) * (-Real.log β) : ℝ) : EReal) := by
      refine (ENNReal.log_le_log hcard_le).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (mul_pos hC'_pos (Real.rpow_pos_of_pos hβ_pos _)),
        Real.log_mul hC'_pos.ne' (Real.rpow_pos_of_pos hβ_pos _).ne', Real.log_rpow hβ_pos]
      congr 1
      ring
    have hlog_enn :
        (ENNReal.log (measureBallCovCard μ β δ : ℝ≥0∞)).toENNReal ≤
          ENNReal.ofReal (Real.log C' + (s : ℝ) * (-Real.log β)) := by
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hlog_le
    refine (ENNReal.div_le_div_right hlog_enn _).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hnlog_pos, add_div,
      mul_div_cancel_right₀ _ hnlog_pos.ne', add_comm]
  -- Step 2: Pass to `Filter.limsup` as `β → 0⁺` to obtain `scaleUpperCapacity μ δ ≤ s`.
  have htend :
      Filter.Tendsto (fun β : ℝ ↦ ENNReal.ofReal ((s : ℝ) + Real.log C' / (-Real.log β)))
        (𝓝[>] 0) (𝓝 (s : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      tendsto_ofReal_add_div_neg_log (s : ℝ) (Real.log C')
  exact (Filter.limsup_le_limsup hbound).trans_eq htend.limsup_eq

private lemma lipschitzWith_one_coe_unitAddCircle :
    LipschitzWith 1 ((↑) : ℝ → UnitAddCircle) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq,
    Real.dist_eq]
  simpa using round_le (x - y) 0

private lemma upperBoxDim_image_le_of_lipschitzWith_one {Z W : Type*}
    [PseudoMetricSpace Z] [PseudoMetricSpace W] {f : Z → W} (hf : LipschitzWith 1 f) (S : Set Z) :
    Metric.upperBoxDim (f '' S) ≤ Metric.upperBoxDim S :=
  le_iInf₂ fun _ ⟨C, hC⟩ ↦ Metric.upperBoxDim_le_of_hasBoxScaling (C := C)
    ⟨hf.isBounded_image (Metric.hasBoxScaling_iff.mp hC).1, fun ε hε0 hε1 ↦ by
      have hcov := Metric.coveringNumber_image_le_of_lipschitzOnWith (ε := ε)
        (hf.lipschitzOnWith (s := S))
      rw [one_mul] at hcov
      exact (ENat.toENNReal_mono hcov).trans ((Metric.hasBoxScaling_iff.mp hC).2 hε0 hε1)⟩

private lemma one_le_scaleUpperCapacity_volume_unitAddCircle {δ : ℝ≥0∞}
    (hδ1 : δ < 1) :
    1 ≤ scaleUpperCapacity (volume : Measure UnitAddCircle) δ := by
  let c : ℝ := (1 - δ).toReal / 2
  have h1δ_pos : 0 < 1 - δ := tsub_pos_of_lt hδ1
  have h1δ_ne_top : 1 - δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hc_pos : 0 < c := half_pos (ENNReal.toReal_pos h1δ_pos.ne' h1δ_ne_top)
  -- Step 1: Lower-bound `measureBallCovCard volume β δ` by `(1 - δ) / (2 * β)` on `(0, 1 / 2)`.
  have hbound :
      (fun β : ℝ ↦ ENNReal.ofReal (1 + Real.log c / (-Real.log β))) ≤ᶠ[𝓝[>] 0]
      (fun β : ℝ ↦
        (ENNReal.log (measureBallCovCard (volume : Measure UnitAddCircle) β δ : ℝ≥0∞)).toENNReal /
          ENNReal.ofReal (-Real.log β)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hc_pos)
      zero_lt_one)] with β hβ
    have hβ_pos : 0 < β := hβ.1
    have hβ_half : β < 1 / 2 := hβ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hβ_one : β < 1 := hβ.2.trans_le (min_le_right _ _)
    have hnlog_pos : 0 < -Real.log β := neg_pos.mpr (Real.log_neg hβ_pos hβ_one)
    have h2β_pos : 0 < 2 * β := by linarith
    have hcard_ge :
        (1 - δ) / ENNReal.ofReal (2 * β) ≤
          (measureBallCovCard (volume : Measure UnitAddCircle) β δ : ℝ≥0∞) := by
      by_cases htop : measureBallCovCard (volume : Measure UnitAddCircle) β δ = ⊤
      · rw [htop, ENat.toENNReal_top]
        exact le_top
      · have hlt : measureBallCovCard (volume : Measure UnitAddCircle) β δ < ⊤ :=
          lt_top_iff_ne_top.mpr htop
        rw [measureBallCovCard_def] at hlt
        simp only [iInf_lt_iff] at hlt
        obtain ⟨S₀, hS₀, _⟩ := hlt
        let P := {S : Finset UnitAddCircle // 1 - δ ≤ volume (⋃ x ∈ S, Metric.ball x β)}
        obtain ⟨⟨S, hS⟩, hSeq⟩ := @ENat.exists_eq_iInf P ⟨⟨S₀, hS₀⟩⟩
          (fun p : P ↦ (p.val.card : ℕ∞))
        have hm_eq :
            (measureBallCovCard (volume : Measure UnitAddCircle) β δ : ℝ≥0∞) = S.card := by
          have hcard_eq :
              (S.card : ℕ∞) = measureBallCovCard (volume : Measure UnitAddCircle) β δ := by
            rw [hSeq, measureBallCovCard_def, iInf_subtype']
          rw [← hcard_eq]
          simp
        rw [hm_eq, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr h2β_pos).ne' ENNReal.ofReal_ne_top]
        calc
          1 - δ ≤ volume (⋃ x ∈ S, Metric.ball x β) := hS
          _ ≤ ∑ x ∈ S, volume (Metric.ball x β) := measure_biUnion_finset_le _ _
          _ ≤ ∑ x ∈ S, volume (Metric.closedBall x β) :=
            Finset.sum_le_sum fun x _ ↦ measure_mono Metric.ball_subset_closedBall
          _ = ∑ _x ∈ S, ENNReal.ofReal (min 1 (2 * β)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact AddCircle.volume_closedBall 1 β
          _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * β) := by
            rw [Finset.sum_const, nsmul_eq_mul, min_eq_right (by linarith)]
    -- Step 2: Take logarithms and divide by `-Real.log β` to bound below by `1 + log c / (-log β)`.
    have hofReal_eq :
        ENNReal.ofReal (c * β⁻¹) = (1 - δ) / ENNReal.ofReal (2 * β) := by
      have h1δ_ofReal : ENNReal.ofReal (1 - δ).toReal = 1 - δ := ENNReal.ofReal_toReal h1δ_ne_top
      rw [show c * β⁻¹ = (1 - δ).toReal / (2 * β) by dsimp [c]; ring,
        ENNReal.ofReal_div_of_pos h2β_pos, h1δ_ofReal]
    have hlog_ge :
        ((Real.log c + (-Real.log β) : ℝ) : EReal) ≤
          ENNReal.log (measureBallCovCard (volume : Measure UnitAddCircle) β δ : ℝ≥0∞) := by
      have hlog_ofReal :
          ENNReal.log (ENNReal.ofReal (c * β⁻¹)) = ((Real.log c + (-Real.log β) : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos (mul_pos hc_pos (inv_pos.mpr hβ_pos)),
          Real.log_mul hc_pos.ne' (inv_ne_zero hβ_pos.ne'), Real.log_inv]
      rw [← hlog_ofReal]
      exact ENNReal.log_le_log (hofReal_eq ▸ hcard_ge)
    have hlog_enn_ge :
        ENNReal.ofReal (Real.log c + (-Real.log β)) ≤
          (ENNReal.log
            (measureBallCovCard (volume : Measure UnitAddCircle) β δ : ℝ≥0∞)).toENNReal := by
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hlog_ge
    refine le_trans ?_ (ENNReal.div_le_div_right hlog_enn_ge _)
    rw [← ENNReal.ofReal_div_of_pos hnlog_pos, add_div, div_self hnlog_pos.ne', add_comm]
  -- Step 3: Pass to `Filter.limsup` as `β → 0⁺`.
  have htend :
      Filter.Tendsto (fun β : ℝ ↦ ENNReal.ofReal (1 + Real.log c / (-Real.log β)))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using tendsto_ofReal_add_div_neg_log 1 (Real.log c)
  exact htend.limsup_eq.symm.trans_le (Filter.limsup_le_limsup hbound)

/-- The upper box-counting dimension of the unit additive circle `UnitAddCircle` is `1`. -/
theorem upperBoxDim_univ_unitAddCircle :
    Metric.upperBoxDim (Set.univ : Set UnitAddCircle) = 1 := by
  have hle : Metric.upperBoxDim (Set.univ : Set UnitAddCircle) ≤ 1 := by
    have himg : ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = Set.univ := by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    rw [← himg, ← Metric.upperBoxDim_Icc_zero_one]
    exact upperBoxDim_image_le_of_lipschitzWith_one lipschitzWith_one_coe_unitAddCircle _
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hge : 1 ≤ Metric.upperBoxDim (Set.univ : Set UnitAddCircle) := by
    calc
      (1 : ℝ≥0∞) ≤ scaleUpperCapacity (volume : Measure UnitAddCircle) (1 / 2) :=
        one_le_scaleUpperCapacity_volume_unitAddCircle (by norm_num)
      _ ≤ upperCapacity (volume : Measure UnitAddCircle) :=
        scaleUpperCapacity_le_upperCapacity _ (δ := (1 / 2 : ℝ≥0∞)) (by norm_num)
      _ ≤ Metric.upperBoxDim (Set.univ : Set UnitAddCircle) :=
        upperCapacity_le_upperBoxDim _
  exact le_antisymm hle hge

/-- The upper capacity of the normalized Haar (Lebesgue) measure on `UnitAddCircle` is `1`. -/
theorem upperCapacity_volume_unitAddCircle :
    upperCapacity (volume : Measure UnitAddCircle) = 1 := by
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  refine le_antisymm ?_ ?_
  · exact (upperCapacity_le_upperBoxDim _).trans_eq upperBoxDim_univ_unitAddCircle
  · exact (one_le_scaleUpperCapacity_volume_unitAddCircle (δ := (1 / 2 : ℝ≥0∞)) (by norm_num)).trans
      (scaleUpperCapacity_le_upperCapacity _ (δ := (1 / 2 : ℝ≥0∞)) (by norm_num))

end BenchmarksAndBounds

end PaperLib.MeasureTheory

end
