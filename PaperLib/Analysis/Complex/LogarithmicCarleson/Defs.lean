module

public import PaperLib.Analysis.Complex.BekolleBonami.Geometry
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

/-!
# Logarithmic Carleson Measures on the Open Unit Disc and Unit Interval

This module defines open Carleson boxes $S^\circ(a, \ell)$ on the open unit disc
`Metric.ball (0 : ℂ) 1`, logarithmic Carleson measures and vanishing logarithmic Carleson measures
with parameters $(\alpha, s)$, the radial embedding of Borel measures from $[0, 1)$ into
$\mathbb{C}$, and the corresponding one-dimensional logarithmic Carleson conditions on $[0, 1)$.
All results are established under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Complex.openCarlesonBox`, `Complex.openCarlesonBox_def`, `Complex.mem_openCarlesonBox_iff`,
  `Complex.openCarlesonBox_subset_ball`, `Complex.openCarlesonBox_subset_carlesonSquare`,
  `Complex.measurableSet_openCarlesonBox`, `Complex.openCarlesonBox_eq_empty_of_nonpos`,
  `Complex.openCarlesonBox_len_one`, `Complex.mem_openCarlesonBox_len_one_iff`,
  `Complex.openCarlesonBox_mono`: radially open Carleson boxes on `Metric.ball (0 : ℂ) 1`.
* `Complex.logCarlesonRatio`, `Complex.IsLogCarlesonMeasure`,
  `Complex.IsVanishingLogCarlesonMeasure`,
  `Complex.IsVanishingLogCarlesonMeasure.isLogCarlesonMeasure`,
  `Complex.IsLogCarlesonMeasure.mono_alpha`,
  `Complex.IsVanishingLogCarlesonMeasure.mono_alpha`: $(\alpha, s)$-logarithmic Carleson and
  vanishing logarithmic Carleson conditions on `ℂ`.
* `Complex.diskRadialEmbedMeasure`, `Complex.unitIntervalLogCarlesonRatio`,
  `Complex.IsUnitIntervalLogCarleson`, `Complex.IsVanishingUnitIntervalLogCarleson`,
  `Complex.isLogCarlesonMeasure_diskRadialEmbedMeasure_iff`,
  `Complex.isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff`: radial embedding of finite
  measures supported on `[0, 1)` into `ℂ` and exact equivalence of the disc and unit-interval
  logarithmic Carleson conditions.
* `Complex.isUnitIntervalLogCarleson_volume_Ico_zero_one`,
  `Complex.not_isUnitIntervalLogCarleson_volume_Ico_of_pos`,
  `Complex.not_isLogCarlesonMeasure_weightedDiskAreaMeasure`: canonical positive and negative
  examples for Lebesgue measure on `[0, 1)` and weighted disc area measures.

## References

* Fangmei Sun, Fangqin Ye, Liuchang Zhou, *A Cesàro-like operator from Besov spaces to some
  spaces of analytic functions*, arXiv:2305.02717 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Radially Open Carleson Boxes -/

section OpenCarlesonBox

/-- The radially open Carleson box $S^\circ(a, \ell) \subseteq \mathbb{D}$ over `circleArc a len`,
defined by the strict radial inequality `1 - len < ‖z‖`. -/
def openCarlesonBox (a len : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - len < ‖z‖}

/-- Definitional expansion of `Complex.openCarlesonBox`. -/
theorem openCarlesonBox_def (a len : ℝ) :
    openCarlesonBox a len = {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - len < ‖z‖} :=
  rfl

@[simp, grind =]
theorem mem_openCarlesonBox_iff {a len : ℝ} {z : ℂ} :
    z ∈ openCarlesonBox a len ↔
      z ∈ ball (0 : ℂ) 1 ∧ argProj z ∈ circleArc a len ∧ 1 - len < ‖z‖ :=
  Iff.rfl

/-- Every open Carleson box is contained in `Metric.ball (0 : ℂ) 1`. -/
theorem openCarlesonBox_subset_ball {a len : ℝ} : openCarlesonBox a len ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- Every open Carleson box is contained in the corresponding closed-inner-radius
`Complex.carlesonSquare`. -/
theorem openCarlesonBox_subset_carlesonSquare {a len : ℝ} :
    openCarlesonBox a len ⊆ carlesonSquare a len := by
  intro z hz
  rw [mem_openCarlesonBox_iff] at hz
  rw [mem_carlesonSquare_iff]
  exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩

/-- Measurability of `Complex.openCarlesonBox a len`. -/
theorem measurableSet_openCarlesonBox {a len : ℝ} : MeasurableSet (openCarlesonBox a len) :=
  isOpen_ball.measurableSet.inter <| (measurable_argProj measurableSet_circleArc).inter
    (measurableSet_lt measurable_const measurable_norm)

/-- An open Carleson box of non-positive normalized arc length is empty. -/
theorem openCarlesonBox_eq_empty_of_nonpos {a len : ℝ} (hlen : len ≤ 0) :
    openCarlesonBox a len = ∅ := by
  ext z
  simp [circleArc_empty_of_nonpos hlen]

/-- Characterization of membership in `Complex.openCarlesonBox a 1` by `0 < ‖z‖`. -/
theorem mem_openCarlesonBox_len_one_iff {a : ℝ} {z : ℂ} :
    z ∈ openCarlesonBox a 1 ↔ z ∈ ball (0 : ℂ) 1 ∧ 0 < ‖z‖ := by
  simp [circleArc_len_one]

/-- An open Carleson box over an arc of full normalized length `1` is the punctured open unit
disc `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem openCarlesonBox_len_one (a : ℝ) : openCarlesonBox a 1 = ball (0 : ℂ) 1 \ {0} := by
  ext z
  rw [mem_openCarlesonBox_len_one_iff, Set.mem_sdiff, mem_singleton_iff, norm_pos_iff]

/-- Monotonicity of `Complex.openCarlesonBox a len` in the normalized length parameter `len`. -/
theorem openCarlesonBox_mono {a len₁ len₂ : ℝ} (hlen : len₁ ≤ len₂) :
    openCarlesonBox a len₁ ⊆ openCarlesonBox a len₂ := by
  intro z hz
  rw [mem_openCarlesonBox_iff] at hz ⊢
  refine ⟨hz.1, ?_, by linarith [hz.2.2]⟩
  rw [mem_circleArc_iff] at hz ⊢
  rcases hz.2.1 with ⟨t, ht, hzt⟩
  exact ⟨t, ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩, hzt⟩

end OpenCarlesonBox

/-! ### Logarithmic Carleson Ratios and Measure Classes on `ℂ` -/

section LogCarlesonMeasure

private lemma one_le_log_exp_one_div {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / len) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hlen0.ne', Real.log_exp]
  linarith [Real.log_nonpos hlen0.le hlen1]

/-- The $(\alpha, s)$-logarithmic Carleson ratio
$\nu(S^\circ(a, \ell)) \cdot \frac{(\log(e / \ell))^\alpha}{\ell^s}$ in `ℝ≥0∞`. -/
def logCarlesonRatio (α s : ℝ) (ν : Measure ℂ) (a len : ℝ) : ℝ≥0∞ :=
  ν (openCarlesonBox a len) * ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ α / len ^ s)

/-- Definitional expansion of `Complex.logCarlesonRatio`. -/
theorem logCarlesonRatio_def (α s : ℝ) (ν : Measure ℂ) (a len : ℝ) :
    logCarlesonRatio α s ν a len =
      ν (openCarlesonBox a len) * ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) :=
  rfl

/-- A Borel measure `ν` on `ℂ` is an $(\alpha, s)$-logarithmic Carleson measure if
`logCarlesonRatio α s ν a len` is uniformly bounded for `a : ℝ` and `len ∈ Set.Ioc (0 : ℝ) 1`. -/
def IsLogCarlesonMeasure (α s : ℝ) (ν : Measure ℂ) : Prop :=
  ∃ C : ℝ, ∀ a : ℝ, ∀ len ∈ Ioc (0 : ℝ) 1, logCarlesonRatio α s ν a len ≤ ENNReal.ofReal C

/-- Definitional expansion of `Complex.IsLogCarlesonMeasure`. -/
theorem isLogCarlesonMeasure_def (α s : ℝ) (ν : Measure ℂ) :
    IsLogCarlesonMeasure α s ν =
      (∃ C : ℝ, ∀ a : ℝ, ∀ len ∈ Ioc (0 : ℝ) 1, logCarlesonRatio α s ν a len ≤ ENNReal.ofReal C) :=
  rfl

@[simp, grind =]
theorem isLogCarlesonMeasure_iff {α s : ℝ} {ν : Measure ℂ} :
    IsLogCarlesonMeasure α s ν ↔
      ∃ C : ℝ, ∀ a : ℝ, ∀ len ∈ Ioc (0 : ℝ) 1, logCarlesonRatio α s ν a len ≤ ENNReal.ofReal C :=
  Iff.rfl

/-- A Borel measure `ν` on `ℂ` is a vanishing $(\alpha, s)$-logarithmic Carleson measure if
`⨆ a : ℝ, logCarlesonRatio α s ν a len → 0` as `len → 0⁺`. -/
def IsVanishingLogCarlesonMeasure (α s : ℝ) (ν : Measure ℂ) : Prop :=
  Tendsto (fun len : ℝ ↦ ⨆ a : ℝ, logCarlesonRatio α s ν a len) (nhdsWithin 0 (Ioi 0)) (𝓝 0)

/-- Definitional expansion of `Complex.IsVanishingLogCarlesonMeasure`. -/
theorem isVanishingLogCarlesonMeasure_def (α s : ℝ) (ν : Measure ℂ) :
    IsVanishingLogCarlesonMeasure α s ν =
      Tendsto (fun len : ℝ ↦ ⨆ a : ℝ, logCarlesonRatio α s ν a len)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isVanishingLogCarlesonMeasure_iff {α s : ℝ} {ν : Measure ℂ} :
    IsVanishingLogCarlesonMeasure α s ν ↔
      Tendsto (fun len : ℝ ↦ ⨆ a : ℝ, logCarlesonRatio α s ν a len)
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
  Iff.rfl

/-- Every finite vanishing $(\alpha, s)$-logarithmic Carleson measure is a bounded
$(\alpha, s)$-logarithmic Carleson measure. -/
theorem IsVanishingLogCarlesonMeasure.isLogCarlesonMeasure {α s : ℝ} {ν : Measure ℂ}
    [IsFiniteMeasure ν] (h : IsVanishingLogCarlesonMeasure α s ν) :
    IsLogCarlesonMeasure α s ν := by
  have hmem : ∀ᶠ len in nhdsWithin (0 : ℝ) (Ioi 0),
      (⨆ a : ℝ, logCarlesonRatio α s ν a len) < 1 :=
    (isVanishingLogCarlesonMeasure_iff.mp h).eventually (Iio_mem_nhds zero_lt_one)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ_pos, hδ_sub⟩
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hcont : ContinuousOn
      (fun len : ℝ ↦ (Real.log (Real.exp 1 / len)) ^ α / len ^ s) (Icc δ' 1) := by
    refine ContinuousOn.div ?_ ?_ (fun len hlen ↦ (Real.rpow_pos_of_pos
      (lt_of_lt_of_le hδ'_pos hlen.1) s).ne')
    · refine ContinuousOn.rpow_const ?_ (fun len hlen ↦ Or.inl ?_)
      · exact Real.continuousOn_log.comp
          (continuousOn_const.div continuousOn_id (fun len hlen ↦
            (lt_of_lt_of_le hδ'_pos hlen.1).ne'))
          (fun len hlen ↦ (div_pos (Real.exp_pos 1) (lt_of_lt_of_le hδ'_pos hlen.1)).ne')
      · exact (lt_of_lt_of_le zero_lt_one
          (one_le_log_exp_one_div (lt_of_lt_of_le hδ'_pos hlen.1) hlen.2)).ne'
    · exact continuousOn_id.rpow_const (fun len hlen ↦
        Or.inl (lt_of_lt_of_le hδ'_pos hlen.1).ne')
  rcases isCompact_Icc.bddAbove_image hcont with ⟨M, hM⟩
  refine ⟨max 1 ((ν univ).toReal * max M 0), fun a len hlen ↦ ?_⟩
  by_cases hsmall : len < δ'
  · have hball : len ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_, hlen.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlen.1]
      exact lt_of_lt_of_le hsmall (min_le_left δ 1)
    have hlt1 : (⨆ b : ℝ, logCarlesonRatio α s ν b len) < 1 := hδ_sub hball
    calc logCarlesonRatio α s ν a len
        ≤ ⨆ b : ℝ, logCarlesonRatio α s ν b len := le_iSup (fun b ↦ logCarlesonRatio α s ν b len) a
      _ ≤ 1 := hlt1.le
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (max 1 ((ν univ).toReal * max M 0)) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · push Not at hsmall
    have hw_le : (Real.log (Real.exp 1 / len)) ^ α / len ^ s ≤ max M 0 :=
      (hM (mem_image_of_mem _ ⟨hsmall, hlen.2⟩)).trans (le_max_left M 0)
    calc logCarlesonRatio α s ν a len
        ≤ ν univ * ENNReal.ofReal (max M 0) :=
          mul_le_mul' (measure_mono (subset_univ _)) (ENNReal.ofReal_le_ofReal hw_le)
      _ = ENNReal.ofReal ((ν univ).toReal) * ENNReal.ofReal (max M 0) := by
          rw [ENNReal.ofReal_toReal (measure_ne_top ν univ)]
      _ = ENNReal.ofReal ((ν univ).toReal * max M 0) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal (max 1 ((ν univ).toReal * max M 0)) :=
          ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- Monotonicity of `Complex.IsLogCarlesonMeasure` in the logarithmic exponent `α`: if `β ≤ α`,
every $(\alpha, s)$-logarithmic Carleson measure is a $(\beta, s)$-logarithmic Carleson measure. -/
theorem IsLogCarlesonMeasure.mono_alpha {α β s : ℝ} {ν : Measure ℂ}
    (h : IsLogCarlesonMeasure α s ν) (hβα : β ≤ α) :
    IsLogCarlesonMeasure β s ν := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun a len hlen ↦ le_trans ?_ (hC a len hlen)⟩
  rw [logCarlesonRatio_def, logCarlesonRatio_def]
  gcongr
  exacts [Real.rpow_nonneg hlen.1.le s, one_le_log_exp_one_div hlen.1 hlen.2]

/-- Monotonicity of `Complex.IsVanishingLogCarlesonMeasure` in the logarithmic exponent `α`: if
`β ≤ α`, every vanishing $(\alpha, s)$-logarithmic Carleson measure is a vanishing
$(\beta, s)$-logarithmic Carleson measure. -/
theorem IsVanishingLogCarlesonMeasure.mono_alpha {α β s : ℝ} {ν : Measure ℂ}
    (h : IsVanishingLogCarlesonMeasure α s ν) (hβα : β ≤ α) :
    IsVanishingLogCarlesonMeasure β s ν := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with len hlen
  refine iSup_mono fun a ↦ ?_
  rw [logCarlesonRatio_def, logCarlesonRatio_def]
  gcongr
  exacts [Real.rpow_nonneg hlen.1.le s, one_le_log_exp_one_div hlen.1 hlen.2]

end LogCarlesonMeasure

/-! ### Unit-Interval Measures on `[0, 1)` and Radial Embedding into `ℂ` -/

section UnitInterval

/-- Pushforward of a Borel measure on `ℝ` along the canonical embedding `t ↦ (t : ℂ)`. -/
def diskRadialEmbedMeasure (ν : Measure ℝ) : Measure ℂ :=
  ν.map (fun t : ℝ ↦ (t : ℂ))

/-- Definitional expansion of `Complex.diskRadialEmbedMeasure`. -/
theorem diskRadialEmbedMeasure_def (ν : Measure ℝ) :
    diskRadialEmbedMeasure ν = ν.map (fun t : ℝ ↦ (t : ℂ)) :=
  rfl

/-- `Complex.diskRadialEmbedMeasure ν` is a finite measure whenever `ν` is finite. -/
instance instIsFiniteMeasureDiskRadialEmbedMeasure (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (diskRadialEmbedMeasure ν) := by
  rw [diskRadialEmbedMeasure_def]
  exact Measure.isFiniteMeasure_map ν (fun t : ℝ ↦ (t : ℂ))

/-- If `ν` is concentrated on `Set.Ico (0 : ℝ) 1`, then `Complex.diskRadialEmbedMeasure ν` is
concentrated on `Metric.ball (0 : ℂ) 1`. -/
theorem diskRadialEmbedMeasure_ball_compl_eq_zero {ν : Measure ℝ}
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    diskRadialEmbedMeasure ν (ball (0 : ℂ) 1)ᶜ = 0 := by
  rw [diskRadialEmbedMeasure_def,
    Measure.map_apply Complex.continuous_ofReal.measurable isOpen_ball.measurableSet.compl]
  refine measure_mono_null (fun t ht ↦ ?_) hsupp
  simp only [mem_preimage, mem_compl_iff, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
    mem_Ico, not_and_or, not_le, not_lt] at ht ⊢
  by_cases ht0 : 0 ≤ t
  · right
    rwa [abs_of_nonneg ht0] at ht
  · left
    exact lt_of_not_ge ht0

/-- The one-dimensional $(\alpha, s)$-logarithmic Carleson ratio
$\nu([t, 1)) \cdot \frac{(\log(e / (1 - t)))^\alpha}{(1 - t)^s}$ for `t ∈ Set.Ico (0 : ℝ) 1`. -/
def unitIntervalLogCarlesonRatio (α s : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ν (Ico t 1) * ENNReal.ofReal ((Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s)

/-- Definitional expansion of `Complex.unitIntervalLogCarlesonRatio`. -/
theorem unitIntervalLogCarlesonRatio_def (α s : ℝ) (ν : Measure ℝ) (t : ℝ) :
    unitIntervalLogCarlesonRatio α s ν t =
      ν (Ico t 1) * ENNReal.ofReal ((Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s) :=
  rfl

/-- A Borel measure `ν` on `ℝ` satisfies the one-dimensional $(\alpha, s)$-logarithmic Carleson
condition on `[0, 1)` if `unitIntervalLogCarlesonRatio α s ν t` is uniformly bounded for
`t ∈ Set.Ico (0 : ℝ) 1`. -/
def IsUnitIntervalLogCarleson (α s : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C

/-- Definitional expansion of `Complex.IsUnitIntervalLogCarleson`. -/
theorem isUnitIntervalLogCarleson_def (α s : ℝ) (ν : Measure ℝ) :
    IsUnitIntervalLogCarleson α s ν =
      (∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C) :=
  rfl

@[simp, grind =]
theorem isUnitIntervalLogCarleson_iff {α s : ℝ} {ν : Measure ℝ} :
    IsUnitIntervalLogCarleson α s ν ↔
      ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, unitIntervalLogCarlesonRatio α s ν t ≤ ENNReal.ofReal C :=
  Iff.rfl

/-- A Borel measure `ν` on `ℝ` satisfies the vanishing one-dimensional $(\alpha, s)$-logarithmic
Carleson condition if `unitIntervalLogCarlesonRatio α s ν t → 0` as `t → 1⁻`. -/
def IsVanishingUnitIntervalLogCarleson (α s : ℝ) (ν : Measure ℝ) : Prop :=
  Tendsto (unitIntervalLogCarlesonRatio α s ν) (nhdsWithin 1 (Iio 1)) (𝓝 0)

/-- Definitional expansion of `Complex.IsVanishingUnitIntervalLogCarleson`. -/
theorem isVanishingUnitIntervalLogCarleson_def (α s : ℝ) (ν : Measure ℝ) :
    IsVanishingUnitIntervalLogCarleson α s ν =
      Tendsto (unitIntervalLogCarlesonRatio α s ν) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isVanishingUnitIntervalLogCarleson_iff {α s : ℝ} {ν : Measure ℝ} :
    IsVanishingUnitIntervalLogCarleson α s ν ↔
      Tendsto (unitIntervalLogCarlesonRatio α s ν) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
  Iff.rfl

/-- Monotonicity of `Complex.IsUnitIntervalLogCarleson` in `α` for `β ≤ α`. -/
theorem IsUnitIntervalLogCarleson.mono_alpha {α β s : ℝ} {ν : Measure ℝ}
    (h : IsUnitIntervalLogCarleson α s ν) (hβα : β ≤ α) :
    IsUnitIntervalLogCarleson β s ν := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun t ht ↦ le_trans ?_ (hC t ht)⟩
  rw [unitIntervalLogCarlesonRatio_def, unitIntervalLogCarlesonRatio_def]
  gcongr
  exacts [Real.rpow_nonneg (sub_pos.mpr ht.2).le s,
    one_le_log_exp_one_div (sub_pos.mpr ht.2) (sub_le_self 1 ht.1)]

/-- Monotonicity of `Complex.IsVanishingUnitIntervalLogCarleson` in `α` for `β ≤ α`. -/
theorem IsVanishingUnitIntervalLogCarleson.mono_alpha {α β s : ℝ} {ν : Measure ℝ}
    (h : IsVanishingUnitIntervalLogCarleson α s ν) (hβα : β ≤ α) :
    IsVanishingUnitIntervalLogCarleson β s ν := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  rw [unitIntervalLogCarlesonRatio_def, unitIntervalLogCarlesonRatio_def]
  gcongr
  exacts [Real.rpow_nonneg (sub_pos.mpr ht.2).le s,
    one_le_log_exp_one_div (sub_pos.mpr ht.2) (sub_le_self 1 ht.1)]

private lemma argProj_ofReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) : argProj (t : ℂ) = 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · rw [argProj_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.norm_real,
      Real.norm_of_nonneg ht, div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]

private lemma one_mem_circleArc_iff {a len : ℝ} :
    (1 : ℂ) ∈ circleArc a len ↔ ∃ k : ℤ, a ≤ (k : ℝ) ∧ (k : ℝ) < a + len := by
  rw [mem_circleArc_iff]
  constructor
  · rintro ⟨t, ht, h1⟩
    have hexp : Complex.exp (2 * Real.pi * I * (t : ℂ)) =
        Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * I)) := by
      simpa using h1.symm
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
    have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hval := congrArg (fun w : ℂ ↦ (w / (2 * Real.pi * I)).re) hk
    have hre1 : (2 * (Real.pi : ℂ) * I * (t : ℂ) / (2 * Real.pi * I)).re = t := by
      rw [mul_div_cancel_left₀ _ h2piI, Complex.ofReal_re]
    have hre2 : (((0 : ℤ) : ℂ) * (2 * Real.pi * I) + (k : ℂ) * (2 * Real.pi * I)) /
        (2 * Real.pi * I) = (k : ℂ) := by
      simp [mul_div_cancel_right₀ _ h2piI]
    rw [hre1, hre2, Complex.intCast_re] at hval
    subst hval
    exact ⟨k, ht.1, ht.2⟩
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨(k : ℝ), ⟨hk1, hk2⟩, ?_⟩
    rw [show 2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ) = ((k : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma one_mem_circleArc_zero {len : ℝ} (hlen : 0 < len) : (1 : ℂ) ∈ circleArc 0 len :=
  one_mem_circleArc_iff.mpr ⟨0, by norm_num, by simpa using hlen⟩

private lemma diskRadialEmbedMeasure_preimage_eq_inter {ν : Measure ℝ}
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) (a len : ℝ) :
    diskRadialEmbedMeasure ν (openCarlesonBox a len) =
      ν (Ico (0 : ℝ) 1 ∩ ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len)) := by
  rw [diskRadialEmbedMeasure_def,
    Measure.map_apply Complex.continuous_ofReal.measurable measurableSet_openCarlesonBox]
  refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
  calc ν ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len)
      ≤ ν ((Ico (0 : ℝ) 1 ∩ ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len)) ∪
            (Ico (0 : ℝ) 1)ᶜ) :=
        measure_mono (fun t ht ↦ by
          by_cases h01 : t ∈ Ico (0 : ℝ) 1
          · exact Or.inl ⟨h01, ht⟩
          · exact Or.inr h01)
    _ ≤ ν (Ico (0 : ℝ) 1 ∩ ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len)) +
          ν (Ico (0 : ℝ) 1)ᶜ := measure_union_le _ _
    _ = ν (Ico (0 : ℝ) 1 ∩ ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len)) := by
        rw [hsupp, add_zero]

private lemma diskRadialEmbedMeasure_openCarlesonBox_eq_of_mem {ν : Measure ℝ}
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) {a len : ℝ} (hlen1 : len ≤ 1)
    (h1 : (1 : ℂ) ∈ circleArc a len) :
    diskRadialEmbedMeasure ν (openCarlesonBox a len) = ν (Ioo (1 - len) 1) := by
  rw [diskRadialEmbedMeasure_preimage_eq_inter hsupp]
  congr 1
  ext t
  simp only [mem_inter_iff, mem_Ico, mem_preimage, mem_openCarlesonBox_iff,
    mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, mem_Ioo]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, _, _, hrad⟩
    rw [abs_of_nonneg ht0] at hrad
    exact ⟨hrad, ht1⟩
  · rintro ⟨hrad, ht1⟩
    have ht0 : 0 ≤ t := le_trans (sub_nonneg.mpr hlen1) hrad.le
    rw [abs_of_nonneg ht0, argProj_ofReal_of_nonneg ht0]
    exact ⟨⟨ht0, ht1⟩, ht1, h1, hrad⟩

private lemma diskRadialEmbedMeasure_openCarlesonBox_eq_of_notMem {ν : Measure ℝ}
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) {a len : ℝ}
    (h1 : (1 : ℂ) ∉ circleArc a len) :
    diskRadialEmbedMeasure ν (openCarlesonBox a len) = 0 := by
  rw [diskRadialEmbedMeasure_preimage_eq_inter hsupp]
  have hset :
      Ico (0 : ℝ) 1 ∩ ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' openCarlesonBox a len) = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Ico, mem_preimage, mem_openCarlesonBox_iff,
      mem_empty_iff_false, iff_false, not_and]
    intro ht _ harc _
    rw [argProj_ofReal_of_nonneg ht.1] at harc
    exact h1 harc
  rw [hset, measure_empty]

private lemma iSup_logCarlesonRatio_diskRadialEmbedMeasure {α s : ℝ} {ν : Measure ℝ}
    (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    (⨆ a : ℝ, logCarlesonRatio α s (diskRadialEmbedMeasure ν) a len) =
      ν (Ioo (1 - len) 1) * ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a ↦ ?_
    rw [logCarlesonRatio_def]
    by_cases h1 : (1 : ℂ) ∈ circleArc a len
    · rw [diskRadialEmbedMeasure_openCarlesonBox_eq_of_mem hsupp hlen1 h1]
    · rw [diskRadialEmbedMeasure_openCarlesonBox_eq_of_notMem hsupp h1, zero_mul]
      exact bot_le
  · calc ν (Ioo (1 - len) 1) * ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ α / len ^ s)
        = logCarlesonRatio α s (diskRadialEmbedMeasure ν) 0 len := by
          rw [logCarlesonRatio_def,
            diskRadialEmbedMeasure_openCarlesonBox_eq_of_mem hsupp hlen1
              (one_mem_circleArc_zero hlen0)]
      _ ≤ ⨆ a : ℝ, logCarlesonRatio α s (diskRadialEmbedMeasure ν) a len :=
          le_iSup (fun a ↦ logCarlesonRatio α s (diskRadialEmbedMeasure ν) a len) 0

private lemma unitIntervalLogCarlesonRatio_le_two_mul_box {α s : ℝ} {ν : Measure ℝ}
    (hα : 0 ≤ α) (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0)
    {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t < 1) :
    unitIntervalLogCarlesonRatio α s ν t ≤
      ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s) *
        logCarlesonRatio α s (diskRadialEmbedMeasure ν) 0 (2 * (1 - t)) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_le : 1 - t ≤ 1 := by linarith
  set len : ℝ := 2 * (1 - t)
  have hlen0 : 0 < len := by dsimp [len]; linarith
  have hlen1 : len ≤ 1 := by dsimp [len]; linarith
  have hsub : Ico t 1 ⊆ Ioo (1 - len) 1 := by
    intro x hx
    have htx : t ≤ x := hx.1
    exact ⟨by dsimp [len]; linarith, hx.2⟩
  have hw_le : (Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s ≤
      ((2 : ℝ) ^ α * (2 : ℝ) ^ s) * ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) := by
    have hlog1 : 0 ≤ Real.log (Real.exp 1 / (1 - t)) :=
      zero_le_one.trans (one_le_log_exp_one_div h1t_pos h1t_le)
    have hlog2 : 0 ≤ Real.log (Real.exp 1 / len) :=
      zero_le_one.trans (one_le_log_exp_one_div hlen0 hlen1)
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hq_ge2 : (2 : ℝ) ≤ Real.exp 1 / len := by
      rw [le_div_iff₀ hlen0]
      nlinarith
    have hlog_le : Real.log (Real.exp 1 / (1 - t)) ≤ 2 * Real.log (Real.exp 1 / len) := by
      have harg : Real.exp 1 / (1 - t) ≤ (Real.exp 1 / len) ^ (2 : ℕ) := by
        have heq : Real.exp 1 / (1 - t) = 2 * (Real.exp 1 / len) := by
          dsimp [len]; field_simp [h1t_pos.ne']
        rw [heq, sq]
        nlinarith
      calc Real.log (Real.exp 1 / (1 - t))
          ≤ Real.log ((Real.exp 1 / len) ^ (2 : ℕ)) :=
            Real.log_le_log (div_pos (Real.exp_pos 1) h1t_pos) harg
        _ = 2 * Real.log (Real.exp 1 / len) := by
            rw [Real.log_pow]; norm_num
    have hnum : (Real.log (Real.exp 1 / (1 - t))) ^ α ≤
        (2 : ℝ) ^ α * (Real.log (Real.exp 1 / len)) ^ α := by
      calc (Real.log (Real.exp 1 / (1 - t))) ^ α
          ≤ (2 * Real.log (Real.exp 1 / len)) ^ α := Real.rpow_le_rpow hlog1 hlog_le hα
        _ = (2 : ℝ) ^ α * (Real.log (Real.exp 1 / len)) ^ α :=
            Real.mul_rpow zero_le_two hlog2
    have hden : len ^ s = (2 : ℝ) ^ s * (1 - t) ^ s :=
      Real.mul_rpow zero_le_two h1t_pos.le
    calc (Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s
        ≤ ((2 : ℝ) ^ α * (Real.log (Real.exp 1 / len)) ^ α) / (1 - t) ^ s :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg h1t_pos.le s)
      _ = ((2 : ℝ) ^ α * (2 : ℝ) ^ s) * ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) := by
          rw [hden]
          have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two s).ne'
          have h1ts : (1 - t) ^ s ≠ 0 := (Real.rpow_pos_of_pos h1t_pos s).ne'
          field_simp [h2s, h1ts]
  rw [unitIntervalLogCarlesonRatio_def, logCarlesonRatio_def,
    diskRadialEmbedMeasure_openCarlesonBox_eq_of_mem hsupp hlen1 (one_mem_circleArc_zero hlen0),
    ← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- For `0 ≤ α`, `0 < s`, and a finite Borel measure `ν` concentrated on `[0, 1)`, the radial
embedding `Complex.diskRadialEmbedMeasure ν` is an $(\alpha, s)$-logarithmic Carleson measure on
`ℂ` if and only if `ν` satisfies the one-dimensional $(\alpha, s)$-logarithmic Carleson condition
on `[0, 1)`. -/
theorem isLogCarlesonMeasure_diskRadialEmbedMeasure_iff {α s : ℝ} {ν : Measure ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) [IsFiniteMeasure ν] (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    IsLogCarlesonMeasure α s (diskRadialEmbedMeasure ν) ↔ IsUnitIntervalLogCarleson α s ν := by
  constructor
  · rintro ⟨C, hC⟩
    set C₀ : ℝ := max C 0
    set B₁ : ℝ := (2 : ℝ) ^ α * (2 : ℝ) ^ s * C₀
    set B₂ : ℝ := (ν univ).toReal * ((Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s)
    refine ⟨max B₁ B₂, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    by_cases hhalf : 1 / 2 ≤ t
    · have hlen : 2 * (1 - t) ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      calc unitIntervalLogCarlesonRatio α s ν t
          ≤ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s) *
              logCarlesonRatio α s (diskRadialEmbedMeasure ν) 0 (2 * (1 - t)) :=
            unitIntervalLogCarlesonRatio_le_two_mul_box hα hsupp hhalf ht1
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s) * ENNReal.ofReal C₀ := by
            gcongr
            exact (hC 0 (2 * (1 - t)) hlen).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
        _ = ENNReal.ofReal B₁ := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (max B₁ B₂) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · push Not at hhalf
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hlog1 : 0 ≤ Real.log (Real.exp 1 / (1 - t)) :=
        zero_le_one.trans (one_le_log_exp_one_div h1t_pos (by linarith))
      have hlog2 : 0 ≤ Real.log (2 * Real.exp 1) :=
        Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have hw_le : (Real.log (Real.exp 1 / (1 - t))) ^ α / (1 - t) ^ s ≤
          (Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s := by
        have harg : Real.exp 1 / (1 - t) ≤ 2 * Real.exp 1 := by
          rw [div_le_iff₀ h1t_pos]
          nlinarith [Real.exp_pos 1]
        have hnum : (Real.log (Real.exp 1 / (1 - t))) ^ α ≤ (Real.log (2 * Real.exp 1)) ^ α :=
          Real.rpow_le_rpow hlog1 (Real.log_le_log (div_pos (Real.exp_pos 1) h1t_pos) harg) hα
        have hden : (1 / 2 : ℝ) ^ s ≤ (1 - t) ^ s :=
          Real.rpow_le_rpow (by norm_num) (by linarith) hs.le
        exact div_le_div₀ (Real.rpow_nonneg hlog2 α) hnum
          (Real.rpow_pos_of_pos (by norm_num) s) hden
      calc unitIntervalLogCarlesonRatio α s ν t
          ≤ ν univ * ENNReal.ofReal ((Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s) := by
            rw [unitIntervalLogCarlesonRatio_def]
            gcongr
            exact subset_univ _
        _ = ENNReal.ofReal (ν univ).toReal *
              ENNReal.ofReal ((Real.log (2 * Real.exp 1)) ^ α / (1 / 2 : ℝ) ^ s) := by
            rw [ENNReal.ofReal_toReal (measure_ne_top ν univ)]
        _ = ENNReal.ofReal B₂ := (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
        _ ≤ ENNReal.ofReal (max B₁ B₂) := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun a len hlen ↦ ?_⟩
    have ht : 1 - len ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hlen.2, sub_lt_self 1 hlen.1⟩
    calc logCarlesonRatio α s (diskRadialEmbedMeasure ν) a len
        ≤ ⨆ b : ℝ, logCarlesonRatio α s (diskRadialEmbedMeasure ν) b len :=
          le_iSup (fun b ↦ logCarlesonRatio α s (diskRadialEmbedMeasure ν) b len) a
      _ = ν (Ioo (1 - len) 1) * ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ α / len ^ s) :=
          iSup_logCarlesonRatio_diskRadialEmbedMeasure hsupp hlen.1 hlen.2
      _ ≤ unitIntervalLogCarlesonRatio α s ν (1 - len) := by
          rw [unitIntervalLogCarlesonRatio_def, sub_sub_cancel]
          gcongr
          exact Ioo_subset_Ico_self
      _ ≤ ENNReal.ofReal C := hC (1 - len) ht

/-- For `0 ≤ α`, `0 < s`, and a Borel measure `ν` concentrated on `[0, 1)`, the radial embedding
`Complex.diskRadialEmbedMeasure ν` is a vanishing $(\alpha, s)$-logarithmic Carleson measure on
`ℂ` if and only if `ν` satisfies the vanishing one-dimensional $(\alpha, s)$-logarithmic Carleson
condition on `[0, 1)`. -/
theorem isVanishingLogCarlesonMeasure_diskRadialEmbedMeasure_iff {α s : ℝ} {ν : Measure ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (hsupp : ν (Ico (0 : ℝ) 1)ᶜ = 0) :
    IsVanishingLogCarlesonMeasure α s (diskRadialEmbedMeasure ν) ↔
      IsVanishingUnitIntervalLogCarleson α s ν := by
  constructor
  · intro h
    rw [isVanishingUnitIntervalLogCarleson_iff]
    have hmap :
        Tendsto (fun t : ℝ ↦ 2 * (1 - t)) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ 2 * (1 - t)) (𝓝 1) (𝓝 (2 * (1 - (1 : ℝ)))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
        rw [sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos zero_lt_two (sub_pos.mpr ht)
    have h2s_pos : 0 < (2 : ℝ) ^ s := zero_lt_one.trans (Real.one_lt_rpow one_lt_two hs)
    have hnonneg : 0 ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ s :=
      mul_nonneg (Real.rpow_nonneg zero_le_two α) h2s_pos.le
    have hcomp : Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s) *
        ⨆ a : ℝ, logCarlesonRatio α s (diskRadialEmbedMeasure ν) a (2 * (1 - t)))
        (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
      have hne_top : ENNReal.ofReal ((2 : ℝ) ^ α * (2 : ℝ) ^ s) ≠ ⊤ :=
        ENNReal.ofReal_toReal_eq_iff.mp (congrArg ENNReal.ofReal (ENNReal.toReal_ofReal hnonneg))
      simpa using ENNReal.Tendsto.const_mul ((isVanishingLogCarlesonMeasure_iff.mp h).comp hmap)
        (Or.inr hne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact (unitIntervalLogCarlesonRatio_le_two_mul_box hα hsupp ht.1.le ht.2).trans
      (mul_le_mul_of_nonneg_left
        (le_iSup (fun a ↦ logCarlesonRatio α s (diskRadialEmbedMeasure ν) a (2 * (1 - t))) 0)
        zero_le)
  · intro h
    rw [isVanishingLogCarlesonMeasure_iff]
    have hmap : Tendsto (fun len : ℝ ↦ 1 - len) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Iio 1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun len : ℝ ↦ 1 - len) (𝓝 0) (𝓝 (1 - (0 : ℝ))) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with len hlen
        exact sub_lt_self 1 hlen
    have hcomp : Tendsto (fun len : ℝ ↦ unitIntervalLogCarlesonRatio α s ν (1 - len))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
      (isVanishingUnitIntervalLogCarleson_iff.mp h).comp hmap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with len hlen
    rw [iSup_logCarlesonRatio_diskRadialEmbedMeasure hsupp hlen.1 hlen.2,
      unitIntervalLogCarlesonRatio_def, sub_sub_cancel]
    gcongr
    exact Ioo_subset_Ico_self

end UnitInterval

/-! ### Canonical Positive and Negative Witnesses -/

section Witnesses

private lemma rpow_inv_add_one_gt {M α : ℝ} (hM : 0 < M) (hα : 0 < α) :
    M < (1 + (M ^ α⁻¹ + 1)) ^ α := by
  calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
    _ = M ^ (α⁻¹ * α) := by rw [inv_mul_cancel₀ hα.ne']
    _ = (M ^ α⁻¹) ^ α := Real.rpow_mul hM.le α⁻¹ α
    _ < (1 + (M ^ α⁻¹ + 1)) ^ α :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hM.le _) (by linarith) hα

private lemma le_of_ofReal_le_ofReal_of_pos {x C : ℝ} (hx : 0 < x)
    (h : ENNReal.ofReal x ≤ ENNReal.ofReal C) : x ≤ C := by
  by_cases hC0 : 0 ≤ C
  · exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h
  · push Not at hC0
    rw [ENNReal.ofReal_of_nonpos hC0.le, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith

/-- Lebesgue measure restricted to `[0, 1)` satisfies the classical `(0, 1)`-Carleson condition
on `[0, 1)`. -/
theorem isUnitIntervalLogCarleson_volume_Ico_zero_one :
    IsUnitIntervalLogCarleson 0 1 (volume.restrict (Ico (0 : ℝ) 1)) := by
  refine ⟨1, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [unitIntervalLogCarlesonRatio_def, Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Ico_subset_Ico_left ht.1), Real.volume_Ico,
    Real.rpow_zero, Real.rpow_one, ← ENNReal.ofReal_mul h1t.le, mul_one_div_cancel h1t.ne']

/-- For every `α > 0`, Lebesgue measure restricted to `[0, 1)` fails the one-dimensional
$(\alpha, 1)$-logarithmic Carleson condition on `[0, 1)`. -/
theorem not_isUnitIntervalLogCarleson_volume_Ico_of_pos {α : ℝ} (hα : 0 < α) :
    ¬ IsUnitIntervalLogCarleson α 1 (volume.restrict (Ico (0 : ℝ) 1)) := by
  rintro ⟨C, hC⟩
  set M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set R : ℝ := M ^ α⁻¹ + 1
  have hR_pos : 0 < R := by positivity
  set t : ℝ := 1 - Real.exp (-R)
  have hexp_lt : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR_pos)
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hexp_lt.le, sub_lt_self 1 (Real.exp_pos _)⟩
  have h1t : 1 - t = Real.exp (-R) := sub_sub_cancel 1 (Real.exp (-R))
  have hratio : unitIntervalLogCarlesonRatio α 1 (volume.restrict (Ico (0 : ℝ) 1)) t =
      ENNReal.ofReal ((1 + R) ^ α) := by
    rw [unitIntervalLogCarlesonRatio_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Ico_subset_Ico_left ht.1), Real.volume_Ico, h1t, Real.rpow_one,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_div_cancel₀ _ (Real.exp_ne_zero _), ← Real.exp_sub, Real.log_exp]
    ring_nf
  have hlt : M < (1 + R) ^ α := rpow_inv_add_one_gt hM_pos hα
  have hle : (1 + R) ^ α ≤ C := by
    have hle' := hC t ht
    rw [hratio] at hle'
    exact le_of_ofReal_le_ofReal_of_pos (hM_pos.trans hlt) hle'
  linarith [le_max_left C 1]

private lemma weightedDiskAreaMeasure_openCarlesonBox_zero_ge {s len : ℝ}
    (hlen0 : 0 < len) (hlen2 : len ≤ 1 / 2) :
    ENNReal.ofReal ((min ((1 / 2 : ℝ) ^ (s - 2)) ((2 : ℝ) ^ (s - 2)) / 2) * len ^ s) ≤
      weightedDiskAreaMeasure (s - 2) (openCarlesonBox 0 len) := by
  set c : ℝ := min ((1 / 2 : ℝ) ^ (s - 2)) ((2 : ℝ) ^ (s - 2))
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos zero_lt_two _)
  have hmeas_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const (s - 2)).ennreal_ofReal
  rw [weightedDiskAreaMeasure_def, withDensity_apply _ measurableSet_openCarlesonBox,
    ← lintegral_indicator measurableSet_openCarlesonBox,
    lintegral_diskAreaMeasure_eq_polar _ (hmeas_w.indicator measurableSet_openCarlesonBox)]
  have hang : ∀ r ∈ Ioo (1 - len) (1 - len / 2),
      ENNReal.ofReal (2 * Real.pi * len) * ENNReal.ofReal ((1 - r ^ 2) ^ (s - 2)) ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          (openCarlesonBox 0 len).indicator
            (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
    intro r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    have hr_lt1 : r < 1 := by linarith [hr.2]
    have hsub_arc : Ico (0 : ℝ) (2 * Real.pi * len) ⊆
        Ioo (-Real.pi) Real.pi ∩
          {θ : ℝ | circleMap 0 r θ ∈ openCarlesonBox 0 len} := by
      intro θ hθ
      refine ⟨⟨by linarith [Real.pi_pos, hθ.1], by nlinarith [Real.pi_pos, hθ.2]⟩, ?_⟩
      rw [mem_ofPred_eq, mem_openCarlesonBox_iff]
      have hnorm : ‖circleMap 0 r θ‖ = r := by
        rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr_pos.le,
          norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_, by rw [hnorm]; exact hr.1⟩
      · rw [mem_ball_zero_iff, hnorm]; exact hr_lt1
      · rw [circleMap_zero, argProj_mul_ofReal (Complex.exp_ne_zero _) hr_pos, argProj_exp_mul_I,
          mem_circleArc_iff]
        refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ.1 (by positivity), ?_⟩, ?_⟩
        · rw [zero_add, div_lt_iff₀ (by positivity)]
          linarith [hθ.2]
        · congr 1
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast
          field_simp
    calc ENNReal.ofReal (2 * Real.pi * len) * ENNReal.ofReal ((1 - r ^ 2) ^ (s - 2))
        = ∫⁻ _θ in Ico (0 : ℝ) (2 * Real.pi * len),
            ENNReal.ofReal ((1 - r ^ 2) ^ (s - 2)) := by
          rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
      _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (openCarlesonBox 0 len).indicator
              (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
          rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun θ ↦ ?_
          by_cases hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi * len)
          · obtain ⟨hθ_ioo, hθ_box⟩ := hsub_arc hθ
            have hmem_box : circleMap 0 r θ ∈ openCarlesonBox 0 len := hθ_box
            have hnorm : ‖circleMap 0 r θ‖ = r := by
              rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr_pos.le,
                norm_exp_ofReal_mul_I, mul_one]
            rw [indicator_of_mem hθ, indicator_of_mem hθ_ioo, indicator_of_mem hmem_box, hnorm]
          · rw [indicator_of_notMem hθ]
            exact bot_le
  have hrad_sub : Ioo (1 - len) (1 - len / 2) ⊆ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hrad :
      ENNReal.ofReal ((c / 4) * (2 * Real.pi) * len ^ s) ≤
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (openCarlesonBox 0 len).indicator
              (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
    calc ENNReal.ofReal ((c / 4) * (2 * Real.pi) * len ^ s)
        = ENNReal.ofReal ((1 / 2) * c * len ^ (s - 2) * (2 * Real.pi * len)) *
            ENNReal.ofReal (len / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : len ^ s = len ^ (s - 2) * len * len := by
            calc len ^ s = len ^ (s - 2 + 2) := by ring_nf
              _ = len ^ (s - 2) * len ^ (2 : ℝ) := Real.rpow_add hlen0 (s - 2) 2
              _ = len ^ (s - 2) * (len ^ (2 : ℕ)) := by norm_cast
              _ = len ^ (s - 2) * len * len := by ring
          rw [hpow]
          ring
      _ = ∫⁻ _r in Ioo (1 - len) (1 - len / 2),
            ENNReal.ofReal ((1 / 2) * c * len ^ (s - 2) * (2 * Real.pi * len)) := by
          rw [setLIntegral_const, Real.volume_Ioo,
            show 1 - len / 2 - (1 - len) = len / 2 by ring, mul_comm]
      _ ≤ ∫⁻ r in Ioo (1 - len) (1 - len / 2), ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (openCarlesonBox 0 len).indicator
                (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
          have hr_half : 1 / 2 ≤ r := by linarith [hr.1]
          have h1r2_lo : 1 / 2 < (1 - r ^ 2) / len := by
            rw [lt_div_iff₀ hlen0]
            have h1 : len / 2 < 1 - r := by linarith [hr.2]
            have h2 : 1 < 1 + r := by linarith
            nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
          have h1r2_hi : (1 - r ^ 2) / len < 2 := by
            rw [div_lt_iff₀ hlen0]
            have h1 : 1 - r < len := by linarith [hr.1]
            have h2 : 1 + r < 2 := by linarith [hr.2]
            nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
          have hq_ge : c ≤ ((1 - r ^ 2) / len) ^ (s - 2) := by
            rcases le_or_gt 0 (s - 2) with hs2 | hs2
            · exact (min_le_left _ _).trans
                (Real.rpow_le_rpow (by norm_num) h1r2_lo.le hs2)
            · exact (min_le_right _ _).trans
                (Real.rpow_le_rpow_of_nonpos (by positivity) h1r2_hi.le hs2.le)
          have h1r2_pow : c * len ^ (s - 2) ≤ (1 - r ^ 2) ^ (s - 2) := by
            have hmul := mul_le_mul_of_nonneg_right hq_ge (Real.rpow_nonneg hlen0.le (s - 2))
            rwa [Real.div_rpow (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2) hlen0.le,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos hlen0 (s - 2)).ne'] at hmul
          have hpt : (1 / 2) * c * len ^ (s - 2) * (2 * Real.pi * len) ≤
              r * ((2 * Real.pi * len) * (1 - r ^ 2) ^ (s - 2)) := by
            have hprod : (1 / 2) * (c * len ^ (s - 2)) ≤ r * (1 - r ^ 2) ^ (s - 2) :=
              mul_le_mul hr_half h1r2_pow (by positivity) (by linarith)
            nlinarith [show 0 ≤ 2 * Real.pi * len by positivity]
          calc ENNReal.ofReal ((1 / 2) * c * len ^ (s - 2) * (2 * Real.pi * len))
              ≤ ENNReal.ofReal (r * ((2 * Real.pi * len) * (1 - r ^ 2) ^ (s - 2))) :=
                ENNReal.ofReal_le_ofReal hpt
            _ = ENNReal.ofReal r *
                  (ENNReal.ofReal (2 * Real.pi * len) *
                    ENNReal.ofReal ((1 - r ^ 2) ^ (s - 2))) := by
                rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by positivity)]
            _ ≤ ENNReal.ofReal r *
                  ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                    (openCarlesonBox 0 len).indicator
                      (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
                gcongr
                exact hang r hr
      _ ≤ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (openCarlesonBox 0 len).indicator
                (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) :=
          lintegral_mono_set hrad_sub
  calc ENNReal.ofReal ((c / 2) * len ^ s)
      = ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal ((c / 4) * (2 * Real.pi) * len ^ s) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
        congr 1
        field_simp [Real.pi_ne_zero]
        ring
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (openCarlesonBox 0 len).indicator
                (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2))) (circleMap 0 r θ) := by
        gcongr

/-- For every `α > 0` and `s > 1`, the weighted disc area measure
`Complex.weightedDiskAreaMeasure (s - 2)` fails to be an $(\alpha, s)$-logarithmic Carleson
measure on `ℂ`. -/
theorem not_isLogCarlesonMeasure_weightedDiskAreaMeasure {α s : ℝ} (hα : 0 < α) (hs : 1 < s) :
    ¬ IsLogCarlesonMeasure α s (weightedDiskAreaMeasure (s - 2)) := by
  rintro ⟨C, hC⟩
  have hs_pos : 0 < s := zero_lt_one.trans hs
  set c : ℝ := min ((1 / 2 : ℝ) ^ (s - 2)) ((2 : ℝ) ^ (s - 2))
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos zero_lt_two _)
  have hc2_pos : 0 < c / 2 := half_pos hc_pos
  set M : ℝ := max (C * (2 / c)) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set R : ℝ := M ^ α⁻¹ + 1
  have hR1 : 1 < R := by
    have : 0 < M ^ α⁻¹ := Real.rpow_pos_of_pos hM_pos _
    linarith
  set len : ℝ := Real.exp (-R)
  have hlen0 : 0 < len := Real.exp_pos (-R)
  have hlen2 : len ≤ 1 / 2 := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpR : Real.exp 1 ≤ Real.exp R := Real.exp_le_exp.mpr hR1.le
    dsimp [len]
    rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos R) zero_lt_two]
    linarith
  have hlen : len ∈ Ioc (0 : ℝ) 1 := ⟨hlen0, by linarith⟩
  have hlog_eq : Real.log (Real.exp 1 / len) = 1 + R := by
    dsimp [len]
    rw [← Real.exp_sub, Real.log_exp]
    ring
  have hbox := weightedDiskAreaMeasure_openCarlesonBox_zero_ge (s := s) hlen0 hlen2
  have hratio_ge :
      ENNReal.ofReal ((c / 2) * (1 + R) ^ α) ≤
        logCarlesonRatio α s (weightedDiskAreaMeasure (s - 2)) 0 len := by
    rw [logCarlesonRatio_def, hlog_eq]
    calc ENNReal.ofReal ((c / 2) * (1 + R) ^ α)
        = ENNReal.ofReal ((c / 2) * len ^ s) *
            ENNReal.ofReal ((1 + R) ^ α / len ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlen0 s).ne']
      _ ≤ weightedDiskAreaMeasure (s - 2) (openCarlesonBox 0 len) *
            ENNReal.ofReal ((1 + R) ^ α / len ^ s) := by
          gcongr
  have hM_lt : M < (1 + R) ^ α := rpow_inv_add_one_gt hM_pos hα
  have hle_C : (c / 2) * (1 + R) ^ α ≤ C :=
    le_of_ofReal_le_ofReal_of_pos (mul_pos hc2_pos (hM_pos.trans hM_lt))
      (hratio_ge.trans (hC 0 len hlen))
  have hlt_C : C < (c / 2) * (1 + R) ^ α := by
    have h1 : C * (2 / c) < (1 + R) ^ α := lt_of_le_of_lt (le_max_left _ 1) hM_lt
    have h2 := mul_lt_mul_of_pos_left h1 hc2_pos
    have hcancel : (c / 2) * (C * (2 / c)) = C := by field_simp [hc_pos.ne']
    linarith [hs_pos]
  linarith

end Witnesses

end Complex
