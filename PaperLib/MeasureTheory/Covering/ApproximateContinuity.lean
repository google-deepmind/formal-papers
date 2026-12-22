module

public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Ball
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.LineSection
public import TauCeti.MeasureTheory.Covering.EssentialBoundary.Real

import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Approximate Limits, Lusin–Menchoff Approximate Continuity, and Closed-Ball Lebesgue Points

Let `(X, d)` be a pseudometric space equipped with a `σ`-algebra and a measure `μ`. A map
`f : X → Y` into a topological space `Y` has **approximate limit** `y` at `x`
(`MeasureTheory.HasApproxLimitAt μ f x y`) when every `V ∈ 𝓝 y` satisfies
`x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}`, and is **approximately continuous** at `x`
(`MeasureTheory.IsApproxContinuousAt μ f x`) when it has approximate limit `f x` at `x`. For
`f : X → E` into a seminormed additive commutative group `E`, `x : X` is a **closed-ball Lebesgue
point** (`MeasureTheory.IsClosedBallLebesguePoint μ f x`) when
`⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ → 0` as `r → 0⁺`.

## Main declarations

* `MeasureTheory.HasApproxLimitAt`, `MeasureTheory.IsApproxContinuousAt`,
  `MeasureTheory.approxContLocus`, `MeasureTheory.IsClosedBallLebesguePoint`,
  `MeasureTheory.isClosedBallLebesguePoint_iff_tendsto_average_norm_sub`.
* `MeasureTheory.HasApproxLimitAt.unique`, `MeasureTheory.HasApproxLimitAt.congr_ae_nhds`,
  `ContinuousAt.isApproxContinuousAt`, `ContinuousAt.comp_hasApproxLimitAt`,
  `MeasureTheory.hasApproxLimitAt_prodMk_iff`,
  `MeasureTheory.isApproxContinuousAt_iff_exists_essentialInterior_nhds`,
  `MeasureTheory.forall_essentialInterior_preimage_iff`.
* `MeasureTheory.ae_isApproxContinuousAt_of_essentialInterior_ae_eq`,
  `Besicovitch.ae_isApproxContinuousAt`, `IsUnifLocDoublingMeasure.ae_isApproxContinuousAt`,
  `MeasureTheory.IsClosedBallLebesguePoint.isApproxContinuousAt`,
  `MeasureTheory.IsApproxContinuousAt.isClosedBallLebesguePoint_of_ae_norm_le`,
  `MeasureTheory.dyadicSpikeFun`, `MeasureTheory.isApproxContinuousAt_dyadicSpikeFun_zero`,
  `MeasureTheory.not_isClosedBallLebesguePoint_dyadicSpikeFun_zero`.

## References

* Ritva Hurri-Syrjänen, Javier C. Martínez-Perales, Carlos Pérez, Antti V. Vähäkangas, *On the
  weighted inequality between the Gagliardo and Sobolev seminorms*, arXiv:2302.14029 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section Definitions
variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
/-- A map `f : X → Y` into a topological space `Y` has **`μ`-approximate limit** `y` at `x : X` if
every `V ∈ 𝓝 y` has `x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}`. -/
def HasApproxLimitAt (μ : Measure X) (f : X → Y) (x : X) (y : Y) : Prop :=
  ∀ V ∈ 𝓝 y, x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}

/-- Definitional unfolding of `MeasureTheory.HasApproxLimitAt`. -/
theorem hasApproxLimitAt_def (μ : Measure X) (f : X → Y) (x : X) (y : Y) :
    HasApproxLimitAt μ f x y = (∀ V ∈ 𝓝 y, x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V}) := rfl

/-- Equivalence unfolding of `MeasureTheory.HasApproxLimitAt`. -/
@[simp, grind =] theorem hasApproxLimitAt_iff {μ : Measure X} {f : X → Y} {x : X} {y : Y} :
    HasApproxLimitAt μ f x y ↔ ∀ V ∈ 𝓝 y, x ∈ TauCeti.essentialExterior μ {z : X | f z ∉ V} :=
  Iff.rfl

/-- Characterization of `HasApproxLimitAt` via closed-ball density ratios tending to `0`. -/
theorem hasApproxLimitAt_iff_tendsto {μ : Measure X} {f : X → Y} {x : X} {y : Y} :
    HasApproxLimitAt μ f x y ↔ ∀ V ∈ 𝓝 y, Tendsto
      (fun r : ℝ ↦ μ ({z : X | f z ∉ V} ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  simp only [hasApproxLimitAt_iff, TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff]

/-- `f : X → Y` is **`μ`-approximately continuous** at `x` if it has approximate limit `f x`. -/
def IsApproxContinuousAt (μ : Measure X) (f : X → Y) (x : X) : Prop := HasApproxLimitAt μ f x (f x)

/-- Definitional unfolding of `MeasureTheory.IsApproxContinuousAt`. -/
theorem isApproxContinuousAt_def (μ : Measure X) (f : X → Y) (x : X) :
    IsApproxContinuousAt μ f x = HasApproxLimitAt μ f x (f x) := rfl

/-- Equivalence unfolding of `MeasureTheory.IsApproxContinuousAt`. -/
@[simp, grind =] theorem isApproxContinuousAt_iff {μ : Measure X} {f : X → Y} {x : X} :
    IsApproxContinuousAt μ f x ↔ HasApproxLimitAt μ f x (f x) := Iff.rfl

/-- Characterization of `IsApproxContinuousAt` via closed-ball density ratios tending to `0`. -/
theorem isApproxContinuousAt_iff_tendsto {μ : Measure X} {f : X → Y} {x : X} :
    IsApproxContinuousAt μ f x ↔ ∀ V ∈ 𝓝 (f x), Tendsto
      (fun r : ℝ ↦ μ ({z : X | f z ∉ V} ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) :=
  hasApproxLimitAt_iff_tendsto

/-- The **approximate-continuity locus** `{x : X | IsApproxContinuousAt μ f x}` of `f : X → Y`. -/
def approxContLocus (μ : Measure X) (f : X → Y) : Set X := {x : X | IsApproxContinuousAt μ f x}

/-- Definitional unfolding of `MeasureTheory.approxContLocus`. -/
theorem approxContLocus_def (μ : Measure X) (f : X → Y) :
    approxContLocus μ f = {x : X | IsApproxContinuousAt μ f x} := rfl

/-- Membership characterization of `MeasureTheory.approxContLocus`. -/
@[simp, grind =] theorem mem_approxContLocus {μ : Measure X} {f : X → Y} {x : X} :
    x ∈ approxContLocus μ f ↔ IsApproxContinuousAt μ f x := Iff.rfl
end Definitions
section LebesguePointDefs
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]
/-- `x : X` is a **closed-ball `μ`-Lebesgue point** of `f` if `⨍⁻_{B̄(x,r)} ‖f - f x‖ₑ ∂μ → 0`. -/
def IsClosedBallLebesguePoint (μ : Measure X) (f : X → E) (x : X) : Prop :=
  Tendsto (fun r : ℝ ↦ ⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.IsClosedBallLebesguePoint`. -/
theorem isClosedBallLebesguePoint_def (μ : Measure X) (f : X → E) (x : X) :
    IsClosedBallLebesguePoint μ f x =
      Tendsto (fun r : ℝ ↦ ⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) (𝓝[>] 0) (𝓝 0) := rfl

/-- Equivalence unfolding of `MeasureTheory.IsClosedBallLebesguePoint`. -/
@[simp, grind =] theorem isClosedBallLebesguePoint_iff {μ : Measure X} {f : X → E} {x : X} :
    IsClosedBallLebesguePoint μ f x ↔
      Tendsto (fun r : ℝ ↦ ⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- When closed balls around `x` eventually have positive finite `μ`-measure and `f` is locally
integrable at `𝓝 x`, `x` is a closed-ball `μ`-Lebesgue point of `f` iff the Bochner mean
oscillation `⨍ z in closedBall x r, ‖f z - f x‖ ∂μ` tends to `0` as `r → 0⁺`. -/
theorem isClosedBallLebesguePoint_iff_tendsto_average_norm_sub {μ : Measure X} {f : X → E} {x : X}
    (hx : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (hf : IntegrableAtFilter f (𝓝 x) μ) :
    IsClosedBallLebesguePoint μ f x ↔
      Tendsto (fun r : ℝ ↦ ⨍ z in closedBall x r, ‖f z - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U, hU, hfU⟩ := hf
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) ≠ ∞ ∧
      (⨍ z in closedBall x r, ‖f z - f x‖ ∂μ) =
        (⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ).toReal := by
    filter_upwards [hx, Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrtop⟩ hrδ
    have hfB : IntegrableOn f (closedBall x r) μ :=
      hfU.mono_set ((closedBall_subset_ball hrδ.2).trans hδU)
    have hconst : IntegrableOn (fun _ : X ↦ f x) (closedBall x r) μ := integrableOn_const
    have hnorm : IntegrableOn (fun z ↦ ‖f z - f x‖) (closedBall x r) μ := by
      refine ⟨(hfB.aestronglyMeasurable.sub aestronglyMeasurable_const).norm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle : ∀ z, ‖‖f z - f x‖‖ₑ ≤ ‖f z‖ₑ + ‖f x‖ₑ := fun z ↦ by
        rw [Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]; exact eNorm_sub_le
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      rw [lintegral_add_right _ measurable_const]; exact ENNReal.add_lt_top.2 ⟨hfB.2, hconst.2⟩
    have hlint_eq : (∫⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) =
        ENNReal.ofReal (∫ z in closedBall x r, ‖f z - f x‖ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hnorm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_norm]
    refine ⟨setLAverage_eq _ _ _ ▸ ENNReal.div_ne_top (hlint_eq ▸ ENNReal.ofReal_ne_top) hr0, ?_⟩
    rw [setAverage_eq, setLAverage_eq, ENNReal.toReal_div, hlint_eq,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      measureReal_def, smul_eq_mul, inv_mul_eq_div]
  rw [isClosedBallLebesguePoint_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hto : Tendsto (ENNReal.toReal ∘ fun r : ℝ ↦ ⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ)
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    rw [ENNReal.toReal_zero] at hto; exact hto.congr' (hev.mono fun _ hr ↦ hr.2.symm)
  · have hof : Tendsto (ENNReal.ofReal ∘ fun r : ℝ ↦ ⨍ z in closedBall x r, ‖f z - f x‖ ∂μ)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    rw [ENNReal.ofReal_zero] at hof
    exact hof.congr' (hev.mono fun _ hr ↦ by dsimp; rw [hr.2, ENNReal.ofReal_toReal hr.1])
end LebesguePointDefs
section UniquenessAndCongruence
variable {X Y Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {μ : Measure X} {f f₁ f₂ : X → Y} {x : X} {y y₁ y₂ : Y}
/-- **Hausdorff uniqueness.** Under `[T2Space Y]` and positive finite small closed-ball measures,
`f` admits at most one `μ`-approximate limit at `x`. -/
theorem HasApproxLimitAt.unique [T2Space Y]
    (hx : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (h₁ : HasApproxLimitAt μ f x y₁) (h₂ : HasApproxLimitAt μ f x y₂) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hy₁, hy₂, hdisj⟩ := t2_separation hne
  have huniv : (univ : Set X) = {z : X | f z ∉ V₁} ∪ {z : X | f z ∉ V₂} := Set.ext fun z ↦
    ⟨fun _ ↦ (em (f z ∈ V₁)).elim (fun hz ↦ Or.inr (Disjoint.notMem_of_mem_left hdisj hz)) Or.inl,
      fun _ ↦ mem_univ z⟩
  have hx_univ : x ∈ TauCeti.essentialExterior μ univ := by
    rw [huniv, TauCeti.essentialExterior_union]
    exact ⟨h₁ V₁ (hV₁_open.mem_nhds hy₁), h₂ V₂ (hV₂_open.mem_nhds hy₂)⟩
  have hd0 := TauCeti.hasDensityAt_iff.1 (TauCeti.mem_essentialExterior.1 hx_univ)
  have hge1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 : ℝ≥0∞) ≤ μ (univ ∩ closedBall x r) / μ (closedBall x r) :=
    hx.mono fun r ⟨hr0, hrtop⟩ ↦ by rw [univ_inter, ENNReal.div_self hr0 hrtop]
  exact one_ne_zero (le_bot_iff.1 (ge_of_tendsto hd0 hge1))

/-- **Hausdorff uniqueness** for locally finite open-positive measures. -/
theorem HasApproxLimitAt.unique_of_isOpenPosMeasure [T2Space Y]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h₁ : HasApproxLimitAt μ f x y₁) (h₂ : HasApproxLimitAt μ f x y₂) : y₁ = y₂ :=
  h₁.unique (Metric.eventually_measure_closedBall_ne_zero_ne_top μ x) h₂

/-- **Local almost-everywhere congruence.** If `f₁ =ᵐ[μ.restrict U] f₂` on `U ∈ 𝓝 x`, then any
`μ`-approximate limit of `f₁` at `x` is also a `μ`-approximate limit of `f₂` at `x`. -/
theorem HasApproxLimitAt.congr_ae_nhds {U : Set X} (hU : U ∈ 𝓝 x) (hfg : f₁ =ᵐ[μ.restrict U] f₂)
    (h : HasApproxLimitAt μ f₁ x y) : HasApproxLimitAt μ f₂ x y := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  let Z := toMeasurable (μ.restrict U) {z : X | f₁ z ≠ f₂ z}
  have hZ_zero : μ (Z ∩ U) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact ae_iff.1 hfg
  intro V hV
  rw [TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff]
  refine (TauCeti.hasDensityAt_iff.1 (TauCeti.mem_essentialExterior.1 (h V hV))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hrδ
  have hsubU : closedBall x r ⊆ U := (closedBall_subset_ball hrδ.2).trans hδU
  have hs₁ : ({z : X | f₁ z ∉ V} ∩ closedBall x r) \ ({z : X | f₂ z ∉ V} ∩ closedBall x r) ⊆
      Z ∩ U := fun z ⟨⟨hz1, hzB⟩, hz2⟩ ↦
    ⟨subset_toMeasurable _ _ fun heq ↦ hz2 ⟨fun hfz2 ↦ hz1 (heq.symm ▸ hfz2), hzB⟩, hsubU hzB⟩
  have hs₂ : ({z : X | f₂ z ∉ V} ∩ closedBall x r) \ ({z : X | f₁ z ∉ V} ∩ closedBall x r) ⊆
      Z ∩ U := fun z ⟨⟨hz2, hzB⟩, hz1⟩ ↦
    ⟨subset_toMeasurable _ _ fun heq ↦ hz1 ⟨fun hfz1 ↦ hz2 (heq ▸ hfz1), hzB⟩, hsubU hzB⟩
  rw [measure_congr (ae_eq_set.2 ⟨measure_mono_null hs₁ hZ_zero, measure_mono_null hs₂ hZ_zero⟩)]

/-- Maps agreeing `μ`-a.e. on `U ∈ 𝓝 x` have the same `μ`-approximate limits at `x`. -/
theorem hasApproxLimitAt_congr_ae_nhds {U : Set X} (hU : U ∈ 𝓝 x) (hfg : f₁ =ᵐ[μ.restrict U] f₂) :
    HasApproxLimitAt μ f₁ x y ↔ HasApproxLimitAt μ f₂ x y :=
  ⟨fun h ↦ h.congr_ae_nhds hU hfg, fun h ↦ h.congr_ae_nhds hU hfg.symm⟩

/-- Global `μ`-almost-everywhere congruence for `HasApproxLimitAt`. -/
theorem HasApproxLimitAt.congr_ae (hfg : f₁ =ᵐ[μ] f₂) (h : HasApproxLimitAt μ f₁ x y) :
    HasApproxLimitAt μ f₂ x y := h.congr_ae_nhds univ_mem (ae_restrict_of_ae hfg)

/-- Two `μ`-almost-everywhere equal maps have the same `μ`-approximate limits everywhere. -/
theorem hasApproxLimitAt_congr_ae (hfg : f₁ =ᵐ[μ] f₂) :
    HasApproxLimitAt μ f₁ x y ↔ HasApproxLimitAt μ f₂ x y :=
  ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩

/-- Local congruence for `IsApproxContinuousAt` when `f₁ =ᵐ[μ.restrict U] f₂` and `f₁ x = f₂ x`. -/
theorem IsApproxContinuousAt.congr_ae_nhds_of_eq {U : Set X} (hU : U ∈ 𝓝 x)
    (hfg : f₁ =ᵐ[μ.restrict U] f₂) (hx : f₁ x = f₂ x) (h : IsApproxContinuousAt μ f₁ x) :
    IsApproxContinuousAt μ f₂ x := by rw [IsApproxContinuousAt, ← hx]; exact h.congr_ae_nhds hU hfg

/-- Local congruence equivalence for `IsApproxContinuousAt` when `f₁ x = f₂ x`. -/
theorem isApproxContinuousAt_congr_ae_nhds_of_eq {U : Set X} (hU : U ∈ 𝓝 x)
    (hfg : f₁ =ᵐ[μ.restrict U] f₂) (hx : f₁ x = f₂ x) :
    IsApproxContinuousAt μ f₁ x ↔ IsApproxContinuousAt μ f₂ x :=
  ⟨fun h ↦ h.congr_ae_nhds_of_eq hU hfg hx, fun h ↦ h.congr_ae_nhds_of_eq hU hfg.symm hx.symm⟩

/-- Every map `f : X → Y` continuous at `x` is `μ`-approximately continuous at `x`. -/
theorem _root_.ContinuousAt.isApproxContinuousAt {f : X → Y} {x : X} (hf : ContinuousAt f x)
    (μ : Measure X) : IsApproxContinuousAt μ f x := by
  intro V hV
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (hf hV)
  rw [TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hrδ
  have hempty : {z : X | f z ∉ V} ∩ closedBall x r = ∅ :=
    eq_empty_iff_forall_notMem.2 fun z ⟨hzV, hzB⟩ ↦ hzV (hδV (closedBall_subset_ball hrδ.2 hzB))
  rw [hempty, measure_empty, ENNReal.zero_div]

/-- Constant maps are `μ`-approximately continuous at every point. -/
theorem isApproxContinuousAt_const (μ : Measure X) (c : Y) (x : X) :
    IsApproxContinuousAt μ (fun _ : X ↦ c) x := continuousAt_const.isApproxContinuousAt μ

/-- The approximate-continuity locus of a constant map is the entire space `Set.univ`. -/
@[simp] theorem approxContLocus_const (μ : Measure X) (c : Y) :
    approxContLocus μ (fun _ : X ↦ c) = univ := eq_univ_of_forall (isApproxContinuousAt_const μ c)

/-- Continuous postcomposition preserves `μ`-approximate limits. -/
theorem _root_.ContinuousAt.comp_hasApproxLimitAt {g : Y → Z} {f : X → Y} {x : X} {y : Y}
    {μ : Measure X} (hg : ContinuousAt g y) (hf : HasApproxLimitAt μ f x y) :
    HasApproxLimitAt μ (g ∘ f) x (g y) := fun W hW ↦ hf (g ⁻¹' W) (hg hW)

/-- Postcomposing with `g : Y → Z` continuous at `f x` preserves `μ`-approximate continuity. -/
theorem _root_.ContinuousAt.comp_isApproxContinuousAt {g : Y → Z} {f : X → Y} {x : X}
    {μ : Measure X} (hg : ContinuousAt g (f x)) (hf : IsApproxContinuousAt μ f x) :
    IsApproxContinuousAt μ (g ∘ f) x := hg.comp_hasApproxLimitAt hf

/-- Postcomposing with continuous `g : Y → Z` preserves `μ`-approximate continuity. -/
theorem _root_.Continuous.comp_isApproxContinuousAt {g : Y → Z} {f : X → Y} {x : X}
    {μ : Measure X} (hg : Continuous g) (hf : IsApproxContinuousAt μ f x) :
    IsApproxContinuousAt μ (g ∘ f) x := hg.continuousAt.comp_isApproxContinuousAt hf
end UniquenessAndCongruence
section ProductsAndAlgebra
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
/-- **Product characterization of approximate limits.** A pair map `z ↦ (f₁ z, f₂ z)` has
`μ`-approximate limit `(y₁, y₂)` at `x` iff `f₁` and `f₂` have limits `y₁` and `y₂` at `x`. -/
theorem hasApproxLimitAt_prodMk_iff {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {μ : Measure X} {f₁ : X → Y₁} {f₂ : X → Y₂} {x : X} {y₁ : Y₁} {y₂ : Y₂} :
    HasApproxLimitAt μ (fun z ↦ (f₁ z, f₂ z)) x (y₁, y₂) ↔
      HasApproxLimitAt μ f₁ x y₁ ∧ HasApproxLimitAt μ f₂ x y₂ := by
  refine ⟨fun h ↦ ⟨continuous_fst.continuousAt.comp_hasApproxLimitAt h,
    continuous_snd.continuousAt.comp_hasApproxLimitAt h⟩, fun ⟨h₁, h₂⟩ W hW ↦ ?_⟩
  rw [nhds_prod_eq] at hW
  obtain ⟨V₁, hV₁, V₂, hV₂, hsubW⟩ := mem_prod_iff.1 hW
  have hsub : {z : X | (f₁ z, f₂ z) ∉ W} ⊆ {z : X | f₁ z ∉ V₁} ∪ {z : X | f₂ z ∉ V₂} :=
    fun z hz ↦ (em (f₁ z ∈ V₁)).elim (fun hz₁ ↦ Or.inr fun hz₂ ↦ hz (hsubW ⟨hz₁, hz₂⟩)) Or.inl
  refine TauCeti.essentialExterior_anti hsub ?_
  rw [TauCeti.essentialExterior_union]; exact ⟨h₁ V₁ hV₁, h₂ V₂ hV₂⟩

/-- **Product characterization of approximate continuity.** -/
theorem isApproxContinuousAt_prodMk_iff {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] {μ : Measure X} {f₁ : X → Y₁} {f₂ : X → Y₂} {x : X} :
    IsApproxContinuousAt μ (fun z ↦ (f₁ z, f₂ z)) x ↔
      IsApproxContinuousAt μ f₁ x ∧ IsApproxContinuousAt μ f₂ x := hasApproxLimitAt_prodMk_iff
section AlgebraOps
variable {Y : Type*} [TopologicalSpace Y] {μ : Measure X} {f f₁ f₂ : X → Y} {x : X} {y y₁ y₂ : Y}
/-- Addition of `μ`-approximate limits under continuous addition. -/
theorem HasApproxLimitAt.add [Add Y] [ContinuousAdd Y]
    (h₁ : HasApproxLimitAt μ f₁ x y₁) (h₂ : HasApproxLimitAt μ f₂ x y₂) :
    HasApproxLimitAt μ (fun z ↦ f₁ z + f₂ z) x (y₁ + y₂) :=
  (continuous_add.continuousAt (x := (y₁, y₂))).comp_hasApproxLimitAt
    (hasApproxLimitAt_prodMk_iff.2 ⟨h₁, h₂⟩)

/-- Addition preserves `μ`-approximate continuity at `x`. -/
theorem IsApproxContinuousAt.add [Add Y] [ContinuousAdd Y]
    (h₁ : IsApproxContinuousAt μ f₁ x) (h₂ : IsApproxContinuousAt μ f₂ x) :
    IsApproxContinuousAt μ (fun z ↦ f₁ z + f₂ z) x := HasApproxLimitAt.add h₁ h₂

/-- Negation of `μ`-approximate limits under continuous negation. -/
theorem HasApproxLimitAt.neg [Neg Y] [ContinuousNeg Y] (h : HasApproxLimitAt μ f x y) :
    HasApproxLimitAt μ (fun z ↦ -f z) x (-y) := continuous_neg.continuousAt.comp_hasApproxLimitAt h

/-- Negation preserves `μ`-approximate continuity at `x`. -/
theorem IsApproxContinuousAt.neg [Neg Y] [ContinuousNeg Y] (h : IsApproxContinuousAt μ f x) :
    IsApproxContinuousAt μ (fun z ↦ -f z) x := HasApproxLimitAt.neg h

/-- Subtraction of `μ`-approximate limits under continuous subtraction. -/
theorem HasApproxLimitAt.sub [Sub Y] [ContinuousSub Y]
    (h₁ : HasApproxLimitAt μ f₁ x y₁) (h₂ : HasApproxLimitAt μ f₂ x y₂) :
    HasApproxLimitAt μ (fun z ↦ f₁ z - f₂ z) x (y₁ - y₂) :=
  (continuous_sub.continuousAt (x := (y₁, y₂))).comp_hasApproxLimitAt
    (hasApproxLimitAt_prodMk_iff.2 ⟨h₁, h₂⟩)

/-- Subtraction preserves `μ`-approximate continuity at `x`. -/
theorem IsApproxContinuousAt.sub [Sub Y] [ContinuousSub Y]
    (h₁ : IsApproxContinuousAt μ f₁ x) (h₂ : IsApproxContinuousAt μ f₂ x) :
    IsApproxContinuousAt μ (fun z ↦ f₁ z - f₂ z) x := HasApproxLimitAt.sub h₁ h₂

/-- Multiplication of `μ`-approximate limits under continuous multiplication. -/
theorem HasApproxLimitAt.mul [Mul Y] [ContinuousMul Y]
    (h₁ : HasApproxLimitAt μ f₁ x y₁) (h₂ : HasApproxLimitAt μ f₂ x y₂) :
    HasApproxLimitAt μ (fun z ↦ f₁ z * f₂ z) x (y₁ * y₂) :=
  (continuous_mul.continuousAt (x := (y₁, y₂))).comp_hasApproxLimitAt
    (hasApproxLimitAt_prodMk_iff.2 ⟨h₁, h₂⟩)

/-- Multiplication preserves `μ`-approximate continuity at `x`. -/
theorem IsApproxContinuousAt.mul [Mul Y] [ContinuousMul Y]
    (h₁ : IsApproxContinuousAt μ f₁ x) (h₂ : IsApproxContinuousAt μ f₂ x) :
    IsApproxContinuousAt μ (fun z ↦ f₁ z * f₂ z) x := HasApproxLimitAt.mul h₁ h₂

/-- Scalar multiplication of `μ`-approximate limits under continuous scalar action. -/
theorem HasApproxLimitAt.smul {R : Type*} [TopologicalSpace R] [SMul R Y] [ContinuousSMul R Y]
    {c : X → R} {r : R} (hc : HasApproxLimitAt μ c x r) (hf : HasApproxLimitAt μ f x y) :
    HasApproxLimitAt μ (fun z ↦ c z • f z) x (r • y) :=
  (continuous_smul.continuousAt (x := (r, y))).comp_hasApproxLimitAt
    (hasApproxLimitAt_prodMk_iff.2 ⟨hc, hf⟩)

/-- Scalar multiplication preserves `μ`-approximate continuity at `x`. -/
theorem IsApproxContinuousAt.smul {R : Type*} [TopologicalSpace R] [SMul R Y] [ContinuousSMul R Y]
    {c : X → R} (hc : IsApproxContinuousAt μ c x) (hf : IsApproxContinuousAt μ f x) :
    IsApproxContinuousAt μ (fun z ↦ c z • f z) x := HasApproxLimitAt.smul hc hf
end AlgebraOps
end ProductsAndAlgebra
section DensityOpenCharacterization
variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
/-- **Density-open neighborhood sufficiency.** If every open `V ⊆ Y` containing `f x` admits a
`μ`-null-measurable set `U ⊆ TauCeti.essentialInterior μ U` with `x ∈ U ⊆ f ⁻¹' V`, then `f` is
`μ`-approximately continuous at `x`. -/
theorem isApproxContinuousAt_of_exists_essentialInterior_nhds {f : X → Y} {x : X}
    (h : ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, NullMeasurableSet U μ ∧ U ⊆ TauCeti.essentialInterior μ U ∧
        x ∈ U ∧ U ⊆ f ⁻¹' V) :
    IsApproxContinuousAt μ f x := by
  intro W hW
  obtain ⟨V, hVW, hV_open, hfxV⟩ := mem_nhds_iff.1 hW
  obtain ⟨U, hU_meas, hU_int, hxU, hUfV⟩ := h V hV_open hfxV
  have hx_ext : x ∈ TauCeti.essentialExterior μ Uᶜ :=
    (TauCeti.essentialExterior_compl hU_meas).symm ▸ hU_int hxU
  have hsub : {z : X | f z ∉ W} ⊆ Uᶜ := fun z hz hzU ↦ hz (hVW (hUfV hzU))
  exact TauCeti.essentialExterior_anti hsub hx_ext

/-- **Pointwise Lusin–Menchoff / density-open neighborhood characterization.** Under Lebesgue's
closed-ball density property and `μ`-null-measurability of open preimages under `f`, `f` is
`μ`-approximately continuous at `x` iff every open `V ⊆ Y` containing `f x` has a `μ`-density-open
neighborhood `U` of `x` inside `f ⁻¹' V`. -/
theorem isApproxContinuousAt_iff_exists_essentialInterior_nhds
    (heq : ∀ {s : Set X}, NullMeasurableSet s μ → TauCeti.essentialInterior μ s =ᵐ[μ] s)
    {f : X → Y} (hf : ∀ V : Set Y, IsOpen V → NullMeasurableSet (f ⁻¹' V) μ) {x : X} :
    IsApproxContinuousAt μ f x ↔
      ∀ V : Set Y, IsOpen V → f x ∈ V →
        ∃ U : Set X, NullMeasurableSet U μ ∧ U ⊆ TauCeti.essentialInterior μ U ∧
          x ∈ U ∧ U ⊆ f ⁻¹' V := by
  refine ⟨fun happ V hV_open hfxV ↦ ?_, isApproxContinuousAt_of_exists_essentialInterior_nhds⟩
  let S := f ⁻¹' V
  have hS_meas : NullMeasurableSet S μ := hf V hV_open
  let U := S ∩ TauCeti.essentialInterior μ S
  have hU_ae : U =ᵐ[μ] S := eventuallyEqSet_iff.2
    ((eventuallyEqSet_iff.1 (heq hS_meas)).mono fun _ hz ↦ and_iff_left_of_imp hz.2)
  refine ⟨U, hS_meas.congr hU_ae.symm, ?_, ⟨hfxV, ?_⟩, inter_subset_left⟩
  · rw [TauCeti.essentialInterior_congr_ae hU_ae]; exact inter_subset_right
  · rw [← TauCeti.essentialExterior_compl hS_meas]; exact happ V (hV_open.mem_nhds hfxV)

/-- **Global density-open continuity characterization.** Under Lebesgue's closed-ball density
property, every open `V ⊆ Y` has `μ`-density-open preimage `f ⁻¹' V` iff `f` is `μ`-approximately
continuous everywhere on `X` and `f ⁻¹' V` is `μ`-null-measurable for every open `V ⊆ Y`. -/
theorem forall_essentialInterior_preimage_iff
    (heq : ∀ {s : Set X}, NullMeasurableSet s μ → TauCeti.essentialInterior μ s =ᵐ[μ] s)
    {f : X → Y} :
    (∀ V : Set Y, IsOpen V →
      NullMeasurableSet (f ⁻¹' V) μ ∧ f ⁻¹' V ⊆ TauCeti.essentialInterior μ (f ⁻¹' V)) ↔
      (∀ x : X, IsApproxContinuousAt μ f x) ∧
        ∀ V : Set Y, IsOpen V → NullMeasurableSet (f ⁻¹' V) μ := by
  refine ⟨fun h ↦ ⟨fun x ↦ isApproxContinuousAt_of_exists_essentialInterior_nhds
    fun V hV hfxV ↦ ⟨f ⁻¹' V, (h V hV).1, (h V hV).2, hfxV, Subset.rfl⟩,
    fun V hV ↦ (h V hV).1⟩, fun ⟨happ, hf⟩ V hV ↦ ⟨hf V hV, fun x hfxV ↦ ?_⟩⟩
  obtain ⟨U, _, hU_int, hxU, hUS⟩ :=
    (isApproxContinuousAt_iff_exists_essentialInterior_nhds heq hf).1 (happ x) V hV hfxV
  exact TauCeti.essentialInterior_mono hUS (hU_int hxU)
end DensityOpenCharacterization
section AbstractDenjoyStepanov
variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
/-- **Abstract Denjoy–Stepanov approximate continuity theorem.** If `(X, d, μ)` satisfies
Lebesgue's closed-ball density property and closed balls around `μ`-almost every `x : X` eventually
have positive finite `μ`-measure, then every `μ`-almost-everywhere measurable map `f : X → Y` into a
second-countable space `Y` with measurable open sets is `μ`-approximately continuous `μ`-a.e. -/
theorem ae_isApproxContinuousAt_of_essentialInterior_ae_eq {μ : Measure X}
    (heq : ∀ {s : Set X}, NullMeasurableSet s μ → TauCeti.essentialInterior μ s =ᵐ[μ] s)
    (hpos : ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    {f : X → Y} (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, IsApproxContinuousAt μ f x := by
  let B := TopologicalSpace.countableBasis Y
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis Y
  have hall : ∀ b ∈ B, ∀ᵐ x ∂μ, x ∈ f ⁻¹' b → x ∈ TauCeti.essentialInterior μ (f ⁻¹' b) :=
    fun b hb ↦ (eventuallyEqSet_iff.1
      (heq (hf.nullMeasurable (hB_basis.isOpen hb).measurableSet))).mono fun _ hx ↦ hx.2
  rw [← ae_ball_iff (TopologicalSpace.countable_countableBasis Y)] at hall
  filter_upwards [hall, hpos] with x hx hxpos V hV
  obtain ⟨b, hbB, hfx_b, hbV⟩ := hB_basis.mem_nhds_iff.1 hV
  have hb_meas : NullMeasurableSet (f ⁻¹' b) μ :=
    hf.nullMeasurable (hB_basis.isOpen hbB).measurableSet
  have hx_ext_compl : x ∈ TauCeti.essentialExterior μ (f ⁻¹' b)ᶜ := by
    rw [TauCeti.mem_essentialExterior]
    simpa using (TauCeti.mem_essentialInterior.1 (hx b hbB hfx_b)).compl hb_meas hxpos
  have hsub : {z : X | f z ∉ V} ⊆ (f ⁻¹' b)ᶜ := fun z hz hzb ↦ hz (hbV hzb)
  exact TauCeti.essentialExterior_anti hsub hx_ext_compl

/-- Complement-null form of the abstract Denjoy–Stepanov theorem: `μ (approxContLocus μ f)ᶜ = 0`. -/
theorem measure_compl_approxContLocus_eq_zero {μ : Measure X}
    (heq : ∀ {s : Set X}, NullMeasurableSet s μ → TauCeti.essentialInterior μ s =ᵐ[μ] s)
    (hpos : ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    {f : X → Y} (hf : AEMeasurable f μ) :
    μ (approxContLocus μ f)ᶜ = 0 :=
  ae_iff.1 (ae_isApproxContinuousAt_of_essentialInterior_ae_eq heq hpos hf)
end AbstractDenjoyStepanov
end MeasureTheory

namespace Besicovitch
section DenjoyStepanov
open MeasureTheory
variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [HasBesicovitchCovering X] [TopologicalSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
/-- **Denjoy–Stepanov theorem on Besicovitch metric spaces.** For any locally finite Borel measure
`μ` on a second-countable Besicovitch metric space `X` (without requiring `μ.IsOpenPosMeasure`),
every `μ`-a.e. measurable map `f : X → Y` into a second-countable space `Y` with measurable open
sets is `μ`-approximately continuous `μ`-almost everywhere. -/
theorem ae_isApproxContinuousAt (μ : Measure X) [IsLocallyFiniteMeasure μ] {f : X → Y}
    (hf : AEMeasurable f μ) : ∀ᵐ x ∂μ, IsApproxContinuousAt μ f x := by
  have hpos : ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞ := by
    filter_upwards [(Besicovitch.vitaliFamily μ).ae_eventually_measure_pos] with x hx
    filter_upwards [(Besicovitch.tendsto_filterAt μ x).eventually hx,
      (Besicovitch.tendsto_filterAt μ x).eventually
        ((Besicovitch.vitaliFamily μ).eventually_measure_lt_top x)] with r hr1 hr2
      using ⟨hr1.ne', hr2.ne⟩
  exact ae_isApproxContinuousAt_of_essentialInterior_ae_eq TauCeti.essentialInterior_ae_eq hpos hf

/-- Complement-null form of `Besicovitch.ae_isApproxContinuousAt`. -/
theorem measure_compl_approxContLocus_eq_zero (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {f : X → Y} (hf : AEMeasurable f μ) : μ (approxContLocus μ f)ᶜ = 0 :=
  ae_iff.1 (ae_isApproxContinuousAt μ hf)
end DenjoyStepanov
end Besicovitch

namespace IsUnifLocDoublingMeasure
section DenjoyStepanov
open MeasureTheory
variable {X Y : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]
private lemma ae_eventually_measure_closedBall_ne_zero_ne_top (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞ := by
  filter_upwards [(vitaliFamily μ 1).ae_eventually_measure_pos] with x hx
  have htend := tendsto_closedBall_filterAt (K := 1) μ (fun _ ↦ x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun r hr ↦ mem_closedBall_self (by simpa using le_of_lt hr))
  filter_upwards [htend.eventually hx,
    htend.eventually ((vitaliFamily μ 1).eventually_measure_lt_top x)] with r hr1 hr2
    using ⟨hr1.ne', hr2.ne⟩

/-- **Lebesgue's closed-ball density theorem for uniformly locally doubling measures.** Every
`μ`-null-measurable set `s` agrees `μ`-almost everywhere with `TauCeti.essentialInterior μ s`. -/
theorem essentialInterior_ae_eq (μ : Measure X) [IsUnifLocDoublingMeasure μ]
    [IsLocallyFiniteMeasure μ] {s : Set X} (hs : NullMeasurableSet s μ) :
    TauCeti.essentialInterior μ s =ᵐ[μ] s := by
  have h_in : ∀ {t : Set X}, NullMeasurableSet t μ →
      ∀ᵐ x ∂μ, x ∈ t → x ∈ TauCeti.essentialInterior μ t := fun {t} ht ↦ by
    rw [← ae_restrict_iff'₀ ht]
    filter_upwards [(vitaliFamily μ 1).ae_tendsto_measure_inter_div t] with x hx
    rw [TauCeti.mem_essentialInterior, TauCeti.hasDensityAt_iff]
    exact hx.comp (tendsto_closedBall_filterAt μ (fun _ ↦ x) id tendsto_id
      (eventually_mem_nhdsWithin.mono fun r hr ↦ mem_closedBall_self (by simpa using le_of_lt hr)))
  refine eventuallyEqSet_iff.2 ?_
  filter_upwards [h_in hs, h_in hs.compl, ae_eventually_measure_closedBall_ne_zero_ne_top μ]
    with x hxin hxout hxp
  by_cases hxs : x ∈ s
  · exact iff_of_true (hxin hxs) hxs
  · refine iff_of_false (fun hx1 ↦ ?_) hxs
    have hx0 : TauCeti.HasDensityAt μ s x 0 := by
      simpa using (TauCeti.mem_essentialInterior.1 (hxout hxs)).compl hs.compl hxp
    exact one_ne_zero ((TauCeti.mem_essentialInterior.1 hx1).unique hx0)

/-- **Denjoy–Stepanov theorem for uniformly locally doubling measures.** On a second-countable Borel
pseudometric space with a locally finite uniformly locally doubling measure `μ`, every `μ`-a.e.
measurable map `f : X → Y` into a second-countable space `Y` with measurable open sets is
`μ`-approximately continuous `μ`-almost everywhere. -/
theorem ae_isApproxContinuousAt (μ : Measure X) [IsUnifLocDoublingMeasure μ]
    [IsLocallyFiniteMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, IsApproxContinuousAt μ f x :=
  ae_isApproxContinuousAt_of_essentialInterior_ae_eq (essentialInterior_ae_eq μ)
    (ae_eventually_measure_closedBall_ne_zero_ne_top μ) hf

/-- Complement-null form of `IsUnifLocDoublingMeasure.ae_isApproxContinuousAt`. -/
theorem measure_compl_approxContLocus_eq_zero (μ : Measure X) [IsUnifLocDoublingMeasure μ]
    [IsLocallyFiniteMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) :
    μ (approxContLocus μ f)ᶜ = 0 :=
  ae_iff.1 (ae_isApproxContinuousAt μ hf)
end DenjoyStepanov
end IsUnifLocDoublingMeasure

namespace MeasureTheory

section LebesguePointsVsApproxContinuity
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]
private lemma lintegral_closedBall_le_const_add_indicator {μ : Measure X} {x : X} {r : ℝ}
    {g : X → ℝ≥0∞} {c d : ℝ≥0∞} {H : Set X} (hH : MeasurableSet H)
    (hdom : ∀ᵐ z ∂μ.restrict (closedBall x r), g z ≤ d)
    (hsmall : ∀ z ∈ closedBall x r, z ∉ H → g z ≤ c) :
    (∫⁻ z in closedBall x r, g z ∂μ) ≤
      c * μ (closedBall x r) + d * (μ.restrict (closedBall x r)) H := by
  rw [lintegral_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hbad_zero : (μ.restrict (closedBall x r)) ({z : X | c < φ z} \ H) = 0 := by
    rw [Measure.restrict_apply ((measurableSet_lt measurable_const φ.measurable).diff hH)]
    have hempty : ({z : X | c < φ z} \ H) ∩ closedBall x r = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z ⟨⟨hzφ, hzH⟩, hzB⟩ ↦
        (lt_of_lt_of_le hzφ (hφ z)).not_ge (hsmall z hzB hzH)
    rw [hempty, measure_empty]
  have hae : ∀ᵐ z ∂μ.restrict (closedBall x r),
      (φ : X → ℝ≥0∞) z ≤ c + H.indicator (fun _ ↦ d) z := by
    filter_upwards [hdom, measure_eq_zero_iff_ae_notMem.1 hbad_zero] with z hgd hz_good
    by_cases hzH : z ∈ H
    · rw [indicator_of_mem hzH]; exact ((hφ z).trans hgd).trans le_add_self
    · exact (le_of_not_gt fun hgt ↦ hz_good ⟨hgt, hzH⟩).trans le_self_add
  calc φ.lintegral (μ.restrict (closedBall x r))
      ≤ ∫⁻ z in closedBall x r, (c + H.indicator (fun _ ↦ d) z) ∂μ := by
        rw [← φ.lintegral_eq_lintegral]; exact lintegral_mono_ae hae
    _ = c * μ (closedBall x r) + d * (μ.restrict (closedBall x r)) H := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_indicator hH,
          setLIntegral_const]

/-- **Closed-ball Lebesgue points are points of approximate continuity.** If closed balls around `x`
eventually have positive finite `μ`-measure and `‖f · - f x‖ₑ` is `μ`-a.e. measurable near `x`,
then `IsClosedBallLebesguePoint μ f x` implies `IsApproxContinuousAt μ f x`. -/
theorem IsClosedBallLebesguePoint.isApproxContinuousAt {μ : Measure X} {f : X → E} {x : X}
    (hx : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (hmeas : ∃ U ∈ 𝓝 x, AEMeasurable (fun z ↦ ‖f z - f x‖ₑ) (μ.restrict U))
    (hleb : IsClosedBallLebesguePoint μ f x) : IsApproxContinuousAt μ f x := by
  obtain ⟨U, hU, hfU⟩ := hmeas
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hε_enn : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  rw [TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff]
  have htend_rhs : Tendsto
      (fun r : ℝ ↦ (ENNReal.ofReal ε)⁻¹ * (⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (isClosedBallLebesguePoint_iff.1 hleb)
      (Or.inr (ENNReal.inv_ne_top.2 hε_enn))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hx, Ioo_mem_nhdsGT hδ] with r _ hrδ
  have hfB := hfU.mono_set ((closedBall_subset_ball hrδ.2).trans hδU)
  let N := toMeasurable (μ.restrict (closedBall x r))
    {z : X | ‖f z - f x‖ₑ ≠ hfB.mk (fun z ↦ ‖f z - f x‖ₑ) z}
  let Mset := {z : X | ENNReal.ofReal ε ≤ hfB.mk (fun z ↦ ‖f z - f x‖ₑ) z} ∪ N
  have hM_meas : MeasurableSet Mset :=
    (measurableSet_le measurable_const hfB.measurable_mk).union (measurableSet_toMeasurable _ _)
  have hsub_set : {z : X | f z ∉ V} ∩ closedBall x r ⊆ Mset ∩ closedBall x r :=
    fun z ⟨hzV, hzB⟩ ↦ ⟨(em (‖f z - f x‖ₑ = hfB.mk (fun z ↦ ‖f z - f x‖ₑ) z)).elim
      (fun hneq ↦ Or.inl (show ENNReal.ofReal ε ≤ hfB.mk (fun z ↦ ‖f z - f x‖ₑ) z by
        rw [← hneq, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal
          (le_of_not_gt fun hlt ↦ hzV (hεV (mem_ball_iff_norm.2 hlt)))))
      (fun hneq ↦ Or.inr (subset_toMeasurable _ _ hneq)), hzB⟩
  have hmarkov : ENNReal.ofReal ε * μ ({z : X | f z ∉ V} ∩ closedBall x r) ≤
      ∫⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ := by
    calc ENNReal.ofReal ε * μ ({z : X | f z ∉ V} ∩ closedBall x r)
        ≤ ENNReal.ofReal ε * (μ.restrict (closedBall x r)) Mset := by
          rw [Measure.restrict_apply hM_meas]; gcongr
      _ ≤ ENNReal.ofReal ε * ((μ.restrict (closedBall x r))
            {z : X | ENNReal.ofReal ε ≤ hfB.mk (fun z ↦ ‖f z - f x‖ₑ) z} +
            (μ.restrict (closedBall x r)) N) := by gcongr; exact measure_union_le _ _
      _ ≤ ∫⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ := by
          rw [measure_toMeasurable, ae_iff.1 hfB.ae_eq_mk, add_zero,
            lintegral_congr_ae hfB.ae_eq_mk]
          exact mul_meas_ge_le_lintegral₀ hfB.measurable_mk.aemeasurable (ENNReal.ofReal ε)
  rw [setLAverage_eq, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← one_mul (μ ({z : X | f z ∉ V} ∩ closedBall x r)),
    ← ENNReal.inv_mul_cancel hε_enn ENNReal.ofReal_ne_top, mul_assoc]
  gcongr

/-- `IsClosedBallLebesguePoint.isApproxContinuousAt` for `μ`-a.e. strongly measurable maps. -/
theorem IsClosedBallLebesguePoint.isApproxContinuousAt_of_aestronglyMeasurable {μ : Measure X}
    {f : X → E} {x : X}
    (hx : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ∞)
    (hf : AEStronglyMeasurable f μ) (hleb : IsClosedBallLebesguePoint μ f x) :
    IsApproxContinuousAt μ f x :=
  hleb.isApproxContinuousAt hx
    ⟨univ, univ_mem, by simpa using (hf.sub aestronglyMeasurable_const).eNorm⟩

/-- **Locally bounded approximate continuity implies closed-ball Lebesgue point.** If `f : X → E`
is `μ`-approximately continuous at `x` and locally `μ`-almost-everywhere bounded on a metric
neighborhood `U ∈ 𝓝 x` (with zero measurability assumptions on `X` or `f`), then `x` is a
closed-ball `μ`-Lebesgue point of `f`. -/
theorem IsApproxContinuousAt.isClosedBallLebesguePoint_of_ae_norm_le {μ : Measure X} {f : X → E}
    {x : X} (happ : IsApproxContinuousAt μ f x)
    (hbdd : ∃ U ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ ‖f x‖ ≤ M ∧ ∀ᵐ z ∂μ.restrict U, ‖f z‖ ≤ M) :
    IsClosedBallLebesguePoint μ f x := by
  obtain ⟨U, hU, M, hM0, hfxM, hfM⟩ := hbdd
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  rw [isClosedBallLebesguePoint_iff]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (2 * η) < ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
    · set e := ε.toReal
      have hpos_real : 0 < e := ENNReal.toReal_pos hε.ne' htop
      exact ⟨e / 4, div_pos hpos_real (by norm_num),
        ((ENNReal.ofReal_lt_ofReal_iff hpos_real).2 (by linarith)).trans_eq
          (ENNReal.ofReal_toReal htop)⟩
  have hd0 := TauCeti.hasDensityAt_iff.1
    (TauCeti.mem_essentialExterior.1 (happ _ (ball_mem_nhds (f x) hη_pos)))
  have h2M : Tendsto (fun r ↦ ENNReal.ofReal (2 * M) *
      (μ ({z : X | f z ∉ ball (f x) η} ∩ closedBall x r) / μ (closedBall x r)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hd0
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (2 * M) ≠ ∞))
  filter_upwards [Ioo_mem_nhdsGT hδ,
    ENNReal.tendsto_nhds_zero.1 h2M (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)]
    with r hrδ hr_small
  by_cases hμ0 : μ (closedBall x r) = 0
  · rw [setLAverage_eq, Measure.restrict_eq_zero.2 hμ0, lintegral_zero_measure, ENNReal.zero_div]
    exact zero_le
  by_cases hμtop : μ (closedBall x r) = ∞
  · rw [setLAverage_eq, hμtop, ENNReal.div_top]; exact zero_le
  have hae_B : ∀ᵐ z ∂μ.restrict (closedBall x r), ‖f z - f x‖ₑ ≤ ENNReal.ofReal (2 * M) := by
    filter_upwards [ae_mono (Measure.restrict_mono ((closedBall_subset_ball hrδ.2).trans hδU)
      le_rfl) hfM] with z hz
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
  let Bη := {z : X | f z ∉ ball (f x) η}
  have hlint_le : (∫⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) ≤
      ENNReal.ofReal η * μ (closedBall x r) + ENNReal.ofReal (2 * M) * μ (Bη ∩ closedBall x r) := by
    refine (lintegral_closedBall_le_const_add_indicator (c := ENNReal.ofReal η)
      (measurableSet_toMeasurable (μ.restrict (closedBall x r)) (Bη ∩ closedBall x r)) hae_B
      fun z hzB hzH ↦ ?_).trans_eq ?_
    · have hz_in : f z ∈ ball (f x) η :=
        not_not.1 fun hn ↦ hzH (subset_toMeasurable _ _ ⟨hn, hzB⟩)
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (mem_ball_iff_norm.1 hz_in).le
    · rw [measure_toMeasurable, Measure.restrict_eq_self μ inter_subset_right]
  calc (⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ)
      ≤ (ENNReal.ofReal η * μ (closedBall x r) +
          ENNReal.ofReal (2 * M) * μ (Bη ∩ closedBall x r)) / μ (closedBall x r) := by
        rw [setLAverage_eq]; exact ENNReal.div_le_div_right hlint_le _
    _ ≤ ENNReal.ofReal η * 1 + ENNReal.ofReal η := by
        rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc, ENNReal.div_self hμ0 hμtop]; gcongr
    _ ≤ ε := by
        rw [mul_one, ← ENNReal.ofReal_add hη_pos.le hη_pos.le, ← two_mul]; exact hη_lt.le

/-- Every map `f : X → E` continuous at `x` has `x` as a closed-ball `μ`-Lebesgue point. -/
theorem _root_.ContinuousAt.isClosedBallLebesguePoint {f : X → E} {x : X} (hf : ContinuousAt f x)
    (μ : Measure X) : IsClosedBallLebesguePoint μ f x := by
  rw [isClosedBallLebesguePoint_iff]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, one_pos, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨δ, hδ, hδf⟩ := Metric.mem_nhds_iff.1 (hf (ball_mem_nhds (f x) hη_pos))
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hrδ
  by_cases hμ0 : μ (closedBall x r) = 0
  · rw [setLAverage_eq, Measure.restrict_eq_zero.2 hμ0, lintegral_zero_measure, ENNReal.zero_div]
    exact zero_le
  by_cases hμtop : μ (closedBall x r) = ∞
  · rw [setLAverage_eq, hμtop, ENNReal.div_top]; exact zero_le
  have hlint : (∫⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ) ≤
      ENNReal.ofReal η * μ (closedBall x r) := by
    simpa using lintegral_closedBall_le_const_add_indicator (H := ∅) (d := ∞) MeasurableSet.empty
      (Eventually.of_forall fun _ ↦ le_top) fun z hzB _ ↦ by
        have hz_in := hδf (closedBall_subset_ball hrδ.2 hzB)
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (mem_ball_iff_norm.1 hz_in).le
  calc (⨍⁻ z in closedBall x r, ‖f z - f x‖ₑ ∂μ)
      ≤ ENNReal.ofReal η * μ (closedBall x r) / μ (closedBall x r) := by
        rw [setLAverage_eq]; exact ENNReal.div_le_div_right hlint _
    _ ≤ ε := by rw [mul_div_assoc, ENNReal.div_self hμ0 hμtop, mul_one]; exact hη_le
end LebesguePointsVsApproxContinuity
section DyadicSpikeWitness
/-- The `n`-th dyadic spike interval `(2^{-(n + 1)} - 8^{-(n + 1)}, 2^{-(n + 1)}] ⊆ (0, 1 / 2]`. -/
noncomputable def dyadicSpikeInterval (n : ℕ) : Set ℝ :=
  Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ)) - (8 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n + 1 : ℤ)))

/-- Definitional unfolding of `MeasureTheory.dyadicSpikeInterval`. -/
theorem dyadicSpikeInterval_def (n : ℕ) : dyadicSpikeInterval n =
    Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ)) - (8 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n + 1 : ℤ))) := rfl

/-- Membership characterization of `MeasureTheory.dyadicSpikeInterval`. -/
@[simp, grind =] theorem mem_dyadicSpikeInterval {n : ℕ} {y : ℝ} :
    y ∈ dyadicSpikeInterval n ↔
      (2 : ℝ) ^ (-(n + 1 : ℤ)) - (8 : ℝ) ^ (-(n + 1 : ℤ)) < y ∧
        y ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) := Iff.rfl

/-- The `L¹(ℝ)` dyadic spike function `∑' n, 4^{n + 1} · 1_{dyadicSpikeInterval n}`. -/
noncomputable def dyadicSpikeFun (y : ℝ) : ℝ :=
  ∑' n : ℕ, (dyadicSpikeInterval n).indicator (fun _ ↦ (4 : ℝ) ^ (n + 1)) y

/-- Definitional unfolding of `MeasureTheory.dyadicSpikeFun`. -/
theorem dyadicSpikeFun_def (y : ℝ) : dyadicSpikeFun y =
    ∑' n : ℕ, (dyadicSpikeInterval n).indicator (fun _ ↦ (4 : ℝ) ^ (n + 1)) y := rfl

private lemma zpow_neg_succ_eq_inv_pow {b : ℝ} (n : ℕ) : b ^ (-(n + 1 : ℤ)) = (b⁻¹) ^ (n + 1) := by
  rw [show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]

private lemma dyadicSpikeInterval_bounds (n : ℕ) :
    (2 : ℝ) ^ (-(n + 2 : ℤ)) < (2 : ℝ) ^ (-(n + 1 : ℤ)) - (8 : ℝ) ^ (-(n + 1 : ℤ)) ∧
      (2 : ℝ) ^ (-(n + 1 : ℤ)) - (8 : ℝ) ^ (-(n + 1 : ℤ)) < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  have h2_next : (2 : ℝ) ^ (-(n + 2 : ℤ)) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ (n + 1) := by
    rw [show (-(n + 2 : ℤ)) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow, pow_succ', mul_inv]
  have h8_le : ((8 : ℝ)⁻¹) ^ (n + 1) ≤ (8 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
    rw [pow_succ']; gcongr; norm_num
  rw [zpow_neg_succ_eq_inv_pow, h2_next, zpow_neg_succ_eq_inv_pow]
  exact ⟨by linarith [pow_succ' ((2 : ℝ)⁻¹) n, show 0 < ((2 : ℝ)⁻¹) ^ n by positivity],
    by linarith [show 0 < ((8 : ℝ)⁻¹) ^ (n + 1) by positivity]⟩

private lemma pairwise_disjoint_dyadicSpikeInterval :
    Pairwise (Disjoint on dyadicSpikeInterval) :=
  Pairwise.of_lt fun m n _ ↦ disjoint_left.2 fun _ hym hyn ↦ by
    linarith [hym.1, hyn.2, (dyadicSpikeInterval_bounds m).1,
      show (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(m + 2 : ℤ)) from
        zpow_le_zpow_right₀ (by norm_num) (by omega)]

private lemma measurableSet_dyadicSpikeInterval (n : ℕ) :
    MeasurableSet (dyadicSpikeInterval n) := measurableSet_Ioc

private lemma volume_dyadicSpikeInterval (n : ℕ) :
    volume (dyadicSpikeInterval n) = ENNReal.ofReal (((8 : ℝ)⁻¹) ^ (n + 1)) := by
  rw [dyadicSpikeInterval_def, Real.volume_Ioc, sub_sub_cancel, zpow_neg_succ_eq_inv_pow]

private lemma dyadicSpikeFun_of_mem {n : ℕ} {y : ℝ} (hy : y ∈ dyadicSpikeInterval n) :
    dyadicSpikeFun y = (4 : ℝ) ^ (n + 1) := by
  rw [dyadicSpikeFun_def, tsum_eq_single n (fun m hmn ↦ indicator_of_notMem
    (disjoint_left.1 (pairwise_disjoint_dyadicSpikeInterval hmn.symm) hy) _), indicator_of_mem hy]

private lemma dyadicSpikeFun_of_forall_notMem {y : ℝ}
    (hy : ∀ n : ℕ, y ∉ dyadicSpikeInterval n) : dyadicSpikeFun y = 0 := by
  rw [dyadicSpikeFun_def]; simp [indicator_of_notMem (hy _)]

/-- The dyadic spike function vanishes at `0`. -/
@[simp, grind =] theorem dyadicSpikeFun_zero : dyadicSpikeFun 0 = 0 :=
  dyadicSpikeFun_of_forall_notMem fun n h0 ↦ by
    linarith [h0.1, (dyadicSpikeInterval_bounds n).1,
      show 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) by positivity]

private lemma lintegral_enorm_dyadicSpikeFun : (∫⁻ y, ‖dyadicSpikeFun y‖ₑ ∂volume) = 1 := by
  have heq : ∀ y : ℝ, ‖dyadicSpikeFun y‖ₑ = ∑' n : ℕ, (dyadicSpikeInterval n).indicator
      (fun _ ↦ ENNReal.ofReal ((4 : ℝ) ^ (n + 1))) y := fun y ↦ by
    have hnn : 0 ≤ dyadicSpikeFun y :=
      dyadicSpikeFun_def y ▸ tsum_nonneg fun n ↦ indicator_nonneg (fun _ _ ↦ by positivity) y
    rw [Real.eNorm_eq_ofReal hnn]
    by_cases hmem : ∃ n, y ∈ dyadicSpikeInterval n
    · obtain ⟨n, hn⟩ := hmem
      rw [dyadicSpikeFun_of_mem hn, tsum_eq_single n (fun m hmn ↦ indicator_of_notMem
        (disjoint_left.1 (pairwise_disjoint_dyadicSpikeInterval hmn.symm) hn) _),
        indicator_of_mem hn]
    · push Not at hmem
      rw [dyadicSpikeFun_of_forall_notMem hmem, ENNReal.ofReal_zero]
      simp [indicator_of_notMem (hmem _)]
  simp_rw [heq]
  rw [lintegral_tsum fun n ↦
    (measurable_const.indicator (measurableSet_dyadicSpikeInterval n)).aemeasurable]
  have hterm : ∀ n : ℕ, (∫⁻ y, (dyadicSpikeInterval n).indicator
      (fun _ ↦ ENNReal.ofReal ((4 : ℝ) ^ (n + 1))) y ∂volume) =
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (n + 1)) := fun n ↦ by
    rw [lintegral_indicator (measurableSet_dyadicSpikeInterval n), setLIntegral_const,
      volume_dyadicSpikeInterval, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← mul_pow]; norm_num
  simp_rw [hterm]
  have hsum : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) 1 := by
    simpa [pow_succ', div_eq_mul_inv, mul_comm] using hasSum_geometric_two' (1 : ℝ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

/-- The dyadic spike function `dyadicSpikeFun` belongs to `L¹(ℝ, volume)`. -/
theorem integrable_dyadicSpikeFun : Integrable dyadicSpikeFun volume := by
  have hmeas : Measurable dyadicSpikeFun := by
    refine measurable_of_tendsto_metrizable
      (f := fun N y ↦ ∑ n ∈ Finset.range N,
        (dyadicSpikeInterval n).indicator (fun _ ↦ (4 : ℝ) ^ (n + 1)) y)
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦
        measurable_const.indicator (measurableSet_dyadicSpikeInterval n))
      (tendsto_pi_nhds.2 fun y ↦ ?_)
    by_cases hmem : ∃ n, y ∈ dyadicSpikeInterval n
    · obtain ⟨n, hn⟩ := hmem
      exact (summable_of_ne_finset_zero (s := {n}) fun m hm ↦ indicator_of_notMem
        (disjoint_left.1 (pairwise_disjoint_dyadicSpikeInterval
          (Finset.notMem_singleton.1 hm).symm) hn) _).hasSum.tendsto_sum_nat
    · push Not at hmem
      exact (summable_of_ne_finset_zero (s := ∅) fun m _ ↦
        indicator_of_notMem (hmem m) _).hasSum.tendsto_sum_nat
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_enorm_dyadicSpikeFun]; exact ENNReal.one_lt_top

/-- The `L¹(ℝ)` norm `∫ y, |dyadicSpikeFun y| ∂volume` equals `1`. -/
theorem integral_abs_dyadicSpikeFun : (∫ y, |dyadicSpikeFun y| ∂volume) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_dyadicSpikeFun.abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hlint : (∫⁻ y, ENNReal.ofReal |dyadicSpikeFun y| ∂volume) = 1 := by
    simpa only [Real.eNorm_eq_ofReal_abs] using lintegral_enorm_dyadicSpikeFun
  have hto := congrArg ENNReal.toReal (h.trans hlint)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ENNReal.toReal_one] at hto

private lemma exists_dyadic_scale {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2⁻¹) :
    ∃ N : ℕ, ((2 : ℝ)⁻¹) ^ (N + 2) < r ∧ r ≤ ((2 : ℝ)⁻¹) ^ (N + 1) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr0 (by norm_num : (2 : ℝ)⁻¹ < 1)
  classical
  have hex : ∃ m : ℕ, ((2 : ℝ)⁻¹) ^ (m + 1) < r :=
    ⟨k, (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)).trans_lt hk⟩
  let M := Nat.find hex
  have hM : ((2 : ℝ)⁻¹) ^ (M + 1) < r := Nat.find_spec hex
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_add, pow_one] at hM; linarith
  refine ⟨M - 1, by rwa [show M - 1 + 2 = M + 1 by omega], ?_⟩
  by_contra hgt; push Not at hgt
  exact Nat.find_min hex (Nat.sub_one_lt_of_lt hM_pos) hgt

/-- The unbounded `L¹(ℝ)` dyadic spike function `dyadicSpikeFun` is Lebesgue-approximately
continuous at `0` (the relative measure of its support inside `[-r, r]` is `O(r²)`). -/
theorem isApproxContinuousAt_dyadicSpikeFun_zero :
    IsApproxContinuousAt volume dyadicSpikeFun 0 := by
  rw [IsApproxContinuousAt, dyadicSpikeFun_zero]
  intro V hV
  have h0V : (0 : ℝ) ∈ V := mem_of_mem_nhds hV
  rw [TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff]
  have htend_real : Tendsto (fun r : ℝ ↦ 32 / 7 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ 32 / 7 * r ^ 2 := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have htend_rhs : Tendsto (ENNReal.ofReal ∘ fun r : ℝ ↦ 32 / 7 * r ^ 2)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  rw [ENNReal.ofReal_zero] at htend_rhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 2⁻¹)] with r ⟨hr0, hr_half⟩
  obtain ⟨N, hN_low, hN_high⟩ := exists_dyadic_scale hr0 hr_half
  have hsub : {y : ℝ | dyadicSpikeFun y ∉ V} ∩ closedBall (0 : ℝ) r ⊆
      ⋃ k : ℕ, dyadicSpikeInterval (N + k) := fun y ⟨hyV, hyB⟩ ↦ by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hyB
    obtain ⟨n, hn⟩ : ∃ n : ℕ, y ∈ dyadicSpikeInterval n := by
      by_contra hnone; push Not at hnone
      exact hyV (dyadicSpikeFun_of_forall_notMem hnone ▸ h0V)
    have hN_le_n : N ≤ n := by
      by_contra hn_lt; push Not at hn_lt
      have h1 : (2 : ℝ) ^ (-(N + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(n + 2 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : r ≤ (2 : ℝ) ^ (-(N + 1 : ℤ)) := by rwa [zpow_neg_succ_eq_inv_pow]
      linarith [hn.1, hyB.2, (dyadicSpikeInterval_bounds n).1]
    exact mem_iUnion.2 ⟨n - N, by rwa [Nat.add_sub_of_le hN_le_n]⟩
  have hsum_8 : HasSum (fun k : ℕ ↦ ((8 : ℝ)⁻¹) ^ (N + k + 1))
      (((8 : ℝ)⁻¹) ^ (N + 1) * (8 / 7)) := by
    have hgeom : HasSum (fun k : ℕ ↦ ((8 : ℝ)⁻¹) ^ k) (8 / 7) := by
      convert hasSum_geometric_of_lt_one (r := (8 : ℝ)⁻¹) (by positivity) (by norm_num) using 1
      norm_num
    have hfun : (fun k : ℕ ↦ ((8 : ℝ)⁻¹) ^ (N + k + 1)) =
        fun k : ℕ ↦ ((8 : ℝ)⁻¹) ^ (N + 1) * ((8 : ℝ)⁻¹) ^ k :=
      funext fun k ↦ by rw [show N + k + 1 = (N + 1) + k by omega, pow_add]
    exact hfun ▸ hgeom.mul_left (((8 : ℝ)⁻¹) ^ (N + 1))
  have hmeas_num : volume ({y : ℝ | dyadicSpikeFun y ∉ V} ∩ closedBall (0 : ℝ) r) ≤
      ENNReal.ofReal (((8 : ℝ)⁻¹) ^ (N + 1) * (8 / 7)) :=
    (measure_mono hsub).trans ((measure_iUnion_le _).trans (by
      simp_rw [volume_dyadicSpikeInterval]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_8.summable, hsum_8.tsum_eq]))
  have hmeas_den : ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (N + 1)) ≤ volume (closedBall (0 : ℝ) r) := by
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_le_ofReal (by
      have : (2 : ℝ) * ((2 : ℝ)⁻¹) ^ (N + 2) = ((2 : ℝ)⁻¹) ^ (N + 1) := by
        rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]; ring
      linarith)
  refine (ENNReal.div_le_div hmeas_num hmeas_den).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv : (((8 : ℝ)⁻¹) ^ (N + 1) * (8 / 7)) / ((2 : ℝ)⁻¹) ^ (N + 1) =
      8 / 7 * ((4 : ℝ)⁻¹) ^ (N + 1) := by
    rw [show ((8 : ℝ)⁻¹) ^ (N + 1) = ((4 : ℝ)⁻¹) ^ (N + 1) * ((2 : ℝ)⁻¹) ^ (N + 1) by
      rw [← mul_pow]; norm_num]
    have hne : ((2 : ℝ)⁻¹) ^ (N + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hr_sq : (((2 : ℝ)⁻¹) ^ (N + 2)) ^ 2 ≤ r ^ 2 :=
    sq_le_sq' (by linarith [show 0 < ((2 : ℝ)⁻¹) ^ (N + 2) by positivity]) hN_low.le
  have h4 : ((4 : ℝ)⁻¹) ^ (N + 1) = 4 * (((2 : ℝ)⁻¹) ^ (N + 2)) ^ 2 := by
    rw [show (((2 : ℝ)⁻¹) ^ (N + 2)) ^ 2 = (((2 : ℝ)⁻¹) ^ 2) ^ (N + 2) by
      rw [← pow_mul, mul_comm, pow_mul], show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num, pow_succ]
    ring
  rw [hdiv]; linarith

private lemma ofReal_div_two_mul {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r / ENNReal.ofReal (2 * r) = (2⁻¹ : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_div_of_pos (by positivity),
    show r / (2 * r) = (2 : ℝ)⁻¹ by field_simp [hr.ne'],
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Despite `dyadicSpikeFun ∈ L¹(ℝ)` being Lebesgue-approximately continuous at `0`, `0` is **not**
a closed-ball Lebesgue point of `dyadicSpikeFun`. -/
theorem not_isClosedBallLebesguePoint_dyadicSpikeFun_zero :
    ¬ IsClosedBallLebesguePoint volume dyadicSpikeFun 0 := by
  rw [isClosedBallLebesguePoint_iff]
  intro htend
  have hr_tend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun _ ↦ mem_Ioi.2 (by positivity))
    simpa [pow_succ'] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (2 : ℝ)⁻¹
  have hge : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ≤
      ⨍⁻ y in closedBall 0 (((2 : ℝ)⁻¹) ^ (n + 1)),
        ‖dyadicSpikeFun y - dyadicSpikeFun 0‖ₑ ∂volume := fun n ↦ by
    set r := ((2 : ℝ)⁻¹) ^ (n + 1)
    have hr_pos : 0 < r := by positivity
    have hsub : dyadicSpikeInterval n ⊆ closedBall 0 r := fun y hy ↦ by
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      have hr_eq : (2 : ℝ) ^ (-(n + 1 : ℤ)) = r := zpow_neg_succ_eq_inv_pow n
      exact ⟨by linarith [hy.1, (dyadicSpikeInterval_bounds n).1,
        show 0 < (2 : ℝ) ^ (-(n + 2 : ℤ)) by positivity], hy.2.trans hr_eq.le⟩
    have hlint : ENNReal.ofReal r ≤
        ∫⁻ y in closedBall 0 r, ‖dyadicSpikeFun y - dyadicSpikeFun 0‖ₑ ∂volume := by
      calc ENNReal.ofReal r
          = ∫⁻ _ in dyadicSpikeInterval n, ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) ∂volume := by
            rw [setLIntegral_const, volume_dyadicSpikeInterval,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; change ((2 : ℝ)⁻¹) ^ (n + 1) = (4 : ℝ) ^ (n + 1) * ((8 : ℝ)⁻¹) ^ (n + 1)
            rw [← mul_pow]; norm_num
        _ = ∫⁻ y in dyadicSpikeInterval n, ‖dyadicSpikeFun y - dyadicSpikeFun 0‖ₑ ∂volume :=
            setLIntegral_congr_fun (measurableSet_dyadicSpikeInterval n) fun y hy ↦ by
              rw [dyadicSpikeFun_zero, sub_zero, dyadicSpikeFun_of_mem hy,
                Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ∫⁻ y in closedBall 0 r, ‖dyadicSpikeFun y - dyadicSpikeFun 0‖ₑ ∂volume :=
            lintegral_mono_set hsub
    rw [setLAverage_eq, Real.volume_closedBall]
    exact ofReal_div_two_mul hr_pos ▸ ENNReal.div_le_div_right hlint _
  have hle0 : (2⁻¹ : ℝ≥0∞) ≤ 0 := ge_of_tendsto' (htend.comp hr_tend) hge
  norm_num at hle0

/-- Positive witness for `IsClosedBallLebesguePoint` on `(ℝ, volume)`: `id : ℝ → ℝ`. -/
theorem isClosedBallLebesguePoint_id (x : ℝ) : IsClosedBallLebesguePoint volume (id : ℝ → ℝ) x :=
  continuous_id.continuousAt.isClosedBallLebesguePoint volume

/-- Positive witness for `IsApproxContinuousAt` on `(ℝ, volume)`: `id : ℝ → ℝ`. -/
theorem isApproxContinuousAt_id (x : ℝ) : IsApproxContinuousAt volume (id : ℝ → ℝ) x :=
  continuous_id.continuousAt.isApproxContinuousAt volume

/-- Negative witness on `(ℝ, volume)`: `(Ici 0).indicator 1` has no approximate limit at `0`. -/
theorem not_hasApproxLimitAt_indicator_Ici_zero (y : ℝ) :
    ¬ HasApproxLimitAt volume ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 y := by
  intro h
  have hfalse : ∀ {V : Set ℝ}, V ∈ 𝓝 y →
      (∀ {r : ℝ}, 0 < r → ∃ J ⊆ {z : ℝ | (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) z ∉ V} ∩
        closedBall (0 : ℝ) r, volume J = ENNReal.ofReal r) → False := fun {V} hV hJ ↦ by
    have hge : ∀ᶠ r : ℝ in 𝓝[>] 0, (2⁻¹ : ℝ≥0∞) ≤
        volume ({z : ℝ | (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) z ∉ V} ∩ closedBall (0 : ℝ) r) /
          volume (closedBall (0 : ℝ) r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      obtain ⟨J, hJ_sub, hJ_vol⟩ := hJ hr
      rw [← ofReal_div_two_mul hr, ← hJ_vol, ← Real.volume_closedBall 0]
      exact ENNReal.div_le_div_right (measure_mono hJ_sub) _
    have hle0 := ge_of_tendsto (TauCeti.hasDensityAt_iff.1
      (TauCeti.mem_essentialExterior.1 (h V hV))) hge
    norm_num at hle0
  rcases le_or_gt y (1 / 2) with hy | hy
  · refine hfalse (Iio_mem_nhds (by linarith : y < 3 / 4)) fun {r} _ ↦
      ⟨Icc 0 r, fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Icc, sub_zero]⟩
    · simp only [Set.mem_ofPred_eq, mem_Iio, not_lt]
      rw [indicator_of_mem (mem_Ici.2 hz.1), Pi.one_apply]; norm_num
    · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨by linarith [hz.1], hz.2⟩
  · refine hfalse (Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < y)) fun {r} hr ↦
      ⟨Ico (-r) 0, fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Ico, zero_sub, neg_neg]⟩
    · simp only [Set.mem_ofPred_eq, mem_Ioi, not_lt]
      rw [indicator_of_notMem (fun h0 ↦ not_le.2 hz.2 (mem_Ici.1 h0))]; norm_num
    · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨hz.1, hz.2.le.trans hr.le⟩

/-- Negative witness for `IsApproxContinuousAt` on `(ℝ, volume)`: Heaviside indicator at `0`. -/
theorem not_isApproxContinuousAt_indicator_Ici_zero :
    ¬ IsApproxContinuousAt volume ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 :=
  not_hasApproxLimitAt_indicator_Ici_zero _

/-- Negative witness for `IsClosedBallLebesguePoint` on `(ℝ, volume)` at `0`. -/
theorem not_isClosedBallLebesguePoint_indicator_Ici_zero :
    ¬ IsClosedBallLebesguePoint volume ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 := fun hleb ↦
  not_isApproxContinuousAt_indicator_Ici_zero
    (hleb.isApproxContinuousAt_of_aestronglyMeasurable
      (Metric.eventually_measure_closedBall_ne_zero_ne_top volume 0)
      (aestronglyMeasurable_const.indicator measurableSet_Ici))
end DyadicSpikeWitness
end MeasureTheory
