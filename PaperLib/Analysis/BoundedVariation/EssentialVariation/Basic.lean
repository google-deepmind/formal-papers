module

public import PaperLib.Topology.UniformSpace.UniformContinuityModulus
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import PaperLib.MeasureTheory.Covering.ApproximateContinuity
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Approximate Continuity, Denjoy–Stepanov Theorem, and Essential (`L¹`) Variation

This module develops approximate limits (`HasApproxTendstoAt`), approximate continuity
(`IsApproxContinuousAt`), and the approximate-continuity locus (`approxContSet`) for maps on `ℝ`
with respect to Lebesgue measure; proves the Denjoy–Stepanov full-measure approximate continuity
theorem into second-countable spaces; introduces extended and real-valued essential (`L¹`)
variation (`eEssVariationOn`, `essVariationOn`) together with its seminorm properties,
finite-variation submodule (`essVariationSubmodule`), and bundled seminorm
(`essVariationSeminorm`); and establishes the Dirichlet rational-indicator separation witness
(`ratIndicator`, re-exported from `PaperLib.Topology.UniformSpace.UniformContinuityModulus`).

## Main declarations

* `HasApproxTendstoAt`, `IsApproxContinuousAt`, `approxContSet`: approximate limits, approximate
  continuity, and the approximate-continuity subset on `ℝ`.
* `HasApproxTendstoAt.unique`, `HasApproxTendstoAt.congr_ae_ball`, `HasApproxTendstoAt.congr_ae`,
  `isApproxContinuousAt_of_continuousAt`, `ContinuousAt.comp_hasApproxTendstoAt`: uniqueness in
  Hausdorff spaces, almost-everywhere invariance, classical continuity compatibility, and stability
  under continuous postcomposition.
* `Measurable.ae_isApproxContinuousAt`, `AEMeasurable.ae_isApproxContinuousAt`,
  `AEMeasurable.measure_diff_approxContSet_eq_zero`,
  `AEMeasurable.measure_diff_approxContSet_of_isOpen`: the Denjoy–Stepanov full-measure
  approximate continuity theorem into second-countable spaces, together with positive and negative
  witnesses (`isApproxContinuousAt_id`, `not_hasApproxTendstoAt_indicator_Ici_zero`,
  `not_isApproxContinuousAt_indicator_Ici_zero`).
* `eEssVariationOn`, `essVariationOn`, `essVariationSubmodule`, `essVariationSeminorm`: extended
  and real-valued essential (`L¹`) variation over almost-everywhere representatives, the
  `ℝ`-submodule of finite-essential-variation maps, and the bundled `ℝ`-seminorm, together with
  monotonicity, subadditivity (`essVariationOn_add_le`, `essVariationOn_sub_le`), and scalar
  homogeneity (`essVariationOn_const_smul`).
* `ratIndicator_of_notMem_range`, `eEssVariationOn_ratIndicator`, `essVariationOn_ratIndicator`,
  `eEssVariationOn_ratIndicator_Ioo`, `essVariationOn_ratIndicator_Ioo`,
  `eVariationOn_ratIndicator_Ioo`, `not_boundedVariationOn_ratIndicator_Ioo`: the Dirichlet
  rational-indicator witness separating pointwise variation (`⊤`) from essential variation (`0`) on
  `(0, 1)`.
-/

public section

open Set Filter Topology
open MeasureTheory hiding IsApproxContinuousAt isApproxContinuousAt_iff isApproxContinuousAt_id
  not_isApproxContinuousAt_indicator_Ici_zero
open scoped ENNReal NNReal

/-! ### Approximate limits and approximate continuity -/

section ApproxContinuityDefs

variable {E : Type*} [TopologicalSpace E]

/-- A map `f : ℝ → E` into a topological space `E` has **approximate limit** `y` at `x : ℝ` if for
every neighborhood `V ∈ 𝓝 y`, the relative Lebesgue measure of `{z ∈ closedBall x r | f z ∉ V}` in
`Metric.closedBall x r` tends to `0` as `r → 0⁺`. -/
def HasApproxTendstoAt (f : ℝ → E) (x : ℝ) (y : E) : Prop :=
  ∀ V ∈ 𝓝 y, Tendsto (fun r : ℝ ↦
    volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
    (𝓝[>] 0) (𝓝 0)

/-- Unfolding characterization of `HasApproxTendstoAt`. -/
@[simp, grind =] theorem hasApproxTendstoAt_iff {f : ℝ → E} {x : ℝ} {y : E} :
    HasApproxTendstoAt f x y ↔ ∀ V ∈ 𝓝 y, Tendsto (fun r : ℝ ↦
      volume ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by rfl

/-- A map `f : ℝ → E` into a topological space `E` is **approximately continuous** at `x : ℝ` if it
has approximate limit `f x` at `x`. -/
def IsApproxContinuousAt (f : ℝ → E) (x : ℝ) : Prop := HasApproxTendstoAt f x (f x)

/-- Unfolding characterization of `IsApproxContinuousAt`. -/
@[simp, grind =] theorem isApproxContinuousAt_iff {f : ℝ → E} {x : ℝ} :
    IsApproxContinuousAt f x ↔ HasApproxTendstoAt f x (f x) := by rfl

/-- The subset `{x ∈ s | IsApproxContinuousAt f x}` of points in `s ⊆ ℝ` at which `f` is
approximately continuous. -/
def approxContSet (f : ℝ → E) (s : Set ℝ) : Set ℝ := {x ∈ s | IsApproxContinuousAt f x}

/-- Defining set-comprehension formula for `approxContSet`. -/
theorem approxContSet_def (f : ℝ → E) (s : Set ℝ) :
    approxContSet f s = {x ∈ s | IsApproxContinuousAt f x} := by rfl

/-- Membership characterization for `approxContSet`. -/
@[simp, grind =] theorem mem_approxContSet {f : ℝ → E} {s : Set ℝ} {x : ℝ} :
    x ∈ approxContSet f s ↔ x ∈ s ∧ IsApproxContinuousAt f x := by rfl

/-- The approximate-continuity locus in the empty set is empty. -/
@[simp, grind =] theorem approxContSet_empty (f : ℝ → E) : approxContSet f ∅ = ∅ := by
  ext x; simp

/-- The approximate-continuity locus in `s` is contained in `s`. -/
theorem approxContSet_subset (f : ℝ → E) (s : Set ℝ) : approxContSet f s ⊆ s := fun _ hx ↦ hx.1

/-- Monotonicity of `approxContSet` in the domain set `s`. -/
theorem approxContSet_mono (f : ℝ → E) {s t : Set ℝ} (hst : s ⊆ t) :
    approxContSet f s ⊆ approxContSet f t := fun _ hx ↦ ⟨hst hx.1, hx.2⟩

end ApproxContinuityDefs

section ApproxContinuityProperties

/-- Uniqueness of approximate limits into a Hausdorff space `E`: if `f : ℝ → E` has approximate
limits `y₁` and `y₂` at `x`, then `y₁ = y₂`. -/
theorem HasApproxTendstoAt.unique {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {x : ℝ} {y₁ y₂ : E}
    (h₁ : HasApproxTendstoAt f x y₁) (h₂ : HasApproxTendstoAt f x y₂) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hy₁, hy₂, hdisj⟩ := t2_separation hne
  have hsum : Tendsto (fun r : ℝ ↦
      volume ({z : ℝ | f z ∉ V₁} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume ({z : ℝ | f z ∉ V₂} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (h₁ V₁ (hV₁_open.mem_nhds hy₁)).add (h₂ V₂ (hV₂_open.mem_nhds hy₂))
  have hge_one : ∀ᶠ r : ℝ in 𝓝[>] 0, (1 : ℝ≥0∞) ≤
      volume ({z : ℝ | f z ∉ V₁} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) +
        volume ({z : ℝ | f z ∉ V₂} ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_ne_zero : volume (Metric.closedBall x r) ≠ 0 :=
      (Metric.measure_closedBall_pos volume x hr).ne'
    have hvol_ne_top : volume (Metric.closedBall x r) ≠ ⊤ := by
      rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
    have hcov : Metric.closedBall x r ⊆
        ({z : ℝ | f z ∉ V₁} ∩ Metric.closedBall x r) ∪
          ({z : ℝ | f z ∉ V₂} ∩ Metric.closedBall x r) := fun z hz ↦ by
      by_cases hz₁ : f z ∈ V₁
      · exact Or.inr ⟨Disjoint.notMem_of_mem_left hdisj hz₁, hz⟩
      · exact Or.inl ⟨hz₁, hz⟩
    calc
      (1 : ℝ≥0∞) = volume (Metric.closedBall x r) / volume (Metric.closedBall x r) :=
        (ENNReal.div_self hvol_ne_zero hvol_ne_top).symm
      _ ≤ (volume ({z : ℝ | f z ∉ V₁} ∩ Metric.closedBall x r) +
            volume ({z : ℝ | f z ∉ V₂} ∩ Metric.closedBall x r)) /
            volume (Metric.closedBall x r) := by
          gcongr; exact (measure_mono hcov).trans (measure_union_le _ _)
      _ = _ := ENNReal.add_div
  exact one_ne_zero (le_bot_iff.mp (ge_of_tendsto hsum hge_one))

/-- Local almost-everywhere congruence for `HasApproxTendstoAt`: two maps agreeing almost everywhere
on an open ball around `x` have the same approximate limits at `x`. -/
theorem HasApproxTendstoAt.congr_ae_ball {E : Type*} [TopologicalSpace E]
    {f g : ℝ → E} {x δ : ℝ} {y : E} (hδ : 0 < δ)
    (h : HasApproxTendstoAt f x y) (hfg : f =ᵐ[volume.restrict (Metric.ball x δ)] g) :
    HasApproxTendstoAt g x y := by
  intro V hV
  have hnull : volume ({z : ℝ | f z ≠ g z} ∩ Metric.ball x δ) = 0 := by
    rw [EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff] at hfg
    have hsub0 : {z : ℝ | f z ≠ g z} ∩ Metric.ball x δ ⊆
        {z : ℝ | ¬ (z ∈ Metric.ball x δ → f z = g z)} := fun z hz h_imp ↦ hz.1 (h_imp hz.2)
    exact measure_mono_null hsub0 hfg
  refine Tendsto.congr' ?_ (h V hV)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
  have hsub : Metric.closedBall x r ⊆ Metric.ball x δ := Metric.closedBall_subset_ball hrδ
  have hs₁ : ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) \
      ({z : ℝ | g z ∉ V} ∩ Metric.closedBall x r) ⊆ {z : ℝ | f z ≠ g z} ∩ Metric.ball x δ :=
    fun z hz ↦ ⟨fun heq ↦ hz.2 ⟨fun hgz ↦ hz.1.1 (heq ▸ hgz), hz.1.2⟩, hsub hz.1.2⟩
  have hs₂ : ({z : ℝ | g z ∉ V} ∩ Metric.closedBall x r) \
      ({z : ℝ | f z ∉ V} ∩ Metric.closedBall x r) ⊆ {z : ℝ | f z ≠ g z} ∩ Metric.ball x δ :=
    fun z hz ↦ ⟨fun heq ↦ hz.2 ⟨fun hfz ↦ hz.1.1 (heq ▸ hfz), hz.1.2⟩, hsub hz.1.2⟩
  rw [measure_congr (ae_eq_set.mpr ⟨measure_mono_null hs₁ hnull, measure_mono_null hs₂ hnull⟩)]

/-- Global almost-everywhere congruence for `HasApproxTendstoAt`. -/
theorem HasApproxTendstoAt.congr_ae {E : Type*} [TopologicalSpace E]
    {f g : ℝ → E} {x : ℝ} {y : E} (h : HasApproxTendstoAt f x y) (hfg : f =ᵐ[volume] g) :
    HasApproxTendstoAt g x y :=
  h.congr_ae_ball zero_lt_one (ae_restrict_of_ae hfg)

/-- Classical continuity at `x : ℝ` implies approximate continuity `IsApproxContinuousAt f x`. -/
theorem isApproxContinuousAt_of_continuousAt {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {x : ℝ} (hf : ContinuousAt f x) : IsApproxContinuousAt f x :=
  MeasureTheory.isApproxContinuousAt_iff_tendsto.mp (hf.isApproxContinuousAt volume)

/-- A constant map is approximately continuous everywhere on `s`, so `approxContSet` equals `s`. -/
@[simp] theorem approxContSet_const {E : Type*} [TopologicalSpace E] (c : E) (s : Set ℝ) :
    approxContSet (fun _ ↦ c) s = s := by
  ext x
  simp only [mem_approxContSet, and_iff_left_iff_imp]
  intro _
  exact isApproxContinuousAt_of_continuousAt continuousAt_const

/-- Postcomposing an approximate limit `HasApproxTendstoAt f x y` by a map `g : E → F` continuous
at `y` yields `HasApproxTendstoAt (g ∘ f) x (g y)`. -/
theorem ContinuousAt.comp_hasApproxTendstoAt {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {g : E → F} {f : ℝ → E} {x : ℝ} {y : E}
    (hg : ContinuousAt g y) (hf : HasApproxTendstoAt f x y) :
    HasApproxTendstoAt (g ∘ f) x (g y) :=
  fun W hW ↦ hf (g ⁻¹' W) (hg hW)

end ApproxContinuityProperties

/-! ### The Denjoy–Stepanov theorem and non-vacuity witnesses -/

section DenjoyStepanov

private lemma ae_isApproxContinuousAt_of_nullMeasurableSet {E : Type*}
    [TopologicalSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : ∀ U : Set E, IsOpen U → NullMeasurableSet (f ⁻¹' U) volume) :
    ∀ᵐ x ∂volume, IsApproxContinuousAt f x := by
  let B := TopologicalSpace.countableBasis E
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis E
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis E
  have h_all : ∀ b ∈ B, ∀ᵐ x ∂volume, x ∈ f ⁻¹' b →
      Tendsto (fun r : ℝ ↦
        volume ((f ⁻¹' b)ᶜ ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
    intro b hb
    let S := f ⁻¹' b
    let T := toMeasurable volume Sᶜ
    have hS_compl_ae : Sᶜ =ᵐ[volume] T :=
      (NullMeasurableSet.toMeasurable_ae_eq (hf b (hB_basis.isOpen hb)).compl).symm
    have hdens := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
      (volume : Measure ℝ) (measurableSet_toMeasurable volume Sᶜ)
    filter_upwards [hdens, hS_compl_ae] with x hx hx_eq hxS
    rw [indicator_of_notMem (fun hxT ↦ (hx_eq.mpr hxT) hxS)] at hx
    refine hx.congr' (Eventually.of_forall fun r ↦ ?_)
    congr 1
    exact measure_congr (hS_compl_ae.symm.inter EventuallyEqSet.rfl)
  rw [← ae_ball_iff hB_count] at h_all
  filter_upwards [h_all] with x hx V hV
  obtain ⟨b, hbB, hxb, hbV⟩ := hB_basis.mem_nhds_iff.mp hV
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx b hbB hxb)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
  have hsub_r : {z : ℝ | f z ∉ V} ∩ Metric.closedBall x r ⊆
      (f ⁻¹' b)ᶜ ∩ Metric.closedBall x r := fun z hz ↦ ⟨fun hzb ↦ hz.1 (hbV hzb), hz.2⟩
  exact ENNReal.div_le_div_right (measure_mono hsub_r) _

/-- **Denjoy–Stepanov theorem** for measurable maps into a second-countable space `E` with
measurable open sets (in particular any `[BorelSpace E]`): `f` is approximately continuous almost
everywhere with respect to Lebesgue measure. -/
theorem Measurable.ae_isApproxContinuousAt {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : ℝ → E} (hf : Measurable f) : ∀ᵐ x ∂volume, IsApproxContinuousAt f x :=
  ae_isApproxContinuousAt_of_nullMeasurableSet fun _ hU ↦
    (hf hU.measurableSet).nullMeasurableSet

/-- **Denjoy–Stepanov theorem** for almost-everywhere measurable maps into a second-countable space
`E` with measurable open sets (in particular any `[BorelSpace E]`): `f` is approximately continuous
almost everywhere with respect to Lebesgue measure. -/
theorem AEMeasurable.ae_isApproxContinuousAt {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : ℝ → E} (hf : AEMeasurable f volume) : ∀ᵐ x ∂volume, IsApproxContinuousAt f x := by
  filter_upwards [hf.measurable_mk.ae_isApproxContinuousAt, hf.ae_eq_mk] with x hx hx_eq
  rw [IsApproxContinuousAt, hx_eq]
  exact hx.congr_ae hf.ae_eq_mk.symm

/-- For any almost-everywhere measurable map `f : ℝ → E` into a second-countable space with
measurable open sets and any `s : Set ℝ`, the set `s \ approxContSet f s` has Lebesgue measure
zero. -/
theorem AEMeasurable.measure_diff_approxContSet_eq_zero {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : ℝ → E} (hf : AEMeasurable f volume) (s : Set ℝ) :
    volume (s \ approxContSet f s) = 0 := by
  have hsub : s \ approxContSet f s ⊆ {x : ℝ | ¬ IsApproxContinuousAt f x} :=
    fun _ hx h ↦ hx.2 ⟨hx.1, h⟩
  exact measure_mono_null hsub (ae_iff.mp hf.ae_isApproxContinuousAt)

/-- On an open set `U ⊆ ℝ`, `U \ approxContSet f U` has Lebesgue measure zero for any map `f`
almost-everywhere measurable on `U`. -/
theorem AEMeasurable.measure_diff_approxContSet_of_isOpen {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : AEMeasurable f (volume.restrict U)) :
    volume (U \ approxContSet f U) = 0 := by
  classical
  let g : ℝ → E := U.piecewise (hf.mk f) (fun _ ↦ f 0)
  have hg_meas : Measurable g := hf.measurable_mk.piecewise hU.measurableSet measurable_const
  have hfg_U : g =ᵐ[volume.restrict U] f := by
    refine EventuallyEq.trans ?_ hf.ae_eq_mk.symm
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact piecewise_eq_of_mem _ _ _ hx
  have hae : ∀ᵐ x ∂volume.restrict U, IsApproxContinuousAt f x := by
    filter_upwards [ae_restrict_of_ae hg_meas.ae_isApproxContinuousAt, hfg_U,
      ae_restrict_mem hU.measurableSet] with x hx hx_eq hxU
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    rw [IsApproxContinuousAt, ← hx_eq]
    exact hx.congr_ae_ball hδ (ae_mono (Measure.restrict_mono hball le_rfl) hfg_U)
  rw [ae_restrict_iff' hU.measurableSet, ae_iff] at hae
  have hsub : U \ approxContSet f U ⊆ {x : ℝ | ¬ (x ∈ U → IsApproxContinuousAt f x)} :=
    fun _ hx h ↦ hx.2 ⟨hx.1, h hx.1⟩
  exact measure_mono_null hsub hae

/-- The identity map on `ℝ` is approximately continuous at every `x : ℝ`. -/
theorem isApproxContinuousAt_id (x : ℝ) : IsApproxContinuousAt (id : ℝ → ℝ) x :=
  MeasureTheory.isApproxContinuousAt_iff_tendsto.mp
    (continuous_id.continuousAt.isApproxContinuousAt volume)

/-- The Heaviside step function `Set.indicator (Set.Ici 0) 1` admits no approximate limit at `0`. -/
theorem not_hasApproxTendstoAt_indicator_Ici_zero (y : ℝ) :
    ¬ HasApproxTendstoAt ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 y := by
  intro h
  have hfalse : ∀ {V : Set ℝ}, V ∈ 𝓝 y →
      (∀ {r : ℝ}, 0 < r → ∃ J ⊆ {z : ℝ | (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) z ∉ V} ∩
        Metric.closedBall (0 : ℝ) r, volume J = ENNReal.ofReal r) → False := by
    intro V hV hJ
    have hge : ∀ᶠ r : ℝ in 𝓝[>] 0, (1 / 2 : ℝ≥0∞) ≤
        volume ({z : ℝ | (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) z ∉ V} ∩
          Metric.closedBall (0 : ℝ) r) / volume (Metric.closedBall (0 : ℝ) r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      obtain ⟨J, hJ_sub, hJ_vol⟩ := hJ hr
      have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
      have hhalf : ENNReal.ofReal r / ENNReal.ofReal (2 * r) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm (2 : ℝ≥0∞),
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hr_ne) (Or.inl ENNReal.ofReal_ne_top),
          mul_right_comm (ENNReal.ofReal r)⁻¹ 2⁻¹ (ENNReal.ofReal r),
          ENNReal.inv_mul_cancel hr_ne ENNReal.ofReal_ne_top, one_mul, one_div]
      calc
        (1 / 2 : ℝ≥0∞) = volume J / volume (Metric.closedBall (0 : ℝ) r) := by
          rw [hJ_vol, Real.volume_closedBall, hhalf]
        _ ≤ _ := ENNReal.div_le_div_right (measure_mono hJ_sub) _
    have hle0 : (1 / 2 : ℝ≥0∞) ≤ 0 := ge_of_tendsto (h V hV) hge
    norm_num at hle0
  rcases le_or_gt y (1 / 2) with hy | hy
  · refine hfalse (Iio_mem_nhds (by linarith : y < 3 / 4)) fun {r} _ ↦
      ⟨Icc 0 r, fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Icc, sub_zero]⟩
    · simp only [Set.mem_ofPred_eq, mem_Iio, not_lt]
      rw [indicator_of_mem (mem_Ici.mpr hz.1), Pi.one_apply]; norm_num
    · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨by linarith [hz.1], hz.2⟩
  · refine hfalse (Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < y)) fun {r} hr ↦
      ⟨Ico (-r) 0, fun z hz ↦ ⟨?_, ?_⟩, by rw [Real.volume_Ico, zero_sub, neg_neg]⟩
    · simp only [Set.mem_ofPred_eq, mem_Ioi, not_lt]
      rw [indicator_of_notMem (fun h0 ↦ not_le.mpr hz.2 (mem_Ici.mp h0))]; norm_num
    · rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨hz.1, hz.2.le.trans hr.le⟩

/-- The Heaviside step function `Set.indicator (Set.Ici 0) 1` is not approximately continuous at
`0`. -/
theorem not_isApproxContinuousAt_indicator_Ici_zero :
    ¬ IsApproxContinuousAt ((Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) 0 :=
  not_hasApproxTendstoAt_indicator_Ici_zero _

end DenjoyStepanov

/-! ### Essential (`L¹`) variation and the Dirichlet rational-indicator witness -/

section EssentialVariationEMetric

variable {E : Type*} [PseudoEMetricSpace E]

/-- The extended **essential (`L¹`) variation** of `f : ℝ → E` on `s ⊆ ℝ`, defined as the infimum
of `eVariationOn g s` over all maps `g : ℝ → E` agreeing with `f` almost everywhere on `s` with
respect to Lebesgue measure. -/
noncomputable def eEssVariationOn (f : ℝ → E) (s : Set ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → E) (_ : g =ᵐ[volume.restrict s] f), eVariationOn g s

/-- The real-valued **essential (`L¹`) variation** of `f : ℝ → E` on `s ⊆ ℝ`, defined as
`(eEssVariationOn f s).toReal`. -/
noncomputable def essVariationOn (f : ℝ → E) (s : Set ℝ) : ℝ := (eEssVariationOn f s).toReal

/-- Defining infimum formula for `eEssVariationOn`. -/
theorem eEssVariationOn_def (f : ℝ → E) (s : Set ℝ) :
    eEssVariationOn f s = ⨅ (g : ℝ → E) (_ : g =ᵐ[volume.restrict s] f), eVariationOn g s := by
  rfl

/-- Defining `ENNReal.toReal` formula for `essVariationOn`. -/
theorem essVariationOn_def (f : ℝ → E) (s : Set ℝ) :
    essVariationOn f s = (eEssVariationOn f s).toReal := by rfl

/-- The real-valued essential variation is nonnegative. -/
theorem essVariationOn_nonneg (f : ℝ → E) (s : Set ℝ) : 0 ≤ essVariationOn f s :=
  ENNReal.toReal_nonneg

/-- Coercing `essVariationOn f s` back to `ℝ≥0∞` recovers `eEssVariationOn f s` when finite. -/
@[simp, grind =] theorem ofReal_essVariationOn {f : ℝ → E} {s : Set ℝ}
    (hf : eEssVariationOn f s ≠ ⊤) :
    ENNReal.ofReal (essVariationOn f s) = eEssVariationOn f s := ENNReal.ofReal_toReal hf

/-- Any representative `g` agreeing with `f` almost everywhere on `s` bounds `eEssVariationOn f s`
from above by `eVariationOn g s`. -/
theorem eEssVariationOn_le_of_ae_eq {f g : ℝ → E} {s : Set ℝ}
    (h : g =ᵐ[volume.restrict s] f) : eEssVariationOn f s ≤ eVariationOn g s := iInf₂_le g h

/-- Extended essential variation is bounded above by pointwise total variation. -/
theorem eEssVariationOn_le_eVariationOn (f : ℝ → E) (s : Set ℝ) :
    eEssVariationOn f s ≤ eVariationOn f s := eEssVariationOn_le_of_ae_eq EventuallyEq.rfl

/-- Almost-everywhere congruence of `eEssVariationOn` on `s`. -/
theorem eEssVariationOn_congr_ae {f g : ℝ → E} {s : Set ℝ}
    (h : f =ᵐ[volume.restrict s] g) : eEssVariationOn f s = eEssVariationOn g s :=
  iInf_congr fun _ ↦ iInf_congr_Prop
    ⟨fun hk ↦ hk.trans h, fun hk ↦ hk.trans h.symm⟩ (fun _ ↦ rfl)

/-- Almost-everywhere congruence of `essVariationOn` on `s`. -/
theorem essVariationOn_congr_ae {f g : ℝ → E} {s : Set ℝ}
    (h : f =ᵐ[volume.restrict s] g) : essVariationOn f s = essVariationOn g s := by
  rw [essVariationOn_def, essVariationOn_def, eEssVariationOn_congr_ae h]

/-- Extended essential variation on the empty set vanishes. -/
@[simp, grind =] theorem eEssVariationOn_empty (f : ℝ → E) : eEssVariationOn f ∅ = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (eEssVariationOn_le_eVariationOn f ∅).trans_eq
    (eVariationOn.subsingleton f subsingleton_empty)

/-- Real-valued essential variation on the empty set vanishes. -/
@[simp, grind =] theorem essVariationOn_empty (f : ℝ → E) : essVariationOn f ∅ = 0 := by
  simp [essVariationOn_def]

/-- Extended essential variation of a constant map vanishes. -/
@[simp] theorem eEssVariationOn_const (c : E) (s : Set ℝ) :
    eEssVariationOn (fun _ ↦ c) s = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (eEssVariationOn_le_eVariationOn (fun _ ↦ c) s).trans_eq
    (eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl))

/-- Real-valued essential variation of a constant map vanishes. -/
@[simp] theorem essVariationOn_const (c : E) (s : Set ℝ) :
    essVariationOn (fun _ ↦ c) s = 0 := by simp [essVariationOn_def]

/-- Any map equal almost everywhere on `s` to a constant `c : E` has zero extended essential
variation on `s`. -/
theorem eEssVariationOn_eq_zero_of_ae_eq_const {f : ℝ → E} {s : Set ℝ} (c : E)
    (h : f =ᵐ[volume.restrict s] fun _ ↦ c) : eEssVariationOn f s = 0 := by
  rw [eEssVariationOn_congr_ae h, eEssVariationOn_const]

/-- Any map equal almost everywhere on `s` to a constant `c : E` has zero real-valued essential
variation on `s`. -/
theorem essVariationOn_eq_zero_of_ae_eq_const {f : ℝ → E} {s : Set ℝ} (c : E)
    (h : f =ᵐ[volume.restrict s] fun _ ↦ c) : essVariationOn f s = 0 := by
  rw [essVariationOn_def, eEssVariationOn_eq_zero_of_ae_eq_const c h, ENNReal.toReal_zero]

/-- Monotonicity of `eEssVariationOn` in the subset `s ⊆ t`. -/
theorem eEssVariationOn_mono (f : ℝ → E) {s t : Set ℝ} (hst : s ⊆ t) :
    eEssVariationOn f s ≤ eEssVariationOn f t :=
  le_iInf₂ fun g hg ↦
    (eEssVariationOn_le_of_ae_eq (ae_mono (Measure.restrict_mono hst le_rfl) hg)).trans
      (eVariationOn.mono g hst)

end EssentialVariationEMetric

section EssentialVariationSeminorm

section GroupOps

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended essential variation of the zero map vanishes. -/
@[simp, grind =] theorem eEssVariationOn_zero (s : Set ℝ) : eEssVariationOn (0 : ℝ → E) s = 0 :=
  eEssVariationOn_const 0 s

/-- Real-valued essential variation of the zero map vanishes. -/
@[simp, grind =] theorem essVariationOn_zero (s : Set ℝ) : essVariationOn (0 : ℝ → E) s = 0 := by
  simp [essVariationOn_def]

/-- Negation invariance of `eEssVariationOn`. -/
@[simp, grind =] theorem eEssVariationOn_neg (f : ℝ → E) (s : Set ℝ) :
    eEssVariationOn (-f) s = eEssVariationOn f s := by
  refine le_antisymm (le_iInf₂ fun g hg ↦ ?_) (le_iInf₂ fun g hg ↦ ?_)
  · rw [← eVariationOn.neg (f := g)]; exact eEssVariationOn_le_of_ae_eq hg.neg
  · rw [← eVariationOn.neg (f := g)]; exact eEssVariationOn_le_of_ae_eq (by simpa using hg.neg)

/-- Negation invariance of `essVariationOn`. -/
@[simp, grind =] theorem essVariationOn_neg (f : ℝ → E) (s : Set ℝ) :
    essVariationOn (-f) s = essVariationOn f s := by simp [essVariationOn_def]

/-- Subadditivity of `eEssVariationOn` under pointwise addition. -/
theorem eEssVariationOn_add_le (f g : ℝ → E) (s : Set ℝ) :
    eEssVariationOn (f + g) s ≤ eEssVariationOn f s + eEssVariationOn g s := by
  have h2 : ∀ f' : ℝ → E, f' =ᵐ[volume.restrict s] f →
      eEssVariationOn (f + g) s ≤ eVariationOn f' s + eEssVariationOn g s := by
    intro f' hf'
    rw [eEssVariationOn_def g s, ENNReal.add_iInf]
    refine le_iInf fun g' ↦ ?_
    by_cases hg' : g' =ᵐ[volume.restrict s] g
    · rw [iInf_pos hg']
      exact (eEssVariationOn_le_of_ae_eq (hf'.add hg')).trans eVariationOn.add_le
    · simp [hg']
  rw [eEssVariationOn_def f s, ENNReal.iInf_add]
  refine le_iInf fun f' ↦ ?_
  by_cases hf' : f' =ᵐ[volume.restrict s] f
  · rw [iInf_pos hf']; exact h2 f' hf'
  · simp [hf']

/-- Subadditivity of `eEssVariationOn` under pointwise subtraction. -/
theorem eEssVariationOn_sub_le (f g : ℝ → E) (s : Set ℝ) :
    eEssVariationOn (f - g) s ≤ eEssVariationOn f s + eEssVariationOn g s := by
  rw [sub_eq_add_neg, ← eEssVariationOn_neg g s]; exact eEssVariationOn_add_le f (-g) s

/-- Subadditivity of `essVariationOn` under pointwise addition for maps with finite extended
essential variation. -/
theorem essVariationOn_add_le {f g : ℝ → E} {s : Set ℝ}
    (hf : eEssVariationOn f s ≠ ⊤) (hg : eEssVariationOn g s ≠ ⊤) :
    essVariationOn (f + g) s ≤ essVariationOn f s + essVariationOn g s := by
  rw [essVariationOn_def, essVariationOn_def, essVariationOn_def, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eEssVariationOn_add_le f g s)

/-- Subadditivity of `essVariationOn` under pointwise subtraction for maps with finite extended
essential variation. -/
theorem essVariationOn_sub_le {f g : ℝ → E} {s : Set ℝ}
    (hf : eEssVariationOn f s ≠ ⊤) (hg : eEssVariationOn g s ≠ ⊤) :
    essVariationOn (f - g) s ≤ essVariationOn f s + essVariationOn g s := by
  rw [sub_eq_add_neg, ← essVariationOn_neg g s]
  exact essVariationOn_add_le hf (by rwa [eEssVariationOn_neg])

end GroupOps

section NormedSpaceOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Absolute homogeneity of `eEssVariationOn` under real scalar multiplication. -/
theorem eEssVariationOn_const_smul (c : ℝ) (f : ℝ → E) (s : Set ℝ) :
    eEssVariationOn (c • f) s = ‖c‖ₑ * eEssVariationOn f s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul]
  · have hsmul : ∀ g : ℝ → E, eVariationOn (c • g) s = ‖c‖ₑ * eVariationOn g s := fun g ↦ by
      simpa [ePVariationOn_one] using ePVariationOn_const_smul zero_le_one c g s
    refine le_antisymm ?_ (le_iInf₂ fun g hg ↦ ?_)
    · rw [eEssVariationOn_def f s, ENNReal.mul_iInf (fun htop ↦ (eNorm_ne_top htop).elim)]
      refine le_iInf fun g ↦ ?_
      by_cases hg : g =ᵐ[volume.restrict s] f
      · rw [iInf_pos hg, ← hsmul g]
        exact eEssVariationOn_le_of_ae_eq (hg.const_smul c)
      · rw [iInf_neg hg, ENNReal.mul_top (eNorm_ne_zero.mpr hc)]; exact le_top
    · have hg' : c⁻¹ • g =ᵐ[volume.restrict s] f := by
        filter_upwards [hg] with x hx
        simp only [Pi.smul_apply] at hx ⊢; rw [hx, inv_smul_smul₀ hc]
      calc
        ‖c‖ₑ * eEssVariationOn f s ≤ ‖c‖ₑ * eVariationOn (c⁻¹ • g) s := by
          gcongr; exact eEssVariationOn_le_of_ae_eq hg'
        _ = eVariationOn (c • (c⁻¹ • g)) s := (hsmul (c⁻¹ • g)).symm
        _ = eVariationOn g s := by rw [smul_inv_smul₀ hc]

/-- Absolute homogeneity of `essVariationOn` under real scalar multiplication. -/
theorem essVariationOn_const_smul (c : ℝ) (f : ℝ → E) (s : Set ℝ) :
    essVariationOn (c • f) s = ‖c‖ * essVariationOn f s := by
  rw [essVariationOn_def, eEssVariationOn_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    essVariationOn_def]

end NormedSpaceOps

section SubmoduleAndSeminorm

/-- The `ℝ`-submodule `{f : ℝ → E | eEssVariationOn f s ≠ ⊤}` of maps `ℝ → E` with finite extended
essential variation on `s`. -/
noncomputable def essVariationSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {f : ℝ → E | eEssVariationOn f s ≠ ⊤}
  zero_mem' := by simp
  add_mem' {f g} hf hg :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eEssVariationOn_add_le f g s)
  smul_mem' c {f} hf := by
    change eEssVariationOn (c • f) s ≠ ⊤
    rw [eEssVariationOn_const_smul]
    exact ENNReal.mul_ne_top eNorm_ne_top hf

/-- Defining carrier set of `essVariationSubmodule`. -/
theorem essVariationSubmodule_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) :
    (essVariationSubmodule E s : Set (ℝ → E)) = {f : ℝ → E | eEssVariationOn f s ≠ ⊤} := by rfl

/-- Membership characterization for `essVariationSubmodule`. -/
@[simp, grind =] theorem mem_essVariationSubmodule_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ} :
    f ∈ essVariationSubmodule E s ↔ eEssVariationOn f s ≠ ⊤ := Iff.rfl

/-- The real-valued essential variation `essVariationOn · s` bundled as an `ℝ`-seminorm on
`essVariationSubmodule E s`. -/
noncomputable def essVariationSeminorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) : Seminorm ℝ (essVariationSubmodule E s) where
  toFun f := essVariationOn (f : ℝ → E) s
  map_zero' := essVariationOn_zero s
  add_le' f g := essVariationOn_add_le f.property g.property
  neg' f := essVariationOn_neg (f : ℝ → E) s
  smul' c f := essVariationOn_const_smul c (f : ℝ → E) s

/-- Defining underlying function of `essVariationSeminorm` on `essVariationSubmodule E s`. -/
theorem essVariationSeminorm_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) :
    (essVariationSeminorm E s : essVariationSubmodule E s → ℝ) =
      fun f : essVariationSubmodule E s ↦ essVariationOn (f : ℝ → E) s := by rfl

/-- Evaluation of `essVariationSeminorm` on `essVariationSubmodule E s`. -/
@[simp, grind =] theorem essVariationSeminorm_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set ℝ} (f : essVariationSubmodule E s) :
    essVariationSeminorm E s f = essVariationOn (f : ℝ → E) s := by rfl

end SubmoduleAndSeminorm

end EssentialVariationSeminorm

section DirichletWitness

/-- `ratIndicator` vanishes outside the range of `ℚ → ℝ`. -/
theorem ratIndicator_of_notMem_range {x : ℝ} (hx : x ∉ Set.range ((↑) : ℚ → ℝ)) :
    ratIndicator x = 0 := by
  rw [ratIndicator_def]; exact Set.indicator_of_notMem hx (1 : ℝ → ℝ)

private lemma ratIndicator_ae_eq_zero : ratIndicator =ᵐ[volume] (0 : ℝ → ℝ) := by
  have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with _ hx using ratIndicator_of_notMem_range hx

/-- The Dirichlet function `ratIndicator` has zero extended essential variation on every set `s`. -/
@[simp] theorem eEssVariationOn_ratIndicator (s : Set ℝ) : eEssVariationOn ratIndicator s = 0 :=
  eEssVariationOn_eq_zero_of_ae_eq_const 0 (ae_restrict_of_ae ratIndicator_ae_eq_zero)

/-- The Dirichlet function `ratIndicator` has zero real-valued essential variation on every set
`s`. -/
@[simp] theorem essVariationOn_ratIndicator (s : Set ℝ) : essVariationOn ratIndicator s = 0 := by
  simp [essVariationOn_def]

/-- On `(0, 1)`, the Dirichlet function `ratIndicator` has zero extended essential variation. -/
theorem eEssVariationOn_ratIndicator_Ioo : eEssVariationOn ratIndicator (Set.Ioo 0 1) = 0 :=
  eEssVariationOn_ratIndicator (Set.Ioo 0 1)

/-- On `(0, 1)`, the Dirichlet function `ratIndicator` has zero real-valued essential variation. -/
theorem essVariationOn_ratIndicator_Ioo : essVariationOn ratIndicator (Set.Ioo 0 1) = 0 :=
  essVariationOn_ratIndicator (Set.Ioo 0 1)

/-- On `(0, 1)`, the Dirichlet function `ratIndicator` has infinite pointwise total variation
`eVariationOn ratIndicator (Set.Ioo 0 1) = ⊤`. -/
theorem eVariationOn_ratIndicator_Ioo : eVariationOn ratIndicator (Set.Ioo 0 1) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc.ne_top
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt_two : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let D : ℝ := 2 * (N : ℝ) + 4
  have hD_pos : 0 < D := by positivity
  let x : ℕ → ℝ := fun k ↦ if Even k then ((k : ℝ) + 1) / D else ((k : ℝ) + Real.sqrt 2) / D
  have hx_step : ∀ k, x k < x (k + 1) := fun k ↦ by
    dsimp [x]
    by_cases hev : Even k
    · have hnot : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      simp only [hev, hnot, ↓reduceIte]
      exact div_lt_div_of_pos_right (by push_cast; linarith) hD_pos
    · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
      simp only [hev, hev1, ↓reduceIte]
      exact div_lt_div_of_pos_right (by push_cast; linarith) hD_pos
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun k ↦ (hx_step k).le
  let u : ℕ → ℝ := fun k ↦ x (min k (2 * N))
  have hu_mono : Monotone u := fun i j hij ↦ hx_mono (min_le_min_right (2 * N) hij)
  have hu_mem : ∀ k, u k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have h0 : 0 < x 0 := by dsimp [x]; positivity
    have htop : x (2 * N) < 1 := by
      dsimp [x, D]; simp only [even_two_mul N, ↓reduceIte]
      rw [div_lt_one hD_pos]; push_cast; linarith
    exact ⟨h0.trans_le (hx_mono (Nat.zero_le _)), (hx_mono (min_le_right k (2 * N))).trans_lt htop⟩
  have hx_val : ∀ k, ratIndicator (x k) = if Even k then 1 else 0 := fun k ↦ by
    by_cases hev : Even k
    · dsimp [x, D]; simp only [hev, ↓reduceIte]
      rw [show ((k : ℝ) + 1) / (2 * (N : ℝ) + 4) =
        ((((k : ℚ) + 1) / (2 * (N : ℚ) + 4) : ℚ) : ℝ) by push_cast; rfl]
      exact ratIndicator_ratCast _
    · dsimp [x, D]; simp only [hev, ↓reduceIte]
      refine ratIndicator_of_notMem_range fun ⟨q, hq⟩ ↦ ?_
      refine irrational_sqrt_two ⟨q * (2 * (N : ℚ) + 4) - k, ?_⟩
      push_cast; linarith [(eq_div_iff hD_pos.ne').mp hq]
  have hsum : (∑ k ∈ Finset.range (2 * N), edist (ratIndicator (u (k + 1))) (ratIndicator (u k))) =
      (2 * N : ℝ≥0∞) := by
    calc
      (∑ k ∈ Finset.range (2 * N), edist (ratIndicator (u (k + 1))) (ratIndicator (u k)))
          = ∑ _k ∈ Finset.range (2 * N), (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < 2 * N := Finset.mem_range.mp hk
            dsimp [u]
            rw [min_eq_left (Nat.succ_le_of_lt hk_lt), min_eq_left hk_lt.le,
              hx_val (k + 1), hx_val k, edist_dist, Real.dist_eq]
            by_cases hev : Even k
            · simp [hev, Nat.even_add_one.not.mpr (not_not.mpr hev)]
            · simp [hev, Nat.even_add_one.mpr hev]
      _ = (2 * N : ℝ≥0∞) := by simp
  calc
    c < (N : ℝ≥0∞) := hN
    _ ≤ (2 * N : ℝ≥0∞) := by exact_mod_cast Nat.le_mul_of_pos_left N zero_lt_two
    _ = ∑ k ∈ Finset.range (2 * N), edist (ratIndicator (u (k + 1))) (ratIndicator (u k)) :=
      hsum.symm
    _ ≤ eVariationOn ratIndicator (Set.Ioo 0 1) := eVariationOn.sum_le hu_mono hu_mem

/-- The Dirichlet function `ratIndicator` does not have pointwise bounded variation on `(0, 1)`. -/
theorem not_boundedVariationOn_ratIndicator_Ioo :
    ¬ BoundedVariationOn ratIndicator (Set.Ioo 0 1) := by
  simp [BoundedVariationOn, eVariationOn_ratIndicator_Ioo]

end DirichletWitness

end
