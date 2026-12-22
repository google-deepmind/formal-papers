/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Filippov
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Filippov Essential Convexification, Piecewise-Continuous Switching, and Sliding Solutions

Filippov's measure-theoretic essential convexification operator and its autonomous differential
inclusion theory across codimension-one switching surfaces, extending
`PaperLib.Analysis.ODE.Filippov` and `PaperLib.Analysis.ODE.FilippovSignum`:

1. **Filippov essential convexification** (`ODE.filippovSet`): closedness, convexity, closed-convex
   upper bounds, $\mu$-a.e. invariance (`ODE.filippovSet_congr_ae`), local neighborhood invariance
   (`ODE.filippovSet_congr_nhds`), and Hahn–Banach two-ball segment localization.
2. **Continuity-point evaluation** (`ODE.mem_filippovSet_of_continuousAt`,
   `ODE.filippovSet_of_continuousAt`, `ODE.filippovSet_of_continuousOn_open`) under
   `[μ.IsOpenPosMeasure]`.
3. **Piecewise-continuous level-set switching** (`ODE.filippovSet_of_null_level`,
   `ODE.filippovSet_ite_lt_of_null_frontier`, `ODE.filippovSet_ite_le_of_null_frontier`,
   `ODE.filippovSet_ite_lt_clm`, `ODE.filippovSet_volume_prod3_snd_lt`).
4. **Filippov differential inclusion solutions** (`ODE.IsFilippovSolOn`, `ODE.IsFilippovSolFrom`):
   regularity, restriction, shifts, concatenation, and `ODE.isFilippovSolFrom_iff_forall_Icc`.
5. **Classical interior and sliding-mode bridges** (`ODE.isFilippovSolOn_of_hasDerivWithinAt_Ioo`,
   `ODE.hasDerivAt_of_isFilippovSolOn_open`,
   `ODE.ae_hasDerivAt_filippovSlidingVec_of_mem_hyperplane`,
   `ODE.hasDerivAt_filippovSlidingVec_of_mem_hyperplane`) and `[Nontrivial]` `ℝ × ℝ × ℝ` witnesses.

## Main declarations

* `ODE.filippovSet`, `ODE.mem_filippovSet_iff`, `ODE.isClosed_filippovSet`,
  `ODE.convex_filippovSet`, `ODE.filippovSet_subset_of_isClosed_convex`,
  `ODE.filippovSet_congr_ae`, `ODE.filippovSet_congr_nhds`,
  `ODE.filippovSet_subset_segment_of_closedBall`.
* `ODE.mem_filippovSet_of_isOpen_closure_tendsto`, `ODE.mem_filippovSet_of_continuousAt`,
  `ODE.filippovSet_of_continuousAt`, `ODE.filippovSet_of_continuousOn_open`.
* `ODE.filippovSet_of_null_level`, `ODE.filippovSet_ite_lt_of_null_frontier`,
  `ODE.filippovSet_ite_le_of_null_frontier`, `ODE.filippovSet_ite_lt_clm`,
  `ODE.filippovSet_ite_le_clm`, `ODE.filippovSet_volume_prod3_snd_lt`,
  `ODE.filippovSet_volume_prod3_snd_le`.
* `ODE.IsFilippovSolOn`, `ODE.IsFilippovSolFrom`, `ODE.IsFilippovSolOn.isAbsolutelyContinuousOn`,
  `ODE.IsFilippovSolOn.continuousOn`, `ODE.IsFilippovSolOn.ae_hasDerivAt_mem`,
  `ODE.IsFilippovSolOn.mono_interval`, `ODE.IsFilippovSolOn.shift`,
  `ODE.IsFilippovSolOn.concat`, `ODE.IsFilippovSolOn.concat_from`,
  `ODE.IsFilippovSolFrom.shift`, `ODE.IsFilippovSolFrom.concat`,
  `ODE.isFilippovSolFrom_iff_forall_Icc`.
* `ODE.isFilippovSolOn_of_hasDerivWithinAt_Ioo`, `ODE.isFilippovSolOn_of_hasDerivAt_Ioo_open`,
  `ODE.hasDerivAt_of_isFilippovSolOn_open`,
  `ODE.ae_hasDerivAt_filippovSlidingVec_of_mem_hyperplane`,
  `ODE.ae_hasDerivAt_filippovSlidingVec_uIoc_of_mem_hyperplane`,
  `ODE.ae_hasDerivAt_filippovSlidingVec_Icc_of_mem_hyperplane`,
  `ODE.hasDerivAt_filippovSlidingVec_of_mem_hyperplane`.
* `ODE.filippovSet_prod3_witnesses`, `ODE.isFilippovSol_prod3_witnesses`.

## References

* Martina Alutto, Giacomo Como, Fabio Fagnani, *On SIR epidemic models with feedback-controlled
  interactions and network effects*, arXiv:2105.01538 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

/-! ### 1. Filippov Essential Convexification and Structural Invariance -/

section EssentialConvexification

variable {X E' : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Filippov's essential convexification** $K_\mu[F](x)$ of `F : X → E'` at `x : X` with respect
to `μ : Measure X`: the intersection over all `δ > 0` and `μ`-null sets `N` of the closed convex
hull of `F '' (Metric.ball x δ \ N)`. -/
def filippovSet (μ : Measure X) (F : X → E') (x : X) : Set E' :=
  ⋂ δ > (0 : ℝ), ⋂ (N : Set X) (_ : μ N = 0),
    closure (convexHull ℝ (F '' (Metric.ball x δ \ N)))

theorem filippovSet_def (μ : Measure X) (F : X → E') (x : X) :
    filippovSet μ F x =
      ⋂ δ > (0 : ℝ), ⋂ (N : Set X) (_ : μ N = 0),
        closure (convexHull ℝ (F '' (Metric.ball x δ \ N))) := rfl

@[simp, grind =]
theorem mem_filippovSet_iff {μ : Measure X} {F : X → E'} {x : X} {v : E'} :
    v ∈ filippovSet μ F x ↔
      ∀ δ > (0 : ℝ), ∀ N : Set X, μ N = 0 →
        v ∈ closure (convexHull ℝ (F '' (Metric.ball x δ \ N))) := by
  simp [filippovSet_def]

/-- Every Filippov essential convexification set `ODE.filippovSet μ F x` is closed in `E'`. -/
theorem isClosed_filippovSet (μ : Measure X) (F : X → E') (x : X) :
    IsClosed (filippovSet μ F x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Every Filippov essential convexification set `ODE.filippovSet μ F x` is convex over `ℝ`. -/
theorem convex_filippovSet (μ : Measure X) (F : X → E') (x : X) :
    Convex ℝ (filippovSet μ F x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_iInter fun _ ↦ convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure

/-- If `C ⊆ E'` is closed and convex and `F` maps `Metric.ball x δ \ N` into `C` for some `δ > 0`
and `μ`-null set `N`, then `ODE.filippovSet μ F x ⊆ C`. -/
theorem filippovSet_subset_of_isClosed_convex {μ : Measure X} {F : X → E'} {x : X} {C : Set E'}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {δ : ℝ} (hδ : 0 < δ) {N : Set X}
    (hN : μ N = 0) (hsub : ∀ z ∈ Metric.ball x δ \ N, F z ∈ C) :
    filippovSet μ F x ⊆ C := fun _ hw ↦
  hC_closed.closure_subset_iff.mpr (hC_conv.convexHull_subset_iff.mpr (image_subset_iff.mpr hsub))
    (mem_filippovSet_iff.mp hw δ hδ N hN)

private lemma filippovSet_subset_of_ae_eq {μ : Measure X} {F₁ F₂ : X → E'}
    (h : F₁ =ᵐ[μ] F₂) (x : X) : filippovSet μ F₁ x ⊆ filippovSet μ F₂ x := by
  intro w hw
  rw [mem_filippovSet_iff] at hw ⊢
  intro δ hδ N hN
  refine closure_mono (convexHull_mono ?_) (hw δ hδ _ (measure_union_null hN h))
  rintro _ ⟨z, ⟨hz_ball, hz_not⟩, rfl⟩
  have heq : F₁ z = F₂ z := not_not.mp fun hne ↦ hz_not (Or.inr hne)
  exact heq ▸ ⟨z, ⟨hz_ball, fun hzN ↦ hz_not (Or.inl hzN)⟩, rfl⟩

/-- **Modification invariance $\mu$-almost everywhere**: `F₁ =ᵐ[μ] F₂` implies
`ODE.filippovSet μ F₁ x = ODE.filippovSet μ F₂ x`. -/
theorem filippovSet_congr_ae {μ : Measure X} {F₁ F₂ : X → E'} {x : X} (h : F₁ =ᵐ[μ] F₂) :
    filippovSet μ F₁ x = filippovSet μ F₂ x :=
  Subset.antisymm (filippovSet_subset_of_ae_eq h x) (filippovSet_subset_of_ae_eq h.symm x)

private lemma filippovSet_subset_of_eventuallyEq_nhds (μ : Measure X) {F₁ F₂ : X → E'} {x : X}
    (h : F₁ =ᶠ[𝓝 x] F₂) : filippovSet μ F₁ x ⊆ filippovSet μ F₂ x := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp h
  intro w hw; rw [mem_filippovSet_iff] at hw ⊢; intro δ hδ N hN
  refine closure_mono (convexHull_mono ?_) (hw (min δ δ₀) (lt_min hδ hδ₀) N hN)
  rintro _ ⟨z, ⟨hz_min, hzN⟩, rfl⟩
  have hz_δ : z ∈ Metric.ball x δ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz_min).trans_le (min_le_left _ _))
  have hz_δ₀ : z ∈ Metric.ball x δ₀ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz_min).trans_le (min_le_right _ _))
  exact (hball hz_δ₀ : F₁ z = F₂ z) ▸ ⟨z, ⟨hz_δ, hzN⟩, rfl⟩

/-- **Local neighborhood invariance**: `F₁ =ᶠ[𝓝 x] F₂` implies
`ODE.filippovSet μ F₁ x = ODE.filippovSet μ F₂ x`. -/
theorem filippovSet_congr_nhds {μ : Measure X} {F₁ F₂ : X → E'} {x : X} (h : F₁ =ᶠ[𝓝 x] F₂) :
    filippovSet μ F₁ x = filippovSet μ F₂ x :=
  Subset.antisymm (filippovSet_subset_of_eventuallyEq_nhds μ h)
    (filippovSet_subset_of_eventuallyEq_nhds μ h.symm)

private lemma isClosed_segment_normed (u v : E') : IsClosed (segment ℝ u v) := by
  rw [segment_eq_image ℝ u v]
  exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))).isClosed

/-- **Two-ball segment localization**: if for every `ε > 0` there exist `δ > 0` and a `μ`-null set
`N` such that `F` maps `Metric.ball x δ \ N` into `closedBall u ε ∪ closedBall v ε`, then
`ODE.filippovSet μ F x ⊆ segment ℝ u v`. -/
theorem filippovSet_subset_segment_of_closedBall {μ : Measure X} {F : X → E'} {x : X} {u v : E'}
    (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : Set X, μ N = 0 ∧
      ∀ z ∈ Metric.ball x δ \ N, F z ∈ Metric.closedBall u ε ∪ Metric.closedBall v ε) :
    filippovSet μ F x ⊆ segment ℝ u v := by
  intro w hw
  by_contra hw_not
  obtain ⟨f, α, hseg_lt, hα_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_segment u v) (isClosed_segment_normed u v) hw_not
  obtain ⟨ε₁, hε₁, hu_ball⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (α - f u)
    (sub_pos.mpr (by simpa using hseg_lt u (left_mem_segment ℝ u v)))
  obtain ⟨ε₂, hε₂, hv_ball⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (α - f v)
    (sub_pos.mpr (by simpa using hseg_lt v (right_mem_segment ℝ u v)))
  obtain ⟨δ, hδ, N, hN, hF_balls⟩ :=
    h (min (ε₁ / 2) (ε₂ / 2)) (lt_min (half_pos hε₁) (half_pos hε₂))
  have hsub_H : ∀ z ∈ Metric.ball x δ \ N, F z ∈ {y : E' | f y ≤ α} := fun z hz ↦ by
    rcases hF_balls z hz with hzu | hzv
    · have hdist := hu_ball
        ((Metric.mem_closedBall.mp hzu).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁)))
      rw [Real.dist_eq] at hdist; change f (F z) ≤ α; linarith [(abs_lt.mp hdist).2]
    · have hdist := hv_ball
        ((Metric.mem_closedBall.mp hzv).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₂)))
      rw [Real.dist_eq] at hdist; change f (F z) ≤ α; linarith [(abs_lt.mp hdist).2]
  have hwH : f w ≤ α := filippovSet_subset_of_isClosed_convex
    (isClosed_le f.continuous continuous_const) ((convex_Iic α).linear_preimage f.toLinearMap)
    hδ hN hsub_H hw
  linarith [show α < f w by simpa using hα_lt]

end EssentialConvexification

/-! ### 2. Continuity-Point Evaluation and Piecewise-Continuous Level-Set Switching -/

section ContinuityAndSwitching

variable {X E' : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Open-cluster-point inclusion**: under `[μ.IsOpenPosMeasure]`, if `S ⊆ X` is open,
`x ∈ closure S`, and `F` tends to `v` along `𝓝[S] x`, then `v ∈ ODE.filippovSet μ F x`. -/
theorem mem_filippovSet_of_isOpen_closure_tendsto {μ : Measure X} [μ.IsOpenPosMeasure]
    {F : X → E'} {S : Set X} {x : X} {v : E'} (hS : IsOpen S) (hx : x ∈ closure S)
    (htend : Tendsto F (𝓝[S] x) (𝓝 v)) : v ∈ filippovSet μ F x := by
  rw [mem_filippovSet_iff]
  intro δ hδ N hN
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds v hε))
  let V : Set X := Metric.ball x (min δ η) ∩ S
  have hV_ne : V.Nonempty := mem_closure_iff.mp hx _ Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min hδ hη))
  have hVN_ne : (V \ N).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
    (Metric.isOpen_ball.inter hS).measure_ne_zero μ hV_ne
      (measure_mono_null (sdiff_eq_empty.mp hemp) hN)
  obtain ⟨z, ⟨hz_ball, hzS⟩, hzN⟩ := hVN_ne
  exact ⟨F z, subset_convexHull ℝ _ ⟨z,
      ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)), hzN⟩, rfl⟩,
    dist_comm v (F z) ▸ hsub
      ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hz_ball).trans_le (min_le_right _ _)), hzS⟩⟩

/-- Under `[μ.IsOpenPosMeasure]`, `ContinuousAt F x` implies `F x ∈ ODE.filippovSet μ F x`. -/
theorem mem_filippovSet_of_continuousAt {μ : Measure X} [μ.IsOpenPosMeasure] {F : X → E'} {x : X}
    (hF : ContinuousAt F x) : F x ∈ filippovSet μ F x :=
  mem_filippovSet_of_isOpen_closure_tendsto isOpen_univ (by simp)
    (hF.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Continuity-point evaluation**: under `[μ.IsOpenPosMeasure]`, if `F` is continuous at `x`,
then `ODE.filippovSet μ F x = {F x}`. -/
theorem filippovSet_of_continuousAt {μ : Measure X} [μ.IsOpenPosMeasure] {F : X → E'} {x : X}
    (hF : ContinuousAt F x) : filippovSet μ F x = {F x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filippovSet_of_continuousAt hF))
  rw [← segment_same ℝ (F x)]
  refine filippovSet_subset_segment_of_closedBall fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hF ε hε
  exact ⟨δ, hδ, ∅, measure_empty, fun z ⟨hz, _⟩ ↦
    Or.inl (Metric.mem_closedBall.mpr (hball (Metric.mem_ball.mp hz)).le)⟩

/-- **Open continuity-domain evaluation**: under `[μ.IsOpenPosMeasure]`, if `U` is open, `x ∈ U`,
and `ContinuousOn F U`, then `ODE.filippovSet μ F x = {F x}`. -/
theorem filippovSet_of_continuousOn_open {μ : Measure X} [μ.IsOpenPosMeasure] {F : X → E'}
    {U : Set X} {x : X} (hU : IsOpen U) (hx : x ∈ U) (hF : ContinuousOn F U) :
    filippovSet μ F x = {F x} :=
  filippovSet_of_continuousAt (hF.continuousAt (hU.mem_nhds hx))

/-- **Master piecewise-continuous level-set convexification**: let `g : X → ℝ` be continuous with
`μ {z | g z = c} = 0` and every `z` on `{g = c}` lying in the closures of `{g < c}` and `{c < g}`.
If `F₁, F₂` are continuous at `x` and `F` agrees with `F₁` on `{g < c}` and with `F₂` on `{c < g}`,
then `ODE.filippovSet μ F x` equals `{F₁ x}` when `g x < c`, `{F₂ x}` when `c < g x`, and
`segment ℝ (F₁ x) (F₂ x)` when `g x = c`. -/
theorem filippovSet_of_null_level {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ} {c : ℝ}
    (hg : Continuous g) (hnull : μ {z : X | g z = c} = 0)
    (hfront : ∀ z : X, g z = c → z ∈ closure {w : X | g w < c} ∧ z ∈ closure {w : X | c < g w})
    {F F₁ F₂ : X → E'} {x : X} (hF₁ : ContinuousAt F₁ x) (hF₂ : ContinuousAt F₂ x)
    (h_lt : ∀ z : X, g z < c → F z = F₁ z) (h_gt : ∀ z : X, c < g z → F z = F₂ z) :
    (g x < c → filippovSet μ F x = {F₁ x}) ∧
      (c < g x → filippovSet μ F x = {F₂ x}) ∧
      (g x = c → filippovSet μ F x = segment ℝ (F₁ x) (F₂ x)) := by
  have hopen_lt : IsOpen {w : X | g w < c} := isOpen_lt hg continuous_const
  have hopen_gt : IsOpen {w : X | c < g w} := isOpen_lt continuous_const hg
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ ?_⟩
  · rw [filippovSet_congr_nhds (Filter.eventually_of_mem (hopen_lt.mem_nhds hlt) fun z ↦ h_lt z),
      filippovSet_of_continuousAt hF₁]
  · rw [filippovSet_congr_nhds (Filter.eventually_of_mem (hopen_gt.mem_nhds hgt) fun z ↦ h_gt z),
      filippovSet_of_continuousAt hF₂]
  · obtain ⟨hx_cl₁, hx_cl₂⟩ := hfront x heq
    have hmem₁ : F₁ x ∈ filippovSet μ F x :=
      mem_filippovSet_of_isOpen_closure_tendsto hopen_lt hx_cl₁
        ((hF₁.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (h_lt z hz).symm))
    have hmem₂ : F₂ x ∈ filippovSet μ F x :=
      mem_filippovSet_of_isOpen_closure_tendsto hopen_gt hx_cl₂
        ((hF₂.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (h_gt z hz).symm))
    refine Subset.antisymm ?_ ((convex_filippovSet μ F x).segment_subset hmem₁ hmem₂)
    refine filippovSet_subset_segment_of_closedBall fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hF₁ ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hF₂ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, {z : X | g z = c}, hnull, fun z ⟨hz_ball, hz_ne⟩ ↦ ?_⟩
    rcases lt_trichotomy (g z) c with hgz | hgz | hgz
    · exact Or.inl (h_lt z hgz ▸ Metric.mem_closedBall.mpr
        (hb₁ ((Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _))).le)
    · exact False.elim (hz_ne hgz)
    · exact Or.inr (h_gt z hgz ▸ Metric.mem_closedBall.mpr
        (hb₂ ((Metric.mem_ball.mp hz_ball).trans_le (min_le_right _ _))).le)

/-- **Piecewise-continuous `< c` level-set convexification**: under `[μ.IsOpenPosMeasure]`, for a
continuous switching function `g` with `μ {z | g z = c} = 0` and two-sided closure along `{g = c}`,
`ODE.filippovSet` of `fun z ↦ if g z < c then F₁ z else F₂ z` is `{F₁ x}` on `{g < c}`, `{F₂ x}` on
`{c < g}`, and `segment ℝ (F₁ x) (F₂ x)` on `{g = c}`. -/
theorem filippovSet_ite_lt_of_null_frontier {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ}
    {c : ℝ} (hg : Continuous g) (hnull : μ {z : X | g z = c} = 0)
    (hfront : ∀ z : X, g z = c → z ∈ closure {w : X | g w < c} ∧ z ∈ closure {w : X | c < g w})
    {F₁ F₂ : X → E'} {x : X} (hF₁ : ContinuousAt F₁ x) (hF₂ : ContinuousAt F₂ x) :
    (g x < c → filippovSet μ (fun z ↦ if g z < c then F₁ z else F₂ z) x = {F₁ x}) ∧
      (c < g x → filippovSet μ (fun z ↦ if g z < c then F₁ z else F₂ z) x = {F₂ x}) ∧
      (g x = c →
        filippovSet μ (fun z ↦ if g z < c then F₁ z else F₂ z) x = segment ℝ (F₁ x) (F₂ x)) :=
  filippovSet_of_null_level hg hnull hfront hF₁ hF₂
    (fun _ hz ↦ ite_eq_left hz) (fun _ hz ↦ ite_eq_right (not_lt.mpr hz.le))

/-- **Piecewise-continuous `≤ c` level-set convexification**: changing `< c` to `≤ c` on the null
switching surface `{z | g z = c}` leaves `ODE.filippovSet` unchanged in all three regimes. -/
theorem filippovSet_ite_le_of_null_frontier {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ}
    {c : ℝ} (hg : Continuous g) (hnull : μ {z : X | g z = c} = 0)
    (hfront : ∀ z : X, g z = c → z ∈ closure {w : X | g w < c} ∧ z ∈ closure {w : X | c < g w})
    {F₁ F₂ : X → E'} {x : X} (hF₁ : ContinuousAt F₁ x) (hF₂ : ContinuousAt F₂ x) :
    (g x < c → filippovSet μ (fun z ↦ if g z ≤ c then F₁ z else F₂ z) x = {F₁ x}) ∧
      (c < g x → filippovSet μ (fun z ↦ if g z ≤ c then F₁ z else F₂ z) x = {F₂ x}) ∧
      (g x = c →
        filippovSet μ (fun z ↦ if g z ≤ c then F₁ z else F₂ z) x = segment ℝ (F₁ x) (F₂ x)) :=
  filippovSet_of_null_level hg hnull hfront hF₁ hF₂
    (fun _ hz ↦ ite_eq_left hz.le) (fun _ hz ↦ ite_eq_right (not_le.mpr hz))

end ContinuityAndSwitching

/-! ### 3. Continuous Linear Hyperplane and 3D Coordinate Specializations -/

section HyperplaneSpecializations

private lemma mem_closure_lt_of_clm_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {c : ℝ} {z : E} (hz : ν z = c) :
    z ∈ closure {w : E | ν w < c} := by
  have hex : ∃ v : E, ν v ≠ 0 := by
    by_contra h; push Not at h; exact hν (ContinuousLinearMap.ext fun v ↦ h v)
  obtain ⟨v₀, hv₀⟩ := hex
  let u : E := (ν v₀)⁻¹ • v₀
  have hνu : ν u = 1 := by simp [u, map_smul, smul_eq_mul, inv_mul_cancel₀ hv₀]
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := ε / (2 * (‖u‖ + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  refine ⟨z - t • u, ?_, ?_⟩
  · change ν (z - t • u) < c
    rw [map_sub, map_smul, hz, hνu, smul_eq_mul, mul_one]; linarith
  · rw [dist_eq_norm, show z - (z - t • u) = t • u by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    have hle : t * ‖u‖ ≤ t * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    have heq : t * (‖u‖ + 1) = ε / 2 := by
      dsimp [t]; field_simp [show ‖u‖ + 1 ≠ 0 by positivity]
    linarith

private lemma mem_closure_lt_and_gt_of_clm_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {c : ℝ} {z : E} (hz : ν z = c) :
    z ∈ closure {w : E | ν w < c} ∧ z ∈ closure {w : E | c < ν w} := by
  refine ⟨mem_closure_lt_of_clm_ne_zero hν hz, ?_⟩
  have hcl := mem_closure_lt_of_clm_ne_zero (neg_ne_zero.mpr hν) (show (-ν) z = -c by simp [hz])
  have heq : {w : E | (-ν) w < -c} = {w : E | c < ν w} := by ext w; simp [neg_lt_neg_iff]
  rwa [heq] at hcl

private lemma addHaar_clm_level_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) (c : ℝ) :
    μ {z : E | ν z = c} = 0 := by
  have hex : ∃ v : E, ν v ≠ 0 := by
    by_contra h; push Not at h; exact hν (ContinuousLinearMap.ext fun v ↦ h v)
  obtain ⟨v₀, hv₀⟩ := hex
  let z₀ : E := (c / ν v₀) • v₀
  have hνz₀ : ν z₀ = c := by simp [z₀, map_smul, smul_eq_mul, div_mul_cancel₀ c hv₀]
  have hker_ne : LinearMap.ker ν.toLinearMap ≠ ⊤ := fun htop ↦
    hv₀ (htop ▸ Submodule.mem_top : v₀ ∈ LinearMap.ker ν.toLinearMap)
  have heq : {z : E | ν z = c} = (fun z : E ↦ z + (-z₀)) ⁻¹'
      (LinearMap.ker ν.toLinearMap : Set E) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_add, map_neg, hνz₀]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule μ (LinearMap.ker ν.toLinearMap) hker_ne

/-- **Continuous-linear hyperplane `< c` specialization**: on a finite-dimensional real normed
space `E` with an additive Haar measure `μ`, for nonzero `ν : E →L[ℝ] ℝ` and `c : ℝ`,
`ODE.filippovSet μ (fun z ↦ if ν z < c then F₁ z else F₂ z) x` equals `{F₁ x}` on `{ν < c}`,
`{F₂ x}` on `{c < ν}`, and `segment ℝ (F₁ x) (F₂ x)` on `{ν = c}`. -/
theorem filippovSet_ite_lt_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ν : E →L[ℝ] ℝ}
    (hν : ν ≠ 0) (c : ℝ) {F₁ F₂ : E → E'} {x : E} (hF₁ : ContinuousAt F₁ x)
    (hF₂ : ContinuousAt F₂ x) :
    (ν x < c → filippovSet μ (fun z ↦ if ν z < c then F₁ z else F₂ z) x = {F₁ x}) ∧
      (c < ν x → filippovSet μ (fun z ↦ if ν z < c then F₁ z else F₂ z) x = {F₂ x}) ∧
      (ν x = c →
        filippovSet μ (fun z ↦ if ν z < c then F₁ z else F₂ z) x = segment ℝ (F₁ x) (F₂ x)) :=
  filippovSet_ite_lt_of_null_frontier ν.continuous (addHaar_clm_level_eq_zero μ hν c)
    (fun _ hz ↦ mem_closure_lt_and_gt_of_clm_ne_zero hν hz) hF₁ hF₂

/-- **Continuous-linear hyperplane `≤ c` specialization** under additive Haar measure `μ`. -/
theorem filippovSet_ite_le_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ν : E →L[ℝ] ℝ}
    (hν : ν ≠ 0) (c : ℝ) {F₁ F₂ : E → E'} {x : E} (hF₁ : ContinuousAt F₁ x)
    (hF₂ : ContinuousAt F₂ x) :
    (ν x < c → filippovSet μ (fun z ↦ if ν z ≤ c then F₁ z else F₂ z) x = {F₁ x}) ∧
      (c < ν x → filippovSet μ (fun z ↦ if ν z ≤ c then F₁ z else F₂ z) x = {F₂ x}) ∧
      (ν x = c →
        filippovSet μ (fun z ↦ if ν z ≤ c then F₁ z else F₂ z) x = segment ℝ (F₁ x) (F₂ x)) :=
  filippovSet_ite_le_of_null_frontier ν.continuous (addHaar_clm_level_eq_zero μ hν c)
    (fun _ hz ↦ mem_closure_lt_and_gt_of_clm_ne_zero hν hz) hF₁ hF₂

private lemma volume_prod3_snd_eq_zero (k : ℝ) : volume {q : ℝ × ℝ × ℝ | q.2.1 = k} = 0 := by
  have heq : {q : ℝ × ℝ × ℝ | q.2.1 = k} =
      (univ : Set ℝ) ×ˢ (({k} : Set ℝ) ×ˢ (univ : Set ℝ)) := by ext ⟨_, _, _⟩; simp
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, zero_mul, mul_zero]

private lemma prod3_snd_clm_ne_zero :
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) ≠ 0 := fun h ↦ by
  have h1 := ContinuousLinearMap.ext_iff.mp h (0, 1, 0); norm_num at h1

/-- **3D coordinate hyperplane `< k` specialization** on `ℝ × ℝ × ℝ` with Lebesgue `volume`. -/
theorem filippovSet_volume_prod3_snd_lt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (k : ℝ) {F₁ F₂ : ℝ × ℝ × ℝ → E'} {p : ℝ × ℝ × ℝ} (hF₁ : ContinuousAt F₁ p)
    (hF₂ : ContinuousAt F₂ p) :
    (p.2.1 < k →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 < k then F₁ q else F₂ q) p = {F₁ p}) ∧
      (k < p.2.1 →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 < k then F₁ q else F₂ q) p = {F₂ p}) ∧
      (p.2.1 = k →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 < k then F₁ q else F₂ q) p =
          segment ℝ (F₁ p) (F₂ p)) :=
  filippovSet_ite_lt_of_null_frontier (continuous_fst.comp continuous_snd)
    (volume_prod3_snd_eq_zero k)
    (fun _ hz ↦ mem_closure_lt_and_gt_of_clm_ne_zero prod3_snd_clm_ne_zero hz) hF₁ hF₂

/-- **3D coordinate hyperplane `≤ k` specialization** on `ℝ × ℝ × ℝ` with Lebesgue `volume`. -/
theorem filippovSet_volume_prod3_snd_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (k : ℝ) {F₁ F₂ : ℝ × ℝ × ℝ → E'} {p : ℝ × ℝ × ℝ} (hF₁ : ContinuousAt F₁ p)
    (hF₂ : ContinuousAt F₂ p) :
    (p.2.1 < k →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 ≤ k then F₁ q else F₂ q) p = {F₁ p}) ∧
      (k < p.2.1 →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 ≤ k then F₁ q else F₂ q) p = {F₂ p}) ∧
      (p.2.1 = k →
        filippovSet volume (fun q : ℝ × ℝ × ℝ ↦ if q.2.1 ≤ k then F₁ q else F₂ q) p =
          segment ℝ (F₁ p) (F₂ p)) :=
  filippovSet_ite_le_of_null_frontier (continuous_fst.comp continuous_snd)
    (volume_prod3_snd_eq_zero k)
    (fun _ hz ↦ mem_closure_lt_and_gt_of_clm_ne_zero prod3_snd_clm_ne_zero hz) hF₁ hF₂

end HyperplaneSpecializations

/-! ### 4. Filippov Differential Inclusion Solutions and Structural Calculus -/

section FilippovSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Finite-horizon **Filippov solution** of $\dot{\gamma}(t) = F(\gamma(t))$ on `[a, b]` with
respect to `μ : Measure E`: a Bochner-integral solution of $\dot{\gamma}(t) \in K_\mu[F](\gamma(t))$
on `[a, b]`. -/
def IsFilippovSolOn (μ : Measure E) (F : E → E) (a b : ℝ) (γ : ℝ → E) : Prop :=
  IsNonautDiffInclusionSolOn (fun _ x ↦ filippovSet μ F x) a b γ

theorem isFilippovSolOn_def (μ : Measure E) (F : E → E) (a b : ℝ) (γ : ℝ → E) :
    IsFilippovSolOn μ F a b γ =
      IsNonautDiffInclusionSolOn (fun _ x ↦ filippovSet μ F x) a b γ := rfl

@[simp, grind =]
theorem isFilippovSolOn_iff {μ : Measure E} {F : E → E} {a b : ℝ} {γ : ℝ → E} :
    IsFilippovSolOn μ F a b γ ↔
      ∃ v : ℝ → E, IntervalIntegrable v volume a b ∧
        (∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), v t ∈ filippovSet μ F (γ t) := Iff.rfl

/-- Forward global **Filippov solution** of $\dot{\gamma}(t) = F(\gamma(t))$ on `[t₀, ∞)` with
respect to `μ : Measure E`. -/
def IsFilippovSolFrom (μ : Measure E) (F : E → E) (t₀ : ℝ) (γ : ℝ → E) : Prop :=
  IsNonautDiffInclusionSolFrom (fun _ x ↦ filippovSet μ F x) t₀ γ

theorem isFilippovSolFrom_def (μ : Measure E) (F : E → E) (t₀ : ℝ) (γ : ℝ → E) :
    IsFilippovSolFrom μ F t₀ γ =
      IsNonautDiffInclusionSolFrom (fun _ x ↦ filippovSet μ F x) t₀ γ := rfl

@[simp, grind =]
theorem isFilippovSolFrom_iff {μ : Measure E} {F : E → E} {t₀ : ℝ} {γ : ℝ → E} :
    IsFilippovSolFrom μ F t₀ γ ↔
      ContinuousOn γ (Set.Ici t₀) ∧
        ∀ T > t₀, ∃ v : ℝ → E, IntervalIntegrable v volume t₀ T ∧
          (∀ t ∈ Set.Icc t₀ T, γ t = γ t₀ + ∫ s in t₀..t, v s) ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), v t ∈ filippovSet μ F (γ t) := Iff.rfl

/-- Every finite-horizon Filippov solution on `[a, b]` is Bochner-AC on `[a, b]`. -/
theorem IsFilippovSolOn.isAbsolutelyContinuousOn {μ : Measure E} {F : E → E} {a b : ℝ} {γ : ℝ → E}
    (hγ : IsFilippovSolOn μ F a b γ) : IsAbsolutelyContinuousOn γ a b :=
  IsNonautDiffInclusionSolOn.isAbsolutelyContinuousOn hγ

/-- Every forward global Filippov solution from `t₀` is Bochner-AC on `[t₀, T]` (`T ≥ t₀`). -/
theorem IsFilippovSolFrom.isAbsolutelyContinuousOn {μ : Measure E} {F : E → E} {t₀ T : ℝ}
    {γ : ℝ → E} (hγ : IsFilippovSolFrom μ F t₀ γ) (hT : t₀ ≤ T) :
    IsAbsolutelyContinuousOn γ t₀ T :=
  IsNonautDiffInclusionSolFrom.isAbsolutelyContinuousOn hγ hT

/-- Every finite-horizon Filippov solution on `[a, b]` (`a ≤ b`) is continuous on `Set.Icc a b`. -/
theorem IsFilippovSolOn.continuousOn {μ : Measure E} {F : E → E} {a b : ℝ} {γ : ℝ → E}
    (hab : a ≤ b) (hγ : IsFilippovSolOn μ F a b γ) : ContinuousOn γ (Set.Icc a b) :=
  hγ.isAbsolutelyContinuousOn.continuousOn hab

/-- Every forward global Filippov solution from `t₀` is continuous on `Set.Ici t₀`. -/
theorem IsFilippovSolFrom.continuousOn {μ : Measure E} {F : E → E} {t₀ : ℝ} {γ : ℝ → E}
    (hγ : IsFilippovSolFrom μ F t₀ γ) : ContinuousOn γ (Set.Ici t₀) := hγ.1

/-- In a complete space, any Filippov solution on `[a, b]` (`a ≤ b`) is a.e. differentiable on
`Set.Icc a b` with `deriv γ t ∈ ODE.filippovSet μ F (γ t)`. -/
theorem IsFilippovSolOn.ae_hasDerivAt_mem [CompleteSpace E] {μ : Measure E} {F : E → E} {a b : ℝ}
    {γ : ℝ → E} (hab : a ≤ b) (hγ : IsFilippovSolOn μ F a b γ) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ filippovSet μ F (γ t) :=
  IsNonautDiffInclusionSolOn.ae_hasDerivAt_mem hab hγ

/-- In a complete space, any global Filippov solution from `t₀` is a.e. differentiable on
`Set.Icc t₀ T` (`t₀ ≤ T`) with `deriv γ t ∈ ODE.filippovSet μ F (γ t)`. -/
theorem IsFilippovSolFrom.ae_hasDerivAt_mem [CompleteSpace E] {μ : Measure E} {F : E → E}
    {t₀ T : ℝ} {γ : ℝ → E} (hγ : IsFilippovSolFrom μ F t₀ γ) (hT : t₀ ≤ T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ filippovSet μ F (γ t) :=
  IsNonautDiffInclusionSolFrom.ae_hasDerivAt_mem hγ hT

/-- Restricting a Filippov solution from `[a, b]` to `[a', b']` (`a ≤ a' ≤ b' ≤ b`). -/
theorem IsFilippovSolOn.mono_interval {μ : Measure E} {F : E → E} {a b a' b' : ℝ} {γ : ℝ → E}
    (hγ : IsFilippovSolOn μ F a b γ) (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsFilippovSolOn μ F a' b' γ :=
  IsNonautDiffInclusionSolOn.mono hγ ha hab' hb

/-- Autonomous time-shift invariance for finite-horizon Filippov solutions. -/
theorem IsFilippovSolOn.shift {μ : Measure E} {F : E → E} {a b s : ℝ} {γ : ℝ → E}
    (hγ : IsFilippovSolOn μ F (a + s) (b + s) γ) : IsFilippovSolOn μ F a b (fun t ↦ γ (t + s)) :=
  IsNonautDiffInclusionSolOn.shift hγ

/-- Autonomous time-shift invariance for forward global Filippov solutions from `t₀` by `s ≥ 0`. -/
theorem IsFilippovSolFrom.shift {μ : Measure E} {F : E → E} {t₀ s : ℝ} {γ : ℝ → E}
    (hγ : IsFilippovSolFrom μ F t₀ γ) (hs : 0 ≤ s) :
    IsFilippovSolFrom μ F t₀ (fun t ↦ γ (t + s)) :=
  IsNonautDiffInclusionSolFrom.shift hγ hs

/-- Concatenation of two Filippov solutions on `[a, c]` and `[c, b]` matching at `c`. -/
theorem IsFilippovSolOn.concat {μ : Measure E} {F : E → E} {a c b : ℝ} {γ₁ γ₂ : ℝ → E}
    (hac : a ≤ c) (hcb : c ≤ b) (h₁ : IsFilippovSolOn μ F a c γ₁)
    (h₂ : IsFilippovSolOn μ F c b γ₂) (hmatch : γ₂ c = γ₁ c) :
    IsFilippovSolOn μ F a b (fun t ↦ if t ≤ c then γ₁ t else γ₂ t) :=
  IsNonautDiffInclusionSolOn.concat hac hcb h₁ h₂ hmatch

/-- Concatenation of two forward global Filippov solutions `γ₁` from `t₀` and `γ₂` from `s ≥ t₀`
matching at `s`. -/
theorem IsFilippovSolFrom.concat {μ : Measure E} {F : E → E} {t₀ s : ℝ} {γ₁ γ₂ : ℝ → E}
    (hs : t₀ ≤ s) (h₁ : IsFilippovSolFrom μ F t₀ γ₁) (h₂ : IsFilippovSolFrom μ F s γ₂)
    (hmatch : γ₂ s = γ₁ s) :
    IsFilippovSolFrom μ F t₀ (fun t ↦ if t ≤ s then γ₁ t else γ₂ t) :=
  IsNonautDiffInclusionSolFrom.concat hs h₁ h₂ hmatch

/-- Concatenation of a finite-horizon Filippov solution `γ₁` on `[t₀, s]` (`t₀ ≤ s`) with a forward
global Filippov solution `γ₂` from `s` matching at `s`. -/
theorem IsFilippovSolOn.concat_from {μ : Measure E} {F : E → E} {t₀ s : ℝ} {γ₁ γ₂ : ℝ → E}
    (hs : t₀ ≤ s) (h₁ : IsFilippovSolOn μ F t₀ s γ₁) (h₂ : IsFilippovSolFrom μ F s γ₂)
    (hmatch : γ₂ s = γ₁ s) :
    IsFilippovSolFrom μ F t₀ (fun t ↦ if t ≤ s then γ₁ t else γ₂ t) := by
  set γ : ℝ → E := fun t ↦ if t ≤ s then γ₁ t else γ₂ t
  have hγ_le : ∀ t ≤ s, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hγ_ge : ∀ t ≥ s, γ t = γ₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hmatch]
    · exact ite_eq_right (not_le_of_gt hlt)
  have hcont : ContinuousOn γ (Set.Ici t₀) := by
    have hunion : Set.Ici t₀ = Set.Icc t₀ s ∪ Set.Ici s := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t s).imp (fun h ↦ ⟨ht, h⟩) id, fun h ↦ h.elim And.left hs.trans⟩
    rw [hunion]
    exact ContinuousOn.union_of_isClosed ((h₁.continuousOn hs).congr fun t ht ↦ hγ_le t ht.2)
      (h₂.continuousOn.congr fun t ht ↦ hγ_ge t ht) isClosed_Icc isClosed_Ici
  rw [isFilippovSolFrom_def, isNonautDiffInclusionSolFrom_iff]
  refine ⟨hcont, fun T hT ↦ ?_⟩
  rcases le_or_gt T s with hTs | hsT
  · obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.mono_interval le_rfl hT.le hTs
    refine ⟨v₁, hv₁, fun t ht ↦ ?_, ?_⟩
    · rw [hγ_le t (ht.2.trans hTs), hγ_le t₀ hs]; exact hrep₁ t ht
    · filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rwa [hγ_le t (htmem.2.trans hTs)]
  · exact h₁.concat hs hsT.le (h₂.2 T hsT) hmatch

/-- $\mu$-a.e. equal vector fields have identical finite-horizon Filippov solutions. -/
theorem IsFilippovSolOn.congr_ae {μ : Measure E} {F₁ F₂ : E → E} (h : F₁ =ᵐ[μ] F₂)
    {a b : ℝ} {γ : ℝ → E} : IsFilippovSolOn μ F₁ a b γ ↔ IsFilippovSolOn μ F₂ a b γ := by
  simp only [isFilippovSolOn_iff, filippovSet_congr_ae h]

/-- $\mu$-a.e. equal vector fields have identical forward global Filippov solutions. -/
theorem IsFilippovSolFrom.congr_ae {μ : Measure E} {F₁ F₂ : E → E} (h : F₁ =ᵐ[μ] F₂)
    {t₀ : ℝ} {γ : ℝ → E} : IsFilippovSolFrom μ F₁ t₀ γ ↔ IsFilippovSolFrom μ F₂ t₀ γ := by
  simp only [isFilippovSolFrom_iff, filippovSet_congr_ae h]

private lemma isFilippovSolOn_refl (μ : Measure E) (F : E → E) (a : ℝ) (γ : ℝ → E) :
    IsFilippovSolOn μ F a a γ := by
  refine ⟨0, intervalIntegrable_const, fun t ht ↦ by simp [le_antisymm ht.2 ht.1], ?_⟩
  rw [Set.Icc_self, ae_restrict_iff' (measurableSet_singleton a)]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff]] with t hne ht
  exact False.elim (hne (mem_singleton_iff.mp ht))

/-- Forward global Filippov solutions from `t₀` are characterized solely by the finite-horizon
solution property on `[t₀, T]` for every `T ≥ t₀` (continuity on `[t₀, ∞)` is automatic). -/
theorem isFilippovSolFrom_iff_forall_ge {μ : Measure E} {F : E → E} {t₀ : ℝ} {γ : ℝ → E} :
    IsFilippovSolFrom μ F t₀ γ ↔ ∀ T ≥ t₀, IsFilippovSolOn μ F t₀ T γ := by
  rw [isFilippovSolFrom_def, isNonautDiffInclusionSolFrom_iff]
  refine ⟨fun ⟨_, hsol⟩ T hT ↦ hT.eq_or_lt.elim (fun h ↦ h ▸ isFilippovSolOn_refl μ F t₀ γ)
    (hsol T), fun hsol ↦ ⟨fun t ht ↦ ?_, fun T hT ↦ hsol T hT.le⟩⟩
  have hcont := (hsol (t + 1) (by linarith [mem_Ici.mp ht])).continuousOn
    (by linarith [mem_Ici.mp ht])
  have hmem : Set.Icc t₀ (t + 1) ∈ 𝓝[Set.Ici t₀] t := by
    rw [← Set.Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact (hcont.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- **Compact-subinterval characterization of global Filippov solutions**: `γ` is a forward global
Filippov solution from `t₀` if and only if `γ` is a Filippov solution on `[a, b]` for all
`t₀ ≤ a ≤ b`. -/
theorem isFilippovSolFrom_iff_forall_Icc {μ : Measure E} {F : E → E} {t₀ : ℝ} {γ : ℝ → E} :
    IsFilippovSolFrom μ F t₀ γ ↔ ∀ a b : ℝ, t₀ ≤ a → a ≤ b → IsFilippovSolOn μ F a b γ := by
  rw [isFilippovSolFrom_iff_forall_ge]
  exact ⟨fun h a b ha hab ↦ (h b (ha.trans hab)).mono_interval ha hab le_rfl,
    fun h T hT ↦ h t₀ T le_rfl hT⟩

end FilippovSolutions

/-! ### 5. Classical Interior Compatibility and Sliding-Velocity Uniqueness -/

section ClassicalAndSlidingBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_of_integral_ae_eq_continuousOn [CompleteSpace E] {γ v w : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hv : IntervalIntegrable v volume a b)
    (hrep : ∀ t ∈ Set.Icc a b, γ t = γ a + ∫ s in a..t, v s)
    (hw_cont : ContinuousOn w (Set.Ioo a b))
    (hae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), v s = w s) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt γ (w t) t := by
  intro t ht
  let α : ℝ := (a + t) / 2
  let β : ℝ := (t + b) / 2
  have haα : a < α := by dsimp [α]; linarith [ht.1]
  have hαt : α < t := by dsimp [α]; linarith [ht.1]
  have htβ : t < β := by dsimp [β]; linarith [ht.2]
  have hβb : β < b := by dsimp [β]; linarith [ht.2]
  have hα_mem : α ∈ Set.Icc a b := ⟨haα.le, (hαt.trans htβ).le.trans hβb.le⟩
  have hw_int : IntervalIntegrable w volume α t :=
    ((Set.uIcc_of_le hαt.le ▸ hw_cont.mono fun s hs ↦ ⟨haα.trans_le hs.1, hs.2.trans_lt ht.2⟩ :
      ContinuousOn w (Set.uIcc α t))).intervalIntegrable
  have hftc : HasDerivAt (fun x ↦ γ α + ∫ s in α..x, w s) (w t) t := by
    convert (hasDerivAt_const t (γ α)).add (intervalIntegral.integral_hasDerivAt_right hw_int
      (hw_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hw_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))) using 1
    simp
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hαt htβ] with x hx
  have hx_mem : x ∈ Set.Icc a b := ⟨(haα.trans hx.1).le, (hx.2.trans hβb).le⟩
  have hv_aα : IntervalIntegrable v volume a α := hv.mono_set (by
    rw [Set.uIcc_of_le haα.le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hα_mem.2)
  have hv_αx : IntervalIntegrable v volume α x := hv.mono_set (by
    rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc haα.le hx_mem.2)
  rw [hrep x hx_mem, hrep α hα_mem, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals hv_aα hv_αx]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hs_uIoc
  rw [Set.uIoc_of_le hx.1.le] at hs_uIoc
  exact hs ⟨(haα.trans hs_uIoc.1).le, hs_uIoc.2.trans hx_mem.2⟩

variable [MeasurableSpace E]

/-- **Interior classical derivative sufficiency up to boundary switching endpoints**: in a complete
space `E`, if `a ≤ b`, `γ` and `F₁ ∘ γ` are continuous on `Set.Icc a b`, and at every interior
point `t ∈ Set.Ioo a b` one has `HasDerivAt γ (F₁ (γ t)) t` and
`F₁ (γ t) ∈ ODE.filippovSet μ F (γ t)`, then `ODE.IsFilippovSolOn μ F a b γ`. -/
theorem isFilippovSolOn_of_hasDerivWithinAt_Ioo [CompleteSpace E] {μ : Measure E} {F F₁ : E → E}
    {a b : ℝ} {γ : ℝ → E} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hF₁ : ContinuousOn (F₁ ∘ γ) (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (F₁ (γ t)) t)
    (hmem : ∀ t ∈ Set.Ioo a b, F₁ (γ t) ∈ filippovSet μ F (γ t)) :
    IsFilippovSolOn μ F a b γ := by
  have hv_int : IntervalIntegrable (F₁ ∘ γ) volume a b :=
    (Set.uIcc_of_le hab ▸ hF₁).intervalIntegrable
  refine ⟨F₁ ∘ γ, hv_int, fun t ht ↦ ?_, ?_⟩
  · have hv_at : IntervalIntegrable (F₁ ∘ γ) volume a t := hv_int.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) hv_at
    dsimp only [Function.comp_def] at hftc ⊢
    rw [hftc, add_sub_cancel]
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff],
      show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff]] with t hta htb htmem
    exact hmem t ⟨htmem.1.lt_of_ne' hta, htmem.2.lt_of_ne htb⟩

/-- **Smooth open-region piece sufficiency**: under `[CompleteSpace E]` and `[μ.IsOpenPosMeasure]`,
if `a ≤ b`, `γ` and `F₁ ∘ γ` are continuous on `Set.Icc a b`, `γ (Set.Ioo a b)` lies in an open set
`U` on which `F` agrees with `F₁` and `F₁` is continuous on `U`, and `HasDerivAt γ (F₁ (γ t)) t`
holds on `Set.Ioo a b`, then `ODE.IsFilippovSolOn μ F a b γ`. -/
theorem isFilippovSolOn_of_hasDerivAt_Ioo_open [CompleteSpace E] {μ : Measure E}
    [μ.IsOpenPosMeasure] {F F₁ : E → E} {U : Set E} {a b : ℝ} {γ : ℝ → E} (hab : a ≤ b)
    (hU : IsOpen U) (hEq : EqOn F F₁ U) (hF₁_open : ContinuousOn F₁ U)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hF₁_Icc : ContinuousOn (F₁ ∘ γ) (Set.Icc a b))
    (hγU : ∀ t ∈ Set.Ioo a b, γ t ∈ U)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (F₁ (γ t)) t) :
    IsFilippovSolOn μ F a b γ := by
  refine isFilippovSolOn_of_hasDerivWithinAt_Ioo hab hγ hF₁_Icc hderiv fun t ht ↦ ?_
  rw [filippovSet_of_continuousOn_open hU (hγU t ht) (hF₁_open.congr hEq), ← hEq (hγU t ht)]
  exact mem_singleton _

/-- **Classical differentiability on open continuity sets**: in a complete space `E` under
`[μ.IsOpenPosMeasure]`, if `U` is open, `ContinuousOn F U`, `ODE.IsFilippovSolOn μ F a b γ`, and
`γ (Set.Ioo a b) ⊆ U`, then `HasDerivAt γ (F (γ t)) t` holds at every `t ∈ Set.Ioo a b`. -/
theorem hasDerivAt_of_isFilippovSolOn_open [CompleteSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {F : E → E} {U : Set E} {a b : ℝ} {γ : ℝ → E} (hU : IsOpen U) (hF : ContinuousOn F U)
    (hsol : IsFilippovSolOn μ F a b γ) (hγU : ∀ t ∈ Set.Ioo a b, γ t ∈ U) :
    ∀ t ∈ Set.Ioo a b, HasDerivAt γ (F (γ t)) t := by
  rcases le_or_gt b a with hba | hab
  · exact fun _ ht ↦ False.elim (lt_irrefl a ((ht.1.trans ht.2).trans_le hba))
  · obtain ⟨v, hv, hrep, hae⟩ := hsol
    have hFG_cont : ContinuousOn (fun s ↦ F (γ s)) (Set.Ioo a b) :=
      hF.comp ((IsAbsolutelyContinuousOn.continuousOn hab.le ⟨v, hv, hrep⟩).mono
        Set.Ioo_subset_Icc_self) hγU
    have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), v s = F (γ s) := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
      filter_upwards [hae, show ∀ᵐ s : ℝ, s ≠ a by simp [ae_iff],
        show ∀ᵐ s : ℝ, s ≠ b by simp [ae_iff]] with s hs hsa hsb hsmem
      have hs_Ioo : s ∈ Set.Ioo a b := ⟨hsmem.1.lt_of_ne' hsa, hsmem.2.lt_of_ne hsb⟩
      have hmem := hs hsmem
      rwa [filippovSet_of_continuousOn_open hU (hγU s hs_Ioo) hF, mem_singleton_iff] at hmem
    exact hasDerivAt_of_integral_ae_eq_continuousOn hab.le hv hrep hFG_cont hae_eq

/-- **Uniqueness of the tangent Filippov sliding velocity on a switching hyperplane** (on
`Set.Ioo a b`): in a complete space `E`, if `ODE.IsFilippovSolOn μ F a b γ`, `ν (γ t) = c` on
`Set.Icc a b`, and on `Set.Ioo a b` one has
`ODE.filippovSet μ F (γ t) = segment ℝ (F₁ (γ t)) (F₂ (γ t))` and `ν (F₂ (γ t)) ≠ ν (F₁ (γ t))`,
then for almost every `t` in `volume.restrict (Set.Ioo a b)`,
`HasDerivAt γ (ODE.filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))) t`. -/
theorem ae_hasDerivAt_filippovSlidingVec_of_mem_hyperplane [CompleteSpace E] {μ : Measure E}
    {F F₁ F₂ : E → E} {a b c : ℝ} {γ : ℝ → E} (hsol : IsFilippovSolOn μ F a b γ)
    (ν : E →L[ℝ] ℝ) (hsurf : ∀ t ∈ Set.Icc a b, ν (γ t) = c)
    (hseg : ∀ t ∈ Set.Ioo a b, filippovSet μ F (γ t) = segment ℝ (F₁ (γ t)) (F₂ (γ t)))
    (htrans : ∀ t ∈ Set.Ioo a b, ν (F₂ (γ t)) ≠ ν (F₁ (γ t))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      HasDerivAt γ (filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))) t := by
  rcases le_or_gt b a with hba | hab
  · rw [Set.Ioo_eq_empty (not_lt.mpr hba), Measure.restrict_empty]; exact ae_iff.mpr (by simp)
  · have hae_Ioo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self
      (hsol.ae_hasDerivAt_mem hab.le)
    filter_upwards [hae_Ioo, ae_restrict_mem measurableSet_Ioo] with t ⟨hdt, hmem⟩ ht
    have hconst_deriv : HasDerivAt (fun s ↦ ν (γ s)) 0 t :=
      (hasDerivAt_const t c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          hsurf s (Set.Ioo_subset_Icc_self hs))
    have htan : ν.toLinearMap (deriv γ t) = 0 :=
      (ν.hasFDerivAt.comp_hasDerivAt t hdt).unique hconst_deriv
    rw [hseg t ht, segment_eq_image ℝ (F₁ (γ t)) (F₂ (γ t))] at hmem
    obtain ⟨lam, _, hlam_eq⟩ := hmem
    dsimp only at hlam_eq
    have hcomb : lam • F₂ (γ t) + (1 - lam) • F₁ (γ t) = deriv γ t := by rw [add_comm, hlam_eq]
    rw [← hcomb] at htan
    have huniq := (filippovSlidingVec_unique (htrans t ht) htan).2
    rw [hcomb] at huniq
    exact huniq ▸ hdt

/-- **Uniqueness of the tangent Filippov sliding velocity** almost everywhere on `Set.Icc a b`. -/
theorem ae_hasDerivAt_filippovSlidingVec_Icc_of_mem_hyperplane [CompleteSpace E] {μ : Measure E}
    {F F₁ F₂ : E → E} {a b c : ℝ} {γ : ℝ → E} (hsol : IsFilippovSolOn μ F a b γ) (ν : E →L[ℝ] ℝ)
    (hsurf : ∀ t ∈ Set.Icc a b, ν (γ t) = c)
    (hseg : ∀ t ∈ Set.Ioo a b, filippovSet μ F (γ t) = segment ℝ (F₁ (γ t)) (F₂ (γ t)))
    (htrans : ∀ t ∈ Set.Ioo a b, ν (F₂ (γ t)) ≠ ν (F₁ (γ t))) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt γ (filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))) t := by
  have hae_Ioo := (ae_restrict_iff' measurableSet_Ioo).mp
    (ae_hasDerivAt_filippovSlidingVec_of_mem_hyperplane hsol ν hsurf hseg htrans)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_Ioo, show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff],
    show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff]] with t ht hta htb htmem
  exact ht ⟨htmem.1.lt_of_ne' hta, htmem.2.lt_of_ne htb⟩

/-- **Uniqueness of the tangent Filippov sliding velocity** almost everywhere on `Set.uIoc a b`
when `a ≤ b` (directly compatible with `intervalIntegral.integral_congr_ae`). -/
theorem ae_hasDerivAt_filippovSlidingVec_uIoc_of_mem_hyperplane [CompleteSpace E] {μ : Measure E}
    {F F₁ F₂ : E → E} {a b c : ℝ} {γ : ℝ → E} (hab : a ≤ b)
    (hsol : IsFilippovSolOn μ F a b γ) (ν : E →L[ℝ] ℝ)
    (hsurf : ∀ t ∈ Set.Icc a b, ν (γ t) = c)
    (hseg : ∀ t ∈ Set.Ioo a b, filippovSet μ F (γ t) = segment ℝ (F₁ (γ t)) (F₂ (γ t)))
    (htrans : ∀ t ∈ Set.Ioo a b, ν (F₂ (γ t)) ≠ ν (F₁ (γ t))) :
    ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      HasDerivAt γ (filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))) t :=
  ae_restrict_of_ae_restrict_of_subset Set.uIoc_subset_uIcc
    (Set.uIcc_of_le hab ▸
      ae_hasDerivAt_filippovSlidingVec_Icc_of_mem_hyperplane hsol ν hsurf hseg htrans)

/-- **Everywhere classical sliding ODE on `(a, b)` under branch continuity**: if in addition
`F₁ ∘ γ` and `F₂ ∘ γ` are continuous on `Set.Ioo a b`, then `γ` is classically differentiable at
**every** `t ∈ Set.Ioo a b` with derivative
`ODE.filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))`. -/
theorem hasDerivAt_filippovSlidingVec_of_mem_hyperplane [CompleteSpace E] {μ : Measure E}
    {F F₁ F₂ : E → E} {a b c : ℝ} {γ : ℝ → E} (hsol : IsFilippovSolOn μ F a b γ)
    (ν : E →L[ℝ] ℝ) (hsurf : ∀ t ∈ Set.Icc a b, ν (γ t) = c)
    (hseg : ∀ t ∈ Set.Ioo a b, filippovSet μ F (γ t) = segment ℝ (F₁ (γ t)) (F₂ (γ t)))
    (htrans : ∀ t ∈ Set.Ioo a b, ν (F₂ (γ t)) ≠ ν (F₁ (γ t)))
    (hF₁_cont : ContinuousOn (F₁ ∘ γ) (Set.Ioo a b))
    (hF₂_cont : ContinuousOn (F₂ ∘ γ) (Set.Ioo a b)) :
    ∀ t ∈ Set.Ioo a b,
      HasDerivAt γ (filippovSlidingVec ν.toLinearMap (F₂ (γ t)) (F₁ (γ t))) t := by
  rcases le_or_gt b a with hba | hab
  · exact fun _ ht ↦ False.elim (lt_irrefl a ((ht.1.trans ht.2).trans_le hba))
  · have ⟨v, hv, hrep, _⟩ := hsol
    let w : ℝ → E := fun s ↦ filippovSlidingVec ν.toLinearMap (F₂ (γ s)) (F₁ (γ s))
    have hν₁ : ContinuousOn (fun s ↦ ν (F₁ (γ s))) (Set.Ioo a b) :=
      ν.continuous.comp_continuousOn hF₁_cont
    have hν₂ : ContinuousOn (fun s ↦ ν (F₂ (γ s))) (Set.Ioo a b) :=
      ν.continuous.comp_continuousOn hF₂_cont
    have hweight_cont : ContinuousOn
        (fun s ↦ filippovWeight ν.toLinearMap (F₂ (γ s)) (F₁ (γ s))) (Set.Ioo a b) := by
      have heq : (fun s ↦ filippovWeight ν.toLinearMap (F₂ (γ s)) (F₁ (γ s))) =
          fun s ↦ ν (F₁ (γ s)) / (ν (F₁ (γ s)) - ν (F₂ (γ s))) := by
        ext s; rw [filippovWeight_def]; rfl
      rw [heq]
      exact hν₁.div (hν₁.sub hν₂) fun s hs ↦ sub_ne_zero.mpr (htrans s hs).symm
    have hw_cont : ContinuousOn w (Set.Ioo a b) := by
      have heq : w = fun s ↦ filippovWeight ν.toLinearMap (F₂ (γ s)) (F₁ (γ s)) • F₂ (γ s) +
          (1 - filippovWeight ν.toLinearMap (F₂ (γ s)) (F₁ (γ s))) • F₁ (γ s) := by
        ext s; exact filippovSlidingVec_def _ _ _
      rw [heq]
      exact (hweight_cont.smul hF₂_cont).add ((continuousOn_const.sub hweight_cont).smul hF₁_cont)
    have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), v s = w s := by
      filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hv hrep,
        ae_hasDerivAt_filippovSlidingVec_Icc_of_mem_hyperplane hsol ν hsurf hseg htrans]
        with s hsv hsw
      exact hsv.unique hsw
    exact hasDerivAt_of_integral_ae_eq_continuousOn hab.le hv hrep hw_cont hae_eq

end ClassicalAndSlidingBridges

/-! ### 6. Non-Vacuity and Reaching-and-Sliding Witnesses on `ℝ × ℝ × ℝ` -/

section Witnesses

/-- `[Nontrivial]` positive and negative benchmark witnesses on `ℝ × ℝ × ℝ` with Lebesgue `volume`
for `ODE.filippovSet`: singleton evaluation on both strict half-spaces `{p.2.1 < 0}` and
`{0 < p.2.1}` and closed-segment evaluation on the switching plane `{p.2.1 = 0}`. -/
theorem filippovSet_prod3_witnesses :
    let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun p ↦ if p.2.1 < 0 then (1, 1, 0) else (1, -1, 0)
    filippovSet volume F (0, -1, 0) = {(1, 1, 0)} ∧
      ((1, -1, 0) : ℝ × ℝ × ℝ) ∉ filippovSet volume F (0, -1, 0) ∧
      filippovSet volume F (0, 1, 0) = {(1, -1, 0)} ∧
      ((1, 1, 0) : ℝ × ℝ × ℝ) ∉ filippovSet volume F (0, 1, 0) ∧
      filippovSet volume F (0, 0, 0) = segment ℝ (1, 1, 0) (1, -1, 0) ∧
      ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ filippovSet volume F (0, 0, 0) ∧
      ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ filippovSet volume F (0, 0, 0) := by
  dsimp only
  let F₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 1, 0)
  let F₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, -1, 0)
  have hneg := (filippovSet_volume_prod3_snd_lt 0 (F₁ := F₁) (F₂ := F₂)
    (p := (0, -1, 0)) continuousAt_const continuousAt_const).1 (by norm_num)
  have hpos := (filippovSet_volume_prod3_snd_lt 0 (F₁ := F₁) (F₂ := F₂)
    (p := (0, 1, 0)) continuousAt_const continuousAt_const).2.1 (by norm_num)
  have hzero := (filippovSet_volume_prod3_snd_lt 0 (F₁ := F₁) (F₂ := F₂)
    (p := (0, 0, 0)) continuousAt_const continuousAt_const).2.2 rfl
  refine ⟨hneg, ?_, hpos, ?_, hzero, ?_, ?_⟩
  · rw [hneg, mem_singleton_iff]
    intro h; have h2 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h; norm_num [F₁] at h2
  · rw [hpos, mem_singleton_iff]
    intro h; have h2 := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) h; norm_num [F₂] at h2
  · rw [hzero, segment_eq_image]
    exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by ext <;> norm_num [F₁, F₂]⟩
  · rw [hzero, segment_eq_image]
    rintro ⟨t, _, ht_eq⟩
    have h1 := congrArg Prod.fst ht_eq
    simp only [F₁, F₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
    linarith

/-- `[Nontrivial]` positive and negative benchmark witnesses on `ℝ × ℝ × ℝ` with Lebesgue `volume`
for `ODE.IsFilippovSolOn` and `ODE.IsFilippovSolFrom`: a reaching-then-sliding global solution with
a non-differentiable corner at `t = 1`, alongside refutation of a stationary curve on the switching
plane via `ODE.hasDerivAt_filippovSlidingVec_of_mem_hyperplane`. -/
theorem isFilippovSol_prod3_witnesses :
    let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
      fun p ↦ if p.2.1 < 0 then (1, 1, 0) else (1, -1, 0)
    let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ if t ≤ 1 then (t, t - 1, 0) else (t, 0, 0)
    IsFilippovSolOn volume F 0 1 (fun t ↦ (t, t - 1, 0)) ∧
      IsFilippovSolFrom volume F 0 γ ∧
      ¬ IsFilippovSolOn volume F 0 1 (fun _ ↦ (0, 0, 0)) ∧
      ¬ IsFilippovSolFrom volume F 0 (fun _ ↦ (0, 0, 0)) := by
  dsimp only
  let F₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, 1, 0)
  let F₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun _ ↦ (1, -1, 0)
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ if p.2.1 < 0 then F₁ p else F₂ p
  have hseg0 : ∀ p : ℝ × ℝ × ℝ, p.2.1 = 0 →
      filippovSet volume F p = segment ℝ (1, 1, 0) (1, -1, 0) := fun p hp ↦
    (filippovSet_volume_prod3_snd_lt 0 (F₁ := F₁) (F₂ := F₂)
      continuousAt_const continuousAt_const).2.2 hp
  have h100_mem : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ segment ℝ (1, 1, 0) (1, -1, 0) := by
    rw [segment_eq_image]
    exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, by ext <;> norm_num⟩
  have hsol₁ : IsFilippovSolOn volume F 0 1 (fun t ↦ (t, t - 1, 0)) := by
    refine isFilippovSolOn_of_hasDerivWithinAt_Ioo (F₁ := F₁)
      zero_le_one ?_ continuousOn_const (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · exact (continuous_id.prodMk ((continuous_id.sub continuous_const).prodMk
        continuous_const)).continuousOn
    · exact (hasDerivAt_id t).prodMk
        (((hasDerivAt_id t).sub_const 1).prodMk (hasDerivAt_const t (0 : ℝ)))
    · have hlt : ((t, t - 1, (0 : ℝ)) : ℝ × ℝ × ℝ).2.1 < 0 := by dsimp; linarith [ht.2]
      have heval := (filippovSet_volume_prod3_snd_lt 0 (F₁ := F₁) (F₂ := F₂)
        (p := (t, t - 1, 0)) continuousAt_const continuousAt_const).1 hlt
      rw [heval]; exact mem_singleton _
  have hsol₂ : IsFilippovSolFrom volume F 1 (fun t ↦ (t, 0, 0)) := by
    rw [isFilippovSolFrom_iff_forall_ge]
    intro T hT
    refine isFilippovSolOn_of_hasDerivWithinAt_Ioo (F₁ := fun _ ↦ (1, 0, 0))
      hT ?_ continuousOn_const (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · exact (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
    · exact (hasDerivAt_id t).prodMk
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))
    · rw [hseg0 (t, 0, 0) rfl]; exact h100_mem
  have hglobal : IsFilippovSolFrom volume F 0
      (fun t ↦ if t ≤ 1 then (t, t - 1, 0) else (t, 0, 0)) :=
    hsol₁.concat_from zero_le_one hsol₂ (by ext <;> norm_num)
  have hnot_on : ¬ IsFilippovSolOn volume F 0 1 (fun _ ↦ (0, 0, 0)) := by
    intro hbad
    let ν : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hderiv := hasDerivAt_filippovSlidingVec_of_mem_hyperplane
      (F₁ := F₁) (F₂ := F₂) (c := 0) hbad ν (fun _ _ ↦ rfl)
      (fun _ _ ↦ hseg0 (0, 0, 0) rfl) (fun _ _ ↦ by change (-1 : ℝ) ≠ 1; norm_num)
      continuousOn_const continuousOn_const (1 / 2) ⟨by norm_num, by norm_num⟩
    have heq := hderiv.unique (hasDerivAt_const (1 / 2 : ℝ) ((0, 0, 0) : ℝ × ℝ × ℝ))
    have h1 := congrArg Prod.fst heq
    rw [filippovSlidingVec_def, filippovWeight_def] at h1
    change ((1 : ℝ) / (1 - -1)) * 1 + (1 - 1 / (1 - -1)) * 1 = 0 at h1
    norm_num at h1
  exact ⟨hsol₁, hglobal, hnot_on, fun hbad_from ↦ hnot_on (hbad_from.2 1 zero_lt_one)⟩

end Witnesses

end ODE
