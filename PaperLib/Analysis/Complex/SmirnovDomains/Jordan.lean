/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.SmirnovDomains.Defs
public import PaperLib.Analysis.CoronaCauchyBeltrami.ChordArcMaximal
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Analysis.Green.Jordan
public import TauCeti.MeasureTheory.Function.AreaFormula.Curve
public import TauCeti.Topology.JordanCurve.Length

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Rectifiable Jordan Curves, Lavrentiev Curves, David Majorants, and Cauchy–Goursat

This module builds the geometric and contour-analytic theory of bounded-variation rectifiable
Jordan curves in $\mathbb{C}$ unconditionally under standard Lean axioms on top of
`PaperLib.Analysis.Complex.SmirnovDomains.Defs`, `TauCeti`, and
`PaperLib.Analysis.CoronaCauchyBeltrami.ChordArcMaximal`.

## Main declarations

- `PaperLib.SmirnovDomains.IsJordanCurveParam`, `PaperLib.SmirnovDomains.IsRectifiableJordanCurve`:
  continuous closed simple
  parametrizations on $[a, b]$ ($a < b$) and their bounded-variation rectifiable refinement, with
  identification of the trace as a `TauCeti.IsJordanCurve`.
- `PaperLib.SmirnovDomains.boundedComponent`: the union of bounded connected components of
  $\mathbb{C} \setminus
  \Gamma$, proved equal to `TauCeti.filledHull (γ '' Icc a b) \ (γ '' Icc a b)` for every Jordan
  curve (`PaperLib.SmirnovDomains.boundedComponent_eq_filledHull_sdiff`).
- `PaperLib.SmirnovDomains.arcLengthMeasure_eq_curveArcLengthMeasure`: for every bounded-variation
  rectifiable
  Jordan curve $\gamma$ on $[a, b]$, the canonical pushforward arc-length measure
  `PaperLib.SmirnovDomains.arcLengthMeasure γ a b` coincides with $1$-dimensional Hausdorff measure
  restricted to
  the trace `Complex.curveArcLengthMeasure (γ '' Icc a b)`.
- `PaperLib.SmirnovDomains.arcLengthBetween`, `PaperLib.SmirnovDomains.shorterArcLength`,
  `PaperLib.SmirnovDomains.IsLavrentievCurve`: subarc
  variation, shorter arc length, and Lavrentiev (chord-arc) curves.
- `PaperLib.SmirnovDomains.isAhlforsDavidOneRegularSet_of_isLavrentievCurve`: every Lavrentiev curve
  trace is an
  Ahlfors–David $1$-regular planar set (`Complex.IsAhlforsDavidOneRegularSet`).
- `PaperLib.SmirnovDomains.exists_integrable_majorant_truncatedCauchyIntegral_of_isLavrentievCurve`:
  two-curve Guy
  David $L^2 \cap L^1$ uniform majorant under standard Lean axioms for $\varepsilon$-truncated
  Cauchy contour integrals along any two bounded-variation Lavrentiev curves.
- `PaperLib.SmirnovDomains.contourIntegral_eq_zero_of_isRectifiableJordanCurve_differentiableOn`:
  **Cauchy–Goursat theorem** (under standard Lean axioms) for arbitrary bounded-variation
  rectifiable Jordan curves.

## References

* Maria F. Gamal', *On existence of hyperinvariant subspaces for quasinilpotent operators with a
  nonsymmetry in the growth of the resolvent*, arXiv:2404.04348 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.SmirnovDomains

open _root_.Complex

/-! ### 1. Jordan curve parametrizations and bounded complementary components -/

section JordanCurves

/-- A curve $\gamma : \mathbb{R} \to \mathbb{C}$ is a Jordan curve parametrization on $[a, b]$ if
$a < b$, $\gamma$ is continuous on $[a, b]$, closed ($\gamma(a) = \gamma(b)$), and injective on
$[a, b)$. -/
@[expose] def IsJordanCurveParam (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧ InjOn γ (Ico a b)

/-- Explicit propositional formula for `PaperLib.SmirnovDomains.IsJordanCurveParam`. -/
theorem isJordanCurveParam_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsJordanCurveParam γ a b =
      (a < b ∧ ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧ InjOn γ (Ico a b)) := rfl

/-- Definitional characterization of `PaperLib.SmirnovDomains.IsJordanCurveParam`. -/
@[grind =]
theorem isJordanCurveParam_iff (γ : ℝ → ℂ) (a b : ℝ) :
    IsJordanCurveParam γ a b ↔
      a < b ∧ ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧ InjOn γ (Ico a b) := Iff.rfl

theorem IsJordanCurveParam.lt {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsJordanCurveParam γ a b) : a < b :=
  hγ.1

theorem IsJordanCurveParam.le {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsJordanCurveParam γ a b) : a ≤ b :=
  hγ.1.le

theorem IsJordanCurveParam.continuousOn {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsJordanCurveParam γ a b) :
    ContinuousOn γ (Icc a b) := hγ.2.1

theorem IsJordanCurveParam.closed {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsJordanCurveParam γ a b) :
    γ a = γ b := hγ.2.2.1

theorem IsJordanCurveParam.injOn {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsJordanCurveParam γ a b) :
    InjOn γ (Ico a b) := hγ.2.2.2

/-- The image of a Jordan curve parametrization is a `TauCeti.IsJordanCurve`. -/
theorem IsJordanCurveParam.isJordanCurve_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) : TauCeti.IsJordanCurve (γ '' Icc a b) :=
  TauCeti.isJordanCurve_image_Icc hγ.lt hγ.continuousOn hγ.closed hγ.injOn

/-- The image of a Jordan curve parametrization is compact. -/
theorem IsJordanCurveParam.isCompact_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) : IsCompact (γ '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn hγ.continuousOn

/-- The image of a Jordan curve parametrization is connected. -/
theorem IsJordanCurveParam.isConnected_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) : IsConnected (γ '' Icc a b) :=
  (isConnected_Icc hγ.le).image γ hγ.continuousOn

/-- A constant curve is not a Jordan curve parametrization. -/
theorem not_isJordanCurveParam_const (c : ℂ) (a b : ℝ) :
    ¬ IsJordanCurveParam (fun _ : ℝ ↦ c) a b := by
  rintro ⟨hab, -, -, hinj⟩
  have hm : (a + b) / 2 ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hEq : a = (a + b) / 2 := hinj ⟨le_rfl, hab⟩ hm rfl
  linarith

/-- A curve $\gamma : \mathbb{R} \to \mathbb{C}$ is a rectifiable Jordan curve on $[a, b]$ if it is
a Jordan curve parametrization and a bounded-variation rectifiable path on $[a, b]$. -/
@[expose] def IsRectifiableJordanCurve (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsJordanCurveParam γ a b ∧ IsRectifiablePath γ a b

/-- Explicit propositional formula for `PaperLib.SmirnovDomains.IsRectifiableJordanCurve`. -/
theorem isRectifiableJordanCurve_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsRectifiableJordanCurve γ a b = (IsJordanCurveParam γ a b ∧ IsRectifiablePath γ a b) := rfl

/-- Definitional characterization of `PaperLib.SmirnovDomains.IsRectifiableJordanCurve`. -/
@[simp, grind =]
theorem isRectifiableJordanCurve_iff (γ : ℝ → ℂ) (a b : ℝ) :
    IsRectifiableJordanCurve γ a b ↔ IsJordanCurveParam γ a b ∧ IsRectifiablePath γ a b :=
  Iff.rfl

theorem IsRectifiableJordanCurve.isJordanCurveParam {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : IsJordanCurveParam γ a b := hγ.1

theorem IsRectifiableJordanCurve.isRectifiablePath {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : IsRectifiablePath γ a b := hγ.2

theorem IsRectifiableJordanCurve.lt {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : a < b := hγ.1.lt

theorem IsRectifiableJordanCurve.le {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : a ≤ b := hγ.1.le

theorem IsRectifiableJordanCurve.continuousOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : ContinuousOn γ (Icc a b) := hγ.1.continuousOn

theorem IsRectifiableJordanCurve.closed {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : γ a = γ b := hγ.1.closed

theorem IsRectifiableJordanCurve.injOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : InjOn γ (Ico a b) := hγ.1.injOn

theorem IsRectifiableJordanCurve.boundedVariationOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : BoundedVariationOn γ (Icc a b) :=
  hγ.2.boundedVariationOn

theorem IsRectifiableJordanCurve.isJordanCurve_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : TauCeti.IsJordanCurve (γ '' Icc a b) :=
  hγ.1.isJordanCurve_image

theorem IsRectifiableJordanCurve.isCompact_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : IsCompact (γ '' Icc a b) :=
  hγ.1.isCompact_image

theorem IsRectifiableJordanCurve.isConnected_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : IsConnected (γ '' Icc a b) :=
  hγ.1.isConnected_image

/-- Every rectifiable Jordan curve on $[a, b]$ has strictly positive total-variation length. -/
theorem IsRectifiableJordanCurve.pathLength_pos {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) : 0 < pathLength γ a b := by
  rw [pathLength_def]
  exact hγ.boundedVariationOn.toReal_eVariationOn_pos_of_injOn_Ioo hγ.lt
    (hγ.injOn.mono Ioo_subset_Ico_self)

/-- The union of all bounded connected components of $\mathbb{C} \setminus \Gamma$. For a Jordan
curve image $\Gamma$, this is the bounded Jordan domain enclosed by $\Gamma$. -/
@[expose] def boundedComponent (Γ : Set ℂ) : Set ℂ :=
  {z ∈ Γᶜ | Bornology.IsBounded (connectedComponentIn Γᶜ z)}

/-- Explicit propositional formula for `PaperLib.SmirnovDomains.boundedComponent`. -/
theorem boundedComponent_def (Γ : Set ℂ) :
    boundedComponent Γ = {z ∈ Γᶜ | Bornology.IsBounded (connectedComponentIn Γᶜ z)} := rfl

@[simp, grind =]
theorem mem_boundedComponent_iff {Γ : Set ℂ} {z : ℂ} :
    z ∈ boundedComponent Γ ↔ z ∈ Γᶜ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ z) :=
  Iff.rfl

theorem boundedComponent_subset_compl (Γ : Set ℂ) : boundedComponent Γ ⊆ Γᶜ := fun _ hz ↦ hz.1

theorem disjoint_boundedComponent (Γ : Set ℂ) : Disjoint (boundedComponent Γ) Γ :=
  disjoint_left.mpr fun _ hz hΓ ↦ hz.1 hΓ

/-- For any closed set $\Gamma \subseteq \mathbb{C}$, `boundedComponent Γ` is open. -/
theorem isOpen_boundedComponent {Γ : Set ℂ} (hΓ : IsClosed Γ) : IsOpen (boundedComponent Γ) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  refine Filter.mem_of_superset
    (hΓ.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw.1)) fun z hz ↦ ?_
  exact ⟨connectedComponentIn_subset Γᶜ w hz, connectedComponentIn_eq hz ▸ hw.2⟩

/-- For any set $\Gamma \subseteq \mathbb{C}$, `boundedComponent Γ` equals
`TauCeti.filledHull Γ \ Γ`. -/
theorem boundedComponent_eq_filledHull_sdiff (Γ : Set ℂ) :
    boundedComponent Γ = TauCeti.filledHull Γ \ Γ := by
  ext z
  simp only [mem_boundedComponent_iff, Set.mem_sdiff, mem_compl_iff, TauCeti.mem_filledHull_iff]
  exact and_comm

/-- For any compact set $\Gamma \subseteq \mathbb{C}$, `boundedComponent Γ` is bounded. -/
theorem isBounded_boundedComponent {Γ : Set ℂ} (hΓ : IsCompact Γ) :
    Bornology.IsBounded (boundedComponent Γ) := by
  rw [boundedComponent_eq_filledHull_sdiff]
  exact (TauCeti.isBounded_filledHull.mpr hΓ.isBounded).subset sdiff_subset

/-- For any closed set $\Gamma \subseteq \mathbb{C}$, the topological frontier of
`boundedComponent Γ` is contained in $\Gamma$. -/
theorem frontier_boundedComponent_subset {Γ : Set ℂ} (hΓ : IsClosed Γ) :
    frontier (boundedComponent Γ) ⊆ Γ := by
  intro z hz
  rw [frontier, (isOpen_boundedComponent hΓ).interior_eq] at hz
  by_contra hz_notMem
  obtain ⟨w, hw_comp, hw_bdd⟩ := mem_closure_iff.mp hz.1 (connectedComponentIn Γᶜ z)
    hΓ.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hz_notMem)
  exact hz.2 ⟨hz_notMem, connectedComponentIn_eq hw_comp ▸ hw_bdd.2⟩

/-- If $U \subseteq \mathbb{C}$ is a bounded open set whose exterior $(\overline{U})^c$ is
preconnected, then `boundedComponent (frontier U) = U`. -/
theorem boundedComponent_frontier_eq_of_isConnected {U : Set ℂ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hV_conn : IsPreconnected (closure U)ᶜ) :
    boundedComponent (frontier U) = U := by
  have hcompl : (frontier U)ᶜ = U ∪ (closure U)ᶜ := by
    ext z
    simp only [mem_compl_iff, frontier, hU_open.interior_eq, Set.mem_sdiff, not_and, not_not,
      mem_union]
    tauto
  have hV_unbdd : ¬ Bornology.IsBounded (closure U)ᶜ := by
    intro hV_bdd
    obtain ⟨R, hR⟩ := (hU_bdd.closure.union hV_bdd).subset_closedBall (0 : ℂ)
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R :=
      hR (union_compl_self (closure U) ▸ mem_univ _)
    rw [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hmem
    linarith [le_max_left R 0]
  ext z
  simp only [mem_boundedComponent_iff]
  constructor
  · rintro ⟨hz_compl, hz_bdd⟩
    rcases hcompl ▸ hz_compl with hzU | hzV
    · exact hzU
    · exact (hV_unbdd (hz_bdd.subset
        (hV_conn.subset_connectedComponentIn hzV (hcompl ▸ subset_union_right)))).elim
  · intro hzU
    have hz_compl : z ∈ (frontier U)ᶜ := hcompl ▸ Or.inl hzU
    refine ⟨hz_compl, hU_bdd.subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hU_open isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      ((connectedComponentIn_subset (frontier U)ᶜ z).trans_eq hcompl)
      ⟨z, mem_connectedComponentIn hz_compl, hzU⟩)⟩

/-- For a Jordan curve parametrization $\gamma$, `frontier (boundedComponent (γ '' Icc a b))`
equals `γ '' Icc a b`. -/
theorem IsJordanCurveParam.frontier_boundedComponent {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) :
    frontier (boundedComponent (γ '' Icc a b)) = γ '' Icc a b := by
  rw [boundedComponent_eq_filledHull_sdiff]
  exact hγ.isJordanCurve_image.frontier_filledHull_sdiff

/-- For a Jordan curve parametrization $\gamma$, `closure (boundedComponent (γ '' Icc a b))`
equals `TauCeti.filledHull (γ '' Icc a b)`. -/
theorem IsJordanCurveParam.closure_boundedComponent {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) :
    closure (boundedComponent (γ '' Icc a b)) = TauCeti.filledHull (γ '' Icc a b) := by
  rw [boundedComponent_eq_filledHull_sdiff]
  exact hγ.isJordanCurve_image.closure_filledHull_sdiff

/-- For a Jordan curve parametrization $\gamma$, `boundedComponent (γ '' Icc a b)` is connected. -/
theorem IsJordanCurveParam.isConnected_boundedComponent {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsJordanCurveParam γ a b) :
    IsConnected (boundedComponent (γ '' Icc a b)) := by
  rw [boundedComponent_eq_filledHull_sdiff]
  exact hγ.isJordanCurve_image.isConnected_filledHull_sdiff

end JordanCurves

/-! ### 2. Equality of pushforward arc-length measure and Hausdorff measure -/

section ArcLengthEqualsHausdorff

/-- For every bounded-variation rectifiable Jordan curve $\gamma$ on $[a, b]$, the canonical
pushforward arc-length measure `PaperLib.SmirnovDomains.arcLengthMeasure γ a b` coincides with
$1$-dimensional
Hausdorff measure restricted to the trace `Complex.curveArcLengthMeasure (γ '' Icc a b)`. -/
theorem arcLengthMeasure_eq_curveArcLengthMeasure {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsRectifiableJordanCurve γ a b) :
    arcLengthMeasure γ a b = curveArcLengthMeasure (γ '' Icc a b) := by
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  have hL_pos : 0 < L := hγ.pathLength_pos
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) :=
    lipschitzOnWith_naturalParameterization_Icc hγ.le hγ.continuousOn hγ.boundedVariationOn
  have hη_img : η '' Icc 0 L = γ '' Icc a b :=
    hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le
  have hη_inj : InjOn η (Ico 0 L) :=
    hγ.boundedVariationOn.injOn_naturalParameterization_Ico hγ.continuousOn hγ.injOn hγ.le
  have hη_closed : η 0 = η L :=
    BoundedVariationOn.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hγ.boundedVariationOn hγ.le hγ.closed
  -- Clamp `η` to `[0, L]` to get a globally continuous function agreeing on `[0, L]`.
  let η' : ℝ → ℂ := fun u ↦ η (max 0 (min L u))
  have hη'_cont : Continuous η' :=
    hη_lip.continuousOn.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun u ↦
        ⟨le_max_left _ _, max_le hL_pos.le (min_le_left _ _)⟩
  have hη'_eq : EqOn η' η (Icc 0 L) := fun u hu ↦ by
    simp [η', min_eq_right hu.2, max_eq_right hu.1]
  have hae_speed : ∀ᵐ u ∂(volume.restrict (Icc 0 L)), ‖deriv η u‖ₑ = 1 := by
    filter_upwards [ae_hasDerivAt_naturalParameterization_norm_eq_one hγ.le hγ.continuousOn
      hγ.boundedVariationOn] with u hu
    rw [← ofReal_norm, hu.2, ENNReal.ofReal_one]
  have hη_aem : AEMeasurable η (volume.restrict (Icc 0 L)) :=
    hη_lip.continuousOn.aemeasurable measurableSet_Icc
  ext s hs
  rw [arcLengthMeasure_def,
    paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hγ.le hγ.continuousOn
      hγ.boundedVariationOn,
    Measure.map_apply_of_aemeasurable hη_aem hs,
    curveArcLengthMeasure_def, Measure.restrict_apply hs, ← hη_img]
  let g : ℝ → ℝ≥0∞ := (η' ⁻¹' s).indicator 1
  have hg_meas : Measurable g :=
    measurable_const.indicator (hs.preimage hη'_cont.measurable)
  have hg_eq : ∀ u ∈ Icc 0 L, g u = s.indicator (1 : ℂ → ℝ≥0∞) (η u) := fun u hu ↦ by
    by_cases hmem : η u ∈ s
    · have hmem' : u ∈ η' ⁻¹' s := by rwa [mem_preimage, hη'_eq hu]
      simp [g, hmem, hmem']
    · have hmem' : u ∉ η' ⁻¹' s := by rwa [mem_preimage, hη'_eq hu]
      simp [g, hmem, hmem']
  have hpre_eq : (volume.restrict (Icc 0 L)) (η ⁻¹' s) = ∫⁻ u in Icc 0 L, ‖deriv η u‖ₑ * g u := by
    have hset : Icc 0 L ∩ η ⁻¹' s = Icc 0 L ∩ η' ⁻¹' s := by
      ext u
      simp only [mem_inter_iff, mem_preimage]
      exact and_congr_right fun hu ↦ by rw [hη'_eq hu]
    rw [Measure.restrict_apply' measurableSet_Icc, inter_comm, hset, inter_comm,
      ← Measure.restrict_apply' measurableSet_Icc,
      ← lintegral_indicator_one (hs.preimage hη'_cont.measurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_speed] with u hu
    simp [g, hu]
  have harea := hη_lip.lintegral_enorm_deriv_mul_eq_lintegral_tsum hg_meas
  rw [hpre_eq, harea, Measure.euclideanHausdorffMeasure_one]
  have hnull_pt : (μH[1] : Measure ℂ) {η 0} = 0 :=
    (Measure.nullSingletonClass_hausdorff ℂ zero_lt_one).measure_singleton (η 0)
  have hae_ne : ∀ᵐ y ∂(μH[1] : Measure ℂ), y ≠ η 0 := by
    rw [ae_iff]
    simpa using hnull_pt
  have htsum_ae :
      (fun y ↦ ∑' u : ↥(Icc 0 L ∩ η ⁻¹' {y}), g u) =ᵐ[μH[1]]
        (s ∩ η '' Icc 0 L).indicator 1 := by
    filter_upwards [hae_ne] with y hy0
    by_cases hymem : y ∈ η '' Icc 0 L
    · rcases hymem with ⟨u₀, hu₀, rfl⟩
      have hu₀_lt : u₀ < L := lt_of_le_of_ne hu₀.2 fun hL ↦ hy0 (by rw [hL, ← hη_closed])
      have hfib : Icc 0 L ∩ η ⁻¹' {η u₀} = {u₀} := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨hu, hEq⟩
          have hu_lt : u < L := lt_of_le_of_ne hu.2 fun hL ↦ hy0 (by rw [← hEq, hL, ← hη_closed])
          exact hη_inj ⟨hu.1, hu_lt⟩ ⟨hu₀.1, hu₀_lt⟩ hEq
        · rintro rfl; exact ⟨hu₀, rfl⟩
      have hsub : Subsingleton ↥(Icc 0 L ∩ η ⁻¹' {η u₀}) := by
        rw [hfib]; infer_instance
      have hu₀_fib : (⟨u₀, hu₀, rfl⟩ : ↥(Icc 0 L ∩ η ⁻¹' {η u₀})) ∈ Set.univ := Set.mem_univ _
      rw [tsum_eq_single (⟨u₀, hu₀, rfl⟩ : ↥(Icc 0 L ∩ η ⁻¹' {η u₀}))
        (fun x hx ↦ (hx (Subsingleton.elim x _)).elim)]
      rw [hg_eq u₀ hu₀]
      by_cases hs' : η u₀ ∈ s
      · have hmem : η u₀ ∈ s ∩ η '' Icc 0 L := ⟨hs', u₀, hu₀, rfl⟩
        simp [hs', hmem]
      · simp [hs']
    · have hfib : Icc 0 L ∩ η ⁻¹' {y} = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]
        intro hu hEq
        exact hymem ⟨u, hu, hEq⟩
      have : IsEmpty ↥(Icc 0 L ∩ η ⁻¹' {y}) := by
        rw [hfib]; infer_instance
      rw [tsum_empty, indicator_of_notMem (fun h : y ∈ s ∩ η '' Icc 0 L ↦ hymem h.2)]
  rw [lintegral_congr_ae htsum_ae,
    lintegral_indicator_one
      (hs.inter ((isCompact_Icc.image_of_continuousOn hη_lip.continuousOn).isClosed.measurableSet))]

end ArcLengthEqualsHausdorff

/-! ### 3. Lavrentiev (chord-arc) curves, Ahlfors–David 1-regularity, and David's majorant -/

section LavrentievCurves

/-- Total-variation arc length of $\gamma$ between parameters $s, t \in \mathbb{R}$. -/
@[expose] noncomputable def arcLengthBetween (γ : ℝ → ℂ) (s t : ℝ) : ℝ :=
  (eVariationOn γ (Icc (min s t) (max s t))).toReal

theorem arcLengthBetween_def (γ : ℝ → ℂ) (s t : ℝ) :
    arcLengthBetween γ s t = (eVariationOn γ (Icc (min s t) (max s t))).toReal := rfl

theorem arcLengthBetween_nonneg (γ : ℝ → ℂ) (s t : ℝ) : 0 ≤ arcLengthBetween γ s t :=
  ENNReal.toReal_nonneg

@[simp]
theorem arcLengthBetween_self (γ : ℝ → ℂ) (t : ℝ) : arcLengthBetween γ t t = 0 := by
  simp only [arcLengthBetween, min_self, max_self, Icc_self]
  rw [eVariationOn.subsingleton γ subsingleton_singleton, ENNReal.toReal_zero]

theorem arcLengthBetween_comm (γ : ℝ → ℂ) (s t : ℝ) :
    arcLengthBetween γ s t = arcLengthBetween γ t s := by
  simp only [arcLengthBetween, min_comm, max_comm]

theorem arcLengthBetween_le_pathLength {γ : ℝ → ℂ} {a b s t : ℝ}
    (hγ : IsRectifiablePath γ a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    arcLengthBetween γ s t ≤ pathLength γ a b := by
  rw [arcLengthBetween_def, pathLength_def]
  exact ENNReal.toReal_mono hγ.boundedVariationOn
    (eVariationOn.mono γ (Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)))

/-- Shorter arc length along a closed curve $\gamma$ on $[a, b]$ between $s$ and $t$. -/
@[expose] noncomputable def shorterArcLength (γ : ℝ → ℂ) (a b s t : ℝ) : ℝ :=
  min (arcLengthBetween γ s t) (pathLength γ a b - arcLengthBetween γ s t)

theorem shorterArcLength_def (γ : ℝ → ℂ) (a b s t : ℝ) :
    shorterArcLength γ a b s t =
      min (arcLengthBetween γ s t) (pathLength γ a b - arcLengthBetween γ s t) := rfl

@[simp]
theorem shorterArcLength_self (γ : ℝ → ℂ) (a b t : ℝ) : shorterArcLength γ a b t t = 0 := by
  simp [shorterArcLength, pathLength_nonneg γ a b]

theorem shorterArcLength_comm (γ : ℝ → ℂ) (a b s t : ℝ) :
    shorterArcLength γ a b s t = shorterArcLength γ a b t s := by
  simp only [shorterArcLength, arcLengthBetween_comm]

theorem shorterArcLength_nonneg {γ : ℝ → ℂ} {a b s t : ℝ}
    (hγ : IsRectifiablePath γ a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    0 ≤ shorterArcLength γ a b s t :=
  le_min (arcLengthBetween_nonneg γ s t) (sub_nonneg.mpr (arcLengthBetween_le_pathLength hγ hs ht))

/-- A rectifiable Jordan curve $\gamma$ on $[a, b]$ is a Lavrentiev (chord-arc) curve if the
shorter arc length between any $\gamma(s), \gamma(t)$ is at most $C \|\gamma(s) - \gamma(t)\|$
for some uniform $C > 0$. -/
@[expose] def IsLavrentievCurve (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsRectifiableJordanCurve γ a b ∧
  ∃ C > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, shorterArcLength γ a b s t ≤ C * ‖γ s - γ t‖

/-- Explicit propositional formula for `PaperLib.SmirnovDomains.IsLavrentievCurve`. -/
theorem isLavrentievCurve_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsLavrentievCurve γ a b =
      (IsRectifiableJordanCurve γ a b ∧
        ∃ C > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, shorterArcLength γ a b s t ≤ C * ‖γ s - γ t‖) := rfl

@[grind =]
theorem isLavrentievCurve_iff (γ : ℝ → ℂ) (a b : ℝ) :
    IsLavrentievCurve γ a b ↔
      IsRectifiableJordanCurve γ a b ∧
      ∃ C > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        shorterArcLength γ a b s t ≤ C * ‖γ s - γ t‖ := Iff.rfl

theorem IsLavrentievCurve.isRectifiableJordanCurve {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsLavrentievCurve γ a b) : IsRectifiableJordanCurve γ a b := hγ.1

theorem IsLavrentievCurve.exists_chordArc_bound {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsLavrentievCurve γ a b) :
    ∃ C > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, shorterArcLength γ a b s t ≤ C * ‖γ s - γ t‖ := hγ.2

/-- Non-tautology witness: a constant curve is not a Lavrentiev curve. -/
theorem not_isLavrentievCurve_const (c : ℂ) (a b : ℝ) :
    ¬ IsLavrentievCurve (fun _ : ℝ ↦ c) a b :=
  fun h ↦ not_isJordanCurveParam_const c a b h.isRectifiableJordanCurve.isJordanCurveParam

/-- Along a bounded-variation path $\gamma$ on $[a, b]$, `arcLengthBetween γ s t` equals
`|θ s - θ t|` where `θ = variationOnFromTo γ (Icc a b) a`. -/
private theorem arcLengthBetween_eq_abs_sub_variationOnFromTo {γ : ℝ → ℂ} {a b s t : ℝ}
    (hbv : BoundedVariationOn γ (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    arcLengthBetween γ s t =
      |variationOnFromTo γ (Icc a b) a t - variationOnFromTo γ (Icc a b) a s| := by
  have hlbv := hbv.locallyBoundedVariationOn
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (hs.1.trans hs.2)
  rw [arcLengthBetween_def]
  have hdiff : variationOnFromTo γ (Icc a b) a (max s t) -
      variationOnFromTo γ (Icc a b) a (min s t) =
      (eVariationOn γ (Icc (min s t) (max s t))).toReal := by
    have hsub := variationOnFromTo.sub_right hlbv ha
      (⟨hs.1.trans (le_max_left s t), max_le hs.2 ht.2⟩ : max s t ∈ Icc a b)
      (⟨le_min hs.1 ht.1, (min_le_left s t).trans hs.2⟩ : min s t ∈ Icc a b)
    rw [hsub, variationOnFromTo.eq_of_le _ _ (min_le_max (a := s) (b := t)),
      inter_eq_right.mpr (Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2))]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst] at hdiff ⊢
    rw [← hdiff, abs_of_nonneg (hdiff ▸ ENNReal.toReal_nonneg)]
  · rw [min_eq_right hts, max_eq_left hts] at hdiff ⊢
    rw [abs_sub_comm, ← hdiff, abs_of_nonneg (hdiff ▸ ENNReal.toReal_nonneg)]

/-- Every Lavrentiev (chord-arc) curve trace $\Gamma = \gamma([a, b])$ is an Ahlfors–David
$1$-regular planar set. -/
theorem isAhlforsDavidOneRegularSet_of_isLavrentievCurve {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsLavrentievCurve γ a b) :
    ∃ D : ℝ, IsAhlforsDavidOneRegularSet D (γ '' Icc a b) := by
  obtain ⟨C, hC_pos, hCA⟩ := hγ.exists_chordArc_bound
  set Γ : Set ℂ := γ '' Icc a b
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  set θ : ℝ → ℝ := variationOnFromTo γ (Icc a b) a
  have hJ : IsRectifiableJordanCurve γ a b := hγ.isRectifiableJordanCurve
  have hL_pos : 0 < L := hJ.pathLength_pos
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) :=
    lipschitzOnWith_naturalParameterization_Icc hJ.le hJ.continuousOn hJ.boundedVariationOn
  have hη_img : η '' Icc 0 L = Γ :=
    hJ.boundedVariationOn.image_naturalParameterization_Icc hJ.continuousOn hJ.le
  have hθ_img : θ '' Icc a b = Icc 0 L :=
    hJ.boundedVariationOn.image_variationOnFromTo_Icc hJ.continuousOn hJ.le
  have hfac : EqOn (η ∘ θ) γ (Icc a b) := fun t ht ↦
    hJ.boundedVariationOn.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hJ.le) ht
  have hmeas_eq : arcLengthMeasure γ a b = curveArcLengthMeasure Γ :=
    arcLengthMeasure_eq_curveArcLengthMeasure hJ
  have hclosed : IsClosed Γ := hJ.isCompact_image.isClosed
  have hH_pos : (μH[1] : Measure ℂ) Γ ≠ 0 := hJ.isJordanCurve_image.hausdorffMeasure_pos.ne'
  let D : ℝ := max 4 (6 * C)
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left 4 (6 * C))
  refine ⟨D, hclosed, by simpa only [Nat.cast_one] using hH_pos, hD_pos, ?_, ?_⟩
  · -- Lower bound: `D⁻¹ * r ≤ μH[1] (Γ ∩ ball x r)`.
    intro x hx r hr hr_diam
    have h4_le_D : (4 : ℝ) ≤ D := le_max_left 4 (6 * C)
    have hDinv_le : D⁻¹ * r ^ 1 ≤ r / 4 := by
      have : D⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4_le_D
      rw [pow_one]
      linarith [mul_le_mul_of_nonneg_right this hr.le]
    refine (ENNReal.ofReal_le_ofReal hDinv_le).trans ?_
    have hex_out : ∃ y ∈ Γ, r / 3 < dist x y := by
      by_contra! hle
      have hdiam_le : Metric.ediam Γ ≤ ENNReal.ofReal (2 * (r / 3)) := by
        refine Metric.ediam_le fun u hu v hv ↦ ?_
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        calc dist u v ≤ dist u x + dist x v := dist_triangle u x v
          _ = dist x u + dist x v := by rw [dist_comm u x]
          _ ≤ r / 3 + r / 3 := add_le_add (hle u hu) (hle v hv)
          _ = 2 * (r / 3) := by ring
      have hlt : ENNReal.ofReal (2 * (r / 3)) < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
      exact (hlt.trans_le (hr_diam.trans hdiam_le)).false
    rcases hx with ⟨t₀, ht₀, rfl⟩
    obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hdist_gt⟩ := hex_out
    set u₀ : ℝ := θ t₀
    set u₁ : ℝ := θ t₁
    have hu₀ : u₀ ∈ Icc 0 L := hθ_img ▸ ⟨t₀, ht₀, rfl⟩
    have hu₁ : u₁ ∈ Icc 0 L := hθ_img ▸ ⟨t₁, ht₁, rfl⟩
    have hηu₀ : η u₀ = γ t₀ := hfac ht₀
    have hηu₁ : η u₁ = γ t₁ := hfac ht₁
    have hne_u : u₀ ≠ u₁ := fun h ↦ by
      have hEq : γ t₀ = γ t₁ := by rw [← hηu₀, ← hηu₁, h]
      rw [hEq, dist_self] at hdist_gt
      linarith
    have hsub_arc : ∃ u₂ ∈ Icc (min u₀ u₁) (max u₀ u₁),
        dist (γ t₀) (η u₂) = r / 3 ∧
        ∀ u ∈ Icc (min u₀ u₂) (max u₀ u₂), dist (γ t₀) (η u) ≤ r / 3 := by
      let f : ℝ → ℝ := fun u ↦ dist (γ t₀) (η u)
      have hf_cont : ContinuousOn f (Icc 0 L) :=
        (continuous_const.dist continuous_id).comp_continuousOn hη_lip.continuousOn
      rcases lt_or_gt_of_ne hne_u with hlt | hgt
      · let S : Set ℝ := {u ∈ Icc u₀ u₁ | r / 3 ≤ f u}
        have hS_closed : IsClosed S :=
          (hf_cont.mono (Icc_subset_Icc hu₀.1 hu₁.2)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        have hS_bdd : BddBelow S := ⟨u₀, fun _ h ↦ h.1.1⟩
        have hS_ne : S.Nonempty := ⟨u₁, ⟨hlt.le, le_rfl⟩, by simpa [f, hηu₁] using hdist_gt.le⟩
        let u₂ : ℝ := sInf S
        have hu₂_mem : u₂ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have hu₀_le_u₂ : u₀ ≤ u₂ := hu₂_mem.1.1
        have hu₂_le_u₁ : u₂ ≤ u₁ := hu₂_mem.1.2
        have hlt_all : ∀ u ∈ Ico u₀ u₂, f u < r / 3 := fun u hu ↦ by
          by_contra hge; push Not at hge
          exact hu.2.not_ge (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hu₂_le_u₁⟩, hge⟩)
        have hle_all : ∀ u ∈ Icc u₀ u₂, f u ≤ r / 3 := fun u hu ↦ by
          rcases eq_or_lt_of_le hu.2 with rfl | hult
          · have hu₀_lt_u₂ : u₀ < u₂ := lt_of_le_of_ne hu₀_le_u₂ fun h0 ↦ by
              have : r / 3 ≤ f u₀ := h0 ▸ hu₂_mem.2
              simp [f, hηu₀] at this; linarith
            have hcont_at : ContinuousWithinAt f (Icc u₀ u₂) u₂ :=
              (hf_cont.mono (Icc_subset_Icc hu₀.1 (hu₂_le_u₁.trans hu₁.2))) u₂ ⟨hu₀_le_u₂, le_rfl⟩
            have hle_nhds : ∀ᶠ u in 𝓝[Ico u₀ u₂] u₂, f u ≤ r / 3 :=
              eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_all u hu).le
            have hne_bot : (𝓝[Ico u₀ u₂] u₂).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hu₀_lt_u₂.ne]
              exact right_mem_Icc.mpr hu₀_lt_u₂.le
            exact le_of_tendsto (hcont_at.mono Ico_subset_Icc_self) hle_nhds
          · exact (hlt_all u ⟨hu.1, hult⟩).le
        exact ⟨u₂, by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hu₂_mem.1,
          le_antisymm (hle_all u₂ ⟨hu₀_le_u₂, le_rfl⟩) hu₂_mem.2,
          by rwa [min_eq_left hu₀_le_u₂, max_eq_right hu₀_le_u₂]⟩
      · let S : Set ℝ := {u ∈ Icc u₁ u₀ | r / 3 ≤ f u}
        have hS_closed : IsClosed S :=
          (hf_cont.mono (Icc_subset_Icc hu₁.1 hu₀.2)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        have hS_bdd : BddAbove S := ⟨u₀, fun _ h ↦ h.1.2⟩
        have hS_ne : S.Nonempty := ⟨u₁, ⟨le_rfl, hgt.le⟩, by simpa [f, hηu₁] using hdist_gt.le⟩
        let u₂ : ℝ := sSup S
        have hu₂_mem : u₂ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        have hu₁_le_u₂ : u₁ ≤ u₂ := hu₂_mem.1.1
        have hu₂_le_u₀ : u₂ ≤ u₀ := hu₂_mem.1.2
        have hlt_all : ∀ u ∈ Ioc u₂ u₀, f u < r / 3 := fun u hu ↦ by
          by_contra hge; push Not at hge
          exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨hu₁_le_u₂.trans hu.1.le, hu.2⟩, hge⟩)
        have hle_all : ∀ u ∈ Icc u₂ u₀, f u ≤ r / 3 := fun u hu ↦ by
          rcases eq_or_lt_of_le hu.1 with rfl | hugt
          · have hu₂_lt_u₀ : u₂ < u₀ := lt_of_le_of_ne hu₂_le_u₀ fun h0 ↦ by
              have : r / 3 ≤ f u₀ := h0 ▸ hu₂_mem.2
              simp [f, hηu₀] at this; linarith
            have hcont_at : ContinuousWithinAt f (Icc u₂ u₀) u₂ :=
              (hf_cont.mono (Icc_subset_Icc (hu₁.1.trans hu₁_le_u₂) hu₀.2)) u₂ ⟨le_rfl, hu₂_le_u₀⟩
            have hle_nhds : ∀ᶠ u in 𝓝[Ioc u₂ u₀] u₂, f u ≤ r / 3 :=
              eventually_nhdsWithin_of_forall fun u hu ↦ (hlt_all u hu).le
            have hne_bot : (𝓝[Ioc u₂ u₀] u₂).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hu₂_lt_u₀.ne]
              exact left_mem_Icc.mpr hu₂_lt_u₀.le
            exact le_of_tendsto (hcont_at.mono Ioc_subset_Icc_self) hle_nhds
          · exact (hlt_all u ⟨hugt, hu.2⟩).le
        exact ⟨u₂, by rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hu₂_mem.1,
          le_antisymm (hle_all u₂ ⟨le_rfl, hu₂_le_u₀⟩) hu₂_mem.2,
          by rwa [min_eq_right hu₂_le_u₀, max_eq_left hu₂_le_u₀]⟩
    obtain ⟨u₂, hu₂_btwn, hdist_u₂, hall_le⟩ := hsub_arc
    have hu₂ : u₂ ∈ Icc 0 L :=
      ⟨(le_min hu₀.1 hu₁.1).trans hu₂_btwn.1, hu₂_btwn.2.trans (max_le hu₀.2 hu₁.2)⟩
    set A : Set ℂ := η '' Icc (min u₀ u₂) (max u₀ u₂)
    have hA_sub_Icc : Icc (min u₀ u₂) (max u₀ u₂) ⊆ Icc 0 L :=
      Icc_subset_Icc (le_min hu₀.1 hu₂.1) (max_le hu₀.2 hu₂.2)
    have hA_conn : IsPreconnected A :=
      isPreconnected_Icc.image η (hη_lip.continuousOn.mono hA_sub_Icc)
    have hA_sub : A ⊆ Γ ∩ Metric.ball (γ t₀) r := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨hη_img ▸ ⟨u, hA_sub_Icc hu, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_comm]
      exact (hall_le u hu).trans_lt (by linarith)
    have hx_mem : γ t₀ ∈ A := ⟨u₀, ⟨min_le_left _ _, le_max_left _ _⟩, hηu₀⟩
    have hy_mem : η u₂ ∈ A := ⟨u₂, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    simp only [Nat.cast_one]
    calc ENNReal.ofReal (r / 4)
        ≤ ENNReal.ofReal (r / 3) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = edist (γ t₀) (η u₂) := by rw [edist_dist, hdist_u₂]
      _ ≤ (μH[1] : Measure ℂ) A := hA_conn.edist_le_hausdorffMeasure hx_mem hy_mem
      _ ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball (γ t₀) r) := measure_mono hA_sub
  · -- Upper bound: `μH[1] (Γ ∩ ball x r) ≤ D * r`.
    intro x hx r hr _
    rcases hx with ⟨s, hs, rfl⟩
    set u₀ : ℝ := θ s
    have hu₀ : u₀ ∈ Icc 0 L := hθ_img ▸ ⟨s, hs, rfl⟩
    have h6C_le_D : 6 * C ≤ D := le_max_right 4 (6 * C)
    have hpre_sub : Icc 0 L ∩ η ⁻¹' Metric.ball (γ s) r ⊆
        Icc (u₀ - C * r) (u₀ + C * r) ∪
          (Icc (u₀ + L - C * r) (u₀ + L + C * r) ∪
            Icc (u₀ - L - C * r) (u₀ - L + C * r)) := by
      rintro u ⟨hu, hball⟩
      have hu_img : u ∈ θ '' Icc a b := hθ_img.symm ▸ hu
      rcases hu_img with ⟨t, ht, rfl⟩
      have hηt : η (θ t) = γ t := hfac ht
      rw [mem_preimage, hηt, Metric.mem_ball, dist_comm, dist_eq_norm] at hball
      have hsh : shorterArcLength γ a b s t ≤ C * r :=
        (hCA s hs t ht).trans (mul_le_mul_of_nonneg_left hball.le hC_pos.le)
      have habs : arcLengthBetween γ s t = |θ t - u₀| :=
        arcLengthBetween_eq_abs_sub_variationOnFromTo hJ.boundedVariationOn hs ht
      rw [shorterArcLength_def, habs] at hsh
      rcases min_le_iff.mp hsh with h1 | h2
      · left
        have h' := abs_le.mp h1
        exact ⟨by linarith, by linarith⟩
      · right
        rcases le_total u₀ (θ t) with hle | hge
        · left
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
          exact ⟨by linarith, by linarith [hu.2, hu₀.1]⟩
        · right
          rw [abs_of_nonpos (sub_nonpos.mpr hge)] at h2
          exact ⟨by linarith [hu.1, hu₀.2], by linarith⟩
    have hball_meas : MeasurableSet (Metric.ball (γ s) r) := Metric.isOpen_ball.measurableSet
    have hη_aem : AEMeasurable η (volume.restrict (Icc 0 L)) :=
      hη_lip.continuousOn.aemeasurable measurableSet_Icc
    have hstep1 : (μH[1] : Measure ℂ) (Γ ∩ Metric.ball (γ s) r) =
        volume (Icc 0 L ∩ η ⁻¹' Metric.ball (γ s) r) := by
      have h1 : curveArcLengthMeasure Γ (Metric.ball (γ s) r) =
          (μH[1] : Measure ℂ) (Γ ∩ Metric.ball (γ s) r) := by
        rw [curveArcLengthMeasure_def, Measure.restrict_apply hball_meas, inter_comm]
      rw [← h1, ← hmeas_eq, arcLengthMeasure_def,
        paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hJ.le hJ.continuousOn
          hJ.boundedVariationOn,
        Measure.map_apply_of_aemeasurable hη_aem hball_meas,
        Measure.restrict_apply' measurableSet_Icc, inter_comm]
    simp only [Nat.cast_one]
    rw [hstep1]
    have hlen (c : ℝ) : volume (Icc (c - C * r) (c + C * r)) = ENNReal.ofReal (2 * C * r) := by
      rw [Real.volume_Icc]
      congr 1; ring
    calc volume (Icc 0 L ∩ η ⁻¹' Metric.ball (γ s) r)
        ≤ volume (Icc (u₀ - C * r) (u₀ + C * r) ∪
            (Icc (u₀ + L - C * r) (u₀ + L + C * r) ∪
              Icc (u₀ - L - C * r) (u₀ - L + C * r))) := measure_mono hpre_sub
      _ ≤ volume (Icc (u₀ - C * r) (u₀ + C * r)) +
          volume (Icc (u₀ + L - C * r) (u₀ + L + C * r) ∪
            Icc (u₀ - L - C * r) (u₀ - L + C * r)) := measure_union_le _ _
      _ ≤ volume (Icc (u₀ - C * r) (u₀ + C * r)) +
          (volume (Icc (u₀ + L - C * r) (u₀ + L + C * r)) +
            volume (Icc (u₀ - L - C * r) (u₀ - L + C * r))) :=
          add_le_add le_rfl (measure_union_le _ _)
      _ = ENNReal.ofReal (2 * C * r) +
          (ENNReal.ofReal (2 * C * r) + ENNReal.ofReal (2 * C * r)) := by
          rw [hlen u₀, hlen (u₀ + L), hlen (u₀ - L)]
      _ = ENNReal.ofReal (6 * C * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (D * r ^ 1) := by
          rw [pow_one]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h6C_le_D hr.le)

/-- **Guy David's two-curve uniform Cauchy majorant for bounded-variation Lavrentiev curves**
(under standard Lean axioms): for any two Lavrentiev curves $\gamma_1$ on $[a_1, b_1]$ and
$\gamma_2$ on $[a_2, b_2]$ and any $f_1 \in L^\infty(\gamma_1, ds_1)$, there exists a nonnegative
$G \in L^2(\gamma_2, ds_2) \cap L^1(\gamma_2, ds_2)$ dominating the $\varepsilon$-truncated Cauchy
contour integral $\|\int_{\gamma_1,\, |z - w| \ge \varepsilon} \frac{f_1(z)}{z - w}\,dz\|$
simultaneously for all $\varepsilon > 0$ and arc-length a.e. $w$. -/
theorem exists_integrable_majorant_truncatedCauchyIntegral_of_isLavrentievCurve
    {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ} {f₁ : ℂ → ℂ}
    (hL₁ : IsLavrentievCurve γ₁ a₁ b₁) (hL₂ : IsLavrentievCurve γ₂ a₂ b₂)
    (hf₁ : MemLp f₁ ⊤ (arcLengthMeasure γ₁ a₁ b₁)) :
    ∃ G : ℂ → ℝ,
      MemLp G 2 (arcLengthMeasure γ₂ a₂ b₂) ∧
      Integrable G (arcLengthMeasure γ₂ a₂ b₂) ∧
      (∀ w : ℂ, 0 ≤ G w) ∧
      ∀ᵐ w ∂(arcLengthMeasure γ₂ a₂ b₂), ∀ ε : ℝ, 0 < ε →
        ‖∫ u in {u ∈ Icc 0 (pathLength γ₁ a₁ b₁) |
            ε ≤ ‖naturalParameterization γ₁ (Icc a₁ b₁) a₁ u - w‖},
          deriv (naturalParameterization γ₁ (Icc a₁ b₁) a₁) u *
            (f₁ (naturalParameterization γ₁ (Icc a₁ b₁) a₁ u) /
              (naturalParameterization γ₁ (Icc a₁ b₁) a₁ u - w))‖ ≤ G w := by
  set Γ₁ : Set ℂ := γ₁ '' Icc a₁ b₁
  set Γ₂ : Set ℂ := γ₂ '' Icc a₂ b₂
  set L₁ : ℝ := pathLength γ₁ a₁ b₁
  set η₁ : ℝ → ℂ := naturalParameterization γ₁ (Icc a₁ b₁) a₁
  have hJ₁ := hL₁.isRectifiableJordanCurve
  have hJ₂ := hL₂.isRectifiableJordanCurve
  have hmeas₁ : arcLengthMeasure γ₁ a₁ b₁ = curveArcLengthMeasure Γ₁ :=
    arcLengthMeasure_eq_curveArcLengthMeasure hJ₁
  have hmeas₂ : arcLengthMeasure γ₂ a₂ b₂ = curveArcLengthMeasure Γ₂ :=
    arcLengthMeasure_eq_curveArcLengthMeasure hJ₂
  obtain ⟨D₁, hAD₁⟩ := isAhlforsDavidOneRegularSet_of_isLavrentievCurve hL₁
  obtain ⟨D₂, hAD₂⟩ := isAhlforsDavidOneRegularSet_of_isLavrentievCurve hL₂
  have hL₁_pos : 0 < L₁ := hJ₁.pathLength_pos
  have hη₁_lip : LipschitzOnWith 1 η₁ (Icc 0 L₁) :=
    lipschitzOnWith_naturalParameterization_Icc hJ₁.le hJ₁.continuousOn hJ₁.boundedVariationOn
  have hη₁_img : η₁ '' Icc 0 L₁ = Γ₁ :=
    hJ₁.boundedVariationOn.image_naturalParameterization_Icc hJ₁.continuousOn hJ₁.le
  have hη₁_inj : InjOn η₁ (Ico 0 L₁) :=
    hJ₁.boundedVariationOn.injOn_naturalParameterization_Ico hJ₁.continuousOn hJ₁.injOn hJ₁.le
  have hη₁_closed : η₁ 0 = η₁ L₁ :=
    BoundedVariationOn.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hJ₁.boundedVariationOn hJ₁.le hJ₁.closed
  have hη₁_aem : AEMeasurable η₁ (volume.restrict (Icc 0 L₁)) :=
    hη₁_lip.continuousOn.aemeasurable measurableSet_Icc
  have hsurj : SurjOn η₁ (Ico 0 L₁) Γ₁ := by
    rintro y hy
    rw [← hη₁_img] at hy
    rcases hy with ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact ⟨0, ⟨le_rfl, hL₁_pos⟩, hη₁_closed⟩
    · exact ⟨u, ⟨hu.1, hlt⟩, rfl⟩
  let invη₁ : ℂ → ℝ := Function.invFunOn η₁ (Ico 0 L₁)
  have hinv_cont : ContinuousOn invη₁ (Γ₁ \ {η₁ 0}) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro zseq z hlim
    let useq : ℕ → ℝ := fun n ↦ invη₁ (zseq n).val
    let u₀ : ℝ := invη₁ z.val
    have huseq_mem : ∀ n, useq n ∈ Icc 0 L₁ := fun n ↦
      Ico_subset_Icc_self (hsurj.mapsTo_invFunOn (zseq n).property.1)
    have hu₀_mem : u₀ ∈ Ico 0 L₁ := hsurj.mapsTo_invFunOn z.property.1
    have hη_useq : ∀ n, η₁ (useq n) = (zseq n).val := fun n ↦
      hsurj.rightInvOn_invFunOn (zseq n).property.1
    have hη_u₀ : η₁ u₀ = z.val := hsurj.rightInvOn_invFunOn z.property.1
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall huseq_mem) ?_
    intro u hu_mem hu_cl
    let η₁' : ℝ → ℂ := fun t ↦ η₁ (max 0 (min L₁ t))
    have hη₁'_cont : Continuous η₁' :=
      hη₁_lip.continuousOn.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id)) fun t ↦
          ⟨le_max_left _ _, max_le hL₁_pos.le (min_le_left _ _)⟩
    have hη₁'_eq : ∀ t ∈ Icc 0 L₁, η₁' t = η₁ t := fun t ht ↦ by
      simp [η₁', min_eq_right ht.2, max_eq_right ht.1]
    have hcl_img : MapClusterPt (η₁' u) atTop (fun n ↦ η₁' (useq n)) :=
      hu_cl.map hη₁'_cont.continuousAt tendsto_map
    have hlim_val : Tendsto (fun n ↦ η₁' (useq n)) atTop (𝓝 z.val) := by
      have hcongr : (fun n ↦ η₁' (useq n)) = fun n ↦ (zseq n).val := by
        ext n; rw [hη₁'_eq _ (huseq_mem n), hη_useq n]
      rw [hcongr]
      exact (continuous_subtypeVal.tendsto z).comp hlim
    have hη_u : η₁ u = z.val := by
      rw [← hη₁'_eq u hu_mem]
      have : (𝓝 (η₁' u) ⊓ 𝓝 z.val).NeBot :=
        Filter.NeBot.mono hcl_img (inf_le_inf_left (𝓝 (η₁' u)) hlim_val)
      exact eq_of_nhds_neBot this
    have hu_lt : u < L₁ := lt_of_le_of_ne hu_mem.2 fun hL ↦
      z.property.2 (by rw [← hη_u, hL, ← hη₁_closed]; exact mem_singleton _)
    exact hη₁_inj ⟨hu_mem.1, hu_lt⟩ hu₀_mem (hη_u.trans hη_u₀.symm)
  have hopen_sdiff : MeasurableSet (Γ₁ \ {η₁ 0}) :=
    hJ₁.isCompact_image.isClosed.measurableSet.diff (measurableSet_singleton _)
  let invη₁' : ℂ → ℝ := (Γ₁ \ {η₁ 0}).indicator invη₁
  have hinv_meas : Measurable invη₁' := by
    classical
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : invη₁' ⁻¹' U =
        ((Γ₁ \ {η₁ 0}) ∩ invη₁ ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Γ₁ \ {η₁ 0})ᶜ else ∅) := by
      ext z
      by_cases hz : z ∈ Γ₁ \ {η₁ 0}
      · simp [invη₁', hz]
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [invη₁', hz, h0]
    rw [hpre]
    obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hinv_cont U hU
    have h1 : MeasurableSet ((Γ₁ \ {η₁ 0}) ∩ invη₁ ⁻¹' U) := by
      rw [inter_comm, hV_eq]
      exact hV_open.measurableSet.inter hopen_sdiff
    have h2 : MeasurableSet (if (0 : ℝ) ∈ U then (Γ₁ \ {η₁ 0})ᶜ else ∅) := by
      split_ifs
      · exact hopen_sdiff.compl
      · exact MeasurableSet.empty
    exact h1.union h2
  let τ₁ : ℂ → ℂ := fun z ↦ deriv η₁ (invη₁' z)
  have hτ₁_meas : Measurable τ₁ := (measurable_deriv η₁).comp hinv_meas
  have hae_inv' : ∀ᵐ u ∂(volume.restrict (Icc 0 L₁)), invη₁' (η₁ u) = u := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmem : η₁ u ∈ Γ₁ \ {η₁ 0} := by
      refine ⟨hη₁_img ▸ ⟨u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
      intro h0
      exact hu.1.ne' (hη₁_inj (Ioo_subset_Ico_self hu) ⟨le_rfl, hL₁_pos⟩ h0)
    simp only [invη₁', indicator_of_mem hmem]
    exact hη₁_inj.leftInvOn_invFunOn (Ioo_subset_Ico_self hu)
  have hae_τ₁_comp : ∀ᵐ u ∂(volume.restrict (Icc 0 L₁)), τ₁ (η₁ u) = deriv η₁ u := by
    filter_upwards [hae_inv'] with u hu
    simp [τ₁, hu]
  have hparam₁ : paramArcLengthMeasure γ₁ a₁ b₁ = volume.restrict (Icc 0 L₁) :=
    paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hJ₁.le hJ₁.continuousOn
      hJ₁.boundedVariationOn
  have hae_τ₁_norm : ∀ᵐ z ∂(arcLengthMeasure γ₁ a₁ b₁), ‖τ₁ z‖ ≤ 1 := by
    rw [arcLengthMeasure_def, hparam₁]
    refine (ae_map_iff hη₁_aem (measurableSet_le hτ₁_meas.norm measurable_const)).mpr ?_
    filter_upwards [hae_τ₁_comp,
      ae_hasDerivAt_naturalParameterization_norm_eq_one hJ₁.le hJ₁.continuousOn
        hJ₁.boundedVariationOn] with u hτ hsp
    rw [hτ, hsp.2]
  set M₁ : ℝ := (eLpNorm f₁ ⊤ (arcLengthMeasure γ₁ a₁ b₁)).toReal
  have hM₁_nonneg : 0 ≤ M₁ := ENNReal.toReal_nonneg
  have hae_f₁ : ∀ᵐ z ∂(arcLengthMeasure γ₁ a₁ b₁), ‖f₁ z‖ ≤ M₁ := by
    filter_upwards [ae_le_essSup (f := fun z ↦ ‖f₁ z‖ₑ) (μ := arcLengthMeasure γ₁ a₁ b₁)] with z hz
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hf₁.aestronglyMeasurable] at hz
    simpa [M₁] using ENNReal.toReal_mono hf₁.eLpNorm_lt_top.ne hz
  let h₁ : ℂ → ℂ := fun z ↦ τ₁ z * f₁ z
  have hh₁_aem : AEStronglyMeasurable h₁ (arcLengthMeasure γ₁ a₁ b₁) :=
    hτ₁_meas.aestronglyMeasurable.mul hf₁.aestronglyMeasurable
  have hae_h₁ : ∀ᵐ z ∂(arcLengthMeasure γ₁ a₁ b₁), ‖h₁ z‖ ≤ M₁ := by
    filter_upwards [hae_τ₁_norm, hae_f₁] with z hτ hf
    calc ‖h₁ z‖ = ‖τ₁ z‖ * ‖f₁ z‖ := norm_mul _ _
      _ ≤ 1 * M₁ := mul_le_mul hτ hf (norm_nonneg _) zero_le_one
      _ = M₁ := one_mul M₁
  have hh₁_Lp : MemLp h₁ ⊤ (curveArcLengthMeasure Γ₁) :=
    hmeas₁ ▸ memLp_top_of_bound hh₁_aem M₁ hae_h₁
  obtain ⟨G, hG2, hG1, hG0, hG_ae⟩ :=
    exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
      hJ₁.isCompact_image hJ₁.isConnected_image hAD₁
      hJ₂.isCompact_image hJ₂.isConnected_image hAD₂ hh₁_Lp
  -- Add the uniform annulus constant `4 * D₁ * M₁` to absorb `{z | ε/2 < ‖z - w‖ < ε}`.
  let C_ann : ℝ := 4 * D₁ * M₁
  have hC_ann_nonneg : 0 ≤ C_ann := by
    have hD₁_pos : 0 < D₁ := hAD₁.pos_constant
    positivity
  have : IsFiniteMeasure (curveArcLengthMeasure Γ₂) := by
    rw [← hmeas₂]; exact isFiniteMeasure_arcLengthMeasure hJ₂.isRectifiablePath
  have : IsFiniteMeasure (arcLengthMeasure γ₁ a₁ b₁) :=
    isFiniteMeasure_arcLengthMeasure hJ₁.isRectifiablePath
  have : IsFiniteMeasure (curveArcLengthMeasure Γ₁) := by
    rw [← hmeas₁]; exact isFiniteMeasure_arcLengthMeasure hJ₁.isRectifiablePath
  refine ⟨fun w ↦ G w + C_ann,
    hmeas₂ ▸ (hG2.add (memLp_const C_ann)),
    hmeas₂ ▸ (hG1.add (integrable_const C_ann)),
    fun w ↦ add_nonneg (hG0 w) hC_ann_nonneg, ?_⟩
  rw [hmeas₂]
  filter_upwards [hG_ae] with w hw ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  -- Express the parametric integral over `{u ∈ [0, L₁] | ε ≤ ‖η₁ u - w‖}` against `σ_{Γ₁}`.
  let S_ge : Set ℂ := (Metric.ball w ε)ᶜ
  let S_gt : Set ℂ := (Metric.closedBall w (ε / 2))ᶜ
  let A_ann : Set ℂ := Metric.ball w ε \ Metric.closedBall w (ε / 2)
  have hS_ge_meas : MeasurableSet S_ge := Metric.isOpen_ball.measurableSet.compl
  have hS_gt_meas : MeasurableSet S_gt := Metric.isClosed_closedBall.measurableSet.compl
  have hA_meas : MeasurableSet A_ann :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hS_gt_eq : S_gt = S_ge ∪ A_ann := by
    ext z
    simp only [S_gt, S_ge, A_ann, mem_union, mem_compl_iff, Set.mem_sdiff, Metric.mem_ball,
      Metric.mem_closedBall, not_lt, not_le]
    constructor
    · intro h
      by_cases hεz : ε ≤ dist z w
      · exact Or.inl hεz
      · exact Or.inr ⟨lt_of_not_ge hεz, h⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  have hS_disj : Disjoint S_ge A_ann := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hz1 hz2.1
  have hinv_sub_aem : AEStronglyMeasurable (fun z : ℂ ↦ (z - w)⁻¹) (arcLengthMeasure γ₁ a₁ b₁) :=
    (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
  have hquot_aem : AEStronglyMeasurable (fun z ↦ h₁ z / (z - w)) (arcLengthMeasure γ₁ a₁ b₁) :=
    (hh₁_aem.mul hinv_sub_aem).congr (Filter.Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
  have hparam_eq :
      (∫ u in {u ∈ Icc 0 L₁ | ε ≤ ‖η₁ u - w‖}, deriv η₁ u * (f₁ (η₁ u) / (η₁ u - w))) =
        ∫ z in S_ge, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁) := by
    have hpre : {u ∈ Icc 0 L₁ | ε ≤ ‖η₁ u - w‖} = Icc 0 L₁ ∩ η₁ ⁻¹' S_ge := by
      ext u
      simp only [S_ge, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_ball,
        dist_eq_norm, not_lt]
    have hpre_meas : MeasurableSet (Icc 0 L₁ ∩ η₁ ⁻¹' S_ge) := by
      have hclosed : IsClosed (Icc 0 L₁ ∩ η₁ ⁻¹' S_ge) :=
        hη₁_lip.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
          Metric.isOpen_ball.isClosed_compl
      exact hclosed.measurableSet
    have hstep1 :
        ∫ u in Icc 0 L₁ ∩ η₁ ⁻¹' S_ge, deriv η₁ u * (f₁ (η₁ u) / (η₁ u - w)) =
          ∫ u in Icc 0 L₁, (S_ge.indicator (fun z ↦ h₁ z / (z - w))) (η₁ u) := by
      rw [← integral_indicator hpre_meas, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      have hae_out : ∀ᵐ u ∂volume, u ∈ Icc 0 L₁ → τ₁ (η₁ u) = deriv η₁ u :=
        (ae_restrict_iff' measurableSet_Icc).mp hae_τ₁_comp
      filter_upwards [hae_out] with u hu
      by_cases hI : u ∈ Icc 0 L₁
      · by_cases hS : η₁ u ∈ S_ge
        · have hIS : u ∈ Icc 0 L₁ ∩ η₁ ⁻¹' S_ge := ⟨hI, hS⟩
          rw [indicator_of_mem hIS, indicator_of_mem hI, indicator_of_mem hS]
          simp only [h₁, hu hI, mul_div_assoc]
        · have hIS : u ∉ Icc 0 L₁ ∩ η₁ ⁻¹' S_ge := fun h ↦ hS h.2
          rw [indicator_of_notMem hIS, indicator_of_mem hI, indicator_of_notMem hS]
      · have hIS : u ∉ Icc 0 L₁ ∩ η₁ ⁻¹' S_ge := fun h ↦ hI h.1
        rw [indicator_of_notMem hIS, indicator_of_notMem hI]
    have hstep2 :
        ∫ u in Icc 0 L₁, (S_ge.indicator (fun z ↦ h₁ z / (z - w))) (η₁ u) =
          ∫ z, S_ge.indicator (fun z ↦ h₁ z / (z - w)) z ∂(arcLengthMeasure γ₁ a₁ b₁) := by
      rw [arcLengthMeasure_def, hparam₁]
      refine (MeasureTheory.integral_map hη₁_aem ?_).symm
      have hmeas_div : AEStronglyMeasurable (fun z ↦ h₁ z / (z - w))
          (Measure.map η₁ (volume.restrict (Icc 0 L₁))) := by
        rw [← hparam₁, ← arcLengthMeasure_def]
        exact hquot_aem
      exact hmeas_div.indicator hS_ge_meas
    rw [hpre, hstep1, hstep2, integral_indicator hS_ge_meas, hmeas₁]
  -- Integrability of `h₁ z / (z - w)` on `S_ge` and `A_ann` (both at distance `≥ ε / 2` from `w`).
  have hint_gt : IntegrableOn (fun z ↦ h₁ z / (z - w)) S_gt (curveArcLengthMeasure Γ₁) := by
    rw [← hmeas₁]
    have hmeas_q : AEStronglyMeasurable (fun z ↦ h₁ z / (z - w))
        ((arcLengthMeasure γ₁ a₁ b₁).restrict S_gt) := hquot_aem.restrict
    refine (integrableOn_const (C := M₁ / (ε / 2)) (hs := (measure_lt_top _ _).ne)).mono' hmeas_q ?_
    filter_upwards [ae_restrict_of_ae hae_h₁, ae_restrict_mem hS_gt_meas] with z hz hzS
    have hdist_ge : ε / 2 ≤ ‖z - w‖ := by
      rw [← dist_eq_norm]
      exact le_of_lt (by simpa [S_gt, Metric.mem_closedBall] using hzS)
    rw [norm_div]
    exact div_le_div₀ hM₁_nonneg hz hε2 hdist_ge
  have hint_ge : IntegrableOn (fun z ↦ h₁ z / (z - w)) S_ge (curveArcLengthMeasure Γ₁) :=
    hint_gt.mono_set (hS_gt_eq ▸ subset_union_left)
  have hint_ann : IntegrableOn (fun z ↦ h₁ z / (z - w)) A_ann (curveArcLengthMeasure Γ₁) :=
    hint_gt.mono_set (hS_gt_eq ▸ subset_union_right)
  have hsplit : (∫ z in S_gt, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)) =
      (∫ z in S_ge, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)) +
        (∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)) := by
    rw [hS_gt_eq, setIntegral_union hS_disj hA_meas hint_ge hint_ann]
  have hS_ge_eq : (∫ z in S_ge, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)) =
      truncatedCauchyIntegral Γ₁ (ε / 2) h₁ w -
        ∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁) := by
    rw [truncatedCauchyIntegral_apply]
    exact eq_sub_of_add_eq hsplit.symm
  -- Bound the annulus measure `σ_{Γ₁}(A_ann) ≤ 2 * D₁ * ε`.
  have hμ_ann : (curveArcLengthMeasure Γ₁).real A_ann ≤ 2 * D₁ * ε := by
    have hD₁_pos : 0 < D₁ := hAD₁.pos_constant
    have hsub_ball :
        curveArcLengthMeasure Γ₁ A_ann ≤ (μH[1] : Measure ℂ) (Γ₁ ∩ Metric.ball w ε) := by
      rw [curveArcLengthMeasure_def, Measure.restrict_apply hA_meas, inter_comm]
      exact measure_mono (inter_subset_inter_right Γ₁ sdiff_subset)
    by_cases hne : (Γ₁ ∩ Metric.ball w ε).Nonempty
    · obtain ⟨x₀, hx₀Γ, hx₀B⟩ := hne
      have hball_sub : Γ₁ ∩ Metric.ball w ε ⊆ Γ₁ ∩ Metric.ball x₀ (2 * ε) := by
        rintro z ⟨hzΓ, hzB⟩
        refine ⟨hzΓ, ?_⟩
        rw [Metric.mem_ball] at hzB hx₀B ⊢
        calc dist z x₀ ≤ dist z w + dist w x₀ := dist_triangle z w x₀
          _ = dist z w + dist x₀ w := by rw [dist_comm w x₀]
          _ < ε + ε := add_lt_add hzB hx₀B
          _ = 2 * ε := by ring
      have hmeas_le : curveArcLengthMeasure Γ₁ A_ann ≤ ENNReal.ofReal (2 * D₁ * ε) := by
        by_cases h2ε : ENNReal.ofReal (2 * ε) ≤ Metric.ediam Γ₁
        · have hub := hAD₁.upper_bound hx₀Γ (by positivity : 0 < 2 * ε) h2ε
          simp only [Nat.cast_one, pow_one] at hub
          rw [show D₁ * (2 * ε) = 2 * D₁ * ε by ring] at hub
          exact hsub_ball.trans ((measure_mono hball_sub).trans hub)
        · push Not at h2ε
          have htot := hausdorffMeasure_le_mul_diam_of_isCompact_isAhlforsDavidOneRegularSet
            hJ₁.isCompact_image hAD₁
          have hdiam_le : Metric.diam Γ₁ ≤ 2 * ε := by
            rw [Metric.diam]
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2ε.le).trans
              (ENNReal.toReal_ofReal (by positivity)).le
          calc curveArcLengthMeasure Γ₁ A_ann
              ≤ (μH[1] : Measure ℂ) Γ₁ := hsub_ball.trans (measure_mono inter_subset_left)
            _ ≤ ENNReal.ofReal (D₁ * Metric.diam Γ₁) := htot
            _ ≤ ENNReal.ofReal (2 * D₁ * ε) :=
                ENNReal.ofReal_le_ofReal (by nlinarith [hD₁_pos, hdiam_le])
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, measure_empty] at hsub_ball
      have h0 : curveArcLengthMeasure Γ₁ A_ann = 0 := le_antisymm hsub_ball bot_le
      rw [Measure.real, h0, ENNReal.toReal_zero]
      positivity
  -- Bound the annulus integral `‖∫_{A_ann} h₁ z / (z - w) dσ_{Γ₁}‖ ≤ 4 * D₁ * M₁ = C_ann`.
  have hann_bd : ‖∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)‖ ≤ C_ann := by
    have hnorm_ae : ∀ᵐ z ∂((curveArcLengthMeasure Γ₁).restrict A_ann),
        ‖h₁ z / (z - w)‖ ≤ M₁ / (ε / 2) := by
      have hae_h₁' : ∀ᵐ z ∂(curveArcLengthMeasure Γ₁), ‖h₁ z‖ ≤ M₁ := hmeas₁ ▸ hae_h₁
      filter_upwards [ae_restrict_of_ae hae_h₁', ae_restrict_mem hA_meas] with z hz hzA
      have hdist_ge : ε / 2 ≤ ‖z - w‖ := by
        rw [← dist_eq_norm]
        exact le_of_lt (by simpa [A_ann, Metric.mem_closedBall] using hzA.2)
      rw [norm_div]
      exact div_le_div₀ hM₁_nonneg hz hε2 hdist_ge
    calc ‖∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)‖
        ≤ ∫ z in A_ann, ‖h₁ z / (z - w)‖ ∂(curveArcLengthMeasure Γ₁) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in A_ann, (M₁ / (ε / 2)) ∂(curveArcLengthMeasure Γ₁) :=
          integral_mono_ae hint_ann.norm
            (integrableOn_const (hs := (measure_lt_top _ _).ne)) hnorm_ae
      _ = (curveArcLengthMeasure Γ₁).real A_ann * (M₁ / (ε / 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * D₁ * ε) * (M₁ / (ε / 2)) :=
          mul_le_mul_of_nonneg_right hμ_ann (by positivity)
      _ = C_ann := by
          dsimp only [C_ann]
          field_simp [hε.ne']
          ring
  rw [hparam_eq, hS_ge_eq]
  calc ‖truncatedCauchyIntegral Γ₁ (ε / 2) h₁ w -
        ∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)‖
      ≤ ‖truncatedCauchyIntegral Γ₁ (ε / 2) h₁ w‖ +
          ‖∫ z in A_ann, h₁ z / (z - w) ∂(curveArcLengthMeasure Γ₁)‖ := norm_sub_le _ _
    _ ≤ G w + C_ann := add_le_add (hw (ε / 2) hε2) hann_bd

end LavrentievCurves

/-! ### 4. Cauchy–Goursat theorem for bounded-variation rectifiable Jordan curves -/

section CauchyGoursat

/-- **Cauchy–Goursat theorem for bounded-variation rectifiable Jordan curves** (under standard Lean
axioms): if $\gamma$ is a bounded-variation rectifiable Jordan curve on $[a, b]$ whose filled hull
$\overline{\Omega} = \mathrm{filledHull}(\gamma([a, b]))$ is contained in an open set
$U \subseteq \mathbb{C}$, and $f : \mathbb{C} \to \mathbb{C}$ is holomorphic on $U$, then
$\int_\gamma f(z)\,dz = 0$. -/
theorem contourIntegral_eq_zero_of_isRectifiableJordanCurve_differentiableOn
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → ℂ}
    (hγ : IsRectifiableJordanCurve γ a b) (hU : IsOpen U)
    (hregion : TauCeti.filledHull (γ '' Icc a b) ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    contourIntegral γ a b f = 0 := by
  set L : ℝ := pathLength γ a b
  set η : ℝ → ℂ := naturalParameterization γ (Icc a b) a
  have hL_pos : 0 < L := hγ.pathLength_pos
  have hη_AC : AbsolutelyContinuousOnInterval η 0 L :=
    hγ.boundedVariationOn.absolutelyContinuousOnInterval_naturalParameterization
      hγ.continuousOn hγ.le
  have hη_closed : η 0 = η L :=
    BoundedVariationOn.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hγ.boundedVariationOn hγ.le hγ.closed
  have hη_inj : InjOn η (Ico 0 L) :=
    hγ.boundedVariationOn.injOn_naturalParameterization_Ico hγ.continuousOn hγ.injOn hγ.le
  have hη_img : η '' uIcc 0 L = γ '' Icc a b := by
    rw [uIcc_of_le hL_pos.le]
    exact hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le
  have hreg' : TauCeti.filledHull (η '' uIcc 0 L) ⊆ U := hη_img ▸ hregion
  -- Holomorphic `f` on open `U` is `ContDiffOn ℂ 1`, hence `ContDiffOn ℝ 1`.
  have hf_c1 : ContDiffOn ℂ 1 f U := (hf.analyticOnNhd hU).contDiffOn hU.uniqueDiffOn
  have hf_c1_R : ContDiffOn ℝ 1 f U := hf_c1.restrict_scalars ℝ
  have hRe_c1 : ContDiffOn ℝ 1 (fun z ↦ (f z).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hf_c1_R
  have hIm_c1 : ContDiffOn ℝ 1 (fun z ↦ (f z).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hf_c1_R
  -- Cauchy–Riemann equations: `curl (Re f) (-Im f) = 0` and `curl (Im f) (Re f) = 0` on `U`.
  have hCR : ∀ z ∈ U,
      TauCeti.Green.curl (fun w ↦ (f w).re) (fun w ↦ -(f w).im) z = 0 ∧
      TauCeti.Green.curl (fun w ↦ (f w).im) (fun w ↦ (f w).re) z = 0 := by
    intro z hz
    have hfd_C : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)) z :=
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt
    have hfd_R : HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) z :=
      hfd_C.restrictScalars ℝ
    have hfd_re : fderiv ℝ (fun w ↦ (f w).re) z =
        Complex.reCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) :=
      (Complex.reCLM.hasFDerivAt.comp z hfd_R).fderiv
    have hfd_im : fderiv ℝ (fun w ↦ (f w).im) z =
        Complex.imCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) :=
      (Complex.imCLM.hasFDerivAt.comp z hfd_R).fderiv
    have hfd_neg_im : fderiv ℝ (fun w ↦ -(f w).im) z = -(fderiv ℝ (fun w ↦ (f w).im) z) := by
      change fderiv ℝ (-(fun w ↦ (f w).im)) z = _
      exact fderiv_neg
    constructor
    · rw [TauCeti.Green.curl, hfd_neg_im, neg_apply, hfd_im, hfd_re]
      simp [Complex.mul_re]
    · rw [TauCeti.Green.curl, hfd_re, hfd_im]
      simp [Complex.mul_im]
  -- Apply `TauCeti.Green.green_ac_jordan` to both real and imaginary parts.
  have hG1 := TauCeti.Green.green_ac_jordan hL_pos hη_AC hη_closed hη_inj hU hreg' hRe_c1 hIm_c1.neg
  have hG2 := TauCeti.Green.green_ac_jordan hL_pos hη_AC hη_closed hη_inj hU hreg' hIm_c1 hRe_c1
  have hint1 :
      ∫ u in 0..L, TauCeti.Green.circulationFun (fun w ↦ (f w).re) (fun w ↦ -(f w).im) η u = 0 := by
    rw [hG1.2.2]
    have hzero : ∫ z in TauCeti.filledHull (η '' uIcc 0 L) \ (η '' uIcc 0 L),
        TauCeti.Green.curl (fun w ↦ (f w).re) (fun w ↦ -(f w).im) z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ (hCR z (hreg' hz.1)).1
    rw [hzero, mul_zero]
  have hint2 :
      ∫ u in 0..L, TauCeti.Green.circulationFun (fun w ↦ (f w).im) (fun w ↦ (f w).re) η u = 0 := by
    rw [hG2.2.2]
    have hzero : ∫ z in TauCeti.filledHull (η '' uIcc 0 L) \ (η '' uIcc 0 L),
        TauCeti.Green.curl (fun w ↦ (f w).im) (fun w ↦ (f w).re) z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ (hCR z (hreg' hz.1)).2
    rw [hzero, mul_zero]
  have hre_eq : ∀ u : ℝ, Complex.reCLM (deriv η u • f (η u)) =
      TauCeti.Green.circulationFun (fun w ↦ (f w).re) (fun w ↦ -(f w).im) η u := fun u ↦ by
    simp [TauCeti.Green.circulationFun, Complex.mul_re]; ring
  have him_eq : ∀ u : ℝ, Complex.imCLM (deriv η u • f (η u)) =
      TauCeti.Green.circulationFun (fun w ↦ (f w).im) (fun w ↦ (f w).re) η u := fun u ↦ by
    simp [TauCeti.Green.circulationFun, Complex.mul_im]; ring
  have hint_prod : IntervalIntegrable (fun u ↦ deriv η u • f (η u)) volume 0 L := by
    have hcont_f : ContinuousOn f (η '' Icc 0 L) :=
      hf.continuousOn.mono ((TauCeti.subset_filledHull.trans hregion).trans_eq' (by
        rw [← hη_img, uIcc_of_le hL_pos.le]))
    have hcont_comp : ContinuousOn (f ∘ η) (Icc 0 L) :=
      hcont_f.comp (uIcc_of_le hL_pos.le ▸ hη_AC.continuousOn) (mapsTo_image η (Icc 0 L))
    have hbdd : ∃ M : ℝ, ∀ u ∈ Icc 0 L, ‖f (η u)‖ ≤ M :=
      isCompact_Icc.exists_bound_of_continuousOn hcont_comp
    obtain ⟨M, hM⟩ := hbdd
    have hint_η : IntegrableOn (fun u ↦ deriv η u • f (η u)) (Icc 0 L) volume := by
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M 0)).mono' ?_ ?_
      · exact (measurable_deriv η).aestronglyMeasurable.smul
          (hcont_comp.aestronglyMeasurable measurableSet_Icc)
      · filter_upwards [ae_hasDerivAt_naturalParameterization_norm_eq_one hγ.le hγ.continuousOn
          hγ.boundedVariationOn, ae_restrict_mem measurableSet_Icc] with u hu hmem
        rw [norm_smul, hu.2, one_mul]
        exact (hM u hmem).trans (le_max_left M 0)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL_pos.le).mpr hint_η
  apply Complex.ext
  · rw [contourIntegral_def, Complex.zero_re]
    change Complex.reCLM (∫ u in (0 : ℝ)..L, deriv η u • f (η u)) = 0
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint_prod]
    exact (intervalIntegral.integral_congr fun u _ ↦ hre_eq u).trans hint1
  · rw [contourIntegral_def, Complex.zero_im]
    change Complex.imCLM (∫ u in (0 : ℝ)..L, deriv η u • f (η u)) = 0
    rw [← Complex.imCLM.intervalIntegral_comp_comm hint_prod]
    exact (intervalIntegral.integral_congr fun u _ ↦ him_eq u).trans hint2

end CauchyGoursat

end PaperLib.SmirnovDomains

end
