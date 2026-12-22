/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.Analysis.Normed.BestApproximation

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Compact Metric Projections, Affine Equivariance, and Extended Moduli of Continuity

This module develops the `[0, ∞]`-valued uniform modulus of continuity between arbitrary
pseudo-metric spaces without bounded-image hypotheses, proves global continuity of Chebyshev metric
projections onto compact subsets via sequential compactness, establishes affine translation-dilation
equivariance of metric projections together with chord-midpoint diameter-segment normalization on
compact convex subsets, and bridges the extended modulus to the real-valued modulus
`Metric.modulusOfContinuityOn` when the image is metrically bounded.

## Main declarations

* `Metric.eModulusOfContinuityOn`, `Metric.eModulusOfContinuity`: extended `[0, ∞]`-valued uniform
  moduli of continuity on subsets and on the whole space.
* `Metric.edist_le_eModulusOfContinuityOn`, `Metric.edist_le_eModulusOfContinuity`,
  `Metric.ofReal_dist_le_eModulusOfContinuityOn`, `Metric.ofReal_dist_le_eModulusOfContinuity`,
  `Metric.eModulusOfContinuityOn_le_iff`, `Metric.eModulusOfContinuity_le_iff`,
  `Metric.eModulusOfContinuityOn_mono`, `Metric.eModulusOfContinuity_mono`,
  `Metric.eModulusOfContinuityOn_subset`: unconditional oscillation bounds and monotonicity.
* `Metric.uniformContinuousOn_iff_tendsto_eModulusOfContinuityOn`,
  `Metric.uniformContinuous_iff_tendsto_eModulusOfContinuity`,
  `Metric.not_uniformContinuous_of_forall_pos_exists_le_eModulusOfContinuity`,
  `Metric.not_uniformContinuous_of_forall_pos_exists_ofReal_le_eModulusOfContinuity`,
  `Metric.eModulusOfContinuityOn_eq_ofReal_modulusOfContinuityOn`,
  `Metric.eModulusOfContinuity_eq_ofReal_modulusOfContinuity`: uniform continuity criteria,
  non-uniform-continuity criteria, and bounded-image bridge to `Metric.modulusOfContinuityOn`.
* `NormedSpace.IsChebyshev.chebyshevProj_eq_self`, `NormedSpace.range_chebyshevProj`,
  `NormedSpace.dist_chebyshevProj_le_of_mem`, `NormedSpace.norm_sub_chebyshevProj_le_of_mem`,
  `NormedSpace.IsChebyshev.continuous_chebyshevProj_of_isCompact`,
  `NormedSpace.isChebyshev_of_isCompact_of_convex`,
  `NormedSpace.continuous_chebyshevProj_of_isCompact_of_convex`,
  `NormedSpace.isBounded_range_chebyshevProj_of_isCompact`,
  `NormedSpace.chebyshevProj_singleton`, `NormedSpace.uniformContinuous_chebyshevProj_singleton`,
  `NormedSpace.isChebyshev_Icc_real`, `NormedSpace.not_isChebyshev_pair_neg_one_one_real`,
  `NormedSpace.isChebyshev_closedBall_euclideanFin2`: compact Chebyshev existence, continuity,
  singleton projections, and concrete witnesses.
* `NormedSpace.infDist_affineImage`, `NormedSpace.metricProjSet_affineImage`,
  `NormedSpace.isChebyshev_affineImage_iff`, `NormedSpace.chebyshevProj_affineImage_apply`,
  `NormedSpace.chebyshevProj_affineImage_eq`,
  `NormedSpace.uniformContinuous_chebyshevProj_affineImage_iff`: affine translation-dilation
  equivariance of distances, metric projection sets, Chebyshev sets, and Chebyshev projections.
* `NormedSpace.exists_mem_norm_sub_eq_diam`, `NormedSpace.diam_pos_of_isCompact_of_nontrivial`,
  `NormedSpace.norm_sub_half_add_le_diam`, `NormedSpace.segment_half_sub_subset_affineImage`,
  `NormedSpace.chordMidpoint_mem_and_norm_sub_le_diam_and_segment_subset`,
  `NormedSpace.exists_affineImage_subset_closedBall_and_segment_subset`: compact diameter attainment
  and chord-midpoint diameter-segment normalization into the closed unit ball.

## References

* Rubén Medina, Andrés Quilis, *Non-uniformly continuous nearest point maps*, arXiv:2402.04747
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Set
open scoped ENNReal Topology

namespace Metric

/-! ### Extended uniform modulus of continuity in `ℝ≥0∞` -/

section PseudoMetricSpace

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- The **extended uniform modulus of continuity** of `F : M → N` on `S : Set M` at scale `t : ℝ`,
valued in `ℝ≥0∞`:
`ω^e_{F, S}(t) = sup {edist (F x) (F y) | x ∈ S, y ∈ S, dist x y ≤ max 0 t}`. -/
noncomputable def eModulusOfContinuityOn (F : M → N) (S : Set M) (t : ℝ) : ℝ≥0∞ :=
  sSup ((fun p : M × M ↦ edist (F p.1) (F p.2)) ''
    {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 t})

/-- Defining formula for `Metric.eModulusOfContinuityOn`. -/
theorem eModulusOfContinuityOn_def (F : M → N) (S : Set M) (t : ℝ) :
    eModulusOfContinuityOn F S t =
      sSup ((fun p : M × M ↦ edist (F p.1) (F p.2)) ''
        {p | p.1 ∈ S ∧ p.2 ∈ S ∧ dist p.1 p.2 ≤ max 0 t}) := rfl

/-- The **global extended uniform modulus of continuity** of `F : M → N` at scale `t : ℝ`,
defined as `Metric.eModulusOfContinuityOn F Set.univ t`. -/
noncomputable def eModulusOfContinuity (F : M → N) (t : ℝ) : ℝ≥0∞ :=
  eModulusOfContinuityOn F Set.univ t

/-- Defining formula for `Metric.eModulusOfContinuity`. -/
theorem eModulusOfContinuity_def (F : M → N) :
    eModulusOfContinuity F = eModulusOfContinuityOn F Set.univ := rfl

/-- Pointwise evaluation of `Metric.eModulusOfContinuity` via `Metric.eModulusOfContinuityOn`. -/
theorem eModulusOfContinuity_apply (F : M → N) (t : ℝ) :
    eModulusOfContinuity F t = eModulusOfContinuityOn F Set.univ t := rfl

/-- On the empty set, `Metric.eModulusOfContinuityOn` vanishes identically. -/
@[simp, grind =]
theorem eModulusOfContinuityOn_empty (F : M → N) (t : ℝ) :
    eModulusOfContinuityOn F ∅ t = 0 := by
  simp [eModulusOfContinuityOn_def]

/-- For a constant map, `Metric.eModulusOfContinuityOn` vanishes identically. -/
@[simp]
theorem eModulusOfContinuityOn_const (c : N) (S : Set M) (t : ℝ) :
    eModulusOfContinuityOn (fun _ : M ↦ c) S t = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨_, -, rfl⟩
  simp

/-- For a constant map, `Metric.eModulusOfContinuity` vanishes identically. -/
@[simp]
theorem eModulusOfContinuity_const (c : N) (t : ℝ) :
    eModulusOfContinuity (fun _ : M ↦ c) t = 0 :=
  eModulusOfContinuityOn_const c Set.univ t

/-- On an empty domain, `Metric.eModulusOfContinuityOn` vanishes identically. -/
@[simp, grind =]
theorem eModulusOfContinuityOn_of_isEmpty [IsEmpty M] (F : M → N) (S : Set M) (t : ℝ) :
    eModulusOfContinuityOn F S t = 0 := by
  rw [Subsingleton.elim S ∅, eModulusOfContinuityOn_empty]

/-- On an empty domain, `Metric.eModulusOfContinuity` vanishes identically. -/
@[simp, grind =]
theorem eModulusOfContinuity_of_isEmpty [IsEmpty M] (F : M → N) (t : ℝ) :
    eModulusOfContinuity F t = 0 :=
  eModulusOfContinuityOn_of_isEmpty F Set.univ t

/-- Unconditional pointwise oscillation bound `edist (F x) (F y) ≤ eModulusOfContinuityOn F S t`
whenever `x, y ∈ S` satisfy `dist x y ≤ t`. -/
theorem edist_le_eModulusOfContinuityOn {F : M → N} {S : Set M} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (hxy : dist x y ≤ t) :
    edist (F x) (F y) ≤ eModulusOfContinuityOn F S t := by
  rw [eModulusOfContinuityOn_def]
  exact le_sSup ⟨(x, y), ⟨hx, hy, hxy.trans (le_max_right 0 t)⟩, rfl⟩

/-- Unconditional global oscillation bound `edist (F x) (F y) ≤ eModulusOfContinuity F t` whenever
`dist x y ≤ t`. -/
theorem edist_le_eModulusOfContinuity {F : M → N} {x y : M} {t : ℝ} (hxy : dist x y ≤ t) :
    edist (F x) (F y) ≤ eModulusOfContinuity F t :=
  edist_le_eModulusOfContinuityOn (Set.mem_univ x) (Set.mem_univ y) hxy

/-- Pointwise `ENNReal.ofReal (dist (F x) (F y))` oscillation bound on `S`. -/
theorem ofReal_dist_le_eModulusOfContinuityOn {F : M → N} {S : Set M} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (hxy : dist x y ≤ t) :
    ENNReal.ofReal (dist (F x) (F y)) ≤ eModulusOfContinuityOn F S t := by
  rw [← edist_dist]
  exact edist_le_eModulusOfContinuityOn hx hy hxy

/-- Global `ENNReal.ofReal (dist (F x) (F y))` oscillation bound whenever `dist x y ≤ t`. -/
theorem ofReal_dist_le_eModulusOfContinuity {F : M → N} {x y : M} {t : ℝ} (hxy : dist x y ≤ t) :
    ENNReal.ofReal (dist (F x) (F y)) ≤ eModulusOfContinuity F t := by
  rw [← edist_dist]
  exact edist_le_eModulusOfContinuity hxy

/-- Upper-bound characterization of `Metric.eModulusOfContinuityOn` in the complete lattice
`ℝ≥0∞`. -/
theorem eModulusOfContinuityOn_le_iff {F : M → N} {S : Set M} {t : ℝ} {c : ℝ≥0∞} :
    eModulusOfContinuityOn F S t ≤ c ↔
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ max 0 t → edist (F x) (F y) ≤ c := by
  rw [eModulusOfContinuityOn_def, sSup_le_iff]
  constructor
  · intro h x hx y hy hxy
    exact h _ ⟨(x, y), ⟨hx, hy, hxy⟩, rfl⟩
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
    exact h x hx y hy hxy

/-- Upper-bound characterization of `Metric.eModulusOfContinuity` in `ℝ≥0∞`. -/
theorem eModulusOfContinuity_le_iff {F : M → N} {t : ℝ} {c : ℝ≥0∞} :
    eModulusOfContinuity F t ≤ c ↔
      ∀ x y : M, dist x y ≤ max 0 t → edist (F x) (F y) ≤ c := by
  rw [eModulusOfContinuity_apply, eModulusOfContinuityOn_le_iff]
  simp

/-- Clamping invariance `eModulusOfContinuityOn F S (max 0 t) = eModulusOfContinuityOn F S t`. -/
@[simp]
theorem eModulusOfContinuityOn_max_zero (F : M → N) (S : Set M) (t : ℝ) :
    eModulusOfContinuityOn F S (max 0 t) = eModulusOfContinuityOn F S t := by
  simp [eModulusOfContinuityOn_def]

/-- Scale clamping invariance `eModulusOfContinuity F (max 0 t) = eModulusOfContinuity F t`. -/
@[simp]
theorem eModulusOfContinuity_max_zero (F : M → N) (t : ℝ) :
    eModulusOfContinuity F (max 0 t) = eModulusOfContinuity F t :=
  eModulusOfContinuityOn_max_zero F Set.univ t

/-- Unconditional scale monotonicity of `Metric.eModulusOfContinuityOn F S`. -/
theorem eModulusOfContinuityOn_mono (F : M → N) (S : Set M) :
    Monotone (eModulusOfContinuityOn F S) := fun _ t₂ ht ↦
  eModulusOfContinuityOn_le_iff.mpr fun _ hx _ hy hxy ↦
    edist_le_eModulusOfContinuityOn hx hy (hxy.trans (max_le_max_left 0 ht)) |>.trans_eq
      (eModulusOfContinuityOn_max_zero F S t₂)

/-- Unconditional scale monotonicity of `Metric.eModulusOfContinuity F`. -/
theorem eModulusOfContinuity_mono (F : M → N) :
    Monotone (eModulusOfContinuity F) :=
  eModulusOfContinuityOn_mono F Set.univ

/-- Domain monotonicity of `Metric.eModulusOfContinuityOn` with respect to `S₁ ⊆ S₂`. -/
theorem eModulusOfContinuityOn_subset {F : M → N} {S₁ S₂ : Set M} (hS : S₁ ⊆ S₂) (t : ℝ) :
    eModulusOfContinuityOn F S₁ t ≤ eModulusOfContinuityOn F S₂ t :=
  eModulusOfContinuityOn_le_iff.mpr fun _ hx _ hy hxy ↦
    (edist_le_eModulusOfContinuityOn (hS hx) (hS hy) hxy).trans_eq
      (eModulusOfContinuityOn_max_zero F S₂ t)

/-- **Extended-modulus uniform continuity criterion on subsets**: a map `F : M → N` between
pseudo-metric spaces is uniformly continuous on `S` if and only if
`eModulusOfContinuityOn F S t → 0` as `t → 0⁺` in `ℝ≥0∞`. -/
theorem uniformContinuousOn_iff_tendsto_eModulusOfContinuityOn {F : M → N} {S : Set M} :
    UniformContinuousOn F S ↔ Tendsto (eModulusOfContinuityOn F S) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun huc ↦ ?_, fun hlim ↦ ?_⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact Filter.Eventually.of_forall fun _ ↦ le_top
    · have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.uniformContinuousOn_iff.mp huc (ε.toReal / 2) (half_pos hε_real)
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨δ, hδ_pos, fun t ⟨ht_ball, ht_mem⟩ ↦ ?_⟩
      have ht0 : 0 < t := ht_mem
      have ht_lt : t < δ := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using ht_ball
      change eModulusOfContinuityOn F S t ≤ ε
      rw [eModulusOfContinuityOn_le_iff, max_eq_right ht0.le]
      intro x hx y hy hxy
      have hd : dist (F x) (F y) < ε.toReal / 2 := hδ x hx y hy (hxy.trans_lt ht_lt)
      rw [edist_dist]
      exact (ENNReal.ofReal_le_ofReal (hd.le.trans (half_le_self hε_real.le))).trans_eq
        (ENNReal.ofReal_toReal hε_top)
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hmem : Set.Iio (ENNReal.ofReal ε) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually hmem)
    refine ⟨δ / 2, half_pos hδ_pos, fun x hx y hy hxy ↦ ?_⟩
    have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
    have hhalf_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
      linarith
    have hmod_lt : eModulusOfContinuityOn F S (δ / 2) < ENNReal.ofReal ε :=
      hδ ⟨hhalf_ball, hhalf_pos⟩
    have hed : ENNReal.ofReal (dist (F x) (F y)) < ENNReal.ofReal ε :=
      (ofReal_dist_le_eModulusOfContinuityOn hx hy hxy.le).trans_lt hmod_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hed

/-- **Global extended-modulus uniform continuity criterion**: `F : M → N` is uniformly continuous
if and only if `eModulusOfContinuity F t → 0` as `t → 0⁺` in `ℝ≥0∞`. -/
theorem uniformContinuous_iff_tendsto_eModulusOfContinuity {F : M → N} :
    UniformContinuous F ↔ Tendsto (eModulusOfContinuity F) (𝓝[>] 0) (𝓝 0) := by
  rw [← uniformContinuousOn_univ, eModulusOfContinuity_def]
  exact uniformContinuousOn_iff_tendsto_eModulusOfContinuityOn

/-- **Non-uniform-continuity criterion via `Metric.eModulusOfContinuity`**: if there exists
`c : ℝ≥0∞` with `0 < c` such that arbitrarily small positive scales `t` satisfy
`c ≤ eModulusOfContinuity F t`, then `F` is not uniformly continuous. -/
theorem not_uniformContinuous_of_forall_pos_exists_le_eModulusOfContinuity
    {F : M → N} {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ δ > 0, ∃ t, 0 < t ∧ t < δ ∧ c ≤ eModulusOfContinuity F t) :
    ¬ UniformContinuous F := by
  intro huc
  obtain ⟨ε, hε0, hεc⟩ := exists_between hc
  have htend := uniformContinuous_iff_tendsto_eModulusOfContinuity.mp huc
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htend.eventually (Iio_mem_nhds hε0))
  obtain ⟨t, ht0, htδ, hct⟩ := h δ hδ_pos
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
  exact (hct.trans_lt (hδ ⟨ht_ball, ht0⟩)).not_gt hεc

/-- Real-threshold companion to
`Metric.not_uniformContinuous_of_forall_pos_exists_le_eModulusOfContinuity`: if `0 < c` in `ℝ` and
arbitrarily small positive scales `t` satisfy `ENNReal.ofReal c ≤ eModulusOfContinuity F t`, then
`F` is not uniformly continuous. -/
theorem not_uniformContinuous_of_forall_pos_exists_ofReal_le_eModulusOfContinuity
    {F : M → N} {c : ℝ} (hc : 0 < c)
    (h : ∀ δ > 0, ∃ t, 0 < t ∧ t < δ ∧ ENNReal.ofReal c ≤ eModulusOfContinuity F t) :
    ¬ UniformContinuous F :=
  not_uniformContinuous_of_forall_pos_exists_le_eModulusOfContinuity (ENNReal.ofReal_pos.mpr hc) h

end PseudoMetricSpace

section BoundedRangeBridge

variable {M E : Type*} [PseudoMetricSpace M] [SeminormedAddCommGroup E]

/-- **Bounded-image bridge to `Metric.modulusOfContinuityOn`**: when `F '' S` is metrically bounded
in a seminormed group `E`, `Metric.eModulusOfContinuityOn F S t` equals the canonical embedding of
`Metric.modulusOfContinuityOn F S t` into `ℝ≥0∞`. -/
theorem eModulusOfContinuityOn_eq_ofReal_modulusOfContinuityOn {F : M → E} {S : Set M}
    (hf : Bornology.IsBounded (F '' S)) (t : ℝ) :
    eModulusOfContinuityOn F S t = ENNReal.ofReal (modulusOfContinuityOn F S t) := by
  obtain ⟨R, hR⟩ := hf.subset_closedBall 0
  have hc_le : eModulusOfContinuityOn F S t ≤ ENNReal.ofReal (2 * max 0 R) := by
    rw [eModulusOfContinuityOn_le_iff]
    intro x hx y hy _
    have hxR : ‖F x‖ ≤ max 0 R :=
      (mem_closedBall_zero_iff.mp (hR (mem_image_of_mem F hx))).trans (le_max_right 0 R)
    have hyR : ‖F y‖ ≤ max 0 R :=
      (mem_closedBall_zero_iff.mp (hR (mem_image_of_mem F hy))).trans (le_max_right 0 R)
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (by linarith [norm_sub_le (F x) (F y)])
  have hc_top : eModulusOfContinuityOn F S t ≠ ⊤ :=
    (hc_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · rw [eModulusOfContinuityOn_le_iff]
    intro x hx y hy hxy
    rw [edist_dist, dist_eq_norm]
    have hle : ‖F x - F y‖ ≤ modulusOfContinuityOn F S (max 0 t) :=
      norm_sub_le_modulusOfContinuityOn hf hx hy hxy
    have heq : modulusOfContinuityOn F S (max 0 t) = modulusOfContinuityOn F S t := by
      simp [modulusOfContinuityOn_def]
    exact ENNReal.ofReal_le_ofReal (hle.trans_eq heq)
  · rw [ENNReal.ofReal_le_iff_le_toReal hc_top,
      modulusOfContinuityOn_le_iff hf ENNReal.toReal_nonneg]
    intro x hx y hy hxy
    have hed : ENNReal.ofReal ‖F x - F y‖ ≤ eModulusOfContinuityOn F S t := by
      simpa only [dist_eq_norm, eModulusOfContinuityOn_max_zero] using
        ofReal_dist_le_eModulusOfContinuityOn (F := F) hx hy hxy
    exact (ENNReal.ofReal_le_iff_le_toReal hc_top).mp hed

/-- Whole-space bounded-range bridge between `Metric.eModulusOfContinuity` and
`Metric.modulusOfContinuity`. -/
theorem eModulusOfContinuity_eq_ofReal_modulusOfContinuity {F : M → E}
    (hf : Bornology.IsBounded (Set.range F)) (t : ℝ) :
    eModulusOfContinuity F t = ENNReal.ofReal (modulusOfContinuity F t) := by
  have hf_univ : Bornology.IsBounded (F '' (Set.univ : Set M)) := by rwa [Set.image_univ]
  rw [eModulusOfContinuity_apply, modulusOfContinuity_apply]
  exact eModulusOfContinuityOn_eq_ofReal_modulusOfContinuityOn hf_univ t

end BoundedRangeBridge

end Metric

namespace NormedSpace

/-! ### Compact Chebyshev existence, continuity, and singleton metric projections -/

section PseudoMetricCompact

variable {M : Type*} [PseudoMetricSpace M]

/-- On any Chebyshev subset `K` of a pseudo-metric space `M`, `chebyshevProj hcheb` fixes every
point of `K`. -/
theorem IsChebyshev.chebyshevProj_eq_self {K : Set M} (hcheb : IsChebyshev K) {x : M}
    (hx : x ∈ K) :
    chebyshevProj hcheb x = x :=
  (chebyshevProj_eq_iff hcheb).mpr (self_mem_metricProjSet hx)

/-- For any Chebyshev subset `K` of a pseudo-metric space `M`, the range of `chebyshevProj hcheb`
equals `K`. -/
@[simp]
theorem range_chebyshevProj {K : Set M} (hcheb : IsChebyshev K) :
    Set.range (chebyshevProj hcheb) = K :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr (chebyshevProj_mem hcheb))
    fun y hy ↦ ⟨y, hcheb.chebyshevProj_eq_self hy⟩

/-- Pointwise best-approximation inequality `dist x (chebyshevProj hcheb x) ≤ dist x y` with `x`
and `y` implicit. -/
theorem dist_chebyshevProj_le_of_mem {K : Set M} (hcheb : IsChebyshev K) {x y : M} (hy : y ∈ K) :
    dist x (chebyshevProj hcheb x) ≤ dist x y :=
  dist_chebyshevProj_le hcheb x hy

/-- **Continuity of the Chebyshev metric projection onto a compact Chebyshev set**: if `K : Set M`
is compact and Chebyshev in a pseudo-metric space `M`, then `chebyshevProj hcheb : M → M` is
continuous. -/
theorem IsChebyshev.continuous_chebyshevProj_of_isCompact {K : Set M} (hcheb : IsChebyshev K)
    (hK : IsCompact K) :
    Continuous (chebyshevProj hcheb) := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hfreq (φ k + 1)).choose_spec.1
  have hφ_dist : ∀ k, ε ≤ dist (chebyshevProj hcheb (u (φ k))) (chebyshevProj hcheb x) := by
    intro k
    cases k with
    | zero => exact (hfreq 0).choose_spec.2
    | succ m => exact (hfreq (φ m + 1)).choose_spec.2
  obtain ⟨y, hyK, ψ, hψ_mono, hψ_lim⟩ :=
    hK.isSeqCompact fun k ↦ chebyshevProj_mem hcheb (u (φ k))
  have hv_lim : Tendsto (fun j ↦ u (φ (ψ j))) atTop (𝓝 x) :=
    hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hdist_lhs :
      Tendsto (fun j ↦ dist (u (φ (ψ j))) (chebyshevProj hcheb (u (φ (ψ j))))) atTop
        (𝓝 (dist x y)) :=
    hv_lim.dist hψ_lim
  have hdist_rhs :
      Tendsto (fun j ↦ Metric.infDist (u (φ (ψ j))) K) atTop (𝓝 (Metric.infDist x K)) :=
    ((Metric.continuous_infDist_pt K).tendsto x).comp hv_lim
  have hdist_eq : dist x y = Metric.infDist x K := by
    refine tendsto_nhds_unique hdist_lhs ?_
    simpa only [dist_chebyshevProj_eq_infDist] using hdist_rhs
  have hy_eq : y = chebyshevProj hcheb x :=
    (eq_chebyshevProj_iff hcheb).mpr ⟨hyK, hdist_eq⟩
  rw [hy_eq] at hψ_lim
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hψ_lim) ε hε
  exact (hJ J le_rfl).not_ge (hφ_dist (ψ J))

/-- For any compact Chebyshev subset `K : Set M`, the range of `chebyshevProj hcheb` is metrically
bounded in `M`. -/
theorem isBounded_range_chebyshevProj_of_isCompact {K : Set M} (hcheb : IsChebyshev K)
    (hK : IsCompact K) :
    Bornology.IsBounded (Set.range (chebyshevProj hcheb)) := by
  rw [range_chebyshevProj]
  exact hK.isBounded

end PseudoMetricCompact

section SeminormedBestApprox

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm best-approximation inequality `‖x - chebyshevProj hcheb x‖ ≤ ‖x - y‖` with `x` and `y`
implicit. -/
theorem norm_sub_chebyshevProj_le_of_mem {K : Set E} (hcheb : IsChebyshev K) {x y : E}
    (hy : y ∈ K) :
    ‖x - chebyshevProj hcheb x‖ ≤ ‖x - y‖ :=
  norm_sub_chebyshevProj_le hcheb x hy

end SeminormedBestApprox

section StrictConvexCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Compact convex Chebyshev existence**: in a strictly convex real normed space `E`, every
nonempty compact convex subset `K : Set E` is a Chebyshev set. -/
theorem isChebyshev_of_isCompact_of_convex {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) :
    IsChebyshev K :=
  (isChebyshev_iff_isProximinal_of_convex hK_conv).mpr (hK_comp.isProximinal hK_ne)

/-- **Continuity of the Chebyshev metric projection onto a nonempty compact convex subset** of a
strictly convex real normed space. -/
theorem continuous_chebyshevProj_of_isCompact_of_convex {K : Set E} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) :
    Continuous (chebyshevProj (isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_ne)) :=
  (isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_ne).continuous_chebyshevProj_of_isCompact
    hK_comp

end StrictConvexCompact

section Singleton

variable {M : Type*} [MetricSpace M]

/-- The Chebyshev metric projection onto a singleton `{x₀}` is the constant map `fun _ ↦ x₀`. -/
@[simp, grind =]
theorem chebyshevProj_singleton {x₀ : M} (hcheb : IsChebyshev ({x₀} : Set M)) (x : M) :
    chebyshevProj hcheb x = x₀ :=
  (chebyshevProj_eq_iff hcheb).mpr (by simp)

/-- The Chebyshev metric projection onto any singleton `{x₀}` in a metric space is uniformly
continuous. -/
theorem uniformContinuous_chebyshevProj_singleton (x₀ : M) :
    UniformContinuous (chebyshevProj (isChebyshev_singleton x₀)) := by
  have heq : chebyshevProj (isChebyshev_singleton x₀) = fun _ : M ↦ x₀ := by
    ext x
    exact chebyshevProj_singleton (isChebyshev_singleton x₀) x
  rw [heq]
  exact uniformContinuous_const

end Singleton

section Witnesses

/-- Every nonempty compact interval `Set.Icc a b` (`a ≤ b`) in `ℝ` is a Chebyshev set. -/
theorem isChebyshev_Icc_real {a b : ℝ} (hab : a ≤ b) :
    IsChebyshev (Set.Icc a b) :=
  isChebyshev_of_isCompact_of_convex isCompact_Icc (convex_Icc a b) (Set.nonempty_Icc.mpr hab)

/-- **Convexity-sharpness counterexample**: the nonempty compact two-point subset `{-1, 1}` of the
strictly convex normed space `ℝ` is not Chebyshev, since both `-1` and `1` minimize distance to
`0`. -/
theorem not_isChebyshev_pair_neg_one_one_real :
    ¬ IsChebyshev ({(-1 : ℝ), 1} : Set ℝ) := by
  intro hcheb
  let K : Set ℝ := {(-1 : ℝ), 1}
  have hne : K.Nonempty := ⟨-1, by simp [K]⟩
  have hmem_neg : (-1 : ℝ) ∈ metricProjSet K 0 := by
    rw [mem_metricProjSet_iff_forall_norm_sub_le hne]
    refine ⟨by simp [K], fun z hz ↦ ?_⟩
    rcases hz with rfl | rfl <;> norm_num
  have hmem_pos : (1 : ℝ) ∈ metricProjSet K 0 := by
    rw [mem_metricProjSet_iff_forall_norm_sub_le hne]
    refine ⟨by simp [K], fun z hz ↦ ?_⟩
    rcases hz with rfl | rfl <;> norm_num
  have heq : (-1 : ℝ) = 1 := (hcheb 0).unique hmem_neg hmem_pos
  norm_num at heq

/-- **Non-polyhedral 2D compact convex nontrivial witness**: in the strictly convex Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, the closed unit disk `Metric.closedBall 0 1` is compact, convex,
nontrivial, and Chebyshev. -/
theorem isChebyshev_closedBall_euclideanFin2 :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nontrivial ∧
      IsChebyshev (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by simp
  have he₀_mem : e₀ ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    simp [e₀]
  have he₀_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := by
    intro h
    have h0 : (0 : ℝ) = 1 := by
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  exact ⟨⟨0, h0_mem, e₀, he₀_mem, he₀_ne⟩,
    isChebyshev_of_isCompact_of_convex (isCompact_closedBall 0 1) (convex_closedBall 0 1)
      ⟨0, h0_mem⟩⟩

end Witnesses

/-! ### Affine translation-dilation equivariance and diameter-segment normalization -/

section AffineEquivariance

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_affine_eq {r : ℝ} (hr : 0 < r) (c x y : E) :
    dist (r • (x - c)) (r • (y - c)) = r * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]

private lemma affine_left_inv {r : ℝ} (hr : r ≠ 0) (c y : E) :
    r⁻¹ • (r • (y - c)) + c = y := by
  rw [inv_smul_smul₀ hr, sub_add_cancel]

private lemma affine_right_inv {r : ℝ} (hr : r ≠ 0) (c z : E) :
    r • ((r⁻¹ • z + c) - c) = z := by
  rw [add_sub_cancel_right, smul_inv_smul₀ hr]

/-- Positive-dilation and translation scaling of `Metric.infDist`: for `0 < r`,
`Metric.infDist (r • (x - c)) ((fun y ↦ r • (y - c)) '' K) = r * Metric.infDist x K`. -/
theorem infDist_affineImage {K : Set E} {x c : E} {r : ℝ} (hr : 0 < r) :
    Metric.infDist (r • (x - c)) ((fun y ↦ r • (y - c)) '' K) = r * Metric.infDist x K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  · refine le_antisymm ?_ ?_
    · rw [← inv_mul_le_iff₀ hr, Metric.le_infDist hK_ne]
      intro y hy
      rw [inv_mul_le_iff₀ hr, ← dist_affine_eq hr c x y]
      exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)
    · refine (Metric.le_infDist (hK_ne.image _)).mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [dist_affine_eq hr c x y]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy) hr.le

/-- **Affine equivariance of `NormedSpace.metricProjSet`**: for `0 < r` and `c : E`,
`metricProjSet ((fun y ↦ r • (y - c)) '' K) (r • (x - c))` equals
`(fun y ↦ r • (y - c)) '' metricProjSet K x`. -/
theorem metricProjSet_affineImage {K : Set E} {x c : E} {r : ℝ} (hr : 0 < r) :
    metricProjSet ((fun y ↦ r • (y - c)) '' K) (r • (x - c)) =
      (fun y ↦ r • (y - c)) '' metricProjSet K x := by
  ext z
  simp only [mem_metricProjSet_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨y, hyK, rfl⟩, hd⟩
    rw [dist_affine_eq hr c x y, infDist_affineImage hr] at hd
    exact ⟨y, ⟨hyK, mul_left_cancel₀ hr.ne' hd⟩, rfl⟩
  · rintro ⟨y, ⟨hyK, hd⟩, rfl⟩
    exact ⟨⟨y, hyK, rfl⟩, by rw [dist_affine_eq hr c x y, infDist_affineImage hr, hd]⟩

/-- For `0 < r` and `c : E`, the affine image `(fun y ↦ r • (y - c)) '' K` is Chebyshev if and only
if `K` is Chebyshev. -/
theorem isChebyshev_affineImage_iff {K : Set E} {c : E} {r : ℝ} (hr : 0 < r) :
    IsChebyshev ((fun y ↦ r • (y - c)) '' K) ↔ IsChebyshev K := by
  rw [isChebyshev_def, isChebyshev_def]
  constructor
  · intro hK' x
    obtain ⟨w, hw, hw_uniq⟩ := hK' (r • (x - c))
    rw [metricProjSet_affineImage hr] at hw hw_uniq
    rcases hw with ⟨y, hy, rfl⟩
    refine ⟨y, hy, fun y' hy' ↦ ?_⟩
    have heq : r • (y' - c) = r • (y - c) := hw_uniq _ (Set.mem_image_of_mem _ hy')
    simpa only [affine_left_inv hr.ne'] using congrArg (fun z ↦ r⁻¹ • z + c) heq
  · intro hK z
    let x : E := r⁻¹ • z + c
    have hzx : z = r • (x - c) := (affine_right_inv hr.ne' c z).symm
    rw [hzx, metricProjSet_affineImage hr]
    obtain ⟨y, hy, hy_uniq⟩ := hK x
    refine ⟨r • (y - c), Set.mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    rw [hy_uniq y' hy']

/-- Evaluation of `NormedSpace.chebyshevProj` on an affine image at `r • (x - c)`. -/
theorem chebyshevProj_affineImage_apply {K : Set E} {c : E} {r : ℝ} (hr : 0 < r)
    (hK : IsChebyshev K) (hK' : IsChebyshev ((fun y ↦ r • (y - c)) '' K)) (x : E) :
    chebyshevProj hK' (r • (x - c)) = r • (chebyshevProj hK x - c) := by
  rw [chebyshevProj_eq_iff, metricProjSet_affineImage hr]
  exact Set.mem_image_of_mem _ (chebyshevProj_mem_metricProjSet hK x)

/-- Conjugation formula `chebyshevProj hK' z = r • (chebyshevProj hK (r⁻¹ • z + c) - c)` for the
Chebyshev metric projection onto `(fun y ↦ r • (y - c)) '' K`. -/
theorem chebyshevProj_affineImage_eq {K : Set E} {c : E} {r : ℝ} (hr : 0 < r)
    (hK : IsChebyshev K) (hK' : IsChebyshev ((fun y ↦ r • (y - c)) '' K)) (z : E) :
    chebyshevProj hK' z = r • (chebyshevProj hK (r⁻¹ • z + c) - c) := by
  conv_lhs => rw [← affine_right_inv hr.ne' c z]
  exact chebyshevProj_affineImage_apply hr hK hK' (r⁻¹ • z + c)

/-- **Uniform-continuity invariance under affine translation and positive dilation**: for `0 < r`,
`chebyshevProj hK'` is uniformly continuous if and only if `chebyshevProj hK` is uniformly
continuous. -/
theorem uniformContinuous_chebyshevProj_affineImage_iff {K : Set E} {c : E} {r : ℝ} (hr : 0 < r)
    (hK : IsChebyshev K) (hK' : IsChebyshev ((fun y ↦ r • (y - c)) '' K)) :
    UniformContinuous (chebyshevProj hK') ↔ UniformContinuous (chebyshevProj hK) := by
  have huc_fwd : UniformContinuous (fun y : E ↦ r • (y - c)) :=
    (uniformContinuous_id.sub uniformContinuous_const).const_smul r
  have huc_inv : UniformContinuous (fun z : E ↦ r⁻¹ • z + c) :=
    (uniformContinuous_id.const_smul r⁻¹).add uniformContinuous_const
  constructor
  · intro huc'
    have hcomp :
        chebyshevProj hK =
          (fun z : E ↦ r⁻¹ • z + c) ∘ chebyshevProj hK' ∘ fun x : E ↦ r • (x - c) := by
      ext x
      simp only [Function.comp_apply, chebyshevProj_affineImage_apply hr hK hK' x,
        affine_left_inv hr.ne']
    rw [hcomp]
    exact huc_inv.comp (huc'.comp huc_fwd)
  · intro huc
    have hcomp :
        chebyshevProj hK' =
          (fun y : E ↦ r • (y - c)) ∘ chebyshevProj hK ∘ fun z : E ↦ r⁻¹ • z + c := by
      ext z
      exact chebyshevProj_affineImage_eq hr hK hK' z
    rw [hcomp]
    exact huc_fwd.comp (huc.comp huc_inv)

end AffineEquivariance

section DiameterNormalization

section DiamAttainment

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Diameter attainment on compact sets**: for any nonempty compact subset `K : Set E`, there
exist `a ∈ K` and `b ∈ K` such that `‖b - a‖ = Metric.diam K`. -/
theorem exists_mem_norm_sub_eq_diam {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ a ∈ K, ∃ b ∈ K, ‖b - a‖ = Metric.diam K := by
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩ :=
    (hK_comp.prod hK_comp).exists_isMaxOn (hK_ne.prod hK_ne)
      (continuous_snd.sub continuous_fst).norm.continuousOn
  refine ⟨a, ha, b, hb, le_antisymm ?_ ?_⟩
  · simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded hb ha
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg (b - a)) fun u hu v hv ↦ ?_
    have huv : ‖u - v‖ ≤ ‖b - a‖ := isMaxOn_iff.mp hmax (v, u) ⟨hv, hu⟩
    rwa [dist_eq_norm]

end DiamAttainment

section SeminormedHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any compact subset `K : Set E`, chord endpoints `a, b ∈ K`, and `z ∈ K`, the distance from
`z` to the chord midpoint `(1 / 2 : ℝ) • (a + b)` is bounded by `Metric.diam K`. -/
theorem norm_sub_half_add_le_diam {K : Set E} (hK_comp : IsCompact K) {a b z : E}
    (ha : a ∈ K) (hb : b ∈ K) (hz : z ∈ K) :
    ‖z - (1 / 2 : ℝ) • (a + b)‖ ≤ Metric.diam K := by
  have hsplit : z - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (z - a) + (1 / 2 : ℝ) • (z - b) := by
    rw [smul_add, smul_sub, smul_sub]
    calc z - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • z - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
            norm_num
      _ = ((1 / 2 : ℝ) • z - (1 / 2 : ℝ) • a) + ((1 / 2 : ℝ) • z - (1 / 2 : ℝ) • b) := by
            rw [add_smul]; abel
  have hza : ‖z - a‖ ≤ Metric.diam K := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded hz ha
  have hzb : ‖z - b‖ ≤ Metric.diam K := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hK_comp.isBounded hz hb
  rw [hsplit]
  calc ‖(1 / 2 : ℝ) • (z - a) + (1 / 2 : ℝ) • (z - b)‖
      ≤ ‖(1 / 2 : ℝ) • (z - a)‖ + ‖(1 / 2 : ℝ) • (z - b)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖z - a‖ + (1 / 2 : ℝ) * ‖z - b‖ := by
          rw [norm_smul, norm_smul]; norm_num
    _ ≤ Metric.diam K := by linarith

private lemma convex_affineImage {K : Set E} (hK_conv : Convex ℝ K) (c : E) (r : ℝ) :
    Convex ℝ ((fun y ↦ r • (y - c)) '' K) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ u v hu hv huv
  refine ⟨u • y₁ + v • y₂, hK_conv hy₁ hy₂ hu hv huv, ?_⟩
  have hsub : (u • y₁ + v • y₂) - c = u • (y₁ - c) + v • (y₂ - c) := by
    calc (u • y₁ + v • y₂) - c = (u • y₁ + v • y₂) - (u + v) • c := by rw [huv, one_smul]
      _ = u • (y₁ - c) + v • (y₂ - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [hsub, smul_add, smul_comm r u, smul_comm r v]

/-- For any convex subset `K : Set E`, chord endpoints `a, b ∈ K`, and `r : ℝ`, setting
`c = (1 / 2 : ℝ) • (a + b)` and `w = (1 / 2 : ℝ) • (b - a)`, the symmetric segment
`segment ℝ (-(r • w)) (r • w)` lies in `(fun y ↦ r • (y - c)) '' K`. -/
theorem segment_half_sub_subset_affineImage {K : Set E} (hK_conv : Convex ℝ K) {a b : E}
    (ha : a ∈ K) (hb : b ∈ K) (r : ℝ) :
    segment ℝ (-(r • ((1 / 2 : ℝ) • (b - a)))) (r • ((1 / 2 : ℝ) • (b - a))) ⊆
      (fun y ↦ r • (y - (1 / 2 : ℝ) • (a + b))) '' K := by
  refine (convex_affineImage hK_conv _ r).segment_subset ?_ ?_
  · refine ⟨a, ha, ?_⟩
    have hac : a - (1 / 2 : ℝ) • (a + b) = -((1 / 2 : ℝ) • (b - a)) := by
      rw [smul_add, smul_sub]
      calc a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • a - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
              norm_num
        _ = -((1 / 2 : ℝ) • b - (1 / 2 : ℝ) • a) := by rw [add_smul]; abel
    dsimp only
    rw [hac, smul_neg]
  · refine ⟨b, hb, ?_⟩
    have hbc : b - (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (b - a) := by
      rw [smul_add, smul_sub]
      calc b - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • b - ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
              norm_num
        _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • a := by rw [add_smul]; abel
    dsimp only
    rw [hbc]

/-- **General chord-midpoint and symmetric-segment helper**: for compact convex `K : Set E` and any
`a, b ∈ K`, the midpoint `c = (1 / 2 : ℝ) • (a + b)` belongs to `K`, every `z ∈ K` satisfies
`‖z - c‖ ≤ Metric.diam K`, and for every `r : ℝ` the symmetric segment
`segment ℝ (-(r • w)) (r • w)` (with `w = (1 / 2 : ℝ) • (b - a)`) lies in
`(fun y ↦ r • (y - c)) '' K`. -/
theorem chordMidpoint_mem_and_norm_sub_le_diam_and_segment_subset {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {a b : E} (ha : a ∈ K) (hb : b ∈ K) :
    (1 / 2 : ℝ) • (a + b) ∈ K ∧
      (∀ z ∈ K, ‖z - (1 / 2 : ℝ) • (a + b)‖ ≤ Metric.diam K) ∧
      ∀ r : ℝ, segment ℝ (-(r • ((1 / 2 : ℝ) • (b - a)))) (r • ((1 / 2 : ℝ) • (b - a))) ⊆
        (fun y ↦ r • (y - (1 / 2 : ℝ) • (a + b))) '' K := by
  have hc_mem : (1 / 2 : ℝ) • (a + b) ∈ K := by
    rw [smul_add]
    exact hK_conv ha hb (by positivity) (by positivity) (by norm_num)
  exact ⟨hc_mem, fun _ hz ↦ norm_sub_half_add_le_diam hK_comp ha hb hz,
    segment_half_sub_subset_affineImage hK_conv ha hb⟩

end SeminormedHelpers

section DiamPos

variable {E : Type*} [NormedAddCommGroup E]

/-- Any compact nontrivial subset `K : Set E` of a normed group has strictly positive diameter
`0 < Metric.diam K`. -/
theorem diam_pos_of_isCompact_of_nontrivial {K : Set E} (hK_comp : IsCompact K)
    (hK_nt : K.Nontrivial) :
    0 < Metric.diam K := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hK_nt
  exact (dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem hK_comp.isBounded hx hy)

end DiamPos

section NormedNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Diameter-segment affine normalization into the closed unit ball**: for any compact convex
nontrivial subset `K : Set E` of a real normed space `E`, there exist `c ∈ K` and `w : E` with
`‖w‖ = Metric.diam K / 2` such that the normalized affine image
`K' = (fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K` is compact, convex, nontrivial, contains `0`,
lies in `Metric.closedBall 0 1`, and contains the symmetric segment
`segment ℝ (-(Metric.diam K)⁻¹ • w) ((Metric.diam K)⁻¹ • w)` of half-length `1 / 2`. -/
theorem exists_affineImage_subset_closedBall_and_segment_subset {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial) :
    ∃ c ∈ K, ∃ w : E,
      ‖w‖ = Metric.diam K / 2 ∧
      IsCompact ((fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K) ∧
      Convex ℝ ((fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K) ∧
      ((fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K).Nontrivial ∧
      (0 : E) ∈ (fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K ∧
      (fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K ⊆ Metric.closedBall 0 1 ∧
      segment ℝ (-(Metric.diam K)⁻¹ • w) ((Metric.diam K)⁻¹ • w) ⊆
        (fun y ↦ (Metric.diam K)⁻¹ • (y - c)) '' K ∧
      ‖(Metric.diam K)⁻¹ • w‖ = 1 / 2 := by
  have hD_pos : 0 < Metric.diam K := diam_pos_of_isCompact_of_nontrivial hK_comp hK_nt
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mem_norm_sub_eq_diam hK_comp hK_nt.nonempty
  let c : E := (1 / 2 : ℝ) • (a + b)
  let w : E := (1 / 2 : ℝ) • (b - a)
  obtain ⟨hc_mem, hc_diam, hseg⟩ :=
    chordMidpoint_mem_and_norm_sub_le_diam_and_segment_subset hK_comp hK_conv ha hb
  have hw_norm : ‖w‖ = Metric.diam K / 2 := by
    rw [show w = (1 / 2 : ℝ) • (b - a) from rfl, norm_smul, hab]
    norm_num
    ring
  have hinj : Function.Injective (fun y : E ↦ (Metric.diam K)⁻¹ • (y - c)) := by
    intro y₁ y₂ h
    simpa only [affine_left_inv (inv_ne_zero hD_pos.ne')] using
      congrArg (fun z ↦ (Metric.diam K)⁻¹⁻¹ • z + c) h
  refine ⟨c, hc_mem, w, hw_norm,
    hK_comp.image ((continuous_id.sub continuous_const).const_smul _),
    convex_affineImage hK_conv c (Metric.diam K)⁻¹,
    hK_nt.image hinj,
    ⟨c, hc_mem, by simp⟩,
    ?_,
    ?_,
    ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hD_pos)]
    exact (inv_mul_le_iff₀ hD_pos).mpr (by simpa only [mul_one] using hc_diam z hz)
  · simpa only [neg_smul] using hseg (Metric.diam K)⁻¹
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD_pos), hw_norm]
    field_simp [hD_pos.ne']

end NormedNormalization

end DiameterNormalization

end NormedSpace
