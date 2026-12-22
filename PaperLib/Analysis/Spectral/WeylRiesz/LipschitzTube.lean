/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tubular Frontier and Collar Volume Bounds for Bounded Lipschitz Domains

Quantitative `O(ε)` volume bounds for tubular closed thickenings of the frontier and inner/outer
boundary collars of bounded Lipschitz domains, together with Euclidean ball instantiations and a
unit-ball collar sharpness witness.

Locally, a bounded Lipschitz domain `Ω` is covered near `∂Ω` by finitely many affine-isometric
product cylinders `TauCeti.normalCylinder` in `WithLp 2 (ℝ × E)` over which `Ω` is the strict
epigraph of a Lipschitz graph `γ`. Inside each shortened chart cylinder, points at distance at most
`ε` from `∂Ω` lie in the vertical graph band `|z.fst - γ z.snd| ≤ (1 + K) ε`, whose product
measure equals `2 (1 + K) ε` times the tangential ball volume. Patching finitely many boundary
charts yields a linear upper bound `volume.real (Metric.cthickening ε (frontier Ω)) ≤ C * ε` on
every bounded scale `(0, R]`, from which `O(ε)` asymptotics follow for both the inner collar
`Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}` and the outer collar `Metric.thickening ε Ω \ Ω`.

## Main declarations

* `MeasureTheory.volume_graphBand`, `MeasureTheory.volume_real_graphBand`: exact Lebesgue measure
  formulas `2 * τ * volume B` for vertical bands `|z.fst - γ z.snd| ≤ τ` over `z.snd ∈ B` in
  `WithLp 2 (ℝ × E)`.
* `Bornology.IsBounded.volume_cthickening_frontier_lt_top`: finiteness of
  `volume (Metric.cthickening ε (frontier Ω))` for bounded `Ω`.
* `Set.IsLipschitzDomain.exists_volume_cthickening_frontier_le`,
  `Set.IsLipschitzDomain.isBigO_volume_cthickening_frontier`: tubular frontier volume bound
  `volume.real (Metric.cthickening ε (frontier Ω)) ≤ C * ε` on `(0, R]` and `=O[𝓝[>] 0] id`
  asymptotics for bounded Lipschitz domains.
* `Set.sdiff_infDist_frontier_subset_cthickening`,
  `Set.thickening_sdiff_subset_cthickening_frontier`: geometric inclusions of the inner and outer
  `ε`-collars into `Metric.cthickening ε (frontier Ω)`.
* `Set.IsLipschitzDomain.volume_real_sdiff_infDist_frontier`,
  `Set.IsLipschitzDomain.exists_volume_sdiff_infDist_frontier_le`,
  `Set.IsLipschitzDomain.exists_volume_sub_infDist_frontier_le`,
  `Set.IsLipschitzDomain.exists_volume_thickening_sdiff_le`,
  `Set.IsLipschitzDomain.isBigO_volume_sdiff_infDist_frontier`,
  `Set.IsLipschitzDomain.isBigO_volume_sub_infDist_frontier`,
  `Set.IsLipschitzDomain.isBigO_volume_thickening_sdiff`: inner and outer collar `O(ε)` volume
  bounds and `=O[𝓝[>] 0] id` asymptotics for bounded Lipschitz domains.
* `Set.isLipschitzDomain_ball`, `Set.ball_inter_infDist_frontier_gt_eq`,
  `MeasureTheory.volume_real_unitBall_sdiff_infDist_frontier`,
  `MeasureTheory.exists_le_volume_unitBall_sdiff_infDist_frontier`,
  `MeasureTheory.not_isLittleO_volume_unitBall_sdiff_infDist_frontier`: Euclidean ball Lipschitz
  domain instantiation `(Metric.ball x₀ r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1)))`,
  exact inner-collar characterization
  `{x ∈ ball x₀ r | ε < infDist x (∂ ball x₀ r)} = ball x₀ (r - ε)`, exact unit-ball collar volume
  `(1 - (1 - ε) ^ d) |B(0, 1)|`, and linear lower bound `c * ε ≤ ...` witnessing sharpness of the
  `O(ε)` rate.

## References

* Timon Ruben Weinmann, *The Coherent State Transform and an Application to the Hyperbolic
  Laplacian*, arXiv:2406.16657 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### Vertical Graph Bands and Tubular Frontier Volume Bounds -/

namespace MeasureTheory

section GraphBand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem measurableSet_graphBand {γ : E → ℝ} (hγ : Measurable γ) {B : Set E}
    (hB : MeasurableSet B) (τ : ℝ) :
    MeasurableSet {z : WithLp 2 (ℝ × E) | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B} := by
  have hm_fst : Measurable fun z : WithLp 2 (ℝ × E) ↦ z.fst :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
  have hm_snd : Measurable fun z : WithLp 2 (ℝ × E) ↦ z.snd :=
    (WithLp.prod_continuous_ofLp 2 ℝ E).snd.measurable
  have hm_band : MeasurableSet {z : WithLp 2 (ℝ × E) | |z.fst - γ z.snd| ≤ τ} :=
    measurableSet_Iic.preimage (continuous_abs.measurable.comp (hm_fst.sub (hγ.comp hm_snd)))
  exact hm_band.inter (hB.preimage hm_snd)

/-- **Exact volume of a vertical graph band in `WithLp 2 (ℝ × E)`.** For a measurable function
`γ : E → ℝ`, a measurable base set `B ⊆ E`, and any `τ : ℝ`, the vertical band
`{z | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B}` has Lebesgue measure `ENNReal.ofReal (2 * τ) * volume B`
(both sides vanish when `τ < 0`). -/
theorem volume_graphBand {γ : E → ℝ} (hγ : Measurable γ) {B : Set E} (hB : MeasurableSet B)
    (τ : ℝ) :
    volume {z : WithLp 2 (ℝ × E) | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B} =
      ENNReal.ofReal (2 * τ) * volume B := by
  set S : Set (WithLp 2 (ℝ × E)) := {z | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B}
  set P : Set (ℝ × E) := {p | |p.1 - γ p.2| ≤ τ ∧ p.2 ∈ B}
  have hS : MeasurableSet S := measurableSet_graphBand hγ hB τ
  have hpre : WithLp.toLp 2 ⁻¹' S = P := by
    ext ⟨t, y⟩
    simp [S, P]
  have hP : MeasurableSet P :=
    (measurableSet_Iic.preimage
      (continuous_abs.measurable.comp (measurable_fst.sub (hγ.comp measurable_snd)))).inter
      (hB.preimage measurable_snd)
  rw [← (WithLp.volume_preserving_toLp ℝ E).measure_preimage hS.nullMeasurableSet, hpre,
    show (volume : Measure (ℝ × E)) = volume.prod volume from rfl, Measure.prod_apply_symm hP]
  have hfiber : ∀ y : E,
      volume ((fun t : ℝ ↦ (t, y)) ⁻¹' P) =
        B.indicator (fun _ ↦ ENNReal.ofReal (2 * τ)) y := fun y ↦ by
    by_cases hy : y ∈ B
    · have hslice : (fun t : ℝ ↦ (t, y)) ⁻¹' P = Icc (γ y - τ) (γ y + τ) := by
        ext t
        simp only [P, mem_preimage, mem_ofPred_eq, hy, and_true, mem_Icc, abs_sub_le_iff]
        constructor <;> intro h <;> constructor <;> linarith
      rw [hslice, indicator_of_mem hy, Real.volume_Icc]
      congr 1
      ring
    · have hslice : (fun t : ℝ ↦ (t, y)) ⁻¹' P = ∅ :=
        eq_empty_of_forall_notMem fun _ ht ↦ hy ht.2
      rw [hslice, indicator_of_notMem hy, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator hB, setLIntegral_const]

/-- **Real-valued volume of a vertical graph band in `WithLp 2 (ℝ × E)`.** For `τ ≥ 0`, the
vertical band `{z | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B}` has real volume `2 * τ * volume.real B`. -/
theorem volume_real_graphBand {γ : E → ℝ} (hγ : Measurable γ) {B : Set E} (hB : MeasurableSet B)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    volume.real {z : WithLp 2 (ℝ × E) | |z.fst - γ z.snd| ≤ τ ∧ z.snd ∈ B} =
      2 * τ * volume.real B := by
  simp only [Measure.real, volume_graphBand hγ hB τ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * τ)]

end GraphBand

end MeasureTheory

namespace Bornology.IsBounded

/-- For any bounded set `Ω` in a proper metric Borel space with locally finite measure, every closed
thickening `Metric.cthickening ε (frontier Ω)` has finite measure. -/
theorem volume_cthickening_frontier_lt_top {F : Type*} [PseudoMetricSpace F] [ProperSpace F]
    [MeasurableSpace F] {μ : Measure F} [IsFiniteMeasureOnCompacts μ]
    {Ω : Set F} (hbdd : Bornology.IsBounded Ω) (ε : ℝ) :
    μ (Metric.cthickening ε (frontier Ω)) < ⊤ :=
  ((hbdd.closure.subset frontier_subset_closure).cthickening).measure_lt_top

end Bornology.IsBounded

namespace Set

section ChartBand

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite boundary cover of a compact-frontier Lipschitz domain by half-radius chart cylinders. -/
private theorem exists_half_normalCylinder_cover {Ω : Set F} (hLip : Ω.IsLipschitzDomain E)
    (hK : IsCompact (frontier Ω)) :
    ∃ (m : ℕ) (e : Fin m → F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : Fin m → E → ℝ)
      (K : Fin m → ℝ≥0) (h r : Fin m → ℝ),
      (∀ i, Ω.IsLipschitzChart (e i) (γ i) (K i) (h i) (r i)) ∧
        frontier Ω ⊆ ⋃ i, e i ⁻¹' normalCylinder (h i / 2) (r i / 2) := by
  have hpt : ∀ x : frontier Ω, ∃ (L : ℝ≥0) (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ)
      (a b : ℝ), e x = 0 ∧ Ω.IsLipschitzChart e φ L a b := by
    intro ⟨x, hx⟩
    obtain ⟨L, hAt⟩ := (isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hLip) x hx
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (isLipschitzDomainAtWith_iff Ω L x).1 hAt
    exact ⟨L, e, φ, a, b, hex, hchart.toIsLipschitzChart⟩
  choose K e γ h r hex hc using hpt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : frontier Ω ↦ e x ⁻¹' normalCylinder (h x / 2) (r x / 2))
    (fun x ↦ (isOpen_normalCylinder _ _).preimage (e x).continuous)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, by
      simpa [mem_preimage, hex ⟨x, hx⟩] using
        zero_mem_normalCylinder (E := E) (half_pos (hc ⟨x, hx⟩).height_pos)
          (half_pos (hc ⟨x, hx⟩).radius_pos)⟩
  classical
  let f : Fin t.card → frontier Ω := fun i ↦ t.equivFin.symm i
  refine ⟨t.card, fun i ↦ e (f i), fun i ↦ γ (f i), fun i ↦ K (f i),
    fun i ↦ h (f i), fun i ↦ r (f i), fun i ↦ hc (f i), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [f] using hxy⟩

/-- Inside a half-size chart cylinder, any point within distance `ε ≤ min (h / 4) (r / 4)` of a
frontier point `w ∈ frontier Ω` lies in the vertical graph band of half-width `(1 + K) * ε`. -/
private theorem mem_graphBand_of_mem_half_normalCylinder {Ω : Set F}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {K : ℝ≥0} {h r ε : ℝ}
    (hc : Ω.IsLipschitzChart e γ K h r) {x w : F}
    (hxU : e x ∈ normalCylinder (h / 2) (r / 2)) (hw : w ∈ frontier Ω) (hxw : dist x w ≤ ε)
    (hεh : ε ≤ h / 4) (hεr : ε ≤ r / 4) :
    |(e x).fst - γ (e x).snd| ≤ (1 + (K : ℝ)) * ε ∧ (e x).snd ∈ ball 0 r := by
  have hxC : -(h / 2) < (e x).fst ∧ (e x).fst < h / 2 ∧ ‖(e x).snd‖ < r / 2 :=
    mem_normalCylinder.1 hxU
  have hdist_eq : dist (e x) (e w) = dist x w := e.isometry.dist_eq x w
  have hfst_le : |(e x).fst - (e w).fst| ≤ ε := by
    have hsq : ((e x - e w).fst) ^ 2 ≤ ‖e x - e w‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖(e x - e w).snd‖]
    have habs : |(e x).fst - (e w).fst| ≤ ‖e x - e w‖ := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _), WithLp.sub_fst] at h1
    exact habs.trans (by rwa [← dist_eq_norm, hdist_eq])
  have hsnd_le : dist (e x).snd (e w).snd ≤ ε :=
    (WithLp.dist_snd_le (e x) (e w)).trans (hdist_eq.le.trans hxw)
  have hwC : e w ∈ normalCylinder h r := by
    rw [mem_normalCylinder]
    have h1 := (abs_sub_le_iff.1 hfst_le).1
    have h2 := (abs_sub_le_iff.1 hfst_le).2
    have h3 : ‖(e w).snd‖ ≤ ‖(e x).snd‖ + dist (e x).snd (e w).snd := by
      simpa [dist_eq_norm, norm_sub_rev] using
        (norm_add_le (e x).snd ((e w).snd - (e x).snd)).trans_eq' (by congr 1; abel)
    refine ⟨by linarith [hc.height_pos], by linarith [hc.height_pos],
      by linarith [hc.radius_pos]⟩
  have hw_eq : (e w).fst = γ (e w).snd := hc.fst_apply_eq_of_mem_frontier hw hwC
  have hγ_lip : |γ (e w).snd - γ (e x).snd| ≤ (K : ℝ) * ε := by
    rw [← Real.dist_eq]
    exact (hc.lipschitzWith.dist_le_mul (e w).snd (e x).snd).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) K.coe_nonneg)
  refine ⟨?_, ?_⟩
  · calc
      |(e x).fst - γ (e x).snd|
          = |((e x).fst - (e w).fst) + (γ (e w).snd - γ (e x).snd)| := by rw [hw_eq]; ring_nf
      _ ≤ |(e x).fst - (e w).fst| + |γ (e w).snd - γ (e x).snd| := abs_add_le _ _
      _ ≤ ε + (K : ℝ) * ε := add_le_add hfst_le hγ_lip
      _ = (1 + (K : ℝ)) * ε := by ring
  · rw [mem_ball, dist_zero_right]
    linarith [hxC.2.2, hc.radius_pos]

end ChartBand

section TubularVolume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

namespace IsLipschitzDomain

/-- **Tubular frontier volume bound for bounded Lipschitz domains.** If `Ω ⊆ F` is a bounded
Lipschitz domain modelled on `ℝ × E` in a finite-dimensional real inner product space, then for
every scale `R > 0` there exists `C ≥ 0` such that
`volume.real (Metric.cthickening ε (frontier Ω)) ≤ C * ε` for all `ε ∈ (0, R]`. -/
theorem exists_volume_cthickening_frontier_le {Ω : Set F} (hLip : Ω.IsLipschitzDomain E)
    (hbdd : Bornology.IsBounded Ω) :
    ∀ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) R,
      volume.real (Metric.cthickening ε (frontier Ω)) ≤ C * ε := by
  intro R hR
  rcases (frontier Ω).eq_empty_or_nonempty with hfront_empty | hfront_ne
  · refine ⟨0, le_rfl, fun ε _ ↦ ?_⟩
    simp [hfront_empty]
  · have hK : IsCompact (frontier Ω) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hbdd.closure.subset frontier_subset_closure)
    obtain ⟨m, e, γ, K, h, r, hc, hcover⟩ := exists_half_normalCylinder_cover hLip hK
    have hm_ne : Nonempty (Fin m) := by
      obtain ⟨x₀, hx₀⟩ := hfront_ne
      obtain ⟨i₀, _⟩ := mem_iUnion.1 (hcover hx₀)
      exact ⟨i₀⟩
    let U : Set F := ⋃ i : Fin m, e i ⁻¹' normalCylinder (h i / 2) (r i / 2)
    have hU_open : IsOpen U :=
      isOpen_iUnion fun i ↦ (isOpen_normalCylinder _ _).preimage (e i).continuous
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK.exists_cthickening_subset_open hU_open hcover
    let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin m ↦ min (h i) (r i)
    have hρ_pos : 0 < ρ :=
      (Finset.lt_inf'_iff _).2 fun i _ ↦ lt_min (hc i).height_pos (hc i).radius_pos
    let δ : ℝ := min δ₀ (ρ / 4)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
    let C₁ : ℝ := ∑ i : Fin m, 2 * (1 + (K i : ℝ)) * volume.real (ball (0 : E) (r i))
    have hC₁_nonneg : 0 ≤ C₁ :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    let C₂ : ℝ := volume.real (Metric.cthickening R (frontier Ω)) / δ
    have hC₂_nonneg : 0 ≤ C₂ := div_nonneg measureReal_nonneg hδ_pos.le
    refine ⟨max C₁ C₂, le_trans hC₁_nonneg (le_max_left _ _), fun ε hε ↦ ?_⟩
    rcases le_or_gt ε δ with hεδ | hδε
    · let band : Fin m → Set (WithLp 2 (ℝ × E)) := fun i ↦
        {z | |z.fst - γ i z.snd| ≤ (1 + (K i : ℝ)) * ε ∧ z.snd ∈ ball 0 (r i)}
      have hsub_band : Metric.cthickening ε (frontier Ω) ⊆ ⋃ i : Fin m, e i ⁻¹' band i := by
        intro x hx
        have hxU : x ∈ U := hδ₀_sub (cthickening_mono (hεδ.trans (min_le_left _ _)) _ hx)
        obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
        have hx_bunion := (hK.cthickening_eq_biUnion_closedBall hε.1.le).subset hx
        obtain ⟨w, hw_front, hxw⟩ := mem_iUnion₂.1 hx_bunion
        rw [mem_closedBall] at hxw
        have hρ_le : ρ ≤ min (h i) (r i) := Finset.inf'_le _ (Finset.mem_univ i)
        have hε_rho : ε ≤ ρ / 4 := hεδ.trans (min_le_right _ _)
        have hεh : ε ≤ h i / 4 := hε_rho.trans (by linarith [le_min_iff.1 hρ_le])
        have hεr : ε ≤ r i / 4 := hε_rho.trans (by linarith [le_min_iff.1 hρ_le])
        exact mem_iUnion.2 ⟨i, mem_graphBand_of_mem_half_normalCylinder (hc i) hxi hw_front
          hxw hεh hεr⟩
      have hband_vol : ∀ i : Fin m,
          volume.real (e i ⁻¹' band i) =
            2 * (1 + (K i : ℝ)) * volume.real (ball (0 : E) (r i)) * ε := fun i ↦ by
        have hS_meas : MeasurableSet (band i) :=
          MeasureTheory.measurableSet_graphBand (hc i).lipschitzWith.continuous.measurable
            measurableSet_ball _
        have hpre_eq : volume.real (e i ⁻¹' band i) = volume.real (band i) := by
          simp only [Measure.real,
            (e i).measurePreserving.measure_preimage hS_meas.nullMeasurableSet]
        rw [hpre_eq, MeasureTheory.volume_real_graphBand
          (hc i).lipschitzWith.continuous.measurable measurableSet_ball
          (by have := hε.1; positivity)]
        ring
      have hfin_union : volume (⋃ i : Fin m, e i ⁻¹' band i) ≠ ⊤ := by
        refine ne_of_lt ((measure_iUnion_fintype_le volume _).trans_lt
          (ENNReal.sum_lt_top.2 fun i _ ↦ ?_))
        have hS_meas : MeasurableSet (band i) :=
          MeasureTheory.measurableSet_graphBand (hc i).lipschitzWith.continuous.measurable
            measurableSet_ball _
        rw [(e i).measurePreserving.measure_preimage hS_meas.nullMeasurableSet,
          MeasureTheory.volume_graphBand (hc i).lipschitzWith.continuous.measurable
            measurableSet_ball _]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
      calc
        volume.real (Metric.cthickening ε (frontier Ω))
            ≤ volume.real (⋃ i : Fin m, e i ⁻¹' band i) :=
              measureReal_mono hsub_band hfin_union
        _ ≤ ∑ i : Fin m, volume.real (e i ⁻¹' band i) := measureReal_iUnion_fintype_le _
        _ = C₁ * ε := by simp_rw [hband_vol, ← Finset.sum_mul, C₁]
        _ ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le
    · calc
        volume.real (Metric.cthickening ε (frontier Ω))
            ≤ volume.real (Metric.cthickening R (frontier Ω)) :=
              measureReal_mono (cthickening_mono hε.2 _)
                (hbdd.volume_cthickening_frontier_lt_top R).ne
        _ = C₂ * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ C₂ * ε := mul_le_mul_of_nonneg_left hδε.le hC₂_nonneg
        _ ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le

/-- **Asymptotic `O(ε)` frontier-thickening volume bound.** For a bounded Lipschitz domain `Ω`,
`volume.real (Metric.cthickening ε (frontier Ω)) = O(ε)` as `ε → 0⁺`. -/
theorem isBigO_volume_cthickening_frontier {Ω : Set F} (hLip : Ω.IsLipschitzDomain E)
    (hbdd : Bornology.IsBounded Ω) :
    (fun ε : ℝ ↦ volume.real (Metric.cthickening ε (frontier Ω))) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, _, hC⟩ := hLip.exists_volume_cthickening_frontier_le hbdd 1 zero_lt_one
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Real.norm_of_nonneg measureReal_nonneg, id_eq, Real.norm_of_nonneg hε.1.le]
  exact hC ε ⟨hε.1, hε.2.le⟩

end IsLipschitzDomain

end TubularVolume

/-! ### Inner and Outer Collar Volume Asymptotics -/

section CollarInclusions

/-- On any pseudometric space, if `frontier Ω` is nonempty, the inner `ε`-collar
`Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}` is contained in
`Metric.cthickening ε (frontier Ω)`. -/
theorem sdiff_infDist_frontier_subset_cthickening {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hfront : (frontier Ω).Nonempty) (ε : ℝ) :
    Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} ⊆ Metric.cthickening ε (frontier Ω) := by
  rintro x ⟨hxΩ, hx_not⟩
  have hle : Metric.infDist x (frontier Ω) ≤ ε :=
    not_lt.1 fun hlt ↦ hx_not ⟨hxΩ, hlt⟩
  rw [cthickening_eq_iInter_thickening'']
  refine mem_iInter₂.2 fun δ hδ ↦ (mem_thickening_iff_infDist_lt hfront).2 ?_
  exact hle.trans_lt ((le_max_right 0 ε).trans_lt hδ)

/-- In any real normed vector space, the outer `ε`-collar `Metric.thickening ε Ω \ Ω` is contained
in `Metric.cthickening ε (frontier Ω)`: every segment from an interior/domain point `x ∈ Ω` to an
exterior point `y ∉ Ω` with `dist y x < ε` meets `frontier Ω` within distance `< ε` of `y`. -/
theorem thickening_sdiff_subset_cthickening_frontier {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (Ω : Set V) (ε : ℝ) :
    Metric.thickening ε Ω \ Ω ⊆ Metric.cthickening ε (frontier Ω) := by
  rintro y ⟨hy_thick, hy_not⟩
  obtain ⟨x, hxΩ, hyx⟩ := mem_thickening_iff.1 hy_thick
  let γ : ℝ → V := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let g : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) Ω - Metric.infDist (γ t) Ωᶜ
  have hg_cont : Continuous g :=
    ((continuous_infDist_pt Ω).comp hγ_cont).sub ((continuous_infDist_pt Ωᶜ).comp hγ_cont)
  have hg0 : g 0 ≤ 0 := by
    simp only [g, γ, sub_zero, one_smul, zero_smul, add_zero, infDist_zero_of_mem hxΩ, zero_sub,
      neg_nonpos, infDist_nonneg]
  have hg1 : 0 ≤ g 1 := by
    have hyc : y ∈ Ωᶜ := hy_not
    simp only [g, γ, sub_self, zero_smul, one_smul, zero_add, infDist_zero_of_mem hyc, sub_zero,
      infDist_nonneg]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0, hg1⟩
  have heq : Metric.infDist (γ t) Ω = Metric.infDist (γ t) Ωᶜ := sub_eq_zero.1 hgt
  have hzero : Metric.infDist (γ t) Ω = 0 ∧ Metric.infDist (γ t) Ωᶜ = 0 := by
    by_cases hzt : γ t ∈ Ω
    · have h1 : Metric.infDist (γ t) Ω = 0 := infDist_zero_of_mem hzt
      exact ⟨h1, heq.symm.trans h1⟩
    · have h2 : Metric.infDist (γ t) Ωᶜ = 0 := infDist_zero_of_mem hzt
      exact ⟨heq.trans h2, h2⟩
  have hfront_zt : γ t ∈ frontier Ω := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨(mem_closure_iff_infDist_zero ⟨x, hxΩ⟩).2 hzero.1,
      (mem_closure_iff_infDist_zero ⟨y, hy_not⟩).2 hzero.2⟩
  have hdist_le : dist y (γ t) ≤ ε := by
    have hsub : y - γ t = (1 - t) • (y - x) := by
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have h2 : 1 - t ≤ 1 := sub_le_self 1 ht.1
    calc
      dist y (γ t) = ‖y - γ t‖ := dist_eq_norm y (γ t)
      _ = (1 - t) * dist y x := by rw [hsub, norm_smul, Real.norm_of_nonneg h1, ← dist_eq_norm]
      _ ≤ 1 * dist y x := mul_le_mul_of_nonneg_right h2 dist_nonneg
      _ ≤ ε := by linarith
  exact mem_cthickening_of_dist_le y (γ t) ε (frontier Ω) hfront_zt hdist_le

end CollarInclusions

section CollarDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- For a bounded Lipschitz domain `Ω`, the real volume of the inner `ε`-collar
`Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}` equals the volume difference
`volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}`. -/
theorem IsLipschitzDomain.volume_real_sdiff_infDist_frontier {Ω : Set F}
    (hLip : Ω.IsLipschitzDomain E) (hbdd : Bornology.IsBounded Ω) (ε : ℝ) :
    volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}) =
      volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} := by
  have hopen_core : IsOpen {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} := by
    have heq : {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} =
        Ω ∩ (fun x ↦ Metric.infDist x (frontier Ω)) ⁻¹' Ioi ε := rfl
    rw [heq]
    exact hLip.isOpen.inter (isOpen_Ioi.preimage (continuous_infDist_pt (frontier Ω)))
  exact measureReal_sdiff (sep_subset _ _) hopen_core.measurableSet hbdd.measure_lt_top.ne

end CollarDiff

section CollarVolume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

namespace IsLipschitzDomain

/-- **Global inner-collar linear volume bound.** For a bounded Lipschitz domain `Ω` in a nontrivial
finite-dimensional real inner product space, there exists `C ≥ 0` such that
`volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}) ≤ C * ε` for all `ε > 0`. -/
theorem exists_volume_sdiff_infDist_frontier_le [Nontrivial F] {Ω : Set F}
    (hLip : Ω.IsLipschitzDomain E) (hbdd : Bornology.IsBounded Ω) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}) ≤ C * ε := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · exact ⟨0, le_rfl, fun ε _ ↦ by simp⟩
  · have hΩ_ne_univ : Ω ≠ univ := by
      rintro rfl
      obtain ⟨v, hv⟩ := exists_ne (0 : F)
      obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : F)
      have hlt := hR (mem_univ (((max R 0 + 1) / ‖v‖) • v))
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at hlt
      linarith [le_max_left R 0]
    have hfront_ne : (frontier Ω).Nonempty := nonempty_frontier_iff.2 ⟨hΩ_ne, hΩ_ne_univ⟩
    obtain ⟨C₁, hC₁_nonneg, hC₁⟩ := hLip.exists_volume_cthickening_frontier_le hbdd 1 zero_lt_one
    let C : ℝ := max C₁ (volume.real Ω)
    refine ⟨C, le_trans hC₁_nonneg (le_max_left _ _), fun ε hε ↦ ?_⟩
    rcases le_or_gt ε 1 with hε1 | h1ε
    · calc
        volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)})
            ≤ volume.real (Metric.cthickening ε (frontier Ω)) :=
              measureReal_mono (sdiff_infDist_frontier_subset_cthickening hfront_ne ε)
                (hbdd.volume_cthickening_frontier_lt_top ε).ne
        _ ≤ C₁ * ε := hC₁ ε ⟨hε, hε1⟩
        _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
    · calc
        volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)})
            ≤ volume.real Ω := measureReal_mono sdiff_subset hbdd.measure_lt_top.ne
        _ = volume.real Ω * 1 := (mul_one _).symm
        _ ≤ volume.real Ω * ε := mul_le_mul_of_nonneg_left h1ε.le measureReal_nonneg
        _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le

/-- **Global inner-collar volume-deficit bound.** For a bounded Lipschitz domain `Ω` in a
nontrivial finite-dimensional real inner product space, there exists `C ≥ 0` such that
`volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} ≤ C * ε` for all
`ε > 0`. -/
theorem exists_volume_sub_infDist_frontier_le [Nontrivial F] {Ω : Set F}
    (hLip : Ω.IsLipschitzDomain E) (hbdd : Bornology.IsBounded Ω) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
      volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ := hLip.exists_volume_sdiff_infDist_frontier_le hbdd
  refine ⟨C, hC0, fun ε hε ↦ ?_⟩
  rw [← hLip.volume_real_sdiff_infDist_frontier hbdd ε]
  exact hC ε hε

/-- **Outer-collar linear volume bound.** For a bounded Lipschitz domain `Ω` in a
finite-dimensional real inner product space and every scale `R > 0`, there exists `C ≥ 0` such that
`volume.real (Metric.thickening ε Ω \ Ω) ≤ C * ε` for all `ε ∈ (0, R]`. -/
theorem exists_volume_thickening_sdiff_le {Ω : Set F} (hLip : Ω.IsLipschitzDomain E)
    (hbdd : Bornology.IsBounded Ω) :
    ∀ R > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) R,
      volume.real (Metric.thickening ε Ω \ Ω) ≤ C * ε := by
  intro R hR
  obtain ⟨C, hC0, hC⟩ := hLip.exists_volume_cthickening_frontier_le hbdd R hR
  refine ⟨C, hC0, fun ε hε ↦ ?_⟩
  exact (measureReal_mono (thickening_sdiff_subset_cthickening_frontier Ω ε)
    (hbdd.volume_cthickening_frontier_lt_top ε).ne).trans (hC ε hε)

/-- **Asymptotic `O(ε)` inner-collar volume bound.** For a bounded Lipschitz domain `Ω` in a
nontrivial finite-dimensional real inner product space,
`volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}) = O(ε)` as `ε → 0⁺`. -/
theorem isBigO_volume_sdiff_infDist_frontier [Nontrivial F] {Ω : Set F}
    (hLip : Ω.IsLipschitzDomain E) (hbdd : Bornology.IsBounded Ω) :
    (fun ε : ℝ ↦ volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}))
      =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, _, hC⟩ := hLip.exists_volume_sdiff_infDist_frontier_le hbdd
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_of_nonneg measureReal_nonneg, id_eq, Real.norm_of_nonneg hε.le]
  exact hC ε hε

/-- **Asymptotic `O(ε)` inner-collar volume-deficit bound.** For a bounded Lipschitz domain `Ω` in
a nontrivial finite-dimensional real inner product space,
`volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)} = O(ε)` as `ε → 0⁺`. -/
theorem isBigO_volume_sub_infDist_frontier [Nontrivial F] {Ω : Set F}
    (hLip : Ω.IsLipschitzDomain E) (hbdd : Bornology.IsBounded Ω) :
    (fun ε : ℝ ↦ volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)})
      =O[𝓝[>] (0 : ℝ)] id := by
  have heq : (fun ε : ℝ ↦ volume.real Ω - volume.real {x ∈ Ω | ε < Metric.infDist x (frontier Ω)})
      = fun ε : ℝ ↦ volume.real (Ω \ {x ∈ Ω | ε < Metric.infDist x (frontier Ω)}) :=
    funext fun ε ↦ (hLip.volume_real_sdiff_infDist_frontier hbdd ε).symm
  rw [heq]
  exact hLip.isBigO_volume_sdiff_infDist_frontier hbdd

/-- **Asymptotic `O(ε)` outer-collar volume bound.** For a bounded Lipschitz domain `Ω` in a
finite-dimensional real inner product space,
`volume.real (Metric.thickening ε Ω \ Ω) = O(ε)` as `ε → 0⁺`. -/
theorem isBigO_volume_thickening_sdiff {Ω : Set F} (hLip : Ω.IsLipschitzDomain E)
    (hbdd : Bornology.IsBounded Ω) :
    (fun ε : ℝ ↦ volume.real (Metric.thickening ε Ω \ Ω)) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, _, hC⟩ := hLip.exists_volume_thickening_sdiff_le hbdd 1 zero_lt_one
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Real.norm_of_nonneg measureReal_nonneg, id_eq, Real.norm_of_nonneg hε.1.le]
  exact hC ε ⟨hε.1, hε.2.le⟩

end IsLipschitzDomain

end CollarVolume

/-! ### Euclidean Ball Instantiation and Sharpness Witness -/

section BallWitness

/-- **Open Euclidean balls are Lipschitz domains.** Every open ball `Metric.ball x₀ r` of positive
radius `r > 0` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is a Lipschitz domain modelled on
`ℝ × EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem isLipschitzDomain_ball {d : ℕ} [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    (Metric.ball x₀ r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) := by
  let M := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = finrank ℝ M := by
    rw [finrank_euclideanSpace_fin,
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let bF := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  let bM := stdOrthonormalBasis ℝ M
  let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] M :=
    (bF.reindex (finCongr hdim)).repr.trans bM.repr.symm
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] M := φ.toAffineIsometryEquiv
  rw [← isLipschitzDomain_image_iff g,
    show ⇑g '' Metric.ball x₀ r = ⇑g.toIsometryEquiv '' Metric.ball x₀ r from rfl,
    g.toIsometryEquiv.image_ball x₀ r]
  exact (TauCeti.isLipschitzDomainWith_ball (g x₀) hr zero_lt_one).isLipschitzDomain

/-- **Exact inner-collar core of a Euclidean ball.** For any `x₀ ∈ ℝ^d` (`d ≥ 1`), `r > 0`, and
`ε ≥ 0`, the inner `ε`-core `{x ∈ ball x₀ r | ε < infDist x (frontier (ball x₀ r))}` is the
concentric ball `Metric.ball x₀ (r - ε)`. -/
theorem ball_inter_infDist_frontier_gt_eq {d : ℕ} [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 ≤ ε) :
    {x ∈ Metric.ball x₀ r | ε < Metric.infDist x (frontier (Metric.ball x₀ r))} =
      Metric.ball x₀ (r - ε) := by
  rw [frontier_ball x₀ hr.ne']
  have hsphere_ne : (sphere x₀ r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
  ext x
  simp only [mem_ofPred_eq, mem_ball]
  constructor
  · rintro ⟨hxr, hinf⟩
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      let y : EuclideanSpace ℝ (Fin d) := x + (r / ‖v‖) • v
      have hy_dist : dist y x = r := by
        rw [dist_eq_norm, show y - x = (r / ‖v‖) • v by simp [y], norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      have hy_mem : y ∈ sphere x r := by rwa [mem_sphere]
      have hle : Metric.infDist x (sphere x r) ≤ r :=
        (infDist_le_dist_of_mem (x := x) hy_mem).trans_eq (by rwa [dist_comm])
      rw [dist_self]
      linarith
    · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx₀)
      let y : EuclideanSpace ℝ (Fin d) := x₀ + (r / ‖x - x₀‖) • (x - x₀)
      have hy_mem : y ∈ sphere x₀ r := by
        rw [mem_sphere, dist_eq_norm, show y - x₀ = (r / ‖x - x₀‖) • (x - x₀) by simp [y],
          norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnorm_pos.le),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have hxy : dist x y = r - dist x x₀ := by
        rw [dist_eq_norm, dist_eq_norm,
          show x - y = (1 - r / ‖x - x₀‖) • (x - x₀) by simp only [y, sub_smul, one_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
            rw [sub_nonpos, le_div_iff₀ hnorm_pos, one_mul]
            simpa [dist_eq_norm] using hxr.le)]
        field_simp [hnorm_pos.ne']
        ring
      have hle : Metric.infDist x (sphere x₀ r) ≤ r - dist x x₀ :=
        (infDist_le_dist_of_mem hy_mem).trans_eq hxy
      linarith
  · intro hx
    refine ⟨by linarith, ?_⟩
    have hle_inf : r - dist x x₀ ≤ Metric.infDist x (sphere x₀ r) := by
      refine (le_infDist hsphere_ne).2 fun y hy ↦ ?_
      rw [mem_sphere] at hy
      have htri := dist_triangle y x x₀
      rw [dist_comm y x] at htri
      linarith
    linarith

end BallWitness

end Set

namespace MeasureTheory

section BallSharpness

/-- **Exact volume of the inner `ε`-collar of the Euclidean unit ball.** For `d ≥ 1` and
`ε ∈ [0, 1]`, the inner `ε`-collar of `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` has real
Lebesgue volume `(1 - (1 - ε) ^ d) * volume.real (Metric.ball 0 1)`. -/
theorem volume_real_unitBall_sdiff_infDist_frontier {d : ℕ} [NeZero d] {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        {x ∈ Metric.ball 0 1 | ε < Metric.infDist x (frontier (Metric.ball 0 1))}) =
      (1 - (1 - ε) ^ d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  rw [Set.ball_inter_infDist_frontier_gt_eq (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one hε.1]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 - ε) ⊆ B₁ :=
    ball_subset_ball (by linarith [hε.1])
  rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne]
  rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
  · rw [sub_self, ball_zero, measureReal_empty, sub_zero, zero_pow (NeZero.ne d), sub_zero, one_mul]
  · have hr_pos : 0 < 1 - ε := sub_pos.2 hε_lt
    have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) hr_pos
    rw [finrank_euclideanSpace_fin] at hhaar
    have hreal : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 - ε)) =
        (1 - ε) ^ d * volume.real B₁ := by
      simp only [Measure.real, B₁, hhaar, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)]
    rw [hreal]
    ring

/-- **Linear lower bound on the unit-ball inner collar (sharpness witness).** On the unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` (`d ≥ 1`), there exists `c > 0` such that
`c * ε ≤ volume.real (ball 0 1 \ {x ∈ ball 0 1 | ε < infDist x (frontier (ball 0 1))})` for all
`ε ∈ (0, 1 / 2)`. -/
theorem exists_le_volume_unitBall_sdiff_infDist_frontier {d : ℕ} [NeZero d] :
    ∃ c > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      c * ε ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        {x ∈ Metric.ball 0 1 | ε < Metric.infDist x (frontier (Metric.ball 0 1))}) := by
  let c : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc_pos : 0 < c :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  rw [volume_real_unitBall_sdiff_infDist_frontier ⟨hε.1.le, by linarith [hε.2]⟩]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hpow_le : (1 - ε) ^ d ≤ 1 - ε := by
    calc
      (1 - ε) ^ d = (1 - ε) ^ (d - 1) * (1 - ε) := by
        rw [← pow_succ, Nat.sub_add_cancel hd1]
      _ ≤ 1 * (1 - ε) := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])) (by linarith [hε.2])
      _ = 1 - ε := one_mul _
  have hε_le : ε ≤ 1 - (1 - ε) ^ d := by linarith
  calc
    c * ε = ε * c := mul_comm _ _
    _ ≤ (1 - (1 - ε) ^ d) * c := mul_le_mul_of_nonneg_right hε_le hc_pos.le

/-- **Sharpness of the `O(ε)` collar rate on the Euclidean unit ball.** The inner-collar volume on
`Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` (`d ≥ 1`) is not `o(ε)` as `ε → 0⁺`. -/
theorem not_isLittleO_volume_unitBall_sdiff_infDist_frontier {d : ℕ} [NeZero d] :
    ¬ ((fun ε : ℝ ↦ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
        {x ∈ Metric.ball 0 1 | ε < Metric.infDist x (frontier (Metric.ball 0 1))}))
      =o[𝓝[>] (0 : ℝ)] id) := by
  obtain ⟨c, hc_pos, hlower⟩ := exists_le_volume_unitBall_sdiff_infDist_frontier (d := d)
  intro ho
  have hev := (ho.def (half_pos hc_pos)).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨ε, ⟨hup, hε⟩⟩ := hev.exists
  rw [Real.norm_of_nonneg measureReal_nonneg, id_eq, Real.norm_of_nonneg hε.1.le] at hup
  have hlo := hlower ε hε
  nlinarith [hε.1]

end BallSharpness

end MeasureTheory

end
