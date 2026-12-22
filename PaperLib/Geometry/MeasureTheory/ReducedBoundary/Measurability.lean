module

public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Borel Measurability of the Reduced Boundary and Outer Normal

This module proves Borel measurability of De Giorgi's reduced boundary `TauCeti.reducedBoundary` and
of the restriction of `TauCeti.outerNormal` to `TauCeti.reducedBoundary`, and defines the global
Borel-measurable zero-extension `TauCeti.outerNormalBorel` together with its `|Dχ_s|`-a.e.
identification with `-TauCeti.polarDensity`.

## Main declarations

- `TauCeti.measurableSet_reducedBoundary_measurability`: Borel measurability of
  `TauCeti.reducedBoundary μ Ω s`.
- `TauCeti.measurable_restrict_outerNormal`: Borel measurability of the restriction of
  `TauCeti.outerNormal μ Ω s` to `TauCeti.reducedBoundary μ Ω s`.
- `TauCeti.outerNormalBorel`, `TauCeti.outerNormalBorel_def`, `TauCeti.outerNormalBorel_of_mem`,
  `TauCeti.outerNormalBorel_of_notMem`, `TauCeti.measurable_outerNormalBorel`,
  `TauCeti.ae_outerNormalBorel_eq_neg_polarDensity`: global Borel zero-extension of the outer unit
  normal, its measurability, and its `|Dχ_s|`-a.e. equality with `-polarDensity`.

## References

* Matthias Rambausek, Joachim Schöberl, *Curing spurious magneto-mechanical coupling in soft
  non-magnetic materials*, arXiv:2209.15349 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {s : Set E}

private lemma measurable_variationMeasure_preimage_closedBall (r : ℝ) :
    Measurable fun x : E ↦
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
  have := Ω.isOpen.locallyCompactSpace
  let R : Set (E × Ω) := {p : E × Ω | (p.2 : E) ∈ closedBall p.1 r}
  have hrel : MeasurableSet R :=
    (isClosed_le ((continuous_subtypeVal.comp continuous_snd).dist continuous_fst)
      continuous_const).measurableSet
  have hm := Measurable.lintegral_prod_right' (ν := variationMeasure μ Ω (s.indicator 1))
    (measurable_const.indicator hrel : Measurable (R.indicator (1 : E × Ω → ℝ≥0∞)))
  have heq : (fun x : E ↦ ∫⁻ y : Ω, R.indicator (1 : E × Ω → ℝ≥0∞) (x, y)
      ∂variationMeasure μ Ω (s.indicator 1)) =
      fun x : E ↦ variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) := by
    ext x
    have hind : (fun y : Ω ↦ R.indicator (1 : E × Ω → ℝ≥0∞) (x, y)) =
        (((↑) : Ω → E) ⁻¹' closedBall x r).indicator (1 : Ω → ℝ≥0∞) := by
      ext y; by_cases hy : (y : E) ∈ closedBall x r
      · rw [indicator_of_mem (show (x, y) ∈ R from hy),
          indicator_of_mem (show y ∈ ((↑) : Ω → E) ⁻¹' closedBall x r from hy)]; rfl
      · rw [indicator_of_notMem (show (x, y) ∉ R from hy),
          indicator_of_notMem (show y ∉ ((↑) : Ω → E) ⁻¹' closedBall x r from hy)]
    rw [hind, lintegral_indicator_one
      (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet]
  exact heq ▸ hm

private lemma measurable_setAverage_polarDensity (r : ℝ) :
    Measurable fun x : E ↦
      ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
        polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1) := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω (s.indicator 1)
  set σ := polarDensity μ Ω (s.indicator 1)
  let R : Set (E × Ω) := {p : E × Ω | (p.2 : E) ∈ closedBall p.1 r}
  have hrel : MeasurableSet R :=
    (isClosed_le ((continuous_subtypeVal.comp continuous_snd).dist continuous_fst)
      continuous_const).measurableSet
  have hF : StronglyMeasurable fun p : E × Ω ↦ R.indicator (fun q ↦ σ q.2) p :=
    (measurable_polarDensity.comp measurable_snd).stronglyMeasurable.indicator hrel
  have hint : Measurable fun x : E ↦ ∫ y in ((↑) : Ω → E) ⁻¹' closedBall x r, σ y ∂lam := by
    have hm := (hF.integral_prod_right' (ν := lam)).measurable
    have heq : (fun x : E ↦ ∫ y : Ω, R.indicator (fun q ↦ σ q.2) (x, y) ∂lam) =
        fun x : E ↦ ∫ y in ((↑) : Ω → E) ⁻¹' closedBall x r, σ y ∂lam := by
      ext x
      have hind : (fun y : Ω ↦ R.indicator (fun q ↦ σ q.2) (x, y)) =
          (((↑) : Ω → E) ⁻¹' closedBall x r).indicator σ := by
        ext y; by_cases hy : (y : E) ∈ closedBall x r
        · rw [indicator_of_mem (show (x, y) ∈ R from hy),
            indicator_of_mem (show y ∈ ((↑) : Ω → E) ⁻¹' closedBall x r from hy)]
        · rw [indicator_of_notMem (show (x, y) ∉ R from hy),
            indicator_of_notMem (show y ∉ ((↑) : Ω → E) ⁻¹' closedBall x r from hy)]
      rw [hind, integral_indicator
        (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet]
    exact heq ▸ hm
  have hm := (ENNReal.measurable_toReal.comp
    (measurable_variationMeasure_preimage_closedBall (μ := μ) (Ω := Ω) (s := s) r)).inv.smul hint
  have heq2 : ((ENNReal.toReal ∘ fun x : E ↦ lam (((↑) : Ω → E) ⁻¹' closedBall x r))⁻¹ •
      fun x : E ↦ ∫ y in ((↑) : Ω → E) ⁻¹' closedBall x r, σ y ∂lam) =
      fun x : E ↦ ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r, σ y ∂lam := by
    ext x; simp [setAverage_eq, measureReal_def]
  exact heq2 ▸ hm

private lemma continuousWithinAt_Ioi_setAverage_polarDensity {x : E} {r : ℝ} (hr : 0 < r)
    (hpos : variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) ≠ 0)
    (hΩ : closedBall x (2 * r) ⊆ Ω) :
    ContinuousWithinAt (fun ρ : ℝ ↦ ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x ρ,
      polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)) (Ioi r) r := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω (s.indicator 1)
  set σ := polarDensity μ Ω (s.indicator 1)
  let S : ℝ → Set Ω := fun ρ ↦ ((↑) : Ω → E) ⁻¹' closedBall x ρ
  have hS_meas (ρ : ℝ) : MeasurableSet (S ρ) :=
    (isClosed_closedBall.preimage continuous_subtypeVal).measurableSet
  have hS2_comp : IsCompact (S (2 * r)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x (2 * r))
      (by rwa [Subtype.range_coe])
  have hS2_fin : lam (S (2 * r)) ≠ ∞ := hS2_comp.measure_lt_top.ne
  have hinter : (⋂ ρ > r, S ρ) = S r := by
    ext y; simp only [mem_iInter₂, S, mem_preimage, mem_closedBall]
    exact ⟨fun h ↦ le_of_forall_gt_imp_ge_of_dense h, fun h ρ hρ ↦ h.trans hρ.le⟩
  have hmeas_tendsto : Tendsto (fun ρ ↦ lam (S ρ)) (𝓝[>] r) (𝓝 (lam (S r))) :=
    hinter ▸ tendsto_measure_biInter_gt (fun ρ _ ↦ (hS_meas ρ).nullMeasurableSet)
      (fun _ _ _ hle ↦ preimage_mono (closedBall_subset_closedBall hle))
      ⟨2 * r, by linarith, hS2_fin⟩
  have hSr_fin : lam (S r) ≠ ∞ := ne_top_of_le_ne_top hS2_fin
    (measure_mono (preimage_mono (closedBall_subset_closedBall (by linarith))))
  have hinv_tendsto : Tendsto (fun ρ ↦ ((lam (S ρ)).toReal)⁻¹) (𝓝[>] r)
      (𝓝 ((lam (S r)).toReal)⁻¹) :=
    ((ENNReal.continuousAt_toReal hSr_fin).tendsto.comp hmeas_tendsto).inv₀
      (ENNReal.toReal_pos hpos hSr_fin).ne'
  have hσ_loc : LocallyIntegrable σ lam := locallyIntegrable_polarDensity
  have hint_S2 : Integrable (S (2 * r) |>.indicator fun y ↦ ‖σ y‖) lam :=
    IntegrableOn.integrable_indicator (hσ_loc.integrableOn_isCompact hS2_comp).norm
      (hS_meas (2 * r))
  have hint_tendsto : Tendsto (fun ρ ↦ ∫ y in S ρ, σ y ∂lam) (𝓝[>] r)
      (𝓝 (∫ y in S r, σ y ∂lam)) := by
    simp_rw [← integral_indicator (hS_meas _)]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := (S (2 * r)).indicator (fun y ↦ ‖σ y‖))
      (Eventually.of_forall fun ρ ↦
        measurable_polarDensity.aestronglyMeasurable.indicator (hS_meas ρ)) ?_ hint_S2 ?_
    · filter_upwards [Ioo_mem_nhdsGT (by linarith : r < 2 * r)] with ρ hρ
      refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ S ρ
      · have hy2 : y ∈ S (2 * r) := preimage_mono (closedBall_subset_closedBall hρ.2.le) hy
        simp [Set.indicator_of_mem, hy, hy2]
      · simp [Set.indicator_of_notMem, hy, indicator_nonneg (fun _ _ ↦ norm_nonneg _)]
    · refine Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ S r
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : r < ρ)
        have hyρ : y ∈ S ρ := preimage_mono (closedBall_subset_closedBall hρ.le) hy
        simp [Set.indicator_of_mem, hy, hyρ]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT
          (not_le.mp (show ¬ dist (y : E) x ≤ r by simpa [S] using hy))] with ρ hρ
        simp [Set.indicator_of_notMem, hy, show y ∉ S ρ by simpa [S, not_le] using hρ.2]
  simpa only [ContinuousWithinAt, setAverage_eq, measureReal_def] using
    hinv_tendsto.smul hint_tendsto

private lemma mem_reducedBoundary_iff_rat {x : E} :
    x ∈ reducedBoundary μ Ω s ↔
      x ∈ Ω ∧
      (∀ k : ℕ, variationMeasure μ Ω (s.indicator 1)
        (((↑) : Ω → E) ⁻¹' closedBall x ((k + 1 : ℝ)⁻¹)) ≠ 0) ∧
      (∀ m : ℕ, ∃ N : ℕ, ∀ q₁ : ℚ, ∀ q₂ : ℚ,
        (0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((N + 1 : ℝ)⁻¹) ∧
          0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((N + 1 : ℝ)⁻¹)) →
        ‖(⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x (q₁ : ℝ),
            polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)) -
          (⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x (q₂ : ℝ),
            polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1))‖ ≤
          ((m + 1 : ℝ)⁻¹)) ∧
      (∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        |‖⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x ((k + 1 : ℝ)⁻¹),
            polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)‖ - 1| ≤
          ((m + 1 : ℝ)⁻¹)) := by
  set A : ℝ → E := fun r ↦ ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
    polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)
  have hseq : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  constructor
  · intro hx
    obtain ⟨hxΩ, ν, hν1, hν⟩ := mem_reducedBoundary.mp hx
    refine ⟨hxΩ, fun k ↦ variationMeasure_preimage_closedBall_ne_zero hx (by positivity),
      fun m ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (hν (ball_mem_nhds ν (by positivity : (0 : ℝ) < ((m + 1 : ℝ)⁻¹) / 2)))
      obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
      refine ⟨N, fun q₁ q₂ ⟨hq₁0, hq₁N, hq₂0, hq₂N⟩ ↦ ?_⟩
      have hNδ : ((N + 1 : ℝ)⁻¹) < δ := inv_lt_of_inv_lt₀ hδ (by linarith)
      have h₁ := mem_ball.mp (hball ⟨by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq₁0]; exact hq₁N.trans hNδ, hq₁0⟩)
      have h₂ := mem_ball.mp (hball ⟨by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq₂0]; exact hq₂N.trans hNδ, hq₂0⟩)
      rw [← dist_eq_norm]; linarith [dist_triangle_right (A q₁) (A q₂) ν]
    · have ht : Tendsto (fun k : ℕ ↦ ‖A ((k + 1 : ℝ)⁻¹)‖) atTop (𝓝 1) := by
        simpa only [Function.comp_def, hν1] using hν.norm.comp hseq
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht ((m + 1 : ℝ)⁻¹) (by positivity)
      exact ⟨K, fun k hk ↦ Real.dist_eq _ _ ▸ (hK k hk).le⟩
  · rintro ⟨hxΩ, hpos_seq, hcauchy, hnorm1⟩
    rw [mem_reducedBoundary]
    obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hxΩ)
    have hpos_all {r : ℝ} (hr : 0 < r) :
        variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) ≠ 0 := by
      obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
      have hkr : ((k + 1 : ℝ)⁻¹) ≤ r := (inv_le_comm₀ (by positivity) hr).mpr (by linarith)
      exact fun h0 ↦ hpos_seq k
        (measure_mono_null (preimage_mono (closedBall_subset_closedBall hkr)) h0)
    have hc_seq : CauchySeq (fun k : ℕ ↦ A ((k + 1 : ℝ)⁻¹)) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
      obtain ⟨N, hN⟩ := hcauchy m
      refine ⟨N + 1, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
      let q₁ : ℚ := (k₁ + 1 : ℚ)⁻¹
      let q₂ : ℚ := (k₂ + 1 : ℚ)⁻¹
      have hq₁ : (q₁ : ℝ) = ((k₁ + 1 : ℝ)⁻¹) := by simp [q₁]
      have hq₂ : (q₂ : ℝ) = ((k₂ + 1 : ℝ)⁻¹) := by simp [q₂]
      have hle := hN q₁ q₂ ⟨by rw [hq₁]; positivity,
        hq₁ ▸ inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hk₁ 1),
        by rw [hq₂]; positivity,
        hq₂ ▸ inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hk₂ 1)⟩
      rw [hq₁, hq₂, ← dist_eq_norm] at hle
      exact hle.trans_lt (inv_lt_of_inv_lt₀ hε (by linarith))
    obtain ⟨ν, hν_seq⟩ := cauchySeq_tendsto_of_complete hc_seq
    have ht_norm : Tendsto (fun k : ℕ ↦ ‖A ((k + 1 : ℝ)⁻¹)‖) atTop (𝓝 1) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
      obtain ⟨K, hK⟩ := hnorm1 m
      refine ⟨K, fun k hk ↦ ?_⟩
      exact Real.dist_eq _ _ ▸ (hK k hk).trans_lt (inv_lt_of_inv_lt₀ hε (by linarith))
    refine ⟨hxΩ, ν, tendsto_nhds_unique hν_seq.norm ht_norm,
      Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt ((ε / 4)⁻¹)
    have hmε : ((m + 1 : ℝ)⁻¹) < ε / 4 := inv_lt_of_inv_lt₀ hε4 (by linarith)
    obtain ⟨N₁, hN₁⟩ := hcauchy m
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hν_seq (ε / 4) hε4
    refine ⟨min (r₀ / 2) (((N₁ + 1 : ℝ)⁻¹) / 2), lt_min (half_pos hr₀) (by positivity),
      fun r hr0 hrδ ↦ ?_⟩
    have hr_pos : 0 < r := hr0
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hrδ
    have hr_N1 : r < ((N₁ + 1 : ℝ)⁻¹) := by linarith [hrδ.trans_le (min_le_right _ _)]
    have hrc : ContinuousWithinAt A (Ioi r) r :=
      continuousWithinAt_Ioi_setAverage_polarDensity hr_pos (hpos_all hr_pos)
        ((closedBall_subset_closedBall (by linarith [hrδ.trans_le (min_le_left _ _)])).trans hr₀Ω)
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hrc (ball_mem_nhds (A r) hε4))
    obtain ⟨q, hqr, hq_up⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r hη) hr_N1)
    have hq_Ar : dist (A q) (A r) < ε / 4 := hη_ball ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqr)]
      linarith [hq_up.trans_le (min_le_left _ _)], hqr⟩
    let k : ℕ := max N₁ N₂ + 1
    let q' : ℚ := (k + 1 : ℚ)⁻¹
    have hq' : (q' : ℝ) = ((k + 1 : ℝ)⁻¹) := by simp [q']
    have hqq' : dist (A q) (A q') ≤ ((m + 1 : ℝ)⁻¹) := by
      rw [dist_eq_norm]
      exact hN₁ q q' ⟨hr_pos.trans hqr, hq_up.trans_le (min_le_right _ _),
        by rw [hq']; positivity, hq' ▸ inv_strictAnti₀ (by positivity)
          (by exact_mod_cast Nat.add_lt_add_right (Nat.lt_succ_of_le (le_max_left N₁ N₂)) 1)⟩
    have hq'ν : dist (A q') ν < ε / 4 :=
      hq' ▸ hN₂ k ((le_max_right N₁ N₂).trans (Nat.le_succ _))
    linarith [dist_triangle (A r) (A q) ν, dist_triangle (A q) (A q') ν, dist_comm (A r) (A q)]

/-- **Borel measurability of the reduced boundary.** For every Borel measure `μ`, open set `Ω ⊆ E`,
and subset `s ⊆ E`, `TauCeti.reducedBoundary μ Ω s` is a Borel measurable subset of `E`. -/
theorem measurableSet_reducedBoundary_measurability : MeasurableSet (reducedBoundary μ Ω s) := by
  let P_q (N : ℕ) (q₁ q₂ : ℚ) : Prop :=
    0 < (q₁ : ℝ) ∧ (q₁ : ℝ) < ((N + 1 : ℝ)⁻¹) ∧ 0 < (q₂ : ℝ) ∧ (q₂ : ℝ) < ((N + 1 : ℝ)⁻¹)
  let A_fn (r : ℝ) (x : E) : E := ⨍ y in ((↑) : Ω → E) ⁻¹' closedBall x r,
    polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)
  have h_imp {P : Prop} {g : E → ℝ} {c : ℝ} (hg : Measurable g) :
      MeasurableSet {x : E | P → g x ≤ c} := by
    by_cases hP : P
    · simpa [hP] using measurableSet_le hg measurable_const
    · simp [hP]
  have hS : reducedBoundary μ Ω s =
      (Ω : Set E) ∩
      (⋂ k : ℕ, {x : E | variationMeasure μ Ω (s.indicator 1)
        (((↑) : Ω → E) ⁻¹' closedBall x ((k + 1 : ℝ)⁻¹)) ≠ 0}) ∩
      (⋂ m : ℕ, ⋃ N : ℕ, ⋂ (q₁ : ℚ) (q₂ : ℚ),
        {x : E | P_q N q₁ q₂ → ‖A_fn q₁ x - A_fn q₂ x‖ ≤ ((m + 1 : ℝ)⁻¹)}) ∩
      (⋂ m : ℕ, ⋃ K : ℕ, ⋂ k : ℕ,
        {x : E | K ≤ k → |‖A_fn ((k + 1 : ℝ)⁻¹) x‖ - 1| ≤ ((m + 1 : ℝ)⁻¹)}) := by
    ext x; rw [mem_reducedBoundary_iff_rat]
    simp only [mem_inter_iff, SetLike.mem_coe, mem_iInter, mem_iUnion, mem_ofPred_eq, and_assoc]
    rfl
  rw [hS]
  refine ((Ω.isOpen.measurableSet.inter ?_).inter ?_).inter ?_
  · exact MeasurableSet.iInter fun _ ↦ (measurableSet_singleton 0).compl.preimage
      (measurable_variationMeasure_preimage_closedBall _)
  · exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ h_imp
        (((measurable_setAverage_polarDensity _).sub (measurable_setAverage_polarDensity _)).norm)
  · exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun _ ↦ h_imp
        (continuous_abs.measurable.comp
          ((measurable_setAverage_polarDensity _).norm.sub measurable_const))

/-- **Borel measurability of the restricted outer normal.** The restriction of
`TauCeti.outerNormal μ Ω s` to `TauCeti.reducedBoundary μ Ω s` is Borel measurable. -/
theorem measurable_restrict_outerNormal :
    Measurable ((reducedBoundary μ Ω s).domRestrict (outerNormal μ Ω s)) := by
  let f : ℕ → reducedBoundary μ Ω s → E := fun k x ↦
    -⨍ y in ((↑) : Ω → E) ⁻¹' closedBall (x : E) ((k + 1 : ℝ)⁻¹),
      polarDensity μ Ω (s.indicator 1) y ∂variationMeasure μ Ω (s.indicator 1)
  have hf_meas (k : ℕ) : Measurable (f k) :=
    ((measurable_setAverage_polarDensity ((k + 1 : ℝ)⁻¹)).comp measurable_subtypeVal).neg
  have hseq : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  simpa only [f, Function.comp_def, neg_neg, Set.domRestrict_apply] using
    ((tendsto_setAverage_polarDensity x.property).comp hseq).neg

/-- Borel measurable modification `(reducedBoundary μ Ω s).indicator (outerNormal μ Ω s)` of
`TauCeti.outerNormal`, equal to `outerNormal μ Ω s` on `reducedBoundary μ Ω s` and `0` outside. -/
noncomputable def outerNormalBorel (μ : Measure E) (Ω : Opens E) (s : Set E) : E → E :=
  (reducedBoundary μ Ω s).indicator (outerNormal μ Ω s)

/-- Unfolding definition of `TauCeti.outerNormalBorel`. -/
theorem outerNormalBorel_def (μ : Measure E) (Ω : Opens E) (s : Set E) :
    outerNormalBorel μ Ω s = (reducedBoundary μ Ω s).indicator (outerNormal μ Ω s) := rfl

/-- On `TauCeti.reducedBoundary μ Ω s`, `TauCeti.outerNormalBorel` agrees with
`TauCeti.outerNormal`. -/
@[simp, grind =] theorem outerNormalBorel_of_mem {x : E} (hx : x ∈ reducedBoundary μ Ω s) :
    outerNormalBorel μ Ω s x = outerNormal μ Ω s x := indicator_of_mem hx _

/-- Outside `TauCeti.reducedBoundary μ Ω s`, `TauCeti.outerNormalBorel` vanishes. -/
@[simp, grind =] theorem outerNormalBorel_of_notMem {x : E} (hx : x ∉ reducedBoundary μ Ω s) :
    outerNormalBorel μ Ω s x = 0 := indicator_of_notMem hx _

/-- `TauCeti.outerNormalBorel` is Borel measurable on the entire space `E`. -/
@[fun_prop] theorem measurable_outerNormalBorel : Measurable (outerNormalBorel μ Ω s) := by
  classical
  have hExtend : Measurable (Function.extend ((↑) : reducedBoundary μ Ω s → E)
      ((reducedBoundary μ Ω s).domRestrict (outerNormal μ Ω s)) 0) :=
    (MeasurableEmbedding.subtypeVal measurableSet_reducedBoundary_measurability).measurable_extend
      measurable_restrict_outerNormal measurable_const
  have heq : Function.extend ((↑) : reducedBoundary μ Ω s → E)
      ((reducedBoundary μ Ω s).domRestrict (outerNormal μ Ω s)) 0 = outerNormalBorel μ Ω s := by
    ext x; by_cases hx : x ∈ reducedBoundary μ Ω s
    · simpa [outerNormalBorel_of_mem hx] using Subtype.val_injective.extend_apply
        ((reducedBoundary μ Ω s).domRestrict (outerNormal μ Ω s)) 0 ⟨x, hx⟩
    · rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)), Pi.zero_apply,
        outerNormalBorel_of_notMem hx]
  exact heq ▸ hExtend

/-- `TauCeti.outerNormalBorel` agrees `|Dχ_s|`-almost everywhere on `Ω` with `-polarDensity`. -/
theorem ae_outerNormalBorel_eq_neg_polarDensity :
    ∀ᵐ y : Ω ∂variationMeasure μ Ω (s.indicator 1),
      outerNormalBorel μ Ω s y = -polarDensity μ Ω (s.indicator 1) y := by
  filter_upwards [ae_mem_reducedBoundary, ae_outerNormal_eq] with y hy hν
  rw [outerNormalBorel_of_mem hy, hν]

end Measurability

end TauCeti
