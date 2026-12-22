module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bounded-Density Approximation in Wasserstein Distance

Given two Borel probability measures `γ` and `η` with finite `p`-th moment (`1 ≤ p < ∞`) on a
second-countable metric space `Z` satisfying the support inclusion `η.support ⊆ γ.support`, this
module proves that `η` can be approximated in the `p`-Wasserstein distance by probability measures
`η_n = γ.withDensity (fun z ↦ ENNReal.ofReal (V_n z))` admitting measurable bounded densities
`0 ≤ V_n ≤ C_n` with respect to `γ`. Even when `η` is singular with respect to `γ` (for instance,
a Dirac mass relative to a standard Gaussian), adapting the quantization construction of
`TauCeti.exists_eLpNorm_edist_le` to `η.support` and conditioning `γ` on small metric balls centered
at finitely many points of `η.support` yields a convex mixture of bounded-density probability
measures converging to `η` in `W_p`.

## Main declarations

- `MeasureTheory.hasFiniteMoment_withDensity_ofReal_le`: a bounded nonnegative real density against
  a measure of finite `q`-th moment preserves finite `q`-th moments.
- `MeasureTheory.exists_quantizer_support_eLpNorm_edist_le`: for `1 ≤ p` and a finite-`p`-moment
  Borel probability measure `η` on a second-countable metric space, construction of a measurable
  finite-range quantizer taking values in a finite subset of `η.support` with arbitrarily small
  `L^p(η)` displacement.
- `MeasureTheory.wassersteinEDist_cond_ball_dirac_le`: for a center `c ∈ γ.support` and radius
  `0 < r`, the conditional measure `γ[|Metric.ball c r]` is a probability measure within
  `W_q`-distance `ENNReal.ofReal r` of `Measure.dirac c`.
- `MeasureTheory.sum_smul_cond_ball_eq_withDensity`: explicit bounded nonnegative real density
  representation of a finite mixture `∑ c ∈ s, w c • γ[|Metric.ball c r]`.
- `MeasureTheory.exists_boundedDensity_tendsto_wassersteinEDist`: main bounded-density
  `W_p`-approximation theorem (`Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p)
  (ηs n) η) atTop (𝓝 0)`).
- `MeasureTheory.exists_seq_boundedDensity_tendsto_wassersteinSpace`: sequential convergence
  corollary inside `TauCeti.WassersteinSpace (ENNReal.ofReal p) Z`.
- Concrete examples and sharpness counterexamples on `ℝ`:
  - `MeasureTheory.hasFiniteMoment_gaussianReal`: finite `p`-th moment for any real Gaussian law.
  - `MeasureTheory.exists_boundedDensity_tendsto_gaussian_dirac_zero`: singular-target example
    (`γ = ProbabilityTheory.gaussianReal 0 1`, `η = Measure.dirac 0`).
  - `MeasureTheory.exists_seq_boundedDensity_tendsto_wassersteinSpace_gaussian_dirac_zero`:
    `TauCeti.WassersteinSpace` form of the Gaussian-vs-Dirac example.
  - `MeasureTheory.not_tendsto_wassersteinEDist_withDensity_dirac_zero_one`: sharpness
    counterexample showing failure when `η.support ⊈ γ.support` (`γ = Measure.dirac 0`,
    `η = Measure.dirac 1`).
  - `MeasureTheory.not_exists_boundedDensity_tendsto_dirac_zero_one`: direct existential
    negation of `exists_boundedDensity_tendsto_wassersteinEDist` for `Measure.dirac 0` vs
    `Measure.dirac 1`.
  - `MeasureTheory.not_tendsto_wassersteinEDist_withDensity_uniform_dirac_two`: sharpness
    counterexample for atomless `γ = volume.restrict (Set.Icc 0 1)` and `η = Measure.dirac 2`.

## References

* Dmitry Kramkov, Mihai Sîrbu, *Backward martingale transport and Fitzpatrick functions in
  pseudo-Euclidean spaces*, arXiv:2209.04664 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Finite moments under bounded densities and support quantization -/

section SupportQuantizer

/-- A measure with a bounded nonnegative real density against a measure of finite `q`-th moment
again has finite `q`-th moment. -/
theorem hasFiniteMoment_withDensity_ofReal_le {Z : Type*} [MeasurableSpace Z] [EDist Z]
    {q : ℝ≥0∞} {γ : Measure Z} (hγ : TauCeti.HasFiniteMoment q γ) {V : Z → ℝ} {C : ℝ}
    (hVC : ∀ z, V z ≤ C) :
    TauCeti.HasFiniteMoment q (γ.withDensity fun z ↦ ENNReal.ofReal (V z)) := by
  obtain ⟨z₀, hz₀⟩ := TauCeti.hasFiniteMoment_def.1 hγ
  have hle : γ.withDensity (fun z ↦ ENNReal.ofReal (V z)) ≤ ENNReal.ofReal C • γ := by
    calc γ.withDensity (fun z ↦ ENNReal.ofReal (V z))
        ≤ γ.withDensity (fun _ ↦ ENNReal.ofReal C) :=
          withDensity_mono (.of_forall fun z ↦ ENNReal.ofReal_le_ofReal (hVC z))
      _ = ENNReal.ofReal C • γ := withDensity_const _
  exact TauCeti.hasFiniteMoment_def.2
    ⟨z₀, (hz₀.smul_measure ENNReal.ofReal_ne_top).mono_measure hle⟩

/-- Finite-stage quantizer index selecting the largest index `k < N` with `z ∈ Metric.ball (u k) δ`,
or `0` when no such index exists. -/
private def firstMatch {Z : Type*} [PseudoMetricSpace Z] (u : ℕ → Z) (δ : ℝ) : ℕ → Z → ℕ
  | 0, _ => 0
  | k + 1, z =>
      have := Classical.propDecidable (z ∈ Metric.ball (u k) δ)
      if z ∈ Metric.ball (u k) δ then k else firstMatch u δ k z

private theorem measurable_firstMatch {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (u : ℕ → Z) (δ : ℝ) (N : ℕ) :
    Measurable (firstMatch u δ N) := by
  induction N with
  | zero => exact measurable_const
  | succ k ih =>
    classical
    change Measurable fun z ↦ if z ∈ Metric.ball (u k) δ then k else firstMatch u δ k z
    exact Measurable.ite measurableSet_ball measurable_const ih

private theorem firstMatch_lt {Z : Type*} [PseudoMetricSpace Z] (u : ℕ → Z) (δ : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (z : Z) : firstMatch u δ N z < N := by
  induction N with
  | zero => exact absurd hN (by omega)
  | succ k ih =>
    classical
    change (if z ∈ Metric.ball (u k) δ then k else firstMatch u δ k z) < k + 1
    split_ifs with hz
    · omega
    · rcases eq_or_ne k 0 with rfl | hk
      · simp [firstMatch]
      · exact (ih (Nat.one_le_iff_ne_zero.2 hk)).trans (Nat.lt_succ_self k)

private theorem mem_ball_firstMatch_of_mem_iUnion {Z : Type*} [PseudoMetricSpace Z] (u : ℕ → Z)
    (δ : ℝ) (N : ℕ) {z : Z} (hz : z ∈ ⋃ k < N, Metric.ball (u k) δ) :
    z ∈ Metric.ball (u (firstMatch u δ N z)) δ := by
  induction N with
  | zero => simp at hz
  | succ k ih =>
    classical
    change z ∈ Metric.ball (u (if z ∈ Metric.ball (u k) δ then k else firstMatch u δ k z)) δ
    by_cases hzk : z ∈ Metric.ball (u k) δ
    · simp [hzk]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hzk]
      refine ih ?_
      simp only [mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨j, hj, hzj⟩ := hz
      refine ⟨j, ?_, hzj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact hlt
      · exact absurd hzj hzk

private theorem firstMatch_eq_zero_of_notMem_iUnion {Z : Type*} [PseudoMetricSpace Z] (u : ℕ → Z)
    (δ : ℝ) (N : ℕ) {z : Z} (hz : z ∉ ⋃ k < N, Metric.ball (u k) δ) :
    firstMatch u δ N z = 0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    classical
    change (if z ∈ Metric.ball (u k) δ then k else firstMatch u δ k z) = 0
    have hzk : z ∉ Metric.ball (u k) δ := fun h ↦
      hz (mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, h⟩)
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hzk]
    exact ih fun h ↦ hz (by
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨j, hj.trans (Nat.lt_succ_self k), hzj⟩)

/-- **Support-restricted quantizer with small displacement.** For `1 ≤ p` and a Borel probability
measure `η` with finite `p`-th moment on a second-countable metric space `Z`, for every `δ > 0`
there exist a nonempty finite subset `s ⊆ η.support` and a measurable map `T : Z → Z` taking all
values in `s` with `eLpNorm (fun z ↦ edist z (T z)) (ENNReal.ofReal p) η ≤ ENNReal.ofReal (2 * δ)`.
-/
theorem exists_quantizer_support_eLpNorm_edist_le {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {p : ℝ} (hp : 1 ≤ p) {η : Measure Z}
    [IsProbabilityMeasure η] (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal p) η)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset Z) (T : Z → Z),
      s.Nonempty ∧ (s : Set Z) ⊆ η.support ∧ Measurable T ∧ (∀ z, T z ∈ s) ∧
        eLpNorm (fun z ↦ edist z (T z)) (ENNReal.ofReal p) η ≤ ENNReal.ofReal (2 * δ) := by
  classical
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hsupp_ne : η.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero η)
  have _ : Nonempty η.support := hsupp_ne.to_subtype
  set u : ℕ → Z := fun k ↦ (TopologicalSpace.denseSeq (η.support : Set Z) k : Z)
  have hu_mem : ∀ k, u k ∈ η.support := fun k ↦
    (TopologicalSpace.denseSeq (η.support : Set Z) k).property
  have hu_dense : ∀ z ∈ η.support, ∃ k, z ∈ Metric.ball (u k) δ := by
    intro z hz
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1
      (TopologicalSpace.denseRange_denseSeq (η.support : Set Z)) ⟨z, hz⟩ δ hδ
    rw [Subtype.dist_eq] at hk
    exact ⟨k, by simpa [Metric.mem_ball, u] using hk⟩
  let f : Z → ℝ≥0∞ := fun z ↦ edist (u 0) z
  have hf_meas : Measurable f := measurable_edist.comp (measurable_const.prodMk measurable_id)
  let A : ℕ → Set Z := fun N ↦ η.support \ ⋃ k < N, Metric.ball (u k) δ
  have hA_meas : ∀ N, MeasurableSet (A N) := fun N ↦
    Measure.isClosed_support.measurableSet.diff
      (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hA_anti : Antitone A := fun m n hmn z hz ↦
    ⟨hz.1, fun h ↦ hz.2 (by
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨k, hk.trans_le hmn, hzk⟩)⟩
  have hA_empty : (⋂ N : ℕ, A N) = ∅ := by
    refine iInter_eq_empty_iff.2 fun z ↦ ?_
    by_cases hz : z ∈ η.support
    · obtain ⟨k, hzk⟩ := hu_dense z hz
      exact ⟨k + 1, fun h ↦ h.2 (mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, hzk⟩)⟩
    · exact ⟨0, fun h ↦ hz h.1⟩
  let ν : Measure Z := η.withDensity fun z ↦ f z ^ p
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_withDensity <| by
    have hfin := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hq0 hq_top (u 0) η).1 hη
    rwa [hq_toReal] at hfin
  have hδp_pos : 0 < ENNReal.ofReal δ ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top
  have hlim : Tendsto (fun N ↦ ν (A N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (fun N ↦ (hA_meas N).nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top _ _⟩
    rwa [hA_empty, measure_empty] at h
  obtain ⟨N₀, hN₀⟩ := (hlim.eventually (ge_mem_nhds hδp_pos)).exists
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_le : ν (A N) ≤ ENNReal.ofReal δ ^ p :=
    (measure_mono (hA_anti (le_max_left N₀ 1))).trans hN₀
  let s : Finset Z := (Finset.range N).image u
  let T : Z → Z := fun z ↦ u (firstMatch u δ N z)
  have hT_meas : Measurable T :=
    (Measurable.of_discrete (f := u)).comp (measurable_firstMatch u δ N)
  have hs_ne : s.Nonempty := ⟨u 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hN1, rfl⟩⟩
  have hs_sub : (s : Set Z) ⊆ η.support := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    exact hu_mem k
  have hTs : ∀ z, T z ∈ s := fun z ↦
    Finset.mem_image.2 ⟨firstMatch u δ N z, Finset.mem_range.2 (firstMatch_lt u δ hN1 z), rfl⟩
  refine ⟨s, T, hs_ne, hs_sub, hT_meas, hTs, ?_⟩
  have hae_bound : ∀ᵐ z ∂η, edist z (T z) ≤ ENNReal.ofReal δ + (A N).indicator f z := by
    filter_upwards [Measure.support_mem_ae (μ := η)] with z hz
    by_cases hU : z ∈ ⋃ k < N, Metric.ball (u k) δ
    · have hball := mem_ball_firstMatch_of_mem_iUnion u δ N hU
      rw [Metric.mem_ball] at hball
      have hle : edist z (T z) ≤ ENNReal.ofReal δ := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hball.le
      exact hle.trans le_self_add
    · have hTz : T z = u 0 := by simp [T, firstMatch_eq_zero_of_notMem_iUnion u δ N hU]
      rw [Set.indicator_of_mem (s := A N) ⟨hz, hU⟩, hTz, edist_comm]
      exact le_add_self
  have hind : eLpNorm ((A N).indicator f) q η ≤ ENNReal.ofReal δ := by
    refine (ENNReal.rpow_le_rpow_iff hp_pos).1 ?_
    rw [← hq_toReal, eLpNorm_indicator_eq_eLpNorm_restrict (hA_meas N).nullMeasurableSet,
      TauCeti.eLpNorm_rpow_eq_lintegral hq0 hq_top hf_meas.aemeasurable, hq_toReal,
      ← withDensity_apply _ (hA_meas N)]
    exact hN_le
  have hdisp_meas : AEStronglyMeasurable (fun z ↦ edist z (T z)) η :=
    (measurable_edist.comp (measurable_id.prodMk hT_meas)).aestronglyMeasurable
  calc eLpNorm (fun z ↦ edist z (T z)) q η
      ≤ eLpNorm ((fun _ : Z ↦ ENNReal.ofReal δ) + (A N).indicator f) q η :=
        eLpNorm_mono_eNorm_ae hdisp_meas hae_bound
    _ ≤ eLpNorm (fun _ : Z ↦ ENNReal.ofReal δ) q η + eLpNorm ((A N).indicator f) q η :=
        eLpNorm_add_le hq1
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
        refine add_le_add ?_ hind
        rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero η)]
        simp
    _ = ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_add hδ.le hδ.le, two_mul]

end SupportQuantizer

/-! ### 2. Conditional ball measures and bounded-density mixtures -/

section CondBallMixture

/-- Conditioning a finite measure `γ` on a metric ball `Metric.ball c r` centered at a point
`c ∈ γ.support` with radius `0 < r` yields a probability measure within `W_q`-distance
`ENNReal.ofReal r` of `Measure.dirac c`. -/
theorem wassersteinEDist_cond_ball_dirac_le {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [SecondCountableTopology Z] {γ : Measure Z} [IsFiniteMeasure γ]
    {c : Z} (hc : c ∈ γ.support) {r : ℝ} (hr : 0 < r) (q : ℝ≥0∞) :
    IsProbabilityMeasure (γ[|Metric.ball c r]) ∧
      TauCeti.wassersteinEDist q (γ[|Metric.ball c r]) (Measure.dirac c) ≤ ENNReal.ofReal r := by
  have hpos : 0 < γ (Metric.ball c r) :=
    (Measure.mem_support_iff_forall c).1 hc _ (Metric.ball_mem_nhds c hr)
  have hprob : IsProbabilityMeasure (γ[|Metric.ball c r]) :=
    cond_isProbabilityMeasure hpos.ne'
  refine ⟨hprob, ?_⟩
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
  have hae : ∀ᵐ z ∂γ[|Metric.ball c r], edist z c ≤ ENNReal.ofReal r := by
    filter_upwards [ae_cond_mem measurableSet_ball] with z hz
    rw [Metric.mem_ball] at hz
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hz.le
  calc eLpNorm (fun z ↦ edist z c) q (γ[|Metric.ball c r])
      ≤ eLpNorm (fun _ : Z ↦ ENNReal.ofReal r) q (γ[|Metric.ball c r]) :=
        eLpNorm_mono_eNorm_ae measurable_edist_left.aestronglyMeasurable hae
    _ ≤ ENNReal.ofReal r := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [eLpNorm_exponent_zero aestronglyMeasurable_const]
        · rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero _)]
          simp

/-- A finite weighted sum `∑ c ∈ s, w c • γ[|Metric.ball c r]` over centers `c ∈ γ.support` is
represented by a bounded nonnegative measurable real density with respect to `γ`. -/
theorem sum_smul_cond_ball_eq_withDensity {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (γ : Measure Z) [IsFiniteMeasure γ] (s : Finset Z)
    (hs : (s : Set Z) ⊆ γ.support) (w : Z → ℝ≥0∞) (hw : ∀ c ∈ s, w c ≠ ∞)
    {r : ℝ} (hr : 0 < r) :
    let V : Z → ℝ := fun z ↦
      ∑ c ∈ s, (w c).toReal * (Metric.ball c r).indicator (fun _ ↦ (γ.real (Metric.ball c r))⁻¹) z
    let C : ℝ := ∑ c ∈ s, (w c).toReal / γ.real (Metric.ball c r)
    Measurable V ∧ (∀ z, 0 ≤ V z ∧ V z ≤ C) ∧
      ∑ c ∈ s, w c • γ[|Metric.ball c r] = γ.withDensity (fun z ↦ ENNReal.ofReal (V z)) := by
  classical
  intro V C
  have hmeas : Measurable V := by
    refine Finset.measurable_sum s fun c _ ↦ ?_
    exact (measurable_const.indicator measurableSet_ball).const_mul _
  have hbound : ∀ z, 0 ≤ V z ∧ V z ≤ C := by
    intro z
    constructor
    · refine Finset.sum_nonneg fun c _ ↦ ?_
      refine mul_nonneg ENNReal.toReal_nonneg ?_
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 measureReal_nonneg) z
    · refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ inv_nonneg.2 measureReal_nonneg) z
  refine ⟨hmeas, hbound, ?_⟩
  let f : Z → Z → ℝ≥0∞ := fun c z ↦
    w c * (Metric.ball c r).indicator (fun _ ↦ (γ (Metric.ball c r))⁻¹) z
  have hf_meas : ∀ c, Measurable (f c) := fun c ↦
    (measurable_const.indicator measurableSet_ball).const_mul _
  have hterm : ∀ c ∈ s, w c • γ[|Metric.ball c r] = γ.withDensity (f c) := by
    intro c hc
    have hind_meas : Measurable ((Metric.ball c r).indicator (fun _ ↦ (γ (Metric.ball c r))⁻¹)) :=
      measurable_const.indicator measurableSet_ball
    rw [show f c = w c • (Metric.ball c r).indicator (fun _ ↦ (γ (Metric.ball c r))⁻¹) from rfl,
      withDensity_smul (w c) hind_meas, withDensity_indicator measurableSet_ball,
      withDensity_const]
    rfl
  have hsum_withDensity : ∀ t : Finset Z,
      ∑ c ∈ t, γ.withDensity (f c) = γ.withDensity (∑ c ∈ t, f c) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat, ih,
        withDensity_add_left (hf_meas a)]
  have hV_ofReal : (fun z ↦ ENNReal.ofReal (V z)) = ∑ c ∈ s, f c := by
    funext z
    rw [Finset.sum_apply, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hpos : 0 < γ (Metric.ball c r) :=
        (Measure.mem_support_iff_forall c).1 (hs hc) _ (Metric.ball_mem_nhds c hr)
      have hreal_pos : 0 < γ.real (Metric.ball c r) :=
        ENNReal.toReal_pos hpos.ne' (measure_ne_top γ _)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hw c hc)]
      congr 1
      by_cases hz : z ∈ Metric.ball c r
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
          ENNReal.ofReal_inv_of_pos hreal_pos, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top γ _)]
      · simp [hz]
    · intro c _
      exact mul_nonneg ENNReal.toReal_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.2 measureReal_nonneg) z)
  calc ∑ c ∈ s, w c • γ[|Metric.ball c r]
      = ∑ c ∈ s, γ.withDensity (f c) := Finset.sum_congr rfl hterm
    _ = γ.withDensity (∑ c ∈ s, f c) := hsum_withDensity s
    _ = γ.withDensity (fun z ↦ ENNReal.ofReal (V z)) := by rw [hV_ofReal]

end CondBallMixture

/-! ### 3. Bounded-density `W_p` approximation theorem and `WassersteinSpace` corollary -/

section BoundedDensityApprox

private theorem fst_finset_sum {X Y : Type*} [MeasurableSpace Y]
    (s : Finset X) (μ : X → Measure (Y × Y)) :
    (∑ c ∈ s, μ c).fst = ∑ c ∈ s, (μ c).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Measure.fst_add, ih]

private theorem snd_finset_sum {X Y : Type*} [MeasurableSpace Y]
    (s : Finset X) (μ : X → Measure (Y × Y)) :
    (∑ c ∈ s, μ c).snd = ∑ c ∈ s, (μ c).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Measure.snd_add, ih]

private theorem sum_restrict_fiber_eq {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (η : Measure Z) (s : Finset Z) {T : Z → Z} (hT : Measurable T) (hTs : ∀ z, T z ∈ s) :
    ∑ c ∈ s, η.restrict (T ⁻¹' {c}) = η := by
  ext E hE
  rw [_root_.sum_apply]
  have hterm : ∀ c ∈ s, (η.restrict (T ⁻¹' {c})) E = η (E ∩ T ⁻¹' {c}) := fun c _ ↦
    Measure.restrict_apply hE
  rw [Finset.sum_congr rfl hterm, ← measure_biUnion_finset]
  · congr 1
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_prop]
    exact ⟨fun ⟨_, _, hzE, _⟩ ↦ hzE, fun hzE ↦ ⟨T z, hTs z, hzE, rfl⟩⟩
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  · intro c _
    exact hE.inter (hT (measurableSet_singleton c))

private theorem exists_boundedDensity_wassersteinEDist_le {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {p : ℝ} (hp : 1 ≤ p)
    {γ η : Measure Z} [IsProbabilityMeasure γ] [IsProbabilityMeasure η]
    (hγ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) γ)
    (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal p) η) (hsupp : η.support ⊆ γ.support)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η' : Measure Z) (V : Z → ℝ) (C : ℝ),
      IsProbabilityMeasure η' ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) η' ∧
      Measurable V ∧ (∀ z, 0 ≤ V z ∧ V z ≤ C) ∧
      η' = γ.withDensity (fun z ↦ ENNReal.ofReal (V z)) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p) η' η ≤ ENNReal.ofReal (3 * δ) := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  obtain ⟨s, T, _, hs_sub, hT_meas, hTs, hT_disp⟩ :=
    exists_quantizer_support_eLpNorm_edist_le hp hη hδ
  have hsγ : (s : Set Z) ⊆ γ.support := hs_sub.trans hsupp
  let w : Z → ℝ≥0∞ := fun c ↦ η (T ⁻¹' {c})
  have hw_fin : ∀ c ∈ s, w c ≠ ∞ := fun c _ ↦ measure_ne_top η _
  let ρ : Z → Measure Z := fun c ↦ γ[|Metric.ball c δ]
  have hρ_prob : ∀ c ∈ s, IsProbabilityMeasure (ρ c) := fun c hc ↦
    (wassersteinEDist_cond_ball_dirac_le (hsγ hc) hδ q).1
  let η' : Measure Z := ∑ c ∈ s, w c • ρ c
  have hmix := sum_smul_cond_ball_eq_withDensity γ s hsγ w hw_fin hδ
  dsimp only at hmix
  obtain ⟨hV_meas, hVC, hη'_dens⟩ := hmix
  have hsum_restrict : ∑ c ∈ s, η.restrict (T ⁻¹' {c}) = η :=
    sum_restrict_fiber_eq η s hT_meas hTs
  let π : Measure (Z × Z) := ∑ c ∈ s, (ρ c).prod (η.restrict (T ⁻¹' {c}))
  have hπ_fst : π.fst = η' := by
    rw [fst_finset_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have : IsProbabilityMeasure (ρ c) := hρ_prob c hc
    rw [Measure.fst, Measure.map_fst_prod, Measure.restrict_apply_univ]
  have hπ_snd : π.snd = η := by
    calc π.snd
        = ∑ c ∈ s, ((ρ c).prod (η.restrict (T ⁻¹' {c}))).snd := snd_finset_sum _ _
      _ = ∑ c ∈ s, η.restrict (T ⁻¹' {c}) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have : IsProbabilityMeasure (ρ c) := hρ_prob c hc
          exact Measure.snd_prod (μ := ρ c) (ν := η.restrict (T ⁻¹' {c}))
      _ = η := hsum_restrict
  have hπ_coup : TauCeti.IsCoupling π η' η := ⟨hπ_fst, hπ_snd⟩
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [← hπ_coup.measure_univ_right, measure_univ]⟩
  have hη'_prob : IsProbabilityMeasure η' :=
    ⟨by rw [hπ_coup.measure_univ_eq, measure_univ]⟩
  have hη'_mom : TauCeti.HasFiniteMoment q η' := by
    change TauCeti.HasFiniteMoment q (∑ c ∈ s, w c • γ[|Metric.ball c δ])
    rw [hη'_dens]
    exact hasFiniteMoment_withDensity_ofReal_le hγ fun z ↦ (hVC z).2
  have hae_ball : ∀ᵐ z ∂π, edist z.1 (T z.2) ≤ ENNReal.ofReal δ := by
    rw [ae_finsetSum_measure_iff]
    intro c hc
    have : IsProbabilityMeasure (ρ c) := hρ_prob c hc
    let πc := (ρ c).prod (η.restrict (T ⁻¹' {c}))
    have h1 : ∀ᵐ z ∂πc, z.1 ∈ Metric.ball c δ := by
      have hfst_ac : πc.fst ≪ ρ c := by
        rw [Measure.fst, Measure.map_fst_prod]
        exact Measure.smul_absolutelyContinuous
      have hqmp : QuasiMeasurePreserving Prod.fst πc (ρ c) :=
        ⟨measurable_fst.aemeasurable, hfst_ac⟩
      exact hqmp.ae (ae_cond_mem measurableSet_ball)
    have h2 : ∀ᵐ z ∂πc, z.2 ∈ T ⁻¹' {c} := by
      have hsnd_mp : MeasurePreserving Prod.snd πc (η.restrict (T ⁻¹' {c})) :=
        ⟨measurable_snd, Measure.snd_prod⟩
      exact hsnd_mp.quasiMeasurePreserving.ae
        (ae_restrict_mem (hT_meas (measurableSet_singleton c)))
    filter_upwards [h1, h2] with z hz1 hz2
    have hTz : T z.2 = c := hz2
    rw [hTz, edist_dist]
    exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hz1).le
  have hdist_le : TauCeti.wassersteinEDist q η' η ≤ ENNReal.ofReal (3 * δ) := by
    refine (TauCeti.wassersteinEDist_le hπ_coup q).trans ?_
    have htri : ∀ z : Z × Z, edist z.1 z.2 ≤ edist z.1 (T z.2) + edist (T z.2) z.2 :=
      fun z ↦ edist_triangle z.1 (T z.2) z.2
    have hm1 : Measurable fun z : Z × Z ↦ edist z.1 (T z.2) :=
      measurable_edist.comp (measurable_fst.prodMk (hT_meas.comp measurable_snd))
    have hm2 : Measurable fun z : Z × Z ↦ edist (T z.2) z.2 :=
      measurable_edist.comp ((hT_meas.comp measurable_snd).prodMk measurable_snd)
    calc eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) q π
        ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 (T z.2) + edist (T z.2) z.2) q π :=
          eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable (fun z ↦ by simpa using htri z)
      _ ≤ eLpNorm (fun z : Z × Z ↦ edist z.1 (T z.2)) q π +
            eLpNorm (fun z : Z × Z ↦ edist (T z.2) z.2) q π :=
          eLpNorm_add_le hq1
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (2 * δ) := by
          refine add_le_add ?_ ?_
          · calc eLpNorm (fun z : Z × Z ↦ edist z.1 (T z.2)) q π
                ≤ eLpNorm (fun _ : Z × Z ↦ ENNReal.ofReal δ) q π :=
                  eLpNorm_mono_eNorm_ae hm1.aestronglyMeasurable hae_ball
              _ = ENNReal.ofReal δ := by
                  rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero π)]
                  simp
          · have hcomp : eLpNorm (fun z : Z × Z ↦ edist (T z.2) z.2) q π =
                eLpNorm (fun y : Z ↦ edist (T y) y) q η :=
              eLpNorm_comp_measurePreserving
                (measurable_edist.comp (hT_meas.prodMk measurable_id)).aestronglyMeasurable
                hπ_coup.measurePreserving_snd
            rw [hcomp]
            have hcomm : (fun y : Z ↦ edist (T y) y) = fun y : Z ↦ edist y (T y) :=
              funext fun y ↦ edist_comm (T y) y
            rw [hcomm]
            exact hT_disp
      _ = ENNReal.ofReal (3 * δ) := by
          rw [← ENNReal.ofReal_add hδ.le (by positivity)]
          ring_nf
  exact ⟨η', _, _, hη'_prob, hη'_mom, hV_meas, hVC, hη'_dens, hdist_le⟩

/-- **Bounded-density `W_p` approximation.** On a second-countable Borel metric space `Z`, for
`1 ≤ p` and Borel probability measures `γ` and `η` with finite `p`-th moments satisfying
`η.support ⊆ γ.support`, there exist sequences `ηs : ℕ → Measure Z`, `V : ℕ → Z → ℝ`, and
`C : ℕ → ℝ` such that each `ηs n` is a probability measure of finite `p`-th moment with bounded
measurable density `0 ≤ V n ≤ C n` with respect to `γ`, and `W_p(ηs n, η) → 0`. -/
theorem exists_boundedDensity_tendsto_wassersteinEDist {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] {p : ℝ} (hp : 1 ≤ p)
    {γ η : Measure Z} [IsProbabilityMeasure γ] [IsProbabilityMeasure η]
    (hγ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) γ)
    (hη : TauCeti.HasFiniteMoment (ENNReal.ofReal p) η) (hsupp : η.support ⊆ γ.support) :
    ∃ (ηs : ℕ → Measure Z) (V : ℕ → Z → ℝ) (C : ℕ → ℝ),
      (∀ n, IsProbabilityMeasure (ηs n) ∧
        TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ηs n) ∧
        Measurable (V n) ∧ (∀ z, 0 ≤ V n z ∧ V n z ≤ C n) ∧
        ηs n = γ.withDensity (fun z ↦ ENNReal.ofReal (V n z))) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) η) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / (4 * (n + 1 : ℝ))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hstep : ∀ n, ∃ (η' : Measure Z) (V : Z → ℝ) (C : ℝ),
      IsProbabilityMeasure η' ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) η' ∧
      Measurable V ∧ (∀ z, 0 ≤ V z ∧ V z ≤ C) ∧
      η' = γ.withDensity (fun z ↦ ENNReal.ofReal (V z)) ∧
      TauCeti.wassersteinEDist (ENNReal.ofReal p) η' η ≤ ENNReal.ofReal (3 * δ n) :=
    fun n ↦ exists_boundedDensity_wassersteinEDist_le hp hγ hη hsupp (hδ_pos n)
  choose ηs V C hprob hmom hV_meas hVC hdens hW using hstep
  refine ⟨ηs, V, C, fun n ↦ ⟨hprob n, hmom n, hV_meas n, hVC n, hdens n⟩, ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (3 * δ n)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ 3 * δ n) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using hinv.const_mul (3 / 4 : ℝ)
      have heq : (fun n : ℕ ↦ (3 / 4 : ℝ) * ((n : ℝ) + 1)⁻¹) = fun n : ℕ ↦ 3 * δ n := by
        funext n
        dsimp only [δ]
        field_simp
      exact heq ▸ hmul
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ bot_le) hW

/-- **Bounded-density approximation in `TauCeti.WassersteinSpace`.** On a second-countable
standard Borel metric space `Z`, for `[Fact (1 ≤ ENNReal.ofReal p)]` and `γ, η` in
`TauCeti.WassersteinSpace (ENNReal.ofReal p) Z` satisfying `η.support ⊆ γ.support`, there exists a
sequence `ηs` in `TauCeti.WassersteinSpace (ENNReal.ofReal p) Z` with bounded measurable
densities `0 ≤ V n ≤ C n` with respect to `γ` converging to `η` in the `p`-Wasserstein topology. -/
theorem exists_seq_boundedDensity_tendsto_wassersteinSpace {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [StandardBorelSpace Z]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (γ η : TauCeti.WassersteinSpace (ENNReal.ofReal p) Z)
    (hsupp : ((η : ProbabilityMeasure Z) : Measure Z).support ⊆
      ((γ : ProbabilityMeasure Z) : Measure Z).support) :
    ∃ (ηs : ℕ → TauCeti.WassersteinSpace (ENNReal.ofReal p) Z) (V : ℕ → Z → ℝ) (C : ℕ → ℝ),
      (∀ n, Measurable (V n) ∧ (∀ z, 0 ≤ V n z ∧ V n z ≤ C n) ∧
        ((ηs n : ProbabilityMeasure Z) : Measure Z) =
          ((γ : ProbabilityMeasure Z) : Measure Z).withDensity
            (fun z ↦ ENNReal.ofReal (V n z))) ∧
      Tendsto ηs atTop (𝓝 η) := by
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.1 Fact.out
  obtain ⟨ηm, V, C, hprops, hlim⟩ :=
    exists_boundedDensity_tendsto_wassersteinEDist hp γ.hasFiniteMoment η.hasFiniteMoment hsupp
  let ηs : ℕ → TauCeti.WassersteinSpace (ENNReal.ofReal p) Z := fun n ↦
    TauCeti.WassersteinSpace.mk (⟨ηm n, (hprops n).1⟩ : ProbabilityMeasure Z) (hprops n).2.1
  have hcoe : ∀ n, ((ηs n : ProbabilityMeasure Z) : Measure Z) = ηm n := fun n ↦ by
    have h1 : (ηs n : ProbabilityMeasure Z) = (⟨ηm n, (hprops n).1⟩ : ProbabilityMeasure Z) :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h1]
    rfl
  refine ⟨ηs, V, C, fun n ↦ ?_, ?_⟩
  · refine ⟨(hprops n).2.2.1, (hprops n).2.2.2.1, ?_⟩
    rw [hcoe n]
    exact (hprops n).2.2.2.2
  · rw [tendsto_iff_edist_tendsto_0]
    refine hlim.congr fun n ↦ ?_
    rw [TauCeti.WassersteinSpace.edist_def, hcoe n]

end BoundedDensityApprox

/-! ### 4. Concrete examples and sharpness counterexamples on `ℝ` -/

section Examples

/-- Any real Gaussian distribution `ProbabilityTheory.gaussianReal μ v` has finite `p`-th moment
for every real exponent `p`. -/
theorem hasFiniteMoment_gaussianReal {p : ℝ} (μ : ℝ) (v : ℝ≥0) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal p) (gaussianReal μ v) := by
  refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
  refine (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top (μ := μ)
    (v := v)).congr_eNorm measurable_edist_right.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  simp [eDist_eq_eNorm_sub]

private theorem support_gaussianReal_eq_univ (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).support = Set.univ := by
  rw [gaussianReal_of_var_ne_zero μ hv, Measure.support_withDensity_eq
    (measurable_gaussianPDF μ v).aemeasurable
    (ae_of_all _ fun x ↦ (gaussianPDF_pos μ hv x).ne'), Measure.support_eq_univ]

/-- **Singular-target example on `ℝ`.** For every `1 ≤ p`, the Dirac mass `Measure.dirac 0`
admits a sequence of probability measures with bounded measurable densities relative to the
standard Gaussian `ProbabilityTheory.gaussianReal 0 1` converging to `Measure.dirac 0` in `W_p`,
even though `Measure.dirac 0` is not absolutely continuous with respect to `gaussianReal 0 1`. -/
theorem exists_boundedDensity_tendsto_gaussian_dirac_zero {p : ℝ} (hp : 1 ≤ p) :
    ∃ (ηs : ℕ → Measure ℝ) (V : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      (∀ n, IsProbabilityMeasure (ηs n) ∧
        TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ηs n) ∧
        Measurable (V n) ∧ (∀ z, 0 ≤ V n z ∧ V n z ≤ C n) ∧
        ηs n = (gaussianReal 0 1).withDensity (fun z ↦ ENNReal.ofReal (V n z))) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 0))
        atTop (𝓝 0) :=
  exists_boundedDensity_tendsto_wassersteinEDist hp (hasFiniteMoment_gaussianReal 0 1)
    (TauCeti.hasFiniteMoment_dirac _ 0)
    (by rw [support_gaussianReal_eq_univ 0 one_ne_zero]; exact Set.subset_univ _)

/-- **`TauCeti.WassersteinSpace` example on `ℝ`.** Inside `TauCeti.WassersteinSpace
(ENNReal.ofReal p) ℝ` for `[Fact (1 ≤ ENNReal.ofReal p)]`, `Measure.dirac 0` is a limit of
bounded-density probability measures with respect to `ProbabilityTheory.gaussianReal 0 1`. -/
theorem exists_seq_boundedDensity_tendsto_wassersteinSpace_gaussian_dirac_zero
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    let γ : TauCeti.WassersteinSpace (ENNReal.ofReal p) ℝ :=
      TauCeti.WassersteinSpace.mk (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)
        (hasFiniteMoment_gaussianReal 0 1)
    let η : TauCeti.WassersteinSpace (ENNReal.ofReal p) ℝ :=
      TauCeti.WassersteinSpace.mk (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)
        (TauCeti.hasFiniteMoment_dirac _ 0)
    ∃ (ηs : ℕ → TauCeti.WassersteinSpace (ENNReal.ofReal p) ℝ) (V : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      (∀ n, Measurable (V n) ∧ (∀ z, 0 ≤ V n z ∧ V n z ≤ C n) ∧
        ((ηs n : ProbabilityMeasure ℝ) : Measure ℝ) =
          ((γ : ProbabilityMeasure ℝ) : Measure ℝ).withDensity
            (fun z ↦ ENNReal.ofReal (V n z))) ∧
      Tendsto ηs atTop (𝓝 η) := by
  intro γ η
  refine exists_seq_boundedDensity_tendsto_wassersteinSpace γ η ?_
  have hγ_eq : ((γ : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 1 := by
    have h1 : (γ : ProbabilityMeasure ℝ) =
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h1]
    rfl
  rw [hγ_eq, support_gaussianReal_eq_univ 0 one_ne_zero]
  exact Set.subset_univ _

/-- **Sharpness counterexample on `ℝ` (atomic base measure).** Taking `γ = Measure.dirac 0` and
`η = Measure.dirac 1` violates `η.support ⊆ γ.support` while satisfying every other hypothesis
(probability, finite `p`-moment for all `1 ≤ p`). No sequence of probability measures
`ηs n = (Measure.dirac 0).withDensity (f n)` (in particular, no bounded-density sequence) can
converge to `Measure.dirac 1` in `W_p`: every such `ηs n` equals `Measure.dirac 0` and remains at
constant `W_p`-distance `1` from `Measure.dirac 1`. -/
theorem not_tendsto_wassersteinEDist_withDensity_dirac_zero_one {p : ℝ} (hp : 1 ≤ p)
    {ηs : ℕ → Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞}
    (hprob : ∀ n, IsProbabilityMeasure (ηs n))
    (hdens : ∀ n, ηs n = (Measure.dirac (0 : ℝ)).withDensity (f n)) :
    ¬ (Measure.dirac (1 : ℝ)).support ⊆ (Measure.dirac (0 : ℝ)).support ∧
      (∀ n, TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 1) = 1) ∧
      ¬ Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 1))
        atTop (𝓝 0) := by
  have hnot_supp : ¬ (Measure.dirac (1 : ℝ)).support ⊆ (Measure.dirac (0 : ℝ)).support := by
    simp only [Measure.support_dirac, closure_singleton, Set.singleton_subset_iff,
      Set.mem_singleton_iff]
    norm_num
  have hq0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.2 hp)).ne'
  have hconst : ∀ n, TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 1) = 1 := by
    intro n
    have _ : IsProbabilityMeasure (ηs n) := hprob n
    have hac : ηs n ≪ Measure.dirac (0 : ℝ) := by
      rw [hdens n]
      exact withDensity_absolutelyContinuous _ _
    have hη_eq : ηs n = Measure.dirac (0 : ℝ) := by
      have hzero : ∀ s : Set ℝ, MeasurableSet s → (0 : ℝ) ∉ s → ηs n s = 0 := fun s hs h0 ↦
        hac (by simp [Measure.dirac_apply' _ hs, h0])
      simpa using Measure.eq_smul_dirac_of_forall_notMem (ηs n) (0 : ℝ) hzero
    rw [hη_eq, TauCeti.wassersteinEDist_dirac_dirac hq0]
    simp [edist_dist]
  refine ⟨hnot_supp, hconst, fun ht ↦ ?_⟩
  have heq : (1 : ℝ≥0∞) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) ht
  exact one_ne_zero heq

/-- **Direct existential sharpness counterexample on `ℝ`.** When `γ = Measure.dirac 0` and
`η = Measure.dirac 1`, all standing hypotheses of `exists_boundedDensity_tendsto_wassersteinEDist`
hold except `η.support ⊆ γ.support`, and the bounded-density `W_p`-approximation conclusion is
false. -/
theorem not_exists_boundedDensity_tendsto_dirac_zero_one {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) (Measure.dirac (0 : ℝ)) ∧
      IsProbabilityMeasure (Measure.dirac (1 : ℝ)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) (Measure.dirac (1 : ℝ)) ∧
      ¬ (Measure.dirac (1 : ℝ)).support ⊆ (Measure.dirac (0 : ℝ)).support ∧
      ¬ ∃ (ηs : ℕ → Measure ℝ) (V : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
        (∀ n, IsProbabilityMeasure (ηs n) ∧
          TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ηs n) ∧
          Measurable (V n) ∧ (∀ z, 0 ≤ V n z ∧ V n z ≤ C n) ∧
          ηs n = (Measure.dirac (0 : ℝ)).withDensity (fun z ↦ ENNReal.ofReal (V n z))) ∧
        Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 1))
          atTop (𝓝 0) := by
  refine ⟨inferInstance, TauCeti.hasFiniteMoment_dirac _ 0, inferInstance,
    TauCeti.hasFiniteMoment_dirac _ 1, ?_, ?_⟩
  · exact (not_tendsto_wassersteinEDist_withDensity_dirac_zero_one hp
      (ηs := fun _ ↦ Measure.dirac (0 : ℝ)) (f := fun _ _ ↦ 1)
      (fun _ ↦ inferInstance) (fun _ ↦ by simp)).1
  · rintro ⟨ηs, V, C, hprops, hlim⟩
    exact (not_tendsto_wassersteinEDist_withDensity_dirac_zero_one hp
      (fun n ↦ (hprops n).1) (fun n ↦ (hprops n).2.2.2.2)).2.2 hlim

/-- **Sharpness counterexample on `ℝ` (atomless base measure).** For the uniform probability
measure `γ = volume.restrict (Set.Icc (0 : ℝ) 1)` and `η = Measure.dirac 2`, `γ` and `η` both have
finite `p`-th moment for all `1 ≤ p`, `η.support ⊈ γ.support`, and every probability measure
`ηs n = γ.withDensity (f n)` stays at `W_p`-distance at least `1` from `Measure.dirac 2`, hence
cannot converge to `Measure.dirac 2` in `W_p`. -/
theorem not_tendsto_wassersteinEDist_withDensity_uniform_dirac_two {p : ℝ} (hp : 1 ≤ p)
    {ηs : ℕ → Measure ℝ} {f : ℕ → ℝ → ℝ≥0∞}
    (hprob : ∀ n, IsProbabilityMeasure (ηs n))
    (hdens : ∀ n, ηs n = (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (f n)) :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ¬ (Measure.dirac (2 : ℝ)).support ⊆ (volume.restrict (Set.Icc (0 : ℝ) 1)).support ∧
      (∀ n, 1 ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 2)) ∧
      ¬ Tendsto (fun n ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 2))
        atTop (𝓝 0) := by
  let γ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hγ_prob : IsProbabilityMeasure γ := ⟨by simp [γ]⟩
  have hγ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal p) γ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) isCompact_Icc.isBounded
      (ae_restrict_mem measurableSet_Icc)
  have hnot_supp : ¬ (Measure.dirac (2 : ℝ)).support ⊆ γ.support := by
    intro hsub
    have h2 : (2 : ℝ) ∈ γ.support := hsub (by simp)
    have h2_icc : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hsub' : γ.support ⊆ Set.Icc (0 : ℝ) 1 := by
        have h := Measure.support_restrict_subset (μ := volume) (s := Set.Icc (0 : ℝ) 1)
        rw [closure_Icc] at h
        exact h.trans Set.inter_subset_left
      exact hsub' h2
    norm_num at h2_icc
  have hq1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hge : ∀ n, 1 ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) (ηs n) (Measure.dirac 2) := by
    intro n
    have _ : IsProbabilityMeasure (ηs n) := hprob n
    have hac : ηs n ≪ γ := by
      rw [hdens n]
      exact withDensity_absolutelyContinuous _ _
    have hnull : ηs n (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
      hac (by rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
        measure_empty])
    have hae_icc : ∀ᵐ x ∂(ηs n), x ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hnull
    have hae_dist : ∀ᵐ x ∂(ηs n), (1 : ℝ≥0∞) ≤ edist x 2 := by
      filter_upwards [hae_icc] with x hx
      have h1 : (1 : ℝ) ≤ dist x 2 := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
        linarith [hx.2]
      rw [edist_dist]
      simpa using ENNReal.ofReal_le_ofReal h1
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    calc (1 : ℝ≥0∞) = eLpNorm (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (ENNReal.ofReal p) (ηs n) := by
          rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero (ηs n))]
          simp
      _ ≤ eLpNorm (fun x : ℝ ↦ edist x 2) (ENNReal.ofReal p) (ηs n) :=
          eLpNorm_mono_eNorm_ae aestronglyMeasurable_const (by simpa using hae_dist)
  refine ⟨hγ_prob, hγ_mom, hnot_supp, hge, fun ht ↦ ?_⟩
  have h0 : 1 ≤ (0 : ℝ≥0∞) := ge_of_tendsto ht (.of_forall hge)
  exact not_le_of_gt zero_lt_one h0

end Examples

end MeasureTheory
