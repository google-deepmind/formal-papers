module

public import PaperLib.MeasureTheory.Geometric.Kirchheim
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Kirchheim's Rectifiable Norm Approximation and Hausdorff Density Theorem

This module builds on `PaperLib.MeasureTheory.Geometric.Kirchheim` to establish Kirchheim's
local norm-approximation and Hausdorff density theorems on countably `n`-rectifiable sets
(Kirchheim 1994, Theorem 9):

1. **Compact relative norm-approximation cover**
   (`LipschitzWith.exists_isCompact_norm_approx_cover`):
   the regular metric-differentiable locus of a Lipschitz map `F : EuclideanSpace ℝ (Fin n) → Y`
   is covered by countably many compact sets on which `F` is uniformly `(1 ± η)`-bi-Lipschitz
   with respect to positive-definite seminorms `N i`.
2. **Upper Hausdorff density bound**
   (`MeasureTheory.ae_limsup_hausdorffMeasure_inter_closedBall_div_le_one`):
   for any `μH[d]`-null-measurable set `A` of finite `d`-dimensional Hausdorff measure (`d ≥ 0`)
   in a metric Borel space, the upper `d`-density of `A` is at most `1` at `μH[d]`-almost every
   `x ∈ A`.
3. **Rectifiable local norm approximation and full Hausdorff density**:
   at `μH[n]`-almost every `x` of a `μH[n]`-null-measurable countably `n`-rectifiable set `E ⊆ X`,
   there exist a positive-definite seminorm `N_x` on `ℝ^n`, a map `g_x : X → ℝ^n` with `g_x x = 0`,
   and a closed totally bounded subset `C_x ⊆ E` (compact when `X` is complete) of `μH[n]`-density
   `1` at `x` on which `g_x` is asymptotically isometric onto `(ℝ^n, N_x)`. When `μH[n] E ≠ ∞`,
   `E \ C_x` has `n`-density `0` and `E` itself has `n`-density `1` at `μH[n]`-almost every `x ∈ E`.

## Main declarations

- `LipschitzWith.exists_isCompact_norm_approx_cover`: countable compact cover of the regular locus
  with prescribed relative seminorm distortion.
- `MeasureTheory.nullMeasurableSet_euclideanHausdorffMeasure_iff`,
  `MeasureTheory.ae_limsup_hausdorffMeasure_inter_closedBall_div_le_one`: upper Hausdorff density
  bound.
- `TauCeti.CountablyRectifiable.ae_exists_closed_norm_approx`,
  `TauCeti.CountablyRectifiable.ae_exists_isCompact_norm_approx`,
  `TauCeti.CountablyRectifiable.ae_exists_closed_norm_approx_and_density`,
  `TauCeti.CountablyRectifiable.exists_isCompact_norm_approx_closedBall_pi`: Kirchheim's local norm
  approximation and Hausdorff density theorem on rectifiable sets
  and its non-Euclidean `ℓ_∞^n` unit-cube witness.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric MeasureTheory Measure Set Module
open scoped ENNReal NNReal Topology Pointwise lp

namespace LipschitzWith

/-- **Compact relative norm-approximation cover of the regular metric-differentiable locus**:
for any Lipschitz map `F : EuclideanSpace ℝ (Fin n) → Y` and `0 < η`, the regular locus where
`metricDeriv F u` is positive definite is covered by countably many compact sets `K i` carrying
positive-definite seminorms `N i` and radii `ρ i > 0` with relative distortion `≤ η`. -/
theorem exists_isCompact_norm_approx_cover {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} {L : ℝ≥0} (hF : LipschitzWith L F) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) (N : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
      (ρ : ℕ → ℝ),
      (∀ i, IsCompact (K i)) ∧ (∀ i, ∀ v, N i v = 0 → v = 0) ∧ (∀ i, 0 < ρ i) ∧
      {u | MetricDifferentiableAt F u ∧ ∀ v, metricDeriv F u v = 0 → v = 0} ⊆ ⋃ i, K i ∧
      (∀ i, ∀ u ∈ K i, ∀ y, ‖y - u‖ < ρ i →
        (1 - η) * N i (y - u) ≤ dist (F y) (F u) ∧ dist (F y) (F u) ≤ (1 + η) * N i (y - u)) ∧
      (∀ i, ∀ u ∈ K i, ∀ w ∈ K i,
        (1 - η) * N i (u - w) ≤ dist (F u) (F w) ∧ dist (F u) (F w) ≤ (1 + η) * N i (u - w)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let R : Set E := {u | MetricDifferentiableAt F u ∧ ∀ v, metricDeriv F u v = 0 → v = 0}
  rcases R.eq_empty_or_nonempty with hR0 | ⟨u₀, hu₀R⟩
  · refine ⟨fun _ ↦ ∅, fun _ ↦ normSeminorm ℝ E, fun _ ↦ 1, fun _ ↦ isCompact_empty,
      fun _ v hv ↦ norm_eq_zero.1 (by rwa [coe_normSeminorm] at hv), fun _ ↦ one_pos,
      ?_, by simp, by simp⟩
    change R ⊆ _; simp [hR0]
  let B₁ : Set E := closedBall (0 : E) 1
  have : CompactSpace B₁ := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let Φ (z : R) : C(B₁, ℝ) := ⟨fun v ↦ metricDeriv F z.val v.val,
    (metricDeriv F z.val).continuous_of_finiteDimensional.comp continuous_subtypeVal⟩
  choose cz _ hcz_pos _ hcz_le using
    fun z : R ↦ (metricDeriv F z.val).exists_pos_mul_norm_le z.property.2
  let U (z : R) : Set C(B₁, ℝ) := Metric.ball (Φ z) ((η / 2) * cz z)
  obtain ⟨T₀, hT₀_cnt, hT₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ ↦ isOpen_ball)
  have hT₀_ne : T₀.Nonempty := by
    have hmem : Φ ⟨u₀, hu₀R⟩ ∈ ⋃ z ∈ T₀, U z := by
      rw [hT₀_eq]
      exact mem_iUnion.2 ⟨⟨u₀, hu₀R⟩, mem_ball_self (mul_pos (half_pos hη) (hcz_pos _))⟩
    obtain ⟨z, hzT₀, _⟩ := mem_iUnion₂.1 hmem; exact ⟨z, hzT₀⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let W (z : R) (q : ℕ) : Set E := {u | ∀ y : E, ‖y - u‖ < 1 / (q + 1 : ℝ) →
    (1 - η) * metricDeriv F z.val (y - u) ≤ dist (F y) (F u) ∧
      dist (F y) (F u) ≤ (1 + η) * metricDeriv F z.val (y - u)}
  have hW_closed (z : R) (q : ℕ) : IsClosed (W z q) := by
    rw [show W z q = ⋂ y : E, ({u : E | 1 / (q + 1 : ℝ) ≤ ‖y - u‖} ∪
        {u : E | (1 - η) * metricDeriv F z.val (y - u) ≤ dist (F y) (F u) ∧
          dist (F y) (F u) ≤ (1 + η) * metricDeriv F z.val (y - u)}) by
      ext u; simp only [W, mem_ofPred_eq, mem_iInter, mem_union]
      exact forall_congr' fun _ ↦ by rw [imp_iff_not_or, not_lt]]
    refine isClosed_iInter fun y ↦ IsClosed.union
      (isClosed_le continuous_const (by fun_prop : Continuous fun u : E ↦ ‖y - u‖)) ?_
    have hN_cont : Continuous fun u : E ↦ metricDeriv F z.val (y - u) :=
      (metricDeriv F z.val).continuous_of_finiteDimensional.comp (by fun_prop)
    have hF_cont : Continuous fun u : E ↦ dist (F y) (F u) := continuous_const.dist hF.continuous
    exact (isClosed_le (continuous_const.mul hN_cont) hF_cont).inter
      (isClosed_le hF_cont (continuous_const.mul hN_cont))
  let : Countable T₀ := hT₀_cnt.to_subtype; let : Nonempty T₀ := hT₀_ne.to_subtype
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (T₀ × ℕ × ℕ)
  let K (i : ℕ) : Set E :=
    W (e i).1.val (e i).2.1 ∩ closedBall (d (e i).2.2) (1 / (3 * ((e i).2.1 + 1 : ℝ)))
  let N (i : ℕ) : Seminorm ℝ E := metricDeriv F (e i).1.val.val
  let ρ (i : ℕ) : ℝ := 1 / ((e i).2.1 + 1 : ℝ)
  refine ⟨K, N, ρ, fun i ↦ (isCompact_closedBall _ _).of_isClosed_subset
      ((hW_closed _ _).inter isClosed_closedBall) inter_subset_right,
    fun i ↦ (e i).1.val.property.2, fun i ↦ by positivity,
    fun u huR ↦ ?_, fun i u huK y hy ↦ huK.1 y hy, fun i u huK w hwK ↦ ?_⟩
  · have hmem : Φ ⟨u, huR⟩ ∈ ⋃ z ∈ T₀, U z := by
      rw [hT₀_eq]
      exact mem_iUnion.2 ⟨⟨u, huR⟩, mem_ball_self (mul_pos (half_pos hη) (hcz_pos _))⟩
    obtain ⟨z, hzT₀, huUz⟩ := mem_iUnion₂.1 hmem
    have hdist_Φ := (ContinuousMap.dist_lt_iff (mul_pos (half_pos hη) (hcz_pos z))).1
      (mem_ball.1 huUz)
    have hnorm_diff (v : E) :
        |metricDeriv F u v - metricDeriv F z.val v| ≤ (η / 2) * metricDeriv F z.val v := by
      rcases eq_or_ne v 0 with rfl | hv; · simp
      have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hb1 : ‖v‖⁻¹ • v ∈ B₁ := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv0.le),
          inv_mul_cancel₀ hv0.ne']
      have h1 := (hdist_Φ ⟨‖v‖⁻¹ • v, hb1⟩).le; rw [Real.dist_eq] at h1
      have hsc := mul_le_mul_of_nonneg_left h1 hv0.le
      change ‖v‖ * |metricDeriv F u (‖v‖⁻¹ • v) - metricDeriv F z.val (‖v‖⁻¹ • v)| ≤ _ at hsc
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hv0.le),
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hv0), mul_inv_cancel_left₀ hv0.ne'] at hsc
      exact hsc.trans (by
        rw [mul_comm ‖v‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcz_le z v).1 (half_pos hη).le)
    obtain ⟨δ, hδ, hmd_u⟩ := hasMetricDerivAt_iff.1 huR.1.hasMetricDerivAt ((η / 2) * cz z)
      (mul_pos (half_pos hη) (hcz_pos z))
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 (hd u)
      (1 / (3 * (q + 1 : ℝ))) (by positivity)
    obtain ⟨i, hi⟩ := he_surj (⟨z, hzT₀⟩, q, j)
    refine mem_iUnion.2 ⟨i, ?_⟩
    dsimp only [K]; rw [hi]; refine ⟨fun y hy ↦ ?_, mem_closedBall.2 hj.le⟩
    have hmd1 := @hmd_u y u (hy.trans hq) (by simpa [sub_self] using hδ)
    simp only [sub_self, norm_zero, add_zero] at hmd1
    have hmd2 : |dist (F y) (F u) - metricDeriv F u (y - u)| ≤
        (η / 2) * metricDeriv F z.val (y - u) :=
      hmd1.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcz_le z (y - u)).1 (half_pos hη).le)
    have hnd := hnorm_diff (y - u)
    exact ⟨by linarith [(abs_le.1 hmd2).1, (abs_le.1 hnd).1],
      by linarith [(abs_le.1 hmd2).2, (abs_le.1 hnd).2]⟩
  · have hwu : ‖w - u‖ < ρ i := by
      have hw1 := mem_closedBall_iff_norm.1 hwK.2; have hu1 := mem_closedBall_iff_norm.1 huK.2
      have htri : ‖w - u‖ ≤ ‖w - d (e i).2.2‖ + ‖u - d (e i).2.2‖ := by
        simpa [sub_sub_sub_cancel_right] using
          _root_.norm_sub_le (w - d (e i).2.2) (u - d (e i).2.2)
      have hpos : (0 : ℝ) < (e i).2.1 + 1 := by positivity
      have h23 : 2 / (3 * ((e i).2.1 + 1 : ℝ)) < ρ i := by
        dsimp [ρ]; rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
      linarith [show 1 / (3 * ((e i).2.1 + 1 : ℝ)) + 1 / (3 * ((e i).2.1 + 1 : ℝ)) =
        2 / (3 * ((e i).2.1 + 1 : ℝ)) by ring]
    have hpair := huK.1 w hwu
    rwa [dist_comm (F w) (F u), ← neg_sub u w, map_neg_eq_map] at hpair

end LipschitzWith

namespace MeasureTheory

/-- Null measurability with respect to normalized Euclidean Hausdorff measure `μHE[n]` is
equivalent to null measurability with respect to raw Hausdorff measure `μH[n]`. -/
@[simp] theorem nullMeasurableSet_euclideanHausdorffMeasure_iff {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {s : Set X} :
    NullMeasurableSet s μHE[n] ↔ NullMeasurableSet s μH[(n : ℝ)] := by
  rw [euclideanHausdorffMeasure_def, ENNReal.smul_def, nullMeasurableSet_smul_measure_iff
    (ENNReal.coe_ne_zero.2 (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n))]

/-- **Upper Hausdorff density bound**: for any `μH[d]`-null
measurable set `A` of finite `d`-dimensional Hausdorff measure (`d ≥ 0`) in a metric Borel space,
the upper `d`-density of `A` is at most `1` at `μH[d]`-almost every `x ∈ A`. -/
theorem ae_limsup_hausdorffMeasure_inter_closedBall_div_le_one {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℝ} (_hd : 0 ≤ d) {A : Set X}
    (hA : NullMeasurableSet A μH[d]) (hAfin : μH[d] A ≠ ∞) : ∀ᵐ x ∂μH[d], x ∈ A →
      limsup (fun r ↦ μH[d] (closedBall x r ∩ A) / (2 * ENNReal.ofReal r) ^ d) (𝓝[>] 0) ≤ 1 := by
  obtain ⟨A₀, hA₀A, hA₀, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  have hA₀fin : μH[d] A₀ ≠ ∞ := ne_top_of_le_ne_top hAfin (measure_mono hA₀A)
  let μ : Measure X := μH[d].restrict A₀
  have : IsFiniteMeasure μ := ⟨by rw [restrict_apply_univ]; exact hA₀fin.lt_top⟩
  let c (k : ℕ) : ℝ≥0∞ := 1 + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  let B (k : ℕ) : Set X :=
    {x | x ∈ A₀ ∧ ∃ᶠ r in 𝓝[>] 0, c k * ENNReal.ofReal (2 * r) ^ d ≤ μ (closedBall x r)}
  have hB_null (k : ℕ) : μH[d] (B k) = 0 := by
    have hle : c k * μH[d] (B k) ≤ μH[d] (B k) :=
      (Measure.mul_hausdorffMeasure_le_measure μ (A := B k) (fun _ hx ↦ hx.2)).trans
        (Measure.restrict_apply_le A₀ (B k))
    have hfin : μH[d] (B k) ≠ ∞ := ne_top_of_le_ne_top hA₀fin (measure_mono fun _ hx ↦ hx.1)
    by_contra hne
    have hgt : μH[d] (B k) * 1 < μH[d] (B k) * c k := ENNReal.mul_lt_mul_right hne hfin
      (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (by simp)))
    rw [mul_one, mul_comm] at hgt; exact hgt.not_ge hle
  have hae_A₀ : ∀ᵐ x ∂μH[d], x ∈ A → x ∈ A₀ := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) (ae_eq_set.1 hA₀ae).2
    rw [mem_ofPred_eq] at hx; push Not at hx; exact hx
  filter_upwards [hae_A₀, ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (hB_null k)]
    with x hxA₀ hxB hxA
  have hx0 : x ∈ A₀ := hxA₀ hxA
  have hle_ck (k : ℕ) :
      limsup (fun r ↦ μH[d] (closedBall x r ∩ A) / (2 * ENNReal.ofReal r) ^ d) (𝓝[>] 0) ≤ c k := by
    have hnot : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < c k * ENNReal.ofReal (2 * r) ^ d := by
      have h1 := hxB k; simp only [B, mem_ofPred_eq, hx0, true_and, not_frequently, not_le] at h1
      exact h1
    refine limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ ?_
    filter_upwards [self_mem_nhdsWithin, hnot] with r _ hlt
    have hball_eq : μH[d] (closedBall x r ∩ A) = μ (closedBall x r) := by
      rw [Measure.restrict_apply measurableSet_closedBall]; refine measure_congr ?_
      filter_upwards [hA₀ae] with y hy; exact and_congr_right' hy.symm
    rw [hball_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.div_le_of_le_mul hlt.le
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    simpa [c] using tendsto_const_nhds.add
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  exact ge_of_tendsto hc_tend (Eventually.of_forall hle_ck)

end MeasureTheory

namespace TauCeti.CountablyRectifiable

private lemma metricDeriv_bounds_of_ball {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} {N : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hu : MetricDifferentiableAt F u) {η ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ y, ‖y - u‖ < ρ →
      (1 - η) * N (y - u) ≤ dist (F y) (F u) ∧ dist (F y) (F u) ≤ (1 + η) * N (y - u))
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 - η) * N v ≤ metricDeriv F u v ∧ metricDeriv F u v ≤ (1 + η) * N v := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv; have hslope := hu.hasMetricDerivAt.tendsto_slope v
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - η) * N v ≤ t⁻¹ * dist (F (u + t • v)) (F u) ∧
      t⁻¹ * dist (F (u + t • v)) (F u) ≤ (1 + η) * N v := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hv0)] with t ⟨ht0, ht1⟩
    have h1 := hb (u + t • v) (by simpa [norm_smul, abs_of_pos ht0] using (lt_div_iff₀ hv0).1 ht1)
    simp only [add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg ht0.le] at h1
    exact ⟨(le_inv_mul_iff₀ ht0).2 (by linarith [h1.1]),
      (inv_mul_le_iff₀ ht0).2 (by linarith [h1.2])⟩
  exact ⟨ge_of_tendsto hslope (hev.mono fun _ h ↦ h.1),
    le_of_tendsto hslope (hev.mono fun _ h ↦ h.2)⟩

private lemma abs_one_sub_div_le_six_mul {η d nv nxv : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 6)
    (hd : 0 < d) (hd1 : (1 - η) * nv ≤ d) (hd2 : d ≤ (1 + η) * nv)
    (hn1 : (1 - η) * nv ≤ nxv) (hn2 : nxv ≤ (1 + η) * nv) : |1 - nxv / d| ≤ 6 * η := by
  have hnv0 : 0 ≤ nv := by nlinarith
  have h1 : (1 - 6 * η) * d ≤ nxv := (mul_le_mul_of_nonneg_left hd2 (by linarith)).trans
    ((by ring : (1 - 6 * η) * ((1 + η) * nv) = ((1 - 6 * η) * (1 + η)) * nv).trans_le
      ((mul_le_mul_of_nonneg_right (by nlinarith) hnv0).trans hn1))
  have h2 : nxv ≤ (1 + 6 * η) * d := hn2.trans ((mul_le_mul_of_nonneg_right
    (by nlinarith : 1 + η ≤ (1 + 6 * η) * (1 - η)) hnv0).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd1 (by linarith)))
  exact abs_le.2 ⟨by linarith [(div_le_iff₀ hd).2 h2], by linarith [(le_div_iff₀ hd).2 h1]⟩

private lemma exists_closed_norm_approx_cover_coarse {n : ℕ} {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} {K : ℝ≥0} (hF : LipschitzWith K F)
    {Z : Set X} (hZc : IsClosed Z) {ι : Z → Y} (hι : Isometry ι)
    {E₀ : Set X} (hE₀m : MeasurableSet E₀) {K₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₀ : IsCompact K₀) {N₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    (hN₀ : ∀ v, N₀ v = 0 → v = 0)
    (hK₀_bi : ∀ u ∈ K₀, ∀ w ∈ K₀, (1 / 2 : ℝ) * N₀ (u - w) ≤ dist (F u) (F w))
    (hR_null : μH[(n : ℝ)] (Subtype.val '' (ι ⁻¹' (F '' {u | MetricDifferentiableAt F u ∧
      ∀ v, metricDeriv F u v = 0 → v = 0}ᶜ))) = 0) :
    ∃ (C : ℕ → Set X), (∀ m, IsClosed (C m) ∧ TotallyBounded (C m) ∧ C m ⊆ E₀) ∧
      μH[(n : ℝ)] ((E₀ ∩ Subtype.val '' (ι ⁻¹' (F '' K₀))) \ ⋃ m, C m) = 0 ∧
      ∀ m, ∀ᵐ x ∂μH[(n : ℝ)], x ∈ C m →
        ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n)),
          (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
          Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ C m) / (2 * ENNReal.ofReal r) ^ n)
            (𝓝[>] 0) (𝓝 1) ∧
          ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ C m ∩ closedBall x r₀, ∀ z ∈ C m ∩ closedBall x r₀,
            y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let R : Set V := {u | MetricDifferentiableAt F u ∧ ∀ v, metricDeriv F u v = 0 → v = 0}
  let pull (S : Set V) : Set X := Subtype.val '' (ι ⁻¹' (F '' S))
  have hmem_pull {S : Set V} {x : X} : x ∈ pull S ↔ ∃ hxZ : x ∈ Z, ∃ u ∈ S, F u = ι ⟨x, hxZ⟩ :=
    ⟨by rintro ⟨⟨_, hxZ⟩, ⟨u, huS, hFu⟩, rfl⟩; exact ⟨hxZ, u, huS, hFu⟩,
      fun ⟨hxZ, u, huS, hFu⟩ ↦ ⟨⟨x, hxZ⟩, ⟨u, huS, hFu⟩, rfl⟩⟩
  have hpull_c {S : Set V} (hS : IsCompact S) : IsClosed (pull S) :=
    hZc.isClosedMap_subtypeVal _ ((hS.image hF.continuous).isClosed.preimage hι.continuous)
  have hpull_tb {S : Set V} (hS : IsCompact S) : TotallyBounded (pull S) :=
    (totallyBounded_preimage hι.isUniformInducing
      (hS.image hF.continuous).totallyBounded).image isometry_subtypeVal.uniformContinuous
  choose hxZ u₀ hu₀ hFu₀ using fun p : pull K₀ ↦ hmem_pull.1 p.property
  let φ₀ : X → V := fun x ↦ if hx : x ∈ pull K₀ then u₀ ⟨x, hx⟩ else 0
  obtain ⟨c₀, _, hc₀, _, hN₀_le⟩ := N₀.exists_pos_mul_norm_le hN₀
  have hφ₀_lip : LipschitzOnWith (Real.toNNReal (2 / c₀)) φ₀ (pull K₀) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm,
        show φ₀ x = u₀ ⟨x, hx⟩ from dite_eq_left_of_eq_true (eq_true hx),
        show φ₀ y = u₀ ⟨y, hy⟩ from dite_eq_left_of_eq_true (eq_true hy)]
      have hbi := (mul_le_mul_of_nonneg_left (hN₀_le _).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        (hK₀_bi _ (hu₀ ⟨x, hx⟩) _ (hu₀ ⟨y, hy⟩))
      have hbi' : 1 / 2 * (c₀ * ‖u₀ ⟨x, hx⟩ - u₀ ⟨y, hy⟩‖) ≤ dist x y := by
        rw [hFu₀ ⟨x, hx⟩, hFu₀ ⟨y, hy⟩, hι.dist_eq, Subtype.dist_eq] at hbi; exact hbi
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
  obtain ⟨φ, _, hφ_eq⟩ := hφ₀_lip.extend_finite_dimension
  have hφ_app {x : X} (hx : x ∈ pull K₀) : φ x = u₀ ⟨x, hx⟩ := by
    rw [← hφ_eq hx]; exact dite_eq_left_of_eq_true (eq_true hx)
  have hdist_Fφ {x y : X} (hx : x ∈ pull K₀) (hy : y ∈ pull K₀) :
      dist (F (φ x)) (F (φ y)) = dist x y := by
    rw [hφ_app hx, hφ_app hy, hFu₀ ⟨x, hx⟩, hFu₀ ⟨y, hy⟩, hι.dist_eq]; rfl
  have hφ_sub {S : Set V} {x : X} (hx : x ∈ pull (S ∩ K₀)) : φ x ∈ S := by
    obtain ⟨hxZ', u, ⟨huS, huK₀⟩, hFu⟩ := hmem_pull.1 hx
    have hxK₀ : x ∈ pull K₀ := hmem_pull.2 ⟨hxZ', u, huK₀, hFu⟩
    have hd0 : dist (F u) (F (φ x)) = 0 := by rw [hφ_app hxK₀, hFu₀ ⟨x, hxK₀⟩, hFu]; simp
    have h0 : N₀ (u - φ x) = 0 := le_antisymm
      (by linarith [hK₀_bi u huK₀ (φ x) (hφ_app hxK₀ ▸ hu₀ ⟨x, hxK₀⟩)]) (apply_nonneg _ _)
    rwa [← sub_eq_zero.1 (hN₀ _ h0)]
  have hφ_anti {S : Set X} (hS : S ⊆ pull K₀) :
      μH[(n : ℝ)] S ≤ (K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (φ '' S) := by
    have hanti : AntilipschitzWith K (fun a : S ↦ φ a.val) := AntilipschitzWith.of_le_mul_dist
      fun a b ↦ (hdist_Fφ (hS a.property) (hS b.property)).symm.trans_le (hF.dist_le_mul _ _)
    rw [show S = Subtype.val '' (univ : Set S) by simp,
      isometry_subtypeVal.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
      show φ '' (Subtype.val '' (univ : Set S)) = (fun a : S ↦ φ a.val) '' univ by ext; simp]
    exact hanti.le_hausdorffMeasure_image (Nat.cast_nonneg n) univ
  let G : Set X := E₀ ∩ pull K₀
  have hGm : MeasurableSet G := hE₀m.inter (hpull_c hK₀).measurableSet
  have hG_fin : μH[(n : ℝ)] G ≠ ∞ := by
    obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall (0 : V)
    have hsub : φ '' G ⊆ closedBall (0 : V) (max R₀ 0) := by
      rintro _ ⟨x, hxG, rfl⟩
      exact (closedBall_subset_closedBall (le_max_left R₀ 0))
        (hR₀ (hφ_app hxG.2 ▸ hu₀ ⟨x, hxG.2⟩))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ?_)
      ((hφ_anti inter_subset_right).trans (mul_le_mul_right (measure_mono hsub) _))
    rw [show (n : ℝ) = (finrank ℝ V : ℝ) by simp [V],
      Measure.hausdorffMeasure_closedBall_normed (0 : V) (le_max_right R₀ 0)]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
  let μ : Measure X := μH[(n : ℝ)].restrict G
  have : IsFiniteMeasure μ := ⟨by rw [restrict_apply_univ]; exact hG_fin.lt_top⟩
  let η (k : ℕ) : ℝ := (1 / 6 : ℝ) * (1 / ((k : ℝ) + 1))
  have hη0 (k : ℕ) : 0 < η k := by positivity
  have hη6 (k : ℕ) : η k ≤ 1 / 6 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    dsimp [η]; linarith
  choose Kk Nk ρk hKk hNk hρk hRk hball_k hpair_k using fun k : ℕ ↦
    hF.exists_isCompact_norm_approx_cover (hη0 k)
  let Ak (k j : ℕ) : Set X := G ∩ pull (Kk k j ∩ K₀)
  have hAk_m (k j : ℕ) : MeasurableSet (Ak k j) :=
    hGm.inter (hpull_c ((hKk k j).inter_right hK₀.isClosed)).measurableSet
  let Dk (k : ℕ) : ℕ → Set X := disjointed (Ak k)
  have hDk_m (k j : ℕ) : MeasurableSet (Dk k j) := MeasurableSet.disjointed (hAk_m k) j
  have hDk_cov (k : ℕ) : G \ pull Rᶜ ⊆ ⋃ j, Dk k j := by
    rw [iUnion_disjointed]; rintro x ⟨⟨hxE₀, hxK₀⟩, hxR⟩
    have hφR : φ x ∈ R := by
      by_contra hnR
      exact hxR (hmem_pull.2 ⟨hxZ ⟨x, hxK₀⟩, φ x, hnR,
        by rw [hφ_app hxK₀, hFu₀ ⟨x, hxK₀⟩]⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hRk k hφR)
    exact mem_iUnion.2 ⟨j, ⟨hxE₀, hxK₀⟩, hmem_pull.2 ⟨hxZ ⟨x, hxK₀⟩, φ x,
      ⟨hj, hφ_app hxK₀ ▸ hu₀ ⟨x, hxK₀⟩⟩, by rw [hφ_app hxK₀, hFu₀ ⟨x, hxK₀⟩]⟩⟩
  choose δ hδ_pos hδ_sum using fun m : ℕ ↦
    ENNReal.exists_pos_sum_of_countable' (by simp : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0) ℕ
  have hex_M (m k : ℕ) : ∃ M : ℕ,
      μ ((⋃ j, Dk k j) \ ⋃ j ∈ Finset.range (M + 1), Dk k j) < δ m k / 2 := by
    let S (M : ℕ) : Set X := (⋃ j, Dk k j) \ ⋃ j ∈ Finset.range (M + 1), Dk k j
    have hSm (M : ℕ) : NullMeasurableSet (S M) μ :=
      ((MeasurableSet.iUnion (hDk_m k)).diff
        (Finset.measurableSet_biUnion _ fun j _ ↦ hDk_m k j)).nullMeasurableSet
    have hanti : Antitone S := fun a b hab ↦
      sdiff_le_sdiff_left (biUnion_subset_biUnion_left (Finset.range_mono (by omega)))
    have hemp : ⋂ M, S M = ∅ := Set.ext fun x ↦ by
      simp only [S, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_empty_iff_false,
        iff_false]
      intro h; obtain ⟨j, hj⟩ := (h 0).1
      exact (h j).2 ⟨j, Nat.lt_succ_self j, hj⟩
    have htend := tendsto_measure_iInter_atTop (μ := μ) hSm hanti ⟨0, measure_ne_top μ _⟩
    rw [hemp, measure_empty] at htend
    exact (((tendsto_order.1 htend).2 _ (ENNReal.half_pos (hδ_pos m k).ne')).exists)
  choose M hM using hex_M
  choose δ' hδ'_pos hδ'_sum using fun (m k : ℕ) ↦
    ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos (hδ_pos m k).ne').ne' ℕ
  choose Cmk hCmk_sub hCmk_c hCmk_lt using fun (m k j : ℕ) ↦
    (hDk_m k j).exists_isClosed_sdiff_lt (measure_ne_top μ _) (hδ'_pos m k j).ne'
  let Umk (m k : ℕ) : Set X := ⋃ j ∈ Finset.range (M m k + 1), Cmk m k j
  let C (m : ℕ) : Set X := ⋂ k : ℕ, Umk m k
  have hCm_c (m : ℕ) : IsClosed (C m) :=
    isClosed_iInter fun k ↦ isClosed_biUnion_finset fun j _ ↦ hCmk_c m k j
  have hCm_G (m : ℕ) : C m ⊆ G := fun x hx ↦ by
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 (mem_iInter.1 hx 0)
    exact ((hCmk_sub m 0 j).trans (disjointed_subset _ _)) hj |>.1
  have hCm_diff_null : μH[(n : ℝ)] (G \ ⋃ m, C m) = 0 := by
    suffices h1 : μH[(n : ℝ)] ((G \ pull Rᶜ) \ ⋃ m, C m) = 0 by
      refine measure_mono_null (fun x ⟨hxG, hxU⟩ ↦ ?_) (measure_union_null h1 hR_null)
      exact by_cases (fun hxR : x ∈ pull Rᶜ ↦ Or.inr hxR) (fun hxR ↦ Or.inl ⟨⟨hxG, hxR⟩, hxU⟩)
    have hm_le (m : ℕ) : μ ((G \ pull Rᶜ) \ C m) ≤ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      have hcov_m : (G \ pull Rᶜ) \ C m ⊆ ⋃ k : ℕ, (⋃ j, Dk k j) \ Umk m k := by
        intro x ⟨hxGR, hxCm⟩; rw [mem_iInter, not_forall] at hxCm; obtain ⟨k, hxk⟩ := hxCm
        exact mem_iUnion.2 ⟨k, hDk_cov k hxGR, hxk⟩
      refine (measure_mono hcov_m).trans
        ((measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ ?_).trans (hδ_sum m).le))
      have hsplit : (⋃ j, Dk k j) \ Umk m k ⊆
          ((⋃ j, Dk k j) \ ⋃ j ∈ Finset.range (M m k + 1), Dk k j) ∪
            ⋃ j ∈ Finset.range (M m k + 1), (Dk k j \ Cmk m k j) := fun x ⟨hxD, hxU⟩ ↦ by
        by_cases hfin : x ∈ ⋃ j ∈ Finset.range (M m k + 1), Dk k j
        · obtain ⟨j, hjM, hjD⟩ := mem_iUnion₂.1 hfin
          exact Or.inr (mem_iUnion₂.2 ⟨j, hjM, hjD, fun hjC ↦ hxU (mem_iUnion₂.2 ⟨j, hjM, hjC⟩)⟩)
        · exact Or.inl ⟨hxD, hfin⟩
      have hfin_sum : ∑ j ∈ Finset.range (M m k + 1), μ (Dk k j \ Cmk m k j) ≤ δ m k / 2 :=
        (sum_le_tsum _).trans ((tsum_le_tsum fun j ↦ (hCmk_lt m k j).le).trans
          (hδ'_sum m k).le)
      exact (measure_mono hsplit).trans ((measure_union_le _ _).trans ((add_le_add (hM m k).le
        ((measure_biUnion_finset_le _ _).trans hfin_sum)).trans_eq (ENNReal.add_halves _)))
    have hμ0 : μ ((G \ pull Rᶜ) \ ⋃ m, C m) = 0 := nonpos_iff_eq_zero.1 <|
      ge_of_tendsto (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) <|
        Eventually.of_forall fun m ↦ (measure_mono (sdiff_le_sdiff_left
          (subset_iUnion C m))).trans (hm_le m)
    rwa [Measure.restrict_apply' hGm,
      inter_eq_self_of_subset_left (sdiff_subset.trans sdiff_subset)] at hμ0
  refine ⟨C, fun m ↦ ⟨hCm_c m, (hpull_tb hK₀).subset ((hCm_G m).trans inter_subset_right),
    (hCm_G m).trans inter_subset_left⟩, hCm_diff_null, fun m ↦ ?_⟩
  have hCm_fin : μH[(n : ℝ)] (C m) ≠ ∞ := ne_top_of_le_ne_top hG_fin (measure_mono (hCm_G m))
  have hae_up := MeasureTheory.ae_limsup_hausdorffMeasure_inter_closedBall_div_le_one
    (Nat.cast_nonneg n) (hCm_c m).nullMeasurableSet hCm_fin
  have hae_low (k j : ℕ) : ∀ᵐ x ∂μH[(n : ℝ)], x ∈ C m ∩ Cmk m k j →
      Tendsto (fun ρ ↦ (Nk k j).hausdorffMeasure (hNk k j)
        ((φ '' (C m ∩ Cmk m k j)) ∩ (Nk k j).closedBall (φ x) ρ) /
          (2 * ENNReal.ofReal ρ) ^ n) (𝓝[>] 0) (𝓝 1) := by
    set H : Set V := φ '' (C m ∩ Cmk m k j)
    set BadV : Set V := {u ∈ H | ¬ Tendsto (fun ρ ↦ (Nk k j).hausdorffMeasure (hNk k j)
        (H ∩ (Nk k j).closedBall u ρ) / (2 * ENNReal.ofReal ρ) ^ n) (𝓝[>] 0) (𝓝 1)}
    have hvol0 : volume BadV = 0 := by
      simpa [BadV, V, ae_iff, not_imp] using
        (Nk k j).ae_tendsto_hausdorffMeasure_inter_closedBall_div (hNk k j) (volume : Measure V) H
    have hBadV : μH[(n : ℝ)] BadV = 0 := by
      rw [show (n : ℝ) = (finrank ℝ V : ℝ) by simp [V],
        Measure.hausdorffMeasure_eq_mul_addHaar_normed (volume : Measure V), hvol0, mul_zero]
    rw [ae_iff]; refine nonpos_iff_eq_zero.1 ?_
    refine (hφ_anti fun x hx ↦ by
        rw [mem_ofPred_eq, not_imp] at hx; exact (hCm_G m hx.1.1).2).trans (le_of_eq ?_)
    have himg : φ '' {x | ¬ (x ∈ C m ∩ Cmk m k j →
        Tendsto (fun ρ ↦ (Nk k j).hausdorffMeasure (hNk k j)
          (H ∩ (Nk k j).closedBall (φ x) ρ) / (2 * ENNReal.ofReal ρ) ^ n) (𝓝[>] 0) (𝓝 1))} ⊆
        BadV := by
      rintro _ ⟨x, hx, rfl⟩; rw [mem_ofPred_eq, not_imp] at hx
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    rw [measure_mono_null himg hBadV, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hR_null, hae_up,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hae_low k j] with x hxR hx_up hx_low hxCm
  have hxK₀ : x ∈ pull K₀ := (hCm_G m hxCm).2
  have hφxR : φ x ∈ R := by
    by_contra hnR
    exact hxR (hmem_pull.2 ⟨hxZ ⟨x, hxK₀⟩, φ x, hnR, by rw [hφ_app hxK₀, hFu₀ ⟨x, hxK₀⟩]⟩)
  let Nx : Seminorm ℝ V := metricDeriv F (φ x)
  let gx : X → V := fun y ↦ φ y - φ x
  have hiso (k : ℕ) : ∃ j₀ ∈ Finset.range (M m k + 1), x ∈ Cmk m k j₀ ∧
      ∃ r₀ > 0, C m ∩ closedBall x r₀ ⊆ Cmk m k j₀ := by
    obtain ⟨j₀, hj₀M, hj₀x⟩ := mem_iUnion₂.1 (mem_iInter.1 hxCm k)
    let O : Set X := ⋃ j ∈ (Finset.range (M m k + 1)).erase j₀, Cmk m k j
    have hOc : IsClosed O := isClosed_biUnion_finset fun j _ ↦ hCmk_c m k j
    have hxO : x ∉ O := fun hmem ↦ by
      obtain ⟨j, hj_er, hjx⟩ := mem_iUnion₂.1 hmem
      exact (Finset.ne_of_mem_erase hj_er) ((disjoint_disjointed (Ak k)).eq
        (not_disjoint_iff.2 ⟨x, hCmk_sub m k j hjx, hCmk_sub m k j₀ hj₀x⟩))
    obtain ⟨r₀, hr₀, hballO⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (hOc.isOpen_compl.mem_nhds hxO)
    refine ⟨j₀, hj₀M, hj₀x, r₀, hr₀, fun y ⟨hyCm, hyB⟩ ↦ ?_⟩
    obtain ⟨j, hjM, hjy⟩ := mem_iUnion₂.1 (mem_iInter.1 hyCm k)
    rcases eq_or_ne j j₀ with rfl | hne; · exact hjy
    exact False.elim (hballO hyB (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hne, hjM⟩, hjy⟩))
  refine ⟨Nx, gx, hφxR.2, sub_self _, ?_, ?_⟩
  · refine tendsto_of_le_liminf_of_limsup_le ?_
      (by simpa only [ENNReal.rpow_natCast] using hx_up hxCm)
    have hliminf_k (k : ℕ) : ENNReal.ofReal ((1 - η k) / (1 + η k)) ^ n ≤
        liminf (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ C m) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) := by
      obtain ⟨j₀, _, hj₀x, _⟩ := hiso k
      set H : Set V := φ '' (C m ∩ Cmk m k j₀)
      have h1m : 0 < 1 - η k := by linarith [hη6 k]
      have h1p : 0 < 1 + η k := by linarith [hη0 k]
      have htend_comp : Tendsto (fun r : ℝ ↦ (Nk k j₀).hausdorffMeasure (hNk k j₀)
          (H ∩ (Nk k j₀).closedBall (φ x) (r / (1 + η k))) /
            (2 * ENNReal.ofReal (r / (1 + η k))) ^ n) (𝓝[>] 0) (𝓝 1) :=
        (hx_low k j₀ ⟨hxCm, hj₀x⟩).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.div_const (1 + η k)).tendsto' 0 0 (zero_div _)).mono_left
            nhdsWithin_le_nhds) (Filter.Eventually.mono self_mem_nhdsWithin
              fun r (hr : 0 < r) ↦ mem_Ioi.2 (div_pos hr h1p)))
      set ck : ℝ≥0∞ := ENNReal.ofReal ((1 - η k) / (1 + η k)) ^ n
      have hck_top : ck ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have htend_ck := (ENNReal.Tendsto.const_mul htend_comp (Or.inr hck_top))
      rw [mul_one] at htend_ck
      refine htend_ck.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun r ↦ ?_))
      let s : Set X := closedBall x r ∩ (C m ∩ Cmk m k j₀)
      have hinc : H ∩ (Nk k j₀).closedBall (φ x) (r / (1 + η k)) ⊆ φ '' s := by
        rintro _ ⟨⟨y, ⟨hyCm, hyCmk⟩, rfl⟩, hyN⟩
        refine ⟨y, ⟨mem_closedBall.2 ?_, hyCm, hyCmk⟩, rfl⟩
        have hyAk := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hyCmk
        have hxAk := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hj₀x
        rw [Seminorm.mem_closedBall] at hyN
        exact (hdist_Fφ hyAk.1.2 hxK₀).symm.trans_le
          (((hpair_k k j₀ _ (hφ_sub hyAk.2) _ (hφ_sub hxAk.2)).2).trans
            ((mul_le_mul_of_nonneg_left hyN h1p.le).trans_eq (mul_div_cancel₀ r h1p.ne')))
      have himg_le : (Nk k j₀).hausdorffMeasure (hNk k j₀) (φ '' s) ≤
          (ENNReal.ofReal (1 - η k)⁻¹) ^ n * μH[(n : ℝ)] (closedBall x r ∩ C m) := by
        have hlip_s : ∀ y₁ ∈ s, ∀ y₂ ∈ s,
            Nk k j₀ (φ y₁ - φ y₂) ≤ Real.toNNReal (1 - η k)⁻¹ * dist y₁ y₂ := fun y₁ hy₁ y₂ hy₂ ↦ by
          have h₁ := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hy₁.2.2
          have h₂ := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hy₂.2.2
          rw [Real.coe_toNNReal _ (inv_nonneg.2 h1m.le), inv_mul_eq_div, le_div_iff₀ h1m, mul_comm,
            ← hdist_Fφ h₁.1.2 h₂.1.2]
          exact (hpair_k k j₀ _ (hφ_sub h₁.2) _ (hφ_sub h₂.2)).1
        have hmeas := (Nk k j₀).hausdorffMeasure_image_le_of_apply_le_dist (hNk k j₀) hlip_s
        simp only [V, finrank_euclideanSpace_fin, ENNReal.ofNNReal_toNNReal] at hmeas
        exact hmeas.trans (by gcongr; exact fun y hy ↦ ⟨hy.1, hy.2.1⟩)
      let a := ENNReal.ofReal (1 - η k); let b := ENNReal.ofReal (1 + η k)
      let N_r := (Nk k j₀).hausdorffMeasure (hNk k j₀)
        (H ∩ (Nk k j₀).closedBall (φ x) (r / (1 + η k)))
      let D_r := (2 * ENNReal.ofReal (r / (1 + η k))) ^ n
      have hb0 : b ^ n ≠ 0 := pow_ne_zero n (ENNReal.ofReal_pos.2 h1p).ne'
      have hbtop : b ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have hb_den : b ^ n * D_r = (2 * ENNReal.ofReal r) ^ n := by
        dsimp only [D_r]
        rw [← mul_pow, mul_left_comm, ← ENNReal.ofReal_mul h1p.le, mul_div_cancel₀ r h1p.ne']
      have hck_b : b ^ n * ck = a ^ n := by
        rw [← mul_pow, ← ENNReal.ofReal_mul h1p.le, mul_div_cancel₀ _ h1p.ne']
      have ha_num : a ^ n * N_r ≤ μH[(n : ℝ)] (closedBall x r ∩ C m) :=
        (mul_le_mul_right ((measure_mono hinc).trans himg_le) (a ^ n)).trans_eq (by
          rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul h1m.le, mul_inv_cancel₀ h1m.ne',
            ENNReal.ofReal_one, one_pow, one_mul])
      calc ck * (N_r / D_r)
          = (ck * N_r) / D_r := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ = (b ^ n * (ck * N_r)) / (b ^ n * D_r) :=
              (ENNReal.mul_div_mul_left (ck * N_r) D_r hb0 hbtop).symm
        _ = (a ^ n * N_r) / (2 * ENNReal.ofReal r) ^ n := by rw [← mul_assoc, hck_b, hb_den]
        _ ≤ μH[(n : ℝ)] (closedBall x r ∩ C m) / (2 * ENNReal.ofReal r) ^ n :=
              ENNReal.div_le_div_right ha_num _
    have hη_tend : Tendsto η atTop (𝓝 0) := by
      simpa [η] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 6 : ℝ)
    have hck_tend : Tendsto (fun k ↦ ENNReal.ofReal ((1 - η k) / (1 + η k)) ^ n) atTop (𝓝 1) := by
      have hreal : Tendsto (fun k ↦ ((1 - η k) / (1 + η k)) ^ n) atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hη_tend).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hη_tend) (by norm_num)).pow n
      have hof : Tendsto (fun k ↦ ENNReal.ofReal (((1 - η k) / (1 + η k)) ^ n)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal hreal
      exact hof.congr fun k ↦
        ENNReal.ofReal_pow (div_nonneg (by linarith [hη6 k]) (by linarith [hη0 k])) n
    exact le_of_tendsto hck_tend (Eventually.of_forall hliminf_k)
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have h6η : 6 * η k ≤ ε := (by dsimp [η]; ring : 6 * η k = 1 / ((k : ℝ) + 1)).trans_le hk.le
    obtain ⟨j₀, _, hj₀x, r₀, hr₀, hsub_j₀⟩ := hiso k
    refine ⟨r₀, hr₀, fun y hy z hz hyz ↦ ?_⟩
    have hyAk := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hsub_j₀ hy
    have hzAk := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hsub_j₀ hz
    have hxAk := (hCmk_sub m k j₀).trans (disjointed_subset _ _) <| hj₀x
    have hpair_yz := hpair_k k j₀ (φ y) (hφ_sub hyAk.2) (φ z) (hφ_sub hzAk.2)
    rw [hdist_Fφ hyAk.1.2 hzAk.1.2] at hpair_yz
    have hmd_bds := metricDeriv_bounds_of_ball hφxR.1 (hρk k j₀)
      (hball_k k j₀ (φ x) (hφ_sub hxAk.2)) (φ y - φ z)
    have hgx : gx y - gx z = φ y - φ z := by dsimp [gx]; abel
    rw [hgx]
    exact (abs_one_sub_div_le_six_mul (hη0 k) (hη6 k) (dist_pos.2 hyz)
      hpair_yz.1 hpair_yz.2 hmd_bds.1 hmd_bds.2).trans h6η

private lemma exists_closed_norm_approx_cover_patch {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set (EuclideanSpace ℝ (Fin n))} {f : A → X}
    {K : ℝ≥0} (hf : LipschitzWith K f) {E₀ : Set X} (hE₀m : MeasurableSet E₀) :
    ∃ (C : ℕ → Set X), (∀ m, IsClosed (C m) ∧ TotallyBounded (C m) ∧ C m ⊆ E₀) ∧
      μH[(n : ℝ)] ((E₀ ∩ range f) \ ⋃ m, C m) = 0 ∧
      ∀ m, ∀ᵐ x ∂μH[(n : ℝ)], x ∈ C m →
        ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n)),
          (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
          Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ C m) / (2 * ENNReal.ofReal r) ^ n)
            (𝓝[>] 0) (𝓝 1) ∧
          ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ C m ∩ closedBall x r₀, ∀ z ∈ C m ∩ closedBall x r₀,
            y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let Z : Set X := closure (range f)
  have : TopologicalSpace.SeparableSpace Z :=
    (TopologicalSpace.isSeparable_range hf.continuous).closure.separableSpace
  let Y := ℓ^∞(ℕ, ℝ)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let ι : Z → Y := _root_.kuratowskiEmbedding Z
  have hι : Isometry ι := kuratowskiEmbedding.isometry Z
  let h₀ : V → Y := fun u ↦
    if hu : u ∈ A then ι ⟨f ⟨u, hu⟩, subset_closure (mem_range_self _)⟩ else 0
  have hh₀ : LipschitzOnWith K h₀ A := LipschitzOnWith.of_dist_le_mul fun u hu w hw ↦ by
    rw [show h₀ u = _ from dite_eq_left_of_eq_true (eq_true hu),
      show h₀ w = _ from dite_eq_left_of_eq_true (eq_true hw), hι.dist_eq]
    exact hf.dist_le_mul ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨F, hF, hFeq⟩ := hh₀.extend_lp_infty
  let R : Set V := {u | MetricDifferentiableAt F u ∧ ∀ v, metricDeriv F u v = 0 → v = 0}
  have hR_null : μH[(n : ℝ)] (Subtype.val '' (ι ⁻¹' (F '' Rᶜ))) = 0 := by
    have hFRc : μH[(n : ℝ)] (F '' Rᶜ) = 0 := by
      have hsplit : Rᶜ ⊆ {u | ¬ MetricDifferentiableAt F u} ∪
          {u | MetricDifferentiableAt F u ∧ ∃ v ≠ 0, metricDeriv F u v = 0} := fun u hu ↦ by
        by_cases hmd : MetricDifferentiableAt F u
        · refine Or.inr ⟨hmd, ?_⟩; rw [mem_compl_iff, mem_ofPred_eq, not_and] at hu
          have h := hu hmd; push Not at h; obtain ⟨v, hv0, hvne⟩ := h; exact ⟨v, hvne, hv0⟩
        · exact Or.inl hmd
      have hN1 : μH[(n : ℝ)] (F '' {u | ¬ MetricDifferentiableAt F u}) = 0 := by
        refine nonpos_iff_eq_zero.1 ((hF.hausdorffMeasure_image_le (Nat.cast_nonneg n) _).trans ?_)
        rw [show (n : ℝ) = (finrank ℝ V : ℝ) by simp [V],
          Measure.hausdorffMeasure_eq_mul_addHaar_normed (volume : Measure V),
          ae_iff.1 (hF.ae_metricDifferentiableAt volume), mul_zero, mul_zero]
      exact measure_mono_null (image_mono hsplit)
        (image_union F _ _ ▸ measure_union_null hN1 hF.hausdorffMeasure_image_singular_eq_zero)
    rw [isometry_subtypeVal.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
      hι.hausdorffMeasure_preimage (Or.inl (Nat.cast_nonneg n))]
    exact measure_mono_null inter_subset_left hFRc
  obtain ⟨K₀, N₀, _, hK₀, hN₀, _, hR_cov, _, hpair₀⟩ :=
    hF.exists_isCompact_norm_approx_cover (by norm_num : (0 : ℝ) < 1 / 2)
  choose Cq hCq_prop hCq_null hCq_ae using fun q : ℕ ↦
    exists_closed_norm_approx_cover_coarse hF isClosed_closure hι hE₀m (hK₀ q) (hN₀ q)
      (fun u hu w hw ↦ by linarith [(hpair₀ q u hu w hw).1]) hR_null
  let C (p : ℕ) : Set X := Cq p.unpair.1 p.unpair.2
  refine ⟨C, fun p ↦ hCq_prop p.unpair.1 p.unpair.2, ?_, fun p ↦ hCq_ae p.unpair.1 p.unpair.2⟩
  have hsub : (E₀ ∩ range f) \ ⋃ p, C p ⊆ Subtype.val '' (ι ⁻¹' (F '' Rᶜ)) ∪
      ⋃ q, (E₀ ∩ Subtype.val '' (ι ⁻¹' (F '' K₀ q))) \ ⋃ m, Cq q m := by
    rintro x ⟨⟨hxE₀, ⟨a, rfl⟩⟩, hxU⟩
    have hFa : F a.val = ι ⟨f a, subset_closure (mem_range_self a)⟩ := by
      rw [← hFeq a.property]; dsimp only [h₀]; exact dite_eq_left_of_eq_true (eq_true a.property)
    by_cases haR : a.val ∈ R
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (hR_cov haR)
      have hx_pull : f a ∈ Subtype.val '' (ι ⁻¹' (F '' K₀ q)) :=
        ⟨⟨f a, subset_closure (mem_range_self a)⟩, ⟨a.val, hq, hFa⟩, rfl⟩
      refine Or.inr (mem_iUnion.2 ⟨q, ⟨hxE₀, hx_pull⟩, fun hm ↦ hxU ?_⟩)
      obtain ⟨m, hm'⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨Nat.pair q m, by simpa [C] using hm'⟩
    · exact Or.inl ⟨⟨f a, subset_closure (mem_range_self a)⟩, ⟨a.val, haR, hFa⟩, rfl⟩
  exact measure_mono_null hsub (measure_union_null hR_null (measure_iUnion_null hCq_null))

private lemma exists_countable_closed_norm_approx_cover {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : CountablyRectifiable n E)
    (hEm : NullMeasurableSet E μH[(n : ℝ)]) :
    ∃ (C : ℕ → Set X), (∀ m, IsClosed (C m) ∧ TotallyBounded (C m) ∧ C m ⊆ E) ∧
      μH[(n : ℝ)] (E \ ⋃ m, C m) = 0 ∧
      ∀ m, ∀ᵐ x ∂μH[(n : ℝ)], x ∈ C m →
        ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n)),
          (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
          Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ C m) / (2 * ENNReal.ofReal r) ^ n)
            (𝓝[>] 0) (𝓝 1) ∧
          ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ C m ∩ closedBall x r₀, ∀ z ∈ C m ∩ closedBall x r₀,
            y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  obtain ⟨E₀, hE₀E, hE₀m, hE₀ae⟩ := hEm.exists_measurable_subset_ae_eq
  obtain ⟨A, f, hf_lip, hE_null⟩ := countablyRectifiable_iff.mp hE
  choose K hf using hf_lip
  have hE_null' : μH[(n : ℝ)] (E \ ⋃ i, range (f i)) = 0 := by
    rw [euclideanHausdorffMeasure_def, ENNReal.smul_def, smul_apply, smul_eq_mul, mul_eq_zero]
      at hE_null
    exact hE_null.resolve_left
      (ENNReal.coe_ne_zero.2 (addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n))
  choose Ci hCi_prop hCi_null hCi_ae using fun i : ℕ ↦
    exists_closed_norm_approx_cover_patch (hf i) hE₀m
  let C (p : ℕ) : Set X := Ci p.unpair.1 p.unpair.2
  refine ⟨C, fun p ↦ ⟨(hCi_prop p.unpair.1 p.unpair.2).1, (hCi_prop p.unpair.1 p.unpair.2).2.1,
    (hCi_prop p.unpair.1 p.unpair.2).2.2.trans hE₀E⟩, ?_, fun p ↦ hCi_ae p.unpair.1 p.unpair.2⟩
  have hsub : E \ ⋃ p, C p ⊆ (E \ E₀) ∪ (E \ ⋃ i, range (f i)) ∪
      ⋃ i, (E₀ ∩ range (f i)) \ ⋃ m, Ci i m := fun x ⟨hxE, hxU⟩ ↦ by
    by_cases hxE₀ : x ∈ E₀
    · by_cases hxf : x ∈ ⋃ i, range (f i)
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxf
        refine Or.inr (mem_iUnion.2 ⟨i, ⟨hxE₀, hxi⟩, fun hm ↦ hxU ?_⟩)
        obtain ⟨m, hm'⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨Nat.pair i m, by simpa [C] using hm'⟩
      · exact Or.inl (Or.inr ⟨hxE, hxf⟩)
    · exact Or.inl (Or.inl ⟨hxE, hxE₀⟩)
  exact measure_mono_null hsub (measure_union_null
    (measure_union_null (ae_eq_set.1 hE₀ae.symm).1 hE_null') (measure_iUnion_null hCi_null))

/-- **Kirchheim's rectifiable local norm-approximation theorem** (Kirchheim 1994, Theorem 9):
for any `μH[n]`-null-measurable countably `n`-rectifiable set `E` in a metric Borel space `X`,
at `μH[n]`-almost every `x ∈ E` there exist a positive-definite seminorm `N_x` on `ℝ^n`, a map
`g_x : X → ℝ^n` with `g_x x = 0`, and a closed totally bounded subset `C_x ⊆ E` having `μH[n]`
density `1` at `x` on which `g_x` is asymptotically isometric onto `(ℝ^n, N_x)`. -/
theorem ae_exists_closed_norm_approx {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (hE : CountablyRectifiable n E)
    (hEm : NullMeasurableSet E μH[(n : ℝ)]) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ E →
      ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n))
        (Cx : Set X), (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
        IsClosed Cx ∧ TotallyBounded Cx ∧ Cx ⊆ E ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
          y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  obtain ⟨C, hC_prop, hC_null, hC_ae⟩ := exists_countable_closed_norm_approx_cover hE hEm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hC_null, ae_all_iff.2 hC_ae]
    with x hx_cov hx_ae hxE
  have hxU : x ∈ ⋃ m, C m := by by_contra h; exact hx_cov ⟨hxE, h⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.1 hxU
  obtain ⟨Nx, gx, hNx, hgx, hdens, happr⟩ := hx_ae m hxm
  exact ⟨Nx, gx, C m, hNx, hgx, (hC_prop m).1, (hC_prop m).2.1, (hC_prop m).2.2, hdens, happr⟩

/-- **Kirchheim's compact local norm-approximation theorem in complete metric spaces**:
when `X` is complete, the closed totally bounded witness `C_x`
is compact. -/
theorem ae_exists_isCompact_norm_approx {n : ℕ} {X : Type*} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : CountablyRectifiable n E)
    (hEm : NullMeasurableSet E μH[(n : ℝ)]) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ E →
      ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n))
        (Cx : Set X), (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧ IsCompact Cx ∧ Cx ⊆ E ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
          y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  filter_upwards [ae_exists_closed_norm_approx hE hEm] with x hx hxE
  obtain ⟨Nx, gx, Cx, hNx, hgx, hCc, hCtb, hCE, hdens, happr⟩ := hx hxE
  exact ⟨Nx, gx, Cx, hNx, hgx, isCompact_iff_totallyBounded_isComplete.2 ⟨hCtb, hCc.isComplete⟩,
    hCE, hdens, happr⟩

/-- **Kirchheim's local norm approximation and full Hausdorff density theorem**:
if moreover `μH[n] E ≠ ∞`, then at `μH[n]`-almost every
`x ∈ E` the complement `E \ C_x` has `n`-density `0` and `E` itself has `n`-density `1`. -/
theorem ae_exists_closed_norm_approx_and_density {n : ℕ} {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Set X} (hE : CountablyRectifiable n E)
    (hEm : NullMeasurableSet E μH[(n : ℝ)]) (hEfin : μH[(n : ℝ)] E ≠ ∞) :
    ∀ᵐ x ∂μH[(n : ℝ)], x ∈ E →
      ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n))) (gx : X → EuclideanSpace ℝ (Fin n))
        (Cx : Set X), (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧
        IsClosed Cx ∧ TotallyBounded Cx ∧ Cx ⊆ E ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] ((closedBall x r ∩ E) \ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ E) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
          y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  obtain ⟨C, hC_prop, hC_null, hC_ae⟩ := exists_countable_closed_norm_approx_cover hE hEm
  have hdiff_ae (m : ℕ) : ∀ᵐ x ∂μH[(n : ℝ)], x ∈ C m →
      Tendsto (fun r ↦ μH[(n : ℝ)] ((closedBall x r ∩ E) \ C m) / (2 * ENNReal.ofReal r) ^ n)
        (𝓝[>] 0) (𝓝 0) := by
    have hae := TauCeti.ae_tendsto_hausdorffMeasure_inter_closedBall_div
      (hEm.diff (hC_prop m).1.nullMeasurableSet)
      (ne_top_of_le_ne_top hEfin (measure_mono sdiff_subset))
    filter_upwards [hae] with x hx hxm
    refine (hx fun h ↦ h.2 hxm).congr' (Eventually.of_forall fun r ↦ ?_)
    rw [show (E \ C m) ∩ closedBall x r = (closedBall x r ∩ E) \ C m from
        Set.ext fun y ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩,
      ENNReal.rpow_natCast, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hC_null, ae_all_iff.2 hC_ae,
    ae_all_iff.2 hdiff_ae] with x hx_cov hx_ae hx_diff hxE
  have hxU : x ∈ ⋃ m, C m := by by_contra h; exact hx_cov ⟨hxE, h⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.1 hxU
  obtain ⟨Nx, gx, hNx, hgx, hdensC, happr⟩ := hx_ae m hxm
  have hdens0 := hx_diff m hxm
  have hdensE : Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ E) / (2 * ENNReal.ofReal r) ^ n)
      (𝓝[>] 0) (𝓝 1) := by
    have hsum := hdensC.add hdens0; rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun r ↦ ?_)
    rw [← ENNReal.add_div, show closedBall x r ∩ C m = (closedBall x r ∩ E) ∩ C m from
      Set.ext fun y ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (hC_prop m).2.2 h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩,
      measure_inter_add_sdiff _ (hC_prop m).1.measurableSet]
  exact ⟨Nx, gx, C m, hNx, hgx, (hC_prop m).1, (hC_prop m).2.1, (hC_prop m).2.2,
    hdensC, hdens0, hdensE, happr⟩

/-- Non-vacuity witness on the non-Euclidean `ℓ_∞^n` closed unit ball
`closedBall (0 : Fin n → ℝ) 1`: all hypotheses of `ae_exists_closed_norm_approx_and_density` hold
for every `n : ℕ`, producing a concrete point `x` in the unit cube with compact `C_x`,
positive-definite norm `N_x`, density `1`, complement density `0`, and asymptotic isometry. -/
theorem exists_isCompact_norm_approx_closedBall_pi (n : ℕ) :
    let B : Set (Fin n → ℝ) := closedBall (0 : Fin n → ℝ) 1
    CountablyRectifiable n B ∧ NullMeasurableSet B μH[(n : ℝ)] ∧
      0 < μH[(n : ℝ)] B ∧ μH[(n : ℝ)] B ≠ ∞ ∧
      ∃ x ∈ B, ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
        (gx : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (Cx : Set (Fin n → ℝ)),
        (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧ IsCompact Cx ∧ Cx ⊆ B ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] ((closedBall x r ∩ B) \ Cx) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ B) / (2 * ENNReal.ofReal r) ^ n)
          (𝓝[>] 0) (𝓝 1) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
          y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε := by
  intro B
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv
  have hrect : CountablyRectifiable n B :=
    (of_lipschitzOnWith (A := univ) e.lipschitzWith.lipschitzOnWith).mono
      fun x _ ↦ ⟨e.symm x, mem_univ _, e.apply_symm_apply x⟩
  have hm : NullMeasurableSet B μH[(n : ℝ)] := isClosed_closedBall.nullMeasurableSet
  have hmeas : μH[(n : ℝ)] B = (2 : ℝ≥0∞) ^ n := Measure.hausdorffMeasure_closedBall_pi_unit n
  have hpos : 0 < μH[(n : ℝ)] B := hmeas ▸ pos_iff_ne_zero.2 (pow_ne_zero n two_ne_zero)
  have hfin : μH[(n : ℝ)] B ≠ ∞ := hmeas ▸ ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine ⟨hrect, hm, hpos, hfin, ?_⟩
  have hae := ae_exists_closed_norm_approx_and_density hrect hm hfin
  have hne : (B ∩ {x | x ∈ B → ∃ (Nx : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
      (gx : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (Cx : Set (Fin n → ℝ)),
      (∀ v, Nx v = 0 → v = 0) ∧ gx x = 0 ∧ IsClosed Cx ∧ TotallyBounded Cx ∧ Cx ⊆ B ∧
      Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ Cx) / (2 * ENNReal.ofReal r) ^ n)
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r ↦ μH[(n : ℝ)] ((closedBall x r ∩ B) \ Cx) / (2 * ENNReal.ofReal r) ^ n)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r ↦ μH[(n : ℝ)] (closedBall x r ∩ B) / (2 * ENNReal.ofReal r) ^ n)
        (𝓝[>] 0) (𝓝 1) ∧
      ∀ ε > 0, ∃ r₀ > 0, ∀ y ∈ Cx ∩ closedBall x r₀, ∀ z ∈ Cx ∩ closedBall x r₀,
        y ≠ z → |1 - Nx (gx y - gx z) / dist y z| ≤ ε}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hpos.ne' (measure_mono_null (fun x hxB ↦ fun hxP ↦ ?_) (ae_iff.1 hae))
    exact Set.notMem_empty x (hemp ▸ ⟨hxB, hxP⟩)
  obtain ⟨x, hxB, hxP⟩ := hne
  obtain ⟨Nx, gx, Cx, hNx, hgx, hCc, hCtb, hCB, hdC, hd0, hdB, happr⟩ := hxP hxB
  exact ⟨x, hxB, Nx, gx, Cx, hNx, hgx,
    isCompact_iff_totallyBounded_isComplete.2 ⟨hCtb, hCc.isComplete⟩, hCB, hdC, hd0, hdB, happr⟩

end TauCeti.CountablyRectifiable
