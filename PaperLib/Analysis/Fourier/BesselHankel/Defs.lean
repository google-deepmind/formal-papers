/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Measure
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multidimensional Bessel Space: Condition `(Y)` and Bessel Heat Kernel

Completes the metric-measure geometry of the multidimensional Bessel space `(0, ∞)^N` (re-exporting
`PaperLib.Analysis.Fourier.BesselHankel.Measure`) with:

* Bijective ball-volume property `(Y)` (`MeasureTheory.HasBijectiveBallVolume` from
  `PaperLib.Analysis.SemigroupMultiplier.PolyDoubling`): Euclidean spheres have zero
  `besselMeasure α` mass, `r ↦ (besselMeasure α (Metric.ball y r)).toReal` is strictly increasing
  and continuous on `(0, ∞)` with limits `0` at `0⁺` and `∞` at `+∞`, hence
  `r ↦ besselMeasure α (Metric.ball y r)` is a bijection `(0, ∞) → (0, ∞)` in `ℝ≥0∞` for `0 < N`.
* Gaussian–Gamma integral `MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi`.
* Bessel heat kernel: `MeasureTheory.besselHeatKernel1D` and `MeasureTheory.besselHeatKernel` with
  positivity, symmetry, measurability, 1D and `N`-dimensional Markov property
  (`integral_besselHeatKernel1D_mul_rpow`, `integral_besselHeatKernel`), and the concrete `α = 0`
  reflected-Gaussian (Neumann) heat-kernel witness `besselHeatKernel1D_zero`.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Bijective Ball Volume Property `(Y)` -/

private theorem pi_absolutelyContinuous_pi : ∀ {N : ℕ} (μ ν : Fin N → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] [∀ j, SigmaFinite (ν j)],
    (∀ j, μ j ≪ ν j) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [show μ = ν from funext fun j ↦ j.elim0]
  | N + 1, μ, ν, _, _, h => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm e).map_eq,
        ← ((measurePreserving_piFinSuccAbove ν 0).symm e).map_eq]
      exact ((h 0).prod (pi_absolutelyContinuous_pi (fun j : Fin N ↦ μ j.succ)
        (fun j ↦ ν j.succ) fun j ↦ h j.succ)).map e.symm.measurable

private theorem map_val_besselMeasure_absolutelyContinuous {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) : (besselMeasure α).map Subtype.val ≪ volume := by
  have : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  have : ∀ j, SigmaFinite (besselMeasure1D (α j)) := fun j ↦ sigmaFinite_besselMeasure1D (hα j)
  have hsf_map : ∀ j, SigmaFinite ((besselMeasure1DSub (α j)).map Subtype.val) := fun j ↦ by
    rw [map_coe_besselMeasure1DSub]; exact sigmaFinite_besselMeasure1D (hα j)
  have hpi : (Measure.pi fun j : Fin N ↦ besselMeasure1D (α j)) ≪
      (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) :=
    pi_absolutelyContinuous_pi _ _ fun j ↦ by
      rw [besselMeasure1D_def]; exact withDensity_absolutelyContinuous _ _
  have hm : Measurable (fun f : Fin N → PosHalfLine ↦ fun j ↦ (f j).val) :=
    Measurable.of_eval fun j ↦ continuous_subtypeVal.measurable.comp (measurable_pi_apply j)
  have hfac : (besselMeasure α).map Subtype.val =
      (Measure.pi fun j : Fin N ↦ besselMeasure1D (α j)).map
        (EuclideanSpace.equiv (Fin N) ℝ).symm := by
    rw [besselMeasure_def, Measure.map_map continuous_subtypeVal.measurable
      (posOrthantMeasurableEquiv N).measurable,
      show Subtype.val ∘ (posOrthantMeasurableEquiv N) =
        (EuclideanSpace.equiv (Fin N) ℝ).symm ∘ (fun f : Fin N → PosHalfLine ↦ fun j ↦ (f j).val)
        from by ext f j; rfl,
      ← Measure.map_map (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable hm]
    congr 1; simpa [map_coe_besselMeasure1DSub] using Measure.pi_map_pi
      (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
      (f := fun (_ : Fin N) ↦ (Subtype.val : PosHalfLine → ℝ))
      (fun _ ↦ continuous_subtypeVal.measurable.aemeasurable)
  rw [hfac, (PiLp.volume_preserving_toLp (Fin N)).map_eq.symm]
  exact hpi.map (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable

/-- Every Euclidean sphere in `PosOrthant N` has zero `besselMeasure α` measure for `0 < N`. -/
theorem besselMeasure_sphere_eq_zero {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) (r : ℝ) : besselMeasure α (Metric.sphere y r) = 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hmap0 : ((besselMeasure α).map Subtype.val) (Metric.sphere y.val r) = 0 :=
    map_val_besselMeasure_absolutelyContinuous hα (Measure.addHaar_sphere volume y.val r)
  rw [Measure.map_apply continuous_subtypeVal.measurable Metric.isClosed_sphere.measurableSet]
    at hmap0
  exact nonpos_iff_eq_zero.mp ((measure_mono fun _ hx ↦ hx).trans hmap0.le)

/-- Strict monotonicity of the real ball volume on `(0, ∞)` when `0 < N`. -/
theorem strictMonoOn_besselMeasure_ball {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) :
    StrictMonoOn (fun r : ℝ ↦ (besselMeasure α (Metric.ball y r)).toReal) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  refine ENNReal.toReal_strict_mono (besselMeasure_ball_ne_top hα y (mem_Ioi.mp hr₂)) ?_
  let j0 : Fin N := ⟨0, hN⟩; let δ : ℝ := (r₁ + r₂) / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith [mem_Ioi.mp hr₁, mem_Ioi.mp hr₂]
  let z : PosOrthant N := posOrthantMeasurableEquiv N fun j ↦
    ⟨if j = j0 then y.val j + δ else y.val j, by
      change 0 < (if j = j0 then y.val j + δ else y.val j); split_ifs
      · exact add_pos (y.prop j) hδpos
      · exact y.prop j⟩
  have hz_dist : dist z y = δ := by
    change dist z.val y.val = δ; rw [EuclideanSpace.dist_eq]
    rw [Finset.sum_eq_single j0 (fun j _ hj ↦ by simp [show z.val j = y.val j by simp [z, hj]])
      (fun h ↦ absurd (Finset.mem_univ j0) h), show z.val j0 = y.val j0 + δ by simp [z],
      Real.dist_eq, add_sub_cancel_left, abs_of_pos hδpos, Real.sqrt_sq hδpos.le]
  have := isOpenPosMeasure_besselMeasure hα
  have hpos_diff : 0 < besselMeasure α (Metric.ball y r₂ \ Metric.ball y r₁) :=
    lt_of_lt_of_le ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos _
      ⟨z, by rw [Metric.mem_ball, hz_dist]; dsimp [δ]; linarith,
          by rw [Metric.mem_closedBall, hz_dist]; dsimp [δ]; linarith⟩)
      (measure_mono (Set.sdiff_subset_sdiff_right Metric.ball_subset_closedBall))
  rw [← Set.union_sdiff_cancel (Metric.ball_subset_ball hlt.le),
    measure_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)]
  exact ENNReal.lt_add_right (besselMeasure_ball_ne_top hα y (mem_Ioi.mp hr₁)) hpos_diff.ne'

/-- Continuity of `r ↦ (besselMeasure α (Metric.ball y r)).toReal` on `(0, ∞)` for `0 < N`. -/
theorem continuousOn_besselMeasure_ball {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) :
    ContinuousOn (fun r : ℝ ↦ (besselMeasure α (Metric.ball y r)).toReal) (Set.Ioi 0) := by
  intro r hr; have hr0 : 0 < r := mem_Ioi.mp hr
  refine ContinuousAt.continuousWithinAt ?_
  have hmono : MonotoneOn (fun s : ℝ ↦ (besselMeasure α (Metric.ball y s)).toReal) (Set.Ioi 0) :=
    (strictMonoOn_besselMeasure_ball hN hα y).monotoneOn
  have hleft : Tendsto (fun s : ℝ ↦ (besselMeasure α (Metric.ball y s)).toReal) (𝓝[<] r)
      (𝓝 (besselMeasure α (Metric.ball y r)).toReal) := by
    let B : ℕ → Set (PosOrthant N) := fun n ↦ Metric.ball y (r - r / ((n : ℝ) + 2))
    have hunion : (⋃ n : ℕ, B n) = Metric.ball y r := by
      ext x; simp only [B, mem_iUnion, Metric.mem_ball]
      refine ⟨fun ⟨_, hn⟩ ↦ hn.trans_le (sub_le_self r (by positivity)), fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist x y))
      rw [div_lt_iff₀ (sub_pos.mpr hx)] at hn
      have h1 : r / ((n : ℝ) + 2) < r - dist x y := by rw [div_lt_iff₀ (by positivity)]; linarith
      exact ⟨n, by linarith⟩
    have hBmono : Monotone B := fun m n hmn ↦ Metric.ball_subset_ball (by
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      have := div_le_div_of_nonneg_left hr0.le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle
      linarith)
    have hseq : Tendsto (fun n : ℕ ↦ (besselMeasure α (B n)).toReal) atTop
        (𝓝 (besselMeasure α (Metric.ball y r)).toReal) := by
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := besselMeasure α) hBmono
      rw [hunion] at ht
      exact (ENNReal.continuousAt_toReal (besselMeasure_ball_ne_top hα y hr0)).tendsto.comp ht
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨n, hn⟩ := ((tendsto_order.mp hseq).1 a ha).exists
      have hpos : 0 < r - r / ((n : ℝ) + 2) := by
        have : r / ((n : ℝ) + 2) < r := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      filter_upwards [Ioo_mem_nhdsLT (sub_lt_self r (by positivity : 0 < r / ((n : ℝ) + 2)))]
        with s hs; exact hn.trans_le (hmono hpos (hpos.trans hs.1) hs.1.le)
    · filter_upwards [Ioo_mem_nhdsLT hr0] with s hs; exact (hmono hs.1 hr0 hs.2.le).trans_lt hb
  have hright : Tendsto (fun s : ℝ ↦ (besselMeasure α (Metric.ball y s)).toReal) (𝓝[>] r)
      (𝓝 (besselMeasure α (Metric.ball y r)).toReal) := by
    have hclosed_eq : besselMeasure α (Metric.closedBall y r) =
        besselMeasure α (Metric.ball y r) := by
      rw [← Metric.ball_union_sphere,
        measure_union Metric.sphere_disjoint_ball.symm Metric.isClosed_sphere.measurableSet,
        besselMeasure_sphere_eq_zero hN hα y r, add_zero]
    let C : ℕ → Set (PosOrthant N) := fun n ↦ Metric.ball y (r + 1 / ((n : ℝ) + 1))
    have hinter : (⋂ n : ℕ, C n) = Metric.closedBall y r := by
      ext x; simp only [C, mem_iInter, Metric.mem_ball, Metric.mem_closedBall]
      refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun hx n ↦
        hx.trans_lt (lt_add_of_pos_right r (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; exact (h n).le.trans (by linarith)
    have hCanti : Antitone C := fun m n hmn ↦ Metric.ball_subset_ball (by
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hle
      linarith)
    have hseq : Tendsto (fun n : ℕ ↦ (besselMeasure α (C n)).toReal) atTop
        (𝓝 (besselMeasure α (Metric.ball y r)).toReal) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := besselMeasure α)
        (fun _ ↦ measurableSet_ball.nullMeasurableSet) hCanti
        ⟨0, besselMeasure_ball_ne_top hα y (by positivity)⟩
      rw [hinter, hclosed_eq] at ht
      exact (ENNReal.continuousAt_toReal (besselMeasure_ball_ne_top hα y hr0)).tendsto.comp ht
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ha.trans_le (hmono hr0 (hr0.trans hs) hs.le)
    · obtain ⟨n, hn⟩ := ((tendsto_order.mp hseq).2 b hb).exists
      have hgt : r < r + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right r (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hgt] with s hs
      exact (hmono (hr0.trans hs.1) (hr0.trans hgt) hs.2.le).trans_lt hn
  rw [ContinuousAt, ← nhdsLT_sup_nhdsGE, tendsto_sup]
  exact ⟨hleft, by
    rw [show Set.Ici r = insert r (Set.Ioi r) by ext s; simp [le_iff_eq_or_lt],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hright⟩⟩

/-- Limit at `0⁺`: `(besselMeasure α (Metric.ball y r)).toReal → 0` as `r → 0⁺` for `0 < N`. -/
theorem tendsto_besselMeasure_ball_nhdsGT_zero {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) :
    Tendsto (fun r : ℝ ↦ (besselMeasure α (Metric.ball y r)).toReal) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, c₂, _, _, hcmp⟩ := besselMeasure_ball_volume_bounds hα
  have hfac (j : Fin N) : Tendsto (fun r : ℝ ↦ r * (y.val j + r) ^ (α j))
      (𝓝[>] 0) (𝓝 ((0 : ℝ) * (y.val j + 0) ^ (α j))) :=
    (continuousAt_id.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by simp [(y.prop j).ne'])))).tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun r : ℝ ↦ ∏ j : Fin N, r * (y.val j + r) ^ (α j))
      (𝓝[>] 0) (𝓝 (∏ j : Fin N, (0 : ℝ) * (y.val j + 0) ^ (α j))) := by
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hfac a).mul ih
  exact squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ ENNReal.toReal_nonneg)
    (eventually_nhdsWithin_of_forall fun r hr ↦ (hcmp y hr).2)
    (by simpa [zero_pow hN.ne'] using hprod.const_mul c₂)

/-- Limit at `+∞`: `(besselMeasure α (Metric.ball y r)).toReal → ∞` as `r → ∞` for `0 < N`. -/
theorem tendsto_besselMeasure_ball_atTop {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) :
    Tendsto (fun r : ℝ ↦ (besselMeasure α (Metric.ball y r)).toReal) atTop atTop := by
  obtain ⟨c₁, _, hc₁, _, hcmp⟩ := besselMeasure_ball_volume_bounds hα
  have hne : Finset.univ.Nonempty (α := Fin N) :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let M : ℝ := max 1 (Finset.univ.sup' hne fun j ↦ y.val j)
  let d0 : ℝ := ∑ j : Fin N, (α j + 1)
  have hd0 : 0 < d0 := Finset.sum_pos (fun j _ ↦ by linarith [hα j]) hne
  let K : ℝ := c₁ * ∏ j : Fin N, min 1 ((2 : ℝ) ^ (α j))
  have hK : 0 < K := mul_pos hc₁ (Finset.prod_pos fun _ _ ↦
    lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _))
  refine tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop hK (tendsto_rpow_atTop hd0))
  filter_upwards [Filter.eventually_ge_atTop M] with r hr
  have hr0 : 0 < r := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hr
  refine le_trans ?_ (hcmp y hr0).1
  rw [show d0 = ∑ j : Fin N, (α j + 1) from rfl, Real.rpow_sum_of_pos hr0,
    mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (finset_prod_le_prod_of_nonneg Finset.univ
    (fun _ _ ↦ mul_nonneg (le_min zero_le_one (Real.rpow_nonneg two_pos.le _))
      (Real.rpow_nonneg hr0.le _)) fun j _ ↦ ?_) hc₁.le
  rw [Real.rpow_add hr0, Real.rpow_one]
  by_cases hαj : 0 ≤ α j
  · calc min 1 ((2 : ℝ) ^ (α j)) * (r ^ (α j) * r) ≤ 1 * (r ^ (α j) * r) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ r * (y.val j + r) ^ (α j) := by
          rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr0.le (by linarith [y.prop j]) hαj) hr0.le
  · push Not at hαj
    have hyM : y.val j ≤ M :=
      (Finset.le_sup' (fun j ↦ y.val j) (Finset.mem_univ j)).trans (le_max_right _ _)
    have hpow : (2 : ℝ) ^ (α j) * r ^ (α j) ≤ (y.val j + r) ^ (α j) := by
      rw [← Real.mul_rpow two_pos.le hr0.le]
      exact Real.rpow_le_rpow_of_nonpos (add_pos (y.prop j) hr0) (by linarith) hαj.le
    calc min 1 ((2 : ℝ) ^ (α j)) * (r ^ (α j) * r) ≤ (2 : ℝ) ^ (α j) * (r ^ (α j) * r) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = r * ((2 : ℝ) ^ (α j) * r ^ (α j)) := by ring
      _ ≤ r * (y.val j + r) ^ (α j) := mul_le_mul_of_nonneg_left hpow hr0.le

/-- **Condition `(Y)` for the multidimensional Bessel space** (`0 < N`, `∀ j, -1 < α j`):
`r ↦ besselMeasure α (Metric.ball y r)` is a bijection from `(0, ∞)` onto `(0, ∞)` in `ℝ≥0∞`. -/
theorem hasBijectiveBallVolume_besselMeasure {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) : HasBijectiveBallVolume (besselMeasure α) := fun y ↦
  ⟨fun r hr ↦ ⟨besselMeasure_ball_pos hα y hr, (besselMeasure_ball_ne_top hα y hr).lt_top⟩,
   fun r₁ hr₁ r₂ hr₂ heq ↦
     (strictMonoOn_besselMeasure_ball hN hα y).injOn hr₁ hr₂ (congrArg ENNReal.toReal heq),
   fun w hw ↦ by
     set v : ℝ := w.toReal
     have hv : 0 < v := ENNReal.toReal_pos hw.1.ne' hw.2.ne
     obtain ⟨r₁, hlt₁, hr₁pos⟩ := ((tendsto_besselMeasure_ball_nhdsGT_zero hN hα y).eventually
       (Iio_mem_nhds hv) |>.and self_mem_nhdsWithin).exists
     obtain ⟨r₂, hgt₂, hr₂gt⟩ := ((tendsto_besselMeasure_ball_atTop hN hα y).eventually
       (eventually_gt_atTop v) |>.and (eventually_gt_atTop r₁)).exists
     obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hr₂gt.le
       ((continuousOn_besselMeasure_ball hN hα y).mono fun _ hs ↦ hr₁pos.trans_le hs.1)
       ⟨hlt₁.le, hgt₂.le⟩
     have hr0 : 0 < r := hr₁pos.trans_le hr_mem.1
     exact ⟨r, hr0, (ENNReal.toReal_eq_toReal_iff'
       (besselMeasure_ball_ne_top hα y hr0) hw.2.ne).mp hr_eq⟩⟩

/-! ### 2. Gaussian–Gamma Integral and Bessel Heat Kernel -/

/-- Exact Gaussian–Gamma integral on `(0, ∞)`: for `-1 < γ` and `0 < a`,
`∫ y in Set.Ioi 0, y ^ γ * Real.exp (-a * y ^ 2) =
2⁻¹ * a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2)`. -/
theorem integral_rpow_mul_exp_neg_mul_sq_Ioi {γ a : ℝ} (hγ : -1 < γ) (ha : 0 < a) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ γ * Real.exp (-a * y ^ 2) =
      2⁻¹ * a ^ (-(γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((γ - 1) / 2) * Real.exp (-(a * u))) zero_lt_two
  have hlhs : ∫ x in Set.Ioi (0 : ℝ),
      ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • ((x ^ (2 : ℝ)) ^ ((γ - 1) / 2) *
        Real.exp (-(a * x ^ (2 : ℝ)))) =
      2 * ∫ y in Set.Ioi (0 : ℝ), y ^ γ * Real.exp (-a * y ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := mem_Ioi.mp hy
    simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul hy0.le,
      show (2 : ℝ) * ((γ - 1) / 2) = γ - 1 by ring, Real.rpow_two,
      show -(a * y ^ 2) = -a * y ^ 2 by ring]
    have hpow : y * y ^ (γ - 1) = y ^ γ := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy0, show 1 + (γ - 1) = γ by ring]
    linear_combination 2 * Real.exp (-a * y ^ 2) * hpow
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (γ + 1) / 2) (by linarith) ha
  rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
    show -((γ + 1) / 2) = -(γ + 1) / 2 by ring,
    show (γ + 1) / 2 - 1 = (γ - 1) / 2 by ring] at hG
  rw [hlhs, hG] at h; linarith

/-- One-dimensional Bessel heat kernel on `(0, ∞)`. -/
def besselHeatKernel1D (α t x y : ℝ) : ℝ :=
  (2 * t)⁻¹ * (x * y) ^ (-(α - 1) / 2) * Real.besselI ((α - 1) / 2) (x * y / (2 * t)) *
    Real.exp (-(x ^ 2 + y ^ 2) / (4 * t))

/-- Definitional unfolding of `besselHeatKernel1D`. -/
theorem besselHeatKernel1D_def (α t x y : ℝ) :
    besselHeatKernel1D α t x y =
      (2 * t)⁻¹ * (x * y) ^ (-(α - 1) / 2) * Real.besselI ((α - 1) / 2) (x * y / (2 * t)) *
        Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) := rfl

/-- Symmetry of `besselHeatKernel1D` in `x` and `y`. -/
theorem besselHeatKernel1D_comm (α t x y : ℝ) :
    besselHeatKernel1D α t x y = besselHeatKernel1D α t y x := by
  simp only [besselHeatKernel1D_def, mul_comm x y, add_comm (x ^ 2) (y ^ 2)]

/-- Strict positivity of `besselHeatKernel1D` for `-1 < α`, `0 < t`, `0 < x`, `0 < y`. -/
theorem besselHeatKernel1D_pos {α t x y : ℝ} (hα : -1 < α) (ht : 0 < t) (hx : 0 < x)
    (hy : 0 < y) : 0 < besselHeatKernel1D α t x y := by
  rw [besselHeatKernel1D_def]
  have := Real.rpow_pos_of_pos (mul_pos hx hy) (-(α - 1) / 2)
  have := Real.besselI_pos (by linarith : -1 < (α - 1) / 2) (by positivity : 0 < x * y / (2 * t))
  positivity

/-- Nonnegativity of `besselHeatKernel1D` for `-1 < α`, `0 < t`, `0 < x`, `0 < y`. -/
theorem besselHeatKernel1D_nonneg {α t x y : ℝ} (hα : -1 < α) (ht : 0 < t) (hx : 0 < x)
    (hy : 0 < y) : 0 ≤ besselHeatKernel1D α t x y := (besselHeatKernel1D_pos hα ht hx hy).le

/-- Joint measurability of `besselHeatKernel1D α t` in `(x, y)`. -/
theorem measurable_besselHeatKernel1D (α t : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ besselHeatKernel1D α t p.1 p.2 := by
  simp only [besselHeatKernel1D_def]
  exact (((measurable_const.mul ((measurable_fst.mul measurable_snd).pow_const _)).mul
    (Real.measurable_besselI.comp (measurable_const.prodMk
      ((measurable_fst.mul measurable_snd).div_const (2 * t))))).mul
    (Real.measurable_exp.comp
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg.div_const (4 * t))))

/-- Multidimensional Bessel heat kernel on `PosOrthant N`. -/
def besselHeatKernel {N : ℕ} (α : Fin N → ℝ) (t : ℝ) (x y : PosOrthant N) : ℝ :=
  ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j)

/-- Definitional unfolding of `besselHeatKernel`. -/
theorem besselHeatKernel_def {N : ℕ} (α : Fin N → ℝ) (t : ℝ) (x y : PosOrthant N) :
    besselHeatKernel α t x y = ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j) := rfl

/-- In dimension `0`, the empty product `besselHeatKernel` equals `1`. -/
@[simp] theorem besselHeatKernel_zero_dim (α : Fin 0 → ℝ) (t : ℝ) (x y : PosOrthant 0) :
    besselHeatKernel α t x y = 1 := by
  simp [besselHeatKernel_def]

/-- Symmetry of `besselHeatKernel` in `x` and `y`. -/
theorem besselHeatKernel_comm {N : ℕ} (α : Fin N → ℝ) (t : ℝ) (x y : PosOrthant N) :
    besselHeatKernel α t x y = besselHeatKernel α t y x :=
  Finset.prod_congr rfl fun j _ ↦ besselHeatKernel1D_comm (α j) t (x.val j) (y.val j)

/-- Strict positivity of `besselHeatKernel` for `∀ j, -1 < α j` and `0 < t`. -/
theorem besselHeatKernel_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) {t : ℝ} (ht : 0 < t)
    (x y : PosOrthant N) : 0 < besselHeatKernel α t x y :=
  Finset.prod_pos fun j _ ↦ besselHeatKernel1D_pos (hα j) ht (x.prop j) (y.prop j)

/-- Nonnegativity of `besselHeatKernel` for `∀ j, -1 < α j` and `0 < t`. -/
theorem besselHeatKernel_nonneg {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) {t : ℝ} (ht : 0 < t)
    (x y : PosOrthant N) : 0 ≤ besselHeatKernel α t x y := (besselHeatKernel_pos hα ht x y).le

/-- Joint measurability of `besselHeatKernel α t` on `PosOrthant N × PosOrthant N`. -/
theorem measurable_besselHeatKernel {N : ℕ} (α : Fin N → ℝ) (t : ℝ) :
    Measurable fun p : PosOrthant N × PosOrthant N ↦ besselHeatKernel α t p.1 p.2 := by
  simp only [besselHeatKernel_def]
  exact Finset.measurable_prod Finset.univ fun j _ ↦ (measurable_besselHeatKernel1D (α j) t).comp
    ((((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).measurable.comp
      measurable_fst).prodMk (((EuclideanSpace.proj j).continuous.comp
        continuous_subtypeVal).measurable.comp measurable_snd))

private theorem lintegral_besselHeatKernel1D_mul_rpow {α t x : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hx : 0 < x) :
    ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (besselHeatKernel1D α t x y * y ^ α) = 1 := by
  set β : ℝ := (α - 1) / 2
  let term (m : ℕ) (y : ℝ) : ℝ :=
    Real.exp (-x ^ 2 / (4 * t)) * ((x ^ 2 / (4 * t)) ^ m / (m ! : ℝ)) *
      (2 * (4 * t) ^ (-((m : ℝ) + β + 1)) / Real.Gamma ((m : ℝ) + β + 1)) *
      (y ^ (2 * (m : ℝ) + α) * Real.exp (-y ^ 2 / (4 * t)))
  have hterm_nn (m : ℕ) (y : ℝ) (hy : 0 < y) : 0 ≤ term m y := by
    have := Real.Gamma_pos_of_pos (by dsimp [β]; linarith [Nat.cast_nonneg (α := ℝ) m] :
      0 < (m : ℝ) + β + 1)
    dsimp [term]; positivity
  have hsum_pt : ∀ y ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (besselHeatKernel1D α t x y * y ^ α) =
        ∑' m : ℕ, ENNReal.ofReal (term m y) := by
    intro y hy; have hy0 : 0 < y := mem_Ioi.mp hy; have h4t : 0 < 4 * t := by positivity
    have hs := ((Real.hasSum_besselI β (x * y / (2 * t))).mul_left
      ((2 * t)⁻¹ * (x * y) ^ (-β))).mul_right (Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) * y ^ α)
    rw [show (2 * t)⁻¹ * (x * y) ^ (-β) * Real.besselI β (x * y / (2 * t)) *
      (Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) * y ^ α) = besselHeatKernel1D α t x y * y ^ α by
      rw [besselHeatKernel1D_def, show -(α - 1) / 2 = -β by dsimp [β]; ring]; ring] at hs
    have hs' : HasSum (fun m ↦ term m y) (besselHeatKernel1D α t x y * y ^ α) :=
      hs.congr_fun fun m ↦ by
        have hxy : 0 < x * y := mul_pos hx hy0
        have h1 : (x * y) ^ (-β) * (x * y) ^ (2 * (m : ℝ) + β) = x ^ (2 * m) * y ^ (2 * m) := by
          rw [← Real.rpow_add hxy, show -β + (2 * (m : ℝ) + β) = ((2 * m : ℕ) : ℝ) by
            push_cast; ring, Real.rpow_natCast, mul_pow]
        have h2 : (2 * t)⁻¹ * ((4 * t) ^ (2 * (m : ℝ) + β))⁻¹ =
            2 * (4 * t) ^ (-((m : ℝ) + β + 1)) * ((4 * t) ^ m)⁻¹ := by
          rw [show (2 * t)⁻¹ = 2 * (4 * t)⁻¹ by field_simp [ht.ne']; ring,
            ← Real.rpow_neg_one (4 * t), ← Real.rpow_neg h4t.le, ← Real.rpow_natCast (4 * t) m,
            ← Real.rpow_neg h4t.le, mul_assoc, ← Real.rpow_add h4t, mul_assoc, ← Real.rpow_add h4t]
          congr 2; ring
        have h3 : (x * y / (2 * t) / 2) ^ (2 * (m : ℝ) + β) =
            (x * y) ^ (2 * (m : ℝ) + β) * ((4 * t) ^ (2 * (m : ℝ) + β))⁻¹ := by
          rw [show x * y / (2 * t) / 2 = (x * y) / (4 * t) by ring, div_eq_mul_inv,
            Real.mul_rpow hxy.le (by positivity), Real.inv_rpow h4t.le]
        have h4 : Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) =
            Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h5 : y ^ (2 * m) * y ^ α = y ^ (2 * (m : ℝ) + α) := by
          rw [← Real.rpow_natCast y (2 * m), ← Real.rpow_add hy0]; push_cast; rfl
        dsimp [term]; rw [h3, h4, div_pow, ← pow_mul, div_eq_mul_inv (x ^ (2 * m)), ← h5]
        symm
        calc _ = ((2 * t)⁻¹ * ((4 * t) ^ (2 * (m : ℝ) + β))⁻¹) *
                ((x * y) ^ (-β) * (x * y) ^ (2 * (m : ℝ) + β)) *
                Real.exp (-x ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (4 * t)) * y ^ α /
                ((m ! : ℝ) * Real.Gamma ((m : ℝ) + β + 1)) := by ring
          _ = _ := by rw [h2, h1]; ring
    rw [← hs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hterm_nn m y hy0) hs'.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum_pt, lintegral_tsum]
  · have hterm_int (m : ℕ) : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (term m y) =
        ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * t)) * ((x ^ 2 / (4 * t)) ^ m / (m ! : ℝ))) := by
      have hγ : -1 < 2 * (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h4t : 0 < 4 * t := by positivity
      have heq : ∀ y : ℝ, -y ^ 2 / (4 * t) = -(4 * t)⁻¹ * y ^ 2 := fun _ ↦ by ring
      have hint : IntegrableOn (fun y : ℝ ↦ term m y) (Set.Ioi 0) volume := by
        dsimp [term]; simp_rw [heq]
        exact (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) hγ).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hterm_nn m y hy)]
      congr 1; dsimp [term]; simp_rw [heq]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_sq_Ioi hγ (by positivity),
        show (2 * (m : ℝ) + α + 1) / 2 = (m : ℝ) + β + 1 by dsimp [β]; ring,
        show -(2 * (m : ℝ) + α + 1) / 2 = -((m : ℝ) + β + 1) by dsimp [β]; ring,
        Real.inv_rpow h4t.le, Real.rpow_neg h4t.le, inv_inv]
      have hΓ : Real.Gamma ((m : ℝ) + β + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by dsimp [β]; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
      field_simp [hΓ, (Real.rpow_pos_of_pos h4t _).ne']
    simp_rw [hterm_int]
    have h0 : HasSum (fun m : ℕ ↦ (x ^ 2 / (4 * t)) ^ m / (m ! : ℝ))
        (Real.exp (x ^ 2 / (4 * t))) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    have hs_exp : HasSum (fun m : ℕ ↦
        Real.exp (-x ^ 2 / (4 * t)) * ((x ^ 2 / (4 * t)) ^ m / (m ! : ℝ))) 1 := by
      have h := h0.mul_left (Real.exp (-x ^ 2 / (4 * t)))
      rwa [← Real.exp_add, show -x ^ 2 / (4 * t) + x ^ 2 / (4 * t) = 0 by ring,
        Real.exp_zero] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_exp.summable, hs_exp.tsum_eq,
      ENNReal.ofReal_one]
  · intro m; exact (ENNReal.measurable_ofReal.comp (by dsimp [term]; fun_prop)).aemeasurable

/-- Integrability of `y ↦ besselHeatKernel1D α t x y * y ^ α` on `(0, ∞)`. -/
theorem integrableOn_besselHeatKernel1D_mul_rpow {α t x : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ besselHeatKernel1D α t x y * y ^ α) (Set.Ioi 0) volume := by
  refine ⟨(((measurable_besselHeatKernel1D α t).comp (measurable_const.prodMk measurable_id)).mul
    (measurable_id.pow_const α)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      Real.eNorm_eq_ofReal (mul_nonneg (besselHeatKernel1D_nonneg hα ht hx hy)
        (Real.rpow_nonneg (mem_Ioi.mp hy).le α)),
    lintegral_besselHeatKernel1D_mul_rpow hα ht hx]
  exact ENNReal.one_lt_top

/-- **1D Markov property of the Bessel heat kernel**. -/
theorem integral_besselHeatKernel1D_mul_rpow {α t x : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hx : 0 < x) :
    ∫ y in Set.Ioi (0 : ℝ), besselHeatKernel1D α t x y * y ^ α = 1 := by
  have hnn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ besselHeatKernel1D α t x y * y ^ α := fun y hy ↦
    mul_nonneg (besselHeatKernel1D_nonneg hα ht hx hy) (Real.rpow_nonneg (mem_Ioi.mp hy).le α)
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_besselHeatKernel1D_mul_rpow hα ht hx)
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
  rw [lintegral_besselHeatKernel1D_mul_rpow hα ht hx] at h
  simpa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hnn)] using
    congrArg ENNReal.toReal h

/-- **Multidimensional Markov property of the Bessel heat kernel**. -/
theorem integral_besselHeatKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) {t : ℝ}
    (ht : 0 < t) (x : PosOrthant N) :
    ∫ y : PosOrthant N, besselHeatKernel α t x y ∂(besselMeasure α) = 1 := by
  have : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [besselMeasure_def, (posOrthantMeasurableEquiv N).measurableEmbedding.integral_map]
  change ∫ f : Fin N → PosHalfLine,
      ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (f j).val ∂_ = 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun j (y : PosHalfLine) ↦ besselHeatKernel1D (α j) t (x.val j) y.val)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [integral_besselMeasure1DSub_eq_setIntegral (α j) (besselHeatKernel1D (α j) t (x.val j))]
  simp only [smul_eq_mul, mul_comm _ (besselHeatKernel1D _ _ _ _)]
  exact integral_besselHeatKernel1D_mul_rpow (hα j) ht (x.prop j)

/-- **Concrete witness (`α = 0`, Neumann heat kernel)**: `besselHeatKernel1D 0 t x y` equals the
reflected Gaussian (Neumann) heat kernel on `(0, ∞)`. -/
theorem besselHeatKernel1D_zero {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    besselHeatKernel1D 0 t x y =
      (Real.sqrt (4 * Real.pi * t))⁻¹ *
        (Real.exp (-(x - y) ^ 2 / (4 * t)) + Real.exp (-(x + y) ^ 2 / (4 * t))) := by
  rw [besselHeatKernel1D_def, show ((0 : ℝ) - 1) / 2 = -1 / 2 by norm_num,
    show -((0 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
    Real.besselI_neg_one_half (by positivity : 0 < x * y / (2 * t)),
    ← Real.sqrt_eq_rpow, Real.cosh_eq]
  have hsqrt : (2 * t)⁻¹ * Real.sqrt (x * y) *
      Real.sqrt (2 / (Real.pi * (x * y / (2 * t)))) / 2 = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
    have hmul : Real.sqrt (x * y) * Real.sqrt (2 / (Real.pi * (x * y / (2 * t)))) =
        Real.sqrt (4 * t / Real.pi) := by
      rw [← Real.sqrt_mul (mul_pos hx hy).le]; congr 1
      field_simp [ht.ne', hx.ne', hy.ne', Real.pi_ne_zero]; ring
    rw [mul_assoc, hmul,
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * t)⁻¹ * Real.sqrt (4 * t / Real.pi) / 2),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt (4 * Real.pi * t))⁻¹)]
    congr 1; rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [ht.ne', Real.pi_ne_zero]; ring
  have h1 : Real.exp (x * y / (2 * t)) * Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) =
      Real.exp (-(x - y) ^ 2 / (4 * t)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(x * y / (2 * t))) * Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) =
      Real.exp (-(x + y) ^ 2 / (4 * t)) := by rw [← Real.exp_add]; congr 1; ring
  calc _ = ((2 * t)⁻¹ * Real.sqrt (x * y) *
            Real.sqrt (2 / (Real.pi * (x * y / (2 * t)))) / 2) *
          (Real.exp (x * y / (2 * t)) * Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) +
            Real.exp (-(x * y / (2 * t))) * Real.exp (-(x ^ 2 + y ^ 2) / (4 * t))) := by ring
    _ = _ := by rw [hsqrt, h1, h2]

end MeasureTheory
