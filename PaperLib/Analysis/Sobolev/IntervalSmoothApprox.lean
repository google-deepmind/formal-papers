module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Smooth Compactly Supported Approximation on Open Bounded Intervals

Approximation of Lebesgue-integrable Banach-space-valued functions on an arbitrary bounded open
interval `(a, b) ⊂ ℝ` (`a < b`) in `L¹((a, b))` by smooth functions compactly supported inside
`(a, b)`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_interior_Icc_norm_sub_le`: an integrable function on `(a, b)` is
  approximated in `L¹((a, b))` by its restriction to a compact subinterval `[c, d] ⊂ (a, b)`.
* `MeasureTheory.exists_continuous_tsupport_Ioo_norm_sub_le`: an integrable function on `(a, b)`
  is approximated in `L¹((a, b))` by a continuous function whose topological support lies inside
  `[(a + c) / 2, (d + b) / 2] ⊂ (a, b)`.
* `MeasureTheory.exists_contDiff_tsupport_Ioo_eLpNorm_sub_le`: every `L¹((a, b))` function taking
  values in a real Banach space `F` is approximated in `L¹((a, b))` by a `C^∞` function with
  topological support contained in `(a, b)`.
* `MeasureTheory.exists_contDiff_tsupport_Ioo_ne_zero`: for any nonzero vector `v : F` and any
  `a < b`, there exists a `C^∞` function supported inside `(a, b)` with strictly positive
  `L¹((a, b))` norm.

## References

* Edoardo Mainini, Danilo Percivale, *Newton's second law as limit of variational problems*,
  arXiv:2304.15007 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped Convolution ENNReal Topology

namespace MeasureTheory

/-- Any integrable function `g : ℝ → F` on a bounded open interval `(a, b)` (`a < b`) is
approximated arbitrarily closely in `L¹((a, b))` by its truncation `(Icc c d).indicator g` onto
an interior compact subinterval `[c, d] ⊂ (a, b)`. -/
theorem exists_interior_Icc_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} (hab : a < b) {g : ℝ → F} (hg : IntegrableOn g (Ioo a b) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      ∫ t in Ioo a b, ‖g t - (Icc c d).indicator g t‖ ≤ η := by
  let cSeq : ℕ → ℝ := fun k ↦ a + (b - a) / ((k : ℝ) + 3)
  let dSeq : ℕ → ℝ := fun k ↦ b - (b - a) / ((k : ℝ) + 3)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ha_lt : ∀ k : ℕ, a < cSeq k := fun k ↦ by
    dsimp [cSeq]
    exact lt_add_of_pos_right a (div_pos hba (by positivity))
  have hcd_lt : ∀ k : ℕ, cSeq k < dSeq k := fun k ↦ by
    dsimp [cSeq, dSeq]
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 2 / ((k : ℝ) + 3) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hstep : 2 * ((b - a) / ((k : ℝ) + 3)) < b - a := by
      calc 2 * ((b - a) / ((k : ℝ) + 3)) = (b - a) * (2 / ((k : ℝ) + 3)) := by ring
        _ < (b - a) * 1 := mul_lt_mul_of_pos_left h2 hba
        _ = b - a := mul_one _
    linarith
  have hd_lt : ∀ k : ℕ, dSeq k < b := fun k ↦ by
    dsimp [dSeq]
    exact sub_lt_self b (div_pos hba (by positivity))
  have h_zero : Tendsto (fun k : ℕ ↦ (b - a) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hc_tendsto : Tendsto cSeq atTop (𝓝 a) := by
    simpa [cSeq] using tendsto_const_nhds.add h_zero
  have hd_tendsto : Tendsto dSeq atTop (𝓝 b) := by
    simpa [dSeq] using tendsto_const_nhds.sub h_zero
  have hdom : Tendsto
      (fun k : ℕ ↦ ∫ t in Ioo a b, ‖g t - (Icc (cSeq k) (dSeq k)).indicator g t‖)
      atTop (𝓝 (∫ _ in Ioo a b, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Eventually.of_forall fun k ↦
        (hg.sub (hg.indicator measurableSet_Icc)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun t ↦ ?_)
      hg.norm ?_
    · by_cases ht : t ∈ Icc (cSeq k) (dSeq k)
      · simp [ht, norm_nonneg]
      · simp [ht]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev_c : ∀ᶠ k : ℕ in atTop, cSeq k < t :=
        hc_tendsto.eventually (Iio_mem_nhds ht.1)
      have hev_d : ∀ᶠ k : ℕ in atTop, t < dSeq k :=
        hd_tendsto.eventually (Ioi_mem_nhds ht.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_c, hev_d] with k hkc hkd
      simp [Set.mem_Icc.2 ⟨hkc.le, hkd.le⟩]
  rw [integral_zero] at hdom
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hdom.eventually (Iio_mem_nhds hη))
  exact ⟨cSeq k, dSeq k, ha_lt k, hcd_lt k, hd_lt k, (hk k le_rfl).le⟩

/-- Any integrable function `g : ℝ → F` on `(a, b)` (`a < b`) is approximated within `δ / 2` in
`L¹((a, b))` by a compactly supported continuous function `ψ₀ : ℝ → F` whose topological support
lies in the interior compact subinterval `[(a + c) / 2, (d + b) / 2] ⊂ (a, b)`. -/
theorem exists_continuous_tsupport_Ioo_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) {g : ℝ → F} (hg : IntegrableOn g (Ioo a b) volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c d : ℝ, a < c ∧ c < d ∧ d < b ∧
      ∃ ψ₀ : ℝ → F, Continuous ψ₀ ∧ HasCompactSupport ψ₀ ∧
        tsupport ψ₀ ⊆ Icc ((a + c) / 2) ((d + b) / 2) ∧
        ∫ t in Ioo a b, ‖g t - ψ₀ t‖ ≤ δ / 2 := by
  obtain ⟨c, d, hac, hcd, hdb, hcd_err⟩ :=
    exists_interior_Icc_norm_sub_le hab hg (by positivity : 0 < δ / 4)
  let gCut : ℝ → F := (Icc c d).indicator g
  have hgCut_mem1 : MemLp gCut 1 volume :=
    memLp_one_iff_integrable.2
      ((integrable_indicator_iff measurableSet_Icc).2
        (hg.mono_set (Icc_subset_Ioo hac hdb)))
  obtain ⟨g₀, hg₀_supp, hg₀_near, hg₀_cont, hg₀_mem⟩ :=
    hgCut_mem1.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.one_ne_top
      (ENNReal.ofReal_pos.2 (by positivity : 0 < δ / 4)).ne'
  let χ : ℝ → ℝ := fun t ↦
    max 0 (min 1 (min ((t - (a + c) / 2) / ((c - a) / 2))
      (((d + b) / 2 - t) / ((b - d) / 2))))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const _).min
        (((continuous_const.sub continuous_id).div_const _))))
  have hχ_nonneg : ∀ t : ℝ, 0 ≤ χ t := fun t ↦ le_max_left 0 _
  have hχ_le_one : ∀ t : ℝ, χ t ≤ 1 := fun t ↦ max_le zero_le_one (min_le_left 1 _)
  have hχ_one_on : ∀ t ∈ Icc c d, χ t = 1 := by
    intro t ht
    have h1 : 1 ≤ (t - (a + c) / 2) / ((c - a) / 2) := by
      rw [one_le_div (by linarith)]
      linarith [ht.1]
    have h2 : 1 ≤ ((d + b) / 2 - t) / ((b - d) / 2) := by
      rw [one_le_div (by linarith)]
      linarith [ht.2]
    have hm : min 1 (min ((t - (a + c) / 2) / ((c - a) / 2))
        (((d + b) / 2 - t) / ((b - d) / 2))) = 1 :=
      min_eq_left (le_min h1 h2)
    simp [χ, hm]
  have hχ_zero_outside : ∀ t : ℝ, t ∉ Ioo ((a + c) / 2) ((d + b) / 2) → χ t = 0 := by
    intro t ht
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with hle | hge
    · have h1 : (t - (a + c) / 2) / ((c - a) / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hm : min 1 (min ((t - (a + c) / 2) / ((c - a) / 2))
          (((d + b) / 2 - t) / ((b - d) / 2))) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans h1)
      exact max_eq_left hm
    · have h2 : ((d + b) / 2 - t) / ((b - d) / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hm : min 1 (min ((t - (a + c) / 2) / ((c - a) / 2))
          (((d + b) / 2 - t) / ((b - d) / 2))) ≤ 0 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans h2)
      exact max_eq_left hm
  let ψ₀ : ℝ → F := fun t ↦ χ t • g₀ t
  have hψ₀_cont : Continuous ψ₀ := hχ_cont.smul hg₀_cont
  have hψ₀_tsupp : tsupport ψ₀ ⊆ Icc ((a + c) / 2) ((d + b) / 2) :=
    closure_minimal (fun t ht ↦ by
      by_contra hnot
      have hnot_ioo : t ∉ Ioo ((a + c) / 2) ((d + b) / 2) :=
        fun hioo ↦ hnot (Ioo_subset_Icc_self hioo)
      exact ht (by simp [ψ₀, hχ_zero_outside t hnot_ioo])) isClosed_Icc
  have hψ₀_supp : HasCompactSupport ψ₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport ψ₀).trans hψ₀_tsupp)
  refine ⟨c, d, hac, hcd, hdb, ψ₀, hψ₀_cont, hψ₀_supp, hψ₀_tsupp, ?_⟩
  have hg₀_dist_full : ∫ t, ‖gCut t - g₀ t‖ ≤ δ / 4 := by
    have h1 : ∫ t, ‖gCut t - g₀ t‖ = (eLpNorm (gCut - g₀) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hgCut_mem1.sub hg₀_mem).aestronglyMeasurable]
      simp only [Pi.sub_apply, ← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ ‖gCut x - g₀ x‖)
          (memLp_one_iff_integrable.mp (hgCut_mem1.sub hg₀_mem)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [h1]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg₀_near).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hpt_bound : ∀ t : ℝ, ‖gCut t - ψ₀ t‖ ≤ ‖gCut t - g₀ t‖ := by
    intro t
    by_cases ht : t ∈ Icc c d
    · simp [ψ₀, hχ_one_on t ht]
    · have hcut0 : gCut t = 0 := Set.indicator_of_notMem ht g
      rw [hcut0, zero_sub, zero_sub, norm_neg, norm_neg]
      dsimp only [ψ₀]
      rw [norm_smul, Real.norm_of_nonneg (hχ_nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le_one t)
  have hcut_ψ₀ : ∫ t in Ioo a b, ‖gCut t - ψ₀ t‖ ≤ δ / 4 := by
    calc ∫ t in Ioo a b, ‖gCut t - ψ₀ t‖
        ≤ ∫ t in Ioo a b, ‖gCut t - g₀ t‖ :=
          setIntegral_mono_on
            ((memLp_one_iff_integrable.mp hgCut_mem1).sub
              (hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp)).norm.integrableOn
            (memLp_one_iff_integrable.mp (hgCut_mem1.sub hg₀_mem)).norm.integrableOn
            measurableSet_Ioo fun t _ ↦ hpt_bound t
      _ ≤ ∫ t, ‖gCut t - g₀ t‖ :=
          setIntegral_le_integral
            (memLp_one_iff_integrable.mp (hgCut_mem1.sub hg₀_mem)).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ δ / 4 := hg₀_dist_full
  calc ∫ t in Ioo a b, ‖g t - ψ₀ t‖
      ≤ ∫ t in Ioo a b, (‖g t - gCut t‖ + ‖gCut t - ψ₀ t‖) :=
        setIntegral_mono_on
          (hg.sub (hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp).integrableOn).norm
          ((hg.sub (memLp_one_iff_integrable.mp hgCut_mem1).integrableOn).norm.add
            ((memLp_one_iff_integrable.mp hgCut_mem1).integrableOn.sub
              (hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp).integrableOn).norm)
          measurableSet_Ioo fun t _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∫ t in Ioo a b, ‖g t - gCut t‖) + (∫ t in Ioo a b, ‖gCut t - ψ₀ t‖) :=
        integral_add
          (hg.sub (memLp_one_iff_integrable.mp hgCut_mem1).integrableOn).norm
          ((memLp_one_iff_integrable.mp hgCut_mem1).integrableOn.sub
            (hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp).integrableOn).norm
    _ ≤ δ / 4 + δ / 4 := add_le_add hcd_err hcut_ψ₀
    _ = δ / 2 := by ring

/-- Every `L¹((a, b))` function `g : ℝ → F` taking values in a real Banach space `F` on a
bounded open interval `(a, b)` (`a < b`) is approximated arbitrarily closely in `L¹((a, b))` by a
`C^∞` function `ξ : ℝ → F` with `tsupport ξ ⊆ Ioo a b`. -/
theorem exists_contDiff_tsupport_Ioo_eLpNorm_sub_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} (hab : a < b) {g : ℝ → F}
    (hg : MemLp g 1 (volume.restrict (Ioo a b))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℝ → F, ContDiff ℝ (⊤ : ℕ∞) ξ ∧ tsupport ξ ⊆ Ioo a b ∧
      ∫ t in Ioo a b, ‖g t - ξ t‖ ≤ δ := by
  have hg_int : IntegrableOn g (Ioo a b) volume := memLp_one_iff_integrable.mp hg
  obtain ⟨c, d, hac, hcd, hdb, ψ₀, hψ₀_cont, hψ₀_supp, hψ₀_tsupp, hψ₀_dist⟩ :=
    exists_continuous_tsupport_Ioo_norm_sub_le hab hg_int hδ
  let r : ℝ := min ((c - a) / 2) ((b - d) / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  let phi : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    { rIn := r / (4 * ((n : ℝ) + 1))
      rOut := r / (2 * ((n : ℝ) + 1))
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_div_of_pos_left hr (by positivity) (by linarith) }
  have hphi_tendsto : Tendsto (fun n : ℕ ↦ (phi n).rOut) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
    exact tendsto_const_nhds.div_atTop hden
  have hconv_lp := TauCeti.tendsto_eLpNorm_normed_convolution_sub
    (E := ℝ) (F := F) (mu := volume) ENNReal.one_ne_top hphi_tendsto
    (memLp_one_iff_integrable.2 (hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp))
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (hconv_lp.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hδ))))
  have hn_le : eLpNorm ((phi n).normed volume ⋆[lsmul ℝ ℝ, volume] ψ₀ - ψ₀) 1 volume ≤
      ENNReal.ofReal (δ / 2) := (hn n le_rfl).le
  let ξ : ℝ → F := (phi n).normed volume ⋆[lsmul ℝ ℝ, volume] ψ₀
  have hξc : ContDiff ℝ (⊤ : ℕ∞) ξ :=
    (phi n).hasCompactSupport_normed.contDiff_convolution_left (n := (⊤ : ℕ∞)) (lsmul ℝ ℝ)
      (phi n).contDiff_normed hψ₀_cont.locallyIntegrable
  let S : Set ℝ := Icc ((a + c) / 2 - r / 2) ((d + b) / 2 + r / 2)
  have hS_sub : S ⊆ Ioo a b := by
    intro t ht
    have hr1 : r ≤ (c - a) / 2 := min_le_left _ _
    have hr2 : r ≤ (b - d) / 2 := min_le_right _ _
    refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2, hr]
  have hξ_zero : ∀ x : ℝ, x ∉ S → ξ x = 0 := by
    intro x hxS
    rw [mem_Icc, not_and_or, not_le, not_le] at hxS
    have hint0 : ∀ t : ℝ, lsmul ℝ ℝ ((phi n).normed volume t) (ψ₀ (x - t)) = 0 := by
      intro t
      by_cases ht_ball : t ∈ Metric.ball (0 : ℝ) (phi n).rOut
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht_ball
        have hr_le : (phi n).rOut ≤ r / 2 :=
          div_le_div_of_nonneg_left hr.le zero_lt_two
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hxt_not_K : x - t ∉ Icc ((a + c) / 2) ((d + b) / 2) := by
          rw [mem_Icc, not_and_or, not_le, not_le]
          rcases hxS with hlt | hgt
          · left; linarith [ht_ball.1]
          · right; linarith [ht_ball.2]
        have hnot_tsupp : x - t ∉ tsupport ψ₀ := fun hmem ↦ hxt_not_K (hψ₀_tsupp hmem)
        simp only [image_eq_zero_of_notMem_tsupport hnot_tsupp, map_zero]
      · rw [← (phi n).support_normed_eq (μ := volume)] at ht_ball
        have hbump0 : (phi n).normed volume t = 0 := Function.notMem_support.mp ht_ball
        simp only [hbump0, map_zero, zero_apply]
    simp only [ξ, convolution_def, hint0, integral_zero]
  have hξs : tsupport ξ ⊆ Ioo a b :=
    (closure_minimal (fun x hx ↦ by by_contra hS; exact hx (hξ_zero x hS))
      isClosed_Icc).trans hS_sub
  have hξ_int : Integrable ξ volume :=
    hξc.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport ξ).trans (hξs.trans Ioo_subset_Icc_self)))
  have hψ₀_int : Integrable ψ₀ volume := hψ₀_cont.integrable_of_hasCompactSupport hψ₀_supp
  have hξ_int_diff : Integrable (ξ - ψ₀) volume := hξ_int.sub hψ₀_int
  have hξ_ψ₀_dist : ∫ t in Ioo a b, ‖ψ₀ t - ξ t‖ ≤ δ / 2 := by
    calc ∫ t in Ioo a b, ‖ψ₀ t - ξ t‖
        = ∫ t in Ioo a b, ‖ξ t - ψ₀ t‖ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ norm_sub_rev _ _
      _ ≤ ∫ t, ‖ξ t - ψ₀ t‖ :=
          setIntegral_le_integral hξ_int_diff.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = (eLpNorm (ξ - ψ₀) 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hξ_int_diff.aestronglyMeasurable]
          simp only [Pi.sub_apply, ← ofReal_norm]
          rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ ‖ξ x - ψ₀ x‖)
              hξ_int_diff.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      _ ≤ δ / 2 :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn_le).trans_eq
            (ENNReal.toReal_ofReal (half_pos hδ).le)
  refine ⟨ξ, hξc, hξs, ?_⟩
  have htri : ∫ t in Ioo a b, ‖g t - ξ t‖ ≤
      ∫ t in Ioo a b, (‖g t - ψ₀ t‖ + ‖ψ₀ t - ξ t‖) := by
    refine setIntegral_mono_on (hg_int.sub hξ_int.integrableOn).norm
      ((hg_int.sub hψ₀_int.integrableOn).norm.add
        (hψ₀_int.integrableOn.sub hξ_int.integrableOn).norm)
      measurableSet_Ioo fun t _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ∫ t in Ioo a b, ‖g t - ξ t‖
      ≤ ∫ t in Ioo a b, (‖g t - ψ₀ t‖ + ‖ψ₀ t - ξ t‖) := htri
    _ = (∫ t in Ioo a b, ‖g t - ψ₀ t‖) + (∫ t in Ioo a b, ‖ψ₀ t - ξ t‖) :=
        integral_add
          (hg_int.sub hψ₀_int.integrableOn).norm
          (hψ₀_int.integrableOn.sub hξ_int.integrableOn).norm
    _ ≤ δ / 2 + δ / 2 := add_le_add hψ₀_dist hξ_ψ₀_dist
    _ = δ := add_halves δ

/-- Non-triviality witness: for every bounded open interval `(a, b)` (`a < b`) and every nonzero
vector `v : F`, there exists a `C^∞` test function `ξ : ℝ → F` with `tsupport ξ ⊆ Ioo a b` and
strictly positive `L¹((a, b))` norm. -/
theorem exists_contDiff_tsupport_Ioo_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} (hab : a < b) {v : F} (hv : v ≠ 0) :
    ∃ ξ : ℝ → F, ContDiff ℝ (⊤ : ℕ∞) ξ ∧ tsupport ξ ⊆ Ioo a b ∧
      0 < ∫ t in Ioo a b, ‖ξ t‖ := by
  let g : ℝ → F := (Ioo a b).indicator (fun _ ↦ v)
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun t ht ↦ by simp [g, ht]) measurableSet_Ioo
  have hba : 0 < b - a := sub_pos.mpr hab
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δ : ℝ := ((b - a) * ‖v‖) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨ξ, hξc, hξs, hξ_dist⟩ :=
    exists_contDiff_tsupport_Ioo_eLpNorm_sub_le hab (memLp_one_iff_integrable.mpr hg_int) hδ
  have hξ_int : IntegrableOn ξ (Ioo a b) volume :=
    (hξc.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hg_norm_int : ∫ t in Ioo a b, ‖g t‖ = (b - a) * ‖v‖ := by
    calc ∫ t in Ioo a b, ‖g t‖
        = ∫ _ in Ioo a b, ‖v‖ :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [g, ht]
      _ = (b - a) * ‖v‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
  have htri : ∫ t in Ioo a b, ‖g t‖ ≤
      (∫ t in Ioo a b, ‖g t - ξ t‖) + ∫ t in Ioo a b, ‖ξ t‖ := by
    calc ∫ t in Ioo a b, ‖g t‖
        ≤ ∫ t in Ioo a b, (‖g t - ξ t‖ + ‖ξ t‖) :=
          setIntegral_mono_on hg_int.norm ((hg_int.sub hξ_int).norm.add hξ_int.norm)
            measurableSet_Ioo fun t _ ↦ norm_le_norm_sub_add _ _
      _ = (∫ t in Ioo a b, ‖g t - ξ t‖) + ∫ t in Ioo a b, ‖ξ t‖ :=
          integral_add (hg_int.sub hξ_int).norm hξ_int.norm
  refine ⟨ξ, hξc, hξs, ?_⟩
  have hpos : 0 < (b - a) * ‖v‖ := mul_pos hba hv_norm
  dsimp only [δ] at hξ_dist
  linarith [hξ_dist, hg_norm_int, htri]

end MeasureTheory
