/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
public import PaperLib.Dynamics.LinearDynamics.Chaos.UltraHypercyclicity

/-!
# Ultra Hypercyclicity and Hypermixing of Unilateral Weighted Shifts

Weight characterizations for ultra hypercyclicity and hypermixing of unilateral weighted backward
shifts `B_w` on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), together with the guarded `EReal`
`limsup` API, block-product bounds, basis-vector convergence equivalence, and the topological
mixing necessary condition `blockProd w 1 n → ∞`.

## Main declarations

* `SequenceSpace.pos_limsup_ereal_ofReal_iff`,
  `SequenceSpace.pos_limsup_ereal_ofReal_iff_not_tendsto_zero`: guarded `EReal` `limsup` API.
* `SequenceSpace.blockProd_pos_of_one_le`, `SequenceSpace.pow_iInf_le_blockProd`,
  `SequenceSpace.blockProd_le_pow_iSup`, `SequenceSpace.iInf_blockProd_pos`,
  `SequenceSpace.sum_lp_single_apply`, `SequenceSpace.norm_lp_shift_trunc_le`,
  `SequenceSpace.norm_c0_shift_trunc_le`: shared block-product and truncated-shift norm helpers.
* `SequenceSpace.tendsto_blockProd_iff_forall`,
  `SequenceSpace.tendsto_c0UniForwardShiftCLM_pow_single_iff_forall`,
  `SequenceSpace.tendsto_lpUniForwardShiftCLM_pow_single_iff_forall`: basis-vector convergence
  equivalence.
* `SequenceSpace.c0UniBackwardShiftCLM_isUltraHypercyclicFor_tfae`,
  `SequenceSpace.lpUniBackwardShiftCLM_isUltraHypercyclicFor_tfae`,
  `SequenceSpace.isUltraHypercyclicFor_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.isUltraHypercyclicFor_lpUniBackwardShiftCLM_iff`,
  `SequenceSpace.isUltraHypercyclic_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.isUltraHypercyclic_lpUniBackwardShiftCLM_iff`: ultra hypercyclicity
  characterizations.
* `SequenceSpace.c0UniBackwardShiftCLM_isHypermixing_tfae`,
  `SequenceSpace.lpUniBackwardShiftCLM_isHypermixing_tfae`,
  `SequenceSpace.isHypermixing_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.isHypermixing_lpUniBackwardShiftCLM_iff`,
  `SequenceSpace.tendsto_blockProd_of_isTopologicallyMixing_c0`,
  `SequenceSpace.tendsto_blockProd_of_isTopologicallyMixing_lp`: hypermixing characterization and
  topological mixing necessary condition.

## References

* Martin Liu, David Walmsley, James Xue, *Ultra hypercyclicity and its connections to mixing
  properties*, arXiv:2312.02899 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Guarded `EReal` `limsup` API and Block-Product Helpers -/

section GuardedLimsup

/-- Positivity of `Filter.limsup` in `EReal` for a real sequence holds iff the sequence
frequently stays above some strictly positive threshold. -/
theorem pos_limsup_ereal_ofReal_iff (a : ℕ → ℝ) :
    0 < Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop, c ≤ a n := by
  refine ⟨fun hpos ↦ ?_, fun ⟨c, hc, hfreq⟩ ↦ ?_⟩
  · obtain ⟨c, hc0, hc_lt⟩ :
        ∃ c : ℝ, 0 < c ∧ ((c : ℝ) : EReal) <
          Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop := by
      cases hL : Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop using EReal.rec with
      | bot => rw [hL] at hpos; exact False.elim (lt_irrefl _ (lt_trans (by simp) hpos))
      | top => exact ⟨1, one_pos, EReal.coe_lt_top 1⟩
      | coe r =>
        rw [hL, EReal.coe_pos] at hpos
        exact ⟨r / 2, half_pos hpos, EReal.coe_lt_coe_iff.mpr (half_lt_self hpos)⟩
    by_contra hnot
    push Not at hnot
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ((a n : ℝ) : EReal) ≤ ((c : ℝ) : EReal) :=
      (hnot c hc0).mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn.le
    exact hc_lt.not_ge (Filter.limsup_le_of_le (by isBoundedDefault) hev)
  · exact (EReal.coe_pos.mpr hc).trans_le
      (Filter.le_limsup_of_frequently_le (hfreq.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr hn))

/-- For a nonnegative real sequence, `0 < Filter.limsup (fun n ↦ (a n : EReal)) atTop` holds
iff `a` does not converge to `0`. -/
theorem pos_limsup_ereal_ofReal_iff_not_tendsto_zero {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n) :
    0 < Filter.limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) Filter.atTop ↔
      ¬ Tendsto a Filter.atTop (𝓝 0) := by
  rw [pos_limsup_ereal_ofReal_iff]
  refine ⟨fun ⟨c, hc, hfreq⟩ ht ↦ ?_, fun hnt ↦ ?_⟩
  · obtain ⟨n, hcn, hnc⟩ := (hfreq.and_eventually (ht.eventually (gt_mem_nhds hc))).exists
    exact hcn.not_gt hnc
  · rw [Metric.tendsto_atTop] at hnt
    push Not at hnt
    obtain ⟨c, hc, hN⟩ := hnt
    refine ⟨c, hc, Filter.frequently_atTop.mpr fun N ↦ ?_⟩
    obtain ⟨n, hn, hdist⟩ := hN N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] at hdist
    exact ⟨n, hn, hdist⟩

end GuardedLimsup

section Helpers

private theorem pos_of_pos_iInf {ι : Type*} {f : ι → ℝ} (hf : 0 < ⨅ i : ι, f i)
    (i : ι) : 0 < f i := by
  have hbdd : BddBelow (Set.range f) := by
    by_contra hnb
    rw [Real.iInf_of_not_bddBelow hnb] at hf
    exact lt_irrefl 0 hf
  exact hf.trans_le (ciInf_le hbdd i)

private theorem iInf_le_of_pos_iInf {ι : Type*} {f : ι → ℝ} (hf : 0 < ⨅ i : ι, f i)
    (i : ι) : (⨅ k : ι, f k) ≤ f i :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ (pos_of_pos_iInf hf k).le⟩ i

/-- Positivity of `blockProd w i j` for `1 ≤ i` when `0 < w (m + 1)` for all `m`. -/
theorem blockProd_pos_of_one_le {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) {i : ℕ}
    (hi : 1 ≤ i) (j : ℕ) : 0 < blockProd w i j :=
  blockProd_pos fun r _ ↦
    let ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
    hm ▸ by simpa only [add_right_comm] using hw_pos (m + r)

/-- Lower power bound `(⨅ m, w (m + 1)) ^ b ≤ blockProd w a b` when `1 ≤ a` and the infimum of
weights is strictly positive. -/
theorem pow_iInf_le_blockProd {w : ℕ → ℝ} (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) {a : ℕ}
    (ha : 1 ≤ a) (b : ℕ) : (⨅ m : ℕ, w (m + 1)) ^ b ≤ blockProd w a b := by
  refine pow_le_blockProd hw_lb.le fun r _ ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  simpa only [add_right_comm] using iInf_le_of_pos_iInf hw_lb (m + r)

/-- Upper power bound `blockProd w a b ≤ (⨆ m, w (m + 1)) ^ b` when `1 ≤ a` and the weights are
positive and bounded above. -/
theorem blockProd_le_pow_iSup {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    blockProd w a b ≤ (⨆ m : ℕ, w (m + 1)) ^ b := by
  refine blockProd_pow_le (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    simpa only [add_right_comm] using (hw_pos (m + r)).le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    simpa only [add_right_comm] using le_ciSup hw_bdd (m + r)

/-- Positivity of the uniform block infimum `⨅ i, blockProd w (i + 1) (n + 1)` when
`0 < ⨅ m, w (m + 1)`. -/
theorem iInf_blockProd_pos {w : ℕ → ℝ} (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n : ℕ) :
    0 < ⨅ i : ℕ, blockProd w (i + 1) (n + 1) :=
  (pow_pos hw_lb (n + 1)).trans_le
    (le_ciInf fun i ↦ pow_iInf_le_blockProd hw_lb (Nat.succ_pos i) (n + 1))

private theorem tendsto_inv_atTop_nhds_zero_iff_of_pos {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 < f k) :
    Tendsto (fun k : ℕ ↦ (f k)⁻¹) atTop (𝓝 0) ↔ Tendsto f atTop atTop := by
  refine ⟨fun h ↦ tendsto_atTop.mpr fun M ↦ ?_, fun h ↦ tendsto_inv_atTop_zero.comp h⟩
  by_cases hM : M ≤ 0
  · exact eventually_atTop.mpr ⟨0, fun k _ ↦ hM.trans (hf k).le⟩
  · push Not at hM
    refine (h.eventually (gt_mem_nhds (inv_pos.mpr hM))).mono fun k hk ↦ ?_
    exact ((inv_lt_inv₀ (hf k) hM).mp hk).le

private theorem half_lt_norm_of_norm_sub_one_lt_half {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : ‖z - 1‖ < 1 / 2) : 1 / 2 < ‖z‖ := by
  have h1 : (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
  have h2 : ‖(1 : 𝕜)‖ ≤ ‖z‖ + ‖1 - z‖ := norm_le_insert' 1 z
  rw [norm_sub_rev] at h2
  linarith

/-- Coordinate evaluation of the truncated finite sum `∑ j ∈ Finset.range N, lp.single p j (x j)`
in `ℓ^p(ℕ, 𝕜)`. -/
theorem sum_lp_single_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) (N : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (m : ℕ) :
    (∑ j ∈ Finset.range N, lp.single p j (x j)) m = if m < N then x m else 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single,
    Finset.mem_range]

/-- Norm bound for `lpUniForwardShiftCLM ^ n` applied to a truncated prefix vector
`∑ j ∈ Finset.range N, lp.single p j (x j)` when `0 < r ≤ blockProd w (j + 1) n` for `j < N`. -/
theorem norm_lp_shift_trunc_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {w : ℕ → ℝ} (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n N : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ j < N, r ≤ blockProd w (j + 1) n) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n)
      (∑ j ∈ Finset.range N, lp.single p j (x j))‖ ≤ ‖x‖ / r := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let xHead : lp (fun _ : ℕ ↦ 𝕜) p := ∑ j ∈ Finset.range N, lp.single p j (x j)
  let y : lp (fun _ : ℕ ↦ 𝕜) p := (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n) xHead
  rw [div_eq_inv_mul]
  refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg (inv_nonneg.mpr hr0.le) (norm_nonneg x))
    fun s ↦ ?_
  let s' : Finset ℕ := s.filter (fun k ↦ n ≤ k ∧ k - n < N)
  have hsum_eq : ∑ k ∈ s, ‖y k‖ ^ p.toReal = ∑ k ∈ s', ‖y k‖ ^ p.toReal := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k ↦ n ≤ k ∧ k - n < N)]
    have hz : ∑ k ∈ s.filter (fun k ↦ ¬ (n ≤ k ∧ k - n < N)), ‖y k‖ ^ p.toReal = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hnot := (Finset.mem_filter.mp hk).2
        have hy0 : y k = 0 := by
          dsimp only [y]; rw [lpUniForwardShiftCLM_pow_apply]
          split_ifs with hkn
          · rfl
          · have hkn' : ¬ k - n < N := fun hlt ↦ hnot ⟨Nat.le_of_not_lt hkn, hlt⟩
            rw [show xHead (k - n) = 0 by dsimp only [xHead]; rw [sum_lp_single_apply,
              ite_eq_right hkn'], mul_zero]
        rw [hy0, norm_zero, Real.zero_rpow hp_pos.ne']
    rw [hz, add_zero]
  have hinj : Set.InjOn (fun k : ℕ ↦ k - n) (s' : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1; dsimp only at hab; omega
  calc ∑ k ∈ s, ‖y k‖ ^ p.toReal = ∑ k ∈ s', ‖y k‖ ^ p.toReal := hsum_eq
    _ ≤ ∑ k ∈ s', r⁻¹ ^ p.toReal * ‖x (k - n)‖ ^ p.toReal := Finset.sum_le_sum fun k hk ↦ by
        obtain ⟨hkn, hkN⟩ := (Finset.mem_filter.mp hk).2
        have hpt : ‖y k‖ ≤ r⁻¹ * ‖x (k - n)‖ := by
          dsimp only [y]
          rw [lpUniForwardShiftCLM_pow_apply, ite_eq_right (Nat.not_lt.mpr hkn), norm_mul,
            norm_inv, RCLike.norm_ofReal,
            abs_of_pos (blockProd_pos_of_one_le (pos_of_pos_iInf hw_lb) (Nat.succ_pos _) n),
            show xHead (k - n) = x (k - n) by dsimp only [xHead]; rw [sum_lp_single_apply,
              ite_eq_left hkN]]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hr0 (hr (k - n) hkN)) (norm_nonneg _)
        rw [← Real.mul_rpow (inv_nonneg.mpr hr0.le) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hpt hp_pos.le
    _ = r⁻¹ ^ p.toReal * ∑ i ∈ s'.image (fun k ↦ k - n), ‖x i‖ ^ p.toReal := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ r⁻¹ ^ p.toReal * ‖x‖ ^ p.toReal := by gcongr; exact lp.sum_rpow_le_norm_rpow hp_pos x _
    _ = (r⁻¹ * ‖x‖) ^ p.toReal := (Real.mul_rpow (inv_nonneg.mpr hr0.le) (norm_nonneg x)).symm

/-- Norm bound for `c0UniForwardShiftCLM ^ n` applied to a truncated prefix projection
`indicatorCLM 𝕜 {j : ℕ | j < N} x` when `0 < r ≤ blockProd w (j + 1) n` for `j < N`. -/
theorem norm_c0_shift_trunc_le {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n N : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ j < N, r ≤ blockProd w (j + 1) n) (x : C₀(ℕ, 𝕜)) :
    ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n)
      (ZeroAtInftyContinuousMap.indicatorCLM 𝕜 {j : ℕ | j < N} x)‖ ≤ ‖x‖ / r := by
  let xHead := ZeroAtInftyContinuousMap.indicatorCLM 𝕜 {j : ℕ | j < N} x
  refine (ZeroAtInftyContinuousMap.norm_le (div_nonneg (norm_nonneg x) hr0.le)).mpr fun k ↦ ?_
  rw [c0UniForwardShiftCLM_pow_apply]
  split_ifs with hkn
  · rw [norm_zero]; exact div_nonneg (norm_nonneg x) hr0.le
  · by_cases hkN : k - n < N
    · rw [norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (blockProd_pos_of_one_le (pos_of_pos_iInf hw_lb) (Nat.succ_pos _) n),
        div_eq_inv_mul]
      have hxH : ‖xHead (k - n)‖ ≤ ‖x‖ := by
        simpa only [xHead, ZeroAtInftyContinuousMap.coe_indicatorCLM, Set.indicator_apply,
          Set.mem_ofPred_eq, hkN, ↓reduceIte] using
          ZeroAtInftyContinuousMap.norm_coe_le_norm x (k - n)
      exact mul_le_mul (inv_anti₀ hr0 (hr (k - n) hkN)) hxH (norm_nonneg _) (inv_nonneg.mpr hr0.le)
    · have h0 : xHead (k - n) = 0 := by simp [xHead, Set.mem_ofPred_eq, hkN]
      rw [h0, mul_zero, norm_zero]
      exact div_nonneg (norm_nonneg x) hr0.le

private theorem tendsto_clm_apply_zero_of_approx {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : ℕ → E →L[𝕜] E} {x : E} {e : ℕ → E}
    {c : ℕ → 𝕜} (hsum : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, c i • e i) atTop (𝓝 x))
    (he : ∀ i : ℕ, Tendsto (fun k : ℕ ↦ S k (e i)) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hbdd : ∀ (k : ℕ) (y : E), ‖S k y‖ ≤ ‖y‖ / r) :
    Tendsto (fun k : ℕ ↦ S k x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum (r * ε / 2) (by positivity)
  let xHead : E := ∑ i ∈ Finset.range N, c i • e i
  have htail : ‖x - xHead‖ < r * ε / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hhead_lim : Tendsto (fun k : ℕ ↦ S k xHead) atTop (𝓝 0) := by
    have hsum_eq : (fun k : ℕ ↦ S k xHead) = fun k : ℕ ↦ ∑ i ∈ Finset.range N, c i • S k (e i) :=
      funext fun k ↦ by simp [xHead, map_sum, map_smul]
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range N, c i • S k (e i)) atTop
        (𝓝 (∑ _i ∈ Finset.range N, (0 : E))) :=
      tendsto_finsetSum (Finset.range N) fun i _ ↦ by
        simpa only [smul_zero] using (he i).const_smul (c i)
    rw [hsum_eq]
    simpa only [Finset.sum_const_zero] using hsum_lim
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhead_lim (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hsplit : S k x = S k xHead + S k (x - xHead) := by rw [← map_add, add_sub_cancel]
  have h1 : ‖S k xHead‖ < ε / 2 := by simpa only [dist_zero_right] using hK k hk
  have h2 : ‖S k (x - xHead)‖ < ε / 2 :=
    (hbdd k (x - xHead)).trans_lt ((div_lt_iff₀ hr0).mpr (by linarith))
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Helpers

/-! ### Section 2: Basis-Vector Convergence Equivalence -/

section BasisConvergence

/-- **Basis-vector weight convergence equivalence**: when `0 < δ ≤ w(m + 1) ≤ μ` for all `m`,
`blockProd w j (n k) → ∞` for every `j ≥ 1` iff it holds for some `j ≥ 1`. -/
theorem tendsto_blockProd_iff_forall (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    (n : ℕ → ℕ) :
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun k ↦ blockProd w j (n k)) atTop atTop) ↔
      (∃ j : ℕ, 1 ≤ j ∧ Tendsto (fun k ↦ blockProd w j (n k)) atTop atTop) := by
  refine ⟨fun h ↦ ⟨1, le_rfl, h 1 le_rfl⟩, fun ⟨j, hj, hlim⟩ i hi ↦ ?_⟩
  let δ : ℝ := ⨅ m : ℕ, w (m + 1)
  let μ : ℝ := ⨆ m : ℕ, w (m + 1)
  have hμ_pos : 0 < μ := (hw_pos 0).trans_le (le_ciSup hw_bdd 0)
  have hstep : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ),
      (δ / μ) ^ ((a - b) + (b - a)) * blockProd w b (n k) ≤ blockProd w a (n k) := by
    intro a b ha hb k
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hsplit := blockProd_eq_mul_of_lt w hab (n k)
      have h1 : δ ^ (b - a) ≤ blockProd w a (b - a) := pow_iInf_le_blockProd hw_lb ha (b - a)
      have h2 : blockProd w (a + n k) (b - a) ≤ μ ^ (b - a) :=
        blockProd_le_pow_iSup hw_pos hw_bdd (ha.trans (Nat.le_add_right a (n k))) (b - a)
      have ha_pos : 0 < blockProd w a (n k) := blockProd_pos_of_one_le hw_pos ha (n k)
      have hb_pos : 0 < blockProd w b (n k) := blockProd_pos_of_one_le hw_pos hb (n k)
      have hmul : δ ^ (b - a) * blockProd w b (n k) ≤ blockProd w a (n k) * μ ^ (b - a) :=
        calc δ ^ (b - a) * blockProd w b (n k)
            ≤ blockProd w a (b - a) * blockProd w b (n k) :=
              mul_le_mul_of_nonneg_right h1 hb_pos.le
          _ = blockProd w a (n k) * blockProd w (a + n k) (b - a) := hsplit.symm
          _ ≤ blockProd w a (n k) * μ ^ (b - a) :=
              mul_le_mul_of_nonneg_left h2 ha_pos.le
      rw [Nat.sub_eq_zero_of_le hab.le, zero_add, div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hμ_pos _)]
      exact hmul
    · simp
    · have hsplit := blockProd_eq_mul_of_lt w hba (n k)
      have h1 : δ ^ (a - b) ≤ blockProd w (b + n k) (a - b) :=
        pow_iInf_le_blockProd hw_lb (hb.trans (Nat.le_add_right b (n k))) (a - b)
      have h2 : blockProd w b (a - b) ≤ μ ^ (a - b) :=
        blockProd_le_pow_iSup hw_pos hw_bdd hb (a - b)
      have ha_pos : 0 < blockProd w a (n k) := blockProd_pos_of_one_le hw_pos ha (n k)
      have hb_pos : 0 < blockProd w b (n k) := blockProd_pos_of_one_le hw_pos hb (n k)
      have hmul : δ ^ (a - b) * blockProd w b (n k) ≤ blockProd w a (n k) * μ ^ (a - b) :=
        calc δ ^ (a - b) * blockProd w b (n k)
            = blockProd w b (n k) * δ ^ (a - b) := mul_comm _ _
          _ ≤ blockProd w b (n k) * blockProd w (b + n k) (a - b) :=
              mul_le_mul_of_nonneg_left h1 hb_pos.le
          _ = blockProd w b (a - b) * blockProd w a (n k) := hsplit
          _ ≤ μ ^ (a - b) * blockProd w a (n k) :=
              mul_le_mul_of_nonneg_right h2 ha_pos.le
          _ = blockProd w a (n k) * μ ^ (a - b) := mul_comm _ _
      rw [Nat.sub_eq_zero_of_le hba.le, add_zero, div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hμ_pos _)]
      exact hmul
  have hc_pos : 0 < (δ / μ) ^ ((i - j) + (j - i)) := pow_pos (div_pos hw_lb hμ_pos) _
  exact tendsto_atTop_mono (fun k ↦ hstep hi hj k) (hlim.const_mul_atTop hc_pos)

private theorem tendsto_blockProd_succ_iff_forall {w : ℕ → ℝ}
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    (n : ℕ → ℕ) :
    (∀ j : ℕ, Tendsto (fun k ↦ blockProd w (j + 1) (n k)) atTop atTop) ↔
      (∃ j : ℕ, Tendsto (fun k ↦ blockProd w (j + 1) (n k)) atTop atTop) := by
  have h_iff := tendsto_blockProd_iff_forall w (pos_of_pos_iInf hw_lb) hw_bdd hw_lb n
  exact ⟨fun h ↦ let ⟨j, hj, hlim⟩ := h_iff.mp (fun j hj ↦ by
      simpa only [Nat.sub_add_cancel hj] using h (j - 1))
    ⟨j - 1, by simpa only [Nat.sub_add_cancel hj] using hlim⟩,
    fun ⟨j, hlim⟩ r ↦ h_iff.mpr ⟨j + 1, Nat.succ_pos j, hlim⟩ (r + 1) (Nat.succ_pos r)⟩

/-- Basis-vector convergence equivalence for `c0UniForwardShiftCLM` on `C₀(ℕ, 𝕜)`. -/
theorem tendsto_c0UniForwardShiftCLM_pow_single_iff_forall {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    (n : ℕ → ℕ) :
    (∀ j : ℕ, Tendsto (fun k ↦ (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
      (ZeroAtInftyContinuousMap.single j (1 : 𝕜))) atTop (𝓝 0)) ↔
      (∃ j : ℕ, Tendsto (fun k ↦ (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))) atTop (𝓝 0)) := by
  have hsingle : ∀ j : ℕ,
      Tendsto (fun k ↦ (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ blockProd w (j + 1) (n k)) atTop atTop := fun j ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun k ↦ ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) =
        fun k ↦ (blockProd w (j + 1) (n k))⁻¹ from
          funext fun k ↦ norm_c0UniForwardShiftCLM_pow_single w hw_lb (n k) j]
    exact tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
      blockProd_pos_of_one_le (pos_of_pos_iInf hw_lb) (Nat.succ_pos j) (n k)
  simp_rw [hsingle]
  exact tendsto_blockProd_succ_iff_forall hw_bdd hw_lb n

/-- Basis-vector convergence equivalence for `lpUniForwardShiftCLM` on `ℓ^p(ℕ, 𝕜)`. -/
theorem tendsto_lpUniForwardShiftCLM_pow_single_iff_forall {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n : ℕ → ℕ) :
    (∀ j : ℕ, Tendsto (fun k ↦ (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k)
      (lp.single p j (1 : 𝕜))) atTop (𝓝 0)) ↔
      (∃ j : ℕ, Tendsto (fun k ↦ (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k)
        (lp.single p j (1 : 𝕜))) atTop (𝓝 0)) := by
  have hsingle : ∀ j : ℕ,
      Tendsto (fun k ↦ (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k)
        (lp.single p j (1 : 𝕜))) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ blockProd w (j + 1) (n k)) atTop atTop := fun j ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero,
      show (fun k ↦ ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k) (lp.single p j (1 : 𝕜))‖) =
        fun k ↦ (blockProd w (j + 1) (n k))⁻¹ from
          funext fun k ↦ norm_lpUniForwardShiftCLM_pow_single p w hw_lb (n k) j]
    exact tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
      blockProd_pos_of_one_le (pos_of_pos_iInf hw_lb) (Nat.succ_pos j) (n k)
  simp_rw [hsingle]
  exact tendsto_blockProd_succ_iff_forall hw_bdd hw_lb n

end BasisConvergence

/-! ### Section 3: Ultra Hypercyclicity Characterization -/

section UltraHypercyclicity

private theorem exists_subseq_blockProd_lt {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    {n : ℕ → ℕ} (hlim : Tendsto (fun k ↦ blockProd w 1 (n k)) atTop atTop)
    (hnot : ¬ 0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2)) :
    ∃ i k : ℕ → ℕ, StrictMono i ∧ StrictMono k ∧ (∀ l : ℕ, 1 ≤ i l) ∧
      ∀ l : ℕ, blockProd w (i l) (n (k l)) < (2 : ℝ)⁻¹ ^ (l + 1) := by
  have hbdd : BddBelow (Set.range fun q : ℕ × ℕ ↦ blockProd w (q.1 + 1) (n q.2)) :=
    ⟨0, Set.forall_mem_range.mpr fun q ↦ (blockProd_pos_of_one_le hw_pos (Nat.succ_pos _) _).le⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ i k : ℕ, 1 ≤ i ∧ blockProd w i (n k) < ε := fun ε hε ↦
    let ⟨q, hq⟩ := exists_lt_of_ciInf_lt ((not_lt.mp hnot).trans_lt hε)
    ⟨q.1 + 1, q.2, Nat.succ_pos q.1, hq⟩
  have hall := (tendsto_blockProd_iff_forall w hw_pos hw_bdd hw_lb n).mpr ⟨1, le_rfl, hlim⟩
  have hstep : ∀ (i₀ k₀ l : ℕ), 1 ≤ i₀ → ∃ i₁ k₁ : ℕ, i₀ < i₁ ∧ k₀ < k₁ ∧ 1 ≤ i₁ ∧
      blockProd w i₁ (n k₁) < (2 : ℝ)⁻¹ ^ (l + 1) := by
    intro i₀ k₀ l hi₀
    have hK_j : ∀ j : ℕ, 1 ≤ j →
        ∃ K : ℕ, ∀ k ≥ K, (2 : ℝ)⁻¹ ^ (l + 1) ≤ blockProd w j (n k) :=
      fun j hj ↦ eventually_atTop.mp ((hall j hj).eventually_ge_atTop _)
    choose K_j hK_j using hK_j
    let K : ℕ := max k₀ ((Finset.Icc 1 i₀).sup fun j ↦ if hj : 1 ≤ j then K_j j hj else 0)
    let η : ℝ := (Finset.range (K + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
      fun k ↦ (⨅ m : ℕ, w (m + 1)) ^ (n k)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun k _ ↦ pow_pos hw_lb (n k)
    obtain ⟨i₁, k₁, hi₁, hlt⟩ :=
      hsmall (min ((2 : ℝ)⁻¹ ^ (l + 1)) η) (lt_min (by positivity) hη_pos)
    have hk₁ : K < k₁ := by
      by_contra hle
      exact hlt.not_ge ((min_le_right _ _).trans ((Finset.inf'_le
        (fun k ↦ (⨅ m : ℕ, w (m + 1)) ^ (n k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle)))).trans
          (pow_iInf_le_blockProd hw_lb hi₁ (n k₁))))
    have hi₀_lt : i₀ < i₁ := by
      by_contra hle
      have hK_le : K_j i₁ hi₁ ≤ K :=
        ((Finset.le_sup (f := fun j ↦ if hj : 1 ≤ j then K_j j hj else 0)
          (Finset.mem_Icc.mpr ⟨hi₁, not_lt.mp hle⟩)).trans' (by simp [hi₁])).trans
          (le_max_right _ _)
      exact hlt.not_ge ((min_le_left _ _).trans (hK_j i₁ hi₁ k₁ (hK_le.trans hk₁.le)))
    exact ⟨i₁, k₁, hi₀_lt, (le_max_left _ _).trans_lt hk₁, hi₁, hlt.trans_le (min_le_left _ _)⟩
  obtain ⟨i₀, k₀, hi₀, h0⟩ := hsmall ((2 : ℝ)⁻¹ ^ 1) (by positivity)
  let step : ℕ → { p : ℕ × ℕ // 1 ≤ p.1 } :=
    Nat.rec ⟨(i₀, k₀), hi₀⟩ fun l prev ↦
      let h := hstep prev.val.1 prev.val.2 (l + 1) prev.property
      ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.2.1⟩
  have hlt_succ : ∀ l : ℕ, (step l).val.1 < (step (l + 1)).val.1 ∧
      (step l).val.2 < (step (l + 1)).val.2 := fun l ↦
    ⟨(hstep (step l).val.1 (step l).val.2 (l + 1) (step l).property).choose_spec.choose_spec.1,
      (hstep (step l).val.1 (step l).val.2 (l + 1) (step l).property).choose_spec.choose_spec.2.1⟩
  refine ⟨fun l ↦ (step l).val.1, fun l ↦ (step l).val.2,
    strictMono_nat_of_lt_succ (fun l ↦ (hlt_succ l).1),
    strictMono_nat_of_lt_succ (fun l ↦ (hlt_succ l).2), fun l ↦ (step l).property, ?_⟩
  rintro (_ | l)
  · exact h0
  · exact (hstep (step l).val.1 (step l).val.2 (l +
      1) (step l).property).choose_spec.choose_spec.2.2.2

private noncomputable def sparseBlockFun (w : ℕ → ℝ) (n i k : ℕ → ℕ) (m : ℕ) : ℝ := by
  classical
  exact if h : ∃ l : ℕ, i l - 1 = m then blockProd w (i h.choose) (n (k h.choose)) else 0

private theorem sparseBlockFun_apply_eq (w : ℕ → ℝ) (n i k : ℕ → ℕ) (hi_mono : StrictMono i)
    (hi_pos : ∀ l : ℕ, 1 ≤ i l) (l : ℕ) :
    sparseBlockFun w n i k (i l - 1) = blockProd w (i l) (n (k l)) := by
  classical
  have hex : ∃ l' : ℕ, i l' - 1 = i l - 1 := ⟨l, rfl⟩
  simp only [sparseBlockFun, hex, ↓reduceDIte]
  have hchoose : hex.choose = l := hi_mono.injective (by
    have h1 := hex.choose_spec; have h2 := hi_pos l; have h3 := hi_pos hex.choose; omega)
  rw [hchoose]

private theorem sparseBlockFun_nonneg {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (n i k : ℕ → ℕ) (hi_pos : ∀ l : ℕ, 1 ≤ i l) (m : ℕ) : 0 ≤ sparseBlockFun w n i k m := by
  classical
  dsimp only [sparseBlockFun]
  split_ifs with h
  · exact (blockProd_pos_of_one_le hw_pos (hi_pos h.choose) _).le
  · exact le_rfl

private theorem tendsto_sparseBlockFun_zero {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    {n i k : ℕ → ℕ} (hi_mono : StrictMono i) (hi_pos : ∀ l : ℕ, 1 ≤ i l)
    (hlt : ∀ l : ℕ, blockProd w (i l) (n (k l)) < (2 : ℝ)⁻¹ ^ (l + 1)) :
    Tendsto (sparseBlockFun w n i k) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨i L, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sparseBlockFun_nonneg hw_pos n i k hi_pos m)]
  dsimp only [sparseBlockFun]
  split_ifs with h
  · have hl_gt : L < h.choose := by
      by_contra hle
      have h1 : i h.choose ≤ i L := hi_mono.monotone (not_lt.mp hle)
      have h2 := h.choose_spec
      have h3 := hi_pos h.choose
      omega
    have hpow : (2 : ℝ)⁻¹ ^ (h.choose + 1) ≤ (2 : ℝ)⁻¹ ^ L :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact (hlt h.choose).trans (hpow.trans_lt hL)
  · exact hε

private theorem summable_sparseBlockFun {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    {n i k : ℕ → ℕ} (hi_mono : StrictMono i) (hi_pos : ∀ l : ℕ, 1 ≤ i l)
    (hlt : ∀ l : ℕ, blockProd w (i l) (n (k l)) < (2 : ℝ)⁻¹ ^ (l + 1)) :
    Summable (sparseBlockFun w n i k) := by
  classical
  have hgeom : Summable (fun l : ℕ ↦ (2 : ℝ)⁻¹ ^ (l + 1)) := by
    simpa only [one_div, Function.comp_def, Nat.succ_eq_add_one] using
      summable_geometric_two.comp_injective Nat.succ_injective
  refine summable_of_sum_le (fun m ↦ sparseBlockFun_nonneg hw_pos n i k hi_pos m)
    (c := ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1)) fun s ↦ ?_
  have hinj : ∀ l₁ l₂ : ℕ, i l₁ - 1 = i l₂ - 1 → l₁ = l₂ := fun l₁ l₂ h ↦
    hi_mono.injective (by have := hi_pos l₁; have := hi_pos l₂; omega)
  let t : Finset ℕ := s.biUnion fun m ↦ if h : ∃ l : ℕ, i l - 1 = m then {h.choose} else ∅
  have ht_sub : t.image (fun l ↦ i l - 1) ⊆ s := by
    intro m hm
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨m', hm', hl'⟩ := Finset.mem_biUnion.mp hl
    split_ifs at hl' with h
    · rw [Finset.mem_singleton.mp hl', h.choose_spec]; exact hm'
    · exact absurd hl' (Finset.notMem_empty _)
  have hsum_s : ∑ m ∈ s, sparseBlockFun w n i k m =
      ∑ m ∈ t.image (fun l ↦ i l - 1), sparseBlockFun w n i k m := by
    refine (Finset.sum_subset ht_sub fun m hm hnot ↦ ?_).symm
    dsimp only [sparseBlockFun]
    split_ifs with h
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_biUnion.mpr ⟨m, hm, by simp [h]⟩,
        h.choose_spec⟩
    · rfl
  have hsum_t : ∑ m ∈ t.image (fun l ↦ i l - 1), sparseBlockFun w n i k m =
      ∑ l ∈ t, blockProd w (i l) (n (k l)) := by
    rw [Finset.sum_image (fun l₁ _ l₂ _ h ↦ hinj l₁ l₂ h)]
    exact Finset.sum_congr rfl fun l _ ↦ sparseBlockFun_apply_eq w n i k hi_mono hi_pos l
  calc ∑ m ∈ s, sparseBlockFun w n i k m = ∑ l ∈ t, blockProd w (i l) (n (k l)) :=
        hsum_s.trans hsum_t
    _ ≤ ∑ l ∈ t, (2 : ℝ)⁻¹ ^ (l + 1) := Finset.sum_le_sum fun l _ ↦ (hlt l).le
    _ ≤ ∑' l : ℕ, (2 : ℝ)⁻¹ ^ (l + 1) := hgeom.sum_le_tsum t fun l _ ↦ by positivity

/-- **Ultra hypercyclicity characterization on `C₀(ℕ, 𝕜)`**: three-way equivalence between
surjective ultra hypercyclicity along `(n k)`, right-inverse convergence `(S_w ^ n k) x → 0`,
and weight-product divergence with uniform positivity. -/
theorem c0UniBackwardShiftCLM_isUltraHypercyclicFor_tfae {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (n : ℕ → ℕ) (hn : StrictMono n) (hn_pos : ∀ k : ℕ, 0 < n k) :
    List.TFAE [
      Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) n,
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0),
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2)
    ] := by
  let B := c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd
  tfae_have 1 → 2 := by
    rintro ⟨hsurj, hUH⟩
    have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
      (surjective_c0UniBackwardShiftCLM_iff (𝕜 := 𝕜) w hw_pos hw_bdd).mp hsurj
    refine ⟨hw_lb, fun x hx ↦ ?_⟩
    obtain ⟨u, hu_ker, hlim⟩ := (Dynamics.isUltraHypercyclicFor_iff_exists_ker_tendsto
      (rightInverse_c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd hw_lb) n).mp hUH x hx 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hlim))
    rw [← Dynamics.clm_pow_apply_eq_iterate]
    exact norm_c0UniForwardShiftCLM_pow_le_add_ker w hw_pos hw_bdd hw_lb (n k) x (hu_ker k)
  tfae_have 2 → 1 := by
    rintro ⟨hw_lb, h0⟩
    have hUH : Dynamics.IsUltraHypercyclicFor B n := by
      refine (Dynamics.isUltraHypercyclicFor_iff_exists_ker_tendsto
        (rightInverse_c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd hw_lb) n).mpr fun x hx y ↦ ?_
      let u : ℕ → C₀(ℕ, 𝕜) := fun k ↦
        ZeroAtInftyContinuousMap.indicatorCLM 𝕜 {j : ℕ | j < n k} y
      refine ⟨u, fun k ↦ (mem_ker_c0UniBackwardShiftCLM_pow_iff w hw_pos hw_bdd (n k) (u k)).mpr
        fun j hj ↦ ?_, ?_⟩
      · simp [u, Set.mem_ofPred_eq, not_lt.mpr hj]
      · have hu_lim : Tendsto u atTop (𝓝 y) := ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜
          (fun j ↦ hn.tendsto_atTop.eventually_gt_atTop j) y
        have hsum := (h0 x hx).add hu_lim
        rw [zero_add] at hsum
        exact hsum.congr fun k ↦ by rw [← Dynamics.clm_pow_apply_eq_iterate]
    exact ⟨hUH.surjective (Eventually.of_forall hn_pos).frequently, hUH⟩
  tfae_have 2 → 3 := by
    rintro ⟨hw_lb, h0⟩
    have hlim : Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop := by
      have h_e0 := tendsto_zero_iff_norm_tendsto_zero.mp
        (h0 (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)) (by simp))
      simp only [norm_c0UniForwardShiftCLM_pow_single, zero_add] at h_e0
      exact (tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
        blockProd_pos_of_one_le hw_pos le_rfl (n k)).mp h_e0
    refine ⟨hw_lb, hlim, ?_⟩
    by_contra hnot
    obtain ⟨i, k, hi_mono, hk_mono, hi_pos, hlt⟩ :=
      exists_subseq_blockProd_lt hw_pos hw_bdd hw_lb hlim hnot
    let xFun : ℕ → 𝕜 := fun m ↦ (sparseBlockFun w n i k m : 𝕜)
    have hx_cof : Tendsto xFun cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      simpa only [xFun, Function.comp_def, RCLike.ofReal_zero] using
        (RCLike.continuous_ofReal.tendsto 0).comp
          (tendsto_sparseBlockFun_zero hw_pos hi_mono hi_pos hlt)
    let x : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete xFun hx_cof
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have hc : x (i 0 - 1) = 0 := by rw [hx0]; rfl
      have hpos : 0 < sparseBlockFun w n i k (i 0 - 1) := by
        rw [sparseBlockFun_apply_eq w n i k hi_mono hi_pos 0]
        exact blockProd_pos_of_one_le hw_pos (hi_pos 0) _
      simp only [x, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, xFun,
        RCLike.ofReal_eq_zero] at hc
      linarith
    have hnorm : ∀ l : ℕ, 1 ≤ ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n (k l)) x‖ := fun l ↦
      (by
        rw [c0UniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_left _ _)),
          Nat.add_sub_cancel, Nat.sub_add_cancel (hi_pos l)]
        simp only [x, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, xFun]
        rw [sparseBlockFun_apply_eq w n i k hi_mono hi_pos l,
          inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr
            (blockProd_pos_of_one_le hw_pos (hi_pos l) _).ne'), norm_one] :
        (1 : ℝ) ≤ ‖((c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n (k l)) x)
          (i l - 1 + n (k l))‖).trans (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _)
    have hlim_x := (tendsto_zero_iff_norm_tendsto_zero.mp (h0 x hx_ne)).comp hk_mono.tendsto_atTop
    obtain ⟨l, hl1, hl2⟩ :=
      ((Eventually.of_forall hnorm).and (hlim_x.eventually (gt_mem_nhds one_pos))).exists
    exact hl1.not_gt hl2
  tfae_have 3 → 2 := by
    rintro ⟨hw_lb, hlim, hinf⟩
    refine ⟨hw_lb, fun x _ ↦ ?_⟩
    have hall :=
      (tendsto_c0UniForwardShiftCLM_pow_single_iff_forall (𝕜 := 𝕜) w hw_bdd hw_lb n).mpr
        ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [norm_c0UniForwardShiftCLM_pow_single, zero_add] using
            (tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
              blockProd_pos_of_one_le hw_pos le_rfl (n k)).mpr hlim)⟩
    exact tendsto_clm_apply_zero_of_approx
      (ZeroAtInftyContinuousMap.hasSum_smul_single_one x).tendsto_sum_nat hall hinf fun k y ↦
        norm_c0UniForwardShiftCLM_pow_apply_le w hw_lb (n k) hinf
          (fun i ↦ iInf_le_of_pos_iInf hinf (i, k)) y
  tfae_finish

/-- **Ultra hypercyclicity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: three-way equivalence
between surjective ultra hypercyclicity along `(n k)`, `(S_w ^ n k) x → 0`, and weight-product
divergence with uniform positivity. -/
theorem lpUniBackwardShiftCLM_isUltraHypercyclicFor_tfae {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (n : ℕ → ℕ) (hn : StrictMono n)
    (hn_pos : ∀ k : ℕ, 0 < n k) :
    List.TFAE [
      Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) n,
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0),
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2)
    ] := by
  let B := lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  tfae_have 1 → 2 := by
    rintro ⟨hsurj, hUH⟩
    have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
      (surjective_lpUniBackwardShiftCLM_iff (𝕜 := 𝕜) p w hw_pos hw_bdd).mp hsurj
    refine ⟨hw_lb, fun x hx ↦ ?_⟩
    obtain ⟨u, hu_ker, hlim⟩ := (Dynamics.isUltraHypercyclicFor_iff_exists_ker_tendsto
      (rightInverse_lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd hw_lb) n).mp hUH x hx 0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hlim))
    rw [← Dynamics.clm_pow_apply_eq_iterate]
    exact norm_lpUniForwardShiftCLM_pow_le_add_ker p w hw_pos hw_bdd hw_lb (n k) x (hu_ker k)
  tfae_have 2 → 1 := by
    rintro ⟨hw_lb, h0⟩
    have hUH : Dynamics.IsUltraHypercyclicFor B n := by
      refine (Dynamics.isUltraHypercyclicFor_iff_exists_ker_tendsto
        (rightInverse_lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd hw_lb) n).mpr
        fun x hx y ↦ ?_
      let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun k ↦ ∑ j ∈ Finset.range (n k), lp.single p j (y j)
      refine ⟨u, fun k ↦ (mem_ker_lpUniBackwardShiftCLM_pow_iff p w hw_pos hw_bdd (n k) (u k)).mpr
        fun j hj ↦ ?_, ?_⟩
      · rw [sum_lp_single_apply, ite_eq_right (not_lt.mpr hj)]
      · have hu_lim : Tendsto u atTop (𝓝 y) :=
          (lp.hasSum_single hp y).tendsto_sum_nat.comp hn.tendsto_atTop
        have hsum := (h0 x hx).add hu_lim
        rw [zero_add] at hsum
        exact hsum.congr fun k ↦ by rw [← Dynamics.clm_pow_apply_eq_iterate]
    exact ⟨hUH.surjective (Eventually.of_forall hn_pos).frequently, hUH⟩
  tfae_have 2 → 3 := by
    rintro ⟨hw_lb, h0⟩
    have hlim : Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop := by
      have h_e0 := tendsto_zero_iff_norm_tendsto_zero.mp
        (h0 (lp.single p 0 (1 : 𝕜)) (fun h ↦ by
          have := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ f 0) h; simp at this))
      simp only [norm_lpUniForwardShiftCLM_pow_single, zero_add] at h_e0
      exact (tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
        blockProd_pos_of_one_le hw_pos le_rfl (n k)).mp h_e0
    refine ⟨hw_lb, hlim, ?_⟩
    by_contra hnot
    obtain ⟨i, k, hi_mono, hk_mono, hi_pos, hlt⟩ :=
      exists_subseq_blockProd_lt hw_pos hw_bdd hw_lb hlim hnot
    let xFun : ℕ → 𝕜 := fun m ↦ (sparseBlockFun w n i k m : 𝕜)
    have hmem1 : Memℓp xFun 1 := by
      refine memℓp_gen ((summable_sparseBlockFun hw_pos hi_mono hi_pos hlt).congr fun m ↦ ?_)
      simp only [xFun, ENNReal.toReal_one, Real.rpow_one, RCLike.norm_ofReal,
        abs_of_nonneg (sparseBlockFun_nonneg hw_pos n i k hi_pos m)]
    let x : lp (fun _ : ℕ ↦ 𝕜) p := ⟨xFun, hmem1.of_exponent_ge (Fact.out : 1 ≤ p)⟩
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have hc : x (i 0 - 1) = 0 := by rw [hx0]; rfl
      have hpos : 0 < sparseBlockFun w n i k (i 0 - 1) := by
        rw [sparseBlockFun_apply_eq w n i k hi_mono hi_pos 0]
        exact blockProd_pos_of_one_le hw_pos (hi_pos 0) _
      change xFun (i 0 - 1) = 0 at hc
      simp only [xFun, RCLike.ofReal_eq_zero] at hc; linarith
    have hnorm : ∀ l : ℕ, 1 ≤ ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n (k l)) x‖ := fun l ↦
      (by
        rw [lpUniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_left _ _)),
          Nat.add_sub_cancel, Nat.sub_add_cancel (hi_pos l),
          show x (i l - 1) = xFun (i l - 1) from rfl]
        dsimp only [xFun]
        rw [sparseBlockFun_apply_eq w n i k hi_mono hi_pos l,
          inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr
            (blockProd_pos_of_one_le hw_pos (hi_pos l) _).ne'), norm_one] :
        (1 : ℝ) ≤ ‖((lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n (k l)) x)
          (i l - 1 + n (k l))‖).trans (lp.norm_apply_le_norm hp0 _ _)
    have hlim_x := (tendsto_zero_iff_norm_tendsto_zero.mp (h0 x hx_ne)).comp hk_mono.tendsto_atTop
    obtain ⟨l, hl1, hl2⟩ :=
      ((Eventually.of_forall hnorm).and (hlim_x.eventually (gt_mem_nhds one_pos))).exists
    exact hl1.not_gt hl2
  tfae_have 3 → 2 := by
    rintro ⟨hw_lb, hlim, hinf⟩
    refine ⟨hw_lb, fun x _ ↦ ?_⟩
    have hall :=
      (tendsto_lpUniForwardShiftCLM_pow_single_iff_forall (𝕜 := 𝕜) p w hw_bdd hw_lb n).mpr
        ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [norm_lpUniForwardShiftCLM_pow_single, zero_add] using
            (tendsto_inv_atTop_nhds_zero_iff_of_pos fun k ↦
              blockProd_pos_of_one_le hw_pos le_rfl (n k)).mpr hlim)⟩
    have hsum_x : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, x i • lp.single p i (1 : 𝕜))
        atTop (𝓝 x) :=
      ((lp.hasSum_single hp x).tendsto_sum_nat).congr fun N ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
    exact tendsto_clm_apply_zero_of_approx hsum_x hall hinf
      fun k y ↦ norm_lpUniForwardShiftCLM_pow_apply_le p w hw_lb (n k) hinf
        (fun i ↦ iInf_le_of_pos_iInf hinf (i, k)) y
  tfae_finish

/-- Characterization of `IsUltraHypercyclicFor B_w n` on `C₀(ℕ, 𝕜)`. -/
theorem isUltraHypercyclicFor_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (n : ℕ → ℕ) (hn : StrictMono n) (hn_pos : ∀ k : ℕ, 0 < n k) :
    Dynamics.IsUltraHypercyclicFor (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) n ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) := by
  have htfae := (c0UniBackwardShiftCLM_isUltraHypercyclicFor_tfae (𝕜 := 𝕜) w hw_pos hw_bdd n
    hn hn_pos).out 1 3
  exact ⟨fun h ↦ htfae.mp ⟨h.surjective (Eventually.of_forall hn_pos).frequently, h⟩,
    fun h ↦ (htfae.mpr h).2⟩

/-- Characterization of `IsUltraHypercyclicFor B_w n` on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem isUltraHypercyclicFor_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (n : ℕ → ℕ) (hn : StrictMono n)
    (hn_pos : ∀ k : ℕ, 0 < n k) :
    Dynamics.IsUltraHypercyclicFor (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) n ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) := by
  have htfae := (lpUniBackwardShiftCLM_isUltraHypercyclicFor_tfae (𝕜 := 𝕜) p hp w hw_pos hw_bdd n
    hn hn_pos).out 1 3
  exact ⟨fun h ↦ htfae.mp ⟨h.surjective (Eventually.of_forall hn_pos).frequently, h⟩,
    fun h ↦ (htfae.mpr h).2⟩

/-- **Ultra hypercyclicity characterization on `C₀(ℕ, 𝕜)`**: `B_w` is ultra hypercyclic iff
`0 < ⨅ m, w (m + 1)` and there exists a strictly increasing positive sequence `(n k)` with
`blockProd w 1 (n k) → ∞` and `0 < ⨅ q, blockProd w (q.1 + 1) (n q.2)`. -/
theorem isUltraHypercyclic_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsUltraHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
          0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) := by
  rw [Dynamics.isUltraHypercyclic_iff]
  exact ⟨fun ⟨n, hn, hn_pos, hUH⟩ ↦
      let ⟨hlb, hlim, hinf⟩ :=
        (isUltraHypercyclicFor_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd n hn hn_pos).mp hUH
      ⟨hlb, n, hn, hn_pos, hlim, hinf⟩,
    fun ⟨hlb, n, hn, hn_pos, hlim, hinf⟩ ↦ ⟨n, hn, hn_pos,
      (isUltraHypercyclicFor_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd n hn hn_pos).mpr
        ⟨hlb, hlim, hinf⟩⟩⟩

/-- **Ultra hypercyclicity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**. -/
theorem isUltraHypercyclic_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsUltraHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
          0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) := by
  rw [Dynamics.isUltraHypercyclic_iff]
  exact ⟨fun ⟨n, hn, hn_pos, hUH⟩ ↦
      let ⟨hlb, hlim, hinf⟩ :=
        (isUltraHypercyclicFor_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd n hn hn_pos).mp hUH
      ⟨hlb, n, hn, hn_pos, hlim, hinf⟩,
    fun ⟨hlb, n, hn, hn_pos, hlim, hinf⟩ ↦ ⟨n, hn, hn_pos,
      (isUltraHypercyclicFor_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd n hn hn_pos).mpr
        ⟨hlb, hlim, hinf⟩⟩⟩

end UltraHypercyclicity

/-! ### Section 4: Hypermixing Characterization and Mixing Necessary Condition -/

section HypermixingAndMixing

private theorem hypermixing_weight_cond_iff (w : ℕ → ℝ) :
    ((0 < ⨅ m : ℕ, w (m + 1)) ∧
      Tendsto (fun k : ℕ ↦ blockProd w 1 (k + 1)) atTop atTop ∧
      0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)) ↔
    ((¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
      0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)) := by
  refine ⟨fun ⟨_, hlim, hinf⟩ ↦ ⟨fun ⟨B, hB⟩ ↦ ?_, hinf⟩, fun ⟨hnbdd, hinf⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (tendsto_atTop.mp hlim (B + 1)).exists
    have hle := hB ⟨k, rfl⟩; linarith
  · let r : ℝ := ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)
    have hlb : 0 < ⨅ m : ℕ, w (m + 1) := hinf.trans_le (le_ciInf fun m ↦ by
      simpa only [zero_add, blockProd_one] using iInf_le_of_pos_iInf hinf (m, 0))
    refine ⟨hlb, tendsto_atTop.mpr fun M ↦ ?_, hinf⟩
    let c : ℝ := min r 1
    have hc : 0 < c := lt_min hinf one_pos
    have hc_le : ∀ i m : ℕ, c ≤ blockProd w (i + 1) m := fun i m ↦ by
      cases m with
      | zero => simp [c]
      | succ t => exact (min_le_left _ _).trans (iInf_le_of_pos_iInf hinf (i, t))
    have hnot : ¬ (∀ n : ℕ, blockProd w 1 (n + 1) ≤ (max M 0) / c) := fun h ↦
      hnbdd ⟨(max M 0) / c, Set.forall_mem_range.mpr h⟩
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rw [show k + 1 = (N + 1) + (k - N) by omega, blockProd_add]
    calc M ≤ max M 0 := le_max_left _ _
      _ = ((max M 0) / c) * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ blockProd w 1 (N + 1) * blockProd w (1 + (N + 1)) (k - N) :=
          mul_le_mul hN.le (by simpa only [add_comm 1] using hc_le (N + 1) (k - N)) hc.le
            ((div_nonneg (le_max_right _ _) hc.le).trans hN.le)

/-- **Hypermixing characterization on `C₀(ℕ, 𝕜)`**: three-way equivalence between hypermixing,
right-inverse convergence `(S_w ^ k) x → 0`, and unboundedness of `blockProd w 1 (n + 1)` with
`0 < ⨅ q, blockProd w (q.1 + 1) (q.2 + 1)`. -/
theorem c0UniBackwardShiftCLM_isHypermixing_tfae {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    List.TFAE [
      Dynamics.IsHypermixing (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd),
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ k) x) atTop (𝓝 0),
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)
    ] := by
  have ht := c0UniBackwardShiftCLM_isUltraHypercyclicFor_tfae (𝕜 := 𝕜) w hw_pos hw_bdd
    (fun k ↦ k + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) Nat.succ_pos
  have h12 : Dynamics.IsHypermixing (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd)
          (fun k ↦ k + 1) :=
    Dynamics.isHypermixing_iff.trans
      ⟨fun h ↦ ⟨h.surjective (Eventually.of_forall Nat.succ_pos).frequently, h⟩, fun h ↦ h.2⟩
  have h22 : (∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
        Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ k) x) atTop (𝓝 0)) ↔
      (∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
        Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ (k + 1)) x) atTop (𝓝 0)) :=
    exists_congr fun hw_lb ↦ forall₂_congr fun x _ ↦ (tendsto_add_atTop_iff_nat 1).symm
  tfae_have 1 ↔ 2 := h12.trans ((ht.out 1 2).trans h22.symm)
  tfae_have 2 ↔ 3 := h22.trans ((ht.out 2 3).trans (hypermixing_weight_cond_iff w))
  tfae_finish

/-- **Hypermixing characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**. -/
theorem lpUniBackwardShiftCLM_isHypermixing_tfae {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    List.TFAE [
      Dynamics.IsHypermixing (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd),
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ k) x) atTop (𝓝 0),
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)
    ] := by
  have ht := lpUniBackwardShiftCLM_isUltraHypercyclicFor_tfae (𝕜 := 𝕜) p hp w hw_pos hw_bdd
    (fun k ↦ k + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) Nat.succ_pos
  have h12 : Dynamics.IsHypermixing (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd)
          (fun k ↦ k + 1) :=
    Dynamics.isHypermixing_iff.trans
      ⟨fun h ↦ ⟨h.surjective (Eventually.of_forall Nat.succ_pos).frequently, h⟩, fun h ↦ h.2⟩
  have h22 : (∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
        Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ k) x) atTop (𝓝 0)) ↔
      (∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
        Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ (k + 1)) x) atTop (𝓝 0)) :=
    exists_congr fun hw_lb ↦ forall₂_congr fun x _ ↦ (tendsto_add_atTop_iff_nat 1).symm
  tfae_have 1 ↔ 2 := h12.trans ((ht.out 1 2).trans h22.symm)
  tfae_have 2 ↔ 3 := h22.trans ((ht.out 2 3).trans (hypermixing_weight_cond_iff w))
  tfae_finish

/-- Characterization of `IsHypermixing B_w` on `C₀(ℕ, 𝕜)`. -/
theorem isHypermixing_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsHypermixing (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1) :=
  (c0UniBackwardShiftCLM_isHypermixing_tfae w hw_pos hw_bdd).out 1 3

/-- Characterization of `IsHypermixing B_w` on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem isHypermixing_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsHypermixing (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1) :=
  (lpUniBackwardShiftCLM_isHypermixing_tfae p hp w hw_pos hw_bdd).out 1 3

private theorem le_blockProd_of_mixing_coord {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) {n : ℕ} {M : ℝ} (z : 𝕜) (hz : ‖z‖ < (2 * max M 1)⁻¹)
    (hy : ‖(blockProd w 1 n : 𝕜) * z - 1‖ < 1 / 2) : M ≤ blockProd w 1 n := by
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hP_pos : 0 < blockProd w 1 n := blockProd_pos_of_one_le hw_pos le_rfl n
  have hhalf : 1 / 2 < ‖(blockProd w 1 n : 𝕜) * z‖ := half_lt_norm_of_norm_sub_one_lt_half hy
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hP_pos] at hhalf
  have hlt : 1 / 2 < blockProd w 1 n * (2 * R)⁻¹ :=
    hhalf.trans (mul_lt_mul_of_pos_left hz hP_pos)
  rw [lt_mul_inv_iff₀ (by positivity)] at hlt
  exact (le_max_left M 1).trans (by linarith : R < blockProd w 1 n).le

/-- **Topological mixing necessary condition on `C₀(ℕ, 𝕜)`**: if `B_w` is topologically mixing,
then `blockProd w 1 n → ∞` as `n → ∞`. -/
theorem tendsto_blockProd_of_isTopologicallyMixing_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hmix : Dynamics.IsTopologicallyMixing ⇑(c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd)) :
    Tendsto (fun n : ℕ ↦ blockProd w 1 n) atTop atTop := by
  let B := c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd
  refine tendsto_atTop.mpr fun M ↦ ?_
  have hR_pos : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  let ε : ℝ := (2 * max M 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  let U : Set C₀(ℕ, 𝕜) := Metric.ball 0 ε
  let V : Set C₀(ℕ, 𝕜) := {y : C₀(ℕ, 𝕜) | ‖y 0 - (1 : 𝕜)‖ < 1 / 2}
  have heval : Continuous (fun y : C₀(ℕ, 𝕜) ↦ y 0) := by
    simpa only [seqCoord_c0_nat_apply] using
      (show Continuous (fun y : C₀(ℕ, 𝕜) ↦ seqCoord 𝕜 ℕ 0 y) from
        (seqCoord 𝕜 ℕ (E := C₀(ℕ, 𝕜)) 0).continuous)
  have hV_open : IsOpen V := isOpen_lt (heval.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := (Dynamics.isTopologicallyMixing_clm_iff B).mp hmix U V Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hε_pos⟩ hV_open
    ⟨ZeroAtInftyContinuousMap.single 0 (1 : 𝕜), by simp [V]⟩
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN n hn
  have hxn : ‖x n‖ < ε :=
    (ZeroAtInftyContinuousMap.norm_coe_le_norm x n).trans_lt (mem_ball_zero_iff.mp hxU)
  have hcoord : ((B ^ n) x) 0 = (blockProd w 1 n : 𝕜) * x n := by
    simpa only [zero_add] using c0UniBackwardShiftCLM_pow_apply w hw_pos hw_bdd n x 0
  exact le_blockProd_of_mixing_coord hw_pos (x n) hxn (hcoord ▸ hxV)

/-- **Topological mixing necessary condition on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`)**: if `B_w` is
topologically mixing, then `blockProd w 1 n → ∞` as `n → ∞`. -/
theorem tendsto_blockProd_of_isTopologicallyMixing_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hmix : Dynamics.IsTopologicallyMixing ⇑(lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd)) :
    Tendsto (fun n : ℕ ↦ blockProd w 1 n) atTop atTop := by
  let B := lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine tendsto_atTop.mpr fun M ↦ ?_
  have hR_pos : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  let ε : ℝ := (2 * max M 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  let U : Set (lp (fun _ : ℕ ↦ 𝕜) p) := Metric.ball 0 ε
  let V : Set (lp (fun _ : ℕ ↦ 𝕜) p) := {y : lp (fun _ : ℕ ↦ 𝕜) p | ‖y 0 - (1 : 𝕜)‖ < 1 / 2}
  have heval : Continuous (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) := by
    simpa only [seqCoord_lp_nat_apply] using
      (show Continuous (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ seqCoord 𝕜 ℕ 0 y) from
        (seqCoord 𝕜 ℕ (E := lp (fun _ : ℕ ↦ 𝕜) p) 0).continuous)
  have hV_open : IsOpen V := isOpen_lt (heval.sub continuous_const).norm continuous_const
  obtain ⟨N, hN⟩ := (Dynamics.isTopologicallyMixing_clm_iff B).mp hmix U V Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hε_pos⟩ hV_open ⟨lp.single p 0 (1 : 𝕜), by simp [V]⟩
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN n hn
  have hxn : ‖x n‖ < ε := (lp.norm_apply_le_norm hp0 x n).trans_lt (mem_ball_zero_iff.mp hxU)
  have hcoord : ((B ^ n) x) 0 = (blockProd w 1 n : 𝕜) * x n := by
    simpa only [zero_add] using lpUniBackwardShiftCLM_pow_apply p w hw_pos hw_bdd n x 0
  exact le_blockProd_of_mixing_coord hw_pos (x n) hxn (hcoord ▸ hxV)

end HypermixingAndMixing

end SequenceSpace
