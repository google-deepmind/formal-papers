/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.UnilateralShift.UltraHypercyclicity

/-!
# Strong Hypercyclicity of Unilateral Weighted Shifts

Strong hypercyclicity characterizations, necessary and sufficient weight conditions, and positive/
negative dynamical witnesses for unilateral weighted backward shifts `B_w` on `C₀(ℕ, 𝕜)` and
`ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`).

## Main declarations

* `SequenceSpace.isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj`,
  `SequenceSpace.isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj`,
  `SequenceSpace.isStronglyHypercyclic_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.isStronglyHypercyclic_lpUniBackwardShiftCLM_iff`: strong hypercyclicity
  characterizations.
* `SequenceSpace.not_summable_iInf_blockProd_of_isStronglyHypercyclic_lp`,
  `SequenceSpace.pos_limsup_iInf_blockProd_of_isStronglyHypercyclic_c0`,
  `SequenceSpace.not_summable_blockProd_seq_of_isStronglyHypercyclic_lp`,
  `SequenceSpace.not_tendsto_zero_blockProd_seq_of_isStronglyHypercyclic_c0`,
  `SequenceSpace.isStronglyHypercyclic_c0UniBackwardShiftCLM_of_forall_lt`,
  `SequenceSpace.isStronglyHypercyclic_lpUniBackwardShiftCLM_of_forall_lt`: necessary and
  sufficient weight conditions for strong hypercyclicity.
* `SequenceSpace.const_two_uniBackwardShift_hypermixing`,
  `SequenceSpace.const_one_uniBackwardShift_not_stronglyHypercyclic`: positive (`w ≡ 2`) and
  negative (`w ≡ 1`) dynamical witnesses.

## References

* Martin Liu, David Walmsley, James Xue, *Ultra hypercyclicity and its connections to mixing
  properties*, arXiv:2312.02899 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Strong Hypercyclicity Characterization -/

section StrongHypercyclicity

private theorem exists_strictMono_pow_tendsto_zero_of_isStronglyHypercyclic {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {B S : E →L[𝕜] E}
    (hinv : ∀ m : ℕ, ∀ x : E, (B ^ m) ((S ^ m) x) = x)
    (hker : ∀ m : ℕ, ∀ x : E, ∀ u ∈ LinearMap.ker ((B ^ m).toLinearMap),
      ‖(S ^ m) x‖ ≤ ‖(S ^ m) x + u‖)
    (hSH : Dynamics.IsStronglyHypercyclic B) {x : E} (hx : x ≠ 0) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
      Tendsto (fun k : ℕ ↦ (S ^ n k) x) atTop (𝓝 0) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hstep : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ, N < m ∧ ‖(S ^ m) x‖ < ε := by
    intro N ε hε
    let C : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ‖B ^ j‖
    have hC_pos : 0 < C := by positivity
    let η : ℝ := min ε (‖x‖ / C)
    have hη_pos : 0 < η := lt_min hε (div_pos hx_pos hC_pos)
    obtain ⟨m, v, hv_mem, hv_eq⟩ :=
      hSH (Metric.ball 0 η) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hη_pos⟩ x hx
    have hv_norm : ‖v‖ < η := mem_ball_zero_iff.mp hv_mem
    have hm_gt : N < m := by
      by_contra hle
      have hm_mem : m ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))
      have hBm_le : ‖B ^ m‖ ≤ C :=
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (B ^ j)) hm_mem).trans (by linarith)
      have hbad : ‖x‖ < ‖x‖ := calc
        ‖x‖ = ‖(B ^ m) v‖ := by rw [hv_eq]
        _ ≤ ‖B ^ m‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hBm_le (norm_nonneg v)
        _ < C * η := mul_lt_mul_of_pos_left hv_norm hC_pos
        _ ≤ C * (‖x‖ / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ‖x‖ := mul_div_cancel₀ _ hC_pos.ne'
      exact lt_irrefl _ hbad
    have hu_ker : v - (S ^ m) x ∈ LinearMap.ker ((B ^ m).toLinearMap) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hv_eq, hinv m x, sub_self]
    have hSm_lt : ‖(S ^ m) x‖ < ε := by
      have h1 := hker m x (v - (S ^ m) x) hu_ker
      rw [add_sub_cancel] at h1
      exact h1.trans_lt (hv_norm.trans_le (min_le_left _ _))
    exact ⟨m, hm_gt, hSm_lt⟩
  let seq : ℕ → ℕ := Nat.rec (hstep 0 1 one_pos).choose fun k prev ↦
    (hstep prev (1 / ((k : ℝ) + 2)) (by positivity)).choose
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 1 one_pos).choose_spec.1
    | succ k =>
      exact Nat.zero_lt_of_lt
        (hstep (seq k) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦
    (hstep (seq k) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.1
  have hseq_bd : ∀ k : ℕ, ‖(S ^ seq k) x‖ ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => dsimp only [seq]; simpa using (hstep 0 1 one_pos).choose_spec.2.le
    | succ k =>
      dsimp only [seq]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (hstep (seq k) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.2.le
  refine ⟨seq, hseq_mono, hseq_pos, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hseq_bd tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Strong hypercyclicity characterization on `C₀(ℕ, 𝕜)` (surjective case)**: `B_w` is
strongly hypercyclic iff every nonzero `x` admits `(n k)` strictly increasing positive with
`(S_w ^ n k) x → 0`. -/
theorem isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj {𝕜 : Type*} [RCLike 𝕜]
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      ∀ x : C₀(ℕ, 𝕜), x ≠ 0 → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0) := by
  let B := c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd
  let S := c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb
  refine ⟨fun hSH x hx ↦ exists_strictMono_pow_tendsto_zero_of_isStronglyHypercyclic
    (B := B) (S := S)
    (c0UniBackwardShiftCLM_pow_c0UniForwardShiftCLM_pow w hw_pos hw_bdd hw_lb)
    (fun m z _ hu ↦ norm_c0UniForwardShiftCLM_pow_le_add_ker w hw_pos hw_bdd hw_lb m z hu)
    hSH hx, fun h ↦ Dynamics.isStronglyHypercyclic_iff.mpr fun U hU ⟨y, hyU⟩ x hx ↦ ?_⟩
  obtain ⟨n, hn, _, hlim⟩ := h x hx
  let u : ℕ → C₀(ℕ, 𝕜) := fun k ↦ ZeroAtInftyContinuousMap.indicatorCLM 𝕜 {j : ℕ | j < n k} y
  have hu_lim : Tendsto u atTop (𝓝 y) := ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜
    (fun j ↦ hn.tendsto_atTop.eventually_gt_atTop j) y
  have hsum : Tendsto (fun k ↦ (S ^ n k) x + u k) atTop (𝓝 y) := by
    simpa only [zero_add] using hlim.add hu_lim
  obtain ⟨k, hkU⟩ := (hsum.eventually (hU.mem_nhds hyU)).exists
  refine ⟨n k, (S ^ n k) x + u k, hkU, ?_⟩
  have hker : (B ^ n k) (u k) = 0 := LinearMap.mem_ker.mp
    ((mem_ker_c0UniBackwardShiftCLM_pow_iff w hw_pos hw_bdd (n k) (u k)).mpr fun j hj ↦ by
      simp [u, Set.mem_ofPred_eq, not_lt.mpr hj])
  rw [map_add, hker, add_zero, c0UniBackwardShiftCLM_pow_c0UniForwardShiftCLM_pow]

/-- **Strong hypercyclicity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`, surjective case)**. -/
theorem isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0) := by
  let B := lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd
  let S := lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb
  refine ⟨fun hSH x hx ↦ exists_strictMono_pow_tendsto_zero_of_isStronglyHypercyclic
    (B := B) (S := S)
    (lpUniBackwardShiftCLM_pow_lpUniForwardShiftCLM_pow p w hw_pos hw_bdd hw_lb)
    (fun m z _ hu ↦ norm_lpUniForwardShiftCLM_pow_le_add_ker p w hw_pos hw_bdd hw_lb m z hu)
    hSH hx, fun h ↦ Dynamics.isStronglyHypercyclic_iff.mpr fun U hU ⟨y, hyU⟩ x hx ↦ ?_⟩
  obtain ⟨n, hn, _, hlim⟩ := h x hx
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun k ↦ ∑ j ∈ Finset.range (n k), lp.single p j (y j)
  have hu_lim : Tendsto u atTop (𝓝 y) :=
    (lp.hasSum_single hp y).tendsto_sum_nat.comp hn.tendsto_atTop
  have hsum : Tendsto (fun k ↦ (S ^ n k) x + u k) atTop (𝓝 y) := by
    simpa only [zero_add] using hlim.add hu_lim
  obtain ⟨k, hkU⟩ := (hsum.eventually (hU.mem_nhds hyU)).exists
  refine ⟨n k, (S ^ n k) x + u k, hkU, ?_⟩
  have hker : (B ^ n k) (u k) = 0 := LinearMap.mem_ker.mp
    ((mem_ker_lpUniBackwardShiftCLM_pow_iff p w hw_pos hw_bdd (n k) (u k)).mpr fun j hj ↦ by
      rw [sum_lp_single_apply, ite_eq_right (not_lt.mpr hj)])
  rw [map_add, hker, add_zero, lpUniBackwardShiftCLM_pow_lpUniForwardShiftCLM_pow]

/-- Unconditional strong hypercyclicity characterization on `C₀(ℕ, 𝕜)`. -/
theorem isStronglyHypercyclic_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0) := by
  refine ⟨fun hSH ↦ ?_, fun ⟨hw_lb, h⟩ ↦
    (isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj w hw_pos hw_bdd hw_lb).mpr h⟩
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
    (surjective_c0UniBackwardShiftCLM_iff (𝕜 := 𝕜) w hw_pos hw_bdd).mp hSH.surjective
  exact ⟨hw_lb, (isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj w hw_pos hw_bdd hw_lb).mp
    hSH⟩

/-- Unconditional strong hypercyclicity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem isStronglyHypercyclic_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0) := by
  refine ⟨fun hSH ↦ ?_, fun ⟨hw_lb, h⟩ ↦
    (isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj p hp w hw_pos hw_bdd hw_lb).mpr h⟩
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
    (surjective_lpUniBackwardShiftCLM_iff (𝕜 := 𝕜) p w hw_pos hw_bdd).mp hSH.surjective
  exact ⟨hw_lb, (isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj p hp w hw_pos hw_bdd
    hw_lb).mp hSH⟩

end StrongHypercyclicity

/-! ### Section 2: Weight Conditions for Strong Hypercyclicity -/

section StrongConditions

/-- **Necessary weight condition on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: if `B_w` is strongly
hypercyclic, then `∑ n, (⨅ i, blockProd w (i + 1) (n + 1)) ^ p.toReal` diverges. -/
theorem not_summable_iInf_blockProd_of_isStronglyHypercyclic_lp {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd)) :
    ¬ Summable (fun n : ℕ ↦ (⨅ i : ℕ, blockProd w (i + 1) (n + 1)) ^ p.toReal) := by
  intro hsum
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
    (surjective_lpUniBackwardShiftCLM_iff (𝕜 := 𝕜) p w hw_pos hw_bdd).mp hSH.surjective
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm_pos : ∀ n : ℕ, 0 < ⨅ i : ℕ, blockProd w (i + 1) (n + 1) := iInf_blockProd_pos hw_lb
  have hi_ex : ∀ n : ℕ, ∃ i : ℕ,
      blockProd w (i + 1) (n + 1) < 2 * ⨅ j : ℕ, blockProd w (j + 1) (n + 1) :=
    fun n ↦ exists_lt_of_ciInf_lt (lt_two_mul_self (hm_pos n))
  choose i hi using hi_ex
  let a : ℕ → ℝ := fun n ↦ blockProd w (i n + 1) (n + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ blockProd_pos_of_one_le hw_pos (Nat.succ_pos _) _
  have ha_sum : Summable (fun n : ℕ ↦ a n ^ p.toReal) := by
    refine ((hsum.mul_left ((2 : ℝ) ^ p.toReal)).of_nonneg_of_le
      (fun n ↦ Real.rpow_nonneg (ha_pos n).le _) fun n ↦ ?_)
    rw [← Real.mul_rpow (by positivity) (hm_pos n).le]
    exact Real.rpow_le_rpow (ha_pos n).le (hi n).le hp_pos.le
  let S : ℕ → ℝ := fun m ↦ ∑' n : ℕ, if i n = m then a n ^ p.toReal else 0
  have hS_term_sum : ∀ m : ℕ, Summable (fun n : ℕ ↦ if i n = m then a n ^ p.toReal else 0) :=
    fun m ↦ ha_sum.of_nonneg_of_le
      (fun n ↦ by split_ifs <;> [exact Real.rpow_nonneg (ha_pos n).le _; exact le_rfl])
      fun n ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (ha_pos n).le _]
  have hS_nonneg : ∀ m : ℕ, 0 ≤ S m := fun m ↦
    tsum_nonneg fun n ↦ by split_ifs <;> [exact Real.rpow_nonneg (ha_pos n).le _; exact le_rfl]
  have hS_sum : Summable S := by
    refine summable_of_sum_le hS_nonneg (c := ∑' n : ℕ, a n ^ p.toReal) fun s ↦ ?_
    have hts : ∑ m ∈ s, S m = ∑' n : ℕ, ∑ m ∈ s, (if i n = m then a n ^ p.toReal else 0) :=
      (Summable.tsum_finsetSum fun m _ ↦ hS_term_sum m).symm
    rw [hts]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (summable_sum fun m _ ↦ hS_term_sum m) ha_sum
    by_cases hn : i n ∈ s
    · rw [Finset.sum_ite_eq, ite_eq_left hn]
    · rw [Finset.sum_ite_eq, ite_eq_right hn]; exact Real.rpow_nonneg (ha_pos n).le _
  let xFun : ℕ → 𝕜 := fun m ↦ ((S m ^ (1 / p.toReal) : ℝ) : 𝕜)
  have hmem : Memℓp xFun p := by
    refine memℓp_gen (hS_sum.congr fun m ↦ ?_)
    dsimp only [xFun]
    rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hS_nonneg m) _),
      ← Real.rpow_mul (hS_nonneg m), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  let x : lp (fun _ : ℕ ↦ 𝕜) p := ⟨xFun, hmem⟩
  have hS_ge : ∀ n : ℕ, a n ^ p.toReal ≤ S (i n) := fun n ↦ by
    have hle := (hS_term_sum (i n)).le_tsum n fun r _ ↦ by
      split_ifs <;> [exact Real.rpow_nonneg (ha_pos r).le _; exact le_rfl]
    simpa only [↓reduceIte] using hle
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hc : x (i 0) = 0 := by rw [hx0]; rfl
    have hpos : 0 < S (i 0) := (Real.rpow_pos_of_pos (ha_pos 0) _).trans_le (hS_ge 0)
    have hrpos : 0 < S (i 0) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hpos _
    change xFun (i 0) = 0 at hc
    simp only [xFun, RCLike.ofReal_eq_zero] at hc
    linarith
  have hnorm : ∀ n : ℕ, 1 ≤ ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ (n + 1)) x‖ := fun n ↦ by
    let idx : ℕ := i n + (n + 1)
    have hcoord : ((lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ (n + 1)) x) idx =
        ((a n : ℝ) : 𝕜)⁻¹ * x (i n) := by
      rw [lpUniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_left _ _)),
        Nat.add_sub_cancel]
    have ha_le_pow : a n ≤ S (i n) ^ (1 / p.toReal) := by
      calc a n = (a n ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (ha_pos n).le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ S (i n) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (ha_pos n).le _) (hS_ge n) (by positivity)
    have h1 : 1 ≤ ‖((lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ (n + 1)) x) idx‖ := by
      rw [hcoord, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (ha_pos n),
        show x (i n) = xFun (i n) from rfl]
      simp only [xFun, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (hS_nonneg (i n)) _)]
      exact (one_le_inv_mul₀ (ha_pos n)).mpr ha_le_pow
    exact h1.trans (lp.norm_apply_le_norm hp0 _ idx)
  obtain ⟨k, _, hk_pos, hlim⟩ := (isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj p hp w
    hw_pos hw_bdd hw_lb).mp hSH x hx_ne
  have hlim_norm := tendsto_zero_iff_norm_tendsto_zero.mp hlim
  have hge1 : ∀ r : ℕ, 1 ≤ ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ k r) x‖ := fun r ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hk_pos r).ne'
    simpa only [hm] using hnorm m
  obtain ⟨r, hr1, hr2⟩ :=
    ((Eventually.of_forall hge1).and (hlim_norm.eventually (gt_mem_nhds one_pos))).exists
  exact hr1.not_gt hr2

/-- **Necessary weight condition on `C₀(ℕ, 𝕜)`**: if `B_w` is strongly hypercyclic, then
`0 < Filter.limsup (fun n ↦ (⨅ i, blockProd w (i + 1) (n + 1) : EReal)) atTop`. -/
theorem pos_limsup_iInf_blockProd_of_isStronglyHypercyclic_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd)) :
    0 < Filter.limsup (fun n : ℕ ↦ ((⨅ i : ℕ, blockProd w (i + 1) (n + 1) : ℝ) : EReal))
      Filter.atTop := by
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) :=
    (surjective_c0UniBackwardShiftCLM_iff (𝕜 := 𝕜) w hw_pos hw_bdd).mp hSH.surjective
  have hm_pos : ∀ n : ℕ, 0 < ⨅ i : ℕ, blockProd w (i + 1) (n + 1) := iInf_blockProd_pos hw_lb
  rw [pos_limsup_ereal_ofReal_iff_not_tendsto_zero fun n ↦ (hm_pos n).le]
  intro ht0
  have hi_ex : ∀ n : ℕ, ∃ i : ℕ,
      blockProd w (i + 1) (n + 1) < 2 * ⨅ j : ℕ, blockProd w (j + 1) (n + 1) :=
    fun n ↦ exists_lt_of_ciInf_lt (lt_two_mul_self (hm_pos n))
  choose i hi using hi_ex
  let a : ℕ → ℝ := fun n ↦ blockProd w (i n + 1) (n + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ blockProd_pos_of_one_le hw_pos (Nat.succ_pos _) _
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ha_pos n).le) (fun n ↦ (hi n).le) (by simpa using ht0.const_mul 2)
  have ha_bdd : BddAbove (Set.range a) := ha_lim.bddAbove_range
  let xReal : ℕ → ℝ := fun m ↦ ⨆ n : ℕ, if i n = m then a n else 0
  have hrow_bdd : ∀ m : ℕ, BddAbove (Set.range fun n : ℕ ↦ if i n = m then a n else 0) := by
    intro m
    obtain ⟨B, hB⟩ := ha_bdd
    refine ⟨max B 0, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    split_ifs
    · exact (hB ⟨n, rfl⟩).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hxReal_nonneg : ∀ m : ℕ, 0 ≤ xReal m := fun m ↦
    (by split_ifs <;> [exact (ha_pos 0).le; exact le_rfl] :
      0 ≤ if i 0 = m then a 0 else 0).trans (le_ciSup (hrow_bdd m) 0)
  have hxReal_lim : Tendsto xReal atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_lim (ε / 2) (half_pos hε)
    let M : ℕ := 1 + Finset.sup (Finset.range N) i
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hxReal_nonneg m)]
    have hle : xReal m ≤ ε / 2 := by
      refine ciSup_le fun n ↦ ?_
      by_cases hn : n < N
      · have hin : i n < m := by
          have hsup := Finset.le_sup (f := i) (Finset.mem_range.mpr hn)
          omega
        rw [ite_eq_right hin.ne]
        exact (half_pos hε).le
      · split_ifs
        · simpa only [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)] using
            (hN n (not_lt.mp hn)).le
        · exact (half_pos hε).le
    exact hle.trans_lt (half_lt_self hε)
  let xFun : ℕ → 𝕜 := fun m ↦ (xReal m : 𝕜)
  have hx_cof : Tendsto xFun cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simpa only [xFun, Function.comp_def, RCLike.ofReal_zero] using
      (RCLike.continuous_ofReal.tendsto 0).comp hxReal_lim
  let x : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete xFun hx_cof
  have ha_le : ∀ n : ℕ, a n ≤ xReal (i n) := fun n ↦ by
    have hle := le_ciSup (hrow_bdd (i n)) n
    simpa only [↓reduceIte] using hle
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hc : x (i 0) = 0 := by rw [hx0]; rfl
    have hpos : 0 < xReal (i 0) := (ha_pos 0).trans_le (ha_le 0)
    simp only [x, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, xFun, RCLike.ofReal_eq_zero] at hc
    linarith
  have hnorm_ge : ∀ n : ℕ, 1 ≤ ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ (n + 1)) x‖ := fun n ↦ by
    let idx : ℕ := i n + (n + 1)
    have hcoord : ((c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ (n + 1)) x) idx =
        ((a n : ℝ) : 𝕜)⁻¹ * x (i n) := by
      rw [c0UniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_left _ _)),
        Nat.add_sub_cancel]
    have h1 : 1 ≤ ‖((c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ (n + 1)) x) idx‖ := by
      rw [hcoord, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (ha_pos n)]
      simp only [x, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, xFun, RCLike.norm_ofReal,
        abs_of_nonneg (hxReal_nonneg (i n))]
      exact (one_le_inv_mul₀ (ha_pos n)).mpr (ha_le n)
    exact h1.trans (ZeroAtInftyContinuousMap.norm_coe_le_norm _ idx)
  obtain ⟨k, _, hk_pos, hlim⟩ :=
    (isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj w hw_pos hw_bdd hw_lb).mp hSH x hx_ne
  have hlim_norm := tendsto_zero_iff_norm_tendsto_zero.mp hlim
  have hge1 : ∀ r : ℕ, 1 ≤ ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ k r) x‖ := fun r ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hk_pos r).ne'
    simpa only [hm] using hnorm_ge m
  obtain ⟨r, hr1, hr2⟩ :=
    ((Eventually.of_forall hge1).and (hlim_norm.eventually (gt_mem_nhds one_pos))).exists
  exact hr1.not_gt hr2

/-- **Ansari's necessary condition on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: for any sequence `(i n)` with
`∀ n, 1 ≤ i n` (in particular any `StrictMono i`), `∑ n, blockProd w (i n) (n + 1) ^ p.toReal`
diverges when `B_w` is strongly hypercyclic. -/
theorem not_summable_blockProd_seq_of_isStronglyHypercyclic_lp {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Summable (fun n : ℕ ↦ blockProd w (i n) (n + 1) ^ p.toReal) := by
  intro hsum
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hbdd : ∀ n : ℕ, BddBelow (Set.range fun j : ℕ ↦ blockProd w (j + 1) (n + 1)) := fun n ↦
    ⟨0, Set.forall_mem_range.mpr fun j ↦ (blockProd_pos_of_one_le hw_pos (Nat.succ_pos j) _).le⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ ⨅ j : ℕ, blockProd w (j + 1) (n + 1) := fun n ↦
    le_ciInf fun j ↦ (blockProd_pos_of_one_le hw_pos (Nat.succ_pos j) _).le
  have hle : ∀ n : ℕ, (⨅ j : ℕ, blockProd w (j + 1) (n + 1)) ^ p.toReal ≤
      blockProd w (i n) (n + 1) ^ p.toReal := fun n ↦ by
    refine Real.rpow_le_rpow (hnonneg n) ?_ hp_pos.le
    simpa only [Nat.sub_add_cancel (hi_pos n)] using ciInf_le (hbdd n) (i n - 1)
  exact not_summable_iInf_blockProd_of_isStronglyHypercyclic_lp p hp w hw_pos hw_bdd hSH
    (hsum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (hnonneg n) _) hle)

/-- **Ansari's necessary condition on `C₀(ℕ, 𝕜)`**: for any sequence `(i n)` with `∀ n, 1 ≤ i n`
(in particular any `StrictMono i`), `blockProd w (i n) (n + 1)` does not tend to `0` when `B_w`
is strongly hypercyclic. -/
theorem not_tendsto_zero_blockProd_seq_of_isStronglyHypercyclic_c0 {𝕜 : Type*} [RCLike 𝕜]
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Tendsto (fun n : ℕ ↦ blockProd w (i n) (n + 1)) atTop (𝓝 0) := by
  intro ht0
  have hbdd : ∀ n : ℕ, BddBelow (Set.range fun j : ℕ ↦ blockProd w (j + 1) (n + 1)) := fun n ↦
    ⟨0, Set.forall_mem_range.mpr fun j ↦ (blockProd_pos_of_one_le hw_pos (Nat.succ_pos j) _).le⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ ⨅ j : ℕ, blockProd w (j + 1) (n + 1) := fun n ↦
    le_ciInf fun j ↦ (blockProd_pos_of_one_le hw_pos (Nat.succ_pos j) _).le
  have hle : ∀ n : ℕ, (⨅ j : ℕ, blockProd w (j + 1) (n + 1)) ≤ blockProd w (i n) (n + 1) :=
    fun n ↦ by
      simpa only [Nat.sub_add_cancel (hi_pos n)] using ciInf_le (hbdd n) (i n - 1)
  have hiInf_lim : Tendsto (fun n : ℕ ↦ ⨅ j : ℕ, blockProd w (j + 1) (n + 1)) atTop (𝓝 0) :=
    squeeze_zero hnonneg hle ht0
  exact (pos_limsup_ereal_ofReal_iff_not_tendsto_zero hnonneg).mp
    (pos_limsup_iInf_blockProd_of_isStronglyHypercyclic_c0 w hw_pos hw_bdd hSH) hiInf_lim

private theorem iInf_pos_of_forall_lt {w : ℕ → ℝ} (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n)) :
    0 < ⨅ m : ℕ, w (m + 1) := by
  have hmem : a / 2 ∈ Set.Ioo 0 a := ⟨half_pos ha, half_lt_self ha⟩
  obtain ⟨n, hn_pos, _, hn_lb⟩ := hcond (a / 2) hmem 1
  let μ : ℝ := ⨆ m : ℕ, w (m + 1)
  have hμ_pos : 0 < μ := (hw_pos 0).trans_le (le_ciSup hw_bdd 0)
  have hδ_pos : 0 < (a / 2) / μ ^ (n - 1) := div_pos (half_pos ha) (pow_pos hμ_pos _)
  refine hδ_pos.trans_le (le_ciInf fun m ↦ ?_)
  have hn_eq : n = 1 + (n - 1) := by omega
  have hlt := hn_lb (m + 1) (Nat.succ_pos m)
  rw [hn_eq, blockProd_add, blockProd_one] at hlt
  have hprod_le : blockProd w (m + 1 + 1) (n - 1) ≤ μ ^ (n - 1) :=
    blockProd_le_pow_iSup hw_pos hw_bdd (Nat.succ_pos _) (n - 1)
  have hmul : a / 2 < w (m + 1) * μ ^ (n - 1) :=
    hlt.trans_le (mul_le_mul_of_nonneg_left hprod_le (hw_pos m).le)
  exact ((div_lt_iff₀ (pow_pos hμ_pos _)).mpr hmul).le

private theorem exists_strictMono_tendsto_zero_of_forall_lt {w : ℕ → ℝ}
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf_pos : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε)
    (hf_tendsto : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n))
    {C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℝ} (hg0 : ∀ n : ℕ, 0 ≤ g n)
    (hg_bound : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, 0 < n →
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) →
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n) → g n ≤ C / f ε + ε) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧ Tendsto (fun k : ℕ ↦ g (n k)) atTop (𝓝 0) := by
  let μ : ℝ := ⨆ m : ℕ, w (m + 1)
  have hμ_pos : 0 < μ := (hw_pos 0).trans_le (le_ciSup hw_bdd 0)
  let M₁ : ℝ := max μ 1
  have hM₁_ge : 1 ≤ M₁ := le_max_right _ _
  have hstep : ∀ (prev k : ℕ), ∃ n : ℕ, prev < n ∧ 0 < n ∧
      g n ≤ C / ((k : ℝ) + 1) + a / ((k : ℝ) + 2) := by
    intro prev k
    let T : ℝ := max ((k : ℝ) + 1) (M₁ ^ prev)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → T < f t := by
      have hev := hf_tendsto.eventually_gt_atTop T
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      refine ⟨δ, hδ_pos, fun t ht0 htδ ↦ hδ (y := t) ?_ ht0⟩
      rwa [Real.dist_eq, sub_zero, abs_of_pos ht0]
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
    let ε : ℝ := min (a / ((k : ℝ) + 2)) (δ / 2)
    have hε_pos : 0 < ε := lt_min (div_pos ha (by positivity)) (half_pos hδ_pos)
    have hε_lt_a : ε < a := (min_le_left _ _).trans_lt (div_lt_self ha (by linarith))
    have hε_mem : ε ∈ Set.Ioo 0 a := ⟨hε_pos, hε_lt_a⟩
    have hfε_pos : 0 < f ε := hf_pos ε hε_mem
    have hT_lt : T < f ε := hδ ε hε_pos ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    obtain ⟨N, hN1, hN_bound⟩ := hg_bound ε hε_mem hfε_pos
    obtain ⟨n, hn_pos, hn_head, hn_tail⟩ := hcond ε hε_mem N
    have hprev_lt : prev < n := by
      by_contra hle
      have hle' : n ≤ prev := not_lt.mp hle
      have h1 : f ε < blockProd w 1 n := hn_head 1 le_rfl hN1
      have h2 : blockProd w 1 n ≤ M₁ ^ n :=
        (blockProd_le_pow_iSup hw_pos hw_bdd le_rfl n).trans
          (pow_le_pow_left₀ hμ_pos.le (le_max_left _ _) n)
      have h3 : M₁ ^ n ≤ M₁ ^ prev := pow_le_pow_right₀ hM₁_ge hle'
      have h4 : M₁ ^ prev ≤ T := le_max_right _ _
      linarith
    have hgn : g n ≤ C / ((k : ℝ) + 1) + a / ((k : ℝ) + 2) := by
      have h1 := hN_bound n hn_pos hn_head hn_tail
      have hk1 : (k : ℝ) + 1 ≤ f ε := (le_max_left _ _).trans hT_lt.le
      have hdiv : C / f ε ≤ C / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left hC (by positivity) hk1
      exact h1.trans (add_le_add hdiv (min_le_left _ _))
    exact ⟨n, hprev_lt, hn_pos, hgn⟩
  let seq : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep prev (k + 1)).choose
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2.1
    | succ k => exact (hstep (seq k) (k + 1)).choose_spec.2.1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦
    (hstep (seq k) (k + 1)).choose_spec.1
  have hseq_bd : ∀ k : ℕ, g (seq k) ≤ C / ((k : ℝ) + 1) + a / ((k : ℝ) + 2) := fun k ↦ by
    cases k with
    | zero => dsimp only [seq]; simpa using (hstep 0 0).choose_spec.2.2
    | succ k => dsimp only [seq]; exact (hstep (seq k) (k + 1)).choose_spec.2.2
  have hlim_rhs : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1) + a / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    have h2 : Tendsto (fun k : ℕ ↦ a / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have ht2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_one_div, mul_zero] using ht2.const_mul a
    simpa only [add_zero] using h1.add h2
  exact ⟨seq, hseq_mono, hseq_pos, squeeze_zero (fun k ↦ hg0 (seq k)) hseq_bd hlim_rhs⟩

/-- **Sufficient weight condition for strong hypercyclicity on `C₀(ℕ, 𝕜)`**: if `f(ε) → ∞` as
`ε → 0⁺` and for every `ε ∈ (0, a)` and `N` there exists `n > 0` with `f(ε) < blockProd w i n`
for `1 ≤ i ≤ N` and `ε < blockProd w i n` for all `i ≥ 1`, then `B_w` is strongly hypercyclic. -/
theorem isStronglyHypercyclic_c0UniBackwardShiftCLM_of_forall_lt {𝕜 : Type*} [RCLike 𝕜]
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_pos : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε)
    (hf_tendsto : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n)) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) := by
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) := iInf_pos_of_forall_lt hw_pos hw_bdd ha hcond
  refine (isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj w hw_pos hw_bdd hw_lb).mpr
    fun x _ ↦ ?_
  let S := c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb
  obtain ⟨n, hn, hn_pos, hlim⟩ := exists_strictMono_tendsto_zero_of_forall_lt hw_pos hw_bdd ha
    hf_pos hf_tendsto hcond (norm_nonneg x) (g := fun m ↦ ‖(S ^ m) x‖) (fun m ↦ norm_nonneg _)
    fun ε hε hfε ↦ by
      have ht := ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜 (I := ℕ)
        (s := fun N : ℕ ↦ {j : ℕ | j < N})
        (fun j ↦ eventually_atTop.mpr ⟨j + 1, fun N hN ↦ Set.mem_ofPred_eq.mpr (by omega)⟩) x
      obtain ⟨N, hN_ball, hN1⟩ :=
        ((ht.eventually (Metric.ball_mem_nhds x (sq_pos_of_pos hε.1))).and
          (eventually_ge_atTop 1)).exists
      refine ⟨N, hN1, fun n _ hn_head hn_tail ↦ ?_⟩
      let xHead := ZeroAtInftyContinuousMap.indicatorCLM 𝕜 {j : ℕ | j < N} x
      have hsplit : (S ^ n) x = (S ^ n) xHead + (S ^ n) (x - xHead) := by
        rw [← map_add, add_sub_cancel]
      have h1 : ‖(S ^ n) xHead‖ ≤ ‖x‖ / f ε :=
        norm_c0_shift_trunc_le hw_lb n N hfε
          (fun j hj ↦ (hn_head (j + 1) (Nat.succ_pos j) hj).le) x
      have htail_norm : ‖x - xHead‖ < ε ^ 2 := by
        simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hN_ball
      have h2 : ‖(S ^ n) (x - xHead)‖ ≤ ε :=
        (norm_c0UniForwardShiftCLM_pow_apply_le w hw_lb n hε.1
          (fun i ↦ (hn_tail (i + 1) (Nat.succ_pos i)).le) (x - xHead)).trans
          ((div_le_iff₀ hε.1).mpr (by rw [← sq]; exact htail_norm.le))
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨n, hn, hn_pos, tendsto_zero_iff_norm_tendsto_zero.mpr hlim⟩

/-- **Sufficient weight condition for strong hypercyclicity on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)**: if
`f(ε) → ∞` as `ε → 0⁺` and for every `ε ∈ (0, a)` and `N` there exists `n > 0` with
`f(ε) < blockProd w i n` for `1 ≤ i ≤ N` and `ε < blockProd w i n` for all `i ≥ 1`, then `B_w`
is strongly hypercyclic. -/
theorem isStronglyHypercyclic_lpUniBackwardShiftCLM_of_forall_lt {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_pos : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε)
    (hf_tendsto : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n)) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) := by
  have hw_lb : 0 < ⨅ m : ℕ, w (m + 1) := iInf_pos_of_forall_lt hw_pos hw_bdd ha hcond
  refine (isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj p hp w hw_pos hw_bdd hw_lb).mpr
    fun x _ ↦ ?_
  let S := lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb
  obtain ⟨n, hn, hn_pos, hlim⟩ := exists_strictMono_tendsto_zero_of_forall_lt hw_pos hw_bdd ha
    hf_pos hf_tendsto hcond (norm_nonneg x) (g := fun m ↦ ‖(S ^ m) x‖) (fun m ↦ norm_nonneg _)
    fun ε hε hfε ↦ by
      have ht := (lp.hasSum_single hp x).tendsto_sum_nat
      obtain ⟨N, hN_ball, hN1⟩ :=
        ((ht.eventually (Metric.ball_mem_nhds x (sq_pos_of_pos hε.1))).and
          (eventually_ge_atTop 1)).exists
      refine ⟨N, hN1, fun n _ hn_head hn_tail ↦ ?_⟩
      let xHead : lp (fun _ : ℕ ↦ 𝕜) p := ∑ j ∈ Finset.range N, lp.single p j (x j)
      have hsplit : (S ^ n) x = (S ^ n) xHead + (S ^ n) (x - xHead) := by
        rw [← map_add, add_sub_cancel]
      have h1 : ‖(S ^ n) xHead‖ ≤ ‖x‖ / f ε :=
        norm_lp_shift_trunc_le hp hw_lb n N hfε
          (fun j hj ↦ (hn_head (j + 1) (Nat.succ_pos j) hj).le) x
      have htail_norm : ‖x - xHead‖ < ε ^ 2 := by
        simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hN_ball
      have h2 : ‖(S ^ n) (x - xHead)‖ ≤ ε :=
        (norm_lpUniForwardShiftCLM_pow_apply_le p w hw_lb n hε.1
          (fun i ↦ (hn_tail (i + 1) (Nat.succ_pos i)).le) (x - xHead)).trans
          ((div_le_iff₀ hε.1).mpr (by rw [← sq]; exact htail_norm.le))
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨n, hn, hn_pos, tendsto_zero_iff_norm_tendsto_zero.mpr hlim⟩

end StrongConditions

/-! ### Section 3: Positive and Negative Dynamical Witnesses -/

section Witnesses

private theorem blockProd_const (c : ℝ) (i n : ℕ) : blockProd (fun _ ↦ c) i n = c ^ n := by
  rw [blockProd_def, Finset.prod_const, Finset.card_range]

/-- Positive witness: `w ≡ 2` defines hypermixing, ultra hypercyclic, strongly hypercyclic, and
topologically mixing unilateral backward shifts on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem const_two_uniBackwardShift_hypermixing (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    let w : ℕ → ℝ := fun _ ↦ 2
    have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun _ ↦ by norm_num
    have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
      ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    let B₀ := c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd
    let B₁ := lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd
    Nontrivial C₀(ℕ, 𝕜) ∧ Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) ∧
      Dynamics.IsHypermixing B₀ ∧ Dynamics.IsUltraHypercyclic B₀ ∧
      Dynamics.IsStronglyHypercyclic B₀ ∧ Dynamics.IsTopologicallyMixing ⇑B₀ ∧
      Dynamics.IsHypermixing B₁ ∧ Dynamics.IsUltraHypercyclic B₁ ∧
      Dynamics.IsStronglyHypercyclic B₁ ∧ Dynamics.IsTopologicallyMixing ⇑B₁ := by
  dsimp only
  let w : ℕ → ℝ := fun _ ↦ 2
  have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun _ ↦ by norm_num
  have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
    ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hnot_bdd : ¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1)) := by
    intro ⟨B, hB⟩
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop B).exists
    have hle := hB ⟨N, rfl⟩
    dsimp only [w] at hle
    rw [blockProd_const, pow_succ] at hle
    have hpow : (0 : ℝ) < 2 ^ N := by positivity
    linarith
  have hinf_pos : 0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1) := by
    refine (zero_lt_one' ℝ).trans_le (le_ciInf fun q ↦ ?_)
    rw [blockProd_const]
    exact one_le_pow₀ (by norm_num)
  have hm0 : Dynamics.IsHypermixing (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) :=
    (isHypermixing_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd).mpr ⟨hnot_bdd, hinf_pos⟩
  have hm1 : Dynamics.IsHypermixing (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) :=
    (isHypermixing_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd).mpr ⟨hnot_bdd, hinf_pos⟩
  exact ⟨c0_nat_nontrivial 𝕜, lp_nat_nontrivial 𝕜 p,
    hm0, hm0.isUltraHypercyclic, hm0.isUltraHypercyclic.isStronglyHypercyclic,
    hm0.isSupermixing.isTopologicallyMixing,
    hm1, hm1.isUltraHypercyclic, hm1.isUltraHypercyclic.isStronglyHypercyclic,
    hm1.isSupermixing.isTopologicallyMixing⟩

/-- Negative witness: `w ≡ 1` defines surjective unilateral backward shifts on `C₀(ℕ, 𝕜)` and
`ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) that are not strongly hypercyclic (hence neither ultra hypercyclic nor
hypermixing). -/
theorem const_one_uniBackwardShift_not_stronglyHypercyclic (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let w : ℕ → ℝ := fun _ ↦ 1
    have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun _ ↦ by norm_num
    have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
      ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    let B₀ := c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd
    let B₁ := lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd
    ¬ Dynamics.IsStronglyHypercyclic B₀ ∧ ¬ Dynamics.IsUltraHypercyclic B₀ ∧
      ¬ Dynamics.IsHypermixing B₀ ∧
    ¬ Dynamics.IsStronglyHypercyclic B₁ ∧ ¬ Dynamics.IsUltraHypercyclic B₁ ∧
      ¬ Dynamics.IsHypermixing B₁ := by
  dsimp only
  let w : ℕ → ℝ := fun _ ↦ 1
  have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun _ ↦ by norm_num
  have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hnsh0 : ¬ Dynamics.IsStronglyHypercyclic
      (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) := by
    intro hSH
    obtain ⟨hw_lb, h⟩ :=
      (isStronglyHypercyclic_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd).mp hSH
    obtain ⟨n, _, _, hlim⟩ := h (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)) (by simp)
    have hnorm : ∀ k : ℕ,
        ‖(c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
          (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜))‖ = 1 := fun k ↦ by
      rw [norm_c0UniForwardShiftCLM_pow_single, blockProd_const, one_pow, inv_one]
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hlim
    simp only [hnorm] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  have hnsh1 : ¬ Dynamics.IsStronglyHypercyclic
      (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) := by
    intro hSH
    obtain ⟨hw_lb, h⟩ :=
      (isStronglyHypercyclic_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd).mp hSH
    obtain ⟨n, _, _, hlim⟩ := h (lp.single p 0 (1 : 𝕜)) (fun h0 ↦ by
      have := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ f 0) h0
      simp at this)
    have hnorm : ∀ k : ℕ,
        ‖(lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k) (lp.single p 0 (1 : 𝕜))‖ = 1 := fun k ↦ by
      rw [norm_lpUniForwardShiftCLM_pow_single, blockProd_const, one_pow, inv_one]
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hlim
    simp only [hnorm] at h1
    exact one_ne_zero (tendsto_const_nhds_iff.mp h1)
  exact ⟨hnsh0, fun h ↦ hnsh0 h.isStronglyHypercyclic,
    fun h ↦ hnsh0 h.isUltraHypercyclic.isStronglyHypercyclic,
    hnsh1, fun h ↦ hnsh1 h.isStronglyHypercyclic,
    fun h ↦ hnsh1 h.isUltraHypercyclic.isStronglyHypercyclic⟩

end Witnesses

end SequenceSpace
