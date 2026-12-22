/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomWalk.SpitzerSurvival.Recursion

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Sign Oscillation of Centered One-Dimensional Random Walks

Generating-function duality for weak and strict survival probabilities and almost-sure two-sided
sign oscillation of centered, integrable, non-degenerate one-dimensional random walks with i.i.d.
increments, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) from a first moment alone via Spitzer–Sparre Andersen survival duality and Wald's
stopping identity.

## Main results

- `ProbabilityTheory.mul_tsum_weakSurvivalProb_strictSurvivalProb_neg`: Spitzer survival
  generating-function duality
  `(∑' n, s ^ n * weakSurvivalProb P X n) * (∑' n, s ^ n * strictSurvivalProb P (-X) n) = (1 - s)⁻¹`
  for every `s ∈ (-1, 1)`.
- `ProbabilityTheory.tendsto_weakSurvivalProb_zero_of_integral_eq_zero`: vanishing weak
  non-positivity survival probability `weakSurvivalProb P X n → 0` for centered, integrable,
  non-degenerate i.i.d. increments.
- `ProbabilityTheory.measure_forall_pos_walkSum_le_zero_eq_zero`: zero probability of staying
  weakly non-positive across all positive times `k ≥ 1`.
- `ProbabilityTheory.frequently_walkSum_pos_of_integral_eq_zero`,
  `ProbabilityTheory.frequently_walkSum_neg_of_integral_eq_zero`,
  `ProbabilityTheory.frequently_walkSum_pos_and_neg_of_integral_eq_zero`: almost-sure infinitely
  many visits to `(0, ∞)` and `(-∞, 0)`.
- `ProbabilityTheory.exists_rademacher_walk_oscillates`,
  `ProbabilityTheory.not_frequently_walkSum_pos_zero`: Rademacher `±1` non-vacuity witness and
  identically-zero walk sharpness witness for `P {ω | X 0 ω = 0} ≠ 1`.

## References

- K. L. Chung and W. H. J. Fuchs, "On the distribution of values of sums of random variables,"
  *Mem. Amer. Math. Soc.* 6, 1951. DOI: `10.1090/memo/0006`.
- E. Sparre Andersen, "On the fluctuations of sums of random variables," *Math. Scand.* 1,
  263–285, 1953. DOI: `10.7146/math.scand.a-10385`.
- F. Spitzer, "A combinatorial lemma and its application to probability theory,"
  *Trans. Amer. Math. Soc.* 82, 323–339, 1956. DOI: `10.1090/s0002-9947-1956-0079851-x`.
- F. Spitzer, *Principles of Random Walk*, Springer, 1964. DOI: `10.1007/978-1-4684-6257-9`.
* Pieter Allaart, Taylor Jones, *Box-counting dimension and differentiability of box-like
  statistically self-affine functions*, arXiv:2208.00035 (2022) (source licensed under CC BY
  4.0).

## Tags

random walk, sign oscillation, Chung–Fuchs theorem, Spitzer duality, Sparre Andersen
-/

public section

open Filter Finset MeasureTheory PaperLib.Probability Real
open scoped ENNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Spitzer survival generating-function duality -/

section Duality

private lemma walkSum_neg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkSum (fun j ω' ↦ -X j ω') n ω = -walkSum X n ω := by
  rw [walkSum_def, walkSum_def, Finset.sum_neg_distrib]

private lemma summable_pow_div_succ_mul_of_le_one {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) :
    Summable (fun k : ℕ ↦ s ^ (k + 1) / (k + 1 : ℝ) * c k) := by
  have habs : |s| < 1 := abs_lt.mpr hs
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg s) habs) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (hc0 k),
    abs_of_pos (show (0 : ℝ) < (k + 1 : ℝ) by positivity)]
  have hs1 : |s| ^ (k + 1) ≤ |s| ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg s) k) habs.le
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by norm_cast; omega
  calc |s| ^ (k + 1) / (k + 1 : ℝ) * c k
      ≤ |s| ^ (k + 1) / 1 * 1 :=
        mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) _) zero_lt_one hk1)
          (hc1 k) (hc0 k) (by positivity)
    _ = |s| ^ (k + 1) := by ring
    _ ≤ |s| ^ k := hs1

/-- **Spitzer survival generating-function duality**: for any i.i.d. real-valued increments
`X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` and every `s ∈ (-1, 1)`, the weak survival
generating function of `X` and the strict survival generating function of `-X` multiply to
`(1 - s)⁻¹`. -/
theorem mul_tsum_weakSurvivalProb_strictSurvivalProb_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑' n : ℕ, s ^ n * weakSurvivalProb P X n) *
      (∑' n : ℕ, s ^ n * strictSurvivalProb P (fun j ω ↦ -X j ω) n) = (1 - s)⁻¹ := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ -X j ω
  have hindY : iIndepFun Y P := hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hidentY : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hident j).comp measurable_neg
  rw [tsum_pow_mul_weakSurvivalProb_eq_exp hind hident hs,
    tsum_pow_mul_strictSurvivalProb_eq_exp hindY hidentY hs, ← Real.exp_add]
  have hsum1 := summable_pow_div_succ_mul_of_le_one hs
    (fun k ↦ measureReal_nonneg (μ := P) (s := {ω | walkSum X (k + 1) ω ≤ 0}))
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hsum2 := summable_pow_div_succ_mul_of_le_one hs
    (fun k ↦ measureReal_nonneg (μ := P) (s := {ω | walkSum Y (k + 1) ω < 0}))
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [← hsum1.tsum_add hsum2]
  have hterm : ∀ k : ℕ,
      s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum X (k + 1) ω ≤ 0} +
        s ^ (k + 1) / (k + 1 : ℝ) * P.real {ω | walkSum Y (k + 1) ω < 0} =
      s ^ (k + 1) / (k + 1 : ℝ) * 1 := fun k ↦ by
    have hset : {ω | walkSum Y (k + 1) ω < 0} = {ω | walkSum X (k + 1) ω ≤ 0}ᶜ := by
      ext ω; simp only [Y, Set.mem_ofPred_eq, Set.mem_compl_iff, walkSum_neg, neg_lt_zero, not_le]
    have hnull : NullMeasurableSet {ω | walkSum X (k + 1) ω ≤ 0} P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hident i).aemeasurable_fst).nullMeasurableSet_preimage measurableSet_Iic
    rw [hset, probReal_compl_eq_one_sub₀ hnull]; ring
  simp_rw [hterm]
  have hexp1 := (tsum_pow_mul_eq_exp_of_rec (q := fun _ ↦ 1) (p := fun _ ↦ 1) rfl
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp) hs).symm
  rw [hexp1]
  simpa only [mul_one] using tsum_geometric_of_abs_lt_one (abs_lt.mpr hs)

end Duality

/-! ### 2. Vanishing weak survival and almost-sure sign oscillation -/

section Oscillation

private lemma summable_strictSurvivalProb_neg_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) {q : ℝ} (hq_pos : 0 < q)
    (hq_le : ∀ n : ℕ, q ≤ weakSurvivalProb P X n) :
    Summable (fun n : ℕ ↦ strictSurvivalProb P (fun j ω ↦ -X j ω) n) := by
  let p (n : ℕ) : ℝ := strictSurvivalProb P (fun j ω ↦ -X j ω) n
  have hp_nn : ∀ n, 0 ≤ p n := fun n ↦ strictSurvivalProb_nonneg P _ n
  -- Step 1: Bound the generating function of `p` on `(0, 1)` by `q⁻¹` via Spitzer duality.
  have htsum_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, s ^ n * p n ≤ q⁻¹ := fun s hs ↦ by
    have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have h1s_pos : 0 < (1 - s)⁻¹ := inv_pos.mpr (sub_pos.mpr hs.2)
    have hsum_geom : Summable (fun n : ℕ ↦ s ^ n) := summable_geometric_of_lt_one hs.1.le hs.2
    have hsum_w : Summable (fun n : ℕ ↦ s ^ n * weakSurvivalProb P X n) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (pow_nonneg hs.1.le n) (weakSurvivalProb_nonneg P X n))
        (fun n ↦ mul_le_of_le_one_right (pow_nonneg hs.1.le n) (weakSurvivalProb_le_one P X n))
        hsum_geom
    have hlow : q * (1 - s)⁻¹ ≤ ∑' n : ℕ, s ^ n * weakSurvivalProb P X n := by
      calc q * (1 - s)⁻¹
          = (∑' n : ℕ, s ^ n) * q := by rw [tsum_geometric_of_lt_one hs.1.le hs.2, mul_comm]
        _ = ∑' n : ℕ, s ^ n * q := tsum_mul_right.symm
        _ ≤ ∑' n : ℕ, s ^ n * weakSurvivalProb P X n :=
            (hsum_geom.mul_right q).tsum_le_tsum
              (fun n ↦ mul_le_mul_of_nonneg_left (hq_le n) (pow_nonneg hs.1.le n)) hsum_w
    have hp_tsum_nn : 0 ≤ ∑' n : ℕ, s ^ n * p n :=
      tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hs.1.le n) (hp_nn n)
    have hprod : (q * (1 - s)⁻¹) * (∑' n : ℕ, s ^ n * p n) ≤ (1 - s)⁻¹ :=
      (mul_le_mul_of_nonneg_right hlow hp_tsum_nn).trans_eq
        (mul_tsum_weakSurvivalProb_strictSurvivalProb_neg hind hident hs_oo)
    have hqp : q * (∑' n : ℕ, s ^ n * p n) ≤ 1 :=
      le_of_mul_le_mul_right (by linarith) h1s_pos
    calc ∑' n : ℕ, s ^ n * p n
        = q⁻¹ * (q * ∑' n : ℕ, s ^ n * p n) := (inv_mul_cancel_left₀ hq_pos.ne' _).symm
      _ ≤ q⁻¹ * 1 := mul_le_mul_of_nonneg_left hqp (inv_nonneg.mpr hq_pos.le)
      _ = q⁻¹ := mul_one _
  -- Step 2: Pass `s ↑ 1` on finite partial sums to deduce summability of `p`.
  refine summable_of_sum_range_le (c := q⁻¹) hp_nn fun N ↦ ?_
  let sSeq (m : ℕ) : ℝ := 1 - ((m + 2 : ℕ) : ℝ)⁻¹
  have hs_mem : ∀ m : ℕ, sSeq m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hinv_pos : 0 < ((m + 2 : ℕ) : ℝ)⁻¹ := by positivity
    have hinv_le : ((m + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two hm2
    exact ⟨by dsimp [sSeq]; linarith, by dsimp [sSeq]; linarith⟩
  have hs_lim : Tendsto sSeq atTop (nhds 1) := by
    simpa only [sSeq, Function.comp_def, sub_zero] using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))
  have hsum_lim : Tendsto (fun m ↦ ∑ n ∈ Finset.range N, sSeq m ^ n * p n) atTop
      (nhds (∑ n ∈ Finset.range N, p n)) := by
    simpa only [one_pow, one_mul] using
      tendsto_finsetSum (Finset.range N) fun n _ ↦ (hs_lim.pow n).mul_const (p n)
  refine le_of_tendsto hsum_lim (Eventually.of_forall fun m ↦ ?_)
  have hm := hs_mem m
  have hsum_p : Summable (fun n : ℕ ↦ sSeq m ^ n * p n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hm.1.le n) (hp_nn n))
      (fun n ↦ mul_le_of_le_one_right (pow_nonneg hm.1.le n) (strictSurvivalProb_le_one P _ n))
      (summable_geometric_of_lt_one hm.1.le hm.2)
  exact (hsum_p.sum_le_tsum (Finset.range N)
    fun n _ ↦ mul_nonneg (pow_nonneg hm.1.le n) (hp_nn n)).trans (htsum_le (sSeq m) hm)

private lemma indepFun_indicator_posPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (k : ℕ) :
    IndepFun ({ω | ∀ r ∈ Finset.Icc 1 k, 0 < walkSum X r ω}.indicator fun _ ↦ (1 : ℝ)) (X k)
      P := by
  let A : Set Ω := {ω | ∀ r ∈ Finset.Icc 1 k, 0 < walkSum X r ω}
  let B : Set (Fin k → ℝ) := {x | ∀ r ∈ Finset.Icc 1 k, 0 < finPrefSum x r}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ r ∈ Finset.Icc 1 k, {x : Fin k → ℝ | 0 < finPrefSum x r} by ext; simp [B]]
    exact Finset.measurableSet_biInter _ fun r _ ↦
      measurableSet_lt measurable_const (measurable_finPrefSum r)
  have hAB : A = (fun ω (i : Fin k) ↦ X i.val ω) ⁻¹' B := by
    ext ω; simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq]
    exact forall₂_congr fun r hr ↦ by
      have h := finPrefSum_eq_walkSum X 0 k r (Finset.mem_Icc.mp hr).2 ω
      simp only [zero_add] at h
      rw [h]
  let φ : (Fin k → ℝ) → ℝ := B.indicator fun _ ↦ 1
  have hφ_meas : Measurable φ := measurable_const.indicator hB_meas
  let π0 : (Fin 1 → ℝ) → ℝ := fun y ↦ y 0
  have hblk := (indepFun_fin_blocks hind (fun i ↦ (hX_meas i).aemeasurable) k 1).comp
    hφ_meas (measurable_pi_apply (0 : Fin 1))
  have hL : (φ ∘ fun ω (i : Fin k) ↦ X i.val ω) = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; dsimp [φ]; rw [hAB]
    by_cases hω : (fun i : Fin k ↦ X i.val ω) ∈ B
    · rw [Set.indicator_of_mem hω,
        Set.indicator_of_mem (show ω ∈ (fun ω' (i : Fin k) ↦ X i.val ω') ⁻¹' B from hω)]
    · rw [Set.indicator_of_notMem hω,
        Set.indicator_of_notMem (show ω ∉ (fun ω' (i : Fin k) ↦ X i.val ω') ⁻¹' B from hω)]
  have hR : (π0 ∘ fun ω (i : Fin 1) ↦ X (k + i.val) ω) = X k := by
    ext ω; simp [π0]
  exact hblk.congr (Eventually.of_forall (congrFun hL)) (Eventually.of_forall (congrFun hR))

private lemma stoppedSum_posPrefix_stop_bounds {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (hω : ω ∉ ⋂ n : ℕ, {ω' | ∀ k ∈ Finset.Icc 1 n, 0 < walkSum X k ω'}) :
    (∑' k : ℕ, {ω' | ∀ r ∈ Finset.Icc 1 k, 0 < walkSum X r ω'}.indicator (X k) ω) ≤ 0 ∧
      (X 0 ω < 0 →
        (∑' k : ℕ, {ω' | ∀ r ∈ Finset.Icc 1 k, 0 < walkSum X r ω'}.indicator (X k) ω) =
          X 0 ω) := by
  classical
  let A (n : ℕ) : Set Ω := {ω' | ∀ r ∈ Finset.Icc 1 n, 0 < walkSum X r ω'}
  have hA0 : A 0 = Set.univ := by
    ext ω'; simp only [A, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_univ, iff_true]
    intro k hk; omega
  have hA_anti : Antitone A := fun _ _ hmn _ hω' k hk ↦
    hω' k (Finset.Icc_subset_Icc_right hmn hk)
  have hex : ∃ n : ℕ, ω ∉ A n := by simpa only [Set.mem_iInter, not_forall] using hω
  let m := Nat.find hex
  have hm_spec : ω ∉ A m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact False.elim (hm_spec (h0 ▸ hA0.symm ▸ Set.mem_univ ω))
    · exact hpos
  have hmem_iff : ∀ k : ℕ, ω ∈ A k ↔ k < m := fun k ↦
    ⟨fun hk ↦ lt_of_not_ge fun hge ↦ hm_spec (hA_anti hge hk),
     fun hk ↦ of_not_not (Nat.find_min hex hk)⟩
  have hZ_eq : (∑' k : ℕ, (A k).indicator (X k) ω) = walkSum X m ω := by
    rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
      have hnot : ω ∉ A k := by rw [hmem_iff]; simpa only [Finset.mem_range] using hk
      exact Set.indicator_of_notMem hnot _]
    rw [walkSum_def]
    exact Finset.sum_congr rfl fun k hk ↦
      Set.indicator_of_mem ((hmem_iff k).mpr (Finset.mem_range.mp hk)) _
  have hSm_le : walkSum X m ω ≤ 0 := by
    have hprev : ω ∈ A (m - 1) := (hmem_iff (m - 1)).mpr (by omega)
    simp only [A, Set.mem_ofPred_eq, not_forall] at hm_spec
    obtain ⟨k, hk_mem, hk_not⟩ := hm_spec
    have hk_bounds := Finset.mem_Icc.mp hk_mem
    rcases lt_or_eq_of_le hk_bounds.2 with _ | rfl
    · exact False.elim (hk_not (hprev k (Finset.mem_Icc.mpr ⟨hk_bounds.1, by omega⟩)))
    · exact le_of_not_gt hk_not
  refine ⟨hZ_eq.trans_le hSm_le, fun hX0_neg ↦ ?_⟩
  have hnot1 : ω ∉ A 1 := fun h1 ↦ by
    have hpos1 := h1 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    rw [walkSum_succ, walkSum_zero, zero_add] at hpos1
    linarith
  have hm1 : m = 1 := le_antisymm (Nat.find_min' hex hnot1) hm_pos
  change (∑' k : ℕ, (A k).indicator (X k) ω) = X 0 ω
  rw [hZ_eq, hm1, walkSum_succ, walkSum_zero, zero_add]

private lemma false_of_summable_strictSurvivalProb_neg_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ j, Measurable (X j))
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hint : Integrable (X 0) P) (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1)
    (hp_sum : Summable (fun n : ℕ ↦ strictSurvivalProb P (fun j ω ↦ -X j ω) n)) : False := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ -X j ω
  let A (n : ℕ) : Set Ω := {ω | ∀ k ∈ Finset.Icc 1 n, 0 < walkSum X k ω}
  have hAY : ∀ n, A n = {ω | ∀ k ∈ Finset.Icc 1 n, walkSum Y k ω < 0} := fun n ↦ by
    ext ω; simp only [A, Y, Set.mem_ofPred_eq, walkSum_neg, neg_lt_zero]
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
    rw [hAY n]; exact measurableSet_strictSurvivalEvent (fun j ↦ (hX_meas j).neg) n
  have hA_prob : ∀ n, P.real (A n) = strictSurvivalProb P Y n := fun n ↦ by
    rw [hAY n, ← strictSurvivalProb_def]
  -- Step 1: Summability of `P.real (A n)` forces almost-sure exit from `⋂ n, A n`.
  have hInter_zero : P (⋂ n : ℕ, A n) = 0 := by
    have hlimA : Tendsto (fun n ↦ P.real (A n)) atTop (nhds 0) := by
      simpa only [hA_prob] using hp_sum.tendsto_atTop_zero
    have hle0 : P.real (⋂ n : ℕ, A n) ≤ 0 :=
      ge_of_tendsto hlimA (Eventually.of_forall fun n ↦ measureReal_mono (Set.iInter_subset A n))
    have hreal0 : P.real (⋂ n : ℕ, A n) = 0 := le_antisymm hle0 measureReal_nonneg
    rw [measureReal_def] at hreal0
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top P _)
  have hae_exit : ∀ᵐ ω ∂P, ω ∉ ⋂ n : ℕ, A n :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hInter_zero)
  -- Step 2: Construct `Z = ∑' k, 1_{A k} X_k`, prove `L¹`-summability, and compute `𝔼[Z] = 0`.
  let F (k : ℕ) (ω : Ω) : ℝ := (A k).indicator (X k) ω
  have hXk_int : ∀ k, Integrable (X k) P := fun k ↦ (hident k).symm.integrable_snd hint
  have hF_int : ∀ k, Integrable (F k) P := fun k ↦ (hXk_int k).indicator (hA_meas k)
  have hIndep_k : ∀ k : ℕ, IndepFun ((A k).indicator (fun _ ↦ (1 : ℝ))) (X k) P :=
    indepFun_indicator_posPrefix hX_meas hind
  have hF_mean : ∀ k : ℕ, ∫ ω, F k ω ∂P = 0 := fun k ↦ by
    have hmul : F k = fun ω ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) ω * X k ω := by
      ext ω; dsimp [F]; by_cases hω : ω ∈ A k <;> simp [hω]
    rw [hmul, (hIndep_k k).integral_fun_mul_eq_mul_integral
      (measurable_const.indicator (hA_meas k)).aestronglyMeasurable
      (hX_meas k).aestronglyMeasurable, (hident k).integral_eq, hmean, mul_zero]
  have hF_norm_sum : Summable (fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂P) := by
    have hnorm_eq : ∀ k : ℕ, ∫ ω, ‖F k ω‖ ∂P = P.real (A k) * ∫ ω, ‖X 0 ω‖ ∂P := fun k ↦ by
      have hmul : (fun ω ↦ ‖F k ω‖) =
          fun ω ↦ (A k).indicator (fun _ ↦ (1 : ℝ)) ω * ‖X k ω‖ := by
        ext ω; dsimp [F]; by_cases hω : ω ∈ A k <;> simp [hω]
      have hind_norm :
          ∫ ω, (A k).indicator (fun _ ↦ (1 : ℝ)) ω * ‖X k ω‖ ∂P =
            (∫ ω, (A k).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) * ∫ ω, ‖X k ω‖ ∂P := by
        simpa only [Function.comp_apply, id_eq] using
          ((hIndep_k k).comp measurable_id measurable_norm).integral_fun_mul_eq_mul_integral
            (measurable_const.indicator (hA_meas k)).aestronglyMeasurable
            (hX_meas k).norm.aestronglyMeasurable
      rw [hmul, hind_norm, integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul,
        mul_one, ((hident k).norm).integral_eq]
    simp_rw [hnorm_eq, hA_prob]
    exact hp_sum.mul_right _
  let Z (ω : Ω) : ℝ := ∑' k : ℕ, F k ω
  have hZ_int : Integrable Z P := by
    refine ⟨.tsum fun k ↦ (hF_int k).aestronglyMeasurable, ?_⟩
    have hterm : ∀ k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F k ω‖ ∂P) := fun k ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
    have hlt_top : (∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P) < ⊤ := by
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hF_norm_sum]
      exact ENNReal.ofReal_lt_top
    calc ∫⁻ ω, ‖Z ω‖ₑ ∂P
        ≤ ∫⁻ ω, ∑' k : ℕ, ‖F k ω‖ₑ ∂P := lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P :=
        lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm
      _ < ⊤ := hlt_top
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    simp [hF_mean]
  -- Step 3: Pathwise stopping bounds give `Z ≤ 0` a.s., forcing `X 0 = 0` a.s. and contradiction.
  have hZ_stop : ∀ ω, ω ∉ ⋂ n : ℕ, A n → Z ω ≤ 0 ∧ (X 0 ω < 0 → Z ω = X 0 ω) :=
    stoppedSum_posPrefix_stop_bounds X
  have hnegZ_nn : 0 ≤ᵐ[P] fun ω ↦ -Z ω :=
    hae_exit.mono fun ω hω ↦ neg_nonneg.mpr (hZ_stop ω hω).1
  have hnegZ_zero : (fun ω ↦ -Z ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnegZ_nn hZ_int.neg).mp
      (by rw [integral_neg, hZ_mean, neg_zero])
  have hX0_nn : 0 ≤ᵐ[P] X 0 := by
    filter_upwards [hae_exit, hnegZ_zero] with ω hω hZ0
    by_contra hlt
    have hlt' : X 0 ω < 0 := lt_of_not_ge hlt
    have hZ_eq := (hZ_stop ω hω).2 hlt'
    have hZ0' : Z ω = 0 := neg_eq_zero.mp hZ0
    linarith
  have hX0_zero : X 0 =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hX0_nn hint).mp hmean
  have hne_zero : P {ω | X 0 ω ≠ 0} = 0 := ae_iff.mp hX0_zero
  have hm0 : MeasurableSet {ω | X 0 ω = 0} := (hX_meas 0) (measurableSet_singleton 0)
  have hsum_prob : P {ω | X 0 ω = 0} + P {ω | X 0 ω = 0}ᶜ = 1 :=
    (measure_add_measure_compl hm0).trans measure_univ
  have hcompl_eq : {ω | X 0 ω = 0}ᶜ = {ω | X 0 ω ≠ 0} := by ext; simp
  rw [hcompl_eq, hne_zero, add_zero] at hsum_prob
  exact hnondeg hsum_prob

/-- **Vanishing weak survival probability of centered non-degenerate random walks**: for any
i.i.d. integrable real-valued increments `X : ℕ → Ω → ℝ` on a probability space `(Ω, P)` with
`∫ ω, X 0 ω ∂P = 0` and `P {ω | X 0 ω = 0} ≠ 1`, `weakSurvivalProb P X n → 0` as `n → ∞`. -/
theorem tendsto_weakSurvivalProb_zero_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1) :
    Tendsto (weakSurvivalProb P X) atTop (nhds 0) := by
  have hae : ∀ j, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  let X' : ℕ → Ω → ℝ := fun j ↦ (hae j).mk (X j)
  have hX'_meas : ∀ j, Measurable (X' j) := fun j ↦ (hae j).measurable_mk
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hae j).ae_eq_mk
  have hall_ae : ∀ᵐ ω ∂P, ∀ j : ℕ, X j ω = X' j ω := ae_all_iff.mpr hX'_ae
  have hind' : iIndepFun X' P := hind.congr hX'_ae
  have hident' : ∀ j, IdentDistrib (X' j) (X' 0) P P := fun j ↦
    ⟨(hX'_meas j).aemeasurable, (hX'_meas 0).aemeasurable,
      (Measure.map_congr (hX'_ae j).symm).trans
        ((hident j).map_eq.trans (Measure.map_congr (hX'_ae 0)))⟩
  have hint' : Integrable (X' 0) P := hint.congr (hX'_ae 0)
  have hmean' : ∫ ω, X' 0 ω ∂P = 0 := (integral_congr_ae (hX'_ae 0).symm).trans hmean
  have hnondeg' : P {ω | X' 0 ω = 0} ≠ 1 := by
    have heq : P {ω | X' 0 ω = 0} = P {ω | X 0 ω = 0} :=
      measure_congr ((hX'_ae 0).mono fun ω hω ↦ by simp [hω])
    rwa [heq]
  have hw_eq : weakSurvivalProb P X = weakSurvivalProb P X' := by
    ext n; rw [weakSurvivalProb_def, weakSurvivalProb_def, measureReal_def, measureReal_def]
    congr 1; refine measure_congr (hall_ae.mono fun ω hω ↦ ?_)
    refine forall₂_congr fun k _ ↦ ?_
    have hsum : walkSum X k ω = walkSum X' k ω := by
      rw [walkSum_def, walkSum_def]
      exact Finset.sum_congr rfl fun i _ ↦ hω i
    rw [hsum]
  rw [hw_eq]
  have hbdd : BddBelow (Set.range (weakSurvivalProb P X')) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact weakSurvivalProb_nonneg P X' n⟩
  let q : ℝ := ⨅ n : ℕ, weakSurvivalProb P X' n
  have hlim : Tendsto (weakSurvivalProb P X') atTop (nhds q) :=
    tendsto_atTop_ciInf (weakSurvivalProb_antitone P X') hbdd
  have hq_nn : 0 ≤ q := Real.iInf_nonneg fun n ↦ weakSurvivalProb_nonneg P X' n
  have hq_zero : q = 0 := by
    rcases eq_or_lt_of_le hq_nn with h0 | hpos
    · exact h0.symm
    · exact False.elim (false_of_summable_strictSurvivalProb_neg_measurable hX'_meas hind'
        hident' hint' hmean' hnondeg'
        (summable_strictSurvivalProb_neg_of_pos hind' hident' hpos fun n ↦ ciInf_le hbdd n))
  rwa [hq_zero] at hlim

/-- For any centered, integrable, non-degenerate i.i.d. real-valued walk `X`, the infinite-horizon
weak non-positivity survival event `{ω | ∀ k ≥ 1, walkSum X k ω ≤ 0}` has probability `0`. -/
theorem measure_forall_pos_walkSum_le_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1) :
    P {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 0 := by
  let E : Set Ω := {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0}
  have hle : ∀ n : ℕ, P.real E ≤ weakSurvivalProb P X n := fun n ↦ by
    rw [weakSurvivalProb_def]
    exact measureReal_mono fun ω hω k hk ↦ hω k (Finset.mem_Icc.mp hk).1
  have hle0 : P.real E ≤ 0 :=
    ge_of_tendsto (tendsto_weakSurvivalProb_zero_of_integral_eq_zero hind hident hint hmean hnondeg)
      (Eventually.of_forall hle)
  have hreal0 : P.real E = 0 := le_antisymm hle0 measureReal_nonneg
  rw [measureReal_def] at hreal0
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top P _)

/-- **Positive sign oscillation**: for any centered, integrable, non-degenerate i.i.d. real-valued
random walk `X`, almost surely `0 < walkSum X n ω` holds for infinitely many `n : ℕ`. -/
theorem frequently_walkSum_pos_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, 0 < walkSum X n ω := by
  rw [ae_iff]
  have hsub : {ω | ¬ ∃ᶠ n in atTop, 0 < walkSum X n ω} ⊆
      ⋃ K : ℕ, {ω | ∀ m : ℕ, 1 ≤ m → walkSum (fun j ↦ X (K + j)) m ω ≤ 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Filter.not_frequently, not_lt, Filter.eventually_atTop] at hω
    obtain ⟨N, hN⟩ := hω
    obtain ⟨K, _, hK_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun j ↦ walkSum X j ω)
    have hK_max : ∀ j ∈ Finset.range (N + 1), walkSum X j ω ≤ walkSum X K ω := fun j hj ↦
      hK_eq ▸ Finset.le_sup' (fun r ↦ walkSum X r ω) hj
    have hK_nn : 0 ≤ walkSum X K ω := by
      simpa only [walkSum_zero] using hK_max 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    refine Set.mem_iUnion.mpr ⟨K, fun m _ ↦ ?_⟩
    have hadd := walkSum_add X K m ω
    have hKm_le : walkSum X (K + m) ω ≤ walkSum X K ω := by
      by_cases hlt : K + m ≤ N
      · exact hK_max (K + m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt))
      · exact (hN (K + m) (by omega)).trans hK_nn
    linarith
  refine measure_mono_null hsub (measure_iUnion_null fun K ↦ ?_)
  let XK : ℕ → Ω → ℝ := fun j ↦ X (K + j)
  have hindK : iIndepFun XK P :=
    hind.precomp (g := fun j : ℕ ↦ K + j) fun _ _ h ↦ by dsimp at h; omega
  have hidentK : ∀ j, IdentDistrib (XK j) (XK 0) P P := fun j ↦
    (hident (K + j)).trans (hident (K + 0)).symm
  have hintK : Integrable (XK 0) P := (hident (K + 0)).symm.integrable_snd hint
  have hmeanK : ∫ ω, XK 0 ω ∂P = 0 := (hident (K + 0)).integral_eq.trans hmean
  have hnondegK : P {ω | XK 0 ω = 0} ≠ 1 := by
    have heq : P ((X (K + 0)) ⁻¹' {(0 : ℝ)}) = P ((X 0) ⁻¹' {(0 : ℝ)}) :=
      (hident (K + 0)).measure_mem_eq (measurableSet_singleton 0)
    exact fun h1 ↦ hnondeg (heq.symm.trans h1)
  exact measure_forall_pos_walkSum_le_zero_eq_zero hindK hidentK hintK hmeanK hnondegK

/-- **Negative sign oscillation**: for any centered, integrable, non-degenerate i.i.d. real-valued
random walk `X`, almost surely `walkSum X n ω < 0` holds for infinitely many `n : ℕ`. -/
theorem frequently_walkSum_neg_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, walkSum X n ω < 0 := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ -X j ω
  have hindY : iIndepFun Y P := hind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hidentY : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hident j).comp measurable_neg
  have hintY : Integrable (Y 0) P := hint.neg
  have hmeanY : ∫ ω, Y 0 ω ∂P = 0 := by dsimp [Y]; rw [integral_neg, hmean, neg_zero]
  have hnondegY : P {ω | Y 0 ω = 0} ≠ 1 := by simpa only [Y, neg_eq_zero] using hnondeg
  filter_upwards [frequently_walkSum_pos_of_integral_eq_zero hindY hidentY hintY hmeanY hnondegY]
    with ω hω
  exact hω.mono fun n hn ↦ by simpa only [Y, walkSum_neg, neg_pos] using hn

/-- **Two-sided sign oscillation of centered non-degenerate random walks**: for any centered,
integrable, non-degenerate i.i.d. real-valued random walk `X`, almost surely both
`0 < walkSum X n ω` and `walkSum X n ω < 0` occur for infinitely many `n : ℕ`. -/
theorem frequently_walkSum_pos_and_neg_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hint : Integrable (X 0) P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (hnondeg : P {ω | X 0 ω = 0} ≠ 1) :
    ∀ᵐ ω ∂P, (∃ᶠ n in atTop, 0 < walkSum X n ω) ∧ (∃ᶠ n in atTop, walkSum X n ω < 0) :=
  (frequently_walkSum_pos_of_integral_eq_zero hind hident hint hmean hnondeg).and
    (frequently_walkSum_neg_of_integral_eq_zero hind hident hint hmean hnondeg)

end Oscillation

/-! ### 3. Rademacher oscillation and zero-walk sharpness witnesses -/

section Witnesses

/-- **Symmetric Rademacher oscillation witness**: on the infinite product probability space
`Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)`, the coordinate projections form an i.i.d.,
integrable, centered `±1` walk satisfying all hypotheses of
`tendsto_weakSurvivalProb_zero_of_integral_eq_zero` and oscillating between `(0, ∞)` and `(-∞, 0)`
infinitely often almost surely. -/
theorem exists_rademacher_walk_oscillates :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      P {ω | X 0 ω = 1} = 1 / 2 ∧ P {ω | X 0 ω = -1} = 1 / 2 ∧
      Integrable (X 0) P ∧ ∫ ω, X 0 ω ∂P = 0 ∧ P {ω | X 0 ω = 0} ≠ 1 ∧
      Tendsto (weakSurvivalProb P X) atTop (nhds 0) ∧
      P {ω | ∀ k : ℕ, 1 ≤ k → walkSum X k ω ≤ 0} = 0 ∧
      (∀ᵐ ω ∂P, (∃ᶠ n in atTop, 0 < walkSum X n ω) ∧ (∃ᶠ n in atTop, walkSum X n ω < 0)) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp : ∀ j : ℕ, MeasurePreserving (X j) P ρ := fun j ↦
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hatom : ∀ a : ℝ, P {ω | X 0 ω = a} = ρ {a} := fun a ↦
    (hmp 0).measure_preimage (measurableSet_singleton a).nullMeasurableSet
  have hp1 : P {ω | X 0 ω = 1} = 1 / 2 := by rw [hatom 1]; simp [ρ]
  have hm1 : P {ω | X 0 ω = -1} = 1 / 2 := by rw [hatom (-1)]; simp [ρ]
  have hnondeg : P {ω | X 0 ω = 0} ≠ 1 := by rw [hatom 0]; simp [ρ]
  have hint : Integrable (X 0) P :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mp
      ((hmp 0).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure id)
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    have h := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := id) aestronglyMeasurable_id
    dsimp only [id_eq, ρ] at h
    rw [(hmp 0).map_eq] at h
    exact h.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  exact ⟨P, X, inferInstance, hind, hident, hp1, hm1, hint, hmean, hnondeg,
    tendsto_weakSurvivalProb_zero_of_integral_eq_zero hind hident hint hmean hnondeg,
    measure_forall_pos_walkSum_le_zero_eq_zero hind hident hint hmean hnondeg,
    frequently_walkSum_pos_and_neg_of_integral_eq_zero hind hident hint hmean hnondeg⟩

/-- **Zero-walk sharpness witness**: on any probability space `(Ω, P)`, the identically-zero walk
`X _ _ = 0` is i.i.d., integrable, and centered (`∫ X 0 = 0`), violating only
`P {ω | X 0 ω = 0} ≠ 1`, yet has `weakSurvivalProb P X n = 1` for every `n : ℕ` and fails to visit
`(0, ∞)` infinitely often almost surely. -/
theorem not_frequently_walkSum_pos_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 0
    iIndepFun X P ∧
      (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
      Integrable (X 0) P ∧
      ∫ ω, X 0 ω ∂P = 0 ∧
      (∀ n : ℕ, weakSurvivalProb P X n = 1) ∧
      ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, 0 < walkSum X n ω) := by
  let X : ℕ → Ω → ℝ := fun _ _ ↦ 0
  have hind : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
      have hr : ∀ i ∈ S, P (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
        have hpre : X i ⁻¹' sets i = Set.univ := by ext ω; simp [X, hall i hi]
        rw [hpre, measure_univ]
      rw [hl, measure_univ, Finset.prod_eq_one hr]
    · push Not at hall
      obtain ⟨j, hjS, hj⟩ := hall
      have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hj (h j hjS)
      have hj0 : P (X j ⁻¹' sets j) = 0 := by
        have hpre : X j ⁻¹' sets j = ∅ := by ext ω; simp [X, hj]
        rw [hpre, measure_empty]
      rw [hl, measure_empty, (Finset.prod_eq_zero (f := fun i ↦ P (X i ⁻¹' sets i)) hjS hj0).symm]
  have hw : ∀ n : ℕ, weakSurvivalProb P X n = 1 := fun n ↦ by
    rw [weakSurvivalProb_def]
    have hset : {ω : Ω | ∀ k ∈ Finset.Icc 1 n, walkSum X k ω ≤ 0} = Set.univ := by
      ext ω; simp [walkSum_def, X]
    rw [hset, probReal_univ]
  refine ⟨hind, fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    integrable_zero Ω ℝ P, integral_zero Ω ℝ, hw, fun hae ↦ ?_⟩
  have hnever : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, 0 < walkSum X n ω :=
    Eventually.of_forall fun ω ↦ by simp [walkSum_def, X]
  have hfalse : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hae, hnever] with _ h1 h2 using h2 h1
  simp [ae_iff] at hfalse

end Witnesses

end ProbabilityTheory
