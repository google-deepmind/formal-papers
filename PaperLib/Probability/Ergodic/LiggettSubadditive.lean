/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Ergodic.LiggettSubadditiveBase
public import PaperLib.Probability.Ergodic.SublinearTracking

import PaperLib.Probability.ExtendedExpectation.Basic
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Liggett's Subadditive Ergodic Theorem: Fekete Limits, $L^1$ Regime, and Witnesses

This module builds on `PaperLib.Probability.Ergodic.LiggettSubadditiveBase` to establish, under
standard Lean axioms:

- Extended and integrable Fekete expectation limits
  (`IsLiggettSubadditiveArray.tendsto_extendedExpectation_div_liggettTimeConstant`,
  `IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div`, and
  `IsLiggettSubadditiveArray.tendsto_integral_div_liggettTimeConstant`).
- Characterization of finiteness (`liggettTimeConstant X P ≠ ⊥ ↔ BddBelow ...`) and real-valued
  almost-sure, expectation, and $L^1(P)$ convergence in the finite-constant integrable regime.
- Concrete nontrivial witnesses on the fair coin-flip Bernoulli shift `(ℕ → Bool, coinFlipMeasure)`
  and on `(Bool, uniformBoolMeasure)` demonstrating:
  1. strict subadditivity with nontrivial finite real limit (`liggettStrictWitnessArray`);
  2. $-\infty$ almost-sure limit under $\mathbb{E}[X_{0,1}^+] < \infty$
     (`liggettNegInfWitnessArray`);
  3. failure of almost-sure constant convergence when diagonal block ergodicity is dropped
     (`liggettNonErgodicArray`).

## Main definitions

- `PaperLib.ProbabilityTheory.liggettStrictWitnessArray`: strictly subadditive array on
  `ℕ → Bool` with `liggettTimeConstant = 1 / 2` and `∫ X 0 1 = 3 / 2`.
- `PaperLib.ProbabilityTheory.liggettNegInfWitnessArray`: deterministic array on `Bool` with
  `X 0 1 ^ + ≡ 0` and `liggettTimeConstant = ⊥`.
- `PaperLib.ProbabilityTheory.liggettNonErgodicArray`: random-slope array on `Bool` satisfying all
  hypotheses of `IsLiggettSubadditiveArray` except diagonal block ergodicity.

## Main results

- Inside `PaperLib.ProbabilityTheory`:
  - `IsLiggettSubadditiveArray.tendsto_extendedExpectation_div_liggettTimeConstant`,
    `IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div`,
    `IsLiggettSubadditiveArray.tendsto_integral_div_liggettTimeConstant`,
    `IsLiggettSubadditiveArray.liggettTimeConstant_ne_bot_iff_bddBelow`.
  - `IsLiggettSubadditiveArray.liggettRealConstant_eq_ciInf`,
    `IsLiggettSubadditiveArray.tendsto_integral_div_liggettRealConstant`,
    `IsLiggettSubadditiveArray.ae_tendsto_div_liggettRealConstant`,
    `IsLiggettSubadditiveArray.tendsto_l1_div_liggettRealConstant`.
- `PaperLib.ProbabilityTheory.ae_tendsto_div_liggettTimeConstant_of_iIndepFun_blocks`,
  `PaperLib.ProbabilityTheory.tendsto_extendedExpectation_div_of_iIndepFun_blocks`,
  `PaperLib.ProbabilityTheory.tendsto_l1_div_liggettRealConstant_of_iIndepFun_blocks`:
  almost-sure, extended expectation, and $L^1(P)$ convergence under mutually independent
  diagonal blocks.
- `PaperLib.ProbabilityTheory.isLiggettSubadditiveArray_liggettStrictWitnessArray`,
  `PaperLib.ProbabilityTheory.integral_liggettStrictWitnessArray_zero`,
  `PaperLib.ProbabilityTheory.liggettExtendedExpectation_liggettStrictWitnessArray_one`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isLiggettSubadditiveArray_strict`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_isLiggettSubadditiveArray_bot`,
  `PaperLib.ProbabilityTheory.liggettNonErgodicArray_add`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_not_constant_limit_without_ergodicity`.

## References

- T. M. Liggett, *An Improved Subadditive Ergodic Theorem*, Ann. Probab. **13** (1985), no. 4,
  1279–1285, `doi:10.1214/aop/1176992811`.
- J. F. C. Kingman, *The Ergodic Theory of Subadditive Stochastic Processes*, J. Roy. Statist. Soc.
  Ser. B **30** (1968), 499–510, `doi:10.1111/j.2517-6161.1968.tb00749.x`.
- U. Krengel, *Ergodic Theorems*, de Gruyter Stud. Math. **6**, Walter de Gruyter, Berlin, 1985,
  `doi:10.1515/9783110844641`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probab. Theory Stoch. Model. **99**,
  Springer, Cham, 2021, `doi:10.1007/978-3-030-61871-1`.
* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter Function MeasureTheory Set _root_.ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

section FeketeAndIntegrableRegime

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}

private lemma liggettExtendedExpectation_subadditive
    (hX : IsLiggettSubadditiveArray X P) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    liggettExtendedExpectation (X 0 (m + n)) P ≤
      liggettExtendedExpectation (X 0 m) P + liggettExtendedExpectation (X 0 n) P := by
  rw [liggettExtendedExpectation_eq_extendedExpectation (hX.integrable_posPart_zero (by omega)),
    liggettExtendedExpectation_eq_extendedExpectation (hX.integrable_posPart_zero hm),
    liggettExtendedExpectation_eq_extendedExpectation (hX.integrable_posPart_zero hn),
    ← (hX.identDistrib_entry m hn).extendedExpectation_eq]
  exact extendedExpectation_le_add (hX.measurable (by omega)).aemeasurable
    (hX.measurable (by omega)).aemeasurable
    (lintegral_ofReal_lt_top_of_integrable_posPart (hX.integrable_posPart_zero hm))
    (lintegral_ofReal_lt_top_of_integrable_posPart (hX.integrable_posPart_entry m hn).1)
    (hX.ae_subadditive hm (by omega))

private lemma liggettExtendedExpectation_mul_le (hX : IsLiggettSubadditiveArray X P)
    {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : liggettExtendedExpectation (X 0 k) P = (a : EReal)) :
    liggettExtendedExpectation (X 0 (m * k)) P ≤ (((m : ℝ) * a : ℝ) : EReal) := by
  induction m with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · simp [ha]
    · have hsub := liggettExtendedExpectation_subadditive hX (Nat.mul_pos hj hk) hk
      rw [Nat.succ_mul]
      refine hsub.trans ?_
      rw [ha]
      refine (add_le_add_left (ih hj) (a : EReal)).trans ?_
      · rw [← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (by push_cast; linarith)

/-- **Extended Fekete Expectation Limit for Liggett Subadditive Arrays.** For any Liggett
subadditive array `X` on `(Ω, P)`, `liggettExtendedExpectation (X 0 n) P / n` converges in
`EReal` as `n → ∞` to `liggettTimeConstant X P`. -/
theorem IsLiggettSubadditiveArray.tendsto_extendedExpectation_div_liggettTimeConstant
    (hX : IsLiggettSubadditiveArray X P) :
    Tendsto (fun n : ℕ ↦ liggettExtendedExpectation (X 0 n) P / (n : EReal)) atTop
      (𝓝 (liggettTimeConstant X P)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun L hL ↦ ?_⟩
  · -- Step 1: Lower bound from the definition of `liggettTimeConstant` as an infimum.
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : liggettTimeConstant X P ≤ liggettExtendedExpectation (X 0 n) P / (n : EReal) := by
      rw [liggettTimeConstant_def]
      have hiInf := iInf_le
        (fun m : ℕ ↦ liggettExtendedExpectation (X 0 (m + 1)) P / ((m + 1 : ℕ) : EReal)) (n - 1)
      rwa [Nat.sub_add_cancel hn] at hiInf
    exact hb.trans_le hle
  · -- Step 2: Choose a real `L₀ ≤ L` strictly above `liggettTimeConstant X P` and witness `K`.
    obtain ⟨L₀, hγL₀, hL₀L⟩ : ∃ L₀ : ℝ, liggettTimeConstant X P < (L₀ : EReal) ∧
        (L₀ : EReal) ≤ L := by
      rcases eq_top_or_lt_top L with rfl | hLt
      · rcases eq_or_ne (liggettTimeConstant X P) ⊥ with hb | hnb
        · rw [hb]; exact ⟨0, EReal.bot_lt_coe 0, le_top⟩
        · lift (liggettTimeConstant X P) to ℝ using ⟨liggettTimeConstant_ne_top X P, hnb⟩ with γ
          exact ⟨γ + 1, EReal.coe_lt_coe_iff.mpr (by linarith), le_top⟩
      · lift L to ℝ using ⟨hLt.ne, ne_bot_of_gt hL⟩; exact ⟨L, hL, le_rfl⟩
    rw [liggettTimeConstant_def, iInf_lt_iff] at hγL₀
    obtain ⟨k₀, hk₀_lt⟩ := hγL₀
    let K : ℕ := k₀ + 1
    have hK : 1 ≤ K := by omega
    have hK_pos : 0 < K := by omega
    rcases eq_or_ne (liggettExtendedExpectation (X 0 K) P) ⊥ with hbotK | hnbK
    · -- Case 2a: `liggettExtendedExpectation (X 0 K) P = ⊥` forces `⊥` for all `n ≥ K + 1`.
      filter_upwards [eventually_ge_atTop (K + 1)] with n hn
      have hsub := liggettExtendedExpectation_subadditive hX hK (by omega : 1 ≤ n - K)
      rw [Nat.add_sub_cancel' (by omega : K ≤ n), hbotK, EReal.bot_add, le_bot_iff] at hsub
      have hn_pos : (0 : EReal) < (n : EReal) := by
        rw [← EReal.coe_natCast, EReal.coe_pos]; exact Nat.cast_pos.mpr (by omega)
      rw [hsub, EReal.bot_div_of_pos_ne_top hn_pos (EReal.natCast_ne_top n)]
      exact (EReal.bot_lt_coe L₀).trans_le hL₀L
    · -- Case 2b: Finite `X 0 K` expectation; bound along each residue class `K * m + r`.
      lift (liggettExtendedExpectation (X 0 K) P) to ℝ using
        ⟨liggettExtendedExpectation_ne_top _ P, hnbK⟩ with a ha
      have ha_div_lt : a / (K : ℝ) < L₀ := by
        rwa [← ha, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_lt_coe_iff] at hk₀_lt
      suffices hev : ∀ᶠ n : ℕ in atTop,
          liggettExtendedExpectation (X 0 n) P / (n : EReal) < (L₀ : EReal) from
        hev.mono fun _ hn ↦ hn.trans_le hL₀L
      refine Filter.Eventually.atTop_of_arithmetic (Nat.ne_of_gt hK_pos) fun r _ ↦ ?_
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · have hlim0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) * a) / ((K * m : ℕ) : ℝ)) atTop
            (𝓝 (a / (K : ℝ))) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Nat.cast_mul]; field_simp [hm0, hK0]
        filter_upwards [eventually_ge_atTop 1, hlim0.eventually (gt_mem_nhds ha_div_lt)]
          with m hm hlt
        rw [Nat.add_zero]
        have hKm_pos : (0 : EReal) < ((K * m : ℕ) : EReal) := by
          rw [← EReal.coe_natCast, EReal.coe_pos]; exact Nat.cast_pos.mpr (Nat.mul_pos hK_pos hm)
        have hmul_le : liggettExtendedExpectation (X 0 (K * m)) P ≤ (((m : ℝ) * a : ℝ) : EReal) :=
          mul_comm K m ▸ liggettExtendedExpectation_mul_le hX hK hm ha.symm
        calc
          liggettExtendedExpectation (X 0 (K * m)) P / ((K * m : ℕ) : EReal)
              ≤ (((m : ℝ) * a : ℝ) : EReal) / ((K * m : ℕ) : EReal) :=
                EReal.div_le_div_right_of_nonneg hKm_pos.le hmul_le
          _ = ((((m : ℝ) * a) / ((K * m : ℕ) : ℝ) : ℝ) : EReal) := by
                rw [← EReal.coe_natCast, ← EReal.coe_div]
          _ < (L₀ : EReal) := EReal.coe_lt_coe_iff.mpr hlt
      · let Cr : ℝ := ∫ ω, max (X 0 r ω) 0 ∂P
        have hlimr : Tendsto (fun m : ℕ ↦ ((m : ℝ) * a + Cr) / ((K * m + r : ℕ) : ℝ)) atTop
            (𝓝 (a / (K : ℝ))) := by
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have htend_real : Tendsto (fun x : ℝ ↦ (a + Cr / x) / ((K : ℝ) + (r : ℝ) / x)) atTop
              (𝓝 ((a + 0) / ((K : ℝ) + 0))) :=
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).div
              (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) (by simp [hK0])
          rw [add_zero, add_zero] at htend_real
          refine (htend_real.comp tendsto_natCast_atTop_atTop).congr' ?_
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul]; field_simp [hm0]
        filter_upwards [eventually_ge_atTop 1, hlimr.eventually (gt_mem_nhds ha_div_lt)]
          with m hm hlt
        have hKmr_pos : (0 : EReal) < ((K * m + r : ℕ) : EReal) := by
          rw [← EReal.coe_natCast, EReal.coe_pos]; exact Nat.cast_pos.mpr (by omega)
        have hmul_le : liggettExtendedExpectation (X 0 (K * m + r)) P ≤
            (((m : ℝ) * a + Cr : ℝ) : EReal) := by
          refine (liggettExtendedExpectation_subadditive hX (Nat.mul_pos hK_pos hm) hr_pos).trans ?_
          rw [EReal.coe_add]
          exact add_le_add (mul_comm K m ▸ liggettExtendedExpectation_mul_le hX hK hm ha.symm)
            (liggettExtendedExpectation_le_integral_posPart (X 0 r) P)
        calc
          liggettExtendedExpectation (X 0 (K * m + r)) P / ((K * m + r : ℕ) : EReal)
              ≤ (((m : ℝ) * a + Cr : ℝ) : EReal) / ((K * m + r : ℕ) : EReal) :=
                EReal.div_le_div_right_of_nonneg hKmr_pos.le hmul_le
          _ = ((((m : ℝ) * a + Cr) / ((K * m + r : ℕ) : ℝ) : ℝ) : EReal) := by
                rw [← EReal.coe_natCast, ← EReal.coe_div]
          _ < (L₀ : EReal) := EReal.coe_lt_coe_iff.mpr hlt

/-- When `X 0 (n + 1)` is `P`-integrable for every `n : ℕ`, `liggettTimeConstant X P` equals
`⨅ n : ℕ, (((∫ ω, X 0 (n + 1) ω ∂P) / (n + 1 : ℝ) : ℝ) : EReal)`. -/
theorem IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div
    (_hX : IsLiggettSubadditiveArray X P) (hint : ∀ n : ℕ, Integrable (X 0 (n + 1)) P) :
    liggettTimeConstant X P =
      ⨅ n : ℕ, (((∫ ω, X 0 (n + 1) ω ∂P) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
  rw [liggettTimeConstant_def]
  exact iInf_congr fun n ↦ by
    rw [liggettExtendedExpectation_eq_coe_integral (hint n), ← EReal.coe_natCast, ← EReal.coe_div]

/-- When `X 0 n` is `P`-integrable for every `n ≥ 1`, the normalized expectations
`((∫ ω, X 0 n ω ∂P) / n : EReal)` converge as `n → ∞` to `liggettTimeConstant X P`. -/
theorem IsLiggettSubadditiveArray.tendsto_integral_div_liggettTimeConstant
    (hX : IsLiggettSubadditiveArray X P) (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P) :
    Tendsto (fun n : ℕ ↦ (((∫ ω, X 0 n ω ∂P) / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (liggettTimeConstant X P)) := by
  refine (IsLiggettSubadditiveArray.tendsto_extendedExpectation_div_liggettTimeConstant hX).congr'
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [liggettExtendedExpectation_eq_coe_integral (hint hn), ← EReal.coe_natCast, ← EReal.coe_div]

/-- In the integrable regime, `liggettTimeConstant X P ≠ ⊥` if and only if the sequence of
normalized expectations `n ↦ (∫ ω, X 0 (n + 1) ω ∂P) / (n + 1)` is bounded below in `ℝ`. -/
theorem IsLiggettSubadditiveArray.liggettTimeConstant_ne_bot_iff_bddBelow
    (hX : IsLiggettSubadditiveArray X P) (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P) :
    liggettTimeConstant X P ≠ ⊥ ↔
      BddBelow (Set.range fun n : ℕ ↦ (∫ ω, X 0 (n + 1) ω ∂P) / ((n + 1 : ℕ) : ℝ)) := by
  rw [IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div hX
    (fun n ↦ hint (by omega))]
  refine ⟨fun hnb ↦ ?_, fun ⟨c, hc⟩ hbot ↦ ?_⟩
  · let γ : ℝ := (⨅ n : ℕ, (((∫ ω, X 0 (n + 1) ω ∂P) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)).toReal
    have hγ : (γ : EReal) = _ := EReal.coe_toReal
      ((iInf_le (fun n : ℕ ↦ (((∫ ω, X 0 (n + 1) ω ∂P) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
        0).trans_lt (EReal.coe_lt_top _)).ne hnb
    exact ⟨γ, fun _ ⟨n, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mp (hγ ▸ iInf_le _ n)⟩
  · exact not_le_of_gt (EReal.bot_lt_coe c)
      (hbot ▸ le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr (hc ⟨n, rfl⟩))

/-- In the integrable finite-constant regime, `liggettRealConstant X P` equals the real infimum
`⨅ n : ℕ, (∫ ω, X 0 (n + 1) ω ∂P) / (n + 1)`. -/
theorem IsLiggettSubadditiveArray.liggettRealConstant_eq_ciInf
    (hX : IsLiggettSubadditiveArray X P) (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P)
    (hbot : liggettTimeConstant X P ≠ ⊥) :
    liggettRealConstant X P = ⨅ n : ℕ, (∫ ω, X 0 (n + 1) ω ∂P) / ((n + 1 : ℕ) : ℝ) := by
  have hbdd := (IsLiggettSubadditiveArray.liggettTimeConstant_ne_bot_iff_bddBelow hX hint).mp hbot
  have hcoe : ((liggettRealConstant X P : ℝ) : EReal) = liggettTimeConstant X P :=
    EReal.coe_toReal (liggettTimeConstant_ne_top X P) hbot
  rw [IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div hX
    (fun n ↦ hint (by omega))] at hcoe
  exact le_antisymm (le_ciInf fun n ↦ EReal.coe_le_coe_iff.mp (hcoe ▸ iInf_le _ n))
    (EReal.coe_le_coe_iff.mp (hcoe ▸ le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd n)))

/-- **Real Fekete Expectation Convergence in the Integrable Finite-Constant Regime.** -/
theorem IsLiggettSubadditiveArray.tendsto_integral_div_liggettRealConstant
    (hX : IsLiggettSubadditiveArray X P) (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P)
    (hbot : liggettTimeConstant X P ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂P) / (n : ℝ)) atTop (𝓝 (liggettRealConstant X P)) := by
  have hcoe := EReal.coe_toReal (liggettTimeConstant_ne_top X P) hbot
  have ht := IsLiggettSubadditiveArray.tendsto_integral_div_liggettTimeConstant hX hint
  rwa [← hcoe, EReal.tendsto_coe] at ht

/-- **Real Almost-Sure Convergence in Liggett's Subadditive Ergodic Theorem.** On a probability
space, if `X` is a Liggett subadditive array with `liggettTimeConstant X P ≠ ⊥`, then
`X 0 n ω / n → liggettRealConstant X P` in `ℝ` for `P`-almost every `ω`. -/
theorem IsLiggettSubadditiveArray.ae_tendsto_div_liggettRealConstant [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) (hbot : liggettTimeConstant X P ≠ ⊥) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop (𝓝 (liggettRealConstant X P)) := by
  have hcoe := EReal.coe_toReal (liggettTimeConstant_ne_top X P) hbot
  filter_upwards [hX.ae_tendsto_div_liggettTimeConstant] with ω hω
  rwa [← hcoe, EReal.tendsto_coe] at hω

/-- **$L^1$ Convergence in Liggett's Subadditive Ergodic Theorem.** On a probability space, if
`X` is a Liggett subadditive array such that `X 0 n` is `P`-integrable for every `n ≥ 1` and
`liggettTimeConstant X P ≠ ⊥`, then `X 0 n / n` converges to `liggettRealConstant X P` in
$L^1(P)$. -/
theorem IsLiggettSubadditiveArray.tendsto_l1_div_liggettRealConstant [IsProbabilityMeasure P]
    (hX : IsLiggettSubadditiveArray X P) (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P)
    (hbot : liggettTimeConstant X P ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - liggettRealConstant X P| ∂P) atTop
      (𝓝 0) := by
  let γ : ℝ := liggettRealConstant X P
  let μ_pos : ℝ := ∫ ω, max (X 0 1 ω) 0 ∂P
  -- Step 1: Apply the `L¹` mean ergodic theorem to the unit positive parts `max (X j (j + 1)) 0`.
  have herg_l1 : Tendsto
      (fun n : ℕ ↦
        ∫ ω, |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, max (X j (j + 1) ω) 0 - μ_pos| ∂P)
      atTop (𝓝 0) := by
    have hcesaro := (hX.isErgodicProcess_blocks Nat.one_pos).tendsto_l1_cesaro_integral
      (f := fun x : ℝ ↦ max x 0) (measurable_id.max measurable_const)
      (by simpa using hX.integrable_posPart_one)
    simpa only [Nat.mul_one, Nat.zero_mul, μ_pos] using hcesaro
  -- Step 2: Prove `∫ (X 0 n / n - γ)⁺ → 0` by truncating at `B = μ_pos + |γ|`.
  let D_pos : ℕ → Ω → ℝ := fun n ω ↦ max (X 0 n ω / (n : ℝ) - γ) 0
  let B : ℝ := μ_pos + |γ|
  have hB_nn : 0 ≤ B := add_nonneg (integral_nonneg fun _ ↦ le_max_right _ _) (abs_nonneg γ)
  have htrunc_tendsto : Tendsto (fun n : ℕ ↦ ∫ ω, min (D_pos n ω) B ∂P) atTop (𝓝 0) := by
    have hae_zero : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ min (D_pos n ω) B) atTop (𝓝 0) := by
      filter_upwards [IsLiggettSubadditiveArray.ae_tendsto_div_liggettRealConstant hX hbot]
        with ω hω
      have htend_Dpos : Tendsto (fun n : ℕ ↦ D_pos n ω) atTop (𝓝 (max (γ - γ) 0)) :=
        (hω.sub tendsto_const_nhds).max tendsto_const_nhds
      rw [sub_self, max_self] at htend_Dpos
      have htend_min : Tendsto (fun n : ℕ ↦ min (D_pos n ω) B) atTop (𝓝 (min 0 B)) :=
        htend_Dpos.min (tendsto_const_nhds (x := B))
      rwa [min_eq_left hB_nn] at htend_min
    have hmeas_seq : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ min (D_pos n ω) B) P := fun n ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · rw [show (fun ω : Ω ↦ min (D_pos 0 ω) B) = fun _ ↦ min (max (-γ) 0) B by ext; simp [D_pos]]
        exact aestronglyMeasurable_const
      · exact (((((hX.measurable hn).div_const (n : ℝ)).sub measurable_const).max
          measurable_const).min measurable_const).aestronglyMeasurable
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ : Ω ↦ B) hmeas_seq (integrable_const B)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) hB_nn)]
        exact min_le_right _ _)
      hae_zero
  have hD_pos_tendsto : Tendsto (fun n : ℕ ↦ ∫ ω, D_pos n ω ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ le_max_right _ _)
      ?_ (by simpa only [add_zero] using htrunc_tendsto.add herg_l1)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hD_int : Integrable (D_pos n) P :=
      (((hint hn).div_const (n : ℝ)).sub (integrable_const γ)).sup (integrable_const 0)
    have hmin_int : Integrable (fun ω ↦ min (D_pos n ω) B) P := hD_int.inf (integrable_const B)
    have herr_int : Integrable
        (fun ω ↦ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, max (X j (j + 1) ω) 0 - μ_pos|) P :=
      (((integrable_finsetSum (Finset.range n) fun j _ ↦ (integrable_posPart_unit hX j).1).const_mul
        (n : ℝ)⁻¹).sub (integrable_const μ_pos)).norm
    rw [← integral_add hmin_int herr_int]
    refine integral_mono_ae hD_int (hmin_int.add herr_int) ?_
    filter_upwards [ae_le_sum_unit hX hn] with ω hsum_le
    let A : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, max (X j (j + 1) ω) 0
    have hX_le_A : X 0 n ω / (n : ℝ) ≤ A := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)) (inv_nonneg.mpr hn_pos.le)
    have hD_le : D_pos n ω ≤ B + |A - μ_pos| :=
      max_le (by dsimp only [B]; linarith [le_abs_self (A - μ_pos), neg_le_abs γ])
        (add_nonneg hB_nn (abs_nonneg _))
    change D_pos n ω ≤ min (D_pos n ω) B + |A - μ_pos|
    rcases le_total (D_pos n ω) B with hleB | hgeB
    · rw [min_eq_left hleB]; linarith [abs_nonneg (A - μ_pos)]
    · rw [min_eq_right hgeB]; exact hD_le
  -- Step 3: Combine `|u| = 2 u⁺ - u` with expectation convergence `∫ (X 0 n / n - γ) → 0`.
  have hexp_diff_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ ω, (X 0 n ω / (n : ℝ) - γ) ∂P) atTop (𝓝 0) := by
    have htend_diff : Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂P) / (n : ℝ) - γ) atTop (𝓝 (γ - γ)) :=
      (IsLiggettSubadditiveArray.tendsto_integral_div_liggettRealConstant hX hint hbot).sub
        tendsto_const_nhds
    rw [sub_self] at htend_diff
    refine htend_diff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_sub ((hint hn).div_const (n : ℝ)) (integrable_const γ), integral_div,
      integral_const, probReal_univ, one_smul]
  have hlin : Tendsto
      (fun n : ℕ ↦ 2 * (∫ ω, D_pos n ω ∂P) - ∫ ω, (X 0 n ω / (n : ℝ) - γ) ∂P) atTop (𝓝 0) := by
    simpa using (hD_pos_tendsto.const_mul 2).sub hexp_diff_tendsto
  refine hlin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hdiff_int : Integrable (fun ω ↦ X 0 n ω / (n : ℝ) - γ) P :=
    ((hint hn).div_const (n : ℝ)).sub (integrable_const γ)
  have hD_int : Integrable (D_pos n) P := hdiff_int.sup (integrable_const 0)
  have h2D : 2 * ∫ ω, D_pos n ω ∂P = ∫ ω, 2 * D_pos n ω ∂P := (integral_const_mul 2 _).symm
  rw [h2D, ← integral_sub (hD_int.const_mul 2) hdiff_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.sub_apply, D_pos]
  rcases le_total 0 (X 0 n ω / (n : ℝ) - γ) with h0 | h0
  · rw [abs_of_nonneg h0, max_eq_left h0]; ring
  · rw [abs_of_nonpos h0, max_eq_right h0]; ring

end FeketeAndIntegrableRegime

section IndependentBlocks

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}

/-- Almost-sure convergence in Liggett's subadditive ergodic theorem when diagonal block processes
`j ↦ X (j * k) ((j + 1) * k)` (`k > 0`) are mutually independent under `P`. -/
theorem ae_tendsto_div_liggettTimeConstant_of_iIndepFun_blocks [IsProbabilityMeasure P]
    (hmeas : ∀ {m n : ℕ}, m < n → Measurable (X m n))
    (hint : Integrable (fun ω ↦ max (X 0 1 ω) 0) P)
    (hsub : ∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω)
    (hrow : ∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P)
    (hindep : ∀ k : ℕ, 0 < k → iIndepFun (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop
        (𝓝 (liggettTimeConstant X P)) :=
  (IsLiggettSubadditiveArray.of_iIndepFun_blocks hmeas hint hsub hrow
    hindep).ae_tendsto_div_liggettTimeConstant

/-- Extended Fekete expectation convergence when diagonal block processes
`j ↦ X (j * k) ((j + 1) * k)` (`k > 0`) are mutually independent under `P`. -/
theorem tendsto_extendedExpectation_div_of_iIndepFun_blocks [IsProbabilityMeasure P]
    (hmeas : ∀ {m n : ℕ}, m < n → Measurable (X m n))
    (hint : Integrable (fun ω ↦ max (X 0 1 ω) 0) P)
    (hsub : ∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω)
    (hrow : ∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P)
    (hindep : ∀ k : ℕ, 0 < k → iIndepFun (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P) :
    Tendsto (fun n : ℕ ↦ liggettExtendedExpectation (X 0 n) P / (n : EReal)) atTop
      (𝓝 (liggettTimeConstant X P)) :=
  IsLiggettSubadditiveArray.tendsto_extendedExpectation_div_liggettTimeConstant
    (IsLiggettSubadditiveArray.of_iIndepFun_blocks hmeas hint hsub hrow hindep)

/-- $L^1(P)$ convergence in the integrable finite-constant regime when diagonal block processes
`j ↦ X (j * k) ((j + 1) * k)` (`k > 0`) are mutually independent under `P`. -/
theorem tendsto_l1_div_liggettRealConstant_of_iIndepFun_blocks [IsProbabilityMeasure P]
    (hmeas : ∀ {m n : ℕ}, m < n → Measurable (X m n))
    (hint : ∀ {n : ℕ}, 1 ≤ n → Integrable (X 0 n) P)
    (hsub : ∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ ω ∂P, X 0 n ω ≤ X 0 m ω + X m n ω)
    (hrow : ∀ m : ℕ,
      Measure.map (fun ω (k : ℕ) ↦ X m (m + (k + 1)) ω) P =
        Measure.map (fun ω (k : ℕ) ↦ X 0 (k + 1) ω) P)
    (hindep : ∀ k : ℕ, 0 < k → iIndepFun (fun j ω ↦ X (j * k) ((j + 1) * k) ω) P)
    (hbot : liggettTimeConstant X P ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - liggettRealConstant X P| ∂P) atTop
      (𝓝 0) :=
  IsLiggettSubadditiveArray.tendsto_l1_div_liggettRealConstant
    (IsLiggettSubadditiveArray.of_iIndepFun_blocks hmeas
      ((hint le_rfl).sup (integrable_const 0)) hsub hrow hindep)
    hint hbot

end IndependentBlocks

section Witnesses

/-- Strictly subadditive benchmark array on `ℕ → Bool` under `coinFlipMeasure`:
`liggettStrictWitnessArray m n ω = ∑ j ∈ Finset.Ico m n, (if ω j then 1 else 0) + (1 : ℝ)` when
`m < n` (and `0` otherwise). Every `1`-step entry has expectation `3 / 2`, while the `n`-step
normalized expectation `(∫ X 0 n) / n = 1 / 2 + 1 / n` converges strictly from above to `1 / 2`. -/
@[expose] def liggettStrictWitnessArray (m n : ℕ) (ω : ℕ → Bool) : ℝ :=
  if m < n then (∑ j ∈ Finset.Ico m n, if ω j then (1 : ℝ) else 0) + 1 else 0

/-- Definitional expansion of `liggettStrictWitnessArray`. -/
lemma liggettStrictWitnessArray_def (m n : ℕ) (ω : ℕ → Bool) :
    liggettStrictWitnessArray m n ω =
      if m < n then (∑ j ∈ Finset.Ico m n, if ω j then (1 : ℝ) else 0) + 1 else 0 := rfl

/-- Pointwise evaluation of `liggettStrictWitnessArray`. -/
lemma liggettStrictWitnessArray_apply (m n : ℕ) (ω : ℕ → Bool) :
    liggettStrictWitnessArray m n ω =
      if m < n then (∑ j ∈ Finset.Ico m n, if ω j then (1 : ℝ) else 0) + 1 else 0 := rfl

/-- Evaluation of `liggettStrictWitnessArray m n ω` when `m < n`. -/
@[simp]
theorem liggettStrictWitnessArray_of_lt {m n : ℕ} (hmn : m < n) (ω : ℕ → Bool) :
    liggettStrictWitnessArray m n ω =
      (∑ j ∈ Finset.Ico m n, if ω j then (1 : ℝ) else 0) + 1 := by
  simp [liggettStrictWitnessArray_def, hmn]

/-- Vanishing of `liggettStrictWitnessArray m n ω` when `n ≤ m`. -/
@[simp]
theorem liggettStrictWitnessArray_of_le {m n : ℕ} (hmn : n ≤ m) (ω : ℕ → Bool) :
    liggettStrictWitnessArray m n ω = 0 := by
  simp [liggettStrictWitnessArray_def, not_lt.mpr hmn]

/-- Measurability of `liggettStrictWitnessArray m n`. -/
@[fun_prop]
theorem measurable_liggettStrictWitnessArray {m n : ℕ} :
    Measurable (liggettStrictWitnessArray m n) := by
  by_cases hmn : m < n
  · rw [show liggettStrictWitnessArray m n =
        fun ω ↦ (∑ j ∈ Finset.Ico m n, if ω j then (1 : ℝ) else 0) + 1 by
      ext ω; exact liggettStrictWitnessArray_of_lt hmn ω]
    exact (Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const).add measurable_const
  · rw [show liggettStrictWitnessArray m n = fun _ ↦ 0 by
      ext ω; exact liggettStrictWitnessArray_of_le (not_lt.mp hmn) ω]
    exact measurable_const

private lemma coinFlipMeasure_shift_iterate_mp (m : ℕ) :
    MeasurePreserving (fun (ω : ℕ → Bool) (k : ℕ) ↦ ω (m + k))
      coinFlipMeasure coinFlipMeasure := by
  rw [coinFlipMeasure_def]
  have hmp : MeasurePreserving ((TauCeti.Probability.shift Bool)^[m])
      (Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure))
      (Measure.infinitePi (fun _ : ℕ ↦ uniformBoolMeasure)) :=
    (Measure.ergodic_shift_infinitePi_const uniformBoolMeasure).toMeasurePreserving.iterate m
  have heq : ((TauCeti.Probability.shift Bool)^[m]) =
      fun (ω : ℕ → Bool) (k : ℕ) ↦ ω (m + k) := by
    ext ω k
    rw [TauCeti.Probability.shift_iterate_apply, add_comm]
  rwa [← heq]

private lemma iIndepFun_blocks_coinFlip (k : ℕ) (hk : 0 < k)
    {φ : (Fin k → Bool) → ℝ} (hφ_meas : Measurable φ) :
    iIndepFun (fun j (ω : ℕ → Bool) ↦ φ (fun i : Fin k ↦ ω (j * k + i.val))) coinFlipMeasure := by
  let g : ℕ → (ℕ → Bool) → (Fin k → Bool) := fun j ω i ↦ ω (j * k + i.val)
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (j * k + i.val)
  let e : (ℕ × Fin k) ≃ ℕ :=
    ⟨fun p ↦ p.1 * k + p.2.val, fun n ↦ ⟨n / k, ⟨n % k, Nat.mod_lt n hk⟩⟩,
      fun ⟨j, i⟩ ↦ by
        ext <;> dsimp
        · rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt, zero_add]
        · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt],
      fun n ↦ by dsimp; rw [Nat.div_add_mod']⟩
  let μ : Measure (ℕ → Fin k → Bool) :=
    Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Fin k ↦ uniformBoolMeasure))
  let f_prod : (ℕ → Fin k → Bool) ≃ᵐ (ℕ × Fin k → Bool) :=
    (MeasurableEquiv.piCurry (fun _ _ ↦ Bool)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.sigmaEquivProd ℕ (Fin k)))
  have hμ_f : μ.map f_prod = Measure.infinitePi (fun _ : ℕ × Fin k ↦ uniformBoolMeasure) := by
    have h_uncurry := iIndepFun_uncurry_infinitePi'
      (μ := fun (_ : ℕ) (_ : Fin k) ↦ uniformBoolMeasure)
      (X := fun _ _ b ↦ b) (fun _ _ ↦ measurable_id)
    have h_map := h_uncurry.map_fun_eq_infinitePi_map
      (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    have h_eval : ∀ p : ℕ × Fin k,
        μ.map (fun u : ℕ → Fin k → Bool ↦ u p.1 p.2) = uniformBoolMeasure := fun p ↦ by
      have hcomp_eval : (fun u : ℕ → Fin k → Bool ↦ u p.1 p.2) =
          (fun v : Fin k → Bool ↦ v p.2) ∘ (fun u : ℕ → Fin k → Bool ↦ u p.1) := rfl
      rw [hcomp_eval, ← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    rw [show (fun p : ℕ × Fin k ↦ μ.map (fun u : ℕ → Fin k → Bool ↦ u p.1 p.2)) =
        fun _ ↦ uniformBoolMeasure from funext h_eval] at h_map
    rw [show (⇑f_prod : (ℕ → Fin k → Bool) → ℕ × Fin k → Bool) =
        fun ω (i : ℕ × Fin k) ↦ ω i.1 i.2 from rfl]
    dsimp only [μ]
    exact h_map
  have h_law : coinFlipMeasure.map (fun ω j ↦ g j ω) = μ := by
    have h_e_law : coinFlipMeasure.map (fun ω (p : ℕ × Fin k) ↦ ω (e p)) =
        Measure.infinitePi (fun _ : ℕ × Fin k ↦ uniformBoolMeasure) := by
      rw [coinFlipMeasure_def, Measure.map_infinitePi_infinitePi_of_inj e.injective]
    have h_id_e : f_prod ∘ (fun (ω : ℕ → Bool) (j : ℕ) (i : Fin k) ↦ g j ω i) =
        fun ω (p : ℕ × Fin k) ↦ ω (e p) := by ext ω p; rfl
    exact f_prod.map_measurableEquiv_injective (by
      rw [Measure.map_map f_prod.measurable (Measurable.of_eval hg_meas), h_id_e, h_e_law,
        hμ_f])
  have hind_blocks : iIndepFun g coinFlipMeasure := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map hg_meas).mpr ?_
    have hmap_j : ∀ j, coinFlipMeasure.map (g j) =
        Measure.infinitePi (fun _ : Fin k ↦ uniformBoolMeasure) := fun j ↦ by
      rw [coinFlipMeasure_def, Measure.map_infinitePi_infinitePi_of_inj]
      intro a b hab
      have hidx : j * k + a.val = j * k + b.val := hab
      exact Fin.ext (by omega)
    rw [show (fun j ↦ coinFlipMeasure.map (g j)) =
        fun _ ↦ Measure.infinitePi (fun _ : Fin k ↦ uniformBoolMeasure) from funext hmap_j]
    exact h_law
  exact hind_blocks.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)

/-- Every `liggettStrictWitnessArray` satisfies `IsLiggettSubadditiveArray` under
`coinFlipMeasure`. -/
theorem isLiggettSubadditiveArray_liggettStrictWitnessArray :
    IsLiggettSubadditiveArray liggettStrictWitnessArray coinFlipMeasure := by
  refine IsLiggettSubadditiveArray.of_iIndepFun_blocks
    (fun {m n} _ ↦ measurable_liggettStrictWitnessArray) ?_ ?_ ?_ ?_
  · refine Integrable.of_bound
      ((measurable_liggettStrictWitnessArray).max measurable_const).aestronglyMeasurable
      2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, liggettStrictWitnessArray_def, ite_eq_left Nat.one_pos]
    simp only [Nat.Ico_zero_eq_range, Finset.sum_range_one]
    split_ifs <;> norm_num
  · intro m n hm hmn
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [liggettStrictWitnessArray_def, hm.trans hmn, hm, hmn, ↓reduceIte]
    rw [← Finset.sum_Ico_consecutive (fun j ↦ if ω j then (1 : ℝ) else 0) hm.le hmn.le]
    linarith
  · intro m
    have hmp := coinFlipMeasure_shift_iterate_mp m
    have h0_meas : Measurable (fun (ω : ℕ → Bool) (k : ℕ) ↦
        liggettStrictWitnessArray 0 (k + 1) ω) :=
      Measurable.of_eval fun _ ↦ measurable_liggettStrictWitnessArray
    have hcomp : (fun (ω : ℕ → Bool) (k : ℕ) ↦ liggettStrictWitnessArray m (m + (k + 1)) ω) =
        (fun (ω : ℕ → Bool) (k : ℕ) ↦ liggettStrictWitnessArray 0 (k + 1) ω) ∘
          (fun ω r ↦ ω (m + r)) := by
      ext ω k
      have hlt : m < m + (k + 1) := by omega
      simp only [Function.comp_apply, liggettStrictWitnessArray_def, hlt, Nat.zero_lt_succ,
        ↓reduceIte]
      congr 1
      have hsum := Finset.sum_Ico_add (fun r ↦ if ω r then (1 : ℝ) else 0) 0 (k + 1) m
      simpa only [zero_add, add_comm m] using hsum.symm
    rw [hcomp, ← Measure.map_map h0_meas hmp.measurable, hmp.map_eq]
  · intro k hk
    let φ : (Fin k → Bool) → ℝ := fun v ↦ (∑ i : Fin k, if v i then (1 : ℝ) else 0) + 1
    have hφ : Measurable φ :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
          measurable_const measurable_const).add measurable_const
    have hblocks := iIndepFun_blocks_coinFlip k hk hφ
    have heq : (fun j (ω : ℕ → Bool) ↦ liggettStrictWitnessArray (j * k) ((j + 1) * k) ω) =
        fun j ω ↦ φ (fun i : Fin k ↦ ω (j * k + i.val)) := by
      ext j ω
      have hlt : j * k < (j + 1) * k := by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hk
      simp only [liggettStrictWitnessArray_def, hlt, ↓reduceIte, φ]
      congr 1
      have hIco_eq : Finset.Ico (j * k) ((j + 1) * k) =
          Finset.image (fun r : ℕ ↦ j * k + r) (Finset.range k) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hlo, hhi⟩; rw [Nat.succ_mul] at hhi; exact ⟨n - j * k, by omega, by omega⟩
        · rintro ⟨r, hr, rfl⟩; rw [Nat.succ_mul]; omega
      rw [hIco_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine (Finset.sum_bij (fun (i : Fin k) _ ↦ i.val)
        (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rwa [heq]

private lemma integrable_liggettStrictWitnessArray_zero (n : ℕ) :
    Integrable (liggettStrictWitnessArray 0 (n + 1)) coinFlipMeasure :=
  Integrable.of_bound measurable_liggettStrictWitnessArray.aestronglyMeasurable
    ((n + 1 : ℕ) + 1 : ℝ) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, liggettStrictWitnessArray_def, ite_eq_left (Nat.succ_pos n)]
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 0 (n + 1), (if ω j then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      have hsum_le : ∑ j ∈ Finset.Ico 0 (n + 1), (if ω j then (1 : ℝ) else 0) ≤
          ((n + 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.Ico 0 (n + 1), (if ω j then (1 : ℝ) else 0)
            ≤ ∑ _ ∈ Finset.Ico 0 (n + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = ((n + 1 : ℕ) : ℝ) := by simp
      rw [abs_of_nonneg (by linarith)]
      linarith)

/-- Exact `n`-step expectation `(n : ℝ) / 2 + 1` for `liggettStrictWitnessArray 0 n` (`n ≥ 1`),
giving `∫ ω, liggettStrictWitnessArray 0 1 ω ∂coinFlipMeasure = 3 / 2`. -/
theorem integral_liggettStrictWitnessArray_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, liggettStrictWitnessArray 0 n ω ∂coinFlipMeasure = (n : ℝ) / 2 + 1 := by
  have hlt : 0 < n := by omega
  have heq : liggettStrictWitnessArray 0 n =
      fun ω ↦ (∑ j ∈ Finset.range n, if ω j then (1 : ℝ) else 0) + 1 := by
    ext ω; simp [hlt, Nat.Ico_zero_eq_range]
  have hint_j : ∀ j : ℕ, Integrable (fun ω : ℕ → Bool ↦ if ω j then (1 : ℝ) else 0)
      coinFlipMeasure := fun j ↦
    Integrable.of_bound
      (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  have hint_val : ∀ j : ℕ, ∫ ω, (if ω j then (1 : ℝ) else 0) ∂coinFlipMeasure = 1 / 2 := fun j ↦ by
    let ψ : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else 0
    have hmap : coinFlipMeasure.map (fun ω : ℕ → Bool ↦ ω j) = uniformBoolMeasure := by
      rw [coinFlipMeasure_def, Measure.infinitePi_map_eval]
    have hm : Measurable ψ := Measurable.of_discrete
    have h_int := integral_map (μ := coinFlipMeasure) (φ := fun ω : ℕ → Bool ↦ ω j)
      (measurable_pi_apply j).aemeasurable hm.aestronglyMeasurable
    rw [hmap] at h_int
    change ∫ ω, ψ (ω j) ∂coinFlipMeasure = 1 / 2
    rw [← h_int, integral_fintype (f := ψ) (μ := uniformBoolMeasure) Integrable.of_finite,
      Fintype.sum_bool]
    dsimp only [ψ]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_zero, mul_one, add_zero,
      measureReal_def, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [heq, integral_add (integrable_finsetSum _ fun j _ ↦ hint_j j) (integrable_const 1),
    integral_finsetSum _ fun j _ ↦ hint_j j, integral_const, probReal_univ, one_smul]
  simp_rw [hint_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Extended expectation
`liggettExtendedExpectation (liggettStrictWitnessArray 0 1) coinFlipMeasure` equals
`((3 / 2 : ℝ) : EReal)`. -/
theorem liggettExtendedExpectation_liggettStrictWitnessArray_one :
    liggettExtendedExpectation (liggettStrictWitnessArray 0 1) coinFlipMeasure =
      ((3 / 2 : ℝ) : EReal) := by
  rw [liggettExtendedExpectation_eq_coe_integral (integrable_liggettStrictWitnessArray_zero 0),
    integral_liggettStrictWitnessArray_zero le_rfl]
  norm_num

/-- **Strict subadditivity witness (`liggettTimeConstant = 1/2`, `E[X 0 1] = 3/2`).**
`liggettStrictWitnessArray` is a nontrivial, strictly subadditive Liggett array on `ℕ → Bool`
under `coinFlipMeasure` whose time constant is `(1 / 2 : ℝ)`, strictly smaller than
`∫ X 0 1 = 3 / 2`. -/
theorem exists_nontrivial_isLiggettSubadditiveArray_strict :
    ∃ (X : ℕ → ℕ → (ℕ → Bool) → ℝ),
      IsLiggettSubadditiveArray X coinFlipMeasure ∧
        (∀ m n ω, 0 < m → m < n → X 0 n ω < X 0 m ω + X m n ω) ∧
        liggettTimeConstant X coinFlipMeasure = ((1 / 2 : ℝ) : EReal) ∧
        ((1 / 2 : ℝ) : EReal) < liggettExtendedExpectation (X 0 1) coinFlipMeasure := by
  refine ⟨liggettStrictWitnessArray, isLiggettSubadditiveArray_liggettStrictWitnessArray,
    ?_, ?_, ?_⟩
  · intro m n ω hm hmn
    simp only [liggettStrictWitnessArray_def, hm.trans hmn, hm, hmn, ↓reduceIte]
    rw [← Finset.sum_Ico_consecutive (fun j ↦ if ω j then (1 : ℝ) else 0) hm.le hmn.le]
    linarith
  · rw [IsLiggettSubadditiveArray.liggettTimeConstant_eq_iInf_integral_div
      isLiggettSubadditiveArray_liggettStrictWitnessArray integrable_liggettStrictWitnessArray_zero]
    refine le_antisymm ?_ ?_
    · by_cases hbot : (⨅ n : ℕ, (((∫ ω, liggettStrictWitnessArray 0 (n + 1) ω ∂coinFlipMeasure) /
          ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) = ⊥
      · rw [hbot]; exact bot_le
      · have hnt : (⨅ n : ℕ, (((∫ ω, liggettStrictWitnessArray 0 (n + 1) ω ∂coinFlipMeasure) /
            ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) ≠ ⊤ :=
          ((iInf_le (fun n : ℕ ↦
            (((∫ ω, liggettStrictWitnessArray 0 (n + 1) ω ∂coinFlipMeasure) /
              ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) 0).trans_lt (EReal.coe_lt_top _)).ne
        lift (⨅ n : ℕ, (((∫ ω, liggettStrictWitnessArray 0 (n + 1) ω ∂coinFlipMeasure) /
            ((n + 1 : ℕ) : ℝ) : ℝ) : EReal)) to ℝ using ⟨hnt, hbot⟩ with γ hγ
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let n : ℕ := Nat.ceil (1 / ε)
        have hceil_lt : 1 / ε < (n : ℝ) + 1 := by linarith [Nat.le_ceil (1 / ε)]
        have hle_eps : 1 / ((n + 1 : ℕ) : ℝ) ≤ ε := by
          rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hε]
          exact_mod_cast hceil_lt.le
        have hle_n : γ ≤ (∫ ω, liggettStrictWitnessArray 0 (n + 1) ω ∂coinFlipMeasure) /
            ((n + 1 : ℕ) : ℝ) :=
          EReal.coe_le_coe_iff.mp (hγ ▸ iInf_le _ n)
        rw [integral_liggettStrictWitnessArray_zero (Nat.succ_le_succ (Nat.zero_le n))] at hle_n
        have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsplit : (((n + 1 : ℕ) : ℝ) / 2 + 1) / ((n + 1 : ℕ) : ℝ) =
            1 / 2 + 1 / ((n + 1 : ℕ) : ℝ) := by field_simp [hn0]
        linarith
    · refine le_iInf fun n ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [integral_liggettStrictWitnessArray_zero (Nat.succ_le_succ (Nat.zero_le n))]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hn_pos]
      linarith
  · rw [liggettExtendedExpectation_liggettStrictWitnessArray_one, EReal.coe_lt_coe_iff]
    norm_num

/-- **Divergence to `-∞` witness under `E[X 0 1 ^ +] < ∞`.**
`liggettNegInfWitnessArray m n ω = -((n - m : ℕ) : ℝ)^2` when `m < n` (and `0` otherwise) on
`(Bool, uniformBoolMeasure)` is a deterministic Liggett subadditive array whose positive part is
identically `0` (hence integrable), whose `n`-step average diverges to `-∞`, and whose time
constant is `⊥`. -/
@[expose] def liggettNegInfWitnessArray (m n : ℕ) (_ω : Bool) : ℝ :=
  if m < n then -(((n - m : ℕ) : ℝ) ^ 2) else 0

/-- Definitional expansion of `liggettNegInfWitnessArray`. -/
lemma liggettNegInfWitnessArray_def (m n : ℕ) (ω : Bool) :
    liggettNegInfWitnessArray m n ω = if m < n then -(((n - m : ℕ) : ℝ) ^ 2) else 0 := rfl

/-- Pointwise evaluation of `liggettNegInfWitnessArray`. -/
lemma liggettNegInfWitnessArray_apply (m n : ℕ) (ω : Bool) :
    liggettNegInfWitnessArray m n ω = if m < n then -(((n - m : ℕ) : ℝ) ^ 2) else 0 := rfl

/-- Evaluation of `liggettNegInfWitnessArray m n ω` when `m < n`. -/
@[simp]
theorem liggettNegInfWitnessArray_of_lt {m n : ℕ} (hmn : m < n) (ω : Bool) :
    liggettNegInfWitnessArray m n ω = -(((n - m : ℕ) : ℝ) ^ 2) := by
  simp [liggettNegInfWitnessArray_def, hmn]

/-- Vanishing of `liggettNegInfWitnessArray m n ω` when `n ≤ m`. -/
@[simp]
theorem liggettNegInfWitnessArray_of_le {m n : ℕ} (hmn : n ≤ m) (ω : Bool) :
    liggettNegInfWitnessArray m n ω = 0 := by
  simp [liggettNegInfWitnessArray_def, not_lt.mpr hmn]

/-- Measurability of `liggettNegInfWitnessArray m n`. -/
@[fun_prop]
theorem measurable_liggettNegInfWitnessArray {m n : ℕ} :
    Measurable (liggettNegInfWitnessArray m n) :=
  measurable_const

private lemma isLiggettSubadditiveArray_liggettNegInfWitnessArray :
    IsLiggettSubadditiveArray liggettNegInfWitnessArray uniformBoolMeasure := by
  refine IsLiggettSubadditiveArray.of_iIndepFun_blocks
    (fun {m n} _ ↦ measurable_const) ?_ ?_ ?_ ?_
  · rw [show (fun ω : Bool ↦ max (liggettNegInfWitnessArray 0 1 ω) 0) = fun _ ↦ 0 by
      ext; simp]
    exact integrable_zero _ _ _
  · intro m n hm hmn
    refine Eventually.of_forall fun _ ↦ ?_
    simp only [liggettNegInfWitnessArray_def, hm.trans hmn, hm, hmn, ↓reduceIte, Nat.sub_zero]
    have hcast : ((m : ℝ) + ((n - m : ℕ) : ℝ)) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' hmn.le
    nlinarith [sq_nonneg ((m : ℝ) - ((n - m : ℕ) : ℝ))]
  · intro m
    congr 1
    ext _ k
    simp
  · intro k hk
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s _
    have hconst_b : ∀ j (b : Bool),
        liggettNegInfWitnessArray (j * k) ((j + 1) * k) b = -(((k : ℝ)) ^ 2) := fun j b ↦ by
      have hlt : j * k < (j + 1) * k := by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hk
      rw [liggettNegInfWitnessArray_def, ite_eq_left hlt, Nat.succ_mul, Nat.add_sub_cancel_left]
    by_cases hmem : ∀ j ∈ S, -(((k : ℝ)) ^ 2) ∈ s j
    · have hpre : ∀ j ∈ S,
          (fun (b : Bool) ↦ liggettNegInfWitnessArray (j * k) ((j + 1) * k) b) ⁻¹' s j =
            Set.univ := fun j hj ↦ by
        ext b; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        rw [hconst_b]; exact hmem j hj
      have hinter : (⋂ j ∈ S,
          (fun b : Bool ↦ liggettNegInfWitnessArray (j * k) ((j + 1) * k) b) ⁻¹' s j) =
          Set.univ := by
        ext b; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        intro j hj; rw [hconst_b]; exact hmem j hj
      rw [hinter, measure_univ]
      refine (Finset.prod_eq_one fun j hj ↦ ?_).symm
      rw [hpre j hj, measure_univ]
    · push Not at hmem
      obtain ⟨j₀, hj₀, hj₀_mem⟩ := hmem
      have hempty :
          (fun b : Bool ↦ liggettNegInfWitnessArray (j₀ * k) ((j₀ + 1) * k) b) ⁻¹' s j₀ =
            ∅ := by
        ext b; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rw [hconst_b]; exact hj₀_mem
      have hinter :
          (⋂ j ∈ S, (fun b : Bool ↦ liggettNegInfWitnessArray (j * k) ((j + 1) * k) b) ⁻¹'
            s j) = ∅ :=
        Set.eq_empty_of_subset_empty (Set.biInter_subset_of_mem hj₀ |>.trans hempty.subset)
      rw [hinter, measure_empty, Finset.prod_eq_zero hj₀ (by rw [hempty, measure_empty])]

/-- `liggettNegInfWitnessArray` is a Liggett subadditive array with `liggettTimeConstant = ⊥`. -/
theorem exists_nontrivial_isLiggettSubadditiveArray_bot :
    ∃ (X : ℕ → ℕ → Bool → ℝ),
      IsLiggettSubadditiveArray X uniformBoolMeasure ∧
        liggettTimeConstant X uniformBoolMeasure = ⊥ ∧
        ∀ ω : Bool, Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 ⊥) := by
  refine ⟨liggettNegInfWitnessArray, isLiggettSubadditiveArray_liggettNegInfWitnessArray, ?_, ?_⟩
  · rw [eq_bot_iff, liggettTimeConstant_def]
    by_contra hnb
    have hnb' : ⊥ < ⨅ n : ℕ,
        liggettExtendedExpectation (liggettNegInfWitnessArray 0 (n + 1)) uniformBoolMeasure /
          ((n + 1 : ℕ) : EReal) :=
      bot_lt_iff_ne_bot.mpr (fun hb ↦ hnb (hb.le))
    have hnt : (⨅ n : ℕ,
        liggettExtendedExpectation (liggettNegInfWitnessArray 0 (n + 1)) uniformBoolMeasure /
          ((n + 1 : ℕ) : EReal)) ≠ ⊤ := by
      have h0 := iInf_le (fun n : ℕ ↦
        liggettExtendedExpectation (liggettNegInfWitnessArray 0 (n + 1)) uniformBoolMeasure /
          ((n + 1 : ℕ) : EReal)) 0
      exact (h0.trans_lt (by
        simpa using (liggettExtendedExpectation_ne_top
          (liggettNegInfWitnessArray 0 1) uniformBoolMeasure).lt_top)).ne
    lift (⨅ n : ℕ,
        liggettExtendedExpectation (liggettNegInfWitnessArray 0 (n + 1)) uniformBoolMeasure /
          ((n + 1 : ℕ) : EReal)) to ℝ using ⟨hnt, hnb'.ne'⟩ with γ hγ
    let n : ℕ := Nat.ceil (max (-γ) 0) + 1
    have hn_gt : -γ < ((n + 1 : ℕ) : ℝ) := by
      have hceil_le : -γ ≤ (Nat.ceil (max (-γ) 0) : ℝ) := (le_max_left (-γ) 0).trans (Nat.le_ceil _)
      have hceil_lt : (Nat.ceil (max (-γ) 0) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        dsimp only [n]; push_cast; linarith
      exact hceil_le.trans_lt hceil_lt
    have hle_n := iInf_le (fun m : ℕ ↦
      liggettExtendedExpectation (liggettNegInfWitnessArray 0 (m + 1)) uniformBoolMeasure /
        ((m + 1 : ℕ) : EReal)) n
    have hint_n : Integrable (liggettNegInfWitnessArray 0 (n + 1)) uniformBoolMeasure :=
      Integrable.of_finite
    have hval : ∫ ω, liggettNegInfWitnessArray 0 (n + 1) ω ∂uniformBoolMeasure =
        -(((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [show liggettNegInfWitnessArray 0 (n + 1) = fun _ ↦ -(((n + 1 : ℕ) : ℝ) ^ 2) by
        ext; simp]
      rw [integral_const, probReal_univ, one_smul]
    rw [← hγ, liggettExtendedExpectation_eq_coe_integral hint_n, hval, ← EReal.coe_natCast,
      ← EReal.coe_div, EReal.coe_le_coe_iff] at hle_n
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiv : -(((n + 1 : ℕ) : ℝ) ^ 2) / ((n + 1 : ℕ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      field_simp [hn0]
    rw [hdiv] at hle_n
    linarith
  · intro ω
    have hlim_real : Tendsto (fun n : ℕ ↦ -((n : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ ↦ ((liggettNegInfWitnessArray 0 n ω / (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
        fun n : ℕ ↦ ((-((n : ℝ)) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < n := by omega
      simp only [liggettNegInfWitnessArray_def, hpos, ↓reduceIte, Nat.sub_zero]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 1
      field_simp [hn0]
    exact (EReal.tendsto_coe_atBot.comp hlim_real).congr' heq.symm

/-- **Non-ergodic sharpness witness.** On `(Bool, uniformBoolMeasure)`,
`liggettNonErgodicArray m n b = (n - m : ℝ) * (if b then 1 else -1)` satisfies every hypothesis of
`IsLiggettSubadditiveArray` except diagonal block ergodicity, yet `X 0 n b / n` converges to
`1` on `{true}` and `-1` on `{false}` (each of measure `1 / 2`), so no deterministic constant `γ`
can be its almost-sure limit. -/
@[expose] def liggettNonErgodicArray (m n : ℕ) (b : Bool) : ℝ :=
  if m < n then ((n - m : ℕ) : ℝ) * (if b then 1 else -1) else 0

/-- Definitional expansion of `liggettNonErgodicArray`. -/
lemma liggettNonErgodicArray_def (m n : ℕ) (b : Bool) :
    liggettNonErgodicArray m n b =
      if m < n then ((n - m : ℕ) : ℝ) * (if b then 1 else -1) else 0 := rfl

/-- Pointwise evaluation of `liggettNonErgodicArray`. -/
lemma liggettNonErgodicArray_apply (m n : ℕ) (b : Bool) :
    liggettNonErgodicArray m n b =
      if m < n then ((n - m : ℕ) : ℝ) * (if b then 1 else -1) else 0 := rfl

/-- Evaluation of `liggettNonErgodicArray m n b` when `m < n`. -/
@[simp]
theorem liggettNonErgodicArray_of_lt {m n : ℕ} (hmn : m < n) (b : Bool) :
    liggettNonErgodicArray m n b = ((n - m : ℕ) : ℝ) * (if b then 1 else -1) := by
  simp [liggettNonErgodicArray_def, hmn]

/-- Vanishing of `liggettNonErgodicArray m n b` when `n ≤ m`. -/
@[simp]
theorem liggettNonErgodicArray_of_le {m n : ℕ} (hmn : n ≤ m) (b : Bool) :
    liggettNonErgodicArray m n b = 0 := by
  simp [liggettNonErgodicArray_def, not_lt.mpr hmn]

/-- Measurability of `liggettNonErgodicArray m n`. -/
@[fun_prop]
theorem measurable_liggettNonErgodicArray {m n : ℕ} :
    Measurable (liggettNonErgodicArray m n) :=
  Measurable.of_discrete

/-- Exact additivity `liggettNonErgodicArray 0 n b = liggettNonErgodicArray 0 m b +
liggettNonErgodicArray m n b` for `0 < m < n`. -/
theorem liggettNonErgodicArray_add {m n : ℕ} (hm : 0 < m) (hmn : m < n) (b : Bool) :
    liggettNonErgodicArray 0 n b =
      liggettNonErgodicArray 0 m b + liggettNonErgodicArray m n b := by
  simp only [liggettNonErgodicArray_def, hm.trans hmn, hm, hmn, ↓reduceIte, Nat.sub_zero]
  have hcast : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_cancel' hmn.le
  rw [← hcast, add_mul]

/-- When diagonal block ergodicity is dropped, almost-sure convergence to a deterministic constant
can fail even when strict stationarity, integrability, subadditivity, and row invariance hold. -/
theorem exists_nontrivial_not_constant_limit_without_ergodicity :
    ∃ (X : ℕ → ℕ → Bool → ℝ),
      (∀ {m n : ℕ}, m < n → Measurable (X m n)) ∧
      Integrable (fun b ↦ max (X 0 1 b) 0) uniformBoolMeasure ∧
      (∀ {m n : ℕ}, 0 < m → m < n → ∀ᵐ b ∂uniformBoolMeasure, X 0 n b ≤ X 0 m b + X m n b) ∧
      (∀ m : ℕ,
        Measure.map (fun b (k : ℕ) ↦ X m (m + (k + 1)) b) uniformBoolMeasure =
          Measure.map (fun b (k : ℕ) ↦ X 0 (k + 1) b) uniformBoolMeasure) ∧
      (∀ k : ℕ, 0 < k →
        IsStationaryProcess (fun j b ↦ X (j * k) ((j + 1) * k) b) uniformBoolMeasure) ∧
      ¬ ∃ γ : EReal, ∀ᵐ b ∂uniformBoolMeasure,
        Tendsto (fun n : ℕ ↦ ((X 0 n b / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 γ) := by
  refine ⟨liggettNonErgodicArray, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; exact Measurable.of_discrete
  · exact Integrable.of_finite
  · intro m n hm hmn
    exact Eventually.of_forall fun b ↦ (liggettNonErgodicArray_add hm hmn b).le
  · intro m
    congr 1
    ext b k
    simp
  · intro k hk
    have hconst : (fun j (b : Bool) ↦ liggettNonErgodicArray (j * k) ((j + 1) * k) b) =
        fun _ b ↦ (k : ℝ) * (if b then 1 else -1) := by
      ext j b
      have hlt : j * k < (j + 1) * k := by rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hk
      rw [liggettNonErgodicArray, ite_eq_left hlt, Nat.succ_mul, Nat.add_sub_cancel_left]
    rw [hconst]
    exact ⟨fun _ ↦ Measurable.of_discrete.aemeasurable,
      ⟨TauCeti.Probability.measurable_shift, by
        have hpath : TauCeti.Probability.pathLaw uniformBoolMeasure
            (fun _ (b : Bool) ↦ (k : ℝ) * (if b then 1 else -1)) =
            uniformBoolMeasure.map (fun b ↦ fun _ : ℕ ↦ (k : ℝ) * (if b then 1 else -1)) := rfl
        rw [hpath, Measure.map_map TauCeti.Probability.measurable_shift
          (Measurable.of_eval fun _ ↦ Measurable.of_discrete)]
        rfl⟩⟩
  · rintro ⟨γ, hγ⟩
    have ht : Tendsto (fun n : ℕ ↦ ((liggettNonErgodicArray 0 n true / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((1 : ℝ) : EReal)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < n := by omega
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hpos, hn0]
    have hf : Tendsto (fun n : ℕ ↦ ((liggettNonErgodicArray 0 n false / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((-1 : ℝ) : EReal)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < n := by omega
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hpos, hn0]
    have hmem : ∀ b : Bool, Tendsto
        (fun n : ℕ ↦ ((liggettNonErgodicArray 0 n b / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 γ) := by
      intro b
      by_contra hnb
      have h0 : uniformBoolMeasure {b} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hnb) (ae_iff.mp hγ)
      have hpos : uniformBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := uniformBoolMeasure_singleton b
      rw [hpos] at h0
      norm_num at h0
    have hγ_true : γ = ((1 : ℝ) : EReal) := tendsto_nhds_unique (hmem true) ht
    have hγ_false : γ = ((-1 : ℝ) : EReal) := tendsto_nhds_unique (hmem false) hf
    rw [hγ_true, EReal.coe_eq_coe_iff] at hγ_false
    norm_num at hγ_false

end Witnesses

end

end PaperLib.ProbabilityTheory
