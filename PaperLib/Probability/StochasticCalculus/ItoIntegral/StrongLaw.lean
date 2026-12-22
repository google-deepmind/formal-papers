module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli

/-!
# Strong Law of Large Numbers for Bounded Brownian Itô Integrals

This module establishes the almost-sure strong law of large numbers `t⁻¹ ∫₀^t H_s dW_s → 0` as
`t → ∞` for uniformly bounded predictable integrands `H` driven by a continuous pre-Brownian
motion `W` on an arbitrary raw filtration `ℱ` (without right-continuity or null-completion
hypotheses):
1. `TauCeti.Probability.IsFilteredPreBrownianReal.ae_tendsto_inv_mul_itoIntegral_zero_of_bdd`:
   almost-sure convergence `hW.itoIntegral H t.toNNReal ω / t → 0` as `t → ∞` whenever `H` is
   `BrownianIntegrable ℱ P` and uniformly bounded (`|H s ω| ≤ K`).
2. `TauCeti.Probability.IsFilteredPreBrownianReal.ae_tendsto_inv_mul_localItoIntegral_zero_of_bdd`:
   the corresponding strong law for the localized Brownian Itô integral `hW.localItoIntegral H`
   whenever `H` is `IsStronglyPredictable ℱ` and uniformly bounded.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.ae_tendsto_inv_mul_itoIntegral_zero_of_bdd`
* `TauCeti.Probability.IsFilteredPreBrownianReal.ae_tendsto_inv_mul_localItoIntegral_zero_of_bdd`

## References

* Jiaxun Li, Yanni Xiao, *Analysis of a stochastic SIR model with media effects*,
  arXiv:2309.08126 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section StrongLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

private lemma brownianIntegrable_of_bound [IsFiniteMeasure P]
    (hH : IsStronglyPredictable ℱ H) {K : ℝ} (hK : ∀ s ω, |H s ω| ≤ K) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hK p.1 p.2)

private lemma ae_eventually_sSup_itoIntegral_lt
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {K : ℝ} (hK : ∀ s ω, |H s ω| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 ((m ^ 2 : ℕ) : ℝ≥0)) <
        ε * (m : ℝ) ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let T (m : ℕ) : ℝ≥0 := ((m ^ 2 : ℕ) : ℝ≥0)
  let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 (T m))
  let A (m : ℕ) : Set Ω := {ω | ε * (m : ℝ) ^ 2 ≤ S m ω}
  have hS_lp (m : ℕ) : MemLp (S m) 2 P := hW.memLp_sSup_abs_itoIntegral hc hH (T m)
  have hS_sq_le (m : ℕ) : ∫ ω, S m ω ^ 2 ∂P ≤ 4 * K ^ 2 * (m : ℝ) ^ 2 := by
    have hdoob := hW.integral_sq_sSup_abs_itoIntegral_le hc hH (T m)
    have hH_lp : MemLp (Function.uncurry H) 2 ((timeMeasure (T m)).prod P) :=
      hH.memLp_timeMeasure (T m)
    have hprod : ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure (T m)).prod P) ≤ K ^ 2 * (m : ℝ) ^ 2 := by
      have hle : (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ≤ fun _ ↦ K ^ 2 := fun p ↦ by
        calc (H p.1 p.2) ^ 2 = |H p.1 p.2| ^ 2 := (sq_abs _).symm
          _ ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hK p.1 p.2) 2
      have hmeas : ((timeMeasure (T m)).prod P).real Set.univ = (m : ℝ) ^ 2 := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
          mul_one, ENNReal.coe_toReal]
        dsimp only [T]; push_cast; ring
      calc ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure (T m)).prod P)
          ≤ ∫ _ : ℝ≥0 × Ω, K ^ 2 ∂((timeMeasure (T m)).prod P) :=
            integral_mono hH_lp.integrable_sq (integrable_const _) hle
        _ = K ^ 2 * (m : ℝ) ^ 2 := by
            rw [integral_const, smul_eq_mul, hmeas, mul_comm]
    linarith
  have hAm_le {m : ℕ} (hm : 1 ≤ m) :
      P (A m) ≤ ENNReal.ofReal ((4 * K ^ 2 / ε ^ 2) * (1 / (m : ℝ) ^ 2)) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hc_pos : 0 < ε ^ 2 * (m : ℝ) ^ 4 := by positivity
    have hsub : A m ⊆ {ω | ε ^ 2 * (m : ℝ) ^ 4 ≤ S m ω ^ 2} := fun ω hω ↦ by
      change ε * (m : ℝ) ^ 2 ≤ S m ω at hω
      change ε ^ 2 * (m : ℝ) ^ 4 ≤ S m ω ^ 2
      have hsq : (ε * (m : ℝ) ^ 2) ^ 2 ≤ S m ω ^ 2 := pow_le_pow_left₀ (by positivity) hω 2
      linarith [show (ε * (m : ℝ) ^ 2) ^ 2 = ε ^ 2 * (m : ℝ) ^ 4 by ring]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ sq_nonneg _) (hS_lp m).integrable_sq (ε ^ 2 * (m : ℝ) ^ 4)
    have hmul : (ε ^ 2 * (m : ℝ) ^ 4) * P.real (A m) ≤ 4 * K ^ 2 * (m : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
        (hmarkov.trans (hS_sq_le m))
    have hreal : P.real (A m) ≤ (4 * K ^ 2 / ε ^ 2) * (1 / (m : ℝ) ^ 2) := by
      calc P.real (A m) ≤ (4 * K ^ 2 * (m : ℝ) ^ 2) / (ε ^ 2 * (m : ℝ) ^ 4) :=
            (le_div_iff₀' hc_pos).mpr hmul
        _ = (4 * K ^ 2 / ε ^ 2) * (1 / (m : ℝ) ^ 2) := by field_simp
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreal
  let b (m : ℕ) : ℝ := if m = 0 then 1 else (4 * K ^ 2 / ε ^ 2) * (1 / (m : ℝ) ^ 2)
  have hb_nn (m : ℕ) : 0 ≤ b m := by
    dsimp only [b]; split_ifs with hm
    · exact zero_le_one
    · positivity
  have hb_sum : Summable b := by
    have hbase : Summable (fun m : ℕ ↦ (4 * K ^ 2 / ε ^ 2) * (1 / (m : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
    refine (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr hbase |>.congr fun m ↦ ?_)
    simp [b]
  have htsum_ne_top : (∑' m : ℕ, P (A m)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum (g := fun m ↦ ENNReal.ofReal (b m)) fun m ↦ ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum]
      exact ENNReal.ofReal_ne_top
    · dsimp only [b]; split_ifs with hm
      · simpa only [ENNReal.ofReal_one] using prob_le_one
      · exact hAm_le (Nat.one_le_iff_ne_zero.mpr hm)
  have hbc : ∀ᵐ ω ∂P, ω ∈ (limsup A atTop)ᶜ :=
    compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero htsum_ne_top)
  filter_upwards [hbc] with ω hω
  rw [Set.mem_compl_iff, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
  simp only [Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists,
    ge_iff_le] at hω
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := hω
  exact ⟨N, fun m hm ↦ lt_of_not_ge fun hle ↦ hN m hm hle⟩

/-- **Strong law of large numbers for bounded Brownian Itô integrals**: if `H` is
`BrownianIntegrable ℱ P` and uniformly bounded (`|H s ω| ≤ K`), then
`t⁻¹ ∫₀^t H_s dW_s → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_inv_mul_itoIntegral_zero_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (K : ℝ)
    (hK : ∀ s ω, |H s ω| ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.itoIntegral H t.toNNReal ω / t) atTop (𝓝 0) := by
  have hae_eps : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
      sSup ((fun t ↦ |hW.itoIntegral H t ω|) '' Set.Icc 0 ((m ^ 2 : ℕ) : ℝ≥0)) <
        (1 / ((k : ℝ) + 1)) * (m : ℝ) ^ 2 :=
    ae_all_iff.mpr fun k ↦
      hW.ae_eventually_sSup_itoIntegral_lt hc hH hK (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  filter_upwards [hW.ae_continuous_itoIntegral hc hH, hae_eps] with ω hω_cont hω_ev
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have h4ε_lt : 4 * ε < δ := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hδ] at hk
    dsimp only [ε]
    rw [mul_one_div, div_lt_iff₀ hk_pos]
    linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hω_ev k)
  let N : ℕ := max M₀ 2
  refine ⟨(N : ℝ) ^ 2, fun t ht ↦ ?_⟩
  have hN2 : 2 ≤ N := le_max_right M₀ 2
  have hNM₀ : M₀ ≤ N := le_max_left M₀ 2
  have ht_ge_four : (4 : ℝ) ≤ t := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2
      nlinarith
    exact h4.trans ht
  have ht_pos : 0 < t := by linarith
  let m : ℕ := Nat.sqrt ⌊t⌋₊ + 1
  have hm_ge_N : N ≤ Nat.sqrt ⌊t⌋₊ :=
    Nat.le_sqrt.mpr (Nat.le_floor (by push_cast; nlinarith [ht]))
  have hm_ge_M₀ : M₀ ≤ m := hNM₀.trans (hm_ge_N.trans (Nat.le_succ _))
  have hm_ge_two : 2 ≤ m := hN2.trans (hm_ge_N.trans (Nat.le_succ _))
  have hm1_sq_le_t : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ t := by
    have hsq : ((m - 1) ^ 2 : ℕ) ≤ ⌊t⌋₊ := by
      simpa only [m, Nat.add_sub_cancel, sq] using Nat.sqrt_le ⌊t⌋₊
    calc ((m - 1 : ℕ) : ℝ) ^ 2 = (((m - 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊t⌋₊ : ℝ) := Nat.cast_le.mpr hsq
      _ ≤ t := Nat.floor_le ht_pos.le
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    linarith
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := hm1_pos.ne'
  have hm1_sq_pos : 0 < ((m - 1 : ℕ) : ℝ) ^ 2 := by positivity
  have ht_le_m_sq : t ≤ ((m ^ 2 : ℕ) : ℝ) := by
    have hlt : ⌊t⌋₊ + 1 ≤ m ^ 2 :=
      Nat.succ_le_of_lt (by simpa only [m, sq] using Nat.lt_succ_sqrt ⌊t⌋₊)
    calc t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
      _ = ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((m ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
  have hm_sq_le : (m : ℝ) ^ 2 ≤ 4 * ((m - 1 : ℕ) : ℝ) ^ 2 := by
    have hlin : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
    nlinarith
  have hmem : t.toNNReal ∈ Set.Icc 0 ((m ^ 2 : ℕ) : ℝ≥0) := by
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht_pos.le, NNReal.coe_natCast]
    exact ht_le_m_sq
  have hbdd : BddAbove ((fun s ↦ |hW.itoIntegral H s ω|) '' Set.Icc 0 ((m ^ 2 : ℕ) : ℝ≥0)) :=
    (isCompact_Icc.image hω_cont.abs).bddAbove
  have hI_le : |hW.itoIntegral H t.toNNReal ω| ≤ ε * (m : ℝ) ^ 2 :=
    (le_csSup hbdd ⟨t.toNNReal, hmem, rfl⟩).trans (hM₀ m hm_ge_M₀).le
  calc dist (hW.itoIntegral H t.toNNReal ω / t) 0
      = |hW.itoIntegral H t.toNNReal ω| / t := by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos]
    _ ≤ (ε * (m : ℝ) ^ 2) / t := div_le_div_of_nonneg_right hI_le ht_pos.le
    _ ≤ (ε * (m : ℝ) ^ 2) / ((m - 1 : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hm1_sq_pos hm1_sq_le_t
    _ ≤ (ε * (4 * ((m - 1 : ℕ) : ℝ) ^ 2)) / ((m - 1 : ℕ) : ℝ) ^ 2 := by
          gcongr
    _ = 4 * ε := by field_simp
    _ < δ := h4ε_lt

/-- **Strong law of large numbers for bounded localized Brownian Itô integrals**: if `H` is
strongly predictable (`IsStronglyPredictable ℱ H`) and uniformly bounded (`|H s ω| ≤ K`), then
`t⁻¹ ∫₀^t H_s dW_s → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_inv_mul_localItoIntegral_zero_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : IsStronglyPredictable ℱ H) (K : ℝ)
    (hK : ∀ s ω, |H s ω| ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.localItoIntegral H t.toNNReal ω / t) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_of_bound hH hK
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi,
    hW.ae_tendsto_inv_mul_itoIntegral_zero_of_bdd hc hH_bi K hK] with ω hω_eq hω_lim
  exact hω_lim.congr fun t ↦ by rw [hω_eq t.toNNReal]

end StrongLaw

end TauCeti.Probability.IsFilteredPreBrownianReal

end
end
