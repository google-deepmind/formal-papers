module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Strong Law of Large Numbers for Continuous `L²` Martingales and Itô Integrals

This module establishes the continuous-time strong law of large numbers for sample-path continuous
`L²` martingales with at most linear second-moment growth, together with specializations to the
Brownian Itô integral, localized Itô integral, and filtered Brownian motion itself:

1. **Martingale strong law (`MeasureTheory.Martingale.ae_tendsto_div_zero_of_integral_sq_le`)**:
   if `M` is an a.s. continuous `L²(P)` martingale on a finite measure space satisfying
   `∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then dyadic Doob `L²` maximal
   estimates on `[0, 2 ^ (k + 1)]` combined with Borel–Cantelli yield `M t ω / t → 0` as
   `t → ∞` almost surely (in both `ℝ≥0` and `ℝ` time parameterizations).
2. **Bounded predictable integrands (`ProbabilityTheory.brownianIntegrable_of_ae_bound`)**: a
   strongly predictable process satisfying `∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B` on a finite measure
   space is `BrownianIntegrable`, with
   `∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ B ^ 2 * T * P(Ω)`.
3. **Itô-integral and Brownian strong laws**: specializations of the martingale strong law to
   `IsFilteredPreBrownianReal.itoIntegral`, `IsFilteredPreBrownianReal.localItoIntegral`, and
   the driving filtered Brownian motion `W` (`W_t / t → 0` a.s.).
4. **Canonical Wiener space corollary**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`,
   `gluedWienerProcess` satisfies `W_t / t → 0` almost surely in both `ℝ≥0` and `ℝ` time.

## Main declarations

* `MeasureTheory.Martingale.ae_tendsto_nnreal_div_zero_of_integral_sq_le`,
  `MeasureTheory.Martingale.ae_tendsto_div_zero_of_integral_sq_le`
* `ProbabilityTheory.brownianIntegrable_of_ae_bound`,
  `TauCeti.BrownianIntegrable.integral_sq_timeMeasure_prod_le_of_ae_bound`
* `TauCeti.Probability.IsFilteredPreBrownianReal`:
  `ae_tendsto_nnreal_itoIntegral_div_zero_of_integral_sq_le`,
  `ae_tendsto_itoIntegral_div_zero_of_integral_sq_le`,
  `ae_tendsto_nnreal_itoIntegral_div_zero_of_ae_bound`,
  `ae_tendsto_itoIntegral_div_zero_of_ae_bound`,
  `ae_tendsto_nnreal_localItoIntegral_div_zero_of_integral_sq_le`,
  `ae_tendsto_localItoIntegral_div_zero_of_integral_sq_le`,
  `ae_tendsto_nnreal_localItoIntegral_div_zero_of_ae_bound`,
  `ae_tendsto_localItoIntegral_div_zero_of_ae_bound`,
  `ae_tendsto_nnreal_div_zero`, `ae_tendsto_div_zero`
* `ProbabilityTheory.gluedWienerProcess_ae_tendsto_nnreal_div_zero`,
  `ProbabilityTheory.gluedWienerProcess_ae_tendsto_div_zero`

## References

* Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia, *A comparative study of three
  mathematical approaches applied to the reversal of AMR*, arXiv:2411.05235 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

private lemma tendsto_toNNReal_atTop : Tendsto Real.toNNReal atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ hx ↦ by simpa using Real.toNNReal_mono hx⟩

private lemma tendsto_real_div_zero_of_nnreal {f : ℝ≥0 → ℝ}
    (hf : Tendsto (fun t : ℝ≥0 ↦ f t / (t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ f t.toNNReal / t) atTop (𝓝 0) :=
  (hf.comp tendsto_toNNReal_atTop).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal t ht])

/-! ### Strong law of large numbers for continuous `L²` martingales -/

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma ae_eventually_sSup_abs_dyadic_lt (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hMT : ∀ T : ℝ≥0, MemLp (M T) 2 P)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 ((2 : ℝ≥0) ^ (k + 1))) < (3 / 2 : ℝ) ^ k := by
  let S (k : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 ((2 : ℝ≥0) ^ (k + 1)))
  let A (k : ℕ) : Set Ω := {ω | (3 / 2 : ℝ) ^ k ≤ S k ω}
  have hS_nn (k : ℕ) (ω : Ω) : 0 ≤ S k ω := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hA_le (k : ℕ) :
      P.real (A k) ≤ 4 * C₀ * (4 / 9 : ℝ) ^ k + 8 * C₁ * (8 / 9 : ℝ) ^ k := by
    let T : ℝ≥0 := (2 : ℝ≥0) ^ (k + 1)
    have hS_mem : MemLp (S k) 2 P := hM.memLp_sSup_abs_Icc hc T (hMT T)
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ sq_nonneg (S k ω)) hS_mem.integrable_sq (((3 / 2 : ℝ) ^ k) ^ 2)
    have hA_eq : A k = {ω | ((3 / 2 : ℝ) ^ k) ^ 2 ≤ S k ω ^ 2} := by
      ext ω
      change (3 / 2 : ℝ) ^ k ≤ S k ω ↔ ((3 / 2 : ℝ) ^ k) ^ 2 ≤ S k ω ^ 2
      exact (sq_le_sq₀ (by positivity) (hS_nn k ω)).symm
    have hdoob : ∫ ω, S k ω ^ 2 ∂P ≤ 4 * C₀ + 8 * C₁ * (2 : ℝ) ^ k := by
      have h1 := hM.integral_sq_sSup_abs_Icc_le hc T (hMT T)
      have h2 := hsq T
      have hT : (T : ℝ) = 2 * (2 : ℝ) ^ k := by
        simp [T, pow_succ']
      rw [hT] at h2
      linarith
    have hpos : (0 : ℝ) < ((3 / 2 : ℝ) ^ k) ^ 2 := by positivity
    rw [hA_eq]
    have hdiv := (le_div_iff₀' hpos).mpr (h_markov.trans hdoob)
    refine hdiv.trans_eq ?_
    have h32 : ((3 / 2 : ℝ) ^ k) ^ 2 = (9 / 4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h32]
    have h49 : ((9 / 4 : ℝ) ^ k)⁻¹ = (4 / 9 : ℝ) ^ k := by
      rw [← inv_pow, inv_div]
    have h29 : (2 : ℝ) ^ k / (9 / 4 : ℝ) ^ k = (8 / 9 : ℝ) ^ k := by
      rw [← div_pow]
      norm_num
    calc (4 * C₀ + 8 * C₁ * (2 : ℝ) ^ k) / (9 / 4 : ℝ) ^ k
        = 4 * C₀ * ((9 / 4 : ℝ) ^ k)⁻¹ + 8 * C₁ * ((2 : ℝ) ^ k / (9 / 4 : ℝ) ^ k) := by ring
      _ = 4 * C₀ * (4 / 9 : ℝ) ^ k + 8 * C₁ * (8 / 9 : ℝ) ^ k := by rw [h49, h29]
  let g (k : ℕ) : ℝ≥0 :=
    4 * C₀.toNNReal * (4 / 9 : ℝ≥0) ^ k + 8 * C₁.toNNReal * (8 / 9 : ℝ≥0) ^ k
  have hg_sum : Summable g := by
    have h1 : Summable (fun k : ℕ ↦ 4 * C₀.toNNReal * (4 / 9 : ℝ≥0) ^ k) :=
      (NNReal.summable_geometric (by norm_num : (4 / 9 : ℝ≥0) < 1)).mul_left _
    have h2 : Summable (fun k : ℕ ↦ 8 * C₁.toNNReal * (8 / 9 : ℝ≥0) ^ k) :=
      (NNReal.summable_geometric (by norm_num : (8 / 9 : ℝ≥0) < 1)).mul_left _
    exact h1.add h2
  have hP_le (k : ℕ) : P (A k) ≤ (g k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (A k)), ← measureReal_def]
    have hg_coe : ((g k : ℝ≥0) : ℝ) =
        4 * C₀ * (4 / 9 : ℝ) ^ k + 8 * C₁ * (8 / 9 : ℝ) ^ k := by
      simp [g, Real.coe_toNNReal _ hC₀, Real.coe_toNNReal _ hC₁]
    exact (ENNReal.ofReal_le_ofReal (hA_le k)).trans_eq
      (by rw [← hg_coe, ENNReal.ofReal_coe_nnreal])
  have htsum_ne_top : ∑' k, P (A k) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr hg_sum) (tsum_le_tsum hP_le)
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  exact hω.mono fun k hk ↦ lt_of_not_ge hk

/-- **Strong law of large numbers for continuous `L²` martingales (`ℝ≥0` time)**: if `M` is an a.s.
continuous `L²(P)` martingale on a finite measure space satisfying
`∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then `M t ω / t → 0` as `t → ∞`
`P`-almost surely. -/
theorem ae_tendsto_nnreal_div_zero_of_integral_sq_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hMT : ∀ T : ℝ≥0, MemLp (M T) 2 P)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hc, hM.ae_eventually_sSup_abs_dyadic_lt hc hMT hC₀ hC₁ hsq] with ω hω_cont hω_ev
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlog : Tendsto (fun t : ℝ≥0 ↦ Nat.log 2 ⌊(t : ℝ)⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨(2 : ℝ≥0) ^ K, fun t ht ↦
      Nat.le_log_of_pow_le one_lt_two (Nat.le_floor (by exact_mod_cast ht))⟩
  have hpow : Tendsto (fun t : ℝ≥0 ↦ (3 / 4 : ℝ) ^ (Nat.log 2 ⌊(t : ℝ)⌋₊)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hlog
  refine squeeze_zero' (.of_forall fun t ↦ norm_nonneg _) ?_ hpow
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hω_ev
  refine eventually_atTop.mpr ⟨(2 : ℝ≥0) ^ k₀, fun t ht ↦ ?_⟩
  let m : ℕ := ⌊(t : ℝ)⌋₊
  let k : ℕ := Nat.log 2 m
  have hm_ge : 2 ^ k₀ ≤ m := Nat.le_floor (by exact_mod_cast ht)
  have hm_ne : m ≠ 0 := Nat.ne_zero_of_lt (lt_of_lt_of_le (pow_pos (by decide) k₀) hm_ge)
  have hk_ge : k₀ ≤ k := Nat.le_log_of_pow_le one_lt_two hm_ge
  have hk_low : (2 : ℝ) ^ k ≤ (t : ℝ) := by
    have h1 : (2 ^ k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm_ne
    exact h1.trans (Nat.floor_le t.coe_nonneg)
  have hk_high : t ≤ (2 : ℝ≥0) ^ (k + 1) := by
    have h1 : m + 1 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two m)
    have h2 : (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
    have h3 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
    exact NNReal.coe_le_coe.mp (h2.le.trans h3)
  have hbdd : BddAbove ((fun u ↦ |M u ω|) '' Set.Icc 0 ((2 : ℝ≥0) ^ (k + 1))) :=
    (isCompact_Icc.image hω_cont.abs).bddAbove
  have hM_le : |M t ω| ≤ (3 / 2 : ℝ) ^ k :=
    (le_csSup hbdd ⟨t, ⟨zero_le, hk_high⟩, rfl⟩).trans (hk₀ k hk_ge).le
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) hk_low
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
  calc |M t ω| / (t : ℝ) ≤ (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k :=
        div_le_div₀ (by positivity) hM_le (by positivity) hk_low
    _ = (3 / 4 : ℝ) ^ k := by rw [← div_pow]; norm_num

/-- **Strong law of large numbers for continuous `L²` martingales (`ℝ` time)**: if `M` is an a.s.
continuous `L²(P)` martingale on a finite measure space satisfying
`∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then `M t.toNNReal ω / t → 0` as
`t → ∞` `P`-almost surely. -/
theorem ae_tendsto_div_zero_of_integral_sq_le (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hMT : ∀ T : ℝ≥0, MemLp (M T) 2 P)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ ω, M T ω ^ 2 ∂P ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ M t.toNNReal ω / t) atTop (𝓝 0) :=
  (hM.ae_tendsto_nnreal_div_zero_of_integral_sq_le hc hMT hC₀ hC₁ hsq).mono fun _ hω ↦
    tendsto_real_div_zero_of_nnreal hω

end MeasureTheory.Martingale

/-! ### Bounded predictable integrands and `(timeMeasure T).prod P` second-moment bounds -/

private lemma ae_prod_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P] (T : ℝ≥0) {B : ℝ}
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖Function.uncurry H p‖ ≤ B := by
  have hnull :
      ((timeMeasure T).prod P) ((univ : Set ℝ≥0) ×ˢ {ω | ¬ ∀ t : ℝ≥0, |H t ω| ≤ B}) = 0 := by
    rw [Measure.prod_prod, ae_iff.mp hB, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hnull
  refine ⟨trivial, fun hω ↦ hp ?_⟩
  rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
  exact hω p.1

namespace ProbabilityTheory

/-- Every strongly predictable process that is pathwise uniformly bounded almost surely on a finite
measure space belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_of_ae_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P] (hHp : IsStronglyPredictable ℱ H)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hHp, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have haesm := (hHp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (timeMeasure T).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  refine (integrable_const (B ^ 2)).mono' (haesm.pow 2) ?_
  filter_upwards [ae_prod_norm_le T hB] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) hB₀).mpr (by simpa [Real.norm_eq_abs] using hp)

end ProbabilityTheory

namespace TauCeti.BrownianIntegrable

/-- Second-moment energy bound on `(timeMeasure T).prod P` for a `BrownianIntegrable` integrand
bounded pathwise by `B` almost surely. -/
theorem integral_sq_timeMeasure_prod_le_of_ae_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ} [IsFiniteMeasure P]
    (hH : BrownianIntegrable ℱ P H) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) (T : ℝ≥0) :
    ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ B ^ 2 * (T : ℝ) * P.real univ := by
  have hmem : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := hH.memLp_timeMeasure T
  have h_ae : (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ≤ᵐ[(timeMeasure T).prod P] fun _ ↦ B ^ 2 := by
    filter_upwards [ae_prod_norm_le T hB] with p hp
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at hp
    rw [← sq_abs (H p.1 p.2)]
    exact (sq_le_sq₀ (abs_nonneg _) hB₀).mpr hp
  have hmono := integral_mono_ae hmem.integrable_sq (integrable_const (B ^ 2)) h_ae
  refine hmono.trans_eq ?_
  rw [integral_const, smul_eq_mul, measureReal_def, ← univ_prod_univ, Measure.prod_prod,
    timeMeasure_univ, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def]
  ring

end TauCeti.BrownianIntegrable

/-! ### Strong laws for Brownian Itô integrals, localized Itô integrals, and Brownian motion -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section StrongLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

/-- **Strong law of large numbers for Brownian Itô integrals (`ℝ≥0` time, linear `L²` growth)**:
if `∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then
`hW.itoIntegral H t ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_nnreal_itoIntegral_div_zero_of_integral_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.itoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.martingale_itoIntegral hc hH).ae_tendsto_nnreal_div_zero_of_integral_sq_le
    (hW.ae_continuous_itoIntegral hc hH) (hW.memLp_itoIntegral hc hH) hC₀ hC₁
    fun T ↦ (hW.integral_sq_itoIntegral hc hH T).le.trans (hsq T)

/-- **Strong law of large numbers for Brownian Itô integrals (`ℝ` time, linear `L²` growth)**:
if `∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then
`hW.itoIntegral H t.toNNReal ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_itoIntegral_div_zero_of_integral_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.itoIntegral H t.toNNReal ω / t) atTop (𝓝 0) :=
  (hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_integral_sq_le hc hH hC₀ hC₁ hsq).mono
    fun _ hω ↦ tendsto_real_div_zero_of_nnreal hω

/-- **Strong law of large numbers for Brownian Itô integrals (`ℝ≥0` time, bounded integrand)**:
for a strongly predictable integrand satisfying `∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B`,
`hW.itoIntegral H t ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_nnreal_itoIntegral_div_zero_of_ae_bound
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hHp : IsStronglyPredictable ℱ H) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.itoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := brownianIntegrable_of_ae_bound hHp hB₀ hB
  refine hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_integral_sq_le hc hH le_rfl (sq_nonneg B)
    fun T ↦ ?_
  simpa using hH.integral_sq_timeMeasure_prod_le_of_ae_bound hB₀ hB T

/-- **Strong law of large numbers for Brownian Itô integrals (`ℝ` time, bounded integrand)**:
for a strongly predictable integrand satisfying `∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B`,
`hW.itoIntegral H t.toNNReal ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_itoIntegral_div_zero_of_ae_bound
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hHp : IsStronglyPredictable ℱ H) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.itoIntegral H t.toNNReal ω / t) atTop (𝓝 0) :=
  (hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_ae_bound hc hHp hB₀ hB).mono
    fun _ hω ↦ tendsto_real_div_zero_of_nnreal hω

/-- **Strong law of large numbers for localized Brownian Itô integrals (`ℝ≥0` time, linear `L²`
growth)**: if `H ∈ BrownianIntegrable ℱ P` satisfies
`∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then
`hW.localItoIntegral H t ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_nnreal_localItoIntegral_div_zero_of_integral_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.localItoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hH,
    hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_integral_sq_le hc hH hC₀ hC₁ hsq]
    with ω hω hlim
  exact hlim.congr fun t ↦ by rw [hω t]

/-- **Strong law of large numbers for localized Brownian Itô integrals (`ℝ` time, linear `L²`
growth)**: if `H ∈ BrownianIntegrable ℱ P` satisfies
`∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)` for all `T : ℝ≥0`, then
`hW.localItoIntegral H t.toNNReal ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_localItoIntegral_div_zero_of_integral_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hsq : ∀ T : ℝ≥0, ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ C₀ + C₁ * (T : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.localItoIntegral H t.toNNReal ω / t) atTop (𝓝 0) :=
  (hW.ae_tendsto_nnreal_localItoIntegral_div_zero_of_integral_sq_le hc hH hC₀ hC₁ hsq).mono
    fun _ hω ↦ tendsto_real_div_zero_of_nnreal hω

/-- **Strong law of large numbers for localized Brownian Itô integrals (`ℝ≥0` time, bounded
integrand)**: for a strongly predictable integrand satisfying
`∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B`, `hW.localItoIntegral H t ω / t → 0` as `t → ∞`
`P`-almost surely. -/
theorem ae_tendsto_nnreal_localItoIntegral_div_zero_of_ae_bound
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hHp : IsStronglyPredictable ℱ H) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.localItoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := brownianIntegrable_of_ae_bound hHp hB₀ hB
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_indist hc hH,
    hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_ae_bound hc hHp hB₀ hB] with ω hω hlim
  exact hlim.congr fun t ↦ by rw [hω t]

/-- **Strong law of large numbers for localized Brownian Itô integrals (`ℝ` time, bounded
integrand)**: for a strongly predictable integrand satisfying
`∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B`, `hW.localItoIntegral H t.toNNReal ω / t → 0` as `t → ∞`
`P`-almost surely. -/
theorem ae_tendsto_localItoIntegral_div_zero_of_ae_bound
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hHp : IsStronglyPredictable ℱ H) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |H t ω| ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ hW.localItoIntegral H t.toNNReal ω / t) atTop (𝓝 0) :=
  (hW.ae_tendsto_nnreal_localItoIntegral_div_zero_of_ae_bound hc hHp hB₀ hB).mono
    fun _ hω ↦ tendsto_real_div_zero_of_nnreal hω

/-- **Strong law of large numbers for Brownian motion (`ℝ≥0` time)**: for any filtered Brownian
motion `W` with a.s. continuous sample paths, `W t ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_nnreal_div_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0) := by
  filter_upwards [hW.itoIntegral_one_indist hc,
    hW.ae_tendsto_nnreal_itoIntegral_div_zero_of_ae_bound (H := 1) hc stronglyMeasurable_const
      zero_le_one (.of_forall fun _ _ ↦ by norm_num)] with ω hω hlim
  exact hlim.congr fun t ↦ by rw [hω t]

/-- **Strong law of large numbers for Brownian motion (`ℝ` time)**: for any filtered Brownian motion
`W` with a.s. continuous sample paths, `W t.toNNReal ω / t → 0` as `t → ∞` `P`-almost surely. -/
theorem ae_tendsto_div_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ W t.toNNReal ω / t) atTop (𝓝 0) :=
  (hW.ae_tendsto_nnreal_div_zero hc).mono fun _ hω ↦ tendsto_real_div_zero_of_nnreal hω

end StrongLaw

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Strong law of large numbers for the glued Wiener process -/

namespace ProbabilityTheory

/-- **Strong law of large numbers for the glued Wiener process (`ℝ≥0` time)**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, `gluedWienerProcess t ω / t → 0` as `t → ∞`
almost surely. -/
theorem gluedWienerProcess_ae_tendsto_nnreal_div_zero :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun t : ℝ≥0 ↦ gluedWienerProcess t ω / (t : ℝ)) atTop (𝓝 0) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  exact hW.ae_tendsto_nnreal_div_zero (.of_forall continuous_gluedWienerProcess)

/-- **Strong law of large numbers for the glued Wiener process (`ℝ` time)**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`, `gluedWienerProcess t.toNNReal ω / t → 0` as
`t → ∞` almost surely. -/
theorem gluedWienerProcess_ae_tendsto_div_zero :
    ∀ᵐ ω ∂stdWienerInfinitePi,
      Tendsto (fun t : ℝ ↦ gluedWienerProcess t.toNNReal ω / t) atTop (𝓝 0) :=
  gluedWienerProcess_ae_tendsto_nnreal_div_zero.mono fun _ hω ↦
    tendsto_real_div_zero_of_nnreal hω

end ProbabilityTheory

end
end
