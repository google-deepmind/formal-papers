module

public import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.Process.TimeIntegral

/-!
# Multi-Brownian Itô Product Rule

This module proves the Itô product rule `IsBoundedMultiItoProcess.mul` for locally bounded
multi-Brownian Itô processes on `MultiWienerSpace κ`, along with basic corollaries including the
initial-value a.s. identity and expectation formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section ItoProductRule

variable {κ : Type*} [Fintype κ]

private lemma eLpNorm_two_toReal_eq_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have h1 : eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
        hf.aestronglyMeasurable
  have h2 :
      ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h1, h2, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_eq_rpow]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have hcs := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P) (f := f)
  have h1eq : ∫ ω, |f ω| ∂P = (eLpNorm f 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  rw [h1eq, ← eLpNorm_two_toReal_eq_sqrt hf]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (by simpa using hcs)

private lemma integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, |f ω * g ω| ∂P ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hcs := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
      hf.aestronglyMeasurable hg.aestronglyMeasurable)
  have hsm : AEStronglyMeasurable (f • g) P :=
    hf.aestronglyMeasurable.smul hg.aestronglyMeasurable
  rw [ENNReal.toReal_mul, eLpNorm_one_eq_lintegral_eNorm hsm,
    ← integral_norm_eq_lintegral_eNorm hsm,
    eLpNorm_two_toReal_eq_sqrt hf, eLpNorm_two_toReal_eq_sqrt hg] at hcs
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Real.norm_eq_abs] using hcs

private lemma ae_fst_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0) :
    ∀ᵐ p ∂((timeMeasure t).prod P), p.1 ∈ Set.Ioc 0 t := by
  have hnull : ((timeMeasure t).prod P) ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  simpa using hp

private def dyadicGrid (t : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ n) : ℕ) : ℝ≥0) * t / (2 : ℝ≥0) ^ n

private lemma dyadicGrid_zero (t : ℝ≥0) (n : ℕ) : dyadicGrid t n 0 = 0 := by
  simp [dyadicGrid]

private lemma dyadicGrid_mono (t : ℝ≥0) (n : ℕ) : Monotone (dyadicGrid t n) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ h)) zero_le) (by positivity)

private lemma dyadicGrid_le (t : ℝ≥0) (n j : ℕ) : dyadicGrid t n j ≤ t := by
  rw [dyadicGrid, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ n) :
      ((min j (2 ^ n) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n) t

private lemma dyadicGrid_last (t : ℝ≥0) (n : ℕ) : dyadicGrid t n (2 ^ n) = t := by
  rw [dyadicGrid, min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicGrid_step (t : ℝ≥0) (n j : ℕ) (hj : j < 2 ^ n) :
    (dyadicGrid t n (j + 1) : ℝ) - (dyadicGrid t n j : ℝ) = (t : ℝ) / (2 : ℝ) ^ n := by
  simp only [dyadicGrid, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
  push_cast; ring

private lemma dyadicStep_abs_le {Ω : Type*} {t : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hX : ∀ s ≤ t, ∀ ω, |X s ω| ≤ M) (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    |simpleHolding (dyadicGrid t n) (2 ^ n) (fun j ↦ X (dyadicGrid t n j)) u ω| ≤ M := by
  by_cases hex : ∃ j < 2 ^ n, u ∈ Set.Ioc (dyadicGrid t n j) (dyadicGrid t n (j + 1))
  · obtain ⟨j, hj, hmem⟩ := hex
    rw [simpleHolding_of_mem_Ioc ((dyadicGrid_mono t n).monotoneOn _) hj hmem]
    exact hX (dyadicGrid t n j) (dyadicGrid_le t n j) ω
  · push Not at hex
    have h0 : simpleHolding (dyadicGrid t n) (2 ^ n) (fun j ↦ X (dyadicGrid t n j)) u ω = 0 := by
      simp only [simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
    rw [h0, abs_zero]; exact hM

private lemma dyadicStep_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioc 0 t,
      Tendsto (fun n ↦ simpleHolding (dyadicGrid t n) (2 ^ n)
        (fun j ↦ X (dyadicGrid t n j)) u ω) atTop (𝓝 (X u ω)) := by
  filter_upwards [hcont] with ω hω u hu
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hω.continuousAt ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu_mem : u ∈ Set.Ioc (dyadicGrid t n 0) (dyadicGrid t n (2 ^ n)) := by
    simpa [dyadicGrid_zero, dyadicGrid_last] using hu
  obtain ⟨j, hj, hmem⟩ := exists_lt_mem_Ioc_of_mem_Ioc hu_mem
  rw [simpleHolding_of_mem_Ioc ((dyadicGrid_mono t n).monotoneOn _) hj hmem]
  refine hclose (Metric.mem_ball.mpr ?_)
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hmem.1.le)), neg_sub]
  have hle : (u : ℝ) - (dyadicGrid t n j : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ n := by
    rw [← dyadicGrid_step t n j hj]; linarith [NNReal.coe_le_coe.mpr hmem.2]
  have h2n : (N : ℝ) < (2 : ℝ) ^ n :=
    lt_of_le_of_lt (Nat.cast_le.mpr hn) (by exact_mod_cast Nat.lt_two_pow_self)
  have hdiv : (t : ℝ) / (2 : ℝ) ^ n < δ := by
    rw [div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hδ).mp hN).trans (by
      rw [mul_comm δ]; exact mul_lt_mul_of_pos_right h2n hδ)
  exact hle.trans_lt hdiv

/-- At time `0`, a locally bounded multi-Brownian Itô process agrees a.s. with its
initial value. -/
theorem IsBoundedMultiItoProcess.zero_ae_eq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    X 0 =ᵐ[multiWienerMeasure κ] X₀ := by
  have hzero (k : κ) :=
    (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral_zero_ae_eq
      (.of_forall (continuous_multiWienerCoord k)) (hX.brownianIntegrable_diff k)
  filter_upwards [hX.ae_eq 0, ae_all_iff.mpr hzero] with ω h1 h2
  have hmi : multiItoIntegral b 0 ω = 0 := Finset.sum_eq_zero fun k _ ↦ h2 k
  simpa [hmi] using h1

/-- Expectation identity for a locally bounded multi-Brownian Itô process: the stochastic integral
has mean zero, leaving only the initial expectation plus the integrated drift. -/
theorem IsBoundedMultiItoProcess.integral_eq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) (t : ℝ≥0) :
    ∫ ω, X t ω ∂(multiWienerMeasure κ) =
      (∫ ω, X₀ ω ∂(multiWienerMeasure κ)) +
      ∫ ω, (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) ∂(multiWienerMeasure κ) := by
  let ℱ := multiWienerFiltration κ
  let P := multiWienerMeasure κ
  let hW := fun k : κ ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨MX, hMX⟩ := hX.local_bound_X t
  obtain ⟨Ma, hMa⟩ := hX.local_bound_drift t
  have hX0_int : Integrable X₀ P :=
    ((integrable_const (max 0 MX)).mono'
      ((hX.isStronglyPredictable_X.stronglyAdapted 0).mono (ℱ.le 0)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hMX 0 zero_le ω).trans (le_max_right _ _))).congr
      hX.zero_ae_eq
  have hdrift_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) P := by
    have hprod : Integrable (Function.uncurry a) ((timeMeasure t).prod P) :=
      (integrable_const (max 0 Ma)).mono'
        (hX.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable
        (by
          filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hp
          rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
          exact (hMa p.1 hp.2 p.2).trans (le_max_right _ _))
    have h1 := hprod.integral_prod_right
    simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using h1
  have hito_int : Integrable (multiItoIntegral b t) P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hc k) (hX.brownianIntegrable_diff k) t).integrable one_le_two
  have hito_mean : ∫ ω, multiItoIntegral b t ω ∂P = 0 := by
    simp only [multiItoIntegral_apply]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hc k) (hX.brownianIntegrable_diff k) t).integrable one_le_two]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmart := (hW k).martingale_itoIntegral (hc k) (hX.brownianIntegrable_diff k)
    have h0 := (hW k).itoIntegral_zero_ae_eq (hc k) (hX.brownianIntegrable_diff k)
    have hce := hmart.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t)
    calc ∫ ω, (hW k).itoIntegral (b k) t ω ∂P
        = ∫ ω, P[(hW k).itoIntegral (b k) t | ℱ 0] ω ∂P :=
          (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, (hW k).itoIntegral (b k) 0 ω ∂P := integral_congr_ae hce
      _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae h0
      _ = 0 := integral_zero _ _
  have h12 : Integrable (fun ω ↦ X₀ ω + ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) P :=
    hX0_int.add hdrift_int
  rw [integral_congr_ae (hX.ae_eq t), integral_add h12 hito_int,
    integral_add hX0_int hdrift_int, hito_mean, add_zero]

private lemma mul_E4_tendsto
    {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb_pred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (b k))
    (hd_pred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (d k))
    (hb_bi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k))
    (hd_bi : ∀ k, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (d k))
    (t : ℝ≥0) (Mb Md : ℝ) (hMb_nn : 0 ≤ Mb)
    (hMb : ∀ k, ∀ s ≤ t, ∀ ω, |b k s ω| ≤ Mb)
    (hMd : ∀ k, ∀ s ≤ t, ∀ ω, |d k s ω| ≤ Md)
    (hΔM_4 : ∀ n j, j < 2 ^ n →
      Integrable (fun ω ↦ (multiItoIntegral b (dyadicGrid t n (j + 1)) ω -
        multiItoIntegral b (dyadicGrid t n j) ω) ^ 4) (multiWienerMeasure κ) ∧
      ∫ ω, (multiItoIntegral b (dyadicGrid t n (j + 1)) ω -
        multiItoIntegral b (dyadicGrid t n j) ω) ^ 4 ∂multiWienerMeasure κ ≤
        80 * ((Fintype.card κ : ℝ) * Mb ^ 2 * ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2)
    (hΔN_4 : ∀ n j, j < 2 ^ n →
      Integrable (fun ω ↦ (multiItoIntegral d (dyadicGrid t n (j + 1)) ω -
        multiItoIntegral d (dyadicGrid t n j) ω) ^ 4) (multiWienerMeasure κ) ∧
      ∫ ω, (multiItoIntegral d (dyadicGrid t n (j + 1)) ω -
        multiItoIntegral d (dyadicGrid t n j) ω) ^ 4 ∂multiWienerMeasure κ ≤
        80 * ((Fintype.card κ : ℝ) * Md ^ 2 * ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2) :
    (∀ n, Integrable (fun ω ↦ |∑ j ∈ Finset.range (2 ^ n),
      ((multiItoIntegral b (dyadicGrid t n (j + 1)) ω -
          multiItoIntegral b (dyadicGrid t n j) ω) *
        (multiItoIntegral d (dyadicGrid t n (j + 1)) ω -
          multiItoIntegral d (dyadicGrid t n j) ω) -
        ∑ k : κ, (itoCovariation (b k) (d k) (dyadicGrid t n (j + 1)) ω -
          itoCovariation (b k) (d k) (dyadicGrid t n j) ω))|) (multiWienerMeasure κ)) ∧
    Tendsto (fun n ↦ ∫ ω, |∑ j ∈ Finset.range (2 ^ n),
      ((multiItoIntegral b (dyadicGrid t n (j + 1)) ω -
          multiItoIntegral b (dyadicGrid t n j) ω) *
        (multiItoIntegral d (dyadicGrid t n (j + 1)) ω -
          multiItoIntegral d (dyadicGrid t n j) ω) -
        ∑ k : κ, (itoCovariation (b k) (d k) (dyadicGrid t n (j + 1)) ω -
          itoCovariation (b k) (d k) (dyadicGrid t n j) ω))|
      ∂multiWienerMeasure κ) atTop (𝓝 0) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  let grid := dyadicGrid t
  let ΔM (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    multiItoIntegral b (grid n (j + 1)) ω - multiItoIntegral b (grid n j) ω
  let ΔN (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    multiItoIntegral d (grid n (j + 1)) ω - multiItoIntegral d (grid n j) ω
  let ΔQ (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ k : κ, (itoCovariation (b k) (d k) (grid n (j + 1)) ω -
      itoCovariation (b k) (d k) (grid n j) ω)
  let E₄ (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ j ∈ Finset.range (2 ^ n), (ΔM n j ω * ΔN n j ω - ΔQ n j ω)
  let C4 : ℝ := (2 * 80 * (Fintype.card κ : ℝ) ^ 2 * Mb ^ 2 * Md ^ 2 +
    2 * ((Fintype.card κ : ℝ) * Mb * Md) ^ 2) * (t : ℝ) ^ 2
  have hΔM_lp (n j : ℕ) : MemLp (ΔM n j) 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hc k) (hb_bi k) (grid n (j + 1))).sub
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hc k) (hb_bi k) (grid n j))
  have hΔN_lp (n j : ℕ) : MemLp (ΔN n j) 2 P :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hc k) (hd_bi k) (grid n (j + 1))).sub
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hc k) (hd_bi k) (grid n j))
  have hpow4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun _ ↦ by ring
  have hE4_L2 (n : ℕ) :
      MemLp (E₄ n) 2 P ∧ ∫ ω, (E₄ n ω) ^ 2 ∂P ≤ C4 / (2 : ℝ) ^ n := by
    let ξ (j : ℕ) (ω : MultiWienerSpace κ) : ℝ := ΔM n j ω * ΔN n j ω - ΔQ n j ω
    have hΔQ_le (j : ℕ) (hj : j < 2 ^ n) (ω : MultiWienerSpace κ) :
        |ΔQ n j ω| ≤ (Fintype.card κ : ℝ) * Mb * Md * ((t : ℝ) / (2 : ℝ) ^ n) := by
      have hk_le (k : κ) : |itoCovariation (b k) (d k) (grid n (j + 1)) ω -
          itoCovariation (b k) (d k) (grid n j) ω| ≤ Mb * Md * ((t : ℝ) / (2 : ℝ) ^ n) := by
        have hint_bd : IntegrableOn (fun s ↦ b k s ω * d k s ω) (Set.Ioc 0 t) nnvolume :=
          IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            ((((hb_pred k).mul (hd_pred k) |>.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (Mb * Md)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hMb k s hs.2 ω) (hMd k s hs.2 ω) (abs_nonneg _) hMb_nn)
        have hsub : itoCovariation (b k) (d k) (grid n (j + 1)) ω -
            itoCovariation (b k) (d k) (grid n j) ω =
            ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), b k s ω * d k s ω ∂nnvolume := by
          simp only [itoCovariation_apply]
          rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le (dyadicGrid_mono t n (Nat.le_succ j)),
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hint_bd.mono_set (Set.Ioc_subset_Ioc_right (dyadicGrid_le t n j)))
              (hint_bd.mono_set (Set.Ioc_subset_Ioc zero_le (dyadicGrid_le t n (j + 1)))),
            add_sub_cancel_left]
        rw [hsub]
        calc |∫ s in Set.Ioc (grid n j) (grid n (j + 1)), b k s ω * d k s ω ∂nnvolume|
            ≤ ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), |b k s ω * d k s ω| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _s in Set.Ioc (grid n j) (grid n (j + 1)), Mb * Md ∂nnvolume :=
              setIntegral_mono_on
                (hint_bd.mono_set (Set.Ioc_subset_Ioc zero_le (dyadicGrid_le t n (j + 1)))).norm
                (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s hs ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hMb k s (hs.2.trans (dyadicGrid_le t n (j + 1))) ω)
                    (hMd k s (hs.2.trans (dyadicGrid_le t n (j + 1))) ω) (abs_nonneg _) hMb_nn
          _ = Mb * Md * ((t : ℝ) / (2 : ℝ) ^ n) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
                ENNReal.coe_toReal, NNReal.coe_sub (dyadicGrid_mono t n (Nat.le_succ j)),
                dyadicGrid_step t n j hj]
      calc |ΔQ n j ω| ≤ ∑ k : κ, |itoCovariation (b k) (d k) (grid n (j + 1)) ω -
            itoCovariation (b k) (d k) (grid n j) ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, Mb * Md * ((t : ℝ) / (2 : ℝ) ^ n) :=
            Finset.sum_le_sum fun k _ ↦ hk_le k
        _ = _ := by simp [mul_assoc]
    have hξ_m (j : ℕ) : StronglyMeasurable[ℱ (grid n (j + 1))] (ξ j) := by
      have hM_sa (u : ℝ≥0) : StronglyMeasurable[ℱ u] (multiItoIntegral b u) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          ((hW k).martingale_itoIntegral (hc k) (hb_bi k)).stronglyAdapted u
      have hN_sa (u : ℝ≥0) : StronglyMeasurable[ℱ u] (multiItoIntegral d u) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          ((hW k).martingale_itoIntegral (hc k) (hd_bi k)).stronglyAdapted u
      have hQ_sa (u : ℝ≥0) : StronglyMeasurable[ℱ u]
          (fun ω ↦ ∑ k : κ, itoCovariation (b k) (d k) u ω) :=
        Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (isStronglyPredictable_itoCovariation (hb_pred k) (hd_pred k)).stronglyAdapted u
      have hmono := ℱ.mono (dyadicGrid_mono t n (Nat.le_succ j))
      refine (((hM_sa (grid n (j + 1))).sub ((hM_sa (grid n j)).mono hmono)).mul
        ((hN_sa (grid n (j + 1))).sub ((hN_sa (grid n j)).mono hmono))).sub ?_
      have hrew : ΔQ n j =
          (fun ω ↦ ∑ k : κ, itoCovariation (b k) (d k) (grid n (j + 1)) ω) -
          (fun ω ↦ ∑ k : κ, itoCovariation (b k) (d k) (grid n j) ω) := by
        ext ω; simp [ΔQ, Finset.sum_sub_distrib]
      rw [hrew]; exact (hQ_sa (grid n (j + 1))).sub ((hQ_sa (grid n j)).mono hmono)
    have hM2_lp (j : ℕ) (hj : j < 2 ^ n) : MemLp (fun ω ↦ (ΔM n j ω) ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq ((hΔM_lp n j).aestronglyMeasurable.pow 2)).mpr
        (by simp_rw [Pi.pow_apply, hpow4]; exact (hΔM_4 n j hj).1)
    have hN2_lp (j : ℕ) (hj : j < 2 ^ n) : MemLp (fun ω ↦ (ΔN n j ω) ^ 2) 2 P :=
      (memLp_two_iff_integrable_sq ((hΔN_lp n j).aestronglyMeasurable.pow 2)).mpr
        (by simp_rw [Pi.pow_apply, hpow4]; exact (hΔN_4 n j hj).1)
    have hξ_lp (j : ℕ) (hj : j < 2 ^ n) : MemLp (ξ j) 2 P := by
      have hMN_lp : MemLp (fun ω ↦ ΔM n j ω * ΔN n j ω) 2 P :=
        (memLp_two_iff_integrable_sq ((hΔM_lp n j).aestronglyMeasurable.mul
          (hΔN_lp n j).aestronglyMeasurable)).mpr
          (((hM2_lp j hj).integrable_mul (hN2_lp j hj)).congr
            (.of_forall fun ω ↦ by simp [mul_pow]))
      have hQ_lp : MemLp (ΔQ n j) 2 P := by
        have hQm : AEStronglyMeasurable (ΔQ n j) P :=
          ((Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            ((isStronglyPredictable_itoCovariation (hb_pred k) (hd_pred k)).stronglyAdapted
              (grid n (j + 1))).sub
            (((isStronglyPredictable_itoCovariation (hb_pred k) (hd_pred k)).stronglyAdapted
              (grid n j)).mono (ℱ.mono (dyadicGrid_mono t n (Nat.le_succ j))))).mono
              (ℱ.le _)).aestronglyMeasurable
        exact MemLp.of_bound hQm ((Fintype.card κ : ℝ) * Mb * Md * ((t : ℝ) / (2 : ℝ) ^ n))
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hΔQ_le j hj ω)
      exact hMN_lp.sub hQ_lp
    have hpair (j l : ℕ) (hj : j < 2 ^ n) (hl : l < 2 ^ n) (hne : j ≠ l) :
        ∫ ω, ξ j ω * ξ l ω ∂P = 0 := by
      wlog hjl : j < l generalizing j l
      · rw [show (fun ω ↦ ξ j ω * ξ l ω) = fun ω ↦ ξ l ω * ξ j ω from
          funext fun ω ↦ mul_comm _ _]
        exact this l j hl hj hne.symm (lt_of_le_of_ne (not_lt.mp hjl) hne.symm)
      have hξj_m : StronglyMeasurable[ℱ (grid n l)] (ξ j) :=
        (hξ_m j).mono (ℱ.mono (dyadicGrid_mono t n (Nat.succ_le_of_lt hjl)))
      have hce : P[ξ j * ξ l | ℱ (grid n l)] =ᵐ[P] 0 := by
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ (grid n l)) hξj_m
          ((hξ_lp j hj).integrable_mul (hξ_lp l hl)) ((hξ_lp l hl).integrable one_le_two),
          condExp_multiItoIntegral_mul_sub_covariation_eq_zero hb_bi hd_bi
            (dyadicGrid_mono t n (Nat.le_succ l))] with ω h1 h2
        rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
      change ∫ ω, (ξ j * ξ l) ω ∂P = 0
      rw [← integral_condExp (ℱ.le _), integral_congr_ae hce]
      exact integral_zero _ _
    refine ⟨memLp_finsetSum (Finset.range (2 ^ n)) fun j hj ↦
      hξ_lp j (Finset.mem_range.mp hj), ?_⟩
    have horth : ∫ ω, (E₄ n ω) ^ 2 ∂P =
        ∑ j ∈ Finset.range (2 ^ n), ∫ ω, (ξ j ω) ^ 2 ∂P := by
      have h1 := TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
        (X := ξ) (s := Finset.range (2 ^ n))
        (fun i hi j hj ↦ by
          simpa only [Real.inner_apply, Pi.mul_def] using
            (hξ_lp i (Finset.mem_range.mp hi)).integrable_mul
              (hξ_lp j (Finset.mem_range.mp hj)))
        (fun i hi j hj hij ↦ by
          simpa only [Real.inner_apply] using
            hpair i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij)
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    rw [horth]
    have hterm_sq (j : ℕ) (hj : j < 2 ^ n) :
        ∫ ω, (ξ j ω) ^ 2 ∂P ≤ C4 / ((2 : ℝ) ^ n) ^ 2 := by
      let h : ℝ := (t : ℝ) / (2 : ℝ) ^ n
      have hMN_sq_bd : ∫ ω, (ΔM n j ω * ΔN n j ω) ^ 2 ∂P ≤
          80 * (Fintype.card κ : ℝ) ^ 2 * Mb ^ 2 * Md ^ 2 * h ^ 2 := by
        have hcs := integral_abs_mul_le_sqrt_mul_sqrt (hM2_lp j hj) (hN2_lp j hj)
        simp only [← mul_pow, abs_sq, hpow4] at hcs
        refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt (hΔM_4 n j hj).2)
          (Real.sqrt_le_sqrt (hΔN_4 n j hj).2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)).trans_eq ?_)
        rw [← Real.sqrt_mul (by positivity)]
        have hsq_eq : 80 * ((Fintype.card κ : ℝ) * Mb ^ 2 * h) ^ 2 *
            (80 * ((Fintype.card κ : ℝ) * Md ^ 2 * h) ^ 2) =
            (80 * (Fintype.card κ : ℝ) ^ 2 * Mb ^ 2 * Md ^ 2 * h ^ 2) ^ 2 := by ring
        rw [hsq_eq, Real.sqrt_sq (by positivity)]
      have hMN_int : Integrable (fun ω ↦ 2 * (ΔM n j ω * ΔN n j ω) ^ 2) P :=
        (((hM2_lp j hj).integrable_mul (hN2_lp j hj)).congr (.of_forall fun ω ↦ by
          simp only [Pi.mul_apply, ← mul_pow])).const_mul 2
      have hpt (ω : MultiWienerSpace κ) : (ξ j ω) ^ 2 ≤
          2 * (ΔM n j ω * ΔN n j ω) ^ 2 + 2 * ((Fintype.card κ : ℝ) * Mb * Md * h) ^ 2 := by
        have hQ2 : (ΔQ n j ω) ^ 2 ≤ ((Fintype.card κ : ℝ) * Mb * Md * h) ^ 2 :=
          sq_le_sq.mpr ((hΔQ_le j hj ω).trans (le_abs_self _))
        have h1 : (ΔM n j ω * ΔN n j ω - ΔQ n j ω) ^ 2 ≤
            2 * (ΔM n j ω * ΔN n j ω) ^ 2 + 2 * (ΔQ n j ω) ^ 2 := by
          nlinarith [sq_nonneg (ΔM n j ω * ΔN n j ω + ΔQ n j ω)]
        linarith
      calc ∫ ω, (ξ j ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (ΔM n j ω * ΔN n j ω) ^ 2 +
              2 * ((Fintype.card κ : ℝ) * Mb * Md * h) ^ 2) ∂P :=
            integral_mono (hξ_lp j hj).integrable_sq (hMN_int.add (integrable_const _)) hpt
        _ = 2 * (∫ ω, (ΔM n j ω * ΔN n j ω) ^ 2 ∂P) +
              2 * ((Fintype.card κ : ℝ) * Mb * Md * h) ^ 2 := by
            rw [integral_add hMN_int (integrable_const _), integral_const_mul,
              integral_const, smul_eq_mul]; simp
        _ ≤ 2 * (80 * (Fintype.card κ : ℝ) ^ 2 * Mb ^ 2 * Md ^ 2 * h ^ 2) +
              2 * ((Fintype.card κ : ℝ) * Mb * Md * h) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hMN_sq_bd (by norm_num)) le_rfl
        _ = C4 / ((2 : ℝ) ^ n) ^ 2 := by dsimp only [C4, h]; field_simp
    refine (Finset.sum_le_sum fun j hj ↦ hterm_sq j (Finset.mem_range.mp hj)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  refine ⟨fun n ↦ (((hE4_L2 n).1.integrable one_le_two).norm).congr
    (.of_forall fun ω ↦ Real.norm_eq_abs _), ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (C4 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C4 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦
    (integral_abs_le_sqrt_integral_sq (hE4_L2 n).1).trans (Real.sqrt_le_sqrt (hE4_L2 n).2)

/-- **Multi-Brownian Itô product rule** for locally bounded Itô processes: the pointwise product
`X * Y` is again a locally bounded multi-Brownian Itô process with drift
`X * c + Y * a + ∑ k, b k * d k` and diffusions `X * d k + Y * b k`. -/
theorem IsBoundedMultiItoProcess.mul
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) (hY : IsBoundedMultiItoProcess Y Y₀ c d) :
    IsBoundedMultiItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * d k t ω)
      (fun k t ω ↦ X t ω * d k t ω + Y t ω * b k t ω) := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  let newDrift (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * d k t ω
  let newDiff (k : κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    X t ω * d k t ω + Y t ω * b k t ω
  have hpred_XY : IsStronglyPredictable ℱ (fun t ω ↦ X t ω * Y t ω) :=
    hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X
  have hcont_XY : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω * Y t ω := by
    filter_upwards [hX.ae_continuous_X, hY.ae_continuous_X] with ω h1 h2; exact h1.mul h2
  have hbdd_XY : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |X t ω * Y t ω| ≤ M := by
    intro T
    obtain ⟨MX, hMX⟩ := hX.local_bound_X T; obtain ⟨MY, hMY⟩ := hY.local_bound_X T
    refine ⟨max 0 MX * max 0 MY, fun t ht ω ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hMX t ht ω).trans (le_max_right _ _))
      ((hMY t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  have hpred_drift : IsStronglyPredictable ℱ newDrift :=
    ((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift)).add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (hX.isStronglyPredictable_diff k).mul (hY.isStronglyPredictable_diff k))
  have hbdd_drift : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω, |newDrift t ω| ≤ M := by
    intro T
    obtain ⟨MX, hMX⟩ := hX.local_bound_X T; obtain ⟨MY, hMY⟩ := hY.local_bound_X T
    obtain ⟨Ma, hMa⟩ := hX.local_bound_drift T; obtain ⟨Mc, hMc⟩ := hY.local_bound_drift T
    obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T; obtain ⟨Md, hMd⟩ := hY.local_bound_diff T
    let MX' := max 0 MX; let MY' := max 0 MY; let Ma' := max 0 Ma; let Mc' := max 0 Mc
    let Mb' := max 0 Mb; let Md' := max 0 Md
    refine ⟨MX' * Mc' + MY' * Ma' + (Fintype.card κ : ℝ) * (Mb' * Md'), fun t ht ω ↦ ?_⟩
    calc |newDrift t ω|
        ≤ |X t ω * c t ω| + |Y t ω * a t ω| + |∑ k : κ, b k t ω * d k t ω| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ MX' * Mc' + MY' * Ma' + ∑ _k : κ, Mb' * Md' := by
          refine add_le_add (add_le_add ?_ ?_) ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ?_))
          · rw [abs_mul]
            exact mul_le_mul ((hMX t ht ω).trans (le_max_right _ _))
              ((hMc t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
          · rw [abs_mul]
            exact mul_le_mul ((hMY t ht ω).trans (le_max_right _ _))
              ((hMa t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
          · rw [abs_mul]
            exact mul_le_mul ((hMb k t ht ω).trans (le_max_right _ _))
              ((hMd k t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
      _ = _ := by simp
  have hpred_diff (k : κ) : IsStronglyPredictable ℱ (newDiff k) :=
    (hX.isStronglyPredictable_X.mul (hY.isStronglyPredictable_diff k)).add
      (hY.isStronglyPredictable_X.mul (hX.isStronglyPredictable_diff k))
  have hbdd_diff :
      ∀ T : ℝ≥0, ∃ M : ℝ, ∀ k : κ, ∀ t ≤ T, ∀ ω, |newDiff k t ω| ≤ M := by
    intro T
    obtain ⟨MX, hMX⟩ := hX.local_bound_X T; obtain ⟨MY, hMY⟩ := hY.local_bound_X T
    obtain ⟨Mb, hMb⟩ := hX.local_bound_diff T; obtain ⟨Md, hMd⟩ := hY.local_bound_diff T
    let MX' := max 0 MX; let MY' := max 0 MY; let Mb' := max 0 Mb; let Md' := max 0 Md
    refine ⟨MX' * Md' + MY' * Mb', fun k t ht ω ↦ ?_⟩
    calc |newDiff k t ω| ≤ |X t ω * d k t ω| + |Y t ω * b k t ω| := abs_add_le _ _
      _ ≤ MX' * Md' + MY' * Mb' := by
          refine add_le_add ?_ ?_
          · rw [abs_mul]
            exact mul_le_mul ((hMX t ht ω).trans (le_max_right _ _))
              ((hMd k t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
          · rw [abs_mul]
            exact mul_le_mul ((hMY t ht ω).trans (le_max_right _ _))
              ((hMb k t ht ω).trans (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  refine ⟨hpred_XY, hcont_XY, hbdd_XY, hpred_drift, hbdd_drift, hpred_diff, hbdd_diff, ?_⟩
  intro t
  by_cases ht0 : t = 0
  · subst ht0
    have hMnd0 (k : κ) := (hW k).itoIntegral_zero_ae_eq (hc k)
      (brownianIntegrable_of_local_bound (hpred_diff k) fun T ↦ by
        obtain ⟨M, hM⟩ := hbdd_diff T; exact ⟨M, hM k⟩)
    filter_upwards [hX.zero_ae_eq, hY.zero_ae_eq, ae_all_iff.mpr hMnd0] with ω hx hy hnd0
    have hs3 : multiItoIntegral newDiff 0 ω = 0 := Finset.sum_eq_zero fun k _ ↦ hnd0 k
    change X 0 ω * Y 0 ω = X₀ ω * Y₀ ω +
      (∫ s in Set.Ioc 0 0, newDrift s ω ∂nnvolume) + multiItoIntegral newDiff 0 ω
    simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, hs3, hx, hy]
  -- Extract uniform bounds on `[0, t]`.
  obtain ⟨MX₀, hMX₀⟩ := hX.local_bound_X t; obtain ⟨MY₀, hMY₀⟩ := hY.local_bound_X t
  obtain ⟨Ma₀, hMa₀⟩ := hX.local_bound_drift t
  obtain ⟨Mc₀, hMc₀⟩ := hY.local_bound_drift t
  obtain ⟨Mb₀, hMb₀⟩ := hX.local_bound_diff t
  obtain ⟨Md₀, hMd₀⟩ := hY.local_bound_diff t
  let MX := max 0 MX₀; let MY := max 0 MY₀; let Ma := max 0 Ma₀; let Mc := max 0 Mc₀
  let Mb := max 0 Mb₀; let Md := max 0 Md₀
  have hMX_nn : 0 ≤ MX := le_max_left _ _; have hMY_nn : 0 ≤ MY := le_max_left _ _
  have hMa_nn : 0 ≤ Ma := le_max_left _ _; have hMc_nn : 0 ≤ Mc := le_max_left _ _
  have hMb_nn : 0 ≤ Mb := le_max_left _ _; have hMd_nn : 0 ≤ Md := le_max_left _ _
  have hMX (s : ℝ≥0) (hs : s ≤ t) (ω) : |X s ω| ≤ MX :=
    (hMX₀ s hs ω).trans (le_max_right _ _)
  have hMY (s : ℝ≥0) (hs : s ≤ t) (ω) : |Y s ω| ≤ MY :=
    (hMY₀ s hs ω).trans (le_max_right _ _)
  have hMa (s : ℝ≥0) (hs : s ≤ t) (ω) : |a s ω| ≤ Ma :=
    (hMa₀ s hs ω).trans (le_max_right _ _)
  have hMc (s : ℝ≥0) (hs : s ≤ t) (ω) : |c s ω| ≤ Mc :=
    (hMc₀ s hs ω).trans (le_max_right _ _)
  have hMb (k : κ) (s : ℝ≥0) (hs : s ≤ t) (ω) : |b k s ω| ≤ Mb :=
    (hMb₀ k s hs ω).trans (le_max_right _ _)
  have hMd (k : κ) (s : ℝ≥0) (hs : s ≤ t) (ω) : |d k s ω| ≤ Md :=
    (hMd₀ k s hs ω).trans (le_max_right _ _)
  let b_t (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ := if u ≤ t then b k u ω else 0
  let d_t (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ := if u ≤ t then d k u ω else 0
  have hb_t_pred (k : κ) : IsStronglyPredictable ℱ (b_t k) :=
    ((hX.brownianIntegrable_diff k).ite_le_const t).isStronglyPredictable
  have hd_t_pred (k : κ) : IsStronglyPredictable ℱ (d_t k) :=
    ((hY.brownianIntegrable_diff k).ite_le_const t).isStronglyPredictable
  have hb_t_bdd (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |b_t k u ω| ≤ Mb := by
    dsimp only [b_t]; split_ifs with hu; · exact hMb k u hu ω
    · rw [abs_zero]; exact hMb_nn
  have hd_t_bdd (k : κ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |d_t k u ω| ≤ Md := by
    dsimp only [d_t]; split_ifs with hu; · exact hMd k u hu ω
    · rw [abs_zero]; exact hMd_nn
  have hMb_eq (u : ℝ≥0) (hu : u ≤ t) :
      multiItoIntegral b_t u =ᵐ[P] multiItoIntegral b u := by
    have hcoord (k : κ) := ((hW k).itoIntegral_indicator_Iic_indist (hc k)
      (hX.brownianIntegrable_diff k) t).ae_eq_eval u
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [min_eq_left hu] using hω k
  have hMd_eq (u : ℝ≥0) (hu : u ≤ t) :
      multiItoIntegral d_t u =ᵐ[P] multiItoIntegral d u := by
    have hcoord (k : κ) := ((hW k).itoIntegral_indicator_Iic_indist (hc k)
      (hY.brownianIntegrable_diff k) t).ae_eq_eval u
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    exact Finset.sum_congr rfl fun k _ ↦ by simpa [min_eq_left hu] using hω k
  -- Dyadic grid on `[0, t]`.
  let grid := dyadicGrid t
  have hgrid_mono (n : ℕ) : Monotone (grid n) := dyadicGrid_mono t n
  have hgrid_le (n j : ℕ) : grid n j ≤ t := dyadicGrid_le t n j
  have hgrid_zero (n : ℕ) : grid n 0 = 0 := dyadicGrid_zero t n
  have hgrid_last (n : ℕ) : grid n (2 ^ n) = t := dyadicGrid_last t n
  have hgrid_step (n j : ℕ) (hj : j < 2 ^ n) :
      (grid n (j + 1) : ℝ) - (grid n j : ℝ) = (t : ℝ) / (2 : ℝ) ^ n :=
    dyadicGrid_step t n j hj
  let LHS (ω : MultiWienerSpace κ) : ℝ := X t ω * Y t ω - X₀ ω * Y₀ ω
  let RHS (ω : MultiWienerSpace κ) : ℝ :=
    (∫ s in Set.Ioc 0 t, newDrift s ω ∂nnvolume) + multiItoIntegral newDiff t ω
  let X_step (n : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    simpleHolding (grid n) (2 ^ n) (fun j ↦ X (grid n j)) u ω
  let Y_step (n : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    simpleHolding (grid n) (2 ^ n) (fun j ↦ Y (grid n j)) u ω
  have hXstep_pred (n : ℕ) : IsStronglyPredictable ℱ (X_step n) :=
    isStronglyPredictable_simpleHolding fun j _ ↦ hX.isStronglyPredictable_X.stronglyAdapted _
  have hYstep_pred (n : ℕ) : IsStronglyPredictable ℱ (Y_step n) :=
    isStronglyPredictable_simpleHolding fun j _ ↦ hY.isStronglyPredictable_X.stronglyAdapted _
  have hXstep_bdd (n : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |X_step n u ω| ≤ MX :=
    dyadicStep_abs_le hMX_nn hMX n u ω
  have hYstep_bdd (n : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : |Y_step n u ω| ≤ MY :=
    dyadicStep_abs_le hMY_nn hMY n u ω
  have hXstep_tendsto : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioc 0 t,
      Tendsto (fun n ↦ X_step n u ω) atTop (𝓝 (X u ω)) :=
    dyadicStep_tendsto hX.ae_continuous_X
  have hYstep_tendsto : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioc 0 t,
      Tendsto (fun n ↦ Y_step n u ω) atTop (𝓝 (Y u ω)) :=
    dyadicStep_tendsto hY.ae_continuous_X
  -- Four dyadic error terms.
  let ΔA (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), a s ω ∂nnvolume
  let ΔB (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), c s ω ∂nnvolume
  let ΔM (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    multiItoIntegral b (grid n (j + 1)) ω - multiItoIntegral b (grid n j) ω
  let ΔN (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    multiItoIntegral d (grid n (j + 1)) ω - multiItoIntegral d (grid n j) ω
  let ΔQ (n j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ k : κ, (itoCovariation (b k) (d k) (grid n (j + 1)) ω -
      itoCovariation (b k) (d k) (grid n j) ω)
  let E₁ (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∫ s in Set.Ioc 0 t,
      ((X_step n s ω - X s ω) * c s ω + (Y_step n s ω - Y s ω) * a s ω) ∂nnvolume
  let Hdiff (k : κ) (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    (X_step n s ω - X s ω) * d k s ω + (Y_step n s ω - Y s ω) * b k s ω
  let E₂ (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    multiItoIntegral (fun k ↦ Hdiff k n) t ω
  let E₃ (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ j ∈ Finset.range (2 ^ n),
      (ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω + ΔM n j ω * ΔB n j ω)
  let E₄ (n : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ j ∈ Finset.range (2 ^ n), (ΔM n j ω * ΔN n j ω - ΔQ n j ω)
  have hHdiff_bi (k : κ) (n : ℕ) : BrownianIntegrable ℱ P (Hdiff k n) := by
    refine brownianIntegrable_of_local_bound
      ((((hXstep_pred n).sub hX.isStronglyPredictable_X).mul (hY.isStronglyPredictable_diff k)).add
        (((hYstep_pred n).sub hY.isStronglyPredictable_X).mul (hX.isStronglyPredictable_diff k)))
      fun T ↦ ?_
    obtain ⟨MXT, hMXT⟩ := hX.local_bound_X T; obtain ⟨MYT, hMYT⟩ := hY.local_bound_X T
    obtain ⟨MbT, hMbT⟩ := hX.local_bound_diff T; obtain ⟨MdT, hMdT⟩ := hY.local_bound_diff T
    refine ⟨(MX + max 0 MXT) * max 0 MdT + (MY + max 0 MYT) * max 0 MbT, fun u hu ω ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hXstep_bdd n u ω)
        ((hMXT u hu ω).trans (le_max_right _ _))))
        ((hMdT k u hu ω).trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hYstep_bdd n u ω)
        ((hMYT u hu ω).trans (le_max_right _ _))))
        ((hMbT k u hu ω).trans (le_max_right _ _)) (abs_nonneg _) (by positivity)
  -- Step 1: Almost-sure decomposition `LHS - RHS = E₁ n + E₂ n + E₃ n + E₄ n`.
  have hdecomp (n : ℕ) : (fun ω ↦ LHS ω - RHS ω) =ᵐ[P]
      fun ω ↦ E₁ n ω + E₂ n ω + E₃ n ω + E₄ n ω := by
    have hXgrid (j : ℕ) := hX.ae_eq (grid n j)
    have hYgrid (j : ℕ) := hY.ae_eq (grid n j)
    have hsto_id (k : κ) :
        (fun ω ↦ ∑ j ∈ Finset.range (2 ^ n),
          (X (grid n j) ω * ((hW k).itoIntegral (d k) (grid n (j + 1)) ω -
              (hW k).itoIntegral (d k) (grid n j) ω) +
           Y (grid n j) ω * ((hW k).itoIntegral (b k) (grid n (j + 1)) ω -
              (hW k).itoIntegral (b k) (grid n j) ω))) =ᵐ[P]
        fun ω ↦ (hW k).itoIntegral (fun u ω' ↦ X_step n u ω' * d k u ω' +
          Y_step n u ω' * b k u ω') t ω := by
      let fd (j : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
        if grid n j < u ∧ u ≤ grid n (j + 1) then X (grid n j) ω * d k u ω else 0
      let fb (j : ℕ) (u : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
        if grid n j < u ∧ u ≤ grid n (j + 1) then Y (grid n j) ω * b k u ω else 0
      have hterm_d (j : ℕ) : (hW k).itoIntegral (fd j) (grid n (j + 1)) =ᵐ[P]
          fun ω ↦ X (grid n j) ω * ((hW k).itoIntegral (d k) (grid n (j + 1)) ω -
            (hW k).itoIntegral (d k) (grid n j) ω) :=
        itoIntegral_mul_indicator_Ioc_ae_eq (hW k) (hc k) (hY.brownianIntegrable_diff k)
          (hgrid_mono n (Nat.le_succ j)) (hX.isStronglyPredictable_X.stronglyAdapted _)
          (hMX (grid n j) (hgrid_le n j))
      have hterm_b (j : ℕ) : (hW k).itoIntegral (fb j) (grid n (j + 1)) =ᵐ[P]
          fun ω ↦ Y (grid n j) ω * ((hW k).itoIntegral (b k) (grid n (j + 1)) ω -
            (hW k).itoIntegral (b k) (grid n j) ω) :=
        itoIntegral_mul_indicator_Ioc_ae_eq (hW k) (hc k) (hX.brownianIntegrable_diff k)
          (hgrid_mono n (Nat.le_succ j)) (hY.isStronglyPredictable_X.stronglyAdapted _)
          (hMY (grid n j) (hgrid_le n j))
      have hpiece_bi {Z : ℝ≥0 → MultiWienerSpace κ → ℝ} {MZ : ℝ} (hMZ_nn : 0 ≤ MZ)
          (hZ_sa : ∀ s, StronglyMeasurable[ℱ s] (Z s))
          (hZ_b : ∀ s ≤ t, ∀ ω, |Z s ω| ≤ MZ)
          {H : ℝ≥0 → MultiWienerSpace κ → ℝ} (hH_p : IsStronglyPredictable ℱ H)
          (hH_b : ∀ T : ℝ≥0, ∃ M, ∀ u ≤ T, ∀ ω, |H u ω| ≤ M) (j : ℕ) :
          BrownianIntegrable ℱ P (fun u ω ↦
            if grid n j < u ∧ u ≤ grid n (j + 1) then Z (grid n j) ω * H u ω else 0) := by
        have hpred_ind : IsStronglyPredictable ℱ (fun u ω ↦
            if grid n j < u ∧ u ≤ grid n (j + 1) then Z (grid n j) ω else 0) := by
          have heq : (fun u ω ↦ if grid n j < u ∧ u ≤ grid n (j + 1) then
              Z (grid n j) ω else 0) =
              simpleHolding (fun i ↦ if i = 0 then grid n j else grid n (j + 1)) 1
                (fun _ ↦ Z (grid n j)) := by
            ext u ω; simp [simpleHolding_def, Set.indicator, Set.mem_Ioc]
          rw [heq]
          exact isStronglyPredictable_simpleHolding fun i hi ↦ by
            obtain rfl := Nat.lt_one_iff.mp hi; simpa using hZ_sa (grid n j)
        refine brownianIntegrable_of_local_bound ?_ fun T ↦ ?_
        · have heq : (fun u ω ↦ if grid n j < u ∧ u ≤ grid n (j + 1) then
              Z (grid n j) ω * H u ω else 0) = fun u ω ↦
              (if grid n j < u ∧ u ≤ grid n (j + 1) then Z (grid n j) ω else 0) * H u ω := by
            ext u ω; split_ifs <;> simp
          rw [heq]; exact hpred_ind.mul hH_p
        · obtain ⟨MH, hMH⟩ := hH_b T
          refine ⟨MZ * max 0 MH, fun u hu ω ↦ ?_⟩
          split_ifs
          · rw [abs_mul]; exact mul_le_mul (hZ_b (grid n j) (hgrid_le n j) ω)
              ((hMH u hu ω).trans (le_max_right _ _)) (abs_nonneg _) hMZ_nn
          · rw [abs_zero]; positivity
      have hfd_bi (j : ℕ) : BrownianIntegrable ℱ P (fd j) :=
        hpiece_bi hMX_nn (hX.isStronglyPredictable_X.stronglyAdapted) hMX
          (hY.isStronglyPredictable_diff k) (fun T ↦ by
            obtain ⟨M, hM⟩ := hY.local_bound_diff T; exact ⟨M, hM k⟩) j
      have hfb_bi (j : ℕ) : BrownianIntegrable ℱ P (fb j) :=
        hpiece_bi hMY_nn (hY.isStronglyPredictable_X.stronglyAdapted) hMY
          (hX.isStronglyPredictable_diff k) (fun T ↦ by
            obtain ⟨M, hM⟩ := hX.local_bound_diff T; exact ⟨M, hM k⟩) j
      have hfd_t (j : ℕ) :
          (hW k).itoIntegral (fd j) t =ᵐ[P] (hW k).itoIntegral (fd j) (grid n (j + 1)) := by
        have hstop := ((hW k).itoIntegral_indicator_Iic_indist (hc k) (hfd_bi j)
          (grid n (j + 1))).ae_eq_eval t
        have heq_f : (fun u ω ↦ if u ≤ grid n (j + 1) then fd j u ω else 0) = fd j := by
          ext u ω; dsimp only [fd]; split_ifs <;> tauto
        rwa [heq_f, min_eq_right (hgrid_le n (j + 1))] at hstop
      have hfb_t (j : ℕ) :
          (hW k).itoIntegral (fb j) t =ᵐ[P] (hW k).itoIntegral (fb j) (grid n (j + 1)) := by
        have hstop := ((hW k).itoIntegral_indicator_Iic_indist (hc k) (hfb_bi j)
          (grid n (j + 1))).ae_eq_eval t
        have heq_f : (fun u ω ↦ if u ≤ grid n (j + 1) then fb j u ω else 0) = fb j := by
          ext u ω; dsimp only [fb]; split_ifs <;> tauto
        rwa [heq_f, min_eq_right (hgrid_le n (j + 1))] at hstop
      have hsum_ito : ∀ m : ℕ,
          BrownianIntegrable ℱ P
            (fun u ω ↦ ∑ j ∈ Finset.range m, (fd j u ω + fb j u ω)) ∧
          (hW k).itoIntegral
            (fun u ω ↦ ∑ j ∈ Finset.range m, (fd j u ω + fb j u ω)) t =ᵐ[P]
          fun ω ↦ ∑ j ∈ Finset.range m,
            ((hW k).itoIntegral (fd j) t ω + (hW k).itoIntegral (fb j) t ω) := by
        intro m; induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          refine ⟨brownianIntegrable_of_bound (ℱ := ℱ) (P := P)
            (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_zero)
              fun _ ↦ continuous_const) (K := 0) (fun _ _ ↦ by simp),
            ((hW k).itoIntegral_zero_indist (hc k)).ae_eq_eval t⟩
        | succ m ih =>
          have heq_f : (fun u ω ↦ ∑ j ∈ Finset.range (m + 1), (fd j u ω + fb j u ω)) =
              (fun u ω ↦ ∑ j ∈ Finset.range m, (fd j u ω + fb j u ω)) +
              (fun u ω ↦ fd m u ω + fb m u ω) := by
            ext u ω; simp [Finset.sum_range_succ]
          refine ⟨by rw [heq_f]; exact ih.1.add ((hfd_bi m).add (hfb_bi m)), ?_⟩
          have hadd1 := ((hW k).itoIntegral_add_indist (hc k) ih.1
            ((hfd_bi m).add (hfb_bi m))).ae_eq_eval t
          have hadd2 := ((hW k).itoIntegral_add_indist (hc k) (hfd_bi m) (hfb_bi m)).ae_eq_eval t
          rw [heq_f]
          filter_upwards [hadd1, hadd2, ih.2] with ω h1 h2 h3
          rw [Finset.sum_range_succ]
          simp only [Pi.add_apply] at h1 h2
          exact h1.trans (by rw [h3]; exact congrArg (_ + ·) h2)
      have htot_eq : (fun u ω ↦ ∑ j ∈ Finset.range (2 ^ n), (fd j u ω + fb j u ω)) =
          fun u ω ↦ X_step n u ω * d k u ω + Y_step n u ω * b k u ω := by
        ext u ω
        simp only [Finset.sum_add_distrib, X_step, Y_step, simpleHolding_def, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
        · dsimp only [fd]; by_cases hmem : u ∈ Set.Ioc (grid n j) (grid n (j + 1))
          · simp [Set.mem_Ioc.mp hmem]
          · have hnot : ¬ (grid n j < u ∧ u ≤ grid n (j + 1)) := hmem
            simp [hnot]
        · dsimp only [fb]; by_cases hmem : u ∈ Set.Ioc (grid n j) (grid n (j + 1))
          · simp [Set.mem_Ioc.mp hmem]
          · have hnot : ¬ (grid n j < u ∧ u ≤ grid n (j + 1)) := hmem
            simp [hnot]
      have hsum_all := (hsum_ito (2 ^ n)).2
      rw [htot_eq] at hsum_all
      have hpair (j : Fin (2 ^ n)) :
          (hW k).itoIntegral (fd j.val) t + (hW k).itoIntegral (fb j.val) t =ᵐ[P]
            fun ω ↦ X (grid n j.val) ω * ((hW k).itoIntegral (d k) (grid n (j.val + 1)) ω -
                (hW k).itoIntegral (d k) (grid n j.val) ω) +
              Y (grid n j.val) ω * ((hW k).itoIntegral (b k) (grid n (j.val + 1)) ω -
                (hW k).itoIntegral (b k) (grid n j.val) ω) := by
        filter_upwards [hfd_t j.val, hterm_d j.val, hfb_t j.val, hterm_b j.val] with ω h1 h2 h3 h4
        simp only [Pi.add_apply]; rw [h1, h2, h3, h4]
      filter_upwards [hsum_all, ae_all_iff.mpr hpair] with ω hsum hp
      rw [hsum]
      exact Finset.sum_congr rfl fun j hj ↦ (hp ⟨j, Finset.mem_range.mp hj⟩).symm
    have hE₂_split (k : κ) :
        (hW k).itoIntegral (Hdiff k n) t =ᵐ[P]
        fun ω ↦ (hW k).itoIntegral (fun u ω' ↦ X_step n u ω' * d k u ω' +
          Y_step n u ω' * b k u ω') t ω - (hW k).itoIntegral (newDiff k) t ω := by
      have hbi_step : BrownianIntegrable ℱ P
          (fun u ω ↦ X_step n u ω * d k u ω + Y_step n u ω * b k u ω) :=
        brownianIntegrable_of_local_bound
          (((hXstep_pred n).mul (hY.isStronglyPredictable_diff k)).add
            ((hYstep_pred n).mul (hX.isStronglyPredictable_diff k))) fun T ↦ by
          obtain ⟨MbT, hMbT⟩ := hX.local_bound_diff T
          obtain ⟨MdT, hMdT⟩ := hY.local_bound_diff T
          refine ⟨MX * max 0 MdT + MY * max 0 MbT, fun u hu ω ↦ ?_⟩
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (hXstep_bdd n u ω)
              ((hMdT k u hu ω).trans (le_max_right _ _)) (abs_nonneg _) hMX_nn
          · rw [abs_mul]
            exact mul_le_mul (hYstep_bdd n u ω)
              ((hMbT k u hu ω).trans (le_max_right _ _)) (abs_nonneg _) hMY_nn
      have hbi_nd : BrownianIntegrable ℱ P (newDiff k) :=
        brownianIntegrable_of_local_bound (hpred_diff k) fun T ↦ by
          obtain ⟨M, hM⟩ := hbdd_diff T; exact ⟨M, hM k⟩
      have heq_sub : Hdiff k n =
          (fun u ω ↦ X_step n u ω * d k u ω + Y_step n u ω * b k u ω) - newDiff k := by
        ext u ω; simp only [Pi.sub_apply, Hdiff, newDiff]; ring
      rw [heq_sub]
      exact ((hW k).itoIntegral_sub_indist (hc k) hbi_step hbi_nd).ae_eq_eval t
    filter_upwards [hX.zero_ae_eq, hY.zero_ae_eq, ae_all_iff.mpr hXgrid, ae_all_iff.mpr hYgrid,
      ae_all_iff.mpr hsto_id, ae_all_iff.mpr hE₂_split] with ω hX0 hY0 hXg hYg hsto hE2
    have hint_a : IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by simp [nnvolume_Ioc])
        (((hX.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Ma
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hMa s hs.2 ω)
    have hint_c : IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by simp [nnvolume_Ioc])
        (((hY.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Mc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hMc s hs.2 ω)
    have hint_bd (k : κ) : IntegrableOn (fun s ↦ b k s ω * d k s ω) (Set.Ioc 0 t) nnvolume :=
      IntegrableOn.of_bound (by simp [nnvolume_Ioc])
        ((((hX.isStronglyPredictable_diff k).mul (hY.isStronglyPredictable_diff k)
          |>.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (Mb * Md)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMb k s hs.2 ω) (hMd k s hs.2 ω) (abs_nonneg _) hMb_nn)
    have hsplit_int (f : ℝ≥0 → ℝ) (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) (j : ℕ) :
        (∫ s in Set.Ioc 0 (grid n (j + 1)), f s ∂nnvolume) -
        (∫ s in Set.Ioc 0 (grid n j), f s ∂nnvolume) =
        ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), f s ∂nnvolume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le (hgrid_mono n (Nat.le_succ j)),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf.mono_set (Set.Ioc_subset_Ioc_right (hgrid_le n j)))
          (hf.mono_set (Set.Ioc_subset_Ioc zero_le (hgrid_le n (j + 1)))),
        add_sub_cancel_left]
    have hΔX (j : ℕ) : X (grid n (j + 1)) ω - X (grid n j) ω = ΔA n j ω + ΔM n j ω := by
      rw [hXg (j + 1), hXg j]; have h := hsplit_int (fun s ↦ a s ω) hint_a j
      dsimp only [ΔA, ΔM]; linarith
    have hΔY (j : ℕ) : Y (grid n (j + 1)) ω - Y (grid n j) ω = ΔB n j ω + ΔN n j ω := by
      rw [hYg (j + 1), hYg j]; have h := hsplit_int (fun s ↦ c s ω) hint_c j
      dsimp only [ΔB, ΔN]; linarith
    have htele : LHS ω = ∑ j ∈ Finset.range (2 ^ n),
        (X (grid n j) ω * (Y (grid n (j + 1)) ω - Y (grid n j) ω) +
         Y (grid n j) ω * (X (grid n (j + 1)) ω - X (grid n j) ω) +
         (X (grid n (j + 1)) ω - X (grid n j) ω) *
           (Y (grid n (j + 1)) ω - Y (grid n j) ω)) := by
      have hterm (j : ℕ) :
          X (grid n j) ω * (Y (grid n (j + 1)) ω - Y (grid n j) ω) +
          Y (grid n j) ω * (X (grid n (j + 1)) ω - X (grid n j) ω) +
          (X (grid n (j + 1)) ω - X (grid n j) ω) * (Y (grid n (j + 1)) ω - Y (grid n j) ω) =
          X (grid n (j + 1)) ω * Y (grid n (j + 1)) ω -
            X (grid n j) ω * Y (grid n j) ω := by ring
      dsimp only [LHS]
      simp_rw [hterm, Finset.sum_range_sub (fun j ↦ X (grid n j) ω * Y (grid n j) ω),
        hgrid_last, hgrid_zero, hX0, hY0]
    have hdrift_step : ∑ j ∈ Finset.range (2 ^ n),
        (X (grid n j) ω * ΔB n j ω + Y (grid n j) ω * ΔA n j ω) =
        ∫ s in Set.Ioc 0 t, (X_step n s ω * c s ω + Y_step n s ω * a s ω) ∂nnvolume := by
      have hpt (s : ℝ≥0) : X_step n s ω * c s ω + Y_step n s ω * a s ω =
          ∑ j ∈ Finset.range (2 ^ n),
            (Set.Ioc (grid n j) (grid n (j + 1))).indicator
              (fun u ↦ X (grid n j) ω * c u ω + Y (grid n j) ω * a u ω) s := by
        simp only [X_step, Y_step, simpleHolding_def, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hmem : s ∈ Set.Ioc (grid n j) (grid n (j + 1)) <;> simp [hmem]
      simp_rw [hpt]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : Set.Ioc (grid n j) (grid n (j + 1)) ⊆ Set.Ioc 0 t :=
          Set.Ioc_subset_Ioc zero_le (hgrid_le n (j + 1))
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
          integral_add ((hint_c.mono_set hsub).const_mul _) ((hint_a.mono_set hsub).const_mul _),
          integral_const_mul, integral_const_mul]
      · intro j _
        exact (((hint_c.const_mul _).add (hint_a.const_mul _)).indicator measurableSet_Ioc)
    have hQ_sum : ∑ j ∈ Finset.range (2 ^ n), ΔQ n j ω =
        ∫ s in Set.Ioc 0 t, (∑ k : κ, b k s ω * d k s ω) ∂nnvolume := by
      dsimp only [ΔQ]; rw [Finset.sum_comm]
      have hk_eq (k : κ) : ∑ j ∈ Finset.range (2 ^ n),
          (itoCovariation (b k) (d k) (grid n (j + 1)) ω -
            itoCovariation (b k) (d k) (grid n j) ω) =
          ∫ s in Set.Ioc 0 t, b k s ω * d k s ω ∂nnvolume := by
        rw [Finset.sum_range_sub (fun j ↦ itoCovariation (b k) (d k) (grid n j) ω),
          hgrid_last, hgrid_zero, itoCovariation_zero_time, sub_zero, itoCovariation_apply]
      simp_rw [hk_eq]
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_bd k]
    have hsto_diff : (∑ j ∈ Finset.range (2 ^ n),
        (X (grid n j) ω * ΔN n j ω + Y (grid n j) ω * ΔM n j ω)) -
        multiItoIntegral newDiff t ω = E₂ n ω := by
      have h1 : ∑ j ∈ Finset.range (2 ^ n),
          (X (grid n j) ω * ΔN n j ω + Y (grid n j) ω * ΔM n j ω) =
          ∑ k : κ, (hW k).itoIntegral (fun u ω' ↦ X_step n u ω' * d k u ω' +
            Y_step n u ω' * b k u ω') t ω := by
        simp only [ΔN, ΔM, multiItoIntegral_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ hsto k
      rw [h1, multiItoIntegral_apply, ← Finset.sum_sub_distrib]
      simp only [E₂, multiItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (hE2 k).symm
    have hdrift_diff :
        (∫ s in Set.Ioc 0 t, (X_step n s ω * c s ω + Y_step n s ω * a s ω) ∂nnvolume) +
        (∫ s in Set.Ioc 0 t, (∑ k : κ, b k s ω * d k s ω) ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, newDrift s ω ∂nnvolume) = E₁ n ω := by
      have hint_step : IntegrableOn (fun s ↦ X_step n s ω * c s ω + Y_step n s ω * a s ω)
          (Set.Ioc 0 t) nnvolume :=
        IntegrableOn.of_bound (by simp [nnvolume_Ioc])
          (((((hXstep_pred n).mul hY.isStronglyPredictable_drift).add
            ((hYstep_pred n).mul hX.isStronglyPredictable_drift)).mono
              ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (MX * Mc + MY * Ma)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
            rw [Real.norm_eq_abs]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul (hXstep_bdd n s ω) (hMc s hs.2 ω) (abs_nonneg _) hMX_nn
            · rw [abs_mul]
              exact mul_le_mul (hYstep_bdd n s ω) (hMa s hs.2 ω) (abs_nonneg _) hMY_nn)
      have hint_nd : IntegrableOn (fun s ↦ newDrift s ω) (Set.Ioc 0 t) nnvolume := by
        obtain ⟨Mnd, hMnd⟩ := hbdd_drift t
        exact IntegrableOn.of_bound (by simp [nnvolume_Ioc])
          (((hpred_drift.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable) Mnd
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
            rw [Real.norm_eq_abs]; exact hMnd s hs.2 ω)
      have hsum_int : IntegrableOn (fun s ↦ X_step n s ω * c s ω + Y_step n s ω * a s ω +
          ∑ k : κ, b k s ω * d k s ω) (Set.Ioc 0 t) nnvolume :=
        hint_step.add (integrable_finsetSum Finset.univ fun k _ ↦ hint_bd k)
      rw [← integral_add hint_step (integrable_finsetSum Finset.univ fun k _ ↦ hint_bd k),
        ← integral_sub hsum_int hint_nd]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [newDrift]; ring
    have htele2 : LHS ω =
        (∑ j ∈ Finset.range (2 ^ n),
          (X (grid n j) ω * ΔB n j ω + Y (grid n j) ω * ΔA n j ω)) +
        (∑ j ∈ Finset.range (2 ^ n),
          (X (grid n j) ω * ΔN n j ω + Y (grid n j) ω * ΔM n j ω)) +
        E₃ n ω + E₄ n ω + ∑ j ∈ Finset.range (2 ^ n), ΔQ n j ω := by
      rw [htele]; dsimp only [E₃, E₄]; simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hΔX j, hΔY j]; ring
    dsimp only [RHS]
    linarith [htele2, hdrift_step, hQ_sum, hsto_diff, hdrift_diff]
  -- Step 2: `E₁ n → 0` in `L¹(P)` (plus integrability of `|E₁ n|`).
  let g₁ (n : ℕ) (p : ℝ≥0 × MultiWienerSpace κ) : ℝ :=
    |(X_step n p.1 p.2 - X p.1 p.2) * c p.1 p.2 + (Y_step n p.1 p.2 - Y p.1 p.2) * a p.1 p.2|
  have hg₁_bdd (n : ℕ) : ∀ᵐ p ∂((timeMeasure t).prod P),
      ‖g₁ n p‖ ≤ 2 * MX * Mc + 2 * MY * Ma := by
    filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hpIoc
    rw [Real.norm_eq_abs, abs_abs]
    calc g₁ n p ≤ |(X_step n p.1 p.2 - X p.1 p.2) * c p.1 p.2| +
          |(Y_step n p.1 p.2 - Y p.1 p.2) * a p.1 p.2| := abs_add_le _ _
      _ ≤ (MX + MX) * Mc + (MY + MY) * Ma := by
          refine add_le_add ?_ ?_
          · rw [abs_mul]
            exact mul_le_mul
              ((abs_sub _ _).trans (add_le_add (hXstep_bdd n p.1 p.2) (hMX p.1 hpIoc.2 p.2)))
              (hMc p.1 hpIoc.2 p.2) (abs_nonneg _) (by positivity)
          · rw [abs_mul]
            exact mul_le_mul
              ((abs_sub _ _).trans (add_le_add (hYstep_bdd n p.1 p.2) (hMY p.1 hpIoc.2 p.2)))
              (hMa p.1 hpIoc.2 p.2) (abs_nonneg _) (by positivity)
      _ = 2 * MX * Mc + 2 * MY * Ma := by ring
  have hg₁_int (n : ℕ) : Integrable (g₁ n) ((timeMeasure t).prod P) :=
    (integrable_const (2 * MX * Mc + 2 * MY * Ma)).mono'
      (((((hXstep_pred n).sub hX.isStronglyPredictable_X).mul hY.isStronglyPredictable_drift).add
        (((hYstep_pred n).sub hY.isStronglyPredictable_X).mul hX.isStronglyPredictable_drift)).mono
        ℱ.predictable_le_prod).aestronglyMeasurable.norm (hg₁_bdd n)
  have hE₁_int (n : ℕ) : Integrable (fun ω ↦ |E₁ n ω|) P := by
    have hf_int : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        (X_step n p.1 p.2 - X p.1 p.2) * c p.1 p.2 +
          (Y_step n p.1 p.2 - Y p.1 p.2) * a p.1 p.2) ((timeMeasure t).prod P) :=
      (hg₁_int n).mono'
        (((((hXstep_pred n).sub hX.isStronglyPredictable_X).mul hY.isStronglyPredictable_drift).add
          (((hYstep_pred n).sub hY.isStronglyPredictable_X).mul
            hX.isStronglyPredictable_drift)).mono ℱ.predictable_le_prod).aestronglyMeasurable
        (.of_forall fun p ↦ by simp [g₁, Real.norm_eq_abs])
    simpa only [E₁, timeMeasure_def, ← nnvolume_def, Real.norm_eq_abs] using
      hf_int.integral_prod_right.norm
  have hE1_lim : Tendsto (fun n ↦ ∫ ω, |E₁ n ω| ∂P) atTop (𝓝 0) := by
    have hg_tend :
        Tendsto (fun n ↦ ∫ p, g₁ n p ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have h0 :
          ∫ _p : ℝ≥0 × MultiWienerSpace κ, (0 : ℝ) ∂((timeMeasure t).prod P) = 0 :=
        integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * MX * Mc + 2 * MY * Ma)
        (fun n ↦ (hg₁_int n).aestronglyMeasurable) (integrable_const _) hg₁_bdd ?_
      filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t,
        Measure.quasiMeasurePreserving_snd.ae hXstep_tendsto,
        Measure.quasiMeasurePreserving_snd.ae hYstep_tendsto] with p hpIoc hXt hYt
      have h1 := ((hXt p.1 hpIoc).sub_const (X p.1 p.2)).mul_const (c p.1 p.2)
      have h2 := ((hYt p.1 hpIoc).sub_const (Y p.1 p.2)).mul_const (a p.1 p.2)
      simpa [g₁] using (h1.add h2).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
    rw [integral_prod_symm _ (hg₁_int n)]
    refine integral_mono (hE₁_int n) (hg₁_int n).integral_prod_right fun ω ↦ ?_
    simpa only [E₁, g₁, timeMeasure_def, ← nnvolume_def] using abs_integral_le_integral_abs
  -- Step 3: `E₂ n → 0` in `L¹(P)` (plus integrability of `|E₂ n|`).
  have hE₂_int (n : ℕ) : Integrable (fun ω ↦ |E₂ n ω|) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hc k) (hHdiff_bi k n) t).integrable one_le_two).norm
  have hE2_lim : Tendsto (fun n ↦ ∫ ω, |E₂ n ω| ∂P) atTop (𝓝 0) := by
    have hterm (k : κ) : Tendsto (fun n ↦ ∫ ω, |(hW k).itoIntegral (Hdiff k n) t ω| ∂P)
        atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun n ↦ ∫ p, (Hdiff k n p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
          atTop (𝓝 0) := by
        have h0 :
            ∫ _p : ℝ≥0 × MultiWienerSpace κ, (0 : ℝ) ∂((timeMeasure t).prod P) = 0 :=
          integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ (2 * MX * Md + 2 * MY * Mb) ^ 2)
          (fun n ↦ (((hHdiff_bi k n).isStronglyPredictable.mono
            ℱ.predictable_le_prod).pow 2).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ?_) ?_
        · filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hpIoc
          rw [Real.norm_eq_abs, abs_sq]
          have h1 : |Hdiff k n p.1 p.2| ≤ 2 * MX * Md + 2 * MY * Mb := by
            calc |Hdiff k n p.1 p.2| ≤ |(X_step n p.1 p.2 - X p.1 p.2) * d k p.1 p.2| +
                  |(Y_step n p.1 p.2 - Y p.1 p.2) * b k p.1 p.2| := abs_add_le _ _
              _ ≤ (MX + MX) * Md + (MY + MY) * Mb := by
                  refine add_le_add ?_ ?_
                  · rw [abs_mul]
                    exact mul_le_mul
                      ((abs_sub _ _).trans (add_le_add (hXstep_bdd n p.1 p.2)
                        (hMX p.1 hpIoc.2 p.2)))
                      (hMd k p.1 hpIoc.2 p.2) (abs_nonneg _) (by positivity)
                  · rw [abs_mul]
                    exact mul_le_mul
                      ((abs_sub _ _).trans (add_le_add (hYstep_bdd n p.1 p.2)
                        (hMY p.1 hpIoc.2 p.2)))
                      (hMb k p.1 hpIoc.2 p.2) (abs_nonneg _) (by positivity)
              _ = 2 * MX * Md + 2 * MY * Mb := by ring
          exact sq_le_sq.mpr (h1.trans (le_abs_self _))
        · filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t,
            Measure.quasiMeasurePreserving_snd.ae hXstep_tendsto,
            Measure.quasiMeasurePreserving_snd.ae hYstep_tendsto] with p hpIoc hXt hYt
          have h1 := ((hXt p.1 hpIoc).sub_const (X p.1 p.2)).mul_const (d k p.1 p.2)
          have h2 := ((hYt p.1 hpIoc).sub_const (Y p.1 p.2)).mul_const (b k p.1 p.2)
          simpa [Hdiff] using (h1.add h2).pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend)
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← (hW k).integral_sq_itoIntegral (hc k) (hHdiff_bi k n) t]
      exact integral_abs_le_sqrt_integral_sq ((hW k).memLp_itoIntegral (hc k) (hHdiff_bi k n) t)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hterm k)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
    have hint_k (k : κ) : Integrable (fun ω ↦ |(hW k).itoIntegral (Hdiff k n) t ω|) P :=
      (((hW k).memLp_itoIntegral (hc k) (hHdiff_bi k n) t).integrable one_le_two).norm
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    exact integral_mono (hE₂_int n) (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k)
      fun ω ↦ Finset.abs_sum_le_sum_abs _ _
  -- Step 4: Bounds on increments `ΔA, ΔB, ΔM, ΔN`, and `E₃ n → 0` in `L¹(P)`.
  have hΔA_le (n j : ℕ) (hj : j < 2 ^ n) (ω : MultiWienerSpace κ) :
      |ΔA n j ω| ≤ Ma * ((t : ℝ) / (2 : ℝ) ^ n) := by
    calc |ΔA n j ω| ≤ ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), |a s ω| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _s in Set.Ioc (grid n j) (grid n (j + 1)), Ma ∂nnvolume := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ hMa s (hs.2.trans (hgrid_le n (j + 1))) ω
          exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (((hX.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable) Ma
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact hMa s (hs.2.trans (hgrid_le n (j + 1))) ω)
      _ = Ma * ((t : ℝ) / (2 : ℝ) ^ n) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub (hgrid_mono n (Nat.le_succ j)), hgrid_step n j hj]
  have hΔB_le (n j : ℕ) (hj : j < 2 ^ n) (ω : MultiWienerSpace κ) :
      |ΔB n j ω| ≤ Mc * ((t : ℝ) / (2 : ℝ) ^ n) := by
    calc |ΔB n j ω| ≤ ∫ s in Set.Ioc (grid n j) (grid n (j + 1)), |c s ω| ∂nnvolume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _s in Set.Ioc (grid n j) (grid n (j + 1)), Mc ∂nnvolume := by
          refine setIntegral_mono_on ?_
            (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ hMc s (hs.2.trans (hgrid_le n (j + 1))) ω
          exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
            (((hY.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable) Mc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
              rw [Real.norm_eq_abs, abs_abs]; exact hMc s (hs.2.trans (hgrid_le n (j + 1))) ω)
      _ = Mc * ((t : ℝ) / (2 : ℝ) ^ n) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, nnvolume_Ioc,
            ENNReal.coe_toReal, NNReal.coe_sub (hgrid_mono n (Nat.le_succ j)), hgrid_step n j hj]
  have hΔM_4 (n j : ℕ) (hj : j < 2 ^ n) :
      Integrable (fun ω ↦ (ΔM n j ω) ^ 4) P ∧
        ∫ ω, (ΔM n j ω) ^ 4 ∂P ≤
          80 * ((Fintype.card κ : ℝ) * Mb ^ 2 * ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
    have h4 := integral_pow_four_multiItoIntegral_sub_le b_t hMb_nn hb_t_pred hb_t_bdd
      (hgrid_mono n (Nat.le_succ j))
    rw [hgrid_step n j hj] at h4
    have hae : (fun ω ↦ (multiItoIntegral b_t (grid n (j + 1)) ω -
        multiItoIntegral b_t (grid n j) ω) ^ 4) =ᵐ[P] fun ω ↦ (ΔM n j ω) ^ 4 := by
      filter_upwards [hMb_eq (grid n (j + 1)) (hgrid_le n (j + 1)),
        hMb_eq (grid n j) (hgrid_le n j)] with ω h1 h2
      dsimp only [ΔM]; rw [h1, h2]
    exact ⟨h4.1.congr hae, (integral_congr_ae hae.symm).trans_le h4.2⟩
  have hΔN_4 (n j : ℕ) (hj : j < 2 ^ n) :
      Integrable (fun ω ↦ (ΔN n j ω) ^ 4) P ∧
        ∫ ω, (ΔN n j ω) ^ 4 ∂P ≤
          80 * ((Fintype.card κ : ℝ) * Md ^ 2 * ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
    have h4 := integral_pow_four_multiItoIntegral_sub_le d_t hMd_nn hd_t_pred hd_t_bdd
      (hgrid_mono n (Nat.le_succ j))
    rw [hgrid_step n j hj] at h4
    have hae : (fun ω ↦ (multiItoIntegral d_t (grid n (j + 1)) ω -
        multiItoIntegral d_t (grid n j) ω) ^ 4) =ᵐ[P] fun ω ↦ (ΔN n j ω) ^ 4 := by
      filter_upwards [hMd_eq (grid n (j + 1)) (hgrid_le n (j + 1)),
        hMd_eq (grid n j) (hgrid_le n j)] with ω h1 h2
      dsimp only [ΔN]; rw [h1, h2]
    exact ⟨h4.1.congr hae, (integral_congr_ae hae.symm).trans_le h4.2⟩
  have hpow4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun _ ↦ by ring
  have hΔM_L2 (n j : ℕ) (hj : j < 2 ^ n) : MemLp (ΔM n j) 2 P ∧
      ∫ ω, (ΔM n j ω) ^ 2 ∂P ≤ Real.sqrt (80 * ((Fintype.card κ : ℝ) * Mb ^ 2 *
        ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2) := by
    have hlp : MemLp (ΔM n j) 2 P :=
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hc k) (hX.brownianIntegrable_diff k) (grid n (j + 1))).sub
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hc k) (hX.brownianIntegrable_diff k) (grid n j))
    have hbd := integral_abs_le_sqrt_integral_sq
      ((memLp_two_iff_integrable_sq (hlp.aestronglyMeasurable.pow 2)).mpr
        (by simp_rw [Pi.pow_apply, hpow4]; exact (hΔM_4 n j hj).1))
    simp only [Pi.pow_apply, abs_sq, hpow4] at hbd
    exact ⟨hlp, hbd.trans (Real.sqrt_le_sqrt (hΔM_4 n j hj).2)⟩
  have hΔN_L2 (n j : ℕ) (hj : j < 2 ^ n) : MemLp (ΔN n j) 2 P ∧
      ∫ ω, (ΔN n j ω) ^ 2 ∂P ≤ Real.sqrt (80 * ((Fintype.card κ : ℝ) * Md ^ 2 *
        ((t : ℝ) / (2 : ℝ) ^ n)) ^ 2) := by
    have hlp : MemLp (ΔN n j) 2 P :=
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hc k) (hY.brownianIntegrable_diff k) (grid n (j + 1))).sub
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hc k) (hY.brownianIntegrable_diff k) (grid n j))
    have hbd := integral_abs_le_sqrt_integral_sq
      ((memLp_two_iff_integrable_sq (hlp.aestronglyMeasurable.pow 2)).mpr
        (by simp_rw [Pi.pow_apply, hpow4]; exact (hΔN_4 n j hj).1))
    simp only [Pi.pow_apply, abs_sq, hpow4] at hbd
    exact ⟨hlp, hbd.trans (Real.sqrt_le_sqrt (hΔN_4 n j hj).2)⟩
  have hΔA_m (n j : ℕ) : AEStronglyMeasurable (ΔA n j) P :=
    (((hX.isStronglyPredictable_drift.isStronglyProgressive.integral_Ioc
      nnvolume (grid n j)).stronglyAdapted (grid n (j + 1))).mono (ℱ.le _)).aestronglyMeasurable
  have hΔB_m (n j : ℕ) : AEStronglyMeasurable (ΔB n j) P :=
    (((hY.isStronglyPredictable_drift.isStronglyProgressive.integral_Ioc
      nnvolume (grid n j)).stronglyAdapted (grid n (j + 1))).mono (ℱ.le _)).aestronglyMeasurable
  have hE3_term_int (n j : ℕ) (hj : j < 2 ^ n) :
      Integrable (fun ω ↦ |ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω +
        ΔM n j ω * ΔB n j ω|) P := by
    have h1 : Integrable (fun ω ↦ ΔA n j ω * ΔB n j ω) P :=
      (integrable_const (Ma * Mc * ((t : ℝ) / (2 : ℝ) ^ n) ^ 2)).mono'
        ((hΔA_m n j).mul (hΔB_m n j)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |ΔA n j ω| * |ΔB n j ω| ≤ (Ma * ((t : ℝ) / (2 : ℝ) ^ n)) *
                (Mc * ((t : ℝ) / (2 : ℝ) ^ n)) :=
              mul_le_mul (hΔA_le n j hj ω) (hΔB_le n j hj ω) (abs_nonneg _) (by positivity)
            _ = _ := by ring)
    have h2 : Integrable (fun ω ↦ ΔA n j ω * ΔN n j ω) P :=
      (((hΔN_L2 n j hj).1.integrable one_le_two).norm.const_mul
        (Ma * ((t : ℝ) / (2 : ℝ) ^ n))).mono'
        ((hΔA_m n j).mul (hΔN_L2 n j hj).1.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hΔA_le n j hj ω) (abs_nonneg _))
    have h3 : Integrable (fun ω ↦ ΔM n j ω * ΔB n j ω) P :=
      (((hΔM_L2 n j hj).1.integrable one_le_two).norm.const_mul
        (Mc * ((t : ℝ) / (2 : ℝ) ^ n))).mono'
        ((hΔM_L2 n j hj).1.aestronglyMeasurable.mul (hΔB_m n j))
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΔB_le n j hj ω) (abs_nonneg _))
    exact ((h1.add h2).add h3).norm
  have hE₃_int (n : ℕ) : Integrable (fun ω ↦ |E₃ n ω|) P :=
    (integrable_finsetSum (Finset.range (2 ^ n)) fun j hj ↦
      hE3_term_int n j (Finset.mem_range.mp hj)).mono'
      (Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ n)) fun j hj ↦
        (((hΔA_m n j).mul (hΔB_m n j)).add
          ((hΔA_m n j).mul (hΔN_L2 n j (Finset.mem_range.mp hj)).1.aestronglyMeasurable)
          |>.add ((hΔM_L2 n j (Finset.mem_range.mp hj)).1.aestronglyMeasurable.mul
            (hΔB_m n j)))).norm
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact Finset.abs_sum_le_sum_abs _ _)
  have hE3_lim : Tendsto (fun n ↦ ∫ ω, |E₃ n ω| ∂P) atTop (𝓝 0) := by
    let C3 : ℝ := Ma * Mc * (t : ℝ) ^ 2 +
      (Ma * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2) +
       Mc * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2)) *
        (t : ℝ) * Real.sqrt (t : ℝ)
    have hbd (n : ℕ) : ∫ ω, |E₃ n ω| ∂P ≤ C3 / Real.sqrt ((2 : ℝ) ^ n) := by
      have hterm_bd (j : ℕ) (hj : j < 2 ^ n) :
          ∫ ω, |ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω +
            ΔM n j ω * ΔB n j ω| ∂P ≤
            Ma * Mc * ((t : ℝ) / (2 : ℝ) ^ n) ^ 2 +
            Ma * ((t : ℝ) / (2 : ℝ) ^ n) *
              Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2 *
                ((t : ℝ) / (2 : ℝ) ^ n)) +
            Mc * ((t : ℝ) / (2 : ℝ) ^ n) *
              Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2 *
                ((t : ℝ) / (2 : ℝ) ^ n)) := by
        let h : ℝ := (t : ℝ) / (2 : ℝ) ^ n
        have hh_nn : 0 ≤ h := by positivity
        have hdom : Integrable (fun ω ↦ Ma * Mc * h ^ 2 + Ma * h * |ΔN n j ω| +
            Mc * h * |ΔM n j ω|) P :=
          ((integrable_const _).add
            (((hΔN_L2 n j hj).1.integrable one_le_two).norm.const_mul _)).add
            (((hΔM_L2 n j hj).1.integrable one_le_two).norm.const_mul _)
        have hpt (ω : MultiWienerSpace κ) :
            |ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω + ΔM n j ω * ΔB n j ω| ≤
              Ma * Mc * h ^ 2 + Ma * h * |ΔN n j ω| + Mc * h * |ΔM n j ω| := by
          calc _ ≤ |ΔA n j ω * ΔB n j ω| + |ΔA n j ω * ΔN n j ω| +
                |ΔM n j ω * ΔB n j ω| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ Ma * Mc * h ^ 2 + Ma * h * |ΔN n j ω| + Mc * h * |ΔM n j ω| := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · rw [abs_mul]
                  calc |ΔA n j ω| * |ΔB n j ω| ≤ (Ma * h) * (Mc * h) :=
                        mul_le_mul (hΔA_le n j hj ω) (hΔB_le n j hj ω)
                          (abs_nonneg _) (by positivity)
                    _ = Ma * Mc * h ^ 2 := by ring
                · rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (hΔA_le n j hj ω) (abs_nonneg _)
                · rw [abs_mul, mul_comm]
                  exact mul_le_mul_of_nonneg_right (hΔB_le n j hj ω) (abs_nonneg _)
        have hN_bd : ∫ ω, |ΔN n j ω| ∂P ≤
            Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2 * h) := by
          refine ((integral_abs_le_sqrt_integral_sq (hΔN_L2 n j hj).1).trans
            (Real.sqrt_le_sqrt (hΔN_L2 n j hj).2)).trans_eq ?_
          congr 1; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 80), Real.sqrt_sq (by positivity)]
          ring
        have hM_bd : ∫ ω, |ΔM n j ω| ∂P ≤
            Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2 * h) := by
          refine ((integral_abs_le_sqrt_integral_sq (hΔM_L2 n j hj).1).trans
            (Real.sqrt_le_sqrt (hΔM_L2 n j hj).2)).trans_eq ?_
          congr 1; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 80), Real.sqrt_sq (by positivity)]
          ring
        calc ∫ ω, |ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω +
              ΔM n j ω * ΔB n j ω| ∂P
            ≤ ∫ ω, (Ma * Mc * h ^ 2 + Ma * h * |ΔN n j ω| + Mc * h * |ΔM n j ω|) ∂P :=
              integral_mono (hE3_term_int n j hj) hdom hpt
          _ = Ma * Mc * h ^ 2 + Ma * h * (∫ ω, |ΔN n j ω| ∂P) +
                Mc * h * (∫ ω, |ΔM n j ω| ∂P) := by
              have hN1 : Integrable (fun ω ↦ Ma * h * |ΔN n j ω|) P :=
                (((hΔN_L2 n j hj).1.integrable one_le_two).norm.const_mul (Ma * h)).congr
                  (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
              have hM1 : Integrable (fun ω ↦ Mc * h * |ΔM n j ω|) P :=
                (((hΔM_L2 n j hj).1.integrable one_le_two).norm.const_mul (Mc * h)).congr
                  (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
              have h12 : Integrable (fun ω ↦ Ma * Mc * h ^ 2 + Ma * h * |ΔN n j ω|) P :=
                (integrable_const _).add hN1
              rw [integral_add h12 hM1, integral_add (integrable_const _) hN1,
                integral_const, smul_eq_mul, integral_const_mul, integral_const_mul]
              simp
          _ ≤ _ := add_le_add
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN_bd (by positivity)))
              (mul_le_mul_of_nonneg_left hM_bd (by positivity))
      have hstep_sum : ∫ ω, |E₃ n ω| ∂P ≤
          ∑ j ∈ Finset.range (2 ^ n),
            ∫ ω, |ΔA n j ω * ΔB n j ω + ΔA n j ω * ΔN n j ω +
              ΔM n j ω * ΔB n j ω| ∂P := by
        rw [← integral_finsetSum (Finset.range (2 ^ n)) fun j hj ↦
          hE3_term_int n j (Finset.mem_range.mp hj)]
        exact integral_mono (hE₃_int n)
          (integrable_finsetSum (Finset.range (2 ^ n)) fun j hj ↦
            hE3_term_int n j (Finset.mem_range.mp hj))
          fun ω ↦ Finset.abs_sum_le_sum_abs _ _
      refine hstep_sum.trans ((Finset.sum_le_sum fun j hj ↦
        hterm_bd j (Finset.mem_range.mp hj)).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) :=
        Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      have h1 : (2 : ℝ) ^ n * (Ma * Mc * ((t : ℝ) / (2 : ℝ) ^ n) ^ 2) ≤
          Ma * Mc * (t : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) ^ n) := by
        have heq : (2 : ℝ) ^ n * (Ma * Mc * ((t : ℝ) / (2 : ℝ) ^ n) ^ 2) =
            Ma * Mc * (t : ℝ) ^ 2 / (2 : ℝ) ^ n := by field_simp
        rw [heq]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have := mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg ((2 : ℝ) ^ n))
        rwa [mul_one, Real.mul_self_sqrt h2pos.le] at this
      have h2 : (2 : ℝ) ^ n * (Ma * ((t : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2 *
            ((t : ℝ) / (2 : ℝ) ^ n))) =
          Ma * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2) *
            (t : ℝ) * Real.sqrt (t : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div t.coe_nonneg]; field_simp
      have h3 : (2 : ℝ) ^ n * (Mc * ((t : ℝ) / (2 : ℝ) ^ n) *
          Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2 *
            ((t : ℝ) / (2 : ℝ) ^ n))) =
          Mc * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2) *
            (t : ℝ) * Real.sqrt (t : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div t.coe_nonneg]; field_simp
      have hdiv : C3 / Real.sqrt ((2 : ℝ) ^ n) =
          Ma * Mc * (t : ℝ) ^ 2 / Real.sqrt ((2 : ℝ) ^ n) +
          Ma * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Md ^ 2) *
            (t : ℝ) * Real.sqrt (t : ℝ) / Real.sqrt ((2 : ℝ) ^ n) +
          Mc * Real.sqrt (Real.sqrt 80 * (Fintype.card κ : ℝ) * Mb ^ 2) *
            (t : ℝ) * Real.sqrt (t : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by
        dsimp only [C3]; ring
      rw [mul_add, mul_add, hdiv]; linarith [h1, h2, h3]
    have hinv_lim : Tendsto (fun n : ℕ ↦ C3 / Real.sqrt ((2 : ℝ) ^ n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) ^ n)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦
          (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
            (Real.sqrt_le_sqrt hx))⟩).comp h1
      simpa using tendsto_const_nhds.div_atTop h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd
  -- Step 5: `E₄ n → 0` in `L²(P)` by martingale-difference orthogonality.
  obtain ⟨hE₄_int, hE4_lim⟩ : (∀ n, Integrable (fun ω ↦ |E₄ n ω|) P) ∧
      Tendsto (fun n ↦ ∫ ω, |E₄ n ω| ∂P) atTop (𝓝 0) :=
    mul_E4_tendsto hX.isStronglyPredictable_diff hY.isStronglyPredictable_diff
      hX.brownianIntegrable_diff hY.brownianIntegrable_diff t Mb Md hMb_nn hMb hMd hΔM_4 hΔN_4
  -- Step 6: Conclude `∫ |LHS - RHS| ∂P = 0`, hence `LHS =ᵐ[P] RHS`.
  have hLHS_int : Integrable LHS P := by
    have hXYt : Integrable (fun ω ↦ X t ω * Y t ω) P :=
      (integrable_const (MX * MY)).mono'
        (((hX.isStronglyPredictable_X.stronglyAdapted t).mul
          (hY.isStronglyPredictable_X.stronglyAdapted t)).mono (ℱ.le t)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hMX t le_rfl ω) (hMY t le_rfl ω) (abs_nonneg _) hMX_nn)
    have hXY0 : Integrable (fun ω ↦ X₀ ω * Y₀ ω) P :=
      ((integrable_const (MX * MY)).mono'
        (((hX.isStronglyPredictable_X.stronglyAdapted 0).mul
          (hY.isStronglyPredictable_X.stronglyAdapted 0)).mono (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
          exact mul_le_mul (hMX 0 zero_le ω) (hMY 0 zero_le ω) (abs_nonneg _) hMX_nn)).congr
        (by
          filter_upwards [hX.zero_ae_eq, hY.zero_ae_eq] with ω h1 h2
          simp only [Pi.mul_apply, h1, h2])
    exact hXYt.sub hXY0
  have hRHS_int : Integrable RHS P := by
    obtain ⟨Mnd, hMnd⟩ := hbdd_drift t
    have h1 : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, newDrift s ω ∂nnvolume) P := by
      have hprod : Integrable (Function.uncurry newDrift) ((timeMeasure t).prod P) :=
        (integrable_const (max 0 Mnd)).mono'
          ((hpred_drift.mono ℱ.predictable_le_prod).aestronglyMeasurable)
          (by
            filter_upwards [ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with p hpIoc
            rw [Real.norm_eq_abs, Function.uncurry_apply_pair]
            exact (hMnd p.1 hpIoc.2 p.2).trans (le_max_right _ _))
      simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
        hprod.integral_prod_right
    have h2 : Integrable (multiItoIntegral newDiff t) P :=
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hW k).memLp_itoIntegral (hc k)
          (brownianIntegrable_of_local_bound (hpred_diff k) fun T ↦ by
            obtain ⟨M, hM⟩ := hbdd_diff T; exact ⟨M, hM k⟩) t).integrable one_le_two
    exact h1.add h2
  have htot_lim : Tendsto (fun n ↦ (∫ ω, |E₁ n ω| ∂P) + (∫ ω, |E₂ n ω| ∂P) +
      (∫ ω, |E₃ n ω| ∂P) + (∫ ω, |E₄ n ω| ∂P)) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hE1_lim.add hE2_lim).add hE3_lim).add hE4_lim
  have hle_sum (n : ℕ) : ∫ ω, |LHS ω - RHS ω| ∂P ≤
      (∫ ω, |E₁ n ω| ∂P) + (∫ ω, |E₂ n ω| ∂P) +
      (∫ ω, |E₃ n ω| ∂P) + (∫ ω, |E₄ n ω| ∂P) := by
    have hi12 : Integrable (fun ω ↦ |E₁ n ω| + |E₂ n ω|) P :=
      (hE₁_int n).add (hE₂_int n)
    have hi123 : Integrable (fun ω ↦ |E₁ n ω| + |E₂ n ω| + |E₃ n ω|) P :=
      hi12.add (hE₃_int n)
    rw [← integral_add (hE₁_int n) (hE₂_int n), ← integral_add hi12 (hE₃_int n),
      ← integral_add hi123 (hE₄_int n)]
    refine integral_mono_ae (hLHS_int.sub hRHS_int).norm (hi123.add (hE₄_int n)) ?_
    filter_upwards [hdecomp n] with ω hω
    rw [hω]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hint_zero : ∫ ω, |LHS ω - RHS ω| ∂P = 0 :=
    le_antisymm (ge_of_tendsto htot_lim (.of_forall hle_sum))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    (hLHS_int.sub hRHS_int).norm).mp hint_zero
  filter_upwards [hae0] with ω hω
  have heq : LHS ω = RHS ω := sub_eq_zero.mp (abs_eq_zero.mp hω)
  dsimp only [LHS, RHS] at heq; linarith

/-- Square of a locally bounded multi-Brownian Itô process (special case of the product rule). -/
theorem IsBoundedMultiItoProcess.sq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsBoundedMultiItoProcess X X₀ a b) :
    IsBoundedMultiItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have h := hX.mul hX
  have h1 : (fun t ω ↦ X t ω * X t ω) = fun t ω ↦ (X t ω) ^ 2 := by ext; ring
  have h2 : (fun ω ↦ X₀ ω * X₀ ω) = fun ω ↦ (X₀ ω) ^ 2 := by ext; ring
  have h3 : (fun t ω ↦ X t ω * a t ω + X t ω * a t ω + ∑ k : κ, b k t ω * b k t ω) =
      fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2 := by
    ext t ω; simp only [pow_two]; ring
  have h4 : (fun k t ω ↦ X t ω * b k t ω + X t ω * b k t ω) =
      fun k t ω ↦ 2 * X t ω * b k t ω := by ext; ring
  rwa [h1, h2, h3, h4] at h

end ItoProductRule

end ProbabilityTheory
