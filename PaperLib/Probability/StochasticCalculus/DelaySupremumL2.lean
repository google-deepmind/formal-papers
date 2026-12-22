module

public import PaperLib.Probability.StochasticCalculus.DelayPath
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Running-Supremum and Iterated `L²` Maximal Estimates for Delay Itô Integrals

This module provides reusable `L²` maximal estimates, iterated-integral Grönwall bounds, and
delay-path Lipschitz energy inequalities for multidimensional stochastic differential delay
equations driven by `IsFilteredIndepPreBrownian`:

1. **Pathwise running supremum**:
   `ProbabilityTheory.runningSupDelay` (`sup_{u ∈ [0, t]} |Z u ω|`) with nonnegativity,
   monotonicity, pointwise bound, and countable rational supremum representation.
2. **Iterated integral Grönwall estimate**:
   `ProbabilityTheory.iterated_integral_bound_delay`.
3. **Multi-Brownian `L²` maximal bounds**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.indepMultiIto_sub_indist_delay`,
   `ProbabilityTheory.memLp_and_integral_sq_runningSupDelay_ito_le`,
   `ProbabilityTheory.delay_diff_sq_sum_le`, and
   `ProbabilityTheory.memLp_and_integral_sq_sum_runningSupDelay_le`.

## Main declarations

* `ProbabilityTheory.runningSupDelay`, `ProbabilityTheory.runningSupDelay_def`,
  `ProbabilityTheory.runningSupDelay_nonneg`, `ProbabilityTheory.abs_le_runningSupDelay`,
  `ProbabilityTheory.runningSupDelay_mono`, `ProbabilityTheory.runningSupDelay_eq_iSup_rat`
* `ProbabilityTheory.iterated_integral_bound_delay`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.indepMultiIto_sub_indist_delay`
* `ProbabilityTheory.memLp_and_integral_sq_runningSupDelay_ito_le`,
  `ProbabilityTheory.delay_diff_sq_sum_le`,
  `ProbabilityTheory.memLp_and_integral_sq_sum_runningSupDelay_le`

## References

* Guangqiang Lan, Qi Liu, *Mean square exponential stability of numerical methods for stochastic
  differential delay equations*, arXiv:2306.12116 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pathwise Running Supremum and Iterated Integral Bound -/

section RunningSupDelay

/-- Pathwise running supremum `sup_{u ∈ [0, t]} |Z u ω|` for a real-valued stochastic process
`Z : ℝ≥0 → Ω → ℝ`. -/
def runningSupDelay {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 t)

/-- Definitional unfolding lemma for `ProbabilityTheory.runningSupDelay`. -/
theorem runningSupDelay_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSupDelay Z t ω = sSup ((fun u ↦ |Z u ω|) '' Set.Icc 0 t) := by rfl

/-- The running supremum `runningSupDelay Z t ω` is nonnegative whenever `Z · ω` is continuous. -/
theorem runningSupDelay_nonneg {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) :
    0 ≤ runningSupDelay Z t ω :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image hc.abs).bddAbove
    ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)

/-- Pointwise bound `|Z s ω| ≤ runningSupDelay Z t ω` for `s ≤ t` on continuous paths. -/
theorem abs_le_runningSupDelay {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) (hs : s ≤ t) :
    |Z s ω| ≤ runningSupDelay Z t ω :=
  le_csSup (isCompact_Icc.image hc.abs).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩

/-- Monotonicity of `runningSupDelay Z · ω` on continuous paths. -/
theorem runningSupDelay_mono {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun u ↦ Z u ω)) (hst : s ≤ t) :
    runningSupDelay Z s ω ≤ runningSupDelay Z t ω :=
  csSup_le_csSup (isCompact_Icc.image hc.abs).bddAbove
    ⟨|Z 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (Set.image_mono (Set.Icc_subset_Icc_right hst))

/-- Countable rational supremum representation of `runningSupDelay` on continuous paths. -/
theorem runningSupDelay_eq_iSup_rat {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hc : Continuous (fun r ↦ Z r ω)) (s : ℝ≥0) :
    runningSupDelay Z s ω =
      ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0 := by
  have hbdd : BddAbove (Set.range fun q : ℚ ↦
      if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0) := by
    refine ⟨runningSupDelay Z s ω, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    by_cases hqs : (q : ℝ).toNNReal ≤ s
    · rw [ite_eq_left hqs]; exact abs_le_runningSupDelay hc hqs
    · rw [ite_eq_right hqs]; exact runningSupDelay_nonneg hc
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨|Z 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · refine le_ciSup_of_le hbdd (0 : ℚ) ?_
      dsimp only
      have h0s : ((0 : ℚ) : ℝ).toNNReal ≤ s := by simp
      rw [ite_eq_left h0s]; simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hc.abs.continuousAt (x := u)) ε hε
      let a : ℝ := max 0 ((u : ℝ) - δ / 2)
      have hau : a < (u : ℝ) := max_lt (NNReal.coe_pos.mpr hu0) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hau
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := (le_max_left 0 _).trans hq1.le
      have hq_coe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nn
      have hq'u : (q : ℝ).toNNReal ≤ u := by
        rw [← NNReal.coe_le_coe, hq_coe]; exact hq2.le
      have hdist : dist (q : ℝ).toNNReal u < δ := by
        rw [NNReal.dist_eq, hq_coe, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq2.le)]
        have : (u : ℝ) - δ / 2 ≤ (q : ℝ) := (le_max_right 0 _).trans hq1.le
        linarith
      have hclose := hδ_cont hdist
      rw [Real.dist_eq, abs_sub_comm] at hclose
      have hle_q' : |Z u ω| ≤ |Z (q : ℝ).toNNReal ω| + ε := by
        linarith [(le_abs_self _).trans hclose.le]
      have hsup_ge : |Z (q : ℝ).toNNReal ω| ≤
          ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ s then |Z (q : ℝ).toNNReal ω| else 0 := by
        refine le_ciSup_of_le hbdd q ?_
        rw [ite_eq_left (hq'u.trans hu.2)]
      linarith
  · refine ciSup_le fun q ↦ ?_
    by_cases hqs : (q : ℝ).toNNReal ≤ s
    · rw [ite_eq_left hqs]; exact abs_le_runningSupDelay hc hqs
    · rw [ite_eq_right hqs]; exact runningSupDelay_nonneg hc

/-- Iterated Picard-type integral Grönwall estimate on `[0, T]`: if `0 ≤ f n t`, `f 0 t ≤ B`, and
`f (n + 1) t ≤ C * ∫ s in Ioc 0 t, f n s`, then `f n t ≤ (C * t) ^ n / n! * B`. -/
theorem iterated_integral_bound_delay {f : ℕ → ℝ → ℝ} {T C B : ℝ} (hC : 0 ≤ C)
    (hf_nonneg : ∀ n t, 0 ≤ t → 0 ≤ f n t)
    (hf0 : ∀ t ∈ Set.Icc 0 T, f 0 t ≤ B)
    (hstep : ∀ n, ∀ t ∈ Set.Icc 0 T, f (n + 1) t ≤ C * ∫ s in Set.Ioc 0 t, f n s) :
    ∀ n, ∀ t ∈ Set.Icc 0 T, f n t ≤ (C * t) ^ n / (n.factorial : ℝ) * B := by
  intro n
  induction n with
  | zero =>
      intro t ht; simpa using hf0 t ht
  | succ n ih =>
      intro t ht
      have hrhs_int : IntegrableOn (fun s ↦ (C * s) ^ n / (n.factorial : ℝ) * B)
          (Set.Ioc 0 t) volume :=
        (((continuous_id.const_mul C).pow n).div_const _ |>.mul_const _).integrableOn_Ioc
      have hint_le : ∫ s in Set.Ioc 0 t, f n s ≤
          ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B := by
        refine integral_mono_of_nonneg ?_ hrhs_int ?_
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hf_nonneg n s hs.1.le
        · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ih s ⟨hs.1.le, hs.2.trans ht.2⟩
      have heval : ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B =
          (C ^ n * B / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
        have hpull : (fun s : ℝ ↦ (C * s) ^ n / (n.factorial : ℝ) * B) =
            fun s : ℝ ↦ (C ^ n * B / (n.factorial : ℝ)) * s ^ n := by
          ext s; rw [mul_pow]; ring
        rw [hpull, integral_const_mul, ← intervalIntegral.integral_of_le ht.1, integral_pow]
        simp
      calc f (n + 1) t
          ≤ C * ∫ s in Set.Ioc 0 t, f n s := hstep n t ht
        _ ≤ C * ∫ s in Set.Ioc 0 t, (C * s) ^ n / (n.factorial : ℝ) * B :=
            mul_le_mul_of_nonneg_left hint_le hC
        _ = C * ((C ^ n * B / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1 : ℝ))) := by
            rw [heval]
        _ = (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) * B := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ,
              pow_succ]
            field_simp

end RunningSupDelay

/-! ### 2. Multi-Brownian `L²` Maximal Estimates for Delay Paths -/

section MultiBrownianL2

private lemma ae_timeMeasure_le_delay (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t :=
  (ae_mem_Ioc_timeMeasure t).mono fun _ hu ↦ hu.2

private lemma integral_timeMeasure_eq_setIntegral (t : ℝ≥0) (f : ℝ≥0 → ℝ) :
    ∫ s, f s ∂(timeMeasure t) = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s.toNNReal := by
  rw [integral_timeMeasure, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

private lemma memLp_integral_Ioc_abs_delay {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {β : ℝ≥0 → Ω → ℝ}
    (hβ : BrownianIntegrable ℱ P β) (T : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume) 2 P ∧
      ∫ ω, (∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume) ^ 2 ∂P ≤
        (T : ℝ) * ∫ p, (β p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have habs_pred : IsStronglyPredictable ℱ (fun s ω ↦ |β s ω|) :=
    hβ.isStronglyPredictable.norm
  have hD_sm : StronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume) :=
    ((isStronglyPredictable_integral_Ioc habs_pred).stronglyAdapted T).mono (ℱ.le T)
  have hpoint : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume) ^ 2 ≤
        (T : ℝ) * ∫ s in Set.Ioc 0 T, (β s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hβ.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω
    have hsq : IntegrableOn (fun s ↦ |β s ω| ^ 2) (Set.Ioc 0 T) nnvolume := by
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, sq_abs] using
        (hω T).integrable_sq
    have hfin : nnvolume (Set.Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
    have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq (fun s ↦ |β s ω|)
      (Set.Ioc 0 T) hfin hsq
    simpa only [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, sq_abs] using hcs
  have hrew (ω : Ω) :
      ∫ s in Set.Ioc 0 T, (β s ω) ^ 2 ∂nnvolume = ∫ s, (β s ω) ^ 2 ∂(timeMeasure T) := by
    rw [timeMeasure_eq_nnvolume_restrict]
  simp_rw [hrew] at hpoint
  have hb2 := hβ.memLp_timeMeasure T
  have hrhs_int : Integrable (fun ω ↦ (T : ℝ) * ∫ s, (β s ω) ^ 2 ∂(timeMeasure T)) P :=
    hb2.integrable_sq.integral_prod_right.const_mul (T : ℝ)
  have hsq_int : Integrable (fun ω ↦ (∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume) ^ 2) P :=
    Integrable.mono' hrhs_int (hD_sm.pow 2).aestronglyMeasurable
      (hpoint.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hD_sm.aestronglyMeasurable).mpr hsq_int, ?_⟩
  exact (integral_mono_ae hsq_int hrhs_int hpoint).trans_eq
    ((integral_const_mul _ _).trans
      (congrArg ((T : ℝ) * ·) (integral_prod_symm _ hb2.integrable_sq).symm))

/-- Linearity of subtraction for `indepMultiIto` up to `P`-indistinguishability. -/
theorem IsFilteredIndepPreBrownian.indepMultiIto_sub_indist_delay {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {H₁ H₂ : κ → ℝ≥0 → Ω → ℝ}
    (h₁ : ∀ k, BrownianIntegrable ℱ P (H₁ k)) (h₂ : ∀ k, BrownianIntegrable ℱ P (H₂ k)) :
    indepMultiIto hB (fun k ↦ H₁ k - H₂ k) ≡ᵐ[P] indepMultiIto hB H₁ - indepMultiIto hB H₂ := by
  filter_upwards [ae_all_iff.mpr fun k ↦
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hcB k) (h₁ k) (h₂ k)]
    with ω hω t
  simp only [Pi.sub_apply, indepMultiIto_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

/-- Scalar `L²` running-supremum estimate for `Z t ω = ∫₀^t β s ω ds + indepMultiIto hB γ t ω`:
`runningSupDelay Z T` is in `L²(P)` and `E[(runningSupDelay Z T)^2] ≤ 2 T ‖β‖² + 8 ∑ k ‖γ k‖²`. -/
theorem memLp_and_integral_sq_runningSupDelay_ito_le {κ Ω : Type*} [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {Z β : ℝ≥0 → Ω → ℝ} {γ : κ → ℝ≥0 → Ω → ℝ}
    (hZ_sa : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hβ : BrownianIntegrable ℱ P β) (hγ : ∀ k, BrownianIntegrable ℱ P (γ k))
    (hZ_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Z t ω = (∫ s in Set.Ioc 0 t, β s ω ∂nnvolume) + indepMultiIto hB γ t ω)
    (T : ℝ≥0) :
    MemLp (fun ω ↦ runningSupDelay Z T ω) 2 P ∧
      ∫ ω, (runningSupDelay Z T ω) ^ 2 ∂P ≤
        2 * (T : ℝ) * ∫ p, (β p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) +
          8 * ∑ k : κ, ∫ p, (γ k p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
  have := hB.isProbabilityMeasure
  let D : Ω → ℝ := fun ω ↦ ∫ s in Set.Ioc 0 T, |β s ω| ∂nnvolume
  let M_I : ℝ≥0 → Ω → ℝ := indepMultiIto hB γ
  let S_M : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |M_I t ω|) '' Set.Icc 0 T)
  let S : Ω → ℝ := fun ω ↦ runningSupDelay Z T ω
  have hD := memLp_integral_Ioc_abs_delay hβ T
  have hM_mart := hB.martingale_indepMultiIto hcB hγ
  have hM_cont := hB.ae_continuous_indepMultiIto hcB hγ
  have hM_T := hB.memLp_indepMultiIto hcB hγ T
  have hSM_lp := hM_mart.memLp_sSup_abs_Icc hM_cont T hM_T
  have hSM_sq := hM_mart.integral_sq_sSup_abs_Icc_le hM_cont T hM_T
  have hqv_eq : ∫ ω, M_I T ω ^ 2 ∂P =
      ∑ k : κ, ∫ p, (γ k p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
    rw [hB.integral_sq_indepMultiIto hcB hγ T]
    simp_rw [multiItoQuadVar_apply, itoQuadVar_apply]
    have hk_sq (k : κ) :
        Integrable (fun p : ℝ≥0 × Ω ↦ (γ k p.1 p.2) ^ 2) ((timeMeasure T).prod P) :=
      ((hγ k).memLp_timeMeasure T).integrable_sq
    have hk_int (k : κ) : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, (γ k s ω) ^ 2 ∂nnvolume) P := by
      simpa only [timeMeasure_eq_nnvolume_restrict] using (hk_sq k).integral_prod_right
    rw [integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [timeMeasure_eq_nnvolume_restrict] using (integral_prod_symm _ (hk_sq k)).symm
  have hS_aem : AEStronglyMeasurable S P := by
    have hm : Measurable (fun ω ↦
        ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ T then |Z (q : ℝ).toNNReal ω| else 0) :=
      Measurable.iSup fun q ↦ by
        by_cases hqT : (q : ℝ).toNNReal ≤ T
        · simp only [hqT, ↓reduceIte]
          exact ((hZ_sa _).mono (ℱ.le _)).norm.measurable
        · simp only [hqT, ↓reduceIte]; exact measurable_const
    exact hm.aestronglyMeasurable.congr (hZ_cont.mono fun ω hc ↦
      (runningSupDelay_eq_iSup_rat hc T).symm)
  have hpoint : ∀ᵐ ω ∂P, 0 ≤ S ω ∧ S ω ≤ D ω + S_M ω := by
    filter_upwards [hZ_eq, hZ_cont, hM_cont, hβ.locallyBrownianIntegrable.ae_integrableOn]
      with ω hω hcZ hcM hint
    refine ⟨runningSupDelay_nonneg hcZ, csSup_le ⟨|Z 0 ω|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hAt : |∫ s in Set.Ioc 0 t, β s ω ∂nnvolume| ≤ D ω := by
      have hn : |∫ s in Set.Ioc 0 t, β s ω ∂nnvolume| ≤
          ∫ s in Set.Ioc 0 t, |β s ω| ∂nnvolume := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ β s ω)
      exact hn.trans (setIntegral_mono_set (hint T).norm (.of_forall fun _ ↦ abs_nonneg _)
        (.of_forall (Set.Ioc_subset_Ioc_right ht.2)))
    have hMt : |M_I t ω| ≤ S_M ω :=
      le_csSup (isCompact_Icc.image hcM.abs).bddAbove ⟨t, ht, rfl⟩
    change |Z t ω| ≤ D ω + S_M ω
    rw [hω t]
    exact (abs_add_le _ _).trans (add_le_add hAt hMt)
  have hS_lp : MemLp S 2 P := (hD.1.add hSM_lp).mono hS_aem (hpoint.mono fun ω ⟨hnn, hle⟩ ↦ by
    change ‖S ω‖ ≤ ‖D ω + S_M ω‖
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg (hnn.trans hle)])
  have hsq_ae : ∀ᵐ ω ∂P, S ω ^ 2 ≤ 2 * D ω ^ 2 + 2 * S_M ω ^ 2 :=
    hpoint.mono fun ω ⟨hnn, hle⟩ ↦ by
      have := pow_le_pow_left₀ hnn hle 2
      nlinarith [sq_nonneg (D ω - S_M ω)]
  have h1i : Integrable (fun ω ↦ 2 * D ω ^ 2) P := hD.1.integrable_sq.const_mul 2
  have h2i : Integrable (fun ω ↦ 2 * S_M ω ^ 2) P := hSM_lp.integrable_sq.const_mul 2
  have hsum_i : Integrable (fun ω ↦ 2 * D ω ^ 2 + 2 * S_M ω ^ 2) P := h1i.add h2i
  refine ⟨hS_lp, (integral_mono_ae hS_lp.integrable_sq hsum_i hsq_ae).trans ?_⟩
  rw [integral_add h1i h2i, integral_const_mul, integral_const_mul]
  have hD2 : 2 * ∫ ω, D ω ^ 2 ∂P ≤
      2 * (T : ℝ) * ∫ p, (β p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
    have := mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hM2 : 2 * ∫ ω, S_M ω ^ 2 ∂P ≤
      8 * ∑ k : κ, ∫ p, (γ k p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) := by
    have := mul_le_mul_of_nonneg_left (hSM_sq.trans_eq (congrArg (4 * ·) hqv_eq))
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  linarith

/-- Pathwise Lipschitz delay difference bound: on continuous paths `U · ω, V · ω` sharing
initial history `ξ ω`, `(‖U_s - V_s‖ + ‖U^del_s - V^del_s‖)^2` is bounded by `4` times the sum
of squared coordinate running suprema of `U - V` up to `s`. -/
theorem delay_diff_sq_sum_le {d Ω : Type*} [Fintype d] {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf_nonneg : ∀ s, 0 ≤ τf s)
    (ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ d))
    {U V : ℝ≥0 → Ω → EuclideanSpace ℝ d} {ω : Ω}
    (hcU : Continuous (fun s ↦ U s ω)) (hcV : Continuous (fun s ↦ V s ω)) (s : ℝ≥0) :
    (‖predictableLeftSample U s ω - predictableLeftSample V s ω‖ +
      ‖delayPredictableSample τf ξ U s ω - delayPredictableSample τf ξ V s ω‖) ^ 2 ≤
      4 * ∑ j : d, runningSupDelay (fun r ω' ↦ (U r ω' - V r ω').ofLp j) s ω ^ 2 := by
  have hcUV (j : d) : Continuous (fun r ↦ (U r ω - V r ω).ofLp j) :=
    (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp (hcU.sub hcV)
  have h1 : ‖predictableLeftSample U s ω - predictableLeftSample V s ω‖ ^ 2 ≤
      ∑ j : d, runningSupDelay (fun r ω' ↦ (U r ω' - V r ω').ofLp j) s ω ^ 2 := by
    rw [predictableLeftSample_eq_of_continuous hcU s, predictableLeftSample_eq_of_continuous hcV s,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le_runningSupDelay (Z := fun r ω' ↦ (U r ω' - V r ω').ofLp j)
        (s := s) (hcUV j) le_rfl) 2
  have h2 : ‖delayPredictableSample τf ξ U s ω - delayPredictableSample τf ξ V s ω‖ ^ 2 ≤
      ∑ j : d, runningSupDelay (fun r ω' ↦ (U r ω' - V r ω').ofLp j) s ω ^ 2 := by
    by_cases hs : (s : ℝ) - τf s ≤ 0
    · simp only [delayPredictableSample_apply, hs, ↓reduceIte, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · have hr : ((s : ℝ) - τf s).toNNReal ≤ s :=
        Real.toNNReal_le_iff_le_coe.mpr (by linarith [hτf_nonneg s])
      simp only [delayPredictableSample_apply, hs, ↓reduceIte]
      rw [predictableLeftSample_eq_of_continuous hcU, predictableLeftSample_eq_of_continuous hcV,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le_runningSupDelay (Z := fun r ω' ↦ (U r ω' - V r ω').ofLp j)
          (s := ((s : ℝ) - τf s).toNNReal) (hcUV j) hr) 2
  have hsq : (‖predictableLeftSample U s ω - predictableLeftSample V s ω‖ +
      ‖delayPredictableSample τf ξ U s ω - delayPredictableSample τf ξ V s ω‖) ^ 2 ≤
      2 * (‖predictableLeftSample U s ω - predictableLeftSample V s ω‖ ^ 2 +
        ‖delayPredictableSample τf ξ U s ω - delayPredictableSample τf ξ V s ω‖ ^ 2) := by
    nlinarith [sq_nonneg (‖predictableLeftSample U s ω - predictableLeftSample V s ω‖ -
      ‖delayPredictableSample τf ξ U s ω - delayPredictableSample τf ξ V s ω‖)]
  linarith

/-- Vector `L²` running-supremum Grönwall step for multi-Brownian Itô processes controlled by a
Lipschitz constant `L`: propagates `MemLp · 2 P` of coordinate running suprema and bounds
`∑ j, E[S_t(Z^j)^2] ≤ (8 T + 32) L^2 ∫_0^t ∑ j, E[S_s(Z_prev^j)^2] ds`. -/
theorem memLp_and_integral_sq_sum_runningSupDelay_le {d κ Ω : Type*} [Fintype d] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {L : ℝ} {T t : ℝ≥0} (htT : t ≤ T)
    {Z_prev Z : ℝ≥0 → Ω → EuclideanSpace ℝ d}
    (hZ_prev_sa : StronglyAdapted ℱ Z_prev)
    (hZ_prev_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z_prev s ω))
    (hZ_prev_lp : ∀ j : d, MemLp (fun ω ↦
      runningSupDelay (fun u ω' ↦ (Z_prev u ω').ofLp j) t ω) 2 P)
    (hZ_sa : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω))
    {β : d → ℝ≥0 → Ω → ℝ} {γ : κ → d → ℝ≥0 → Ω → ℝ}
    (hβ : ∀ j, BrownianIntegrable ℱ P (β j))
    (hγ : ∀ k j, BrownianIntegrable ℱ P (γ k j))
    (hZ_eq : ∀ j, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (Z s ω).ofLp j = (∫ u in Set.Ioc 0 s, β j u ω ∂nnvolume) +
        indepMultiIto hB (fun k ↦ γ k j) s ω)
    (hb_bd : ∀ᵐ ω ∂P, ∀ s ≤ t,
      ∑ j : d, (β j s ω) ^ 2 ≤
        4 * L ^ 2 * ∑ j : d, runningSupDelay (fun u ω' ↦ (Z_prev u ω').ofLp j) s ω ^ 2)
    (hg_bd : ∀ᵐ ω ∂P, ∀ s ≤ t,
      ∑ j : d, ∑ k : κ, (γ k j s ω) ^ 2 ≤
        4 * L ^ 2 * ∑ j : d, runningSupDelay (fun u ω' ↦ (Z_prev u ω').ofLp j) s ω ^ 2) :
    (∀ j : d, MemLp (fun ω ↦ runningSupDelay (fun u ω' ↦ (Z u ω').ofLp j) t ω) 2 P) ∧
      ∑ j : d, ∫ ω, runningSupDelay (fun u ω' ↦ (Z u ω').ofLp j) t ω ^ 2 ∂P ≤
        (8 * (T : ℝ) + 32) * L ^ 2 * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          ∑ j : d, ∫ ω, runningSupDelay (fun u ω' ↦ (Z_prev u ω').ofLp j) s.toNNReal ω ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  let Zj : d → ℝ≥0 → Ω → ℝ := fun j u ω ↦ (Z u ω).ofLp j
  let Zpj : d → ℝ≥0 → Ω → ℝ := fun j u ω ↦ (Z_prev u ω).ofLp j
  have hZj_sa (j : d) : StronglyAdapted ℱ (Zj j) := fun s ↦
    (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable (hZ_sa s)
  have hZpj_sa (j : d) : StronglyAdapted ℱ (Zpj j) := fun s ↦
    (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp_stronglyMeasurable (hZ_prev_sa s)
  have hZj_cont (j : d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ Zj j s ω) :=
    hZ_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc
  have hZpj_cont (j : d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ Zpj j s ω) :=
    hZ_prev_cont.mono fun _ hc ↦ (PiLp.continuous_apply 2 (fun _ : d ↦ ℝ) j).comp hc
  have hres (j : d) := memLp_and_integral_sq_runningSupDelay_ito_le hB hcB
    (hZj_sa j) (hZj_cont j) (hβ j) (fun k ↦ hγ k j) (hZ_eq j) t
  refine ⟨fun j ↦ (hres j).1, ?_⟩
  have hsum_coord :
      ∑ j : d, ∫ ω, runningSupDelay (Zj j) t ω ^ 2 ∂P ≤
        2 * (t : ℝ) * ∑ j : d, ∫ p, (β j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) +
          8 * ∑ j : d, ∑ k : κ, ∫ p, (γ k j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    calc ∑ j : d, ∫ ω, runningSupDelay (Zj j) t ω ^ 2 ∂P
        ≤ ∑ j : d, (2 * (t : ℝ) * ∫ p, (β j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) +
            8 * ∑ k : κ, ∫ p, (γ k j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) :=
          Finset.sum_le_sum fun j _ ↦ (hres j).2
      _ = 2 * (t : ℝ) * ∑ j : d, ∫ p, (β j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) +
            8 * ∑ j : d, ∑ k : κ, ∫ p, (γ k j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hβ_int (j : d) : Integrable (fun p : ℝ≥0 × Ω ↦ (β j p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    ((hβ j).memLp_timeMeasure t).integrable_sq
  have hγ_int (k : κ) (j : d) :
      Integrable (fun p : ℝ≥0 × Ω ↦ (γ k j p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    ((hγ k j).memLp_timeMeasure t).integrable_sq
  have hprev_prod_int (j : d) :
      Integrable (fun p : ℝ≥0 × Ω ↦ runningSupDelay (Zpj j) p.1 p.2 ^ 2)
        ((timeMeasure t).prod P) := by
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦
        ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ p.1 then |Zpj j (q : ℝ).toNNReal p.2| else 0) :=
      Measurable.iSup fun q ↦ Measurable.ite
        (measurableSet_le (measurable_const (a := (q : ℝ).toNNReal)) measurable_fst)
        (((hZpj_sa j _).mono (ℱ.le _)).norm.measurable.comp measurable_snd) measurable_const
    have hae_m : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ runningSupDelay (Zpj j) p.1 p.2 ^ 2) ((timeMeasure t).prod P) :=
      (hm.pow_const 2).aestronglyMeasurable.congr
        ((Measure.quasiMeasurePreserving_snd.ae (hZpj_cont j)).mono fun ⟨s, ω⟩ hc ↦ by
          dsimp only; rw [runningSupDelay_eq_iSup_rat hc s])
    refine ((hZ_prev_lp j).comp_snd (timeMeasure t)).integrable_sq.mono hae_m ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le_delay t),
      Measure.quasiMeasurePreserving_snd.ae (hZpj_cont j)] with ⟨s, ω⟩ hst hc
    have hnn := runningSupDelay_nonneg (t := s) hc
    have hle := runningSupDelay_mono hc hst
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hnn hle 2
  have hprev_sum_int :
      Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : d, runningSupDelay (Zpj j) p.1 p.2 ^ 2)
        ((timeMeasure t).prod P) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hprev_prod_int j
  have hprev_slice_int (s : ℝ≥0) (hs : s ≤ t) (j : d) :
      Integrable (fun ω ↦ runningSupDelay (Zpj j) s ω ^ 2) P := by
    have hm : Measurable (fun ω ↦
        ⨆ q : ℚ, if (q : ℝ).toNNReal ≤ s then |Zpj j (q : ℝ).toNNReal ω| else 0) :=
      Measurable.iSup fun q ↦ by
        by_cases hqs : (q : ℝ).toNNReal ≤ s
        · simp only [hqs, ↓reduceIte]; exact ((hZpj_sa j _).mono (ℱ.le _)).norm.measurable
        · simp only [hqs, ↓reduceIte]; exact measurable_const
    have hae_m : AEStronglyMeasurable (fun ω ↦ runningSupDelay (Zpj j) s ω ^ 2) P :=
      (hm.pow_const 2).aestronglyMeasurable.congr
        ((hZpj_cont j).mono fun ω hc ↦ by dsimp only; rw [runningSupDelay_eq_iSup_rat hc s])
    refine (hZ_prev_lp j).integrable_sq.mono hae_m ((hZpj_cont j).mono fun ω hc ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (runningSupDelay_nonneg hc) (runningSupDelay_mono hc hs) 2
  let I_prod : ℝ := ∫ p, (∑ j : d, runningSupDelay (Zpj j) p.1 p.2 ^ 2) ∂((timeMeasure t).prod P)
  have hI_nonneg : 0 ≤ I_prod :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hβ_le : ∑ j : d, ∫ p, (β j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤ 4 * L ^ 2 * I_prod := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hβ_int j, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ hβ_int j)
      (hprev_sum_int.const_mul (4 * L ^ 2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le_delay t),
      Measure.quasiMeasurePreserving_snd.ae hb_bd] with ⟨s, ω⟩ hst hω
    exact hω s hst
  have hγ_le : ∑ j : d, ∑ k : κ, ∫ p, (γ k j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) ≤
      4 * L ^ 2 * I_prod := by
    simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hγ_int k _]
    rw [← integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hγ_int k j, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hγ_int k j)
      (hprev_sum_int.const_mul (4 * L ^ 2)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le_delay t),
      Measure.quasiMeasurePreserving_snd.ae hg_bd] with ⟨s, ω⟩ hst hω
    exact hω s hst
  have hI_eq : I_prod = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
      ∑ j : d, ∫ ω, runningSupDelay (Zpj j) s.toNNReal ω ^ 2 ∂P := by
    dsimp only [I_prod]
    rw [integral_prod _ hprev_sum_int]
    calc ∫ s, (∫ ω, ∑ j : d, runningSupDelay (Zpj j) s ω ^ 2 ∂P) ∂(timeMeasure t)
        = ∫ s, (∑ j : d, ∫ ω, runningSupDelay (Zpj j) s ω ^ 2 ∂P) ∂(timeMeasure t) := by
          refine integral_congr_ae ((ae_timeMeasure_le_delay t).mono fun s hs ↦ ?_)
          exact integral_finsetSum Finset.univ fun j _ ↦ hprev_slice_int s hs j
      _ = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
            ∑ j : d, ∫ ω, runningSupDelay (Zpj j) s.toNNReal ω ^ 2 ∂P :=
          integral_timeMeasure_eq_setIntegral t _
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  calc ∑ j : d, ∫ ω, runningSupDelay (Zj j) t ω ^ 2 ∂P
      ≤ 2 * (t : ℝ) * (4 * L ^ 2 * I_prod) + 8 * (4 * L ^ 2 * I_prod) := by
        nlinarith [NNReal.coe_nonneg t, hβ_le, hγ_le, hsum_coord]
    _ ≤ 2 * (T : ℝ) * (4 * L ^ 2 * I_prod) + 8 * (4 * L ^ 2 * I_prod) := by
        have hpos : 0 ≤ 4 * L ^ 2 * I_prod := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg L))
          hI_nonneg
        nlinarith
    _ = (8 * (T : ℝ) + 32) * L ^ 2 * I_prod := by ring
    _ = (8 * (T : ℝ) + 32) * L ^ 2 * ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          ∑ j : d, ∫ ω, runningSupDelay (Zpj j) s.toNNReal ω ^ 2 ∂P := by rw [hI_eq]

end MultiBrownianL2

end ProbabilityTheory

end
end
