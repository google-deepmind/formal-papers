module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.KolmogorovLowerTail
import PaperLib.Probability.Concentration.ThreeLevelTruncation
import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Hartman–Wintner Eventual Upper and Frequent Oscillation Bounds

This module proves, in Lean with standard axioms, the sharp `(1 + ε)` almost-sure eventual upper
envelope and `(1 - ε)` / `-(1 - ε)` almost-sure frequent oscillation bounds for partial sums of
square-integrable mutually independent and identically distributed real random variables:

1. **Eventual upper bound**: combining three-level iterated-logarithm truncation
   (`PaperLib.Probability.Concentration.ThreeLevelTruncation`), Ottaviani's maximal inequality
   (`PaperLib.Probability.Independence.KolmogorovMaximal.Basic`), and Bennett's concentration
   inequality (`PaperLib.Probability.Concentration.Bennett`) along the geometric subsequence
   `n_k = ⌈(1 + δ / 4)^k⌉₊` to establish that almost surely eventually
   `|∑ i < n, (X i ω - ∫ X 0 ∂μ)| ≤ (1 + ε) * √(2 * Var[X 0; μ] * n * log (log n))`.
2. **Frequent upper and lower oscillation bounds**: combining Kolmogorov's exponential lower-tail
   inequality (`PaperLib.Probability.Concentration.KolmogorovLowerTail`) with the pairwise
   independent second Borel–Cantelli theorem
   (`PaperLib.Probability.Independence.BorelCantelli`) on disjoint geometric blocks
   `[B^(k - 1), B^k)` to establish that almost surely infinitely often
   `∑ i < n, (X i ω - ∫ X 0 ∂μ) ≥ (1 - ε) * √(2 * Var[X 0; μ] * n * log (log n))` and
   `∑ i < n, (X i ω - ∫ X 0 ∂μ) ≤ -(1 - ε) * √(2 * Var[X 0; μ] * n * log (log n))` for every
   `ε > 0` (covering both `Var[X 0; μ] = 0` and `Var[X 0; μ] > 0`, as well as arbitrary `ε > 0`).

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_sub_le`,
  `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le`: sharp `(1 + ε)` almost-sure
  eventual upper envelope in general and centered forms.
- `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_sub_ge`,
  `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_ge`,
  `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_sub_ge_of_variance_ne_zero`: sharp
  `(1 - ε)` almost-sure frequent upper oscillation bounds in general, centered, and
  nonzero-variance forms.
- `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_sub_le_neg`,
  `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_le_neg`,
  `ProbabilityTheory.iIndepFun.ae_frequently_sum_range_sub_le_neg_of_variance_ne_zero`: sharp
  `-(1 - ε)` almost-sure frequent lower oscillation bounds in general, centered, and
  nonzero-variance forms.

## References

* Ashwin Ram, Aaditya Ramdas, *An Asymptotic Law of the Iterated Logarithm for
  $\mathrm{KL}_{\inf}$*, arXiv:2602.05259 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

section HartmanWintnerBounds

private lemma memLp_two_of_measurable_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

private lemma ae_eventually_abs_sum_range_le_centered_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hLp0 : MemLp (Y 0) 2 μ) (hmean0 : ∫ ω, Y 0 ω ∂μ = 0) {σ : ℝ} (hσ_nn : 0 ≤ σ)
    (hvar0 : ∫ ω, Y 0 ω ^ 2 ∂μ ≤ σ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, Y i ω| ≤
        Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hY : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hident i).aemeasurable_fst
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hsq0 : ∫ ω, Y 0 ω ^ 2 ∂μ = 0 :=
      le_antisymm (by simpa using hvar0) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hY0_zero : ∀ᵐ ω ∂μ, Y 0 ω = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hLp0.integrable_sq).1 hsq0
      exact h.mono fun _ hω ↦ by simpa using hω
    have hYi_zero : ∀ i, ∀ᵐ ω ∂μ, Y i ω = 0 := fun i ↦ by
      rw [ae_iff, show ({ω | ¬ Y i ω = 0} : Set Ω) = (Y i) ⁻¹' ({0}ᶜ) by ext; simp,
        (hident i).measure_mem_eq (measurableSet_singleton 0).compl,
        show ((Y 0) ⁻¹' ({0}ᶜ) : Set Ω) = {ω | ¬ Y 0 ω = 0} by ext; simp]
      exact ae_iff.mp hY0_zero
    filter_upwards [ae_all_iff.mpr hYi_zero] with ω hω
    refine Eventually.of_forall fun n ↦ ?_
    rw [Finset.sum_eq_zero fun i _ ↦ hω i, abs_zero]
    positivity
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
  let Y₀ : ℕ → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
  have hY₀_ae : ∀ i, Y₀ i =ᵐ[μ] Y i := fun i ↦ (hY i).ae_eq_mk.symm
  have hY₀_meas : ∀ i, Measurable (Y₀ i) := fun i ↦ (hY i).measurable_mk
  have hind₀ : iIndepFun Y₀ μ := hind.congr fun i ↦ (hY₀_ae i).symm
  have hident₀ : ∀ i, IdentDistrib (Y₀ i) (Y₀ 0) μ μ := fun i ↦
    ((hY i).identDistrib_mk.symm.trans (hident i)).trans (hY 0).identDistrib_mk
  have hLp₀ : MemLp (Y₀ 0) 2 μ := hLp0.ae_eq (hY₀_ae 0).symm
  have hmean₀ : ∫ ω, Y₀ 0 ω ∂μ = 0 := (integral_congr_ae (hY₀_ae 0)).trans hmean0
  have hvar₀ : ∫ ω, Y₀ 0 ω ^ 2 ∂μ ≤ σ ^ 2 :=
    (integral_congr_ae ((hY₀_ae 0).mono fun _ h ↦ congrArg (· ^ 2) h)).symm ▸ hvar0
  let δ : ℝ := min (ε / 16) (1 / 16)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 16 := min_le_right _ _
  have hδ_eps : δ ≤ ε / 16 := min_le_left _ _
  let ε₁ : ℝ := ε / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  let τ : ℝ := min 1 (δ * Real.sqrt 2 * σ / (4 * (1 + ε₁)))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have h_small_tail := ae_tendsto_sum_sub_smallCentered_div_atTop hY₀_meas hind₀ hident₀ hLp₀
    hmean₀ hτ_pos hτ1
  let r : ℝ := 1 + δ / 4
  have hr : 1 < r := by dsimp only [r]; linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil (r ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦ Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦ Nat.ceil_pos.mpr (pow_pos (by linarith) k)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil (r ^ k)) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let U : ℕ → Ω → ℝ := smallCentered μ Y₀ τ
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ measurable_smallCentered μ hY₀_meas τ i
  have hindU : iIndepFun U μ := iIndepFun_smallCentered hind₀ τ
  have hU_mean : ∀ i, ∫ ω, U i ω ∂μ = 0 := fun i ↦
    integral_smallCentered_eq_zero hY₀_meas hτ_pos.le i
  have hU_var : ∀ i, ∫ ω, U i ω ^ 2 ∂μ ≤ σ ^ 2 := fun i ↦
    (integral_smallCentered_sq_le hY₀_meas hident₀ hLp₀ hτ_pos.le i).trans hvar₀
  let α : ℕ → ℝ := fun k ↦ 2 * σ * Real.sqrt (nSeq k : ℝ)
  let β : ℕ → ℝ := fun k ↦
    (1 + ε₁ / 2) * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
  let E : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, U i ω|}
  have h_pow_top : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_ll_prev_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq (k - 1) : ℝ)))
      atTop atTop :=
    h_ll_top.comp (tendsto_sub_atTop_nat 1)
  have h_ev : ∀ᶠ k : ℕ in atTop,
      3 ≤ k ∧ 21 ≤ nSeq (k - 1) ∧ 21 ≤ nSeq k ∧
      1 ≤ (δ / 4) * r ^ k ∧
      Real.log 2 / (δ / 4) ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) ∧
      2 / δ ^ 2 ≤ Real.log (Real.log (nSeq k : ℝ)) := by
    refine (eventually_ge_atTop 3).and <|
      ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 21).and <|
      (hn_top.eventually_ge_atTop 21).and <|
      ((Tendsto.const_mul_atTop (by positivity : 0 < δ / 4) h_pow_top).eventually_ge_atTop 1).and <|
      (h_ll_prev_top.eventually_ge_atTop (Real.log 2 / (δ / 4))).and
      (h_ll_top.eventually_ge_atTop (2 / δ ^ 2))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_E_le : ∀ k ≥ K₀,
      μ.real (E k) ≤
        (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + ε₁ / 2)) * (k : ℝ) ^ (-(1 + ε₁ / 2)) := by
    intro k hk
    obtain ⟨hk3, _, hnk21, _, _, _⟩ := hK₀ k hk
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hll_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le_real (by exact_mod_cast hnk21))
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    let M_k : ℝ := 2 * τ * Real.sqrt ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ)))
    have hM_k_pos : 0 < M_k := by dsimp only [M_k]; positivity
    let U_k : ℕ → Ω → ℝ := fun i ω ↦ if i < nSeq k then U i ω else 0
    have hU_k_meas : ∀ i, Measurable (U_k i) := fun i ↦ by
      dsimp only [U_k]; split_ifs
      · exact hU_meas i
      · exact measurable_const
    have hindU_k : iIndepFun U_k μ := by
      refine hindU.comp (fun i x ↦ if i < nSeq k then x else 0) fun i ↦ ?_
      split_ifs
      · exact measurable_id
      · exact measurable_const
    have hU_k_mean : ∀ i, ∫ ω, U_k i ω ∂μ = 0 := fun i ↦ by
      dsimp only [U_k]; split_ifs
      · exact hU_mean i
      · simp
    have hU_k_var : ∀ i, ∫ ω, U_k i ω ^ 2 ∂μ ≤ σ ^ 2 := fun i ↦ by
      dsimp only [U_k]; split_ifs
      · exact hU_var i
      · simp [sq_nonneg σ]
    have hU_k_bound_pt : ∀ i ω, |U_k i ω| ≤ M_k := fun i ω ↦ by
      dsimp only [U_k]; split_ifs with hi
      · exact abs_smallCentered_le_of_lt hY₀_meas hτ_pos.le hi hnk21 ω
      · rw [abs_zero]; exact hM_k_pos.le
    have hU_k_bound : ∀ i, ∀ᵐ ω ∂μ, |U_k i ω| ≤ M_k := fun i ↦
      Eventually.of_forall (hU_k_bound_pt i)
    have h_E_sub : E k ⊆ {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, U_k i ω|} := by
      intro ω ⟨j, hj, hge⟩
      refine ⟨j, hj, ?_⟩
      have hsum_eq : ∑ i ∈ Finset.range j, U_k i ω = ∑ i ∈ Finset.range j, U i ω := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < nSeq k := (Finset.mem_range.mp hi).trans_le hj
        simp [U_k, hi_lt]
      rwa [hsum_eq]
    have h_ott : (1 - (1 / 4 : ℝ)) * μ.real (E k) ≤
        μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} := by
      have h1 : (1 - (1 / 4 : ℝ)) *
          μ.real {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, U_k i ω|} ≤
          μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} := by
        simpa only [Real.norm_eq_abs] using
          measureReal_exists_add_le_norm_sum_range_le_of_tail_le
            (fun i ↦ (hU_k_meas i).aemeasurable) hindU_k (nSeq k)
            (α := α k) (β := β k) (c := 1 / 4) fun j hj ↦ by
              let s : Finset ℕ := Finset.Ico j (nSeq k)
              have hmem : ∀ i, MemLp (U_k i) 2 μ := fun i ↦
                memLp_two_of_measurable_abs_le (hU_k_meas i) (hU_k_bound_pt i)
              have hY_sq : Integrable (fun ω ↦ ‖∑ i ∈ s, U_k i ω‖ ^ 2) μ := by
                simpa only [Real.norm_eq_abs, sq_abs] using
                  (memLp_finsetSum s fun i _ ↦ hmem i).integrable_sq
              have h_ortho : ∫ ω, ‖∑ i ∈ s, U_k i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖U_k i ω‖ ^ 2 ∂μ :=
                TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hmem i)
                  (fun i _ ↦ hU_k_mean i) (fun i _ l _ hil ↦ hindU_k.indepFun hil)
              have h_sum_le : ∫ ω, ‖∑ i ∈ s, U_k i ω‖ ^ 2 ∂μ ≤ (nSeq k : ℝ) * σ ^ 2 := by
                rw [h_ortho]
                calc ∑ i ∈ s, ∫ ω, ‖U_k i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, U_k i ω ^ 2 ∂μ := by
                      simp only [Real.norm_eq_abs, sq_abs]
                  _ ≤ ∑ _i ∈ s, σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hU_k_var i
                  _ = (s.card : ℝ) * σ ^ 2 := by simp
                  _ ≤ (nSeq k : ℝ) * σ ^ 2 := by
                      gcongr; exact_mod_cast (show s.card ≤ nSeq k by rw [Nat.card_Ico]; omega)
              have hα_pos : 0 < α k := by dsimp only [α]; positivity
              have hα_sq : α k ^ 2 = 4 * (nSeq k : ℝ) * σ ^ 2 := by
                dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le]; ring
              have h_meas := TauCeti.meas_ge_le_integral_sq_div_sq hY_sq hα_pos
              have h_real : μ.real {ω | α k ≤ ‖∑ i ∈ s, U_k i ω‖} ≤
                  (∫ ω, ‖∑ i ∈ s, U_k i ω‖ ^ 2 ∂μ) / α k ^ 2 := by
                simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg
                  fun _ ↦ sq_nonneg _) (sq_pos_of_pos hα_pos).le)] using
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas
              exact h_real.trans ((div_le_div_of_nonneg_right h_sum_le
                (sq_pos_of_pos hα_pos).le).trans
                (by rw [hα_sq]; field_simp [hnk_pos.ne', hσ_pos.ne']; norm_num))
      exact (mul_le_mul_of_nonneg_left (measureReal_mono h_E_sub) (by norm_num)).trans h1
    have h_ott' : μ.real (E k) ≤
        (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} := by linarith
    let v_k : ℝ := ∑ i ∈ Finset.range (nSeq k), ∫ ω, U_k i ω ^ 2 ∂μ
    have hv_k_nn : 0 ≤ v_k := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h_bern : μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} ≤
        2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3))) := by
      rcases hv_k_nn.eq_or_lt with hv0 | hv_pos
      · have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range (nSeq k), U_k i ω = 0 :=
          ((TauCeti.sum_integral_sq_eq_zero_iff fun i _ ↦
            (memLp_two_of_measurable_abs_le (hU_k_meas i) (hU_k_bound_pt i)).integrable_sq).mp
            hv0.symm).mono fun _ hω ↦ Finset.sum_eq_zero hω
        have hnull : μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} = 0 := by
          rw [measureReal_eq_zero_iff]
          refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
          intro h_eq; rw [Set.mem_ofPred_eq] at hω; rw [h_eq, abs_zero] at hω; linarith
        rw [hnull]; positivity
      · have hv_le : v_k ≤ (nSeq k : ℝ) * σ ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ hU_k_var i).trans_eq (by simp)
        have h_bennett := (hindU_k.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
          (s := Finset.range (nSeq k)) (fun i _ ↦ (hU_k_meas i).aemeasurable)
          (fun i _ ↦ hU_k_mean i) (fun i _ ↦ hU_k_bound i) hM_k_pos hv_pos hβ_pos.le).trans
          (mul_le_mul_of_nonneg_left
            (exp_neg_bennettRate_le_exp_neg_bernstein hM_k_pos hv_pos hβ_pos.le) (by norm_num))
        refine h_bennett.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h_M_β : M_k * β k / 3 ≤ (ε₁ / 2) * ((nSeq k : ℝ) * σ ^ 2) := by
      have hτ_le : τ ≤ δ * Real.sqrt 2 * σ / (4 * (1 + ε₁)) := min_le_right _ _
      have h_eq : M_k * β k =
          2 * τ * (1 + ε₁ / 2) * Real.sqrt 2 * σ * (nSeq k : ℝ) := by
        dsimp only [M_k, β]
        have hsq : Real.sqrt ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ))) *
            Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) = (nSeq k : ℝ) := by
          have hprod : ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ))) *
              ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) = (nSeq k : ℝ) ^ 2 := by
            field_simp [hll_pos.ne']
          rw [← Real.sqrt_mul (div_nonneg hnk_pos.le hll_pos.le), hprod, Real.sqrt_sq hnk_pos.le]
        calc 2 * τ * Real.sqrt ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ))) *
              ((1 + ε₁ / 2) * Real.sqrt 2 * σ *
                Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))))
            = 2 * τ * (1 + ε₁ / 2) * Real.sqrt 2 * σ *
                (Real.sqrt ((nSeq k : ℝ) / Real.log (Real.log (nSeq k : ℝ))) *
                  Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) := by ring
          _ = 2 * τ * (1 + ε₁ / 2) * Real.sqrt 2 * σ * (nSeq k : ℝ) := by rw [hsq]
      rw [h_eq]
      have h_mul1 : 2 * τ * (1 + ε₁ / 2) * Real.sqrt 2 * σ ≤ δ * σ ^ 2 := by
        have h1 : 2 * τ * (1 + ε₁) * Real.sqrt 2 * σ ≤ δ * σ ^ 2 := by
          have h2 : τ * (4 * (1 + ε₁)) ≤ δ * Real.sqrt 2 * σ :=
            (le_div_iff₀ (by positivity : 0 < 4 * (1 + ε₁))).mp hτ_le
          calc 2 * τ * (1 + ε₁) * Real.sqrt 2 * σ
              = (τ * (4 * (1 + ε₁))) * (Real.sqrt 2 * σ / 2) := by ring
            _ ≤ (δ * Real.sqrt 2 * σ) * (Real.sqrt 2 * σ / 2) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = δ * σ ^ 2 * (Real.sqrt 2 ^ 2 / 2) := by ring
            _ = δ * σ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
        calc 2 * τ * (1 + ε₁ / 2) * Real.sqrt 2 * σ
            ≤ 2 * τ * (1 + ε₁) * Real.sqrt 2 * σ := by gcongr; linarith
          _ ≤ δ * σ ^ 2 := h1
      have h_mul2 : M_k * β k ≤ δ * ((nSeq k : ℝ) * σ ^ 2) := by
        rw [h_eq]; exact (mul_le_mul_of_nonneg_right h_mul1 hnk_pos.le).trans_eq (by ring)
      have h_d3 : δ / 3 * ((nSeq k : ℝ) * σ ^ 2) ≤ (ε₁ / 2) * ((nSeq k : ℝ) * σ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [ε₁]; linarith [hδ_eps]
      linarith
    have h_exp_arg : (1 + ε₁ / 2) * Real.log (Real.log (nSeq k : ℝ)) ≤
        β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3)) := by
      have h_β_sq : β k ^ 2 =
          (1 + ε₁ / 2) ^ 2 * 2 * σ ^ 2 * (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        ring
      have h_den_le : 2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3) ≤
          2 * (1 + ε₁ / 2) * (nSeq k : ℝ) * σ ^ 2 := by linarith
      calc (1 + ε₁ / 2) * Real.log (Real.log (nSeq k : ℝ))
          = β k ^ 2 / (2 * (1 + ε₁ / 2) * (nSeq k : ℝ) * σ ^ 2) := by
              rw [h_β_sq]; field_simp [hnk_pos.ne', hσ_pos.ne']
        _ ≤ β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h_den_le
    have h_exp_le :
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3))) ≤
          (Real.log r) ^ (-(1 + ε₁ / 2)) * (k : ℝ) ^ (-(1 + ε₁ / 2)) := by
      have h_neg : -β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3)) ≤
          -(1 + ε₁ / 2) * Real.log (Real.log (nSeq k : ℝ)) := by
        rw [neg_div, neg_mul, neg_le_neg_iff]; exact h_exp_arg
      have h_log_nk : (k : ℝ) * Real.log r ≤ Real.log (nSeq k : ℝ) :=
        (Real.log_pow r k).symm.trans_le
          (Real.log_le_log (pow_pos (by linarith) k) (Nat.le_ceil _))
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h_log_nk_pos : 0 < Real.log (nSeq k : ℝ) :=
        lt_trans zero_lt_three (three_lt_log_of_twenty_one_le (by exact_mod_cast hnk21))
      calc Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3)))
          ≤ Real.exp (-(1 + ε₁ / 2) * Real.log (Real.log (nSeq k : ℝ))) :=
              Real.exp_le_exp.mpr h_neg
        _ = (Real.log (nSeq k : ℝ)) ^ (-(1 + ε₁ / 2)) := by
              rw [Real.rpow_def_of_pos h_log_nk_pos]; congr 1; ring
        _ ≤ ((k : ℝ) * Real.log r) ^ (-(1 + ε₁ / 2)) :=
              Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog_r_pos) h_log_nk (by linarith)
        _ = (Real.log r) ^ (-(1 + ε₁ / 2)) * (k : ℝ) ^ (-(1 + ε₁ / 2)) := by
              rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
    calc μ.real (E k)
        ≤ (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), U_k i ω|} := h_ott'
      _ ≤ (4 / 3 : ℝ) *
            (2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * σ ^ 2 + M_k * β k / 3)))) :=
          mul_le_mul_of_nonneg_left h_bern (by norm_num)
      _ ≤ (4 / 3 : ℝ) * (2 * ((Real.log r) ^ (-(1 + ε₁ / 2)) * (k : ℝ) ^ (-(1 + ε₁ / 2)))) := by
          gcongr
      _ = (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + ε₁ / 2)) * (k : ℝ) ^ (-(1 + ε₁ / 2)) := by ring
  have h_sum_E : Summable (fun k ↦ μ.real (E k)) := by
    have h_p : Summable (fun k : ℕ ↦
        (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + ε₁ / 2)) *
          ((k + K₀ : ℕ) : ℝ) ^ (-(1 + ε₁ / 2))) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε₁ / 2)).comp_injective
        (add_left_injective K₀)).mul_left ((8 / 3 : ℝ) * (Real.log r) ^ (-(1 + ε₁ / 2)))
      exact hp.congr fun k ↦ by simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_E_le (k + K₀) (Nat.le_add_left K₀ k)) h_p)
  have h_ae_notMem : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun k ↦ ofReal_measureReal
    exact ae_eventually_notMem (by simpa only [h_eq] using h_sum_E.tsum_ofReal_ne_top)
  filter_upwards [h_ae_notMem, h_small_tail, ae_all_iff.mpr hY₀_ae] with ω hω h_rem h_ae_eq
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  let K : ℕ := max K₀ K₁
  have h_U_ev : ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, U i ω| ≤
        Real.sqrt 2 * σ * (1 + ε / 2) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [eventually_atTop]
    refine ⟨nSeq K + 1, fun n hn ↦ ?_⟩
    have hex : ∃ k : ℕ, n ≤ nSeq k := by
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop n); exact ⟨k, hk k le_rfl⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_spec : n ≤ nSeq k := Nat.find_spec hex
    have hk_gt : K < k := by
      by_contra hle; have := hk_spec.trans (hn_mono (not_lt.mp hle)); omega
    have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_gt.le
    have hk_ge_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_gt.le
    have hk_pred_ge : nSeq (k - 1) < n :=
      lt_of_not_ge (Nat.find_min hex (show k - 1 < k by omega))
    have h_not_in := hK₁ k hk_ge_K₁
    simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not_in
    have h_lt : |∑ i ∈ Finset.range n, U i ω| < α k + β k := h_not_in n hk_spec
    obtain ⟨hk3, hnprev21, hnk21, h_dr, h_ll_log2, h_ll_α⟩ := hK₀ k hk_ge_K₀
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hnprev_pos : (0 : ℝ) < (nSeq (k - 1) : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1))
    have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le_real (by exact_mod_cast hnk21))
    have hll_prev_pos : 0 < Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le_real (by exact_mod_cast hnprev21))
    have h_α_le : α k ≤
        δ * Real.sqrt 2 * σ * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
      have hsq : α k ^ 2 ≤ (δ * Real.sqrt 2 * σ *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
        have h2_le : 2 ≤ δ ^ 2 * Real.log (Real.log (nSeq k : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left h_ll_α (sq_nonneg δ)
          rw [mul_div_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at h1; linarith
        calc α k ^ 2 = (2 * σ ^ 2 * (nSeq k : ℝ)) * 2 := by
              dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hnk_pos.le]; ring
          _ ≤ 2 * σ ^ 2 * (nSeq k : ℝ) * (δ ^ 2 * Real.log (Real.log (nSeq k : ℝ))) :=
              mul_le_mul_of_nonneg_left h2_le (by positivity)
          _ = (δ * Real.sqrt 2 * σ *
                Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt (mul_nonneg hnk_pos.le hll_k_pos.le)]
              ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
      have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiff : r ^ (k + 1) = r ^ k + (δ / 4) * r ^ k := by rw [pow_succ]; dsimp only [r]; ring
      linarith
    have hnk_le_r2 : (nSeq k : ℝ) ≤ r ^ 2 * (nSeq (k - 1) : ℝ) :=
      hnk_le_rk1.trans ((by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega] :
        r ^ (k + 1) = r ^ 2 * r ^ (k - 1)).trans_le
        (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)))
    have hll_le : Real.log (Real.log (nSeq k : ℝ)) ≤
        r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
      have h_log_le : Real.log (nSeq k : ℝ) ≤ 2 * Real.log (nSeq (k - 1) : ℝ) := by
        have hk_nat : (k + 1 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
          have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [show (3 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk3]
        calc Real.log (nSeq k : ℝ) ≤ Real.log (r ^ (k + 1)) := Real.log_le_log hnk_pos hnk_le_rk1
          _ = (k + 1 : ℝ) * Real.log r := by rw [Real.log_pow]; push_cast; ring
          _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r :=
              mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
          _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
          _ ≤ 2 * Real.log (nSeq (k - 1) : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.le_ceil _))
                (by norm_num)
      have h_log_prev_pos : 0 < Real.log (nSeq (k - 1) : ℝ) :=
        lt_trans zero_lt_three (three_lt_log_of_twenty_one_le (by exact_mod_cast hnprev21))
      have h_log2_le : Real.log 2 ≤ (δ / 4) * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left h_ll_log2 (by positivity : 0 ≤ δ / 4)
        rwa [mul_div_cancel₀ _ (by positivity : δ / 4 ≠ 0)] at h1
      calc Real.log (Real.log (nSeq k : ℝ))
          ≤ Real.log (2 * Real.log (nSeq (k - 1) : ℝ)) :=
            Real.log_le_log (lt_trans zero_lt_three
              (three_lt_log_of_twenty_one_le (by exact_mod_cast hnk21))) h_log_le
        _ = Real.log 2 + Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
            Real.log_mul (by norm_num) h_log_prev_pos.ne'
        _ ≤ r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by dsimp only [r]; linarith
    have hnprev_le_n : (nSeq (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_pred_ge.le
    have hll_prev_le_n : Real.log (Real.log (nSeq (k - 1) : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (lt_trans zero_lt_three (three_lt_log_of_twenty_one_le
        (by exact_mod_cast hnprev21))) (Real.log_le_log hnprev_pos hnprev_le_n)
    have h_sqrt_nk_le :
        Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) ≤
          r ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have h_r3 : r ^ 2 * r = (r ^ (3 / 2 : ℝ)) ^ 2 := by
        have hr0 : 0 < r := by linarith
        rw [← Real.rpow_natCast r 2, ← Real.rpow_natCast (r ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul hr0.le, ← Real.rpow_add_one hr0.ne']
        norm_num
      calc Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
          ≤ Real.sqrt ((r ^ 2 * (nSeq (k - 1) : ℝ)) *
              (r * Real.log (Real.log (nSeq (k - 1) : ℝ)))) :=
            Real.sqrt_le_sqrt (mul_le_mul hnk_le_r2 hll_le hll_k_pos.le (by positivity))
        _ = r ^ (3 / 2 : ℝ) *
              Real.sqrt ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by
            rw [show (r ^ 2 * (nSeq (k - 1) : ℝ)) *
                (r * Real.log (Real.log (nSeq (k - 1) : ℝ))) =
              (r ^ (3 / 2 : ℝ)) ^ 2 *
                ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ)))
              by rw [← h_r3]; ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ r ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hnprev_le_n hll_prev_le_n
              hll_prev_pos.le (Nat.cast_nonneg n))) (by positivity)
    have h_r3_le : r ^ (3 / 2 : ℝ) ≤ 1 + δ := by
      have hr_sq : r ^ (3 / 2 : ℝ) ≤ r ^ 2 := by
        rw [← Real.rpow_natCast r 2]
        exact Real.rpow_le_rpow_of_exponent_le hr.le (by norm_num)
      have hr2 : r ^ 2 ≤ 1 + δ := by
        have hδsq : δ ^ 2 ≤ 8 * δ := by
          have : δ ≤ 8 := by linarith
          nlinarith [hδ_pos]
        dsimp only [r]
        linarith [show (1 + δ / 4) ^ 2 = 1 + δ / 2 + δ ^ 2 / 16 by ring]
      exact hr_sq.trans hr2
    have h_coeff_le : (1 + ε₁ / 2 + δ) * r ^ (3 / 2 : ℝ) ≤ 1 + ε / 2 := by
      have h_mul_1 : (1 + ε₁ / 2 + δ) * r ^ (3 / 2 : ℝ) ≤ (1 + ε₁ / 2 + δ) * (1 + δ) :=
        mul_le_mul_of_nonneg_left h_r3_le (by positivity)
      have h_d_eps : δ * (ε / 8) ≤ (1 / 16) * (ε / 8) :=
        mul_le_mul_of_nonneg_right hδ1 (by positivity)
      have h_d_sq : δ * δ ≤ (1 / 16) * (ε / 16) :=
        mul_le_mul hδ1 hδ_eps hδ_pos.le (by positivity)
      have h_exp : (1 + ε₁ / 2 + δ) * (1 + δ) =
          1 + ε / 8 + 2 * δ + δ * (ε / 8) + δ * δ := by
        dsimp only [ε₁]; ring
      linarith [hδ_eps]
    calc |∑ i ∈ Finset.range n, U i ω|
        ≤ (1 + ε₁ / 2 + δ) * Real.sqrt 2 * σ *
            Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
          have hsum : α k + β k ≤ (1 + ε₁ / 2 + δ) * Real.sqrt 2 * σ *
              Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
            dsimp only [β] at h_α_le ⊢; linarith
          exact h_lt.le.trans hsum
      _ ≤ (1 + ε₁ / 2 + δ) * Real.sqrt 2 * σ *
            (r ^ (3 / 2 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left h_sqrt_nk_le (by positivity)
      _ = ((1 + ε₁ / 2 + δ) * r ^ (3 / 2 : ℝ)) * Real.sqrt 2 * σ *
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ (1 + ε / 2) * Real.sqrt 2 * σ *
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by gcongr
      _ = Real.sqrt 2 * σ * (1 + ε / 2) *
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  let c₀ : ℝ := Real.sqrt 2 * σ * (ε / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  filter_upwards [h_U_ev, eventually_ge_atTop 16, h_rem.eventually (Metric.ball_mem_nhds 0 hc₀_pos)]
    with n hU_le hn16 h_rem_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one
    (one_lt_log_log_of_sixteen_le hn16)
  have ha_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos hn_pos hll_pos)
  have h_rem_abs : |∑ i ∈ Finset.range n, (Y₀ i ω - U i ω)| ≤
      c₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hdist : dist ((Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))⁻¹ *
        ∑ i ∈ Finset.range n, (Y₀ i ω - U i ω)) 0 < c₀ := h_rem_n
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)] at hdist
    have hmul := mul_le_mul_of_nonneg_left hdist.le ha_pos.le
    rw [mul_inv_cancel_left₀ ha_pos.ne', mul_comm] at hmul
    exact hmul
  have h_sum_eq : ∑ i ∈ Finset.range n, Y i ω =
      ∑ i ∈ Finset.range n, U i ω + ∑ i ∈ Finset.range n, (Y₀ i ω - U i ω) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← h_ae_eq i]; ring
  rw [h_sum_eq]
  calc |∑ i ∈ Finset.range n, U i ω + ∑ i ∈ Finset.range n, (Y₀ i ω - U i ω)|
      ≤ |∑ i ∈ Finset.range n, U i ω| + |∑ i ∈ Finset.range n, (Y₀ i ω - U i ω)| := abs_add_le _ _
    _ ≤ Real.sqrt 2 * σ * (1 + ε / 2) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
          c₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := add_le_add hU_le h_rem_abs
    _ = Real.sqrt 2 * σ * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        dsimp only [c₀]; ring

private lemma ae_frequently_sum_range_ge_centered_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hLp0 : MemLp (Y 0) 2 μ) (hmean0 : ∫ ω, Y 0 ω ∂μ = 0) {σ : ℝ} (hσ_pos : 0 < σ)
    (hvar0 : ∫ ω, Y 0 ω ^ 2 ∂μ = σ ^ 2) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      Real.sqrt 2 * σ * (1 - ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        ∑ i ∈ Finset.range n, Y i ω := by
  have hY : ∀ i, AEMeasurable (Y i) μ := fun i ↦ (hident i).aemeasurable_fst
  let Y₀ : ℕ → Ω → ℝ := fun i ↦ (hY i).mk (Y i)
  have hY₀_ae : ∀ i, Y₀ i =ᵐ[μ] Y i := fun i ↦ (hY i).ae_eq_mk.symm
  have hY₀_meas : ∀ i, Measurable (Y₀ i) := fun i ↦ (hY i).measurable_mk
  have hind₀ : iIndepFun Y₀ μ := hind.congr fun i ↦ (hY₀_ae i).symm
  have hident₀ : ∀ i, IdentDistrib (Y₀ i) (Y₀ 0) μ μ := fun i ↦
    ((hY i).identDistrib_mk.symm.trans (hident i)).trans (hY 0).identDistrib_mk
  have hLp₀ : MemLp (Y₀ 0) 2 μ := hLp0.ae_eq (hY₀_ae 0).symm
  have hmean₀ : ∫ ω, Y₀ 0 ω ∂μ = 0 := (integral_congr_ae (hY₀_ae 0)).trans hmean0
  have hvar₀ : ∫ ω, Y₀ 0 ω ^ 2 ∂μ = σ ^ 2 :=
    (integral_congr_ae ((hY₀_ae 0).mono fun _ h ↦ by rw [h])).trans hvar0
  let γ : ℝ := min (ε / 8) (1 / 8)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by norm_num)
  have hγ_le_eighth : γ ≤ 1 / 8 := min_le_right _ _
  have hγ_le_eps : γ ≤ ε / 8 := min_le_left _ _
  have h1mγ2_pos : 0 < 1 - γ / 2 := by linarith
  have h1mγ4_pos : 0 < 1 - γ / 4 := by linarith
  let B : ℕ := Nat.ceil (64 / γ ^ 2)
  have hB_ge64 : (64 : ℝ) / γ ^ 2 ≤ (B : ℝ) := Nat.le_ceil _
  have hB_ge : (16 : ℝ) / γ ^ 2 ≤ (B : ℝ) :=
    (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg γ)).trans hB_ge64
  have hB_gt4 : 4 ≤ B := by
    have h1 : (4 : ℝ) ≤ 16 / γ ^ 2 := by
      have : γ ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hγ_pos.le hγ_le_eighth 2).trans (by norm_num)
      rw [le_div_iff₀ (sq_pos_of_pos hγ_pos)]; linarith
    exact_mod_cast h1.trans hB_ge
  let mSeq : ℕ → ℕ := fun k ↦ B ^ k
  have hm_mono : StrictMono mSeq := fun _ _ h ↦ Nat.pow_lt_pow_right (by omega : 1 < B) h
  have h_inv_B : (1 : ℝ) / (B : ℝ) ≤ γ ^ 2 / 16 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    have hmulB := mul_le_mul_of_nonneg_right hB_ge (sq_nonneg γ)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hγ_pos).ne'] at hmulB
    linarith [show (B : ℝ) * γ ^ 2 = γ ^ 2 * (B : ℝ) by ring]
  have h_one_sub_inv_B : 1 - 1 / (B : ℝ) ≥ 1 - γ ^ 2 / 16 := by linarith
  have h_block_var_ge : ∀ {k : ℕ}, 1 ≤ k →
      (1 - γ ^ 2 / 16) * (mSeq k : ℝ) ≤ (mSeq k - mSeq (k - 1) : ℕ) := fun {k} hk ↦ by
    have hdiv : (mSeq (k - 1) : ℝ) = (mSeq k : ℝ) / (B : ℝ) := by
      dsimp only [mSeq]
      have hpow : B ^ k = B ^ (k - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast [hpow]; field_simp [hB_pos.ne']
    have hsub : ((mSeq k - mSeq (k - 1) : ℕ) : ℝ) = (mSeq k : ℝ) - (mSeq (k - 1) : ℝ) := by
      rw [Nat.cast_sub (hm_mono.monotone (Nat.sub_le k 1))]
    rw [hsub, hdiv, show (mSeq k : ℝ) - (mSeq k : ℝ) / (B : ℝ) =
      (1 - 1 / (B : ℝ)) * (mSeq k : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right h_one_sub_inv_B (Nat.cast_nonneg _)
  let ε₁ : ℝ := γ / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le1 : ε₁ ≤ 1 := by dsimp only [ε₁]; linarith
  let δ : ℝ := min (ε₁ / 20) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε₁ / 20 := min_le_left _ _
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_right _ _
  let τ : ℝ := min (1 / 2) (δ * σ / (2 * Real.sqrt 2 * (1 + 4 * δ) * 4))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ1 : τ ≤ 1 := hτ_half.trans (by norm_num)
  let U : ℕ → Ω → ℝ := smallCentered μ Y₀ τ
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦ measurable_smallCentered μ hY₀_meas τ i
  have hindU : iIndepFun U μ := iIndepFun_smallCentered hind₀ τ
  have hU_mean : ∀ i, ∫ ω, U i ω ∂μ = 0 := fun i ↦
    integral_smallCentered_eq_zero hY₀_meas hτ_pos.le i
  have h_small_tail := ae_tendsto_sum_sub_smallCentered_div_atTop hY₀_meas hind₀ hident₀ hLp₀
    hmean₀ hτ_pos hτ1
  have h_upper_prev := ae_eventually_abs_sum_range_le_centered_of_iid hind₀ hident₀ hLp₀ hmean₀
    hσ_pos.le hvar₀.le (by positivity : (0 : ℝ) < 1)
  have h_var_trunc_tendsto :
      Tendsto (fun i : ℕ ↦ ∫ ω, U i ω ^ 2 ∂μ) atTop (𝓝 (σ ^ 2)) := by
    rw [← hvar₀]
    exact tendsto_integral_smallCentered_sq hY₀_meas hident₀ hLp₀ hmean₀ hτ_pos
  let tSeq : ℕ → ℝ := fun k ↦
    Real.sqrt 2 * σ * (1 - γ / 2) * Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))
  have hm_cast_top : Tendsto (fun k ↦ (mSeq k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_mono.tendsto_atTop
  have h_ll_mk_top : Tendsto (fun k ↦ Real.log (Real.log (mSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hm_cast_top
  have h_var_block_lb : ∀ᶠ k : ℕ in atTop,
      (1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2) ≤
        ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ := by
    have h_var_ge : ∀ᶠ i : ℕ in atTop, (1 - γ / 4) * σ ^ 2 ≤ ∫ ω, U i ω ^ 2 ∂μ :=
      h_var_trunc_tendsto.eventually
        (Ici_mem_nhds (mul_lt_of_lt_one_left (sq_pos_of_pos hσ_pos) (by linarith)))
    obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp h_var_ge
    filter_upwards [eventually_ge_atTop 1, (hm_mono.tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)).eventually_ge_atTop I₁] with k hk1 hmk_prev
    have h_each : ∀ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k),
        (1 - γ / 4) * σ ^ 2 ≤ ∫ ω, U i ω ^ 2 ∂μ := fun i hi ↦
      hI₁ i (hmk_prev.trans (Finset.mem_Ico.mp hi).1)
    have h_sum_ge : ((mSeq k - mSeq (k - 1) : ℕ) : ℝ) * ((1 - γ / 4) * σ ^ 2) ≤
        ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ := by
      calc ((mSeq k - mSeq (k - 1) : ℕ) : ℝ) * ((1 - γ / 4) * σ ^ 2)
          = ∑ _i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ((1 - γ / 4) * σ ^ 2) := by
            simp [Nat.card_Ico]
        _ ≤ ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ :=
            Finset.sum_le_sum h_each
    have h_card := h_block_var_ge hk1
    have h_prod : (1 - γ / 2) ≤ (1 - γ ^ 2 / 16) * (1 - γ / 4) := by
      have hγ2 : γ ^ 2 ≤ γ := by rw [sq]; exact mul_le_of_le_one_left hγ_pos.le (by linarith)
      have hγ3 : 0 ≤ γ ^ 3 := pow_nonneg hγ_pos.le 3
      linarith [show (1 - γ ^ 2 / 16) * (1 - γ / 4) = 1 - γ / 4 - γ ^ 2 / 16 + γ ^ 3 / 64 by ring]
    calc (1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2)
        ≤ ((1 - γ ^ 2 / 16) * (1 - γ / 4)) * ((mSeq k : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h_prod (by positivity)
      _ = ((1 - γ ^ 2 / 16) * (mSeq k : ℝ)) * ((1 - γ / 4) * σ ^ 2) := by ring
      _ ≤ ((mSeq k - mSeq (k - 1) : ℕ) : ℝ) * ((1 - γ / 4) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h_card (by positivity)
      _ ≤ ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ := h_sum_ge
  have h_var_block_ub : ∀ k : ℕ,
      ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ ≤ (mSeq k : ℝ) * σ ^ 2 := by
    intro k
    have h_each : ∀ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ ≤ σ ^ 2 :=
      fun i _ ↦ (integral_smallCentered_sq_le hY₀_meas hident₀ hLp₀ hτ_pos.le i).trans_eq hvar₀
    calc ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ
        ≤ ∑ _i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), σ ^ 2 := Finset.sum_le_sum h_each
      _ = ((mSeq k - mSeq (k - 1) : ℕ) : ℝ) * σ ^ 2 := by simp [Nat.card_Ico]
      _ ≤ (mSeq k : ℝ) * σ ^ 2 := by gcongr; exact Nat.sub_le _ _
  let F : ℕ → Set Ω := fun k ↦
    {ω : Ω | tSeq k ≤ ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), U i ω}
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ hU_meas i)
  have hF_pairwise : Pairwise (fun k₁ k₂ ↦ IndepSet (F k₁) (F k₂) μ) := by
    intro k₁ k₂ hne
    have hdisj : Disjoint (Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁))
        (Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        have h1 : i < mSeq k₁ := (Finset.mem_Ico.mp hi1).2
        have h2 : mSeq (k₂ - 1) ≤ i := (Finset.mem_Ico.mp hi2).1
        have hk : k₁ ≤ k₂ - 1 := Nat.le_pred_of_lt hlt
        exact absurd (h1.trans_le ((hm_mono.monotone hk).trans h2)) (lt_irrefl i)
      · refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ ?_
        have h1 : mSeq (k₁ - 1) ≤ i := (Finset.mem_Ico.mp hi1).1
        have h2 : i < mSeq k₂ := (Finset.mem_Ico.mp hi2).2
        have hk : k₂ ≤ k₁ - 1 := Nat.le_pred_of_lt hgt
        exact absurd (h2.trans_le ((hm_mono.monotone hk).trans h1)) (lt_irrefl i)
    have hind_blocks : IndepFun
        (fun ω (i : Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁)) ↦ U i ω)
        (fun ω (i : Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂)) ↦ U i ω) μ :=
      hindU.indepFun_finset _ _ hdisj hU_meas
    let sum1 : (Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁) → ℝ) → ℝ := fun f ↦ ∑ i, f i
    let sum2 : (Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂) → ℝ) → ℝ := fun f ↦ ∑ i, f i
    have h_ind_sums : IndepFun
        (fun ω ↦ ∑ i ∈ Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁), U i ω)
        (fun ω ↦ ∑ i ∈ Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂), U i ω) μ := by
      have h1 : (fun ω ↦ ∑ i ∈ Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁), U i ω) =
          sum1 ∘ (fun ω (i : Finset.Ico (mSeq (k₁ - 1)) (mSeq k₁)) ↦ U i ω) :=
        funext fun ω ↦ (Finset.sum_coe_sort _ (fun i ↦ U i ω)).symm
      have h2 : (fun ω ↦ ∑ i ∈ Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂), U i ω) =
          sum2 ∘ (fun ω (i : Finset.Ico (mSeq (k₂ - 1)) (mSeq k₂)) ↦ U i ω) :=
        funext fun ω ↦ (Finset.sum_coe_sort _ (fun i ↦ U i ω)).symm
      rw [h1, h2]
      exact hind_blocks.comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    rw [indepFun_iff_indepSet_preimage (Finset.measurable_sum _ fun i _ ↦ hU_meas i)
      (Finset.measurable_sum _ fun i _ ↦ hU_meas i)] at h_ind_sums
    exact h_ind_sums (Ici (tSeq k₁)) (Ici (tSeq k₂)) measurableSet_Ici measurableSet_Ici
  have hF_lower : ∀ᶠ k : ℕ in atTop,
      (3 / 4 : ℝ) * (Real.log (B : ℝ)) ^ (-(1 - γ / 4)) * (k : ℝ) ^ (-(1 - γ / 4)) ≤
        μ.real (F k) := by
    have h_ev : ∀ᶠ k : ℕ in atTop,
        2 ≤ k ∧ 21 ≤ mSeq k ∧
        16 / (δ ^ 2 * (1 - γ / 2) ^ 2) ≤ Real.log (Real.log (mSeq k : ℝ)) ∧
        (1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2) ≤
          ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), ∫ ω, U i ω ^ 2 ∂μ :=
      (eventually_ge_atTop 2).and <|
        (hm_mono.tendsto_atTop.eventually_ge_atTop 21).and <|
        (h_ll_mk_top.eventually_ge_atTop (16 / (δ ^ 2 * (1 - γ / 2) ^ 2))).and
        h_var_block_lb
    filter_upwards [h_ev] with k ⟨hk2, hmk21, h_ll_lb, hV_lb⟩
    let s : Finset ℕ := Finset.Ico (mSeq (k - 1)) (mSeq k)
    let V_k : ℝ := ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂μ
    have hmk_pos : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (mSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_twenty_one_le_real (by exact_mod_cast hmk21))
    have hV_pos : 0 < V_k := lt_of_lt_of_le (by positivity) hV_lb
    let M_k : ℝ := 2 * τ * Real.sqrt ((mSeq k : ℝ) / Real.log (Real.log (mSeq k : ℝ)))
    have hb_k : ∀ i ∈ s, ∀ᵐ ω ∂μ, |U i ω| ≤ M_k := fun i hi ↦ Eventually.of_forall fun ω ↦
      abs_smallCentered_le_of_lt hY₀_meas hτ_pos.le (Finset.mem_Ico.mp hi).2 hmk21 ω
    have ht_pos : 0 < tSeq k := by dsimp only [tSeq]; positivity
    have ht_lo : 4 * Real.sqrt V_k ≤ δ * tSeq k := by
      have hV_le : V_k ≤ (mSeq k : ℝ) * σ ^ 2 := h_var_block_ub k
      have h1 : (16 : ℝ) ≤ δ ^ 2 * (1 - γ / 2) ^ 2 * Real.log (Real.log (mSeq k : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left h_ll_lb (by positivity : 0 ≤ δ ^ 2 * (1 - γ / 2) ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity : δ ^ 2 * (1 - γ / 2) ^ 2 ≠ 0)] at h
      have hsq : (4 * Real.sqrt V_k) ^ 2 ≤ (δ * tSeq k) ^ 2 := by
        calc (4 * Real.sqrt V_k) ^ 2 = 16 * V_k := by rw [mul_pow, Real.sq_sqrt hV_pos.le]; ring
          _ ≤ 16 * ((mSeq k : ℝ) * σ ^ 2) := by gcongr
          _ ≤ (δ ^ 2 * (1 - γ / 2) ^ 2 * Real.log (Real.log (mSeq k : ℝ))) *
                ((mSeq k : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ 2 * δ ^ 2 * (1 - γ / 2) ^ 2 * σ ^ 2 * (mSeq k : ℝ) *
                Real.log (Real.log (mSeq k : ℝ)) := by
              have : 0 ≤ δ ^ 2 * (1 - γ / 2) ^ 2 * σ ^ 2 * (mSeq k : ℝ) *
                  Real.log (Real.log (mSeq k : ℝ)) := by positivity
              linarith
          _ = (δ * tSeq k) ^ 2 := by
              dsimp only [tSeq]
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt (mul_nonneg hmk_pos.le hll_pos.le)]
              ring
      exact le_of_sq_le_sq hsq (by positivity)
    have ht_hi : (1 + 4 * δ) * tSeq k * M_k ≤ δ * V_k := by
      have hτ_le : τ ≤ δ * σ / (2 * Real.sqrt 2 * (1 + 4 * δ) * 4) := min_le_right _ _
      have h_eq : (1 + 4 * δ) * tSeq k * M_k =
          2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ * (1 - γ / 2) * (mSeq k : ℝ) := by
        dsimp only [tSeq, M_k]
        have hsq : Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) *
            Real.sqrt ((mSeq k : ℝ) / Real.log (Real.log (mSeq k : ℝ))) = (mSeq k : ℝ) := by
          have hprod : ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) *
              ((mSeq k : ℝ) / Real.log (Real.log (mSeq k : ℝ))) = (mSeq k : ℝ) ^ 2 := by
            field_simp [hll_pos.ne']
          rw [← Real.sqrt_mul (mul_nonneg hmk_pos.le hll_pos.le), hprod, Real.sqrt_sq hmk_pos.le]
        calc (1 + 4 * δ) * (Real.sqrt 2 * σ * (1 - γ / 2) *
                Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) *
              (2 * τ * Real.sqrt ((mSeq k : ℝ) / Real.log (Real.log (mSeq k : ℝ))))
            = 2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ * (1 - γ / 2) *
                (Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) *
                  Real.sqrt ((mSeq k : ℝ) / Real.log (Real.log (mSeq k : ℝ)))) := by ring
          _ = 2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ * (1 - γ / 2) * (mSeq k : ℝ) := by rw [hsq]
      rw [h_eq]
      have h_coeff : 2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ ≤ δ * σ ^ 2 / 2 := by
        have h1 : τ * (2 * Real.sqrt 2 * (1 + 4 * δ) * 4) ≤ δ * σ :=
          (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt 2 * (1 + 4 * δ) * 4)).mp hτ_le
        calc 2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ
            = (τ * (2 * Real.sqrt 2 * (1 + 4 * δ) * 4)) * (σ / 4) := by ring
          _ ≤ (δ * σ) * (σ / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = δ * σ ^ 2 / 4 := by ring
          _ ≤ δ * σ ^ 2 / 2 := by linarith [mul_nonneg hδ_pos.le (sq_nonneg σ)]
      calc 2 * τ * (1 + 4 * δ) * Real.sqrt 2 * σ * (1 - γ / 2) * (mSeq k : ℝ)
          ≤ (δ * σ ^ 2 / 2) * (1 - γ / 2) * (mSeq k : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_coeff h1mγ2_pos.le) hmk_pos.le
        _ ≤ (δ * σ ^ 2) * (1 - γ / 2) * (mSeq k : ℝ) := by
            have hhalf : δ * σ ^ 2 / 2 ≤ δ * σ ^ 2 := by
              have : 0 ≤ δ * σ ^ 2 := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hhalf h1mγ2_pos.le) hmk_pos.le
        _ = δ * ((1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2)) := by ring
        _ ≤ δ * V_k := mul_le_mul_of_nonneg_left hV_lb hδ_pos.le
    have h_kolm := hindU.le_measureReal_sum_ge_of_abs_le (s := s)
      (fun i _ ↦ (hU_meas i).aemeasurable) (fun i _ ↦ hU_mean i) hb_k hV_pos hε₁_pos hε₁_le1
      ht_pos ht_lo ht_hi
    have h_exp_ge : -(1 - γ / 4) * Real.log (Real.log (mSeq k : ℝ)) ≤
        -(1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k) := by
      have ht_sq : (tSeq k) ^ 2 =
          2 * σ ^ 2 * (1 - γ / 2) ^ 2 * (mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)) := by
        dsimp only [tSeq]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (mul_nonneg hmk_pos.le hll_pos.le)]
        ring
      have h_V_lb_pos : 0 < 2 * ((1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2)) := by positivity
      have h_ratio_le : (1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k) ≤
          (1 - γ / 4) * Real.log (Real.log (mSeq k : ℝ)) := by
        have h_div1 : (1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k) ≤
            (1 + ε₁) * (tSeq k) ^ 2 / (2 * ((1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2))) :=
          div_le_div_of_nonneg_left (by positivity) h_V_lb_pos (by linarith)
        have h_eq1 : (1 + ε₁) * (tSeq k) ^ 2 / (2 * ((1 - γ / 2) * ((mSeq k : ℝ) * σ ^ 2))) =
            ((1 + γ / 4) * (1 - γ / 2)) * Real.log (Real.log (mSeq k : ℝ)) := by
          rw [ht_sq]; dsimp only [ε₁]; field_simp [hmk_pos.ne', hσ_pos.ne', h1mγ2_pos.ne']
        have h_prod1 : (1 + γ / 4) * (1 - γ / 2) ≤ 1 - γ / 4 := by
          linarith [sq_nonneg γ, show (1 + γ / 4) * (1 - γ / 2) = 1 - γ / 4 - γ ^ 2 / 8 by ring]
        exact h_div1.trans (h_eq1.trans_le (mul_le_mul_of_nonneg_right h_prod1 hll_pos.le))
      rw [show -(1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k) = -((1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k))
        by ring, neg_mul, neg_le_neg_iff]
      exact h_ratio_le
    have h_rpow_ge : (Real.log (B : ℝ)) ^ (-(1 - γ / 4)) * (k : ℝ) ^ (-(1 - γ / 4)) ≤
        Real.exp (-(1 - γ / 4) * Real.log (Real.log (mSeq k : ℝ))) := by
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h_log_mk : Real.log (mSeq k : ℝ) = (k : ℝ) * Real.log (B : ℝ) := by
        dsimp only [mSeq]; push_cast; rw [Real.log_pow]
      have h_log_mk_pos : 0 < Real.log (mSeq k : ℝ) := by rw [h_log_mk]; positivity
      rw [show Real.exp (-(1 - γ / 4) * Real.log (Real.log (mSeq k : ℝ))) =
          (Real.log (mSeq k : ℝ)) ^ (-(1 - γ / 4)) by
        rw [Real.rpow_def_of_pos h_log_mk_pos]; congr 1; ring]
      rw [h_log_mk, Real.mul_rpow hk_pos.le hlogB_pos.le, mul_comm]
    calc (3 / 4 : ℝ) * (Real.log (B : ℝ)) ^ (-(1 - γ / 4)) * (k : ℝ) ^ (-(1 - γ / 4))
        = (3 / 4 : ℝ) * ((Real.log (B : ℝ)) ^ (-(1 - γ / 4)) * (k : ℝ) ^ (-(1 - γ / 4))) := by
            ring
      _ ≤ (3 / 4 : ℝ) * Real.exp (-(1 - γ / 4) * Real.log (Real.log (mSeq k : ℝ))) :=
          mul_le_mul_of_nonneg_left h_rpow_ge (by norm_num)
      _ ≤ (3 / 4 : ℝ) * Real.exp (-(1 + ε₁) * (tSeq k) ^ 2 / (2 * V_k)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp_ge) (by norm_num)
      _ ≤ μ.real (F k) := h_kolm
  have hF_not_summable : ¬ Summable (fun k ↦ μ.real (F k)) := by
    intro hsum
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hF_lower
    let c₀ : ℝ := (3 / 4 : ℝ) * (Real.log (B : ℝ)) ^ (-(1 - γ / 4))
    have hc₀_pos : 0 < c₀ := by
      have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      dsimp only [c₀]; positivity
    have h_p_sum : Summable (fun k : ℕ ↦ ((k + K₁ : ℕ) : ℝ) ^ (-(1 - γ / 4))) := by
      have h_le : Summable (fun k : ℕ ↦ c₀ * ((k + K₁ : ℕ) : ℝ) ^ (-(1 - γ / 4))) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity)
          (fun k ↦ hK₁ (k + K₁) (Nat.le_add_left K₁ k)) ((summable_nat_add_iff K₁).mpr hsum)
      simpa only [inv_mul_cancel_left₀ hc₀_pos.ne'] using h_le.mul_left c₀⁻¹
    have h_nat_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 - γ / 4))) :=
      (summable_nat_add_iff K₁).mp h_p_sum
    have h_inv_sum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (1 - γ / 4))⁻¹) := by
      refine h_nat_sum.congr fun k ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg k)]
    have h_lt := Real.summable_nat_rpow_inv.mp h_inv_sum
    linarith
  have hF_limsup : μ (limsup F atTop) = 1 :=
    measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hF_meas hF_pairwise hF_not_summable
  have hF_limsup_meas : MeasurableSet (limsup F atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hF_meas i
  have h_ae_F : ∀ᵐ ω ∂μ, ∃ᶠ k : ℕ in atTop, ω ∈ F k := by
    have h_ae : ∀ᵐ ω ∂μ, ω ∈ limsup F atTop :=
      ae_iff.mpr ((prob_compl_eq_zero_iff hF_limsup_meas).mpr hF_limsup)
    filter_upwards [h_ae] with ω hω
    simpa only [Filter.mem_limsup_iff_frequently_mem] using hω
  filter_upwards [h_ae_F, h_upper_prev, h_small_tail, ae_all_iff.mpr hY₀_ae]
    with ω hFω h_upω h_remω h_ae_eq
  have h_prev_ev : ∀ᶠ k : ℕ in atTop,
      |∑ i ∈ Finset.range (mSeq (k - 1)), Y₀ i ω| ≤
        2 * Real.sqrt 2 * σ *
          Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ))) := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_upω
    filter_upwards [(hm_mono.tendsto_atTop.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop N₁]
      with k hk
    have h := hN₁ (mSeq (k - 1)) hk
    linarith
  have h_rem_ev : ∀ᶠ k : ℕ in atTop,
      |∑ i ∈ Finset.range (mSeq k), (Y₀ i ω - U i ω)| ≤
        (γ / 8) * Real.sqrt 2 * σ *
          Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := by
    have hc : 0 < (γ / 8) * Real.sqrt 2 * σ := by positivity
    have h_ev := h_remω.eventually (Metric.ball_mem_nhds 0 hc)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev
    filter_upwards [eventually_ge_atTop 21, hm_mono.tendsto_atTop.eventually_ge_atTop N₁,
      hm_mono.tendsto_atTop.eventually_ge_atTop 16] with k _ hmkN hmk16
    have hmk_pos : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (mSeq k : ℝ)) := lt_trans zero_lt_one
      (one_lt_log_log_of_sixteen_le hmk16)
    have ha_pos : 0 < Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hmk_pos hll_pos)
    have hdist : dist ((Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))))⁻¹ *
        ∑ i ∈ Finset.range (mSeq k), (Y₀ i ω - U i ω)) 0 < (γ / 8) * Real.sqrt 2 * σ :=
      hN₁ (mSeq k) hmkN
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)] at hdist
    have hmul := mul_le_mul_of_nonneg_left hdist.le ha_pos.le
    rw [mul_inv_cancel_left₀ ha_pos.ne', mul_comm] at hmul
    exact hmul
  have h_rem_prev_ev : ∀ᶠ k : ℕ in atTop,
      |∑ i ∈ Finset.range (mSeq (k - 1)), (Y₀ i ω - U i ω)| ≤
        (γ / 8) * Real.sqrt 2 * σ *
          Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := by
    have hc : 0 < (γ / 8) * Real.sqrt 2 * σ := by positivity
    have h_ev := h_remω.eventually (Metric.ball_mem_nhds 0 hc)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev
    filter_upwards [eventually_ge_atTop 2, (hm_mono.tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)).eventually_ge_atTop N₁, (hm_mono.tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16] with k hk2 hmkN hmk16
    have hmk16' : 16 ≤ mSeq (k - 1) := hmk16
    have hmprev_pos : (0 : ℝ) < (mSeq (k - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (mSeq (k - 1) : ℝ)) := lt_trans zero_lt_one
      (one_lt_log_log_of_sixteen_le hmk16')
    have ha_pos : 0 < Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos hmprev_pos hll_pos)
    have hdist : dist ((Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ))))⁻¹ *
        ∑ i ∈ Finset.range (mSeq (k - 1)), (Y₀ i ω - U i ω)) 0 < (γ / 8) * Real.sqrt 2 * σ :=
      hN₁ (mSeq (k - 1)) hmkN
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)] at hdist
    have hmul := mul_le_mul_of_nonneg_left hdist.le ha_pos.le
    rw [mul_inv_cancel_left₀ ha_pos.ne', mul_comm] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (monotone_lilScale (hm_mono.monotone (Nat.sub_le k 1))) (by positivity))
  have h_prev_scale_ev : ∀ᶠ k : ℕ in atTop,
      2 * Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ))) ≤
        (γ / 4) * Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2, (hm_mono.tendsto_atTop.comp
      (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16] with k hk2 hmk16
    have hmk16' : 16 ≤ mSeq (k - 1) := hmk16
    have hmk_ge : mSeq (k - 1) ≤ mSeq k := hm_mono.monotone (Nat.sub_le k 1)
    have hmprev_pos : (0 : ℝ) < (mSeq (k - 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_pos : (0 : ℝ) < (mSeq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_prev_pos : 0 < Real.log (Real.log (mSeq (k - 1) : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hmk16')
    have hll_k_le : Real.log (Real.log (mSeq (k - 1) : ℝ)) ≤ Real.log (Real.log (mSeq k : ℝ)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < mSeq (k - 1))))
        (Real.log_le_log hmprev_pos (by exact_mod_cast hmk_ge))
    have h_m_eq : (mSeq k : ℝ) = (B : ℝ) * (mSeq (k - 1) : ℝ) := by
      dsimp only [mSeq]
      have hpow : B ^ k = B * B ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      push_cast [hpow]; ring
    have hsq : (2 * Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ)))) ^ 2 ≤
        ((γ / 4) * Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) ^ 2 := by
      calc (2 * Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ)))) ^ 2
          = 4 * (mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hmprev_pos.le hll_prev_pos.le)]; ring
        _ ≤ (γ ^ 2 / 16 * (B : ℝ)) * (mSeq (k - 1) : ℝ) *
              Real.log (Real.log (mSeq (k - 1) : ℝ)) := by
            have h4_le' : (4 : ℝ) ≤ γ ^ 2 / 16 * (B : ℝ) := by
              have hmulB := mul_le_mul_of_nonneg_right hB_ge64 (sq_nonneg γ)
              rw [div_mul_cancel₀ _ (sq_pos_of_pos hγ_pos).ne'] at hmulB
              linarith [show (B : ℝ) * γ ^ 2 = 16 * (γ ^ 2 / 16 * (B : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4_le' hmprev_pos.le)
              hll_prev_pos.le
        _ ≤ (γ / 4) ^ 2 * (mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)) := by
            have h1 : (γ ^ 2 / 16 * (B : ℝ)) * (mSeq (k - 1) : ℝ) =
                (γ / 4) ^ 2 * (mSeq k : ℝ) := by
              rw [h_m_eq]; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hll_k_le (by positivity)
        _ = ((γ / 4) * Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hmk_pos.le (le_trans hll_prev_pos.le hll_k_le))]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  have h_all_ev := (eventually_ge_atTop 2).and
    (h_prev_ev.and (h_rem_ev.and (h_rem_prev_ev.and h_prev_scale_ev)))
  rw [frequently_atTop]
  intro N₀
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp h_all_ev
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (hm_mono.tendsto_atTop.eventually_ge_atTop N₀)
  obtain ⟨k, hk_ge, hFk⟩ := frequently_atTop.mp hFω (max K₂ K₃)
  refine ⟨mSeq k, hK₃ k ((le_max_right K₂ K₃).trans hk_ge), ?_⟩
  obtain ⟨hk2, hprev_k, hrem_k, hrem_prev, hscale_k⟩ := hK₂ k ((le_max_left K₂ K₃).trans hk_ge)
  have h_decomp_sum : ∑ i ∈ Finset.range (mSeq k), Y i ω =
      ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), U i ω +
        ∑ i ∈ Finset.range (mSeq (k - 1)), Y₀ i ω +
        ∑ i ∈ Finset.range (mSeq k), (Y₀ i ω - U i ω) -
        ∑ i ∈ Finset.range (mSeq (k - 1)), (Y₀ i ω - U i ω) := by
    have hY_eq_Y₀ : ∑ i ∈ Finset.range (mSeq k), Y i ω =
        ∑ i ∈ Finset.range (mSeq k), Y₀ i ω :=
      Finset.sum_congr rfl fun i _ ↦ (h_ae_eq i).symm
    have h_split_Y : ∑ i ∈ Finset.range (mSeq k), Y₀ i ω =
        ∑ i ∈ Finset.range (mSeq (k - 1)), Y₀ i ω +
          ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), Y₀ i ω :=
      (Finset.sum_range_add_sum_Ico (fun i ↦ Y₀ i ω) (hm_mono.monotone (Nat.sub_le k 1))).symm
    have h_split_diff : ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), (Y₀ i ω - U i ω) =
        ∑ i ∈ Finset.range (mSeq k), (Y₀ i ω - U i ω) -
          ∑ i ∈ Finset.range (mSeq (k - 1)), (Y₀ i ω - U i ω) := by
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ Y₀ i ω - U i ω)
        (hm_mono.monotone (Nat.sub_le k 1))]
    have h_ico : ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), Y₀ i ω =
        ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), U i ω +
          ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), (Y₀ i ω - U i ω) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have h_fk_ge : tSeq k ≤ ∑ i ∈ Finset.Ico (mSeq (k - 1)) (mSeq k), U i ω := hFk
  have h_prev_abs : -((γ / 4) * Real.sqrt 2 * σ *
      Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) ≤
      ∑ i ∈ Finset.range (mSeq (k - 1)), Y₀ i ω := by
    have h1 : -(2 * Real.sqrt 2 * σ *
        Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ)))) ≤
        ∑ i ∈ Finset.range (mSeq (k - 1)), Y₀ i ω := (abs_le.mp hprev_k).1
    have h2 : 2 * Real.sqrt 2 * σ *
        Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ))) ≤
        (γ / 4) * Real.sqrt 2 * σ *
          Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := by
      calc 2 * Real.sqrt 2 * σ *
            Real.sqrt ((mSeq (k - 1) : ℝ) * Real.log (Real.log (mSeq (k - 1) : ℝ)))
          = (Real.sqrt 2 * σ) *
              (2 * Real.sqrt ((mSeq (k - 1) : ℝ) *
                Real.log (Real.log (mSeq (k - 1) : ℝ)))) := by ring
        _ ≤ (Real.sqrt 2 * σ) *
              ((γ / 4) * Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hscale_k (by positivity)
        _ = (γ / 4) * Real.sqrt 2 * σ *
              Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := by ring
    linarith
  have h_rem_k_ge : -((γ / 8) * Real.sqrt 2 * σ *
      Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ)))) ≤
      ∑ i ∈ Finset.range (mSeq k), (Y₀ i ω - U i ω) := (abs_le.mp hrem_k).1
  have h_rem_prev_le : ∑ i ∈ Finset.range (mSeq (k - 1)), (Y₀ i ω - U i ω) ≤
      (γ / 8) * Real.sqrt 2 * σ *
        Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) := (abs_le.mp hrem_prev).2
  have h_comb : Real.sqrt 2 * σ * (1 - γ) *
      Real.sqrt ((mSeq k : ℝ) * Real.log (Real.log (mSeq k : ℝ))) ≤
      ∑ i ∈ Finset.range (mSeq k), Y i ω := by
    rw [h_decomp_sum]
    dsimp only [tSeq] at h_fk_ge
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : 1 - ε ≤ 1 - γ) (by positivity))
    (Real.sqrt_nonneg _)) h_comb

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Hartman–Wintner eventual upper bound (general form)**: for mutually independent, identically
distributed, square-integrable real random variables `(X i)_{i ∈ ℕ}`, for every `ε > 0`, almost
surely for all sufficiently large `n : ℕ`,
`|∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)| ≤
  (1 + ε) * √(2 * Var[X 0; μ] * n * log (log n))`. -/
theorem ae_eventually_abs_sum_range_sub_le {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)| ≤
        (1 + ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let m : ℝ := ∫ ω', X 0 ω' ∂μ
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - m
  have hindY : iIndepFun Y μ := hind.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub_const m
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    (hident i).comp (measurable_id.sub_const m)
  have hLpY : MemLp (Y 0) 2 μ := hLp0.sub (memLp_const m)
  have hmeanY : ∫ ω, Y 0 ω ∂μ = 0 := by
    simp [Y, m, integral_sub (hLp0.integrable one_le_two) (integrable_const m)]
  have hvarY : ∫ ω, Y 0 ω ^ 2 ∂μ = Var[X 0; μ] := by
    rw [variance_eq_integral (hident 0).aemeasurable_fst]
  let σ : ℝ := Real.sqrt Var[X 0; μ]
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : ∫ ω, Y 0 ω ^ 2 ∂μ ≤ σ ^ 2 := by
    rw [hvarY, Real.sq_sqrt (variance_nonneg _ _)]
  filter_upwards [ae_eventually_abs_sum_range_le_centered_of_iid hindY hidentY hLpY hmeanY
    hσ_nn hσ_sq hε] with ω hω
  refine hω.mp ((eventually_ge_atTop 16).mono fun n _ hn ↦ hn.trans_eq ?_)
  rw [show 2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
      (2 * Var[X 0; μ]) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
    Real.sqrt_mul (mul_nonneg zero_le_two (variance_nonneg _ _)),
    Real.sqrt_mul zero_le_two]
  dsimp only [σ]; ring

/-- **Hartman–Wintner eventual upper bound (centered form)**: specialization of
`ae_eventually_abs_sum_range_sub_le` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_eventually_abs_sum_range_le {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_eventually_abs_sum_range_sub_le hident hLp0 hε

/-- **Hartman–Wintner frequent upper oscillation bound (general form)**: for mutually independent,
identically distributed, square-integrable real random variables `(X i)_{i ∈ ℕ}`, for every
`ε > 0`, almost surely there are infinitely many `n : ℕ` such that
`(1 - ε) * √(2 * Var[X 0; μ] * n * log (log n)) ≤
  ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ)`. -/
theorem ae_frequently_sum_range_sub_ge {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let m : ℝ := ∫ ω', X 0 ω' ∂μ
  by_cases hvar0 : Var[X 0; μ] = 0
  · have hX0_eq : ∀ᵐ ω ∂μ, X 0 ω = m := ae_eq_integral_of_variance_eq_zero hLp0 hvar0
    have hXi_eq : ∀ i, ∀ᵐ ω ∂μ, X i ω = m := fun i ↦ by
      rw [ae_iff, show ({ω | ¬ X i ω = m} : Set Ω) = (X i) ⁻¹' ({m}ᶜ) by ext; simp,
        (hident i).measure_mem_eq (measurableSet_singleton m).compl,
        show ((X 0) ⁻¹' ({m}ᶜ) : Set Ω) = {ω | ¬ X 0 ω = m} by ext; simp]
      exact ae_iff.mp hX0_eq
    filter_upwards [ae_all_iff.mpr hXi_eq] with ω hω
    refine (Eventually.of_forall fun n : ℕ ↦ ?_).frequently
    simp [hvar0, hω, m]
  · have hvar_pos : 0 < Var[X 0; μ] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hvar0)
    let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - m
    have hindY : iIndepFun Y μ := hind.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub_const m
    have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
      (hident i).comp (measurable_id.sub_const m)
    have hLpY : MemLp (Y 0) 2 μ := hLp0.sub (memLp_const m)
    have hmeanY : ∫ ω, Y 0 ω ∂μ = 0 := by
      simp [Y, m, integral_sub (hLp0.integrable one_le_two) (integrable_const m)]
    have hvarY : ∫ ω, Y 0 ω ^ 2 ∂μ = Var[X 0; μ] := by
      rw [variance_eq_integral (hident 0).aemeasurable_fst]
    let σ : ℝ := Real.sqrt Var[X 0; μ]
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
    have hσ_sq : ∫ ω, Y 0 ω ^ 2 ∂μ = σ ^ 2 := by
      rw [hvarY, Real.sq_sqrt hvar_pos.le]
    let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ ε := min_le_left ε (1 / 2)
    filter_upwards [ae_frequently_sum_range_ge_centered_of_iid hindY hidentY hLpY hmeanY
      hσ_pos hσ_sq hε'_pos] with ω hω
    rw [frequently_atTop] at hω ⊢
    intro N₀
    obtain ⟨n, hn, hge⟩ := hω (max N₀ 16)
    have hnN0 : N₀ ≤ n := (le_max_left N₀ 16).trans hn
    refine ⟨n, hnN0, ?_⟩
    have h_scale_eq :
        Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
          Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      rw [show 2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
          (2 * Var[X 0; μ]) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) by ring,
        Real.sqrt_mul (mul_nonneg zero_le_two hvar_pos.le),
        Real.sqrt_mul zero_le_two]
    rw [h_scale_eq]
    refine le_trans ?_ hge
    calc (1 - ε) * (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
        ≤ (1 - ε') * (Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.sqrt 2 * σ * (1 - ε') * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
          ring

/-- **Hartman–Wintner frequent upper oscillation bound (centered form)**: specialization of
`ae_frequently_sum_range_sub_ge` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_frequently_sum_range_ge {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        ∑ i ∈ Finset.range n, X i ω := by
  simpa only [hmean0, sub_zero] using
    hind.ae_frequently_sum_range_sub_ge hident hLp0 hε

/-- **Hartman–Wintner frequent upper oscillation bound under `Var[X 0; μ] ≠ 0`**: since Mathlib
totalizes infinite variance to `0`, `Var[X 0; μ] ≠ 0` automatically implies `MemLp (X 0) 2 μ`. -/
theorem ae_frequently_sum_range_sub_ge_of_variance_ne_zero {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  exact hind.ae_frequently_sum_range_sub_ge hident
    (memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar_ne) hε

/-- **Hartman–Wintner frequent lower oscillation bound (general form)**: for mutually independent,
identically distributed, square-integrable real random variables `(X i)_{i ∈ ℕ}`, for every
`ε > 0`, almost surely there are infinitely many `n : ℕ` such that
`∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) ≤
  -(1 - ε) * √(2 * Var[X 0; μ] * n * log (log n))`. -/
theorem ae_frequently_sum_range_sub_le_neg {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) ≤
        -(1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun i ω ↦ -X i ω
  have hindY : iIndepFun Y μ := hind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦ (hident i).comp measurable_neg
  have hLpY : MemLp (Y 0) 2 μ := hLp0.neg
  have hvarY : Var[Y 0; μ] = Var[X 0; μ] := variance_fun_neg
  have hmeanY : ∫ ω', Y 0 ω' ∂μ = -∫ ω', X 0 ω' ∂μ := integral_neg (X 0)
  filter_upwards [hindY.ae_frequently_sum_range_sub_ge hidentY hLpY hε] with ω hω
  refine hω.mono fun n hn ↦ ?_
  rw [hvarY, hmeanY] at hn
  have hsum : ∑ i ∈ Finset.range n, (Y i ω - -∫ ω', X 0 ω' ∂μ) =
      -∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) := by
    simp only [Y, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum] at hn; linarith

/-- **Hartman–Wintner frequent lower oscillation bound (centered form)**: specialization of
`ae_frequently_sum_range_sub_le_neg` when `∫ ω, X 0 ω ∂μ = 0`. -/
theorem ae_frequently_sum_range_le_neg {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hLp0 : MemLp (X 0) 2 μ) (hmean0 : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, X i ω ≤
        -(1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  simpa only [hmean0, sub_zero] using
    hind.ae_frequently_sum_range_sub_le_neg hident hLp0 hε

/-- **Hartman–Wintner frequent lower oscillation bound under `Var[X 0; μ] ≠ 0`**. -/
theorem ae_frequently_sum_range_sub_le_neg_of_variance_ne_zero {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hvar_ne : Var[X 0; μ] ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ) ≤
        -(1 - ε) * Real.sqrt (2 * Var[X 0; μ] * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  exact hind.ae_frequently_sum_range_sub_le_neg hident
    (memLp_two_of_variance_ne_zero (hident 0).aestronglyMeasurable_fst hvar_ne) hε

end iIndepFun

end HartmanWintnerBounds

end ProbabilityTheory
