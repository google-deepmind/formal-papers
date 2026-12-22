module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Bernoulli-Masked Divergent Series

This module establishes almost-sure divergence criteria for bounded nonnegative real series masked
by `{0, 1}`-valued random indicators `(I_m)_{m ∈ ℕ}`, used to verify Robbins–Monro step-size
summability conditions in asynchronous stochastic approximation and reinforcement learning:

1. **Filtered conditional lower bound**
   (`ProbabilityTheory.ae_not_summable_indicator_mul_of_cond_lower`):
   if `X_m ∈ [0, R_X]` is `ℱ_m`-adapted and `I_m ∈ {0, 1}` is `ℱ_{m+1}`-measurable with
   `𝔼[I_m | ℱ_m] ≥ p > 0` almost surely, then `∑_m I_m X_m = ∞` almost surely on the event
   `{∑_m X_m = ∞}`.
2. **Independent Bernoulli indicators**
   (`ProbabilityTheory.ae_not_summable_indep_bernoulli_mul`):
   if `(X_m)` is a deterministic sequence in `[0, R_X]` and `(I_m)` are mutually independent
   `{0, 1}`-valued random variables with `∑_m ℙ(I_m = 1) X_m = ∞`, then `∑_m I_m X_m = ∞`
   almost surely.

## Main declarations

* `ProbabilityTheory.ae_not_summable_indicator_mul_of_cond_lower`: Robbins–Siegmund divergence of
  filtered Bernoulli-masked nonnegative series under uniform conditional probability lower bounds.
* `ProbabilityTheory.ae_not_summable_indep_bernoulli_mul`: second-moment divergence of
  independently Bernoulli-masked nonnegative series.

## References

* Zhizuo Chen, Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision
  Processes for Reinforcement Learning*, arXiv:2511.17598 (2025) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Finset Set
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Bernoulli-masked divergent series -/

section BernoulliDivergentSeries

private lemma not_summable_ratio_of_tendsto_atTop {A : ℕ → ℝ} (hA0 : 1 ≤ A 0)
    (hmono : Monotone A) (htend : Tendsto A atTop atTop) :
    ¬ Summable (fun k ↦ (A (k + 1) - A k) / A (k + 1)) := by
  intro hsum
  have hlim : Tendsto (fun k ↦ (A (k + 1) - A k) / A (k + 1)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hle2 : ∀ k ≥ N, A (k + 1) ≤ 2 * A k := fun k hk ↦ by
    have hA_pos : 0 < A (k + 1) := lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))
    have hlt := (div_lt_iff₀ hA_pos).mp (hN k hk)
    linarith
  have hsum2 : Summable (fun k ↦ (A (k + N + 1) - A (k + N)) / A (k + N)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ _)))
        (lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))).le)
      (fun k ↦ ?_) (((summable_nat_add_iff N).mpr hsum).mul_left 2)
    have hA_pos : 0 < A (k + N) := lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))
    have hA1_pos : 0 < A (k + N + 1) :=
      lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))
    have h2 : A (k + N + 1) ≤ 2 * A (k + N) := hle2 (k + N) (Nat.le_add_left N k)
    have hdiff : 0 ≤ A (k + N + 1) - A (k + N) := sub_nonneg.mpr (hmono (Nat.le_succ _))
    calc (A (k + N + 1) - A (k + N)) / A (k + N)
        = 2 * ((A (k + N + 1) - A (k + N)) / (2 * A (k + N))) := by field_simp
      _ ≤ 2 * ((A (k + N + 1) - A (k + N)) / A (k + N + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hdiff hA1_pos h2) zero_le_two
  have hlog : ∀ k : ℕ, Real.log (A (k + N)) - Real.log (A N) ≤
      ∑ j ∈ Finset.range k, (A (j + N + 1) - A (j + N)) / A (j + N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hA_pos : 0 < A (k + N) := lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))
      have hA1_pos : 0 < A (k + N + 1) :=
        lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))
      have hlog_step : Real.log (A (k + N + 1)) - Real.log (A (k + N)) ≤
          (A (k + N + 1) - A (k + N)) / A (k + N) := by
        rw [← Real.log_div hA1_pos.ne' hA_pos.ne']
        have hpos : 0 < A (k + N + 1) / A (k + N) := div_pos hA1_pos hA_pos
        calc Real.log (A (k + N + 1) / A (k + N))
            ≤ A (k + N + 1) / A (k + N) - 1 := Real.log_le_sub_one_of_pos hpos
          _ = (A (k + N + 1) - A (k + N)) / A (k + N) := by field_simp
      have hk1 : k + 1 + N = k + N + 1 := by ring
      rw [hk1]
      linarith
  have hbdd_A : ∀ k : ℕ, Real.log (A (k + N)) ≤
      Real.log (A N) + ∑' j, (A (j + N + 1) - A (j + N)) / A (j + N) := fun k ↦ by
    have hsum_le := hsum2.sum_le_tsum (Finset.range k) fun j _ ↦
      div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ _)))
        (lt_of_lt_of_le zero_lt_one (hA0.trans (hmono (Nat.zero_le _)))).le
    linarith [hlog k]
  have htend_log : Tendsto (fun k ↦ Real.log (A (k + N))) atTop atTop :=
    Real.tendsto_log_atTop.comp (htend.comp (tendsto_add_atTop_nat N))
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend_log.eventually
    (eventually_gt_atTop (Real.log (A N) + ∑' j, (A (j + N + 1) - A (j + N)) / A (j + N))))
  exact not_lt_of_ge (hbdd_A k) (hk k le_rfl)

private lemma bernoulli_quotient_isAlmostSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X I phat : ℕ → Ω → ℝ} {R_X p : ℝ} (hRX : 0 ≤ R_X) (hp : 0 < p)
    (hX_meas : StronglyAdapted ℱ X) (hX_bnd : ∀ m ω, 0 ≤ X m ω ∧ X m ω ≤ R_X)
    (hI_meas : ∀ m, StronglyMeasurable[ℱ (m + 1)] (I m))
    (hI_int : ∀ m, Integrable (I m) μ)
    (hI_bin : ∀ m ω, I m ω = 0 ∨ I m ω = 1)
    (hphat_meas : StronglyAdapted ℱ phat)
    (hphat_bnd : ∀ m ω, p ≤ phat m ω ∧ phat m ω ≤ 1)
    (hphat_ae : ∀ m, phat m =ᵐ[μ] μ[I m | ℱ m]) :
    ∃ A M : ℕ → Ω → ℝ,
      (∀ ω, A 0 ω = 1) ∧
      (∀ N ω, 1 ≤ A N ω) ∧
      (∀ ω, Monotone (fun N ↦ A N ω)) ∧
      (∀ N ω, p * X N ω ≤ A (N + 1) ω - A N ω) ∧
      (∀ N ω, M N ω = ∑ m ∈ Finset.range N, I m ω * X m ω - (A N ω - 1)) ∧
      IsAlmostSupermartingale
        (fun N ω ↦ (M N ω / A N ω) ^ 2)
        (fun _ _ ↦ 0)
        (fun N ω ↦ (M N ω / A N ω) ^ 2 * ((A (N + 1) ω - A N ω) / A (N + 1) ω))
        (fun N ω ↦ R_X * ((A N ω)⁻¹ - (A (N + 1) ω)⁻¹)) ℱ μ := by
  let A : ℕ → Ω → ℝ := fun N ω ↦ 1 + ∑ m ∈ Finset.range N, phat m ω * X m ω
  let M : ℕ → Ω → ℝ := fun N ω ↦ ∑ m ∈ Finset.range N, (I m ω - phat m ω) * X m ω
  let V : ℕ → Ω → ℝ := fun N ω ↦ (M N ω / A N ω) ^ 2
  let D : ℕ → Ω → ℝ := fun N ω ↦ V N ω * ((A (N + 1) ω - A N ω) / A (N + 1) ω)
  let ξ : ℕ → Ω → ℝ := fun N ω ↦ R_X * ((A N ω)⁻¹ - (A (N + 1) ω)⁻¹)
  have hconst : ∀ (m : ℕ) (c : ℝ), StronglyMeasurable[ℱ m] (fun _ : Ω ↦ c) :=
    fun _ _ ↦ stronglyMeasurable_const
  refine ⟨A, M, fun ω ↦ by simp [A], ?_, ?_, ?_, ?_, ?_⟩
  · intro N ω
    dsimp [A]
    linarith [Finset.sum_nonneg (s := Finset.range N) fun m _ ↦
      mul_nonneg (hp.le.trans (hphat_bnd m ω).1) (hX_bnd m ω).1]
  · intro ω a b hab
    dsimp [A]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) ?_) 1
    intro m _ _
    exact mul_nonneg (hp.le.trans (hphat_bnd m ω).1) (hX_bnd m ω).1
  · intro N ω
    have hAdiff : A (N + 1) ω - A N ω = phat N ω * X N ω := by
      simp [A, Finset.sum_range_succ]
    rw [hAdiff]
    exact mul_le_mul_of_nonneg_right (hphat_bnd N ω).1 (hX_bnd N ω).1
  · intro N ω
    dsimp [M, A]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hA_meas : StronglyAdapted ℱ A := fun N ↦ by
    have hs : StronglyMeasurable[ℱ N] (∑ m ∈ Finset.range N, phat m * X m) :=
      Finset.stronglyMeasurable_sum _ fun m hm ↦
        ((hphat_meas m).mono (ℱ.mono (Finset.mem_range.mp hm).le)).mul
          ((hX_meas m).mono (ℱ.mono (Finset.mem_range.mp hm).le))
    convert (hconst N 1).add hs using 1
    ext ω; simp [A]
  have hA_succ_meas : ∀ N, StronglyMeasurable[ℱ N] (A (N + 1)) := fun N ↦ by
    have hs : StronglyMeasurable[ℱ N] (∑ m ∈ Finset.range (N + 1), phat m * X m) :=
      Finset.stronglyMeasurable_sum _ fun m hm ↦
        ((hphat_meas m).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))).mul
          ((hX_meas m).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))
    convert (hconst N 1).add hs using 1
    ext ω; simp [A]
  have hA_ge1 : ∀ N ω, 1 ≤ A N ω := fun N ω ↦ by
    dsimp [A]
    linarith [Finset.sum_nonneg (s := Finset.range N) fun m _ ↦
      mul_nonneg (hp.le.trans (hphat_bnd m ω).1) (hX_bnd m ω).1]
  have hA_mono : ∀ ω, Monotone (fun N ↦ A N ω) := fun ω a b hab ↦ by
    dsimp [A]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) ?_) 1
    intro m _ _
    exact mul_nonneg (hp.le.trans (hphat_bnd m ω).1) (hX_bnd m ω).1
  have hM_meas : StronglyAdapted ℱ M := fun N ↦ by
    have hs : StronglyMeasurable[ℱ N] (∑ m ∈ Finset.range N, (I m - phat m) * X m) :=
      Finset.stronglyMeasurable_sum _ fun m hm ↦
        (((hI_meas m).mono (ℱ.mono (Finset.mem_range.mp hm))).sub
          ((hphat_meas m).mono (ℱ.mono (Finset.mem_range.mp hm).le))).mul
          ((hX_meas m).mono (ℱ.mono (Finset.mem_range.mp hm).le))
    convert hs using 1
    ext ω; simp [M]
  have hM_bdd : ∀ N, ∃ C : ℝ, ∀ ω, ‖M N ω‖ ≤ C := fun N ↦ ⟨(N : ℝ) * R_X, fun ω ↦ by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range N, |(I m ω - phat m ω) * X m ω|
        ≤ ∑ _m ∈ Finset.range N, R_X := Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul]
          have h1 : |I m ω - phat m ω| ≤ 1 := by
            rcases hI_bin m ω with h | h <;> rw [abs_le] <;>
              constructor <;> linarith [(hphat_bnd m ω).1, (hphat_bnd m ω).2]
          calc |I m ω - phat m ω| * |X m ω|
              ≤ 1 * R_X :=
                mul_le_mul h1 (by rw [abs_of_nonneg (hX_bnd m ω).1]; exact (hX_bnd m ω).2)
                  (abs_nonneg _) zero_le_one
            _ = R_X := one_mul R_X
      _ = (N : ℝ) * R_X := by simp⟩
  have hM_L2 : ∀ N, MemLp (M N) 2 μ := fun N ↦ by
    obtain ⟨C, hC⟩ := hM_bdd N
    exact MemLp.of_bound ((hM_meas N).mono (ℱ.le N)).aestronglyMeasurable C (ae_of_all _ hC)
  have hV_meas : StronglyAdapted ℱ V := fun N ↦ ((hM_meas N).div (hA_meas N)).pow 2
  have hD_meas : StronglyAdapted ℱ D := fun N ↦
    (hV_meas N).mul (((hA_succ_meas N).sub (hA_meas N)).div (hA_succ_meas N))
  have hξ_meas : StronglyAdapted ℱ ξ := fun N ↦
    (hconst N R_X).mul
      ((hA_meas N).measurable.inv.stronglyMeasurable.sub
        (hA_succ_meas N).measurable.inv.stronglyMeasurable)
  have hV_bdd : ∀ N, ∃ C : ℝ, ∀ ω, ‖V N ω‖ ≤ C := fun N ↦ by
    obtain ⟨C, hC⟩ := hM_bdd N
    exact ⟨max C 0 ^ 2, fun ω ↦ by
      dsimp [V]
      rw [abs_pow]
      have h1 : |M N ω / A N ω| ≤ max C 0 := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hA_ge1 N ω))]
        exact (div_le_self (abs_nonneg _) (hA_ge1 N ω)).trans
          ((by simpa [Real.norm_eq_abs] using hC ω : |M N ω| ≤ C).trans (le_max_left _ _))
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2⟩
  have hV_int : ∀ N, Integrable (V N) μ := fun N ↦ by
    obtain ⟨C, hC⟩ := hV_bdd N
    exact Integrable.of_bound ((hV_meas N).mono (ℱ.le N)).aestronglyMeasurable C (ae_of_all _ hC)
  refine isAlmostSupermartingale_iff.mpr ⟨hV_meas, fun _ ↦ stronglyMeasurable_const, hD_meas,
    hξ_meas, hV_int,
    fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
    fun _ ↦ EventuallyLE.rfl,
    fun N ↦ ae_of_all _ fun ω ↦ mul_nonneg (sq_nonneg _)
      (div_nonneg (sub_nonneg.mpr (hA_mono ω (Nat.le_succ N)))
        (lt_of_lt_of_le zero_lt_one (hA_ge1 (N + 1) ω)).le),
    fun N ↦ ae_of_all _ fun ω ↦ mul_nonneg hRX (sub_nonneg.mpr
      (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hA_ge1 N ω)) (hA_mono ω (Nat.le_succ N)))),
    fun N ↦ ?_⟩
  let dN : Ω → ℝ := fun ω ↦ (I N ω - phat N ω) * X N ω
  have hdN_bdd : ∀ ω, ‖dN ω‖ ≤ R_X := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |I N ω - phat N ω| ≤ 1 := by
      rcases hI_bin N ω with h | h <;> rw [abs_le] <;>
        constructor <;> linarith [(hphat_bnd N ω).1, (hphat_bnd N ω).2]
    calc |I N ω - phat N ω| * |X N ω|
        ≤ 1 * R_X := mul_le_mul h1 (by rw [abs_of_nonneg (hX_bnd N ω).1]; exact (hX_bnd N ω).2)
          (abs_nonneg _) zero_le_one
      _ = R_X := one_mul R_X
  have hdN_meas : StronglyMeasurable[ℱ (N + 1)] dN :=
    (((hI_meas N).sub ((hphat_meas N).mono (ℱ.mono (Nat.le_succ N)))).mul
      ((hX_meas N).mono (ℱ.mono (Nat.le_succ N))))
  have hdN_L2 : MemLp dN 2 μ :=
    MemLp.of_bound (hdN_meas.mono (ℱ.le (N + 1))).aestronglyMeasurable R_X (ae_of_all _ hdN_bdd)
  have hdN_zero : μ[dN | ℱ N] =ᵐ[μ] 0 := by
    have hph_int : Integrable (phat N) μ :=
      Integrable.of_bound ((hphat_meas N).mono (ℱ.le N)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp.le.trans (hphat_bnd N ω).1)]
          exact (hphat_bnd N ω).2)
    have hdN_eq : dN = X N * (I N - phat N) := by
      ext ω; simp only [dN, Pi.mul_apply, Pi.sub_apply]; ring
    have hsub_int : Integrable (I N - phat N) μ := (hI_int N).sub hph_int
    have hpull : μ[X N * (I N - phat N) | ℱ N] =ᵐ[μ] X N * μ[I N - phat N | ℱ N] :=
      condExp_mul_of_stronglyMeasurable_left (hX_meas N)
        ((hdN_L2.integrable one_le_two).congr (ae_of_all _ fun ω ↦ congrFun hdN_eq ω)) hsub_int
    have hcond_sub : μ[I N - phat N | ℱ N] =ᵐ[μ] 0 := by
      have hce_ph := condExp_of_stronglyMeasurable (ℱ.le N) (hphat_meas N) hph_int
      filter_upwards [condExp_sub (hI_int N) hph_int (ℱ N), hphat_ae N] with ω h1 h3
      rw [Pi.zero_apply, h1, Pi.sub_apply, hce_ph, h3, sub_self]
    filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun hdN_eq ω), hpull,
      hcond_sub] with ω h0 hp_eq hz
    rw [Pi.zero_apply, h0, hp_eq, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hdN_var : μ[fun ω ↦ ‖dN ω‖ ^ 2 | ℱ N] ≤ᵐ[μ] fun ω ↦ R_X * (phat N ω * X N ω) := by
    have hI_sq : (fun ω ↦ I N ω ^ 2) = I N := by
      ext ω; rcases hI_bin N ω with h | h <;> simp [h]
    let f3 : Ω → ℝ := fun ω ↦ 2 * phat N ω * I N ω
    let f1 : Ω → ℝ := I N - f3
    let f2 : Ω → ℝ := phat N ^ 2
    have hsq_eq : (fun ω ↦ (I N ω - phat N ω) ^ 2) = f1 + f2 := by
      ext ω
      simp only [f1, f2, f3, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      have hI : I N ω ^ 2 = I N ω := congrFun hI_sq ω
      linear_combination hI
    have hcond_I_sq : μ[fun ω ↦ (I N ω - phat N ω) ^ 2 | ℱ N] =ᵐ[μ]
        fun ω ↦ phat N ω * (1 - phat N ω) := by
      have h2ph_int : Integrable f3 μ :=
        (hI_int N).bdd_mul (c := 2)
          (((hconst N 2).mul (hphat_meas N)).mono (ℱ.le N)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hphat_bnd N ω).1])]
            linarith [(hphat_bnd N ω).2])
      have h1 : Integrable f1 μ := (hI_int N).sub h2ph_int
      have hph_int : Integrable (phat N) μ :=
        Integrable.of_bound ((hphat_meas N).mono (ℱ.le N)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hp.le.trans (hphat_bnd N ω).1)]
            exact (hphat_bnd N ω).2)
      have h2 : Integrable f2 μ :=
        (hph_int.bdd_mul (c := 1) ((hphat_meas N).mono (ℱ.le N)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hp.le.trans (hphat_bnd N ω).1)]
            exact (hphat_bnd N ω).2)).congr (ae_of_all _ fun ω ↦ by
              simp only [f2, Pi.pow_apply]; ring)
      have hf3_eq : f3 = (fun ω ↦ 2 * phat N ω) * I N := rfl
      have hpull : μ[f3 | ℱ N] =ᵐ[μ] (fun ω ↦ 2 * phat N ω) * μ[I N | ℱ N] := by
        rw [hf3_eq]
        exact condExp_mul_of_stronglyMeasurable_left
          ((hconst N 2).mul (hphat_meas N)) h2ph_int (hI_int N)
      have hce_ph2 := condExp_of_stronglyMeasurable (ℱ.le N) ((hphat_meas N).pow 2) h2
      filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun hsq_eq ω),
        condExp_add h1 h2 (ℱ N), condExp_sub (hI_int N) h2ph_int (ℱ N), hpull,
        hphat_ae N] with ω ha hb hc hd hf
      rw [ha, hb, Pi.add_apply, hc, Pi.sub_apply, hd, Pi.mul_apply, hce_ph2, ← hf]
      simp only [Pi.pow_apply]
      ring
    have hdN_sq_int : Integrable (fun ω ↦ dN ω ^ 2) μ := by
      simpa using hdN_L2.integrable_norm_pow (by norm_num)
    have hsub_sq_int : Integrable (fun ω ↦ (I N ω - phat N ω) ^ 2) μ :=
      Integrable.of_bound
        ((((hI_meas N).sub ((hphat_meas N).mono (ℱ.mono (Nat.le_succ N)))).pow 2).mono
          (ℱ.le (N + 1))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          have h1 : |I N ω - phat N ω| ≤ 1 := by
            rcases hI_bin N ω with h | h <;> rw [abs_le] <;>
              constructor <;> linarith [(hphat_bnd N ω).1, (hphat_bnd N ω).2]
          nlinarith [abs_nonneg (I N ω - phat N ω)])
    have hpull_X : μ[(fun ω ↦ X N ω ^ 2) * (fun ω ↦ (I N ω - phat N ω) ^ 2) | ℱ N] =ᵐ[μ]
        (fun ω ↦ X N ω ^ 2) * μ[fun ω' ↦ (I N ω' - phat N ω') ^ 2 | ℱ N] :=
      condExp_mul_of_stronglyMeasurable_left ((hX_meas N).pow 2)
        (hdN_sq_int.congr (ae_of_all _ fun ω ↦ by simp only [dN, Pi.mul_apply]; ring)) hsub_sq_int
    have hdN_sq_eq : (fun ω ↦ ‖dN ω‖ ^ 2) =
        (fun ω ↦ X N ω ^ 2) * (fun ω ↦ (I N ω - phat N ω) ^ 2) := by
      ext ω
      change ‖(I N ω - phat N ω) * X N ω‖ ^ 2 = X N ω ^ 2 * (I N ω - phat N ω) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      ring
    filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun hdN_sq_eq ω),
      hpull_X, hcond_I_sq] with ω h1 h2 h3
    rw [h1, h2, Pi.mul_apply, h3]
    have hph0 : 0 ≤ phat N ω := hp.le.trans (hphat_bnd N ω).1
    have hph1 : 1 - phat N ω ≤ 1 := by linarith
    have hX0 : 0 ≤ X N ω := (hX_bnd N ω).1
    have hXR : X N ω ≤ R_X := (hX_bnd N ω).2
    calc X N ω ^ 2 * (phat N ω * (1 - phat N ω))
        ≤ X N ω ^ 2 * (phat N ω * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hph1 hph0) (sq_nonneg _)
      _ = X N ω * (phat N ω * X N ω) := by ring
      _ ≤ R_X * (phat N ω * X N ω) := mul_le_mul_of_nonneg_right hXR (mul_nonneg hph0 hX0)
  have hM_eq : M (N + 1) = M N + dN := by
    ext ω
    simp only [M, dN, Pi.add_apply, Finset.sum_range_succ]
  have hM_step := condExp_norm_add_sq_ae_le_of_condExp_zero
    (E := ℝ) (hM_meas N) (hM_L2 N) hdN_L2 hdN_zero
    (ae_of_all _ fun ω ↦ congrFun hM_eq ω) hdN_var
  have hV_succ_eq : (fun ω ↦ V (N + 1) ω) =
      (fun ω ↦ (A (N + 1) ω)⁻¹ ^ 2) * (fun ω ↦ M (N + 1) ω ^ 2) := by
    ext ω; simp only [V, Pi.mul_apply]; rw [div_eq_inv_mul, mul_pow, inv_pow, mul_comm]
  have hpull_A : μ[(fun ω ↦ (A (N + 1) ω)⁻¹ ^ 2) * (fun ω ↦ M (N + 1) ω ^ 2) | ℱ N] =ᵐ[μ]
      (fun ω ↦ (A (N + 1) ω)⁻¹ ^ 2) * μ[fun ω' ↦ M (N + 1) ω' ^ 2 | ℱ N] :=
    condExp_mul_of_stronglyMeasurable_left
      ((hA_succ_meas N).measurable.inv.stronglyMeasurable.pow 2)
      ((hV_int (N + 1)).congr (ae_of_all _ fun ω ↦ (congrFun hV_succ_eq ω)))
      (by simpa using (hM_L2 (N + 1)).integrable_norm_pow (by norm_num))
  have hM_sq_congr : μ[fun ω' ↦ M (N + 1) ω' ^ 2 | ℱ N] =ᵐ[μ]
      μ[fun ω' ↦ ‖M (N + 1) ω'‖ ^ 2 | ℱ N] :=
    condExp_congr_ae (ae_of_all _ fun ω' ↦ by
      dsimp only
      rw [Real.norm_eq_abs, sq_abs])
  filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ congrFun hV_succ_eq ω), hpull_A,
    hM_sq_congr, hM_step] with ω h1 h2 hc h3
  rw [h1, h2, Pi.mul_apply]
  have hA0 : 1 ≤ A N ω := hA_ge1 N ω
  have hA_le : A N ω ≤ A (N + 1) ω := hA_mono ω (Nat.le_succ N)
  have hA_pos : 0 < A N ω := lt_of_lt_of_le zero_lt_one hA0
  have hA1_pos : 0 < A (N + 1) ω := lt_of_lt_of_le hA_pos hA_le
  have hM3 : μ[fun ω' ↦ M (N + 1) ω' ^ 2 | ℱ N] ω ≤
      M N ω ^ 2 + R_X * (phat N ω * X N ω) := by
    rw [hc]
    refine h3.trans ?_
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs, le_refl]
  have hAdiff : A (N + 1) ω - A N ω = phat N ω * X N ω := by
    simp [A, Finset.sum_range_succ]
  simp only [add_zero, one_mul]
  calc (A (N + 1) ω)⁻¹ ^ 2 * μ[fun ω' ↦ M (N + 1) ω' ^ 2 | ℱ N] ω
      ≤ (A (N + 1) ω)⁻¹ ^ 2 * (M N ω ^ 2 + R_X * (phat N ω * X N ω)) :=
        mul_le_mul_of_nonneg_left hM3 (by positivity)
    _ = M N ω ^ 2 / A (N + 1) ω ^ 2 + R_X * ((A (N + 1) ω - A N ω) / A (N + 1) ω ^ 2) := by
        rw [hAdiff]; field_simp
    _ ≤ (V N ω - D N ω) + ξ N ω := by
        refine add_le_add ?_ ?_
        · dsimp [V, D]
          have h1' : (M N ω / A N ω) ^ 2 -
              (M N ω / A N ω) ^ 2 * ((A (N + 1) ω - A N ω) / A (N + 1) ω) -
              M N ω ^ 2 / A (N + 1) ω ^ 2 =
              M N ω ^ 2 * (A (N + 1) ω - A N ω) * A N ω /
                (A N ω ^ 2 * A (N + 1) ω ^ 2) := by
            field_simp
            ring
          have h2' : 0 ≤ M N ω ^ 2 * (A (N + 1) ω - A N ω) * A N ω /
              (A N ω ^ 2 * A (N + 1) ω ^ 2) := by
            have : 0 ≤ A (N + 1) ω - A N ω := sub_nonneg.mpr hA_le
            positivity
          linarith
        · dsimp [ξ]
          refine mul_le_mul_of_nonneg_left ?_ hRX
          have h1' : (A N ω)⁻¹ - (A (N + 1) ω)⁻¹ -
              (A (N + 1) ω - A N ω) / A (N + 1) ω ^ 2 =
              (A (N + 1) ω - A N ω) ^ 2 / (A N ω * A (N + 1) ω ^ 2) := by
            field_simp
          have h2' : 0 ≤ (A (N + 1) ω - A N ω) ^ 2 / (A N ω * A (N + 1) ω ^ 2) := by positivity
          linarith

private lemma summable_inv_sub_succ_of_monotone {A : ℕ → ℝ} {R_X : ℝ} (hRX : 0 ≤ R_X)
    (hA0 : A 0 = 1) (hA_ge1 : ∀ N, 1 ≤ A N) (hA_mono : Monotone A) :
    Summable (fun N ↦ R_X * ((A N)⁻¹ - (A (N + 1))⁻¹)) := by
  refine summable_of_sum_range_le
    (fun N ↦ mul_nonneg hRX (sub_nonneg.mpr
      (inv_anti₀ (lt_of_lt_of_le zero_lt_one (hA_ge1 N)) (hA_mono (Nat.le_succ N)))))
    (c := R_X) fun n ↦ ?_
  rw [← Finset.mul_sum]
  have htel : ∑ k ∈ Finset.range n, ((A k)⁻¹ - (A (k + 1))⁻¹) = (A 0)⁻¹ - (A n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [htel, hA0, inv_one]
  have hAn_pos : 0 < A n := lt_of_lt_of_le zero_lt_one (hA_ge1 n)
  have hsub1 : 1 - (A n)⁻¹ ≤ 1 := sub_le_self 1 (inv_nonneg.mpr hAn_pos.le)
  exact (mul_le_mul_of_nonneg_left hsub1 hRX).trans (le_of_eq (mul_one R_X))

private lemma tendsto_quotient_zero_of_almostSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A M V D ξ : ℕ → Ω → ℝ} {R_X : ℝ} (hRX : 0 ≤ R_X)
    (hA0 : ∀ ω, A 0 ω = 1)
    (hA_ge1 : ∀ N ω, 1 ≤ A N ω)
    (hA_mono : ∀ ω, Monotone (fun N ↦ A N ω))
    (hV : ∀ N ω, V N ω = (M N ω / A N ω) ^ 2)
    (hD : ∀ N ω, D N ω = V N ω * ((A (N + 1) ω - A N ω) / A (N + 1) ω))
    (hξ : ∀ N ω, ξ N ω = R_X * ((A N ω)⁻¹ - (A (N + 1) ω)⁻¹))
    (hasm : IsAlmostSupermartingale V 0 D ξ ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N ↦ A N ω) atTop atTop →
      Tendsto (fun N ↦ M N ω / A N ω) atTop (𝓝 0) := by
  have hξ_sum : ∀ ω, Summable (fun N ↦ ξ N ω) := fun ω ↦ by
    have hξ_eq : (fun N ↦ ξ N ω) = fun N ↦ R_X * ((A N ω)⁻¹ - (A (N + 1) ω)⁻¹) :=
      funext fun N ↦ hξ N ω
    rw [hξ_eq]
    exact summable_inv_sub_succ_of_monotone hRX (hA0 ω) (fun N ↦ hA_ge1 N ω) (hA_mono ω)
  filter_upwards [hasm.ae_summable_and_exists_tendsto_on_event] with ω hω hA_tendsto
  obtain ⟨hD_sum, v, hv0, hv_tendsto⟩ := hω summable_zero (hξ_sum ω)
  have hratio_not_sum : ¬ Summable (fun N ↦ (A (N + 1) ω - A N ω) / A (N + 1) ω) :=
    not_summable_ratio_of_tendsto_atTop (A := fun N ↦ A N ω)
      (hA_ge1 0 ω) (hA_mono ω) hA_tendsto
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_ne)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hv_tendsto.eventually (Ioi_mem_nhds (half_lt_self hv_pos)))
    have htail : Summable (fun k ↦ (A (k + N₀ + 1) ω - A (k + N₀) ω) / A (k + N₀ + 1) ω) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ div_nonneg (sub_nonneg.mpr (hA_mono ω (Nat.le_succ (k + N₀))))
          (lt_of_lt_of_le zero_lt_one (hA_ge1 (k + N₀ + 1) ω)).le)
        (fun k ↦ ?_)
        (((summable_nat_add_iff (f := fun n ↦ D n ω) N₀).mpr hD_sum).mul_left (2 / v))
      have hV_ge : v / 2 ≤ V (k + N₀) ω :=
        le_of_lt (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
      have hr_nn : 0 ≤ (A (k + N₀ + 1) ω - A (k + N₀) ω) / A (k + N₀ + 1) ω :=
        div_nonneg (sub_nonneg.mpr (hA_mono ω (Nat.le_succ (k + N₀))))
          (lt_of_lt_of_le zero_lt_one (hA_ge1 (k + N₀ + 1) ω)).le
      have hmul : (v / 2) * ((A (k + N₀ + 1) ω - A (k + N₀) ω) / A (k + N₀ + 1) ω) ≤
          D (k + N₀) ω := by
        rw [hD]
        exact mul_le_mul_of_nonneg_right hV_ge hr_nn
      calc (A (k + N₀ + 1) ω - A (k + N₀) ω) / A (k + N₀ + 1) ω
          = (2 / v) * ((v / 2) * ((A (k + N₀ + 1) ω - A (k + N₀) ω) / A (k + N₀ + 1) ω)) := by
            rw [← mul_assoc, div_mul_div_comm, mul_comm v 2,
              div_self (mul_ne_zero two_ne_zero hv_pos.ne'), one_mul]
        _ ≤ (2 / v) * D (k + N₀) ω :=
            mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_two hv_pos.le)
    exact hratio_not_sum
      ((summable_nat_add_iff (f := fun N ↦ (A (N + 1) ω - A N ω) / A (N + 1) ω) N₀).mp htail)
  subst hv_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at hv_tendsto ⊢
  have hsqrt : Tendsto (fun N ↦ Real.sqrt ‖V N ω‖) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hv_tendsto
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N ↦ ?_
  rw [hV N ω, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq, ← sq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma ae_not_summable_of_quotient_almostSupermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X I A M V D ξ : ℕ → Ω → ℝ} {R_X p : ℝ} (hRX : 0 ≤ R_X) (hp : 0 < p)
    (hX_bnd : ∀ m ω, 0 ≤ X m ω ∧ X m ω ≤ R_X)
    (hA0 : ∀ ω, A 0 ω = 1)
    (hA_ge1 : ∀ N ω, 1 ≤ A N ω)
    (hA_mono : ∀ ω, Monotone (fun N ↦ A N ω))
    (hA_step : ∀ N ω, p * X N ω ≤ A (N + 1) ω - A N ω)
    (hMA : ∀ N ω, M N ω = ∑ m ∈ Finset.range N, I m ω * X m ω - (A N ω - 1))
    (hV : ∀ N ω, V N ω = (M N ω / A N ω) ^ 2)
    (hD : ∀ N ω, D N ω = V N ω * ((A (N + 1) ω - A N ω) / A (N + 1) ω))
    (hξ : ∀ N ω, ξ N ω = R_X * ((A N ω)⁻¹ - (A (N + 1) ω)⁻¹))
    (hasm : IsAlmostSupermartingale V 0 D ξ ℱ μ) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ X m ω) → ¬ Summable (fun m ↦ I m ω * X m ω) := by
  filter_upwards [tendsto_quotient_zero_of_almostSupermartingale hRX hA0 hA_ge1 hA_mono
    hV hD hξ hasm] with ω hquot_zero hX_not_sum
  have hA_not_sum : ¬ Summable (fun m ↦ A (m + 1) ω - A m ω) := by
    intro hsum
    refine hX_not_sum (Summable.of_nonneg_of_le (fun m ↦ (hX_bnd m ω).1) (fun m ↦ ?_)
      (hsum.mul_left p⁻¹))
    calc X m ω = p⁻¹ * (p * X m ω) := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ p⁻¹ * (A (m + 1) ω - A m ω) :=
        mul_le_mul_of_nonneg_left (hA_step m ω) (inv_nonneg.mpr hp.le)
  have hA_tendsto : Tendsto (fun N ↦ A N ω) atTop atTop := by
    have h1 : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (A (m + 1) ω - A m ω)) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun m ↦ sub_nonneg.mpr (hA_mono ω (Nat.le_succ m)))).mp hA_not_sum
    have htel : ∀ N, ∑ m ∈ Finset.range N, (A (m + 1) ω - A m ω) = A N ω - 1 := by
      intro N
      induction N with
      | zero => simp [hA0 ω]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have h2 : Tendsto (fun N ↦ (A N ω - 1) + 1) atTop atTop :=
      (h1.congr htel).atTop_add tendsto_const_nhds
    exact h2.congr fun N ↦ sub_add_cancel _ _
  have hMA_zero := hquot_zero hA_tendsto
  have hsum_eq : ∀ N, ∑ m ∈ Finset.range N, I m ω * X m ω =
      A N ω * (1 - (A N ω)⁻¹ + M N ω / A N ω) := fun N ↦ by
    have hA_ne : A N ω ≠ 0 := (lt_of_lt_of_le zero_lt_one (hA_ge1 N ω)).ne'
    rw [hMA N ω, mul_add, mul_sub, mul_one, mul_inv_cancel₀ hA_ne, mul_div_cancel₀ _ hA_ne]
    ring
  have hquot : Tendsto (fun N ↦ 1 - (A N ω)⁻¹ + M N ω / A N ω) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N ↦ (A N ω)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hA_tendsto
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).add hMA_zero
    rwa [sub_zero, add_zero] at h1
  intro hIX_sum
  have hIX_lim := hIX_sum.hasSum.tendsto_sum_nat
  have hhalf : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ 1 - (A N ω)⁻¹ + M N ω / A N ω :=
    hquot.eventually (Ici_mem_nhds (by norm_num))
  have hA_half : Tendsto (fun N ↦ (1 / 2 : ℝ) * A N ω) atTop atTop :=
    hA_tendsto.const_mul_atTop (by norm_num)
  have hIX_top : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, I m ω * X m ω) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hA_half
    filter_upwards [hhalf] with N hN
    rw [hsum_eq N, mul_comm (A N ω)]
    exact mul_le_mul_of_nonneg_right hN (lt_of_lt_of_le zero_lt_one (hA_ge1 N ω)).le
  exact not_tendsto_nhds_of_tendsto_atTop hIX_top _ hIX_lim

/-- **Filtered Bernoulli-masked divergent series**: if `X_m ∈ [0, R_X]` is `ℱ_m`-adapted,
`I_m ∈ {0, 1}` is `ℱ_{m+1}`-measurable with `𝔼[I_m | ℱ_m] ≥ p > 0` almost surely, then on the
event `{∑_m X_m = ∞}`, the masked series `∑_m I_m X_m` diverges almost surely. -/
theorem ae_not_summable_indicator_mul_of_cond_lower
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X I : ℕ → Ω → ℝ} {R_X p : ℝ} (hRX : 0 ≤ R_X) (hp : 0 < p)
    (hX_meas : StronglyAdapted ℱ X) (hX_bnd : ∀ m ω, 0 ≤ X m ω ∧ X m ω ≤ R_X)
    (hI_meas : ∀ m, StronglyMeasurable[ℱ (m + 1)] (I m))
    (hI_bin : ∀ m ω, I m ω = 0 ∨ I m ω = 1)
    (hI_cond : ∀ m, (fun _ ↦ p) ≤ᵐ[μ] μ[I m | ℱ m]) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ X m ω) → ¬ Summable (fun m ↦ I m ω * X m ω) := by
  by_cases hμ0 : μ = 0
  · rw [ae_iff, hμ0]; simp
  have hp_le1 : p ≤ 1 := by
    by_contra hp1
    push Not at hp1
    have hI_le1 : I 0 ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := ae_of_all _ fun ω ↦ by
      rcases hI_bin 0 ω with h | h <;> linarith
    have hcond_le : μ[I 0 | ℱ 0] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hc := condExp_const (μ := μ) (ℱ.le 0) (1 : ℝ)
      exact (condExp_mono
        (Integrable.of_bound ((hI_meas 0).mono (ℱ.le 1)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by rcases hI_bin 0 ω with h | h <;> simp [h]))
        (integrable_const 1) hI_le1).trans (le_of_eq hc).eventuallyLE
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hI_cond 0, hcond_le] with ω h1 h2
      linarith
    exact absurd (Measure.measure_univ_eq_zero.mp (by simpa using hfalse)) hμ0
  have hce_meas : ∀ m, StronglyMeasurable[ℱ m] (μ[I m | ℱ m]) := fun m ↦
    stronglyMeasurable_condExp
  have hconst : ∀ (m : ℕ) (c : ℝ), StronglyMeasurable[ℱ m] (fun _ : Ω ↦ c) :=
    fun _ _ ↦ stronglyMeasurable_const
  let phat : ℕ → Ω → ℝ := fun m ω ↦ min 1 (max p (μ[I m | ℱ m] ω))
  have hphat_meas : StronglyAdapted ℱ phat := fun m ↦
    @StronglyMeasurable.inf _ _ _ _ (ℱ m) _ _ _ (hconst m 1)
      (@StronglyMeasurable.sup _ _ _ _ (ℱ m) _ _ _ (hconst m p) (hce_meas m))
  have hphat_bnd : ∀ m ω, p ≤ phat m ω ∧ phat m ω ≤ 1 := fun m ω ↦
    ⟨le_min hp_le1 (le_max_left _ _), min_le_left _ _⟩
  have hI_int : ∀ m, Integrable (I m) μ := fun m ↦
    Integrable.of_bound ((hI_meas m).mono (ℱ.le (m + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rcases hI_bin m ω with h | h <;> simp [h])
  have hphat_ae : ∀ m, phat m =ᵐ[μ] μ[I m | ℱ m] := fun m ↦ by
    have hle1 : μ[I m | ℱ m] ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      have hc := condExp_const (μ := μ) (ℱ.le m) (1 : ℝ)
      exact (condExp_mono (hI_int m) (integrable_const 1)
        (ae_of_all _ fun ω ↦ by rcases hI_bin m ω with h | h <;> linarith)).trans
          (le_of_eq hc).eventuallyLE
    filter_upwards [hI_cond m, hle1] with ω hlo hhi
    dsimp [phat]
    rw [max_eq_right hlo, min_eq_right hhi]
  obtain ⟨A, M, hA0, hA_ge1, hA_mono, hA_step, hMA, hasm⟩ :=
    bernoulli_quotient_isAlmostSupermartingale hRX hp hX_meas hX_bnd hI_meas hI_int hI_bin
      hphat_meas hphat_bnd hphat_ae
  exact ae_not_summable_of_quotient_almostSupermartingale hRX hp hX_bnd
    hA0 hA_ge1 hA_mono hA_step hMA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hasm

/-- **Independent Bernoulli-masked divergent series**: if `X_m ∈ [0, R_X]` is a deterministic
nonnegative sequence and `I_m : Ω → ℝ` are independent `{0, 1}`-valued random variables such
that `∑_m ℙ(I_m = 1) X_m = ∞`, then `∑_m I_m X_m = ∞` almost surely. -/
theorem ae_not_summable_indep_bernoulli_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℝ} {I : ℕ → Ω → ℝ} {R_X : ℝ}
    (hX_bnd : ∀ m, 0 ≤ X m ∧ X m ≤ R_X)
    (hI_meas : ∀ m, Measurable (I m))
    (hI_bin : ∀ m ω, I m ω = 0 ∨ I m ω = 1)
    (hI_indep : iIndepFun I μ)
    (hdiv : ¬ Summable (fun m ↦ μ.real {ω | I m ω = 1} * X m)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun m ↦ I m ω * X m) := by
  let p : ℕ → ℝ := fun m ↦ μ.real {ω | I m ω = 1}
  have hp_bnd : ∀ m, 0 ≤ p m ∧ p m ≤ 1 := fun m ↦
    ⟨measureReal_nonneg, by
      rw [← probReal_univ (μ := μ)]
      exact measureReal_mono (Set.subset_univ _)⟩
  have hI_int : ∀ m, Integrable (I m) μ := fun m ↦
    Integrable.of_bound (hI_meas m).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rcases hI_bin m ω with h | h <;> simp [h])
  have hI_mean : ∀ m, ∫ ω, I m ω ∂μ = p m := fun m ↦ by
    have hset : MeasurableSet {ω | I m ω = 1} := (hI_meas m) (measurableSet_singleton 1)
    have heq : I m = {ω | I m ω = 1}.indicator 1 := by
      ext ω
      rw [Set.indicator_apply]
      rcases hI_bin m ω with h | h <;> simp [h]
    rw [heq, integral_indicator_one hset]
  let Y : ℕ → Ω → ℝ := fun m ω ↦ (I m ω - p m) * X m
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦
    ((hI_meas m).sub measurable_const).mul measurable_const
  have hY_bdd : ∀ m ω, |Y m ω| ≤ R_X := fun m ω ↦ by
    dsimp [Y]
    rw [abs_mul]
    have h1 : |I m ω - p m| ≤ 1 := by
      rcases hI_bin m ω with h | h <;> rw [abs_le] <;>
        constructor <;> linarith [(hp_bnd m).1, (hp_bnd m).2]
    calc |I m ω - p m| * |X m|
        ≤ 1 * R_X := mul_le_mul h1 (by rw [abs_of_nonneg (hX_bnd m).1]; exact (hX_bnd m).2)
          (abs_nonneg _) zero_le_one
      _ = R_X := one_mul R_X
  have hY_int : ∀ m, Integrable (Y m) μ := fun m ↦
    Integrable.of_bound (hY_meas m).aestronglyMeasurable R_X (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hY_bdd m ω)
  have hY_L2 : ∀ m, MemLp (Y m) 2 μ := fun m ↦
    MemLp.of_bound (hY_meas m).aestronglyMeasurable R_X (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hY_bdd m ω)
  have hY_mean : ∀ m, ∫ ω, Y m ω ∂μ = 0 := fun m ↦ by
    dsimp [Y]
    rw [integral_mul_const, integral_sub (hI_int m) (integrable_const (p m)), hI_mean m]
    simp [probReal_univ]
  have hY_indep : iIndepFun Y μ :=
    hI_indep.comp (fun m x ↦ (x - p m) * X m) fun m ↦
      ((measurable_id.sub measurable_const).mul measurable_const)
  have hY_var : ∀ m, ∫ ω, Y m ω ^ 2 ∂μ ≤ R_X * (p m * X m) := fun m ↦ by
    have hsq_eq : (fun ω ↦ Y m ω ^ 2) =
        fun ω ↦ X m ^ 2 * ((1 - 2 * p m) * I m ω + p m ^ 2) := by
      ext ω
      dsimp [Y]
      rcases hI_bin m ω with h | h <;> simp [h] <;> ring
    rw [hsq_eq, integral_const_mul,
      integral_add ((hI_int m).const_mul _) (integrable_const (p m ^ 2)),
      integral_const_mul, hI_mean m, integral_const (p m ^ 2), smul_eq_mul, probReal_univ, one_mul]
    have h1 : (1 - 2 * p m) * p m + p m ^ 2 = p m * (1 - p m) := by ring
    rw [h1]
    have hp0 : 0 ≤ p m := (hp_bnd m).1
    have hp1 : 1 - p m ≤ 1 := by linarith
    have hX0 : 0 ≤ X m := (hX_bnd m).1
    have hXR : X m ≤ R_X := (hX_bnd m).2
    calc X m ^ 2 * (p m * (1 - p m))
        ≤ X m ^ 2 * (p m * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hp1 hp0) (sq_nonneg _)
      _ = X m * (p m * X m) := by ring
      _ ≤ R_X * (p m * X m) := mul_le_mul_of_nonneg_right hXR (mul_nonneg hp0 hX0)
  have hvar_sum : ∀ N : ℕ, ∫ ω, (∑ m ∈ Finset.range N, Y m ω) ^ 2 ∂μ ≤
      R_X * ∑ m ∈ Finset.range N, p m * X m := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range N, Y m ω
      have hS_meas : Measurable S := Finset.measurable_sum _ fun m _ ↦ hY_meas m
      have hS_bdd : ∀ ω, |S ω| ≤ (N : ℝ) * R_X := fun ω ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun m _ ↦ hY_bdd m ω).trans (by simp))
      have hS_L2 : MemLp S 2 μ :=
        MemLp.of_bound hS_meas.aestronglyMeasurable ((N : ℝ) * R_X) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hS_bdd ω)
      have hS_int : Integrable S μ := hS_L2.integrable one_le_two
      have hS_mean : ∫ ω, S ω ∂μ = 0 := by
        dsimp [S]
        rw [integral_finsetSum _ fun m _ ↦ hY_int m]
        simp [hY_mean]
      have hSY_indep : IndepFun S (Y N) μ := by
        have hS_eq : S = ∑ m ∈ Finset.range N, Y m := by ext ω; simp [S]
        rw [hS_eq]
        exact hY_indep.indepFun_sum_range_succ hY_meas N
      have hprod_int : Integrable (fun ω ↦ S ω * Y N ω) μ :=
        memLp_one_iff_integrable.mp (hS_L2.mul (hY_L2 N))
      have hcross : ∫ ω, S ω * Y N ω ∂μ = 0 := by
        rw [hSY_indep.integral_fun_mul_eq_mul_integral hS_int.aestronglyMeasurable
          (hY_int N).aestronglyMeasurable, hS_mean, zero_mul]
      have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ :=
        (hS_L2.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun ω ↦ by simp)
      have hYN2_int : Integrable (fun ω ↦ Y N ω ^ 2) μ :=
        (hY_L2 N).integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun ω ↦ by simp)
      have h12_int : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * Y N ω)) μ :=
        hS2_int.add (hprod_int.const_mul 2)
      have hsq_exp : (fun ω ↦ (∑ m ∈ Finset.range (N + 1), Y m ω) ^ 2) =
          fun ω ↦ (S ω ^ 2 + 2 * (S ω * Y N ω)) + Y N ω ^ 2 := by
        ext ω
        have : ∑ m ∈ Finset.range (N + 1), Y m ω = S ω + Y N ω := Finset.sum_range_succ _ _
        rw [this]; ring
      rw [hsq_exp, integral_add h12_int hYN2_int,
        integral_add hS2_int (hprod_int.const_mul 2),
        integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_range_succ, mul_add]
      exact add_le_add ih (hY_var N)
  let μ_seq : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, p m * X m
  have hμ_tendsto : Tendsto μ_seq atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun m ↦ mul_nonneg (hp_bnd m).1 (hX_bnd m).1)).mp hdiv
  have hnull_M : ∀ M : ℕ, μ (⋂ N : ℕ, {ω | ∑ m ∈ Finset.range N, I m ω * X m ≤ (M : ℝ)}) = 0 := by
    intro M
    let E_M : Set Ω := ⋂ N : ℕ, {ω | ∑ m ∈ Finset.range N, I m ω * X m ≤ (M : ℝ)}
    have hE_M_meas : MeasurableSet E_M :=
      MeasurableSet.iInter fun N ↦
        (Finset.measurable_sum _ fun m _ ↦ (hI_meas m).mul measurable_const) measurableSet_Iic
    have hle_eps : ∀ ε > 0, μ.real E_M ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ_tendsto.eventually
        (eventually_ge_atTop (max (2 * (M : ℝ) + 2) (4 * R_X / ε + 1))))
      have hN1 : 2 * (M : ℝ) + 2 ≤ μ_seq N := (le_max_left _ _).trans (hN N le_rfl)
      have hN2 : 4 * R_X / ε + 1 ≤ μ_seq N := (le_max_right _ _).trans (hN N le_rfl)
      have hμ_pos : 0 < μ_seq N := lt_of_lt_of_le (by positivity) hN1
      let A_N : Set Ω := {ω | ∑ m ∈ Finset.range N, I m ω * X m ≤ μ_seq N / 2}
      have hA_N_meas : MeasurableSet A_N :=
        (Finset.measurable_sum _ fun m _ ↦ (hI_meas m).mul measurable_const) measurableSet_Iic
      have hsub : E_M ⊆ A_N := by
        intro ω hω
        have hpart := Set.mem_iInter.mp hω N
        dsimp at hpart
        change ∑ m ∈ Finset.range N, I m ω * X m ≤ μ_seq N / 2
        linarith
      have hcheb : (μ_seq N / 2) ^ 2 * μ.real A_N ≤ R_X * μ_seq N := by
        have hint_le : ∫ ω, A_N.indicator (fun _ ↦ (μ_seq N / 2) ^ 2) ω ∂μ ≤
            ∫ ω, (∑ m ∈ Finset.range N, Y m ω) ^ 2 ∂μ := by
          refine integral_mono ((integrable_const _).indicator hA_N_meas) ?_ fun ω ↦ ?_
          · have hS_L2 : MemLp (fun ω ↦ ∑ m ∈ Finset.range N, Y m ω) 2 μ :=
              MemLp.of_bound (Finset.measurable_sum _ fun m _ ↦ hY_meas m).aestronglyMeasurable
                ((N : ℝ) * R_X) (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_eq_abs]
                  exact (Finset.abs_sum_le_sum_abs _ _).trans
                    ((Finset.sum_le_sum fun m _ ↦ hY_bdd m ω).trans (by simp)))
            exact hS_L2.integrable_norm_pow (by norm_num) |>.congr (ae_of_all _ fun ω ↦ by simp)
          · rw [Set.indicator_apply]
            split_ifs with hωA
            · have hdiff : ∑ m ∈ Finset.range N, Y m ω =
                  (∑ m ∈ Finset.range N, I m ω * X m) - μ_seq N := by
                dsimp [Y, μ_seq]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                ring
              rw [hdiff]
              have hle : ∑ m ∈ Finset.range N, I m ω * X m ≤ μ_seq N / 2 := hωA
              nlinarith
            · exact sq_nonneg _
        rw [integral_indicator_const _ hA_N_meas, smul_eq_mul, mul_comm] at hint_le
        exact hint_le.trans (hvar_sum N)
      have hμA_le : μ.real A_N ≤ 4 * R_X / μ_seq N := by
        have hpos2 : 0 < (μ_seq N / 2) ^ 2 := by positivity
        rw [le_div_iff₀ hμ_pos]
        nlinarith
      have h4R : 4 * R_X / μ_seq N ≤ ε := by
        rw [div_le_iff₀ hμ_pos]
        have : 4 * R_X / ε ≤ μ_seq N := by linarith
        have := (div_le_iff₀ hε).mp this
        linarith
      exact (measureReal_mono hsub).trans (hμA_le.trans h4R)
    have hreal0 : μ.real E_M = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle_eps ε hε)
        measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top μ E_M)
  have hunion : {ω | Summable (fun m ↦ I m ω * X m)} ⊆
      ⋃ M : ℕ, ⋂ N : ℕ, {ω | ∑ m ∈ Finset.range N, I m ω * X m ≤ (M : ℝ)} := by
    intro ω hsum
    obtain ⟨M, hM⟩ := exists_nat_ge (∑' m, I m ω * X m)
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun N ↦ ?_⟩
    exact (hsum.sum_le_tsum (Finset.range N) fun m _ ↦
      mul_nonneg (by rcases hI_bin m ω with h | h <;> linarith) (hX_bnd m).1).trans hM
  rw [ae_iff]
  push Not
  exact measure_mono_null hunion (measure_iUnion_null hnull_M)

end BernoulliDivergentSeries

end ProbabilityTheory
