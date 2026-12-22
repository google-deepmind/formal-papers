module

public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
public import PaperLib.Probability.Martingale.AdaptiveStrongLaw
public import TauCeti.Probability.BrownianMotion.Martingale

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.LpLimit

/-!
# Strong Law of Large Numbers for Continuous `L²` Martingales, Local Martingales, and Itô Integrals

This module develops continuous-time strong laws of large numbers for sample-path continuous
`L²`-bounded martingales, local martingales, Brownian Itô integrals, and Brownian motion on
finite measure spaces:

1. **Continuous `L²`-bounded martingale strong law**
   (`MeasureTheory.Martingale.ae_tendsto_div_id_zero`,
   `MeasureTheory.Martingale.ae_tendsto_div_id_zero_of_limsup`): if `M : ℝ≥0 → Ω → ℝ` is an
   almost surely continuous martingale with `M 0 =ᵐ[P] 0`, `M t ∈ L²(P)` for every `t`, and
   `∫ ω, (M n ω) ^ 2 ∂P ≤ C * n` for all `n : ℕ` (or `limsup_{n → ∞} ∫ (M n)^2 / n < ⊤`), then
   `M t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. The proof combines the discrete-time
   `L²` martingale series convergence and Kronecker's lemma along integer times with Doob's
   continuous-time `L²` maximal inequality (`MeasureTheory.Martingale.integral_sq_sSup_abs_Icc_le`)
   and Abel summation across unit intervals `[n, n + 1]`.
2. **Continuous local martingale extension**
   (`ProbabilityTheory.martingale_of_locally_martingale_of_bdd_integral_sq`,
   `ProbabilityTheory.ae_tendsto_div_id_zero_of_locally_martingale`): if `M` is strongly adapted
   with `M 0 =ᵐ[P] 0` and locally a martingale (`Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P`) whose
   localized processes `stoppedProcess M (hloc.localSeq k)` satisfy uniform linear second-moment
   growth `∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t`, then `M` is a true `L²`
   martingale and, when sample-path continuous, satisfies `M t ω / (t : ℝ) → 0` almost
   everywhere.
3. **Brownian and Itô integral strong laws**
   (`ProbabilityTheory.ae_tendsto_itoIntegral_div_id_zero_of_integral_sq_le`,
   `ProbabilityTheory.ae_tendsto_itoIntegral_div_id_zero_of_bdd`,
   `ProbabilityTheory.ae_tendsto_localItoIntegral_div_id_zero_of_bdd`,
   `ProbabilityTheory.ae_tendsto_brownian_div_id_zero`): strong laws of large numbers for the
   Brownian Itô integral `hW.itoIntegral H`, local Itô integral `hW.localItoIntegral H` under
   uniformly bounded or `L²`-linearly growing predictable integrands `H`, and sample-path
   continuous Brownian motion `W`.
4. **Non-vacuity and sharpness witnesses** on nontrivial Wiener space
   (`ProbabilityTheory.exists_continuousMartingale_tendsto_div_id_zero`,
   `ProbabilityTheory.exists_continuousMartingale_div_id_not_tendsto_zero`).

## Main declarations

* `MeasureTheory.Martingale.ae_tendsto_div_id_zero`,
  `MeasureTheory.Martingale.ae_tendsto_div_id_zero_of_limsup`: continuous-time strong laws of large
  numbers for `L²`-bounded martingales.
* `ProbabilityTheory.martingale_of_locally_martingale_of_bdd_integral_sq`,
  `ProbabilityTheory.ae_tendsto_div_id_zero_of_locally_martingale`: `L²` martingale lift and
  strong law of large numbers for continuous local martingales.
* `ProbabilityTheory.ae_tendsto_itoIntegral_div_id_zero_of_integral_sq_le`,
  `ProbabilityTheory.ae_tendsto_itoIntegral_div_id_zero_of_bdd`,
  `ProbabilityTheory.ae_tendsto_localItoIntegral_div_id_zero_of_bdd`,
  `ProbabilityTheory.ae_tendsto_brownian_div_id_zero`: strong laws of large numbers for Brownian
  Itô integrals and Brownian motion.
* `ProbabilityTheory.exists_continuousMartingale_tendsto_div_id_zero`,
  `ProbabilityTheory.exists_continuousMartingale_div_id_not_tendsto_zero`: non-vacuity and
  second-moment growth sharpness witnesses on nontrivial Wiener space.

## References

* Andras Balogh, Tamer Oraby, *Stochastic games of parental vaccination decision making and
  bounded rationality*, arXiv:2411.05369 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

section Helpers

private lemma abel_sum_Icc_one_diff_sq (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (a k - a (k - 1)) / (k : ℝ) ^ 2) =
      (if N = 0 then 0 else a N / (N : ℝ) ^ 2) - (if N = 0 then 0 else a 0) +
        ∑ k ∈ Finset.Icc 1 (N - 1),
          a k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, hm, Nat.add_sub_cancel]
      conv_rhs => rw [hm_eq, Finset.sum_Icc_succ_top (by omega)]
      rw [← hm_eq]
      push_cast
      ring

private lemma abel_sum_Icc_one_diff_rshift (v : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ) ^ 2) * (v (k + 1) - v k)) =
      (if N = 0 then 0 else v (N + 1) / (N : ℝ) ^ 2) - (if N = 0 then 0 else v 1) +
        ∑ k ∈ Finset.Icc 2 N,
          v k * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, hm]
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring

private lemma inv_sq_sub_succ_le (k : ℕ) (hk : 1 ≤ k) :
    1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 3 / (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  rw [div_sub_div _ _ (sq_pos_of_pos hk_pos).ne' (sq_pos_of_pos hk1_pos).ne',
    div_le_div_iff₀ (mul_pos (sq_pos_of_pos hk_pos) (sq_pos_of_pos hk1_pos)) (pow_pos hk_pos 3)]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [sq_nonneg ((k : ℝ) - 1), sq_pos_of_pos hk_pos]

private lemma inv_pred_sq_sub_sq_le (k : ℕ) (hk : 2 ≤ k) :
    1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2 ≤ 8 / (k : ℝ) ^ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ k)
  rw [hkm1]
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [div_sub_div _ _ (sq_pos_of_pos hkm1_pos).ne' (sq_pos_of_pos hk_pos).ne',
    div_le_div_iff₀ (mul_pos (sq_pos_of_pos hkm1_pos) (sq_pos_of_pos hk_pos)) (pow_pos hk_pos 3)]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith [sq_nonneg ((k : ℝ) - 2), sq_pos_of_pos hk_pos]

private lemma sum_Icc_one_eq_sum_range_add_one {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma uniformIntegrable_one_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hL2 : ∀ n, MemLp (f n) 2 P) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ B) :
    UniformIntegrable f 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n ↦ (hL2 n).aestronglyMeasurable)
    fun ε hε ↦ ?_
  obtain ⟨r, -, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_lt.1
  let C0 : ℝ := max (B / r + 1) 1
  have hC0_pos : 0 < C0 := by positivity
  refine ⟨C0.toNNReal, fun n ↦ ?_⟩
  have hC_coe : ((C0.toNNReal : ℝ≥0) : ℝ) = C0 := Real.coe_toNNReal C0 hC0_pos.le
  have hle_pt : ∀ ω, ‖{x : Ω | C0.toNNReal ≤ ‖f n x‖₊}.indicator (f n) ω‖ ≤
      (f n ω) ^ 2 / C0 := fun ω ↦ by
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs with hmem
    · have hge : C0 ≤ |f n ω| := by
        have h1 : (C0.toNNReal : ℝ) ≤ (‖f n ω‖₊ : ℝ) := NNReal.coe_le_coe.mpr hmem
        simpa only [hC_coe, coe_nnNorm, Real.norm_eq_abs] using h1
      rw [le_div_iff₀ hC0_pos]
      have habs_nn : 0 ≤ |f n ω| := abs_nonneg _
      nlinarith [sq_abs (f n ω)]
    · rw [abs_zero]
      exact div_nonneg (sq_nonneg _) hC0_pos.le
  have haesm_ind : AEStronglyMeasurable
      ({x : Ω | C0.toNNReal ≤ ‖f n x‖₊}.indicator (f n)) P :=
    (hL2 n).aestronglyMeasurable.indicator₀
      (nullMeasurableSet_le aemeasurable_const (hL2 n).aestronglyMeasurable.nnNorm.aemeasurable)
  have hlint_le : eLpNorm ({x : Ω | C0.toNNReal ≤ ‖f n x‖₊}.indicator (f n)) 1 P ≤
      ENNReal.ofReal (B / C0) := by
    rw [eLpNorm_one_eq_lintegral_eNorm haesm_ind]
    have h1 : (∫⁻ ω, ‖{x : Ω | C0.toNNReal ≤ ‖f n x‖₊}.indicator (f n) ω‖ₑ ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal ((f n ω) ^ 2 / C0) ∂P :=
      lintegral_mono fun ω ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hle_pt ω)
    have hint_rhs : Integrable (fun ω ↦ (f n ω) ^ 2 / C0) P := (hL2 n).integrable_sq.div_const C0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ by positivity),
      integral_div] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hB n) hC0_pos.le))
  have hBC0 : B / C0 ≤ r := by
    rw [div_le_iff₀ hC0_pos]
    have hC0_ge : B / r + 1 ≤ C0 := le_max_left _ _
    have hmul : B + r ≤ C0 * r := by
      have := mul_le_mul_of_nonneg_right hC0_ge hr_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hr_pos.ne', one_mul] at this
    linarith [mul_comm C0 r]
  exact hlint_le.trans ((ENNReal.ofReal_le_ofReal hBC0).trans hr_lt.2.le)

private lemma memLp_two_and_integral_sq_le_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hL2 : ∀ n, MemLp (f n) 2 P) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    MemLp g 2 P ∧ ∫ ω, (g ω) ^ 2 ∂P ≤ B := by
  have hg_aem : AEStronglyMeasurable g P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hL2 n).aestronglyMeasurable) hlim
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal B := by
    have hae_lim : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ENNReal.ofReal (f n ω ^ 2)) atTop (𝓝 (ENNReal.ofReal (g ω ^ 2))) :=
      hlim.mono fun ω hω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hω.pow 2)
    have hliminf_eq : (fun ω ↦ ENNReal.ofReal (g ω ^ 2)) =ᵐ[P]
        fun ω ↦ Filter.liminf (fun n ↦ ENNReal.ofReal (f n ω ^ 2)) atTop :=
      hae_lim.mono fun _ hω ↦ hω.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_eq]
    refine (lintegral_liminf_le' fun n ↦
      ((hL2 n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal).trans ?_
    refine Filter.liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
    rw [← ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hint_sq : Integrable (fun ω ↦ g ω ^ 2) P :=
    ⟨hg_aem.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hg_aem).mpr hint_sq, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]

end Helpers

/-! ### Continuous `L²`-Bounded Martingale Strong Law of Large Numbers -/

namespace MeasureTheory.Martingale

section ContinuousMartingaleSLLN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

private lemma integral_sq_sub_eq_sub_integral_sq (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) (hs : MemLp (M s) 2 P) (ht : MemLp (M t) 2 P) :
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P = ∫ ω, (M t ω) ^ 2 ∂P - ∫ ω, (M s ω) ^ 2 ∂P := by
  have hdiff : MemLp (M t - M s) 2 P := ht.sub hs
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s)
    (hM.stronglyAdapted s) (hs.integrable_mul hdiff) (hdiff.integrable one_le_two)
  have hself := condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s)
    (hs.integrable one_le_two)
  have hcond_sub : P[M t - M s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (ht.integrable one_le_two) (hs.integrable one_le_two) (ℱ s),
      hM.condExp_ae_eq hst] with ω hsub hmt
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    rw [hsub, hmt, hself, sub_self]
  have hcross : ∫ ω, M s ω * (M t ω - M s ω) ∂P = 0 := by
    change ∫ ω, (M s * (M t - M s)) ω ∂P = 0
    rw [← integral_condExp (ℱ.le s), integral_congr_ae hpull]
    have h0 : (fun ω ↦ (M s * P[M t - M s | ℱ s]) ω) =ᵐ[P] 0 := by
      filter_upwards [hcond_sub] with ω hω
      simp [Pi.mul_apply, hω]
    rw [integral_congr_ae h0]
    simp only [Pi.zero_apply, integral_zero]
  have hid : (fun ω ↦ (M t ω) ^ 2) =
      fun ω ↦ ((M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω))) + (M s ω) ^ 2 := by
    ext ω
    ring
  have h1 : Integrable (fun ω ↦ (M t ω - M s ω) ^ 2) P := hdiff.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (M s ω * (M t ω - M s ω))) P :=
    (hs.integrable_mul hdiff).const_mul 2
  have h3 : Integrable (fun ω ↦ (M s ω) ^ 2) P := hs.integrable_sq
  have hint_add : ∫ ω, ((M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω))) + (M s ω) ^ 2 ∂P =
      (∫ ω, (M t ω - M s ω) ^ 2 ∂P + 2 * ∫ ω, M s ω * (M t ω - M s ω) ∂P) +
        ∫ ω, (M s ω) ^ 2 ∂P := by
    calc
      ∫ ω, ((M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω))) + (M s ω) ^ 2 ∂P
          = ∫ ω, ((M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω))) ∂P +
              ∫ ω, (M s ω) ^ 2 ∂P := integral_add (h1.add h2) h3
      _ = (∫ ω, (M t ω - M s ω) ^ 2 ∂P + ∫ ω, 2 * (M s ω * (M t ω - M s ω)) ∂P) +
            ∫ ω, (M s ω) ^ 2 ∂P := by rw [integral_add h1 h2]
      _ = (∫ ω, (M t ω - M s ω) ^ 2 ∂P + 2 * ∫ ω, M s ω * (M t ω - M s ω) ∂P) +
            ∫ ω, (M s ω) ^ 2 ∂P := by rw [integral_const_mul]
  rw [hid, hint_add, hcross, mul_zero, add_zero, add_sub_cancel_right]

private lemma ae_tendsto_nat_div_id_zero (hM : Martingale M ℱ P)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P)
    {C : ℝ} (hC_nn : 0 ≤ C) (hgrowth : ∀ n : ℕ, ∫ ω, (M n ω) ^ 2 ∂P ≤ C * n) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M (n : ℝ≥0) ω / (n : ℝ)) atTop (𝓝 0) := by
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k : ℝ≥0), fun _ _ hij ↦ ℱ.mono (Nat.cast_le.mpr hij), fun _ ↦ ℱ.le _⟩
  let d : ℕ → Ω → ℝ := fun k ω ↦ M ((k + 1 : ℕ) : ℝ≥0) ω - M (k : ℝ≥0) ω
  have hd_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (d k) := fun k ↦
    (hM.stronglyAdapted ((k + 1 : ℕ) : ℝ≥0)).sub
      ((hM.stronglyAdapted (k : ℝ≥0)).mono (ℱ.mono (Nat.cast_le.mpr (Nat.le_succ k))))
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦
    (hL2 ((k + 1 : ℕ) : ℝ≥0)).sub (hL2 (k : ℝ≥0))
  have hd_cond : ∀ k, P[d k | 𝒢 k] =ᵐ[P] 0 := fun k ↦ by
    have hself := condExp_of_stronglyMeasurable (ℱ.le (k : ℝ≥0))
      (hM.stronglyAdapted (k : ℝ≥0)) ((hL2 (k : ℝ≥0)).integrable one_le_two)
    filter_upwards [condExp_sub ((hL2 ((k + 1 : ℕ) : ℝ≥0)).integrable one_le_two)
        ((hL2 (k : ℝ≥0)).integrable one_le_two) (ℱ (k : ℝ≥0)),
      hM.condExp_ae_eq (Nat.cast_le.mpr (Nat.le_succ k))] with ω hsub hmt
    change P[M ((k + 1 : ℕ) : ℝ≥0) - M (k : ℝ≥0) | ℱ (k : ℝ≥0)] ω = 0
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hmt, hself, sub_self]
  have hd_md : IsMartingaleDifference d 𝒢 P :=
    isMartingaleDifference_iff.mpr ⟨hd_meas, fun k ↦ (hd_L2 k).integrable one_le_two, hd_cond⟩
  let w : ℕ → Ω → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hw_sa : StronglyAdapted 𝒢 w := fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 P := fun k ↦
    (hd_L2 k).const_smul (1 / ((k : ℝ) + 1))
  have hd_sq_int : ∀ k, ∫ ω, (d k ω) ^ 2 ∂P =
      ∫ ω, (M ((k + 1 : ℕ) : ℝ≥0) ω) ^ 2 ∂P - ∫ ω, (M (k : ℝ≥0) ω) ^ 2 ∂P := fun k ↦
    hM.integral_sq_sub_eq_sub_integral_sq (Nat.cast_le.mpr (Nat.le_succ k))
      (hL2 (k : ℝ≥0)) (hL2 ((k + 1 : ℕ) : ℝ≥0))
  have hsum_w : Summable (fun k ↦ ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂P) := by
    have hterm_eq : ∀ k, ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂P =
        (1 / ((k : ℝ) + 1) ^ 2) * ∫ ω, (d k ω) ^ 2 ∂P := fun k ↦ by
      simp only [w, Real.norm_eq_abs, sq_abs, one_div_pow, integral_const_mul]
    simp_rw [hterm_eq]
    have htail_bound : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) ^ 2) * ∫ ω, (d k ω) ^ 2 ∂P ≤
          C + 3 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := fun N ↦ by
      let v : ℕ → ℝ := fun j ↦ ∫ ω, (M (j : ℝ≥0) ω) ^ 2 ∂P
      have hv0 : v 0 = 0 := by
        dsimp only [v]
        have h0_ae : (fun ω ↦ (M 0 ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
          hM0.mono fun ω hω ↦ by simp [hω]
        rw [Nat.cast_zero, integral_congr_ae h0_ae, integral_zero]
      have hreidx : ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) ^ 2) * ∫ ω, (d k ω) ^ 2 ∂P =
          ∑ i ∈ Finset.Icc 1 N, (v i - v (i - 1)) / (i : ℝ) ^ 2 := by
        rw [sum_Icc_one_eq_sum_range_add_one]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hd_sq_int k]
        dsimp only [v]
        push_cast
        ring
      rw [hreidx, abel_sum_Icc_one_diff_sq v N]
      rcases eq_or_ne N 0 with rfl | hN
      · simp only [↓reduceIte, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
          Finset.sum_empty, sub_self, add_zero]
        have hs_nn : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := tsum_nonneg fun _ ↦ by positivity
        nlinarith
      · simp only [hN, ↓reduceIte, hv0, sub_zero]
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
        have hhead : v N / (N : ℝ) ^ 2 ≤ C := by
          calc
            v N / (N : ℝ) ^ 2 ≤ (C * (N : ℝ)) / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (hgrowth N) (sq_nonneg _)
            _ = C / (N : ℝ) := by field_simp [hN_pos.ne']
            _ ≤ C := div_le_self hC_nn hN_ge1
        have hsum_mid : ∑ k ∈ Finset.Icc 1 (N - 1),
            v k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
              3 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := by
          have hterm_le : ∀ k ∈ Finset.Icc 1 (N - 1),
              v k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
                3 * C * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hdiff_nn : 0 ≤ 1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
              have hle : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
                push_cast
                nlinarith
              exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) hle)
            calc
              v k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
                  ≤ (C * (k : ℝ)) * (3 / (k : ℝ) ^ 3) :=
                mul_le_mul (hgrowth k) (inv_sq_sub_succ_le k hk1) hdiff_nn
                  (mul_nonneg hC_nn hk_pos.le)
              _ = 3 * C * (1 / (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']
          have hs_p : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
            refine ((summable_nat_add_iff 1).mpr
              (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun j ↦ ?_
            push_cast
            rfl
          calc
            ∑ k ∈ Finset.Icc 1 (N - 1),
                v k * (1 / (k : ℝ) ^ 2 - 1 / ((k + 1 : ℕ) : ℝ) ^ 2)
                ≤ ∑ k ∈ Finset.Icc 1 (N - 1), 3 * C * (1 / (k : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm_le
            _ = 3 * C * ∑ j ∈ Finset.range (N - 1), 1 / ((j : ℝ) + 1) ^ 2 := by
              rw [sum_Icc_one_eq_sum_range_add_one, ← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              push_cast
              rfl
            _ ≤ 3 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (hs_p.sum_le_tsum (Finset.range (N - 1)) fun _ _ ↦ by positivity) (by positivity)
        linarith
    exact summable_of_sum_range_le (fun _ ↦ by positivity) htail_bound
  obtain ⟨S_lim, -, -, hS_ae⟩ :=
    hd_md.exists_memLp_two_and_ae_tendsto_weightedNoiseSum hw_sa hw_L2 hsum_w
  let x : Ω → ℕ → ℝ := fun ω i ↦ if i = 0 then 0 else M (i : ℝ≥0) ω - M ((i - 1 : ℕ) : ℝ≥0) ω
  let b : ℕ → ℝ := fun i ↦ (i : ℝ)
  have hb1 : 0 < b 1 := by simp [b]
  have hb_mono : MonotoneOn b (Set.Ici 1) := fun _ _ _ _ hij ↦ Nat.cast_le.mpr hij
  have hb_top : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hS_ae, hM0] with ω hSω h0ω
  have hsum_div : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, x ω i / b i) atTop (𝓝 (S_lim ω)) := by
    refine hSω.congr fun n ↦ ?_
    rw [weightedNoiseSum_def, sum_Icc_one_eq_sum_range_add_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, d, x, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, smul_eq_mul]
    push_cast
    ring
  have hkron := Real.tendsto_inv_mul_sum_Icc_one_zero_of_tendsto_sum_div hb1 hb_mono hb_top hsum_div
  refine hkron.congr fun n ↦ ?_
  have htele : ∑ i ∈ Finset.Icc 1 n, x ω i = M (n : ℝ≥0) ω - M 0 ω := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [x, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  rw [htele, h0ω, sub_zero, inv_mul_eq_div]

private lemma ae_tendsto_unit_oscillation_div_id_zero (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P)
    {C : ℝ} (hC_nn : 0 ≤ C) (hgrowth : ∀ n : ℕ, ∫ ω, (M n ω) ^ 2 ∂P ≤ C * n) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ sSup ((fun s : ℝ≥0 ↦ |M ((n : ℝ≥0) + s) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1) /
        (n : ℝ)) atTop (𝓝 0) := by
  let R : ℕ → Ω → ℝ := fun n ω ↦
    sSup ((fun s : ℝ≥0 ↦ |M ((n : ℝ≥0) + s) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1)
  have hR_bound : ∀ n : ℕ, MemLp (R n) 2 P ∧
      ∫ ω, (R n ω) ^ 2 ∂P ≤
        4 * (∫ ω, (M ((n + 1 : ℕ) : ℝ≥0) ω) ^ 2 ∂P - ∫ ω, (M (n : ℝ≥0) ω) ^ 2 ∂P) := fun n ↦ by
    let Mn : ℝ≥0 → Ω → ℝ := fun s ω ↦ M ((n : ℝ≥0) + s) ω - M (n : ℝ≥0) ω
    let ℱn : Filtration ℝ≥0 mΩ :=
      ⟨fun s ↦ ℱ ((n : ℝ≥0) + s), fun _ _ hst ↦ ℱ.mono (add_le_add_right hst _), fun _ ↦ ℱ.le _⟩
    have hMn_mg : Martingale Mn ℱn P := by
      refine ⟨fun s ↦ (hM.stronglyAdapted ((n : ℝ≥0) + s)).sub
          ((hM.stronglyAdapted (n : ℝ≥0)).mono (ℱ.mono le_self_add)), fun {s t} hst ↦ ?_⟩
      have hst' : (n : ℝ≥0) + s ≤ (n : ℝ≥0) + t := add_le_add_right hst _
      have hself := condExp_of_stronglyMeasurable (ℱ.le ((n : ℝ≥0) + s))
        ((hM.stronglyAdapted (n : ℝ≥0)).mono (ℱ.mono le_self_add))
        ((hL2 (n : ℝ≥0)).integrable one_le_two)
      filter_upwards [condExp_sub ((hL2 ((n : ℝ≥0) + t)).integrable one_le_two)
          ((hL2 (n : ℝ≥0)).integrable one_le_two) (ℱ ((n : ℝ≥0) + s)),
        hM.condExp_ae_eq hst'] with ω hsub hmt
      change P[M ((n : ℝ≥0) + t) - M (n : ℝ≥0) | ℱ ((n : ℝ≥0) + s)] ω =
        M ((n : ℝ≥0) + s) ω - M (n : ℝ≥0) ω
      simp only [Pi.sub_apply] at hsub
      rw [hsub, hmt, hself]
    have hMn_cont : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ Mn s ω) :=
      hc.mono fun ω hω ↦ (hω.comp (continuous_const.add continuous_id)).sub continuous_const
    have hMn_one : MemLp (Mn 1) 2 P := (hL2 ((n : ℝ≥0) + 1)).sub (hL2 (n : ℝ≥0))
    have hdoob := hMn_mg.integral_sq_sSup_abs_Icc_le hMn_cont 1 hMn_one
    have hmem := hMn_mg.memLp_sSup_abs_Icc hMn_cont 1 hMn_one
    have h1_eq : (n : ℝ≥0) + 1 = ((n + 1 : ℕ) : ℝ≥0) := by push_cast; rfl
    have horth := hM.integral_sq_sub_eq_sub_integral_sq (Nat.cast_le.mpr (Nat.le_succ n))
      (hL2 (n : ℝ≥0)) (hL2 ((n + 1 : ℕ) : ℝ≥0))
    refine ⟨hmem, hdoob.trans_eq ?_⟩
    simp only [Mn, h1_eq, horth]
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ if n = 0 then 0 else (R n ω / (n : ℝ)) ^ 2
  have hξ_int : ∀ n, Integrable (ξ n) P := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ξ]
    · have hEq : ξ n = fun ω ↦ (1 / (n : ℝ) ^ 2) * (R n ω) ^ 2 := by
        ext ω
        simp only [ξ, hn, ↓reduceIte]
        ring
      rw [hEq]
      exact (hR_bound n).1.integrable_sq.const_mul _
  have hξ_nn : ∀ n, 0 ≤ᵐ[P] ξ n := fun n ↦ .of_forall fun ω ↦ by
    dsimp only [ξ]
    split_ifs <;> positivity
  have hsum_ξ : Summable (fun n ↦ ∫ ω, ξ n ω ∂P) := by
    have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ ω, ξ n ω ∂P ≤
        8 * C + 32 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := fun N ↦ by
      rcases eq_or_ne N 0 with rfl | hN
      · simp only [Finset.range_zero, Finset.sum_empty]
        have hs_nn : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := tsum_nonneg fun _ ↦ by positivity
        nlinarith
      · let v : ℕ → ℝ := fun j ↦ ∫ ω, (M (j : ℝ≥0) ω) ^ 2 ∂P
        have hv_nn : ∀ j, 0 ≤ v j := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hreidx : ∑ n ∈ Finset.range N, ∫ ω, ξ n ω ∂P =
            ∑ n ∈ Finset.Icc 1 (N - 1), (1 / (n : ℝ) ^ 2) * ∫ ω, (R n ω) ^ 2 ∂P := by
          have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)).symm
          rw [hN_eq, Finset.sum_range_succ', sum_Icc_one_eq_sum_range_add_one]
          simp only [ξ, ↓reduceIte, integral_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          have hEq : (fun ω ↦ (R (k + 1) ω / ((k + 1 : ℕ) : ℝ)) ^ 2) =
              fun ω ↦ (1 / ((k + 1 : ℕ) : ℝ) ^ 2) * (R (k + 1) ω) ^ 2 := by
            ext ω
            ring
          simp only [hk1, ↓reduceIte, hEq, integral_const_mul]
        rw [hreidx]
        have hstep1 : ∑ n ∈ Finset.Icc 1 (N - 1), (1 / (n : ℝ) ^ 2) * ∫ ω, (R n ω) ^ 2 ∂P ≤
            4 * ∑ n ∈ Finset.Icc 1 (N - 1), (1 / (n : ℝ) ^ 2) * (v (n + 1) - v n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have h4 := (hR_bound n).2
          have hpos : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
          nlinarith
        rw [abel_sum_Icc_one_diff_rshift v (N - 1)] at hstep1
        rcases eq_or_ne (N - 1) 0 with hM0' | hM_ne
        · rw [hM0'] at hstep1 ⊢
          simp only [↓reduceIte, Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1),
            Finset.Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 2),
            Finset.sum_empty, sub_self, add_zero, mul_zero] at hstep1 ⊢
          have hs_nn : 0 ≤ ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := tsum_nonneg fun _ ↦ by positivity
          nlinarith
        · set M' := N - 1
          simp only [hM_ne, ↓reduceIte] at hstep1
          have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (by omega)
          have hM'_ge1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hM_ne)
          have hhead : v (M' + 1) / (M' : ℝ) ^ 2 ≤ 2 * C := by
            calc
              v (M' + 1) / (M' : ℝ) ^ 2 ≤ (C * ((M' + 1 : ℕ) : ℝ)) / (M' : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (hgrowth (M' + 1)) (sq_nonneg _)
              _ = C * (((M' : ℝ) + 1) / (M' : ℝ)) * (1 / (M' : ℝ)) := by
                push_cast
                field_simp [hM'_pos.ne']
              _ ≤ C * 2 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC_nn)
                  (div_le_one_of_le₀ hM'_ge1 hM'_pos.le) (by positivity) (by positivity)
                rw [div_le_iff₀ hM'_pos]
                linarith
              _ = 2 * C := by ring
          have hmid : ∑ k ∈ Finset.Icc 2 M',
              v k * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) ≤
                8 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 := by
            have hterm_le : ∀ k ∈ Finset.Icc 2 M',
                v k * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) ≤
                  8 * C * (1 / (k : ℝ) ^ 2) := fun k hk ↦ by
              have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
              have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
              have hdiff_nn : 0 ≤ 1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2 := by
                have hle : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
                  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                    simpa using Nat.cast_sub (by omega : 1 ≤ k)
                  rw [hsub]
                  nlinarith
                have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hkm1_pos) hle)
              calc
                v k * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2)
                    ≤ (C * (k : ℝ)) * (8 / (k : ℝ) ^ 3) :=
                  mul_le_mul (hgrowth k) (inv_pred_sq_sub_sq_le k hk2) hdiff_nn
                    (mul_nonneg hC_nn hk_pos.le)
                _ = 8 * C * (1 / (k : ℝ) ^ 2) := by field_simp [hk_pos.ne']
            have hs_p : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
              refine ((summable_nat_add_iff 1).mpr
                (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun j ↦ ?_
              push_cast
              rfl
            calc
              ∑ k ∈ Finset.Icc 2 M',
                  v k * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2)
                  ≤ ∑ k ∈ Finset.Icc 2 M', 8 * C * (1 / (k : ℝ) ^ 2) :=
                Finset.sum_le_sum hterm_le
              _ ≤ ∑ k ∈ Finset.Icc 1 M', 8 * C * (1 / (k : ℝ) ^ 2) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Icc_subset_Icc (by omega) le_rfl) fun _ _ _ ↦ by positivity
              _ = 8 * C * ∑ j ∈ Finset.range M', 1 / ((j : ℝ) + 1) ^ 2 := by
                rw [sum_Icc_one_eq_sum_range_add_one, ← Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                push_cast
                rfl
              _ ≤ 8 * C * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (hs_p.sum_le_tsum (Finset.range M') fun _ _ ↦ by positivity) (by positivity)
          have hv1_nn : 0 ≤ v 1 := hv_nn 1
          linarith
    exact summable_of_sum_range_le (fun n ↦ integral_nonneg_of_ae (hξ_nn n)) hbound
  filter_upwards [ae_summable_of_summable_integral hξ_int hξ_nn hsum_ξ] with ω hsumω
  have hsq_zero : Tendsto (fun n : ℕ ↦ (R n ω / (n : ℝ)) ^ 2) atTop (𝓝 0) :=
    hsumω.tendsto_atTop_zero.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      simp [ξ, Nat.ne_of_gt hn])
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_eq : (fun n : ℕ ↦ ‖R n ω / (n : ℝ)‖) =
      fun n : ℕ ↦ Real.sqrt ((R n ω / (n : ℝ)) ^ 2) := by
    ext n
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [hnorm_eq, ← Real.sqrt_zero]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero

/-- **Strong law of large numbers for continuous `L²`-bounded martingales**: on a finite measure
space, if `M : ℝ≥0 → Ω → ℝ` is an almost surely continuous martingale with `M 0 =ᵐ[P] 0`,
`MemLp (M t) 2 P` for all `t : ℝ≥0`, and linear second-moment growth
`∃ C : ℝ, ∀ n : ℕ, ∫ ω, (M n ω) ^ 2 ∂P ≤ C * n`, then `M t ω / (t : ℝ) → 0` almost everywhere as
`t → ∞`. -/
theorem ae_tendsto_div_id_zero (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P)
    (hgrowth : ∃ C : ℝ, ∀ n : ℕ, ∫ ω, (M n ω) ^ 2 ∂P ≤ C * n) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hgrowth
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hgrowth' : ∀ n : ℕ, ∫ ω, (M n ω) ^ 2 ∂P ≤ C' * n := fun n ↦
    (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n))
  filter_upwards [hc, hM.ae_tendsto_nat_div_id_zero hM0 hL2 hC'_nn hgrowth',
    hM.ae_tendsto_unit_oscillation_div_id_zero hc hL2 hC'_nn hgrowth'] with ω hcω hnat hosc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hfloor_top : Tendsto (fun t : ℝ≥0 ↦ Nat.floor (t : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b, Nat.cast_nonneg b⟩, fun _ ht ↦ Nat.le_floor ht⟩
  have hsum_zero : Tendsto (fun t : ℝ≥0 ↦
      |M ((Nat.floor (t : ℝ) : ℕ) : ℝ≥0) ω / (Nat.floor (t : ℝ) : ℝ)| +
        sSup ((fun s : ℝ≥0 ↦ |M (((Nat.floor (t : ℝ) : ℕ) : ℝ≥0) + s) ω -
          M ((Nat.floor (t : ℝ) : ℕ) : ℝ≥0) ω|) '' Set.Icc 0 1) / (Nat.floor (t : ℝ) : ℝ))
      atTop (𝓝 0) := by
    have h1 := (hnat.norm.comp hfloor_top).add (hosc.comp hfloor_top)
    simpa only [Real.norm_eq_abs, Function.comp_apply, abs_zero, add_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_)
  set n : ℕ := Nat.floor (t : ℝ)
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_t : (n : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le hn_pos hn_le_t
  have ht_lt_succ : (t : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t : ℝ)
  let s : ℝ≥0 := t - (n : ℝ≥0)
  have hs_eq : (n : ℝ≥0) + s = t := add_tsub_cancel_of_le (NNReal.coe_le_coe.mp hn_le_t)
  have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) 1 := by
    refine ⟨zero_le, NNReal.coe_le_coe.mp ?_⟩
    have hsub : (s : ℝ) = (t : ℝ) - (n : ℝ) := NNReal.coe_sub (NNReal.coe_le_coe.mp hn_le_t)
    rw [hsub, NNReal.coe_one]
    linarith
  have hbdd : BddAbove ((fun u : ℝ≥0 ↦ |M ((n : ℝ≥0) + u) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1) :=
    (isCompact_Icc.image
      ((hcω.comp (continuous_const.add continuous_id)).sub continuous_const).abs).bddAbove
  have hosc_le : |M t ω - M (n : ℝ≥0) ω| ≤
      sSup ((fun u : ℝ≥0 ↦ |M ((n : ℝ≥0) + u) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1) := by
    rw [← hs_eq]
    exact le_csSup hbdd ⟨s, hs_mem, rfl⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
  calc
    |M t ω| / (t : ℝ) ≤ |M t ω| / (n : ℝ) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hn_pos hn_le_t
    _ ≤ (|M (n : ℝ≥0) ω| + |M t ω - M (n : ℝ≥0) ω|) / (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have htri : |M t ω| = |(M t ω - M (n : ℝ≥0) ω) + M (n : ℝ≥0) ω| := by ring_nf
      rw [htri]
      linarith [abs_add_le (M t ω - M (n : ℝ≥0) ω) (M (n : ℝ≥0) ω)]
    _ ≤ (|M (n : ℝ≥0) ω| +
        sSup ((fun u : ℝ≥0 ↦ |M ((n : ℝ≥0) + u) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    _ = |M (n : ℝ≥0) ω / (n : ℝ)| +
        sSup ((fun u : ℝ≥0 ↦ |M ((n : ℝ≥0) + u) ω - M (n : ℝ≥0) ω|) '' Set.Icc 0 1) / (n : ℝ) := by
      rw [add_div, abs_div, abs_of_pos hn_pos]

/-- **Extended-real `limsup` form of the continuous martingale strong law**: if
`Filter.limsup (fun n : ℕ ↦ (((∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ) : ℝ) : EReal)) atTop < ⊤`, then
`M t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. -/
theorem ae_tendsto_div_id_zero_of_limsup (hM : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P)
    (hlimsup : Filter.limsup (fun n : ℕ ↦ (((∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ) : ℝ) : EReal))
      atTop < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  let u : ℕ → EReal := fun n ↦ (((∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ) : ℝ) : EReal)
  have hu_nn : ∀ n, (0 : EReal) ≤ u n := fun n ↦
    EReal.coe_nonneg.mpr (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg n))
  have hL_nn : (0 : EReal) ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_frequently_le (Eventually.of_forall hu_nn).frequently
  have hL_ne_bot : Filter.limsup u atTop ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hL_nn
    exact not_le_of_gt (EReal.bot_lt_coe 0) hL_nn
  let B : ℝ := (Filter.limsup u atTop).toReal + 1
  have hL_lt : Filter.limsup u atTop < (B : EReal) := by
    rw [← EReal.coe_toReal hlimsup.ne_top hL_ne_bot]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  have hB : ∀ᶠ n in atTop, u n < (B : EReal) := Filter.eventually_lt_of_limsup_lt hL_lt
  rw [Filter.eventually_atTop] at hB
  obtain ⟨N0, hN0⟩ := hB
  let N : ℕ := max N0 1
  let B' : ℝ := max B 0
  let C_init : ℝ := ∑ k ∈ Finset.range N, ∫ ω, (M k ω) ^ 2 ∂P
  let C : ℝ := max B' C_init
  refine hM.ae_tendsto_div_id_zero hc hM0 hL2 ⟨C, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have h0_ae : (fun ω ↦ (M 0 ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hM0.mono fun ω hω ↦ by simp [hω]
    simp [integral_congr_ae h0_ae]
  · by_cases hge : N ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : (∫ ω, (M n ω) ^ 2 ∂P) / (n : ℝ) ≤ B :=
        (EReal.coe_lt_coe_iff.mp (hN0 n ((le_max_left N0 1).trans hge))).le
      have hle : ∫ ω, (M n ω) ^ 2 ∂P ≤ B' * (n : ℝ) := by
        have := (div_le_iff₀ hn_pos).mp hdiv
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left B 0) hn_pos.le)
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left B' C_init) hn_pos.le)
    · push Not at hge
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hsum_le : ∫ ω, (M (n : ℝ≥0) ω) ^ 2 ∂P ≤ C_init := by
        dsimp only [C_init]
        exact Finset.single_le_sum (f := fun k : ℕ ↦ ∫ ω, (M (k : ℝ≥0) ω) ^ 2 ∂P)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mpr hge)
      calc
        ∫ ω, (M n ω) ^ 2 ∂P ≤ C_init * 1 := by linarith
        _ ≤ C * (n : ℝ) := mul_le_mul (le_max_right B' C_init) hn1 zero_le_one
          (le_trans (by positivity) (le_max_right B' C_init))

end ContinuousMartingaleSLLN

end MeasureTheory.Martingale

/-! ### Continuous Local Martingale Extension -/

namespace ProbabilityTheory

section LocalMartingaleSLLN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- **`L²`-martingale lift for localized martingales**: if `M : ℝ≥0 → Ω → ℝ` is strongly
adapted with `M 0 =ᵐ[P] 0` and locally a martingale (`Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P`)
whose localized processes `stoppedProcess M (hloc.localSeq k)` belong to `L²(P)` with uniform
linear second-moment bound `∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t`, then `M`
is a true `L²` martingale satisfying `∫ ω, (M t ω) ^ 2 ∂P ≤ C * t` for all `t : ℝ≥0`. -/
theorem martingale_of_locally_martingale_of_bdd_integral_sq
    (hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_sa : StronglyAdapted ℱ M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hL2 : ∀ k : ℕ, ∀ t : ℝ≥0, MemLp (stoppedProcess M (hloc.localSeq k) t) 2 P)
    (hgrowth : ∃ C : ℝ, ∀ k : ℕ, ∀ t : ℝ≥0,
      ∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t) :
    Martingale M ℱ P ∧ (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧
      ∃ C : ℝ, ∀ t : ℝ≥0, ∫ ω, (M t ω) ^ 2 ∂P ≤ C * t := by
  obtain ⟨C, hC⟩ := hgrowth
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  let τ := hloc.localSeq
  have hτ : IsLocalizingSequence ℱ τ P := hloc.isLocalizingSequence_localSeq
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦
    stoppedProcess (fun i ↦ {ω | ⊥ < τ k ω}.indicator (M i)) (τ k)
  have hY_mg : ∀ k, Martingale (Y k) ℱ P := hloc.stoppedProcess_localSeq
  have hY_ae : ∀ k t, Y k t =ᵐ[P] stoppedProcess M (τ k) t := fun k t ↦ by
    filter_upwards [hM0] with ω h0ω
    dsimp only [Y, stoppedProcess]
    by_cases hpos : (⊥ : WithTop ℝ≥0) < τ k ω
    · have hmem : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ k ω'} := hpos
      simp only [Set.indicator_of_mem hmem]
    · have hτ0 : τ k ω = 0 := le_antisymm (not_lt.mp hpos) bot_le
      have hmin : min (t : WithTop ℝ≥0) (τ k ω) = 0 := by rw [hτ0]; exact min_bot_right _
      rw [hmin]
      simp [h0ω]
  have hY_L2 : ∀ k t, MemLp (Y k t) 2 P := fun k t ↦ (hL2 k t).ae_eq (hY_ae k t).symm
  have hY_sq_le : ∀ k t, ∫ ω, (Y k t ω) ^ 2 ∂P ≤ C' * (t : ℝ) := fun k t ↦ by
    have hsq_ae : (fun ω ↦ (Y k t ω) ^ 2) =ᵐ[P] fun ω ↦ (stoppedProcess M (τ k) t ω) ^ 2 :=
      (hY_ae k t).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hsq_ae]
    exact (hC k t).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) t.coe_nonneg)
  have hY_tendsto_ae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Tendsto (fun k ↦ Y k t ω) atTop (𝓝 (M t ω)) := fun t ↦ by
    filter_upwards [hτ.tendsto_top] with ω htop
    rw [WithTop.tendsto_nhds_top_iff] at htop
    refine tendsto_const_nhds.congr' ((htop t).mono fun k hk ↦ ?_)
    have hpos : (⊥ : WithTop ℝ≥0) < τ k ω := lt_of_le_of_lt bot_le hk
    have hmem : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ k ω'} := hpos
    have hmin : min (t : WithTop ℝ≥0) (τ k ω) = (t : WithTop ℝ≥0) := min_eq_left hk.le
    have huntop : ((t : WithTop ℝ≥0)).untopA = t := rfl
    dsimp only [Y, stoppedProcess]
    rw [hmin, huntop, Set.indicator_of_mem hmem]
  have hY_ui : ∀ t : ℝ≥0, UniformIntegrable (fun k ↦ Y k t) 1 P := fun t ↦
    uniformIntegrable_one_of_integral_sq_le (fun k ↦ hY_L2 k t)
      (mul_nonneg hC'_nn t.coe_nonneg) (fun k ↦ hY_sq_le k t)
  have hY_L1 : ∀ t : ℝ≥0, Tendsto (fun k ↦ eLpNorm (Y k t - M t) 1 P) atTop (𝓝 0) := fun t ↦
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun k ↦ ((hY_mg k).stronglyAdapted t).mono (ℱ.le t) |>.aestronglyMeasurable)
      ((hY_ui t).memLp_of_ae_tendsto (hY_tendsto_ae t) one_ne_zero) (hY_ui t).unifIntegrable
      (hY_tendsto_ae t)
  have hM_mg : Martingale M ℱ P := martingale_of_tendsto_eLpNorm_one hY_mg hM_sa hY_L1
  have hfatou : ∀ t : ℝ≥0, MemLp (M t) 2 P ∧ ∫ ω, (M t ω) ^ 2 ∂P ≤ C' * (t : ℝ) := fun t ↦
    memLp_two_and_integral_sq_le_of_ae_tendsto (fun k ↦ hY_L2 k t)
      (mul_nonneg hC'_nn t.coe_nonneg) (fun k ↦ hY_sq_le k t) (hY_tendsto_ae t)
  exact ⟨hM_mg, fun t ↦ (hfatou t).1, ⟨C', fun t ↦ (hfatou t).2⟩⟩

/-- **Strong law of large numbers for continuous local martingales**: if `M : ℝ≥0 → Ω → ℝ` is
strongly adapted, sample-path continuous almost surely, vanishes almost surely at `0`, and is
locally a martingale (`Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P`) whose localized processes
`stoppedProcess M (hloc.localSeq k)` satisfy `MemLp ... 2 P` and uniform linear second-moment
growth `∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t`, then
`M t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. -/
theorem ae_tendsto_div_id_zero_of_locally_martingale
    (hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_sa : StronglyAdapted ℱ M) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hL2 : ∀ k : ℕ, ∀ t : ℝ≥0, MemLp (stoppedProcess M (hloc.localSeq k) t) 2 P)
    (hgrowth : ∃ C : ℝ, ∀ k : ℕ, ∀ t : ℝ≥0,
      ∫ ω, (stoppedProcess M (hloc.localSeq k) t ω) ^ 2 ∂P ≤ C * t) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hM_mg, hM_L2, C, hC⟩ :=
    martingale_of_locally_martingale_of_bdd_integral_sq hloc hM_sa hM0 hL2 hgrowth
  exact hM_mg.ae_tendsto_div_id_zero hc hM0 hM_L2 ⟨C, fun n ↦ hC n⟩

end LocalMartingaleSLLN

/-! ### Brownian and Itô Integral Strong Laws -/

section ItoAndBrownianSLLN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}

/-- **Strong law of large numbers for Brownian Itô integrals (`L²`-linearly growing integrands)**:
if `hW : IsFilteredPreBrownianReal ℱ W P`, `W` has almost surely continuous paths, `H` is
`BrownianIntegrable ℱ P H`, and `∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure n).prod P) ≤ C * n` for all
`n : ℕ`, then `hW.itoIntegral H t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. -/
theorem ae_tendsto_itoIntegral_div_id_zero_of_integral_sq_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H)
    (hgrowth : ∃ C : ℝ, ∀ n : ℕ, ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure n).prod P) ≤ C * n) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.itoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hgrowth
  refine (hW.martingale_itoIntegral hc hH).ae_tendsto_div_id_zero
    (hW.ae_continuous_itoIntegral hc hH) (hW.itoIntegral_zero_ae_eq hc hH)
    (hW.memLp_itoIntegral hc hH) ⟨C, fun n ↦ ?_⟩
  exact (hW.integral_sq_itoIntegral hc hH (n : ℝ≥0)).trans_le (hC n)

/-- **Strong law of large numbers for Brownian Itô integrals with bounded predictable integrands**:
if `hW : IsFilteredPreBrownianReal ℱ W P`, `W` has almost surely continuous paths, `H` is strongly
predictable, and `∃ C : ℝ, ∀ t ω, |H t ω| ≤ C`, then `hW.itoIntegral H t ω / (t : ℝ) → 0`
almost everywhere as `t → ∞`. -/
theorem ae_tendsto_itoIntegral_div_id_zero_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH_pred : IsStronglyPredictable ℱ H) (hbdd : ∃ C : ℝ, ∀ t ω, |H t ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.itoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hbdd
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ t ω, |H t ω| ≤ C' := fun t ω ↦ (hC t ω).trans (le_max_left C 0)
  have hH_mem : ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) := fun T ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
      (.of_forall fun p ↦ by simpa only [Function.uncurry, Real.norm_eq_abs] using hC' p.1 p.2)
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun T ↦ by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact hH_mem T⟩
  refine ae_tendsto_itoIntegral_div_id_zero_of_integral_sq_le hW hc hH_bi ⟨C' ^ 2, fun n ↦ ?_⟩
  have hint_const : Integrable (fun _ : ℝ≥0 × Ω ↦ C' ^ 2) ((timeMeasure n).prod P) :=
    integrable_const _
  have hint_H : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure n).prod P) :=
    (hH_mem n).integrable_sq
  have hmono := integral_mono hint_H hint_const fun p ↦ by
    have h1 : |H p.1 p.2| ^ 2 ≤ C' ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hC'_nn]; exact hC' p.1 p.2)
    simpa only [sq_abs] using h1
  have htm : (timeMeasure n).real Set.univ = (n : ℝ) := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
    congr 1
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure n) Set.univ =
        volume.restrict (Set.Ioc 0 ((n : ℝ≥0) : ℝ)) Set.univ := by
      rw [TauCeti.Probability.map_coe_timeMeasure]
    rw [Measure.map_apply NNReal.isClosedEmbedding_coe.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      NNReal.coe_natCast] at hmap
    exact hmap
  have huniv : ((timeMeasure n).prod P).real Set.univ = (n : ℝ) := by
    rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real, htm, ← Measure.real, probReal_univ, mul_one]
  calc
    ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure n).prod P)
        ≤ ∫ _ : ℝ≥0 × Ω, C' ^ 2 ∂((timeMeasure n).prod P) := hmono
    _ = ((timeMeasure n).prod P).real Set.univ * C' ^ 2 := by
      rw [integral_const, smul_eq_mul]
    _ = C' ^ 2 * (n : ℝ) := by rw [huniv, mul_comm]

/-- **Strong law of large numbers for local Brownian Itô integrals with bounded predictable
integrands**: under the hypotheses of `ProbabilityTheory.ae_tendsto_itoIntegral_div_id_zero_of_bdd`,
`hW.localItoIntegral H t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. -/
theorem ae_tendsto_localItoIntegral_div_id_zero_of_bdd
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH_pred : IsStronglyPredictable ℱ H) (hbdd : ∃ C : ℝ, ∀ t ω, |H t ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ hW.localItoIntegral H t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hbdd
  let C' : ℝ := max C 0
  have hC' : ∀ t ω, |H t ω| ≤ C' := fun t ω ↦ (hC t ω).trans (le_max_left C 0)
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun T ↦ by
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
      (.of_forall fun p ↦ by simpa only [Function.uncurry, Real.norm_eq_abs] using hC' p.1 p.2)⟩
  filter_upwards [ae_tendsto_itoIntegral_div_id_zero_of_bdd hW hc hH_pred ⟨C', hC'⟩,
    hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi] with ω hito hind
  exact hito.congr fun t ↦ by rw [hind t]

/-- **Strong law of large numbers for Brownian motion**: if `hW : IsFilteredPreBrownianReal ℱ W P`
and `W` has almost surely continuous paths, then `W t ω / (t : ℝ) → 0` almost everywhere as
`t → ∞`. -/
theorem ae_tendsto_brownian_div_id_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hW0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    have hlaw : Measure.map (W 0) P = gaussianReal 0 0 := (hW.hasLaw_eval 0).map_eq
    have hdirac : gaussianReal 0 0 = Measure.dirac 0 := gaussianReal_zero_var 0
    have h0 : P {ω | W 0 ω ≠ 0} = 0 := by
      have hmeas : Measurable (W 0) := (hW.adapted 0).mono (ℱ.le 0) le_rfl
      have h1 : Measure.map (W 0) P {0}ᶜ = 0 := by rw [hlaw, hdirac]; simp
      rwa [Measure.map_apply hmeas (measurableSet_singleton 0).compl] at h1
    exact ae_iff.mpr h0
  refine hW.martingale.ae_tendsto_div_id_zero hc hW0
    (fun t ↦ hW.toIsPreBrownianReal.memLp_eval t ENNReal.ofNat_ne_top) ⟨1, fun n ↦ ?_⟩
  have hint : ∫ ω, (W n ω) ^ 2 ∂P = (n : ℝ) := by
    calc
      ∫ ω, (W n ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (n : ℝ≥0) :=
        HasLaw.integral_comp (hW.hasLaw_eval n) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      _ = (n : ℝ) := by simp [integral_sq_gaussianReal]
  linarith

end ItoAndBrownianSLLN

/-! ### Non-Vacuity and Sharpness Witnesses on Wiener Space -/

section Witnesses

private lemma exists_wiener_model :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, Continuous (fun t ↦ W t ω)) ∧ W 0 = 0 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm,
    continuous_gluedWienerProcess, funext gluedWienerProcess_zero⟩

/-- **Non-vacuity witness**: on a nontrivial Wiener probability space, standard Brownian motion `W`
is a continuous `L²`-bounded martingale with `W 0 = 0`, `∫ ω, (W 1 ω) ^ 2 ∂P = 1`, and
`W t ω / (t : ℝ) → 0` almost everywhere as `t → ∞`. -/
theorem exists_continuousMartingale_tendsto_div_id_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Martingale M ℱ P ∧ (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      M 0 = 0 ∧ (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧ ∫ ω, (M 1 ω) ^ 2 ∂P = 1 ∧
      ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hW0⟩ := exists_wiener_model
  refine ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW.martingale, hcW, hW0,
    fun t ↦ hW.toIsPreBrownianReal.memLp_eval t ENNReal.ofNat_ne_top, ?_,
    ae_tendsto_brownian_div_id_zero hW (.of_forall hcW)⟩
  calc
    ∫ ω, (W 1 ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
      HasLaw.integral_comp (hW.hasLaw_eval 1) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    _ = 1 := by simp [integral_sq_gaussianReal]

/-- **Hypothesis-sharpness witness**: dropping the linear second-moment growth bound allows a
sample-path continuous `L²` martingale `M t ω = W (t ^ 3) ω` on a nontrivial Wiener space (with
`M 0 = 0` and `∫ ω, (M n ω) ^ 2 ∂P = n ^ 3`) whose normalized trajectories `M t ω / (t : ℝ)` fail
to converge to `0` almost surely. -/
theorem exists_continuousMartingale_div_id_not_tendsto_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ Martingale M ℱ P ∧ (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      M 0 = 0 ∧ (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧
      ¬ ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ M t ω / (t : ℝ)) atTop (𝓝 0) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hW0⟩ := exists_wiener_model
  let φ : ℝ≥0 → ℝ≥0 := fun t ↦ t ^ 3
  have hφ_mono : Monotone φ := fun _ _ hst ↦ pow_le_pow_left hst 3
  have hφ_cont : Continuous φ := continuous_pow 3
  let 𝒢 : Filtration ℝ≥0 mΩ :=
    ⟨fun t ↦ ℱ (φ t), fun _ _ hst ↦ ℱ.mono (hφ_mono hst), fun _ ↦ ℱ.le _⟩
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ W (φ t) ω
  have hM_mg : Martingale M 𝒢 P :=
    ⟨fun t ↦ hW.martingale.stronglyAdapted (φ t),
      fun hst ↦ hW.martingale.condExp_ae_eq (hφ_mono hst)⟩
  have hM_cont : ∀ ω, Continuous (fun t ↦ M t ω) := fun ω ↦ (hcW ω).comp hφ_cont
  have hM0 : M 0 = 0 := by
    ext ω
    simp [M, φ, hW0]
  have hM_L2 : ∀ t : ℝ≥0, MemLp (M t) 2 P := fun t ↦
    hW.toIsPreBrownianReal.memLp_eval (φ t) ENNReal.ofNat_ne_top
  refine ⟨Ω, mΩ, P, hP, 𝒢, M, hnt, hM_mg, hM_cont, hM0, hM_L2, fun hae ↦ ?_⟩
  let X : ℕ → Ω → ℝ := fun n ω ↦ (M ((n + 1 : ℕ) : ℝ≥0) ω / ((n + 1 : ℕ) : ℝ)) ^ 2
  let Y : ℕ → Ω → ℝ := fun n ω ↦ min (X n ω) 1
  have hX_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X n ω) atTop (𝓝 0) := by
    refine hae.mono fun ω hω ↦ ?_
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h1 := hω.comp hnat
    simpa [X] using h1.pow 2
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω) atTop (𝓝 0) :=
    hX_ae.mono fun ω hω ↦ by
      simpa [Y] using hω.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hY_meas : ∀ n : ℕ, AEStronglyMeasurable (Y n) P := fun n ↦ by
    have hM_meas : Measurable (M ((n + 1 : ℕ) : ℝ≥0)) :=
      ((hM_mg.stronglyAdapted ((n + 1 : ℕ) : ℝ≥0)).mono (𝒢.le _)).measurable
    have hX_meas : Measurable (X n) := (hM_meas.div_const _).pow_const 2
    exact ((continuous_id.min continuous_const).measurable.comp hX_meas).aestronglyMeasurable
  have hY_lim : Tendsto (fun n : ℕ ↦ ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hY_meas
      (integrable_const 1) (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right _ _) hY_ae
  have hY_lower : ∀ n : ℕ, (1 : ℝ) / 24 ≤ ∫ ω, Y n ω ∂P := fun n ↦ by
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
    let v : ℝ≥0 := φ (m : ℝ≥0)
    have hv_coe : (v : ℝ) = (m : ℝ) ^ 3 := by simp [v, φ]
    have hW_mem4 : MemLp (W v) 4 P :=
      hW.toIsPreBrownianReal.memLp_eval v ENNReal.ofNat_ne_top
    have hEX : ∫ ω, X n ω ∂P = (m : ℝ) := by
      have h1 : ∫ ω, (W v ω) ^ 2 ∂P = (m : ℝ) ^ 3 := by
        calc
          ∫ ω, (W v ω) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v :=
            HasLaw.integral_comp (hW.hasLaw_eval v) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
          _ = (v : ℝ) := by simp [integral_sq_gaussianReal]
          _ = (m : ℝ) ^ 3 := hv_coe
      have hEq : X n = fun ω ↦ (1 / (m : ℝ) ^ 2) * (W v ω) ^ 2 := by
        ext ω
        simp only [X, M, v, m]
        ring
      rw [hEq, integral_const_mul, h1]
      field_simp [hm_pos.ne']
    have hEX2 : ∫ ω, (X n ω) ^ 2 ∂P = 3 * (m : ℝ) ^ 2 := by
      have h4 : ∫ ω, (W v ω) ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
        calc
          ∫ ω, (W v ω) ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v :=
            HasLaw.integral_comp (hW.hasLaw_eval v) (f := fun x : ℝ ↦ x ^ 4) (by fun_prop)
          _ = ∫ x : ℝ, (x - 0) ^ 4 ∂gaussianReal 0 v := by simp
          _ = 3 * (v : ℝ) ^ 2 := integral_sub_pow_four_gaussianReal 0 v
      have hEq : (fun ω ↦ (X n ω) ^ 2) = fun ω ↦ (1 / (m : ℝ) ^ 4) * (W v ω) ^ 4 := by
        ext ω
        simp only [X, M, v, m]
        ring
      rw [hEq, integral_const_mul, h4, hv_coe]
      field_simp [hm_pos.ne']
    have hX_int : Integrable (X n) P := by
      have hEq : X n = fun ω ↦ (1 / (m : ℝ) ^ 2) * (W v ω) ^ 2 := by
        ext ω; simp only [X, M, v, m]; ring
      rw [hEq]
      exact ((hM_L2 (m : ℝ≥0)).integrable_sq).const_mul _
    have hX2_int : Integrable (fun ω ↦ (X n ω) ^ 2) P := by
      have hEq : (fun ω ↦ (X n ω) ^ 2) = fun ω ↦ (1 / (m : ℝ) ^ 4) * (W v ω) ^ 4 := by
        ext ω; simp only [X, M, v, m]; ring
      have hnorm4 : (fun ω ↦ ‖W v ω‖ ^ 4) = fun ω ↦ (W v ω) ^ 4 := by
        ext ω
        calc
          ‖W v ω‖ ^ 4 = (|W v ω| ^ 2) ^ 2 := by rw [Real.norm_eq_abs]; ring
          _ = ((W v ω) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (W v ω) ^ 4 := by ring
      rw [hEq]
      exact (hnorm4 ▸ hW_mem4.integrable_norm_pow (by norm_num)).const_mul _
    let A : Set Ω := {ω | (m : ℝ) / 2 < X n ω}
    have hX_meas : Measurable (X n) := by
      have hM_meas : Measurable (M (m : ℝ≥0)) :=
        ((hM_mg.stronglyAdapted (m : ℝ≥0)).mono (𝒢.le _)).measurable
      exact (hM_meas.div_const _).pow_const 2
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hX_meas
    have hsplit : ∫ ω, X n ω ∂P = (∫ ω in A, X n ω ∂P) + (∫ ω in Aᶜ, X n ω ∂P) :=
      (integral_add_compl hA_meas hX_int).symm
    have hAc_le : ∫ ω in Aᶜ, X n ω ∂P ≤ (m : ℝ) / 2 := by
      have h1 : ∫ ω in Aᶜ, X n ω ∂P ≤ ∫ _ in Aᶜ, ((m : ℝ) / 2) ∂P :=
        setIntegral_mono_on hX_int.integrableOn (integrableOn_const (by finiteness))
          hA_meas.compl fun ω hω ↦ le_of_not_gt hω
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      have hprob : P.real Aᶜ ≤ 1 := by
        rw [Measure.real]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : P Aᶜ ≤ 1))
      exact h1.trans (mul_le_of_le_one_right (by positivity) hprob)
    have hA_ge : (m : ℝ) / 2 ≤ ∫ ω in A, X n ω ∂P := by linarith
    have hPA_pos : 0 < P.real A := by
      by_contra hle
      push Not at hle
      have hPA0 : P.real A = 0 := le_antisymm hle measureReal_nonneg
      have hPA0' : P A = 0 := (measureReal_eq_zero_iff).mp hPA0
      have hIA0 : ∫ ω in A, X n ω ∂P = 0 := by rw [setIntegral_measure_zero _ hPA0']
      linarith
    set c : ℝ := (∫ ω in A, X n ω ∂P) / P.real A
    have hquad_nn : 0 ≤ ∫ ω in A, (X n ω - c) ^ 2 ∂P :=
      setIntegral_nonneg hA_meas fun ω _ ↦ sq_nonneg _
    have hquad_eq : ∫ ω in A, (X n ω - c) ^ 2 ∂P =
        (∫ ω in A, (X n ω) ^ 2 ∂P) - 2 * c * (∫ ω in A, X n ω ∂P) + c ^ 2 * P.real A := by
      have hid1 : (fun ω ↦ (X n ω - c) ^ 2) =
          fun ω ↦ ((X n ω) ^ 2 - (2 * c) * X n ω) + c ^ 2 := by
        ext ω
        ring
      have h1 : Integrable (fun ω ↦ (X n ω) ^ 2) (P.restrict A) := hX2_int.integrableOn
      have h2 : Integrable (fun ω ↦ (2 * c) * X n ω) (P.restrict A) :=
        (hX_int.const_mul (2 * c)).integrableOn
      have h3 : Integrable (fun _ : Ω ↦ c ^ 2) (P.restrict A) :=
        integrableOn_const (by finiteness)
      calc
        ∫ ω in A, (X n ω - c) ^ 2 ∂P
            = ∫ ω in A, ((X n ω) ^ 2 - (2 * c) * X n ω) + c ^ 2 ∂P := by rw [hid1]
        _ = (∫ ω in A, ((X n ω) ^ 2 - (2 * c) * X n ω) ∂P) + ∫ _ in A, c ^ 2 ∂P :=
              integral_add (h1.sub h2) h3
        _ = ((∫ ω in A, (X n ω) ^ 2 ∂P) - ∫ ω in A, (2 * c) * X n ω ∂P) +
              ∫ _ in A, c ^ 2 ∂P := by rw [integral_sub h1 h2]
        _ = (∫ ω in A, (X n ω) ^ 2 ∂P) - 2 * c * (∫ ω in A, X n ω ∂P) + c ^ 2 * P.real A := by
              rw [integral_const_mul, setIntegral_const, smul_eq_mul]
              ring
    have hcs : ((m : ℝ) / 2) ^ 2 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A := by
      have h1 : (∫ ω in A, X n ω ∂P) ^ 2 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A := by
        have h2 : 0 ≤ (∫ ω in A, (X n ω) ^ 2 ∂P) * P.real A - (∫ ω in A, X n ω ∂P) ^ 2 := by
          have h3 := mul_nonneg (hquad_eq ▸ hquad_nn) hPA_pos.le
          have hc_mul : c * P.real A = ∫ ω in A, X n ω ∂P := div_mul_cancel₀ _ hPA_pos.ne'
          nlinarith [sq (∫ ω in A, X n ω ∂P)]
        linarith
      exact (pow_le_pow_left₀ (by positivity) hA_ge 2).trans h1
    have hsq_le_tot : ∫ ω in A, (X n ω) ^ 2 ∂P ≤ 3 * (m : ℝ) ^ 2 :=
      (setIntegral_le_integral hX2_int (.of_forall fun _ ↦ sq_nonneg _)).trans_eq hEX2
    have hPA_ge : (1 : ℝ) / 12 ≤ P.real A := by
      have h1 : ((m : ℝ) / 2) ^ 2 ≤ (3 * (m : ℝ) ^ 2) * P.real A :=
        hcs.trans (mul_le_mul_of_nonneg_right hsq_le_tot measureReal_nonneg)
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      nlinarith
    have hY_int : Integrable (Y n) P :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hY_meas n) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
        exact min_le_right _ _)
    calc
      (1 : ℝ) / 24 = (1 / 2) * ((1 : ℝ) / 12) := by norm_num
      _ ≤ (1 / 2) * P.real A := mul_le_mul_of_nonneg_left hPA_ge (by norm_num)
      _ = ∫ _ in A, (1 / 2 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, Y n ω ∂P :=
        setIntegral_mono_on (integrableOn_const (by finiteness)) hY_int.integrableOn hA_meas
          fun ω hω ↦ le_min (by linarith [show (m : ℝ) / 2 < X n ω from hω]) (by norm_num)
      _ ≤ ∫ ω, Y n ω ∂P :=
        setIntegral_le_integral hY_int (.of_forall fun _ ↦ le_min (sq_nonneg _) zero_le_one)
  have h0_ge : (1 : ℝ) / 24 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hY_lim (Eventually.of_forall hY_lower)
  norm_num at h0_ge

end Witnesses

end ProbabilityTheory

end
end
