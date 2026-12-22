module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.HumbertConfluent
public import PaperLib.Probability.Distributions.GammaConvolution
public import TauCeti.Probability.Distributions.Gamma.Cdf

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf

/-!
# Cumulative Distribution Function of Independent Exponential Sums

This module develops the closed-form cumulative distribution function (CDF) and series remainder
bounds for finite convolutions of independent exponential random variables with arbitrary positive
scale parameters `c₀, …, c_{M-1} > 0` (Moschopoulos 1985; Aalo–Piboongungon–Efthymoglou 2005;
Kalyani–Karthik 2012):

1. **Finite Gamma convolution congruence and on-prefix probability**: `finiteGammaConv_congr`,
   `isProbabilityMeasure_finiteGammaConv_on`, and `measureReal_Iio_finiteGammaConv_eq_cdf`.
2. **Global convergence and remainder bound for `Φ₂^(M)(1, …, 1; M + 1; z)`**:
   `lauricellaPhi2_one_nat_succ_summable_norm` and
   `abs_lauricellaPhi2_one_sub_one_le_exp_sub_one`,
   showing `|Φ₂^(M)(1, …, 1; M + 1; z) - 1| ≤ exp (∑ i, |z i|) - 1` for all `z : Fin M → ℝ`.
3. **Monomial Beta interval integral**: `integral_sub_pow_mul_pow`, evaluating
   `∫ z in 0..y, ((y - z)^A / A!) * (z^B / B!) = y^(A + B + 1) / (A + B + 1)!`.
4. **Closed-form CDF and strict positivity**: `cdf_finiteGammaConv_one_eq_lauricellaPhi2`,
   `expSumMeasure`, `cdf_expSumMeasure_eq_lauricellaPhi2`, `measureReal_Iio_expSumMeasure_eq_cdf`,
   `cdf_finiteGammaConv_one_pos`, and `lauricellaPhi2_one_nat_succ_pos_of_nonpos`, together with
   the `M = 1` exponential base case (`cdf_finiteGammaConv_one_one`) and `M = 0` Dirac sharpness
   witness (`cdf_finiteGammaConv_one_zero_at_zero`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.finiteGammaConv_congr`,
  `ProbabilityTheory.isProbabilityMeasure_finiteGammaConv_on`,
  `ProbabilityTheory.measureReal_Iio_finiteGammaConv_eq_cdf`,
  `ProbabilityTheory.measureReal_Iio_finiteGammaConv_one_eq_cdf`.
* `ProbabilityTheory.lauricellaPhi2_one_nat_succ_summable_norm`,
  `ProbabilityTheory.abs_lauricellaPhi2_one_sub_one_le_exp_sub_one`.
* `ProbabilityTheory.integral_sub_pow_mul_pow`.
* `ProbabilityTheory.cdf_finiteGammaConv_one_one`,
  `ProbabilityTheory.cdf_finiteGammaConv_one_eq_lauricellaPhi2`,
  `ProbabilityTheory.expSumMeasure`, `ProbabilityTheory.expSumMeasure_def`,
  `ProbabilityTheory.cdf_expSumMeasure_eq_lauricellaPhi2`,
  `ProbabilityTheory.measureReal_Iio_expSumMeasure_eq_cdf`,
  `ProbabilityTheory.cdf_finiteGammaConv_one_pos`,
  `ProbabilityTheory.lauricellaPhi2_one_nat_succ_pos_of_nonpos`.

## References

* Zheng Shi, Haichuan Ding, Shaodan Ma, Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
  Rayleigh Fading Channels*, arXiv:2209.14767 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Polynomial
open scoped Topology ENNReal NNReal BigOperators Nat Interval

namespace ProbabilityTheory

/-! ### 1. Finite Gamma Convolution Congruence and On-Prefix Probability -/

section GammaConvCongr

/-- Two finite Gamma convolutions `finiteGammaConv N b₁ c₁` and `finiteGammaConv N b₂ c₂`
agree whenever the shape and scale sequences agree on indices `i < N`. -/
theorem finiteGammaConv_congr {N : ℕ} {b₁ b₂ c₁ c₂ : ℕ → ℝ}
    (hb : ∀ i < N, b₁ i = b₂ i) (hc : ∀ i < N, c₁ i = c₂ i) :
    finiteGammaConv N b₁ c₁ = finiteGammaConv N b₂ c₂ := by
  induction N with
  | zero => simp [finiteGammaConv_zero]
  | succ N ih =>
      rw [finiteGammaConv_succ, finiteGammaConv_succ,
        ih (fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hc i (Nat.lt_succ_of_lt hi)),
        hb N (Nat.lt_succ_self N), hc N (Nat.lt_succ_self N)]

/-- `finiteGammaConv N b c` is a probability measure whenever `b i > 0` and `c i > 0` for
every index `i < N`. -/
theorem isProbabilityMeasure_finiteGammaConv_on {N : ℕ} {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) :
    IsProbabilityMeasure (finiteGammaConv N b c) := by
  let b' : ℕ → ℝ := fun i ↦ if i < N then b i else 1
  let c' : ℕ → ℝ := fun i ↦ if i < N then c i else 1
  have hcongr : finiteGammaConv N b c = finiteGammaConv N b' c' :=
    finiteGammaConv_congr (fun i hi ↦ by simp [b', hi]) (fun i hi ↦ by simp [c', hi])
  rw [hcongr]
  refine isProbabilityMeasure_finiteGammaConv N (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i < N <;> simp [b', hi, hb]
  · by_cases hi : i < N <;> simp [c', hi, hc]

/-- For `0 < N` and positive parameters on `i < N`, `cdf (finiteGammaConv N b c) y = 0`
for all `y ≤ 0`. -/
theorem cdf_finiteGammaConv_eq_zero_of_nonpos {N : ℕ} (hN : 0 < N) {b c : ℕ → ℝ}
    (hb : ∀ i < N, 0 < b i) (hc : ∀ i < N, 0 < c i) {y : ℝ} (hy : y ≤ 0) :
    cdf (finiteGammaConv N b c) y = 0 := by
  have _ : IsProbabilityMeasure (finiteGammaConv N b c) :=
    isProbabilityMeasure_finiteGammaConv_on hb hc
  have h0 : (finiteGammaConv N b c) (Iic y) = 0 :=
    measure_mono_null (Iic_subset_Iic.mpr hy) (finiteGammaConv_Iic_zero hN b c)
  rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]

/-- For `0 < M` and positive parameters on `i < M`, the open-ray mass `(Iio y)` of
`finiteGammaConv M b c` equals `cdf (finiteGammaConv M b c) y`. -/
theorem measureReal_Iio_finiteGammaConv_eq_cdf {M : ℕ} (hM : 0 < M) {b c : ℕ → ℝ}
    (hb : ∀ i < M, 0 < b i) (hc : ∀ i < M, 0 < c i) (y : ℝ) :
    (finiteGammaConv M b c).real (Set.Iio y) = cdf (finiteGammaConv M b c) y := by
  have _ : IsProbabilityMeasure (finiteGammaConv M b c) :=
    isProbabilityMeasure_finiteGammaConv_on hb hc
  have _ : NullSingletonClass (finiteGammaConv M b c) :=
    nullSingletonClass_finiteGammaConv hM b c
  exact (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real _ y).symm

/-- Specialization of `measureReal_Iio_finiteGammaConv_eq_cdf` to unit shapes `b = fun _ ↦ 1`. -/
theorem measureReal_Iio_finiteGammaConv_one_eq_cdf {M : ℕ} (hM : 0 < M) {c : ℕ → ℝ}
    (hc : ∀ i < M, 0 < c i) (y : ℝ) :
    (finiteGammaConv M (fun _ ↦ 1) c).real (Set.Iio y) =
      cdf (finiteGammaConv M (fun _ ↦ 1) c) y :=
  measureReal_Iio_finiteGammaConv_eq_cdf hM (fun _ _ ↦ one_pos) hc y

end GammaConvCongr

/-! ### 2. Global Summability and Remainder Bound for $\Phi_2^{(M)}(1, \dots, 1; M + 1; z)$ -/

section LauricellaBound

private lemma factorial_mul_ascPochhammer_natCast_add_one (M k : ℕ) :
    (M ! : ℝ) * (ascPochhammer ℝ k).eval ((M : ℝ) + 1) = ((M + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ascPochhammer_succ_eval, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
      push_cast
      ring

private lemma lauricellaPhi2Coeff_one_nat_succ (M : ℕ) (m : Fin M → ℕ) :
    Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m =
      (M ! : ℝ) / ((M + ∑ i, m i)! : ℝ) := by
  rw [Hypergeometric.lauricellaPhi2Coeff_def]
  simp only [ascPochhammer_eval_one]
  have hprod_ne : (∏ i : Fin M, ((m i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (m i).factorial_ne_zero
  have hpoch := factorial_mul_ascPochhammer_natCast_add_one M (∑ i, m i)
  have hpoch_ne : (ascPochhammer ℝ (∑ i, m i)).eval ((M : ℝ) + 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpoch
    exact absurd hpoch.symm (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [div_eq_div_iff (mul_ne_zero hpoch_ne hprod_ne)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  calc (∏ i : Fin M, ((m i)! : ℝ)) * ((M + ∑ i, m i)! : ℝ)
      = (∏ i : Fin M, ((m i)! : ℝ)) *
          ((M ! : ℝ) * (ascPochhammer ℝ (∑ i, m i)).eval ((M : ℝ) + 1)) := by rw [hpoch]
    _ = (M ! : ℝ) * ((ascPochhammer ℝ (∑ i, m i)).eval ((M : ℝ) + 1) *
          ∏ i : Fin M, ((m i)! : ℝ)) := by ring

private lemma factorial_mul_factorial_le (a b : ℕ) : a ! * b ! ≤ (a + b)! := by
  have h1 : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h2
  calc a ! * b ! = 1 * (a ! * b !) := (one_mul _).symm
    _ ≤ (a + b).choose a * (a ! * b !) := Nat.mul_le_mul_right _ h1
    _ = (a + b)! := by linarith [h2]

private lemma prod_factorial_le_factorial_sum {ι : Type*}
    (s : Finset ι) (m : ι → ℕ) : ∏ i ∈ s, (m i)! ≤ (∑ i ∈ s, m i)! := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc (m i)! * ∏ j ∈ s, (m j)! ≤ (m i)! * (∑ j ∈ s, m j)! :=
            Nat.mul_le_mul_left _ ih
        _ ≤ (m i + ∑ j ∈ s, m j)! := factorial_mul_factorial_le _ _

private lemma lauricellaPhi2Coeff_one_nat_succ_nonneg (M : ℕ) (m : Fin M → ℕ) :
    0 ≤ Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m := by
  rw [lauricellaPhi2Coeff_one_nat_succ]
  positivity

private lemma lauricellaPhi2Coeff_one_nat_succ_le (M : ℕ) (m : Fin M → ℕ) :
    Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m ≤
      1 / ∏ i : Fin M, ((m i)! : ℝ) := by
  rw [lauricellaPhi2Coeff_one_nat_succ]
  have hnat : M ! * ∏ i : Fin M, (m i)! ≤ (M + ∑ i, m i)! := by
    calc M ! * ∏ i : Fin M, (m i)! ≤ M ! * (∑ i, m i)! :=
          Nat.mul_le_mul_left _ (prod_factorial_le_factorial_sum Finset.univ m)
      _ ≤ (M + ∑ i, m i)! := factorial_mul_factorial_le _ _
  have hreal : (M ! : ℝ) * ∏ i : Fin M, ((m i)! : ℝ) ≤ ((M + ∑ i, m i)! : ℝ) := by
    exact_mod_cast hnat
  have hden1 : (0 : ℝ) < ((M + ∑ i, m i)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden2 : (0 : ℝ) < ∏ i : Fin M, ((m i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (m i).factorial_pos
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  exact hreal

private lemma tsum_prod_pi_fin {n : ℕ} (f : Fin n → ℕ → ℝ)
    (hf : ∀ i, Summable (fun k ↦ ‖f i k‖)) :
    Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, f i (m i)‖) ∧
      (∑' m : Fin n → ℕ, ∏ i : Fin n, f i (m i)) = ∏ i : Fin n, ∑' k : ℕ, f i k := by
  induction n with
  | zero =>
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, ?_⟩
      · exact False.elim (hm (Finset.mem_singleton.mpr (Subsingleton.elim m 0)))
      · rw [tsum_eq_single 0 (fun m hm ↦ False.elim (hm (Subsingleton.elim m 0)))]
        simp
  | succ n ih =>
      have ih' := ih (fun i : Fin n ↦ f i.succ) (fun i ↦ hf i.succ)
      let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
      have hprod_eq (p : ℕ × (Fin n → ℕ)) :
          (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
        dsimp [e]
        rw [Fin.prod_univ_succ]
        rfl
      have hnorm_sum :
          Summable (fun p : ℕ × (Fin n → ℕ) ↦ ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) := by
        refine ((hf 0).mul_of_nonneg ih'.1 (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
        rw [norm_mul]
      have hsum_e : Summable (fun m : Fin (n + 1) → ℕ ↦ ‖∏ i : Fin (n + 1), f i (m i)‖) := by
        rw [← e.summable_iff]
        exact hnorm_sum.congr fun p ↦ by dsimp; rw [hprod_eq p]
      refine ⟨hsum_e, ?_⟩
      rw [← e.tsum_eq]
      have hcongr :
          (∑' p : ℕ × (Fin n → ℕ), ∏ i : Fin (n + 1), f i (e p i)) =
            ∑' p : ℕ × (Fin n → ℕ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
        tsum_congr hprod_eq
      have hval_sum :
          Summable (fun p : ℕ × (Fin n → ℕ) ↦ f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) :=
        hnorm_sum.of_norm
      rw [hcongr,
        hval_sum.tsum_prod' (fun k ↦ hval_sum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
      simp_rw [tsum_mul_left, tsum_mul_right, ih'.2]
      rw [Fin.prod_univ_succ]

private lemma summable_pi_pow_div_factorial (M : ℕ) (z : Fin M → ℝ) :
    Summable (fun m : Fin M → ℕ ↦ ∏ i : Fin M, |z i| ^ m i / ((m i)! : ℝ)) ∧
      (∑' m : Fin M → ℕ, ∏ i : Fin M, |z i| ^ m i / ((m i)! : ℝ)) =
        Real.exp (∑ i : Fin M, |z i|) := by
  let f : Fin M → ℕ → ℝ := fun i k ↦ |z i| ^ k / (k ! : ℝ)
  have hf_nn (i : Fin M) (k : ℕ) : 0 ≤ f i k := by dsimp [f]; positivity
  have hf_norm (i : Fin M) : Summable (fun k ↦ ‖f i k‖) := by
    refine (Real.summable_pow_div_factorial |z i|).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (hf_nn i k)]
  have hpi := tsum_prod_pi_fin f hf_norm
  have hsumm : Summable (fun m : Fin M → ℕ ↦ ∏ i : Fin M, f i (m i)) := by
    refine hpi.1.congr fun m ↦ ?_
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hf_nn i (m i))]
  refine ⟨hsumm, ?_⟩
  rw [hpi.2, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_eq_exp_ℝ]
  simpa only [f, div_eq_inv_mul, smul_eq_mul] using
    (NormedSpace.expSeries_div_hasSum_exp |z i|).tsum_eq

private lemma norm_lauricellaPhi2_one_term_le (M : ℕ) (z : Fin M → ℝ) (m : Fin M → ℕ) :
    ‖Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m *
        ∏ i : Fin M, z i ^ m i‖ ≤
      ∏ i : Fin M, |z i| ^ m i / ((m i)! : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (lauricellaPhi2Coeff_one_nat_succ_nonneg M m),
    Finset.abs_prod]
  simp_rw [abs_pow]
  calc Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m *
        ∏ i : Fin M, |z i| ^ m i
      ≤ (1 / ∏ i : Fin M, ((m i)! : ℝ)) * ∏ i : Fin M, |z i| ^ m i :=
        mul_le_mul_of_nonneg_right (lauricellaPhi2Coeff_one_nat_succ_le M m)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    _ = ∏ i : Fin M, |z i| ^ m i / ((m i)! : ℝ) := by
        rw [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [inv_mul_eq_div]

/-- **Global norm-summability of `Φ₂^(M)(1, …, 1; M + 1; z)`**: the multivariate series defining
`lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1) z` converges absolutely for all `z : Fin M → ℝ`.
-/
theorem lauricellaPhi2_one_nat_succ_summable_norm (M : ℕ) (z : Fin M → ℝ) :
    Summable (fun m : Fin M → ℕ ↦
      ‖Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m *
        ∏ i, z i ^ m i‖) :=
  (summable_pi_pow_div_factorial M z).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_lauricellaPhi2_one_term_le M z)

/-- **Uniform remainder bound for `Φ₂^(M)(1, …, 1; M + 1; z)`**: for all `M : ℕ` and
`z : Fin M → ℝ`, `|Φ₂^(M)(1, …, 1; M + 1; z) - 1| ≤ exp (∑ i, |z i|) - 1`. -/
theorem abs_lauricellaPhi2_one_sub_one_le_exp_sub_one (M : ℕ) (z : Fin M → ℝ) :
    |Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1) z - 1| ≤
      Real.exp (∑ i : Fin M, |z i|) - 1 := by
  let f : (Fin M → ℕ) → ℝ := fun m ↦
    Hypergeometric.lauricellaPhi2Coeff (fun _ ↦ (1 : ℝ)) ((M : ℝ) + 1) m * ∏ i, z i ^ m i
  let g : (Fin M → ℕ) → ℝ := fun m ↦ ∏ i : Fin M, |z i| ^ m i / ((m i)! : ℝ)
  let d : (Fin M → ℕ) → ℝ := fun m ↦ if m = 0 then 1 else 0
  have hf_sum : Summable f := (lauricellaPhi2_one_nat_succ_summable_norm M z).of_norm
  have hg_pair := summable_pi_pow_div_factorial M z
  have hg_sum : Summable g := hg_pair.1
  have hd_sum : Summable d := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    simp [d, hm]
  have hd_tsum : ∑' m, d m = 1 := by simp [d, tsum_ite_eq]
  have hf_sub : Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1) z - 1 =
      ∑' m, (f m - d m) := by
    rw [Hypergeometric.lauricellaPhi2_def, hf_sum.tsum_sub hd_sum, hd_tsum]
  have hg_sub : Real.exp (∑ i : Fin M, |z i|) - 1 = ∑' m, (g m - d m) := by
    rw [← hg_pair.2, hg_sum.tsum_sub hd_sum, hd_tsum]
  have hle_term (m : Fin M → ℕ) : ‖f m - d m‖ ≤ g m - d m := by
    by_cases hm : m = 0
    · subst hm
      simp [f, g, d]
    · simp only [d, ite_eq_right_iff.mpr fun h ↦ absurd h hm, sub_zero]
      exact norm_lauricellaPhi2_one_term_le M z m
  have hsub_sum : Summable (fun m ↦ g m - d m) := hg_sum.sub hd_sum
  have hnorm_sum : Summable (fun m ↦ ‖f m - d m‖) :=
    hsub_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_term
  rw [hf_sub, hg_sub, ← Real.norm_eq_abs]
  calc ‖∑' m, (f m - d m)‖ ≤ ∑' m, ‖f m - d m‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m, (g m - d m) := hnorm_sum.tsum_le_tsum hle_term hsub_sum

end LauricellaBound

/-! ### 3. Monomial Beta Interval Integral -/

section MonomialBetaIntegral

private lemma integral_sub_pow_mul_pow_step (A B : ℕ) (y : ℝ) :
    ∫ z in (0 : ℝ)..y, ((y - z) ^ A / (A ! : ℝ)) * (z ^ (B + 1) / ((B + 1)! : ℝ)) =
      ∫ z in (0 : ℝ)..y, ((y - z) ^ (A + 1) / ((A + 1)! : ℝ)) * (z ^ B / (B ! : ℝ)) := by
  let P : ℝ → ℝ := fun z ↦
    ((y - z) ^ (A + 1) / ((A + 1)! : ℝ)) * (z ^ (B + 1) / ((B + 1)! : ℝ))
  let F1 : ℝ → ℝ := fun z ↦ ((y - z) ^ A / (A ! : ℝ)) * (z ^ (B + 1) / ((B + 1)! : ℝ))
  let F2 : ℝ → ℝ := fun z ↦ ((y - z) ^ (A + 1) / ((A + 1)! : ℝ)) * (z ^ B / (B ! : ℝ))
  have hP_deriv (z : ℝ) : HasDerivAt P ((-F1 + F2) z) z := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (y - u) ^ (A + 1) / ((A + 1)! : ℝ))
        (-((y - z) ^ A / (A ! : ℝ))) z := by
      have hsub : HasDerivAt (fun u : ℝ ↦ y - u) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub y
      refine ((hsub.pow (A + 1)).div_const ((A + 1)! : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hA_ne : (A ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.factorial_ne_zero
      have hA1_ne : ((A : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hA_ne, hA1_ne]
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (B + 1) / ((B + 1)! : ℝ))
        (z ^ B / (B ! : ℝ)) z := by
      refine ((hasDerivAt_pow (B + 1) z).div_const ((B + 1)! : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hB_ne : (B ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr B.factorial_ne_zero
      have hB1_ne : ((B : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hB_ne, hB1_ne]
    refine (h1.mul h2).congr_deriv ?_
    dsimp [F1, F2]
    ring
  have hint1 : IntervalIntegrable F1 volume 0 y :=
    (by fun_prop : Continuous F1).intervalIntegrable 0 y
  have hint2 : IntervalIntegrable F2 volume 0 y :=
    (by fun_prop : Continuous F2).intervalIntegrable 0 y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hP_deriv z)
    (hint1.neg.add hint2)
  have hPy : P y - P 0 = 0 := by
    dsimp [P]
    rw [sub_self, zero_pow (Nat.succ_ne_zero A), zero_pow (Nat.succ_ne_zero B)]
    ring
  have hadd : (∫ z in (0 : ℝ)..y, (-F1 + F2) z) =
      (∫ z in (0 : ℝ)..y, (-F1) z) + ∫ z in (0 : ℝ)..y, F2 z :=
    intervalIntegral.integral_add hint1.neg hint2
  have hneg : (∫ z in (0 : ℝ)..y, (-F1) z) = -∫ z in (0 : ℝ)..y, F1 z :=
    intervalIntegral.integral_neg
  rw [hPy, hadd, hneg] at hftc
  exact sub_eq_zero.mp (by linarith)

/-- **Monomial Beta interval integral**: for all `A B : ℕ` and `y : ℝ`,
`∫ z in 0..y, ((y - z)^A / A!) * (z^B / B!) = y^(A + B + 1) / (A + B + 1)!`. -/
theorem integral_sub_pow_mul_pow (A B : ℕ) (y : ℝ) :
    ∫ z in (0 : ℝ)..y, ((y - z) ^ A / (A ! : ℝ)) * (z ^ B / (B ! : ℝ)) =
      y ^ (A + B + 1) / ((A + B + 1)! : ℝ) := by
  induction B generalizing A with
  | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
      have hsub :
          ∫ z in (0 : ℝ)..y, (y - z) ^ A / (A ! : ℝ) =
            ∫ u in (0 : ℝ)..y, u ^ A / (A ! : ℝ) := by
        simpa only [sub_zero, sub_self] using
          intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
            (fun u : ℝ ↦ u ^ A / (A ! : ℝ)) y
      rw [hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero A),
        sub_zero, Nat.factorial_succ]
      push_cast
      have hA_ne : (A ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr A.factorial_ne_zero
      have hA1_ne : ((A : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hA_ne, hA1_ne]
  | succ B ih =>
      rw [integral_sub_pow_mul_pow_step A B y, ih (A + 1),
        show A + 1 + B + 1 = A + (B + 1) + 1 by omega]

end MonomialBetaIntegral

/-! ### 4. Closed-Form CDF of Independent Exponential Sums -/

section ExponentialSumCdf

/-- At `M = 0`, `finiteGammaConv 0 b c` is the Dirac mass at `0`, whose CDF is the step
function `if 0 ≤ y then 1 else 0`. -/
theorem cdf_finiteGammaConv_zero (b c : ℕ → ℝ) (y : ℝ) :
    cdf (finiteGammaConv 0 b c) y = if 0 ≤ y then 1 else 0 := by
  rw [finiteGammaConv_zero, cdf_eq_real, measureReal_def]
  by_cases hy : 0 ≤ y <;> simp [Measure.dirac_apply' _ measurableSet_Iic, hy]

/-- **Sharpness witness at `M = 0`**: `cdf (finiteGammaConv 0 (fun _ ↦ 1) c) 0 = 1 ≠ 0`,
showing that the strict positivity `0 < M` cannot be dropped in `cdf_finiteGammaConv_one_pos` or
in `cdf_finiteGammaConv_one_eq_lauricellaPhi2` at `y = 0`. -/
theorem cdf_finiteGammaConv_one_zero_at_zero (c : ℕ → ℝ) :
    cdf (finiteGammaConv 0 (fun _ ↦ 1) c) 0 = 1 := by
  rw [cdf_finiteGammaConv_zero]
  simp

/-- **Base case `M = 1`**: for `0 < c 0`, the CDF of `finiteGammaConv 1 (fun _ ↦ 1) c` is the
exponential CDF `if 0 ≤ y then 1 - exp (-(y / c 0)) else 0`. -/
theorem cdf_finiteGammaConv_one_one {c : ℕ → ℝ} (hc : 0 < c 0) (y : ℝ) :
    cdf (finiteGammaConv 1 (fun _ ↦ 1) c) y =
      if 0 ≤ y then 1 - Real.exp (-(y / c 0)) else 0 := by
  rw [finiteGammaConv_one, gammaScaleMeasure_def,
    TauCeti.Probability.cdf_gammaMeasure_eq one_pos (inv_pos.mpr hc)]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h,
      TauCeti.regularizedGamma_one (mul_nonneg (inv_pos.mpr hc).le hy), inv_mul_eq_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right 1
        (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc).le (not_le.mp hy).le)]

private lemma one_sub_exp_neg_eq (u : ℝ) :
    1 - Real.exp (-u) = u * ∑' k : ℕ, (-u) ^ k / ((k + 1)! : ℝ) := by
  have hexp : Real.exp (-u) = ∑' n : ℕ, (-u) ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      (NormedSpace.expSeries_div_hasSum_exp (-u)).tsum_eq.symm
  have hsplit := (Real.summable_pow_div_factorial (-u)).tsum_eq_zero_add
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
  rw [hexp, hsplit,
    show 1 - (1 + ∑' k : ℕ, (-u) ^ (k + 1) / ((k + 1)! : ℝ)) =
      -∑' k : ℕ, (-u) ^ (k + 1) / ((k + 1)! : ℝ) by ring,
    ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ']
  ring

private lemma cdf_finiteGammaConv_one_eq_lauricellaPhi2_aux {M : ℕ} (hM : 0 < M)
    {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) {y : ℝ} (hy : 0 ≤ y) :
    cdf (finiteGammaConv M (fun _ ↦ 1) c) y =
      (y ^ M / ((∏ i ∈ Finset.range M, c i) * (M ! : ℝ))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun i : Fin M ↦ -(y / c i)) := by
  induction M, hM using Nat.le_induction generalizing y with
  | base =>
      rw [cdf_finiteGammaConv_one_one (hc 0), ite_eq_left_iff.mpr fun h ↦ absurd hy h,
        Finset.prod_range_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
        Hypergeometric.lauricellaPhi2_def, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq,
        one_sub_exp_neg_eq (y / c 0)]
      congr 1
      refine tsum_congr fun k ↦ ?_
      have hcoeff :
          Hypergeometric.lauricellaPhi2Coeff (fun _ : Fin 1 ↦ (1 : ℝ)) (1 + 1)
            ((Equiv.funUnique (Fin 1) ℕ).symm k) = 1 / ((k + 1)! : ℝ) := by
        simpa [Equiv.funUnique_symm_apply, add_comm] using
          lauricellaPhi2Coeff_one_nat_succ 1 ((Equiv.funUnique (Fin 1) ℕ).symm k)
      rw [hcoeff]
      simp [Equiv.funUnique_symm_apply, div_eq_mul_inv, mul_comm]
  | succ M hM ih =>
      have _ : IsProbabilityMeasure (finiteGammaConv M (fun _ ↦ 1) c) :=
        isProbabilityMeasure_finiteGammaConv M (fun _ ↦ one_pos) hc
      have _ : IsProbabilityMeasure (gammaScaleMeasure 1 (c M)) :=
        isProbabilityMeasure_gammaScaleMeasure one_pos (hc M)
      have _ : IsProbabilityMeasure (expMeasure (c M)⁻¹) :=
        isProbabilityMeasure_expMeasure (inv_pos.mpr (hc M))
      have hconv :
          cdf (finiteGammaConv (M + 1) (fun _ ↦ 1) c) y =
            ∫ z in (0 : ℝ)..y,
              cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z) *
                ((c M)⁻¹ * Real.exp (-(z / c M))) := by
        rw [finiteGammaConv_succ, Measure.conv_comm, Measure.cdf_conv,
          gammaScaleMeasure_one_eq_expMeasure,
          TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.mpr (hc M))]
        let g : ℝ → ℝ := fun z ↦
          ((c M)⁻¹ * Real.exp (-((c M)⁻¹ * z))) *
            cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z)
        have hg_exp :
            Integrable (fun z ↦ cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z))
              (expMeasure (c M)⁻¹) := by
          refine Integrable.of_bound
            ((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)
              ).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
          exact cdf_le_one _ _
        have hg_int : IntegrableOn g (Ioi 0) :=
          (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi
            (inv_pos.mpr (hc M)) _).mp hg_exp
        have hsplit :
            (∫ z in Ioi (0 : ℝ), g z) =
              (∫ z in Ioc 0 y, g z) + ∫ z in Ioi y, g z := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hy,
            setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
              (hg_int.mono_set (Set.Ioc_subset_Ioi_self))
              (hg_int.mono_set (Set.Ioi_subset_Ioi hy))]
        have htail : ∫ z in Ioi y, g z = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
          have h0 : cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z) = 0 :=
            cdf_finiteGammaConv_eq_zero_of_nonpos hM (fun _ _ ↦ one_pos) (fun i _ ↦ hc i)
              (by linarith [hz.out])
          simp [g, h0]
        rw [show (∫ z in Ioi (0 : ℝ),
            ((c M)⁻¹ * Real.exp (-((c M)⁻¹ * z))) •
              cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z)) = ∫ z in Ioi (0 : ℝ), g z from rfl,
          hsplit, htail, add_zero, ← intervalIntegral.integral_of_le hy]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        dsimp [g]
        rw [inv_mul_eq_div]
        ring
      rw [hconv]
      let C : (Fin M → ℕ) × ℕ → ℝ := fun p ↦
        (∏ i ∈ Finset.range (M + 1), c i)⁻¹ *
          (∏ i : Fin M, (-(c i)⁻¹) ^ p.1 i) * (-(c M)⁻¹) ^ p.2
      let F : (Fin M → ℕ) × ℕ → ℝ → ℝ := fun p z ↦
        C p * (((y - z) ^ (M + ∑ i, p.1 i) / ((M + ∑ i, p.1 i)! : ℝ)) *
          (z ^ p.2 / (p.2 ! : ℝ)))
      let B : (Fin M → ℕ) × ℕ → ℝ := fun p ↦
        (∏ i ∈ Finset.range (M + 1), c i)⁻¹ * y ^ M *
          (∏ i : Fin M, (y / c i) ^ p.1 i / ((p.1 i)! : ℝ)) *
          ((y / c M) ^ p.2 / (p.2 ! : ℝ))
      have hF_eq (z : ℝ) (hz : z ∈ Set.uIcc (0 : ℝ) y) :
          cdf (finiteGammaConv M (fun _ ↦ 1) c) (y - z) *
              ((c M)⁻¹ * Real.exp (-(z / c M))) =
            ∑' p : (Fin M → ℕ) × ℕ, F p z := by
        rw [Set.uIcc_of_le hy] at hz
        rw [ih (sub_nonneg.mpr hz.2), Hypergeometric.lauricellaPhi2_def]
        have hexp : Real.exp (-(z / c M)) = ∑' k : ℕ, (-(z / c M)) ^ k / (k ! : ℝ) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa only [div_eq_inv_mul, smul_eq_mul] using
            (NormedSpace.expSeries_div_hasSum_exp (-(z / c M))).tsum_eq.symm
        let u : (Fin M → ℕ) → ℝ := fun m ↦
          Hypergeometric.lauricellaPhi2Coeff (fun _ : Fin M ↦ (1 : ℝ)) ((M : ℝ) + 1) m *
            ∏ i : Fin M, (-((y - z) / c i)) ^ m i
        let v : ℕ → ℝ := fun k ↦ (-(z / c M)) ^ k / (k ! : ℝ)
        have hu_sum : Summable (fun m ↦ ‖u m‖) :=
          lauricellaPhi2_one_nat_succ_summable_norm M _
        have hv_sum : Summable (fun k ↦ ‖v k‖) := by
          refine (Real.summable_pow_div_factorial |-(z / c M)|).congr fun k ↦ ?_
          have hk : 0 < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hk]
        have hmul := tsum_mul_tsum_of_summable_norm hu_sum hv_sum
        change _ * (∑' m, u m) * ((c M)⁻¹ * Real.exp (-(z / c M))) = _
        rw [hexp,
          show ((y - z) ^ M / ((∏ i ∈ Finset.range M, c i) * (M ! : ℝ))) *
              (∑' m, u m) * ((c M)⁻¹ * (∑' k, v k)) =
            ((y - z) ^ M / ((∏ i ∈ Finset.range M, c i) * (M ! : ℝ)) * (c M)⁻¹) *
              ((∑' m, u m) * (∑' k, v k)) by ring,
          hmul, ← tsum_mul_left]
        refine tsum_congr fun ⟨m, k⟩ ↦ ?_
        dsimp only [F, C, u, v]
        rw [lauricellaPhi2Coeff_one_nat_succ]
        have hM_ne : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
        have hprod_split :
            ∏ i : Fin M, (-((y - z) / c i)) ^ m i =
              (∏ i : Fin M, (-(c i)⁻¹) ^ m i) * (y - z) ^ (∑ i : Fin M, m i) := by
          have hterm (i : Fin M) :
              (-((y - z) / c i)) ^ m i = (-(c i)⁻¹) ^ m i * (y - z) ^ m i := by
            rw [show -((y - z) / c i) = -(c i)⁻¹ * (y - z) by ring, mul_pow]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hz_pow : (-(z / c M)) ^ k = (-(c M)⁻¹) ^ k * z ^ k := by
          rw [show -(z / c M) = -(c M)⁻¹ * z by ring, mul_pow]
        rw [hprod_split, hz_pow, Finset.prod_range_succ, pow_add]
        simp only [div_eq_mul_inv, mul_inv]
        calc (y - z) ^ M * ((∏ x ∈ Finset.range M, c x)⁻¹ * (M ! : ℝ)⁻¹) * (c M)⁻¹ *
              ((M ! : ℝ) * ((M + ∑ i, m i)! : ℝ)⁻¹ *
                ((∏ i : Fin M, (-(c i)⁻¹) ^ m i) * (y - z) ^ (∑ i, m i)) *
                ((-(c M)⁻¹) ^ k * z ^ k * (k ! : ℝ)⁻¹))
            = ((M ! : ℝ) * (M ! : ℝ)⁻¹) *
                ((∏ x ∈ Finset.range M, c x)⁻¹ * (c M)⁻¹ *
                  (∏ i : Fin M, (-(c i)⁻¹) ^ m i) * (-(c M)⁻¹) ^ k *
                  ((y - z) ^ M * (y - z) ^ (∑ i, m i) * ((M + ∑ i, m i)! : ℝ)⁻¹ *
                    (z ^ k * (k ! : ℝ)⁻¹))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hM_ne, one_mul]
      have hF_bound (p : (Fin M → ℕ) × ℕ) (z : ℝ) (hz : z ∈ Ι (0 : ℝ) y) :
          ‖F p z‖ ≤ B p := by
        rw [Set.uIoc_of_le hy] at hz
        have hz0 : 0 ≤ z := hz.1.le
        have hzy : z ≤ y := hz.2
        have hyz0 : 0 ≤ y - z := sub_nonneg.mpr hzy
        have h_yz_le : y - z ≤ y := by linarith
        have hprod_pos : 0 < ∏ i ∈ Finset.range (M + 1), c i :=
          Finset.prod_pos fun i _ ↦ hc i
        have hm_fac : ∏ i : Fin M, ((p.1 i)! : ℝ) ≤ ((M + ∑ i, p.1 i)! : ℝ) := by
          have hle1 : ∏ i : Fin M, (p.1 i)! ≤ (∑ i, p.1 i)! :=
            prod_factorial_le_factorial_sum Finset.univ p.1
          have hle2 : (∑ i, p.1 i)! ≤ (M + ∑ i, p.1 i)! :=
            Nat.factorial_le (Nat.le_add_left _ _)
          exact_mod_cast hle1.trans hle2
        have hprod_m_pos : 0 < ∏ i : Fin M, ((p.1 i)! : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (p.1 i).factorial_pos
        have hk_pos : 0 < (p.2 ! : ℝ) := Nat.cast_pos.mpr p.2.factorial_pos
        have hM_sum_pos : 0 < ((M + ∑ i, p.1 i)! : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        dsimp only [F, C, B]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hprod_pos), Finset.abs_prod, abs_pow,
          abs_of_nonneg (div_nonneg (pow_nonneg hyz0 _) hM_sum_pos.le),
          abs_of_nonneg (div_nonneg (pow_nonneg hz0 _) hk_pos.le)]
        have hci_abs (i : Fin M) : |(-(c i)⁻¹) ^ p.1 i| = (c i)⁻¹ ^ p.1 i := by
          rw [abs_pow, abs_neg, abs_of_pos (inv_pos.mpr (hc i))]
        have hcM_abs : |-(c M)⁻¹| ^ p.2 = (c M)⁻¹ ^ p.2 := by
          rw [abs_neg, abs_of_pos (inv_pos.mpr (hc M))]
        simp_rw [hci_abs, hcM_abs]
        have hpow_yz : (y - z) ^ (M + ∑ i, p.1 i) ≤ y ^ (M + ∑ i, p.1 i) :=
          pow_le_pow_left₀ hyz0 h_yz_le _
        have hpow_z : z ^ p.2 ≤ y ^ p.2 := pow_le_pow_left₀ hz0 hzy _
        have hpre_nn :
            0 ≤ (∏ x ∈ Finset.range (M + 1), c x)⁻¹ *
              (∏ i : Fin M, (c i)⁻¹ ^ p.1 i) * (c M)⁻¹ ^ p.2 :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hprod_pos.le)
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr (hc i).le) _))
            (pow_nonneg (inv_nonneg.mpr (hc M).le) _)
        calc (∏ x ∈ Finset.range (M + 1), c x)⁻¹ * (∏ i : Fin M, (c i)⁻¹ ^ p.1 i) *
              (c M)⁻¹ ^ p.2 *
              (((y - z) ^ (M + ∑ i, p.1 i) / ((M + ∑ i, p.1 i)! : ℝ)) *
                (z ^ p.2 / (p.2 ! : ℝ)))
            ≤ (∏ x ∈ Finset.range (M + 1), c x)⁻¹ * (∏ i : Fin M, (c i)⁻¹ ^ p.1 i) *
                (c M)⁻¹ ^ p.2 *
                ((y ^ (M + ∑ i, p.1 i) / ∏ i, ((p.1 i)! : ℝ)) * (y ^ p.2 / (p.2 ! : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div₀ (pow_nonneg hy _ ) hpow_yz
                hprod_m_pos hm_fac) (div_le_div_of_nonneg_right hpow_z hk_pos.le)
                (div_nonneg (pow_nonneg hz0 _) hk_pos.le)
                (div_nonneg (pow_nonneg hy _) hprod_m_pos.le)) hpre_nn
          _ = (∏ x ∈ Finset.range (M + 1), c x)⁻¹ * y ^ M *
                (∏ i : Fin M, (y / c i) ^ p.1 i / ((p.1 i)! : ℝ)) *
                ((y / c M) ^ p.2 / (p.2 ! : ℝ)) := by
              have hy_split :
                  y ^ (M + ∑ i, p.1 i) = y ^ M * ∏ i : Fin M, y ^ p.1 i := by
                rw [pow_add, Finset.prod_pow_eq_pow_sum]
              rw [hy_split]
              have hdiv_prod :
                  (∏ i : Fin M, (c i)⁻¹ ^ p.1 i) *
                      ((∏ i : Fin M, y ^ p.1 i) / ∏ i : Fin M, ((p.1 i)! : ℝ)) =
                    ∏ i : Fin M, (y / c i) ^ p.1 i / ((p.1 i)! : ℝ) := by
                rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_left_comm,
                  ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                rw [div_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                  mul_comm (y ^ p.1 i)]
              rw [div_pow]
              calc (∏ x ∈ Finset.range (M + 1), c x)⁻¹ * (∏ i : Fin M, (c i)⁻¹ ^ p.1 i) *
                    (c M)⁻¹ ^ p.2 *
                    (y ^ M * (∏ i, y ^ p.1 i) / (∏ i, ((p.1 i)! : ℝ)) *
                      (y ^ p.2 / (p.2 ! : ℝ)))
                  = (∏ x ∈ Finset.range (M + 1), c x)⁻¹ * y ^ M *
                      ((∏ i : Fin M, (c i)⁻¹ ^ p.1 i) *
                        ((∏ i, y ^ p.1 i) / ∏ i, ((p.1 i)! : ℝ))) *
                      ((y ^ p.2 * (c M)⁻¹ ^ p.2) / (p.2 ! : ℝ)) := by ring
                _ = _ := by rw [hdiv_prod, inv_pow, ← div_eq_mul_inv]
      have hB_sum : Summable B := by
        have h1 :
            Summable (fun m : Fin M → ℕ ↦
              (∏ i ∈ Finset.range (M + 1), c i)⁻¹ * y ^ M *
                ∏ i : Fin M, (y / c i) ^ m i / ((m i)! : ℝ)) := by
          have hpi := (summable_pi_pow_div_factorial M (fun i ↦ y / c i)).1
          refine (hpi.mul_left ((∏ i ∈ Finset.range (M + 1), c i)⁻¹ * y ^ M)).congr fun m ↦ ?_
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [abs_of_nonneg (div_nonneg hy (hc i).le)]
        have h2 : Summable (fun k : ℕ ↦ (y / c M) ^ k / (k ! : ℝ)) :=
          Real.summable_pow_div_factorial (y / c M)
        have h1_nn : ∀ m : Fin M → ℕ,
            0 ≤ (∏ i ∈ Finset.range (M + 1), c i)⁻¹ * y ^ M *
              ∏ i : Fin M, (y / c i) ^ m i / ((m i)! : ℝ) := fun m ↦
          mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ (hc i).le))
              (pow_nonneg hy M))
            (Finset.prod_nonneg fun i _ ↦
              div_nonneg (pow_nonneg (div_nonneg hy (hc i).le) _) (Nat.cast_nonneg _))
        have h2_nn : ∀ k : ℕ, 0 ≤ (y / c M) ^ k / (k ! : ℝ) := fun k ↦
          div_nonneg (pow_nonneg (div_nonneg hy (hc M).le) k) (Nat.cast_nonneg _)
        exact (h1.mul_of_nonneg h2 h1_nn h2_nn).congr fun _ ↦ rfl
      have hF_cont (p : (Fin M → ℕ) × ℕ) : Continuous (F p) := by
        dsimp [F]
        fun_prop
      have htsum_int :
          (∑' p : (Fin M → ℕ) × ℕ, ∫ z in (0 : ℝ)..y, F p z) =
            ∫ z in (0 : ℝ)..y, ∑' p : (Fin M → ℕ) × ℕ, F p z :=
        (intervalIntegral.hasSum_integral_of_dominated_convergence (fun p _ ↦ B p)
          (fun p ↦ (hF_cont p).aestronglyMeasurable)
          (fun p ↦ ae_of_all _ (hF_bound p))
          (ae_of_all _ fun _ _ ↦ hB_sum)
          intervalIntegrable_const
          (ae_of_all _ fun z hz ↦
            (Summable.of_norm (hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              fun p ↦ hF_bound p z hz)).hasSum)).tsum_eq
      rw [intervalIntegral.integral_congr hF_eq, ← htsum_int]
      have hterm_int (p : (Fin M → ℕ) × ℕ) :
          ∫ z in (0 : ℝ)..y, F p z =
            (y ^ (M + 1) / ((∏ i ∈ Finset.range (M + 1), c i) * ((M + 1)! : ℝ))) *
              (Hypergeometric.lauricellaPhi2Coeff (fun _ : Fin (M + 1) ↦ (1 : ℝ))
                  (((M + 1 : ℕ) : ℝ) + 1) (Fin.snoc p.1 p.2) *
                ∏ i : Fin (M + 1), (-(y / c i)) ^ (Fin.snoc p.1 p.2 i)) := by
        dsimp only [F]
        rw [intervalIntegral.integral_const_mul,
          integral_sub_pow_mul_pow (M + ∑ i, p.1 i) p.2 y,
          lauricellaPhi2Coeff_one_nat_succ (M + 1) (Fin.snoc p.1 p.2),
          Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        have hM1_ne : ((M + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
        have hprod_y :
            (∏ i : Fin M, (-(y / c i)) ^ p.1 i) * (-(y / c M)) ^ p.2 =
              (∏ i : Fin M, (-(c i)⁻¹) ^ p.1 i) * (-(c M)⁻¹) ^ p.2 *
                y ^ (∑ i : Fin M, p.1 i + p.2) := by
          have hterm (i : Fin M) :
              (-(y / c i)) ^ p.1 i = (-(c i)⁻¹) ^ p.1 i * y ^ p.1 i := by
            rw [show -(y / c i) = -(c i)⁻¹ * y by ring, mul_pow]
          have hlast : (-(y / c M)) ^ p.2 = (-(c M)⁻¹) ^ p.2 * y ^ p.2 := by
            rw [show -(y / c M) = -(c M)⁻¹ * y by ring, mul_pow]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hlast]
          rw [pow_add]
          ring
        rw [hprod_y]
        dsimp only [C]
        rw [show M + ∑ i, p.1 i + p.2 + 1 = (M + 1) + (∑ i, p.1 i + p.2) by omega,
          pow_add y (M + 1) (∑ i, p.1 i + p.2)]
        field_simp [hM1_ne]
      simp_rw [hterm_int, tsum_mul_left]
      congr 1
      let e : ((Fin M → ℕ) × ℕ) ≃ (Fin (M + 1) → ℕ) :=
        (Equiv.prodComm (Fin M → ℕ) ℕ).trans (Fin.snocEquiv (fun _ : Fin (M + 1) ↦ ℕ))
      rw [Hypergeometric.lauricellaPhi2_def, ← e.tsum_eq]
      refine tsum_congr fun p ↦ ?_
      have he : e p = Fin.snoc p.1 p.2 := rfl
      rw [he]

/-- **Closed-form CDF of independent exponential sums** (Moschopoulos 1985;
Aalo–Piboongungon–Efthymoglou 2005; Kalyani–Karthik 2012): for `M > 0`, positive scales
`c₀, …, c_{M-1} > 0`, and `y ≥ 0`,
`cdf (finiteGammaConv M (fun _ ↦ 1) c) y =`
`(y^M / (∏_{i<M} c i * M!)) * Φ₂^(M)(1, …, 1; M + 1; -y/c)`.
-/
theorem cdf_finiteGammaConv_one_eq_lauricellaPhi2 {M : ℕ} (hM : 0 < M)
    {c : ℕ → ℝ} (hc : ∀ i < M, 0 < c i) {y : ℝ} (hy : 0 ≤ y) :
    cdf (finiteGammaConv M (fun _ ↦ 1) c) y =
      (y ^ M / ((∏ i ∈ Finset.range M, c i) * (M ! : ℝ))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun i : Fin M ↦ -(y / c i)) := by
  let c' : ℕ → ℝ := fun i ↦ if i < M then c i else 1
  have hc' : ∀ i, 0 < c' i := fun i ↦ by
    by_cases hi : i < M <;> simp [c', hi, hc]
  have hcongr : finiteGammaConv M (fun _ ↦ 1) c = finiteGammaConv M (fun _ ↦ 1) c' :=
    finiteGammaConv_congr (fun _ _ ↦ rfl) fun i hi ↦ by simp [c', hi]
  have hprod : ∏ i ∈ Finset.range M, c' i = ∏ i ∈ Finset.range M, c i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [c', Finset.mem_range.mp hi]
  have hvec : (fun i : Fin M ↦ -(y / c' i)) = fun i : Fin M ↦ -(y / c i) :=
    funext fun i ↦ by simp [c', i.isLt]
  rw [hcongr, cdf_finiteGammaConv_one_eq_lauricellaPhi2_aux hM hc' hy, hprod, hvec]

/-- Law of the finite independent sum `∑_{i : Fin M} X_i` where `X_i ~ Exp(rate = (c i)⁻¹)`
with positive mean scales `c : Fin M → ℝ`. -/
def expSumMeasure {M : ℕ} (c : Fin M → ℝ) : Measure ℝ :=
  finiteGammaConv M (fun _ ↦ 1) (fun i ↦ if hi : i < M then c ⟨i, hi⟩ else 1)

/-- Definitional unfolding of `expSumMeasure`. -/
theorem expSumMeasure_def {M : ℕ} (c : Fin M → ℝ) :
    expSumMeasure c =
      finiteGammaConv M (fun _ ↦ 1) (fun i ↦ if hi : i < M then c ⟨i, hi⟩ else 1) := by
  unfold expSumMeasure; rfl

/-- For positive mean scales `c : Fin M → ℝ`, `expSumMeasure c` is a probability measure. -/
theorem isProbabilityMeasure_expSumMeasure {M : ℕ} {c : Fin M → ℝ} (hc : ∀ i, 0 < c i) :
    IsProbabilityMeasure (expSumMeasure c) := by
  rw [expSumMeasure_def]
  refine isProbabilityMeasure_finiteGammaConv_on (fun _ _ ↦ one_pos) fun i hi ↦ ?_
  simpa [hi] using hc ⟨i, hi⟩

/-- For `0 < M`, `expSumMeasure c` has null singletons. -/
theorem nullSingletonClass_expSumMeasure {M : ℕ} (hM : 0 < M) (c : Fin M → ℝ) :
    NullSingletonClass (expSumMeasure c) := by
  rw [expSumMeasure_def]
  exact nullSingletonClass_finiteGammaConv hM _ _

/-- **Closed-form `Fin M` CDF of an independent exponential sum**: for `M > 0`, `c : Fin M → ℝ`
with `∀ i, 0 < c i`, and `y ≥ 0`,
`cdf (expSumMeasure c) y = (y^M / (∏ i, c i * M!)) * Φ₂^(M)(1, …, 1; M + 1; -y / c)`. -/
theorem cdf_expSumMeasure_eq_lauricellaPhi2 {M : ℕ} (hM : 0 < M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {y : ℝ} (hy : 0 ≤ y) :
    cdf (expSumMeasure c) y =
      (y ^ M / ((∏ i : Fin M, c i) * (M ! : ℝ))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun i : Fin M ↦ -(y / c i)) := by
  let c' : ℕ → ℝ := fun i ↦ if hi : i < M then c ⟨i, hi⟩ else 1
  have hc' : ∀ i < M, 0 < c' i := fun i hi ↦ by simpa [c', hi] using hc ⟨i, hi⟩
  have hprod : ∏ i ∈ Finset.range M, c' i = ∏ i : Fin M, c i := by
    rw [← Fin.prod_univ_eq_prod_range c' M]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [c', i.isLt]
  have hvec : (fun i : Fin M ↦ -(y / c' i)) = fun i : Fin M ↦ -(y / c i) :=
    funext fun i ↦ by simp [c', i.isLt]
  rw [expSumMeasure_def, cdf_finiteGammaConv_one_eq_lauricellaPhi2 hM hc' hy, hprod, hvec]

/-- For `0 < M` and positive mean scales `c : Fin M → ℝ`, the open-ray mass
`(expSumMeasure c).real (Set.Iio y)` equals `cdf (expSumMeasure c) y`. -/
theorem measureReal_Iio_expSumMeasure_eq_cdf {M : ℕ} (hM : 0 < M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) (y : ℝ) :
    (expSumMeasure c).real (Set.Iio y) = cdf (expSumMeasure c) y := by
  have _ : IsProbabilityMeasure (expSumMeasure c) := isProbabilityMeasure_expSumMeasure hc
  have _ : NullSingletonClass (expSumMeasure c) := nullSingletonClass_expSumMeasure hM c
  exact (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real _ y).symm

private lemma cdf_finiteGammaConv_one_pos_aux {M : ℕ} (hM : 0 < M) {c : ℕ → ℝ}
    (hc : ∀ i, 0 < c i) {y : ℝ} (hy : 0 < y) :
    0 < cdf (finiteGammaConv M (fun _ ↦ 1) c) y := by
  induction M, hM using Nat.le_induction generalizing y with
  | base =>
      rw [cdf_finiteGammaConv_one_one (hc 0), ite_eq_left_iff.mpr fun h ↦ absurd hy.le h,
        sub_pos, Real.exp_lt_one_iff, Left.neg_neg_iff]
      exact div_pos hy (hc 0)
  | succ M hM ih =>
      let μ := gammaScaleMeasure 1 (c M)
      let ν := finiteGammaConv M (fun _ ↦ 1) c
      have _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaScaleMeasure one_pos (hc M)
      have _ : IsProbabilityMeasure ν :=
        isProbabilityMeasure_finiteGammaConv M (fun _ ↦ one_pos) hc
      have hconv : cdf (finiteGammaConv (M + 1) (fun _ ↦ 1) c) y =
          ∫ z, cdf ν (y - z) ∂μ := by
        rw [finiteGammaConv_succ, Measure.conv_comm, Measure.cdf_conv]
      rw [hconv]
      have hhalf : 0 < y / 2 := half_pos hy
      have hν_pos : 0 < cdf ν (y / 2) := ih hhalf
      have hμ_pos : 0 < μ.real (Ioc 0 (y / 2)) := by
        rw [Measure.measureReal_Ioc_eq_cdf_sub _ hhalf.le]
        have h0 : cdf μ 0 = 0 := by
          have hIic : μ (Iic 0) = 0 := gammaScaleMeasure_Iic_zero 1 (c M)
          rw [cdf_eq_real, measureReal_def, hIic, ENNReal.toReal_zero]
        have hhy : cdf μ (y / 2) = 1 - Real.exp (-((y / 2) / c M)) := by
          have hmu1 : μ = finiteGammaConv 1 (fun _ ↦ 1) (fun _ ↦ c M) :=
            (finiteGammaConv_one (fun _ ↦ 1) (fun _ ↦ c M)).symm
          rw [hmu1, cdf_finiteGammaConv_one_one (hc M),
            ite_eq_left_iff.mpr fun h ↦ absurd hhalf.le h]
        rw [h0, sub_zero, hhy, sub_pos, Real.exp_lt_one_iff, Left.neg_neg_iff]
        exact div_pos hhalf (hc M)
      have hle :
          (fun z ↦ (Ioc 0 (y / 2)).indicator (fun _ ↦ cdf ν (y / 2)) z) ≤
            fun z ↦ cdf ν (y - z) := fun z ↦ by
        dsimp only
        by_cases hz : z ∈ Ioc 0 (y / 2)
        · rw [indicator_of_mem hz]
          exact monotone_cdf ν (by linarith [hz.2])
        · rw [indicator_of_notMem hz]
          exact cdf_nonneg ν (y - z)
      have hint_ind :
          Integrable (fun z ↦ (Ioc 0 (y / 2)).indicator (fun _ ↦ cdf ν (y / 2)) z) μ :=
        (integrable_const _).indicator measurableSet_Ioc
      have hint_cdf : Integrable (fun z ↦ cdf ν (y - z)) μ := by
        refine Integrable.of_bound
          ((monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)
            ).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _
      have hmono := integral_mono hint_ind hint_cdf hle
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul] at hmono
      exact (mul_pos hμ_pos hν_pos).trans_le hmono

/-- **Strict positivity of the exponential-sum CDF on `(0, ∞)`**: for `0 < M`, positive scales
`c i > 0` (`i < M`), and `y > 0`, `0 < cdf (finiteGammaConv M (fun _ ↦ 1) c) y`. -/
theorem cdf_finiteGammaConv_one_pos {M : ℕ} (hM : 0 < M) {c : ℕ → ℝ}
    (hc : ∀ i < M, 0 < c i) {y : ℝ} (hy : 0 < y) :
    0 < cdf (finiteGammaConv M (fun _ ↦ 1) c) y := by
  let c' : ℕ → ℝ := fun i ↦ if i < M then c i else 1
  have hc' : ∀ i, 0 < c' i := fun i ↦ by
    by_cases hi : i < M <;> simp [c', hi, hc]
  have hcongr : finiteGammaConv M (fun _ ↦ 1) c = finiteGammaConv M (fun _ ↦ 1) c' :=
    finiteGammaConv_congr (fun _ _ ↦ rfl) fun i hi ↦ by simp [c', hi]
  rw [hcongr]
  exact cdf_finiteGammaConv_one_pos_aux hM hc' hy

/-- Strict positivity of `cdf (expSumMeasure c) y` on `(0, ∞)` when `0 < M` and `∀ i, 0 < c i`. -/
theorem cdf_expSumMeasure_pos {M : ℕ} (hM : 0 < M) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {y : ℝ} (hy : 0 < y) :
    0 < cdf (expSumMeasure c) y := by
  rw [expSumMeasure_def]
  refine cdf_finiteGammaConv_one_pos hM (fun i hi ↦ ?_) hy
  simpa [hi] using hc ⟨i, hi⟩

/-- **Strict positivity of `Φ₂^(M)(1, …, 1; M + 1; -y / c)`**: for `0 < M`, `c : Fin M → ℝ`
with `∀ i, 0 < c i`, and `y > 0`, `0 < Φ₂^(M)(1, …, 1; M + 1; fun i ↦ -(y / c i))`. -/
theorem lauricellaPhi2_one_nat_succ_pos_of_nonpos {M : ℕ} (hM : 0 < M)
    {c : Fin M → ℝ} (hc : ∀ i, 0 < c i) {y : ℝ} (hy : 0 < y) :
    0 < Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
      (fun i : Fin M ↦ -(y / c i)) := by
  have hcdf : 0 < cdf (expSumMeasure c) y := cdf_expSumMeasure_pos hM hc hy
  rw [cdf_expSumMeasure_eq_lauricellaPhi2 hM hc hy.le] at hcdf
  have hpre : 0 ≤ y ^ M / ((∏ i : Fin M, c i) * (M ! : ℝ)) := by
    have hprod : 0 < ∏ i : Fin M, c i := Finset.prod_pos fun i _ ↦ hc i
    positivity
  exact pos_of_mul_pos_right hcdf hpre

end ExponentialSumCdf

end ProbabilityTheory
