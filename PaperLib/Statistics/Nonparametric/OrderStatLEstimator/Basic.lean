module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.StochasticOrder
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.LogLogistic.Quantile
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Expected Order-Statistic L-Estimators, Reference Evaluations, and Finite-Sample Identities

Population expected order-statistic functional `ProbabilityTheory.expectedOrderStat`, its CDF image
`ProbabilityTheory.expectedOrderStatProb`, and the finite-sample L-estimator
`ProbabilityTheory.expectedOrderStatEst` with regularized incomplete Beta weights
`ProbabilityTheory.expectedOrderStatWeight`, together with empirical/product bridges, closed-form
reference evaluations (uniform, exponential, negative exponential, log-logistic), and finite-sample
averaging and monotonicity laws.

## Main declarations

- `ProbabilityTheory.expectedOrderStat`, `ProbabilityTheory.expectedOrderStatProb`,
  `ProbabilityTheory.expectedOrderStatWeight`, `ProbabilityTheory.expectedOrderStatEst`.
- `ProbabilityTheory.expectedOrderStat_eq_integral_orderStatistic`,
  `ProbabilityTheory.expectedOrderStat_one_one`, `ProbabilityTheory.expectedOrderStatWeight_nonneg`,
  `ProbabilityTheory.sum_expectedOrderStatWeight_eq_one`,
  `ProbabilityTheory.expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype`,
  `ProbabilityTheory.measurable_expectedOrderStatEst`,
  `ProbabilityTheory.expectedOrderStatEst_affine`,
  `ProbabilityTheory.expectedOrderStatEst_comp_perm`, `ProbabilityTheory.expectedOrderStatEst_neg`,
  `ProbabilityTheory.expectedOrderStat_neg`.
- `ProbabilityTheory.expectedOrderStat_uniformMeasure`,
  `ProbabilityTheory.expectedOrderStatProb_uniformMeasure`,
  `ProbabilityTheory.integrable_quantile_expMeasure_betaMeasure`,
  `ProbabilityTheory.expectedOrderStat_expMeasure`,
  `ProbabilityTheory.expectedOrderStatProb_expMeasure`,
  `ProbabilityTheory.expectedOrderStat_map_neg_expMeasure`,
  `ProbabilityTheory.expectedOrderStatProb_map_neg_expMeasure`,
  `ProbabilityTheory.integrable_quantile_logLogisticMeasure_betaMeasure`,
  `ProbabilityTheory.expectedOrderStat_logLogisticMeasure`,
  `ProbabilityTheory.expectedOrderStatProb_logLogisticMeasure`.
- `ProbabilityTheory.expectedOrderStatEst_one_one`,
  `ProbabilityTheory.avg_expectedOrderStatEst_eq_mean`,
  `ProbabilityTheory.expectedOrderStatEst_le_succ_left`,
  `ProbabilityTheory.expectedOrderStatEst_succ_right_le`.

## References

* Tommaso Lando, Mohammed Es-Salih Benjrada, *A new class of tests for convex-ordered families
  based on expected order statistics*, arXiv:2501.14075 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Definitions and Bridge Identities -/

section Definitions

/-- The population expected `j`-th order statistic out of `m` i.i.d. draws from `μ`, defined as the
integral of `μ.quantile` against `betaMeasure j (m - j + 1)`. -/
def expectedOrderStat (μ : Measure ℝ) (j m : ℕ) : ℝ :=
  ∫ u, μ.quantile u ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)

/-- Definitional unfolding of `expectedOrderStat`. -/
lemma expectedOrderStat_def (μ : Measure ℝ) (j m : ℕ) :
    expectedOrderStat μ j m =
      ∫ u, μ.quantile u ∂betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) := rfl

/-- The cumulative distribution value of `μ` evaluated at `expectedOrderStat μ j m`. -/
def expectedOrderStatProb (μ : Measure ℝ) (j m : ℕ) : ℝ :=
  cdf μ (expectedOrderStat μ j m)

/-- Definitional unfolding of `expectedOrderStatProb`. -/
lemma expectedOrderStatProb_def (μ : Measure ℝ) (j m : ℕ) :
    expectedOrderStatProb μ j m = cdf μ (expectedOrderStat μ j m) := rfl

/-- The `i`-th regularized incomplete Beta L-estimator weight for the `(j, m)`-expected order
statistic in a sample of size `n`, given by
`I_{(i + 1) / n}(j, m - j + 1) - I_{i / n}(j, m - j + 1)`. -/
def expectedOrderStatWeight (j m n : ℕ) (i : Fin n) : ℝ :=
  TauCeti.regularizedIncompleteBeta (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) (((i : ℕ) + 1 : ℝ) / n) -
    TauCeti.regularizedIncompleteBeta (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) ((i : ℝ) / n)

/-- Definitional unfolding of `expectedOrderStatWeight`. -/
lemma expectedOrderStatWeight_def (j m n : ℕ) (i : Fin n) :
    expectedOrderStatWeight j m n i =
      TauCeti.regularizedIncompleteBeta (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) (((i : ℕ) + 1 : ℝ) / n) -
        TauCeti.regularizedIncompleteBeta (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) ((i : ℝ) / n) := rfl

/-- The sample L-estimator of the expected `j`-th order statistic out of `m`, formed by weighting
the sorted sample values `TauCeti.orderStatistic i x` by `expectedOrderStatWeight j m n i`. -/
def expectedOrderStatEst (j m : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, TauCeti.orderStatistic i x * expectedOrderStatWeight j m n i

/-- Definitional unfolding of `expectedOrderStatEst`. -/
lemma expectedOrderStatEst_def (j m : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    expectedOrderStatEst j m x =
      ∑ i : Fin n, TauCeti.orderStatistic i x * expectedOrderStatWeight j m n i := rfl

end Definitions

section BridgeLemmas

private lemma beta_left_pos {j : ℕ} (hj : 1 ≤ j) : (0 : ℝ) < (j : ℝ) := by
  exact_mod_cast (by omega : 0 < j)

private lemma beta_right_pos {j m : ℕ} (hjm : j ≤ m) : (0 : ℝ) < (m : ℝ) - (j : ℝ) + 1 := by
  have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
  linarith

private lemma orderStatistic_neg_eq {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    TauCeti.orderStatistic k (-x) = -TauCeti.orderStatistic k.rev x := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, neg_le, ← not_lt, TauCeti.orderStatistic_lt_iff]
  have hcompl : Finset.card (Finset.univ.filter fun i : Fin n ↦ x i < -t) +
      Finset.card (Finset.univ.filter fun i : Fin n ↦ ¬ x i < -t) = n := by
    simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ x i < -t)
  have hflt : (Finset.univ.filter fun i : Fin n ↦ (-x) i ≤ t) =
      Finset.univ.filter fun i : Fin n ↦ ¬ x i < -t := by
    ext i; simp [Pi.neg_apply, neg_le, not_lt]
  rw [hflt, Fin.val_rev]; omega

private lemma quantile_empiricalMeasureOfFintype_eq_orderStatistic {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (i : Fin n) {u : ℝ} (hu_lo : (i : ℝ) / (n : ℝ) < u)
    (hu_hi : u ≤ ((i : ℕ) + 1 : ℝ) / (n : ℝ)) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile u =
      TauCeti.orderStatistic i x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu0 : 0 < u := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hu_lo
  have hu1 : u ≤ 1 := hu_hi.trans ((div_le_one hn_pos).mpr
    (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
  have hcdf (t : ℝ) : cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t =
      ((Finset.univ.filter fun r : Fin n ↦ x r ≤ t).card : ℝ) / (n : ℝ) := by
    rw [cdf_eq_real,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
      measureReal_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply_eq_card_filter (s := Set.Iic t)
        measurableSet_Iic,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]
    simp only [Set.mem_Iic]
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · have hi_last : (i : ℕ) + 1 = n := by
      have : n ≤ (i : ℕ) + 1 := by exact_mod_cast (one_le_div hn_pos).mp hu_hi
      omega
    have hmax (r : Fin n) : x r ≤ TauCeti.orderStatistic i x := by
      have hc := (TauCeti.orderStatistic_le_iff i x _).mp le_rfl
      have hle := Finset.card_le_univ (Finset.univ.filter fun r : Fin n ↦
        x r ≤ TauCeti.orderStatistic i x)
      rw [Fintype.card_fin] at hle
      have hfull := Finset.eq_univ_of_card (Finset.univ.filter fun r : Fin n ↦
        x r ≤ TauCeti.orderStatistic i x) (by rw [Fintype.card_fin]; omega)
      have hr : r ∈ Finset.univ.filter fun r : Fin n ↦ x r ≤ TauCeti.orderStatistic i x := by
        rw [hfull]; exact Finset.mem_univ r
      exact (Finset.mem_filter.mp hr).2
    have hset : {t : ℝ | (1 : ℝ) ≤
        cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) t} =
        Set.Ici (TauCeti.orderStatistic i x) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ici, hcdf, one_le_div hn_pos]
      refine ⟨fun hc ↦ (TauCeti.orderStatistic_le_iff i x t).mpr (by
        have : n ≤ (Finset.univ.filter fun r : Fin n ↦ x r ≤ t).card := by exact_mod_cast hc
        omega), fun ht ↦ ?_⟩
      have hf : (Finset.univ.filter fun r : Fin n ↦ x r ≤ t) = Finset.univ := by
        ext r; simp [(hmax r).trans ht]
      rw [hf, Finset.card_univ, Fintype.card_fin]
    rw [Measure.quantile_def, hset, csInf_Ici]
  · refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ hu0 hu1_lt, hcdf]
      have hge : ((i : ℕ) + 1 : ℝ) ≤ ((Finset.univ.filter fun r : Fin n ↦
          x r ≤ TauCeti.orderStatistic i x).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt ((TauCeti.orderStatistic_le_iff i x _).mp le_rfl)
      exact hu_hi.trans (div_le_div_of_nonneg_right hge hn_pos.le)
    · by_contra! hlt
      have hcq := Measure.le_cdf_quantile
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) hu1_lt
      rw [hcdf] at hcq
      have hcle : ((Finset.univ.filter fun r : Fin n ↦
          x r ≤ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile u).card :
            ℝ) ≤ (i : ℝ) := by
        exact_mod_cast Nat.le_of_not_lt fun hgt ↦
          hlt.not_ge ((TauCeti.orderStatistic_le_iff i x _).mpr hgt)
      linarith [hcq.trans (div_le_div_of_nonneg_right hcle hn_pos.le)]

private lemma sum_orderStatistic_beta_eq_integral {n : ℕ} [NeZero n] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (x : Fin n → ℝ) :
    ∑ i : Fin n, TauCeti.orderStatistic i x *
        (TauCeti.regularizedIncompleteBeta a b (((i : ℕ) + 1 : ℝ) / n) -
          TauCeti.regularizedIncompleteBeta a b ((i : ℝ) / n)) =
      ∫ u, (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile u
        ∂betaMeasure a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let _ := isProbabilityMeasureBeta ha hb
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  let I : Fin n → Set ℝ := fun i ↦ Set.Ioc ((i : ℝ) / (n : ℝ)) (((i : ℕ) + 1 : ℝ) / (n : ℝ))
  have hI_meas (i : Fin n) : MeasurableSet (I i) := measurableSet_Ioc
  have hI_disj : Pairwise fun i₁ i₂ : Fin n ↦ Disjoint (I i₁) (I i₂) := by
    intro i₁ i₂ hne; rw [Set.disjoint_left]; intro u hu₁ hu₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : ((i₁ : ℕ) + 1 : ℝ) / (n : ℝ) ≤ (i₂ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
      linarith [hu₁.2, hu₂.1]
    · have : ((i₂ : ℕ) + 1 : ℝ) / (n : ℝ) ≤ (i₁ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
      linarith [hu₂.2, hu₁.1]
  have hI_union : ⋃ i : Fin n, I i = Set.Ioc (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, I]
    refine ⟨fun ⟨i, hlo, hhi⟩ ↦ ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hn_pos.le) hlo,
      hhi.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩, ?_⟩
    rintro ⟨hu0, hu1⟩
    have hnu : 0 < u * (n : ℝ) := mul_pos hu0 hn_pos
    let k : ℕ := Nat.ceil (u * (n : ℝ)) - 1
    have hc1 : 1 ≤ Nat.ceil (u * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have := Nat.le_ceil (u * (n : ℝ)); rw [h0, Nat.cast_zero] at this; linarith
    have hcn : Nat.ceil (u * (n : ℝ)) ≤ n := Nat.ceil_le.mpr (by nlinarith)
    refine ⟨⟨k, by omega⟩, (div_lt_iff₀ hn_pos).mpr ?_, (le_div_iff₀ hn_pos).mpr ?_⟩
    · by_contra! hge; have hle := Nat.ceil_le.mpr hge; dsimp [k] at hle; omega
    · have hkc : ((k : ℕ) + 1 : ℝ) = (Nat.ceil (u * (n : ℝ)) : ℝ) := by
        dsimp [k]; exact_mod_cast Nat.sub_add_cancel hc1
      change u * (n : ℝ) ≤ ((k : ℕ) + 1 : ℝ); rw [hkc]; exact Nat.le_ceil _
  have hpiece (i : Fin n) : ∀ u ∈ I i, μx.quantile u = TauCeti.orderStatistic i x :=
    fun _ hu ↦ quantile_empiricalMeasureOfFintype_eq_orderStatistic x i hu.1 hu.2
  have hint (i : Fin n) : IntegrableOn μx.quantile (I i) (betaMeasure a b) :=
    (integrableOn_const (C := TauCeti.orderStatistic i x)).congr_fun
      (fun u hu ↦ (hpiece i u hu).symm) (hI_meas i)
  have hI_ae : ∀ᵐ u ∂betaMeasure a b, u ∈ Set.Ioc (0 : ℝ) 1 :=
    (ae_mem_Ioo_betaMeasure a b).mono fun _ hu ↦ ⟨hu.1, hu.2.le⟩
  symm
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hI_ae.mono fun _ hu h ↦ (h hu).elim),
    ← hI_union, integral_iUnion_fintype hI_meas hI_disj hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun (hI_meas i) (hpiece i), setIntegral_const, smul_eq_mul, mul_comm,
    measureReal_Ioc_betaMeasure ha hb (div_le_div_of_nonneg_right (by linarith) hn_pos.le)]

/-- For any probability measure `μ` on `ℝ` and `k : Fin m`, `expectedOrderStat μ (k + 1) m` equals
the mean of the `k`-th order statistic of `m` i.i.d. draws from `μ`. -/
theorem expectedOrderStat_eq_integral_orderStatistic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m : ℕ} (k : Fin m) :
    expectedOrderStat μ ((k : ℕ) + 1) m =
      ∫ x, x ∂((Measure.pi fun _ : Fin m ↦ μ).map (TauCeti.orderStatistic k)) := by
  rw [expectedOrderStat_def, map_orderStatistic_pi_eq_map_betaMeasure_quantile k,
    integral_map (f := fun x : ℝ ↦ x) μ.measurable_quantile.aemeasurable aestronglyMeasurable_id,
    show (((k : ℕ) + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
    show (m : ℝ) - ((k : ℝ) + 1) + 1 = (m : ℝ) - (k : ℝ) by ring]

/-- At `j = 1, m = 1`, `expectedOrderStat μ 1 1` is the mean `∫ x, x ∂μ`. -/
@[simp]
theorem expectedOrderStat_one_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    expectedOrderStat μ 1 1 = ∫ x, x ∂μ := by
  rw [expectedOrderStat_def, show ((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1 = 1 by norm_num,
    Nat.cast_one, betaMeasure_one_one, uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact μ.setIntegral_quantile_eq_integral

/-- Every incomplete-Beta L-estimator weight is nonnegative. -/
theorem expectedOrderStatWeight_nonneg (j m n : ℕ) (i : Fin n) :
    0 ≤ expectedOrderStatWeight j m n i := by
  rw [expectedOrderStatWeight_def, sub_nonneg]
  exact TauCeti.regularizedIncompleteBeta_monotone _ _
    (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

/-- For `[NeZero n]` and `1 ≤ j ≤ m`, the incomplete-Beta L-estimator weights sum to `1`. -/
@[simp]
theorem sum_expectedOrderStatWeight_eq_one {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m) :
    ∑ i : Fin n, expectedOrderStatWeight j m n i = 1 := by
  have ha := beta_left_pos hj; have hb := beta_right_pos hjm
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let F : ℕ → ℝ := fun k ↦
    TauCeti.regularizedIncompleteBeta (j : ℝ) ((m : ℝ) - (j : ℝ) + 1) ((k : ℝ) / n)
  have hsum : ∑ i : Fin n, expectedOrderStatWeight j m n i =
      ∑ k ∈ Finset.range n, (F (k + 1) - F k) :=
    (Finset.sum_congr rfl fun i _ ↦ by simp [F, expectedOrderStatWeight_def]).trans
      (Fin.sum_univ_eq_sum_range (fun k ↦ F (k + 1) - F k) n)
  rw [hsum, Finset.sum_range_sub F n]
  simp only [F, Nat.cast_zero, zero_div, div_self hn,
    TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl,
    TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl, sub_zero]

/-- For `[NeZero n]` and `1 ≤ j ≤ m`, the sample L-estimator `expectedOrderStatEst j m x` coincides
with `expectedOrderStat` evaluated at `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype {j m n : ℕ} [NeZero n]
    (hj : 1 ≤ j) (hjm : j ≤ m) (x : Fin n → ℝ) :
    expectedOrderStatEst j m x =
      expectedOrderStat (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) j m :=
  sum_orderStatistic_beta_eq_integral (beta_left_pos hj) (beta_right_pos hjm) x

/-- For fixed `j, m, n`, `expectedOrderStatEst j m` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_expectedOrderStatEst (j m n : ℕ) :
    Measurable (expectedOrderStatEst j m (n := n)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (TauCeti.measurable_orderStatistic i).mul measurable_const

/-- Positive affine equivariance of `expectedOrderStatEst`: for `0 < a`, `[NeZero n]`, and
`1 ≤ j ≤ m`, `expectedOrderStatEst j m (fun i ↦ a * x i + b) = a * expectedOrderStatEst j m x + b`.
-/
theorem expectedOrderStatEst_affine {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Fin n → ℝ) :
    expectedOrderStatEst j m (fun i ↦ a * x i + b) = a * expectedOrderStatEst j m x + b := by
  have hf : Monotone (fun t : ℝ ↦ a * t + b) := fun _ _ h ↦
    add_le_add (mul_le_mul_of_nonneg_left h ha.le) le_rfl
  change expectedOrderStatEst j m ((fun t : ℝ ↦ a * t + b) ∘ x) = a * expectedOrderStatEst j m x + b
  simp only [expectedOrderStatEst_def, TauCeti.orderStatistic_comp_of_monotone _ hf, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    sum_expectedOrderStatWeight_eq_one hj hjm, mul_one]

/-- Permutation invariance of `expectedOrderStatEst`. -/
@[simp, grind =]
theorem expectedOrderStatEst_comp_perm (j m : ℕ) {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    expectedOrderStatEst j m (x ∘ σ) = expectedOrderStatEst j m x := by
  simp [expectedOrderStatEst_def]

/-- Sign reflection of `expectedOrderStatEst`: for `[NeZero n]` and `1 ≤ j ≤ m`, negating the
sample negates the L-estimator and reflects the rank `j` to `m + 1 - j`. -/
theorem expectedOrderStatEst_neg {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m)
    (x : Fin n → ℝ) :
    expectedOrderStatEst j m (-x) = -expectedOrderStatEst (m + 1 - j) m x := by
  have ha := beta_left_pos hj; have hb := beta_right_pos hjm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcast1 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  rw [expectedOrderStatEst_def, expectedOrderStatEst_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Fin.revPerm (n := n)) (by simp) fun i _ ↦ ?_
  rw [orderStatistic_neg_eq, Fin.revPerm_apply, neg_mul]; congr 1
  rw [expectedOrderStatWeight_def, expectedOrderStatWeight_def, hcast1,
    show (m : ℝ) - ((m : ℝ) - (j : ℝ) + 1) + 1 = (j : ℝ) by ring,
    TauCeti.regularizedIncompleteBeta_symm ha hb, TauCeti.regularizedIncompleteBeta_symm ha hb]
  have hle : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  rw [show 1 - (((i : ℕ) + 1 : ℝ) / (n : ℝ)) = ((i.rev : ℕ) : ℝ) / (n : ℝ) by
      rw [Fin.val_rev, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, sub_div, div_self hn_pos.ne'],
    show 1 - ((i : ℝ) / (n : ℝ)) = (((i.rev : ℕ) + 1 : ℝ) / (n : ℝ)) by
      rw [Fin.val_rev, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring]
  ring

private lemma ae_quantile_neg_one_sub (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a b : ℝ) :
    ∀ᵐ u ∂betaMeasure a b, (ρ.map Neg.neg).quantile (1 - u) = -ρ.quantile u := by
  have hvol : ∀ᵐ v ∂(volume : Measure ℝ),
      v ∈ Set.Ioo (0 : ℝ) 1 → ContinuousWithinAt ρ.quantile (Set.Ioi v) v := by
    filter_upwards [ρ.monotoneOn_quantile.countable_not_continuousWithinAt.ae_notMem volume]
      with v hv hvIoo
    have hc : ContinuousWithinAt ρ.quantile (Set.Ioo (0 : ℝ) 1) v := by
      by_contra h; exact hv ⟨hvIoo, h⟩
    exact (hc.continuousAt (Ioo_mem_nhds hvIoo.1 hvIoo.2)).continuousWithinAt
  filter_upwards [ae_mem_Ioo_betaMeasure a b,
    (withDensity_absolutelyContinuous _ _) hvol] with u hu hcont
  change ρ.neg.quantile (1 - u) = -ρ.quantile u
  have hq := Measure.quantile_neg_of_continuousWithinAt (sub_pos.mpr hu.2) (by linarith [hu.1])
    (by simpa [sub_sub_cancel] using hcont hu)
  rwa [sub_sub_cancel] at hq

/-- Sign reflection of `expectedOrderStat`: for any probability measure `μ` on `ℝ` and `1 ≤ j ≤ m`,
`expectedOrderStat (μ.map Neg.neg) j m = -expectedOrderStat μ (m + 1 - j) m`. -/
theorem expectedOrderStat_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStat (μ.map Neg.neg) j m = -expectedOrderStat μ (m + 1 - j) m := by
  have _ := beta_left_pos hj
  have hcast1 : ((m + 1 - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  rw [expectedOrderStat_def, expectedOrderStat_def, hcast1,
    show (m : ℝ) - ((m : ℝ) - (j : ℝ) + 1) + 1 = (j : ℝ) by ring,
    ← betaMeasure_map_one_sub ((m : ℝ) - (j : ℝ) + 1) (j : ℝ),
    integral_map (by fun_prop : Measurable fun x : ℝ ↦ 1 - x).aemeasurable
      (μ.map Neg.neg).measurable_quantile.aestronglyMeasurable,
    integral_congr_ae (ae_quantile_neg_one_sub μ _ _), integral_neg]

end BridgeLemmas

/-! ### 2. Explicit Closed-Form Reference Evaluations -/

section Examples

/-- For `uniformMeasure 0 1` and `1 ≤ j ≤ m`,
`expectedOrderStat (uniformMeasure 0 1) j m = j / (m + 1)`. -/
theorem expectedOrderStat_uniformMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStat (uniformMeasure 0 1) j m = (j : ℝ) / ((m : ℝ) + 1) := by
  have hcongr : (uniformMeasure 0 1).quantile =ᵐ[betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)]
      fun u ↦ u :=
    (ae_mem_Ioo_betaMeasure _ _).mono fun _ hu ↦ by simp [quantile_uniformMeasure zero_lt_one hu]
  rw [expectedOrderStat_def, integral_congr_ae hcongr,
    integral_id_betaMeasure (beta_left_pos hj) (beta_right_pos hjm)]
  congr 1; ring

/-- For `uniformMeasure 0 1` and `1 ≤ j ≤ m`,
`expectedOrderStatProb (uniformMeasure 0 1) j m = j / (m + 1)`. -/
theorem expectedOrderStatProb_uniformMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb (uniformMeasure 0 1) j m = (j : ℝ) / ((m : ℝ) + 1) := by
  have hj_pos := beta_left_pos hj; have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt1 : (j : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by
    have hjm' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    linarith)
  rw [expectedOrderStatProb_def, expectedOrderStat_uniformMeasure hj hjm,
    cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.mpr (div_pos hj_pos hm1)),
    ite_eq_right (not_le.mpr hlt1)]; ring

private lemma integrable_neg_log_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun u : ℝ ↦ -Real.log (1 - u)) (betaMeasure a b) := by
  rw [integrable_betaMeasure_iff ha hb]; simp_rw [smul_eq_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b / 2 - 1)) (Ioo (0 : ℝ) 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, half_pos hb⟩
  have hdom : Integrable (fun u : ℝ ↦ (1 / beta a b) *
      (Ioo (0 : ℝ) 1).indicator (fun t : ℝ ↦ (2 / b) * (t ^ (a - 1) * (1 - t) ^ (b / 2 - 1))) u)
      volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr (hint.const_mul (2 / b))).const_mul _
  refine hdom.mono' ((measurable_betaPDFReal a b).mul
      (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hlog_nn : 0 ≤ -Real.log (1 - u) :=
      neg_nonneg.mpr (Real.log_nonpos h1u.le (by linarith [hu.1]))
    have hlog_le : -Real.log (1 - u) ≤ (2 / b) * (1 - u) ^ (-(b / 2)) := by
      have hle_exp := Real.add_one_le_exp (Real.log (1 - u) * -(b / 2))
      rw [← Real.rpow_def_of_pos h1u] at hle_exp
      have h2 := mul_le_mul_of_nonneg_left (by linarith : (b / 2) * (-Real.log (1 - u)) ≤
        (1 - u) ^ (-(b / 2))) (div_nonneg zero_le_two hb.le)
      rwa [show (2 / b) * (b / 2 * -Real.log (1 - u)) = -Real.log (1 - u) by
        field_simp [hb.ne']] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (betaPDFReal_nonneg ha hb u) hlog_nn),
      Set.indicator_of_mem hu, betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (mul_nonneg
      (one_div_nonneg.mpr (beta_pos ha hb).le) (Real.rpow_nonneg hu.1.le (a - 1)))
      (Real.rpow_nonneg h1u.le (b - 1)))
    calc (1 / beta a b) * u ^ (a - 1) * (1 - u) ^ (b - 1) * (-Real.log (1 - u))
        ≤ (1 / beta a b) * u ^ (a - 1) * (1 - u) ^ (b - 1) *
            ((2 / b) * (1 - u) ^ (-(b / 2))) := hmul
      _ = (1 / beta a b) * ((2 / b) * (u ^ (a - 1) * (1 - u) ^ (b / 2 - 1))) := by
          rw [show (1 - u) ^ (b / 2 - 1) = (1 - u) ^ (b - 1) * (1 - u) ^ (-(b / 2)) by
            rw [← Real.rpow_add h1u]; congr 1; ring]; ring
  · rw [Set.indicator_of_notMem hu, mul_zero, betaPDFReal,
      ite_eq_right (fun h ↦ hu ⟨h.1, h.2⟩), zero_mul, norm_zero]

/-- For `1 ≤ j ≤ m`, the quantile of `expMeasure 1` is integrable against
`betaMeasure j (m - j + 1)`. -/
theorem integrable_quantile_expMeasure_betaMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    Integrable (expMeasure 1).quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) :=
  (integrable_neg_log_one_sub_betaMeasure (beta_left_pos hj) (beta_right_pos hjm)).congr
    ((ae_mem_Ioo_betaMeasure _ _).mono fun _ hu ↦ by rw [quantile_expMeasure one_pos hu, div_one])

private lemma integral_neg_log_one_sub_betaMeasure_nat (j : ℕ) :
    ∀ b : ℕ, 1 ≤ j → 1 ≤ b →
      ∫ u, -Real.log (1 - u) ∂betaMeasure (j : ℝ) (b : ℝ) =
        ∑ k ∈ Finset.Icc b (j + b - 1), (k : ℝ)⁻¹ := by
  induction j with
  | zero => intro _ hj; omega
  | succ j ih =>
    intro b _ hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    rcases j with _ | j
    · let _ : NeZero b := ⟨by omega⟩
      let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
      have hcongr : (fun u : ℝ ↦ -Real.log (1 - u)) =ᵐ[betaMeasure (1 : ℝ) (b : ℝ)]
          (expMeasure 1).quantile :=
        (ae_mem_Ioo_betaMeasure _ _).mono fun _ hu ↦ by rw [quantile_expMeasure one_pos hu, div_one]
      rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num,
        show Finset.Icc b (0 + 1 + b - 1) = {b} by
          rw [show 0 + 1 + b - 1 = b by omega, Finset.Icc_self],
        Finset.sum_singleton, integral_congr_ae hcongr]
      have heq := expectedOrderStat_eq_integral_orderStatistic (expMeasure 1) (0 : Fin b)
      rw [expectedOrderStat_def] at heq
      simp only [Fin.val_zero, zero_add, Nat.cast_one, sub_add_cancel] at heq; rw [heq]
      have hind : iIndepFun (fun i (v : Fin b → ℝ) ↦ v i)
          (Measure.pi fun _ : Fin b ↦ expMeasure 1) :=
        iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      have hlaw (i : Fin b) : HasLaw (fun v : Fin b → ℝ ↦ v i) (expMeasure 1)
          (Measure.pi fun _ : Fin b ↦ expMeasure 1) :=
        (measurePreserving_eval (fun _ : Fin b ↦ expMeasure 1) i).hasLaw
      have hord : (TauCeti.orderStatistic (0 : Fin b) : (Fin b → ℝ) → ℝ) =
          fun v ↦ Finset.univ.inf' Finset.univ_nonempty v :=
        funext fun v ↦ TauCeti.orderStatistic_zero v
      rw [hord, (hasLaw_min_iid_expMeasure one_pos hind hlaw).map_eq, Fintype.card_fin, mul_one,
        integral_id_expMeasure hb_pos]
    · set j' : ℕ := j + 1
      have hj'1 : 1 ≤ j' := Nat.succ_le_succ (Nat.zero_le j)
      have hj'_pos : (0 : ℝ) < (j' : ℝ) := by exact_mod_cast (by omega : 0 < j')
      have hj'b_pos : (0 : ℝ) < (j' : ℝ) + (b : ℝ) := add_pos hj'_pos hb_pos
      have hsplit (u : ℝ) : betaPDFReal ((j' + 1 : ℕ) : ℝ) (b : ℝ) u =
          ((j' : ℝ) + (b : ℝ)) / (j' : ℝ) * betaPDFReal (j' : ℝ) (b : ℝ) u -
            (b : ℝ) / (j' : ℝ) * betaPDFReal (j' : ℝ) ((b + 1 : ℕ) : ℝ) u := by
        push_cast; rw [betaPDFReal_add_one_left hj'_pos.ne' hj'b_pos.ne']
        have hright : betaPDFReal (j' : ℝ) ((b : ℝ) + 1) u =
            (1 - u) * (((j' : ℝ) + (b : ℝ)) / (b : ℝ)) * betaPDFReal (j' : ℝ) (b : ℝ) u := by
          rw [← betaPDFReal_one_sub ((b : ℝ) + 1) (j' : ℝ) u,
            betaPDFReal_add_one_left hb_pos.ne' (by linarith),
            betaPDFReal_one_sub (b : ℝ) (j' : ℝ) u, add_comm (b : ℝ) (j' : ℝ)]
        rw [hright]; field_simp [hj'_pos.ne', hb_pos.ne']; ring
      have hint1 : Integrable (fun u ↦ betaPDFReal (j' : ℝ) (b : ℝ) u * (-Real.log (1 - u)))
          volume := by
        simpa [smul_eq_mul] using (integrable_betaMeasure_iff hj'_pos hb_pos).mp
          (integrable_neg_log_one_sub_betaMeasure hj'_pos hb_pos)
      have hint2 : Integrable
          (fun u ↦ betaPDFReal (j' : ℝ) ((b + 1 : ℕ) : ℝ) u * (-Real.log (1 - u))) volume := by
        have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
        simpa [smul_eq_mul] using (integrable_betaMeasure_iff hj'_pos hb1).mp
          (integrable_neg_log_one_sub_betaMeasure hj'_pos hb1)
      have hLHS : ∫ u, -Real.log (1 - u) ∂betaMeasure ((j' + 1 : ℕ) : ℝ) (b : ℝ) =
          ((j' : ℝ) + (b : ℝ)) / (j' : ℝ) *
              (∫ u, -Real.log (1 - u) ∂betaMeasure (j' : ℝ) (b : ℝ)) -
            (b : ℝ) / (j' : ℝ) *
              (∫ u, -Real.log (1 - u) ∂betaMeasure (j' : ℝ) ((b + 1 : ℕ) : ℝ)) := by
        rw [integral_betaMeasure_eq (by positivity) hb_pos, integral_betaMeasure_eq hj'_pos hb_pos,
          integral_betaMeasure_eq hj'_pos (by positivity)]
        simp_rw [smul_eq_mul, hsplit, sub_mul, mul_assoc]
        rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hLHS, ih b hj'1 hb, ih (b + 1) hj'1 (by omega)]
      set S : ℝ := ∑ k ∈ Finset.Icc (b + 1) (j' + b - 1), (k : ℝ)⁻¹
      have hsum1 : ∑ k ∈ Finset.Icc b (j' + b - 1), (k : ℝ)⁻¹ = (b : ℝ)⁻¹ + S := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
        congr 1; exact Finset.sum_congr
          (by ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega) fun _ _ ↦ rfl
      have hsum2 : ∑ k ∈ Finset.Icc (b + 1) (j' + (b + 1) - 1), (k : ℝ)⁻¹ =
          S + ((j' + b : ℕ) : ℝ)⁻¹ := by
        rw [show j' + (b + 1) - 1 = j' + b by omega,
          ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), add_comm]
        congr 1; exact Finset.sum_congr
          (by ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega) fun _ _ ↦ rfl
      have hsum3 : ∑ k ∈ Finset.Icc b (j' + 1 + b - 1), (k : ℝ)⁻¹ =
          (b : ℝ)⁻¹ + S + ((j' + b : ℕ) : ℝ)⁻¹ := by
        have herase : (Finset.Icc b (j' + b)).erase b = Finset.Icc (b + 1) (j' + (b + 1) - 1) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [show j' + 1 + b - 1 = j' + b by omega,
          ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), herase, hsum2,
          ← add_assoc]
      rw [hsum1, hsum2, hsum3]; push_cast
      field_simp [hj'_pos.ne', hb_pos.ne', hj'b_pos.ne']; ring

/-- For `expMeasure 1` and `1 ≤ j ≤ m`,
`expectedOrderStat (expMeasure 1) j m = ∑ k ∈ Finset.Icc (m - j + 1) m, (k : ℝ)⁻¹`. -/
theorem expectedOrderStat_expMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStat (expMeasure 1) j m = ∑ k ∈ Finset.Icc (m - j + 1) m, (k : ℝ)⁻¹ := by
  have hcast : (m : ℝ) - (j : ℝ) + 1 = ((m - j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hjm, Nat.cast_one]
  rw [expectedOrderStat_def, hcast,
    integral_congr_ae ((ae_mem_Ioo_betaMeasure _ _).mono fun _ hu ↦ by
      rw [quantile_expMeasure one_pos hu, div_one]),
    integral_neg_log_one_sub_betaMeasure_nat j (m - j + 1) hj (by omega),
    show j + (m - j + 1) - 1 = m by omega]

/-- For `expMeasure 1` and `1 ≤ j ≤ m`,
`expectedOrderStatProb (expMeasure 1) j m = 1 - exp (- ∑ k ∈ Icc (m - j + 1) m, k⁻¹)`. -/
theorem expectedOrderStatProb_expMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb (expMeasure 1) j m =
      1 - Real.exp (- ∑ k ∈ Finset.Icc (m - j + 1) m, (k : ℝ)⁻¹) := by
  rw [expectedOrderStatProb_def, expectedOrderStat_expMeasure hj hjm, cdf_expMeasure_eq one_pos,
    ite_eq_left (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)), one_mul]

/-- For `(expMeasure 1).map Neg.neg` and `1 ≤ j ≤ m`,
`expectedOrderStat ((expMeasure 1).map Neg.neg) j m = - ∑ k ∈ Finset.Icc j m, (k : ℝ)⁻¹`. -/
theorem expectedOrderStat_map_neg_expMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStat ((expMeasure 1).map Neg.neg) j m =
      - ∑ k ∈ Finset.Icc j m, (k : ℝ)⁻¹ := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [expectedOrderStat_neg (expMeasure 1) hj hjm,
    expectedOrderStat_expMeasure (by omega) (by omega), show m - (m + 1 - j) + 1 = j by omega]

/-- For `(expMeasure 1).map Neg.neg` and `1 ≤ j ≤ m`,
`expectedOrderStatProb ((expMeasure 1).map Neg.neg) j m = exp (- ∑ k ∈ Icc j m, k⁻¹)`. -/
theorem expectedOrderStatProb_map_neg_expMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    expectedOrderStatProb ((expMeasure 1).map Neg.neg) j m =
      Real.exp (- ∑ k ∈ Finset.Icc j m, (k : ℝ)⁻¹) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [expectedOrderStatProb_def, expectedOrderStat_map_neg_expMeasure hj hjm]
  change cdf (expMeasure 1).neg (- ∑ k ∈ Finset.Icc j m, (k : ℝ)⁻¹) = _
  rw [Measure.cdf_neg_of_measure_singleton_eq_zero (measure_singleton _), neg_neg,
    cdf_expMeasure_eq one_pos,
    ite_eq_left (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Nat.cast_nonneg k)),
    one_mul, sub_sub_cancel]

/-- For `logLogisticMeasure 1 1` and `1 ≤ j < m`, the quantile function is integrable against
`betaMeasure j (m - j + 1)`. -/
theorem integrable_quantile_logLogisticMeasure_betaMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    Integrable (logLogisticMeasure 1 1).quantile (betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)) := by
  have ha := beta_left_pos hj; have hb := beta_right_pos hjm.le
  have hmj : (0 : ℝ) < (m : ℝ) - (j : ℝ) := sub_pos.mpr (by exact_mod_cast hjm)
  refine ((integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (q := (1 : ℝ)) (s := (-1 : ℝ))
    ha hb).mpr ⟨by linarith, by linarith⟩).congr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)] with u hu
  rw [quantile_logLogisticMeasure one_pos one_pos hu, inv_one, Real.rpow_one, one_mul,
    Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]

/-- For `logLogisticMeasure 1 1` and `1 ≤ j < m`,
`expectedOrderStat (logLogisticMeasure 1 1) j m = j / (m - j)`. -/
theorem expectedOrderStat_logLogisticMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    expectedOrderStat (logLogisticMeasure 1 1) j m = (j : ℝ) / ((m : ℝ) - (j : ℝ)) := by
  have ha := beta_left_pos hj; have hb := beta_right_pos hjm.le
  have hmj : (0 : ℝ) < (m : ℝ) - (j : ℝ) := sub_pos.mpr (by exact_mod_cast hjm)
  have hcongr : (logLogisticMeasure 1 1).quantile =ᵐ[betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)]
      (fun u : ℝ ↦ u ^ (1 : ℝ) * (1 - u) ^ (-1 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_betaMeasure (j : ℝ) ((m : ℝ) - (j : ℝ) + 1)] with u hu
    rw [quantile_logLogisticMeasure one_pos one_pos hu, inv_one, Real.rpow_one, one_mul,
      Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  rw [expectedOrderStat_def, integral_congr_ae hcongr,
    integral_rpow_mul_one_sub_rpow_betaMeasure ha hb (by linarith) (by linarith),
    show (m : ℝ) - (j : ℝ) + 1 + -1 = ((m : ℝ) - (j : ℝ) + 1) - 1 by ring,
    beta_add_one_sub_one_div ha (by linarith)]
  congr 1; ring

/-- For `logLogisticMeasure 1 1` and `1 ≤ j < m`,
`expectedOrderStatProb (logLogisticMeasure 1 1) j m = j / m`. -/
theorem expectedOrderStatProb_logLogisticMeasure {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    expectedOrderStatProb (logLogisticMeasure 1 1) j m = (j : ℝ) / (m : ℝ) := by
  have hj_pos := beta_left_pos hj
  have hmj : (0 : ℝ) < (m : ℝ) - (j : ℝ) := sub_pos.mpr (by exact_mod_cast hjm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [expectedOrderStatProb_def, expectedOrderStat_logLogisticMeasure hj hjm,
    cdf_logLogisticMeasure_eq one_pos one_pos, ite_eq_right (not_le.mpr (div_pos hj_pos hmj)),
    div_one, Real.rpow_neg_one, inv_div]
  field_simp [hj_pos.ne', hmj.ne', hm_pos.ne']; ring

end Examples

/-! ### 3. Finite-Sample Properties of the L-Estimator -/

section FiniteSample

/-- At `j = 1, m = 1`, `expectedOrderStatEst 1 1 x` equals the sample mean. -/
@[simp]
theorem expectedOrderStatEst_one_one {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    expectedOrderStatEst 1 1 x = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
  rw [expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype le_rfl le_rfl x,
    expectedOrderStat_one_one, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin, smul_eq_mul]

/-- Averaging `expectedOrderStatEst j m x` over `j ∈ {1, …, m}` recovers the sample mean for every
nonempty sample `x : Fin n → ℝ` and every `1 ≤ m`. -/
theorem avg_expectedOrderStatEst_eq_mean {m n : ℕ} [NeZero n] (hm : 1 ≤ m) (x : Fin n → ℝ) :
    (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, expectedOrderStatEst j m x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
  let _ : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  let P_m : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μx
  have hcoord_int (k : Fin m) : Integrable (fun v : Fin m → ℝ ↦ v k) P_m := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μx) k
    have hμx_int : Integrable (id : ℝ → ℝ) μx := by
      dsimp [μx]; rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
      exact integrable_finsetSum_measure.mpr fun _ _ ↦
        (integrable_dirac (by simp)).smul_measure (by simp [NeZero.ne n])
    exact (hmp.integrable_comp aestronglyMeasurable_id).mpr hμx_int
  have hord_int (k : Fin m) : Integrable (TauCeti.orderStatistic k) P_m := by
    have hbd : ∀ v : Fin m → ℝ, ‖TauCeti.orderStatistic k v‖ ≤ ∑ r : Fin m, |v r| := fun v ↦ by
      rw [TauCeti.orderStatistic_def, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (v r)) (Finset.mem_univ (Tuple.sort v k))
    exact (integrable_finsetSum _ fun r _ ↦ (hcoord_int r).abs).mono'
      (TauCeti.measurable_orderStatistic k).aestronglyMeasurable (ae_of_all _ hbd)
  have hsum_eq : ∑ j ∈ Finset.Icc 1 m, expectedOrderStatEst j m x =
      ∑ k : Fin m, ∫ v, TauCeti.orderStatistic k v ∂P_m := by
    refine Finset.sum_bij (fun j hj ↦ (⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂
        have := congrArg Fin.val h; dsimp at this; omega)
      (fun k _ ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt k.isLt⟩, by ext; simp⟩)
      fun j hj ↦ ?_
    have hj1 := (Finset.mem_Icc.mp hj).1; have hjm := (Finset.mem_Icc.mp hj).2
    rw [expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype hj1 hjm x]
    have h1 := expectedOrderStat_eq_integral_orderStatistic μx (⟨j - 1, by omega⟩ : Fin m)
    rw [show j - 1 + 1 = j from Nat.sub_add_cancel hj1,
      integral_map (f := fun z : ℝ ↦ z) (TauCeti.measurable_orderStatistic _).aemeasurable
        aestronglyMeasurable_id] at h1
    exact h1
  rw [hsum_eq, ← integral_finsetSum _ (fun k _ ↦ hord_int k)]
  have hsort (v : Fin m → ℝ) : ∑ k : Fin m, TauCeti.orderStatistic k v = ∑ k : Fin m, v k := by
    simp_rw [TauCeti.orderStatistic_def]
    exact Fintype.sum_equiv (Tuple.sort v) _ _ fun _ ↦ rfl
  simp_rw [hsort]
  rw [integral_finsetSum _ (fun k _ ↦ hcoord_int k)]
  have hcoord_eq (k : Fin m) : ∫ v, v k ∂P_m = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μx) k
    have hm := integral_map (μ := P_m) (f := id) (measurable_pi_apply k).aemeasurable
      aestronglyMeasurable_id
    rw [hmp.map_eq] at hm
    change ∫ v, id (v k) ∂P_m = _; rw [← hm]
    change ∫ y, y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = _
    rw [← expectedOrderStat_one_one,
      ← expectedOrderStatEst_eq_expectedOrderStat_empiricalMeasureOfFintype le_rfl le_rfl x,
      expectedOrderStatEst_one_one]
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma sum_orderStatistic_weight_le_of_beta_le {n : ℕ} [NeZero n]
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hle : ∀ t : ℝ, cdf (betaMeasure a₂ b₂) t ≤ cdf (betaMeasure a₁ b₁) t) (x : Fin n → ℝ) :
    ∑ i : Fin n, TauCeti.orderStatistic i x *
        (TauCeti.regularizedIncompleteBeta a₁ b₁ (((i : ℕ) + 1 : ℝ) / n) -
          TauCeti.regularizedIncompleteBeta a₁ b₁ ((i : ℝ) / n)) ≤
      ∑ i : Fin n, TauCeti.orderStatistic i x *
        (TauCeti.regularizedIncompleteBeta a₂ b₂ (((i : ℕ) + 1 : ℝ) / n) -
          TauCeti.regularizedIncompleteBeta a₂ b₂ ((i : ℝ) / n)) := by
  let _ := isProbabilityMeasureBeta ha₁ hb₁; let _ := isProbabilityMeasureBeta ha₂ hb₂
  rw [sum_orderStatistic_beta_eq_integral ha₁ hb₁ x, sum_orderStatistic_beta_eq_integral ha₂ hb₂ x]
  let μx : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i|)
  have hC : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖μx.quantile u‖ ≤ C := fun u hu ↦ by
    have hmem : μx.quantile u ∈ Finset.univ.image x := Measure.quantile_mem_finset μx (by
      rw [ae_iff]; change (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
        (Finset.univ.image x : Set ℝ)ᶜ = 0
      rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
        (Finset.finite_toSet _).measurableSet.compl]; simp) (Set.Ioo_subset_Ioc_self hu)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    rw [← hi, Real.norm_eq_abs]; exact Finset.le_sup' (fun k : Fin n ↦ |x k|) (Finset.mem_univ i)
  have hpi := (betaMeasure a₁ b₁).isCoupling_quantileCoupling (betaMeasure a₂ b₂)
  let π := (betaMeasure a₁ b₁).quantileCoupling (betaMeasure a₂ b₂)
  have _ : IsProbabilityMeasure π := hpi.isProbabilityMeasure
  have hae1 := hpi.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_Ioo_betaMeasure a₁ b₁)
  have hae2 := hpi.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_Ioo_betaMeasure a₂ b₂)
  have h1 : ∫ u, μx.quantile u ∂betaMeasure a₁ b₁ = ∫ z, μx.quantile z.1 ∂π := by
    rw [← hpi.measurePreserving_fst.map_eq,
      integral_map measurable_fst.aemeasurable μx.measurable_quantile.aestronglyMeasurable]
  have h2 : ∫ u, μx.quantile u ∂betaMeasure a₂ b₂ = ∫ z, μx.quantile z.2 ∂π := by
    rw [← hpi.measurePreserving_snd.map_eq,
      integral_map measurable_snd.aemeasurable μx.measurable_quantile.aestronglyMeasurable]
  rw [h1, h2]
  refine integral_mono_ae
    (Integrable.of_bound (μx.measurable_quantile.comp measurable_fst).aestronglyMeasurable C
      (hae1.mono fun _ h ↦ hC _ h))
    (Integrable.of_bound (μx.measurable_quantile.comp measurable_snd).aestronglyMeasurable C
      (hae2.mono fun _ h ↦ hC _ h)) ?_
  filter_upwards [hae1, hae2,
    (betaMeasure a₁ b₁).ae_fst_le_snd_quantileCoupling (betaMeasure a₂ b₂) hle] with _ h1 h2 hle_z
  exact μx.monotoneOn_quantile h1 h2 hle_z

/-- Order-index monotonicity of `expectedOrderStatEst`: for `[NeZero n]` and `1 ≤ j < m`,
`expectedOrderStatEst j m x ≤ expectedOrderStatEst (j + 1) m x`. -/
theorem expectedOrderStatEst_le_succ_left {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j < m)
    (x : Fin n → ℝ) :
    expectedOrderStatEst j m x ≤ expectedOrderStatEst (j + 1) m x := by
  have ha₁ := beta_left_pos hj; have hb₂ := beta_right_pos (j := j + 1) (m := m) (by omega)
  simp only [expectedOrderStatEst_def, expectedOrderStatWeight_def]
  exact sum_orderStatistic_weight_le_of_beta_le ha₁ (beta_right_pos hjm.le) (by positivity) hb₂
    (fun t ↦ cdf_betaMeasure_le (a₁ := (j : ℝ)) (a₂ := ((j + 1 : ℕ) : ℝ))
      (b₁ := (m : ℝ) - (j : ℝ) + 1) (b₂ := (m : ℝ) - ((j + 1 : ℕ) : ℝ) + 1)
      ha₁ hb₂ (by push_cast; linarith) (by push_cast; linarith) t) x

/-- Sample-size monotonicity of `expectedOrderStatEst`: for `[NeZero n]` and `1 ≤ j ≤ m`,
`expectedOrderStatEst j (m + 1) x ≤ expectedOrderStatEst j m x`. -/
theorem expectedOrderStatEst_succ_right_le {j m n : ℕ} [NeZero n] (hj : 1 ≤ j) (hjm : j ≤ m)
    (x : Fin n → ℝ) :
    expectedOrderStatEst j (m + 1) x ≤ expectedOrderStatEst j m x := by
  have ha := beta_left_pos hj; have hb₂ := beta_right_pos hjm
  simp only [expectedOrderStatEst_def, expectedOrderStatWeight_def]
  exact sum_orderStatistic_weight_le_of_beta_le ha (beta_right_pos (m := m + 1) (by omega)) ha hb₂
    (fun t ↦ cdf_betaMeasure_le_of_le_right (a := (j : ℝ)) (b₁ := (m : ℝ) - (j : ℝ) + 1)
      (b₂ := ((m + 1 : ℕ) : ℝ) - (j : ℝ) + 1) ha hb₂ (by push_cast; linarith) t) x

end FiniteSample

end ProbabilityTheory
