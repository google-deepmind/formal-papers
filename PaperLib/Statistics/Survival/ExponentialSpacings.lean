module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.LinearAlgebra.Fin.PartialSums

import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Sums

/-!
# Sukhatme Exponential Spacings, Total Time on Test, and Future Order-Statistic Gaps

Order-statistic spacings, normalized spacings, the Epstein–Sobel Total Time on Test statistic
under Type-II censoring, Sukhatme's theorem (1937) and Rényi's representation (1953) for i.i.d.
exponential samples, Fisher–Neyman sufficiency factorization of the Type-II censored prefix, and
exact laws and independence of future consecutive spacings and arbitrary future order-statistic
gaps.

## Main declarations

- `ProbabilityTheory.ithOrderStat`, `ProbabilityTheory.orderStatSpacings`,
  `ProbabilityTheory.normalizedOrderStatSpacings`, `ProbabilityTheory.totalTimeOnTest`:
  1-indexed order statistics, spacings, and Total Time on Test with Abel summation.
- `ProbabilityTheory.map_orderStatSpacings_pi_expMeasure`,
  `ProbabilityTheory.map_normalizedOrderStatSpacings_pi_expMeasure`,
  `ProbabilityTheory.iIndepFun_orderStatSpacings`, `ProbabilityTheory.hasLaw_orderStatSpacings`,
  `ProbabilityTheory.iIndepFun_normalizedOrderStatSpacings`,
  `ProbabilityTheory.hasLaw_normalizedOrderStatSpacings`: Sukhatme's theorem and Rényi's
  representation.
- `ProbabilityTheory.hasLaw_totalTimeOnTest`, `ProbabilityTheory.typeIICensoredPrefixStat`,
  `ProbabilityTheory.typeIICensoredPrefixPDFReal`, `ProbabilityTheory.basePrefixFactor`,
  `ProbabilityTheory.map_orderStatistic_prefix_pi_expMeasure`,
  `ProbabilityTheory.typeIICensoredPrefixPDFReal_eq_mul_basePrefixFactor`: Gamma law of Total Time
  on Test and Fisher–Neyman sufficiency factorization.
- `ProbabilityTheory.futureSpacingsVec`,
  `ProbabilityTheory.indepFun_futureSpacingsVec_totalTimeOnTest`,
  `ProbabilityTheory.iIndepFun_futureSpacingsVec`,
  `ProbabilityTheory.hasLaw_futureSpacingsVec_apply`,
  `ProbabilityTheory.hasLaw_futureSpacingsVec_withDensity`: independence and joint density of the
  next `N` future spacings.
- `ProbabilityTheory.expOrderGapStdPDF`, `ProbabilityTheory.bivariateOrderGapStdPDF`,
  `ProbabilityTheory.bivariateOrderGapStdPDF_eq_mul`,
  `ProbabilityTheory.hasLaw_ithOrderStat_sub_eq_map_ithOrderStat`,
  `ProbabilityTheory.hasLaw_exp_neg_mul_ithOrderStat_sub`,
  `ProbabilityTheory.hasLaw_ithOrderStat_sub_withDensity`,
  `ProbabilityTheory.indepFun_bivariateOrderGap_totalTimeOnTest`,
  `ProbabilityTheory.indepFun_ithOrderStat_sub_ithOrderStat_sub`,
  `ProbabilityTheory.hasLaw_bivariateOrderGap_withDensity`,
  `ProbabilityTheory.hasLaw_cumulativeOrderGap_withDensity`,
  `ProbabilityTheory.bivariateOrderGap_witness_four`,
  `ProbabilityTheory.not_indepFun_ithOrderStat_one_two_pi_expMeasure`: future order-statistic gap
  laws, independence, and positive/negative witnesses.

## References

* Akbar Asgharzadeh, Éric Marchand, Ali Saadati Nik, *Bayesian prediction regions and density
  estimation with type-2 censored data*, arXiv:2403.06718 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. 1-Indexed Order Statistics, Spacings, and Total Time on Test -/

section DeterministicSpacings

private theorem partialSumsLinearEquiv_eq_sum_Iic {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    TauCeti.partialSumsLinearEquiv ℝ m z i = ∑ j ∈ Finset.Iic i, z j := by
  have hs : ({j : Fin m | j.val < i.succ.val} : Finset (Fin m)) = Finset.Iic i := by ext j; simp
  rw [TauCeti.partialSumsLinearEquiv_apply, Fin.partialSum, List.sum_take_ofFn, hs]

/-- The 1-indexed `i`-th order statistic `X_{i:n}` of `x : Fin n → ℝ`, equal to
`TauCeti.orderStatistic ⟨i - 1, _⟩ x` for `1 ≤ i ≤ n` and `0` outside `{1, ..., n}`. -/
noncomputable def ithOrderStat {n : ℕ} (i : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hi : 1 ≤ i ∧ i ≤ n then TauCeti.orderStatistic ⟨i - 1, by omega⟩ x else 0

theorem ithOrderStat_def {n : ℕ} (i : ℕ) (x : Fin n → ℝ) :
    ithOrderStat i x =
      if hi : 1 ≤ i ∧ i ≤ n then TauCeti.orderStatistic ⟨i - 1, by omega⟩ x else 0 := by rfl

@[simp, grind =] theorem ithOrderStat_of_mem {n i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ n)
    (x : Fin n → ℝ) : ithOrderStat i x = TauCeti.orderStatistic ⟨i - 1, by omega⟩ x := by
  simp [ithOrderStat_def, hi₁, hi₂]

/-- Monotonicity of 1-indexed order statistics on `{1, ..., n}`. -/
theorem ithOrderStat_mono {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
    (x : Fin n → ℝ) : ithOrderStat i x ≤ ithOrderStat j x := by
  rw [ithOrderStat_of_mem hi (hij.trans hj), ithOrderStat_of_mem (hi.trans hij) hj,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega))

@[fun_prop] theorem measurable_ithOrderStat {n : ℕ} (i : ℕ) :
    Measurable (ithOrderStat i : (Fin n → ℝ) → ℝ) := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · have h : (ithOrderStat i : (Fin n → ℝ) → ℝ) = TauCeti.orderStatistic ⟨i - 1, by omega⟩ :=
      funext (ithOrderStat_of_mem hi.1 hi.2)
    rw [h]; exact TauCeti.measurable_orderStatistic _
  · have h : (ithOrderStat i : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 := by ext x; simp [ithOrderStat_def, hi]
    rw [h]; exact measurable_const

/-- Consecutive order-statistic spacings of `x : Fin n → ℝ`, defined via
`(TauCeti.partialSumsLinearEquiv ℝ n).symm` applied to `i ↦ TauCeti.orderStatistic i x`. -/
noncomputable def orderStatSpacings {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (TauCeti.partialSumsLinearEquiv ℝ n).symm (fun i ↦ TauCeti.orderStatistic i x)

theorem orderStatSpacings_def {n : ℕ} (x : Fin n → ℝ) :
    orderStatSpacings x =
      (TauCeti.partialSumsLinearEquiv ℝ n).symm (fun i ↦ TauCeti.orderStatistic i x) := by rfl

/-- Normalized order-statistic spacings `W_i = (n - i) D_i` of `x : Fin n → ℝ`. -/
noncomputable def normalizedOrderStatSpacings {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ((n - i.val : ℕ) : ℝ) * orderStatSpacings x i

theorem normalizedOrderStatSpacings_def {n : ℕ} (x : Fin n → ℝ) :
    normalizedOrderStatSpacings x =
      fun i ↦ ((n - i.val : ℕ) : ℝ) * orderStatSpacings x i := by rfl

@[simp, grind =] theorem normalizedOrderStatSpacings_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    normalizedOrderStatSpacings x i = ((n - i.val : ℕ) : ℝ) * orderStatSpacings x i := by rfl

/-- The zeroth spacing of a nonempty tuple equals its minimum order statistic `X_{1:n}`. -/
@[simp] theorem orderStatSpacings_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    orderStatSpacings x 0 = TauCeti.orderStatistic 0 x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [orderStatSpacings_def, TauCeti.partialSumsLinearEquiv_symm_apply]; simp

/-- Every subsequent spacing equals the difference of adjacent order statistics. -/
@[simp] theorem orderStatSpacings_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    orderStatSpacings x i.succ =
      TauCeti.orderStatistic i.succ x - TauCeti.orderStatistic i.castSucc x := by
  rw [orderStatSpacings_def, TauCeti.partialSumsLinearEquiv_symm_apply]; simp

/-- Every order statistic equals the cumulative sum of the preceding spacings. -/
theorem orderStatistic_eq_sum_orderStatSpacings {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    TauCeti.orderStatistic i x = ∑ j ∈ Finset.Iic i, orderStatSpacings x j := by
  have h := congrFun ((TauCeti.partialSumsLinearEquiv ℝ n).apply_symm_apply
    (fun k ↦ TauCeti.orderStatistic k x)) i
  rw [← h, ← orderStatSpacings_def, partialSumsLinearEquiv_eq_sum_Iic]

private theorem orderStatistic_cast_eq_partialSums {n m : ℕ} (hm : m ≤ n)
    (x : Fin n → ℝ) (i : Fin m) :
    TauCeti.orderStatistic ⟨i.val, by omega⟩ x =
      TauCeti.partialSumsLinearEquiv ℝ m (fun j ↦ orderStatSpacings x ⟨j.val, by omega⟩) i := by
  rw [orderStatistic_eq_sum_orderStatSpacings, partialSumsLinearEquiv_eq_sum_Iic]
  symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)))
  · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    have hki : k.val ≤ i.val := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hk)
    exact ⟨⟨k.val, by omega⟩, Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr hki), rfl⟩
  · intro _ _; rfl

/-- Telescoping representation of `X_{s:n} - X_{r:n}` (`1 ≤ r ≤ s ≤ n`) as a sum of spacings. -/
theorem ithOrderStat_sub_ithOrderStat {n r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ n)
    (x : Fin n → ℝ) :
    ithOrderStat s x - ithOrderStat r x =
      ∑ j : Fin (s - r), orderStatSpacings x ⟨r + j.val, by omega⟩ := by
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ k hkr ih =>
    have hstep : ithOrderStat (k + 1) x - ithOrderStat k x =
        orderStatSpacings x ⟨k, by omega⟩ := by
      rw [ithOrderStat_of_mem (by omega) hs, ithOrderStat_of_mem (hr.trans hkr) (by omega),
        orderStatistic_eq_sum_orderStatSpacings, orderStatistic_eq_sum_orderStatSpacings]
      have hk1 : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.mk_eq_mk.mpr (by omega)
      have hset : Finset.Iic (⟨k, by omega⟩ : Fin n) =
          insert ⟨k, by omega⟩ (Finset.Iic ⟨k - 1, by omega⟩) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_iff_val_le_val]
        omega
      have hnotmem : (⟨k, by omega⟩ : Fin n) ∉ Finset.Iic (⟨k - 1, by omega⟩ : Fin n) := by
        simp only [Finset.mem_Iic, Fin.le_iff_val_le_val]; omega
      rw [hk1, hset, Finset.sum_insert hnotmem, add_sub_cancel_right]
    rw [show ithOrderStat (k + 1) x - ithOrderStat r x =
      (ithOrderStat k x - ithOrderStat r x) + (ithOrderStat (k + 1) x - ithOrderStat k x) by ring,
      ih (by omega), hstep]
    rcases Nat.exists_eq_add_of_le hkr with ⟨d, rfl⟩
    have hsub1 : d = r + d - r := by omega
    have hsub2 : d + 1 = r + d + 1 - r := by omega
    rw [← (finCongr hsub1).sum_comp, ← (finCongr hsub2).sum_comp, Fin.sum_univ_castSucc]; simp

@[fun_prop] theorem measurable_orderStatSpacings {n : ℕ} :
    Measurable (orderStatSpacings : (Fin n → ℝ) → (Fin n → ℝ)) :=
  (TauCeti.partialSumsLinearEquiv ℝ n).symm.toContinuousLinearEquiv.continuous.measurable.comp
    (by fun_prop)

@[fun_prop] theorem measurable_orderStatSpacings_apply {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ orderStatSpacings x i) :=
  (measurable_pi_apply i).comp measurable_orderStatSpacings

@[fun_prop] theorem measurable_normalizedOrderStatSpacings {n : ℕ} :
    Measurable (normalizedOrderStatSpacings : (Fin n → ℝ) → (Fin n → ℝ)) := by
  unfold normalizedOrderStatSpacings; fun_prop

@[fun_prop] theorem measurable_normalizedOrderStatSpacings_apply {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ normalizedOrderStatSpacings x i) :=
  (measurable_pi_apply i).comp measurable_normalizedOrderStatSpacings

/-- Epstein–Sobel Total Time on Test statistic under Type-II censoring at the `m`-th failure:
`∑_{i=1}^m X_{i:n} + (n - m) X_{m:n}` for `1 ≤ m ≤ n`, and `0` out of range. -/
noncomputable def totalTimeOnTest {n : ℕ} (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  if hm : 1 ≤ m ∧ m ≤ n then
    (∑ i : Fin m, TauCeti.orderStatistic ⟨i.val, by omega⟩ x) +
      ((n - m : ℕ) : ℝ) * TauCeti.orderStatistic ⟨m - 1, by omega⟩ x
  else 0

theorem totalTimeOnTest_def {n : ℕ} (m : ℕ) (x : Fin n → ℝ) :
    totalTimeOnTest m x =
      if hm : 1 ≤ m ∧ m ≤ n then
        (∑ i : Fin m, TauCeti.orderStatistic ⟨i.val, by omega⟩ x) +
          ((n - m : ℕ) : ℝ) * TauCeti.orderStatistic ⟨m - 1, by omega⟩ x
      else 0 := by rfl

@[simp, grind =] theorem totalTimeOnTest_of_mem {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (x : Fin n → ℝ) : totalTimeOnTest m x =
      (∑ i : Fin m, TauCeti.orderStatistic ⟨i.val, by omega⟩ x) +
        ((n - m : ℕ) : ℝ) * TauCeti.orderStatistic ⟨m - 1, by omega⟩ x := by
  simp [totalTimeOnTest_def, hm₁, hm₂]

@[fun_prop] theorem measurable_totalTimeOnTest {n : ℕ} (m : ℕ) :
    Measurable (totalTimeOnTest m : (Fin n → ℝ) → ℝ) := by
  by_cases hm : 1 ≤ m ∧ m ≤ n
  · have h : (totalTimeOnTest m : (Fin n → ℝ) → ℝ) = fun x ↦
        (∑ i : Fin m, TauCeti.orderStatistic ⟨i.val, by omega⟩ x) +
          ((n - m : ℕ) : ℝ) * TauCeti.orderStatistic ⟨m - 1, by omega⟩ x :=
      funext (totalTimeOnTest_of_mem hm.1 hm.2)
    rw [h]; fun_prop
  · have h : (totalTimeOnTest m : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 := by
      ext x; simp [totalTimeOnTest_def, hm]
    rw [h]; exact measurable_const

/-- Representation of `totalTimeOnTest m x` (`1 ≤ m ≤ n`) via 1-indexed order statistics. -/
theorem totalTimeOnTest_eq_sum_Icc_ithOrderStat {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (x : Fin n → ℝ) : totalTimeOnTest m x =
      (∑ i ∈ Finset.Icc 1 m, ithOrderStat i x) + ((n - m : ℕ) : ℝ) * ithOrderStat m x := by
  rw [totalTimeOnTest_of_mem hm₁ hm₂, ithOrderStat_of_mem hm₁ hm₂]
  congr 1
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ h ↦ by ext; omega)
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hk; dsimp only; omega⟩)
    (fun i _ ↦ by rw [ithOrderStat_of_mem (by omega) (by omega)]; simp)

private theorem sum_add_sub_mul_partialSumsLinearEquiv {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (z : Fin m → ℝ) :
    (∑ i : Fin m, TauCeti.partialSumsLinearEquiv ℝ m z i) +
        ((n - m : ℕ) : ℝ) * TauCeti.partialSumsLinearEquiv ℝ m z ⟨m - 1, by omega⟩ =
      ∑ j : Fin m, ((n - j.val : ℕ) : ℝ) * z j := by
  simp_rw [partialSumsLinearEquiv_eq_sum_Iic]
  have hlast : Finset.Iic (⟨m - 1, by omega⟩ : Fin m) = Finset.univ := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]; omega
  have hdouble :
      (∑ i : Fin m, ∑ j ∈ Finset.Iic i, z j) = ∑ j : Fin m, ((m - j.val : ℕ) : ℝ) * z j := by
    calc (∑ i : Fin m, ∑ j ∈ Finset.Iic i, z j)
        = ∑ i : Fin m, ∑ j : Fin m, if j ≤ i then z j else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
      _ = ∑ j : Fin m, ∑ i : Fin m, if j ≤ i then z j else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, ((m - j.val : ℕ) : ℝ) * z j := Finset.sum_congr rfl fun j _ ↦ by
          have hfilt : (Finset.univ.filter fun i : Fin m ↦ j ≤ i) = Finset.Ici j := by ext i; simp
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
  rw [hlast, hdouble, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnat : (m - j.val) + (n - m) = n - j.val := by omega
  calc ((m - j.val : ℕ) : ℝ) * z j + ((n - m : ℕ) : ℝ) * z j
      = (((m - j.val) + (n - m) : ℕ) : ℝ) * z j := by push_cast; ring
    _ = ((n - j.val : ℕ) : ℝ) * z j := by rw [hnat]

/-- **Abel summation / spacing decomposition of Total Time on Test**: for `1 ≤ m ≤ n` and any
`x : Fin n → ℝ`, `totalTimeOnTest m x` equals the sum of the first `m` normalized spacings. -/
theorem totalTimeOnTest_eq_sum_normalizedOrderStatSpacings {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (x : Fin n → ℝ) :
    totalTimeOnTest m x = ∑ i : Fin m, normalizedOrderStatSpacings x ⟨i.val, by omega⟩ := by
  rw [totalTimeOnTest_of_mem hm₁ hm₂]
  simp_rw [orderStatistic_cast_eq_partialSums hm₂ x]
  have hlast := orderStatistic_cast_eq_partialSums hm₂ x ⟨m - 1, by omega⟩
  dsimp only at hlast
  rw [hlast, sum_add_sub_mul_partialSumsLinearEquiv hm₁ hm₂]; rfl

/-- Explicit unnormalized spacing form of `totalTimeOnTest_eq_sum_normalizedOrderStatSpacings`. -/
theorem totalTimeOnTest_eq_sum_orderStatSpacings {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (x : Fin n → ℝ) : totalTimeOnTest m x =
      ∑ i : Fin m, ((n - i.val : ℕ) : ℝ) * orderStatSpacings x ⟨i.val, by omega⟩ :=
  totalTimeOnTest_eq_sum_normalizedOrderStatSpacings hm₁ hm₂ x

/-- Uncensored case (`m = n`, `1 ≤ n`): `totalTimeOnTest n x = ∑ i : Fin n, x i`. -/
theorem totalTimeOnTest_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    totalTimeOnTest n x = ∑ i : Fin n, x i := by
  rw [totalTimeOnTest_of_mem hn le_rfl, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    show (fun i : Fin n ↦ TauCeti.orderStatistic ⟨i.val, i.isLt⟩ x) =
      fun i ↦ x (Tuple.sort x i) from
      funext fun i ↦ TauCeti.orderStatistic_def i x]
  exact Equiv.sum_comp (Tuple.sort x) x

end DeterministicSpacings

/-! ### 2. Sukhatme's Theorem (1937) and Rényi's Representation (1953) -/

section SukhatmeRenyi

private theorem prod_sub_val_eq_factorial_div {n m : ℕ} (hm : m ≤ n) :
    (∏ j : Fin m, ((n - j.val : ℕ) : ℝ)) = (n.factorial : ℝ) / ((n - m).factorial : ℝ) := by
  have hmul : (∏ j : Fin m, (n - j.val)) * (n - m).factorial = n.factorial := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have hstep : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
      rw [mul_assoc, hstep]; exact ih (by omega)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  exact_mod_cast hmul

private theorem ae_forall_ne_zero_volume_pi (m : ℕ) :
    ∀ᵐ z : Fin m → ℝ ∂volume, ∀ j : Fin m, z j ≠ 0 := by
  rw [MeasureTheory.volume_pi]
  exact ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) (i := j)).eventually
      ((volume : Measure ℝ).ae_ne 0)

private theorem map_symm_eq_self_of_map_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α ≃ᵐ α) (h : μ.map e = μ) : μ.map e.symm = μ := by
  calc μ.map e.symm = (μ.map e).map e.symm := by rw [h]
    _ = μ.map (e.symm ∘ e) := Measure.map_map e.symm.measurable e.measurable
    _ = μ := by simp

private theorem strictMono_and_pos_partialSumsLinearEquiv_iff {m : ℕ} (z : Fin m → ℝ) :
    (StrictMono (TauCeti.partialSumsLinearEquiv ℝ m z) ∧
        ∀ i : Fin m, 0 < TauCeti.partialSumsLinearEquiv ℝ m z i) ↔
      ∀ j : Fin m, 0 < z j := by
  refine ⟨fun ⟨hmono, hpos⟩ j ↦ ?_, fun hz ↦ ⟨fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases m with _ | k
    · exact Fin.elim0 j
    · cases j using Fin.cases with
      | zero =>
        have h0 := hpos 0; rw [partialSumsLinearEquiv_eq_sum_Iic] at h0
        have hiic : Finset.Iic (0 : Fin (k + 1)) = {0} := by ext r; simp
        simpa [hiic] using h0
      | succ r =>
        have hlt := hmono (Fin.castSucc_lt_succ (i := r))
        have hr := congrFun ((TauCeti.partialSumsLinearEquiv ℝ (k + 1)).symm_apply_apply z) r.succ
        rw [TauCeti.partialSumsLinearEquiv_symm_apply] at hr
        simp only [Fin.cons_succ, ← Fin.succ_castSucc] at hr; linarith
  · rw [partialSumsLinearEquiv_eq_sum_Iic, partialSumsLinearEquiv_eq_sum_Iic]
    exact Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.mpr hlt.le)
      (Finset.mem_Iic.mpr le_rfl) (by simp [hlt.not_ge]) (hz i₂) fun j _ _ ↦ (hz j).le
  · rw [partialSumsLinearEquiv_eq_sum_Iic]
    exact Finset.sum_pos (fun j _ ↦ hz j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩

private theorem pi_expMeasure_eq_withDensity {m : ℕ} {r : Fin m → ℝ} (hr : ∀ j, 0 < r j) :
    (Measure.pi fun j : Fin m ↦ expMeasure (r j)) =
      (volume : Measure (Fin m → ℝ)).withDensity
        (fun z ↦ ∏ j : Fin m, exponentialPDF (r j) (z j)) := by
  have hexp (j : Fin m) : expMeasure (r j) = volume.withDensity (exponentialPDF (r j)) := by
    rw [expMeasure, gammaMeasure]; rfl
  let _ (j : Fin m) : IsProbabilityMeasure (volume.withDensity (exponentialPDF (r j))) := by
    rw [← hexp j]; exact isProbabilityMeasure_expMeasure (hr j)
  simp_rw [hexp]; rw [MeasureTheory.volume_pi]
  exact TauCeti.pi_withDensity (fun _ ↦ (volume : Measure ℝ))
    fun j ↦ (measurable_exponentialPDFReal (r j)).ennreal_ofReal

private theorem prod_exponentialPDF_falling {M k : ℕ} (hk : k ≤ M) {θ : ℝ} (hθ : 0 < θ)
    {z : Fin k → ℝ} (hz_ne : ∀ j, z j ≠ 0) :
    (∏ j : Fin k, exponentialPDF (((M - j.val : ℕ) : ℝ) * θ) (z j)) =
      ENNReal.ofReal (if ∀ j, 0 < z j then
        ((M.factorial : ℝ) / ((M - k).factorial : ℝ)) * θ ^ k *
          Real.exp (-θ * ∑ j : Fin k, ((M - j.val : ℕ) : ℝ) * z j)
      else 0) := by
  by_cases hz : ∀ j : Fin k, 0 < z j
  · rw [ite_eq_left hz, Finset.prod_congr rfl fun j _ ↦ exponentialPDF_of_nonneg (hz j).le,
      ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hθ.le) (Real.exp_nonneg _))]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, prod_sub_val_eq_factorial_div hk, ← Real.exp_sum]
    congr 2; rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun j _ ↦ by ring).symm
  · rw [ite_eq_right hz, ENNReal.ofReal_zero]
    push Not at hz; obtain ⟨j₀, hj₀_le⟩ := hz
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (exponentialPDF_of_neg (lt_of_le_of_ne hj₀_le (hz_ne j₀)))

/-- **Sukhatme's Theorem (1937), measure pushforward form**: for `0 < θ`, pushing
`(expMeasure θ)^⊗n` forward by `orderStatSpacings` yields `⨂ i, expMeasure ((n - i) * θ)`. -/
theorem map_orderStatSpacings_pi_expMeasure {n : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ).map orderStatSpacings =
      Measure.pi fun i : Fin n ↦ expMeasure (((n - i.val : ℕ) : ℝ) * θ) := by
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  let _ : NullSingletonClass (expMeasure θ) := TauCeti.Probability.nullSingletonClass_expMeasure θ
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (TauCeti.partialSumsLinearEquiv ℝ n).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (orderStatSpacings : (Fin n → ℝ) → (Fin n → ℝ)) =
      e ∘ (fun x i ↦ TauCeti.orderStatistic i x) := by ext x i; rfl
  have hvol : (volume : Measure (Fin n → ℝ)).map e = volume :=
    map_symm_eq_self_of_map_eq e.symm (TauCeti.measurePreserving_partialSumsLinearEquiv n).map_eq
  rw [he, ← Measure.map_map e.measurable (by fun_prop),
    TauCeti.Probability.map_orderStatistics_pi, pi_expMeasure_eq_withDensity (fun _ ↦ hθ),
    pi_expMeasure_eq_withDensity (fun i : Fin n ↦
      mul_pos (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) hθ)]
  have hS : MeasurableSet {y : Fin n → ℝ | StrictMono y} := TauCeti.measurableSet_setOf_strictMono
  have hnsmul : n.factorial • (volume : Measure (Fin n → ℝ)).withDensity
      ({y | StrictMono y}.indicator fun z ↦ ∏ j, exponentialPDF θ (z j)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun y ↦ (n.factorial : ℝ≥0∞) *
        ({y | StrictMono y}.indicator (fun z ↦ ∏ j, exponentialPDF θ (z j)) y)) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      ← withDensity_smul' _ _ (ENNReal.natCast_ne_top n.factorial)]; rfl
  rw [restrict_withDensity hS, ← withDensity_indicator hS, hnsmul,
    MeasurableEquiv.map_withDensity, hvol]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_ne_zero_volume_pi n] with z hz_ne
  rw [prod_exponentialPDF_falling le_rfl hθ hz_ne, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    div_one]
  change (n.factorial : ℝ≥0∞) * ({y | StrictMono y}.indicator _
    (TauCeti.partialSumsLinearEquiv ℝ n z)) = _
  set y := TauCeti.partialSumsLinearEquiv ℝ n z
  by_cases hz : ∀ i : Fin n, 0 < z i
  · obtain ⟨hmono, hy_pos⟩ := (strictMono_and_pos_partialSumsLinearEquiv_iff z).mpr hz
    rw [Set.indicator_of_mem hmono, ite_eq_left hz,
      Finset.prod_congr rfl fun i _ ↦ exponentialPDF_of_nonneg (hy_pos i).le,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hsum_y : ∑ i : Fin n, y i = ∑ i : Fin n, ((n - i.val : ℕ) : ℝ) * z i := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simpa [y] using sum_add_sub_mul_partialSumsLinearEquiv hn le_rfl z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_y, neg_mul, mul_assoc]
  · rw [ite_eq_right hz, ENNReal.ofReal_zero]; push Not at hz; obtain ⟨i₀, hi₀_le⟩ := hz
    by_cases hmono : StrictMono y
    · rw [Set.indicator_of_mem hmono]
      have hnotpos : ¬ ∀ i : Fin n, 0 < y i := fun hypos ↦
        hi₀_le.not_gt ((strictMono_and_pos_partialSumsLinearEquiv_iff z).mp ⟨hmono, hypos⟩ i₀)
      push Not at hnotpos; obtain ⟨j₀, hj₀⟩ := hnotpos
      let z0 : Fin n := ⟨0, i₀.pos⟩
      have hy0_le : y z0 ≤ 0 := (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hj₀
      have hy0_eq : y z0 = z z0 := by
        have h : y z0 = ∑ j ∈ Finset.Iic z0, z j := partialSumsLinearEquiv_eq_sum_Iic z z0
        have hiic : Finset.Iic z0 = {z0} := by ext j; simp [z0, Fin.ext_iff, Fin.le_iff_val_le_val]
        simpa [hiic] using h
      have hy0_neg : y z0 < 0 := hy0_eq ▸ lt_of_le_of_ne (hy0_eq ▸ hy0_le) (hz_ne z0)
      rw [Finset.prod_eq_zero (Finset.mem_univ z0) (exponentialPDF_of_neg hy0_neg), mul_zero]
    · simp [hmono]

/-- **Rényi's Representation (1953), measure pushforward form**: for `0 < θ`, pushing
`(expMeasure θ)^⊗n` forward by `normalizedOrderStatSpacings` leaves `(expMeasure θ)^⊗n`
invariant. -/
theorem map_normalizedOrderStatSpacings_pi_expMeasure {n : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ).map normalizedOrderStatSpacings =
      Measure.pi fun _ : Fin n ↦ expMeasure θ := by
  let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ ((n - i.val : ℕ) : ℝ) * z i
  have hcomp : (normalizedOrderStatSpacings : (Fin n → ℝ) → (Fin n → ℝ)) =
      scale ∘ orderStatSpacings := by ext x i; rfl
  let _ (i : Fin n) : IsProbabilityMeasure (expMeasure (((n - i.val : ℕ) : ℝ) * θ)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt i.isLt) hθ)
  let _ (i : Fin n) : IsProbabilityMeasure
      ((expMeasure (((n - i.val : ℕ) : ℝ) * θ)).map (fun t : ℝ ↦ ((n - i.val : ℕ) : ℝ) * t)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_orderStatSpacings,
    map_orderStatSpacings_pi_expMeasure hθ]
  refine (Measure.pi_map_pi (μ := fun i : Fin n ↦ expMeasure (((n - i.val : ℕ) : ℝ) * θ))
    (f := fun (i : Fin n) (t : ℝ) ↦ ((n - i.val : ℕ) : ℝ) * t) (fun _ ↦ by fun_prop)).trans ?_
  congr 1; ext i
  have hc : (0 : ℝ) < ((n - i.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  rw [TauCeti.Probability.expMeasure_map_const_mul hc, mul_div_cancel_left₀ _ hc.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem hasLaw_orderStatSpacings_vec {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ) :
    HasLaw (fun ω ↦ orderStatSpacings (fun j ↦ X j ω))
      (Measure.pi fun i : Fin n ↦ expMeasure (((n - i.val : ℕ) : ℝ) * θ)) P := by
  rw [← map_orderStatSpacings_pi_expMeasure hθ]
  exact (hasLaw_map measurable_orderStatSpacings.aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)

/-- **Sukhatme's Theorem (marginal law)**: the `i`-th spacing of `n` i.i.d. `expMeasure θ`
variables (`0 < θ`) has law `expMeasure ((n - i) * θ)`. -/
theorem hasLaw_orderStatSpacings {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ)
    (i : Fin n) : HasLaw (fun ω ↦ orderStatSpacings (fun j ↦ X j ω) i)
      (expMeasure (((n - i.val : ℕ) : ℝ) * θ)) P := by
  let _ (k : Fin n) : IsProbabilityMeasure (expMeasure (((n - k.val : ℕ) : ℝ) * θ)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt k.isLt) hθ)
  exact (measurePreserving_eval _ i).fun_comp_hasLaw (hasLaw_orderStatSpacings_vec hindep hlaw hθ)

/-- **Sukhatme's Theorem (mutual independence)**: the `n` consecutive order-statistic spacings of
an i.i.d. `expMeasure θ` sample (`0 < θ`) are mutually independent. -/
theorem iIndepFun_orderStatSpacings {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ) :
    iIndepFun (fun i ω ↦ orderStatSpacings (fun j ↦ X j ω) i) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi fun i ↦ hasLaw_orderStatSpacings hindep hlaw hθ i).mpr
    (hasLaw_orderStatSpacings_vec hindep hlaw hθ)

private theorem hasLaw_normalizedOrderStatSpacings_vec {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ) :
    HasLaw (fun ω ↦ normalizedOrderStatSpacings (fun j ↦ X j ω))
      (Measure.pi fun _ : Fin n ↦ expMeasure θ) P := by
  rw [← map_normalizedOrderStatSpacings_pi_expMeasure hθ]
  exact (hasLaw_map measurable_normalizedOrderStatSpacings.aemeasurable).fun_comp
    (hindep.hasLaw_pi hlaw)

/-- **Rényi's Representation (marginal law)**: each normalized spacing `W_i = (n - i) D_i` of an
i.i.d. `expMeasure θ` sample (`0 < θ`) has law `expMeasure θ`. -/
theorem hasLaw_normalizedOrderStatSpacings {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ)
    (i : Fin n) :
    HasLaw (fun ω ↦ normalizedOrderStatSpacings (fun j ↦ X j ω) i) (expMeasure θ) P := by
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  exact (measurePreserving_eval _ i).fun_comp_hasLaw
    (hasLaw_normalizedOrderStatSpacings_vec hindep hlaw hθ)

/-- **Rényi's Representation (mutual independence)**: the `n` normalized spacings of an i.i.d.
`expMeasure θ` sample (`0 < θ`) are mutually independent `expMeasure θ` variables. -/
theorem iIndepFun_normalizedOrderStatSpacings {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ) :
    iIndepFun (fun i ω ↦ normalizedOrderStatSpacings (fun j ↦ X j ω) i) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi
    fun i ↦ hasLaw_normalizedOrderStatSpacings hindep hlaw hθ i).mpr
    (hasLaw_normalizedOrderStatSpacings_vec hindep hlaw hθ)

end SukhatmeRenyi

/-! ### 3. Total Time on Test, Sufficiency Factorization, and Future Gaps -/

section CensoredSufficiencyAndFutureGaps

private theorem map_precomp_pi {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {emb : κ → ι} (hemb : Function.Injective emb) :
    (Measure.pi μ).map (fun x (j : κ) ↦ x (emb j)) = Measure.pi (fun j ↦ μ (emb j)) :=
  (((iIndepFun_pi (μ := μ) (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
    hemb).hasLaw_pi fun j ↦ (measurePreserving_eval μ (emb j)).hasLaw).map_eq

private theorem indepFun_of_disjoint_orderStatSpacings
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {n : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P) (hθ : 0 < θ)
    (A B : Finset (Fin n)) (hAB : Disjoint A B)
    {φ : (A → ℝ) → α} {ψ : (B → ℝ) → β} (hφ : Measurable φ) (hψ : Measurable ψ) :
    IndepFun (fun ω ↦ φ (fun i : A ↦ orderStatSpacings (fun k ↦ X k ω) i.val))
      (fun ω ↦ ψ (fun j : B ↦ orderStatSpacings (fun k ↦ X k ω) j.val)) P :=
  ((iIndepFun_orderStatSpacings hindep hlaw hθ).indepFun_finset₀ A B hAB
    fun k ↦ (hasLaw_orderStatSpacings hindep hlaw hθ k).aemeasurable).comp hφ hψ

/-- **Epstein–Sobel Total Time on Test Gamma Law**: for `1 ≤ m ≤ n` and `0 < θ`, the Type-II
censored Total Time on Test statistic has law `gammaMeasure m θ`. -/
theorem hasLaw_totalTimeOnTest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n) :
    HasLaw (fun ω ↦ totalTimeOnTest m (fun j ↦ X j ω)) (gammaMeasure m θ) P := by
  let emb : Fin m → Fin n := fun i ↦ ⟨i.val, by omega⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure
    ((iIndepFun_normalizedOrderStatSpacings hindep hlaw hθ).precomp hemb) hθ
    (fun i ↦ hasLaw_normalizedOrderStatSpacings hindep hlaw hθ (emb i))
  rw [Fintype.card_fin] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun ω ↦
    totalTimeOnTest_eq_sum_normalizedOrderStatSpacings hm₁ hm₂ (fun j ↦ X j ω))

/-- Type-II censored prefix sufficient statistic functional
`(∑ i : Fin m, u i) + (n - m) * u (m - 1)` on a prefix vector `u : Fin m → ℝ`. -/
noncomputable def typeIICensoredPrefixStat (m : ℕ) (u : Fin m → ℝ) (n : ℕ) : ℝ :=
  if hm : 1 ≤ m then (∑ i : Fin m, u i) + ((n - m : ℕ) : ℝ) * u ⟨m - 1, by omega⟩ else 0

theorem typeIICensoredPrefixStat_def (m : ℕ) (u : Fin m → ℝ) (n : ℕ) :
    typeIICensoredPrefixStat m u n =
      if hm : 1 ≤ m then (∑ i : Fin m, u i) + ((n - m : ℕ) : ℝ) * u ⟨m - 1, by omega⟩
      else 0 := by rfl

@[simp, grind =] theorem typeIICensoredPrefixStat_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → ℝ) (n : ℕ) : typeIICensoredPrefixStat m u n =
      (∑ i : Fin m, u i) + ((n - m : ℕ) : ℝ) * u ⟨m - 1, by omega⟩ := by
  simp [typeIICensoredPrefixStat_def, hm]

@[fun_prop] theorem measurable_typeIICensoredPrefixStat (m n : ℕ) :
    Measurable (fun u : Fin m → ℝ ↦ typeIICensoredPrefixStat m u n) := by
  by_cases hm : 1 ≤ m
  · have h : (fun u : Fin m → ℝ ↦ typeIICensoredPrefixStat m u n) =
        fun u ↦ (∑ i : Fin m, u i) + ((n - m : ℕ) : ℝ) * u ⟨m - 1, by omega⟩ :=
      funext fun u ↦ typeIICensoredPrefixStat_of_one_le hm u n
    rw [h]; fun_prop
  · have h : (fun u : Fin m → ℝ ↦ typeIICensoredPrefixStat m u n) = fun _ ↦ 0 := by
      ext u; simp [typeIICensoredPrefixStat_def, hm]
    rw [h]; exact measurable_const

/-- Evaluating `typeIICensoredPrefixStat` on the first `m` order statistics (`1 ≤ m ≤ n`) recovers
`totalTimeOnTest m x`. -/
theorem typeIICensoredPrefixStat_orderStatistic {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    (x : Fin n → ℝ) :
    typeIICensoredPrefixStat m (fun i : Fin m ↦ TauCeti.orderStatistic ⟨i.val, by omega⟩ x) n =
      totalTimeOnTest m x := by
  rw [typeIICensoredPrefixStat_of_one_le hm₁, totalTimeOnTest_of_mem hm₁ hm₂]

/-- Parameter-free base factor `(n! / (n - m)!)` on `{u : Fin m → ℝ | StrictMono u ∧ ∀ i, 0 < u i}`
for the Fisher–Neyman factorization of the Type-II censored prefix density. -/
noncomputable def basePrefixFactor (n m : ℕ) (u : Fin m → ℝ) : ℝ :=
  if 1 ≤ m ∧ m ≤ n ∧ StrictMono u ∧ (∀ i, 0 < u i) then
    (n.factorial : ℝ) / ((n - m).factorial : ℝ)
  else 0

theorem basePrefixFactor_def (n m : ℕ) (u : Fin m → ℝ) :
    basePrefixFactor n m u =
      if 1 ≤ m ∧ m ≤ n ∧ StrictMono u ∧ (∀ i, 0 < u i) then
        (n.factorial : ℝ) / ((n - m).factorial : ℝ)
      else 0 := by rfl

@[simp, grind =] theorem basePrefixFactor_of_strictMono {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    {u : Fin m → ℝ} (hmono : StrictMono u) (hpos : ∀ i, 0 < u i) :
    basePrefixFactor n m u = (n.factorial : ℝ) / ((n - m).factorial : ℝ) := by
  simp [basePrefixFactor_def, hm₁, hm₂, hmono, hpos]

@[fun_prop] theorem measurable_basePrefixFactor (n m : ℕ) :
    Measurable (basePrefixFactor n m) := by
  by_cases hmn : 1 ≤ m ∧ m ≤ n
  · have hset : MeasurableSet {u : Fin m → ℝ | StrictMono u ∧ ∀ i, 0 < u i} := by
      have heq : {u : Fin m → ℝ | StrictMono u ∧ ∀ i, 0 < u i} =
          {u : Fin m → ℝ | StrictMono u} ∩
            ⋂ i : Fin m, (fun u : Fin m → ℝ ↦ u i) ⁻¹' Set.Ioi 0 := by ext u; simp
      rw [heq]; exact TauCeti.measurableSet_setOf_strictMono.inter
        (MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Ioi)
    have hfun : basePrefixFactor n m = {u : Fin m → ℝ | StrictMono u ∧ ∀ i, 0 < u i}.indicator
        (fun _ ↦ (n.factorial : ℝ) / ((n - m).factorial : ℝ)) := by
      ext u; by_cases h : StrictMono u ∧ ∀ i, 0 < u i <;>
        simp [basePrefixFactor_def, hmn.1, hmn.2, h]
    rw [hfun]; exact measurable_const.indicator hset
  · have hfun : basePrefixFactor n m = fun _ ↦ 0 := by
      ext u; have h' : ¬ (1 ≤ m ∧ m ≤ n ∧ StrictMono u ∧ ∀ i, 0 < u i) := by tauto
      simp [basePrefixFactor_def, h']
    rw [hfun]; exact measurable_const

/-- Joint Lebesgue probability density of the Type-II censored prefix `(X_{1:n}, ..., X_{m:n})`
for an `n`-sample from `expMeasure θ`. -/
noncomputable def typeIICensoredPrefixPDFReal (n m : ℕ) (θ : ℝ) (u : Fin m → ℝ) : ℝ :=
  if 1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧ StrictMono u ∧ (∀ i, 0 < u i) then
    ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) * θ ^ m *
      Real.exp (-θ * typeIICensoredPrefixStat m u n)
  else 0

theorem typeIICensoredPrefixPDFReal_def (n m : ℕ) (θ : ℝ) (u : Fin m → ℝ) :
    typeIICensoredPrefixPDFReal n m θ u =
      if 1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧ StrictMono u ∧ (∀ i, 0 < u i) then
        ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) * θ ^ m *
          Real.exp (-θ * typeIICensoredPrefixStat m u n)
      else 0 := by rfl

@[simp, grind =] theorem typeIICensoredPrefixPDFReal_of_strictMono {n m : ℕ} {θ : ℝ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ n) (hθ : 0 < θ) {u : Fin m → ℝ}
    (hmono : StrictMono u) (hpos : ∀ i, 0 < u i) :
    typeIICensoredPrefixPDFReal n m θ u =
      ((n.factorial : ℝ) / ((n - m).factorial : ℝ)) * θ ^ m *
        Real.exp (-θ * typeIICensoredPrefixStat m u n) := by
  simp [typeIICensoredPrefixPDFReal_def, hm₁, hm₂, hθ, hmono, hpos]

theorem typeIICensoredPrefixPDFReal_nonneg (n m : ℕ) (θ : ℝ) (u : Fin m → ℝ) :
    0 ≤ typeIICensoredPrefixPDFReal n m θ u := by
  rw [typeIICensoredPrefixPDFReal_def]
  split_ifs with h
  · obtain ⟨_, _, hθ, _, _⟩ := h; positivity
  · exact le_rfl

/-- **Fisher–Neyman sufficiency factorization of the Type-II censored prefix density**: for
`0 < θ`, `typeIICensoredPrefixPDFReal n m θ u` factors into `basePrefixFactor n m u` times
`θ ^ m * exp (-θ * typeIICensoredPrefixStat m u n)`. -/
theorem typeIICensoredPrefixPDFReal_eq_mul_basePrefixFactor (n m : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (u : Fin m → ℝ) :
    typeIICensoredPrefixPDFReal n m θ u =
      basePrefixFactor n m u * (θ ^ m * Real.exp (-θ * typeIICensoredPrefixStat m u n)) := by
  rw [typeIICensoredPrefixPDFReal_def, basePrefixFactor_def]
  by_cases h : 1 ≤ m ∧ m ≤ n ∧ StrictMono u ∧ ∀ i, 0 < u i
  · obtain ⟨hm₁, hm₂, hmono, hpos⟩ := h
    rw [ite_eq_left ⟨hm₁, hm₂, hθ, hmono, hpos⟩, ite_eq_left ⟨hm₁, hm₂, hmono, hpos⟩, mul_assoc]
  · have h' : ¬ (1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧ StrictMono u ∧ ∀ i, 0 < u i) := by tauto
    rw [ite_eq_right h', ite_eq_right h, zero_mul]

@[fun_prop] theorem measurable_typeIICensoredPrefixPDFReal (n m : ℕ) (θ : ℝ) :
    Measurable (typeIICensoredPrefixPDFReal n m θ) := by
  by_cases hθ : 0 < θ
  · have h : typeIICensoredPrefixPDFReal n m θ = fun u ↦
        basePrefixFactor n m u * (θ ^ m * Real.exp (-θ * typeIICensoredPrefixStat m u n)) :=
      funext (typeIICensoredPrefixPDFReal_eq_mul_basePrefixFactor n m hθ)
    rw [h]; fun_prop
  · have h : typeIICensoredPrefixPDFReal n m θ = fun _ ↦ 0 := by
      ext u; have h' : ¬ (1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧ StrictMono u ∧ ∀ i, 0 < u i) := by tauto
      simp [typeIICensoredPrefixPDFReal_def, h']
    rw [h]; exact measurable_const

/-- **Joint Lebesgue density of the Type-II censored prefix**: for `1 ≤ m ≤ n` and `0 < θ`,
the joint law of the first `m` order statistics under `(expMeasure θ)^⊗n` has Lebesgue density
`typeIICensoredPrefixPDFReal n m θ`. -/
theorem map_orderStatistic_prefix_pi_expMeasure {n m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ n)
    {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure θ).map
        (fun x (i : Fin m) ↦ TauCeti.orderStatistic ⟨i.val, by omega⟩ x) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (typeIICensoredPrefixPDFReal n m θ u)) := by
  let emb : Fin m → Fin n := fun j ↦ ⟨j.val, by omega⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let proj : (Fin n → ℝ) → (Fin m → ℝ) := fun z j ↦ z (emb j)
  let ps : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (TauCeti.partialSumsLinearEquiv ℝ m).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hps_symm (u : Fin m → ℝ) : ps.symm u = (TauCeti.partialSumsLinearEquiv ℝ m).symm u := rfl
  have hpref : (fun (x : Fin n → ℝ) (i : Fin m) ↦ TauCeti.orderStatistic ⟨i.val, by omega⟩ x) =
      ps ∘ proj ∘ orderStatSpacings :=
    funext fun x ↦ funext (orderStatistic_cast_eq_partialSums hm₂ x)
  let _ (k : Fin n) : IsProbabilityMeasure (expMeasure (((n - k.val : ℕ) : ℝ) * θ)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt k.isLt) hθ)
  have hproj_meas : Measurable proj := by fun_prop
  have hvol_ps : (volume : Measure (Fin m → ℝ)).map ps = volume :=
    (TauCeti.measurePreserving_partialSumsLinearEquiv m).map_eq
  have hae_symm : ∀ᵐ u : Fin m → ℝ ∂volume, ∀ j : Fin m, ps.symm u j ≠ 0 :=
    (MeasurePreserving.mk ps.symm.measurable (map_symm_eq_self_of_map_eq ps hvol_ps))
      |>.quasiMeasurePreserving.ae (ae_forall_ne_zero_volume_pi m)
  rw [hpref, ← Measure.map_map ps.measurable (hproj_meas.comp measurable_orderStatSpacings),
    ← Measure.map_map hproj_meas measurable_orderStatSpacings,
    map_orderStatSpacings_pi_expMeasure hθ, map_precomp_pi hemb]
  simp only [emb]
  rw [pi_expMeasure_eq_withDensity (fun j : Fin m ↦
    mul_pos (by exact_mod_cast (by omega : 0 < n - j.val)) hθ),
    MeasurableEquiv.map_withDensity, hvol_ps]
  refine withDensity_congr_ae ?_
  filter_upwards [hae_symm] with u hu_ne
  rw [prod_exponentialPDF_falling hm₂ hθ hu_ne]; congr 1
  set z := ps.symm u
  have hu_eq : u = TauCeti.partialSumsLinearEquiv ℝ m z := by simp [z, hps_symm]
  have hiff : (StrictMono u ∧ ∀ i : Fin m, 0 < u i) ↔ ∀ j : Fin m, 0 < z j := by
    rw [hu_eq, strictMono_and_pos_partialSumsLinearEquiv_iff]
  by_cases hz : ∀ j : Fin m, 0 < z j
  · obtain ⟨hmono, hupos⟩ := hiff.mpr hz
    rw [ite_eq_left hz, typeIICensoredPrefixPDFReal_of_strictMono hm₁ hm₂ hθ hmono hupos,
      typeIICensoredPrefixStat_of_one_le hm₁, hu_eq,
      sum_add_sub_mul_partialSumsLinearEquiv hm₁ hm₂ z]
  · have hnot : ¬ (1 ≤ m ∧ m ≤ n ∧ 0 < θ ∧ StrictMono u ∧ ∀ i : Fin m, 0 < u i) :=
      fun ⟨_, _, _, h1, h2⟩ ↦ hz (hiff.mp ⟨h1, h2⟩)
    rw [ite_eq_right hz, typeIICensoredPrefixPDFReal_def, ite_eq_right hnot]

/-! #### Next `N` Future Consecutive Spacings -/

/-- Vector of the next `N` consecutive future spacings
`Z_j = X_{m + j + 1 : n} - X_{m + j : n}` (`j : Fin N`) after the `m`-th failure. -/
noncomputable def futureSpacingsVec {n : ℕ} (m N : ℕ) (x : Fin n → ℝ) : Fin N → ℝ :=
  fun j ↦ ithOrderStat (m + j.val + 1) x - ithOrderStat (m + j.val) x

theorem futureSpacingsVec_def {n : ℕ} (m N : ℕ) (x : Fin n → ℝ) :
    futureSpacingsVec m N x =
      fun j ↦ ithOrderStat (m + j.val + 1) x - ithOrderStat (m + j.val) x := by rfl

@[simp, grind =] theorem futureSpacingsVec_apply {n : ℕ} (m N : ℕ) (x : Fin n → ℝ) (j : Fin N) :
    futureSpacingsVec m N x j = ithOrderStat (m + j.val + 1) x - ithOrderStat (m + j.val) x := by
      rfl

@[fun_prop] theorem measurable_futureSpacingsVec {n : ℕ} (m N : ℕ) :
    Measurable (futureSpacingsVec m N : (Fin n → ℝ) → (Fin N → ℝ)) := by
  unfold futureSpacingsVec; fun_prop

@[fun_prop] theorem measurable_futureSpacingsVec_apply {n : ℕ} (m N : ℕ) (j : Fin N) :
    Measurable (fun x : Fin n → ℝ ↦ futureSpacingsVec m N x j) :=
  (measurable_pi_apply j).comp (measurable_futureSpacingsVec m N)

/-- For `1 ≤ m` and `m + N ≤ n`, `futureSpacingsVec m N x j = orderStatSpacings x ⟨m + j, _⟩`. -/
theorem futureSpacingsVec_eq_orderStatSpacings {n m N : ℕ} (hm : 1 ≤ m) (hmN : m + N ≤ n)
    (x : Fin n → ℝ) (j : Fin N) :
    futureSpacingsVec m N x j = orderStatSpacings x ⟨m + j.val, by omega⟩ := by
  rw [futureSpacingsVec_apply, ithOrderStat_sub_ithOrderStat (by omega) (by omega) (by omega) x]
  have h1 : 1 = m + j.val + 1 - (m + j.val) := by omega
  rw [← (finCongr h1).sum_comp]; simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Independence of future spacings from Total Time on Test**: for `1 ≤ m`, `m + N ≤ n`, and
`0 < θ`, `futureSpacingsVec m N` is independent of `totalTimeOnTest m`. -/
theorem indepFun_futureSpacingsVec_totalTimeOnTest {n m N : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmN : m + N ≤ n) :
    IndepFun (fun ω ↦ futureSpacingsVec m N (fun k ↦ X k ω))
      (fun ω ↦ totalTimeOnTest m (fun k ↦ X k ω)) P := by
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val)
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < m)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB; omega
  have h := indepFun_of_disjoint_orderStatSpacings hindep hlaw hθ A B hAB
    (φ := fun (u : A → ℝ) (j : Fin N) ↦ u ⟨⟨m + j.val, by omega⟩, by simp [A]⟩)
    (ψ := fun v : B → ℝ ↦ ∑ i : Fin m, ((n - i.val : ℕ) : ℝ) * v ⟨⟨i.val, by omega⟩, by simp [B]⟩)
    (by fun_prop) (by fun_prop)
  convert h using 1
  · ext ω j; exact futureSpacingsVec_eq_orderStatSpacings hm hmN (fun k ↦ X k ω) j
  · ext ω; exact totalTimeOnTest_eq_sum_orderStatSpacings hm (by omega) (fun k ↦ X k ω)

/-- **Mutual independence of future spacings**: for `1 ≤ m`, `m + N ≤ n`, and `0 < θ`, the
coordinates of `futureSpacingsVec m N` are mutually independent. -/
theorem iIndepFun_futureSpacingsVec {n m N : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmN : m + N ≤ n) :
    iIndepFun (fun j ω ↦ futureSpacingsVec m N (fun k ↦ X k ω) j) P := by
  have hemb : Function.Injective (fun j : Fin N ↦ (⟨m + j.val, by omega⟩ : Fin n)) :=
    fun _ _ h ↦ by ext; have hv := Fin.mk.inj h; omega
  convert (iIndepFun_orderStatSpacings hindep hlaw hθ).precomp hemb using 1
  ext j ω; exact futureSpacingsVec_eq_orderStatSpacings hm hmN (fun k ↦ X k ω) j

/-- **Marginal exponential law of each future spacing**: for `1 ≤ m`, `m + N ≤ n`, and `0 < θ`,
the `j`-th future spacing has law `expMeasure ((n - m - j) * θ)`. -/
theorem hasLaw_futureSpacingsVec_apply {n m N : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmN : m + N ≤ n) (j : Fin N) :
    HasLaw (fun ω ↦ futureSpacingsVec m N (fun k ↦ X k ω) j)
      (expMeasure (((n - m - j.val : ℕ) : ℝ) * θ)) P := by
  have h := hasLaw_orderStatSpacings hindep hlaw hθ ⟨m + j.val, by omega⟩
  simp only [show n - (m + j.val) = n - m - j.val by omega] at h
  exact h.congr (Filter.Eventually.of_forall fun ω ↦
    futureSpacingsVec_eq_orderStatSpacings hm hmN (fun k ↦ X k ω) j)

private theorem hasLaw_futureSpacingsVec {n m N : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmN : m + N ≤ n) :
    HasLaw (fun ω ↦ futureSpacingsVec m N (fun k ↦ X k ω))
      (Measure.pi fun j : Fin N ↦ expMeasure (((n - m - j.val : ℕ) : ℝ) * θ)) P :=
  (iIndepFun_futureSpacingsVec hindep hlaw hθ hm hmN).hasLaw_pi
    fun j ↦ hasLaw_futureSpacingsVec_apply hindep hlaw hθ hm hmN j

/-- **Joint Lebesgue density of the next `N` future spacings**: for `1 ≤ m`, `m + N ≤ n`, and
`0 < θ`, `futureSpacingsVec m N (X · ω)` has Lebesgue density
`((n - m)! / (n - m - N)!) * θ ^ N * exp (-θ * ∑ j, (n - m - j) * z j)` on `{z | ∀ j, 0 < z j}`
and `0` elsewhere. -/
theorem hasLaw_futureSpacingsVec_withDensity {n m N : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmN : m + N ≤ n) :
    HasLaw (fun ω ↦ futureSpacingsVec m N (fun k ↦ X k ω))
      (volume.withDensity fun z : Fin N → ℝ ↦
        ENNReal.ofReal (if ∀ j, 0 < z j then
          (((n - m).factorial : ℝ) / ((n - m - N).factorial : ℝ)) * θ ^ N *
            Real.exp (-θ * ∑ j : Fin N, ((n - m - j.val : ℕ) : ℝ) * z j)
        else 0)) P := by
  set target : Measure (Fin N → ℝ) := volume.withDensity _
  have hvec := hasLaw_futureSpacingsVec hindep hlaw hθ hm hmN
  suffices hdens : (Measure.pi fun j : Fin N ↦ expMeasure (((n - m - j.val : ℕ) : ℝ) * θ)) =
    target by
    rwa [← hdens]
  rw [pi_expMeasure_eq_withDensity (fun j : Fin N ↦
    mul_pos (by exact_mod_cast (by omega : 0 < n - m - j.val)) hθ)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_forall_ne_zero_volume_pi N] with z hz_ne
  exact prod_exponentialPDF_falling (by omega : N ≤ n - m) hθ hz_ne

/-! #### Arbitrary Future Order-Statistic Gaps -/

/-- Factorial form of `1 / beta c₁ c₂` at positive integers `1 ≤ c₁`, `1 ≤ c₂`. -/
theorem one_div_beta_nat_eq_factorial {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    1 / beta (c₁ : ℝ) (c₂ : ℝ) =
      ((c₁ + c₂ - 1).factorial : ℝ) / (((c₁ - 1).factorial : ℝ) * ((c₂ - 1).factorial : ℝ)) := by
  rw [beta, show (c₁ : ℝ) + (c₂ : ℝ) = ((c₁ + c₂ - 1 : ℕ) : ℝ) + 1 from
      by exact_mod_cast (by omega : c₁ + c₂ = (c₁ + c₂ - 1) + 1),
    show (c₁ : ℝ) = ((c₁ - 1 : ℕ) : ℝ) + 1 from by exact_mod_cast (by omega : c₁ = (c₁ - 1) + 1),
    show (c₂ : ℝ) = ((c₂ - 1 : ℕ) : ℝ) + 1 from by exact_mod_cast (by omega : c₂ = (c₂ - 1) + 1),
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    one_div_div]

/-- Standard (unit-rate) exponential order-statistic gap density
`(1 / beta c₁ c₂) * (1 - exp (-u)) ^ (c₁ - 1) * exp (-c₂ * u)` on `(0, ∞)`. -/
noncomputable def expOrderGapStdPDF (c₁ c₂ : ℕ) (u : ℝ) : ℝ :=
  if 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 0 < u then
    (1 / beta (c₁ : ℝ) (c₂ : ℝ)) * (1 - Real.exp (-u)) ^ (c₁ - 1) * Real.exp (-(c₂ : ℝ) * u)
  else 0

theorem expOrderGapStdPDF_def (c₁ c₂ : ℕ) (u : ℝ) :
    expOrderGapStdPDF c₁ c₂ u =
      if 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 0 < u then
        (1 / beta (c₁ : ℝ) (c₂ : ℝ)) * (1 - Real.exp (-u)) ^ (c₁ - 1) *
          Real.exp (-(c₂ : ℝ) * u)
      else 0 := by rfl

@[simp, grind =] theorem expOrderGapStdPDF_of_pos {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    {u : ℝ} (hu : 0 < u) : expOrderGapStdPDF c₁ c₂ u =
      (1 / beta (c₁ : ℝ) (c₂ : ℝ)) * (1 - Real.exp (-u)) ^ (c₁ - 1) *
        Real.exp (-(c₂ : ℝ) * u) := by
  simp [expOrderGapStdPDF_def, hc₁, hc₂, hu]

/-- Factorial form of `expOrderGapStdPDF` on `(0, ∞)` when `1 ≤ c₁` and `1 ≤ c₂`. -/
theorem expOrderGapStdPDF_eq_factorial {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    {u : ℝ} (hu : 0 < u) : expOrderGapStdPDF c₁ c₂ u =
      (((c₁ + c₂ - 1).factorial : ℝ) /
        (((c₁ - 1).factorial : ℝ) * ((c₂ - 1).factorial : ℝ))) *
        (1 - Real.exp (-u)) ^ (c₁ - 1) * Real.exp (-(c₂ : ℝ) * u) := by
  rw [expOrderGapStdPDF_of_pos hc₁ hc₂ hu, one_div_beta_nat_eq_factorial hc₁ hc₂]

theorem expOrderGapStdPDF_nonneg (c₁ c₂ : ℕ) (u : ℝ) : 0 ≤ expOrderGapStdPDF c₁ c₂ u := by
  rw [expOrderGapStdPDF_def]; split_ifs with h
  · obtain ⟨hc₁, hc₂, hu⟩ := h
    have hb : 0 < beta (c₁ : ℝ) (c₂ : ℝ) := beta_pos (by exact_mod_cast hc₁) (by exact_mod_cast hc₂)
    have hexp : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    positivity
  · exact le_rfl

@[fun_prop] theorem measurable_expOrderGapStdPDF (c₁ c₂ : ℕ) :
    Measurable (expOrderGapStdPDF c₁ c₂) := by
  by_cases hc : 1 ≤ c₁ ∧ 1 ≤ c₂
  · have h : expOrderGapStdPDF c₁ c₂ = (Set.Ioi (0 : ℝ)).indicator (fun u ↦
        (1 / beta (c₁ : ℝ) (c₂ : ℝ)) * (1 - Real.exp (-u)) ^ (c₁ - 1) *
          Real.exp (-(c₂ : ℝ) * u)) := by
      ext u; by_cases hu : 0 < u <;> simp [expOrderGapStdPDF_def, hc.1, hc.2, hu]
    rw [h]; exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  · have h : expOrderGapStdPDF c₁ c₂ = fun _ ↦ 0 := by
      ext u; have h' : ¬ (1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 0 < u) := by tauto
      simp [expOrderGapStdPDF_def, h']
    rw [h]; exact measurable_const

/-- Standard (unit-rate) bivariate order-statistic gap density on `(0, ∞) × (0, ∞)` for
`1 ≤ m < r < s ≤ n`. -/
noncomputable def bivariateOrderGapStdPDF (n m r s : ℕ) (y : ℝ × ℝ) : ℝ :=
  if 1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < y.1 ∧ 0 < y.2 then
    (((n - m).factorial : ℝ) /
      (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) * ((n - s).factorial : ℝ))) *
      (1 - Real.exp (-y.1)) ^ (r - m - 1) * (1 - Real.exp (-y.2)) ^ (s - r - 1) *
      Real.exp (-(((n - r + 1 : ℕ) : ℝ) * y.1 + ((n - s + 1 : ℕ) : ℝ) * y.2))
  else 0

theorem bivariateOrderGapStdPDF_def (n m r s : ℕ) (y : ℝ × ℝ) :
    bivariateOrderGapStdPDF n m r s y =
      if 1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < y.1 ∧ 0 < y.2 then
        (((n - m).factorial : ℝ) /
          (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) *
            ((n - s).factorial : ℝ))) *
          (1 - Real.exp (-y.1)) ^ (r - m - 1) * (1 - Real.exp (-y.2)) ^ (s - r - 1) *
          Real.exp (-(((n - r + 1 : ℕ) : ℝ) * y.1 + ((n - s + 1 : ℕ) : ℝ) * y.2))
      else 0 := by rfl

@[simp, grind =] theorem bivariateOrderGapStdPDF_of_pos {n m r s : ℕ}
    (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n)
    {y : ℝ × ℝ} (hy₁ : 0 < y.1) (hy₂ : 0 < y.2) :
    bivariateOrderGapStdPDF n m r s y =
      (((n - m).factorial : ℝ) /
        (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) *
          ((n - s).factorial : ℝ))) *
        (1 - Real.exp (-y.1)) ^ (r - m - 1) * (1 - Real.exp (-y.2)) ^ (s - r - 1) *
        Real.exp (-(((n - r + 1 : ℕ) : ℝ) * y.1 + ((n - s + 1 : ℕ) : ℝ) * y.2)) := by
  simp [bivariateOrderGapStdPDF_def, hm, hmr, hrs, hsn, hy₁, hy₂]

/-- **Product factorization of `bivariateOrderGapStdPDF`** (`1 ≤ m < r < s ≤ n`). -/
theorem bivariateOrderGapStdPDF_eq_mul {n m r s : ℕ}
    (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n) (y₁ y₂ : ℝ) :
    bivariateOrderGapStdPDF n m r s (y₁, y₂) =
      expOrderGapStdPDF (r - m) (n - r + 1) y₁ *
        expOrderGapStdPDF (s - r) (n - s + 1) y₂ := by
  by_cases hy : 0 < y₁ ∧ 0 < y₂
  · rw [bivariateOrderGapStdPDF_of_pos hm hmr hrs hsn hy.1 hy.2,
      expOrderGapStdPDF_eq_factorial (by omega) (by omega) hy.1,
      expOrderGapStdPDF_eq_factorial (by omega) (by omega) hy.2,
      show (r - m) + (n - r + 1) - 1 = n - m by omega, show n - r + 1 - 1 = n - r by omega,
      show (s - r) + (n - s + 1) - 1 = n - r by omega, show n - s + 1 - 1 = n - s by omega]
    have hconst : (((n - m).factorial : ℝ) /
        (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) * ((n - s).factorial : ℝ))) =
        (((n - m).factorial : ℝ) / (((r - m - 1).factorial : ℝ) * ((n - r).factorial : ℝ))) *
        (((n - r).factorial : ℝ) / (((s - r - 1).factorial : ℝ) * ((n - s).factorial : ℝ))) := by
      field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r)) :
          (((n - r).factorial : ℕ) : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - m - 1)) :
          (((r - m - 1).factorial : ℕ) : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - r - 1)) :
          (((s - r - 1).factorial : ℕ) : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - s)) :
          (((n - s).factorial : ℕ) : ℝ) ≠ 0)]
    rw [show -(((n - r + 1 : ℕ) : ℝ) * y₁ + ((n - s + 1 : ℕ) : ℝ) * y₂) =
        -((n - r + 1 : ℕ) : ℝ) * y₁ + -((n - s + 1 : ℕ) : ℝ) * y₂ by ring,
      Real.exp_add, hconst]
    ring
  · have h' : ¬ (1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < y₁ ∧ 0 < y₂) := by tauto
    rw [bivariateOrderGapStdPDF_def, ite_eq_right h']
    rcases not_and_or.mp hy with hy₁ | hy₂ <;> simp [expOrderGapStdPDF_def, *]

theorem bivariateOrderGapStdPDF_nonneg (n m r s : ℕ) (y : ℝ × ℝ) :
    0 ≤ bivariateOrderGapStdPDF n m r s y := by
  by_cases h : 1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n
  · rw [show y = (y.1, y.2) from rfl, bivariateOrderGapStdPDF_eq_mul h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact mul_nonneg (expOrderGapStdPDF_nonneg _ _ _) (expOrderGapStdPDF_nonneg _ _ _)
  · have h' : ¬ (1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < y.1 ∧ 0 < y.2) := by tauto
    simp [bivariateOrderGapStdPDF_def, h']

@[fun_prop] theorem measurable_bivariateOrderGapStdPDF (n m r s : ℕ) :
    Measurable (bivariateOrderGapStdPDF n m r s) := by
  by_cases h : 1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n
  · have hfun : bivariateOrderGapStdPDF n m r s = fun y : ℝ × ℝ ↦
        expOrderGapStdPDF (r - m) (n - r + 1) y.1 *
          expOrderGapStdPDF (s - r) (n - s + 1) y.2 :=
      funext fun ⟨y₁, y₂⟩ ↦ bivariateOrderGapStdPDF_eq_mul h.1 h.2.1 h.2.2.1 h.2.2.2 y₁ y₂
    rw [hfun]; fun_prop
  · have hfun : bivariateOrderGapStdPDF n m r s = fun _ ↦ 0 := by
      ext y; have h' : ¬ (1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < y.1 ∧ 0 < y.2) := by tauto
      simp [bivariateOrderGapStdPDF_def, h']
    rw [hfun]; exact measurable_const

/-- **Single future order-statistic gap equals reduced-sample order statistic in law**:
for `1 ≤ m < r ≤ n` and `0 < θ`, `X_{r:n} - X_{m:n}` has the exact same law as
`ithOrderStat (r - m)` of `n - m` i.i.d. `expMeasure θ` variables. -/
theorem hasLaw_ithOrderStat_sub_eq_map_ithOrderStat {n m r : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrn : r ≤ n) :
    HasLaw (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω))
      ((Measure.pi fun _ : Fin (n - m) ↦ expMeasure θ).map (ithOrderStat (r - m))) P := by
  let sumFn : (Fin (r - m) → ℝ) → ℝ := fun z ↦ ∑ j : Fin (r - m), z j
  have hsum_meas : Measurable sumFn := by fun_prop
  have hY_eq : (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω)) =
      sumFn ∘ (fun ω ↦ futureSpacingsVec m (r - m) (fun k ↦ X k ω)) := by
    ext ω; simp only [Function.comp_apply, sumFn, ithOrderStat_sub_ithOrderStat hm hmr.le hrn]
    exact Finset.sum_congr rfl fun j _ ↦
      (futureSpacingsVec_eq_orderStatSpacings hm (by omega) (fun k ↦ X k ω) j).symm
  have hLHS : HasLaw (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω))
      ((Measure.pi fun j : Fin (r - m) ↦
        expMeasure (((n - m - j.val : ℕ) : ℝ) * θ)).map sumFn) P := by
    rw [hY_eq]
    exact (hasLaw_map hsum_meas.aemeasurable).comp
      (hasLaw_futureSpacingsVec hindep hlaw hθ hm (by omega))
  let emb : Fin (r - m) → Fin (n - m) := fun j ↦ ⟨j.val, by omega⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let proj : (Fin (n - m) → ℝ) → (Fin (r - m) → ℝ) := fun z j ↦ z (emb j)
  have hproj_meas : Measurable proj := by fun_prop
  have hrhs_fn : (ithOrderStat (r - m) : (Fin (n - m) → ℝ) → ℝ) =
      sumFn ∘ proj ∘ orderStatSpacings := by
    ext y; simp only [Function.comp_apply, sumFn, proj, emb]
    rw [ithOrderStat_of_mem (by omega) (by omega),
      orderStatistic_cast_eq_partialSums (by omega : r - m ≤ n - m) y ⟨r - m - 1, by omega⟩,
      partialSumsLinearEquiv_eq_sum_Iic]
    have hiic : Finset.Iic (⟨r - m - 1, by omega⟩ : Fin (r - m)) = Finset.univ := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]; omega
    rw [hiic]
  let _ (k : Fin (n - m)) : IsProbabilityMeasure
      (expMeasure (((n - m - k.val : ℕ) : ℝ) * θ)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt k.isLt) hθ)
  have hRHS_eq : ((Measure.pi fun _ : Fin (n - m) ↦ expMeasure θ).map (ithOrderStat (r - m))) =
      (Measure.pi fun j : Fin (r - m) ↦
        expMeasure (((n - m - j.val : ℕ) : ℝ) * θ)).map sumFn := by
    rw [hrhs_fn, ← Measure.map_map hsum_meas (hproj_meas.comp measurable_orderStatSpacings),
      ← Measure.map_map hproj_meas measurable_orderStatSpacings,
      map_orderStatSpacings_pi_expMeasure hθ, map_precomp_pi hemb]
  rwa [hRHS_eq]

private theorem map_one_sub_exp_neg_mul_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    (expMeasure θ).map (fun t ↦ 1 - Real.exp (-θ * t)) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-θ * t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (θ * Real.exp (-θ * t)) (Set.Ioi 0) t := fun t _ ↦ by
    have h2 : HasDerivAt φ (0 - Real.exp (-θ * t) * (-θ)) t :=
      (hasDerivAt_const t 1).sub ((by simpa using (hasDerivAt_id t).const_mul (-θ) :
        HasDerivAt (fun u : ℝ ↦ -θ * u) (-θ) t).exp)
    exact (by convert h2 using 1; ring : HasDerivAt φ (θ * Real.exp (-θ * t)) t).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioi 0) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (neg_ne_zero.mpr hθ.ne') (Real.exp_injective (by dsimp [φ] at h; linarith))
  have himg : φ '' Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, φ]
    refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)),
      sub_lt_self 1 (Real.exp_pos _)⟩, fun ⟨hu0, hu1⟩ ↦ ?_⟩
    refine ⟨-Real.log (1 - u) / θ,
      div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) hθ, ?_⟩
    rw [show -θ * (-Real.log (1 - u) / θ) = Real.log (1 - u) by field_simp [hθ.ne'],
      Real.exp_log (by linarith)]; ring
  have hdens : (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (exponentialPDF θ) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun t ↦ ENNReal.ofReal |θ * Real.exp (-θ * t)| * (1 : ℝ → ℝ≥0∞) (φ t)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Pi.one_apply, mul_one, abs_of_pos (mul_pos hθ (Real.exp_pos _)),
      exponentialPDF_of_nonneg (le_of_lt ht), show -(θ * t) = -θ * t by ring]
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi, hdens,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    himg, withDensity_one, TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num; exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc

private theorem map_one_sub_betaMeasure (α β : ℝ) :
    (betaMeasure α β).map (fun w : ℝ ↦ 1 - w) = betaMeasure β α := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun w ↦ 1 - w, invFun := fun w ↦ 1 - w
      left_inv := fun _ ↦ by ring, right_inv := fun _ ↦ by ring
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  have hvol : (volume : Measure ℝ).map e = volume := by
    rw [show (e : ℝ → ℝ) = (fun w : ℝ ↦ 1 + w) ∘ Neg.neg by ext w; dsimp [e]; ring,
      ← Measure.map_map (measurable_const_add 1) measurable_neg,
      Measure.map_neg_eq_self (volume : Measure ℝ),
      MeasureTheory.map_add_left_eq_self (volume : Measure ℝ) 1]
  change (betaMeasure α β).map e = betaMeasure β α
  rw [betaMeasure, betaMeasure, MeasurableEquiv.map_withDensity, hvol]; congr 1; ext w
  have he_symm : e.symm w = 1 - w := rfl
  rw [he_symm, betaPDF_eq, betaPDF_eq]; congr 1
  by_cases hw : 0 < w ∧ w < 1
  · rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_left hw, sub_sub_cancel, beta_comm]
    exact mul_right_comm _ _ _
  · rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hw ⟨by linarith, by linarith⟩), ite_eq_right hw]

/-- **Beta law of the exponential gap survival transform**: for `1 ≤ m < r ≤ n` and `0 < θ`,
`exp (-θ * (X_{r:n} - X_{m:n}))` has law `betaMeasure (n - r + 1) (r - m)`. -/
theorem hasLaw_exp_neg_mul_ithOrderStat_sub {n m r : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrn : r ≤ n) :
    HasLaw (fun ω ↦ Real.exp (-θ * (ithOrderStat r (fun k ↦ X k ω) -
        ithOrderStat m (fun k ↦ X k ω))))
      (betaMeasure ((n - r + 1 : ℕ) : ℝ) ((r - m : ℕ) : ℝ)) P := by
  have hgap := hasLaw_ithOrderStat_sub_eq_map_ithOrderStat hindep hlaw hθ hm hmr hrn
  let M := n - m; let k : Fin M := ⟨r - m - 1, by omega⟩
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-θ * t)
  have hφ_mono : Monotone φ := fun t₁ t₂ ht ↦ by
    dsimp [φ]; linarith [Real.exp_le_exp.mpr (by nlinarith : -θ * t₂ ≤ -θ * t₁)]
  have hφ_meas : Measurable φ := by fun_prop
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  let _ : IsProbabilityMeasure ((expMeasure θ).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hmap_one_sub :
      (((Measure.pi fun _ : Fin M ↦ expMeasure θ).map (ithOrderStat (r - m))).map φ) =
        betaMeasure ((r - m : ℕ) : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
    have hith : (ithOrderStat (r - m) : (Fin M → ℝ) → ℝ) = TauCeti.orderStatistic k :=
      funext (ithOrderStat_of_mem (by omega) (by omega))
    have hcomm : φ ∘ TauCeti.orderStatistic k =
        TauCeti.orderStatistic k ∘ (fun (y : Fin M → ℝ) (i : Fin M) ↦ φ (y i)) :=
      funext fun y ↦ (TauCeti.orderStatistic_comp_of_monotone φ hφ_mono k y).symm
    have hφ_unif : (expMeasure θ).map φ = TauCeti.Probability.uniformMeasure 0 1 :=
      map_one_sub_exp_neg_mul_expMeasure hθ
    rw [hith, Measure.map_map hφ_meas (TauCeti.measurable_orderStatistic k), hcomm,
      ← Measure.map_map (TauCeti.measurable_orderStatistic k) (by fun_prop),
      Measure.pi_map_pi (f := fun _ : Fin M ↦ φ) (fun _ ↦ hφ_meas.aemeasurable)]
    simp_rw [hφ_unif]
    rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure k,
      show (k : ℝ) + 1 = ((r - m : ℕ) : ℝ) by
        dsimp [k]; exact_mod_cast (by omega : (r - m - 1) + 1 = r - m),
      show (M : ℝ) - (k : ℝ) = ((n - r + 1 : ℕ) : ℝ) by
        have hc : (M : ℝ) = ((r - m - 1 : ℕ) : ℝ) + ((n - r + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M = (r - m - 1) + (n - r + 1))
        dsimp [k]; linarith]
  have h1sub : HasLaw
      (fun ω ↦ 1 - Real.exp (-θ * (ithOrderStat r (fun k ↦ X k ω) -
        ithOrderStat m (fun k ↦ X k ω))))
      (betaMeasure ((r - m : ℕ) : ℝ) ((n - r + 1 : ℕ) : ℝ)) P := by
    rw [← hmap_one_sub]; exact (hasLaw_map hφ_meas.aemeasurable).fun_comp hgap
  have hflip := (hasLaw_map (X := fun w : ℝ ↦ 1 - w) (by fun_prop)).fun_comp h1sub
  rw [map_one_sub_betaMeasure] at hflip
  exact hflip.congr (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- **Univariate Lebesgue density of a single future order-statistic gap**: for `1 ≤ m < r ≤ n`
and `0 < θ`, `X_{r:n} - X_{m:n}` has Lebesgue density
`u ↦ θ * expOrderGapStdPDF (r - m) (n - r + 1) (θ * u)`. -/
theorem hasLaw_ithOrderStat_sub_withDensity {n m r : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrn : r ≤ n) :
    HasLaw (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω))
      (volume.withDensity fun u ↦
        ENNReal.ofReal (θ * expOrderGapStdPDF (r - m) (n - r + 1) (θ * u))) P := by
  let a : ℝ := ((n - r + 1 : ℕ) : ℝ); let b : ℝ := ((r - m : ℕ) : ℝ)
  let ψ : ℝ → ℝ := fun t ↦ -Real.log t / θ
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (θ * expOrderGapStdPDF (r - m) (n - r + 1) (θ * u))
  have hψ_meas : Measurable ψ := by fun_prop
  have hcomp_law : HasLaw
      (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω))
      ((betaMeasure a b).map ψ) P :=
    ((hasLaw_map hψ_meas.aemeasurable).fun_comp
      (hasLaw_exp_neg_mul_ithOrderStat_sub hindep hlaw hθ hm hmr hrn)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [ψ]; rw [Real.log_exp]; field_simp [hθ.ne'])
  suffices hmap : (betaMeasure a b).map ψ = volume.withDensity f by rwa [← hmap]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-(1 / (θ * t))) (Set.Ioo 0 1) t :=
    fun t ht ↦ (by convert (((Real.hasDerivAt_log ht.1.ne').neg).div_const θ) using 1
                   field_simp [hθ.ne', ht.1.ne'] :
      HasDerivAt ψ (-(1 / (θ * t))) t).hasDerivWithinAt
  have hinj : InjOn ψ (Set.Ioo 0 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hmul : (-Real.log t₁ / θ) * θ = (-Real.log t₂ / θ) * θ := congrArg (· * θ) h
    rw [div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne'] at hmul
    exact Real.log_injOn_pos ht₁.1 ht₂.1 (by linarith)
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, ψ]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ div_pos (neg_pos.mpr (Real.log_neg ht0 ht1)) hθ,
      fun hu ↦ ⟨Real.exp (-θ * u), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩,
        by rw [Real.log_exp]; field_simp [hθ.ne']⟩⟩
  have hdens : (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (betaPDF a b) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal |-(1 / (θ * t))| * f (ψ t)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
    have hθψ : θ * ψ t = -Real.log t := by dsimp [ψ]; field_simp [hθ.ne']
    have hψt_pos : 0 < θ * ψ t := hθψ ▸ neg_pos.mpr (Real.log_neg ht0 ht1)
    rw [betaPDF_of_pos_lt_one ht0 ht1, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos hθ ht0))]
    dsimp [f]
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (mul_pos hθ ht0).le),
      expOrderGapStdPDF_of_pos (by omega) (by omega) hψt_pos, hθψ, neg_neg, Real.exp_log ht0]
    congr 1
    rw [show -((n - r + 1 : ℕ) : ℝ) * (-Real.log t) = ((n - r + 1 : ℕ) : ℝ) * Real.log t by ring,
      Real.exp_natCast_mul, Real.exp_log ht0,
      show a - 1 = ((n - r : ℕ) : ℝ) from sub_eq_of_eq_add
        (by dsimp [a]; exact_mod_cast (by omega : n - r + 1 = (n - r) + 1)),
      show b - 1 = ((r - m - 1 : ℕ) : ℝ) from sub_eq_of_eq_add
        (by dsimp [b]; exact_mod_cast (by omega : r - m = (r - m - 1) + 1)),
      Real.rpow_natCast, Real.rpow_natCast, pow_succ,
      beta_comm ((r - m : ℕ) : ℝ) ((n - r + 1 : ℕ) : ℝ)]
    dsimp [a, b]; field_simp [hθ.ne', ht0.ne']
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo, hdens,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo hderiv hinj, himg,
    ← withDensity_indicator measurableSet_Ioi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · simp [hu]
  · have hle : u ≤ 0 := not_lt.mp (by simpa using hu)
    have h0 : ¬ (0 < θ * u) := not_lt.mpr (by nlinarith)
    simp [Set.indicator_of_notMem hu, f, expOrderGapStdPDF_def, h0]

/-- **Independence of a future bivariate order-statistic gap from `totalTimeOnTest m`**
(`1 ≤ m < r < s ≤ n`, `0 < θ`). -/
theorem indepFun_bivariateOrderGap_totalTimeOnTest {n m r s : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n) :
    IndepFun
      (fun ω ↦ (ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω),
        ithOrderStat s (fun k ↦ X k ω) - ithOrderStat r (fun k ↦ X k ω)))
      (fun ω ↦ totalTimeOnTest m (fun k ↦ X k ω)) P := by
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val)
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < m)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB; omega
  have h := indepFun_of_disjoint_orderStatSpacings hindep hlaw hθ A B hAB
    (φ := fun u : A → ℝ ↦
      (∑ j : Fin (r - m), u ⟨⟨m + j.val, by omega⟩, by simp [A]⟩,
        ∑ j : Fin (s - r), u ⟨⟨r + j.val, by omega⟩, by simp [A]; omega⟩))
    (ψ := fun v : B → ℝ ↦ ∑ i : Fin m, ((n - i.val : ℕ) : ℝ) * v ⟨⟨i.val, by omega⟩, by simp [B]⟩)
    (by fun_prop) (by fun_prop)
  convert h using 1
  · ext ω
    · exact ithOrderStat_sub_ithOrderStat hm hmr.le (by omega) (fun k ↦ X k ω)
    · exact ithOrderStat_sub_ithOrderStat (by omega) hrs.le hsn (fun k ↦ X k ω)
  · ext ω; exact totalTimeOnTest_eq_sum_orderStatSpacings hm (by omega) (fun k ↦ X k ω)

/-- **Mutual independence of consecutive non-overlapping order-statistic gaps**
(`1 ≤ m < r < s ≤ n`, `0 < θ`). -/
theorem indepFun_ithOrderStat_sub_ithOrderStat_sub {n m r s : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n) :
    IndepFun
      (fun ω ↦ ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω))
      (fun ω ↦ ithOrderStat s (fun k ↦ X k ω) - ithOrderStat r (fun k ↦ X k ω)) P := by
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val ∧ k.val < r)
  let B : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ r ≤ k.val ∧ k.val < s)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB; omega
  have h := indepFun_of_disjoint_orderStatSpacings hindep hlaw hθ A B hAB
    (φ := fun u : A → ℝ ↦ ∑ j : Fin (r - m), u ⟨⟨m + j.val, by omega⟩, by simp [A]; omega⟩)
    (ψ := fun v : B → ℝ ↦ ∑ j : Fin (s - r), v ⟨⟨r + j.val, by omega⟩, by simp [B]; omega⟩)
    (by fun_prop) (by fun_prop)
  convert h using 1
  · ext ω; exact ithOrderStat_sub_ithOrderStat hm hmr.le (by omega) (fun k ↦ X k ω)
  · ext ω; exact ithOrderStat_sub_ithOrderStat (by omega) hrs.le hsn (fun k ↦ X k ω)

/-- **Bivariate Lebesgue density of `(X_{r:n} - X_{m:n}, X_{s:n} - X_{r:n})`**
(`1 ≤ m < r < s ≤ n`, `0 < θ`). -/
theorem hasLaw_bivariateOrderGap_withDensity {n m r s : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n) :
    HasLaw
      (fun ω ↦ (ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω),
        ithOrderStat s (fun k ↦ X k ω) - ithOrderStat r (fun k ↦ X k ω)))
      (volume.withDensity fun y : ℝ × ℝ ↦
        ENNReal.ofReal (θ ^ 2 * bivariateOrderGapStdPDF n m r s (θ * y.1, θ * y.2))) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hprod := (indepFun_ithOrderStat_sub_ithOrderStat_sub hindep hlaw hθ hm hmr hrs
    hsn).hasLaw_prod
    (hasLaw_ithOrderStat_sub_withDensity hindep hlaw hθ hm hmr (by omega))
    (hasLaw_ithOrderStat_sub_withDensity hindep hlaw hθ (by omega) hrs hsn)
  let f₁ : ℝ → ℝ≥0∞ := fun y₁ ↦
    ENNReal.ofReal (θ * expOrderGapStdPDF (r - m) (n - r + 1) (θ * y₁))
  let f₂ : ℝ → ℝ≥0∞ := fun y₂ ↦
    ENNReal.ofReal (θ * expOrderGapStdPDF (s - r) (n - s + 1) (θ * y₂))
  suffices hdens : ((volume : Measure ℝ).withDensity f₁).prod
      ((volume : Measure ℝ).withDensity f₂) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun y : ℝ × ℝ ↦
        ENNReal.ofReal (θ ^ 2 * bivariateOrderGapStdPDF n m r s (θ * y.1, θ * y.2))) by
    rwa [← hdens]
  rw [MeasureTheory.prod_withDensity (by dsimp [f₁]; fun_prop) (by dsimp [f₂]; fun_prop)]
  change (volume : Measure (ℝ × ℝ)).withDensity (fun y : ℝ × ℝ ↦ f₁ y.1 * f₂ y.2) = _
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ ↦ ?_)
  dsimp [f₁, f₂]
  rw [← ENNReal.ofReal_mul (mul_nonneg hθ.le (expOrderGapStdPDF_nonneg _ _ _)),
    bivariateOrderGapStdPDF_eq_mul hm hmr hrs hsn]; congr 1; ring

/-- **Joint Lebesgue density of cumulative future gaps
`(U, V) = (X_{r:n} - X_{m:n}, X_{s:n} - X_{m:n})`** on `{p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}`
(`1 ≤ m < r < s ≤ n`, `0 < θ`). -/
theorem hasLaw_cumulativeOrderGap_withDensity {n m r s : ℕ} {θ : ℝ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (expMeasure θ) P)
    (hθ : 0 < θ) (hm : 1 ≤ m) (hmr : m < r) (hrs : r < s) (hsn : s ≤ n) :
    HasLaw
      (fun ω ↦ (ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω),
        ithOrderStat s (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω)))
      (volume.withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal (if 0 < p.1 ∧ p.1 < p.2 then
          (((n - m).factorial : ℝ) /
            (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) *
              ((n - s).factorial : ℝ))) *
            (1 - Real.exp (-θ * p.1)) ^ (r - m - 1) *
            (Real.exp (-θ * p.1) - Real.exp (-θ * p.2)) ^ (s - r - 1) *
            (Real.exp (-θ * p.2)) ^ (n - s) * θ ^ 2 * Real.exp (-θ * (p.1 + p.2))
        else 0)) P := by
  set target : Measure (ℝ × ℝ) := volume.withDensity _
  let shear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun y ↦ (y.1, y.1 + y.2), invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hvol_shear : (volume : Measure (ℝ × ℝ)).map shear = volume := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).map shear =
      (volume : Measure ℝ).prod (volume : Measure ℝ)
    ext S hS
    rw [Measure.map_apply shear.measurable hS, Measure.prod_apply (shear.measurable hS),
      Measure.prod_apply hS]
    refine lintegral_congr fun u ↦ ?_
    have hpre : Prod.mk u ⁻¹' (shear ⁻¹' S) = (fun y₂ : ℝ ↦ u + y₂) ⁻¹' (Prod.mk u ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add u) (measurable_prodMk_left hS),
      MeasureTheory.map_add_left_eq_self (volume : Measure ℝ) u]
  have hshear_law : HasLaw
      (fun ω ↦ (ithOrderStat r (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω),
        ithOrderStat s (fun k ↦ X k ω) - ithOrderStat m (fun k ↦ X k ω)))
      (((volume : Measure (ℝ × ℝ)).withDensity fun y : ℝ × ℝ ↦
        ENNReal.ofReal (θ ^ 2 * bivariateOrderGapStdPDF n m r s (θ * y.1, θ * y.2))).map shear)
      P :=
    ((hasLaw_map shear.measurable.aemeasurable).fun_comp
      (hasLaw_bivariateOrderGap_withDensity hindep hlaw hθ hm hmr hrs hsn)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [shear]; ext <;> simp)
  rw [MeasurableEquiv.map_withDensity, hvol_shear] at hshear_law
  suffices hdens_eq : ((volume : Measure (ℝ × ℝ)).withDensity fun y : ℝ × ℝ ↦
      ENNReal.ofReal (θ ^ 2 * bivariateOrderGapStdPDF n m r s
        (θ * (shear.symm y).1, θ * (shear.symm y).2))) = target by rwa [← hdens_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
  change ENNReal.ofReal (θ ^ 2 * bivariateOrderGapStdPDF n m r s (θ * u, θ * (v - u))) = _
  congr 1
  by_cases huv : 0 < u ∧ u < v
  · rw [ite_eq_left huv, bivariateOrderGapStdPDF_of_pos hm hmr hrs hsn (mul_pos hθ huv.1)
      (mul_pos hθ (sub_pos.mpr huv.2)),
      show Real.exp (-θ * u) - Real.exp (-θ * v) =
        Real.exp (-θ * u) * (1 - Real.exp (-(θ * (v - u)))) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring,
      mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have hexp_comb :
        Real.exp (((s - r - 1 : ℕ) : ℝ) * (-θ * u)) *
          Real.exp (((n - s : ℕ) : ℝ) * (-θ * v)) * Real.exp (-θ * (u + v)) =
        Real.exp (-(((n - r + 1 : ℕ) : ℝ) * (θ * u) +
          ((n - s + 1 : ℕ) : ℝ) * (θ * (v - u)))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hsr : ((s - r - 1 : ℕ) : ℝ) + 1 = ((s - r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (s - r - 1) + 1 = s - r)
      have hnr : ((n - r + 1 : ℕ) : ℝ) - ((n - s + 1 : ℕ) : ℝ) = ((s - r : ℕ) : ℝ) := by
        have hcast : ((n - r + 1 : ℕ) : ℝ) = ((n - s + 1 : ℕ) : ℝ) + ((s - r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - r + 1 = (n - s + 1) + (s - r))
        linarith
      have hns : ((n - s : ℕ) : ℝ) + 1 = ((n - s + 1 : ℕ) : ℝ) := by exact_mod_cast rfl
      linear_combination -(θ * u) * hsr + (θ * u) * hnr - (θ * v) * hns
    rw [show -(θ * u) = -θ * u by ring]
    linear_combination -(((n - m).factorial : ℝ) /
      (((r - m - 1).factorial : ℝ) * ((s - r - 1).factorial : ℝ) * ((n - s).factorial : ℝ)) *
      (1 - Real.exp (-θ * u)) ^ (r - m - 1) * (1 - Real.exp (-(θ * (v - u)))) ^ (s - r - 1) *
      θ ^ 2) * hexp_comb
  · rw [ite_eq_right huv]
    have hnot : ¬ (0 < θ * u ∧ 0 < θ * (v - u)) := fun ⟨h1, h2⟩ ↦
      huv ⟨(mul_pos_iff_of_pos_left hθ).mp h1, by linarith [(mul_pos_iff_of_pos_left hθ).mp h2]⟩
    have h' : ¬ (1 ≤ m ∧ m < r ∧ r < s ∧ s ≤ n ∧ 0 < θ * u ∧ 0 < θ * (v - u)) :=
      fun ⟨_, _, _, _, h1, h2⟩ ↦ hnot ⟨h1, h2⟩
    rw [bivariateOrderGapStdPDF_def, ite_eq_right h', mul_zero]

/-! #### Concrete Positive Witness (`n = 4, m = 2, r = 3, s = 4`) and Sharpness Witness -/

/-- **Concrete `n = 4, m = 2, r = 3, s = 4` witness** under `(expMeasure 1)^⊗4`. -/
theorem bivariateOrderGap_witness_four :
    let P₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ expMeasure 1
    HasLaw (totalTimeOnTest 2) (gammaMeasure 2 1) P₄ ∧
      IndepFun (fun x : Fin 4 → ℝ ↦ (ithOrderStat 3 x - ithOrderStat 2 x,
          ithOrderStat 4 x - ithOrderStat 3 x))
        (totalTimeOnTest 2) P₄ ∧
      IndepFun (fun x : Fin 4 → ℝ ↦ ithOrderStat 3 x - ithOrderStat 2 x)
        (fun x : Fin 4 → ℝ ↦ ithOrderStat 4 x - ithOrderStat 3 x) P₄ ∧
      (∀ y₁ y₂ : ℝ, 0 < y₁ → 0 < y₂ →
        bivariateOrderGapStdPDF 4 2 3 4 (y₁, y₂) = 2 * Real.exp (-(2 * y₁ + y₂))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P₄ : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ expMeasure 1
  have hind : iIndepFun (fun (i : Fin 4) (x : Fin 4 → ℝ) ↦ x i) P₄ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw (i : Fin 4) : HasLaw (fun x : Fin 4 → ℝ ↦ x i) (expMeasure 1) P₄ :=
    (measurePreserving_eval (fun _ : Fin 4 ↦ expMeasure 1) i).hasLaw
  refine ⟨?_, ?_, ?_, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · have h := hasLaw_totalTimeOnTest hind hlaw one_pos (m := 2) (by decide) (by decide)
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    exact h
  · exact indepFun_bivariateOrderGap_totalTimeOnTest hind hlaw one_pos
      (m := 2) (r := 3) (s := 4) (by decide) (by decide) (by decide) (by decide)
  · exact indepFun_ithOrderStat_sub_ithOrderStat_sub hind hlaw one_pos
      (m := 2) (r := 3) (s := 4) (by decide) (by decide) (by decide) (by decide)
  · rw [bivariateOrderGapStdPDF_of_pos (by decide) (by decide) (by decide) (by decide) hy₁ hy₂]
    norm_num

/-- **Sharpness of differencing (`1 ≤ r < s ≤ n`, `0 < θ`)**: raw un-differenced order statistics
`ithOrderStat r` and `ithOrderStat s` are never independent under `(expMeasure θ)^⊗n`. -/
theorem not_indepFun_ithOrderStat_pi_expMeasure {n r s : ℕ} {θ : ℝ}
    (hr : 1 ≤ r) (hrs : r < s) (hsn : s ≤ n) (hθ : 0 < θ) :
    ¬ IndepFun (ithOrderStat r) (ithOrderStat s)
        (Measure.pi fun _ : Fin n ↦ expMeasure θ) := by
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  set ρ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ
  intro hind
  have hmul := hind.measure_inter_preimage_eq_mul (s := Set.Ioi (1 : ℝ)) (t := Set.Iic (1 : ℝ))
    measurableSet_Ioi measurableSet_Iic
  have hempty : ithOrderStat r ⁻¹' Set.Ioi (1 : ℝ) ∩ ithOrderStat s ⁻¹' Set.Iic (1 : ℝ) =
      (∅ : Set (Fin n → ℝ)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iic,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith [ithOrderStat_mono hr hrs.le hsn x]
  rw [hempty, measure_empty] at hmul
  have hpos_ioi : expMeasure θ (Set.Ioi (1 : ℝ)) ≠ 0 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hθ 1, ite_eq_left zero_le_one]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hpos_iic : expMeasure θ (Set.Iic (1 : ℝ)) ≠ 0 := by
    intro h0
    have hreal : (expMeasure θ).real (Set.Iic (1 : ℝ)) = 0 := by simp [measureReal_def, h0]
    rw [← cdf_eq_real, cdf_expMeasure_eq hθ 1, ite_eq_left zero_le_one, mul_one] at hreal
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -θ < 0)]
  have hsub1 :
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioi (1 : ℝ)) ⊆ ithOrderStat r ⁻¹' Set.Ioi (1 : ℝ) := by
    intro x hx; simp only [Set.mem_univ_pi, Set.mem_Ioi, Set.mem_preimage,
      ithOrderStat_of_mem hr (hrs.le.trans hsn), TauCeti.orderStatistic_def] at hx ⊢
    exact hx _
  have hsub2 :
      (Set.univ.pi fun _ : Fin n ↦ Set.Iic (1 : ℝ)) ⊆ ithOrderStat s ⁻¹' Set.Iic (1 : ℝ) := by
    intro x hx; simp only [Set.mem_univ_pi, Set.mem_Iic, Set.mem_preimage,
      ithOrderStat_of_mem (by omega) hsn, TauCeti.orderStatistic_def] at hx ⊢
    exact hx _
  have hm1_ne : ρ (ithOrderStat r ⁻¹' Set.Ioi (1 : ℝ)) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub1))
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n hpos_ioi)
  have hm2_ne : ρ (ithOrderStat s ⁻¹' Set.Iic (1 : ℝ)) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub2))
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n hpos_iic)
  exact mul_ne_zero hm1_ne hm2_ne hmul.symm

/-- **Concrete `n = 2` sharpness lemma**: raw un-differenced order statistics `ithOrderStat 1` and
`ithOrderStat 2` are NOT independent under `Measure.pi (fun _ : Fin 2 ↦ expMeasure 1)`. -/
theorem not_indepFun_ithOrderStat_one_two_pi_expMeasure :
    ¬ IndepFun (ithOrderStat 1) (ithOrderStat 2)
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1) :=
  not_indepFun_ithOrderStat_pi_expMeasure (by decide) (by decide) (by decide) one_pos

end CensoredSufficiencyAndFutureGaps

end ProbabilityTheory
