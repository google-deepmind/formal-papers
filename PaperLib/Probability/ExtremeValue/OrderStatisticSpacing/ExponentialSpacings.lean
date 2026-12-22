module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.LinearAlgebra.Fin.PartialSums

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Rényi Exponential Order-Statistic Spacings and Third Central Absolute Moment

This module defines the successive order-statistic spacings `expOrderSpacings` of a finite real
sample `x : Fin n → ℝ` via the inverse partial-sum linear equivalence
`TauCeti.partialSumsLinearEquiv` applied to `TauCeti.orderStatistic`, proves Rényi's joint
exponential spacing theorem at the product-measure and random-variable levels, and evaluates the
exact third central absolute moment of `expMeasure r`.

## Main declarations

* `ProbabilityTheory.expOrderSpacings`, `ProbabilityTheory.expOrderSpacings_def`,
  `ProbabilityTheory.expOrderSpacings_zero`, `ProbabilityTheory.expOrderSpacings_succ`,
  `ProbabilityTheory.expOrderSpacings_apply_of_pos`,
  `ProbabilityTheory.measurable_expOrderSpacings`:
  successive order-statistic spacings `X_{(1:n)}, X_{(2:n)} - X_{(1:n)}, …` of a finite tuple
  `x : Fin n → ℝ`, coordinate formulas, and Borel measurability.
* `ProbabilityTheory.map_expOrderSpacings_pi_expMeasure`:
  Rényi's spacing theorem pushing `(Measure.pi fun _ : Fin n ↦ expMeasure r)` forward along
  `expOrderSpacings` to `Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ))`.
* `ProbabilityTheory.hasLaw_expOrderSpacings_iid_expMeasure`,
  `ProbabilityTheory.hasLaw_expOrderSpacings_coord_iid_expMeasure`,
  `ProbabilityTheory.iIndepFun_expOrderSpacings_iid_expMeasure`:
  joint product law, marginal exponential laws, and mutual independence of spacings for
  independent identically distributed exponential random variables.
* `ProbabilityTheory.integrable_abs_sub_mean_pow_three_expMeasure`,
  `ProbabilityTheory.integral_abs_sub_mean_pow_three_expMeasure`:
  integrability and closed-form evaluation `2 * Real.exp (-1) * (6 - Real.exp 1) / r ^ 3` of the
  third central absolute moment `∫ x, |x - r⁻¹| ^ 3 ∂expMeasure r` for `0 < r`.

## References

* A. Rényi, *On the theory of order statistics*, Acta Math. Acad. Sci. Hungar. 4 (1953), 191–231.
* R. Pyke, *Spacings*, J. Roy. Statist. Soc. Ser. B 27 (1965), 395–449.
* B. C. Arnold, N. Balakrishnan, and H. N. Nagaraja, *A First Course in Order Statistics*,
  Wiley, 1992, §4.6.
* S. Daneshi, A. Nezakati, S. Tahmasebi, M. Longobardi, *Inaccuracy measures for concomitants of
  GOS in Morgenstern family*, arXiv:2009.01800 (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Successive Order-Statistic Spacings -/

/-- The successive order-statistic spacings of a finite real tuple `x : Fin n → ℝ`, defined by
applying the inverse partial-sum linear equivalence `(TauCeti.partialSumsLinearEquiv ℝ n).symm` to
the sorted tuple `i ↦ TauCeti.orderStatistic i x`. Coordinate `0` is the minimum `X_{(1:n)}` and
coordinate `j + 1` is the gap `X_{(j+2:n)} - X_{(j+1:n)}`. -/
noncomputable def expOrderSpacings {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (partialSumsLinearEquiv ℝ n).symm (fun i ↦ orderStatistic i x)

/-- Definitional unfolding of `expOrderSpacings` as `(partialSumsLinearEquiv ℝ n).symm` applied to
the tuple of order statistics. -/
@[grind =]
theorem expOrderSpacings_def {n : ℕ} (x : Fin n → ℝ) :
    expOrderSpacings x = (partialSumsLinearEquiv ℝ n).symm (fun i ↦ orderStatistic i x) :=
  (rfl)

@[simp, grind =]
theorem expOrderSpacings_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    expOrderSpacings x ⟨0, hn⟩ = orderStatistic ⟨0, hn⟩ x := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m =>
    rw [expOrderSpacings_def]
    change (partialSumsLinearEquiv ℝ (m + 1)).symm (fun k ↦ orderStatistic k x) 0 =
      orderStatistic 0 x
    rw [partialSumsLinearEquiv_symm_apply]
    simp

@[simp, grind =]
theorem expOrderSpacings_succ {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin m) :
    expOrderSpacings x i.succ = orderStatistic i.succ x - orderStatistic i.castSucc x := by
  rw [expOrderSpacings_def, partialSumsLinearEquiv_symm_apply]
  simp [Fin.castSucc_succ]

/-- For every positive index `0 < j < n`, coordinate `j` of `expOrderSpacings x` is the successive
difference `orderStatistic ⟨j, hjn⟩ x - orderStatistic ⟨j - 1, _⟩ x`. -/
theorem expOrderSpacings_apply_of_pos {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj0 : 0 < j)
    (hjn : j < n) :
    expOrderSpacings x ⟨j, hjn⟩ =
      orderStatistic ⟨j, hjn⟩ x - orderStatistic ⟨j - 1, by omega⟩ x := by
  cases n with
  | zero => omega
  | succ m =>
    cases j with
    | zero => omega
    | succ k =>
      have hk : k < m := by omega
      exact expOrderSpacings_succ x ⟨k, hk⟩

/-- The order-statistic spacing map `expOrderSpacings` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_expOrderSpacings (n : ℕ) : Measurable (expOrderSpacings (n := n)) := by
  have hlin : Measurable ((partialSumsLinearEquiv ℝ n).symm : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (partialSumsLinearEquiv ℝ n).symm.toContinuousLinearEquiv.continuous.measurable
  have hord : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ orderStatistic i x) :=
    Measurable.of_eval fun i ↦ measurable_orderStatistic i
  exact hlin.comp hord

/-! ### 2. Rényi's Theorem on Exponential Order-Statistic Spacings -/

private lemma partialSumsLinearEquiv_apply_eq_sum {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    partialSumsLinearEquiv ℝ n u i = ∑ j ∈ Finset.Iic i, u j := by
  rw [partialSumsLinearEquiv_apply]
  have hs : ({j : Fin n | j.val < i.succ.val} : Finset (Fin n)) = Finset.Iic i := by
    ext j
    simp
  simp only [Fin.partialSum, List.sum_take_ofFn, hs]

private lemma forall_pos_partialSumsLinearEquiv_iff {n : ℕ} (u : Fin n → ℝ) :
    (∀ j : Fin n, 0 < u j) ↔
      StrictMono (partialSumsLinearEquiv ℝ n u) ∧
        ∀ i : Fin n, 0 < partialSumsLinearEquiv ℝ n u i := by
  constructor
  · intro hu
    refine ⟨?_, fun i ↦ ?_⟩
    · intro a b hab
      rw [partialSumsLinearEquiv_apply_eq_sum, partialSumsLinearEquiv_apply_eq_sum]
      exact Finset.sum_lt_sum_of_subset (Finset.Iic_subset_Iic.mpr hab.le)
        (Finset.mem_Iic.mpr le_rfl) (by simp [hab.not_ge]) (hu b) fun j _ _ ↦ (hu j).le
    · rw [partialSumsLinearEquiv_apply_eq_sum]
      exact Finset.sum_pos (fun j _ ↦ hu j) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  · rintro ⟨hmono, hpos⟩ j
    have hj := partialSumsLinearEquiv_symm_apply (partialSumsLinearEquiv ℝ n u) j
    rw [LinearEquiv.symm_apply_apply] at hj
    rw [hj]
    cases n with
    | zero => exact j.elim0
    | succ m =>
      induction j using Fin.cases with
      | zero => simpa using hpos 0
      | succ k =>
        simpa [Fin.castSucc_succ] using sub_pos.mpr (hmono Fin.castSucc_lt_succ)

private lemma sum_partialSumsLinearEquiv {n : ℕ} (u : Fin n → ℝ) :
    ∑ i : Fin n, partialSumsLinearEquiv ℝ n u i =
      ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * u j := by
  simp_rw [partialSumsLinearEquiv_apply_eq_sum]
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.Iic i, u j =
        ∑ j : Fin n, ∑ i ∈ Finset.Ici j, u j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iic, Finset.mem_Ici,
        true_and] at hp ⊢
      exact hp
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h
      rfl
    · rintro ⟨j, i⟩ hp
      refine ⟨⟨i, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ici, Finset.mem_Iic,
        true_and] at hp ⊢
      exact hp
    · rintro ⟨i, j⟩ _
      rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]

private lemma prod_nat_sub_val {n : ℕ} :
    ∏ j : Fin n, ((n - j.val : ℕ) : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, Nat.cast_mul]
    have h0 : ((m + 1 - (0 : Fin (m + 1)).val : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
    have hsucc : (∏ j : Fin m, ((m + 1 - j.succ.val : ℕ) : ℝ)) =
        ∏ j : Fin m, ((m - j.val : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [h0, hsucc, ih]

private lemma pi_expMeasure_eq_withDensity {n : ℕ} (rate : Fin n → ℝ)
    (hrate : ∀ j : Fin n, 0 < rate j) :
    Measure.pi (fun j : Fin n ↦ expMeasure (rate j)) =
      volume.withDensity (fun u : Fin n → ℝ ↦ ∏ j : Fin n, exponentialPDF (rate j) (u j)) := by
  have hm (j : Fin n) : Measurable (exponentialPDF (rate j)) :=
    (measurable_exponentialPDFReal (rate j)).ennreal_ofReal
  have _ (j : Fin n) : IsProbabilityMeasure (volume.withDensity (exponentialPDF (rate j))) := by
    rw [← expMeasure_eq_withDensity]
    exact isProbabilityMeasure_expMeasure (hrate j)
  have hpi := TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) hm
  have hvol : Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) = volume := rfl
  rw [hvol] at hpi
  simpa only [← expMeasure_eq_withDensity] using hpi

private lemma prod_exponentialPDF_of_pos {n : ℕ} {r : ℝ} (hr : 0 < r) {u : Fin n → ℝ}
    (hu : ∀ j : Fin n, 0 < u j) :
    (∏ j : Fin n, exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) (u j)) =
      (n.factorial : ℝ≥0∞) *
        ∏ i : Fin n, exponentialPDF r (partialSumsLinearEquiv ℝ n u i) := by
  have hrate (j : Fin n) : 0 < r * ((n - j.val : ℕ) : ℝ) := by
    have hsub : 0 < ((n - j.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)
    exact mul_pos hr hsub
  have hy_pos : ∀ i : Fin n, 0 < partialSumsLinearEquiv ℝ n u i :=
    ((forall_pos_partialSumsLinearEquiv_iff u).mp hu).2
  have h1 :
      (∏ j : Fin n, exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) (u j)) =
        ENNReal.ofReal
          (∏ j : Fin n, (r * ((n - j.val : ℕ) : ℝ)) *
            Real.exp (-(r * ((n - j.val : ℕ) : ℝ) * u j))) := by
    rw [ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [exponentialPDF_of_nonneg (hu j).le]
    · intro j _
      exact mul_nonneg (hrate j).le (Real.exp_nonneg _)
  have h2 :
      (∏ i : Fin n, exponentialPDF r (partialSumsLinearEquiv ℝ n u i)) =
        ENNReal.ofReal
          (∏ i : Fin n, r * Real.exp (-(r * partialSumsLinearEquiv ℝ n u i))) := by
    rw [ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [exponentialPDF_of_nonneg (hy_pos i).le]
    · intro i _
      exact mul_nonneg hr.le (Real.exp_nonneg _)
  rw [h1, h2, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n.factorial)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_nat_sub_val,
    ← Real.exp_sum, ← Real.exp_sum]
  have hexp :
      (∑ j : Fin n, -(r * ((n - j.val : ℕ) : ℝ) * u j)) =
        ∑ i : Fin n, -(r * partialSumsLinearEquiv ℝ n u i) := by
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    congr 1
    calc
      ∑ j : Fin n, r * ((n - j.val : ℕ) : ℝ) * u j
          = r * ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) * u j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = r * ∑ i : Fin n, partialSumsLinearEquiv ℝ n u i := by
            rw [sum_partialSumsLinearEquiv]
      _ = ∑ i : Fin n, r * partialSumsLinearEquiv ℝ n u i := by
            rw [Finset.mul_sum]
  rw [hexp]
  ring

private lemma prod_exponentialPDF_partialSums_eq_indicator {n : ℕ} {r : ℝ} (hr : 0 < r)
    (y : Fin n → ℝ) (hy_ne_zero : ∀ i : Fin n, (partialSumsLinearEquiv ℝ n).symm y i ≠ 0) :
    (∏ j : Fin n,
        exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) ((partialSumsLinearEquiv ℝ n).symm y j)) =
      ({z : Fin n → ℝ | StrictMono z}.indicator
        (fun z ↦ (n.factorial : ℝ≥0∞) * ∏ i : Fin n, exponentialPDF r (z i))) y := by
  let u := (partialSumsLinearEquiv ℝ n).symm y
  have hy_eq : partialSumsLinearEquiv ℝ n u = y := (partialSumsLinearEquiv ℝ n).apply_symm_apply y
  by_cases hu_pos : ∀ j : Fin n, 0 < u j
  · have hstrict : StrictMono y := by
      rw [← hy_eq]
      exact ((forall_pos_partialSumsLinearEquiv_iff u).mp hu_pos).1
    rw [Set.indicator_of_mem hstrict]
    have hpdf := prod_exponentialPDF_of_pos hr hu_pos
    rwa [hy_eq] at hpdf
  · push Not at hu_pos
    obtain ⟨j₀, hj₀_le⟩ := hu_pos
    have hj₀_lt : u j₀ < 0 := lt_of_le_of_ne hj₀_le (hy_ne_zero j₀)
    have hprod_zero :
        (∏ j : Fin n, exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) (u j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (exponentialPDF_of_neg hj₀_lt)
    change (∏ j : Fin n, exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) (u j)) = _
    rw [hprod_zero]
    by_cases hstrict : StrictMono y
    · rw [Set.indicator_of_mem hstrict]
      have hy_not_pos : ¬ ∀ i : Fin n, 0 < y i := by
        intro hy_pos
        have hu_pos' : ∀ j : Fin n, 0 < u j := by
          refine (forall_pos_partialSumsLinearEquiv_iff u).mpr ?_
          rw [hy_eq]
          exact ⟨hstrict, hy_pos⟩
        exact hj₀_lt.not_gt (hu_pos' j₀)
      push Not at hy_not_pos
      obtain ⟨i₀, hi₀_le⟩ := hy_not_pos
      cases n with
      | zero => exact i₀.elim0
      | succ m =>
        have hy0_le : y 0 ≤ 0 :=
          (hstrict.monotone (Fin.zero_le i₀)).trans hi₀_le
        have hu0 : u 0 = y 0 := by
          simp [u, partialSumsLinearEquiv_symm_apply]
        have hy0_lt : y 0 < 0 := lt_of_le_of_ne hy0_le (by rw [← hu0]; exact hy_ne_zero 0)
        have hrhs_zero : (∏ i : Fin (m + 1), exponentialPDF r (y i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ 0) (exponentialPDF_of_neg hy0_lt)
        simp [hrhs_zero]
    · rw [Set.indicator_of_notMem hstrict]

private lemma map_partialSumsLinearEquiv_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ))).map
        (partialSumsLinearEquiv ℝ n) =
      n.factorial • (Measure.pi fun _ : Fin n ↦ expMeasure r).restrict {y | StrictMono y} := by
  have hrate (j : Fin n) : 0 < r * ((n - j.val : ℕ) : ℝ) :=
    mul_pos hr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt))
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : (Fin n → ℝ) → (Fin n → ℝ)) = partialSumsLinearEquiv ℝ n := rfl
  have he_symm : (e.symm : (Fin n → ℝ) → (Fin n → ℝ)) = (partialSumsLinearEquiv ℝ n).symm := rfl
  have hmp_symm : MeasurePreserving e.symm volume volume := by
    exact (measurePreserving_partialSumsLinearEquiv n).symm e
  have hae_ne_zero : ∀ᵐ y : Fin n → ℝ ∂volume,
      ∀ j : Fin n, (partialSumsLinearEquiv ℝ n).symm y j ≠ 0 := by
    rw [ae_all_iff]
    intro j
    have hcoord : QuasiMeasurePreserving
        (fun y : Fin n → ℝ ↦ (partialSumsLinearEquiv ℝ n).symm y j) volume volume :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) j).comp
        hmp_symm.quasiMeasurePreserving
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    exact hcoord.ae h0
  rw [pi_expMeasure_eq_withDensity _ hrate, ← he_coe,
    MeasurableEquiv.map_withDensity e volume _, he_coe,
    (measurePreserving_partialSumsLinearEquiv n).map_eq]
  have hae_eq :
      (fun y : Fin n → ℝ ↦ ∏ j : Fin n,
        exponentialPDF (r * ((n - j.val : ℕ) : ℝ)) (e.symm y j)) =ᵐ[volume]
      ({z : Fin n → ℝ | StrictMono z}.indicator
        (fun z ↦ (n.factorial : ℝ≥0∞) * ∏ i : Fin n, exponentialPDF r (z i))) := by
    filter_upwards [hae_ne_zero] with y hy
    simpa only [he_symm] using prod_exponentialPDF_partialSums_eq_indicator hr y hy
  rw [withDensity_congr_ae hae_eq,
    withDensity_indicator measurableSet_setOf_strictMono,
    pi_expMeasure_eq_withDensity (fun _ : Fin n ↦ r) (fun _ ↦ hr),
    restrict_withDensity measurableSet_setOf_strictMono]
  have hsmul :
      (fun z : Fin n → ℝ ↦ (n.factorial : ℝ≥0∞) * ∏ i : Fin n, exponentialPDF r (z i)) =
        (n.factorial : ℝ≥0∞) • fun z : Fin n → ℝ ↦ ∏ i : Fin n, exponentialPDF r (z i) := rfl
  rw [hsmul, withDensity_smul' _ _ (ENNReal.natCast_ne_top _), Nat.cast_smul_eq_nsmul]

/-- **Rényi's exponential order-statistic spacing theorem (measure form)**: under the `n`-fold
product of `expMeasure r` (`r > 0`), the pushforward along `expOrderSpacings` is the product
measure `Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ))`. -/
theorem map_expOrderSpacings_pi_expMeasure (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map expOrderSpacings =
      Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ)) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hord_meas : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ orderStatistic i x) :=
    Measurable.of_eval fun i ↦ measurable_orderStatistic i
  have hsymm_meas : Measurable ((partialSumsLinearEquiv ℝ n).symm : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (partialSumsLinearEquiv ℝ n).symm.toContinuousLinearEquiv.continuous.measurable
  have hlin_meas : Measurable (partialSumsLinearEquiv ℝ n : (Fin n → ℝ) → (Fin n → ℝ)) :=
    (partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.continuous.measurable
  have hcomp :
      (expOrderSpacings : (Fin n → ℝ) → (Fin n → ℝ)) =
        (partialSumsLinearEquiv ℝ n).symm ∘ fun x i ↦ orderStatistic i x := by
    funext x
    exact expOrderSpacings_def x
  rw [hcomp, ← Measure.map_map hsymm_meas hord_meas,
    TauCeti.Probability.map_orderStatistics_pi,
    ← map_partialSumsLinearEquiv_pi_expMeasure n hr,
    Measure.map_map hsymm_meas hlin_meas]
  have hid :
      ((partialSumsLinearEquiv ℝ n).symm : (Fin n → ℝ) → (Fin n → ℝ)) ∘
        (partialSumsLinearEquiv ℝ n : (Fin n → ℝ) → (Fin n → ℝ)) = id := by
    funext u
    exact (partialSumsLinearEquiv ℝ n).symm_apply_apply u
  rw [hid, Measure.map_id]

/-! ### 3. Random-Variable Rényi Corollaries -/

/-- **Rényi's exponential spacing theorem (joint random-variable law)**: for mutually independent
random variables `X : Fin n → Ω → ℝ` with common law `expMeasure r` (`r > 0`), the spacing vector
`ω ↦ expOrderSpacings (fun i ↦ X i ω)` has product law
`Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ))`. -/
theorem hasLaw_expOrderSpacings_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {r : ℝ} (hr : 0 < r) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure r) P) :
    HasLaw (fun ω ↦ expOrderSpacings (fun i ↦ X i ω))
      (Measure.pi fun j : Fin n ↦ expMeasure (r * ((n - j.val : ℕ) : ℝ))) P := by
  rw [← map_expOrderSpacings_pi_expMeasure n hr]
  exact (hasLaw_map (measurable_expOrderSpacings n).aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)

/-- **Marginal law of exponential order-statistic spacings**: for mutually independent random
variables `X : Fin n → Ω → ℝ` with common law `expMeasure r` (`r > 0`), each spacing coordinate
`j` has law `expMeasure (r * ((n - j.val : ℕ) : ℝ))`. -/
theorem hasLaw_expOrderSpacings_coord_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {r : ℝ} (hr : 0 < r) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure r) P) :
    ∀ j : Fin n,
      HasLaw (fun ω ↦ expOrderSpacings (fun i ↦ X i ω) j)
        (expMeasure (r * ((n - j.val : ℕ) : ℝ))) P := by
  intro j
  have _ : ∀ k : Fin n, IsProbabilityMeasure (expMeasure (r * ((n - k.val : ℕ) : ℝ))) :=
    fun k ↦ isProbabilityMeasure_expMeasure
      (mul_pos hr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)))
  exact (measurePreserving_eval (μ := fun k : Fin n ↦ expMeasure (r * ((n - k.val : ℕ) : ℝ)))
    j).fun_comp_hasLaw (hasLaw_expOrderSpacings_iid_expMeasure hr hindep hlaw)

/-- **Mutual independence of exponential order-statistic spacings**: for mutually independent
random variables `X : Fin n → Ω → ℝ` with common law `expMeasure r` (`r > 0`), the `n` spacing
coordinates `j ↦ (ω ↦ expOrderSpacings (fun i ↦ X i ω) j)` are mutually independent under `P`. -/
theorem iIndepFun_expOrderSpacings_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {r : ℝ} (hr : 0 < r) {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (expMeasure r) P) :
    iIndepFun (fun (j : Fin n) ω ↦ expOrderSpacings (fun i ↦ X i ω) j) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (iIndepFun_iff_hasLaw_pi_pi
    (hasLaw_expOrderSpacings_coord_iid_expMeasure hr hindep hlaw)).mpr
    (hasLaw_expOrderSpacings_iid_expMeasure hr hindep hlaw)

/-! ### 4. Third Central Absolute Moment of the Exponential Distribution -/

private lemma hasDerivAt_antideriv_one_sub_pow_three_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((t - 1) ^ (3 : ℕ) + 3 * (t - 1) ^ (2 : ℕ) + 6 * (t - 1) + 6) *
      Real.exp (-t)) ((1 - x) ^ (3 : ℕ) * Real.exp (-x)) x := by
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ (t - 1) ^ (3 : ℕ) + 3 * (t - 1) ^ (2 : ℕ) + 6 * (t - 1) + 6)
      (3 * (x - 1) ^ (2 : ℕ) + 6 * (x - 1) + 6) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (3 : ℕ)) (3 * (x - 1) ^ (2 : ℕ) * 1) x :=
      hsub.pow 3
    have h2 : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1) ^ (2 : ℕ))
        (3 * (2 * (x - 1) ^ (1 : ℕ) * 1)) x :=
      (hsub.pow 2).const_mul 3
    have h1 : HasDerivAt (fun t : ℝ ↦ 6 * (t - 1)) (6 * 1) x := hsub.const_mul 6
    convert ((h3.add h2).add h1).add_const 6 using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    have h1 := hasDerivAt_neg_exp_mul_exp (r := 1) (x := x)
    have h2 := h1.neg
    convert h2 using 1
    · funext t
      simp
    · simp
  convert hpoly.mul hexp using 1
  ring

private lemma integral_Ioc_zero_one_one_sub_pow_three_exp :
    ∫ x in Ioc (0 : ℝ) 1, (1 - x) ^ (3 : ℕ) * Real.exp (-x) = 6 * Real.exp (-1) - 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun x : ℝ ↦ (1 - x) ^ (3 : ℕ) * Real.exp (-x)) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antideriv_one_sub_pow_three_exp x)
    (hcont.intervalIntegrable 0 1)]
  simp only [neg_zero, Real.exp_zero]
  ring

private lemma integral_Ioi_one_sub_one_pow_three_expMeasure_one :
    ∫ x in Ioi (1 : ℝ), (x - 1) ^ (3 : ℕ) ∂expMeasure 1 = 6 * Real.exp (-1) := by
  have hm_real : ((expMeasure 1 (Ioi (1 : ℝ))).toNNReal : ℝ) = Real.exp (-1) := by
    change (expMeasure 1).real (Ioi 1) = Real.exp (-1)
    rw [measureReal_Ioi_expMeasure one_pos 1, ite_eq_left zero_le_one]
    ring_nf
  have hcond := Measure.toNNReal_smul_integral_cond_eq_setIntegral (expMeasure 1) (Ioi (1 : ℝ))
    (fun x : ℝ ↦ (x - 1) ^ (3 : ℕ)) (by
      let _ := isProbabilityMeasure_expMeasure one_pos
      exact measure_ne_top _ _)
  rw [← hcond, NNReal.smul_def, smul_eq_mul, hm_real]
  have hmap : ∫ x : ℝ, (x - 1) ^ (3 : ℕ) ∂cond (expMeasure 1) (Ioi 1) =
      ∫ u : ℝ, u ^ (3 : ℕ) ∂(cond (expMeasure 1) (Ioi 1)).map (fun x : ℝ ↦ x - 1) := by
    symm
    exact integral_map (by fun_prop) (by fun_prop)
  rw [hmap, map_sub_cond_expMeasure one_pos zero_le_one,
    integral_pow_expMeasure one_pos 3]
  norm_num
  ring

/-- The third central absolute moment `x ↦ |x - r⁻¹| ^ 3` is integrable under `expMeasure r` for
every positive rate `r > 0`. -/
theorem integrable_abs_sub_mean_pow_three_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ |x - r⁻¹| ^ (3 : ℕ)) (expMeasure r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x - r⁻¹| ^ (3 : ℕ)) (expMeasure r) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦ 4 * (|x| ^ (3 : ℕ) + |r⁻¹| ^ (3 : ℕ))) (expMeasure r) := by
    have hx3 : Integrable (fun x : ℝ ↦ |x| ^ (3 : ℕ)) (expMeasure r) := by
      refine (integrable_pow_expMeasure hr 3).congr ?_
      filter_upwards [ae_pos_expMeasure r] with x hx
      simp [abs_of_pos hx]
    exact (hx3.add (integrable_const _)).const_mul 4
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have htri : |x - r⁻¹| ≤ |x| + |r⁻¹| := by
    simpa [sub_eq_add_neg] using abs_add_le x (-r⁻¹)
  calc
    |x - r⁻¹| ^ (3 : ℕ) ≤ (|x| + |r⁻¹|) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (abs_nonneg _) htri 3
    _ ≤ 4 * (|x| ^ (3 : ℕ) + |r⁻¹| ^ (3 : ℕ)) := by
      have ha : 0 ≤ |x| := abs_nonneg x
      have hb : 0 ≤ |r⁻¹| := abs_nonneg r⁻¹
      nlinarith [sq_nonneg (|x| - |r⁻¹|)]

private lemma integral_abs_sub_one_pow_three_expMeasure_one :
    ∫ x : ℝ, |x - 1| ^ (3 : ℕ) ∂expMeasure 1 = 2 * Real.exp (-1) * (6 - Real.exp 1) := by
  have hint : Integrable (fun x : ℝ ↦ |x - 1| ^ (3 : ℕ)) (expMeasure 1) := by
    simpa using integrable_abs_sub_mean_pow_three_expMeasure one_pos
  have hae_pos : (Ioi (0 : ℝ) : Set ℝ) ∈ ae (expMeasure 1) := ae_pos_expMeasure 1
  have hrest : (expMeasure 1).restrict (Ioi (0 : ℝ)) = expMeasure 1 :=
    Measure.restrict_eq_self_of_ae_mem hae_pos
  rw [← hrest, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hleft : ∫ x in Ioc (0 : ℝ) 1, |x - 1| ^ (3 : ℕ) ∂expMeasure 1 = 6 * Real.exp (-1) - 2 := by
    have h1 := integral_expMeasure_eq_integral_Ioi one_pos
      (Set.indicator (Ioc (0 : ℝ) 1) (fun x : ℝ ↦ |x - 1| ^ (3 : ℕ)))
    rw [← integral_indicator measurableSet_Ioc, h1]
    have hcongr :
        (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) •
            Set.indicator (Ioc (0 : ℝ) 1) (fun y : ℝ ↦ |y - 1| ^ (3 : ℕ)) x) =
          Set.indicator (Ioc (0 : ℝ) 1) (fun x : ℝ ↦ (1 - x) ^ (3 : ℕ) * Real.exp (-x)) := by
      funext x
      by_cases hx : x ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, one_mul, one_mul,
          abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    have hinter : Ioi (0 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 :=
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
    rw [hcongr, setIntegral_indicator measurableSet_Ioc, hinter,
      integral_Ioc_zero_one_one_sub_pow_three_exp]
  have hright : ∫ x in Ioi (1 : ℝ), |x - 1| ^ (3 : ℕ) ∂expMeasure 1 = 6 * Real.exp (-1) := by
    have hcongr : EqOn (fun x : ℝ ↦ |x - 1| ^ (3 : ℕ)) (fun x : ℝ ↦ (x - 1) ^ (3 : ℕ))
        (Ioi (1 : ℝ)) := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      simp [abs_of_pos (sub_pos.mpr hx)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_one_sub_one_pow_three_expMeasure_one]
  rw [hleft, hright]
  have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  linarith

/-- **Exact third central absolute moment of `expMeasure r`**: for every positive rate `r > 0`,
`∫ x, |x - r⁻¹| ^ 3 ∂expMeasure r = 2 * Real.exp (-1) * (6 - Real.exp 1) / r ^ 3`. -/
theorem integral_abs_sub_mean_pow_three_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, |x - r⁻¹| ^ (3 : ℕ) ∂expMeasure r =
      2 * Real.exp (-1) * (6 - Real.exp 1) / r ^ 3 := by
  have hscale : expMeasure r = (expMeasure 1).map (fun x : ℝ ↦ r⁻¹ * x) := by
    rw [expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
  have hmap : ∫ x : ℝ, |x - r⁻¹| ^ (3 : ℕ) ∂(expMeasure 1).map (fun x : ℝ ↦ r⁻¹ * x) =
      ∫ x : ℝ, |r⁻¹ * x - r⁻¹| ^ (3 : ℕ) ∂expMeasure 1 :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hscale, hmap]
  have hpull :
      (fun x : ℝ ↦ |r⁻¹ * x - r⁻¹| ^ (3 : ℕ)) =
        fun x : ℝ ↦ (r ^ 3)⁻¹ * |x - 1| ^ (3 : ℕ) := by
    funext x
    have hsub : r⁻¹ * x - r⁻¹ = r⁻¹ * (x - 1) := by ring
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow]
  rw [hpull, integral_const_mul, integral_abs_sub_one_pow_three_expMeasure_one, div_eq_mul_inv,
    mul_comm]

end ProbabilityTheory
