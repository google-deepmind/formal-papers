module

public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Truncation

/-!
# Conditional Tail Laws and Upper Order-Statistic Disintegration

This module develops the unshifted conditional excess distribution `cond μ (Set.Ioi q)` above a
threshold `q`, upper prefix order-statistic random variables `thresholdOrderStat` and
`upperOrderStats`, and the de Haan–Ferreira conditional disintegration theorem for the top `k`
order statistics given the `(n - k)`-th order statistic of an atomless i.i.d. sample.

1. **Unshifted conditional excess law `cond μ (Set.Ioi q)`**:
   probability measure, vanishing mass on `Set.Iic q`, closed-form CDF and survival ratio, null
   singletons, and CDF continuity.
2. **Upper order-statistic observables**:
   `thresholdOrderStat X n k` (`X_{(n - k : n)}`) and `upperOrderStats X n k`
   (`(X_{(n - k + 1 : n)}, ..., X_{(n : n)})`) built directly on `seqOrderStatistic` and
   `TauCeti.orderStatistic`, with measurability, monotonicity, and dominance over the threshold.
3. **Upper order-statistic disintegration**:
   exact disintegration of the joint law of `(thresholdOrderStat X n k, upperOrderStats X n k)`
   against `P.map (thresholdOrderStat X n k)`, with the product-set and symmetric-sum corollaries.

## Main declarations

* `ProbabilityTheory.isProbabilityMeasure_cond_Ioi`,
  `ProbabilityTheory.cond_Ioi_Iic_self`,
  `ProbabilityTheory.cdf_cond_Ioi`,
  `ProbabilityTheory.one_sub_cdf_cond_Ioi_of_le`,
  `ProbabilityTheory.nullSingletonClass_cond_Ioi`,
  `ProbabilityTheory.continuous_cdf_cond_Ioi`:
  API for the unshifted conditional excess measure `cond μ (Set.Ioi q)`.
* `ProbabilityTheory.thresholdOrderStat`,
  `ProbabilityTheory.upperOrderStats`,
  `ProbabilityTheory.measurable_thresholdOrderStat`,
  `ProbabilityTheory.measurable_upperOrderStats`,
  `ProbabilityTheory.thresholdOrderStat_le_upperOrderStats`:
  threshold and upper order statistics of a real random sequence.
* `ProbabilityTheory.measureReal_threshold_and_upperOrderStats_mem_eq_integral`,
  `ProbabilityTheory.measureReal_threshold_and_upperOrderStats_eq_integral`,
  `ProbabilityTheory.measureReal_threshold_and_sum_upperOrderStats_eq_integral`:
  de Haan–Ferreira conditional disintegration for upper order statistics and their symmetric sums.

## References

* K. K. Anakha, V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for Lifetime Data
  Analysis*, arXiv:2308.11660 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open PaperLib.ProbabilityTheory (sortTuple sortTuple_def sortTuple_apply measurable_sortTuple
  seqOrderStatistic seqOrderStatistic_of_mem measurable_seqOrderStatistic)
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Unshifted Conditional Excess Law `cond μ (Set.Ioi q)` -/

section CondIoi

private lemma measure_Ioi_ne_zero_of_cdf_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hq : cdf μ q < 1) : μ (Set.Ioi q) ≠ 0 := by
  intro h0
  have hr : μ.real (Set.Ioi q) = 0 := by simp [measureReal_def, h0]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr
  linarith

private lemma inter_Ioi_Iic_eq_empty {q x : ℝ} (hx : x ≤ q) : Set.Ioi q ∩ Set.Iic x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ not_lt_of_ge (hy.2.trans hx) hy.1

/-- For a Borel probability measure `μ` on `ℝ` and a threshold `q` with `cdf μ q < 1`, the
unshifted conditional excess measure `cond μ (Set.Ioi q)` is a probability measure. -/
theorem isProbabilityMeasure_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hq : cdf μ q < 1) : IsProbabilityMeasure (cond μ (Set.Ioi q)) :=
  cond_isProbabilityMeasure (measure_Ioi_ne_zero_of_cdf_lt_one hq)

/-- Conditioning any Borel measure `μ` on `Set.Ioi q` assigns zero mass to `Set.Iic q`. -/
@[simp]
theorem cond_Ioi_Iic_self (μ : Measure ℝ) (q : ℝ) : cond μ (Set.Ioi q) (Set.Iic q) = 0 := by
  rw [cond_apply measurableSet_Ioi, inter_Ioi_Iic_eq_empty le_rfl, measure_empty, mul_zero]

/-- Cumulative distribution function of the unshifted conditional excess law `cond μ (Set.Ioi q)`
when `cdf μ q < 1`. -/
theorem cdf_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ} (hq : cdf μ q < 1) (x : ℝ) :
    cdf (cond μ (Set.Ioi q)) x = if x ≤ q then 0 else (cdf μ x - cdf μ q) / (1 - cdf μ q) := by
  have hne : μ (Set.Ioi q) ≠ 0 := measure_Ioi_ne_zero_of_cdf_lt_one hq
  rw [Measure.cdf_cond μ hne x, Measure.measureReal_Ioi_eq_one_sub_cdf]
  split_ifs with hx
  · rw [inter_Ioi_Iic_eq_empty hx, measureReal_empty, zero_div]
  · rw [Set.Ioi_inter_Iic, μ.measureReal_Ioc_eq_cdf_sub (le_of_not_ge hx)]

/-- Survival function of `cond μ (Set.Ioi q)` at `x ≥ q` when `cdf μ q < 1`:
`1 - cdf (cond μ (Set.Ioi q)) x = (1 - cdf μ x) / (1 - cdf μ q)`. -/
theorem one_sub_cdf_cond_Ioi_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {q x : ℝ}
    (hq : cdf μ q < 1) (hx : q ≤ x) :
    1 - cdf (cond μ (Set.Ioi q)) x = (1 - cdf μ x) / (1 - cdf μ q) := by
  rw [cdf_cond_Ioi hq x]
  have hpos : (1 : ℝ) - cdf μ q ≠ 0 := sub_ne_zero.mpr hq.ne'
  split_ifs with hle
  · have heq : x = q := le_antisymm hle hx
    rw [heq, sub_zero, div_self hpos]
  · field_simp [hpos]
    ring

/-- Conditioning an atomless measure `μ` on `Set.Ioi q` preserves `NullSingletonClass`. -/
theorem nullSingletonClass_cond_Ioi (μ : Measure ℝ) [NullSingletonClass μ] (q : ℝ) :
    NullSingletonClass (cond μ (Set.Ioi q)) where
  measure_singleton x := by
    rw [cond_apply measurableSet_Ioi]
    have h0 : μ (Set.Ioi q ∩ {x}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton x)
    rw [h0, mul_zero]

/-- If a real probability law `μ` has continuous CDF and `cdf μ q < 1`, then the unshifted
conditional excess law `cond μ (Set.Ioi q)` also has continuous CDF. -/
theorem continuous_cdf_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {q : ℝ} (hq : cdf μ q < 1) :
    Continuous (cdf (cond μ (Set.Ioi q))) := by
  let _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  let _ : NullSingletonClass (cond μ (Set.Ioi q)) := nullSingletonClass_cond_Ioi μ q
  exact Measure.continuous_cdf_of_noAtoms (cond μ (Set.Ioi q))

end CondIoi

/-! ### 2. Threshold and Upper Order Statistics -/

section UpperOrderStats

variable {Ω : Type*}

/-- The `(n - k)`-th prefix order statistic `X_{(n - k : n)}` serving as the random threshold for
the top `k` order statistics of `(X 0 ω, ..., X (n - 1) ω)`. -/
noncomputable def thresholdOrderStat (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  seqOrderStatistic (fun j ↦ X j ω) n (n - k)

/-- Function-level unfolding of `ProbabilityTheory.thresholdOrderStat`. -/
theorem thresholdOrderStat_def (X : ℕ → Ω → ℝ) (n k : ℕ) :
    thresholdOrderStat X n k = fun ω ↦ seqOrderStatistic (fun j ↦ X j ω) n (n - k) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.thresholdOrderStat`. -/
@[simp, grind =]
theorem thresholdOrderStat_apply (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    thresholdOrderStat X n k ω = seqOrderStatistic (fun j ↦ X j ω) n (n - k) :=
  (rfl)

/-- For `k < n`, `thresholdOrderStat X n k ω` equals `TauCeti.orderStatistic ⟨n - k - 1, _⟩` of the
length-`n` prefix tuple. -/
theorem thresholdOrderStat_eq_orderStatistic (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) (ω : Ω) :
    thresholdOrderStat X n k ω =
      TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun j : Fin n ↦ X j ω) :=
  seqOrderStatistic_of_mem _ ⟨by omega, Nat.sub_le n k⟩

/-- Measurability of `thresholdOrderStat X n k` when every coordinate `X j` is measurable. -/
@[fun_prop]
theorem measurable_thresholdOrderStat [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (n k : ℕ) :
    Measurable (thresholdOrderStat X n k) :=
  (measurable_seqOrderStatistic n (n - k)).comp (measurable_pi_iff.mpr hX)

/-- The tuple of the top `k` prefix order statistics
`i ↦ X_{(n - k + 1 + i : n)}` of `(X 0 ω, ..., X (n - 1) ω)`. -/
noncomputable def upperOrderStats (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : Fin k → ℝ :=
  fun i ↦ seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1 + i.val)

/-- Function-level unfolding of `ProbabilityTheory.upperOrderStats`. -/
theorem upperOrderStats_def (X : ℕ → Ω → ℝ) (n k : ℕ) :
    upperOrderStats X n k = fun ω i ↦ seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1 + i.val) :=
  (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.upperOrderStats`. -/
@[simp, grind =]
theorem upperOrderStats_apply (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) (i : Fin k) :
    upperOrderStats X n k ω i = seqOrderStatistic (fun j ↦ X j ω) n (n - k + 1 + i.val) :=
  (rfl)

/-- For `k ≤ n`, the `i`-th entry of `upperOrderStats X n k ω` equals
`TauCeti.orderStatistic ⟨n - k + i.val, _⟩` of the length-`n` prefix tuple. -/
theorem upperOrderStats_eq_orderStatistic (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω)
    (i : Fin k) :
    upperOrderStats X n k ω i =
      TauCeti.orderStatistic ⟨n - k + i.val, by omega⟩ (fun j : Fin n ↦ X j ω) := by
  rw [upperOrderStats_apply, seqOrderStatistic_of_mem _ ⟨by omega, by omega⟩]
  congr 1
  ext
  simp

/-- Measurability of `upperOrderStats X n k` when every coordinate `X j` is measurable. -/
@[fun_prop]
theorem measurable_upperOrderStats [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (n k : ℕ) :
    Measurable (upperOrderStats X n k) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_seqOrderStatistic n (n - k + 1 + i.val)).comp (measurable_pi_iff.mpr hX)

/-- For `k ≤ n`, the top `k` order statistics `upperOrderStats X n k ω` are nondecreasing. -/
theorem monotone_upperOrderStats (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    Monotone (upperOrderStats X n k ω) := by
  intro i j hij
  rw [upperOrderStats_eq_orderStatistic X hk ω i, upperOrderStats_eq_orderStatistic X hk ω j,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort (fun r : Fin n ↦ X r ω) (by simp [Fin.le_def, hij])

/-- For `k < n`, the threshold order statistic `X_{(n - k : n)}` is at most every entry of
`upperOrderStats X n k ω`. -/
theorem thresholdOrderStat_le_upperOrderStats (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) (ω : Ω)
    (i : Fin k) :
    thresholdOrderStat X n k ω ≤ upperOrderStats X n k ω i := by
  rw [thresholdOrderStat_eq_orderStatistic X hk ω, upperOrderStats_eq_orderStatistic X hk.le ω i,
    TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort (fun r : Fin n ↦ X r ω) (by simp only [Fin.le_def]; omega)

end UpperOrderStats

/-! ### 3. Upper Order-Statistic Disintegration -/

section Disintegration

private def splitFinEquiv (m k : ℕ) :
    (Fin (m + 1 + k) → ℝ) ≃ ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) where
  toFun y :=
    ((fun i : Fin m ↦ y ⟨i.val, by omega⟩, y ⟨m, by omega⟩),
      fun j : Fin k ↦ y ⟨m + 1 + j.val, by omega⟩)
  invFun z r :=
    if h1 : r.val < m then z.1.1 ⟨r.val, h1⟩
    else if h2 : r.val = m then z.1.2
    else z.2 ⟨r.val - (m + 1), by omega⟩
  left_inv y := by
    funext r
    by_cases h1 : r.val < m
    · simp [h1]
    · by_cases h2 : r.val = m
      · have hr : (⟨m, by omega⟩ : Fin (m + 1 + k)) = r := Fin.ext h2.symm
        simp [h2, hr]
      · have hgt : m + 1 + (r.val - (m + 1)) = r.val := by omega
        simp [h1, h2, hgt]
  right_inv z := by
    rcases z with ⟨⟨u, q⟩, v⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i; simp [i.isLt]
    · simp
    · funext j
      have h1 : ¬ m + 1 + j.val < m := by omega
      have h2 : m + 1 + j.val ≠ m := by omega
      have h3 : m + 1 + j.val - (m + 1) = j.val := by omega
      simp [h1, h2, h3]

private def splitFinMeasurableEquiv (m k : ℕ) :
    (Fin (m + 1 + k) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) where
  toEquiv := splitFinEquiv m k
  measurable_toFun := by
    refine ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
      (measurable_pi_apply _)).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    dsimp [splitFinEquiv]
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact measurable_snd.comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma strictMono_splitFin_iff (m k : ℕ) (y : Fin (m + 1 + k) → ℝ) :
    StrictMono y ↔
      (StrictMono (splitFinMeasurableEquiv m k y).1.1 ∧
          ∀ i : Fin m, (splitFinMeasurableEquiv m k y).1.1 i <
            (splitFinMeasurableEquiv m k y).1.2) ∧
        (StrictMono (splitFinMeasurableEquiv m k y).2 ∧
          ∀ j : Fin k, (splitFinMeasurableEquiv m k y).1.2 <
            (splitFinMeasurableEquiv m k y).2 j) := by
  change StrictMono y ↔
    (StrictMono (fun i : Fin m ↦ y ⟨i.val, by omega⟩) ∧
        ∀ i : Fin m, y ⟨i.val, by omega⟩ < y ⟨m, by omega⟩) ∧
      (StrictMono (fun j : Fin k ↦ y ⟨m + 1 + j.val, by omega⟩) ∧
        ∀ j : Fin k, y ⟨m, by omega⟩ < y ⟨m + 1 + j.val, by omega⟩)
  constructor
  · intro hy
    refine ⟨⟨fun i₁ i₂ h ↦ hy (Fin.mk_lt_mk.mpr h),
        fun i ↦ hy (Fin.mk_lt_mk.mpr i.isLt)⟩,
      ⟨fun j₁ j₂ h ↦ hy (Fin.mk_lt_mk.mpr (by omega)),
        fun j ↦ hy (Fin.mk_lt_mk.mpr (by omega))⟩⟩
  · rintro ⟨⟨hlo, hlo_lt⟩, ⟨hhi, hhi_gt⟩⟩ a b hab
    have hab' : a.val < b.val := hab
    have ha_lt : a.val < m + 1 + k := a.isLt
    have hb_lt : b.val < m + 1 + k := b.isLt
    by_cases ha : a.val < m
    · by_cases hb : b.val < m
      · exact hlo (a := ⟨a.val, ha⟩) (b := ⟨b.val, hb⟩) hab'
      · by_cases hbm : b.val = m
        · have hb_eq : b = ⟨m, by omega⟩ := Fin.ext hbm
          simpa only [← hb_eq] using hlo_lt ⟨a.val, ha⟩
        · have hb_eq : b = ⟨m + 1 + (b.val - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          have hlt := (hlo_lt ⟨a.val, ha⟩).trans (hhi_gt ⟨b.val - (m + 1), by omega⟩)
          simpa only [← hb_eq] using hlt
    · by_cases ham : a.val = m
      · have ha_eq : a = ⟨m, by omega⟩ := Fin.ext ham
        have hb_eq : b = ⟨m + 1 + (b.val - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt := hhi_gt ⟨b.val - (m + 1), by omega⟩
        simpa only [← ha_eq, ← hb_eq] using hlt
      · have ha_eq : a = ⟨m + 1 + (a.val - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        have hb_eq : b = ⟨m + 1 + (b.val - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        have hlt := hhi (a := ⟨a.val - (m + 1), by omega⟩) (b := ⟨b.val - (m + 1), by omega⟩)
          (Fin.mk_lt_mk.mpr (by omega))
        simpa only [← ha_eq, ← hb_eq] using hlt

private lemma measurePreserving_splitFin (μ : Measure ℝ) [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (splitFinMeasurableEquiv m k)
      (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ)
      (((Measure.pi fun _ : Fin m ↦ μ).prod μ).prod (Measure.pi fun _ : Fin k ↦ μ)) := by
  refine ⟨(splitFinMeasurableEquiv m k).measurable, ?_⟩
  let e₁ : Fin (m + 1 + k) ≃ (Fin m ⊕ Unit) ⊕ Fin k :=
    { toFun := fun r ↦
        if h1 : r.val < m then Sum.inl (Sum.inl ⟨r.val, h1⟩)
        else if h2 : r.val = m then Sum.inl (Sum.inr ())
        else Sum.inr ⟨r.val - (m + 1), by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
        | Sum.inl (Sum.inr ()) => ⟨m, by omega⟩
        | Sum.inr j => ⟨m + 1 + j.val, by omega⟩
      left_inv := fun r ↦ by
        by_cases h1 : r.val < m
        · simp [h1]
        · by_cases h2 : r.val = m
          · have hr : (⟨m, by omega⟩ : Fin (m + 1 + k)) = r := Fin.ext h2.symm
            simp [h2, hr]
          · ext; simp [h1, h2]; omega
      right_inv := fun s ↦ by
        rcases s with (i | ⟨⟩) | j
        · simp [i.isLt]
        · simp
        · have h1 : ¬ m + 1 + j.val < m := by omega
          have h2 : m + 1 + j.val ≠ m := by omega
          have h3 : m + 1 + j.val - (m + 1) = j.val := by omega
          simp [h1, h2, h3] }
  let mp₁ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁)
      (Measure.pi fun _ : Fin (m + 1 + k) ↦ μ)
      (Measure.pi fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ μ) e₁
  let mp₂ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ))
      (Measure.pi fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ μ)
      ((Measure.pi fun _ : Fin m ⊕ Unit ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ μ)
  let mp₃ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ))
      (Measure.pi fun _ : Fin m ⊕ Unit ↦ μ)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Unit ↦ μ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ μ)
  let mp₄ : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ)
      (Measure.pi fun _ : Unit ↦ μ) μ :=
    measurePreserving_funUnique μ Unit
  let mp_left := ((MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ μ)).prod mp₄).comp mp₃
  let mp_all := (mp_left.prod (MeasurePreserving.id (Measure.pi fun _ : Fin k ↦ μ))).comp
    (mp₂.comp mp₁)
  have hfun : (splitFinMeasurableEquiv m k : (Fin (m + 1 + k) → ℝ) → _) =
      Prod.map (Prod.map id (MeasurableEquiv.funUnique Unit ℝ) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ)) id ∘
      MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) ∘
      MeasurableEquiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ := by
    funext y
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      change y ⟨i.val, _⟩ =
        (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y) (Sum.inl (Sum.inl i))
      simpa [e₁] using
        (Equiv.piCongrLeft_apply_apply (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y
          (e₁.symm (Sum.inl (Sum.inl i)))).symm
    · change y ⟨m, _⟩ =
        (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y) (Sum.inl (Sum.inr ()))
      simpa [e₁] using
        (Equiv.piCongrLeft_apply_apply (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y
          (e₁.symm (Sum.inl (Sum.inr ())))).symm
    · funext j
      change y ⟨m + 1 + j.val, _⟩ =
        (Equiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y) (Sum.inr j)
      have h1 : ¬ m + 1 + j.val < m := by omega
      have h2 : m + 1 + j.val ≠ m := by omega
      simpa [e₁, h1, h2] using
        (Equiv.piCongrLeft_apply_apply (fun _ : (Fin m ⊕ Unit) ⊕ Fin k ↦ ℝ) e₁ y
          (e₁.symm (Sum.inr j))).symm
  rw [hfun]
  exact mp_all.map_eq

private lemma pi_cond_Ioi_eq_smul_restrict (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ)
    (q : ℝ) :
    (Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)) =
      ((μ (Set.Ioi q))⁻¹ ^ k) •
        (Measure.pi fun _ : Fin k ↦ μ).restrict (Set.univ.pi fun _ : Fin k ↦ Set.Ioi q) := by
  let _ : IsFiniteMeasure (cond μ (Set.Ioi q)) := by
    by_cases h0 : μ (Set.Ioi q) = 0
    · rw [cond_eq_zero_of_meas_eq_zero h0]; infer_instance
    · let _ := cond_isProbabilityMeasure h0; infer_instance
  refine Measure.pi_eq (μ := fun _ : Fin k ↦ cond μ (Set.Ioi q)) fun s hs ↦ ?_
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin k ↦ Set.Ioi q) =
      Set.univ.pi (fun i ↦ Set.Ioi q ∩ s i) := by
    ext x
    simp [and_comm, forall_and]
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi,
    smul_eq_mul, show (μ (Set.Ioi q))⁻¹ ^ k = ∏ _ : Fin k, (μ (Set.Ioi q))⁻¹ by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply measurableSet_Ioi μ (s i)).symm

private lemma map_sortTuple_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ).map (sortTuple k) =
      k.factorial • (Measure.pi fun _ : Fin k ↦ μ).restrict {v : Fin k → ℝ | StrictMono v} := by
  have heq : sortTuple k = fun x i ↦ TauCeti.orderStatistic i x :=
    funext fun x ↦ sortTuple_def k x
  rw [heq]
  exact TauCeti.Probability.map_orderStatistics_pi

private lemma upper_chamber_eq_mul_sorted_cond (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) {q : ℝ} (hq : cdf μ q < 1) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin k ↦ μ)
        (S ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j}) =
      ((k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k) *
        ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)) S := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  let _ : NullSingletonClass (cond μ (Set.Ioi q)) := nullSingletonClass_cond_Ioi μ q
  have hne0 : μ (Set.Ioi q) ≠ 0 := measure_Ioi_ne_zero_of_cdf_lt_one hq
  have hne_top : μ (Set.Ioi q) ≠ ⊤ := measure_ne_top μ _
  have hpow0 : μ (Set.Ioi q) ^ k ≠ 0 := pow_ne_zero k hne0
  have hpow_top : μ (Set.Ioi q) ^ k ≠ ⊤ := ENNReal.pow_ne_top hne_top
  have hfac0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset : S ∩ {v : Fin k → ℝ | StrictMono v} ∩ (Set.univ.pi fun _ : Fin k ↦ Set.Ioi q) =
      S ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi]
    tauto
  rw [map_sortTuple_pi, smul_apply, Measure.restrict_apply hS, pi_cond_Ioi_eq_smul_restrict,
    smul_apply, Measure.restrict_apply (hS.inter TauCeti.measurableSet_setOf_strictMono), hset,
    nsmul_eq_mul, smul_eq_mul]
  have hcancel : (k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k *
      ((k.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ k) = 1 := by
    rw [← ENNReal.inv_pow, mul_comm (k.factorial : ℝ≥0∞), ← mul_assoc,
      mul_assoc ((k.factorial : ℝ≥0∞)⁻¹), ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one,
      ENNReal.inv_mul_cancel hfac0 hfac_top]
  calc
    (Measure.pi fun _ : Fin k ↦ μ)
        (S ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j}) =
        1 * (Measure.pi fun _ : Fin k ↦ μ)
          (S ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j}) := (one_mul _).symm
    _ = ((k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k) *
          ((k.factorial : ℝ≥0∞) * ((μ (Set.Ioi q))⁻¹ ^ k *
            (Measure.pi fun _ : Fin k ↦ μ)
              (S ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j}))) := by
      rw [← hcancel]; ring

private lemma upper_chamber_univ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (k : ℕ) {q : ℝ} (hq : cdf μ q < 1) :
    (Measure.pi fun _ : Fin k ↦ μ)
        {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j} =
      (k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  have h := upper_chamber_eq_mul_sorted_cond μ k hq MeasurableSet.univ
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortTuple k).aemeasurable).mpr inferInstance
  simpa only [Set.univ_inter, measure_univ, mul_one] using h

private lemma measurable_upperSliceMass (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ)
    {U : Set (ℝ × (Fin k → ℝ))} (hU : MeasurableSet U) :
    Measurable fun q : ℝ ↦ (Measure.pi fun _ : Fin k ↦ μ)
      {v : Fin k → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j} := by
  let S_hi : Set (ℝ × (Fin k → ℝ)) := {p | StrictMono p.2 ∧ ∀ j : Fin k, p.1 < p.2 j}
  have hS_hi : MeasurableSet S_hi := by
    have hEq : S_hi = (Prod.snd ⁻¹' {x : Fin k → ℝ | StrictMono x}) ∩
        ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | p.1 < p.2 j} := by
      ext p; simp [S_hi]
    rw [hEq]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  have hU' : MeasurableSet (U ∩ S_hi) := hU.inter hS_hi
  have hEq : (fun q : ℝ ↦ (Measure.pi fun _ : Fin k ↦ μ)
      {v : Fin k → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j}) =
      fun q ↦ ∫⁻ v, (U ∩ S_hi).indicator 1 (q, v) ∂(Measure.pi fun _ : Fin k ↦ μ) := by
    funext q
    have hsec : Prod.mk q ⁻¹' (U ∩ S_hi) =
        {v | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j} := by
      ext v; rfl
    rw [← hsec, ← lintegral_indicator_one (hU'.preimage measurable_prodMk_left)]
    rfl
  rw [hEq]
  exact (measurable_const.indicator hU').lintegral_prod_right'

private lemma measure_threshold_and_upperOrderStats_eq_setLIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    [NullSingletonClass (P.map (X 0))] (m k : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B)
    {U : Set (ℝ × (Fin k → ℝ))} (hU : MeasurableSet U) :
    P {ω | thresholdOrderStat X (m + 1 + k) k ω ∈ B ∧
        (thresholdOrderStat X (m + 1 + k) k ω, upperOrderStats X (m + 1 + k) k ω) ∈ U} =
      ∫⁻ q in B, ((m + 1 + k).factorial : ℝ≥0∞) *
        (Measure.pi fun _ : Fin m ↦ P.map (X 0))
          {u : Fin m → ℝ | StrictMono u ∧ ∀ i : Fin m, u i < q} *
        (Measure.pi fun _ : Fin k ↦ P.map (X 0))
          {v : Fin k → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j}
        ∂(P.map (X 0)) := by
  classical
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let ρm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let ρk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let ρn : Measure (Fin (m + 1 + k) → ℝ) := Measure.pi fun _ : Fin (m + 1 + k) ↦ μ
  let prefixX : Ω → Fin (m + 1 + k) → ℝ := fun ω j ↦ X j ω
  have hlaw_prefix : HasLaw prefixX ρn P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun j ↦
      ⟨(hmeas j).aemeasurable, (hident j).map_eq⟩
  have hlaw_sorted : HasLaw (fun ω ↦ sortTuple (m + 1 + k) (prefixX ω))
      ((m + 1 + k).factorial • ρn.restrict {y | StrictMono y}) P := by
    rw [← map_sortTuple_pi μ (m + 1 + k)]
    exact (hasLaw_map (measurable_sortTuple (m + 1 + k)).aemeasurable).comp hlaw_prefix
  let splitY : Ω → ((Fin m → ℝ) × ℝ) × (Fin k → ℝ) :=
    fun ω ↦ splitFinMeasurableEquiv m k (sortTuple (m + 1 + k) (prefixX ω))
  have hkn : k < m + 1 + k := by omega
  have hsplit_thr (ω : Ω) : (splitY ω).1.2 = thresholdOrderStat X (m + 1 + k) k ω := by
    rw [thresholdOrderStat_eq_orderStatistic X hkn ω]
    change sortTuple (m + 1 + k) (prefixX ω) ⟨m, by omega⟩ = _
    rw [sortTuple_apply]; congr 1; ext; simp
  have hsplit_up (ω : Ω) : (splitY ω).2 = upperOrderStats X (m + 1 + k) k ω := by
    funext i
    rw [upperOrderStats_eq_orderStatistic X hkn.le ω i]
    change sortTuple (m + 1 + k) (prefixX ω) ⟨m + 1 + i.val, by omega⟩ = _
    rw [sortTuple_apply]; congr 1; ext; simp
  let S_lo : Set ((Fin m → ℝ) × ℝ) := {p | StrictMono p.1 ∧ ∀ i : Fin m, p.1 i < p.2}
  let S_hi : Set (ℝ × (Fin k → ℝ)) := {p | StrictMono p.2 ∧ ∀ j : Fin k, p.1 < p.2 j}
  have hS_lo : MeasurableSet S_lo := by
    have hEq : S_lo = (Prod.fst ⁻¹' {x : Fin m → ℝ | StrictMono x}) ∩
        ⋂ i : Fin m, {p : (Fin m → ℝ) × ℝ | p.1 i < p.2} := by ext p; simp [S_lo]
    rw [hEq]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_fst).inter
      (MeasurableSet.iInter fun i ↦
        measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
  have hS_hi : MeasurableSet S_hi := by
    have hEq : S_hi = (Prod.snd ⁻¹' {x : Fin k → ℝ | StrictMono x}) ∩
        ⋂ j : Fin k, {p : ℝ × (Fin k → ℝ) | p.1 < p.2 j} := by ext p; simp [S_hi]
    rw [hEq]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  let E_chamber : Set (((Fin m → ℝ) × ℝ) × (Fin k → ℝ)) :=
    {z | z.1 ∈ S_lo ∧ (z.1.2, z.2) ∈ S_hi}
  have hE_chamber : MeasurableSet E_chamber :=
    (hS_lo.preimage measurable_fst).inter
      (hS_hi.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hlaw_splitY : HasLaw splitY
      ((m + 1 + k).factorial • ((ρm.prod μ).prod ρk).restrict E_chamber) P := by
    have heq_map :
        (((m + 1 + k).factorial • ρn.restrict {y | StrictMono y})).map
          (splitFinMeasurableEquiv m k) =
          (m + 1 + k).factorial • ((ρm.prod μ).prod ρk).restrict E_chamber := by
      rw [Measure.map_smul]
      · congr 1
        have hpre : splitFinMeasurableEquiv m k ⁻¹' E_chamber = {y | StrictMono y} := by
          ext y
          simpa only [Set.mem_preimage, Set.mem_ofPred_eq, E_chamber, S_lo, S_hi] using
            (strictMono_splitFin_iff m k y).symm
        rw [← hpre, ← Measure.restrict_map (splitFinMeasurableEquiv m k).measurable hE_chamber,
          (measurePreserving_splitFin μ m k).map_eq]
      · exact (splitFinMeasurableEquiv m k).measurable.aemeasurable
    rw [← heq_map]
    exact (hasLaw_map (splitFinMeasurableEquiv m k).measurable.aemeasurable).comp hlaw_sorted
  let w_m : ℝ → ℝ≥0∞ := fun q ↦ ρm {u | StrictMono u ∧ ∀ i : Fin m, u i < q}
  have hw_m_meas : Measurable w_m :=
    (show Monotone w_m from fun _ _ hq ↦
      measure_mono fun _ ⟨hu, hlt⟩ ↦ ⟨hu, fun i ↦ lt_of_lt_of_le (hlt i) hq⟩).measurable
  let slice_mass : ℝ → ℝ≥0∞ :=
    fun q ↦ ρk {v | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j}
  have hslice_meas : Measurable slice_mass := measurable_upperSliceMass μ k hU
  let Qset : Set (((Fin m → ℝ) × ℝ) × (Fin k → ℝ)) := {z | z.1.2 ∈ B ∧ (z.1.2, z.2) ∈ U}
  have hQset : MeasurableSet Qset :=
    (hB.preimage (measurable_snd.comp measurable_fst)).inter
      (hU.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hpre_eq : {ω | thresholdOrderStat X (m + 1 + k) k ω ∈ B ∧
      (thresholdOrderStat X (m + 1 + k) k ω, upperOrderStats X (m + 1 + k) k ω) ∈ U} =
        splitY ⁻¹' Qset := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Qset, hsplit_thr, hsplit_up]
  have hmeas_eq : P (splitY ⁻¹' Qset) =
      ((m + 1 + k).factorial : ℝ≥0∞) * ((ρm.prod μ).prod ρk) (Qset ∩ E_chamber) := by
    rw [← Measure.map_apply_of_aemeasurable hlaw_splitY.aemeasurable hQset, hlaw_splitY.map_eq,
      smul_apply, Measure.restrict_apply hQset, nsmul_eq_mul]
  rw [hpre_eq, hmeas_eq, Measure.prod_apply (hQset.inter hE_chamber)]
  have hinner (p : (Fin m → ℝ) × ℝ) :
      ρk (Prod.mk p ⁻¹' (Qset ∩ E_chamber)) =
        (if p ∈ S_lo ∧ p.2 ∈ B then slice_mass p.2 else 0) := by
    split_ifs with hp
    · congr 1; ext v
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Qset, E_chamber, S_hi]
      exact ⟨fun ⟨⟨_, hU'⟩, ⟨_, hhi⟩⟩ ↦ ⟨hU', hhi⟩,
        fun ⟨hU', hhi⟩ ↦ ⟨⟨hp.2, hU'⟩, ⟨hp.1, hhi⟩⟩⟩
    · have hemp : Prod.mk p ⁻¹' (Qset ∩ E_chamber) = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv ↦ hp ⟨hv.2.1, hv.1.1⟩
      rw [hemp, measure_empty]
  simp_rw [hinner]
  have hprod_meas : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
      if p ∈ S_lo ∧ p.2 ∈ B then slice_mass p.2 else 0) := by
    have hfun_eq : (fun p : (Fin m → ℝ) × ℝ ↦
        if p ∈ S_lo ∧ p.2 ∈ B then slice_mass p.2 else 0) =
        (S_lo ∩ Prod.snd ⁻¹' B).indicator (slice_mass ∘ Prod.snd) := by
      funext p; simp [Set.indicator]
    rw [hfun_eq]
    exact (hslice_meas.comp measurable_snd).indicator (hS_lo.inter (hB.preimage measurable_snd))
  rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
  have hinner_q (q : ℝ) :
      ∫⁻ u, (if (u, q) ∈ S_lo ∧ q ∈ B then slice_mass q else 0) ∂ρm =
        B.indicator (fun q ↦ w_m q * slice_mass q) q := by
    by_cases hqB : q ∈ B
    · simp only [hqB, and_true, Set.indicator_of_mem hqB]
      have hmeas_sec : MeasurableSet {u : Fin m → ℝ | (u, q) ∈ S_lo} :=
        hS_lo.preimage measurable_prodMk_right
      have hind : (fun u : Fin m → ℝ ↦ if (u, q) ∈ S_lo then slice_mass q else 0) =
          {u | (u, q) ∈ S_lo}.indicator (fun _ ↦ slice_mass q) := by
        funext u; simp [Set.indicator]
      rw [hind, lintegral_indicator hmeas_sec, setLIntegral_const, mul_comm]
      rfl
    · simp [hqB]
  simp_rw [hinner_q]
  rw [lintegral_indicator hB, ← lintegral_const_mul _ (f := fun a ↦ w_m a * slice_mass a)
    (hw_m_meas.mul hslice_meas)]
  refine setLIntegral_congr_fun hB fun q _ ↦ ?_
  dsimp only [w_m, slice_mass]
  ring

/-- **Upper order-statistic disintegration (jointly measurable event form)**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with atomless common law `μ = P.map (X 0)`,
`k < n`, measurable `A ⊆ {q | cdf μ q < 1}`, and jointly measurable `T : Set (ℝ × (Fin k → ℝ))`,
the probability that `thresholdOrderStat X n k ∈ A` and
`(thresholdOrderStat X n k, upperOrderStats X n k) ∈ T` equals the integral over `q ∈ A` against
`P.map (thresholdOrderStat X n k)` of the probability that `k` sorted i.i.d. draws from
`cond μ (Set.Ioi q)` land in the slice `{v | (q, v) ∈ T}`. -/
theorem measureReal_threshold_and_upperOrderStats_mem_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hkn : k < n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_lt : A ⊆ {q | cdf (P.map (X 0)) q < 1})
    {T : Set (ℝ × (Fin k → ℝ))} (hT : MeasurableSet T) :
    P.real {ω | thresholdOrderStat X n k ω ∈ A ∧
        (thresholdOrderStat X n k ω, upperOrderStats X n k ω) ∈ T} =
      ∫ q in A,
        ((Measure.pi fun _ : Fin k ↦ cond (P.map (X 0)) (Set.Ioi q)).map (sortTuple k)).real
          {v | (q, v) ∈ T}
          ∂(P.map (thresholdOrderStat X n k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + k := ⟨n - k - 1, by omega⟩
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let ρm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let ρk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let w_m : ℝ → ℝ≥0∞ := fun q ↦ ρm {u | StrictMono u ∧ ∀ i : Fin m, u i < q}
  have hw_m_meas : Measurable w_m :=
    (show Monotone w_m from fun _ _ hq ↦
      measure_mono fun _ ⟨hu, hlt⟩ ↦ ⟨hu, fun i ↦ lt_of_lt_of_le (hlt i) hq⟩).measurable
  let slice_mass (U : Set (ℝ × (Fin k → ℝ))) : ℝ → ℝ≥0∞ :=
    fun q ↦ ρk {v | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin k, q < v j}
  have hslice_meas (U : Set (ℝ × (Fin k → ℝ))) (hU : MeasurableSet U) :
      Measurable (slice_mass U) := measurable_upperSliceMass μ k hU
  have hjoint_lintegral (B : Set ℝ) (hB : MeasurableSet B)
      (U : Set (ℝ × (Fin k → ℝ))) (hU : MeasurableSet U) :
      P {ω | thresholdOrderStat X (m + 1 + k) k ω ∈ B ∧
          (thresholdOrderStat X (m + 1 + k) k ω, upperOrderStats X (m + 1 + k) k ω) ∈ U} =
        ∫⁻ q in B, ((m + 1 + k).factorial : ℝ≥0∞) * w_m q * slice_mass U q ∂μ :=
    measure_threshold_and_upperOrderStats_eq_setLIntegral hindep hident hmeas m k hB hU
  let g : ℝ → ℝ≥0∞ := fun q ↦
    ((m + 1 + k).factorial : ℝ≥0∞) * w_m q * slice_mass Set.univ q
  have hg_meas : Measurable g :=
    (measurable_const.mul hw_m_meas).mul (hslice_meas Set.univ MeasurableSet.univ)
  have hthr_law : P.map (thresholdOrderStat X (m + 1 + k) k) = μ.withDensity g := by
    ext B hB
    rw [Measure.map_apply (measurable_thresholdOrderStat hmeas (m + 1 + k) k) hB,
      withDensity_apply g hB]
    simpa only [Set.preimage, Set.mem_univ, and_true] using
      hjoint_lintegral B hB Set.univ MeasurableSet.univ
  let kernelFun : ℝ → ℝ≥0∞ := fun q ↦
    ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)) {v | (q, v) ∈ T}
  let kernelMeas : ℝ → ℝ≥0∞ := fun q ↦
    (k.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ k * slice_mass T q
  have hkernelMeas_meas : Measurable kernelMeas := by
    have hIoi_meas : Measurable (fun q : ℝ ↦ μ (Set.Ioi q)) := by
      have hanti : Antitone (fun q : ℝ ↦ μ (Set.Ioi q)) := fun q₁ q₂ hq ↦
        measure_mono (Set.Ioi_subset_Ioi hq)
      exact hanti.measurable
    exact (measurable_const.mul ((hIoi_meas.inv).pow_const k)).mul (hslice_meas T hT)
  have hkernel_eq_on_A : ∀ q ∈ A, kernelFun q = kernelMeas q := by
    intro q hqA
    have hq : cdf μ q < 1 := hA_lt hqA
    have hTq : MeasurableSet {v : Fin k → ℝ | (q, v) ∈ T} := hT.preimage measurable_prodMk_left
    have hne0 : μ (Set.Ioi q) ≠ 0 := measure_Ioi_ne_zero_of_cdf_lt_one hq
    have hne_top : μ (Set.Ioi q) ≠ ⊤ := measure_ne_top μ _
    have hpow0 : μ (Set.Ioi q) ^ k ≠ 0 := pow_ne_zero k hne0
    have hpow_top : μ (Set.Ioi q) ^ k ≠ ⊤ := ENNReal.pow_ne_top hne_top
    have hfac0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hch := upper_chamber_eq_mul_sorted_cond μ k hq hTq
    have hslice_eq : slice_mass T q =
        ρk ({v | (q, v) ∈ T} ∩ {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j}) := rfl
    dsimp only [kernelFun, kernelMeas]
    rw [hslice_eq, hch]
    have hcancel : (k.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ k *
        ((k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k) = 1 := by
      rw [← ENNReal.inv_pow, mul_comm ((k.factorial : ℝ≥0∞)⁻¹), ← mul_assoc,
        mul_assoc (k.factorial : ℝ≥0∞), ENNReal.inv_mul_cancel hpow0 hpow_top, mul_one,
        ENNReal.mul_inv_cancel hfac0 hfac_top]
    calc
      ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)) {v | (q, v) ∈ T} =
          1 * ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k))
            {v | (q, v) ∈ T} := (one_mul _).symm
      _ = (k.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ k *
            (((k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k) *
              ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k))
                {v | (q, v) ∈ T}) := by
        rw [← hcancel, mul_assoc]
  have hlintegral_eq :
      P {ω | thresholdOrderStat X (m + 1 + k) k ω ∈ A ∧
          (thresholdOrderStat X (m + 1 + k) k ω, upperOrderStats X (m + 1 + k) k ω) ∈ T} =
        ∫⁻ q in A, kernelMeas q ∂(P.map (thresholdOrderStat X (m + 1 + k) k)) := by
    rw [hjoint_lintegral A hA T hT, hthr_law,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas hkernelMeas_meas hA]
    refine setLIntegral_congr_fun hA fun q hqA ↦ ?_
    have hq : cdf μ q < 1 := hA_lt hqA
    have hTq : MeasurableSet {v : Fin k → ℝ | (q, v) ∈ T} := hT.preimage measurable_prodMk_left
    have hslice_univ : slice_mass Set.univ q = (k.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ k := by
      simpa only [slice_mass, Set.mem_univ, true_and] using upper_chamber_univ μ k hq
    have hslice_T : slice_mass T q = slice_mass Set.univ q * kernelFun q := by
      have hset_eq : {v : Fin k → ℝ | (q, v) ∈ T ∧ StrictMono v ∧ ∀ j : Fin k, q < v j} =
          {v : Fin k → ℝ | (q, v) ∈ T} ∩
            {v : Fin k → ℝ | StrictMono v ∧ ∀ j : Fin k, q < v j} := rfl
      rw [hslice_univ]
      change ρk {v | (q, v) ∈ T ∧ StrictMono v ∧ ∀ j : Fin k, q < v j} = _
      rw [hset_eq]
      exact upper_chamber_eq_mul_sorted_cond μ k hq hTq
    simp only [Pi.mul_apply, ← hkernel_eq_on_A q hqA, g, hslice_T, mul_assoc]
  have hfin_on_A : ∀ q ∈ A, kernelMeas q < ⊤ := by
    intro q hqA
    rw [← hkernel_eq_on_A q hqA]
    let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi (hA_lt hqA)
    have _ : IsProbabilityMeasure
        ((Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)).map (sortTuple k)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_sortTuple k).aemeasurable).mpr inferInstance
    exact measure_lt_top _ _
  have htoReal :
      P.real {ω | thresholdOrderStat X (m + 1 + k) k ω ∈ A ∧
          (thresholdOrderStat X (m + 1 + k) k ω, upperOrderStats X (m + 1 + k) k ω) ∈ T} =
        ∫ q in A, (kernelMeas q).toReal ∂(P.map (thresholdOrderStat X (m + 1 + k) k)) := by
    rw [measureReal_def, hlintegral_eq, integral_toReal hkernelMeas_meas.aemeasurable
      ((ae_restrict_iff' hA).mpr (Eventually.of_forall hfin_on_A))]
  rw [htoReal]
  refine setIntegral_congr_fun hA fun q hqA ↦ ?_
  rw [← hkernel_eq_on_A q hqA]
  rfl

/-- **Upper order-statistic disintegration (de Haan–Ferreira Lemma 3.4.1)**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with atomless common law `μ = P.map (X 0)`,
`k < n`, measurable `A ⊆ {q | cdf μ q < 1}`, and measurable `S : Set (Fin k → ℝ)`, the joint
probability `P.real {thresholdOrderStat X n k ∈ A ∧ upperOrderStats X n k ∈ S}` disintegrates as
the integral over `q ∈ A` against `P.map (thresholdOrderStat X n k)` of the law of `k` sorted
i.i.d. draws from `cond μ (Set.Ioi q)`. -/
theorem measureReal_threshold_and_upperOrderStats_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hkn : k < n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_lt : A ⊆ {q | cdf (P.map (X 0)) q < 1})
    {S : Set (Fin k → ℝ)} (hS : MeasurableSet S) :
    P.real {ω | thresholdOrderStat X n k ω ∈ A ∧ upperOrderStats X n k ω ∈ S} =
      ∫ q in A,
        ((Measure.pi fun _ : Fin k ↦ cond (P.map (X 0)) (Set.Ioi q)).map (sortTuple k)).real S
          ∂(P.map (thresholdOrderStat X n k)) := by
  simpa only [Set.mem_prod, Set.mem_univ, true_and, Set.ofPred_mem_eq] using
    measureReal_threshold_and_upperOrderStats_mem_eq_integral hindep hident hmeas hkn hA hA_lt
      (MeasurableSet.univ.prod hS)

/-- **Symmetric-sum upper order-statistic disintegration**:
for i.i.d. real random variables `X : ℕ → Ω → ℝ` with atomless common law `μ = P.map (X 0)`,
`k < n`, measurable `A ⊆ {q | cdf μ q < 1}`, jointly measurable `φ : ℝ → ℝ → ℝ`, and measurable
`C : Set ℝ`, the probability that `thresholdOrderStat X n k ∈ A` and
`∑ i : Fin k, φ (thresholdOrderStat X n k) (upperOrderStats X n k i) ∈ C` equals the integral over
`q ∈ A` of the unsorted product probability under `Measure.pi fun _ : Fin k ↦ cond μ (Set.Ioi q)`.
-/
theorem measureReal_threshold_and_sum_upperOrderStats_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    [NullSingletonClass (P.map (X 0))] {n k : ℕ} (hkn : k < n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_lt : A ⊆ {q | cdf (P.map (X 0)) q < 1})
    {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ))
    {C : Set ℝ} (hC : MeasurableSet C) :
    P.real {ω | thresholdOrderStat X n k ω ∈ A ∧
        (∑ i : Fin k, φ (thresholdOrderStat X n k ω) (upperOrderStats X n k ω i)) ∈ C} =
      ∫ q in A,
        (Measure.pi fun _ : Fin k ↦ cond (P.map (X 0)) (Set.Ioi q)).real
          {x : Fin k → ℝ | (∑ i : Fin k, φ q (x i)) ∈ C}
          ∂(P.map (thresholdOrderStat X n k)) := by
  let T : Set (ℝ × (Fin k → ℝ)) := {p | (∑ i : Fin k, φ p.1 (p.2 i)) ∈ C}
  have hT : MeasurableSet T := by
    refine hC.preimage (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact hφ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  rw [show {ω | thresholdOrderStat X n k ω ∈ A ∧
      (∑ i : Fin k, φ (thresholdOrderStat X n k ω) (upperOrderStats X n k ω i)) ∈ C} =
      {ω | thresholdOrderStat X n k ω ∈ A ∧
        (thresholdOrderStat X n k ω, upperOrderStats X n k ω) ∈ T} from rfl]
  rw [measureReal_threshold_and_upperOrderStats_mem_eq_integral hindep hident hmeas hkn hA hA_lt hT]
  refine setIntegral_congr_fun hA fun q _ ↦ ?_
  have hTq : MeasurableSet {v : Fin k → ℝ | (q, v) ∈ T} := hT.preimage measurable_prodMk_left
  rw [map_measureReal_apply (measurable_sortTuple k) hTq]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
  have hsum : ∑ i : Fin k, φ q (sortTuple k x i) = ∑ i : Fin k, φ q (x i) := by
    simp_rw [sortTuple_apply, TauCeti.orderStatistic_def]
    exact Equiv.sum_comp (Tuple.sort x) (fun i ↦ φ q (x i))
  rw [hsum]

end Disintegration

end ProbabilityTheory
