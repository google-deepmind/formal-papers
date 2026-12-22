/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Exchangeability.Symmetrization
public import PaperLib.Statistics.Nonparametric.ConformalPrediction
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Statistics.Nonparametric.ConformalQuantile

/-!
# Order-Statistic Split Conformal Prediction

This module develops the order-statistic formulation of finite-sample, distribution-free split
conformal prediction on general measurable spaces under standard Lean axioms, factoring the
ceiling-index threshold $\hat{q}_n(s, \alpha)$ and prediction set onto
`Statistics.weightedConformalQuantile` and `Statistics.conformalPredictionSet` in
`PaperLib.Statistics.Nonparametric.ConformalPrediction` and establishing deterministic
rank-inflation equivalences, marginal coverage bounds under exchangeability and i.i.d. sampling,
no-ties upper coverage bounds, and finite-sample witnesses.

## Main definitions

- `ProbabilityTheory.conformalQuantileIndex`: integer conformal rank index
  $k_n(\alpha) = \lceil (n + 1)(1 - \alpha) \rceil$.
- `ProbabilityTheory.splitConformalThreshold`: extended-real split conformal threshold
  $\hat{q}_n(s, \alpha)$.
- `ProbabilityTheory.splitConformalPredSet`: split conformal prediction set at miscoverage level
  $u$.
- `ProbabilityTheory.splitConformalFinset`: finite split conformal prediction set over a finite
  label space.

## Main results

- `ProbabilityTheory.conformalQuantileIndex_antitone`,
  `ProbabilityTheory.splitConformalThreshold_antitone`,
  `ProbabilityTheory.splitConformalThreshold_comp_perm`,
  `ProbabilityTheory.measurable_splitConformalThreshold`,
  `ProbabilityTheory.splitConformalThreshold_eq_measureQuantile`,
  `ProbabilityTheory.splitConformalThreshold_eq_weightedConformalQuantile`: boundary regimes,
  antitonicity, permutation invariance, Borel measurability, empirical quantile bridge, and
  weighted conformal quantile bridge.
- `ProbabilityTheory.splitConformalPredSet_antitone`,
  `ProbabilityTheory.splitConformalFinset_subset_of_le`,
  `ProbabilityTheory.splitConformalPredSet_eq_conformalPredictionSet`: antitonicity of split
  conformal prediction sets and bridge to `Statistics.conformalPredictionSet`.
- `ProbabilityTheory.le_splitConformalThreshold_iff_le_augmented`: deterministic rank-inflation
  equivalence comparing the test score against the calibration threshold and against the augmented
  $(n + 1)$-tuple order statistic.
- `ProbabilityTheory.splitConformalPredSet_measureReal_coverage_of_exchangeable`,
  `ProbabilityTheory.splitConformalPredSet_coverage_of_exchangeable`,
  `ProbabilityTheory.splitConformalPredSet_coverage_of_iid`,
  `ProbabilityTheory.splitConformalPredSet_measureReal_coverage_le_of_exchangeable`,
  `ProbabilityTheory.splitConformalPredSet_coverage_le_of_exchangeable`,
  `ProbabilityTheory.splitConformalPredSet_coverage_le_of_iid`: finite-sample lower and no-ties
  upper coverage bounds under exchangeability and i.i.d. sampling.
- `ProbabilityTheory.exists_not_exchangeable_conformal_coverage_violation`: concrete
  non-exchangeable coverage violation witness.

## References

* J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, and L. Wasserman, *Distribution-Free Predictive
  Inference for Regression*, Journal of the American Statistical Association 113(523), 2018
  (online 2017), 1094–1111, doi:10.1080/01621459.2017.1307116.
* V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, 2022, doi:10.1007/978-3-031-06649-8.
* R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, *Conformal prediction beyond
  exchangeability*, The Annals of Statistics 51(2), 2023, 816–845, doi:10.1214/23-aos2276.
* Disha Ghandwani, Neeraj Sarna, Yuanyuan Li, Yang Lin, *An In-Depth Examination of Risk
  Assessment in Multi-Class Classification Algorithms*, arXiv:2412.04166 (2024) (source licensed
  under CC BY 4.0).

## Tags

conformal prediction, split conformal prediction, order statistics, exchangeability,
finite-sample coverage
-/

open MeasureTheory Set
open scoped ENNReal Finset

public section

namespace ProbabilityTheory

section ConformalThreshold

/-- The integer conformal quantile rank index $k_n(\alpha) = \lceil (n + 1)(1 - \alpha) \rceil$
for calibration sample size $n \in \mathbb{N}$ and miscoverage level $\alpha \in \mathbb{R}$. -/
@[expose] noncomputable def conformalQuantileIndex (n : ℕ) (α : ℝ) : ℤ :=
  ⌈((n : ℝ) + 1) * (1 - α)⌉

/-- Definitional expansion of `ProbabilityTheory.conformalQuantileIndex`. -/
theorem conformalQuantileIndex_def (n : ℕ) (α : ℝ) :
    conformalQuantileIndex n α = ⌈((n : ℝ) + 1) * (1 - α)⌉ := rfl

private lemma conformalQuantileIndex_eq_toNat_add_one {n : ℕ} {α : ℝ}
    (h1 : 1 ≤ conformalQuantileIndex n α) :
    conformalQuantileIndex n α = ((conformalQuantileIndex n α - 1).toNat : ℤ) + 1 := by
  omega

private lemma conformalQuantileIndex_cast_real {n : ℕ} {α : ℝ}
    (h1 : 1 ≤ conformalQuantileIndex n α) :
    (conformalQuantileIndex n α : ℝ) = ((conformalQuantileIndex n α - 1).toNat : ℝ) + 1 := by
  exact_mod_cast conformalQuantileIndex_eq_toNat_add_one h1

/-- The conformal quantile rank index $k_n(\alpha)$ is antitone in $\alpha$. -/
theorem conformalQuantileIndex_antitone (n : ℕ) : Antitone (conformalQuantileIndex n) := by
  intro α₁ α₂ hα
  refine Int.ceil_le_ceil ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hα 1) (by positivity)

/-- For $\alpha \ge 1$, the conformal quantile rank index satisfies $k_n(\alpha) \le 0$. -/
theorem conformalQuantileIndex_nonpos_of_one_le (n : ℕ) {α : ℝ} (hα : 1 ≤ α) :
    conformalQuantileIndex n α ≤ 0 := by
  rw [conformalQuantileIndex_def, Int.ceil_le, Int.cast_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hα)

/-- For $\alpha < (n + 1)^{-1}$, the conformal quantile rank index exceeds $n$. -/
theorem lt_conformalQuantileIndex_of_lt (n : ℕ) {α : ℝ} (hα : α < ((n : ℝ) + 1)⁻¹) :
    (n : ℤ) < conformalQuantileIndex n α := by
  rw [conformalQuantileIndex_def]
  refine Int.lt_ceil.mpr ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * α < 1 :=
    (mul_lt_mul_of_pos_left hα hn1).trans_eq (mul_inv_cancel₀ hn1.ne')
  rw [Int.cast_natCast]
  linarith

/-- For $\alpha \le 1$, the conformal quantile rank index is nonnegative. -/
theorem conformalQuantileIndex_nonneg_of_le_one (n : ℕ) {α : ℝ} (hα : α ≤ 1) :
    0 ≤ conformalQuantileIndex n α := by
  rw [conformalQuantileIndex_def]
  exact Int.ceil_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hα))

/-- For $\alpha \ge 0$, the conformal quantile rank index is at most $n + 1$. -/
theorem conformalQuantileIndex_le_add_one_of_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    conformalQuantileIndex n α ≤ (n : ℤ) + 1 := by
  rw [conformalQuantileIndex_def]
  have hle : ((n : ℝ) + 1) * (1 - α) ≤ (((n : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact Int.ceil_le.mpr hle

/-- For $\alpha \ge (n + 1)^{-1}$, the conformal quantile rank index is at most $n$. -/
theorem conformalQuantileIndex_le_of_inv_le (n : ℕ) {α : ℝ} (hα : ((n : ℝ) + 1)⁻¹ ≤ α) :
    conformalQuantileIndex n α ≤ n := by
  rw [conformalQuantileIndex_def, Int.ceil_le, Int.cast_natCast]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : 1 ≤ ((n : ℝ) + 1) * α :=
    (mul_inv_cancel₀ hn1.ne').symm.trans_le (mul_le_mul_of_nonneg_left hα hn1.le)
  linarith

/-- The extended-real split conformal threshold $\hat{q}_n(s, \alpha)$ of a calibration score tuple
$s : \mathrm{Fin}\,n \to \mathbb{R}$ at miscoverage level $\alpha \in \mathbb{R}$, factored
through `Statistics.weightedConformalQuantile` with uniform weights $1 / (n + 1)$. -/
@[expose] noncomputable def splitConformalThreshold {n : ℕ} (s : Fin n → ℝ) (α : ℝ) : EReal :=
  Statistics.weightedConformalQuantile
    (Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
    (Statistics.conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α)

/-- Definitional expansion of `ProbabilityTheory.splitConformalThreshold`. -/
theorem splitConformalThreshold_def {n : ℕ} (s : Fin n → ℝ) (α : ℝ) :
    splitConformalThreshold s α =
      if hle : conformalQuantileIndex n α ≤ 0 then ⊥
      else if htop : (n : ℤ) < conformalQuantileIndex n α then ⊤
      else
        ((TauCeti.orderStatistic
          ⟨(conformalQuantileIndex n α - 1).toNat, by omega⟩ s : ℝ) : EReal) := by
  let wCalib : Fin n → ℝ := Statistics.conformalNormWeight fun _ : Fin n ↦ 1
  let wTest : ℝ := Statistics.conformalTestWeight fun _ : Fin n ↦ 1
  have hw : ∀ i, 0 ≤ wCalib i :=
    Statistics.conformalNormWeight_nonneg (fun _ : Fin n ↦ zero_le_one)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_w : ∑ i : Fin n, wCalib i = (n : ℝ) / ((n : ℝ) + 1) := by
    simp only [wCalib, Statistics.conformalNormWeight_const_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  by_cases hle : conformalQuantileIndex n α ≤ 0
  · rw [splitConformalThreshold]
    split_ifs
    have h_nonpos : ((n : ℝ) + 1) * (1 - α) ≤ 0 := by
      simpa only [conformalQuantileIndex_def, Int.cast_zero] using Int.ceil_le.mp hle
    have h1α : 1 - α ≤ 0 := nonpos_of_mul_nonpos_right h_nonpos hn1
    have huniv : {t : EReal | 1 - α ≤ Statistics.weightedConformalCdf wCalib wTest s t} =
        Set.univ := by
      ext t
      exact ⟨fun _ ↦ Set.mem_univ t, fun _ ↦
        h1α.trans (Statistics.weightedConformalCdf_nonneg wCalib wTest s t)⟩
    rw [Statistics.weightedConformalQuantile_def, huniv, sInf_univ]
  · by_cases htop : (n : ℤ) < conformalQuantileIndex n α
    · split_ifs
      have hgt_mul : (n : ℝ) < ((n : ℝ) + 1) * (1 - α) := by
        simpa only [conformalQuantileIndex_def, Int.cast_natCast] using Int.lt_ceil.mp htop
      have hgt : ∑ i : Fin n, wCalib i < 1 - α := by
        rw [hsum_w, div_lt_iff₀ hn1, mul_comm (1 - α)]
        exact hgt_mul
      exact Statistics.weightedConformalQuantile_eq_top_of_gt hw hgt
    · split_ifs
      have h1 : 1 ≤ conformalQuantileIndex n α := by omega
      have h2 : conformalQuantileIndex n α ≤ n := by omega
      have hmul_pos : 0 < ((n : ℝ) + 1) * (1 - α) := by
        by_contra hnp
        push Not at hnp
        exact hle (by rw [conformalQuantileIndex_def, Int.ceil_le, Int.cast_zero]; exact hnp)
      have hlevel0 : 0 < 1 - α := pos_of_mul_pos_right hmul_pos hn1.le
      have hmul_le : ((n : ℝ) + 1) * (1 - α) ≤ n := by
        simpa only [conformalQuantileIndex_def, Int.cast_natCast] using Int.ceil_le.mp h2
      have hlevel_le : 1 - α ≤ ∑ i : Fin n, wCalib i := by
        rw [hsum_w, le_div_iff₀ hn1, mul_comm (1 - α)]
        exact hmul_le
      let k : Fin n := ⟨(conformalQuantileIndex n α - 1).toNat, by omega⟩
      change Statistics.weightedConformalQuantile wCalib wTest s (1 - α) =
        ((TauCeti.orderStatistic k s : ℝ) : EReal)
      rw [← Statistics.coe_weightedConformalQuantileReal hw wTest s hlevel0 hlevel_le,
        EReal.coe_eq_coe_iff]
      have h_iff : ∀ x : ℝ,
          Statistics.weightedConformalQuantileReal wCalib wTest s (1 - α) ≤ x ↔
            TauCeti.orderStatistic k s ≤ x := fun x ↦ by
        rw [Statistics.weightedConformalQuantileReal_le_iff hw wTest s hlevel0 hlevel_le,
          TauCeti.orderStatistic_le_iff]
        have hsum_filt : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s i ≤ x), wCalib i =
            (#{i : Fin n | s i ≤ x} : ℝ) / ((n : ℝ) + 1) := by
          simp only [wCalib, Statistics.conformalNormWeight_const_one, Finset.sum_const,
            nsmul_eq_mul, mul_one_div]
        rw [hsum_filt, le_div_iff₀ hn1, mul_comm,
          show ((#{i : Fin n | s i ≤ x} : ℕ) : ℝ) = (((#{i : Fin n | s i ≤ x} : ℕ) : ℤ) : ℝ) by
            norm_cast,
          ← Int.ceil_le, ← conformalQuantileIndex_def,
          conformalQuantileIndex_eq_toNat_add_one h1]
        exact ⟨fun h ↦ by dsimp only [k]; omega, fun h ↦ by dsimp only [k] at h; omega⟩
      exact le_antisymm ((h_iff _).mpr le_rfl) ((h_iff _).mp le_rfl)

/-- When $k_n(\alpha) \le 0$, the split conformal threshold equals $\bot$. -/
theorem splitConformalThreshold_eq_bot_of_le {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (h : conformalQuantileIndex n α ≤ 0) :
    splitConformalThreshold s α = ⊥ := by
  rw [splitConformalThreshold_def]
  split_ifs
  rfl

/-- When $\alpha \ge 1$, the split conformal threshold equals $\bot$. -/
theorem splitConformalThreshold_eq_bot_of_one_le {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (hα : 1 ≤ α) :
    splitConformalThreshold s α = ⊥ :=
  splitConformalThreshold_eq_bot_of_le s (conformalQuantileIndex_nonpos_of_one_le n hα)

/-- When $1 \le k_n(\alpha) \le n$, the split conformal threshold equals the $(k_n(\alpha) - 1)$-th
order statistic of $s$. -/
theorem splitConformalThreshold_eq_orderStatistic {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (h1 : 1 ≤ conformalQuantileIndex n α) (h2 : conformalQuantileIndex n α ≤ n) :
    splitConformalThreshold s α =
      ((TauCeti.orderStatistic
        ⟨(conformalQuantileIndex n α - 1).toNat, by omega⟩ s : ℝ) : EReal) := by
  rw [splitConformalThreshold_def]
  split_ifs
  · omega
  · omega
  · rfl

/-- When $n < k_n(\alpha)$, the split conformal threshold equals $\top$. -/
theorem splitConformalThreshold_eq_top_of_lt {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (h : (n : ℤ) < conformalQuantileIndex n α) :
    splitConformalThreshold s α = ⊤ := by
  rw [splitConformalThreshold_def]
  split_ifs
  · omega
  · rfl

/-- When $\alpha < (n + 1)^{-1}$, the split conformal threshold equals $\top$. -/
theorem splitConformalThreshold_eq_top_of_lt_inv {n : ℕ} (s : Fin n → ℝ) {α : ℝ}
    (hα : α < ((n : ℝ) + 1)⁻¹) :
    splitConformalThreshold s α = ⊤ :=
  splitConformalThreshold_eq_top_of_lt s (lt_conformalQuantileIndex_of_lt n hα)

/-- For any calibration score tuple $s : \mathrm{Fin}\,n \to \mathbb{R}$, the split conformal
threshold $\alpha \mapsto \hat{q}_n(s, \alpha)$ is antitone in $\alpha$. -/
theorem splitConformalThreshold_antitone {n : ℕ} (s : Fin n → ℝ) :
    Antitone (splitConformalThreshold s) :=
  fun _ _ hα ↦ Statistics.weightedConformalQuantile_mono_level _ _ _ (sub_le_sub_left hα 1)

/-- The split conformal threshold is invariant under coordinate permutations of the calibration
scores. -/
@[simp, grind =]
theorem splitConformalThreshold_comp_perm {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (α : ℝ) :
    splitConformalThreshold (s ∘ σ) α = splitConformalThreshold s α := by
  rw [splitConformalThreshold_def, splitConformalThreshold_def]
  split_ifs
  · rfl
  · rfl
  · rw [TauCeti.orderStatistic_comp_perm]

/-- For every $\alpha \in \mathbb{R}$, the split conformal threshold map
$s \mapsto \hat{q}_n(s, \alpha)$ is Borel measurable on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_splitConformalThreshold {n : ℕ} (α : ℝ) :
    Measurable (fun s : Fin n → ℝ ↦ splitConformalThreshold s α) := by
  simp_rw [splitConformalThreshold_def]
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact continuous_coe_real_ereal.measurable.comp (TauCeti.measurable_orderStatistic _)

/-- For $n \ge 1$ and $1 \le k_n(\alpha) \le n$, the split conformal threshold
$\hat{q}_n(s, \alpha)$ coincides with the measure quantile of the empirical probability measure of
$s$ at level $k_n(\alpha) / n$. -/
theorem splitConformalThreshold_eq_measureQuantile {n : ℕ} (hn : 0 < n) (s : Fin n → ℝ)
    {α : ℝ} (h1 : 1 ≤ conformalQuantileIndex n α) (h2 : conformalQuantileIndex n α ≤ n) :
    splitConformalThreshold s α =
      ((@TauCeti.Probability.empiricalMeasureOfFintype (α := ℝ) (κ := Fin n)
          _ _ (Fin.pos_iff_nonempty.mp hn) s : Measure ℝ).quantile
        ((conformalQuantileIndex n α : ℝ) / n) : ℝ) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let μ : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ)
  let k : Fin n := ⟨(conformalQuantileIndex n α - 1).toNat, by omega⟩
  rw [splitConformalThreshold_eq_orderStatistic s h1 h2]
  congr 1
  rw [MeasureTheory.Measure.quantile_def]
  have hset : {x : ℝ | (conformalQuantileIndex n α : ℝ) / n ≤ cdf μ x} =
      Set.Ici (TauCeti.orderStatistic k s) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, Measure.real,
      TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic,
      Fintype.card_fin]
    have hsum : (∑ i : Fin n, (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (s i)) =
        ((#{i : Fin n | s i ≤ x} : ℕ) : ℝ≥0∞) := by
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Iic, Finset.sum_boole]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_mul_eq_div,
      div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)]
    have hk_eq : (conformalQuantileIndex n α : ℝ) = (((k : ℕ) + 1 : ℕ) : ℝ) := by
      simpa [k] using conformalQuantileIndex_cast_real h1
    rw [hk_eq, Nat.cast_le, Nat.add_one_le_iff, ← TauCeti.orderStatistic_le_iff k s x]
  rw [hset, csInf_Ici]

/-- Bridge to `Statistics.weightedConformalQuantile`: for $\alpha \in [0, 1)$, the order-statistic
split conformal threshold $\hat{q}_n(s, \alpha)$ coincides with the $(1 - \alpha)$-quantile of the
uniformly weighted empirical score measure
$\frac{1}{n + 1} \sum_{i=0}^{n-1} \delta_{s_i} + \frac{1}{n + 1} \delta_{+\infty}$. -/
theorem splitConformalThreshold_eq_weightedConformalQuantile {n : ℕ} (s : Fin n → ℝ)
    {α : ℝ} (_hα : α ∈ Set.Icc (0 : ℝ) 1) (_hα1 : α < 1) :
    splitConformalThreshold s α =
      Statistics.weightedConformalQuantile
        (Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
        (Statistics.conformalTestWeight fun _ : Fin n ↦ 1) s (1 - α) :=
  rfl

end ConformalThreshold

section ConformalPredictionSets

/-- The split conformal prediction set at test feature $x \in \alpha$ and miscoverage level
$u \in \mathbb{R}$ given nonconformity score $\mathrm{score} : \alpha \times \beta \to \mathbb{R}$
and calibration sample $\mathrm{cal} : \mathrm{Fin}\,n \to \alpha \times \beta$, factored through
`Statistics.conformalPredictionSet`. -/
@[expose] noncomputable def splitConformalPredSet {α β : Type*} {n : ℕ} (score : α → β → ℝ)
    (cal : Fin n → α × β) (u : ℝ) (x : α) : Set β :=
  Statistics.conformalPredictionSet Set.univ score
    (splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u) x

/-- Definitional expansion of `ProbabilityTheory.splitConformalPredSet`. -/
theorem splitConformalPredSet_def {α β : Type*} {n : ℕ} (score : α → β → ℝ)
    (cal : Fin n → α × β) (u : ℝ) (x : α) :
    splitConformalPredSet score cal u x =
      {y : β |
        (score x y : EReal) ≤ splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u} := by
  ext y
  simp [splitConformalPredSet]

/-- Membership characterization for `ProbabilityTheory.splitConformalPredSet`. -/
@[simp, grind =]
theorem mem_splitConformalPredSet_iff {α β : Type*} {n : ℕ} (score : α → β → ℝ)
    (cal : Fin n → α × β) (u : ℝ) (x : α) (y : β) :
    y ∈ splitConformalPredSet score cal u x ↔
      (score x y : EReal) ≤ splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u := by
  simp [splitConformalPredSet]

/-- Bridge to `Statistics.conformalPredictionSet`: for $u \in [0, 1)$, the split conformal
prediction set coincides with `Statistics.conformalPredictionSet Set.univ` evaluated at the
uniformly weighted empirical score quantile. -/
theorem splitConformalPredSet_eq_conformalPredictionSet {α β : Type*} {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
    (_hu1 : u < 1) (x : α) :
    splitConformalPredSet score cal u x =
      Statistics.conformalPredictionSet Set.univ score
        (Statistics.weightedConformalQuantile
          (Statistics.conformalNormWeight fun _ : Fin n ↦ 1)
          (Statistics.conformalTestWeight fun _ : Fin n ↦ 1)
          (fun i ↦ score (cal i).1 (cal i).2) (1 - u)) x :=
  rfl

/-- The split conformal prediction set packaged as a `Finset β` when the label space $\beta$ is
finite. -/
@[expose] noncomputable def splitConformalFinset {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) : Finset β := by
  classical
  exact Finset.univ.filter fun y ↦ y ∈ splitConformalPredSet score cal u x

/-- Definitional expansion of `ProbabilityTheory.splitConformalFinset`. -/
theorem splitConformalFinset_def {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) :
    splitConformalFinset score cal u x = by
      classical
      exact Finset.univ.filter fun y ↦ y ∈ splitConformalPredSet score cal u x := rfl

/-- Membership characterization for `ProbabilityTheory.splitConformalFinset`. -/
@[simp, grind =]
theorem mem_splitConformalFinset_iff {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) (y : β) :
    y ∈ splitConformalFinset score cal u x ↔
      (score x y : EReal) ≤ splitConformalThreshold (fun i ↦ score (cal i).1 (cal i).2) u := by
  classical
  simp [splitConformalFinset]

/-- Coercing `ProbabilityTheory.splitConformalFinset` to `Set β` recovers
`ProbabilityTheory.splitConformalPredSet`. -/
@[simp, grind =]
theorem coe_splitConformalFinset {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (u : ℝ) (x : α) :
    (splitConformalFinset score cal u x : Set β) = splitConformalPredSet score cal u x := by
  ext y
  simp

/-- Split conformal prediction sets are antitone in the miscoverage level $u$. -/
theorem splitConformalPredSet_antitone {α β : Type*} {n : ℕ} (score : α → β → ℝ)
    (cal : Fin n → α × β) (x : α) :
    Antitone (fun u ↦ splitConformalPredSet score cal u x) := by
  intro u₁ u₂ hu y hy
  exact ⟨hy.1, hy.2.trans (splitConformalThreshold_antitone _ hu)⟩

/-- Whenever $u_1 \le u_2$, the finite split conformal prediction set at level $u_2$ is a subset
of the finite split conformal prediction set at level $u_1$. -/
theorem splitConformalFinset_subset_of_le {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    splitConformalFinset score cal u₂ x ⊆ splitConformalFinset score cal u₁ x := by
  intro y hy
  rw [mem_splitConformalFinset_iff] at hy ⊢
  exact hy.trans (splitConformalThreshold_antitone _ hu)

/-- Finite split conformal prediction sets are antitone in the miscoverage level $u$. -/
theorem splitConformalFinset_antitone {α β : Type*} [Fintype β] {n : ℕ}
    (score : α → β → ℝ) (cal : Fin n → α × β) (x : α) :
    Antitone (fun u ↦ splitConformalFinset score cal u x) :=
  fun _ _ hu ↦ splitConformalFinset_subset_of_le score cal x hu

end ConformalPredictionSets

section RankInflationAndSymmetrization

private lemma card_filter_castSucc_lt_last {n : ℕ} (z : Fin (n + 1) → ℝ) :
    #{i : Fin n | z i.castSucc < z (Fin.last n)} =
      #{i : Fin (n + 1) | z i < z (Fin.last n)} := by
  refine Finset.card_bij (fun i _ ↦ i.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i ≠ Fin.last n := fun h ↦ by subst h; exact lt_irrefl _ hi
    have hilt : (i : ℕ) < n :=
      (Fin.lt_def.mp (Fin.lt_last_iff_ne_last.mpr hne)).trans_eq (Fin.val_last n)
    refine ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa [Fin.castSucc_mk] using hi

/-- Deterministic rank-inflation lemma: for $1 \le k_n(u) \le n$ and any real $(n + 1)$-tuple
$z : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$, the final coordinate $z_n$ is at most the calibration
split conformal threshold $\hat{q}_n((z_0, \dots, z_{n-1}), u)$ if and only if $z_n$ is at most the
$(k_n(u) - 1)$-th order statistic of the full $(n + 1)$-tuple $z$. -/
theorem le_splitConformalThreshold_iff_le_augmented {n : ℕ} (z : Fin (n + 1) → ℝ) {u : ℝ}
    (h1 : 1 ≤ conformalQuantileIndex n u) (h2 : conformalQuantileIndex n u ≤ n) :
    (z (Fin.last n) : EReal) ≤ splitConformalThreshold (fun i : Fin n ↦ z i.castSucc) u ↔
      z (Fin.last n) ≤
        TauCeti.orderStatistic ⟨(conformalQuantileIndex n u - 1).toNat, by omega⟩ z := by
  rw [splitConformalThreshold_eq_orderStatistic _ h1 h2, EReal.coe_le_coe_iff,
    ← not_lt, ← not_lt (a := TauCeti.orderStatistic _ z),
    TauCeti.orderStatistic_lt_iff, TauCeti.orderStatistic_lt_iff]
  dsimp only
  rw [card_filter_castSucc_lt_last]

end RankInflationAndSymmetrization

section FiniteSampleCoverage

private lemma swappedJointScoreLaw_eq_of_isExchangeable {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {n : ℕ}
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z) (hZ_exch : IsExchangeable Z μ)
    (i : Fin n) :
    Statistics.swappedJointScoreLaw μ (fun j ω ↦ score (Z ω j).1 (Z ω j).2) i =
      Statistics.jointScoreLaw μ (fun j ω ↦ score (Z ω j).1 (Z ω j).2) := by
  let φ : (Fin (n + 1) → α × β) → (Fin (n + 1) → ℝ) := fun z j ↦ score (z j).1 (z j).2
  have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦ hscore.comp (measurable_pi_apply j)
  rw [Statistics.swappedJointScoreLaw_def, Statistics.jointScoreLaw_def]
  change Measure.map (φ ∘ fun ω j ↦ Z ω (Equiv.swap i.castSucc (Fin.last n) j)) μ =
    Measure.map (φ ∘ Z) μ
  rw [← Measure.map_map hφ (measurable_comp_perm hZ_meas _), hZ_exch _, Measure.map_map hφ hZ_meas]

/-- Finite-sample split conformal coverage lower bound under exchangeability on an arbitrary
probability space $(\Omega, \mu)$. -/
theorem splitConformalPredSet_measureReal_coverage_of_exchangeable {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : IsExchangeable Z μ) :
    1 - u ≤ μ.real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · have htop : (n : ℤ) < conformalQuantileIndex n (0 : ℝ) :=
      lt_conformalQuantileIndex_of_lt n (by positivity)
    have huniv : {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) 0
          (Z ω (Fin.last n)).1} = Set.univ := by
      ext ω
      simp [mem_splitConformalPredSet_iff, splitConformalThreshold_eq_top_of_lt _ htop]
    rw [huniv, probReal_univ]
    norm_num
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · simp [measureReal_nonneg]
    · let S : Fin (n + 1) → Ω → ℝ := fun j ω ↦ score (Z ω j).1 (Z ω j).2
      have hS : ∀ j, Measurable (S j) :=
        fun j ↦ hscore.comp ((measurable_pi_apply j).comp hZ_meas)
      have hexch : ∀ i : Fin n, Statistics.swappedJointScoreLaw μ S i =
          Statistics.jointScoreLaw μ S :=
        swappedJointScoreLaw_eq_of_isExchangeable hscore hZ_meas hZ_exch
      simpa [S, splitConformalPredSet_def, splitConformalThreshold] using
        Statistics.split_conformal_coverage_ge μ ⟨hu0, hu1⟩ hS hexch

/-- **Finite-Sample Split Conformal Coverage**: for $n \ge 1$, $\alpha \in [0, 1]$, a measurable
nonconformity score $\mathrm{score} : \alpha \times \beta \to \mathbb{R}$, and an exchangeable
measurable sample $Z : \Omega \to \mathrm{Fin}\,(n + 1) \to \alpha \times \beta$ on a probability
space $(\Omega, \mathbb{P})$, the split conformal prediction set achieves marginal coverage
$\mathbb{P}(Y_n \in \mathcal{T}_{\mathrm{score}}(\mathcal{Z}, \alpha; X_n)) \ge 1 - \alpha$. -/
theorem splitConformalPredSet_coverage_of_exchangeable {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : IsExchangeable Z (ℙ : Measure Ω)) :
    1 - u ≤ (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} :=
  splitConformalPredSet_measureReal_coverage_of_exchangeable hn hu hscore hZ_meas hZ_exch

/-- **Finite-Sample Split Conformal Coverage under i.i.d. Sampling**: if the coordinates
$Z_0, \dots, Z_n$ of a measurable sample
$Z : \Omega \to \mathrm{Fin}\,(n + 1) \to \alpha \times \beta$ are mutually independent and
identically distributed on $(\Omega, \mathbb{P})$, then the split conformal prediction set achieves
marginal coverage at least $1 - \alpha$. -/
theorem splitConformalPredSet_coverage_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) (ℙ : Measure Ω))
    (hZ_ident : ∀ i j : Fin (n + 1),
      IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) (ℙ : Measure Ω) (ℙ : Measure Ω)) :
    1 - u ≤ (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} :=
  splitConformalPredSet_coverage_of_exchangeable hn hu hscore hZ_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep hZ_ident)

/-- Finite-sample no-ties split conformal upper coverage bound under exchangeability on an
arbitrary probability space $(\Omega, \mu)$. -/
theorem splitConformalPredSet_measureReal_coverage_le_of_exchangeable {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu_low : 1 / ((n : ℝ) + 1) ≤ u) (hu_high : u ≤ 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : IsExchangeable Z μ)
    (hZ_inj : ∀ᵐ ω ∂μ, Function.Injective (fun i : Fin (n + 1) ↦ score (Z ω i).1 (Z ω i).2)) :
    μ.real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} ≤
      1 - u + 1 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt hn
  rcases eq_or_lt_of_le hu_high with rfl | hu1
  · have hle : conformalQuantileIndex n (1 : ℝ) ≤ 0 :=
      conformalQuantileIndex_nonpos_of_one_le n le_rfl
    have hempty : {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) 1
          (Z ω (Fin.last n)).1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_splitConformalPredSet_iff,
        splitConformalThreshold_eq_bot_of_le _ hle, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (EReal.bot_lt_coe _)
    rw [hempty, measureReal_empty]
    positivity
  · have hmul_le : ((n : ℝ) + 1) * (1 - u) ≤ (n : ℝ) := by
      have h1 : 1 ≤ ((n : ℝ) + 1) * u := by
        calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp [hn_pos.ne']
          _ ≤ ((n : ℝ) + 1) * u := mul_le_mul_of_nonneg_left hu_low hn_pos.le
      linarith
    have hL : ⌈((n : ℝ) + 1) * (1 - u)⌉₊ ≤ n := Nat.ceil_le.mpr hmul_le
    let e : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases (Fin.last n) Fin.castSucc
        invFun := Fin.lastCases 0 Fin.succ
        left_inv := Fin.cases (by simp) (fun i ↦ by simp)
        right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
    let R : Fin (n + 1) → Ω → ℝ := fun k ω ↦ score (Z ω (e k)).1 (Z ω (e k)).2
    have hR_meas : ∀ k, Measurable (R k) :=
      fun k ↦ hscore.comp ((measurable_pi_apply (e k)).comp hZ_meas)
    have hR_exch : TauCeti.Probability.ExchangeableFamily μ R := by
      let S' : Ω → Fin (n + 1) → ℝ := fun ω k ↦ R k ω
      have hS'_meas : Measurable S' := measurable_pi_iff.mpr hR_meas
      have hS'_exch : IsExchangeable S' μ := by
        let φ : (Fin (n + 1) → α × β) → (Fin (n + 1) → ℝ) := fun z j ↦ score (z j).1 (z j).2
        have hφ : Measurable φ := measurable_pi_iff.mpr fun j ↦ hscore.comp (measurable_pi_apply j)
        intro σ
        have h_l : (fun ω j ↦ S' ω (σ j)) = φ ∘ fun ω j ↦ Z ω ((e * σ) j) := rfl
        have h_r : S' = φ ∘ fun ω j ↦ Z ω (e j) := rfl
        rw [h_l, h_r, ← Measure.map_map hφ (measurable_comp_perm hZ_meas _), hZ_exch (e * σ),
          ← hZ_exch e, Measure.map_map hφ (measurable_comp_perm hZ_meas _)]
      exact hS'_exch.exchangeableFamily hS'_meas.aemeasurable
    have hR_inj : ∀ᵐ ω ∂μ, Function.Injective (fun k : Fin (n + 1) ↦ R k ω) := by
      filter_upwards [hZ_inj] with ω hω k₁ k₂ hk
      exact e.injective (hω hk)
    have h1 : 1 ≤ conformalQuantileIndex n u := by
      have h0 : (0 : ℤ) < conformalQuantileIndex n u := by
        rw [conformalQuantileIndex_def]
        exact Int.lt_ceil.mpr (by simpa only [Int.cast_zero] using mul_pos hn_pos (sub_pos.mpr hu1))
      omega
    have h2 : conformalQuantileIndex n u ≤ n :=
      conformalQuantileIndex_le_of_inv_le n (by simpa only [one_div] using hu_low)
    have hα0 : 0 < conformalLevel n u := conformalLevel_pos hn hu1
    have hα1 : conformalLevel n u ≤ 1 := conformalLevel_le_one hu1 hL
    have hev : {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} =
        {ω | R 0 ω ≤ empiricalQuantile (conformalLevel n u) (fun i : Fin n ↦ R i.succ ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_splitConformalPredSet_iff]
      rw [splitConformalThreshold_eq_orderStatistic _ h1 h2, EReal.coe_le_coe_iff,
        empiricalQuantile_eq_orderStatistic hn hα0 hα1]
      have hR0 : R 0 ω = score (Z ω (Fin.last n)).1 (Z ω (Fin.last n)).2 := by simp [R, e]
      have hRi : (fun i : Fin n ↦ R i.succ ω) =
          (fun i : Fin n ↦ score (Z ω i.castSucc).1 (Z ω i.castSucc).2) := by
        ext i
        simp [R, e]
      have hceil_eq : (⌈(n : ℝ) * conformalLevel n u⌉₊ : ℤ) = conformalQuantileIndex n u := by
        rw [mul_conformalLevel hn u, conformalQuantileIndex_def]
        exact Int.natCast_ceil_eq_ceil (mul_nonneg hn_pos.le (sub_nonneg.mpr hu1.le))
      have hidx : (⟨(conformalQuantileIndex n u - 1).toNat, by omega⟩ : Fin n) =
          ⟨⌈(n : ℝ) * conformalLevel n u⌉₊ - 1, by
            have hp0 : 0 < ⌈(n : ℝ) * conformalLevel n u⌉₊ :=
              Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hα0)
            have hpl : ⌈(n : ℝ) * conformalLevel n u⌉₊ ≤ n :=
              Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) hα1)
            omega⟩ := by
        ext
        dsimp only
        omega
      rw [hR0, hRi, hidx]
    rw [hev]
    exact measureReal_le_empiricalQuantile_le_of_ae_injective μ hu1 hL hR_exch hR_meas hR_inj

/-- **No-Ties Upper Coverage Bound**: under exchangeability on $(\Omega, \mathbb{P})$, if
$(n + 1)^{-1} \le u \le 1$ and the scores $\mathrm{score}(Z_0), \dots, \mathrm{score}(Z_n)$ are
almost surely pairwise distinct, then the split conformal prediction set has coverage at most
$1 - u + (n + 1)^{-1}$. -/
theorem splitConformalPredSet_coverage_le_of_exchangeable {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu_low : 1 / ((n : ℝ) + 1) ≤ u) (hu_high : u ≤ 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_exch : IsExchangeable Z (ℙ : Measure Ω))
    (hZ_inj : ∀ᵐ ω ∂(ℙ : Measure Ω),
      Function.Injective (fun i : Fin (n + 1) ↦ score (Z ω i).1 (Z ω i).2)) :
    (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} ≤
      1 - u + 1 / ((n : ℝ) + 1) :=
  splitConformalPredSet_measureReal_coverage_le_of_exchangeable hn hu_low hu_high hscore hZ_meas
    hZ_exch hZ_inj

/-- **No-Ties Upper Coverage Bound under i.i.d. Sampling**: if the coordinates $Z_0, \dots, Z_n$
of a measurable sample $Z : \Omega \to \mathrm{Fin}\,(n + 1) \to \alpha \times \beta$ are mutually
independent and identically distributed on $(\Omega, \mathbb{P})$, $(n + 1)^{-1} \le u \le 1$, and
the scores $\mathrm{score}(Z_0), \dots, \mathrm{score}(Z_n)$ are almost surely pairwise distinct,
then the split conformal prediction set has coverage at most $1 - u + (n + 1)^{-1}$. -/
theorem splitConformalPredSet_coverage_le_of_iid {Ω α β : Type*}
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    [MeasurableSpace α] [MeasurableSpace β] {n : ℕ} (hn : 0 < n)
    {u : ℝ} (hu_low : 1 / ((n : ℝ) + 1) ≤ u) (hu_high : u ≤ 1)
    {score : α → β → ℝ} (hscore : Measurable (Function.uncurry score))
    {Z : Ω → Fin (n + 1) → α × β} (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) (ℙ : Measure Ω))
    (hZ_ident : ∀ i j : Fin (n + 1),
      IdentDistrib (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) (ℙ : Measure Ω) (ℙ : Measure Ω))
    (hZ_inj : ∀ᵐ ω ∂(ℙ : Measure Ω),
      Function.Injective (fun i : Fin (n + 1) ↦ score (Z ω i).1 (Z ω i).2)) :
    (ℙ : Measure Ω).real
      {ω | (Z ω (Fin.last n)).2 ∈
        splitConformalPredSet score (fun i : Fin n ↦ Z ω i.castSucc) u (Z ω (Fin.last n)).1} ≤
      1 - u + 1 / ((n : ℝ) + 1) :=
  splitConformalPredSet_coverage_le_of_exchangeable hn hu_low hu_high hscore hZ_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib hZ_indep hZ_ident) hZ_inj

end FiniteSampleCoverage

section ConformalWitnesses

private lemma conformalQuantileIndex_two_one_third :
    conformalQuantileIndex 2 (1 / 3 : ℝ) = 2 := by
  rw [conformalQuantileIndex_def]
  have hval : (((2 : ℕ) : ℝ) + 1) * (1 - (1 / 3 : ℝ)) = ((2 : ℤ) : ℝ) := by norm_num
  rw [hval, Int.ceil_intCast]

private lemma splitConformalThreshold_fin2_one_third (f : Fin 2 → ℝ) :
    splitConformalThreshold f (1 / 3 : ℝ) = (max (f 0) (f 1) : ℝ) := by
  have h1 : 1 ≤ conformalQuantileIndex 2 (1 / 3 : ℝ) := by
    rw [conformalQuantileIndex_two_one_third]
    omega
  have h2 : conformalQuantileIndex 2 (1 / 3 : ℝ) ≤ (2 : ℕ) := by
    rw [conformalQuantileIndex_two_one_third]
    omega
  rw [splitConformalThreshold_eq_orderStatistic f h1 h2]
  congr 1
  have h_idx : (⟨(conformalQuantileIndex 2 (1 / 3 : ℝ) - 1).toNat, by omega⟩ : Fin 2) =
      Fin.last 1 := by
    ext
    change (conformalQuantileIndex 2 (1 / 3 : ℝ) - 1).toNat = 1
    rw [conformalQuantileIndex_two_one_third]
    rfl
  rw [h_idx, TauCeti.orderStatistic_last]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  match i with
  | 0 => exact le_max_left _ _
  | 1 => exact le_max_right _ _

/-- Concrete finite-sample exact-coverage witness: for $n = 2$ and $\alpha = 1 / 3$ under the
uniform probability law on the $6$-element permutation group $\mathrm{Perm}(\mathrm{Fin}\,3)$ with
distinct scores $\{1, 2, 3\}$, the sample space is nontrivial, the sample is exchangeable with
injective scores, and the split conformal prediction event has exact probability
$2 / 3 = 1 - \alpha$. -/
private theorem exists_splitConformal_exact_coverage_witness :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : Nontrivial Ω)
      (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (score : ℝ → ℝ → ℝ) (Z : Ω → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry score) ∧
      Measurable Z ∧
      IsExchangeable Z (ℙ : Measure Ω) ∧
      (∀ ω, Function.Injective (fun i : Fin 3 ↦ score (Z ω i).1 (Z ω i).2)) ∧
      (ℙ : Measure Ω).real
        {ω | (Z ω (Fin.last 2)).2 ∈
          splitConformalPredSet score (fun i : Fin 2 ↦ Z ω i.castSucc) (1 / 3 : ℝ)
            (Z ω (Fin.last 2)).1} = (2 / 3 : ℝ) := by
  -- Step 1: Equip `Equiv.Perm (Fin 3)` with the discrete uniform probability measure.
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let ms : MeasureSpace (Equiv.Perm (Fin 3)) := ⟨ProbabilityTheory.uniformOn Set.univ⟩
  have h_nontriv : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  have h_prob : IsProbabilityMeasure (ℙ : Measure (Equiv.Perm (Fin 3))) := by
    refine ⟨?_⟩
    change ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))) Set.univ = 1
    rw [ProbabilityTheory.uniformOn_univ, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have h6 : Nat.factorial 3 = 6 := rfl
    rw [h6]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let score : ℝ → ℝ → ℝ := fun _ y ↦ y
  let Z : Equiv.Perm (Fin 3) → Fin 3 → ℝ × ℝ := fun σ i ↦ (0, ((σ i : ℕ) : ℝ) + 1)
  have hscore : Measurable (Function.uncurry score) := measurable_snd
  have hZ_meas : Measurable Z := fun _ _ ↦ trivial
  -- Step 2: Verify exchangeability via right-multiplication invariance of `Measure.count`.
  have h_count_eq : ∀ (π : Equiv.Perm (Fin 3)) (A : Set (Equiv.Perm (Fin 3))),
      Measure.count ((fun σ : Equiv.Perm (Fin 3) ↦ σ * π) ⁻¹' A) = Measure.count A := by
    intro π A
    classical
    obtain ⟨s, hs⟩ := (Set.toFinite A).exists_finset_coe
    rw [← hs, Measure.count_apply_finset]
    have h_pre_eq : (fun σ : Equiv.Perm (Fin 3) ↦ σ * π) ⁻¹' (s : Set (Equiv.Perm (Fin 3))) =
        ((s.image (fun σ ↦ σ * π⁻¹) :
          Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
      ext σ
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_coe, Finset.mem_image]
      exact ⟨fun h ↦ ⟨σ * π, h, by simp⟩, fun ⟨x, hx, hxeq⟩ ↦ by subst hxeq; simpa using hx⟩
    rw [h_pre_eq, Measure.count_apply_finset,
      Finset.card_image_of_injective s (fun _ _ h ↦ mul_right_cancel h)]
  have hZ_exch : IsExchangeable Z (ℙ : Measure (Equiv.Perm (Fin 3))) := by
    intro π
    ext E hE
    have hZ_perm : Measurable (fun (σ : Equiv.Perm (Fin 3)) i ↦ Z σ (π i)) := fun _ _ ↦ trivial
    rw [Measure.map_apply hZ_perm hE, Measure.map_apply hZ_meas hE]
    change ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))
        {σ | (fun i ↦ Z σ (π i)) ∈ E} =
      ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3))) {σ | Z σ ∈ E}
    rw [ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ]
    have hpre : {σ : Equiv.Perm (Fin 3) | (fun i ↦ Z σ (π i)) ∈ E} =
        (fun σ : Equiv.Perm (Fin 3) ↦ σ * π) ⁻¹' {σ : Equiv.Perm (Fin 3) | Z σ ∈ E} := by
      ext σ
      rfl
    rw [hpre, h_count_eq π]
  have hZ_inj : ∀ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i : Fin 3 ↦ score (Z σ i).1 (Z σ i).2) := by
    intro σ i j hij
    have hij' : ((σ i : ℕ) : ℝ) = ((σ j : ℕ) : ℝ) := by simpa [score, Z] using hij
    exact σ.injective (Fin.ext (Nat.cast_injective hij'))
  -- Step 3: Count the 4 of 6 permutations attaining coverage at level `1 / 3`.
  have h_cov : (ℙ : Measure (Equiv.Perm (Fin 3))).real
      {σ | (Z σ (Fin.last 2)).2 ∈
        splitConformalPredSet score (fun i : Fin 2 ↦ Z σ i.castSucc) (1 / 3 : ℝ)
          (Z σ (Fin.last 2)).1} = (2 / 3 : ℝ) := by
    let p : Equiv.Perm (Fin 3) → Prop := fun σ ↦ (σ 2 : ℕ) ≤ max (σ 0 : ℕ) (σ 1 : ℕ)
    let S_fin : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter p
    have h_ev : {σ : Equiv.Perm (Fin 3) | (Z σ (Fin.last 2)).2 ∈
        splitConformalPredSet score (fun i : Fin 2 ↦ Z σ i.castSucc) (1 / 3 : ℝ)
          (Z σ (Fin.last 2)).1} = (S_fin : Set (Equiv.Perm (Fin 3))) := by
      ext σ
      simp only [Set.mem_ofPred_eq, mem_splitConformalPredSet_iff,
        splitConformalThreshold_fin2_one_third, EReal.coe_le_coe_iff, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, S_fin, p]
      simp only [score, Z, Fin.last, Fin.castSucc_zero, Fin.castSucc_one]
      have h2_eq : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [h2_eq, max_add_add_right, add_le_add_iff_right]
      exact_mod_cast (Iff.rfl : (σ 2 : ℕ) ≤ max (σ 0 : ℕ) (σ 1 : ℕ) ↔ _)
    rw [h_ev, Measure.real]
    change (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin 3)))
      (S_fin : Set (Equiv.Perm (Fin 3)))).toReal = (2 / 3 : ℝ)
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset, Fintype.card_perm,
      Fintype.card_fin]
    have h_card : S_fin.card = 4 := by decide
    rw [h_card]
    norm_num
  exact ⟨Equiv.Perm (Fin 3), ms, h_nontriv, h_prob, score, Z,
    hscore, hZ_meas, hZ_exch, hZ_inj, h_cov⟩

/-- Concrete non-exchangeable counterexample: on the nontrivial product space
$\mathrm{Fin}\,3 \to \mathbb{R}$ equipped with the deterministic product measure
$\delta_0 \otimes \delta_0 \otimes \delta_1$, the sample is measurable and non-exchangeable, and
the split conformal prediction set at level $\alpha = 1 / 3$ has coverage probability $0$. -/
theorem exists_not_exchangeable_conformal_coverage_violation :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : Nontrivial Ω)
      (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (score : ℝ → ℝ → ℝ) (Z : Ω → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry score) ∧
      Measurable Z ∧
      ¬ IsExchangeable Z (ℙ : Measure Ω) ∧
      (ℙ : Measure Ω).real
        {ω | (Z ω (Fin.last 2)).2 ∈
          splitConformalPredSet score (fun i : Fin 2 ↦ Z ω i.castSucc) (1 / 3 : ℝ)
            (Z ω (Fin.last 2)).1} = 0 := by
  -- Step 1: Construct the Dirac product measure concentrated at `(0, 0, 1)`.
  let c : Fin 3 → ℝ := fun i ↦ if i = Fin.last 2 then 1 else 0
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun i : Fin 3 ↦ Measure.dirac (c i)
  let ms : MeasureSpace (Fin 3 → ℝ) := ⟨μ⟩
  have h_prob : IsProbabilityMeasure (ℙ : Measure (Fin 3 → ℝ)) := by
    change IsProbabilityMeasure μ
    infer_instance
  let score : ℝ → ℝ → ℝ := fun _ y ↦ y
  let Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ := fun ω i ↦ (0, ω i)
  have hscore : Measurable (Function.uncurry score) := measurable_snd
  have hZ_meas : Measurable Z :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have h_singleton : μ {c} = 1 := by
    have h_pi : ({c} : Set (Fin 3 → ℝ)) = Set.univ.pi fun i : Fin 3 ↦ {c i} := by
      ext ω
      simp [funext_iff]
    rw [h_pi, Measure.pi_pi]
    simp
  have h_compl_null : μ {c}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton c)).mpr h_singleton
  -- Step 2: Show coverage misses `c`, yielding probability `0` and refuting exchangeability.
  have h_sub : {ω : Fin 3 → ℝ | (Z ω (Fin.last 2)).2 ∈
      splitConformalPredSet score (fun i : Fin 2 ↦ Z ω i.castSucc) (1 / 3 : ℝ)
        (Z ω (Fin.last 2)).1} ⊆ {c}ᶜ := by
    intro ω hω hc_eq
    rw [Set.mem_singleton_iff] at hc_eq
    subst hc_eq
    simp only [Set.mem_ofPred_eq, mem_splitConformalPredSet_iff,
      splitConformalThreshold_fin2_one_third, EReal.coe_le_coe_iff] at hω
    have h_lhs : score (Z c (Fin.last 2)).1 (Z c (Fin.last 2)).2 = 1 := by simp [score, Z, c]
    have h_rhs : max (score (Z c (0 : Fin 2).castSucc).1 (Z c (0 : Fin 2).castSucc).2)
        (score (Z c (1 : Fin 2).castSucc).1 (Z c (1 : Fin 2).castSucc).2) = 0 := by
      simp [score, Z, c]
    linarith
  have h_cov : (ℙ : Measure (Fin 3 → ℝ)).real
      {ω | (Z ω (Fin.last 2)).2 ∈
        splitConformalPredSet score (fun i : Fin 2 ↦ Z ω i.castSucc) (1 / 3 : ℝ)
          (Z ω (Fin.last 2)).1} = 0 := by
    change μ.real _ = 0
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null h_sub h_compl_null
  have h_not_exch : ¬ IsExchangeable Z (ℙ : Measure (Fin 3 → ℝ)) := by
    intro hExch
    have h_ge := splitConformalPredSet_coverage_of_exchangeable (n := 2) (by norm_num)
      (u := 1 / 3) (by norm_num) hscore hZ_meas hExch
    rw [h_cov] at h_ge
    norm_num at h_ge
  exact ⟨Fin 3 → ℝ, ms, inferInstance, h_prob, score, Z, hscore, hZ_meas, h_not_exch, h_cov⟩

end ConformalWitnesses

end ProbabilityTheory

end
