module

public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import PaperLib.Probability.GeneratingFunction.HarperDarroch
public import TauCeti.Probability.Quantile.Discrete

import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Discrete Medians, Threshold Rates, and Modal Jumps for Poisson Distributions of Order $k$

This module develops the discrete lower median (`ProbabilityTheory.poissonOrderMedian`), cumulative
rate monotonicity, unique median threshold rates (`ProbabilityTheory.poissonOrderMedianRate`),
unit-step median progression, and modal jump phenomena (`ProbabilityTheory.IsDiscreteMode`) for
Philippou–Georghiou–Philippou Poisson distributions of order $k$
(`ProbabilityTheory.poissonOrderMeasure`).

As the rate $r \in [0, \infty)$ increases for any fixed order $k \ge 1$, the cumulative
probabilities $r \mapsto \mathbb{P}(Y_{k, r} \le \nu)$ decrease continuously and strictly from $1$
to $0$, producing strictly increasing positive threshold rates
$0 < \lambda_{k, 0} < \lambda_{k, 1} < \dots \to \infty$ across which the discrete lower median
always advances in unit steps of size $1$. In contrast, while the global mode of the standard
Poisson law ($k = 1$) advances by $1$ across positive integer rates, at order $k = 2$ the integer
$1$ is never a global mode for any $r \ge 0$ and the global mode jumps directly by $2$ from $\{0\}$
to $\{2\}$ across $r = \sqrt{3} - 1$.

## Main declarations

- `ProbabilityTheory.poissonOrderMedian`, `ProbabilityTheory.poissonOrderMedian_def`,
  `ProbabilityTheory.quantile_map_natCast_poissonOrderMeasure_one_half`,
  `ProbabilityTheory.isLeast_poissonOrderMedian`, `ProbabilityTheory.poissonOrderMedian_eq_iff`,
  `ProbabilityTheory.poissonOrderMedian_le_iff`, `ProbabilityTheory.lt_poissonOrderMedian_iff`,
  `ProbabilityTheory.poissonOrderMedian_zero_left`,
  `ProbabilityTheory.poissonOrderMedian_zero_right`,
  `ProbabilityTheory.poissonOrderMedian_eq_zero_iff`: discrete lower median of
  `poissonOrderMeasure k r`, exact agreement with the real lower quantile at $1 / 2$, cumulative
  crossing characterizations, boundary evaluations, and the zero-median threshold
  $r \le (\log 2) / k$.
- `ProbabilityTheory.finite_setOf_isDiscreteMode`: finiteness of the global mode set of any
  probability measure on `ℕ` (complementing `ProbabilityTheory.IsDiscreteMode` and
  `ProbabilityTheory.exists_isDiscreteMode` re-exported from
  `PaperLib.Probability.GeneratingFunction.HarperDarroch`).
- `ProbabilityTheory.continuous_poissonOrderMeasure_real_Iic`,
  `ProbabilityTheory.strictAnti_poissonOrderMeasure_real_Iic`,
  `ProbabilityTheory.tendsto_poissonOrderMeasure_real_Iic_atTop`,
  `ProbabilityTheory.existsUnique_poissonOrderMeasure_real_Iic_eq_one_half`: continuity, strict
  decrease, vanishing limit at infinity, and unique $1 / 2$-crossing rate of
  $r \mapsto (\mathrm{Po}_k(r)).\mathrm{real}(\mathrm{Iic}\,\nu)$ for $1 \le k$.
- `ProbabilityTheory.poissonOrderMedianRate`, `ProbabilityTheory.poissonOrderMedianRate_def`,
  `ProbabilityTheory.poissonOrderMedianRate_zero_left`,
  `ProbabilityTheory.poissonOrderMeasure_real_Iic_poissonOrderMedianRate`,
  `ProbabilityTheory.poissonOrderMedianRate_eq_iff`,
  `ProbabilityTheory.poissonOrderMedianRate_pos`,
  `ProbabilityTheory.coe_poissonOrderMedianRate_zero`,
  `ProbabilityTheory.strictMono_poissonOrderMedianRate`,
  `ProbabilityTheory.div_le_coe_poissonOrderMedianRate`,
  `ProbabilityTheory.tendsto_poissonOrderMedianRate_atTop`,
  `ProbabilityTheory.poissonOrderMedian_le_iff_le_rate`,
  `ProbabilityTheory.lt_poissonOrderMedian_iff_rate_lt`,
  `ProbabilityTheory.poissonOrderMedian_eq_succ_iff`,
  `ProbabilityTheory.poissonOrderMedian_poissonOrderMedianRate`,
  `ProbabilityTheory.monotone_poissonOrderMedian`,
  `ProbabilityTheory.surjective_poissonOrderMedian`: median threshold rates, closed form at
  $\nu = 0$, strict monotonicity, linear Markov lower bound and divergence to $\infty$, and exact
  interval partition for unit-step median jumps.
- `ProbabilityTheory.isDiscreteMode_poissonMeasure_iff_of_not_pos_nat`,
  `ProbabilityTheory.isDiscreteMode_poissonMeasure_iff_of_eq_pos_nat`,
  `ProbabilityTheory.poissonOrderMeasure_two_real_singleton_one`,
  `ProbabilityTheory.poissonOrderMeasure_two_real_singleton_two`,
  `ProbabilityTheory.not_isDiscreteMode_poissonOrderMeasure_two_one`,
  `ProbabilityTheory.not_isDiscreteMode_poissonOrderMeasure_two_one_all`,
  `ProbabilityTheory.isDiscreteMode_poissonOrderMeasure_two_of_lt`,
  `ProbabilityTheory.isDiscreteMode_poissonOrderMeasure_two_of_eq`,
  `ProbabilityTheory.isDiscreteMode_poissonOrderMeasure_two_of_gt_of_le_one`: complete modal
  classification for `poissonMeasure r` ($r > 0$) and the order-$2$ non-unit modal jump skipping
  $1$ across $r = \sqrt{3} - 1$ on $[0, 1]$.

## References

* S. R. Mane, *Scaling behavior for the median of the Poisson distribution of order $k$*,
  arXiv:2310.14537 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### Private discrete measure and convolution helpers -/

private lemma one_half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma measureReal_Iic_eq_sum_range (μ : Measure ℕ) [IsFiniteMeasure μ] (ν : ℕ) :
    μ.real (Set.Iic ν) = ∑ m ∈ Finset.range (ν + 1), μ.real {m} := by
  have hset : (Set.Iic ν : Set ℕ) = (Finset.range (ν + 1) : Set ℕ) := by
    ext m
    simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  rw [hset, sum_measureReal_singleton]

private lemma measureReal_Iic_succ (μ : Measure ℕ) [IsFiniteMeasure μ] (ν : ℕ) :
    μ.real (Set.Iic (ν + 1)) = μ.real (Set.Iic ν) + μ.real {ν + 1} := by
  rw [measureReal_Iic_eq_sum_range, Finset.sum_range_succ, ← measureReal_Iic_eq_sum_range]

private lemma measureReal_Iic_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (ν : ℕ) :
    μ.real (Set.Iic ν) ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma conv_real_singleton_nat (μ η : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (n : ℕ) :
    (μ ∗ η).real {n} = ∑ m ∈ Finset.range (n + 1), μ.real {m} * η.real {n - m} := by
  rw [measureReal_def, Measure.conv_apply_singleton_nat,
    ENNReal.toReal_sum (fun _ _ ↦ by finiteness)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma conv_real_Iic_nat (μ η : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (ν : ℕ) :
    (μ ∗ η).real (Set.Iic ν) =
      ∑ m ∈ Finset.range (ν + 1), μ.real {m} * η.real (Set.Iic (ν - m)) := by
  induction ν with
  | zero =>
    rw [measureReal_Iic_eq_sum_range, Finset.sum_range_one, Finset.sum_range_one, Nat.sub_zero,
      conv_real_singleton_nat, Finset.sum_range_one, measureReal_Iic_eq_sum_range,
      Finset.sum_range_one]
  | succ ν ih =>
    rw [measureReal_Iic_succ, ih, conv_real_singleton_nat, Finset.sum_range_succ (n := ν + 1),
      Finset.sum_range_succ (n := ν + 1)]
    have htop : μ.real {ν + 1} * η.real {ν + 1 - (ν + 1)} =
        μ.real {ν + 1} * η.real (Set.Iic (ν + 1 - (ν + 1))) := by
      rw [Nat.sub_self, measureReal_Iic_eq_sum_range, Finset.sum_range_one]
    have hcomb :
        (∑ m ∈ Finset.range (ν + 1), μ.real {m} * η.real (Set.Iic (ν - m))) +
          ∑ m ∈ Finset.range (ν + 1), μ.real {m} * η.real {ν + 1 - m} =
        ∑ m ∈ Finset.range (ν + 1), μ.real {m} * η.real (Set.Iic (ν + 1 - m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ ν := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : ν + 1 - m = (ν - m) + 1 := by omega
      rw [hsub, measureReal_Iic_succ, mul_add]
    linarith [htop, hcomb]

private lemma convolutionPower_uniformOn_Icc_apply_eq_zero_of_lt {k : ℕ} :
    ∀ n m : ℕ, m < n →
      ((ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)).convolutionPower n) {m} = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, hm => by
    let ξ : Measure ℕ := ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)
    have hfin : (Set.Icc 1 k : Set ℕ).Finite := Set.finite_Icc 1 k
    have hξ_fin : IsFiniteMeasure ξ := by
      dsimp [ξ]
      rw [← Finset.coe_Icc]
      rcases (Finset.Icc 1 k).eq_empty_or_nonempty with he | hne
      · have hempty : ProbabilityTheory.uniformOn (∅ : Set ℕ) = 0 := by simp
        rw [he, Finset.coe_empty, hempty]
        infer_instance
      · have hprob : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Finset.Icc 1 k : Set ℕ)) :=
          ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne
        infer_instance
    change (ξ.convolutionPower (n + 1)) {m} = 0
    rw [Measure.convolutionPower_succ, Measure.conv_apply_singleton_nat]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hjm.eq_or_lt with rfl | hj_lt
    · have hξ0 : ξ {0} = 0 := by
        dsimp [ξ]
        rw [← Finset.coe_Icc, Finset.uniformOn_coe_finset_apply_singleton]
        simp
      rw [Nat.sub_self, hξ0, mul_zero]
    · have hj_n : j < n := by omega
      rw [convolutionPower_uniformOn_Icc_apply_eq_zero_of_lt n j hj_n, zero_mul]

/-! ### Discrete lower median of `poissonOrderMeasure` and quantile bridge -/

/-- The discrete lower median of `poissonOrderMeasure k r`, defined via the natural floor of the
real lower quantile at probability level `1 / 2` of its pushforward along `ℕ → ℝ`. -/
def poissonOrderMedian (k : ℕ) (r : ℝ≥0) : ℕ :=
  ⌊((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)).quantile (1 / 2)⌋₊

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderMedian`. -/
theorem poissonOrderMedian_def (k : ℕ) (r : ℝ≥0) :
    poissonOrderMedian k r =
      ⌊((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)).quantile (1 / 2)⌋₊ :=
  rfl

/-- The real lower quantile at level `1 / 2` of `(poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)`
equals the cast of `poissonOrderMedian k r`. -/
theorem quantile_map_natCast_poissonOrderMeasure_one_half (k : ℕ) (r : ℝ≥0) :
    ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)).quantile (1 / 2) =
      (poissonOrderMedian k r : ℝ) := by
  rw [poissonOrderMedian_def]
  exact Measure.quantile_map_natCast_eq_floor (poissonOrderMeasure k r) one_half_mem_Ioo

@[simp]
theorem quantile_map_natCast_poissonOrderMeasure_inv_two (k : ℕ) (r : ℝ≥0) :
    ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)).quantile (2⁻¹ : ℝ) =
      (poissonOrderMedian k r : ℝ) := by
  simpa only [one_div] using quantile_map_natCast_poissonOrderMeasure_one_half k r

/-- `poissonOrderMedian k r` is the least natural number `ν` whose cumulative probability under
`poissonOrderMeasure k r` is at least `1 / 2`. -/
theorem isLeast_poissonOrderMedian (k : ℕ) (r : ℝ≥0) :
    IsLeast {ν : ℕ | 1 / 2 ≤ (poissonOrderMeasure k r).real (Set.Iic ν)}
      (poissonOrderMedian k r) := by
  rw [poissonOrderMedian_def]
  exact Measure.isLeast_quantile_map_natCast (poissonOrderMeasure k r) one_half_mem_Ioo

/-- Characterization of `poissonOrderMedian k r = ν` as the least index reaching cumulative mass
`1 / 2`. -/
@[simp]
theorem poissonOrderMedian_eq_iff (k : ℕ) (r : ℝ≥0) (ν : ℕ) :
    poissonOrderMedian k r = ν ↔
      IsLeast {j : ℕ | 1 / 2 ≤ (poissonOrderMeasure k r).real (Set.Iic j)} ν := by
  rw [← Nat.cast_inj (R := ℝ), ← quantile_map_natCast_poissonOrderMeasure_one_half,
    Measure.quantile_map_natCast_eq_iff (poissonOrderMeasure k r) one_half_mem_Ioo]

/-- Galois characterization of the discrete lower median: `poissonOrderMedian k r ≤ ν` if and only
if `1 / 2 ≤ (poissonOrderMeasure k r).real (Set.Iic ν)`. -/
theorem poissonOrderMedian_le_iff (k : ℕ) (r : ℝ≥0) (ν : ℕ) :
    poissonOrderMedian k r ≤ ν ↔ 1 / 2 ≤ (poissonOrderMeasure k r).real (Set.Iic ν) := by
  rw [← Nat.cast_le (α := ℝ), ← quantile_map_natCast_poissonOrderMeasure_one_half,
    Measure.quantile_le_iff _ one_half_mem_Ioo.1 one_half_mem_Ioo.2,
    Measure.cdf_map_natCast (poissonOrderMeasure k r) (Nat.cast_nonneg ν), Nat.floor_natCast]

/-- Strict lower-bound characterization of `poissonOrderMedian k r`: `ν < poissonOrderMedian k r`
if and only if `(poissonOrderMeasure k r).real (Set.Iic ν) < 1 / 2`. -/
theorem lt_poissonOrderMedian_iff (k : ℕ) (r : ℝ≥0) (ν : ℕ) :
    ν < poissonOrderMedian k r ↔ (poissonOrderMeasure k r).real (Set.Iic ν) < 1 / 2 := by
  simpa only [not_le] using (poissonOrderMedian_le_iff k r ν).not

/-- At order `0`, the discrete lower median of `poissonOrderMeasure 0 r` is `0`. -/
@[simp]
theorem poissonOrderMedian_zero_left (r : ℝ≥0) : poissonOrderMedian 0 r = 0 := by
  rw [← Nat.le_zero, poissonOrderMedian_le_iff, poissonOrderMeasure_zero_left, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  norm_num

/-- At rate `0`, the discrete lower median of `poissonOrderMeasure k 0` is `0`. -/
@[simp]
theorem poissonOrderMedian_zero_right (k : ℕ) : poissonOrderMedian k 0 = 0 := by
  rw [← Nat.le_zero, poissonOrderMedian_le_iff, poissonOrderMeasure_zero_right, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Iic]
  norm_num

/-- For `1 ≤ k`, `poissonOrderMedian k r = 0` if and only if `(r : ℝ) ≤ Real.log 2 / (k : ℝ)`. -/
theorem poissonOrderMedian_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) :
    poissonOrderMedian k r = 0 ↔ (r : ℝ) ≤ Real.log 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hIic0 : (Set.Iic (0 : ℕ) : Set ℕ) = {0} := by ext m; simp
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [← Nat.le_zero, poissonOrderMedian_le_iff, hIic0, poissonOrderMeasure_real_singleton_zero,
    hhalf, Real.exp_le_exp, le_div_iff₀ hk_pos]
  constructor <;> intro h <;> linarith

/-- For any probability measure `μ` on `ℕ`, the set of global discrete modes
`{m : ℕ | IsDiscreteMode μ m}` is finite. -/
theorem finite_setOf_isDiscreteMode (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    {m : ℕ | IsDiscreteMode μ m}.Finite := by
  obtain ⟨m₀, hm₀⟩ := exists_isDiscreteMode μ
  have hpos : 0 < μ.real {m₀} := by
    refine lt_of_le_of_ne measureReal_nonneg fun hzero ↦ ?_
    have hall : ∀ n : ℕ, μ.real {n} = 0 := fun n ↦
      le_antisymm ((isDiscreteMode_iff.mp hm₀ n).trans hzero.symm.le) measureReal_nonneg
    have hsum := TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
    simp only [TauCeti.Probability.pgf_one, probReal_univ, one_pow, mul_one, hall] at hsum
    exact one_ne_zero (hsum.unique hasSum_zero)
  have htend : Tendsto (fun n : ℕ ↦ μ.real {n}) atTop (𝓝 0) := by
    simpa only [one_pow, mul_one] using
      (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
  refine (Set.finite_Iio N).subset fun m hm ↦ ?_
  by_contra hmN
  exact (hN m (not_lt.mp hmN)).not_ge (isDiscreteMode_iff.mp hm m₀)

/-! ### Rate continuity, strict decrease, median threshold rates, and unit-step jumps -/

private lemma continuous_poissonOrderMeasure_real_singleton (k m : ℕ) :
    Continuous (fun r : ℝ≥0 ↦ (poissonOrderMeasure k r).real {m}) := by
  simp_rw [poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval]
  fun_prop

/-- For every order `k : ℕ` and cutoff `ν : ℕ`, the cumulative probability
`r ↦ (poissonOrderMeasure k r).real (Set.Iic ν)` is continuous on `ℝ≥0`. -/
theorem continuous_poissonOrderMeasure_real_Iic (k ν : ℕ) :
    Continuous (fun r : ℝ≥0 ↦ (poissonOrderMeasure k r).real (Set.Iic ν)) := by
  simp_rw [measureReal_Iic_eq_sum_range]
  have h := fun m : ℕ ↦ continuous_poissonOrderMeasure_real_singleton k m
  fun_prop

/-- For every order `1 ≤ k` and cutoff `ν : ℕ`, the cumulative probability
`r ↦ (poissonOrderMeasure k r).real (Set.Iic ν)` is strictly decreasing on `ℝ≥0`. -/
theorem strictAnti_poissonOrderMeasure_real_Iic {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    StrictAnti (fun r : ℝ≥0 ↦ (poissonOrderMeasure k r).real (Set.Iic ν)) := by
  intro r s hrs
  dsimp only
  let d : ℝ≥0 := s - r
  have hd : 0 < d := tsub_pos_of_lt hrs
  have hs_eq : s = r + d := (add_tsub_cancel_of_le hrs.le).symm
  rw [hs_eq, ← poissonOrderMeasure_conv_poissonOrderMeasure k r d,
    conv_real_Iic_nat (poissonOrderMeasure k r) (poissonOrderMeasure k d) ν,
    measureReal_Iic_eq_sum_range (poissonOrderMeasure k r) ν]
  refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.mpr (Nat.succ_pos ν), ?_⟩
  · intro m _
    exact mul_le_of_le_one_right measureReal_nonneg
      (measureReal_Iic_le_one (poissonOrderMeasure k d) (ν - m))
  · have hμ0 : 0 < (poissonOrderMeasure k r).real {0} := by
      rw [poissonOrderMeasure_real_singleton_zero]
      exact Real.exp_pos _
    have hη_lt_one : (poissonOrderMeasure k d).real (Set.Iic (ν - 0)) < 1 := by
      rw [Nat.sub_zero]
      have hle := measureReal_Iic_le_one (poissonOrderMeasure k d) (ν + 1)
      rw [measureReal_Iic_succ] at hle
      have hpos := poissonOrderMeasure_real_singleton_pos hk hd (ν + 1)
      linarith
    exact mul_lt_of_lt_one_right hμ0 hη_lt_one

/-- For every order `1 ≤ k` and cutoff `ν : ℕ`, `(poissonOrderMeasure k r).real (Set.Iic ν) → 0`
as `r → ∞` in `ℝ≥0`. -/
theorem tendsto_poissonOrderMeasure_real_Iic_atTop {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    Filter.Tendsto (fun r : ℝ≥0 ↦ (poissonOrderMeasure k r).real (Set.Iic ν))
      Filter.atTop (nhds 0) := by
  let ξ : Measure ℕ := ProbabilityTheory.uniformOn (Set.Icc 1 k : Set ℕ)
  have hprob : IsProbabilityMeasure ξ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.finite_Icc 1 k)
      ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hvanish : ∀ n ∉ Finset.range (ν + 1), (ξ.convolutionPower n).real (Set.Iic ν) = 0 := by
    intro n hn
    have hν_lt : ν < n := not_le.mp (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn)
    rw [measureReal_Iic_eq_sum_range]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans_lt hν_lt
    rw [measureReal_def, convolutionPower_uniformOn_Icc_apply_eq_zero_of_lt n m hm_lt,
      ENNReal.toReal_zero]
  have hformula : ∀ r : ℝ≥0,
      (poissonOrderMeasure k r).real (Set.Iic ν) =
        ∑ n ∈ Finset.range (ν + 1),
          (Real.exp (-((k : ℝ) * (r : ℝ))) * ((k : ℝ) * (r : ℝ)) ^ n / (n ! : ℝ)) *
            (ξ.convolutionPower n).real (Set.Iic ν) := by
    intro r
    rw [poissonOrderMeasure_def,
      ← (TauCeti.Probability.hasSum_compoundPoissonMeasure_real_apply
        ((k : ℝ≥0) * r) ξ (Set.Iic ν)).tsum_eq]
    rw [tsum_eq_sum fun n hn ↦ by rw [hvanish n hn, mul_zero]]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    rfl
  simp_rw [hformula]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkr_top : Tendsto (fun r : ℝ≥0 ↦ (k : ℝ) * (r : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hk_pos (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hzero : (0 : ℝ) = ∑ _n ∈ Finset.range (ν + 1), (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum (Finset.range (ν + 1)) fun n _ ↦ ?_
  have hterm : Tendsto (fun x : ℝ ↦ Real.exp (-x) * x ^ n) atTop (𝓝 0) := by
    simpa only [mul_comm (_ ^ n)] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  simpa only [Function.comp_def, zero_div, zero_mul] using
    ((hterm.comp hkr_top).div_const (n ! : ℝ)).mul_const ((ξ.convolutionPower n).real (Set.Iic ν))

/-- For every order `1 ≤ k` and cutoff `ν : ℕ`, there exists a unique rate `r : ℝ≥0` at which
`(poissonOrderMeasure k r).real (Set.Iic ν) = 1 / 2`. -/
theorem existsUnique_poissonOrderMeasure_real_Iic_eq_one_half {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    ∃! r : ℝ≥0, (poissonOrderMeasure k r).real (Set.Iic ν) = 1 / 2 := by
  let f : ℝ≥0 → ℝ := fun r ↦ (poissonOrderMeasure k r).real (Set.Iic ν)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_poissonOrderMeasure_real_Iic_atTop hk ν).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let g : ℝ → ℝ := fun x ↦ f x.toNNReal
  have hg_cont : Continuous g :=
    (continuous_poissonOrderMeasure_real_Iic k ν).comp continuous_real_toNNReal
  have hg0 : g 0 = 1 := by
    dsimp [g, f]
    rw [Real.toNNReal_zero, poissonOrderMeasure_zero_right]
    simp [measureReal_def]
  have hgR : g (R : ℝ) < 1 / 2 := by
    dsimp [g]
    rw [Real.toNNReal_coe]
    exact hR R le_rfl
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' R.coe_nonneg hg_cont.continuousOn
    ⟨hgR.le, by rw [hg0]; norm_num⟩
  refine ⟨x.toNNReal, hx_eq, fun y hy ↦ ?_⟩
  exact (strictAnti_poissonOrderMeasure_real_Iic hk ν).injective (hy.trans hx_eq.symm)

/-- The threshold rate `λ_{k, ν}` at which the cumulative mass
`(poissonOrderMeasure k r).real (Set.Iic ν)` equals `1 / 2` for `1 ≤ k` (defaulting to `0` at the
degenerate order `k = 0`). -/
def poissonOrderMedianRate (k ν : ℕ) : ℝ≥0 :=
  if hk : 1 ≤ k then
    Classical.choose (existsUnique_poissonOrderMeasure_real_Iic_eq_one_half hk ν).exists
  else 0

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderMedianRate`. -/
theorem poissonOrderMedianRate_def (k ν : ℕ) :
    poissonOrderMedianRate k ν =
      if hk : 1 ≤ k then
        Classical.choose (existsUnique_poissonOrderMeasure_real_Iic_eq_one_half hk ν).exists
      else 0 :=
  rfl

/-- At degenerate order `0`, `poissonOrderMedianRate 0 ν = 0`. -/
@[simp]
theorem poissonOrderMedianRate_zero_left (ν : ℕ) : poissonOrderMedianRate 0 ν = 0 := by
  simp [poissonOrderMedianRate_def]

/-- For `1 ≤ k`, the cumulative probability up to `ν` at rate `poissonOrderMedianRate k ν` is
exact `1 / 2`. -/
@[simp]
theorem poissonOrderMeasure_real_Iic_poissonOrderMedianRate {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    (poissonOrderMeasure k (poissonOrderMedianRate k ν)).real (Set.Iic ν) = 1 / 2 := by
  have hdite : poissonOrderMedianRate k ν =
      Classical.choose (existsUnique_poissonOrderMeasure_real_Iic_eq_one_half hk ν).exists := by
    simp [poissonOrderMedianRate_def, hk]
  rw [hdite]
  exact Classical.choose_spec (existsUnique_poissonOrderMeasure_real_Iic_eq_one_half hk ν).exists

/-- Uniqueness characterization of `poissonOrderMedianRate k ν` for `1 ≤ k`:
`poissonOrderMedianRate k ν = r` if and only if
`(poissonOrderMeasure k r).real (Set.Iic ν) = 1 / 2`. -/
theorem poissonOrderMedianRate_eq_iff {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) (r : ℝ≥0) :
    poissonOrderMedianRate k ν = r ↔ (poissonOrderMeasure k r).real (Set.Iic ν) = 1 / 2 := by
  constructor
  · rintro rfl
    exact poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν
  · intro hr
    exact (strictAnti_poissonOrderMeasure_real_Iic hk ν).injective
      ((poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν).trans hr.symm)

/-- For `1 ≤ k` and every `ν : ℕ`, the median threshold rate `poissonOrderMedianRate k ν` is
strictly positive. -/
theorem poissonOrderMedianRate_pos {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    0 < poissonOrderMedianRate k ν := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hhalf := poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν
  rw [h0, poissonOrderMeasure_zero_right] at hhalf
  have hone : (Measure.dirac (0 : ℕ)).real (Set.Iic ν) = 1 := by simp [measureReal_def]
  linarith

/-- Closed-form initial median threshold rate (`ν = 0`) for `1 ≤ k`:
`(poissonOrderMedianRate k 0 : ℝ) = Real.log 2 / (k : ℝ)`. -/
@[simp]
theorem coe_poissonOrderMedianRate_zero {k : ℕ} (hk : 1 ≤ k) :
    (poissonOrderMedianRate k 0 : ℝ) = Real.log 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnn : 0 ≤ Real.log 2 / (k : ℝ) :=
    div_nonneg (Real.log_nonneg one_le_two) hk_pos.le
  let r₀ : ℝ≥0 := ⟨Real.log 2 / (k : ℝ), hnn⟩
  suffices h : poissonOrderMedianRate k 0 = r₀ by
    exact congrArg NNReal.toReal h
  rw [poissonOrderMedianRate_eq_iff hk 0 r₀]
  have hIic0 : (Set.Iic (0 : ℕ) : Set ℕ) = {0} := by ext m; simp
  rw [hIic0, poissonOrderMeasure_real_singleton_zero]
  change Real.exp (-(k : ℝ) * (Real.log 2 / (k : ℝ))) = 1 / 2
  have hmul : -(k : ℝ) * (Real.log 2 / (k : ℝ)) = -Real.log 2 := by
    field_simp [hk_pos.ne']
  rw [hmul, Real.exp_neg, Real.exp_log two_pos, one_div]

/-- For `1 ≤ k`, the sequence `ν ↦ poissonOrderMedianRate k ν` of median threshold rates is
strictly increasing. -/
theorem strictMono_poissonOrderMedianRate {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (poissonOrderMedianRate k) := by
  refine strictMono_nat_of_lt_succ fun ν ↦ ?_
  rw [← (strictAnti_poissonOrderMeasure_real_Iic hk (ν + 1)).lt_iff_gt,
    poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk (ν + 1),
    measureReal_Iic_succ, poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν]
  have hpos := poissonOrderMeasure_real_singleton_pos hk (poissonOrderMedianRate_pos hk ν) (ν + 1)
  linarith

/-- Linear Markov lower bound on median threshold rates: for `1 ≤ k` and every `ν : ℕ`,
`((ν + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (poissonOrderMedianRate k ν : ℝ)`. -/
theorem div_le_coe_poissonOrderMedianRate {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    ((ν + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (poissonOrderMedianRate k ν : ℝ) := by
  let r := poissonOrderMedianRate k ν
  let μ := poissonOrderMeasure k r
  have hcompl : (Set.Iic ν : Set ℕ)ᶜ = Set.Ici (ν + 1) := by
    ext n
    simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici]
    omega
  have htail : μ.real (Set.Ici (ν + 1)) = 1 / 2 := by
    rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
      poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν]
    norm_num
  have hind_int : Integrable
      (Set.indicator (Set.Ici (ν + 1)) (fun _ : ℕ ↦ ((ν + 1 : ℕ) : ℝ))) μ :=
    (integrable_const ((ν + 1 : ℕ) : ℝ)).indicator measurableSet_Ici
  have hmarkov : ((ν + 1 : ℕ) : ℝ) * μ.real (Set.Ici (ν + 1)) ≤ ∫ n : ℕ, (n : ℝ) ∂μ := by
    have hle : ∀ n : ℕ,
        Set.indicator (Set.Ici (ν + 1)) (fun _ : ℕ ↦ ((ν + 1 : ℕ) : ℝ)) n ≤ (n : ℝ) := fun n ↦ by
      by_cases hn : n ∈ Set.Ici (ν + 1)
      · rw [Set.indicator_of_mem hn]
        exact_mod_cast hn
      · rw [Set.indicator_of_notMem hn]
        exact Nat.cast_nonneg n
    calc
      ((ν + 1 : ℕ) : ℝ) * μ.real (Set.Ici (ν + 1))
          = ∫ n : ℕ, Set.indicator (Set.Ici (ν + 1)) (fun _ : ℕ ↦ ((ν + 1 : ℕ) : ℝ)) n ∂μ := by
        rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
      _ ≤ ∫ n : ℕ, (n : ℝ) ∂μ :=
        integral_mono hind_int (integrable_natCast_poissonOrderMeasure k r) hle
  rw [htail, integral_natCast_poissonOrderMeasure_eq_div k r] at hmarkov
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  rw [div_le_iff₀ hk_pos]
  dsimp [r] at hmarkov
  linarith

/-- For `1 ≤ k`, the median threshold rates `poissonOrderMedianRate k ν` diverge to `∞` as
`ν → ∞`. -/
theorem tendsto_poissonOrderMedianRate_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (poissonOrderMedianRate k) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((B : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)))
  refine eventually_atTop.mpr ⟨N, fun ν hν ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  have h1 : (B : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ hk_pos]
    have hNν : (N : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ ν + 1)
    exact hN.trans hNν
  exact h1.trans (div_le_coe_poissonOrderMedianRate hk ν)

/-- Threshold-rate Galois characterization of `poissonOrderMedian k r` for `1 ≤ k`:
`poissonOrderMedian k r ≤ ν ↔ r ≤ poissonOrderMedianRate k ν`. -/
theorem poissonOrderMedian_le_iff_le_rate {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) (ν : ℕ) :
    poissonOrderMedian k r ≤ ν ↔ r ≤ poissonOrderMedianRate k ν := by
  rw [poissonOrderMedian_le_iff, ← poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν,
    (strictAnti_poissonOrderMeasure_real_Iic hk ν).le_iff_ge]

/-- Strict threshold-rate characterization of `poissonOrderMedian k r` for `1 ≤ k`:
`ν < poissonOrderMedian k r ↔ poissonOrderMedianRate k ν < r`. -/
theorem lt_poissonOrderMedian_iff_rate_lt {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) (ν : ℕ) :
    ν < poissonOrderMedian k r ↔ poissonOrderMedianRate k ν < r := by
  simpa only [not_le] using (poissonOrderMedian_le_iff_le_rate hk r ν).not

/-- Unit-step half-open interval characterization of positive values of `poissonOrderMedian k r`
for `1 ≤ k`: `poissonOrderMedian k r = ν + 1` if and only if
`r ∈ Set.Ioc (poissonOrderMedianRate k ν) (poissonOrderMedianRate k (ν + 1))`. -/
theorem poissonOrderMedian_eq_succ_iff {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) (ν : ℕ) :
    poissonOrderMedian k r = ν + 1 ↔
      r ∈ Set.Ioc (poissonOrderMedianRate k ν) (poissonOrderMedianRate k (ν + 1)) := by
  have hnat : poissonOrderMedian k r = ν + 1 ↔
      ν < poissonOrderMedian k r ∧ poissonOrderMedian k r ≤ ν + 1 := by omega
  rw [hnat, lt_poissonOrderMedian_iff_rate_lt hk, poissonOrderMedian_le_iff_le_rate hk,
    Set.mem_Ioc]

/-- At the threshold rate `poissonOrderMedianRate k ν` (`1 ≤ k`), the discrete lower median
equals `ν`. -/
@[simp]
theorem poissonOrderMedian_poissonOrderMedianRate {k : ℕ} (hk : 1 ≤ k) (ν : ℕ) :
    poissonOrderMedian k (poissonOrderMedianRate k ν) = ν := by
  cases ν with
  | zero =>
    rw [← Nat.le_zero, poissonOrderMedian_le_iff_le_rate hk]
  | succ m =>
    exact (poissonOrderMedian_eq_succ_iff hk _ m).mpr
      ⟨strictMono_poissonOrderMedianRate hk (Nat.lt_succ_self m), le_rfl⟩

/-- For every order `k : ℕ`, `r ↦ poissonOrderMedian k r` is nondecreasing on `ℝ≥0`. -/
theorem monotone_poissonOrderMedian (k : ℕ) : Monotone (poissonOrderMedian k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · intro _ _ _
    simp
  · intro r s hrs
    rw [poissonOrderMedian_le_iff_le_rate hk]
    exact hrs.trans ((poissonOrderMedian_le_iff_le_rate hk s (poissonOrderMedian k s)).mp le_rfl)

/-- For every order `1 ≤ k`, `poissonOrderMedian k : ℝ≥0 → ℕ` is surjective, attaining every
nonnegative integer as `r` varies over `ℝ≥0`. -/
theorem surjective_poissonOrderMedian {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (poissonOrderMedian k) :=
  fun ν ↦ ⟨poissonOrderMedianRate k ν, poissonOrderMedian_poissonOrderMedianRate hk ν⟩

/-! ### Standard Poisson modes (`k = 1`) and order-`2` non-unit modal jump (`k = 2`) -/

private lemma mul_succ_poissonMeasure_real_singleton (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma poisson_atom_pos {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    0 < (poissonMeasure r).real {n} := by
  rw [poissonMeasure_real_singleton]
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  positivity

private lemma poissonMeasure_real_singleton_lt_succ_of_lt {r : ℝ≥0} (hr : 0 < r) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℝ) < (r : ℝ)) :
    (poissonMeasure r).real {n} < (poissonMeasure r).real {n + 1} := by
  have hp := poisson_atom_pos hr n
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n} <
      ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} := by
    rw [mul_succ_poissonMeasure_real_singleton]
    exact mul_lt_mul_of_pos_right hn hp
  exact lt_of_mul_lt_mul_left hmul hn1_pos.le

private lemma poissonMeasure_real_singleton_succ_lt_of_gt {r : ℝ≥0} (hr : 0 < r) {n : ℕ}
    (hn : (r : ℝ) < ((n + 1 : ℕ) : ℝ)) :
    (poissonMeasure r).real {n + 1} < (poissonMeasure r).real {n} := by
  have hp := poisson_atom_pos hr n
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} <
      ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n} := by
    rw [mul_succ_poissonMeasure_real_singleton]
    exact mul_lt_mul_of_pos_right hn hp
  exact lt_of_mul_lt_mul_left hmul hn1_pos.le

private lemma poissonMeasure_real_singleton_lt_of_lt_of_le {r : ℝ≥0} (hr : 0 < r) {M : ℕ}
    (hM : (M : ℝ) < (r : ℝ)) :
    ∀ {n : ℕ}, n < M → (poissonMeasure r).real {n} < (poissonMeasure r).real {M} := by
  induction M with
  | zero => intro _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ M ih =>
    intro n hn
    have hstep := poissonMeasure_real_singleton_lt_succ_of_lt hr hM
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl | hnM
    · exact hstep
    · have hM' : (M : ℝ) < (r : ℝ) :=
        (by exact_mod_cast Nat.lt_succ_self M : (M : ℝ) < ((M + 1 : ℕ) : ℝ)).trans hM
      exact (ih hM' hnM).trans hstep

private lemma poissonMeasure_real_singleton_lt_of_gt_of_lt {r : ℝ≥0} (hr : 0 < r) {M : ℕ}
    (hM : (r : ℝ) < ((M + 1 : ℕ) : ℝ)) :
    ∀ {n : ℕ}, M < n → (poissonMeasure r).real {n} < (poissonMeasure r).real {M} := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hn
  induction j with
  | zero =>
    simpa only [Nat.add_zero] using poissonMeasure_real_singleton_succ_lt_of_gt hr hM
  | succ j ih =>
    have hgt : (r : ℝ) < ((M + (j + 1) + 1 : ℕ) : ℝ) :=
      hM.trans_le (by exact_mod_cast (by omega : M + 1 ≤ M + (j + 1) + 1))
    have hstep := poissonMeasure_real_singleton_succ_lt_of_gt hr hgt
    exact hstep.trans (ih (by omega))

private lemma isDiscreteMode_iff_eq_of_lt {μ : Measure ℕ} {m₀ : ℕ}
    (h : ∀ n : ℕ, n ≠ m₀ → μ.real {n} < μ.real {m₀}) (m : ℕ) :
    IsDiscreteMode μ m ↔ m = m₀ := by
  rw [isDiscreteMode_iff]
  refine ⟨fun hm ↦ by_contra fun hne ↦ (h m hne).not_ge (hm m₀), ?_⟩
  rintro hm n
  rw [hm]
  by_cases hn : n = m₀
  · rw [hn]
  · exact (h n hn).le

private lemma isDiscreteMode_iff_eq_or_eq {μ : Measure ℕ} {a b : ℕ}
    (htie : μ.real {b} = μ.real {a})
    (h : ∀ n : ℕ, n ≠ a → n ≠ b → μ.real {n} < μ.real {b}) (m : ℕ) :
    IsDiscreteMode μ m ↔ m = a ∨ m = b := by
  have hb : ∀ n : ℕ, μ.real {n} ≤ μ.real {b} := fun n ↦ by
    by_cases hna : n = a
    · rw [hna, ← htie]
    · by_cases hnb : n = b
      · rw [hnb]
      · exact (h n hna hnb).le
  rw [isDiscreteMode_iff]
  refine ⟨fun hm ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    exact (h m hnot.1 hnot.2).not_ge (hm b)
  · rintro (hm | hm) n <;> rw [hm]
    · exact (hb n).trans_eq htie
    · exact hb n

/-- When `0 < r` is not a positive integer, `⌊(r : ℝ)⌋₊` is the unique discrete mode of
`poissonMeasure r`. -/
theorem isDiscreteMode_poissonMeasure_iff_of_not_pos_nat {r : ℝ≥0} (hr : 0 < r)
    (hnot : ∀ d : ℕ, 1 ≤ d → (r : ℝ) ≠ d) (m : ℕ) :
    IsDiscreteMode (poissonMeasure r) m ↔ m = ⌊(r : ℝ)⌋₊ := by
  let m₀ : ℕ := ⌊(r : ℝ)⌋₊
  have hm₀_lt : (m₀ : ℝ) < (r : ℝ) := by
    refine lt_of_le_of_ne (Nat.floor_le r.coe_nonneg) fun heq ↦ ?_
    rcases m₀.eq_zero_or_pos with hm0 | hm_pos
    · rw [hm0, Nat.cast_zero] at heq
      exact (NNReal.coe_pos.mpr hr).ne heq
    · exact hnot m₀ hm_pos heq.symm
  have hr_lt : (r : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r : ℝ)
  refine isDiscreteMode_iff_eq_of_lt (fun n hn ↦ ?_) m
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact poissonMeasure_real_singleton_lt_of_lt_of_le hr hm₀_lt hlt
  · exact poissonMeasure_real_singleton_lt_of_gt_of_lt hr hr_lt hgt

/-- When `(r : ℝ) = d` for a positive integer `1 ≤ d`, `poissonMeasure r` has the exact double
mode `{d - 1, d}`. -/
theorem isDiscreteMode_poissonMeasure_iff_of_eq_pos_nat {r : ℝ≥0} {d : ℕ} (hd : 1 ≤ d)
    (hr : (r : ℝ) = d) (m : ℕ) :
    IsDiscreteMode (poissonMeasure r) m ↔ m = d - 1 ∨ m = d := by
  have hr_pos : 0 < r := NNReal.coe_pos.mp (hr ▸ Nat.cast_pos.mpr hd)
  have htie : (poissonMeasure r).real {d} = (poissonMeasure r).real {d - 1} := by
    have hmul := mul_succ_poissonMeasure_real_singleton r (d - 1)
    rw [show d - 1 + 1 = d by omega, hr] at hmul
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hmul
  have hd1_lt : ((d - 1 : ℕ) : ℝ) < (r : ℝ) := by rw [hr]; exact_mod_cast (by omega : d - 1 < d)
  have hr_lt_succ : (r : ℝ) < ((d + 1 : ℕ) : ℝ) := by rw [hr]; exact_mod_cast Nat.lt_succ_self d
  refine isDiscreteMode_iff_eq_or_eq htie (fun n hnd1 hnd ↦ ?_) m
  rcases lt_or_gt_of_ne hnd1 with hlt | hgt
  · rw [htie]
    exact poissonMeasure_real_singleton_lt_of_lt_of_le hr_pos hd1_lt hlt
  · exact poissonMeasure_real_singleton_lt_of_gt_of_lt hr_pos hr_lt_succ (by omega : d < n)

/-- Probability mass of `poissonOrderMeasure 2 r` at `1`: `r * exp (-2 * r)`. -/
theorem poissonOrderMeasure_two_real_singleton_one (r : ℝ≥0) :
    (poissonOrderMeasure 2 r).real {1} = (r : ℝ) * Real.exp (-2 * (r : ℝ)) := by
  have h := mul_poissonOrderMeasure_real_singleton 2 r (n := 1) le_rfl
  have hmin : min 2 1 = 1 := by omega
  rw [hmin, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    poissonOrderMeasure_real_singleton_zero] at h
  push_cast at h
  linarith

/-- Probability mass of `poissonOrderMeasure 2 r` at `2`: `(r + r ^ 2 / 2) * exp (-2 * r)`. -/
theorem poissonOrderMeasure_two_real_singleton_two (r : ℝ≥0) :
    (poissonOrderMeasure 2 r).real {2} =
      ((r : ℝ) + (r : ℝ) ^ 2 / 2) * Real.exp (-2 * (r : ℝ)) := by
  have h := mul_poissonOrderMeasure_real_singleton 2 r (n := 2) (by omega)
  have hIcc : Finset.Icc 1 (min 2 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), show 2 - 1 = 1 from rfl, Nat.sub_self,
    poissonOrderMeasure_two_real_singleton_one, poissonOrderMeasure_real_singleton_zero] at h
  push_cast at h
  linarith

private lemma poissonOrderMeasure_two_real_singleton_one_lt_two {r : ℝ≥0} (hr : 0 < r) :
    (poissonOrderMeasure 2 r).real {1} < (poissonOrderMeasure 2 r).real {2} := by
  rw [poissonOrderMeasure_two_real_singleton_one, poissonOrderMeasure_two_real_singleton_two]
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hexp : 0 < Real.exp (-2 * (r : ℝ)) := Real.exp_pos _
  have hdiff : ((r : ℝ) + (r : ℝ) ^ 2 / 2) * Real.exp (-2 * (r : ℝ)) -
      (r : ℝ) * Real.exp (-2 * (r : ℝ)) = (r : ℝ) ^ 2 / 2 * Real.exp (-2 * (r : ℝ)) := by ring
  have hpos : 0 < (r : ℝ) ^ 2 / 2 * Real.exp (-2 * (r : ℝ)) := by positivity
  linarith

/-- For every positive rate `0 < r`, `1` is never a discrete mode of `poissonOrderMeasure 2 r`. -/
theorem not_isDiscreteMode_poissonOrderMeasure_two_one {r : ℝ≥0} (hr : 0 < r) :
    ¬ IsDiscreteMode (poissonOrderMeasure 2 r) 1 := by
  intro h
  exact (poissonOrderMeasure_two_real_singleton_one_lt_two hr).not_ge
    (isDiscreteMode_iff.mp h 2)

/-- For every rate `r : ℝ≥0` (including `r = 0`), `1` is never a discrete mode of
`poissonOrderMeasure 2 r`. -/
theorem not_isDiscreteMode_poissonOrderMeasure_two_one_all (r : ℝ≥0) :
    ¬ IsDiscreteMode (poissonOrderMeasure 2 r) 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · intro h
    have h0 := isDiscreteMode_iff.mp h 0
    simp only [poissonOrderMeasure_zero_right, measureReal_def, Measure.dirac_apply_of_mem,
      Set.mem_singleton_iff, ENNReal.toReal_one] at h0
    have h1 : (Measure.dirac (0 : ℕ)).real {1} = 0 := by simp [measureReal_def]
    linarith [show (1 : ℝ) ≤ (Measure.dirac (0 : ℕ)).real {1} from h0]
  · exact not_isDiscreteMode_poissonOrderMeasure_two_one (pos_iff_ne_zero.mpr hr)

private lemma poissonOrderMeasure_two_recurrence (r : ℝ≥0) {n : ℕ} (hn : 2 ≤ n) :
    (poissonOrderMeasure 2 r).real {n} =
      ((r : ℝ) / (n : ℝ)) *
        ((poissonOrderMeasure 2 r).real {n - 1} +
          2 * (poissonOrderMeasure 2 r).real {n - 2}) := by
  rw [poissonOrderMeasure_real_singleton_eq_recurrence 2 r (by omega : 1 ≤ n)]
  have hmin : min 2 n = 2 := Nat.min_eq_left hn
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hmin, hIcc, Finset.sum_pair (by decide)]
  push_cast
  ring

private lemma poissonOrderMeasure_two_real_singleton_lt_two_of_le_one {r : ℝ≥0} (hr0 : 0 < r)
    (hr1 : (r : ℝ) ≤ 1) :
    ∀ {n : ℕ}, 3 ≤ n → (poissonOrderMeasure 2 r).real {n} < (poissonOrderMeasure 2 r).real {2} := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hp2_pos : 0 < (poissonOrderMeasure 2 r).real {2} :=
      poissonOrderMeasure_real_singleton_pos (by omega) hr0 2
    have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr0
    rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
    · rw [poissonOrderMeasure_two_recurrence r (by omega : 2 ≤ 3)]
      simp only [Nat.reduceSub, Nat.cast_ofNat]
      have hp12 := poissonOrderMeasure_two_real_singleton_one_lt_two hr0
      have hlt : ((r : ℝ) / 3) *
          ((poissonOrderMeasure 2 r).real {2} + 2 * (poissonOrderMeasure 2 r).real {1}) <
          (r : ℝ) * (poissonOrderMeasure 2 r).real {2} := by nlinarith
      exact hlt.trans_le (mul_le_of_le_one_left hp2_pos.le hr1)
    · rw [poissonOrderMeasure_two_recurrence r (by omega : 2 ≤ n)]
      have h1 : (poissonOrderMeasure 2 r).real {n - 1} ≤ (poissonOrderMeasure 2 r).real {2} :=
        (ih (n - 1) (by omega) (by omega)).le
      have h2 : (poissonOrderMeasure 2 r).real {n - 2} ≤ (poissonOrderMeasure 2 r).real {2} := by
        rcases (by omega : n - 2 = 2 ∨ 3 ≤ n - 2) with heq | hge
        · rw [heq]
        · exact (ih (n - 2) (by omega) hge).le
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv_le : (r : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hsum_le : (poissonOrderMeasure 2 r).real {n - 1} +
          2 * (poissonOrderMeasure 2 r).real {n - 2} ≤
          3 * (poissonOrderMeasure 2 r).real {2} := by linarith
      calc
        ((r : ℝ) / (n : ℝ)) *
            ((poissonOrderMeasure 2 r).real {n - 1} +
              2 * (poissonOrderMeasure 2 r).real {n - 2})
            ≤ (1 / 4) * (3 * (poissonOrderMeasure 2 r).real {2}) :=
          mul_le_mul hdiv_le hsum_le (by positivity) (by norm_num)
        _ < (poissonOrderMeasure 2 r).real {2} := by linarith

private lemma poissonOrderMeasure_two_real_singleton_lt_two_of_ne {r : ℝ≥0} (hr0 : 0 < r)
    (hr1 : (r : ℝ) ≤ 1) {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) :
    (poissonOrderMeasure 2 r).real {n} < (poissonOrderMeasure 2 r).real {2} := by
  rcases (by omega : n = 1 ∨ 3 ≤ n) with rfl | hn3
  · exact poissonOrderMeasure_two_real_singleton_one_lt_two hr0
  · exact poissonOrderMeasure_two_real_singleton_lt_two_of_le_one hr0 hr1 hn3

private lemma sqrt_three_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma poissonOrderMeasure_two_sub_zero_eq (r : ℝ≥0) :
    (poissonOrderMeasure 2 r).real {2} - (poissonOrderMeasure 2 r).real {0} =
      (((r : ℝ) + 1 + Real.sqrt 3) / 2 * Real.exp (-2 * (r : ℝ))) *
        ((r : ℝ) - (Real.sqrt 3 - 1)) := by
  rw [poissonOrderMeasure_two_real_singleton_two, poissonOrderMeasure_real_singleton_zero]
  push_cast
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    ((r : ℝ) + (r : ℝ) ^ 2 / 2) * Real.exp (-2 * (r : ℝ)) - Real.exp (-2 * (r : ℝ))
        = (((r : ℝ) + 1) ^ 2 - Real.sqrt 3 ^ 2) / 2 * Real.exp (-2 * (r : ℝ)) := by
      rw [hsq]; ring
    _ = (((r : ℝ) + 1 + Real.sqrt 3) / 2 * Real.exp (-2 * (r : ℝ))) *
          ((r : ℝ) - (Real.sqrt 3 - 1)) := by ring

private lemma factor_pos_poissonOrderMeasure_two (r : ℝ≥0) :
    0 < ((r : ℝ) + 1 + Real.sqrt 3) / 2 * Real.exp (-2 * (r : ℝ)) := by
  have hr : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
  have hs3 : 0 < Real.sqrt 3 := zero_lt_one.trans sqrt_three_bounds.1
  have hexp : 0 < Real.exp (-2 * (r : ℝ)) := Real.exp_pos _
  positivity

/-- For `(r : ℝ) < Real.sqrt 3 - 1`, `0` is the unique discrete mode of
`poissonOrderMeasure 2 r`. -/
theorem isDiscreteMode_poissonOrderMeasure_two_of_lt {r : ℝ≥0}
    (hr : (r : ℝ) < Real.sqrt 3 - 1) (m : ℕ) :
    IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 0 := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · rw [poissonOrderMeasure_zero_right]
    refine isDiscreteMode_iff_eq_of_lt (fun n hn0 ↦ ?_) m
    simp [hn0, measureReal_def]
  · have hr0 : 0 < r := pos_iff_ne_zero.mpr hr_ne
    have hr1 : (r : ℝ) ≤ 1 := by linarith [sqrt_three_bounds.2]
    have hp2_lt_p0 : (poissonOrderMeasure 2 r).real {2} < (poissonOrderMeasure 2 r).real {0} := by
      have hdiff := poissonOrderMeasure_two_sub_zero_eq r
      have hneg : (((r : ℝ) + 1 + Real.sqrt 3) / 2 * Real.exp (-2 * (r : ℝ))) *
          ((r : ℝ) - (Real.sqrt 3 - 1)) < 0 :=
        mul_neg_of_pos_of_neg (factor_pos_poissonOrderMeasure_two r) (sub_neg.mpr hr)
      linarith
    refine isDiscreteMode_iff_eq_of_lt (fun n hn0 ↦ ?_) m
    by_cases hn2 : n = 2
    · rwa [hn2]
    · exact (poissonOrderMeasure_two_real_singleton_lt_two_of_ne hr0 hr1 hn0 hn2).trans hp2_lt_p0

/-- At the critical rate `(r : ℝ) = Real.sqrt 3 - 1`, `poissonOrderMeasure 2 r` has the exact
non-adjacent double mode `{0, 2}`. -/
theorem isDiscreteMode_poissonOrderMeasure_two_of_eq {r : ℝ≥0}
    (hr : (r : ℝ) = Real.sqrt 3 - 1) (m : ℕ) :
    IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 0 ∨ m = 2 := by
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by linarith [sqrt_three_bounds.1]
  have hr0 : 0 < r := NNReal.coe_pos.mp hr_pos_real
  have hr1 : (r : ℝ) ≤ 1 := by linarith [sqrt_three_bounds.2]
  have htie : (poissonOrderMeasure 2 r).real {2} = (poissonOrderMeasure 2 r).real {0} := by
    have hdiff := poissonOrderMeasure_two_sub_zero_eq r
    rw [hr, sub_self, mul_zero] at hdiff
    linarith
  exact isDiscreteMode_iff_eq_or_eq htie
    (fun _ hn0 hn2 ↦ poissonOrderMeasure_two_real_singleton_lt_two_of_ne hr0 hr1 hn0 hn2) m

/-- For `Real.sqrt 3 - 1 < (r : ℝ) ≤ 1`, `2` is the unique discrete mode of
`poissonOrderMeasure 2 r`, completing the non-unit modal jump from `{0}` directly to `{2}`. -/
theorem isDiscreteMode_poissonOrderMeasure_two_of_gt_of_le_one {r : ℝ≥0}
    (hr_lo : Real.sqrt 3 - 1 < (r : ℝ)) (hr_hi : (r : ℝ) ≤ 1) (m : ℕ) :
    IsDiscreteMode (poissonOrderMeasure 2 r) m ↔ m = 2 := by
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by linarith [sqrt_three_bounds.1]
  have hr0 : 0 < r := NNReal.coe_pos.mp hr_pos_real
  have hp0_lt_p2 : (poissonOrderMeasure 2 r).real {0} < (poissonOrderMeasure 2 r).real {2} := by
    have hdiff := poissonOrderMeasure_two_sub_zero_eq r
    have hpos : 0 < (((r : ℝ) + 1 + Real.sqrt 3) / 2 * Real.exp (-2 * (r : ℝ))) *
        ((r : ℝ) - (Real.sqrt 3 - 1)) :=
      mul_pos (factor_pos_poissonOrderMeasure_two r) (sub_pos.mpr hr_lo)
    linarith
  refine isDiscreteMode_iff_eq_of_lt (fun n hn2 ↦ ?_) m
  by_cases hn0 : n = 0
  · rwa [hn0]
  · exact poissonOrderMeasure_two_real_singleton_lt_two_of_ne hr0 hr_hi hn0 hn2

end ProbabilityTheory
