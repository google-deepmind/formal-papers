/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Binomial.Quantile
import TauCeti.Probability.Distributions.Binomial.StochasticOrder
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Nonparametric Order-Statistic Quantile Confidence Bounds

Distribution-free finite-sample upper confidence bounds for population quantiles of an arbitrary
real probability law `μ` from an independent and identically distributed (i.i.d.) sample
`Z : Fin D → Ω → ℝ`, built on `TauCeti.orderStatistic`, `MeasureTheory.Measure.quantile`, and
exact binomial quantile and stochastic-order identities. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given target quantile level `δ ∈ (0, 1)` and confidence failure level `γ ∈ (0, 1)`:
- `Statistics.minSampleCount γ δ` is the logarithmic sample-size threshold
  `Real.log γ / Real.log (1 - δ)` above which `(1 - δ) ^ D < γ`;
- `Statistics.binomialQuantileNat D δ γ` is the natural-number floor of the `γ`-quantile of
  `Bin(D, δ)` (with `δ` clamped into `unitInterval`);
- Whenever `minSampleCount γ δ < (D : ℝ)`, setting `k := binomialQuantileNat D δ γ` yields
  `1 ≤ k ≤ D`, strict non-coverage `P.real {ω | μ.quantile δ < Z_{(k - 1)}(ω)} < γ`, and
  exact finite-sample coverage `1 - γ < P.real {ω | Z_{(k - 1)}(ω) ≤ μ.quantile δ}` (hence
  `≥ 1 - γ`), with no atomlessness, continuity, or moment assumptions on `μ`;
- When `(1 - δ) ^ D < γ` and `0 < D`, the minimum order statistic `Finset.univ.inf'` satisfies
  `1 - γ ≤ P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ}`,
  and `binomialQuantileNat D δ γ = 1` holds iff
  `(1 - δ) ^ D < γ ≤ (1 - δ) ^ D + (D : ℝ) * δ * (1 - δ) ^ (D - 1)`.

## Main definitions

- `Statistics.minSampleCount`: logarithmic minimum sample count threshold
  `Real.log γ / Real.log (1 - δ)`.
- `Statistics.binomialQuantileNat`: natural-number `γ`-quantile rank of `Bin(D, δ)` with `δ`
  clamped into `unitInterval`.

## Main results

- **Threshold positivity and tail equivalence**: `Statistics.minSampleCount_def`,
  `Statistics.minSampleCount_pos`, `Statistics.minSampleCount_lt_iff`,
  `Statistics.pow_one_sub_lt_of_minSampleCount_lt`, `Statistics.le_minSampleCount_iff`.
- **Binomial quantile rank and cumulative mass**: `Statistics.binomialQuantileNat_def`,
  `Statistics.binomialQuantileNat_coe`, `Statistics.quantile_map_cast_binomial_eq`,
  `Statistics.binomialQuantileNat_eq_zero_iff`, `Statistics.one_le_binomialQuantileNat`,
  `Statistics.binomialQuantileNat_le`, `Statistics.binomialQuantileNat_sub_one_lt`,
  `Statistics.binomialQuantileNat_eq_succ_iff`,
  `Statistics.binomial_real_Iic_binomialQuantileNat_sub_one_lt`,
  `Statistics.le_binomial_real_Iic_binomialQuantileNat`,
  `Statistics.binomialQuantileNat_eq_one_iff`, `Statistics.binomialQuantileNat_eq_one`,
  `Statistics.binomialQuantileNat_one_eq_one`.
- **Order-statistic quantile confidence bounds**:
  `Statistics.lt_measureReal_orderStatistic_quantile`,
  `Statistics.measureReal_quantile_lt_orderStatistic_lt`,
  `Statistics.orderStatistic_quantile_confidence`.
- **Minimum order-statistic specialization**:
  `Statistics.lt_measureReal_min_orderStatistic_quantile`,
  `Statistics.min_orderStatistic_quantile_confidence`,
  `Statistics.min_orderStatistic_quantile_confidence_of_pos`,
  `Statistics.binomialQuantileNat_eq_one_and_min_orderStatistic_confidence`.
- **Concrete evaluations and witnesses**: `Statistics.minSampleCount_half_half`,
  `Statistics.minSampleCount_half_half_lt_two`, `Statistics.binomialQuantileNat_two_half_half`,
  `Statistics.not_minSampleCount_half_half_lt_one`, `Statistics.binomialQuantileNat_one_half_half`,
  `Statistics.binomialQuantileNat_two_half_seven_eighths`, `Statistics.bernoulliHalf_quantile_half`,
  `Statistics.twoTrialBernoulli_quantile_confidence_witness`,
  `Statistics.oneTrialBernoulli_boundary_witness`.

## References

- W. R. Thompson, *On Confidence Ranges for the Median and Other Expectation Distributions for
  Populations of Unknown Distribution Form*, Annals of Mathematical Statistics **7** (1936),
  no. 3, 122–128, `doi:10.1214/aoms/1177732502`.
- H. A. David and H. N. Nagaraja, *Order Statistics*, 3rd ed., John Wiley & Sons, 2003,
  `doi:10.1002/0471722162`.
- M. Hollander, D. A. Wolfe, and E. Chicken, *Nonparametric Statistical Methods*, 3rd ed.,
  John Wiley & Sons, 2015, `doi:10.1002/9781119196037`.
- G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  SIAM, Philadelphia, 2009, `doi:10.1137/1.9780898719017`.
* Matisse Teuwen, Mathijs Schuurmans, Panagiotis Patrinos, *Probabilistic Safety under Arbitrary
  Disturbance Distributions using Piecewise-Affine Control Barrier Functions*, arXiv:2512.04194
  (2025) (source licensed under CC BY 4.0).

## Tags

nonparametric statistics, quantile, confidence bound, order statistic, binomial distribution
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval

namespace Statistics

/-! ### Minimum sample count threshold -/

/-- Minimum sample count threshold `Real.log γ / Real.log (1 - δ)` above which `(1 - δ) ^ D < γ`
for `γ ∈ (0, 1)` and `δ ∈ (0, 1)`. -/
@[expose] noncomputable def minSampleCount (γ δ : ℝ) : ℝ :=
  Real.log γ / Real.log (1 - δ)

/-- Definitional unfolding of `Statistics.minSampleCount`. -/
theorem minSampleCount_def (γ δ : ℝ) :
    minSampleCount γ δ = Real.log γ / Real.log (1 - δ) :=
  rfl

/-- For `γ ∈ (0, 1)` and `δ ∈ (0, 1)`, `minSampleCount γ δ` is strictly positive. -/
theorem minSampleCount_pos {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : 0 < minSampleCount γ δ := by
  rw [minSampleCount_def]
  exact div_pos_of_neg_of_neg (Real.log_neg hγ.1 hγ.2)
    (Real.log_neg (sub_pos.mpr hδ.2) (sub_lt_self 1 hδ.1))

/-- For `0 < γ`, `δ ∈ (0, 1)`, and `D : ℕ`, `minSampleCount γ δ < D` if and only if
`(1 - δ) ^ D < γ`. -/
theorem minSampleCount_lt_iff {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    minSampleCount γ δ < (D : ℝ) ↔ (1 - δ) ^ D < γ := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1δ_pos (sub_lt_self 1 hδ.1)
  rw [minSampleCount_def, div_lt_iff_of_neg hlog_neg, ← Real.log_pow,
    Real.log_lt_log_iff (pow_pos h1δ_pos D) hγ]

/-- If `0 < γ`, `δ ∈ (0, 1)`, and `minSampleCount γ δ < D`, then `(1 - δ) ^ D < γ`. -/
theorem pow_one_sub_lt_of_minSampleCount_lt {γ δ : ℝ} (hγ : 0 < γ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {D : ℕ} (hD : minSampleCount γ δ < (D : ℝ)) :
    (1 - δ) ^ D < γ :=
  (minSampleCount_lt_iff hγ hδ D).mp hD

/-- For `0 < γ`, `δ ∈ (0, 1)`, and `D : ℕ`, `D ≤ minSampleCount γ δ` if and only if
`γ ≤ (1 - δ) ^ D`. -/
theorem le_minSampleCount_iff {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (D : ℕ) :
    (D : ℝ) ≤ minSampleCount γ δ ↔ γ ≤ (1 - δ) ^ D := by
  rw [← not_lt, minSampleCount_lt_iff hγ hδ D, not_lt]

/-! ### Natural-number binomial quantile rank -/

/-- Natural-number `γ`-quantile of `Bin(D, δ)`, clamping `δ` into `unitInterval` and taking the
natural-number floor of the real-cast binomial quantile. -/
@[expose] noncomputable def binomialQuantileNat (D : ℕ) (δ γ : ℝ) : ℕ :=
  let p : unitInterval :=
    ⟨max 0 (min 1 δ), le_max_left 0 _, max_le zero_le_one (min_le_left 1 δ)⟩
  ⌊(MeasureTheory.Measure.map Nat.cast (ProbabilityTheory.binomial D p)).quantile γ⌋₊

/-- Definitional unfolding of `Statistics.binomialQuantileNat`. -/
theorem binomialQuantileNat_def (D : ℕ) (δ γ : ℝ) :
    binomialQuantileNat D δ γ =
      ⌊(MeasureTheory.Measure.map Nat.cast
        (ProbabilityTheory.binomial D
          ⟨max 0 (min 1 δ), le_max_left 0 _, max_le zero_le_one (min_le_left 1 δ)⟩)).quantile γ⌋₊ :=
  rfl

private lemma clampUnitInterval_eq_of_mem_Icc {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    (⟨max 0 (min 1 δ), le_max_left 0 _, max_le zero_le_one (min_le_left 1 δ)⟩ : unitInterval) =
      ⟨δ, hδ.1, hδ.2⟩ :=
  Subtype.ext (by simp only [min_eq_right hδ.2, max_eq_right hδ.1])

/-- For a probability parameter `p : unitInterval`, `binomialQuantileNat D p γ` is the natural
floor of the real-cast binomial quantile `Bin(ℝ, D, p).quantile γ`. -/
theorem binomialQuantileNat_coe (D : ℕ) (p : unitInterval) (γ : ℝ) :
    binomialQuantileNat D (p : ℝ) γ = ⌊Bin(ℝ, D, p).quantile γ⌋₊ := by
  rw [binomialQuantileNat_def, clampUnitInterval_eq_of_mem_Icc p.property]

/-- For interior parameters `δ ∈ (0, 1)` and `γ ∈ (0, 1)`, the real-cast binomial quantile at
level `γ` equals `(binomialQuantileNat D δ γ : ℝ)`. -/
theorem quantile_map_cast_binomial_eq (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Bin(ℝ, D, ⟨δ, hδ.1.le, hδ.2.le⟩).quantile γ = (binomialQuantileNat D δ γ : ℝ) := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  change Bin(ℝ, D, p).quantile γ = (binomialQuantileNat D (p : ℝ) γ : ℝ)
  rw [binomialQuantileNat_coe]
  exact Measure.quantile_map_natCast_eq_floor Bin(D, p) hγ

/-- When `δ ∈ (0, 1)` and `γ ∈ (0, 1)`, `binomialQuantileNat D δ γ = 0` if and only if
`γ ≤ (1 - δ) ^ D`. -/
theorem binomialQuantileNat_eq_zero_iff (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    binomialQuantileNat D δ γ = 0 ↔ γ ≤ (1 - δ) ^ D := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  rw [← Nat.cast_inj (R := ℝ), ← quantile_map_cast_binomial_eq D hδ hγ, Nat.cast_zero]
  exact TauCeti.Probability.quantile_map_cast_binomial_eq_zero_iff (p := p) hγ

/-- When `δ ∈ (0, 1)`, `γ ∈ (0, 1)`, and `minSampleCount γ δ < D`, the binomial quantile
`binomialQuantileNat D δ γ` is at least `1`. -/
theorem one_le_binomialQuantileNat (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hD : minSampleCount γ δ < (D : ℝ)) :
    1 ≤ binomialQuantileNat D δ γ := by
  by_contra hlt
  have hzero : binomialQuantileNat D δ γ = 0 := by omega
  have hle : γ ≤ (1 - δ) ^ D := (binomialQuantileNat_eq_zero_iff D hδ hγ).mp hzero
  exact not_lt_of_ge hle (pow_one_sub_lt_of_minSampleCount_lt hγ.1 hδ hD)

/-- For interior parameters `δ ∈ (0, 1)` and `γ ∈ (0, 1)`, `binomialQuantileNat D δ γ ≤ D`. -/
theorem binomialQuantileNat_le (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    binomialQuantileNat D δ γ ≤ D := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  change binomialQuantileNat D (p : ℝ) γ ≤ D
  rw [binomialQuantileNat_coe]
  have hleast := Measure.isLeast_quantile_map_natCast Bin(D, p) hγ
  refine hleast.2 ?_
  rw [Set.mem_ofPred_eq, TauCeti.Probability.binomial_real_Iic, ite_eq_left le_rfl]
  exact hγ.2.le

/-- When `δ ∈ (0, 1)`, `γ ∈ (0, 1)`, and `minSampleCount γ δ < D`, the zero-based order-statistic
index `binomialQuantileNat D δ γ - 1` is strictly less than `D`. -/
theorem binomialQuantileNat_sub_one_lt (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hD : minSampleCount γ δ < (D : ℝ)) :
    binomialQuantileNat D δ γ - 1 < D := by
  have h1 := one_le_binomialQuantileNat D hδ hγ hD
  have h2 := binomialQuantileNat_le D hδ hγ
  omega

/-- Characterization of `binomialQuantileNat D δ γ = m + 1` via adjacent binomial cumulative
masses for interior `δ, γ ∈ (0, 1)`. -/
theorem binomialQuantileNat_eq_succ_iff (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    binomialQuantileNat D δ γ = m + 1 ↔
      Bin(D, ⟨δ, hδ.1.le, hδ.2.le⟩).real (Set.Iic m) < γ ∧
        γ ≤ Bin(D, ⟨δ, hδ.1.le, hδ.2.le⟩).real (Set.Iic (m + 1)) := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  rw [← Nat.cast_inj (R := ℝ), ← quantile_map_cast_binomial_eq D hδ hγ]
  exact Measure.quantile_map_natCast_eq_succ_iff Bin(D, p) hγ m

/-- When `δ ∈ (0, 1)`, `γ ∈ (0, 1)`, and `minSampleCount γ δ < D`, the binomial cumulative
probability up to `binomialQuantileNat D δ γ - 1` is strictly less than `γ`. -/
theorem binomial_real_Iic_binomialQuantileNat_sub_one_lt (D : ℕ) {δ γ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : minSampleCount γ δ < (D : ℝ)) :
    Bin(D, ⟨δ, hδ.1.le, hδ.2.le⟩).real (Set.Iic (binomialQuantileNat D δ γ - 1)) < γ := by
  have hk1 : 1 ≤ binomialQuantileNat D δ γ := one_le_binomialQuantileNat D hδ hγ hD
  have hsucc : binomialQuantileNat D δ γ = (binomialQuantileNat D δ γ - 1) + 1 :=
    (Nat.sub_add_cancel hk1).symm
  exact ((binomialQuantileNat_eq_succ_iff D hδ hγ (binomialQuantileNat D δ γ - 1)).mp hsucc).1

/-- For interior parameters `δ ∈ (0, 1)` and `γ ∈ (0, 1)`, the binomial cumulative probability
up to `binomialQuantileNat D δ γ` is at least `γ`. -/
theorem le_binomial_real_Iic_binomialQuantileNat (D : ℕ) {δ γ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    γ ≤ Bin(D, ⟨δ, hδ.1.le, hδ.2.le⟩).real (Set.Iic (binomialQuantileNat D δ γ)) := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  change γ ≤ Bin(D, p).real (Set.Iic (binomialQuantileNat D (p : ℝ) γ))
  rw [binomialQuantileNat_coe]
  exact (Measure.isLeast_quantile_map_natCast Bin(D, p) hγ).1

private lemma binomial_real_Iic_one (D : ℕ) (p : unitInterval) :
    Bin(D, p).real (Set.Iic 1) =
      (1 - (p : ℝ)) ^ D + (D : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (D - 1) := by
  have hsplit : (Set.Iic (1 : ℕ) : Set ℕ) = ({0} : Set ℕ) ∪ {1} := by
    ext j
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [hsplit, measureReal_union (by simp) .of_discrete, binomial_real_zero,
    binomial_real_singleton, Nat.choose_one_right, pow_one]

/-- Exact characterization of `binomialQuantileNat D δ γ = 1` for interior parameters
`δ, γ ∈ (0, 1)`. -/
theorem binomialQuantileNat_eq_one_iff (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    binomialQuantileNat D δ γ = 1 ↔
      (1 - δ) ^ D < γ ∧ γ ≤ (1 - δ) ^ D + (D : ℝ) * δ * (1 - δ) ^ (D - 1) := by
  let p : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  have hiic0 : (Set.Iic (0 : ℕ) : Set ℕ) = {0} := by ext j; simp
  rw [binomialQuantileNat_eq_succ_iff D hδ hγ 0]
  change Bin(D, p).real (Set.Iic 0) < γ ∧ γ ≤ Bin(D, p).real (Set.Iic 1) ↔ _
  rw [hiic0, binomial_real_zero, binomial_real_Iic_one]

/-- Sufficient condition for `binomialQuantileNat D δ γ = 1` when `δ, γ ∈ (0, 1)`. -/
theorem binomialQuantileNat_eq_one (D : ℕ) {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlow : (1 - δ) ^ D < γ)
    (hhigh : γ ≤ (1 - δ) ^ D + (D : ℝ) * δ * (1 - δ) ^ (D - 1)) :
    binomialQuantileNat D δ γ = 1 :=
  (binomialQuantileNat_eq_one_iff D hδ hγ).mpr ⟨hlow, hhigh⟩

/-- For a single trial `D = 1` with `δ, γ ∈ (0, 1)`, `binomialQuantileNat 1 δ γ = 1` whenever
`1 - δ < γ`. -/
theorem binomialQuantileNat_one_eq_one {δ γ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hlow : 1 - δ < γ) :
    binomialQuantileNat 1 δ γ = 1 := by
  refine binomialQuantileNat_eq_one 1 hδ hγ (by simpa only [pow_one] using hlow) ?_
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, one_mul, mul_one, sub_add_cancel]
  exact hγ.2.le

/-! ### Finite-sample nonparametric order-statistic quantile confidence bounds -/

private lemma measureReal_orderStatistic_le_eq_one_sub {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ : Measure ℝ} {D : ℕ} {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P) (k : Fin D) (q : ℝ) :
    P.real {ω | TauCeti.orderStatistic k (fun t ↦ Z t ω) ≤ q} =
      1 - Bin(D, ⟨cdf μ q, cdf_nonneg μ q, cdf_le_one μ q⟩).real (Set.Iic (k : ℕ)) := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := (hlaw ⟨0, Fin.pos k⟩).isProbabilityMeasure_iff.1 hP
  let p_q : unitInterval := ⟨cdf μ q, cdf_nonneg μ q, cdf_le_one μ q⟩
  have hord : P.real {ω | TauCeti.orderStatistic k (fun t ↦ Z t ω) ≤ q} =
      Bin(D, p_q).real {j : ℕ | (k : ℕ) + 1 ≤ j} := by
    rw [TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hindep hlaw k q]
    change ∑ j ∈ Finset.Icc ((k : ℕ) + 1) D,
        (D.choose j : ℝ) * (p_q : ℝ) ^ j * (1 - p_q) ^ (D - j) =
      Bin(D, p_q).real {j : ℕ | (k : ℕ) + 1 ≤ j}
    rw [TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p_q,
      TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p_q]
  have hcompl : ({j : ℕ | (k : ℕ) + 1 ≤ j} : Set ℕ) = (Set.Iic (k : ℕ))ᶜ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
    omega
  rw [hord, hcompl, measureReal_compl .of_discrete, probReal_univ]

/-- **Strict finite-sample nonparametric order-statistic quantile confidence bound**: for any
i.i.d. sample `Z : Fin D → Ω → ℝ` from a real law `μ`, interior levels `γ, δ ∈ (0, 1)`, and
`minSampleCount γ δ < D`, letting `k := binomialQuantileNat D δ γ`, the `(k - 1)`-th order
statistic satisfies `1 - γ < P.real {ω | TauCeti.orderStatistic ⟨k - 1, hk⟩ (fun t ↦ Z t ω) ≤
μ.quantile δ}`. -/
theorem lt_measureReal_orderStatistic_quantile
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : minSampleCount γ δ < (D : ℝ))
    (hk : binomialQuantileNat D δ γ - 1 < D :=
      binomialQuantileNat_sub_one_lt D hδ hγ hD) :
    1 - γ <
      P.real {ω | TauCeti.orderStatistic ⟨binomialQuantileNat D δ γ - 1, hk⟩
        (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  set k : ℕ := binomialQuantileNat D δ γ
  let p_q : unitInterval :=
    ⟨cdf μ (μ.quantile δ), cdf_nonneg μ (μ.quantile δ), cdf_le_one μ (μ.quantile δ)⟩
  let p_δ : unitInterval := ⟨δ, hδ.1.le, hδ.2.le⟩
  have hord := measureReal_orderStatistic_le_eq_one_sub hindep hlaw ⟨k - 1, hk⟩ (μ.quantile δ)
  have hp_le : p_δ ≤ p_q := Measure.le_cdf_quantile μ hδ.2
  have hcdf_le :
      Bin(D, p_q).real (Set.Iic (k - 1)) ≤ Bin(D, p_δ).real (Set.Iic (k - 1)) := by
    have h1 := Measure.cdf_map_natCast Bin(D, p_q) (Nat.cast_nonneg (k - 1))
    have h2 := Measure.cdf_map_natCast Bin(D, p_δ) (Nat.cast_nonneg (k - 1))
    rw [Nat.floor_natCast] at h1 h2
    rw [← h1, ← h2]
    exact TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob D hp_le ((k - 1 : ℕ) : ℝ)
  have htail_lt : Bin(D, p_δ).real (Set.Iic (k - 1)) < γ :=
    binomial_real_Iic_binomialQuantileNat_sub_one_lt D hδ hγ hD
  dsimp only at hord
  linarith

/-- **Strict finite-sample non-coverage bound**: under the hypotheses of
`Statistics.lt_measureReal_orderStatistic_quantile`, the event that the `(k - 1)`-th order
statistic strictly exceeds `μ.quantile δ` has probability strictly less than `γ`. -/
theorem measureReal_quantile_lt_orderStatistic_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : minSampleCount γ δ < (D : ℝ))
    (hk : binomialQuantileNat D δ γ - 1 < D :=
      binomialQuantileNat_sub_one_lt D hδ hγ hD) :
    P.real {ω | μ.quantile δ <
        TauCeti.orderStatistic ⟨binomialQuantileNat D δ γ - 1, hk⟩ (fun t ↦ Z t ω)} < γ := by
  let _ := mΩ
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let idx : Fin D := ⟨binomialQuantileNat D δ γ - 1, hk⟩
  have haemeas : AEMeasurable (fun ω ↦ TauCeti.orderStatistic idx (fun t ↦ Z t ω)) P :=
    (TauCeti.measurable_orderStatistic idx).comp_aemeasurable
      (AEMeasurable.of_eval fun t ↦ (hlaw t).aemeasurable)
  have hnull : NullMeasurableSet
      {ω | TauCeti.orderStatistic idx (fun t ↦ Z t ω) ≤ μ.quantile δ} P :=
    haemeas.nullMeasurable measurableSet_Iic
  have hcompl :
      {ω | μ.quantile δ < TauCeti.orderStatistic idx (fun t ↦ Z t ω)} =
        {ω | TauCeti.orderStatistic idx (fun t ↦ Z t ω) ≤ μ.quantile δ}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, measureReal_def, measure_compl₀ hnull (measure_ne_top P _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def]
  linarith [lt_measureReal_orderStatistic_quantile hindep hlaw hγ hδ hD hk]

/-- **Nonparametric order-statistic quantile confidence bound**: for any i.i.d. sample
`Z : Fin D → Ω → ℝ` from a real law `μ`, interior levels `γ, δ ∈ (0, 1)`, and
`minSampleCount γ δ < D`, letting `k := binomialQuantileNat D δ γ`, we have
`1 - γ ≤ P.real {ω | TauCeti.orderStatistic ⟨k - 1, hk⟩ (fun t ↦ Z t ω) ≤ μ.quantile δ}`. -/
theorem orderStatistic_quantile_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : minSampleCount γ δ < (D : ℝ))
    (hk : binomialQuantileNat D δ γ - 1 < D :=
      binomialQuantileNat_sub_one_lt D hδ hγ hD) :
    1 - γ ≤
      P.real {ω | TauCeti.orderStatistic ⟨binomialQuantileNat D δ γ - 1, hk⟩
        (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  exact le_of_lt (lt_measureReal_orderStatistic_quantile hindep hlaw hγ hδ hD hk)

/-! ### Minimum order-statistic specialization -/

/-- **Strict minimum order-statistic quantile confidence bound**: for any nonempty i.i.d. sample
`Z : Fin D → Ω → ℝ` (`[NeZero D]`) and interior levels `γ, δ ∈ (0, 1)` satisfying
`(1 - δ) ^ D < γ`, the sample minimum satisfies
`1 - γ < P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ}`. -/
theorem lt_measureReal_min_orderStatistic_quantile
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} [NeZero D] {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : (1 - δ) ^ D < γ) :
    1 - γ <
      P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hD : minSampleCount γ δ < (D : ℝ) := (minSampleCount_lt_iff hγ.1 hδ D).mpr hpow
  have hk : binomialQuantileNat D δ γ - 1 < D := binomialQuantileNat_sub_one_lt D hδ hγ hD
  have hlt := lt_measureReal_orderStatistic_quantile hindep hlaw hγ hδ hD hk
  have hsub :
      {ω | TauCeti.orderStatistic ⟨binomialQuantileNat D δ γ - 1, hk⟩
        (fun t ↦ Z t ω) ≤ μ.quantile δ} ⊆
      {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← TauCeti.orderStatistic_zero (fun t ↦ Z t ω), TauCeti.orderStatistic_def]
    rw [TauCeti.orderStatistic_def] at hω
    exact (Tuple.monotone_sort (fun t ↦ Z t ω) (Fin.zero_le _)).trans hω
  exact hlt.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))

/-- **Minimum order-statistic quantile confidence bound**: for any nonempty i.i.d. sample
`Z : Fin D → Ω → ℝ` (`[NeZero D]`) and interior levels `γ, δ ∈ (0, 1)` satisfying
`(1 - δ) ^ D < γ`, the sample minimum satisfies
`1 - γ ≤ P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ}`. -/
theorem min_orderStatistic_quantile_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} [NeZero D] {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : (1 - δ) ^ D < γ) :
    1 - γ ≤
      P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  exact le_of_lt (lt_measureReal_min_orderStatistic_quantile hindep hlaw hγ hδ hpow)

/-- Explicit positivity-hypothesis form `0 < D` of
`Statistics.min_orderStatistic_quantile_confidence`. -/
theorem min_orderStatistic_quantile_confidence_of_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hD : 0 < D) (hpow : (1 - δ) ^ D < γ) :
    1 - γ ≤
      P.real {ω | Finset.univ.inf' (@Finset.univ_nonempty (Fin D) _ (Fin.pos_iff_nonempty.mp hD))
        (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  have : NeZero D := ⟨hD.ne'⟩
  exact min_orderStatistic_quantile_confidence hindep hlaw hγ hδ hpow

/-- Joint unit-rank and minimum order-statistic confidence statement when `γ` lies in the
unit-rank regime `(1 - δ) ^ D < γ ≤ (1 - δ) ^ D + (D : ℝ) * δ * (1 - δ) ^ (D - 1)`. -/
theorem binomialQuantileNat_eq_one_and_min_orderStatistic_confidence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}
    {D : ℕ} [NeZero D] {Z : Fin D → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun Z P)
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (Z t) μ P)
    {γ δ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hpow : (1 - δ) ^ D < γ)
    (hhigh : γ ≤ (1 - δ) ^ D + (D : ℝ) * δ * (1 - δ) ^ (D - 1)) :
    binomialQuantileNat D δ γ = 1 ∧
      1 - γ ≤
        P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile δ} := by
  let _ := mΩ
  exact ⟨binomialQuantileNat_eq_one D hδ hγ hpow hhigh,
    min_orderStatistic_quantile_confidence hindep hlaw hγ hδ hpow⟩

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Exact threshold evaluation: `minSampleCount (1 / 2) (1 / 2) = 1`. -/
theorem minSampleCount_half_half : minSampleCount (1 / 2) (1 / 2) = 1 := by
  rw [minSampleCount_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]

/-- For `γ = 1 / 2` and `δ = 1 / 2`, `D = 2` strictly exceeds `minSampleCount (1 / 2) (1 / 2)`. -/
theorem minSampleCount_half_half_lt_two : minSampleCount (1 / 2) (1 / 2) < ((2 : ℕ) : ℝ) := by
  rw [minSampleCount_half_half]
  norm_num

/-- Two-trial binomial quantile witness: `binomialQuantileNat 2 (1 / 2) (1 / 2) = 1`. -/
theorem binomialQuantileNat_two_half_half : binomialQuantileNat 2 (1 / 2) (1 / 2) = 1 := by
  refine binomialQuantileNat_eq_one 2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)

/-- Boundary sharpness at `D = 1`: `D = 1` does not strictly exceed
`minSampleCount (1 / 2) (1 / 2) = 1`. -/
theorem not_minSampleCount_half_half_lt_one :
    ¬ minSampleCount (1 / 2) (1 / 2) < ((1 : ℕ) : ℝ) := by
  rw [minSampleCount_half_half]
  norm_num

/-- Single-trial binomial quantile witness: `binomialQuantileNat 1 (1 / 2) (1 / 2) = 0`. -/
theorem binomialQuantileNat_one_half_half : binomialQuantileNat 1 (1 / 2) (1 / 2) = 0 := by
  rw [binomialQuantileNat_eq_zero_iff 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Upper unit-rank sharpness witness at `D = 2, δ = 1 / 2, γ = 7 / 8`: here
`(1 - 1 / 2) ^ 2 = 1 / 4 < 7 / 8`, yet `binomialQuantileNat 2 (1 / 2) (7 / 8) = 2` because
`Bin(2, 1 / 2).real (Set.Iic 1) = 3 / 4 < 7 / 8`. -/
theorem binomialQuantileNat_two_half_seven_eighths :
    binomialQuantileNat 2 (1 / 2) (7 / 8) = 2 := by
  have hδ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : (7 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let p : unitInterval := ⟨1 / 2, hδ.1.le, hδ.2.le⟩
  rw [binomialQuantileNat_eq_succ_iff 2 hδ hγ 1]
  change Bin(2, p).real (Set.Iic 1) < (7 / 8 : ℝ) ∧ (7 / 8 : ℝ) ≤ Bin(2, p).real (Set.Iic 2)
  refine ⟨?_, ?_⟩
  · rw [binomial_real_Iic_one]
    norm_num [p]
  · rw [TauCeti.Probability.binomial_real_Iic, ite_eq_left le_rfl]
    norm_num

/-- The `(1 / 2)`-quantile of a fair Bernoulli law `Ber((1 : ℝ), 0, ⟨1 / 2, ...⟩)` equals `0`. -/
theorem bernoulliHalf_quantile_half :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (Ber((1 : ℝ), 0, p)).quantile (1 / 2) = 0 := by
  intro p
  have hle0 : (Ber((1 : ℝ), 0, p)).quantile (1 / 2) ≤ 0 := by
    rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real,
      bernoulliMeasure_real_apply_of_notMem_of_mem p measurableSet_Iic
        (by norm_num) (by norm_num)]
    norm_num [p]
  have h0le : 0 ≤ (Ber((1 : ℝ), 0, p)).quantile (1 / 2) := by
    by_contra hlt
    have hlt' : (Ber((1 : ℝ), 0, p)).quantile (1 / 2) < 0 := not_le.mp hlt
    have hcdf := (Measure.quantile_le_iff (Ber((1 : ℝ), 0, p)) (by norm_num) (by norm_num)).mp
      (le_rfl : (Ber((1 : ℝ), 0, p)).quantile (1 / 2) ≤ _)
    rw [cdf_eq_real, bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Iic
      (not_le.mpr (hlt'.trans zero_lt_one)) (not_le.mpr hlt')] at hcdf
    norm_num at hcdf
  exact le_antisymm hle0 h0le

private lemma iIndepFun_hasLaw_pi_condBernoulli {D : ℕ} (p : unitInterval) :
    let P : Measure (Fin D → Bool) := Measure.pi fun _ : Fin D ↦ Ber(true, false, p)
    let Z : Fin D → (Fin D → Bool) → ℝ := fun t ω ↦ cond (ω t) 1 0
    let μ : Measure ℝ := Ber((1 : ℝ), 0, p)
    ProbabilityTheory.iIndepFun Z P ∧ ∀ t : Fin D, ProbabilityTheory.HasLaw (Z t) μ P := by
  intro P Z μ
  let φ : Bool → ℝ := fun b ↦ cond b 1 0
  refine ⟨?_, fun t ↦ ?_⟩
  · exact (iIndepFun_pi (μ := fun _ : Fin D ↦ Ber(true, false, p)) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ φ) (fun _ ↦ Measurable.of_discrete)
  · exact (⟨Measurable.of_discrete.aemeasurable, by
      simp only [φ, μ, map_bernoulliMeasure, Bool.cond_true, Bool.cond_false]⟩ :
      HasLaw φ μ Ber(true, false, p)).comp
      (measurePreserving_eval (fun _ : Fin D ↦ Ber(true, false, p)) t).hasLaw

/-- Concrete non-vacuity witness on `Fin 2 → Bool` with fair i.i.d. Bernoulli(1 / 2) variables:
`(1 - 1 / 2) ^ 2 = 1 / 4 < 1 / 2`, `binomialQuantileNat 2 (1 / 2) (1 / 2) = 1`, and the exact
coverage probability of `Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile (1 / 2)`
is `3 / 4`, strictly exceeding `1 - 1 / 2 = 1 / 2`. -/
theorem twoTrialBernoulli_quantile_confidence_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Ber(true, false, p)
    let Z : Fin 2 → (Fin 2 → Bool) → ℝ := fun t ω ↦ cond (ω t) 1 0
    let μ : Measure ℝ := Ber((1 : ℝ), 0, p)
    (1 - (1 / 2 : ℝ)) ^ 2 < 1 / 2 ∧
      binomialQuantileNat 2 (1 / 2) (1 / 2) = 1 ∧
      P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile (1 / 2)} =
        3 / 4 ∧
      1 - (1 / 2 : ℝ) ≤
        P.real
          {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile (1 / 2)} := by
  intro p P Z μ
  have hpow : (1 - (1 / 2 : ℝ)) ^ 2 < 1 / 2 := by norm_num
  obtain ⟨hindep, hlaw⟩ := iIndepFun_hasLaw_pi_condBernoulli (D := 2) p
  have hconf := min_orderStatistic_quantile_confidence hindep hlaw
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) hpow
  have hq_eq : μ.quantile (1 / 2) = 0 := bernoulliHalf_quantile_half
  have hset :
      {ω : Fin 2 → Bool | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤
        μ.quantile (1 / 2)} =
      (Set.univ.pi fun _ : Fin 2 ↦ ({true} : Set Bool))ᶜ := by
    ext ω
    rw [hq_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_singleton_iff, true_implies, not_forall, Finset.inf'_le_iff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, fun htrue ↦ ?_⟩
      simp only [Z, htrue, Bool.cond_true] at ht
      norm_num at ht
    · rintro ⟨t, ht⟩
      have hfalse : ω t = false := Bool.eq_false_iff.mpr ht
      exact ⟨t, by simp only [Z, hfalse, Bool.cond_false, le_refl]⟩
  have hmeas_pi : MeasurableSet (Set.univ.pi fun _ : Fin 2 ↦ ({true} : Set Bool)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton true
  have hpi_real :
      P.real (Set.univ.pi fun _ : Fin 2 ↦ ({true} : Set Bool)) = 1 / 4 := by
    rw [measureReal_def, Measure.pi_pi]
    simp only [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide : false ≠ true)]
    norm_num [p]
  have hcov :
      P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun t ↦ Z t ω) ≤ μ.quantile (1 / 2)} =
        3 / 4 := by
    rw [hset, measureReal_compl hmeas_pi, probReal_univ, hpi_real]
    norm_num
  exact ⟨hpow, binomialQuantileNat_two_half_half, hcov, hconf⟩

/-- Single-trial boundary witness on `Fin 1 → Bool` with fair Bernoulli(1 / 2) law: at
`D = 1, δ = 1 / 2, γ = 1 / 2`, we have `minSampleCount (1 / 2) (1 / 2) = 1`,
`binomialQuantileNat 1 (1 / 2) (1 / 2) = 0`, and exact coverage
`P.real {ω | Z 0 ω ≤ μ.quantile (1 / 2)} = 1 / 2 = 1 - γ`. -/
theorem oneTrialBernoulli_boundary_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 1 → Bool) := Measure.pi fun _ : Fin 1 ↦ Ber(true, false, p)
    let Z : Fin 1 → (Fin 1 → Bool) → ℝ := fun t ω ↦ cond (ω t) 1 0
    let μ : Measure ℝ := Ber((1 : ℝ), 0, p)
    minSampleCount (1 / 2) (1 / 2) = 1 ∧
      binomialQuantileNat 1 (1 / 2) (1 / 2) = 0 ∧
      P.real {ω | Z 0 ω ≤ μ.quantile (1 / 2)} = 1 / 2 := by
  intro p P Z μ
  have hq_eq : μ.quantile (1 / 2) = 0 := bernoulliHalf_quantile_half
  have hset :
      {ω : Fin 1 → Bool | Z 0 ω ≤ μ.quantile (1 / 2)} =
      Set.univ.pi fun _ : Fin 1 ↦ ({false} : Set Bool) := by
    ext ω
    rw [hq_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies]
    constructor
    · intro hle t
      rw [Fin.eq_zero t]
      cases h : ω 0
      · rfl
      · simp only [Z, h, Bool.cond_true] at hle
        norm_num at hle
    · intro hfalse
      simp only [Z, hfalse 0, Bool.cond_false, le_refl]
  have hcov : P.real {ω | Z 0 ω ≤ μ.quantile (1 / 2)} = 1 / 2 := by
    rw [hset, measureReal_def, Measure.pi_pi]
    simp only [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by decide : true ≠ false) rfl]
    norm_num [p]
  exact ⟨minSampleCount_half_half, binomialQuantileNat_one_half_half, hcov⟩

end Statistics
