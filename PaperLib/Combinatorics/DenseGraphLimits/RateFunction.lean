module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Compact
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Pullback.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.StandardBorelModel.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Graphon Relative-Entropy Rate Functionals

This module develops the relative-entropy rate functionals governing Chatterjee--Varadhan large
deviations of binomial random graphs `G(n, p)` in the cut-metric topology on graphon space:

1. **Pointwise Bernoulli rate** (`bernoulliRate`): scaled binary relative entropy
   `I_p(u) = (1 / 2) * (-h(u) - u * log p - (1 - u) * log (1 - p))`, its continuity, strict
   convexity on `[0, 1]`, unique zero at `u = p`, endpoint bound, `p = 1 / 2` specialization, and
   the exact non-asymptotic Chernoff--Sanov binomial tail bound
   `(N.choose m) * p ^ m * (1 - p) ^ (N - m) ≤ exp (-2 * N * I_p(m / N))`.
2. **Graphon relative-entropy rate** (`graphonRate`): product-space integral
   `I_p(W) = ∫ I_p(W(x, y)) d(μ ⊗ μ)`, its invariance under almost-everywhere equality and
   measure-preserving pullbacks, characterization of `I_p(W) = 0`, and block-average monotonicity
   `I_p(W_P) ≤ I_p(W)` along measurable finite partitions `P`.
3. **Cut-distance lower semicontinuity and good rate function** (`graphonRateOnSpace`,
   `graphonRateENNReal`): canonical refining block-average convergence, quantitative cross-carrier
   cut-distance lower semicontinuity, cut-distance zero invariance, descent to `GraphonSpace Ω μ`,
   and compactness of sublevel sets on `GraphonSpaceI` (`isGoodRateFunction_graphonRateENNReal`).
4. **Relative entropy of sampled `W`-random graphs** (`klDiv_sampleGraph_binomialRandom_le`,
   `measureReal_pos_and_mul_log_le_of_klDiv_le`): convexity and Boolean-cube additivity bounding
   `klDiv (sampleGraph W n) (SimpleGraph.binomialRandom (Fin n) p)` by `n * (n - 1) * I_p(W)`,
   together with the two-atom Kullback--Leibler event lower bound on finite probability spaces.

## Main declarations

- `TauCeti.DenseGraphLimits.bernoulliRate`,
  `TauCeti.DenseGraphLimits.strictConvexOn_bernoulliRate`,
  `TauCeti.DenseGraphLimits.bernoulliRate_eq_zero_iff`,
  `TauCeti.DenseGraphLimits.binomial_le_exp_neg_two_mul_bernoulliRate`: pointwise Bernoulli rate,
  strict convexity on `[0, 1]`, unique root at `p`, and binomial tail inequality.
- `TauCeti.DenseGraphLimits.graphonRate`, `TauCeti.DenseGraphLimits.graphonRate_comap`,
  `TauCeti.DenseGraphLimits.graphonRate_eq_zero_iff`,
  `TauCeti.DenseGraphLimits.graphonRate_stepGraphonAvg_le`: graphon relative-entropy rate, pullback
  invariance, characterization of vanishing rate, and block-average monotonicity.
- `TauCeti.DenseGraphLimits.tendsto_graphonRate_countableStepGraphonAvg`,
  `TauCeti.DenseGraphLimits.exists_pos_forall_cutDist_lt_graphonRate_sub_le`,
  `TauCeti.DenseGraphLimits.graphonRate_le_liminf_of_tendsto_cutDist`,
  `TauCeti.DenseGraphLimits.graphonRate_eq_of_cutDist_eq_zero`: `L¹` block-average convergence,
  quantitative cross-carrier lower semicontinuity, and cut-distance invariance.
- `TauCeti.DenseGraphLimits.graphonRateOnSpace`, `TauCeti.DenseGraphLimits.graphonRateENNReal`,
  `TauCeti.DenseGraphLimits.lowerSemicontinuous_graphonRateOnSpace`,
  `TauCeti.DenseGraphLimits.lowerSemicontinuous_graphonRateENNReal`,
  `TauCeti.DenseGraphLimits.isGoodRateFunction_graphonRateENNReal`,
  `TauCeti.DenseGraphLimits.graphonRateENNReal_eq_zero_iff`: quotient rate functionals, lower
  semicontinuity, good rate function property on `GraphonSpaceI`, and unique zero at `[W_p]`.
- `TauCeti.DenseGraphLimits.klDiv_sampleGraph_binomialRandom_le`,
  `TauCeti.DenseGraphLimits.klDiv_sampleGraph_binomialRandom_le_sq`,
  `TauCeti.DenseGraphLimits.measureReal_pos_and_mul_log_le_of_klDiv_le`: KL divergence bound for
  sampled `W`-random graphs against `G(n, p)` and two-atom KL event lower bound.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set

open scoped ENNReal Topology unitInterval

namespace TauCeti

namespace DenseGraphLimits

/-! ### 1. Pointwise Bernoulli relative-entropy rate -/

section BernoulliRate

/-- The **pointwise Bernoulli relative-entropy rate** `I_p(u)` (scaled by the unordered-pair factor
`1 / 2`), defined by `(1 / 2) * (-Real.binEntropy u - u * Real.log p - (1 - u) * Real.log (1 - p))`.
-/
def bernoulliRate (p u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-Real.binEntropy u - u * Real.log p - (1 - u) * Real.log (1 - p))

/-- Definitional unfolding of `bernoulliRate`. -/
theorem bernoulliRate_def (p u : ℝ) :
    bernoulliRate p u =
      (1 / 2 : ℝ) * (-Real.binEntropy u - u * Real.log p - (1 - u) * Real.log (1 - p)) := by
  rfl

/-- At `u = 0`, `bernoulliRate p 0 = -(1 / 2) * Real.log (1 - p)`. -/
@[simp, grind =]
theorem bernoulliRate_zero_right (p : ℝ) :
    bernoulliRate p 0 = -(1 / 2 : ℝ) * Real.log (1 - p) := by
  simp [bernoulliRate]

/-- At `u = 1`, `bernoulliRate p 1 = -(1 / 2) * Real.log p`. -/
@[simp, grind =]
theorem bernoulliRate_one_right (p : ℝ) :
    bernoulliRate p 1 = -(1 / 2 : ℝ) * Real.log p := by
  simp [bernoulliRate]

/-- On the open unit interval `u, p ∈ (0, 1)`, `bernoulliRate p u` equals the relative-entropy
log-ratio `(1 / 2) * (u * log (u / p) + (1 - u) * log ((1 - u) / (1 - p)))`. -/
theorem bernoulliRate_apply_of_mem_Ioo {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1) :
    bernoulliRate p u =
      (1 / 2 : ℝ) * (u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p))) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  have hu0 : u ≠ 0 := hu.1.ne'
  have hu1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
  rw [bernoulliRate_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
    Real.log_div hu0 hp0, Real.log_div hu1 hp1]
  ring

/-- On the closed unit interval `u ∈ [0, 1]` with `p ∈ (0, 1)`, `bernoulliRate p u` agrees with
`(1 / 2) * (u * log (u / p) + (1 - u) * log ((1 - u) / (1 - p)))` under `0 * log 0 = 0`. -/
theorem bernoulliRate_apply_of_mem_Icc {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc 0 1) :
    bernoulliRate p u =
      (1 / 2 : ℝ) * (u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p))) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [Real.log_inv]
  rcases hu.2.eq_or_lt with rfl | hu1
  · simp [Real.log_inv]
  exact bernoulliRate_apply_of_mem_Ioo hp ⟨hu0, hu1⟩

/-- For `p ∈ (0, 1)`, the Bernoulli rate vanishes at `u = p`. -/
theorem bernoulliRate_self {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : bernoulliRate p p = 0 := by
  rw [bernoulliRate_apply_of_mem_Ioo hp hp, div_self hp.1.ne', div_self (sub_pos.2 hp.2).ne',
    Real.log_one]
  ring

/-- At `p = 2⁻¹`, `bernoulliRate 2⁻¹ u = 2⁻¹ * (Real.log 2 - Real.binEntropy u)`. -/
@[simp, grind =]
theorem bernoulliRate_inv_two (u : ℝ) :
    bernoulliRate (2⁻¹ : ℝ) u = (2⁻¹ : ℝ) * (Real.log 2 - Real.binEntropy u) := by
  have hsub : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  rw [bernoulliRate_def, hsub, Real.log_inv]
  ring

/-- At `p = 1 / 2`, `bernoulliRate (1 / 2) u = (1 / 2) * (Real.log 2 - Real.binEntropy u)`. -/
@[grind =]
theorem bernoulliRate_half (u : ℝ) :
    bernoulliRate (1 / 2 : ℝ) u = (1 / 2 : ℝ) * (Real.log 2 - Real.binEntropy u) := by
  simp [one_div]

/-- For every `p : ℝ`, `u ↦ bernoulliRate p u` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bernoulliRate (p : ℝ) : Continuous (bernoulliRate p) := by
  unfold bernoulliRate
  fun_prop

/-- For every `p : ℝ`, `u ↦ bernoulliRate p u` is continuous on `[0, 1]`. -/
theorem continuousOn_bernoulliRate (p : ℝ) : ContinuousOn (bernoulliRate p) (Set.Icc 0 1) :=
  (continuous_bernoulliRate p).continuousOn

/-- For every `p : ℝ`, `u ↦ bernoulliRate p u` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_bernoulliRate (p : ℝ) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (bernoulliRate p) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [bernoulliRate_def, smul_eq_mul] at h ⊢
  have hb' : b = 1 - a := by linarith
  subst hb'
  linarith

/-- For every `p : ℝ`, `u ↦ bernoulliRate p u` is convex on `[0, 1]`. -/
theorem convexOn_bernoulliRate (p : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (bernoulliRate p) :=
  (strictConvexOn_bernoulliRate p).convexOn

/-- For `p ∈ (0, 1)` and `u ∈ [0, 1]`, `0 ≤ bernoulliRate p u`. -/
theorem bernoulliRate_nonneg {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc 0 1) :
    0 ≤ bernoulliRate p u := by
  have h1 := Real.sub_le_mul_log_sub_mul_log hu.1 hp.1.le (fun h0 ↦ absurd h0 hp.1.ne')
  have h2 := Real.sub_le_mul_log_sub_mul_log (sub_nonneg.2 hu.2) (sub_pos.2 hp.2).le
    (fun h0 ↦ absurd h0 (sub_pos.2 hp.2).ne')
  rw [bernoulliRate_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  linarith

/-- For `p ∈ (0, 1)` and `u ∈ [0, 1]`, `bernoulliRate p u = 0` if and only if `u = p`. -/
theorem bernoulliRate_eq_zero_iff {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc 0 1) :
    bernoulliRate p u = 0 ↔ u = p := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hne
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
    have hmIcc : (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hu.1, hpIcc.1], by linarith [hu.2, hpIcc.2]⟩
    have hstrict := (strictConvexOn_bernoulliRate p).2 hu hpIcc hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, h0, bernoulliRate_self hp, mul_zero, add_zero] at hstrict
    linarith [bernoulliRate_nonneg hp hmIcc]
  · rintro rfl
    exact bernoulliRate_self hp

/-- For `p ∈ (0, 1)` and `u ∈ [0, 1]`, `bernoulliRate p u` is bounded above by its endpoint maximum
`(1 / 2) * max (-log p) (-log (1 - p))`. -/
theorem bernoulliRate_le_max {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Icc 0 1) :
    bernoulliRate p u ≤ (1 / 2 : ℝ) * max (-Real.log p) (-Real.log (1 - p)) := by
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [bernoulliRate_zero_right]
    linarith [le_max_right (-Real.log p) (-Real.log (1 - p))]
  rcases hu.2.eq_or_lt with rfl | hu1
  · rw [bernoulliRate_one_right]
    linarith [le_max_left (-Real.log p) (-Real.log (1 - p))]
  rw [bernoulliRate_apply_of_mem_Ioo hp ⟨hu0, hu1⟩]
  have hlog1 : Real.log (u / p) ≤ -Real.log p := by
    rw [← Real.log_inv]
    exact Real.log_le_log (div_pos hu0 hp.1)
      ((div_le_div_iff_of_pos_right hp.1).2 hu1.le |>.trans_eq (one_div p))
  have hlog2 : Real.log ((1 - u) / (1 - p)) ≤ -Real.log (1 - p) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (div_pos (sub_pos.2 hu1) (sub_pos.2 hp.2))
      ((div_le_div_iff_of_pos_right (sub_pos.2 hp.2)).2 (by linarith) |>.trans_eq (one_div _))
  have hm1 : u * Real.log (u / p) ≤ u * max (-Real.log p) (-Real.log (1 - p)) :=
    mul_le_mul_of_nonneg_left (hlog1.trans (le_max_left _ _)) hu0.le
  have hm2 : (1 - u) * Real.log ((1 - u) / (1 - p)) ≤
      (1 - u) * max (-Real.log p) (-Real.log (1 - p)) :=
    mul_le_mul_of_nonneg_left (hlog2.trans (le_max_right _ _)) (sub_pos.2 hu1).le
  linarith

/-- **Binomial relative-entropy tail bound**: for `p ∈ (0, 1)` and `m ≤ N`,
`(N.choose m) * p ^ m * (1 - p) ^ (N - m) ≤ exp (-2 * N * bernoulliRate p (m / N))`. -/
theorem binomial_le_exp_neg_two_mul_bernoulliRate {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {N m : ℕ}
    (hm : m ≤ N) :
    (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) ≤
      Real.exp (-2 * (N : ℝ) * bernoulliRate p ((m : ℝ) / (N : ℝ))) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · obtain rfl := Nat.eq_zero_of_le_zero hm
    simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
      Nat.cast_zero, zero_div, bernoulliRate_zero_right]
    have hexp : -2 * (N : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 - p)) =
        (N : ℝ) * Real.log (1 - p) := by ring
    rw [hexp, Real.exp_natCast_mul, Real.exp_log (sub_pos.2 hp.2)]
  rcases hm.eq_or_lt with rfl | hmN
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
      div_self hNpos.ne', bernoulliRate_one_right]
    have hexp : -2 * (m : ℝ) * (-(1 / 2 : ℝ) * Real.log p) = (m : ℝ) * Real.log p := by ring
    rw [hexp, Real.exp_natCast_mul, Real.exp_log hp.1]
  set q : ℝ := (m : ℝ) / (N : ℝ)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
  have hq : q ∈ Set.Ioo 0 1 :=
    ⟨div_pos hmpos hNpos, (div_lt_one hNpos).2 (Nat.cast_lt.2 hmN)⟩
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have hbinom : (N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) ≤ 1 := by
    have hterm : (N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) =
        q ^ m * (1 - q) ^ (N - m) * (N.choose m : ℝ) := by ring
    rw [hterm]
    calc q ^ m * (1 - q) ^ (N - m) * (N.choose m : ℝ)
        ≤ ∑ k ∈ Finset.range (N + 1), q ^ k * (1 - q) ^ (N - k) * (N.choose k : ℝ) :=
          Finset.single_le_sum
            (f := fun k ↦ q ^ k * (1 - q) ^ (N - k) * (N.choose k : ℝ))
            (fun k _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
      _ = (q + (1 - q)) ^ N := (add_pow q (1 - q) N).symm
      _ = 1 := by simp
  have hpq_pos : 0 < p / q := div_pos hp.1 hq.1
  have hpq1_pos : 0 < (1 - p) / (1 - q) := div_pos (sub_pos.2 hp.2) hq1
  have hscale : (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) ≤
      (p / q) ^ m * ((1 - p) / (1 - q)) ^ (N - m) := by
    have hmul := mul_le_mul_of_nonneg_right hbinom
      (show 0 ≤ (p / q) ^ m * ((1 - p) / (1 - q)) ^ (N - m) by positivity)
    have hrewrite : (N.choose m : ℝ) * q ^ m * (1 - q) ^ (N - m) *
        ((p / q) ^ m * ((1 - p) / (1 - q)) ^ (N - m)) =
        (N.choose m : ℝ) * (q * (p / q)) ^ m * ((1 - q) * ((1 - p) / (1 - q))) ^ (N - m) := by
      rw [mul_pow, mul_pow]
      ring
    rw [hrewrite, mul_div_cancel₀ _ hq.1.ne', mul_div_cancel₀ _ hq1.ne', one_mul] at hmul
    exact hmul
  refine hscale.trans_eq ?_
  rw [← Real.exp_log (pow_pos hpq_pos m), ← Real.exp_log (pow_pos hpq1_pos (N - m)),
    ← Real.exp_add, Real.log_pow, Real.log_pow, Nat.cast_sub hm,
    bernoulliRate_apply_of_mem_Ioo hp hq]
  congr 1
  have hlog1 : Real.log (p / q) = -Real.log (q / p) := by
    rw [← Real.log_inv, inv_div]
  have hlog2 : Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog1, hlog2]
  dsimp only [q]
  field_simp [hNpos.ne']
  ring

end BernoulliRate

/-! ### 2. Graphon relative-entropy rate and block-average monotonicity -/

section GraphonRate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The **graphon relative-entropy rate** `I_p(W) = ∫ bernoulliRate p (W(x, y)) d(μ ⊗ μ)`. -/
def graphonRate (p : ℝ) (W : Graphon Ω μ) : ℝ :=
  ∫ z : Ω × Ω, bernoulliRate p (W z.1 z.2) ∂(μ.prod μ)

/-- Definitional unfolding of `graphonRate`. -/
theorem graphonRate_def (p : ℝ) (W : Graphon Ω μ) :
    graphonRate p W = ∫ z : Ω × Ω, bernoulliRate p (W z.1 z.2) ∂(μ.prod μ) := by
  rfl

/-- Pointwise composition of `bernoulliRate p` with any graphon is integrable on `μ.prod μ`. -/
theorem integrable_bernoulliRate_graphon (p : ℝ) (W : Graphon Ω μ) :
    Integrable (fun z : Ω × Ω ↦ bernoulliRate p (W z.1 z.2)) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_bernoulliRate p)
  exact (integrable_const C).mono'
    ((continuous_bernoulliRate p).measurable.comp W.measurable).aestronglyMeasurable
    (ae_of_all _ fun z ↦ hC (W z.1 z.2) (W.mem_Icc z.1 z.2))

/-- On a constant graphon `Graphon.const μ q`, `graphonRate p` evaluates to `bernoulliRate p q`. -/
@[simp, grind =]
theorem graphonRate_const (p : ℝ) (q : I) :
    graphonRate p (Graphon.const μ q) = bernoulliRate p q := by
  simp [graphonRate_def]

/-- For `p ∈ (0, 1)`, `graphonRate p` vanishes on the constant graphon `Graphon.const μ p`. -/
theorem graphonRate_const_self {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1) :
    graphonRate (p : ℝ) (Graphon.const μ p) = 0 := by
  rw [graphonRate_const, bernoulliRate_self hp]

/-- For `p ∈ (0, 1)`, `graphonRate p W` is nonnegative. -/
theorem graphonRate_nonneg {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (W : Graphon Ω μ) :
    0 ≤ graphonRate p W := by
  rw [graphonRate_def]
  exact integral_nonneg fun z ↦ bernoulliRate_nonneg hp (W.mem_Icc z.1 z.2)

/-- For `p ∈ (0, 1)`, `graphonRate p W ≤ (1 / 2) * max (-log p) (-log (1 - p))`. -/
theorem graphonRate_le_max {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (W : Graphon Ω μ) :
    graphonRate p W ≤ (1 / 2 : ℝ) * max (-Real.log p) (-Real.log (1 - p)) := by
  rw [graphonRate_def]
  simpa using integral_mono (integrable_bernoulliRate_graphon p W) (integrable_const _)
    fun z ↦ bernoulliRate_le_max hp (W.mem_Icc z.1 z.2)

/-- For `p ∈ (0, 1)`, `graphonRate p W = 0` if and only if `W = p` almost everywhere on `μ.prod μ`.
-/
theorem graphonRate_eq_zero_iff {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (W : Graphon Ω μ) :
    graphonRate p W = 0 ↔ (fun z : Ω × Ω ↦ W z.1 z.2) =ᵐ[μ.prod μ] fun _ ↦ p := by
  rw [graphonRate_def]
  exact (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun z : Ω × Ω ↦ bernoulliRate_nonneg hp (W.mem_Icc z.1 z.2))
    (integrable_bernoulliRate_graphon p W)).trans
    (Filter.eventually_congr
      (ae_of_all _ fun z : Ω × Ω ↦ bernoulliRate_eq_zero_iff hp (W.mem_Icc z.1 z.2)))

/-- Almost-everywhere equal graphons on `(Ω, μ)` have the same `graphonRate`. -/
theorem graphonRate_congr_ae {p : ℝ} {U W : Graphon Ω μ}
    (h : (fun z : Ω × Ω ↦ U z.1 z.2) =ᵐ[μ.prod μ] fun z ↦ W z.1 z.2) :
    graphonRate p U = graphonRate p W := by
  rw [graphonRate_def, graphonRate_def]
  exact integral_congr_ae (h.mono fun _ hz ↦ congrArg (bernoulliRate p) hz)

/-- Pulling a graphon back along a measure-preserving map leaves `graphonRate p` unchanged. -/
@[simp]
theorem graphonRate_comap {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (p : ℝ) (W : Graphon Ω μ) {f : Ω' → Ω}
    (hf : MeasurePreserving f ν μ) :
    graphonRate p (W.comap f hf.measurable ν) = graphonRate p W := by
  have hmeas : AEStronglyMeasurable (fun z : Ω × Ω ↦ bernoulliRate p (W z.1 z.2)) (μ.prod μ) :=
    ((continuous_bernoulliRate p).measurable.comp W.measurable).aestronglyMeasurable
  rw [graphonRate_def, graphonRate_def, ← (hf.prod hf).map_eq]
  simp only [Graphon.comap_apply]
  exact (integral_map (hf.prod hf).measurable.aemeasurable (by rwa [(hf.prod hf).map_eq])).symm

/-- **Block-average monotonicity**: averaging a graphon `W` over the rectangles of any measurable
finite partition `P` cannot increase `graphonRate p`. -/
theorem graphonRate_stepGraphonAvg_le (p : ℝ) (P : Finpartition (Set.univ : Set Ω))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (W : Graphon Ω μ) :
    graphonRate p (stepGraphonAvg P hP W) ≤ graphonRate p W := by
  rw [graphonRate_def, graphonRate_def,
    Finpartition.integral_eq_sum_parts μ P hP
      (integrable_bernoulliRate_graphon p (stepGraphonAvg P hP W)),
    Finpartition.integral_eq_sum_parts μ P hP (integrable_bernoulliRate_graphon p W)]
  refine Finset.sum_le_sum fun AB _ ↦ ?_
  set R : Set (Ω × Ω) := (AB.1 : Set Ω) ×ˢ (AB.2 : Set Ω)
  have hRm : MeasurableSet R := (hP AB.1 AB.1.property).prod (hP AB.2 AB.2.property)
  by_cases hR0 : (μ.prod μ) R = 0
  · simp [Measure.restrict_eq_zero.2 hR0]
  have hconst : ∫ z in R, bernoulliRate p (stepGraphonAvg P hP W z.1 z.2) ∂(μ.prod μ) =
      (μ.prod μ).real R * bernoulliRate p (⨍ w in R, W w.1 w.2 ∂(μ.prod μ)) := by
    calc ∫ z in R, bernoulliRate p (stepGraphonAvg P hP W z.1 z.2) ∂(μ.prod μ)
        = ∫ _z in R, bernoulliRate p (⨍ w in R, W w.1 w.2 ∂(μ.prod μ)) ∂(μ.prod μ) :=
          setIntegral_congr_fun hRm fun z hz ↦
            congrArg (bernoulliRate p) (stepGraphonAvg_apply P hP W hz.1 hz.2)
      _ = (μ.prod μ).real R * bernoulliRate p (⨍ w in R, W w.1 w.2 ∂(μ.prod μ)) := by
          rw [setIntegral_const, smul_eq_mul]
  have hjensen : bernoulliRate p (⨍ w in R, W w.1 w.2 ∂(μ.prod μ)) ≤
      ⨍ w in R, bernoulliRate p (W w.1 w.2) ∂(μ.prod μ) :=
    (convexOn_bernoulliRate p).map_set_average_le (continuousOn_bernoulliRate p) isClosed_Icc
      hR0 (measure_ne_top _ R) (ae_of_all _ fun z ↦ W.mem_Icc z.1 z.2)
      W.toSymmKernel.integrable_uncurry.integrableOn
      (integrable_bernoulliRate_graphon p W).integrableOn
  rw [hconst, ← smul_eq_mul, ← measure_smul_setAverage _ (measure_ne_top (μ.prod μ) R),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hjensen measureReal_nonneg

end GraphonRate

/-! ### 3. Cut-distance lower semicontinuity, descent, and good rate function -/

section LowerSemicontinuity

/-- Uniform carrier-independent bound on `|graphonRate p W|` for fixed `p : ℝ`. -/
theorem exists_nonneg_forall_abs_graphonRate_le.{u} (p : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (W : Graphon Ω μ), |graphonRate p W| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_bernoulliRate p)
  refine ⟨max C 0, le_max_right _ _, fun {Ω} _ {μ} _ W ↦ ?_⟩
  rw [graphonRate_def, ← Real.norm_eq_abs]
  calc ‖∫ z : Ω × Ω, bernoulliRate p (W z.1 z.2) ∂(μ.prod μ)‖
      ≤ ∫ z : Ω × Ω, ‖bernoulliRate p (W z.1 z.2)‖ ∂(μ.prod μ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z : Ω × Ω, max C 0 ∂(μ.prod μ) :=
        integral_mono (integrable_bernoulliRate_graphon p W).norm (integrable_const _) fun z ↦
          (hC (W z.1 z.2) (W.mem_Icc z.1 z.2)).trans (le_max_left _ _)
    _ = max C 0 := by simp

/-- Along the canonical refining finite partitions of a countably generated probability space,
`graphonRate p` of the block-average step graphons converges to `graphonRate p W`. -/
theorem tendsto_graphonRate_countableStepGraphonAvg {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ℝ) (W : Graphon Ω μ) :
    Tendsto (fun m ↦ graphonRate p (countableStepGraphonAvg W m)) atTop (𝓝 (graphonRate p W)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_bernoulliRate p)
  have hMpos : 0 < 2 * max C 0 + 1 := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_bernoulliRate p))
    (ε / 2) (half_pos hε)
  have hKpos : 0 < (2 * max C 0 + 1) / δ := div_pos hMpos hδ
  have hl1 : Tendsto (fun m ↦ (eLpNorm
      ((fun z : Ω × Ω ↦ countableStepGraphonAvg W m z.1 z.2) -
        fun z : Ω × Ω ↦ W z.1 z.2) 1 (μ.prod μ)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_countableStepGraphonAvg W)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hl1) ((ε / 2) / ((2 * max C 0 + 1) / δ))
    (div_pos (half_pos hε) hKpos)
  refine ⟨N, fun m hm ↦ ?_⟩
  let Wm := countableStepGraphonAvg W m
  have hpt (z : Ω × Ω) : |bernoulliRate p (Wm z.1 z.2) - bernoulliRate p (W z.1 z.2)| ≤
      ε / 2 + ((2 * max C 0 + 1) / δ) * |Wm z.1 z.2 - W z.1 z.2| := by
    by_cases hlt : |Wm z.1 z.2 - W z.1 z.2| < δ
    · have hd := huc (Wm z.1 z.2) (Wm.mem_Icc z.1 z.2) (W z.1 z.2) (W.mem_Icc z.1 z.2)
        (by simpa [Real.dist_eq] using hlt)
      rw [Real.dist_eq] at hd
      exact hd.le.trans (le_add_of_nonneg_right (mul_nonneg hKpos.le (abs_nonneg _)))
    · push Not at hlt
      have hb1 := (hC (Wm z.1 z.2) (Wm.mem_Icc z.1 z.2)).trans (le_max_left C 0)
      have hb2 := (hC (W z.1 z.2) (W.mem_Icc z.1 z.2)).trans (le_max_left C 0)
      rw [Real.norm_eq_abs] at hb1 hb2
      have hdiff : |bernoulliRate p (Wm z.1 z.2) - bernoulliRate p (W z.1 z.2)| ≤
          2 * max C 0 + 1 := by
        linarith [abs_sub (bernoulliRate p (Wm z.1 z.2)) (bernoulliRate p (W z.1 z.2))]
      have hmul : 2 * max C 0 + 1 ≤ ((2 * max C 0 + 1) / δ) * |Wm z.1 z.2 - W z.1 z.2| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hlt hMpos.le
      linarith
  have hdiff_int : Integrable (fun z : Ω × Ω ↦ |Wm z.1 z.2 - W z.1 z.2|) (μ.prod μ) :=
    (Wm.toSymmKernel - W.toSymmKernel).integrable_uncurry.abs
  have hl1_eq : (∫ z : Ω × Ω, |Wm z.1 z.2 - W z.1 z.2| ∂(μ.prod μ)) =
      (eLpNorm ((fun z : Ω × Ω ↦ Wm z.1 z.2) - fun z : Ω × Ω ↦ W z.1 z.2) 1
        (μ.prod μ)).toReal := by
    have hmeas : AEStronglyMeasurable
        ((fun z : Ω × Ω ↦ Wm z.1 z.2) - fun z : Ω × Ω ↦ W z.1 z.2) (μ.prod μ) :=
      (Wm.measurable.sub W.measurable).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← integral_norm_eq_lintegral_eNorm hmeas]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  have hN' : ∫ z : Ω × Ω, |Wm z.1 z.2 - W z.1 z.2| ∂(μ.prod μ) <
      (ε / 2) / ((2 * max C 0 + 1) / δ) := by
    have hNm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNm
    rwa [hl1_eq]
  rw [Real.dist_eq, graphonRate_def, graphonRate_def,
    ← integral_sub (integrable_bernoulliRate_graphon p Wm) (integrable_bernoulliRate_graphon p W),
    ← Real.norm_eq_abs]
  calc ‖∫ z : Ω × Ω, (bernoulliRate p (Wm z.1 z.2) - bernoulliRate p (W z.1 z.2)) ∂(μ.prod μ)‖
      ≤ ∫ z : Ω × Ω, ‖bernoulliRate p (Wm z.1 z.2) - bernoulliRate p (W z.1 z.2)‖ ∂(μ.prod μ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Ω × Ω, (ε / 2 + ((2 * max C 0 + 1) / δ) * |Wm z.1 z.2 - W z.1 z.2|) ∂(μ.prod μ) := by
        refine integral_mono
          ((integrable_bernoulliRate_graphon p Wm).sub (integrable_bernoulliRate_graphon p W)).norm
          ((integrable_const (ε / 2)).add (hdiff_int.const_mul _)) fun z ↦ ?_
        simpa only [Real.norm_eq_abs] using hpt z
    _ = ε / 2 + ((2 * max C 0 + 1) / δ) * ∫ z : Ω × Ω, |Wm z.1 z.2 - W z.1 z.2| ∂(μ.prod μ) := by
        rw [integral_add (integrable_const _) (hdiff_int.const_mul _), integral_const_mul]
        simp
    _ < ε / 2 + ((2 * max C 0 + 1) / δ) * ((ε / 2) / ((2 * max C 0 + 1) / δ)) := by
        gcongr
    _ = ε := by
        rw [mul_div_cancel₀ _ hKpos.ne', add_halves]

/-- Every graphon on `(Ω, μ)` admits a unit-interval model at cut distance `0` with identical
`graphonRate p`. -/
private theorem exists_unitInterval_cutDist_eq_zero_and_graphonRate_eq {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ℝ) (W : Graphon Ω μ) :
    ∃ W₀ : Graphon I (volume : Measure I),
      cutDist W W₀ = 0 ∧ graphonRate p W₀ = graphonRate p W := by
  obtain ⟨q, hq, V, hV⟩ := W.exists_comap_natBool
  obtain ⟨φ, hφ⟩ := Measure.exists_measurePreserving_from_unitInterval (μ.map q)
  refine ⟨V.comap φ hφ.measurable volume, ?_, ?_⟩
  · have hVW : cutDist V W = 0 := by
      have h := cutDist_comap_right V V (⟨hq, rfl⟩ : MeasurePreserving q μ (μ.map q))
      rwa [hV, cutDist_self] at h
    refine le_antisymm ?_ (cutDist_nonneg _ _)
    calc cutDist W (V.comap φ hφ.measurable volume)
        ≤ cutDist W V + cutDist V (V.comap φ hφ.measurable volume) := cutDist_triangle _ _ _
      _ = 0 := by rw [cutDist_comm W V, hVW, cutDist_comap_right V V hφ, cutDist_self, add_zero]
  · rw [graphonRate_comap p V hφ, ← graphonRate_comap p V ⟨hq, rfl⟩, hV]

/-- Quantitative cut-distance lower semicontinuity on `(I, volume)`. -/
private theorem exists_pos_forall_cutDist_lt_graphonRate_sub_le_unitInterval (p : ℝ)
    (U : Graphon I (volume : Measure I)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ V : Graphon I (volume : Measure I),
      cutDist V U < r → graphonRate p U - ε ≤ graphonRate p V := by
  classical
  set ν : Measure I := volume
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_graphonRate_countableStepGraphonAvg p U))
    (ε / 2) (half_pos hε)
  have hUN : graphonRate p U - ε / 2 ≤ graphonRate p (countableStepGraphonAvg U N) := by
    have h := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h
    linarith
  let P : Finpartition (Set.univ : Set I) := Finpartition.countablePartition I N
  have hP : ∀ A ∈ P.parts, MeasurableSet A := fun _ hA ↦
    Finpartition.measurableSet_of_mem_countablePartition I N hA
  rw [countableStepGraphonAvg_def U N] at hUN
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_bernoulliRate p))
    (ε / 2) (half_pos hε)
  let Spos : Finset (Set I) := P.parts.filter fun A ↦ ν A ≠ 0
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ A ∈ P.parts, ν A = 0 := fun A hA ↦ by
      by_contra hne
      have hmem : A ∈ Spos := Finset.mem_filter.2 ⟨hA, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty A hmem
    have hone : (1 : ℝ) = ∫ _z : I × I, (1 : ℝ) ∂(ν.prod ν) := by simp
    rw [Finpartition.integral_eq_sum_parts ν P hP (integrable_const (1 : ℝ))] at hone
    have hsum0 : (∑ AB : P.parts × P.parts,
        ∫ _z in (AB.1 : Set I) ×ˢ (AB.2 : Set I), (1 : ℝ) ∂(ν.prod ν)) = 0 :=
      Finset.sum_eq_zero fun AB _ ↦ by
        have hprod0 : (ν.prod ν) ((AB.1 : Set I) ×ˢ (AB.2 : Set I)) = 0 := by
          rw [Measure.prod_prod, hall0 AB.1 AB.1.property, zero_mul]
        simp [Measure.restrict_eq_zero.2 hprod0]
    linarith
  let η : ℝ := Spos.inf' hSpos_ne fun A ↦ ν.real A
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun A hA ↦
    ENNReal.toReal_pos (Finset.mem_filter.1 hA).2 (measure_ne_top _ _)
  refine ⟨η ^ 2 * δ, by positivity, fun V hVU ↦ ?_⟩
  rw [cutDist_eq_cutDistPullback] at hVU
  obtain ⟨f, g, hf, hg, hcut⟩ := exists_measurePreserving_cutNorm_sub_lt V U hVU
  let V' : Graphon I ν := V.comap f hf.measurable ν
  let U' : Graphon I ν := U.comap g hg.measurable ν
  have hcut' : cutNorm ν (V'.toSymmKernel - U'.toSymmKernel) < η ^ 2 * δ := by
    simpa only [V', U', Graphon.toSymmKernel_comap] using hcut
  let _ : MeasurableSpace P.parts := ⊤
  let _ : MeasurableSingletonClass P.parts := ⟨fun _ ↦ trivial⟩
  let idx : I → P.parts := P.indexedPartition.index ∘ g
  have hidx : Measurable idx := (P.measurable_indexedPartition_index hP).comp hg.measurable
  let Q : Finpartition (Set.univ : Set I) := Finpartition.ofFibers idx
  have hQ : ∀ B ∈ Q.parts, MeasurableSet B := fun _ hB ↦
    Finpartition.measurableSet_of_mem_ofFibers hidx hB
  let Ustep : Graphon I ν := (stepGraphonAvg P hP U).comap g hg.measurable ν
  suffices hstep : graphonRate p Ustep - ε / 2 ≤ graphonRate p (stepGraphonAvg Q hQ V') by
    calc graphonRate p U - ε
        ≤ graphonRate p (stepGraphonAvg P hP U) - ε / 2 := by linarith
      _ = graphonRate p Ustep - ε / 2 := by rw [graphonRate_comap p _ hg]
      _ ≤ graphonRate p (stepGraphonAvg Q hQ V') := hstep
      _ ≤ graphonRate p V' := graphonRate_stepGraphonAvg_le p Q hQ V'
      _ = graphonRate p V := graphonRate_comap p V hf
  have hhalf_int : ε / 2 = ∫ _z : I × I, (ε / 2) ∂(ν.prod ν) := by simp
  suffices hle : graphonRate p Ustep ≤
      graphonRate p (stepGraphonAvg Q hQ V') + ∫ _z : I × I, (ε / 2) ∂(ν.prod ν) by
    linarith
  rw [graphonRate_def, graphonRate_def,
    Finpartition.integral_eq_sum_parts ν Q hQ (integrable_bernoulliRate_graphon p Ustep),
    Finpartition.integral_eq_sum_parts ν Q hQ
      (integrable_bernoulliRate_graphon p (stepGraphonAvg Q hQ V')),
    Finpartition.integral_eq_sum_parts ν Q hQ (integrable_const (ε / 2)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  set R : Set (I × I) := (B.1 : Set I) ×ˢ (B.2 : Set I)
  have hRm : MeasurableSet R := (hQ B.1 B.1.property).prod (hQ B.2 B.2.property)
  by_cases hR0 : (ν.prod ν) R = 0
  · simp [Measure.restrict_eq_zero.2 hR0]
  obtain ⟨x₁, hx₁⟩ := Finpartition.mem_ofFibers_parts.1 B.1.property
  obtain ⟨x₂, hx₂⟩ := Finpartition.mem_ofFibers_parts.1 B.2.property
  set a₁ : P.parts := idx x₁
  set a₂ : P.parts := idx x₂
  have hB1 : (B.1 : Set I) = g ⁻¹' (a₁ : Set I) := by
    rw [← hx₁]
    ext y
    exact P.indexedPartition.mem_iff_index_eq.symm
  have hB2 : (B.2 : Set I) = g ⁻¹' (a₂ : Set I) := by
    rw [← hx₂]
    ext y
    exact P.indexedPartition.mem_iff_index_eq.symm
  have hm1 : ν (B.1 : Set I) = ν (a₁ : Set I) := by
    rw [hB1]
    exact hg.measure_preimage (hP a₁ a₁.property).nullMeasurableSet
  have hm2 : ν (B.2 : Set I) = ν (a₂ : Set I) := by
    rw [hB2]
    exact hg.measure_preimage (hP a₂ a₂.property).nullMeasurableSet
  have ha1_ne : ν (a₁ : Set I) ≠ 0 := by
    intro h0
    apply hR0
    rw [Measure.prod_prod, hm1, h0, zero_mul]
  have ha2_ne : ν (a₂ : Set I) ≠ 0 := by
    intro h0
    apply hR0
    rw [Measure.prod_prod, hm2, h0, mul_zero]
  have hη1 : η ≤ ν.real (B.1 : Set I) := by
    rw [Measure.real, hm1, ← Measure.real]
    exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨a₁.property, ha1_ne⟩)
  have hη2 : η ≤ ν.real (B.2 : Set I) := by
    rw [Measure.real, hm2, ← Measure.real]
    exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨a₂.property, ha2_ne⟩)
  have hRreal_eq : (ν.prod ν).real R = ν.real (B.1 : Set I) * ν.real (B.2 : Set I) :=
    measureReal_prod_prod _ _
  have hRreal_pos : 0 < (ν.prod ν).real R :=
    ENNReal.toReal_pos hR0 (measure_ne_top _ _)
  have hηR : η ^ 2 ≤ (ν.prod ν).real R := by
    rw [sq, hRreal_eq]
    exact mul_le_mul hη1 hη2 hη.le (hη.le.trans hη1)
  let uR : ℝ := ⨍ w in (a₁ : Set I) ×ˢ (a₂ : Set I), U w.1 w.2 ∂(ν.prod ν)
  let vR : ℝ := ⨍ w in R, V' w.1 w.2 ∂(ν.prod ν)
  have huR_eq : uR = ⨍ w in R, U' w.1 w.2 ∂(ν.prod ν) := by
    simp only [uR, R, setAverage_eq, measureReal_prod_prod, smul_eq_mul]
    have hmr1 : ν.real (a₁ : Set I) = ν.real (B.1 : Set I) := by simp [Measure.real, hm1]
    have hmr2 : ν.real (a₂ : Set I) = ν.real (B.2 : Set I) := by simp [Measure.real, hm2]
    rw [hmr1, hmr2]
    congr 1
    have hrect := SymmKernel.rectIntegral_comap_preimage ν hg U.toSymmKernel
      (hP a₁ a₁.property) (hP a₂ a₂.property)
    simpa only [SymmKernel.rectIntegral_def, Graphon.coe_toSymmKernel, ← Graphon.toSymmKernel_comap,
      ← hB1, ← hB2, U', ν] using hrect.symm
  have huR_mem : uR ∈ Set.Icc (0 : ℝ) 1 := by
    change (⨍ w in (a₁ : Set I) ×ˢ (a₂ : Set I), U w.1 w.2 ∂(volume.prod volume)) ∈ Set.Icc 0 1
    rw [← coe_blockAverage P U a₁ a₂]
    exact (blockAverage P U a₁ a₂).property
  have hvR_mem : vR ∈ Set.Icc (0 : ℝ) 1 := by
    change (⨍ w in R, V' w.1 w.2 ∂(ν.prod ν)) ∈ Set.Icc 0 1
    rw [← coe_blockAverage Q V' B.1 B.2]
    exact (blockAverage Q V' B.1 B.2).property
  have huv_lt : |vR - uR| < δ := by
    rw [huR_eq]
    simp only [vR, setAverage_eq, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hRreal_pos)]
    have hrect_sub : (∫ w in R, V' w.1 w.2 ∂(ν.prod ν)) - (∫ w in R, U' w.1 w.2 ∂(ν.prod ν)) =
        (V'.toSymmKernel - U'.toSymmKernel).rectIntegral ν B.1 B.2 := by
      rw [SymmKernel.rectIntegral_sub, SymmKernel.rectIntegral_def, SymmKernel.rectIntegral_def]
      rfl
    rw [hrect_sub, inv_mul_lt_iff₀ hRreal_pos]
    calc |(V'.toSymmKernel - U'.toSymmKernel).rectIntegral ν B.1 B.2|
        ≤ cutNorm ν (V'.toSymmKernel - U'.toSymmKernel) :=
          abs_rectIntegral_le_cutNorm ν _ B.1 B.2
      _ < η ^ 2 * δ := hcut'
      _ ≤ (ν.prod ν).real R * δ := mul_le_mul_of_nonneg_right hηR hδ.le
  have hrate_pt : bernoulliRate p uR ≤ bernoulliRate p vR + ε / 2 := by
    have hd := huc uR huR_mem vR hvR_mem (by rwa [Real.dist_eq, abs_sub_comm])
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hUstep_int : ∫ z in R, bernoulliRate p (Ustep z.1 z.2) ∂(ν.prod ν) =
      (ν.prod ν).real R * bernoulliRate p uR := by
    calc ∫ z in R, bernoulliRate p (Ustep z.1 z.2) ∂(ν.prod ν)
        = ∫ _z in R, bernoulliRate p uR ∂(ν.prod ν) := by
          refine setIntegral_congr_fun hRm fun z hz ↦ ?_
          have hz1 : g z.1 ∈ (a₁ : Set I) := by
            have h := hz.1
            rwa [hB1, Set.mem_preimage] at h
          have hz2 : g z.2 ∈ (a₂ : Set I) := by
            have h := hz.2
            rwa [hB2, Set.mem_preimage] at h
          simp only [Ustep, Graphon.comap_apply, stepGraphonAvg_apply P hP U hz1 hz2, uR, ν]
      _ = (ν.prod ν).real R * bernoulliRate p uR := by rw [setIntegral_const, smul_eq_mul]
  have hVstep_int : ∫ z in R, bernoulliRate p (stepGraphonAvg Q hQ V' z.1 z.2) ∂(ν.prod ν) =
      (ν.prod ν).real R * bernoulliRate p vR := by
    calc ∫ z in R, bernoulliRate p (stepGraphonAvg Q hQ V' z.1 z.2) ∂(ν.prod ν)
        = ∫ _z in R, bernoulliRate p vR ∂(ν.prod ν) :=
          setIntegral_congr_fun hRm fun z hz ↦
            congrArg (bernoulliRate p) (stepGraphonAvg_apply Q hQ V' hz.1 hz.2)
      _ = (ν.prod ν).real R * bernoulliRate p vR := by rw [setIntegral_const, smul_eq_mul]
  rw [hUstep_int, hVstep_int, setIntegral_const, smul_eq_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left hrate_pt hRreal_pos.le

/-- **Quantitative cross-carrier lower semicontinuity of `graphonRate`**: for every `p : ℝ`, every
graphon `U` on `(Ω₁, μ₁)`, and every `ε > 0`, there exists `r > 0` such that any graphon `V` on any
probability space `(Ω₂, μ₂)` with `cutDist V U < r` satisfies
`graphonRate p U - ε ≤ graphonRate p V`. -/
theorem exists_pos_forall_cutDist_lt_graphonRate_sub_le.{u₁, u₂} (p : ℝ)
    {Ω₁ : Type u₁} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    (U : Graphon Ω₁ μ₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ {Ω₂ : Type u₂} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
      (V : Graphon Ω₂ μ₂), cutDist V U < r → graphonRate p U - ε ≤ graphonRate p V := by
  obtain ⟨U₀, hU₀_dist, hU₀_rate⟩ := exists_unitInterval_cutDist_eq_zero_and_graphonRate_eq p U
  obtain ⟨r, hr, hU₀⟩ := exists_pos_forall_cutDist_lt_graphonRate_sub_le_unitInterval p U₀ hε
  refine ⟨r, hr, fun {Ω₂} _ {μ₂} _ V hVU ↦ ?_⟩
  obtain ⟨V₀, hV₀_dist, hV₀_rate⟩ := exists_unitInterval_cutDist_eq_zero_and_graphonRate_eq p V
  have hV₀U₀ : cutDist V₀ U₀ < r := by
    rwa [← cutDist_congr_left hV₀_dist U₀, ← cutDist_congr_right hU₀_dist V]
  rw [← hU₀_rate, ← hV₀_rate]
  exact hU₀ V₀ hV₀U₀

/-- **Cross-carrier sequential/filter lower semicontinuity of `graphonRate`**: if `cutDist (Ws k) U`
tends to `0` along a nontrivial filter `l`, then
`graphonRate p U ≤ Filter.liminf (fun k ↦ graphonRate p (Ws k)) l`. -/
theorem graphonRate_le_liminf_of_tendsto_cutDist (p : ℝ)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    (U : Graphon Ω₁ μ₁) {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω₂ : ι → Type*} [∀ k, MeasurableSpace (Ω₂ k)] {μ₂ : ∀ k, Measure (Ω₂ k)}
    [∀ k, IsProbabilityMeasure (μ₂ k)] (Ws : ∀ k, Graphon (Ω₂ k) (μ₂ k))
    (h : Tendsto (fun k ↦ cutDist (Ws k) U) l (𝓝 0)) :
    graphonRate p U ≤ Filter.liminf (fun k ↦ graphonRate p (Ws k)) l := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_forall_abs_graphonRate_le p
  have hcobdd : IsCoboundedUnder (· ≥ ·) l (fun k ↦ graphonRate p (Ws k)) :=
    isCoboundedUnder_ge_of_le l fun k ↦ (le_abs_self _).trans (hM (Ws k))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr, hsub⟩ := exists_pos_forall_cutDist_lt_graphonRate_sub_le p U hε
  have hev : ∀ᶠ k in l, graphonRate p U - ε ≤ graphonRate p (Ws k) :=
    (h.eventually (gt_mem_nhds hr)).mono fun k hk ↦ hsub (Ws k) hk
  linarith [le_liminf_of_le hcobdd hev]

private theorem graphonRate_le_of_cutDist_eq_zero (p : ℝ)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : cutDist W U = 0) :
    graphonRate p U ≤ graphonRate p W :=
  le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨r, hr, hsub⟩ := exists_pos_forall_cutDist_lt_graphonRate_sub_le p U hε
    linarith [hsub W (h.trans_lt hr)]

/-- **Cut-distance zero invariance of `graphonRate`**: if `cutDist U W = 0` across arbitrary
probability carriers, then `graphonRate p U = graphonRate p W`. -/
theorem graphonRate_eq_of_cutDist_eq_zero (p : ℝ)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : cutDist U W = 0) :
    graphonRate p U = graphonRate p W :=
  le_antisymm (graphonRate_le_of_cutDist_eq_zero p ((cutDist_comm W U).trans h))
    (graphonRate_le_of_cutDist_eq_zero p h)

end LowerSemicontinuity

section GraphonSpaceDescent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Descent of `graphonRate p` to the cut-distance quotient `GraphonSpace Ω μ`. -/
def graphonRateOnSpace (p : ℝ) : GraphonSpace Ω μ → ℝ :=
  SeparationQuotient.lift (graphonRate p) fun U W h ↦
    graphonRate_eq_of_cutDist_eq_zero p
      ((Graphon.dist_eq_cutDist U W).symm.trans (Metric.inseparable_iff.1 h))

/-- Definitional characterization of `graphonRateOnSpace`. -/
theorem graphonRateOnSpace_def (p : ℝ) :
    (graphonRateOnSpace p : GraphonSpace Ω μ → ℝ) =
      SeparationQuotient.lift (graphonRate p) fun U W h ↦
        graphonRate_eq_of_cutDist_eq_zero p
          ((Graphon.dist_eq_cutDist U W).symm.trans (Metric.inseparable_iff.1 h)) := by
  rfl

/-- Evaluating `graphonRateOnSpace p` on a quotient representative recovers `graphonRate p`. -/
@[simp, grind =]
theorem graphonRateOnSpace_mk (p : ℝ) (W : Graphon Ω μ) :
    graphonRateOnSpace p (SeparationQuotient.mk W) = graphonRate p W :=
  SeparationQuotient.lift_mk _ W

/-- Embedding `GraphonSpace Ω μ` into `GraphonSpaceI` preserves `graphonRateOnSpace p`. -/
@[simp]
theorem graphonRateOnSpace_toGraphonSpaceI (p : ℝ) (W : GraphonSpace Ω μ) :
    graphonRateOnSpace p (toGraphonSpaceI W) = graphonRateOnSpace p W := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  rw [toGraphonSpaceI_mk, graphonRateOnSpace_mk, graphonRateOnSpace_mk]
  exact graphonRate_eq_of_cutDist_eq_zero p
    ((cutDist_comm U.unitIntervalRepr U).trans U.cutDist_unitIntervalRepr)

/-- For `p ∈ (0, 1)`, `graphonRateOnSpace p` is nonnegative on `GraphonSpace Ω μ`. -/
theorem graphonRateOnSpace_nonneg {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (W : GraphonSpace Ω μ) :
    0 ≤ graphonRateOnSpace p W := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  exact graphonRate_nonneg hp U

/-- For `p ∈ (0, 1)`, `graphonRateOnSpace p W ≤ (1 / 2) * max (-log p) (-log (1 - p))`. -/
theorem graphonRateOnSpace_le_max {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (W : GraphonSpace Ω μ) :
    graphonRateOnSpace p W ≤ (1 / 2 : ℝ) * max (-Real.log p) (-Real.log (1 - p)) := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  exact graphonRate_le_max hp U

/-- For `p ∈ (0, 1)`, `graphonRateOnSpace p W = 0` if and only if `W` is the class of the constant
graphon `Graphon.const μ p`. -/
theorem graphonRateOnSpace_eq_zero_iff {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (W : GraphonSpace Ω μ) :
    graphonRateOnSpace (p : ℝ) W = 0 ↔ W = SeparationQuotient.mk (Graphon.const μ p) := by
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [graphonRateOnSpace_mk, graphonRate_eq_zero_iff hp] at h0
    exact (graphonSpace_mk_eq_mk_iff U (Graphon.const μ p)).2
      (cutDist_eq_zero_of_aeEq (h0.mono fun z hz ↦ by simpa using hz))
  · rw [h, graphonRateOnSpace_mk, graphonRate_const_self hp]

/-- `graphonRateOnSpace p` is lower semicontinuous on `GraphonSpace Ω μ` for every `p : ℝ`. -/
theorem lowerSemicontinuous_graphonRateOnSpace (p : ℝ) :
    LowerSemicontinuous (graphonRateOnSpace p : GraphonSpace Ω μ → ℝ) := by
  intro W y hy
  obtain ⟨U, rfl⟩ := SeparationQuotient.surjective_mk W
  rw [graphonRateOnSpace_mk] at hy
  have hε : 0 < (graphonRate p U - y) / 2 := by linarith
  obtain ⟨r, hr, hsub⟩ := exists_pos_forall_cutDist_lt_graphonRate_sub_le p U hε
  filter_upwards [Metric.ball_mem_nhds (SeparationQuotient.mk U) hr] with W' hW'
  obtain ⟨V, rfl⟩ := SeparationQuotient.surjective_mk W'
  rw [Metric.mem_ball, dist_graphonSpace_mk_mk] at hW'
  rw [graphonRateOnSpace_mk]
  linarith [hsub V hW']

/-- Extended `ℝ≥0∞`-valued graphon relative-entropy rate `I_p^ext` for all `p : I`: equal to
`ENNReal.ofReal (graphonRateOnSpace p W)` when `p ∈ (0, 1)`, and to `0` at
`SeparationQuotient.mk (Graphon.const μ p)` and `⊤` elsewhere when `p = 0` or `p = 1`. -/
def graphonRateENNReal (p : I) (W : GraphonSpace Ω μ) : ℝ≥0∞ :=
  if (p : ℝ) ∈ Set.Ioo 0 1 then
    ENNReal.ofReal (graphonRateOnSpace (p : ℝ) W)
  else if dist W (SeparationQuotient.mk (Graphon.const μ p)) = 0 then
    0
  else
    ⊤

/-- Definitional unfolding of `graphonRateENNReal`. -/
theorem graphonRateENNReal_def (p : I) (W : GraphonSpace Ω μ) :
    graphonRateENNReal p W =
      if (p : ℝ) ∈ Set.Ioo 0 1 then
        ENNReal.ofReal (graphonRateOnSpace (p : ℝ) W)
      else if dist W (SeparationQuotient.mk (Graphon.const μ p)) = 0 then
        0
      else
        ⊤ := by
  rfl

/-- For `p ∈ (0, 1)`, `graphonRateENNReal p W = ENNReal.ofReal (graphonRateOnSpace p W)`. -/
theorem graphonRateENNReal_of_mem_Ioo {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (W : GraphonSpace Ω μ) :
    graphonRateENNReal p W = ENNReal.ofReal (graphonRateOnSpace (p : ℝ) W) := by
  rw [graphonRateENNReal_def]
  split_ifs
  rfl

/-- For every `p : I`, `graphonRateENNReal p` vanishes at `[Graphon.const μ p]`. -/
@[simp, grind =]
theorem graphonRateENNReal_const_self (p : I) :
    graphonRateENNReal p (SeparationQuotient.mk (Graphon.const μ p)) = 0 := by
  rw [graphonRateENNReal_def]
  split_ifs with hp hd
  · rw [graphonRateOnSpace_mk, graphonRate_const_self hp, ENNReal.ofReal_zero]
  · rfl
  · exact absurd (dist_self _) hd

/-- Embedding `GraphonSpace Ω μ` into `GraphonSpaceI` preserves `graphonRateENNReal p`. -/
@[simp]
theorem graphonRateENNReal_toGraphonSpaceI (p : I) (W : GraphonSpace Ω μ) :
    graphonRateENNReal p (toGraphonSpaceI W) = graphonRateENNReal p W := by
  rw [graphonRateENNReal_def, graphonRateENNReal_def, graphonRateOnSpace_toGraphonSpaceI]
  have hconst : toGraphonSpaceI (SeparationQuotient.mk (Graphon.const μ p)) =
      SeparationQuotient.mk (Graphon.const (volume : Measure I) p) := by
    rw [toGraphonSpaceI_mk, graphonSpace_mk_eq_mk_iff, Graphon.cutDist_unitIntervalRepr_left,
      cutDist_const_const, sub_self, abs_zero]
  rw [← hconst, isometry_toGraphonSpaceI.dist_eq]

/-- For every `p : I`, `graphonRateENNReal p W = 0` if and only if
`W = SeparationQuotient.mk (Graphon.const μ p)`. -/
@[simp, grind =]
theorem graphonRateENNReal_eq_zero_iff (p : I) (W : GraphonSpace Ω μ) :
    graphonRateENNReal p W = 0 ↔ W = SeparationQuotient.mk (Graphon.const μ p) := by
  rw [graphonRateENNReal_def]
  split_ifs with hp hd
  · rw [ENNReal.ofReal_eq_zero,
      le_antisymm_iff.trans (and_iff_left (graphonRateOnSpace_nonneg hp W)) |>.symm,
      graphonRateOnSpace_eq_zero_iff hp]
  · simp [dist_eq_zero.1 hd]
  · simp [dist_eq_zero.not.1 hd]

/-- For every `p : I`, `graphonRateENNReal p` is lower semicontinuous on `GraphonSpace Ω μ`. -/
theorem lowerSemicontinuous_graphonRateENNReal (p : I) :
    LowerSemicontinuous (graphonRateENNReal p : GraphonSpace Ω μ → ℝ≥0∞) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy
  · convert isOpen_empty
    ext W
    simp
  by_cases hp : (p : ℝ) ∈ Set.Ioo 0 1
  · have hset : (graphonRateENNReal p : GraphonSpace Ω μ → ℝ≥0∞) ⁻¹' Set.Ioi y =
        (graphonRateOnSpace (p : ℝ) : GraphonSpace Ω μ → ℝ) ⁻¹' Set.Ioi y.toReal := by
      ext W
      simp [graphonRateENNReal_of_mem_Ioo hp, ENNReal.lt_ofReal_iff_toReal_lt hy]
    rw [hset]
    exact lowerSemicontinuous_iff_isOpen_preimage.1
      (lowerSemicontinuous_graphonRateOnSpace (p : ℝ)) y.toReal
  · have hset : (graphonRateENNReal p : GraphonSpace Ω μ → ℝ≥0∞) ⁻¹' Set.Ioi y =
        {SeparationQuotient.mk (Graphon.const μ p)}ᶜ := by
      ext W
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff,
        graphonRateENNReal_def]
      split_ifs with hd
      · simp [dist_eq_zero.1 hd]
      · simp [dist_eq_zero.not.1 hd, hy.lt_top]
    rw [hset]
    exact isClosed_singleton.isOpen_compl

/-- **Good rate function property**: for every `p : I`, `graphonRateENNReal p` is a good rate
function on the compact cut-metric graphon space `GraphonSpaceI`. -/
theorem isGoodRateFunction_graphonRateENNReal (p : I) :
    TauCeti.Probability.IsGoodRateFunction (graphonRateENNReal p : GraphonSpaceI → ℝ≥0∞) where
  lowerSemicontinuous := lowerSemicontinuous_graphonRateENNReal p
  isCompact_sublevel α _ :=
    ((lowerSemicontinuous_iff_isClosed_preimage.1
      (lowerSemicontinuous_graphonRateENNReal p)) α).isCompact

/-- Non-vacuity and separation on `GraphonSpaceI`: for every `p ∈ (0, 1)`, there exists a point of
`GraphonSpaceI` at which `graphonRateENNReal p` is strictly positive and finite. -/
theorem exists_graphonRateENNReal_pos_and_lt_top {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1) :
    ∃ W : GraphonSpaceI, 0 < graphonRateENNReal p W ∧ graphonRateENNReal p W < ⊤ := by
  refine ⟨SeparationQuotient.mk (Graphon.const (volume : Measure I) 0), ?_, ?_⟩
  · rw [graphonRateENNReal_of_mem_Ioo hp, graphonRateOnSpace_mk, graphonRate_const,
      ENNReal.ofReal_pos]
    simp only [Set.Icc.coe_zero, bernoulliRate_zero_right]
    have hlog : Real.log (1 - (p : ℝ)) < 0 :=
      Real.log_neg (sub_pos.2 hp.2) (sub_lt_self 1 hp.1)
    linarith
  · rw [graphonRateENNReal_of_mem_Ioo hp]
    exact ENNReal.ofReal_lt_top

end GraphonSpaceDescent

/-! ### 4. Relative entropy of sampled `W`-random graphs and two-atom KL event bound -/

section SampleKullbackLeibler

/-- Product-log decomposition `(a * b) * log ((a * b) / (c * d))` valid for all `a, b : ℝ` (even
when `a = 0` or `b = 0`) and nonzero `c, d`. -/
private theorem mul_log_div_mul {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * b) * Real.log ((a * b) / (c * d)) =
      b * (a * Real.log (a / c)) + a * (b * Real.log (b / d)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hdiv : (a * b) / (c * d) = (a / c) * (b / d) := mul_div_mul_comm a b c d
  rw [hdiv, Real.log_mul (div_ne_zero ha hc) (div_ne_zero hb hd)]
  ring

/-- Boolean-cube partition of unity `∑ S ∈ A.powerset, (∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e) = 1`.
-/
private theorem sum_powerset_prod_mul_prod_one_sub {α : Type*} [DecidableEq α] (A : Finset α)
    (w : α → ℝ) :
    ∑ S ∈ A.powerset, ((∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)) = 1 := by
  have h := Finset.prod_add (fun e ↦ w e) (fun e ↦ 1 - w e) A
  simpa using h.symm

/-- Exact relative-entropy additivity over independent Bernoulli coordinates on a finite set `A`,
holding unconditionally for all `w e ∈ [0, 1]` (including boundary values `0` and `1`). -/
private theorem sum_powerset_kl_bernoulli {α : Type*} [DecidableEq α] (A : Finset α)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {w : α → ℝ} (hw : ∀ e ∈ A, w e ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S ∈ A.powerset,
      (((∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)) *
        Real.log (((∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)) /
          ((∏ _ ∈ S, p) * ∏ _ ∈ A \ S, (1 - p)))) =
      ∑ e ∈ A, 2 * bernoulliRate p (w e) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hwA : ∀ e ∈ A, w e ∈ Set.Icc (0 : ℝ) 1 := fun e he ↦ hw e (Finset.mem_insert_of_mem he)
    have hwa : w a ∈ Set.Icc (0 : ℝ) 1 := hw a (Finset.mem_insert_self a A)
    have hp0 : p ≠ 0 := hp.1.ne'
    have hp1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
    let qS (S : Finset α) : ℝ := (∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e)
    let pS (S : Finset α) : ℝ := (∏ _ ∈ S, p) * ∏ _ ∈ A \ S, (1 - p)
    have hpS_ne (S : Finset α) : pS S ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hp0)
        (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hp1)
    rw [Finset.sum_powerset_insert ha]
    have hnot_in : ∀ S ∈ A.powerset,
        ((∏ e ∈ S, w e) * ∏ e ∈ insert a A \ S, (1 - w e)) *
          Real.log (((∏ e ∈ S, w e) * ∏ e ∈ insert a A \ S, (1 - w e)) /
            ((∏ _ ∈ S, p) * ∏ _ ∈ insert a A \ S, (1 - p))) =
        qS S * ((1 - w a) * Real.log ((1 - w a) / (1 - p))) +
          (1 - w a) * (qS S * Real.log (qS S / pS S)) := fun S hS ↦ by
      have haS : a ∉ S := fun hmem ↦ ha (Finset.mem_powerset.1 hS hmem)
      have hsdiff : insert a A \ S = insert a (A \ S) := Finset.insert_sdiff_of_notMem A haS
      have haAS : a ∉ A \ S := fun hmem ↦ ha (Finset.mem_sdiff.1 hmem).1
      rw [hsdiff, Finset.prod_insert haAS, Finset.prod_insert haAS]
      have hq_rw : (∏ e ∈ S, w e) * ((1 - w a) * ∏ e ∈ A \ S, (1 - w e)) =
          (1 - w a) * qS S := by simp only [qS]; ring
      have hp_rw : (∏ _ ∈ S, p) * ((1 - p) * ∏ _ ∈ A \ S, (1 - p)) =
          (1 - p) * pS S := by simp only [pS]; ring
      rw [hq_rw, hp_rw]
      exact mul_log_div_mul hp1 (hpS_ne S)
    have hin : ∀ S ∈ A.powerset,
        ((∏ e ∈ insert a S, w e) * ∏ e ∈ insert a A \ insert a S, (1 - w e)) *
          Real.log (((∏ e ∈ insert a S, w e) * ∏ e ∈ insert a A \ insert a S, (1 - w e)) /
            ((∏ _ ∈ insert a S, p) * ∏ _ ∈ insert a A \ insert a S, (1 - p))) =
        qS S * (w a * Real.log (w a / p)) + w a * (qS S * Real.log (qS S / pS S)) := fun S hS ↦ by
      have haS : a ∉ S := fun hmem ↦ ha (Finset.mem_powerset.1 hS hmem)
      have hsdiff : insert a A \ insert a S = A \ S := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        have hxa : x ∈ A → x ≠ a := fun hx h ↦ ha (h ▸ hx)
        tauto
      rw [hsdiff, Finset.prod_insert haS, Finset.prod_insert haS]
      have hq_rw : (w a * ∏ e ∈ S, w e) * ∏ e ∈ A \ S, (1 - w e) = w a * qS S := by
        simp only [qS]; ring
      have hp_rw : (p * ∏ _ ∈ S, p) * ∏ _ ∈ A \ S, (1 - p) = p * pS S := by
        simp only [pS]; ring
      rw [hq_rw, hp_rw]
      exact mul_log_div_mul hp0 (hpS_ne S)
    rw [Finset.sum_congr rfl hnot_in, Finset.sum_congr rfl hin,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_qS : ∑ S ∈ A.powerset, qS S = 1 := sum_powerset_prod_mul_prod_one_sub A w
    rw [hsum_qS, one_mul, one_mul, ih hwA, Finset.sum_insert ha,
      bernoulliRate_apply_of_mem_Icc hp hwa]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Relative entropy of sampled `W`-random graphs**: for `p : I` with `p ∈ (0, 1)`, any graphon
`W` on `(Ω, μ)`, and any `n : ℕ`, the Kullback--Leibler divergence of `sampleGraph W n` with
respect to `SimpleGraph.binomialRandom (Fin n) p` is at most
`ENNReal.ofReal (n * (n - 1) * graphonRate p W)`. -/
theorem klDiv_sampleGraph_binomialRandom_le {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (W : Graphon Ω μ) (n : ℕ) :
    InformationTheory.klDiv (sampleGraph W n) (SimpleGraph.binomialRandom (Fin n) p) ≤
      ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1) * graphonRate (p : ℝ) W) := by
  classical
  let Q : Measure (SimpleGraph (Fin n)) := sampleGraph W n
  let P : Measure (SimpleGraph (Fin n)) := SimpleGraph.binomialRandom (Fin n) p
  have hP_eq : P = sampleGraph (Graphon.const μ p) n := (sampleGraph_const p n).symm
  let c (G : SimpleGraph (Fin n)) : ℝ := sampleMass (Graphon.const μ p) G
  have hc_pos (G : SimpleGraph (Fin n)) : 0 < c G := by
    dsimp only [c]
    rw [sampleMass_const]
    have hp1 : 0 < 1 - (p : ℝ) := sub_pos.2 hp.2
    positivity [hp.1]
  have hP_ne (G : SimpleGraph (Fin n)) : P {G} ≠ 0 := by
    rw [hP_eq, sampleGraph_singleton]
    exact (ENNReal.ofReal_pos.2 (hc_pos G)).ne'
  have hQ_real (G : SimpleGraph (Fin n)) : Q.real {G} = sampleMass W G := by
    rw [Measure.real, show Q {G} = sampleGraph W n {G} from rfl, sampleGraph_singleton,
      ENNReal.toReal_ofReal (sampleMass_nonneg W G)]
  have hP_real (G : SimpleGraph (Fin n)) : P.real {G} = c G := by
    rw [Measure.real, hP_eq, sampleGraph_singleton, ENNReal.toReal_ofReal (hc_pos G).le]
  rw [show InformationTheory.klDiv (sampleGraph W n) (SimpleGraph.binomialRandom (Fin n) p) =
      InformationTheory.klDiv Q P from rfl,
    TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  let ν : Measure (Fin n → Ω) := Measure.pi fun _ ↦ μ
  have hjensen (G : SimpleGraph (Fin n)) :
      Q.real {G} * Real.log (Q.real {G} / P.real {G}) ≤
        ∫ x : Fin n → Ω,
          sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G) ∂ν := by
    rw [hQ_real G, hP_real G]
    let φ : ℝ → ℝ := fun t ↦ t * Real.log t - t * Real.log (c G)
    have hφ_eq {t : ℝ} (ht : 0 ≤ t) : t * Real.log (t / c G) = φ t := by
      rcases ht.eq_or_lt with rfl | ht'
      · simp [φ]
      · simp only [φ, Real.log_div ht'.ne' (hc_pos G).ne']
        ring
    have hφ_cont : Continuous φ := by
      dsimp only [φ]
      fun_prop
    have hφ_cvx : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hm := Real.strictConvexOn_mul_log.convexOn.2 hx.1 hy.1 ha hb hab
      simp only [φ, smul_eq_mul] at hm ⊢
      linarith
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hφ_int : Integrable (φ ∘ sampleIntegrand W G) ν :=
      (integrable_const M).mono'
        (hφ_cont.measurable.comp (measurable_sampleIntegrand W G)).aestronglyMeasurable
        (ae_of_all _ fun x ↦
          hM (sampleIntegrand W G x) ⟨sampleIntegrand_nonneg W G x, sampleIntegrand_le_one W G x⟩)
    rw [hφ_eq (sampleMass_nonneg W G), sampleMass_def]
    refine (hφ_cvx.map_integral_le hφ_cont.continuousOn isClosed_Icc
      (ae_of_all _ fun x ↦ ⟨sampleIntegrand_nonneg W G x, sampleIntegrand_le_one W G x⟩)
      (integrable_sampleIntegrand W G) hφ_int).trans_eq ?_
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hφ_eq (sampleIntegrand_nonneg W G x)).symm)
  let Etop : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hpointwise (x : Fin n → Ω) :
      (∑ G : SimpleGraph (Fin n),
        sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G)) =
        ∑ e ∈ Etop, 2 * bernoulliRate (p : ℝ) (edgeFactor W x e) := by
    have hbij : (∑ G : SimpleGraph (Fin n),
          sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G)) =
        ∑ S ∈ Etop.powerset,
          (((∏ e ∈ S, edgeFactor W x e) * ∏ e ∈ Etop \ S, (1 - edgeFactor W x e)) *
            Real.log (((∏ e ∈ S, edgeFactor W x e) * ∏ e ∈ Etop \ S, (1 - edgeFactor W x e)) /
              ((∏ _ ∈ S, (p : ℝ)) * ∏ _ ∈ Etop \ S, (1 - (p : ℝ))))) := by
      have hset : ∀ S ∈ Etop.powerset,
          (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin n)))).edgeSet = ↑S := fun S hS ↦
        SimpleGraph.edgeSet_fromEdgeSet_of_subset fun e he ↦
          SimpleGraph.mem_edgeFinset.1 (Finset.mem_powerset.1 hS (Finset.mem_coe.1 he))
      refine Finset.sum_nbij' (fun G ↦ G.edgeFinset)
        (fun S ↦ SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin n))))
        (fun G _ ↦ Finset.mem_powerset.2 (SimpleGraph.edgeFinset_mono le_top))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun G _ ↦ by simp)
        (fun S hS ↦ by
          ext e
          simp [SimpleGraph.mem_edgeFinset, hset S hS])
        fun G _ ↦ ?_
      have hcG : c G = (∏ _ ∈ G.edgeFinset, (p : ℝ)) *
          ∏ _ ∈ Etop \ G.edgeFinset, (1 - (p : ℝ)) := by
        dsimp only [c]
        rw [sampleMass_const, Finset.prod_const, Finset.prod_const]
        congr 2
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (SimpleGraph.edgeFinset_mono le_top),
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      rw [sampleIntegrand_def, hcG]
    rw [hbij]
    exact sum_powerset_kl_bernoulli Etop hp fun e _ ↦
      ⟨edgeFactor_nonneg W x e, edgeFactor_le_one W x e⟩
  have hterm_int (G : SimpleGraph (Fin n)) :
      Integrable (fun x : Fin n → Ω ↦
        sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G)) ν := by
    let ψ : ℝ → ℝ := fun t ↦ t * Real.log (t / c G)
    have hψ_eq : Set.EqOn ψ (fun t ↦ t * Real.log t - t * Real.log (c G)) (Set.Icc 0 1) :=
      fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | ht0
        · simp [ψ]
        · simp only [ψ, Real.log_div ht0.ne' (hc_pos G).ne']
          ring
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
      refine ContinuousOn.congr ?_ hψ_eq
      exact (Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
    have hmeas : Measurable (fun x : Fin n → Ω ↦
        sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G)) :=
      (measurable_sampleIntegrand W G).mul
        (Real.measurable_log.comp ((measurable_sampleIntegrand W G).div_const (c G)))
    exact (integrable_const M).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦
      hM (sampleIntegrand W G x) ⟨sampleIntegrand_nonneg W G x, sampleIntegrand_le_one W G x⟩)
  have hedge_int (e : Sym2 (Fin n)) :
      Integrable (fun x : Fin n → Ω ↦ 2 * bernoulliRate (p : ℝ) (edgeFactor W x e)) ν := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_bernoulliRate (p : ℝ))
    have hmeas : Measurable (fun x : Fin n → Ω ↦
        2 * bernoulliRate (p : ℝ) (edgeFactor W x e)) :=
      measurable_const.mul ((continuous_bernoulliRate (p : ℝ)).measurable.comp
        (measurable_edgeFactor W e))
    exact (integrable_const (2 * max M 0)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hb := (hM (edgeFactor W x e) ⟨edgeFactor_nonneg W x e, edgeFactor_le_one W x e⟩).trans
        (le_max_left M 0)
      rw [Real.norm_eq_abs] at hb
      exact mul_le_mul_of_nonneg_left hb (by norm_num))
  have hedge_eval : ∀ e ∈ Etop,
      (∫ x : Fin n → Ω, 2 * bernoulliRate (p : ℝ) (edgeFactor W x e) ∂ν) =
        2 * graphonRate (p : ℝ) W := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        simpa [Etop, SimpleGraph.mem_edgeFinset] using he
      have hmp : MeasurePreserving (fun x : Fin n → Ω ↦ (x a, x b)) ν (μ.prod μ) :=
        TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ μ) hab
      have hmeas : AEStronglyMeasurable
          (fun z : Ω × Ω ↦ bernoulliRate (p : ℝ) (W z.1 z.2)) (μ.prod μ) :=
        ((continuous_bernoulliRate (p : ℝ)).measurable.comp W.measurable).aestronglyMeasurable
      rw [integral_const_mul, graphonRate_def, ← hmp.map_eq]
      congr 1
      simpa only [edgeFactor_mk] using
        (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
  calc ∑ G : SimpleGraph (Fin n), Q.real {G} * Real.log (Q.real {G} / P.real {G})
      ≤ ∑ G : SimpleGraph (Fin n),
          ∫ x : Fin n → Ω,
            sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G) ∂ν :=
        Finset.sum_le_sum fun G _ ↦ hjensen G
    _ = ∫ x : Fin n → Ω, (∑ G : SimpleGraph (Fin n),
          sampleIntegrand W G x * Real.log (sampleIntegrand W G x / c G)) ∂ν :=
        (integral_finsetSum _ fun G _ ↦ hterm_int G).symm
    _ = ∫ x : Fin n → Ω, (∑ e ∈ Etop, 2 * bernoulliRate (p : ℝ) (edgeFactor W x e)) ∂ν :=
        integral_congr_ae (ae_of_all _ hpointwise)
    _ = ∑ e ∈ Etop, ∫ x : Fin n → Ω, 2 * bernoulliRate (p : ℝ) (edgeFactor W x e) ∂ν :=
        integral_finsetSum Etop fun e _ ↦ hedge_int e
    _ = ∑ _e ∈ Etop, 2 * graphonRate (p : ℝ) W := Finset.sum_congr rfl hedge_eval
    _ = (Etop.card : ℝ) * (2 * graphonRate (p : ℝ) W) := by simp
    _ = (n : ℝ) * ((n : ℝ) - 1) * graphonRate (p : ℝ) W := by
        have hcard : Etop.card = n.choose 2 := by
          rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
            have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
            have hnat : 2 * n.choose 2 = n * (n - 1) := by
              rw [Nat.choose_two_right, Nat.mul_div_cancel' heven]
            calc 2 * (n.choose 2 : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) := by push_cast; ring
              _ = ((n * (n - 1) : ℕ) : ℝ) := by rw [hnat]
              _ = (n : ℝ) * ((n : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hn1]; simp
        rw [hcard]
        linear_combination graphonRate (p : ℝ) W * hchoose

/-- Quadratic-speed form of `klDiv_sampleGraph_binomialRandom_le`:
`klDiv (sampleGraph W n) (SimpleGraph.binomialRandom (Fin n) p) ≤ ENNReal.ofReal (n ^ 2 * I_p(W))`.
-/
theorem klDiv_sampleGraph_binomialRandom_le_sq {p : I} (hp : (p : ℝ) ∈ Set.Ioo 0 1)
    (W : Graphon Ω μ) (n : ℕ) :
    InformationTheory.klDiv (sampleGraph W n) (SimpleGraph.binomialRandom (Fin n) p) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * graphonRate (p : ℝ) W) := by
  refine (klDiv_sampleGraph_binomialRandom_le hp W n).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact mul_le_mul_of_nonneg_right hn (graphonRate_nonneg hp W)

/-- **Two-atom Kullback--Leibler event lower bound** on a finite probability space: if `P` has full
support (`∀ a, P {a} ≠ 0`), `klDiv Q P ≤ ENNReal.ofReal B` with `0 ≤ B`, and `0 < Q.real E`, then
`0 < P.real E` and `Q.real E * log (Q.real E) - exp (-1) - B ≤ Q.real E * log (P.real E)`. -/
theorem measureReal_pos_and_mul_log_le_of_klDiv_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (Q P : Measure α) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hP : ∀ a, P {a} ≠ 0) {B : ℝ}
    (hkl : InformationTheory.klDiv Q P ≤ ENNReal.ofReal B) (hB : 0 ≤ B) {E : Set α}
    (hQE : 0 < Q.real E) :
    0 < P.real E ∧
      Q.real E * Real.log (Q.real E) - Real.exp (-1) - B ≤ Q.real E * Real.log (P.real E) := by
  classical
  have hprob_le_one {ρ : Measure α} [IsProbabilityMeasure ρ] (S : Set α) : ρ.real S ≤ 1 :=
    (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
  have hE_ne : E.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    simp at hQE
  obtain ⟨a₀, ha₀⟩ := hE_ne
  have hPE_ne : P E ≠ 0 := by
    intro h0
    exact hP a₀ (measure_mono_null (Set.singleton_subset_iff.2 ha₀) h0)
  have hPE_pos : 0 < P.real E := ENNReal.toReal_pos hPE_ne (measure_ne_top P E)
  refine ⟨hPE_pos, ?_⟩
  have hEm : MeasurableSet E := E.to_countable.measurableSet
  by_cases hPEc : P Eᶜ = 0
  · have hPE1 : P.real E = 1 := by
      have hadd := probReal_add_probReal_compl (μ := P) hEm
      have hEc0 : P.real Eᶜ = 0 := by simp [Measure.real, hPEc]
      linarith
    rw [hPE1, Real.log_one, mul_zero]
    have hlogQ : Real.log (Q.real E) ≤ 0 := Real.log_nonpos hQE.le (hprob_le_one E)
    have hmulQ : Q.real E * Real.log (Q.real E) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hQE.le hlogQ
    linarith [Real.exp_pos (-1 : ℝ)]
  let g : α → Bool := fun a ↦ decide (a ∈ E)
  have hg : Measurable g := measurable_of_countable g
  let _ : IsProbabilityMeasure (Q.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpre_true : g ⁻¹' {true} = E := by
    ext a
    simp [g]
  have hpre_false : g ⁻¹' {false} = Eᶜ := by
    ext a
    simp [g]
  have hPg_ne : ∀ b : Bool, (P.map g) {b} ≠ 0 := by
    rintro (_ | _)
    · rw [Measure.map_apply hg (MeasurableSet.singleton false), hpre_false]
      exact hPEc
    · rw [Measure.map_apply hg (MeasurableSet.singleton true), hpre_true]
      exact hPE_ne
  have hdmg : InformationTheory.klDiv (Q.map g) (P.map g) ≤ ENNReal.ofReal B :=
    (InformationTheory.klDiv_map_le Q P hg).trans hkl
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hPg_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right] at hdmg
  have hsum_le : (∑ b : Bool, (Q.map g).real {b} *
      Real.log ((Q.map g).real {b} / (P.map g).real {b})) ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).1 hdmg
  have hQt : (Q.map g).real {true} = Q.real E := by
    simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton true), hpre_true]
  have hPt : (P.map g).real {true} = P.real E := by
    simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton true), hpre_true]
  have hQf : (Q.map g).real {false} = Q.real Eᶜ := by
    simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton false), hpre_false]
  have hPf : (P.map g).real {false} = P.real Eᶜ := by
    simp [Measure.real, Measure.map_apply hg (MeasurableSet.singleton false), hpre_false]
  rw [Fintype.sum_bool, hQt, hPt, hQf, hPf] at hsum_le
  have hPEc_pos : 0 < P.real Eᶜ := ENNReal.toReal_pos hPEc (measure_ne_top P Eᶜ)
  have hterm_true : Q.real E * Real.log (Q.real E / P.real E) =
      Q.real E * Real.log (Q.real E) - Q.real E * Real.log (P.real E) := by
    rw [Real.log_div hQE.ne' hPE_pos.ne']
    ring
  have hterm_false : -Real.exp (-1) ≤ Q.real Eᶜ * Real.log (Q.real Eᶜ / P.real Eᶜ) := by
    rcases (measureReal_nonneg (μ := Q) (s := Eᶜ)).eq_or_lt with h0 | hQEc_pos
    · rw [← h0, zero_mul]
      linarith [Real.exp_pos (-1 : ℝ)]
    · have hdiv : Q.real Eᶜ * Real.log (Q.real Eᶜ / P.real Eᶜ) =
          Q.real Eᶜ * Real.log (Q.real Eᶜ) - Q.real Eᶜ * Real.log (P.real Eᶜ) := by
        rw [Real.log_div hQEc_pos.ne' hPEc_pos.ne']
        ring
      have hlogPc : Q.real Eᶜ * Real.log (P.real Eᶜ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hQEc_pos.le
          (Real.log_nonpos hPEc_pos.le (hprob_le_one Eᶜ))
      have hmullog := Real.mul_log_sub_mul_log_ge (Real.exp_pos (-1)) hQEc_pos.le
      rw [Real.log_exp] at hmullog
      linarith
  linarith

end SampleKullbackLeibler

end DenseGraphLimits

end TauCeti
