/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Bivariate Bernoulli Simplex and Bivariate Binomial Distributions

Constructs the four-cell bivariate Bernoulli probability simplex on `Bool × Bool` under the
classical Fréchet–Hoeffding joint-probability inequalities and defines the `N`-trial bivariate
binomial distribution on `ℕ × ℕ` as the coordinate-sum pushforward of the four-cell multinomial
measure `TauCeti.Probability.multinomialMeasure`.

## Main declarations

* `ProbabilityTheory.IsBivariateBernoulliParam`, `ProbabilityTheory.isBivariateBernoulliParam_iff`,
  `ProbabilityTheory.IsBivariateBernoulliParam.le_one_left`,
  `ProbabilityTheory.IsBivariateBernoulliParam.le_one_right`,
  `ProbabilityTheory.isBivariateBernoulliParam_of_stdSimplex`: admissibility predicate
  `pXY ≤ pX ∧ pXY ≤ pY ∧ pX + pY ≤ 1 + pXY` on `ℝ≥0` and realization from any finite probability
  simplex `Convexity.StdSimplex ℝ≥0 X` and events `A, B : X → Prop`.
* `ProbabilityTheory.bivariateBernoulliSimplex`: the canonical four-cell probability simplex
  `Convexity.StdSimplex ℝ≥0 (Bool × Bool)` with cell weights `pXY`, `pX - pXY`, `pY - pXY`, and
  `1 + pXY - (pX + pY)`.
* `ProbabilityTheory.bivariateBinomialOfSimplex`, `ProbabilityTheory.bivariateBinomialMeasure`,
  `ProbabilityTheory.convolutionPower_bivariateBinomialMeasure_one`: the `N`-trial bivariate
  binomial probability measure on `ℕ × ℕ` and its convolution-power representation
  `(bivariateBinomialMeasure 1 h).convolutionPower N = bivariateBinomialMeasure N h`.
* `ProbabilityTheory.map_fst_bivariateBinomialMeasure`,
  `ProbabilityTheory.map_snd_bivariateBinomialMeasure`: exact `Bin(N, pX)` and `Bin(N, pY)`
  coordinate marginals.
* `ProbabilityTheory.charFun_map_bivariateBinomialMeasure`,
  `ProbabilityTheory.eq_bivariateBinomialMeasure_of_charFun`: characteristic function on
  `EuclideanSpace ℝ (Fin 2)` and uniqueness of finite measures on `ℕ × ℕ` with that characteristic
  function.
* `ProbabilityTheory.bivariateBinomialMeasure_real_singleton`: Kawamura's closed-form singleton
  probability mass function summing over `j ∈ Finset.Icc ((q + q') - N) (min q q')`.
* `ProbabilityTheory.integral_fst_bivariateBinomialMeasure`,
  `ProbabilityTheory.integral_snd_bivariateBinomialMeasure`,
  `ProbabilityTheory.covariance_bivariateBinomialMeasure`: exact coordinate expectations `N * pX`,
  `N * pY`, and covariance `N * (pXY - pX * pY)`.
* `ProbabilityTheory.bivariateBinomialMeasure_two_correlated_separation`: concrete `N = 2`
  separation between correlated (`pXY = 3 / 8`) and independent (`pXY = 1 / 4`) bivariate binomial
  laws sharing `Bin(2, 1 / 2)` marginals.

## References

* Kazutomo Kawamura, *The structure of bivariate Poisson distribution*, Kodai Mathematical Seminar
  Reports 25 (1973), 246–256, Section 2.
* Subrahmaniam Kocherlakota and Kathleen Kocherlakota, *Bivariate Discrete Distributions*, Marcel
  Dekker, New York, 1992.
* Ricardo Carrizo Vergara, Marc Kéry, Trevor Hefley, *The evolving categories multinomial
  distribution: introduction with applications to movement ecology and vote transfer*,
  arXiv:2505.20151 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Admissible bivariate Bernoulli parameters and `Bool × Bool` simplex -/

/-- **Admissible bivariate Bernoulli parameter triple**: `pXY, pX, pY : ℝ≥0` are the joint and
marginal success probabilities of a pair of Bernoulli indicators if and only if `pXY ≤ pX`,
`pXY ≤ pY`, and `pX + pY ≤ 1 + pXY` (the Fréchet–Hoeffding bounds on `ℝ≥0`). -/
def IsBivariateBernoulliParam (pXY pX pY : ℝ≥0) : Prop :=
  pXY ≤ pX ∧ pXY ≤ pY ∧ pX + pY ≤ 1 + pXY

@[simp, grind =]
theorem isBivariateBernoulliParam_iff {pXY pX pY : ℝ≥0} :
    IsBivariateBernoulliParam pXY pX pY ↔ pXY ≤ pX ∧ pXY ≤ pY ∧ pX + pY ≤ 1 + pXY := by
  rfl

/-- **Symmetry of bivariate Bernoulli admissibility** under swapping `pX` and `pY`. -/
theorem IsBivariateBernoulliParam.symm {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    IsBivariateBernoulliParam pXY pY pX := by
  exact ⟨h.2.1, h.1, add_comm pY pX ▸ h.2.2⟩

/-- **First marginal upper bound**: any admissible triple `(pXY, pX, pY)` satisfies `pX ≤ 1`. -/
theorem IsBivariateBernoulliParam.le_one_left {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : pX ≤ 1 := by
  rcases h with ⟨_, hpY, hsum⟩
  rw [← NNReal.coe_le_coe] at hpY hsum ⊢
  push_cast at hpY hsum ⊢
  linarith

/-- **Second marginal upper bound**: any admissible triple `(pXY, pX, pY)` satisfies `pY ≤ 1`. -/
theorem IsBivariateBernoulliParam.le_one_right {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : pY ≤ 1 := by
  exact h.symm.le_one_left

/-- **First marginal unit-interval membership**: `(pX : ℝ) ∈ unitInterval`. -/
theorem IsBivariateBernoulliParam.coe_mem_unitInterval_left {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : (pX : ℝ) ∈ unitInterval := by
  exact ⟨NNReal.coe_nonneg pX, NNReal.coe_le_one.mpr h.le_one_left⟩

/-- **Second marginal unit-interval membership**: `(pY : ℝ) ∈ unitInterval`. -/
theorem IsBivariateBernoulliParam.coe_mem_unitInterval_right {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : (pY : ℝ) ∈ unitInterval := by
  exact ⟨NNReal.coe_nonneg pY, NNReal.coe_le_one.mpr h.le_one_right⟩

/-- **Event realization on a finite standard simplex**: for any finite probability simplex
`p : StdSimplex ℝ≥0 X` and decidable predicates `A, B : X → Prop`, the joint mass on `A ∧ B` and
the marginal masses on `A` and `B` form an admissible bivariate Bernoulli parameter triple. -/
theorem isBivariateBernoulliParam_of_stdSimplex {X : Type*} [Fintype X]
    (p : StdSimplex ℝ≥0 X) (A B : X → Prop) [DecidablePred A] [DecidablePred B] :
    IsBivariateBernoulliParam
      (∑ x with A x ∧ B x, p.weights x)
      (∑ x with A x, p.weights x)
      (∑ x with B x, p.weights x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_le_sum_of_subset fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  · exact Finset.sum_le_sum_of_subset fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.2⟩
  · rw [← p.total_of_fintype]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

/-- **Bivariate Bernoulli four-cell simplex**: given `h : IsBivariateBernoulliParam pXY pX pY`, the
canonical `StdSimplex ℝ≥0 (Bool × Bool)` assigning weights `pXY` to `(true, true)`, `pX - pXY` to
`(true, false)`, `pY - pXY` to `(false, true)`, and `1 + pXY - (pX + pY)` to `(false, false)`. -/
def bivariateBernoulliSimplex {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : StdSimplex ℝ≥0 (Bool × Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun
    | (true, true) => pXY
    | (true, false) => pX - pXY
    | (false, true) => pY - pXY
    | (false, false) => 1 + pXY - (pX + pY)
  nonneg := by simp
  total := by
    have ⟨hpX, hpY, hsum⟩ := h
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← NNReal.coe_inj]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      NNReal.coe_sub hpX, NNReal.coe_sub hpY, NNReal.coe_sub hsum, NNReal.coe_add, NNReal.coe_one]
    ring

@[simp, grind =]
theorem bivariateBernoulliSimplex_weights_true_true {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBernoulliSimplex h).weights (true, true) = pXY := by
  rfl

@[simp, grind =]
theorem bivariateBernoulliSimplex_weights_true_false {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBernoulliSimplex h).weights (true, false) = pX - pXY := by
  rfl

@[simp, grind =]
theorem bivariateBernoulliSimplex_weights_false_true {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBernoulliSimplex h).weights (false, true) = pY - pXY := by
  rfl

@[simp, grind =]
theorem bivariateBernoulliSimplex_weights_false_false {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBernoulliSimplex h).weights (false, false) = 1 + pXY - (pX + pY) := by
  rfl

/-! ### Bivariate binomial measure, convolution power, and binomial marginals -/

private def bivariateCountMap (k : Bool × Bool → ℕ) : ℕ × ℕ :=
  (k (true, true) + k (true, false), k (true, true) + k (false, true))

private def bivariateCountHom : (Bool × Bool → ℕ) →+ ℕ × ℕ where
  toFun := bivariateCountMap
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

private theorem measurable_bivariateCount :
    Measurable (fun k : Bool × Bool → ℕ ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true))) := by
  fun_prop

/-- **Simplex-parametrized bivariate binomial distribution**: pushforward of the `N`-trial
multinomial measure on `Bool × Bool → ℕ` along `(k₁₁ + k₁₀, k₁₁ + k₀₁)`. -/
def bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) : Measure (ℕ × ℕ) :=
  (multinomialMeasure N c).map
    (fun k ↦ (k (true, true) + k (true, false), k (true, true) + k (false, true)))

/-- Definitional unfolding of `bivariateBinomialOfSimplex`. -/
theorem bivariateBinomialOfSimplex_def (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    bivariateBinomialOfSimplex N c =
      (multinomialMeasure N c).map
        (fun k ↦ (k (true, true) + k (true, false), k (true, true) + k (false, true))) := by
  rfl

/-- **Bivariate binomial distribution** on `ℕ × ℕ` with trial count `N` and admissible Bernoulli
parameters `(pXY, pX, pY)`. -/
def bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) : Measure (ℕ × ℕ) :=
  bivariateBinomialOfSimplex N (bivariateBernoulliSimplex h)

/-- Definitional unfolding of `bivariateBinomialMeasure`. -/
theorem bivariateBinomialMeasure_def (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    bivariateBinomialMeasure N h =
      bivariateBinomialOfSimplex N (bivariateBernoulliSimplex h) := by
  rfl

/-- `bivariateBinomialOfSimplex N c` is a probability measure on `ℕ × ℕ`. -/
instance isProbabilityMeasure_bivariateBinomialOfSimplex
    (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    IsProbabilityMeasure (bivariateBinomialOfSimplex N c) := by
  have := isProbabilityMeasure_multinomialMeasure N c
  refine ⟨?_⟩
  rw [bivariateBinomialOfSimplex_def, Measure.map_apply measurable_bivariateCount .univ]
  simp

/-- `bivariateBinomialMeasure N h` is a probability measure on `ℕ × ℕ`. -/
instance isProbabilityMeasure_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    IsProbabilityMeasure (bivariateBinomialMeasure N h) := by
  exact isProbabilityMeasure_bivariateBinomialOfSimplex N (bivariateBernoulliSimplex h)

@[simp]
theorem bivariateBinomialOfSimplex_zero (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    bivariateBinomialOfSimplex 0 c = Measure.dirac (0, 0) := by
  rw [bivariateBinomialOfSimplex_def, multinomialMeasure_zero,
    Measure.map_dirac' measurable_bivariateCount]
  rfl

/-- At `N = 0` trials, `bivariateBinomialMeasure 0 h` is the point mass at `(0, 0)`. -/
@[simp]
theorem bivariateBinomialMeasure_zero {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    bivariateBinomialMeasure 0 h = Measure.dirac (0, 0) := by
  exact bivariateBinomialOfSimplex_zero (bivariateBernoulliSimplex h)

/-- **Convolution-power representation (`StdSimplex` form)**: the `N`-fold additive convolution
power of the single-trial bivariate Bernoulli measure equals the `N`-trial law. -/
@[simp]
theorem convolutionPower_bivariateBinomialOfSimplex_one
    (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    (bivariateBinomialOfSimplex 1 c).convolutionPower N = bivariateBinomialOfSimplex N c := by
  have := isProbabilityMeasure_multinomialMeasure 1 c
  change ((multinomialMeasure 1 c).map bivariateCountHom).convolutionPower N =
    (multinomialMeasure N c).map bivariateCountHom
  rw [← Measure.map_convolutionPower (multinomialMeasure 1 c) bivariateCountHom
    measurable_bivariateCount N, convolutionPower_multinomialMeasure_one]

/-- **Convolution-power representation**: `(bivariateBinomialMeasure 1 h).convolutionPower N`
equals `bivariateBinomialMeasure N h`. -/
@[simp]
theorem convolutionPower_bivariateBinomialMeasure_one (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBinomialMeasure 1 h).convolutionPower N = bivariateBinomialMeasure N h := by
  exact convolutionPower_bivariateBinomialOfSimplex_one N (bivariateBernoulliSimplex h)

/-- **Convolution additivity in trial count**: convolving `M`-trial and `N`-trial bivariate
binomial laws with identical Bernoulli parameters yields the `(M + N)`-trial law. -/
theorem bivariateBinomialMeasure_conv (M N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    bivariateBinomialMeasure M h ∗ bivariateBinomialMeasure N h =
      bivariateBinomialMeasure (M + N) h := by
  rw [← convolutionPower_bivariateBinomialMeasure_one M h,
    ← convolutionPower_bivariateBinomialMeasure_one N h,
    ← convolutionPower_bivariateBinomialMeasure_one (M + N) h,
    Measure.convolutionPower_add]

private theorem weights_map_fst_true (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    (c.map Prod.fst).weights true = c.weights (true, true) + c.weights (true, false) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_prod_type, add_comm]

private theorem weights_map_snd_true (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    (c.map Prod.snd).weights true = c.weights (true, true) + c.weights (false, true) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_prod_type, add_comm]

/-- **First coordinate marginal (`StdSimplex` form)**: projecting `bivariateBinomialOfSimplex N c`
onto `Prod.fst` gives the binomial distribution with cell probability `(c.map Prod.fst)` at `true`.
-/
theorem map_fst_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    (bivariateBinomialOfSimplex N c).map Prod.fst =
      Bin(N, (c.map Prod.fst).multinomialCellProbability true) := by
  have hcomp : (Prod.fst ∘ fun k : Bool × Bool → ℕ ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true))) =
      (fun m : Bool → ℕ ↦ m true) ∘ FunOnFinite.map (M := ℕ) Prod.fst := by
    ext k
    simp [FunOnFinite.map_apply_apply, Finset.sum_filter, Fintype.sum_prod_type, add_comm]
  rw [bivariateBinomialOfSimplex_def,
    Measure.map_map measurable_fst measurable_bivariateCount, hcomp,
    ← Measure.map_map (measurable_pi_apply true)
      (FunOnFinite.continuous_map ℕ Prod.fst).measurable,
    map_funOnFinite_map_multinomialMeasure, map_eval_multinomialMeasure]

/-- **Second coordinate marginal (`StdSimplex` form)**: projecting `bivariateBinomialOfSimplex N c`
onto `Prod.snd` gives the binomial distribution with cell probability `(c.map Prod.snd)` at `true`.
-/
theorem map_snd_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    (bivariateBinomialOfSimplex N c).map Prod.snd =
      Bin(N, (c.map Prod.snd).multinomialCellProbability true) := by
  have hcomp : (Prod.snd ∘ fun k : Bool × Bool → ℕ ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true))) =
      (fun m : Bool → ℕ ↦ m true) ∘ FunOnFinite.map (M := ℕ) Prod.snd := by
    ext k
    simp [FunOnFinite.map_apply_apply, Finset.sum_filter, Fintype.sum_prod_type, add_comm]
  rw [bivariateBinomialOfSimplex_def,
    Measure.map_map measurable_snd measurable_bivariateCount, hcomp,
    ← Measure.map_map (measurable_pi_apply true)
      (FunOnFinite.continuous_map ℕ Prod.snd).measurable,
    map_funOnFinite_map_multinomialMeasure, map_eval_multinomialMeasure]

/-- **First coordinate marginal**: the first coordinate of `bivariateBinomialMeasure N h` has law
`Bin(N, pX)`. -/
@[simp]
theorem map_fst_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBinomialMeasure N h).map Prod.fst =
      binomial N ⟨(pX : ℝ), h.coe_mem_unitInterval_left⟩ := by
  rw [bivariateBinomialMeasure_def, map_fst_bivariateBinomialOfSimplex]
  refine congrArg (binomial N) (Subtype.ext ?_)
  rw [StdSimplex.coe_multinomialCellProbability, weights_map_fst_true]
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_true_false, NNReal.coe_add, NNReal.coe_sub h.1]
  ring

/-- **Second coordinate marginal**: the second coordinate of `bivariateBinomialMeasure N h` has law
`Bin(N, pY)`. -/
@[simp]
theorem map_snd_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    (bivariateBinomialMeasure N h).map Prod.snd =
      binomial N ⟨(pY : ℝ), h.coe_mem_unitInterval_right⟩ := by
  rw [bivariateBinomialMeasure_def, map_snd_bivariateBinomialOfSimplex]
  refine congrArg (binomial N) (Subtype.ext ?_)
  rw [StdSimplex.coe_multinomialCellProbability, weights_map_snd_true]
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_false_true, NNReal.coe_add, NNReal.coe_sub h.2.1]
  ring

/-! ### Characteristic function and uniqueness on `EuclideanSpace ℝ (Fin 2)` -/

private def bivariateFrequencyPullback (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Bool × Bool) :=
  WithLp.toLp 2 fun
    | (true, true) => ξ 0 + ξ 1
    | (true, false) => ξ 0
    | (false, true) => ξ 1
    | (false, false) => 0

@[simp]
private theorem bivariateFrequencyPullback_true_true (ξ : EuclideanSpace ℝ (Fin 2)) :
    bivariateFrequencyPullback ξ (true, true) = ξ 0 + ξ 1 :=
  rfl

@[simp]
private theorem bivariateFrequencyPullback_true_false (ξ : EuclideanSpace ℝ (Fin 2)) :
    bivariateFrequencyPullback ξ (true, false) = ξ 0 :=
  rfl

@[simp]
private theorem bivariateFrequencyPullback_false_true (ξ : EuclideanSpace ℝ (Fin 2)) :
    bivariateFrequencyPullback ξ (false, true) = ξ 1 :=
  rfl

@[simp]
private theorem bivariateFrequencyPullback_false_false (ξ : EuclideanSpace ℝ (Fin 2)) :
    bivariateFrequencyPullback ξ (false, false) = 0 :=
  rfl

private theorem inner_bivariateToEuclidean (k : Bool × Bool → ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (multinomialToEuclidean
      ![k (true, true) + k (true, false), k (true, true) + k (false, true)]) ξ =
      inner ℝ (multinomialToEuclidean k) (bivariateFrequencyPullback ξ) := by
  rw [real_inner_comm, inner_multinomialToEuclidean,
    real_inner_comm (bivariateFrequencyPullback ξ) (multinomialToEuclidean k),
    inner_multinomialToEuclidean]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fintype.sum_prod_type, Fintype.sum_bool, bivariateFrequencyPullback_true_true,
    bivariateFrequencyPullback_true_false, bivariateFrequencyPullback_false_true,
    bivariateFrequencyPullback_false_false, Nat.cast_add]
  ring

private theorem measurableEmbedding_pairToEuclidean :
    MeasurableEmbedding (fun z : ℕ × ℕ ↦ multinomialToEuclidean ![z.1, z.2]) := by
  let e : ℕ × ℕ ≃ᵐ (Fin 2 → ℕ) :=
    { toFun := fun z ↦ ![z.1, z.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun := .of_discrete
      measurable_invFun := .of_discrete }
  exact (measurableEmbedding_multinomialToEuclidean (ι := Fin 2)).comp e.measurableEmbedding

/-- **Characteristic function (`StdSimplex` form)**: characteristic function of
`bivariateBinomialOfSimplex N c` embedded into `EuclideanSpace ℝ (Fin 2)`. -/
theorem charFun_map_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun ((bivariateBinomialOfSimplex N c).map
      (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ =
      ((c.weights (true, true) : ℂ) * Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) +
        (c.weights (true, false) : ℂ) * Complex.exp (Complex.I * (ξ 0 : ℂ)) +
        (c.weights (false, true) : ℂ) * Complex.exp (Complex.I * (ξ 1 : ℂ)) +
        (c.weights (false, false) : ℂ)) ^ N := by
  have hemb : Measurable (fun z : ℕ × ℕ ↦ multinomialToEuclidean ![z.1, z.2]) :=
    measurableEmbedding_pairToEuclidean.measurable
  calc charFun ((bivariateBinomialOfSimplex N c).map
        (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ
      = charFun ((multinomialMeasure N c).map multinomialToEuclidean)
          (bivariateFrequencyPullback ξ) := by
        rw [bivariateBinomialOfSimplex_def, charFun_apply, charFun_apply,
          Measure.map_map hemb measurable_bivariateCount,
          integral_map (hemb.comp measurable_bivariateCount).aemeasurable (by fun_prop),
          integral_map measurable_multinomialToEuclidean.aemeasurable (by fun_prop)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
        simp only [Function.comp_apply, inner_bivariateToEuclidean]
    _ = _ := by
        rw [charFun_map_multinomialToEuclidean_multinomialMeasure]
        congr 1
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, bivariateFrequencyPullback_true_true,
          bivariateFrequencyPullback_true_false, bivariateFrequencyPullback_false_true,
          bivariateFrequencyPullback_false_false, Complex.ofReal_add, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, mul_one]
        ring

/-- **Characteristic function of the bivariate binomial distribution** embedded into
`EuclideanSpace ℝ (Fin 2)` via `z ↦ multinomialToEuclidean ![z.1, z.2]`. -/
theorem charFun_map_bivariateBinomialMeasure {pXY pX pY : ℝ≥0} (N : ℕ)
    (h : IsBivariateBernoulliParam pXY pX pY) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun ((bivariateBinomialMeasure N h).map (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ =
      ((pXY : ℂ) * Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) +
        ((pX : ℂ) - (pXY : ℂ)) * Complex.exp (Complex.I * (ξ 0 : ℂ)) +
        ((pY : ℂ) - (pXY : ℂ)) * Complex.exp (Complex.I * (ξ 1 : ℂ)) +
        (1 - (pX : ℂ) - (pY : ℂ) + (pXY : ℂ))) ^ N := by
  have ⟨hpX, hpY, hsum⟩ := isBivariateBernoulliParam_iff.mp h
  rw [bivariateBinomialMeasure_def, charFun_map_bivariateBinomialOfSimplex]
  congr 1
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_true_false, bivariateBernoulliSimplex_weights_false_true,
    bivariateBernoulliSimplex_weights_false_false, NNReal.coe_sub hpX, NNReal.coe_sub hpY,
    NNReal.coe_sub hsum, NNReal.coe_add, NNReal.coe_one, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

/-- **Characteristic-function uniqueness for the bivariate binomial law**: any finite measure `μ`
on `ℕ × ℕ` whose pushforward to `EuclideanSpace ℝ (Fin 2)` has the bivariate binomial
characteristic function equals `bivariateBinomialMeasure N h`. -/
theorem eq_bivariateBinomialMeasure_of_charFun {pXY pX pY : ℝ≥0} {μ : Measure (ℕ × ℕ)}
    [IsFiniteMeasure μ] (N : ℕ) (h : IsBivariateBernoulliParam pXY pX pY)
    (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      charFun (μ.map (fun z ↦ multinomialToEuclidean ![z.1, z.2])) ξ =
        ((pXY : ℂ) * Complex.exp (Complex.I * ((ξ 0 : ℂ) + (ξ 1 : ℂ))) +
          ((pX : ℂ) - (pXY : ℂ)) * Complex.exp (Complex.I * (ξ 0 : ℂ)) +
          ((pY : ℂ) - (pXY : ℂ)) * Complex.exp (Complex.I * (ξ 1 : ℂ)) +
          (1 - (pX : ℂ) - (pY : ℂ) + (pXY : ℂ))) ^ N) :
    μ = bivariateBinomialMeasure N h := by
  apply measurableEmbedding_pairToEuclidean.map_injective
  apply Measure.ext_of_charFun
  funext ξ
  rw [hcf ξ, charFun_map_bivariateBinomialMeasure N h ξ]

/-! ### Kawamura singleton probability mass function -/

private def kawamuraCellVector (N q q' j : ℕ) : Bool × Bool → ℕ
  | (true, true) => j
  | (true, false) => q - j
  | (false, true) => q' - j
  | (false, false) => N + j - (q + q')

/-- **Kawamura singleton PMF (`StdSimplex` form)**: exact real mass assigned to `(q, q')` by
`bivariateBinomialOfSimplex N c`. -/
theorem bivariateBinomialOfSimplex_real_singleton (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool))
    (q q' : ℕ) :
    (bivariateBinomialOfSimplex N c).real {(q, q')} =
      ∑ j ∈ Finset.Icc ((q + q') - N) (min q q'),
        ((N.factorial : ℝ) /
          (((N + j - (q + q')).factorial : ℝ) * ((q - j).factorial : ℝ) *
            ((q' - j).factorial : ℝ) * (j.factorial : ℝ))) *
        (c.weights (true, true) : ℝ) ^ j *
        (c.weights (true, false) : ℝ) ^ (q - j) *
        (c.weights (false, true) : ℝ) ^ (q' - j) *
        (c.weights (false, false) : ℝ) ^ (N + j - (q + q')) := by
  let S : Finset (Bool × Bool → ℕ) :=
    (Finset.piAntidiag Finset.univ N).filter fun k ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true)) = (q, q')
  have hreal : (bivariateBinomialOfSimplex N c).real {(q, q')} =
      ∑ k ∈ S, (multinomialMeasure N c).real {k} := by
    have hmap : bivariateBinomialOfSimplex N c {(q, q')} =
        ∑ k ∈ S, multinomialWeight c.weights k := by
      classical
      rw [bivariateBinomialOfSimplex_def,
        Measure.map_apply measurable_bivariateCount (measurableSet_singleton _),
        multinomialMeasure_def]
      simp only [sum_apply, smul_apply, Measure.dirac_apply' _ .of_discrete, Set.indicator_apply,
        Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Pi.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_filter, S]
      refine Finset.sum_congr (by ext; simp) fun _ _ ↦ by split_ifs <;> rfl
    rw [measureReal_def, hmap,
      ENNReal.toReal_sum (fun k _ ↦ multinomialWeight_ne_top c.weights k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hk).1).1
    rw [measureReal_def, multinomialMeasure_singleton]
    simp only [hsum, ↓reduceIte]
  rw [hreal]
  symm
  refine Finset.sum_bij (fun j _ ↦ kawamuraCellVector N q q' j) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hlow, hhigh⟩
    rcases le_min_iff.mp hhigh with ⟨hjq, hjq'⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, kawamuraCellVector]
      omega
    · simp only [kawamuraCellVector, Prod.mk.injEq]
      omega
  · intro j₁ _ j₂ _ hEq
    exact congr_fun hEq (true, true)
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_anti, hk_proj⟩
    have hsum : ∑ i, k i = N := (Finset.mem_piAntidiag.mp hk_anti).1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
    rw [Prod.mk.injEq] at hk_proj
    rcases hk_proj with ⟨hq, hq'⟩
    refine ⟨k (true, true), Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, ?_⟩
    ext ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp only [kawamuraCellVector] <;> omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hlow, hhigh⟩
    rcases le_min_iff.mp hhigh with ⟨hjq, hjq'⟩
    have hsum : ∑ i, kawamuraCellVector N q q' j i = N := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, kawamuraCellVector]
      omega
    rw [multinomialMeasure_real_singleton]
    simp only [hsum, ↓reduceIte]
    have hfact : (∏ i : Bool × Bool, ((kawamuraCellVector N q q' j i).factorial : ℝ)) =
        ((N + j - (q + q')).factorial : ℝ) * ((q - j).factorial : ℝ) *
          ((q' - j).factorial : ℝ) * (j.factorial : ℝ) := by
      simp only [Fintype.prod_prod_type, Fintype.prod_bool, kawamuraCellVector]
      ring
    rw [hfact]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, kawamuraCellVector]
    ring

/-- **Kawamura's singleton PMF for the bivariate binomial distribution**: for any `N, q, q' : ℕ`
and `h : IsBivariateBernoulliParam pXY pX pY`, the probability mass at `(q, q')` sums over joint
success counts `j ∈ Finset.Icc ((q + q') - N) (min q q')` (automatically vanishing when `q > N` or
`q' > N`). -/
theorem bivariateBinomialMeasure_real_singleton (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) (q q' : ℕ) :
    (bivariateBinomialMeasure N h).real {(q, q')} =
      ∑ j ∈ Finset.Icc ((q + q') - N) (min q q'),
        ((N.factorial : ℝ) /
          (((N + j - (q + q')).factorial : ℝ) * ((q - j).factorial : ℝ) *
            ((q' - j).factorial : ℝ) * (j.factorial : ℝ))) *
        (pXY : ℝ) ^ j * ((pX : ℝ) - (pXY : ℝ)) ^ (q - j) *
        ((pY : ℝ) - (pXY : ℝ)) ^ (q' - j) *
        (1 - (pX : ℝ) - (pY : ℝ) + (pXY : ℝ)) ^ (N + j - (q + q')) := by
  have ⟨hpX, hpY, hsum⟩ := isBivariateBernoulliParam_iff.mp h
  rw [bivariateBinomialMeasure_def, bivariateBinomialOfSimplex_real_singleton]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_true_false, bivariateBernoulliSimplex_weights_false_true,
    bivariateBernoulliSimplex_weights_false_false, NNReal.coe_sub hpX, NNReal.coe_sub hpY,
    NNReal.coe_sub hsum, NNReal.coe_add, NNReal.coe_one]
  ring

/-! ### Moments and covariance -/

private theorem memLp_cast_apply_multinomialMeasure
    (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) (b : Bool × Bool) :
    MemLp (fun k : Bool × Bool → ℕ ↦ (k b : ℝ)) 2 (multinomialMeasure N c) := by
  have hmem := memLp_id_map_multinomialToEuclidean_multinomialMeasure N c
  have hproj : MemLp (fun z : EuclideanSpace ℝ (Bool × Bool) ↦ z b) 2
      ((multinomialMeasure N c).map multinomialToEuclidean) := by
    simpa using hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj b)
  simpa [Function.comp_def, multinomialToEuclidean_apply] using
    (memLp_map_measure_iff hproj.aestronglyMeasurable
      measurable_multinomialToEuclidean.aemeasurable).mp hproj

/-- **First-coordinate expectation (`StdSimplex` form)**. -/
theorem integral_fst_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    ∫ z, (z.1 : ℝ) ∂bivariateBinomialOfSimplex N c =
      (N : ℝ) * ((c.weights (true, true) : ℝ) + (c.weights (true, false) : ℝ)) := by
  rw [bivariateBinomialOfSimplex_def,
    integral_map measurable_bivariateCount.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  simp only [Nat.cast_add]
  rw [integral_add (integrable_multinomialMeasure _ N c) (integrable_multinomialMeasure _ N c),
    integral_cast_apply_multinomialMeasure, integral_cast_apply_multinomialMeasure]
  ring

/-- **Second-coordinate expectation (`StdSimplex` form)**. -/
theorem integral_snd_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    ∫ z, (z.2 : ℝ) ∂bivariateBinomialOfSimplex N c =
      (N : ℝ) * ((c.weights (true, true) : ℝ) + (c.weights (false, true) : ℝ)) := by
  rw [bivariateBinomialOfSimplex_def,
    integral_map measurable_bivariateCount.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  simp only [Nat.cast_add]
  rw [integral_add (integrable_multinomialMeasure _ N c) (integrable_multinomialMeasure _ N c),
    integral_cast_apply_multinomialMeasure, integral_cast_apply_multinomialMeasure]
  ring

/-- **First-coordinate expectation**: `∫ z, (z.1 : ℝ) ∂bivariateBinomialMeasure N h = N * pX`. -/
@[simp]
theorem integral_fst_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    ∫ z, (z.1 : ℝ) ∂bivariateBinomialMeasure N h = (N : ℝ) * (pX : ℝ) := by
  rw [bivariateBinomialMeasure_def, integral_fst_bivariateBinomialOfSimplex]
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_true_false, NNReal.coe_sub h.1]
  ring

/-- **Second-coordinate expectation**: `∫ z, (z.2 : ℝ) ∂bivariateBinomialMeasure N h = N * pY`. -/
@[simp]
theorem integral_snd_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    ∫ z, (z.2 : ℝ) ∂bivariateBinomialMeasure N h = (N : ℝ) * (pY : ℝ) := by
  rw [bivariateBinomialMeasure_def, integral_snd_bivariateBinomialOfSimplex]
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_false_true, NNReal.coe_sub h.2.1]
  ring

/-- **Coordinate covariance (`StdSimplex` form)**. -/
theorem covariance_bivariateBinomialOfSimplex (N : ℕ) (c : StdSimplex ℝ≥0 (Bool × Bool)) :
    cov[fun z : ℕ × ℕ ↦ (z.1 : ℝ), fun z : ℕ × ℕ ↦ (z.2 : ℝ); bivariateBinomialOfSimplex N c] =
      (N : ℝ) * ((c.weights (true, true) : ℝ) -
        ((c.weights (true, true) : ℝ) + (c.weights (true, false) : ℝ)) *
          ((c.weights (true, true) : ℝ) + (c.weights (false, true) : ℝ))) := by
  have := isProbabilityMeasure_multinomialMeasure N c
  have htt := memLp_cast_apply_multinomialMeasure N c (true, true)
  have htf := memLp_cast_apply_multinomialMeasure N c (true, false)
  have hft := memLp_cast_apply_multinomialMeasure N c (false, true)
  rw [bivariateBinomialOfSimplex_def,
    covariance_map Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable measurable_bivariateCount.aemeasurable]
  have hX : ((fun z : ℕ × ℕ ↦ (z.1 : ℝ)) ∘ fun k : Bool × Bool → ℕ ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true))) =
      (fun k : Bool × Bool → ℕ ↦ (k (true, true) : ℝ)) +
        fun k ↦ (k (true, false) : ℝ) := by
    ext k; simp
  have hY : ((fun z : ℕ × ℕ ↦ (z.2 : ℝ)) ∘ fun k : Bool × Bool → ℕ ↦
      (k (true, true) + k (true, false), k (true, true) + k (false, true))) =
      (fun k : Bool × Bool → ℕ ↦ (k (true, true) : ℝ)) +
        fun k ↦ (k (false, true) : ℝ) := by
    ext k; simp
  rw [hX, hY, covariance_add_left htt htf (htt.add hft),
    covariance_add_right htt htt hft, covariance_add_right htf htt hft,
    covariance_cast_apply_multinomialMeasure, covariance_cast_apply_multinomialMeasure,
    covariance_cast_apply_multinomialMeasure, covariance_cast_apply_multinomialMeasure]
  simp only [↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false,
    false_and]
  ring

/-- **Covariance of the bivariate binomial distribution**:
`cov[z.1, z.2; bivariateBinomialMeasure N h] = N * (pXY - pX * pY)`. -/
@[simp]
theorem covariance_bivariateBinomialMeasure (N : ℕ) {pXY pX pY : ℝ≥0}
    (h : IsBivariateBernoulliParam pXY pX pY) :
    cov[fun z : ℕ × ℕ ↦ (z.1 : ℝ), fun z : ℕ × ℕ ↦ (z.2 : ℝ); bivariateBinomialMeasure N h] =
      (N : ℝ) * ((pXY : ℝ) - (pX : ℝ) * (pY : ℝ)) := by
  rw [bivariateBinomialMeasure_def, covariance_bivariateBinomialOfSimplex]
  simp only [bivariateBernoulliSimplex_weights_true_true,
    bivariateBernoulliSimplex_weights_true_false, bivariateBernoulliSimplex_weights_false_true,
    NNReal.coe_sub h.1, NNReal.coe_sub h.2.1]
  ring

/-! ### Concrete admissibility sharpness and correlated vs. independent separation witnesses -/

/-- **Admissibility of the positively correlated parameter `(3 / 8, 1 / 2, 1 / 2)`**. -/
theorem isBivariateBernoulliParam_three_eighths :
    IsBivariateBernoulliParam (3 / 8) (1 / 2) (1 / 2) := by
  rw [isBivariateBernoulliParam_iff]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [← NNReal.coe_le_coe]; push_cast; norm_num)

/-- **Admissibility of the independent parameter `(1 / 4, 1 / 2, 1 / 2)`**. -/
theorem isBivariateBernoulliParam_one_fourth :
    IsBivariateBernoulliParam (1 / 4) (1 / 2) (1 / 2) := by
  rw [isBivariateBernoulliParam_iff]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [← NNReal.coe_le_coe]; push_cast; norm_num)

/-- **Lower Fréchet-bound sharpness witness**: `(0, 3 / 4, 3 / 4)` satisfies `0 ≤ 3 / 4 ≤ 1` on
both marginals yet fails `IsBivariateBernoulliParam` because `3 / 4 + 3 / 4 > 1 + 0`. -/
theorem not_isBivariateBernoulliParam_zero_three_fourths :
    ¬ IsBivariateBernoulliParam 0 (3 / 4) (3 / 4) := by
  rw [isBivariateBernoulliParam_iff]
  rintro ⟨_, _, hsum⟩
  rw [← NNReal.coe_le_coe] at hsum
  push_cast at hsum
  norm_num at hsum

/-- **Upper Fréchet-bound sharpness witness**: `(5 / 8, 1 / 2, 1 / 2)` satisfies
`1 / 2 + 1 / 2 ≤ 1 + 5 / 8` yet fails `IsBivariateBernoulliParam` because `5 / 8 > 1 / 2`. -/
theorem not_isBivariateBernoulliParam_five_eighths :
    ¬ IsBivariateBernoulliParam (5 / 8) (1 / 2) (1 / 2) := by
  rw [isBivariateBernoulliParam_iff]
  rintro ⟨hpX, _, _⟩
  rw [← NNReal.coe_le_coe] at hpX
  push_cast at hpX
  norm_num at hpX

/-- **Concrete `N = 2` correlated vs. independent separation**: the `N = 2` bivariate binomial laws
with parameters `(3 / 8, 1 / 2, 1 / 2)` and `(1 / 4, 1 / 2, 1 / 2)` share identical `Bin(2, 1 / 2)`
first and second marginals, yet the former has strictly positive covariance `1 / 4 > 0` and mass
`5 / 16` at `(1, 1)`, whereas the latter has zero covariance and mass `1 / 4` at `(1, 1)`, so their
joint laws are distinct. -/
theorem bivariateBinomialMeasure_two_correlated_separation :
    let hCorr := isBivariateBernoulliParam_three_eighths
    let hInd := isBivariateBernoulliParam_one_fourth
    (bivariateBinomialMeasure 2 hCorr).map Prod.fst =
        (bivariateBinomialMeasure 2 hInd).map Prod.fst ∧
      (bivariateBinomialMeasure 2 hCorr).map Prod.snd =
        (bivariateBinomialMeasure 2 hInd).map Prod.snd ∧
      cov[fun z : ℕ × ℕ ↦ (z.1 : ℝ), fun z : ℕ × ℕ ↦ (z.2 : ℝ);
          bivariateBinomialMeasure 2 hCorr] = 1 / 4 ∧
      cov[fun z : ℕ × ℕ ↦ (z.1 : ℝ), fun z : ℕ × ℕ ↦ (z.2 : ℝ);
          bivariateBinomialMeasure 2 hInd] = 0 ∧
      (bivariateBinomialMeasure 2 hCorr).real {(1, 1)} = 5 / 16 ∧
      (bivariateBinomialMeasure 2 hInd).real {(1, 1)} = 1 / 4 ∧
      bivariateBinomialMeasure 2 hCorr ≠ bivariateBinomialMeasure 2 hInd := by
  have hpmf_corr :
      (bivariateBinomialMeasure 2 isBivariateBernoulliParam_three_eighths).real {(1, 1)} =
        5 / 16 := by
    rw [bivariateBinomialMeasure_real_singleton]
    have hIcc : Finset.Icc ((1 + 1) - 2) (min 1 1) = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair zero_ne_one]
    push_cast
    norm_num [Nat.factorial]
  have hpmf_ind :
      (bivariateBinomialMeasure 2 isBivariateBernoulliParam_one_fourth).real {(1, 1)} =
        1 / 4 := by
    rw [bivariateBinomialMeasure_real_singleton]
    have hIcc : Finset.Icc ((1 + 1) - 2) (min 1 1) = {0, 1} := by decide
    rw [hIcc, Finset.sum_pair zero_ne_one]
    push_cast
    norm_num [Nat.factorial]
  refine ⟨by simp, by simp, ?_, ?_, hpmf_corr, hpmf_ind, fun hEq ↦ ?_⟩
  · rw [covariance_bivariateBinomialMeasure]
    push_cast
    norm_num
  · rw [covariance_bivariateBinomialMeasure]
    push_cast
    norm_num
  · have hval := congrArg (fun μ : Measure (ℕ × ℕ) ↦ μ.real {(1, 1)}) hEq
    rw [hpmf_corr, hpmf_ind] at hval
    norm_num at hval

end ProbabilityTheory
