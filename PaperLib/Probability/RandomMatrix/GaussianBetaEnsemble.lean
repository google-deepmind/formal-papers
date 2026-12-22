/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Gaussian β-Ensemble Measure, Translation Invariance, and Submicroscopic Wegner Reduction

This module constructs the canonical `N`-particle **Gaussian β-ensemble (GβE)** probability
measure `ProbabilityTheory.gbeMeasure N β` on `Fin N → ℝ` for arbitrary inverse temperature
`β > 0`, proves finiteness and positivity of its partition function `gbePartition N β`, establishes
the exact uniform translation identity and translation-invariance inequality for its density, and
derives the submicroscopic Wegner expectation reduction and Markov particle-hitting bound:

1. **Canonical GβE density and probability measure**: for `N ≥ 1` and `β > 0`, the unnormalized
   weight `gbeWeight N β x = exp(-(Nβ/4) ∑_k x_k²) ∏_{i < j} |x_i - x_j|^β` is continuous,
   nonnegative, strictly positive on injective configurations (agreeing with
   `exp(-gbeHamiltonian N β x)`), and Lebesgue-integrable on `Fin N → ℝ` with strictly positive
   partition function `gbePartition N β = ∫ x, gbeWeight N β x`. Dividing by `gbePartition N β`
   produces the canonical probability measure `gbeMeasure N β`.
2. **Exact translation shift identity and inequality**: because the Vandermonde factor
   `∏_{i < j} |x_i - x_j|^β` is invariant under uniform shifts `x ↦ x - t · 1`, the density
   satisfies `gbeDensity N β (fun k ↦ x k - t) = gbeDensity N β x * exp(...)` with exponent
   `t (Nβ/2) ∑ x_k - t² (N²β/4)`. Integrating over `[0, 1/N]` or `[-1/N, 0]` according to the sign
   of `∑ x_k` yields the sharp translation-invariance bound
   `gbeDensity N β x ≤ exp(β / 4) * N * ∫ t in [-1/N, 1/N], gbeDensity N β (fun k ↦ x k - t)`.
3. **Submicroscopic Wegner expectation reduction and Markov hitting bound**: for the particle
   counting function `particleCount I x = ∑ k, I.indicator 1 (x k)`, Fubini's theorem and
   translation invariance of Lebesgue measure yield the unconditional reduction
   `∫ x, particleCount I x ∂ν ≤ exp(β / 4) * N * volume.real I * ∫ x, particleCount J x ∂ν`
   (with `J = [a - 1/N, b + 1/N]` and `ν = gbeMeasure N β`) for any measurable `I ⊆ [a, b]`,
   together with the Markov hitting bound
   `(gbeMeasure N β).real {x | ∃ k, x k ∈ I} ≤ ∫ x, particleCount I x ∂(gbeMeasure N β)` valid for
   every `β > 0`.
4. **Low-dimensional non-vacuity witnesses**: for `N = 1`, `gbeMeasure 1 β` coincides with the
   centered Gaussian law `gaussianReal 0 ⟨2 / β, _⟩`; for `N = 2`, `gbeDensity 2 β` is strictly
   positive off the diagonal and vanishes on the diagonal.

## Main declarations

* `ProbabilityTheory.gbeHamiltonian`: the GβE log-gas Hamiltonian
  `(N β / 4) ∑_k x_k² - β ∑_{i < j} log |x_i - x_j|`.
* `ProbabilityTheory.gbeWeight`, `ProbabilityTheory.gbePartition`, `ProbabilityTheory.gbeDensity`,
  `ProbabilityTheory.gbeMeasure`: unnormalized weight, partition function, normalized density, and
  canonical GβE probability measure on `Fin N → ℝ`.
* `ProbabilityTheory.integrable_gbeWeight`, `ProbabilityTheory.gbePartition_pos`,
  `ProbabilityTheory.isProbabilityMeasure_gbeMeasure`: integrability, partition positivity, and
  probability-measure instance for `0 < N` and `0 < β`.
* `ProbabilityTheory.gbeDensity_sub_const`, `ProbabilityTheory.gbeDensity_le_mul_integral_shift`:
  exact uniform shift identity and translation-invariance inequality with explicit constant
  `Real.exp (β / 4)`.
* `ProbabilityTheory.particleCount`: particle-counting observable `∑ k, I.indicator 1 (x k)`.
* `ProbabilityTheory.integral_particleCount_gbeMeasure_le_of_subset_Icc`: unconditional
  submicroscopic Wegner expectation reduction from microscopic intervals.
* `ProbabilityTheory.measureReal_exists_mem_gbeMeasure_le`: Markov hitting-probability bound
  for all `β > 0`.
* `ProbabilityTheory.gbeMeasure_one_map_eval_zero`, `ProbabilityTheory.gbeDensity_two_witness`:
  concrete `N = 1` Gaussian identification and `N = 2` positive/zero density witness.

## References

* Albert Zhang, *Almost-optimal bulk regularity conditions in the CLT for G$β$E*,
  arXiv:2610.24211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real

namespace ProbabilityTheory

/-! ### 1. Gaussian β-Ensemble Weight, Partition Function, and Measure -/

section GbeDefinition

/-- The GβE log-gas Hamiltonian `(N β / 4) ∑_k x_k² - β ∑_{i < j} log |x_i - x_j|`. -/
def gbeHamiltonian (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2 -
    β * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|

/-- Definitional unfolding of `ProbabilityTheory.gbeHamiltonian`. -/
theorem gbeHamiltonian_def (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    gbeHamiltonian N β x =
      ((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2 -
        β * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := rfl

/-- The `0`-particle GβE Hamiltonian vanishes. -/
@[simp]
theorem gbeHamiltonian_zero (β : ℝ) (x : Fin 0 → ℝ) : gbeHamiltonian 0 β x = 0 := by
  simp [gbeHamiltonian_def]

/-- Unnormalized GβE weight `exp(-(Nβ/4) ∑_k x_k²) ∏_{i < j} |x_i - x_j|^β` on `Fin N → ℝ`. -/
def gbeWeight (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2)) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β

/-- Definitional unfolding of `ProbabilityTheory.gbeWeight`. -/
theorem gbeWeight_def (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    gbeWeight N β x =
      Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := rfl

/-- The `0`-particle GβE weight is identically `1`. -/
@[simp]
theorem gbeWeight_zero (β : ℝ) (x : Fin 0 → ℝ) : gbeWeight 0 β x = 1 := by
  simp [gbeWeight_def]

/-- The GβE weight is everywhere nonnegative. -/
theorem gbeWeight_nonneg (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : 0 ≤ gbeWeight N β x := by
  rw [gbeWeight_def]
  exact mul_nonneg (Real.exp_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Off the diagonal (`Function.Injective x`), `gbeWeight N β x = exp (-gbeHamiltonian N β x)`. -/
theorem gbeWeight_eq_exp_neg_gbeHamiltonian {N : ℕ} {β : ℝ} {x : Fin N → ℝ}
    (hx : Function.Injective x) :
    gbeWeight N β x = Real.exp (-gbeHamiltonian N β x) := by
  rw [gbeWeight_def, gbeHamiltonian_def, neg_sub, sub_eq_add_neg, add_comm, Real.exp_add]
  simp only [Finset.mul_sum, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hpos : 0 < |x i - x j| := abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij))
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- For `β > 0`, `gbeWeight N β` is continuous on `Fin N → ℝ`. -/
@[fun_prop]
theorem continuous_gbeWeight (N : ℕ) {β : ℝ} (hβ : 0 < β) : Continuous (gbeWeight N β) := by
  have heq : gbeWeight N β = fun x ↦
      Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, (x k) ^ 2)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := funext (gbeWeight_def N β)
  rw [heq]
  refine Continuous.mul ?_ ?_
  · refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
    exact continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).pow 2
  · refine continuous_finsetProd Finset.univ fun i _ ↦
      continuous_finsetProd (Finset.Ioi i) fun j _ ↦ ?_
    exact ((continuous_apply i).sub (continuous_apply j)).abs.rpow_const fun _ ↦ Or.inr hβ.le

/-- On injective configurations, `gbeWeight N β x` is strictly positive. -/
theorem gbeWeight_pos_of_injective {N : ℕ} {β : ℝ} {x : Fin N → ℝ} (hx : Function.Injective x) :
    0 < gbeWeight N β x := by
  rw [gbeWeight_eq_exp_neg_gbeHamiltonian hx]
  exact Real.exp_pos _

/-- When `β > 0` and two coordinates coincide, `gbeWeight N β x = 0`. -/
theorem gbeWeight_eq_zero_of_eq {N : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin N → ℝ}
    {i j : Fin N} (hij : i < j) (hxy : x i = x j) :
    gbeWeight N β x = 0 := by
  rw [gbeWeight_def]
  have hprod : ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, |x a - x b| ^ β = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) ?_
    simp [hxy, Real.zero_rpow hβ.ne']
  rw [hprod, mul_zero]

private lemma rpow_abs_sub_le_exp_sq {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (u v : ℝ) :
    |u - v| ^ β ≤ (2 * Real.sqrt (β / (2 * c))) ^ β * Real.exp (c * (u ^ 2 + v ^ 2)) := by
  have hsq : |u - v| ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    rw [sq_abs]; nlinarith [sq_nonneg (u + v)]
  have h1 : ∀ c' : ℝ, 0 < c' → ∀ t : ℝ, 0 ≤ t →
      t ^ β ≤ (Real.sqrt (β / c')) ^ β * Real.exp (c' * t ^ 2 / 2) := by
    intro c' hc' t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [Real.zero_rpow hβ.ne']; positivity
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hlog : Real.log (c' * t ^ 2 / β) ≤ c' * t ^ 2 / β - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul : Real.log (c' * t ^ 2 / β) * (β / 2) ≤ c' * t ^ 2 / 2 := by
      have : (β / 2) * (c' * t ^ 2 / β - 1) = c' * t ^ 2 / 2 - β / 2 := by
        field_simp [hβ.ne']
      nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ β / 2)]
    have hexp := Real.exp_le_exp.mpr hmul
    rw [← Real.rpow_def_of_pos (by positivity : 0 < c' * t ^ 2 / β)] at hexp
    have hlhs : (c' * t ^ 2 / β) ^ (β / 2) = t ^ β / (Real.sqrt (β / c')) ^ β := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * β = β / 2 by ring,
        show c' * t ^ 2 / β = t ^ 2 / (β / c') by field_simp [hc'.ne', hβ.ne'],
        Real.div_rpow (sq_nonneg t) (by positivity),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht, Nat.cast_ofNat,
        show (2 : ℝ) * (β / 2) = β by ring]
    rw [hlhs, div_le_iff₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _)] at hexp
    linarith [mul_comm (Real.exp (c' * t ^ 2 / 2)) ((Real.sqrt (β / c')) ^ β)]
  have hhalf : (c / 2) * |u - v| ^ 2 / 2 ≤ c * (u ^ 2 + v ^ 2) := by
    nlinarith [hsq, sq_nonneg u, sq_nonneg v]
  have h4 := h1 (c / 2) (by positivity) |u - v| (abs_nonneg _)
  have h5 : Real.exp ((c / 2) * |u - v| ^ 2 / 2) ≤ Real.exp (c * (u ^ 2 + v ^ 2)) :=
    Real.exp_le_exp.mpr hhalf
  have h6 : Real.sqrt (β / (c / 2)) ≤ 2 * Real.sqrt (β / (2 * c)) := by
    have hEq : β / (c / 2) = 4 * (β / (2 * c)) := by field_simp [hc.ne']; ring
    rw [hEq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h7 : (Real.sqrt (β / (c / 2))) ^ β ≤ (2 * Real.sqrt (β / (2 * c))) ^ β :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) h6 hβ.le
  calc |u - v| ^ β
      ≤ (Real.sqrt (β / (c / 2))) ^ β * Real.exp ((c / 2) * |u - v| ^ 2 / 2) := h4
    _ ≤ (2 * Real.sqrt (β / (2 * c))) ^ β * Real.exp (c * (u ^ 2 + v ^ 2)) :=
        mul_le_mul h7 h5 (Real.exp_nonneg _) (by positivity)

/-- For `N ≥ 1` and `β > 0`, `gbeWeight N β` is Lebesgue-integrable on `Fin N → ℝ`. -/
theorem integrable_gbeWeight {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    Integrable (gbeWeight N β) (volume : Measure (Fin N → ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set c : ℝ := β / 8
  have hc : 0 < c := by positivity
  set M : ℝ := (2 * Real.sqrt (β / (2 * c))) ^ β
  have hM : 0 ≤ M := by positivity
  have hpair_sum : ∀ x : Fin N → ℝ,
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2) ≤ (N : ℝ) * ∑ k : Fin N, x k ^ 2 := by
    intro x
    have h1 : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2) / 2 := by
      have hsym : ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2) =
          2 * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2) +
            ∑ i : Fin N, (x i ^ 2 + x i ^ 2) := by
        have hsplit : ∀ i : Fin N,
            ∑ j : Fin N, (x i ^ 2 + x j ^ 2) =
              (∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) +
              (∑ j ∈ Finset.Iio i, (x i ^ 2 + x j ^ 2)) +
              (x i ^ 2 + x i ^ 2) := fun i ↦ by
          have hdisj1 : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
            Finset.disjoint_left.mpr fun j hj1 hj2 ↦
              lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
          have hdisj2 : Disjoint (Finset.Ioi i ∪ Finset.Iio i) {i} :=
            Finset.disjoint_singleton_right.mpr (by simp)
          have hunion : (Finset.Ioi i ∪ Finset.Iio i) ∪ {i} = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio,
              Finset.mem_singleton, Finset.mem_univ, iff_true]
            rcases lt_trichotomy i j with h | rfl | h <;> tauto
          rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        have hsum_split : ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2) =
            (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) +
            (∑ i : Fin N, ∑ j ∈ Finset.Iio i, (x i ^ 2 + x j ^ 2)) +
            (∑ i : Fin N, (x i ^ 2 + x i ^ 2)) := by
          trans ∑ i : Fin N, ((∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) +
              (∑ j ∈ Finset.Iio i, (x i ^ 2 + x j ^ 2)) + (x i ^ 2 + x i ^ 2))
          · exact Finset.sum_congr rfl fun i _ ↦ hsplit i
          · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hswap : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, (x i ^ 2 + x j ^ 2) =
            ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2) := by
          trans ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
              (x p.1 ^ 2 + x p.2 ^ 2)
          · rw [Finset.sum_sigma']
            refine Finset.sum_nbij (fun s ↦ (s.1, s.2))
              (fun s hs ↦ by
                simp [Finset.mem_filter, Finset.mem_Iio.mp (Finset.mem_sigma.mp hs).2])
              (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
              (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simp [(Finset.mem_filter.mp hp).2], rfl⟩)
              (fun _ _ ↦ rfl)
          · trans ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
                (x p.1 ^ 2 + x p.2 ^ 2)
            · refine Finset.sum_nbij Prod.swap
                (fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2])
                (fun _ _ _ _ h ↦ Prod.swap_injective h)
                (fun p hp ↦ ⟨p.swap, by simp [(Finset.mem_filter.mp hp).2], by simp⟩)
                (fun p _ ↦ by simp [add_comm])
            · symm
              rw [Finset.sum_sigma']
              refine Finset.sum_nbij (fun s ↦ (s.1, s.2))
                (fun s hs ↦ by
                  simp [Finset.mem_filter, Finset.mem_Ioi.mp (Finset.mem_sigma.mp hs).2])
                (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
                (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simp [(Finset.mem_filter.mp hp).2], rfl⟩)
                (fun _ _ ↦ rfl)
        rw [hsum_split, hswap]; ring
      have hdiag : 0 ≤ ∑ i : Fin N, (x i ^ 2 + x i ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      have hdiv : ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2) / 2 =
          (∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2)) / 2 := by
        simp_rw [← Finset.sum_div]
      rw [hdiv, hsym]
      linarith
    have h2 : ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2) / 2 =
        (N : ℝ) * ∑ k : Fin N, x k ^ 2 := by
      simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    linarith
  have hdom_pointwise : ∀ x : Fin N → ℝ,
      ‖gbeWeight N β x‖ ≤
        (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
          ∏ k : Fin N, Real.exp (-(((N : ℝ) * β / 8) * x k ^ 2)) := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (gbeWeight_nonneg N β x), gbeWeight_def]
    have hvand : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β ≤
        (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
          Real.exp (c * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) := by
      calc ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β
          ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (M * Real.exp (c * (x i ^ 2 + x j ^ 2))) := by
            gcongr with i _ j _
            exact rpow_abs_sub_le_exp_sq hc hβ (x i) (x j)
        _ = (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
              ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.exp (c * (x i ^ 2 + x j ^ 2)) := by
            simp_rw [Finset.prod_mul_distrib]
        _ = (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
              Real.exp (c * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) := by
            congr 1; simp_rw [Finset.mul_sum, Real.exp_sum]
    have hexp_le : Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, x k ^ 2)) *
        Real.exp (c * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2)) ≤
        ∏ k : Fin N, Real.exp (-(((N : ℝ) * β / 8) * x k ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hps := hpair_sum x
      have hsum_neg : ∑ k : Fin N, -(((N : ℝ) * β / 8) * x k ^ 2) =
          -(((N : ℝ) * β / 8) * ∑ k : Fin N, x k ^ 2) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsum_neg]
      dsimp only [c]
      nlinarith
    calc Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, x k ^ 2)) *
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β
        ≤ Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, x k ^ 2)) *
            ((∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
              Real.exp (c * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2))) :=
          mul_le_mul_of_nonneg_left hvand (Real.exp_nonneg _)
      _ = (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
            (Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, x k ^ 2)) *
              Real.exp (c * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (x i ^ 2 + x j ^ 2))) := by ring
      _ ≤ (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, M) *
            ∏ k : Fin N, Real.exp (-(((N : ℝ) * β / 8) * x k ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hM)
  have hgauss_int : Integrable
      (fun x : Fin N → ℝ ↦ ∏ k : Fin N, Real.exp (-(((N : ℝ) * β / 8) * x k ^ 2)))
      (volume : Measure (Fin N → ℝ)) := by
    have hvol : (volume : Measure (Fin N → ℝ)) =
        Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ)) := rfl
    rw [hvol]
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-(((N : ℝ) * β / 8) * t ^ 2))) volume := by
      have h := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < (N : ℝ) * β / 8)
      convert h using 1; ext t; congr 1; ring
    exact Integrable.fintype_prod fun _ : Fin N ↦ h1d
  exact (hgauss_int.const_mul _).mono' (continuous_gbeWeight N hβ).aestronglyMeasurable
    (.of_forall hdom_pointwise)

/-- The GβE partition function `Z_{N,β} = ∫ x, gbeWeight N β x dx`. -/
def gbePartition (N : ℕ) (β : ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, gbeWeight N β x

/-- Definitional unfolding of `ProbabilityTheory.gbePartition`. -/
theorem gbePartition_def (N : ℕ) (β : ℝ) :
    gbePartition N β = ∫ x : Fin N → ℝ, gbeWeight N β x := rfl

/-- The `0`-particle GβE partition function equals `1`. -/
@[simp]
theorem gbePartition_zero (β : ℝ) : gbePartition 0 β = 1 := by
  rw [gbePartition_def]
  simp only [gbeWeight_zero, integral_const, smul_eq_mul, mul_one]
  change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)).real Set.univ = 1
  simp [Measure.real]

/-- For `N ≥ 1` and `β > 0`, the GβE partition function is strictly positive. -/
theorem gbePartition_pos {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    0 < gbePartition N β := by
  rw [gbePartition_def]
  let x₀ : Fin N → ℝ := fun k ↦ (k : ℝ)
  have hinj : Function.Injective x₀ := fun i j hij ↦
    Fin.ext (Nat.cast_injective (R := ℝ) hij)
  have hpos := gbeWeight_pos_of_injective (β := β) hinj
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x₀) (continuous_gbeWeight N hβ)
    (integrable_gbeWeight hN hβ) (gbeWeight_nonneg N β) hpos.ne'

/-- Normalized GβE probability density `ρ_{N,β}(x) = Z_{N,β}⁻¹ · gbeWeight N β x`. -/
def gbeDensity (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (gbePartition N β)⁻¹ * gbeWeight N β x

/-- Definitional unfolding of `ProbabilityTheory.gbeDensity`. -/
theorem gbeDensity_def (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    gbeDensity N β x = (gbePartition N β)⁻¹ * gbeWeight N β x := rfl

/-- The `0`-particle GβE density is identically `1`. -/
@[simp]
theorem gbeDensity_zero (β : ℝ) (x : Fin 0 → ℝ) : gbeDensity 0 β x = 1 := by
  simp [gbeDensity_def]

/-- The normalized GβE density is everywhere nonnegative for `N ≥ 1`, `β > 0`. -/
theorem gbeDensity_nonneg {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) (x : Fin N → ℝ) :
    0 ≤ gbeDensity N β x :=
  mul_nonneg (inv_nonneg.mpr (gbePartition_pos hN hβ).le) (gbeWeight_nonneg N β x)

/-- For `β > 0`, the normalized GβE density is continuous. -/
@[fun_prop]
theorem continuous_gbeDensity (N : ℕ) {β : ℝ} (hβ : 0 < β) : Continuous (gbeDensity N β) :=
  continuous_const.mul (continuous_gbeWeight N hβ)

/-- For `N ≥ 1` and `β > 0`, `gbeDensity N β` is integrable and integrates to `1`. -/
theorem integrable_gbeDensity {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    Integrable (gbeDensity N β) (volume : Measure (Fin N → ℝ)) :=
  (integrable_gbeWeight hN hβ).const_mul _

/-- The normalized GβE density integrates to `1` over `Fin N → ℝ`. -/
theorem integral_gbeDensity {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    ∫ x : Fin N → ℝ, gbeDensity N β x = 1 := by
  rw [show gbeDensity N β = fun x ↦ (gbePartition N β)⁻¹ * gbeWeight N β x from rfl,
    integral_const_mul, ← gbePartition_def, inv_mul_cancel₀ (gbePartition_pos hN hβ).ne']

/-- The canonical Gaussian β-ensemble probability measure `ν_{N,β}` on `Fin N → ℝ`. -/
def gbeMeasure (N : ℕ) (β : ℝ) : Measure (Fin N → ℝ) :=
  (volume : Measure (Fin N → ℝ)).withDensity fun x ↦ ENNReal.ofReal (gbeDensity N β x)

/-- Definitional unfolding of `ProbabilityTheory.gbeMeasure`. -/
theorem gbeMeasure_def (N : ℕ) (β : ℝ) :
    gbeMeasure N β =
      (volume : Measure (Fin N → ℝ)).withDensity fun x ↦ ENNReal.ofReal (gbeDensity N β x) := rfl

/-- The `0`-particle GβE measure equals the ambient volume measure on `Fin 0 → ℝ`. -/
@[simp]
theorem gbeMeasure_zero (β : ℝ) : gbeMeasure 0 β = (volume : Measure (Fin 0 → ℝ)) := by
  simp [gbeMeasure_def]

/-- For `N ≥ 1` and `β > 0`, `gbeMeasure N β` is a probability measure on `Fin N → ℝ`. -/
theorem isProbabilityMeasure_gbeMeasure {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    IsProbabilityMeasure (gbeMeasure N β) := by
  refine ⟨?_⟩
  rw [gbeMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint := integrable_gbeDensity hN hβ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (gbeDensity_nonneg hN hβ)),
    integral_gbeDensity hN hβ, ENNReal.ofReal_one]

/-- Expectation of a function under `gbeMeasure N β` equals its density-weighted Lebesgue
integral. -/
theorem integral_gbeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) (f : (Fin N → ℝ) → E) :
    ∫ x, f x ∂(gbeMeasure N β) = ∫ x, gbeDensity N β x • f x := by
  rw [gbeMeasure_def]
  exact integral_withDensity_eq_integral_toReal_smul
    ((continuous_gbeDensity N hβ).measurable.ennreal_ofReal)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f |>.trans
    (integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (gbeDensity_nonneg hN hβ x)]))

end GbeDefinition

/-! ### 2. Exact Translation Shift Identity and Translation-Invariance Bound -/

section TranslationInvariance

/-- **Exact uniform shift identity for the GβE density.**
Translating all particles by `-t` leaves the Vandermonde interaction invariant and multiplies
the density by `exp(t (Nβ/2) ∑ x_k - t² (N²β/4))`. -/
theorem gbeDensity_sub_const (N : ℕ) (β : ℝ) (x : Fin N → ℝ) (t : ℝ) :
    gbeDensity N β (fun k ↦ x k - t) =
      gbeDensity N β x *
        Real.exp (t * ((N : ℝ) * β / 2) * (∑ k : Fin N, x k) -
          t ^ 2 * ((N : ℝ) ^ 2 * β / 4)) := by
  simp only [gbeDensity_def, gbeWeight_def]
  have hvand : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |(x i - t) - (x j - t)| ^ β) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    ring_nf
  rw [hvand]
  have hsq : ∑ k : Fin N, (x k - t) ^ 2 =
      (∑ k : Fin N, x k ^ 2) - 2 * t * (∑ k : Fin N, x k) + (N : ℝ) * t ^ 2 := by
    have h1 : ∀ k : Fin N, (x k - t) ^ 2 = x k ^ 2 + (-2 * t * x k) + t ^ 2 := fun k ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsq]
  have hexp : Real.exp (-(((N : ℝ) * β / 4) *
      ((∑ k : Fin N, x k ^ 2) - 2 * t * (∑ k : Fin N, x k) + (N : ℝ) * t ^ 2))) =
      Real.exp (-(((N : ℝ) * β / 4) * ∑ k : Fin N, x k ^ 2)) *
        Real.exp (t * ((N : ℝ) * β / 2) * (∑ k : Fin N, x k) -
          t ^ 2 * ((N : ℝ) ^ 2 * β / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **GβE translation-invariance inequality.**
For every `N ≥ 1`, `β > 0`, and configuration `x : Fin N → ℝ`,
`gbeDensity N β x ≤ exp(β / 4) * N * ∫ t in [-1/N, 1/N], gbeDensity N β (fun k ↦ x k - t)`. -/
theorem gbeDensity_le_mul_integral_shift {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β)
    (x : Fin N → ℝ) :
    gbeDensity N β x ≤
      Real.exp (β / 4) * (N : ℝ) *
        ∫ t in Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹, gbeDensity N β (fun k ↦ x k - t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNpos
  have hcont_shift : Continuous (fun t : ℝ ↦ gbeDensity N β (fun k ↦ x k - t)) := by
    refine (continuous_gbeDensity N hβ).comp (continuous_pi fun k ↦ ?_)
    exact continuous_const.sub continuous_id
  have hint_full : IntegrableOn (fun t : ℝ ↦ gbeDensity N β (fun k ↦ x k - t))
      (Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹) volume := hcont_shift.continuousOn.integrableOn_Icc
  have hnn : ∀ t : ℝ, 0 ≤ gbeDensity N β (fun k ↦ x k - t) :=
    fun t ↦ gbeDensity_nonneg hN hβ _
  have hcomb : Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹ ≤
      ∫ t in Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹, gbeDensity N β (fun k ↦ x k - t) := by
    have hpt_of : ∀ t ∈ Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹,
        0 ≤ t * ((N : ℝ) * β / 2) * ∑ k : Fin N, x k →
        Real.exp (-(β / 4)) * gbeDensity N β x ≤ gbeDensity N β (fun k ↦ x k - t) := by
      intro t ht ht1
      rw [gbeDensity_sub_const, mul_comm (Real.exp (-(β / 4)))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (gbeDensity_nonneg hN hβ x)
      have htsq : t ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 := sq_le_sq' ht.1 ht.2
      have hmul : t ^ 2 * (N : ℝ) ^ 2 ≤ 1 := by
        calc t ^ 2 * (N : ℝ) ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right htsq (sq_nonneg _)
          _ = 1 := by field_simp [hNpos.ne']
      nlinarith [hmul, hβ]
    by_cases hsum : 0 ≤ ∑ k : Fin N, x k
    · have hsub : Icc (0 : ℝ) (N : ℝ)⁻¹ ⊆ Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹ :=
        Icc_subset_Icc (by linarith) le_rfl
      have hconst : ∫ _ in Icc (0 : ℝ) (N : ℝ)⁻¹, Real.exp (-(β / 4)) * gbeDensity N β x =
          Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hinv_pos.le, sub_zero,
          mul_comm]
      calc Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹
          = ∫ _ in Icc (0 : ℝ) (N : ℝ)⁻¹, Real.exp (-(β / 4)) * gbeDensity N β x := hconst.symm
        _ ≤ ∫ t in Icc (0 : ℝ) (N : ℝ)⁻¹, gbeDensity N β (fun k ↦ x k - t) :=
            setIntegral_mono_on (integrableOn_const (by simp))
              hcont_shift.continuousOn.integrableOn_Icc measurableSet_Icc
              fun t ht ↦ hpt_of t (hsub ht) (mul_nonneg (mul_nonneg ht.1 (by positivity)) hsum)
        _ ≤ ∫ t in Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹, gbeDensity N β (fun k ↦ x k - t) :=
            setIntegral_mono_set hint_full (.of_forall hnn) (Eventually.of_forall hsub)
    · push Not at hsum
      have hsub : Icc (-(N : ℝ)⁻¹) (0 : ℝ) ⊆ Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹ :=
        Icc_subset_Icc le_rfl hinv_pos.le
      have hconst : ∫ _ in Icc (-(N : ℝ)⁻¹) (0 : ℝ), Real.exp (-(β / 4)) * gbeDensity N β x =
          Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
          sub_neg_eq_add, zero_add, mul_comm]
      calc Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹
          = ∫ _ in Icc (-(N : ℝ)⁻¹) (0 : ℝ), Real.exp (-(β / 4)) * gbeDensity N β x := hconst.symm
        _ ≤ ∫ t in Icc (-(N : ℝ)⁻¹) (0 : ℝ), gbeDensity N β (fun k ↦ x k - t) :=
            setIntegral_mono_on (integrableOn_const (by simp))
              hcont_shift.continuousOn.integrableOn_Icc measurableSet_Icc
              fun t ht ↦ hpt_of t (hsub ht)
                (mul_nonneg_of_nonpos_of_nonpos
                  (mul_nonpos_of_nonpos_of_nonneg ht.2 (by positivity)) hsum.le)
        _ ≤ ∫ t in Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹, gbeDensity N β (fun k ↦ x k - t) :=
            setIntegral_mono_set hint_full (.of_forall hnn) (Eventually.of_forall hsub)
  have hmul := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (Real.exp_nonneg (β / 4)) hNpos.le)
  have hlhs : Real.exp (β / 4) * (N : ℝ) *
      (Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹) = gbeDensity N β x := by
    have he : Real.exp (β / 4) * Real.exp (-(β / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (β / 4) * (N : ℝ) *
          (Real.exp (-(β / 4)) * gbeDensity N β x * (N : ℝ)⁻¹)
        = (Real.exp (β / 4) * Real.exp (-(β / 4))) * ((N : ℝ) * (N : ℝ)⁻¹) *
            gbeDensity N β x := by ring
      _ = gbeDensity N β x := by rw [he, mul_inv_cancel₀ hNpos.ne', one_mul, one_mul]
  linarith

end TranslationInvariance

/-! ### 3. Particle Counting, Submicroscopic Wegner Reduction, and Markov Hitting Bound -/

section WegnerReduction

/-- Number of particles of configuration `x : Fin N → ℝ` lying in `I : Set ℝ`. -/
def particleCount {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, I.indicator (fun _ ↦ (1 : ℝ)) (x k)

/-- Definitional unfolding of `ProbabilityTheory.particleCount`. -/
theorem particleCount_def {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    particleCount I x = ∑ k : Fin N, I.indicator (fun _ ↦ (1 : ℝ)) (x k) := rfl

/-- No particles lie in the empty set. -/
@[simp]
theorem particleCount_empty {N : ℕ} (x : Fin N → ℝ) : particleCount (∅ : Set ℝ) x = 0 := by
  simp [particleCount_def]

/-- All `N` particles lie in `Set.univ`. -/
@[simp]
theorem particleCount_univ {N : ℕ} (x : Fin N → ℝ) :
    particleCount (Set.univ : Set ℝ) x = (N : ℝ) := by
  simp [particleCount_def]

/-- A `0`-particle configuration has particle count `0` in any set. -/
@[simp]
theorem particleCount_zero (I : Set ℝ) (x : Fin 0 → ℝ) : particleCount I x = 0 := by
  simp [particleCount_def]

/-- `particleCount I x` is everywhere nonnegative. -/
theorem particleCount_nonneg {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    0 ≤ particleCount I x :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `particleCount I x` is bounded above by `N`. -/
theorem particleCount_le_card {N : ℕ} (I : Set ℝ) (x : Fin N → ℝ) :
    particleCount I x ≤ (N : ℝ) := by
  rw [particleCount_def]
  calc ∑ k : Fin N, I.indicator (fun _ ↦ (1 : ℝ)) (x k)
      ≤ ∑ _k : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (x k)
    _ = (N : ℝ) := by simp

/-- Measurability of `particleCount I` for any measurable set `I : Set ℝ`. -/
theorem measurable_particleCount {N : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (particleCount (N := N) I) := by
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (measurable_const.indicator hI).comp (measurable_pi_apply k)

/-- Integrability of `particleCount I` under `gbeMeasure N β`. -/
theorem integrable_particleCount_gbeMeasure {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β)
    {I : Set ℝ} (hI : MeasurableSet I) :
    Integrable (particleCount (N := N) I) (gbeMeasure N β) := by
  have := isProbabilityMeasure_gbeMeasure hN hβ
  refine Integrable.of_bound (measurable_particleCount hI).aestronglyMeasurable (N : ℝ)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (particleCount_nonneg I x)]
  exact particleCount_le_card I x

/-- If some particle of `x` lies in `I`, then `1 ≤ particleCount I x`. -/
theorem one_le_particleCount_of_exists_mem {N : ℕ} {I : Set ℝ} {x : Fin N → ℝ}
    (h : ∃ k : Fin N, x k ∈ I) : 1 ≤ particleCount I x := by
  rcases h with ⟨k, hk⟩
  rw [particleCount_def]
  calc (1 : ℝ) = I.indicator (fun _ ↦ (1 : ℝ)) (x k) := by simp [hk]
    _ ≤ ∑ j : Fin N, I.indicator (fun _ ↦ (1 : ℝ)) (x j) :=
        Finset.single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.mem_univ k)

/-- **Markov hitting-probability bound (Wegner inequality for arbitrary `β > 0`).**
For any `N ≥ 1`, `β > 0`, and measurable `I : Set ℝ`,
`P_{N,β}(∃ k, x_k ∈ I) ≤ E_{N,β}[N(I)]`. -/
theorem measureReal_exists_mem_gbeMeasure_le {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (gbeMeasure N β).real {x : Fin N → ℝ | ∃ k : Fin N, x k ∈ I} ≤
      ∫ x, particleCount I x ∂(gbeMeasure N β) := by
  have := isProbabilityMeasure_gbeMeasure hN hβ
  set E : Set (Fin N → ℝ) := {x : Fin N → ℝ | ∃ k : Fin N, x k ∈ I}
  have hS : MeasurableSet E := by
    have heq : E = ⋃ k : Fin N, (fun x : Fin N → ℝ ↦ x k) ⁻¹' I := by
      ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ measurable_pi_apply k hI
  calc (gbeMeasure N β).real E
      = ∫ x, E.indicator (1 : (Fin N → ℝ) → ℝ) x ∂(gbeMeasure N β) := by
        rw [integral_indicator_one hS]
    _ ≤ ∫ x, particleCount I x ∂(gbeMeasure N β) := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hS)
          (integrable_particleCount_gbeMeasure hN hβ hI) fun x ↦ ?_
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          exact one_le_particleCount_of_exists_mem hx
        · rw [Set.indicator_of_notMem hx]
          exact particleCount_nonneg I x

/-- **Unconditional submicroscopic Wegner expectation reduction.**
For `N ≥ 1`, `β > 0`, and any measurable `I ⊆ [a, b]` (`a ≤ b`),
`E_{N,β}[N(I)] ≤ exp(β / 4) * N * volume.real I * E_{N,β}[N([a - 1/N, b + 1/N])]`. -/
theorem integral_particleCount_gbeMeasure_le_of_subset_Icc {N : ℕ} {β a b : ℝ}
    (hN : 0 < N) (hβ : 0 < β) {I : Set ℝ} (hI : MeasurableSet I) (hIsub : I ⊆ Icc a b) :
    ∫ x, particleCount I x ∂(gbeMeasure N β) ≤
      Real.exp (β / 4) * (N : ℝ) * volume.real I *
        ∫ x, particleCount (Icc (a - (N : ℝ)⁻¹) (b + (N : ℝ)⁻¹)) x ∂(gbeMeasure N β) := by
  have := isProbabilityMeasure_gbeMeasure hN hβ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hI_fin : volume I ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono hIsub)
  set J : Set ℝ := Icc (a - (N : ℝ)⁻¹) (b + (N : ℝ)⁻¹)
  set S : Set ℝ := Icc (-(N : ℝ)⁻¹) (N : ℝ)⁻¹
  have hS : MeasurableSet S := measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Icc
  -- Work with `ENNReal` `lintegral` so Tonelli / Fubini applies unconditionally.
  have hL_eq : ENNReal.ofReal (∫ x, particleCount I x ∂(gbeMeasure N β)) =
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) * ENNReal.ofReal (gbeDensity N β x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_particleCount_gbeMeasure hN hβ hI)
        (.of_forall (particleCount_nonneg I)),
      gbeMeasure_def, lintegral_withDensity_eq_lintegral_mul _
        ((continuous_gbeDensity N hβ).measurable.ennreal_ofReal)
        ((measurable_particleCount hI).ennreal_ofReal)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (gbeDensity N β x) * ENNReal.ofReal (particleCount I x) = _
    rw [mul_comm]
  have hR_eq : ENNReal.ofReal (∫ x, particleCount J x ∂(gbeMeasure N β)) =
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount J x) * ENNReal.ofReal (gbeDensity N β x) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_particleCount_gbeMeasure hN hβ hJ)
        (.of_forall (particleCount_nonneg J)),
      gbeMeasure_def, lintegral_withDensity_eq_lintegral_mul _
        ((continuous_gbeDensity N hβ).measurable.ennreal_ofReal)
        ((measurable_particleCount hJ).ennreal_ofReal)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (gbeDensity N β x) * ENNReal.ofReal (particleCount J x) = _
    rw [mul_comm]
  have hstep1 : ∀ x : Fin N → ℝ,
      ENNReal.ofReal (gbeDensity N β x) ≤
        ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
          ∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := by
    intro x
    have hineq := gbeDensity_le_mul_integral_shift hN hβ x
    have hcont_t : Continuous (fun t : ℝ ↦ gbeDensity N β (fun k ↦ x k - t)) :=
      (continuous_gbeDensity N hβ).comp (continuous_pi fun _ ↦ continuous_const.sub continuous_id)
    have hint_t : IntegrableOn (fun t : ℝ ↦ gbeDensity N β (fun k ↦ x k - t)) S volume :=
      hcont_t.continuousOn.integrableOn_Icc
    calc ENNReal.ofReal (gbeDensity N β x)
        ≤ ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ) *
            ∫ t in S, gbeDensity N β (fun k ↦ x k - t)) := ENNReal.ofReal_le_ofReal hineq
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ENNReal.ofReal (∫ t in S, gbeDensity N β (fun k ↦ x k - t)) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_t
            (.of_forall fun _ ↦ gbeDensity_nonneg hN hβ _)]
  have hmeas_shift_sub : Measurable (fun p : (Fin N → ℝ) × ℝ ↦
      ENNReal.ofReal (gbeDensity N β (fun k ↦ p.1 k - p.2))) := by
    refine ((continuous_gbeDensity N hβ).measurable.comp ?_).ennreal_ofReal
    exact measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).sub measurable_snd
  have hmeas_prod : Measurable (fun p : (Fin N → ℝ) × ℝ ↦
      ENNReal.ofReal (particleCount I p.1) *
        ENNReal.ofReal (gbeDensity N β (fun k ↦ p.1 k - p.2))) :=
    ((measurable_particleCount hI).comp measurable_fst).ennreal_ofReal.mul hmeas_shift_sub
  have htonelli1 :
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) *
          (∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t))) =
      ∫⁻ t in S, ∫⁻ x : Fin N → ℝ,
          ENNReal.ofReal (particleCount I x) *
            ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := by
    have hpull : ∀ x : Fin N → ℝ,
        ENNReal.ofReal (particleCount I x) *
            (∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t))) =
        ∫⁻ t in S, ENNReal.ofReal (particleCount I x) *
            ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := fun x ↦
      (lintegral_const_mul _ (((continuous_gbeDensity N hβ).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_const.sub measurable_id)).ennreal_ofReal)).symm
    simp_rw [hpull]
    exact lintegral_lintegral_swap (μ := (volume : Measure (Fin N → ℝ)))
      (ν := (volume : Measure ℝ).restrict S) hmeas_prod.aemeasurable
  have hshift_x : ∀ t : ℝ,
      ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) *
          ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) =
      ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) *
          ENNReal.ofReal (gbeDensity N β y) := by
    intro t
    have hmp : MeasurePreserving (fun y : Fin N → ℝ ↦ y + fun _ ↦ t)
        (volume : Measure (Fin N → ℝ)) (volume : Measure (Fin N → ℝ)) :=
      measurePreserving_add_right volume (fun _ : Fin N ↦ t)
    have h := hmp.lintegral_comp
      (f := fun x : Fin N → ℝ ↦ ENNReal.ofReal (particleCount I x) *
        ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)))
      (((measurable_particleCount hI).ennreal_ofReal).mul
        (((continuous_gbeDensity N hβ).measurable.comp
          (measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply k).sub measurable_const)).ennreal_ofReal))
    rw [← h]
    refine lintegral_congr fun y ↦ ?_
    have hsub : (fun k : Fin N ↦ (y + (fun _ : Fin N ↦ t)) k - t) = y := by
      ext k; simp
    have hadd : y + (fun _ : Fin N ↦ t) = fun k : Fin N ↦ y k + t := by
      ext k; rfl
    rw [hsub, hadd]
  have hmeas_prod2 : Measurable (Function.uncurry fun (t : ℝ) (y : Fin N → ℝ) ↦
      ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) *
        ENNReal.ofReal (gbeDensity N β y)) := by
    change Measurable (fun p : ℝ × (Fin N → ℝ) ↦
      ENNReal.ofReal (particleCount I (fun k ↦ p.2 k + p.1)) *
        ENNReal.ofReal (gbeDensity N β p.2))
    refine (((measurable_particleCount hI).comp
      (measurable_pi_iff.mpr fun k ↦
        ((measurable_pi_apply k).comp measurable_snd).add measurable_fst)).ennreal_ofReal).mul
      (((continuous_gbeDensity N hβ).measurable.comp measurable_snd).ennreal_ofReal)
  have htonelli2 :
      ∫⁻ t in S, ∫⁻ y : Fin N → ℝ,
          ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) *
            ENNReal.ofReal (gbeDensity N β y) =
      ∫⁻ y : Fin N → ℝ, (∫⁻ t in S, ENNReal.ofReal (particleCount I (fun k ↦ y k + t))) *
          ENNReal.ofReal (gbeDensity N β y) := by
    rw [lintegral_lintegral_swap (μ := (volume : Measure ℝ).restrict S)
      (ν := (volume : Measure (Fin N → ℝ))) hmeas_prod2.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    exact lintegral_mul_const _ (((measurable_particleCount hI).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_const.add measurable_id)).ennreal_ofReal)
  have hinner_t : ∀ y : Fin N → ℝ,
      ∫⁻ t in S, ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) ≤
        volume I * ENNReal.ofReal (particleCount J y) := by
    intro y
    have hsum_ofReal : ∀ t : ℝ,
        ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) =
          ∑ k : Fin N, ENNReal.ofReal (I.indicator (fun _ ↦ (1 : ℝ)) (y k + t)) := fun t ↦ by
      rw [particleCount_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _]
    simp_rw [hsum_ofReal]
    rw [lintegral_finsetSum Finset.univ
      (f := fun k t ↦ ENNReal.ofReal (I.indicator (fun _ ↦ (1 : ℝ)) (y k + t)))
      fun k _ ↦ (((measurable_const.indicator hI).comp
        (measurable_const.add measurable_id)).ennreal_ofReal)]
    rw [particleCount_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hyk : y k ∈ J
    · simp only [Set.indicator_of_mem hyk, ENNReal.ofReal_one, mul_one]
      have hsub_ind : ∀ t : ℝ,
          ENNReal.ofReal (I.indicator (fun _ ↦ (1 : ℝ)) (y k + t)) =
            ((fun s : ℝ ↦ y k + s) ⁻¹' I).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by
        by_cases hmem : y k + t ∈ I <;> simp [hmem]
      simp_rw [hsub_ind]
      calc ∫⁻ t in S, ((fun s : ℝ ↦ y k + s) ⁻¹' I).indicator (fun _ ↦ (1 : ℝ≥0∞)) t
          ≤ ∫⁻ t : ℝ, ((fun s : ℝ ↦ y k + s) ⁻¹' I).indicator (fun _ ↦ (1 : ℝ≥0∞)) t :=
            setLIntegral_le_lintegral S _
        _ = volume ((fun s : ℝ ↦ y k + s) ⁻¹' I) := by
            have hpre : MeasurableSet ((fun s : ℝ ↦ y k + s) ⁻¹' I) :=
              (measurable_const.add measurable_id) hI
            rw [lintegral_indicator hpre, setLIntegral_one]
        _ = volume I := by
            have hmp := measurePreserving_add_left (volume : Measure ℝ) (y k)
            exact hmp.measure_preimage hI.nullMeasurableSet
    · simp only [Set.indicator_of_notMem hyk, ENNReal.ofReal_zero, mul_zero]
      have hzero : ∀ t ∈ S, ENNReal.ofReal (I.indicator (fun _ ↦ (1 : ℝ)) (y k + t)) = 0 := by
        intro t ht
        have hnot : y k + t ∉ I := by
          intro hmem
          have hab := hIsub hmem
          apply hyk
          exact ⟨by linarith [hab.1, ht.2], by linarith [hab.2, ht.1]⟩
        simp [hnot]
      have hle0 : ∫⁻ t in S, ENNReal.ofReal (I.indicator (fun _ ↦ (1 : ℝ)) (y k + t)) = 0 :=
        (setLIntegral_congr_fun hS hzero).trans (by simp)
      exact hle0.le
  have hmain_enn :
      ENNReal.ofReal (∫ x, particleCount I x ∂(gbeMeasure N β)) ≤
        ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ) * volume.real I *
          ∫ x, particleCount J x ∂(gbeMeasure N β)) := by
    rw [hL_eq]
    calc ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) * ENNReal.ofReal (gbeDensity N β x)
        ≤ ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) *
            (ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
              ∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t))) :=
          lintegral_mono fun x ↦ by gcongr; exact hstep1 x
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) *
              ∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := by
          have hmeas_inner : Measurable (fun x : Fin N → ℝ ↦
              ENNReal.ofReal (particleCount I x) *
                ∫⁻ t in S, ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t))) :=
            ((measurable_particleCount hI).ennreal_ofReal).mul
              (Measurable.lintegral_prod_right' hmeas_shift_sub)
          rw [← lintegral_const_mul _ hmeas_inner]
          refine lintegral_congr fun x ↦ by ring
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ t in S, ∫⁻ x : Fin N → ℝ, ENNReal.ofReal (particleCount I x) *
              ENNReal.ofReal (gbeDensity N β (fun k ↦ x k - t)) := by rw [htonelli1]
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ t in S, ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (particleCount I (fun k ↦ y k + t)) *
              ENNReal.ofReal (gbeDensity N β y) := by
          congr 1; exact lintegral_congr fun t ↦ hshift_x t
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ y : Fin N → ℝ, (∫⁻ t in S, ENNReal.ofReal (particleCount I (fun k ↦ y k + t))) *
              ENNReal.ofReal (gbeDensity N β y) := by rw [htonelli2]
      _ ≤ ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) *
            ∫⁻ y : Fin N → ℝ, (volume I * ENNReal.ofReal (particleCount J y)) *
              ENNReal.ofReal (gbeDensity N β y) := by
          gcongr with y
          exact hinner_t y
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ)) * volume I *
            ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (particleCount J y) *
              ENNReal.ofReal (gbeDensity N β y) := by
          rw [mul_assoc]; congr 1
          have hmeas_J : Measurable (fun y : Fin N → ℝ ↦
              ENNReal.ofReal (particleCount J y) * ENNReal.ofReal (gbeDensity N β y)) :=
            ((measurable_particleCount hJ).ennreal_ofReal).mul
              ((continuous_gbeDensity N hβ).measurable.ennreal_ofReal)
          rw [← lintegral_const_mul _ hmeas_J]
          refine lintegral_congr fun y ↦ by ring
      _ = ENNReal.ofReal (Real.exp (β / 4) * (N : ℝ) * volume.real I *
            ∫ x, particleCount J x ∂(gbeMeasure N β)) := by
          rw [← hR_eq, ← ENNReal.ofReal_toReal hI_fin,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          rfl
  have hrhs_nn : 0 ≤ Real.exp (β / 4) * (N : ℝ) * volume.real I *
      ∫ x, particleCount J x ∂(gbeMeasure N β) :=
    mul_nonneg (by positivity) (integral_nonneg (particleCount_nonneg J))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmain_enn

end WegnerReduction

/-! ### 4. Low-Dimensional Non-Vacuity Witnesses (`N = 1` and `N = 2`) -/

section Witnesses

/-- For `N = 1` and `β > 0`, the single-particle GβE coordinate has the centered Gaussian law
`N(0, 2 / β)`. -/
theorem gbeMeasure_one_map_eval_zero {β : ℝ} (hβ : 0 < β) :
    (gbeMeasure 1 β).map (fun x : Fin 1 → ℝ ↦ x 0) =
      gaussianReal 0 ⟨2 / β, by positivity⟩ := by
  have hv_ne : (⟨2 / β, by positivity⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : (2 / β : ℝ) = 0 := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
    have hpos : (0 : ℝ) < 2 / β := by positivity
    linarith
  have heq_weight : ∀ x : Fin 1 → ℝ, gbeWeight 1 β x = Real.exp (-(β / 4) * (x 0) ^ 2) := by
    intro x
    rw [gbeWeight_def, Fin.sum_univ_one]
    have hprod : ∏ i : Fin 1, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
      exfalso
      have := Finset.mem_Ioi.mp hj
      omega
    rw [hprod, mul_one]; congr 1; ring
  have hpart : gbePartition 1 β = Real.sqrt (4 * π / β) := by
    rw [gbePartition_def]
    have heq_f : gbeWeight 1 β = fun x : Fin 1 → ℝ ↦ Real.exp (-(β / 4) * (x 0) ^ 2) :=
      funext heq_weight
    rw [heq_f]
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hint := hmp.integral_comp' (g := fun t : ℝ ↦ Real.exp (-(β / 4) * t ^ 2))
    have hsimp : ∫ x : Fin 1 → ℝ, Real.exp (-(β / 4) * (x 0) ^ 2) =
        ∫ t : ℝ, Real.exp (-(β / 4) * t ^ 2) := hint
    rw [hsimp, integral_gaussian (β / 4)]
    congr 1; field_simp [hβ.ne']
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, gbeMeasure_def,
    withDensity_apply _ (measurable_pi_apply 0 hs),
    gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ hs]
  have hmp : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
  have hdens : ∀ x : Fin 1 → ℝ,
      ENNReal.ofReal (gbeDensity 1 β x) =
        gaussianPDF 0 (NNReal.mk (2 / β) (by positivity)) (x 0) := by
    intro x
    rw [gbeDensity_def, heq_weight, hpart, gaussianPDF_def, gaussianPDFReal_def]
    simp only [NNReal.coe_mk, sub_zero]
    congr 1
    have h1 : 2 * π * (2 / β) = 4 * π / β := by ring
    have h2 : -(x 0) ^ 2 / (2 * (2 / β)) = -(β / 4) * (x 0) ^ 2 := by
      field_simp [hβ.ne']; ring
    rw [h1, h2]
  simp_rw [hdens]
  exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (gaussianPDF 0 (NNReal.mk (2 / β) (by positivity))) s

/-- Concrete `N = 2` non-vacuity and diagonal-vanishing witness for `gbeDensity 2 β` (`β > 0`). -/
theorem gbeDensity_two_witness {β : ℝ} (hβ : 0 < β) :
    0 < gbeDensity 2 β (fun i : Fin 2 ↦ (i : ℝ)) ∧
      gbeDensity 2 β (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
  constructor
  · rw [gbeDensity_def]
    refine mul_pos (inv_pos.mpr (gbePartition_pos (by norm_num) hβ)) ?_
    refine gbeWeight_pos_of_injective fun i j h ↦ ?_
    exact Fin.ext (Nat.cast_injective (R := ℝ) h)
  · rw [gbeDensity_def, gbeWeight_eq_zero_of_eq hβ (show (0 : Fin 2) < 1 by decide) rfl, mul_zero]

end Witnesses

end ProbabilityTheory
