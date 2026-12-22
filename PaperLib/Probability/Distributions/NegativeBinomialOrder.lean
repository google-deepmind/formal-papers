/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Probability.Distributions.ConjugateDisintegration

import TauCeti.Probability.Distributions.NegativeBinomial.Cdf
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Stochastic Ordering, Product Decomposition, and Posterior Predictive Laws for Negative Binomials

This module establishes the order-theoretic, product-decomposition, integrability, asymptotic, and
Bayesian posterior predictive properties of the negative-binomial family
`TauCeti.Probability.negativeBinomialMeasure r p` on `ℕ`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Shape-parameter stochastic dominance and product coupling**: for fixed `p ∈ (0, 1]` and
   `0 ≤ r₁ ≤ r₂`, the explicit additive coupling `(z.1, z.1 + z.2)` on
   `NB(r₁, p).prod NB(r₂ - r₁, p)` yields `IsStochasticallyDominated (NB(r₁, p)) (NB(r₂, p))`,
   monotonicity of strict integer upper-tail probabilities `NB(r, p).real {z | a < (z : ℤ)}`,
   coordinatewise stochastic dominance on `ℕ × ℕ` for bivariate products `NB(r, p).prod NB(s, p)`,
   and expectation monotonicity/antitonicity for integrable monotone/antitone observables.
2. **Coordinate-vs-complement sum decomposition**: for an i.i.d. vector of `N` variables drawn
   from `NB(r, p)` and any coordinate `i : Fin N`, the pair `(z i, ∑ j ∈ Finset.univ.erase i, z j)`
   has exact law `NB(r, p).prod NB((N - 1) * r, p)` (including `N = 1`, where the empty complement
   sum is `δ_0 = NB(0, p)`), reducing `N`-coordinate expectations to bivariate product integrals.
3. **Linear-growth integrability and large-shape lower-tail vanishing**: functions of linear growth
   on `ℕ` or `ℕ × ℕ` are integrable against `NB(r, p)` and `NB(r, p).prod NB(s, p)`, and for
   `0 < p < 1` and any `m : ℕ`, `NB(r, p).real (Set.Iio m) → 0` as `r → ∞`.
4. **Multi-observation gamma–Poisson posterior predictive update and witnesses**: mixing
   `clampedPoissonKernel` against `gammaMeasure (α₀ + k) (β₀ + m)` produces
   `NB(α₀ + k, (β₀ + m) / (β₀ + m + 1))`, matching `gammaPoissonSeqUpdate (α₀, β₀) L` for any
   observation list `L` of length `m` and sum `k`, alongside strict tail-increase and boundary
   sharpness witnesses.

## Main results

* `ProbabilityTheory.isStochasticallyDominated_negativeBinomialMeasure`,
  `ProbabilityTheory.measureReal_Ioi_intCast_negativeBinomialMeasure_mono`,
  `ProbabilityTheory.isStochasticallyDominated_prod_negativeBinomialMeasure`,
  `ProbabilityTheory.integral_prod_negativeBinomialMeasure_mono`,
  `ProbabilityTheory.integral_prod_negativeBinomialMeasure_anti`: shape-parameter stochastic
  dominance on `ℕ` and `ℕ × ℕ`, tail monotonicity, and bivariate expectation inequalities.
* `ProbabilityTheory.map_coord_and_sum_erase_pi_negativeBinomialMeasure`,
  `ProbabilityTheory.integral_pi_negativeBinomialMeasure_eq_prod`: independent coordinate and
  complement-sum product law and expectation reduction for i.i.d. negative-binomial vectors.
* `ProbabilityTheory.integrable_of_abs_le_linear_negativeBinomialMeasure`,
  `ProbabilityTheory.integrable_prod_of_abs_le_linear_negativeBinomialMeasure`,
  `ProbabilityTheory.tendsto_measureReal_Iio_negativeBinomialMeasure_atTop`: univariate and
  bivariate linear-growth integrability and large-shape lower-tail vanishing.
* `ProbabilityTheory.bind_gammaMeasure_clampedPoissonKernel_shift`,
  `ProbabilityTheory.gammaPoissonSeqUpdate_replicate_sum`: shifted gamma–Poisson posterior
  predictive negative-binomial law and batch sequential update identity.
* `ProbabilityTheory.exists_strict_negativeBinomial_tail_increase`,
  `ProbabilityTheory.exists_not_tendsto_Iio_negativeBinomial_at_one`,
  `ProbabilityTheory.exists_not_isStochasticallyDominated_negativeBinomialMeasure`: concrete
  strict tail-increase and hypothesis-sharpness witnesses.

## References

* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 3, Ch. 5 & Ch. 8,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [C. Robert and G. Casella, *Monte Carlo Statistical Methods*][robertcasella2004] (2004), 2nd ed.,
  Springer Science+Business Media Inc., Appendix A & Ch. 3, ISBN 0-387-21239-6.
* N. L. Johnson, A. W. Kemp, and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley
  Series in Probability and Statistics, John Wiley & Sons, Inc., 2005, Ch. 5 & Ch. 6.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics, Springer,
  New York, 2007, Ch. 1.
* Collin Drent, Melvin Drent, Geert-Jan van Houtum, *Optimal data pooling for shared learning in
  maintenance operations*, arXiv:2308.12670 (2023) (source licensed under CC BY 4.0).

## Tags

negative binomial distribution, stochastic dominance, monotone coupling, product decomposition,
gamma-Poisson
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### Shape-Parameter Stochastic Dominance and Product Coupling -/

section StochasticOrder

private lemma isMonotoneCoupling_negativeBinomialMeasure {r₁ r₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsMonotoneCoupling
      (((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
          (TauCeti.Probability.negativeBinomialMeasure (r₂ - r₁) p)).map
        fun z : ℕ × ℕ ↦ (z.1, z.1 + z.2))
      (TauCeti.Probability.negativeBinomialMeasure r₁ p)
      (TauCeti.Probability.negativeBinomialMeasure r₂ p) := by
  let μ₁ := TauCeti.Probability.negativeBinomialMeasure r₁ p
  let δ := TauCeti.Probability.negativeBinomialMeasure (r₂ - r₁) p
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁ hp hp1
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (sub_nonneg.mpr hr₁₂) hp hp1
  refine isMonotoneCoupling_iff.2 ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.fst_prod
  · rw [Measure.snd, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    change (μ₁.prod δ).map (fun z : ℕ × ℕ ↦ z.1 + z.2) =
      TauCeti.Probability.negativeBinomialMeasure r₂ p
    rw [← Measure.conv,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        hr₁ (sub_nonneg.mpr hr₁₂),
      add_sub_cancel]
  · rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
    exact Filter.Eventually.of_forall fun z ↦ Nat.le_add_right z.1 z.2

/-- Increasing the shape parameter `r₁ ≤ r₂` at a fixed valid success probability `p ∈ (0, 1]`
yields first-order stochastic dominance `NB(r₁, p) ≼_st NB(r₂, p)` on `ℕ`, witnessed by the
explicit additive coupling `(z.1, z.1 + z.2)` on `NB(r₁, p).prod NB(r₂ - r₁, p)`. -/
theorem isStochasticallyDominated_negativeBinomialMeasure {r₁ r₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hp : 0 < p) (hp1 : p ≤ 1) :
    IsStochasticallyDominated
      (TauCeti.Probability.negativeBinomialMeasure r₁ p)
      (TauCeti.Probability.negativeBinomialMeasure r₂ p) :=
  (isMonotoneCoupling_negativeBinomialMeasure hr₁ hr₁₂ hp hp1).isStochasticallyDominated

/-- For any integer threshold `a : ℤ`, the strict upper-tail probability
`NB(r, p).real {z : ℕ | a < (z : ℤ)}` is non-decreasing in the shape parameter `r ≥ 0` for
fixed `p ∈ (0, 1]`. -/
theorem measureReal_Ioi_intCast_negativeBinomialMeasure_mono {r₁ r₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hp : 0 < p) (hp1 : p ≤ 1) (a : ℤ) :
    (TauCeti.Probability.negativeBinomialMeasure r₁ p).real {z : ℕ | a < (z : ℤ)} ≤
      (TauCeti.Probability.negativeBinomialMeasure r₂ p).real {z : ℕ | a < (z : ℤ)} := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (hr₁.trans hr₁₂) hp hp1
  have hupper : IsUpperSet {z : ℕ | a < (z : ℤ)} := fun _ _ hxy hx ↦
    lt_of_lt_of_le hx (Int.ofNat_le.mpr hxy)
  have hle :=
    (isStochasticallyDominated_negativeBinomialMeasure hr₁ hr₁₂ hp hp1).measure_upperSet_le
      MeasurableSet.of_discrete hupper
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

private lemma isStochasticallyDominated_prod_of_isMonotoneCoupling
    {μ₁ ν₁ μ₂ ν₂ : Measure ℕ} {π₁ π₂ : Measure (ℕ × ℕ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hπ₁ : IsMonotoneCoupling π₁ μ₁ ν₁) (hπ₂ : IsMonotoneCoupling π₂ μ₂ ν₂) :
    IsStochasticallyDominated (μ₁.prod μ₂) (ν₁.prod ν₂) := by
  let _ := hπ₁.isCoupling.isProbabilityMeasure
  let _ := hπ₂.isCoupling.isProbabilityMeasure
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun w ↦ ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hcoupl : IsMonotoneCoupling ((π₁.prod π₂).map φ) (μ₁.prod μ₂) (ν₁.prod ν₂) := by
    refine isMonotoneCoupling_iff.2 ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Measure.fst, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      change (π₁.prod π₂).map (Prod.map Prod.fst Prod.fst) = μ₁.prod μ₂
      rw [← Measure.map_prod_map π₁ π₂ Measurable.of_discrete Measurable.of_discrete,
        ← Measure.fst, ← Measure.fst, hπ₁.isCoupling.fst_eq, hπ₂.isCoupling.fst_eq]
    · rw [Measure.snd, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      change (π₁.prod π₂).map (Prod.map Prod.snd Prod.snd) = ν₁.prod ν₂
      rw [← Measure.map_prod_map π₁ π₂ Measurable.of_discrete Measurable.of_discrete,
        ← Measure.snd, ← Measure.snd, hπ₁.isCoupling.snd_eq, hπ₂.isCoupling.snd_eq]
    · rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
      have h1 : ∀ᵐ w ∂(π₁.prod π₂), w.1.1 ≤ w.1.2 :=
        (ae_map_iff measurable_fst.aemeasurable MeasurableSet.of_discrete).1
          ((Measure.fst_prod (μ := π₁) (ν := π₂)).symm ▸ hπ₁.ae_le)
      have h2 : ∀ᵐ w ∂(π₁.prod π₂), w.2.1 ≤ w.2.2 :=
        (ae_map_iff measurable_snd.aemeasurable MeasurableSet.of_discrete).1
          ((Measure.snd_prod (μ := π₁) (ν := π₂)).symm ▸ hπ₂.ae_le)
      filter_upwards [h1, h2] with w hw1 hw2
      exact ⟨hw1, hw2⟩
  exact hcoupl.isStochasticallyDominated

/-- Product negative-binomial laws on `ℕ × ℕ` (equipped with the coordinatewise product order)
are stochastically ordered when both shape parameters increase (`r₁ ≤ r₂` and `s₁ ≤ s₂`) at a
common valid success probability `p ∈ (0, 1]`. -/
theorem isStochasticallyDominated_prod_negativeBinomialMeasure {r₁ r₂ s₁ s₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hp : 0 < p) (hp1 : p ≤ 1) :
    IsStochasticallyDominated
      ((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₁ p))
      ((TauCeti.Probability.negativeBinomialMeasure r₂ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₂ p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁ hp hp1
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hs₁ hp hp1
  exact isStochasticallyDominated_prod_of_isMonotoneCoupling
    (isMonotoneCoupling_negativeBinomialMeasure hr₁ hr₁₂ hp hp1)
    (isMonotoneCoupling_negativeBinomialMeasure hs₁ hs₁₂ hp hp1)

/-- If `f : ℕ × ℕ → ℝ` is coordinatewise monotone and integrable against both product
negative-binomial laws, then its expectation is non-decreasing when `(r₁, s₁) ≤ (r₂, s₂)`. -/
theorem integral_prod_negativeBinomialMeasure_mono {r₁ r₂ s₁ s₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hp : 0 < p) (hp1 : p ≤ 1) {f : ℕ × ℕ → ℝ} (hf_mono : Monotone f)
    (hf_int₁ : Integrable f
      ((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₁ p)))
    (hf_int₂ : Integrable f
      ((TauCeti.Probability.negativeBinomialMeasure r₂ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₂ p))) :
    ∫ z, f z ∂((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₁ p)) ≤
      ∫ z, f z ∂((TauCeti.Probability.negativeBinomialMeasure r₂ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₂ p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁ hp hp1
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hs₁ hp hp1
  exact (isStochasticallyDominated_prod_negativeBinomialMeasure
    hr₁ hr₁₂ hs₁ hs₁₂ hp hp1).integral_le_of_monotone
    hf_mono Measurable.of_discrete hf_int₁ hf_int₂

/-- If `f : ℕ × ℕ → ℝ` is coordinatewise antitone and integrable against both product
negative-binomial laws, then its expectation is non-increasing when `(r₁, s₁) ≤ (r₂, s₂)`. -/
theorem integral_prod_negativeBinomialMeasure_anti {r₁ r₂ s₁ s₂ p : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hp : 0 < p) (hp1 : p ≤ 1) {f : ℕ × ℕ → ℝ} (hf_anti : Antitone f)
    (hf_int₁ : Integrable f
      ((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₁ p)))
    (hf_int₂ : Integrable f
      ((TauCeti.Probability.negativeBinomialMeasure r₂ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₂ p))) :
    ∫ z, f z ∂((TauCeti.Probability.negativeBinomialMeasure r₂ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₂ p)) ≤
      ∫ z, f z ∂((TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
        (TauCeti.Probability.negativeBinomialMeasure s₁ p)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁ hp hp1
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hs₁ hp hp1
  exact (isStochasticallyDominated_prod_negativeBinomialMeasure
    hr₁ hr₁₂ hs₁ hs₁₂ hp hp1).integral_le_of_antitone
    hf_anti Measurable.of_discrete hf_int₁ hf_int₂

end StochasticOrder

/-! ### Independent Coordinate-vs-Complement Sum Decomposition -/

section CoordinateComplement

private lemma hasLaw_sum_pi_negativeBinomialMeasure {N : ℕ} {r p : ℝ}
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset (Fin N)) :
    HasLaw (∑ j ∈ s, (fun z : Fin N → ℕ ↦ z j))
      (TauCeti.Probability.negativeBinomialMeasure ((s.card : ℝ) * r) p)
      (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.negativeBinomialMeasure r p) := by
  let ν := TauCeti.Probability.negativeBinomialMeasure r p
  let P := Measure.pi fun _ : Fin N ↦ ν
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  let _ : IsProbabilityMeasure P := inferInstance
  let coord : Fin N → (Fin N → ℕ) → ℕ := fun j z ↦ z j
  have hindep : iIndepFun coord P :=
    iIndepFun_pi (X := fun _ : Fin N ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hcoord : ∀ j : Fin N, HasLaw (coord j) ν P := fun j ↦
    (measurePreserving_eval (fun _ : Fin N ↦ ν) j).hasLaw
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [TauCeti.Probability.negativeBinomialMeasure_zero hp hp1]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert j s hj ih =>
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure ((s.card : ℝ) * r) p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (mul_nonneg (Nat.cast_nonneg _) hr) hp hp1
    have hadd := (hindep.indepFun_finsetSum_of_notMem₀
      (fun k ↦ (hcoord k).aemeasurable) hj).symm.hasLaw_add (hcoord j) ih
    rw [TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
      hr (mul_nonneg (Nat.cast_nonneg _) hr)] at hadd
    simpa only [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm r] using hadd

/-- For an i.i.d. vector of `N` negative-binomial variables `NB(r, p)`, the pair consisting of
coordinate `i` and the sum of the remaining `N - 1` coordinates has product law
`NB(r, p).prod NB((N - 1) * r, p)`, including `N = 1` where the empty complement sum is `δ_0`. -/
theorem map_coord_and_sum_erase_pi_negativeBinomialMeasure {N : ℕ} {r p : ℝ}
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) (i : Fin N) :
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.negativeBinomialMeasure r p).map
        (fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)) =
      (TauCeti.Probability.negativeBinomialMeasure r p).prod
        (TauCeti.Probability.negativeBinomialMeasure (((N - 1 : ℕ) : ℝ) * r) p) := by
  let ν := TauCeti.Probability.negativeBinomialMeasure r p
  let P := Measure.pi fun _ : Fin N ↦ ν
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  let _ : IsProbabilityMeasure P := inferInstance
  let coord : Fin N → (Fin N → ℕ) → ℕ := fun j z ↦ z j
  have hindep : iIndepFun coord P :=
    iIndepFun_pi (X := fun _ : Fin N ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hcoord : ∀ j : Fin N, HasLaw (coord j) ν P := fun j ↦
    (measurePreserving_eval (fun _ : Fin N ↦ ν) j).hasLaw
  have hXY : IndepFun (coord i) (∑ j ∈ Finset.univ.erase i, coord j) P :=
    (hindep.indepFun_finsetSum_of_notMem₀
      (fun j ↦ (hcoord j).aemeasurable) (Finset.notMem_erase i Finset.univ)).symm
  have hjoint := hXY.hasLaw_prod (hcoord i)
    (hasLaw_sum_pi_negativeBinomialMeasure hr hp hp1 (Finset.univ.erase i))
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hfun : (fun z : Fin N → ℕ ↦ (coord i z, (∑ j ∈ Finset.univ.erase i, coord j) z)) =
      fun z : Fin N → ℕ ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j) := by
    ext z <;> simp [coord]
  rw [hfun, hcard] at hjoint
  exact hjoint.map_eq

/-- Expectation of any measurable bivariate functional `f (z i) (∑ j ≠ i, z j)` under an
i.i.d. `NB(r, p)` product vector equals the bivariate expectation under
`NB(r, p).prod NB((N - 1) * r, p)`. -/
theorem integral_pi_negativeBinomialMeasure_eq_prod {N : ℕ} {r p : ℝ}
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) {f : ℕ → ℕ → ℝ} (hf : Measurable f) (i : Fin N) :
    ∫ z : Fin N → ℕ, f (z i) (∑ j ∈ Finset.univ.erase i, z j)
        ∂(Measure.pi fun _ : Fin N ↦ TauCeti.Probability.negativeBinomialMeasure r p) =
      ∫ zk : ℕ × ℕ, f zk.1 zk.2
        ∂((TauCeti.Probability.negativeBinomialMeasure r p).prod
          (TauCeti.Probability.negativeBinomialMeasure (((N - 1 : ℕ) : ℝ) * r) p)) := by
  let φ : (Fin N → ℕ) → ℕ × ℕ := fun z ↦ (z i, ∑ j ∈ Finset.univ.erase i, z j)
  have hmap := map_coord_and_sum_erase_pi_negativeBinomialMeasure hr hp hp1 i
  change ∫ z, (Function.uncurry f) (φ z) ∂_ = ∫ zk, (Function.uncurry f) zk ∂_
  have huncurry : Measurable (Function.uncurry f) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun _ ↦ continuous_of_discreteTopology)
      fun j ↦ (measurable_pi_apply j).comp hf
  rw [← hmap, integral_map Measurable.of_discrete.aemeasurable huncurry.aestronglyMeasurable]

end CoordinateComplement

/-! ### Linear-Growth Integrability and Large-Shape Lower-Tail Vanishing -/

section IntegrabilityAndAsymptotics

private lemma integrable_natCast_negativeBinomialMeasure (r p : ℝ) :
    Integrable (fun z : ℕ ↦ (z : ℝ)) (TauCeti.Probability.negativeBinomialMeasure r p) := by
  have hmem := TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure (r := r) (p := p) 1
  exact (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp
    (memLp_one_iff_integrable.mp hmem)

/-- Every function `f : ℕ → ℝ` with at most linear growth `|f z| ≤ A + B * z` is integrable
with respect to `NB(r, p)` for `0 ≤ r` and `0 < p ≤ 1`. -/
theorem integrable_of_abs_le_linear_negativeBinomialMeasure {r p : ℝ}
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) {f : ℕ → ℝ}
    (hf : ∃ A B : ℝ, ∀ z : ℕ, |f z| ≤ A + B * (z : ℝ)) :
    Integrable f (TauCeti.Probability.negativeBinomialMeasure r p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  obtain ⟨A, B, hAB⟩ := hf
  have hdom : Integrable (fun z : ℕ ↦ A + B * (z : ℝ))
      (TauCeti.Probability.negativeBinomialMeasure r p) :=
    (integrable_const A).add ((integrable_natCast_negativeBinomialMeasure r p).const_mul B)
  refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simpa only [Real.norm_eq_abs] using hAB z

/-- Every bivariate function `f : ℕ × ℕ → ℝ` with at most linear growth
`|f (z, k)| ≤ A + B * z + C * k` is integrable against `NB(r, p).prod NB(s, p)` for
`0 ≤ r, s` and `0 < p ≤ 1`. -/
theorem integrable_prod_of_abs_le_linear_negativeBinomialMeasure {r s p : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 < p) (hp1 : p ≤ 1) {f : ℕ × ℕ → ℝ}
    (hf : ∃ A B C : ℝ, ∀ z k : ℕ, |f (z, k)| ≤ A + B * (z : ℝ) + C * (k : ℝ)) :
    Integrable f
      ((TauCeti.Probability.negativeBinomialMeasure r p).prod
        (TauCeti.Probability.negativeBinomialMeasure s p)) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure r p
  let ν := TauCeti.Probability.negativeBinomialMeasure s p
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hs hp hp1
  obtain ⟨A, B, C, hABC⟩ := hf
  have hfst : Integrable (fun w : ℕ × ℕ ↦ (w.1 : ℝ)) (μ.prod ν) := by
    have h1 : Integrable (fun z : ℕ ↦ (z : ℝ)) (μ.prod ν).fst := by
      rw [Measure.fst_prod]
      exact integrable_natCast_negativeBinomialMeasure r p
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_fst.aemeasurable).mp h1
  have hsnd : Integrable (fun w : ℕ × ℕ ↦ (w.2 : ℝ)) (μ.prod ν) := by
    have h2 : Integrable (fun z : ℕ ↦ (z : ℝ)) (μ.prod ν).snd := by
      rw [Measure.snd_prod]
      exact integrable_natCast_negativeBinomialMeasure s p
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      measurable_snd.aemeasurable).mp h2
  have hdom : Integrable (fun w : ℕ × ℕ ↦ A + B * (w.1 : ℝ) + C * (w.2 : ℝ)) (μ.prod ν) :=
    ((integrable_const A).add (hfst.const_mul B)).add (hsnd.const_mul C)
  refine hdom.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  simpa only [Real.norm_eq_abs] using hABC w.1 w.2

private lemma measureReal_Iio_negativeBinomialMeasure_le {p r : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (m : ℕ)
    (hr : max 1 (2 * (m : ℝ) * p / (1 - p)) ≤ r) :
    (TauCeti.Probability.negativeBinomialMeasure r p).real (Set.Iio m) ≤
      (4 / (1 - p)) * r⁻¹ := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hrpos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hrm : 2 * (m : ℝ) ≤ r * (1 - p) / p := by
    rw [le_div_iff₀ hp]
    exact (div_le_iff₀ hq).1 ((le_max_right _ _).trans hr)
  let μ := TauCeti.Probability.negativeBinomialMeasure r p
  let ν := μ.map (Nat.cast : ℕ → ℝ)
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    hrpos.le hp hp1.le
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  -- Step 1: Identify mean and variance on the real pushforward `ν = μ.map Nat.cast`.
  have hmem : MemLp (id : ℝ → ℝ) 2 ν :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  have hmean : ν[id] = r * (1 - p) / p :=
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hrpos.le hp hp1.le
  have hvar : variance id ν = r * (1 - p) / p ^ 2 :=
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hrpos.le hp hp1.le
  -- Step 2: Embed `{x < m}` into the Chebyshev deviation event `{|x - ν[id]| ≥ c}`.
  set c : ℝ := r * (1 - p) / (2 * p)
  have hc : 0 < c := div_pos (mul_pos hrpos hq) (mul_pos two_pos hp)
  have hcheb := meas_ge_le_variance_div_sq hmem hc
  have hsub : Set.Iio (m : ℝ) ⊆ {x : ℝ | c ≤ |x - ν[id]|} := by
    intro x hx
    change c ≤ |x - ν[id]|
    rw [hmean]
    have hcm : (m : ℝ) ≤ r * (1 - p) / p - c := by
      have hhalf : r * (1 - p) / p - c = r * (1 - p) / (2 * p) := by
        simp only [c]; ring
      rw [hhalf]
      linarith
    have hle : c ≤ r * (1 - p) / p - x := by linarith [hx.out]
    exact hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  -- Step 3: Pull back `ν (Set.Iio (m : ℝ))` to `μ.real (Set.Iio m)` and simplify the bound.
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iio (m : ℝ) = Set.Iio m := by
    ext z; simp
  have hmeas_eq : μ.real (Set.Iio m) = ν.real (Set.Iio (m : ℝ)) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iio,
      hpre]
  have hdiv : variance id ν / c ^ 2 = (4 / (1 - p)) * r⁻¹ := by
    rw [hvar]
    simp only [c]
    field_simp
    ring
  have hle_cheb : ν (Set.Iio (m : ℝ)) ≤ ENNReal.ofReal ((4 / (1 - p)) * r⁻¹) :=
    hdiv ▸ (measure_mono hsub).trans hcheb
  rw [hmeas_eq, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (div_nonneg (by norm_num) hq.le) (inv_nonneg.mpr hrpos.le)) hle_cheb

/-- For fixed success probability `p ∈ (0, 1)` and cutoff `m : ℕ`, the lower-tail probability
`NB(r, p).real (Set.Iio m)` vanishes as the shape parameter `r → ∞`. -/
theorem tendsto_measureReal_Iio_negativeBinomialMeasure_atTop {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (m : ℕ) :
    Filter.Tendsto
      (fun r : ℝ ↦ (TauCeti.Probability.negativeBinomialMeasure r p).real (Set.Iio m))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ r : ℝ in Filter.atTop,
      (TauCeti.Probability.negativeBinomialMeasure r p).real (Set.Iio m) ≤
        (4 / (1 - p)) * r⁻¹ :=
    Filter.eventually_atTop.2 ⟨max 1 (2 * (m : ℝ) * p / (1 - p)), fun _ hr ↦
      measureReal_Iio_negativeBinomialMeasure_le hp hp1 m hr⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
  simpa using tendsto_inv_atTop_zero.const_mul (4 / (1 - p))

end IntegrabilityAndAsymptotics

/-! ### Multi-Observation Gamma–Poisson Posterior Predictive Identity & Witnesses -/

section PosteriorPredictiveAndWitnesses

/-- Posterior predictive law after observing `k` cumulative events over `m ≥ 0` observation
units under a `Gamma(α₀, β₀)` prior (`α₀, β₀ > 0`): mixing `clampedPoissonKernel` against
`gammaMeasure (α₀ + k) (β₀ + m)` yields `NB(α₀ + k, (β₀ + m) / (β₀ + m + 1))`. -/
theorem bind_gammaMeasure_clampedPoissonKernel_shift {α₀ β₀ : ℝ}
    (hα : 0 < α₀) (hβ : 0 < β₀) (k : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    (gammaMeasure (α₀ + (k : ℝ)) (β₀ + m)).bind clampedPoissonKernel =
      TauCeti.Probability.negativeBinomialMeasure (α₀ + (k : ℝ))
        ((β₀ + m) / (β₀ + m + 1)) :=
  bind_gammaMeasure_clampedPoissonKernel
    (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k))
    (add_pos_of_pos_of_nonneg hβ hm)

/-- Multi-observation sequential gamma–Poisson update: for any observation list `L : List ℕ`
of length `m` and total count `k`, folding `gammaPoissonUpdate` from `(α₀, β₀)` yields
`(α₀ + k, β₀ + m)`, posterior law `Gamma(α₀ + k, β₀ + m)`, and posterior predictive law
`NB(α₀ + k, (β₀ + m) / (β₀ + m + 1))`. -/
theorem gammaPoissonSeqUpdate_replicate_sum {α₀ β₀ : ℝ} (hα : 0 < α₀) (hβ : 0 < β₀)
    (L : List ℕ) {m k : ℕ} (hlen : L.length = m) (hsum : L.sum = k) :
    gammaPoissonSeqUpdate (α₀, β₀) L = (α₀ + (k : ℝ), β₀ + (m : ℝ)) ∧
      gammaMeasure (gammaPoissonSeqUpdate (α₀, β₀) L).1
          (gammaPoissonSeqUpdate (α₀, β₀) L).2 =
        gammaMeasure (α₀ + (k : ℝ)) (β₀ + (m : ℝ)) ∧
      (gammaMeasure (gammaPoissonSeqUpdate (α₀, β₀) L).1
          (gammaPoissonSeqUpdate (α₀, β₀) L).2).bind clampedPoissonKernel =
        TauCeti.Probability.negativeBinomialMeasure (α₀ + (k : ℝ))
          ((β₀ + (m : ℝ)) / (β₀ + (m : ℝ) + 1)) := by
  have hupd : gammaPoissonSeqUpdate (α₀, β₀) L = (α₀ + (k : ℝ), β₀ + (m : ℝ)) := by
    rw [gammaPoissonSeqUpdate_mk, hlen, hsum]
  refine ⟨hupd, by rw [hupd], ?_⟩
  rw [hupd]
  exact bind_gammaMeasure_clampedPoissonKernel_shift hα hβ k (Nat.cast_nonneg m)

private lemma negativeBinomialMeasure_real_Iic_zero_half {r : ℝ} (hr : 0 < r) :
    (TauCeti.Probability.negativeBinomialMeasure r (1 / 2)).real (Set.Iic 0) =
      (1 / 2 : ℝ) ^ r := by
  rw [TauCeti.Probability.negativeBinomialMeasure_real_Iic hr (by norm_num) (by norm_num) 0,
    CharP.cast_eq_zero, zero_add,
    TauCeti.regularizedIncompleteBeta_one_right hr (by norm_num) (by norm_num)]

/-- Non-vacuity witness for shape-parameter stochastic dominance: at `(r₁, r₂, p, a) =
(1, 2, 1 / 2, 0)`, the strict upper-tail probability increases strictly from `1 / 2` to
`3 / 4`. -/
theorem exists_strict_negativeBinomial_tail_increase :
    ∃ (r₁ r₂ p : ℝ) (a : ℤ),
      0 ≤ r₁ ∧ r₁ < r₂ ∧ 0 < p ∧ p ≤ 1 ∧
        (TauCeti.Probability.negativeBinomialMeasure r₁ p).real {z : ℕ | a < (z : ℤ)} <
          (TauCeti.Probability.negativeBinomialMeasure r₂ p).real {z : ℕ | a < (z : ℤ)} := by
  refine ⟨1, 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have htail : ∀ {r : ℝ}, 0 < r →
      (TauCeti.Probability.negativeBinomialMeasure r (1 / 2)).real
        {z : ℕ | (0 : ℤ) < (z : ℤ)} = 1 - (1 / 2 : ℝ) ^ r := by
    intro r hr
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (p := 1 / 2) hr.le (by norm_num) (by norm_num)
    have hset : {z : ℕ | (0 : ℤ) < (z : ℤ)} = (Set.Iic 0)ᶜ := by
      ext z; simp
    rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      negativeBinomialMeasure_real_Iic_zero_half hr]
  rw [htail one_pos, htail two_pos]
  norm_num

/-- Hypothesis-sharpness witness for large-shape lower-tail vanishing: at the boundary
success probability `p = 1`, `NB(r, 1) = δ_0` for all `r ≥ 0`, so `NB(r, 1).real (Set.Iio 1)`
is eventually `1` and fails to converge to `0` as `r → ∞`. -/
theorem exists_not_tendsto_Iio_negativeBinomial_at_one :
    ∃ m : ℕ, ¬ Filter.Tendsto
      (fun r : ℝ ↦ (TauCeti.Probability.negativeBinomialMeasure r 1).real (Set.Iio m))
      Filter.atTop (nhds 0) := by
  refine ⟨1, fun htend ↦ ?_⟩
  have hev :
      (fun r : ℝ ↦ (TauCeti.Probability.negativeBinomialMeasure r 1).real (Set.Iio 1))
        =ᶠ[Filter.atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨0, fun r hr ↦ ?_⟩
    dsimp only
    rw [TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hr,
      measureReal_def, Measure.dirac_apply_of_mem (by simp), ENNReal.toReal_one]
  have h1 : Filter.Tendsto
      (fun r : ℝ ↦ (TauCeti.Probability.negativeBinomialMeasure r 1).real (Set.Iio 1))
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' hev.symm
  exact one_ne_zero (tendsto_nhds_unique h1 htend)

/-- Hypothesis-sharpness witness for shape-parameter ordering: when `r₂ < r₁` and `p ∈ (0, 1)`,
stochastic dominance `NB(r₁, p) ≼_st NB(r₂, p)` fails, as witnessed at `(r₁, r₂, p) =
(2, 1, 1 / 2)`. -/
theorem exists_not_isStochasticallyDominated_negativeBinomialMeasure :
    ∃ (r₁ r₂ p : ℝ),
      0 ≤ r₂ ∧ r₂ < r₁ ∧ 0 < p ∧ p ≤ 1 ∧
        ¬ IsStochasticallyDominated
          (TauCeti.Probability.negativeBinomialMeasure r₁ p)
          (TauCeti.Probability.negativeBinomialMeasure r₂ p) := by
  refine ⟨2, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, fun hdom ↦ ?_⟩
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (p := 1 / 2) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) (by norm_num)
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (p := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by norm_num)
  have hle := hdom.measure_lowerSet_le (L := Set.Iic 0)
    MeasurableSet.of_discrete (IsLowerSet.Iic 0)
  have hreal : (TauCeti.Probability.negativeBinomialMeasure 1 (1 / 2)).real (Set.Iic 0) ≤
      (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 2)).real (Set.Iic 0) := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [negativeBinomialMeasure_real_Iic_zero_half two_pos,
    negativeBinomialMeasure_real_Iic_zero_half one_pos] at hreal
  norm_num at hreal

end PosteriorPredictiveAndWitnesses

end ProbabilityTheory
