module

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Probability.Distributions.Geometric

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Rhee–Glynn Single-Term Randomized Telescoping and Cost–Variance Regimes

This module develops the domain-agnostic measure-theoretic theory of McLeish (2011) and
Rhee–Glynn (2015) single-term randomized telescoping unbiased estimation and dyadic cost–variance
phase regimes:
1. Guarded single-term randomized telescoping (`ProbabilityTheory.rheeGlynnSingleTerm`), shifted
   dyadic geometric level PMF (`ProbabilityTheory.geometricLevelPMF`), and randomized level cost
   (`ProbabilityTheory.randomizedLevelCost`), with countable indicator expansions and a.e. lemmas.
2. Weighted $\ell^2$-to-$\ell^1$ Cauchy–Schwarz bridge
   (`ProbabilityTheory.summable_integral_abs_of_summable_integral_sq_div`,
   `ProbabilityTheory.sq_tsum_integral_abs_le_tsum_integral_sq_div`).
3. Exact $L^1(\mu)$ and $L^2(\mu)$ characterizations under level disintegration and independence,
   termwise expectation and second-moment series, exact telescoping unbiasedness equivalence,
   variance, MSE, and $M$-replicate `ProbabilityTheory.mcSampleMean` MSE scaling.
4. Shifted geometric cost–variance regimes: variance convergence for $0 < r < 2\beta$, finite
   expected cost and $\mathcal{O}(1 + \varepsilon^{-2})$ complexity for $1 < r < 2\beta$, and
   integrable $q$-th fractional moments ($0 < q < \min(1, r)$) with polynomial Markov tail bounds
   covering subcritical regularity $\beta \le 1 / 2$.
5. Concrete `[Nontrivial]` product-geometric witnesses and sharpness counterexamples.

## Main declarations

- `ProbabilityTheory.rheeGlynnSingleTerm`, `ProbabilityTheory.geometricLevelPMF`,
  `ProbabilityTheory.randomizedLevelCost`
- `ProbabilityTheory.hasSum_geometricLevelPMF_add`,
  `ProbabilityTheory.tsum_geometricLevelPMF_eq_one`
- `ProbabilityTheory.summable_integral_abs_of_summable_integral_sq_div`,
  `ProbabilityTheory.sq_tsum_integral_abs_le_tsum_integral_sq_div`
- `ProbabilityTheory.integrable_rheeGlynnSingleTerm_iff`,
  `ProbabilityTheory.integral_rheeGlynnSingleTerm_eq_tsum`,
  `ProbabilityTheory.estimatorBias_rheeGlynnSingleTerm_eq_zero_iff`,
  `ProbabilityTheory.memLp_rheeGlynnSingleTerm_two_iff`,
  `ProbabilityTheory.integral_sq_rheeGlynnSingleTerm_eq_tsum`,
  `ProbabilityTheory.variance_rheeGlynnSingleTerm_eq`,
  `ProbabilityTheory.meanSquaredError_mcSampleMean_rheeGlynnSingleTerm_eq`
- `ProbabilityTheory.summable_integral_sq_div_geometricLevelPMF`,
  `ProbabilityTheory.tsum_integral_sq_div_geometricLevelPMF_le`,
  `ProbabilityTheory.integrable_randomizedLevelCost_geometricLevelPMF`,
  `ProbabilityTheory.integral_randomizedLevelCost_geometricLevelPMF_le`,
  `ProbabilityTheory.integrable_randomizedLevelCost_rpow_geometricLevelPMF`,
  `ProbabilityTheory.exists_measureReal_gt_randomizedLevelCost_le`

## References

* Hamza Ruzayqat, Neil K. Chada, Ajay Jasra, *Unbiased Estimation Using Underdamped Langevin
  Dynamics*, arXiv:2206.07202 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Single-term estimator, shifted geometric PMF, and randomized level cost -/

section SingleTermEstimatorAndGeometricPMF

variable {Ω : Type*}

private lemma ite_ge_eq_tsum_indicator (lStar : ℕ) (L : Ω → ℕ) (g : ℕ → Ω → ℝ) (ω : Ω) :
    (if lStar ≤ L ω then g (L ω) ω else 0) =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator (g (lStar + k)) ω := by
  by_cases h : lStar ≤ L ω
  · have hk : lStar + (L ω - lStar) = L ω := Nat.add_sub_of_le h
    simp only [h, ↓reduceIte]
    rw [tsum_eq_single (L ω - lStar)]
    · simp [hk]
    · intro k hk'
      refine indicator_of_notMem ?_ _; simp only [mem_preimage, mem_singleton_iff]; omega
  · simp only [h, ↓reduceIte]
    have h0 : ∀ k : ℕ, (L ⁻¹' {lStar + k}).indicator (g (lStar + k)) ω = 0 := fun k ↦ by
      refine indicator_of_notMem ?_ _; simp only [mem_preimage, mem_singleton_iff]; omega
    simp [h0]

/-- The McLeish–Rhee–Glynn single-term randomized telescoping estimator starting at base level
$l_* \in \mathbb{N}$: equals $\xi_{L(\omega)}(\omega) / p_{L(\omega)}$ when $l_* \le L(\omega)$ and
$0$ when $L(\omega) < l_*$. -/
noncomputable def rheeGlynnSingleTerm (lStar : ℕ) (p : ℕ → ℝ) (L : Ω → ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  if lStar ≤ L ω then ξ (L ω) ω / p (L ω) else 0

lemma rheeGlynnSingleTerm_def (lStar : ℕ) (p : ℕ → ℝ) (L : Ω → ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    rheeGlynnSingleTerm lStar p L ξ ω = if lStar ≤ L ω then ξ (L ω) ω / p (L ω) else 0 := by rfl

@[simp, grind =]
lemma rheeGlynnSingleTerm_of_le {lStar : ℕ} {p : ℕ → ℝ} {L : Ω → ℕ} {ξ : ℕ → Ω → ℝ} {ω : Ω}
    (h : lStar ≤ L ω) : rheeGlynnSingleTerm lStar p L ξ ω = ξ (L ω) ω / p (L ω) := by
  simp [rheeGlynnSingleTerm_def, h]

@[simp, grind =]
lemma rheeGlynnSingleTerm_of_lt {lStar : ℕ} {p : ℕ → ℝ} {L : Ω → ℕ} {ξ : ℕ → Ω → ℝ} {ω : Ω}
    (h : L ω < lStar) : rheeGlynnSingleTerm lStar p L ξ ω = 0 := by
  simp [rheeGlynnSingleTerm_def, not_le_of_gt h]

lemma rheeGlynnSingleTerm_congr {lStar : ℕ} {p p' : ℕ → ℝ} {L L' : Ω → ℕ} {ξ ξ' : ℕ → Ω → ℝ}
    {ω : Ω} (hL : L ω = L' ω) (hp : ∀ l, lStar ≤ l → p l = p' l)
    (hξ : ∀ l, lStar ≤ l → ξ l ω = ξ' l ω) :
    rheeGlynnSingleTerm lStar p L ξ ω = rheeGlynnSingleTerm lStar p' L' ξ' ω := by
  by_cases h : lStar ≤ L ω
  · rw [rheeGlynnSingleTerm_of_le h, rheeGlynnSingleTerm_of_le (hL ▸ h), ← hL,
      hp (L ω) h, hξ (L ω) h]
  · have hlt : L ω < lStar := lt_of_not_ge h
    rw [rheeGlynnSingleTerm_of_lt hlt, rheeGlynnSingleTerm_of_lt (hL ▸ hlt)]

/-- Pointwise partition-of-unity expansion of `ProbabilityTheory.rheeGlynnSingleTerm`. -/
theorem rheeGlynnSingleTerm_eq_tsum_indicator (lStar : ℕ) (p : ℕ → ℝ) (L : Ω → ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) : rheeGlynnSingleTerm lStar p L ξ ω =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator (fun ω' ↦ ξ (lStar + k) ω' / p (lStar + k)) ω :=
  ite_ge_eq_tsum_indicator lStar L (fun l ω' ↦ ξ l ω' / p l) ω

lemma abs_rheeGlynnSingleTerm_eq_tsum_indicator (lStar : ℕ) {p : ℕ → ℝ}
    (hp : ∀ k, 0 < p (lStar + k)) (L : Ω → ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    |rheeGlynnSingleTerm lStar p L ξ ω| =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator
        (fun ω' ↦ |ξ (lStar + k) ω'| / p (lStar + k)) ω := by
  rw [← ite_ge_eq_tsum_indicator lStar L (fun l ω' ↦ |ξ l ω'| / p l) ω]
  by_cases h : lStar ≤ L ω
  · have hpL : 0 < p (L ω) := Nat.add_sub_of_le h ▸ hp (L ω - lStar)
    simp [abs_div, abs_of_pos hpL, h]
  · simp [rheeGlynnSingleTerm_of_lt (lt_of_not_ge h), h]

lemma sq_rheeGlynnSingleTerm_eq_tsum_indicator (lStar : ℕ) (p : ℕ → ℝ) (L : Ω → ℕ)
    (ξ : ℕ → Ω → ℝ) (ω : Ω) : (rheeGlynnSingleTerm lStar p L ξ ω) ^ 2 =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator
        (fun ω' ↦ (ξ (lStar + k) ω') ^ 2 / (p (lStar + k)) ^ 2) ω := by
  rw [← ite_ge_eq_tsum_indicator lStar L (fun l ω' ↦ (ξ l ω') ^ 2 / (p l) ^ 2) ω]
  by_cases h : lStar ≤ L ω
  · simp [div_pow, h]
  · simp [rheeGlynnSingleTerm_of_lt (lt_of_not_ge h), h]

/-- Shifted dyadic geometric level PMF supported on $\{l \ge l_*\}$:
$g_{l_*, r}(l) = (1 - 2^{-r})\,2^{-r(l - l_*)}$ for $l \ge l_*$ and $0$ for $l < l_*$. -/
noncomputable def geometricLevelPMF (lStar : ℕ) (rate : ℝ) (l : ℕ) : ℝ :=
  if lStar ≤ l then (1 - (2 : ℝ) ^ (-rate)) * ((2 : ℝ) ^ (-rate)) ^ (l - lStar) else 0

lemma geometricLevelPMF_def (lStar : ℕ) (rate : ℝ) (l : ℕ) : geometricLevelPMF lStar rate l =
    if lStar ≤ l then (1 - (2 : ℝ) ^ (-rate)) * ((2 : ℝ) ^ (-rate)) ^ (l - lStar) else 0 := by rfl

@[simp, grind =]
lemma geometricLevelPMF_of_le {lStar l : ℕ} (rate : ℝ) (h : lStar ≤ l) :
    geometricLevelPMF lStar rate l =
      (1 - (2 : ℝ) ^ (-rate)) * ((2 : ℝ) ^ (-rate)) ^ (l - lStar) := by
  simp [geometricLevelPMF_def, h]

@[simp, grind =]
lemma geometricLevelPMF_of_lt {lStar l : ℕ} (rate : ℝ) (h : l < lStar) :
    geometricLevelPMF lStar rate l = 0 := by
  simp [geometricLevelPMF_def, not_le_of_gt h]

lemma geometricLevelPMF_add (lStar : ℕ) (rate : ℝ) (k : ℕ) :
    geometricLevelPMF lStar rate (lStar + k) =
      (1 - (2 : ℝ) ^ (-rate)) * ((2 : ℝ) ^ (-rate)) ^ k := by
  rw [geometricLevelPMF_of_le rate (Nat.le_add_right lStar k), Nat.add_sub_cancel_left]

lemma geometricLevelPMF_nonneg (lStar : ℕ) {rate : ℝ} (hrate : 0 ≤ rate) (l : ℕ) :
    0 ≤ geometricLevelPMF lStar rate l := by
  by_cases h : lStar ≤ l
  · rw [geometricLevelPMF_of_le rate h]
    exact mul_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hrate)))
      (pow_nonneg (Real.rpow_nonneg zero_le_two (-rate)) _)
  · rw [geometricLevelPMF_of_lt rate (lt_of_not_ge h)]

lemma geometricLevelPMF_pos_of_le {lStar l : ℕ} {rate : ℝ} (hrate : 0 < rate) (hl : lStar ≤ l) :
    0 < geometricLevelPMF lStar rate l := by
  rw [geometricLevelPMF_of_le rate hl]
  exact mul_pos (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hrate)))
    (pow_pos (Real.rpow_pos_of_pos zero_lt_two (-rate)) _)

lemma geometricLevelPMF_add_pos (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) (k : ℕ) :
    0 < geometricLevelPMF lStar rate (lStar + k) :=
  geometricLevelPMF_pos_of_le hrate (Nat.le_add_right lStar k)

/-- For $r > 0$, the shifted geometric probabilities $k \mapsto g_{l_*, r}(l_* + k)$ sum to $1$. -/
theorem hasSum_geometricLevelPMF_add (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    HasSum (fun k ↦ geometricLevelPMF lStar rate (lStar + k)) 1 := by
  simp_rw [geometricLevelPMF_add]
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (-rate) := (Real.rpow_pos_of_pos zero_lt_two (-rate)).le
  have hpow_lt : (2 : ℝ) ^ (-rate) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hrate)
  simpa [mul_inv_cancel₀ (sub_pos.mpr hpow_lt).ne'] using
    (hasSum_geometric_of_lt_one hpow_nn hpow_lt).mul_left (1 - (2 : ℝ) ^ (-rate))

/-- For $r > 0$, `ProbabilityTheory.geometricLevelPMF` sums to $1$ over all $l \in \mathbb{N}$. -/
theorem hasSum_geometricLevelPMF (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    HasSum (geometricLevelPMF lStar rate) 1 := by
  rw [← hasSum_nat_add_iff' lStar, Finset.sum_eq_zero fun i hi ↦
    geometricLevelPMF_of_lt rate (Finset.mem_range.mp hi), sub_zero]
  simpa only [add_comm] using hasSum_geometricLevelPMF_add lStar hrate

lemma summable_geometricLevelPMF_add (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    Summable (fun k ↦ geometricLevelPMF lStar rate (lStar + k)) :=
  (hasSum_geometricLevelPMF_add lStar hrate).summable

lemma summable_geometricLevelPMF (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    Summable (geometricLevelPMF lStar rate) :=
  (hasSum_geometricLevelPMF lStar hrate).summable

/-- Shifted normalization identity $\sum_{k=0}^\infty g_{l_*, r}(l_* + k) = 1$ for $r > 0$. -/
theorem tsum_geometricLevelPMF_add_eq_one (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    (∑' k, geometricLevelPMF lStar rate (lStar + k)) = 1 :=
  (hasSum_geometricLevelPMF_add lStar hrate).tsum_eq

/-- Global normalization identity $\sum_{l=0}^\infty g_{l_*, r}(l) = 1$ for $r > 0$. -/
theorem tsum_geometricLevelPMF_eq_one (lStar : ℕ) {rate : ℝ} (hrate : 0 < rate) :
    (∑' l, geometricLevelPMF lStar rate l) = 1 :=
  (hasSum_geometricLevelPMF lStar hrate).tsum_eq

/-- Single-replicate computational cost at random level $L(\omega)$, guarded below $l_*$. -/
def randomizedLevelCost (lStar : ℕ) (costAt : ℕ → Ω → ℝ) (L : Ω → ℕ) (ω : Ω) : ℝ :=
  if lStar ≤ L ω then costAt (L ω) ω else 0

lemma randomizedLevelCost_def (lStar : ℕ) (costAt : ℕ → Ω → ℝ) (L : Ω → ℕ) (ω : Ω) :
    randomizedLevelCost lStar costAt L ω = if lStar ≤ L ω then costAt (L ω) ω else 0 := by rfl

@[simp, grind =]
lemma randomizedLevelCost_of_le {lStar : ℕ} {costAt : ℕ → Ω → ℝ} {L : Ω → ℕ} {ω : Ω}
    (h : lStar ≤ L ω) : randomizedLevelCost lStar costAt L ω = costAt (L ω) ω := by
  simp [randomizedLevelCost_def, h]

@[simp, grind =]
lemma randomizedLevelCost_of_lt {lStar : ℕ} {costAt : ℕ → Ω → ℝ} {L : Ω → ℕ} {ω : Ω}
    (h : L ω < lStar) : randomizedLevelCost lStar costAt L ω = 0 := by
  simp [randomizedLevelCost_def, not_le_of_gt h]

lemma randomizedLevelCost_nonneg {lStar : ℕ} {costAt : ℕ → Ω → ℝ} {L : Ω → ℕ} {ω : Ω}
    (hcost : ∀ k, 0 ≤ costAt (lStar + k) ω) : 0 ≤ randomizedLevelCost lStar costAt L ω := by
  by_cases h : lStar ≤ L ω
  · rw [randomizedLevelCost_of_le h, ← Nat.add_sub_of_le h]; exact hcost (L ω - lStar)
  · rw [randomizedLevelCost_of_lt (lt_of_not_ge h)]

lemma randomizedLevelCost_eq_tsum_indicator (lStar : ℕ) (costAt : ℕ → Ω → ℝ) (L : Ω → ℕ)
    (ω : Ω) : randomizedLevelCost lStar costAt L ω =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator (costAt (lStar + k)) ω :=
  ite_ge_eq_tsum_indicator lStar L costAt ω

lemma randomizedLevelCost_rpow_eq_tsum_indicator (lStar : ℕ) (costAt : ℕ → Ω → ℝ) (L : Ω → ℕ)
    {q : ℝ} (hq : 0 < q) (ω : Ω) : (randomizedLevelCost lStar costAt L ω) ^ q =
      ∑' k : ℕ, (L ⁻¹' {lStar + k}).indicator (fun ω' ↦ (costAt (lStar + k) ω') ^ q) ω := by
  rw [← ite_ge_eq_tsum_indicator lStar L (fun l ω' ↦ (costAt l ω') ^ q) ω]
  by_cases h : lStar ≤ L ω
  · simp [h]
  · simp [randomizedLevelCost_of_lt (lt_of_not_ge h), h, Real.zero_rpow hq.ne']

end SingleTermEstimatorAndGeometricPMF

section MeasurabilityAndAEReduction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {lStar : ℕ} {p : ℕ → ℝ} {L : Ω → ℕ} {ξ costAt : ℕ → Ω → ℝ}

private lemma aestronglyMeasurable_ite_ge {g : ℕ → Ω → ℝ}
    (hL : Measurable L) (hg : ∀ k, AEStronglyMeasurable (g (lStar + k)) μ) :
    AEStronglyMeasurable (fun ω ↦ if lStar ≤ L ω then g (L ω) ω else 0) μ := by
  rw [funext (ite_ge_eq_tsum_indicator lStar L g)]
  exact aestronglyMeasurable_iff_aemeasurable.mpr <| AEMeasurable.tsum fun k ↦
    ((hg k).indicator (hL (measurableSet_singleton _))).aemeasurable

lemma measurable_rheeGlynnSingleTerm (hL : Measurable L) (hξ : ∀ k, Measurable (ξ (lStar + k))) :
    Measurable (rheeGlynnSingleTerm lStar p L ξ) := by
  rw [funext (rheeGlynnSingleTerm_eq_tsum_indicator lStar p L ξ)]
  exact Measurable.tsum fun k ↦ ((hξ k).div_const _).indicator (hL (measurableSet_singleton _))

lemma aestronglyMeasurable_rheeGlynnSingleTerm (hL : Measurable L)
    (hξ : ∀ k, AEStronglyMeasurable (ξ (lStar + k)) μ) :
    AEStronglyMeasurable (rheeGlynnSingleTerm lStar p L ξ) μ := by
  rw [funext (rheeGlynnSingleTerm_def lStar p L ξ)]
  refine aestronglyMeasurable_ite_ge (g := fun l ω ↦ ξ l ω / p l) hL fun k ↦ ?_
  exact ((hξ k).const_smul (p (lStar + k))⁻¹).congr
    (ae_of_all _ fun _ ↦ by simp [div_eq_inv_mul])

lemma measurable_randomizedLevelCost (hL : Measurable L)
    (hcost : ∀ k, Measurable (costAt (lStar + k))) :
    Measurable (randomizedLevelCost lStar costAt L) := by
  rw [funext (randomizedLevelCost_eq_tsum_indicator lStar costAt L)]
  exact Measurable.tsum fun k ↦ (hcost k).indicator (hL (measurableSet_singleton _))

lemma aestronglyMeasurable_randomizedLevelCost (hL : Measurable L)
    (hcost : ∀ k, AEStronglyMeasurable (costAt (lStar + k)) μ) :
    AEStronglyMeasurable (randomizedLevelCost lStar costAt L) μ := by
  rw [funext (randomizedLevelCost_def lStar costAt L)]
  exact aestronglyMeasurable_ite_ge hL hcost

lemma rheeGlynnSingleTerm_ae_eq (hL : ∀ᵐ ω ∂μ, lStar ≤ L ω) :
    rheeGlynnSingleTerm lStar p L ξ =ᵐ[μ] fun ω ↦ ξ (L ω) ω / p (L ω) :=
  hL.mono fun _ hω ↦ rheeGlynnSingleTerm_of_le hω

lemma rheeGlynnSingleTerm_ae_congr {p' : ℕ → ℝ} {L' : Ω → ℕ} {ξ' : ℕ → Ω → ℝ}
    (hL : L =ᵐ[μ] L') (hp : ∀ k, p (lStar + k) = p' (lStar + k))
    (hξ : ∀ k, ξ (lStar + k) =ᵐ[μ] ξ' (lStar + k)) :
    rheeGlynnSingleTerm lStar p L ξ =ᵐ[μ] rheeGlynnSingleTerm lStar p' L' ξ' := by
  filter_upwards [hL, ae_all_iff.mpr hξ] with ω hLω hξω
  refine rheeGlynnSingleTerm_congr hLω (fun l hl ↦ ?_) (fun l hl ↦ ?_)
  · rw [← Nat.add_sub_of_le hl]; exact hp (l - lStar)
  · rw [← Nat.add_sub_of_le hl]; exact hξω (l - lStar)

lemma randomizedLevelCost_ae_eq (hL : ∀ᵐ ω ∂μ, lStar ≤ L ω) :
    randomizedLevelCost lStar costAt L =ᵐ[μ] fun ω ↦ costAt (L ω) ω :=
  hL.mono fun _ hω ↦ randomizedLevelCost_of_le hω

end MeasurabilityAndAEReduction

/-! ### Weighted $L^2$-to-$L^1$ Cauchy–Schwarz bridge -/

section CauchySchwarzL2ToL1

/-- Weighted $\ell^2$-to-$\ell^1$ Cauchy–Schwarz inequality for nonnegative sequences. -/
theorem summable_and_sq_tsum_le_tsum_sq_div {lStar : ℕ} {p m : ℕ → ℝ}
    (hp : ∀ k, 0 < p (lStar + k)) (hp_sum : HasSum (fun k ↦ p (lStar + k)) 1)
    (hm : ∀ k, 0 ≤ m k) (hsum : Summable (fun k ↦ (m k) ^ 2 / p (lStar + k))) :
    Summable m ∧ (∑' k, m k) ^ 2 ≤ ∑' k, (m k) ^ 2 / p (lStar + k) := by
  let u : ℕ → ℝ := fun k ↦ m k / √(p (lStar + k))
  let v : ℕ → ℝ := fun k ↦ √(p (lStar + k))
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ div_nonneg (hm k) (Real.sqrt_nonneg _)
  have hv_nn : ∀ k, 0 ≤ v k := fun _ ↦ Real.sqrt_nonneg _
  have huv : ∀ k, u k * v k = m k := fun k ↦ div_mul_cancel₀ (m k) (Real.sqrt_ne_zero'.mpr (hp k))
  have hu_sq : (fun k ↦ (u k) ^ (2 : ℝ)) = fun k ↦ (m k) ^ 2 / p (lStar + k) := by
    ext k; rw [Real.rpow_two, div_pow, Real.sq_sqrt (hp k).le]
  have hv_sq : (fun k ↦ (v k) ^ (2 : ℝ)) = fun k ↦ p (lStar + k) := by
    ext k; rw [Real.rpow_two, Real.sq_sqrt (hp k).le]
  obtain ⟨huv_sum, huv_le⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hu_nn hv_nn (hu_sq ▸ hsum) (hv_sq ▸ hp_sum.summable)
  simp_rw [huv, hu_sq, hv_sq, hp_sum.tsum_eq, Real.one_rpow, mul_one] at huv_sum huv_le
  have hrhs : 0 ≤ ∑' k, (m k) ^ 2 / p (lStar + k) :=
    tsum_nonneg fun k ↦ div_nonneg (sq_nonneg _) (hp k).le
  exact ⟨huv_sum, (pow_le_pow_left₀ (tsum_nonneg hm) huv_le 2).trans_eq
    (by rw [← Real.rpow_two, ← Real.rpow_mul hrhs]; norm_num)⟩

private lemma summable_and_sq_tsum_integral_abs_le_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lStar : ℕ} {p : ℕ → ℝ} {ξ : ℕ → Ω → ℝ}
    (hp : ∀ k, 0 < p (lStar + k)) (hp_sum : HasSum (fun k ↦ p (lStar + k)) 1)
    (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ) ∧
      (∑' k, ∫ ω, |ξ (lStar + k) ω| ∂μ) ^ 2 ≤
        ∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) := by
  have hle : ∀ k, (∫ ω, |ξ (lStar + k) ω| ∂μ) ^ 2 / p (lStar + k) ≤
      (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) := fun k ↦ by
    refine div_le_div_of_nonneg_right ?_ (hp k).le
    have hvar : 0 ≤ variance |ξ (lStar + k)| μ := variance_nonneg _ μ
    rw [variance_eq_sub (hξ k).abs] at hvar
    simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hvar; linarith
  have hsum' := Summable.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (hp k).le) hle hsum
  obtain ⟨hs, hsq⟩ := summable_and_sq_tsum_le_tsum_sq_div hp hp_sum
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum'
  exact ⟨hs, hsq.trans (hsum'.tsum_le_tsum hle hsum)⟩

/-- Measure-theoretic $L^2$-to-$L^1$ summability bridge on a probability space. -/
theorem summable_integral_abs_of_summable_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lStar : ℕ} {p : ℕ → ℝ} {ξ : ℕ → Ω → ℝ}
    (hp : ∀ k, 0 < p (lStar + k)) (hp_sum : HasSum (fun k ↦ p (lStar + k)) 1)
    (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ) :=
  (summable_and_sq_tsum_integral_abs_le_aux hp hp_sum hξ hsum).1

/-- Quantitative Cauchy–Schwarz bound
$(\sum_k \int |\xi_{l_* + k}|)^2 \le \sum_k p_{l_* + k}^{-1} \int \xi_{l_* + k}^2$. -/
theorem sq_tsum_integral_abs_le_tsum_integral_sq_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lStar : ℕ} {p : ℕ → ℝ} {ξ : ℕ → Ω → ℝ}
    (hp : ∀ k, 0 < p (lStar + k)) (hp_sum : HasSum (fun k ↦ p (lStar + k)) 1)
    (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    (∑' k, ∫ ω, |ξ (lStar + k) ω| ∂μ) ^ 2 ≤
      ∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) :=
  (summable_and_sq_tsum_integral_abs_le_aux hp hp_sum hξ hsum).2

end CauchySchwarzL2ToL1

/-! ### Disintegration, unbiasedness, exact second moment, variance, and replicate MSE -/

section DisintegrationUnbiasednessAndVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {lStar : ℕ} {p : ℕ → ℝ} {L : Ω → ℕ} {ξ : ℕ → Ω → ℝ}

private lemma integrable_iff_and_integral_ite_ge (g : ℕ → Ω → ℝ)
    (hL : Measurable L) (hg_int : ∀ k, Integrable (g (lStar + k)) μ) :
    (Integrable (fun ω ↦ if lStar ≤ L ω then g (L ω) ω else 0) μ ↔
      Summable (fun k ↦ ∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ)) ∧
    (Summable (fun k ↦ ∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ) →
      ∫ ω, (if lStar ≤ L ω then g (L ω) ω else 0) ∂μ =
        ∑' k, ∫ ω in L ⁻¹' {lStar + k}, g (lStar + k) ω ∂μ) := by
  let G : ℕ → Ω → ℝ := fun k ↦ (L ⁻¹' {lStar + k}).indicator (g (lStar + k))
  have hG_int : ∀ k, Integrable (G k) μ := fun k ↦
    (hg_int k).indicator (hL (measurableSet_singleton _))
  have hG_norm : ∀ k, ∫ ω, ‖G k ω‖ ∂μ = ∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ := by
    intro k
    have hpt : (fun ω ↦ ‖G k ω‖) = (L ⁻¹' {lStar + k}).indicator (fun ω ↦ |g (lStar + k) ω|) := by
      ext ω; by_cases hω : ω ∈ L ⁻¹' {lStar + k} <;> simp [G, hω]
    rw [hpt, integral_indicator (hL (measurableSet_singleton _))]
  have haesm := aestronglyMeasurable_ite_ge (lStar := lStar) hL fun k ↦ (hg_int k).1
  refine ⟨?_, fun hsum ↦ ?_⟩
  · have hen : ∀ ω, ‖(if lStar ≤ L ω then g (L ω) ω else 0)‖ₑ = ∑' k, ‖G k ω‖ₑ := fun ω ↦ by
      have h1 := ite_ge_eq_tsum_indicator lStar L (fun l ω' ↦ ‖g l ω'‖) ω
      have h2 : (if lStar ≤ L ω then ‖g (L ω) ω‖ else 0) =
          |(if lStar ≤ L ω then g (L ω) ω else 0)| := by by_cases h : lStar ≤ L ω <;> simp [h]
      have h3 : (fun k ↦ (L ⁻¹' {lStar + k}).indicator (fun ω' ↦ ‖g (lStar + k) ω'‖) ω) =
          fun k ↦ ‖G k ω‖ := by ext k; by_cases hω : ω ∈ L ⁻¹' {lStar + k} <;> simp [G, hω]
      have hsum_ω : Summable (fun k ↦ ‖G k ω‖) := by
        refine summable_of_ne_finset_zero (s := {L ω - lStar}) fun k hk ↦ ?_
        have hk' : k ≠ L ω - lStar := by simpa using hk
        have hnot : ω ∉ L ⁻¹' {lStar + k} := by
          simp only [mem_preimage, mem_singleton_iff]; omega
        simp [G, hnot]
      rw [Real.eNorm_eq_ofReal_abs, ← h2, h1, h3,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_ω]
      congr 1; ext k; exact ofReal_norm (G k ω)
    have hlint : (∫⁻ ω, ‖(if lStar ≤ L ω then g (L ω) ω else 0)‖ₑ ∂μ) =
        ∑' k, ENNReal.ofReal (∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ) := by
      simp_rw [hen]; rw [lintegral_tsum fun k ↦ (hG_int k).1.eNorm]
      congr 1; ext k; rw [← ofReal_integral_norm_eq_lintegral_eNorm (hG_int k), hG_norm k]
    rw [Integrable, and_iff_right haesm, HasFiniteIntegral, hlint, lt_top_iff_ne_top]
    have hnn : ∀ k, 0 ≤ ∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ :=
      fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    change (∑' k, ((∫ ω in L ⁻¹' {lStar + k}, |g (lStar + k) ω| ∂μ).toNNReal : ℝ≥0∞)) ≠ ∞ ↔ _
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simp_rw [Real.coe_toNNReal _ (hnn _)]
  · simp_rw [ite_ge_eq_tsum_indicator lStar L g]
    rw [← integral_tsum_of_summable_integral_norm hG_int (by simp_rw [hG_norm]; exact hsum)]
    congr 1; ext k; exact integral_indicator (hL (measurableSet_singleton _))

/-- On a probability space, if $\{L = l_* + k\}$ have probabilities $p_{l_* + k}$ summing to $1$,
then $l_* \le L(\omega)$ holds $\mu$-almost everywhere. -/
theorem ae_le_of_hasSum_measureReal_eq_one [IsProbabilityMeasure μ] (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k))
    (hsum : HasSum (fun k ↦ p (lStar + k)) 1) : ∀ᵐ ω ∂μ, lStar ≤ L ω := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ L ⁻¹' {lStar + k}) :=
    fun _ _ hij ↦ disjoint_left.mpr fun _ h1 h2 ↦ hij (by
      simp only [mem_preimage, mem_singleton_iff] at h1 h2; omega)
  have hunion : (⋃ k : ℕ, L ⁻¹' {lStar + k}) = L ⁻¹' Ici lStar := by
    ext ω; simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_Ici]
    exact ⟨fun ⟨_, hk⟩ ↦ by omega, fun h ↦ ⟨L ω - lStar, (Nat.add_sub_of_le h).symm⟩⟩
  have hmeas_union : μ (L ⁻¹' Ici lStar) = 1 := by
    rw [← hunion, measure_iUnion hdisj fun k ↦ hL (measurableSet_singleton _)]
    have h_eq : (fun k ↦ μ (L ⁻¹' {lStar + k})) = fun k ↦ ENNReal.ofReal (p (lStar + k)) := by
      ext k; rw [← hprob k, ofReal_measureReal]
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ by rw [← hprob k]; exact measureReal_nonneg)
      hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
  rw [ae_iff]; change μ (L ⁻¹' Ici lStar)ᶜ = 0
  rw [measure_compl (hL measurableSet_Ici) (measure_ne_top μ _), measure_univ, hmeas_union,
    tsub_self]

/-- Multiplicative indicator-integral factorization for $Y$ independent of discrete $L$. -/
theorem IndepFun.setIntegral_preimage_singleton_eq {Y : Ω → ℝ}
    (hIndep : IndepFun L Y μ) (hL : Measurable L) (hY : AEStronglyMeasurable Y μ) (l : ℕ) :
    ∫ ω in L ⁻¹' {l}, Y ω ∂μ = μ.real (L ⁻¹' {l}) * ∫ ω, Y ω ∂μ := by
  let φ : ℕ → ℝ := ({l} : Set ℕ).indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator (measurableSet_singleton l)
  have hind_eq : (L ⁻¹' {l}).indicator (fun _ : Ω ↦ (1 : ℝ)) = φ ∘ L := by
    ext ω; by_cases hω : L ω = l <;> simp [φ, hω]
  have hIndep' : IndepFun ((L ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ))) Y μ :=
    hind_eq ▸ hIndep.comp hφ measurable_id
  have hmul : (fun ω ↦ (L ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) =
      (L ⁻¹' {l}).indicator Y := by ext ω; by_cases hω : ω ∈ L ⁻¹' {l} <;> simp [hω]
  rw [← integral_indicator (hL (measurableSet_singleton l)), ← hmul,
    hIndep'.integral_fun_mul_eq_mul_integral (hind_eq ▸ (hφ.comp hL).aestronglyMeasurable) hY]
  simp [integral_indicator (hL (measurableSet_singleton l))]

/-- Exact $L^1(\mu)$ characterization of `ProbabilityTheory.rheeGlynnSingleTerm` under absolute
level-indicator factorization. -/
theorem integrable_rheeGlynnSingleTerm_iff (hL : Measurable L) (hp : ∀ k, 0 < p (lStar + k))
    (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ) :
    Integrable (rheeGlynnSingleTerm lStar p L ξ) μ ↔
      Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ) := by
  rw [funext (rheeGlynnSingleTerm_def lStar p L ξ),
    (integrable_iff_and_integral_ite_ge (lStar := lStar) (fun l ω ↦ ξ l ω / p l) hL
      (fun k ↦ (hξ_int k).div_const _)).1]
  have hterm : (fun k ↦ ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω / p (lStar + k)| ∂μ) =
      fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ := by
    ext k; simp_rw [abs_div, abs_of_pos (hp k), integral_div, hfact_abs k,
      mul_div_cancel_left₀ _ (hp k).ne']
  rw [hterm]

/-- Bochner integrability of `ProbabilityTheory.rheeGlynnSingleTerm` under summable $L^1$ norms. -/
theorem integrable_rheeGlynnSingleTerm (hL : Measurable L) (hp : ∀ k, 0 < p (lStar + k))
    (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ)) :
    Integrable (rheeGlynnSingleTerm lStar p L ξ) μ :=
  (integrable_rheeGlynnSingleTerm_iff hL hp hξ_int hfact_abs).mpr hsum

/-- Exact $L^1(\mu)$-norm identity $\int |\widehat{\Theta}| = \sum_k \int |\xi_{l_* + k}|$. -/
theorem integral_abs_rheeGlynnSingleTerm_eq_tsum (hL : Measurable L)
    (hp : ∀ k, 0 < p (lStar + k)) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ)) :
    ∫ ω, |rheeGlynnSingleTerm lStar p L ξ ω| ∂μ = ∑' k, ∫ ω, |ξ (lStar + k) ω| ∂μ := by
  have hpt : (fun ω ↦ |rheeGlynnSingleTerm lStar p L ξ ω|) =
      fun ω ↦ if lStar ≤ L ω then |ξ (L ω) ω| / p (L ω) else 0 := by
    ext ω; by_cases h : lStar ≤ L ω
    · have hpL : 0 < p (L ω) := Nat.add_sub_of_le h ▸ hp (L ω - lStar)
      simp [abs_div, abs_of_pos hpL, h]
    · simp [rheeGlynnSingleTerm_of_lt (lt_of_not_ge h), h]
  have hterm : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |(|ξ (lStar + k) ω| / p (lStar + k))| ∂μ =
      ∫ ω, |ξ (lStar + k) ω| ∂μ := fun k ↦ by
    simp_rw [abs_div, abs_abs, abs_of_pos (hp k), integral_div, hfact_abs k,
      mul_div_cancel_left₀ _ (hp k).ne']
  rw [hpt, (integrable_iff_and_integral_ite_ge (lStar := lStar) (fun l ω ↦ |ξ l ω| / p l) hL
    fun k ↦ (hξ_int k).abs.div_const _).2 (by simp_rw [hterm]; exact hsum)]
  congr 1; ext k; rw [integral_div, hfact_abs k, mul_div_cancel_left₀ _ (hp k).ne']

/-- Termwise expectation series $\int \widehat{\Theta} = \sum_k \int \xi_{l_* + k}$. -/
theorem integral_rheeGlynnSingleTerm_eq_tsum (hL : Measurable L) (hp : ∀ k, 0 < p (lStar + k))
    (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, ξ (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, ξ (lStar + k) ω ∂μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ)) :
    ∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ = ∑' k, ∫ ω, ξ (lStar + k) ω ∂μ := by
  have hterm : (fun k ↦ ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω / p (lStar + k)| ∂μ) =
      fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ := by
    ext k; simp_rw [abs_div, abs_of_pos (hp k), integral_div, hfact_abs k,
      mul_div_cancel_left₀ _ (hp k).ne']
  rw [funext (rheeGlynnSingleTerm_def lStar p L ξ),
    (integrable_iff_and_integral_ite_ge (lStar := lStar) (fun l ω ↦ ξ l ω / p l) hL
      (fun k ↦ (hξ_int k).div_const _)).2 (hterm.symm ▸ hsum)]
  congr 1; ext k; rw [integral_div, hfact k, mul_div_cancel_left₀ _ (hp k).ne']

/-- Under telescoping increment expectations, $(a_l)$ converges to $\int \widehat{\Theta}$. -/
theorem tendsto_telescoping_integral_rheeGlynnSingleTerm {a : ℕ → ℝ} (hL : Measurable L)
    (hp : ∀ k, 0 < p (lStar + k)) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, ξ (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, ξ (lStar + k) ω ∂μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k)) :
    Tendsto a atTop (𝓝 (∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ)) := by
  have hhas : HasSum (fun k ↦ ∫ ω, ξ (lStar + k) ω ∂μ)
      (∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ) := by
    rw [integral_rheeGlynnSingleTerm_eq_tsum hL hp hξ_int hfact hfact_abs hsum]
    exact (hsum.of_norm_bounded fun _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs).hasSum
  have hpart : ∀ n, ∑ k ∈ Finset.range (n + 1), ∫ ω, ξ (lStar + k) ω ∂μ = a (lStar + n) := by
    intro n; induction n with
    | zero => simpa using ha0
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show lStar + (m + 1) = lStar + m + 1 by omega, hasucc m]
      ring
  have htend_shift : Tendsto (fun n ↦ a (lStar + n)) atTop
      (𝓝 (∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ)) := by
    simpa [Function.comp_def, hpart] using hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rwa [show (fun n ↦ a (lStar + n)) = (fun n ↦ a (n + lStar)) by ext n; simp [add_comm],
    tendsto_add_atTop_iff_nat lStar] at htend_shift

/-- Exact telescoping unbiasedness equivalence:
`estimatorBias (rheeGlynnSingleTerm lStar p L ξ) q μ = 0 ↔ Tendsto a atTop (𝓝 q)`. -/
theorem estimatorBias_rheeGlynnSingleTerm_eq_zero_iff {a : ℕ → ℝ} {q : ℝ} (hL : Measurable L)
    (hp : ∀ k, 0 < p (lStar + k)) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, ξ (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, ξ (lStar + k) ω ∂μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k)) :
    estimatorBias (rheeGlynnSingleTerm lStar p L ξ) q μ = 0 ↔ Tendsto a atTop (𝓝 q) := by
  have ht := tendsto_telescoping_integral_rheeGlynnSingleTerm hL hp hξ_int hfact hfact_abs hsum
    ha0 hasucc
  rw [estimatorBias_apply, sub_eq_zero]
  exact ⟨fun h ↦ h ▸ ht, fun h ↦ tendsto_nhds_unique ht h⟩

/-- Unbiased expectation $\int \widehat{\Theta}\,\mathrm{d}\mu = q$ under telescoping means. -/
theorem integral_rheeGlynnSingleTerm_eq_of_tendsto {a : ℕ → ℝ} {q : ℝ} (hL : Measurable L)
    (hp : ∀ k, 0 < p (lStar + k)) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, ξ (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, ξ (lStar + k) ω ∂μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k))
    (ha_lim : Tendsto a atTop (𝓝 q)) : ∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ = q :=
  tendsto_nhds_unique
    (tendsto_telescoping_integral_rheeGlynnSingleTerm hL hp hξ_int hfact hfact_abs hsum ha0 hasucc)
    ha_lim

/-- Vanishing estimator bias $\mathrm{Bias}(\widehat{\Theta}, q; \mu) = 0$. -/
theorem estimatorBias_rheeGlynnSingleTerm_eq_zero {a : ℕ → ℝ} {q : ℝ} (hL : Measurable L)
    (hp : ∀ k, 0 < p (lStar + k)) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hfact : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, ξ (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, ξ (lStar + k) ω ∂μ)
    (hfact_abs : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, |ξ (lStar + k) ω| ∂μ =
      p (lStar + k) * ∫ ω, |ξ (lStar + k) ω| ∂μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k))
    (ha_lim : Tendsto a atTop (𝓝 q)) : estimatorBias (rheeGlynnSingleTerm lStar p L ξ) q μ = 0 :=
  (estimatorBias_rheeGlynnSingleTerm_eq_zero_iff hL hp hξ_int hfact hfact_abs hsum ha0
    hasucc).mpr ha_lim

/-- Independence corollary for $L^1(\mu)$ integrability of `rheeGlynnSingleTerm`. -/
theorem integrable_rheeGlynnSingleTerm_of_indepFun (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ)) :
    Integrable (rheeGlynnSingleTerm lStar p L ξ) μ :=
  integrable_rheeGlynnSingleTerm hL hp hξ_int (fun k ↦ hprob k ▸
    ((hindep k).comp measurable_id continuous_abs.measurable).setIntegral_preimage_singleton_eq
      hL (hξ_int k).abs.1 (lStar + k)) hsum

/-- Independence corollary for exact telescoping expectation $\int \widehat{\Theta} = q$. -/
theorem integral_rheeGlynnSingleTerm_eq_of_indepFun {a : ℕ → ℝ} {q : ℝ} (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k))
    (ha_lim : Tendsto a atTop (𝓝 q)) : ∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ = q :=
  integral_rheeGlynnSingleTerm_eq_of_tendsto hL hp hξ_int
    (fun k ↦ hprob k ▸ (hindep k).setIntegral_preimage_singleton_eq hL (hξ_int k).1 (lStar + k))
    (fun k ↦ hprob k ▸ ((hindep k).comp measurable_id
      continuous_abs.measurable).setIntegral_preimage_singleton_eq
      hL (hξ_int k).abs.1 (lStar + k))
    hsum ha0 hasucc ha_lim

/-- Independence corollary for vanishing bias $\mathrm{Bias}(\widehat{\Theta}, q; \mu) = 0$. -/
theorem estimatorBias_rheeGlynnSingleTerm_eq_zero_of_indepFun {a : ℕ → ℝ} {q : ℝ}
    (hL : Measurable L) (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k))
    (hp : ∀ k, 0 < p (lStar + k)) (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ)
    (hξ_int : ∀ k, Integrable (ξ (lStar + k)) μ)
    (hsum : Summable (fun k ↦ ∫ ω, |ξ (lStar + k) ω| ∂μ))
    (ha0 : ∫ ω, ξ lStar ω ∂μ = a lStar)
    (hasucc : ∀ k, ∫ ω, ξ (lStar + k + 1) ω ∂μ = a (lStar + k + 1) - a (lStar + k))
    (ha_lim : Tendsto a atTop (𝓝 q)) : estimatorBias (rheeGlynnSingleTerm lStar p L ξ) q μ = 0 := by
  rw [estimatorBias_apply,
    integral_rheeGlynnSingleTerm_eq_of_indepFun hL hprob hp hindep hξ_int hsum ha0 hasucc ha_lim,
    sub_self]

private lemma memLp_two_and_integral_sq_rheeGlynnSingleTerm_aux (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ) :
    (MemLp (rheeGlynnSingleTerm lStar p L ξ) 2 μ ↔
      Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) ∧
    (Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)) →
      ∫ ω, (rheeGlynnSingleTerm lStar p L ξ ω) ^ 2 ∂μ =
        ∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)) := by
  have haesm := aestronglyMeasurable_rheeGlynnSingleTerm (p := p) hL
    fun k ↦ (hξ k).aestronglyMeasurable
  have hsq_eq : (fun ω ↦ (rheeGlynnSingleTerm lStar p L ξ ω) ^ 2) =
      fun ω ↦ if lStar ≤ L ω then (ξ (L ω) ω) ^ 2 / (p (L ω)) ^ 2 else 0 := by
    ext ω; by_cases h : lStar ≤ L ω
    · simp [div_pow, h]
    · simp [rheeGlynnSingleTerm_of_lt (lt_of_not_ge h), h]
  obtain ⟨hiff, hint⟩ := integrable_iff_and_integral_ite_ge (lStar := lStar)
    (fun l ω ↦ (ξ l ω) ^ 2 / (p l) ^ 2) hL fun k ↦ ((hξ k).integrable_sq).div_const _
  have hval : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, (ξ (lStar + k) ω) ^ 2 / (p (lStar + k)) ^ 2 ∂μ =
      (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) := fun k ↦ by
    have hind_sq : IndepFun L (fun ω ↦ (ξ (lStar + k) ω) ^ 2) μ :=
      (hindep k).comp measurable_id (measurable_id.pow_const 2)
    rw [integral_div,
      hind_sq.setIntegral_preimage_singleton_eq hL ((hξ k).integrable_sq).1 (lStar + k),
      hprob k, sq, mul_div_mul_left _ _ (hp k).ne']
  have hdiv_nn : ∀ k ω, 0 ≤ (ξ (lStar + k) ω) ^ 2 / (p (lStar + k)) ^ 2 :=
    fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have habs_val : (fun k ↦ ∫ ω in L ⁻¹' {lStar + k},
      |(ξ (lStar + k) ω) ^ 2 / (p (lStar + k)) ^ 2| ∂μ) =
      fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) := by
    ext k; simp_rw [abs_of_nonneg (hdiv_nn k _), hval k]
  rw [memLp_two_iff_integrable_sq haesm, hsq_eq]
  exact ⟨by simpa [habs_val] using hiff,
    fun hsum ↦ (hint (habs_val.symm ▸ hsum)).trans (by simp_rw [hval])⟩

/-- Exact $L^2(\mu)$ characterization of `ProbabilityTheory.rheeGlynnSingleTerm`. -/
theorem memLp_rheeGlynnSingleTerm_two_iff (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ) :
    MemLp (rheeGlynnSingleTerm lStar p L ξ) 2 μ ↔
      Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)) :=
  (memLp_two_and_integral_sq_rheeGlynnSingleTerm_aux hL hprob hp hindep hξ).1

/-- $L^2(\mu)$ membership of `ProbabilityTheory.rheeGlynnSingleTerm`. -/
theorem memLp_rheeGlynnSingleTerm (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    MemLp (rheeGlynnSingleTerm lStar p L ξ) 2 μ :=
  (memLp_rheeGlynnSingleTerm_two_iff hL hprob hp hindep hξ).mpr hsum

/-- Exact second-moment identity
$\int \widehat{\Theta}^2 = \sum_k p_{l_* + k}^{-1} \int \xi_{l_* + k}^2$. -/
theorem integral_sq_rheeGlynnSingleTerm_eq_tsum (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    ∫ ω, (rheeGlynnSingleTerm lStar p L ξ ω) ^ 2 ∂μ =
      ∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k) :=
  (memLp_two_and_integral_sq_rheeGlynnSingleTerm_aux hL hprob hp hindep hξ).2 hsum

/-- Exact variance formula for `ProbabilityTheory.rheeGlynnSingleTerm` on a probability space. -/
theorem variance_rheeGlynnSingleTerm_eq [IsProbabilityMeasure μ] (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k)) (hp : ∀ k, 0 < p (lStar + k))
    (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k))) :
    variance (rheeGlynnSingleTerm lStar p L ξ) μ =
      (∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)) -
        (∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ) ^ 2 := by
  rw [variance_eq_sub (memLp_rheeGlynnSingleTerm hL hprob hp hindep hξ hsum)]
  simp only [Pi.pow_apply]
  rw [integral_sq_rheeGlynnSingleTerm_eq_tsum hL hprob hp hindep hξ hsum]

/-- MSE and variance identity when `rheeGlynnSingleTerm` has expectation $q$. -/
theorem meanSquaredError_rheeGlynnSingleTerm_eq_variance [IsProbabilityMeasure μ] {q : ℝ}
    (hL : Measurable L) (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k))
    (hp : ∀ k, 0 < p (lStar + k)) (hindep : ∀ k, IndepFun L (ξ (lStar + k)) μ)
    (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hsum : Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)))
    (hmean : ∫ ω, rheeGlynnSingleTerm lStar p L ξ ω ∂μ = q) :
    meanSquaredError (rheeGlynnSingleTerm lStar p L ξ) q μ =
      variance (rheeGlynnSingleTerm lStar p L ξ) μ ∧
    variance (rheeGlynnSingleTerm lStar p L ξ) μ =
      (∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / p (lStar + k)) - q ^ 2 := by
  have hmem := memLp_rheeGlynnSingleTerm hL hprob hp hindep hξ hsum
  refine ⟨?_, by rw [variance_rheeGlynnSingleTerm_eq hL hprob hp hindep hξ hsum, hmean]⟩
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem q, estimatorBias_apply, hmean,
    sub_self, zero_pow two_ne_zero, add_zero]

/-- Unbiasedness of `ProbabilityTheory.mcSampleMean` across $M \ge 1$ replicates. -/
theorem estimatorBias_mcSampleMean_rheeGlynnSingleTerm_eq_zero {M : ℕ}
    {L : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℝ} {q : ℝ} (hM : 1 ≤ M)
    (hint : ∀ j < M, Integrable (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ)
    (hmean : ∀ j < M, ∫ ω, rheeGlynnSingleTerm lStar p (L j) (ξ j) ω ∂μ = q) :
    estimatorBias (fun ω ↦ mcSampleMean M (fun j ↦ rheeGlynnSingleTerm lStar p (L j) (ξ j) ω))
      q μ = 0 := by
  rw [estimatorBias_apply, integral_mcSampleMean_eq hM hint hmean, sub_self]

/-- Exact MSE scaling $\mathrm{MSE} = V / M$ across $M \ge 1$ pairwise independent replicates. -/
theorem meanSquaredError_mcSampleMean_rheeGlynnSingleTerm_eq [IsProbabilityMeasure μ]
    {M : ℕ} {L : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℝ} {q V : ℝ} (hM : 1 ≤ M)
    (hmem : ∀ j < M, MemLp (rheeGlynnSingleTerm lStar p (L j) (ξ j)) 2 μ)
    (hmean : ∀ j < M, ∫ ω, rheeGlynnSingleTerm lStar p (L j) (ξ j) ω ∂μ = q)
    (hvar : ∀ j < M, variance (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ = V)
    (hindep : ∀ i < M, ∀ j < M, i ≠ j →
      IndepFun (rheeGlynnSingleTerm lStar p (L i) (ξ i))
        (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ) :
    meanSquaredError (fun ω ↦ mcSampleMean M (fun j ↦ rheeGlynnSingleTerm lStar p (L j) (ξ j) ω))
      q μ = V / (M : ℝ) := by
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq (memLp_mcSampleMean hmem) q,
    estimatorBias_mcSampleMean_rheeGlynnSingleTerm_eq_zero hM
      (fun j hj ↦ (hmem j hj).integrable one_le_two) hmean,
    zero_pow two_ne_zero, add_zero,
    variance_mcSampleMean_of_cov_eq_zero hM hmem hvar
      (fun i hi j hj hij ↦ (hindep i hi j hj hij).covariance_eq_zero (hmem i hi) (hmem j hj))]

end DisintegrationUnbiasednessAndVariance

/-! ### Shifted geometric cost–variance regimes and fractional-moment tail bounds -/

section CostVarianceRegimes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {lStar : ℕ} {rate β q C_var C_cost : ℝ} {L : Ω → ℕ} {ξ costAt : ℕ → Ω → ℝ}

private lemma summable_and_tsum_integral_sq_div_geometricLevelPMF_aux
    (hrate : 0 < rate) (hrate_lt : rate < 2 * β)
    (hbound : ∀ k, ∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ ≤
      C_var * ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β)) :
    Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) /
      geometricLevelPMF lStar rate (lStar + k)) ∧
    (∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / geometricLevelPMF lStar rate (lStar + k)) ≤
      C_var * ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) /
        ((1 - (2 : ℝ) ^ (-rate)) * (1 - (2 : ℝ) ^ (rate - 2 * β))) := by
  have hratio : ∀ k : ℕ, ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β) /
      geometricLevelPMF lStar rate (lStar + k) =
      (((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) / (1 - (2 : ℝ) ^ (-rate))) *
        ((2 : ℝ) ^ (rate - 2 * β)) ^ k := fun k ↦ by
    have hstep_base : ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) =
        (2 : ℝ) ^ (-(lStar : ℝ) * (2 * β)) := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(lStar : ℤ)), ← Real.rpow_mul zero_le_two]
      push_cast; rfl
    have hstep : ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β) =
        ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) * ((2 : ℝ) ^ (-(2 * β))) ^ k := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(lStar + k : ℤ)), ← Real.rpow_mul zero_le_two,
        hstep_base, ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * β))) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring
    have hpow_div : ((2 : ℝ) ^ (-(2 * β))) ^ k / ((2 : ℝ) ^ (-rate)) ^ k =
        ((2 : ℝ) ^ (rate - 2 * β)) ^ k := by
      rw [← div_pow, ← Real.rpow_sub zero_lt_two]; congr 2; ring
    have h1m : 1 - (2 : ℝ) ^ (-rate) ≠ 0 :=
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hrate))).ne'
    have hpow_ne : ((2 : ℝ) ^ (-rate)) ^ k ≠ 0 :=
      pow_ne_zero k (Real.rpow_pos_of_pos zero_lt_two (-rate)).ne'
    rw [geometricLevelPMF_add, hstep, ← hpow_div]; field_simp [h1m, hpow_ne]
  have hr_nn : 0 ≤ (2 : ℝ) ^ (rate - 2 * β) := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hr_lt : (2 : ℝ) ^ (rate - 2 * β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hhas : HasSum (fun k ↦ (C_var * (((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) /
      (1 - (2 : ℝ) ^ (-rate)))) * ((2 : ℝ) ^ (rate - 2 * β)) ^ k)
      ((C_var * (((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) / (1 - (2 : ℝ) ^ (-rate)))) *
        (1 - (2 : ℝ) ^ (rate - 2 * β))⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hle : ∀ k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / geometricLevelPMF lStar rate (lStar + k) ≤
      (C_var * (((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) / (1 - (2 : ℝ) ^ (-rate)))) *
        ((2 : ℝ) ^ (rate - 2 * β)) ^ k := fun k ↦ by
    calc (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / geometricLevelPMF lStar rate (lStar + k)
        ≤ C_var * (((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β) /
            geometricLevelPMF lStar rate (lStar + k)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hbound k) (geometricLevelPMF_add_pos lStar hrate k).le
      _ = _ := by rw [hratio k, mul_assoc]
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (geometricLevelPMF_add_pos lStar hrate k).le) hle hhas.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hhas.summable).trans_eq ?_⟩
  rw [hhas.tsum_eq, ← div_eq_mul_inv, mul_div_assoc, div_div, ← mul_div_assoc]

/-- Variance-series summability under `geometricLevelPMF` when $0 < r < 2\beta$. -/
theorem summable_integral_sq_div_geometricLevelPMF (hrate : 0 < rate) (hrate_lt : rate < 2 * β)
    (hbound : ∀ k, ∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ ≤
      C_var * ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β)) :
    Summable (fun k ↦ (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) /
      geometricLevelPMF lStar rate (lStar + k)) :=
  (summable_and_tsum_integral_sq_div_geometricLevelPMF_aux hrate hrate_lt hbound).1

/-- Closed-form geometric upper bound on the weighted second-moment series when $0 < r < 2\beta$. -/
theorem tsum_integral_sq_div_geometricLevelPMF_le (hrate : 0 < rate) (hrate_lt : rate < 2 * β)
    (hbound : ∀ k, ∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ ≤
      C_var * ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β)) :
    (∑' k, (∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ) / geometricLevelPMF lStar rate (lStar + k)) ≤
      C_var * ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) /
        ((1 - (2 : ℝ) ^ (-rate)) * (1 - (2 : ℝ) ^ (rate - 2 * β))) :=
  (summable_and_tsum_integral_sq_div_geometricLevelPMF_aux hrate hrate_lt hbound).2

private lemma integrable_and_integral_randomizedLevelCost_of_nonneg {p : ℕ → ℝ} (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = p (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hsum : Summable (fun k ↦ p (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ)) :
    Integrable (randomizedLevelCost lStar costAt L) μ ∧
      ∫ ω, randomizedLevelCost lStar costAt L ω ∂μ =
        ∑' k, p (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ := by
  obtain ⟨hiff, hint⟩ := integrable_iff_and_integral_ite_ge (lStar := lStar) costAt hL hcost_int
  have hval : ∀ k, ∫ ω in L ⁻¹' {lStar + k}, costAt (lStar + k) ω ∂μ =
      p (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ := fun k ↦ by
    rw [(hindep k).setIntegral_preimage_singleton_eq hL (hcost_int k).1 (lStar + k), hprob k]
  have habs : (fun k ↦ ∫ ω in L ⁻¹' {lStar + k}, |costAt (lStar + k) ω| ∂μ) =
      fun k ↦ p (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ := by
    ext k
    rw [integral_congr_ae (ae_restrict_of_ae ((hcost_nn k).mono fun _ hω ↦ abs_of_nonneg hω)),
      hval k]
  have hsum' := habs.symm ▸ hsum
  rw [funext (randomizedLevelCost_def lStar costAt L)]
  exact ⟨hiff.mpr hsum', (hint hsum').trans (by simp_rw [hval])⟩

private lemma integrable_and_integral_randomizedLevelCost_geometricLevelPMF_aux
    (hrate : 1 < rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    Integrable (randomizedLevelCost lStar costAt L) μ ∧
      ∫ ω, randomizedLevelCost lStar costAt L ω ∂μ ≤
        C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate)) / (1 - (2 : ℝ) ^ (1 - rate)) := by
  have hrate0 : 0 < rate := by linarith
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - rate) := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hr_lt : (2 : ℝ) ^ (1 - rate) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hmaj : ∀ k, geometricLevelPMF lStar rate (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ ≤
      (C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate))) *
        ((2 : ℝ) ^ (1 - rate)) ^ k := fun k ↦
    calc geometricLevelPMF lStar rate (lStar + k) * ∫ ω, costAt (lStar + k) ω ∂μ
        ≤ geometricLevelPMF lStar rate (lStar + k) * (C_cost * (2 : ℝ) ^ (lStar + k)) :=
          mul_le_mul_of_nonneg_left (hcost_le k) (geometricLevelPMF_add_pos lStar hrate0 k).le
      _ = (C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate))) *
            (((2 : ℝ) ^ (-rate)) ^ k * (2 : ℝ) ^ k) := by
          rw [geometricLevelPMF_add, pow_add]; ring
      _ = _ := by
          congr 1; rw [← mul_pow]; congr 1
          nth_rw 2 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hhas : HasSum
      (fun k ↦ (C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate))) *
        ((2 : ℝ) ^ (1 - rate)) ^ k)
      ((C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate))) *
        (1 - (2 : ℝ) ^ (1 - rate))⁻¹) := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (geometricLevelPMF_add_pos lStar hrate0 k).le
      (integral_nonneg_of_ae (hcost_nn k))) hmaj hhas.summable
  obtain ⟨hint, heq⟩ := integrable_and_integral_randomizedLevelCost_of_nonneg hL hprob hindep
    hcost_int hcost_nn hsum
  exact ⟨hint, heq.trans_le ((hsum.tsum_le_tsum hmaj hhas.summable).trans_eq
    (by rw [hhas.tsum_eq, div_eq_mul_inv]))⟩

/-- Finite expected cost under `ProbabilityTheory.geometricLevelPMF` when $r > 1$. -/
theorem integrable_randomizedLevelCost_geometricLevelPMF (hrate : 1 < rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    Integrable (randomizedLevelCost lStar costAt L) μ :=
  (integrable_and_integral_randomizedLevelCost_geometricLevelPMF_aux hrate hL hprob hindep
    hcost_int hcost_nn hcost_le).1

/-- Closed-form expected-cost bound under `ProbabilityTheory.geometricLevelPMF` when $r > 1$. -/
theorem integral_randomizedLevelCost_geometricLevelPMF_le (hrate : 1 < rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    ∫ ω, randomizedLevelCost lStar costAt L ω ∂μ ≤
      C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate)) / (1 - (2 : ℝ) ^ (1 - rate)) :=
  (integrable_and_integral_randomizedLevelCost_geometricLevelPMF_aux hrate hL hprob hindep
    hcost_int hcost_nn hcost_le).2

/-- Canonical square-root regime ($1 < r < 2\beta$): simultaneous $L^2(\mu)$ estimator membership
and $L^1(\mu)$ expected-cost bounds. -/
theorem memLp_and_integrable_cost_geometricLevelPMF (hrate : 1 < rate) (hrate_lt : rate < 2 * β)
    (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep_ξ : ∀ k, IndepFun L (ξ (lStar + k)) μ) (hξ : ∀ k, MemLp (ξ (lStar + k)) 2 μ)
    (hvar_le : ∀ k, ∫ ω, (ξ (lStar + k) ω) ^ 2 ∂μ ≤
      C_var * ((2 : ℝ) ^ (-(lStar + k : ℤ))) ^ (2 * β))
    (hindep_cost : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    MemLp (rheeGlynnSingleTerm lStar (geometricLevelPMF lStar rate) L ξ) 2 μ ∧
      Integrable (randomizedLevelCost lStar costAt L) μ ∧
      ∫ ω, (rheeGlynnSingleTerm lStar (geometricLevelPMF lStar rate) L ξ ω) ^ 2 ∂μ ≤
        C_var * ((2 : ℝ) ^ (-(lStar : ℤ))) ^ (2 * β) /
          ((1 - (2 : ℝ) ^ (-rate)) * (1 - (2 : ℝ) ^ (rate - 2 * β))) ∧
      ∫ ω, randomizedLevelCost lStar costAt L ω ∂μ ≤
        C_cost * (2 : ℝ) ^ lStar * (1 - (2 : ℝ) ^ (-rate)) / (1 - (2 : ℝ) ^ (1 - rate)) := by
  have hrate0 : 0 < rate := by linarith
  have hsum_var := summable_integral_sq_div_geometricLevelPMF hrate0 hrate_lt hvar_le
  obtain ⟨hcost1, hcost2⟩ := integrable_and_integral_randomizedLevelCost_geometricLevelPMF_aux
    hrate hL hprob hindep_cost hcost_int hcost_nn hcost_le
  refine ⟨memLp_rheeGlynnSingleTerm hL hprob (geometricLevelPMF_add_pos lStar hrate0)
    hindep_ξ hξ hsum_var, hcost1, ?_, hcost2⟩
  rw [integral_sq_rheeGlynnSingleTerm_eq_tsum hL hprob
    (geometricLevelPMF_add_pos lStar hrate0) hindep_ξ hξ hsum_var]
  exact tsum_integral_sq_div_geometricLevelPMF_le hrate0 hrate_lt hvar_le

/-- Choosing $M = \lceil V / \varepsilon^2 \rceil_+$ gives $M \ge 1$ and
$V / M \le \varepsilon^2$. -/
theorem div_ceil_div_sq_le {V ε : ℝ} (hV : 0 < V) (hε : 0 < ε) :
    1 ≤ ⌈V / ε ^ 2⌉₊ ∧ V / (⌈V / ε ^ 2⌉₊ : ℝ) ≤ ε ^ 2 := by
  have hM : 1 ≤ ⌈V / ε ^ 2⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hV (sq_pos_of_pos hε))).ne'
  refine ⟨hM, (div_le_iff₀ (by exact_mod_cast hM)).mpr ?_⟩
  calc V = (V / ε ^ 2) * ε ^ 2 := (div_mul_cancel₀ V (sq_pos_of_pos hε).ne').symm
    _ ≤ (⌈V / ε ^ 2⌉₊ : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg ε)
    _ = ε ^ 2 * (⌈V / ε ^ 2⌉₊ : ℝ) := mul_comm _ _

/-- Total expected-cost bound for $M = \lceil V / \varepsilon^2 \rceil_+$ replicates. -/
theorem ceil_div_sq_mul_cost_le {V ε E_cost B_cost : ℝ} (hV : 0 ≤ V) (hε : 0 < ε)
    (hE_nn : 0 ≤ E_cost) (hE_le : E_cost ≤ B_cost) :
    (⌈V / ε ^ 2⌉₊ : ℝ) * E_cost ≤ B_cost * (1 + V / ε ^ 2) ∧
      B_cost * (1 + V / ε ^ 2) ≤ (B_cost * max 1 V) * (1 + 1 / ε ^ 2) := by
  have hceil : (⌈V / ε ^ 2⌉₊ : ℝ) ≤ 1 + V / ε ^ 2 := by
    linarith [Nat.ceil_lt_add_one (div_nonneg hV (sq_nonneg ε))]
  refine ⟨(mul_le_mul hceil hE_le hE_nn (by positivity)).trans_eq (mul_comm _ _), ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hE_nn.trans hE_le)
  have hVmax : V / ε ^ 2 ≤ max 1 V * (1 / ε ^ 2) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_right 1 V) (sq_pos_of_pos hε).le
  linarith [le_max_left 1 V]

/-- End-to-end MSE and $\mathcal{O}(1 + \varepsilon^{-2})$ expected-cost guarantee for
`ProbabilityTheory.mcSampleMean` across $M = \lceil V / \varepsilon^2 \rceil_+$ replicates. -/
theorem meanSquaredError_mcSampleMean_ceil_le_and_cost_le [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {L : ℕ → Ω → ℕ} {ξ : ℕ → ℕ → Ω → ℝ}
    {q V ε E_cost B_cost : ℝ} (hV : 0 < V) (hε : 0 < ε)
    (hE_nn : 0 ≤ E_cost) (hE_le : E_cost ≤ B_cost)
    (hmem : ∀ j < ⌈V / ε ^ 2⌉₊, MemLp (rheeGlynnSingleTerm lStar p (L j) (ξ j)) 2 μ)
    (hmean : ∀ j < ⌈V / ε ^ 2⌉₊, ∫ ω, rheeGlynnSingleTerm lStar p (L j) (ξ j) ω ∂μ = q)
    (hvar : ∀ j < ⌈V / ε ^ 2⌉₊, variance (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ ≤ V)
    (hindep : ∀ i < ⌈V / ε ^ 2⌉₊, ∀ j < ⌈V / ε ^ 2⌉₊, i ≠ j →
      IndepFun (rheeGlynnSingleTerm lStar p (L i) (ξ i))
        (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ) :
    meanSquaredError (fun ω ↦ mcSampleMean ⌈V / ε ^ 2⌉₊
      (fun j ↦ rheeGlynnSingleTerm lStar p (L j) (ξ j) ω)) q μ ≤ ε ^ 2 ∧
      (⌈V / ε ^ 2⌉₊ : ℝ) * E_cost ≤ (B_cost * max 1 V) * (1 + 1 / ε ^ 2) := by
  set M := ⌈V / ε ^ 2⌉₊
  obtain ⟨hM1, hVM⟩ := div_ceil_div_sq_le hV hε
  obtain ⟨hc1, hc2⟩ := ceil_div_sq_mul_cost_le hV.le hε hE_nn hE_le
  refine ⟨?_, hc1.trans hc2⟩
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq (memLp_mcSampleMean hmem) q,
    estimatorBias_mcSampleMean_rheeGlynnSingleTerm_eq_zero hM1
      (fun j hj ↦ (hmem j hj).integrable one_le_two) hmean,
    zero_pow two_ne_zero, add_zero]
  have h_eq : (fun ω ↦ mcSampleMean M (fun j ↦ rheeGlynnSingleTerm lStar p (L j) (ξ j) ω)) =
      (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, rheeGlynnSingleTerm lStar p (L j) (ξ j) := by
    ext ω; simp [mcSampleMean_apply, Finset.sum_apply]
  rw [h_eq, variance_smul, IndepFun.variance_sum (fun j hj ↦ hmem j (Finset.mem_range.mp hj))
    (fun i hi j hj hij ↦ hindep i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)]
  have hsum_le : ∑ j ∈ Finset.range M, variance (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ ≤
      (M : ℝ) * V :=
    (Finset.sum_le_sum fun j hj ↦ hvar j (Finset.mem_range.mp hj)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ((M : ℝ)⁻¹) ^ 2 *
        ∑ j ∈ Finset.range M, variance (rheeGlynnSingleTerm lStar p (L j) (ξ j)) μ
      ≤ ((M : ℝ)⁻¹) ^ 2 * ((M : ℝ) * V) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = V / (M : ℝ) := by field_simp [hM_ne]
    _ ≤ ε ^ 2 := hVM

private lemma jensen_rpow_of_nonneg [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hf_int : Integrable f μ) (hf_nn : ∀ᵐ ω ∂μ, 0 ≤ f ω) :
    Integrable (fun ω ↦ (f ω) ^ q) μ ∧ (∀ᵐ ω ∂μ, 0 ≤ (f ω) ^ q) ∧
      ∫ ω, (f ω) ^ q ∂μ ≤ (∫ ω, f ω ∂μ) ^ q := by
  let g : Ω → ℝ := fun ω ↦ max (f ω) 0
  have hgf : g =ᵐ[μ] f := hf_nn.mono fun _ hω ↦ max_eq_left hω
  have hg_int : Integrable g μ := hf_int.congr hgf.symm
  have hgq_eq : (fun ω ↦ (g ω) ^ q) =ᵐ[μ] fun ω ↦ (f ω) ^ q :=
    hf_nn.mono fun _ hω ↦ by simp [g, max_eq_left hω]
  have hgq_int : Integrable (fun ω ↦ (g ω) ^ q) μ := by
    refine ((integrable_const (1 : ℝ)).add hg_int).mono'
      (hg_int.1.aemeasurable.pow_const q).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hg0 : 0 ≤ g ω := le_max_right _ _
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg hg0 q)]
    rcases le_or_gt (g ω) 1 with hle | hgt
    · linarith [Real.rpow_le_one hg0 hle hq0.le]
    · have h2 : (g ω) ^ q ≤ g ω := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hq1.le
      linarith
  have hj : ∫ ω, (g ω) ^ q ∂μ ≤ (∫ ω, g ω ∂μ) ^ q :=
    (Real.strictConcaveOn_rpow hq0 hq1).concaveOn.le_map_integral
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le) isClosed_Ici
      (ae_of_all _ fun _ ↦ le_max_right _ _) hg_int hgq_int
  refine ⟨hgq_int.congr hgq_eq, hf_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q, ?_⟩
  calc ∫ ω, (f ω) ^ q ∂μ = ∫ ω, (g ω) ^ q ∂μ := integral_congr_ae hgq_eq.symm
    _ ≤ (∫ ω, g ω ∂μ) ^ q := hj
    _ = (∫ ω, f ω ∂μ) ^ q := by rw [integral_congr_ae hgf]

private lemma integrable_and_integral_randomizedLevelCost_rpow_aux [IsProbabilityMeasure μ]
    (hrate : 0 < rate) (hq0 : 0 < q) (hq_lt : q < min 1 rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    Integrable (fun ω ↦ (randomizedLevelCost lStar costAt L ω) ^ q) μ ∧
      ∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ ≤
        C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate)) /
          (1 - (2 : ℝ) ^ (q - rate)) := by
  have hq1 : q < 1 := (lt_min_iff.mp hq_lt).1
  have hqr : q < rate := (lt_min_iff.mp hq_lt).2
  have hC_nn : 0 ≤ C_cost := nonneg_of_mul_nonneg_left
    ((integral_nonneg_of_ae (hcost_nn 0)).trans (by simpa using hcost_le 0))
    (pow_pos zero_lt_two lStar)
  have hjen := fun k ↦ jensen_rpow_of_nonneg hq0 hq1 (hcost_int k) (hcost_nn k)
  let costQ : ℕ → Ω → ℝ := fun l ω ↦ (costAt l ω) ^ q
  have h_eq : (fun ω ↦ (randomizedLevelCost lStar costAt L ω) ^ q) =
      randomizedLevelCost lStar costQ L := by
    ext ω; by_cases h : lStar ≤ L ω
    · rw [randomizedLevelCost_of_le h, randomizedLevelCost_of_le h]
    · rw [randomizedLevelCost_of_lt (lt_of_not_ge h), randomizedLevelCost_of_lt (lt_of_not_ge h),
        Real.zero_rpow hq0.ne']
  rw [h_eq]
  have hr_nn : 0 ≤ (2 : ℝ) ^ (q - rate) := (Real.rpow_pos_of_pos zero_lt_two _).le
  have hr_lt : (2 : ℝ) ^ (q - rate) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hmaj : ∀ k, geometricLevelPMF lStar rate (lStar + k) * ∫ ω, costQ (lStar + k) ω ∂μ ≤
      (C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate))) *
        ((2 : ℝ) ^ (q - rate)) ^ k := fun k ↦ by
    have hpow_le : ∫ ω, costQ (lStar + k) ω ∂μ ≤
        C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * ((2 : ℝ) ^ q) ^ k :=
      ((hjen k).2.2.trans (Real.rpow_le_rpow (integral_nonneg_of_ae (hcost_nn k))
        (hcost_le k) hq0.le)).trans_eq (by
          rw [pow_add, Real.mul_rpow hC_nn (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
            ← Real.rpow_natCast ((2 : ℝ) ^ q) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm q (k : ℝ)])
    calc geometricLevelPMF lStar rate (lStar + k) * ∫ ω, costQ (lStar + k) ω ∂μ
        ≤ geometricLevelPMF lStar rate (lStar + k) *
            (C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * ((2 : ℝ) ^ q) ^ k) :=
          mul_le_mul_of_nonneg_left hpow_le (geometricLevelPMF_add_pos lStar hrate k).le
      _ = (C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate))) *
            (((2 : ℝ) ^ (-rate)) ^ k * ((2 : ℝ) ^ q) ^ k) := by
          rw [geometricLevelPMF_add]; ring
      _ = _ := by congr 1; rw [← mul_pow]; congr 1; rw [← Real.rpow_add zero_lt_two]; ring_nf
  have hhas : HasSum
      (fun k ↦ (C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate))) *
        ((2 : ℝ) ^ (q - rate)) ^ k)
      ((C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate))) *
        (1 - (2 : ℝ) ^ (q - rate))⁻¹) := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have hsum := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (geometricLevelPMF_add_pos lStar hrate k).le
      (integral_nonneg_of_ae (hjen k).2.1)) hmaj hhas.summable
  have hindep_q : ∀ k, IndepFun L (costQ (lStar + k)) μ := fun k ↦
    (hindep k).comp measurable_id (measurable_id.pow_const q)
  obtain ⟨hint, heq⟩ := integrable_and_integral_randomizedLevelCost_of_nonneg hL hprob hindep_q
    (fun k ↦ (hjen k).1) (fun k ↦ (hjen k).2.1) hsum
  exact ⟨hint, heq.trans_le ((hsum.tsum_le_tsum hmaj hhas.summable).trans_eq
    (by rw [hhas.tsum_eq, div_eq_mul_inv]))⟩

/-- Subcritical fractional-moment integrability ($0 < r$, $0 < q < \min(1, r)$). -/
theorem integrable_randomizedLevelCost_rpow_geometricLevelPMF [IsProbabilityMeasure μ]
    (hrate : 0 < rate) (hq0 : 0 < q) (hq_lt : q < min 1 rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    Integrable (fun ω ↦ (randomizedLevelCost lStar costAt L ω) ^ q) μ :=
  (integrable_and_integral_randomizedLevelCost_rpow_aux hrate hq0 hq_lt hL hprob hindep
    hcost_int hcost_nn hcost_le).1

/-- Closed-form fractional $q$-th moment upper bound ($0 < r$, $0 < q < \min(1, r)$). -/
theorem integral_randomizedLevelCost_rpow_geometricLevelPMF_le [IsProbabilityMeasure μ]
    (hrate : 0 < rate) (hq0 : 0 < q) (hq_lt : q < min 1 rate) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    ∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ ≤
      C_cost ^ q * ((2 : ℝ) ^ lStar) ^ q * (1 - (2 : ℝ) ^ (-rate)) /
        (1 - (2 : ℝ) ^ (q - rate)) :=
  (integrable_and_integral_randomizedLevelCost_rpow_aux hrate hq0 hq_lt hL hprob hindep
    hcost_int hcost_nn hcost_le).2

/-- Polynomial Markov tail bound $\mu_{\mathbb{R}}(\{\mathcal{C}_{l_*}(c, L) > K\}) \le
K^{-q} \int_\Omega \mathcal{C}_{l_*}(c, L)^q\,\mathrm{d}\mu$. -/
theorem measureReal_gt_randomizedLevelCost_le {K : ℝ} (hq : 0 < q)
    (hK : 0 < K) (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hint_q : Integrable (fun ω ↦ (randomizedLevelCost lStar costAt L ω) ^ q) μ) :
    μ.real {ω | K < randomizedLevelCost lStar costAt L ω} ≤
      (∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ) / K ^ q := by
  have hC_nn : ∀ᵐ ω ∂μ, 0 ≤ randomizedLevelCost lStar costAt L ω := by
    filter_upwards [ae_all_iff.mpr hcost_nn] with _ hω using randomizedLevelCost_nonneg hω
  have hKq_pos : 0 < K ^ q := Real.rpow_pos_of_pos hK q
  have hsub : {ω | K < randomizedLevelCost lStar costAt L ω} ⊆
      {ω | ENNReal.ofReal (K ^ q) ≤ ‖(randomizedLevelCost lStar costAt L ω) ^ q‖ₑ} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hK.le hω.le hq.le).trans (le_abs_self _))
  have hmarkov : ENNReal.ofReal (K ^ q) * μ {ω | K < randomizedLevelCost lStar costAt L ω} ≤
      ENNReal.ofReal (∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ) :=
    calc ENNReal.ofReal (K ^ q) * μ {ω | K < randomizedLevelCost lStar costAt L ω}
        ≤ ENNReal.ofReal (K ^ q) *
            μ {ω | ENNReal.ofReal (K ^ q) ≤ ‖(randomizedLevelCost lStar costAt L ω) ^ q‖ₑ} := by
          gcongr
      _ ≤ ∫⁻ ω, ‖(randomizedLevelCost lStar costAt L ω) ^ q‖ₑ ∂μ :=
          mul_meas_ge_le_lintegral₀ hint_q.1.eNorm (ENNReal.ofReal (K ^ q))
      _ = ENNReal.ofReal (∫ ω, ‖(randomizedLevelCost lStar costAt L ω) ^ q‖ ∂μ) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hint_q).symm
      _ = ENNReal.ofReal (∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ) := by
          congr 1; exact integral_congr_ae
            (hC_nn.mono fun _ hω ↦ Real.norm_of_nonneg (Real.rpow_nonneg hω q))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  have hMq_nn : 0 ≤ ∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q ∂μ :=
    integral_nonneg_of_ae (hC_nn.mono fun _ hω ↦ Real.rpow_nonneg hω q)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hKq_pos.le, ← measureReal_def,
    ENNReal.toReal_ofReal hMq_nn] at hreal
  exact (le_div_iff₀ hKq_pos).mpr (by linarith)

/-- High-probability finite cost in the general variance-convergent regime ($0 < r < 2\beta$):
for every $\delta > 0$, $\exists K > 0$,
$\mu_{\mathbb{R}}(\{\mathcal{C}_{l_*}(c, L) > K\}) \le \delta$. -/
theorem exists_measureReal_gt_randomizedLevelCost_le [IsProbabilityMeasure μ] {δ : ℝ}
    (hrate : 0 < rate) (hδ : 0 < δ) (hL : Measurable L)
    (hprob : ∀ k, μ.real (L ⁻¹' {lStar + k}) = geometricLevelPMF lStar rate (lStar + k))
    (hindep : ∀ k, IndepFun L (costAt (lStar + k)) μ)
    (hcost_int : ∀ k, Integrable (costAt (lStar + k)) μ)
    (hcost_nn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ costAt (lStar + k) ω)
    (hcost_le : ∀ k, ∫ ω, costAt (lStar + k) ω ∂μ ≤ C_cost * (2 : ℝ) ^ (lStar + k)) :
    ∃ K > 0, μ.real {ω | K < randomizedLevelCost lStar costAt L ω} ≤ δ := by
  let q0 : ℝ := min 1 rate / 2
  have hmin : 0 < min 1 rate := lt_min zero_lt_one hrate
  have hq0 : 0 < q0 := half_pos hmin
  have hint_q := integrable_randomizedLevelCost_rpow_geometricLevelPMF hrate hq0
    (half_lt_self hmin) hL hprob hindep hcost_int hcost_nn hcost_le
  let Mq : ℝ := ∫ ω, (randomizedLevelCost lStar costAt L ω) ^ q0 ∂μ
  have hMq_nn : 0 ≤ Mq := integral_nonneg_of_ae <| by
    filter_upwards [ae_all_iff.mpr hcost_nn] with _ hω
    exact Real.rpow_nonneg (randomizedLevelCost_nonneg hω) q0
  have hbase : 0 < (Mq + 1) / δ := div_pos (by linarith) hδ
  refine ⟨((Mq + 1) / δ) ^ (1 / q0), Real.rpow_pos_of_pos hbase _, ?_⟩
  have hKq : (((Mq + 1) / δ) ^ (1 / q0)) ^ q0 = (Mq + 1) / δ := by
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
  calc μ.real {ω | ((Mq + 1) / δ) ^ (1 / q0) < randomizedLevelCost lStar costAt L ω}
      ≤ Mq / (((Mq + 1) / δ) ^ (1 / q0)) ^ q0 :=
        measureReal_gt_randomizedLevelCost_le hq0 (Real.rpow_pos_of_pos hbase _) hcost_nn hint_q
    _ = Mq * δ / (Mq + 1) := by rw [hKq, div_div_eq_mul_div]
    _ ≤ δ := (div_le_iff₀ (by linarith)).mpr (by nlinarith)

end CostVarianceRegimes

/-! ### Nontrivial product-geometric witness and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

/-- Canonical geometric parameter $p_0 = 3 / 4 \in [0, 1]$ matching `geometricLevelPMF 0 2`. -/
noncomputable def rheeGlynnWitnessProb : unitInterval := ⟨3 / 4, by norm_num⟩

/-- Product geometric probability measure on the nontrivial space $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def rheeGlynnWitnessMeasure : Measure (ℕ × ℕ) :=
  (geometricMeasure rheeGlynnWitnessProb).prod (geometricMeasure rheeGlynnWitnessProb)

private instance : IsProbabilityMeasure rheeGlynnWitnessMeasure := by
  unfold rheeGlynnWitnessMeasure; infer_instance

/-- Level-increment family $\xi_k(n, m) = \delta_k \cdot (4 / 3) \mathbf{1}_{\{m = 0\}}$ for
$a_k = 1 - (1 / 4)^{k + 1} \to 1$ on $\mathbb{N} \times \mathbb{N}$. -/
noncomputable def rheeGlynnWitnessIncrement (k : ℕ) (ω : ℕ × ℕ) : ℝ :=
  (if k = 0 then (3 / 4 : ℝ) else (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) *
    (if ω.2 = 0 then (4 / 3 : ℝ) else 0)

/-- Level-cost family $c_k(n, m) = 2^k \cdot (4 / 3) \mathbf{1}_{\{m = 0\}}$. -/
noncomputable def rheeGlynnWitnessCost (k : ℕ) (ω : ℕ × ℕ) : ℝ :=
  (2 : ℝ) ^ k * (if ω.2 = 0 then (4 / 3 : ℝ) else 0)

private lemma rheeGlynnWitnessProb_ne_zero : rheeGlynnWitnessProb ≠ 0 := fun h ↦ by
  have hval := congr_arg Subtype.val h; norm_num [rheeGlynnWitnessProb] at hval

private lemma geometricMeasure_rheeGlynnWitnessProb_eq_geometricLevelPMF (k : ℕ) :
    (geometricMeasure rheeGlynnWitnessProb).real {k} = geometricLevelPMF 0 2 k := by
  rw [geometricMeasure_real_singleton rheeGlynnWitnessProb_ne_zero,
    show k = 0 + k by omega, geometricLevelPMF_add]
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  rw [h2]; simp only [rheeGlynnWitnessProb, zero_add]; ring

private lemma rheeGlynnWitnessMeasure_fst_singleton (k : ℕ) :
    rheeGlynnWitnessMeasure.real (Prod.fst ⁻¹' {k}) = geometricLevelPMF 0 2 k := by
  have hpre : (Prod.fst ⁻¹' ({k} : Set ℕ) : Set (ℕ × ℕ)) = ({k} : Set ℕ) ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  rw [measureReal_def, hpre, rheeGlynnWitnessMeasure, Measure.prod_prod, measure_univ, mul_one,
    ← measureReal_def, geometricMeasure_rheeGlynnWitnessProb_eq_geometricLevelPMF]

private lemma integral_rheeGlynnWitnessAux :
    (∫ ω, (if ω.2 = 0 then (4 / 3 : ℝ) else 0) ∂rheeGlynnWitnessMeasure) = 1 ∧
      (∫ ω, (if ω.2 = 0 then (4 / 3 : ℝ) else 0) ^ 2 ∂rheeGlynnWitnessMeasure) = 4 / 3 := by
  have hmeas0 : rheeGlynnWitnessMeasure.real (Set.univ ×ˢ ({0} : Set ℕ)) = 3 / 4 := by
    rw [measureReal_def, rheeGlynnWitnessMeasure, Measure.prod_prod, measure_univ, one_mul,
      ← measureReal_def, geometricMeasure_real_singleton rheeGlynnWitnessProb_ne_zero]
    simp [rheeGlynnWitnessProb]
  have hind1 : (fun ω : ℕ × ℕ ↦ if ω.2 = 0 then (4 / 3 : ℝ) else 0) =
      (Set.univ ×ˢ ({0} : Set ℕ)).indicator (fun _ ↦ (4 / 3 : ℝ)) := by
    ext ⟨n, m⟩; by_cases hm : m = 0 <;> simp [hm]
  have hind2 : (fun ω : ℕ × ℕ ↦ (if ω.2 = 0 then (4 / 3 : ℝ) else 0) ^ 2) =
      (Set.univ ×ˢ ({0} : Set ℕ)).indicator (fun _ ↦ (16 / 9 : ℝ)) := by
    ext ⟨n, m⟩; by_cases hm : m = 0 <;> simp [hm]; norm_num
  have hset : MeasurableSet (Set.univ ×ˢ ({0} : Set ℕ) : Set (ℕ × ℕ)) :=
    MeasurableSet.univ.prod (measurableSet_singleton 0)
  exact ⟨by rw [hind1, integral_indicator hset, setIntegral_const, hmeas0, smul_eq_mul]; norm_num,
    by rw [hind2, integral_indicator hset, setIntegral_const, hmeas0, smul_eq_mul]; norm_num⟩

private lemma memLp_rheeGlynnWitnessIndicator :
    MemLp (fun ω : ℕ × ℕ ↦ if ω.2 = 0 then (4 / 3 : ℝ) else 0) 2 rheeGlynnWitnessMeasure := by
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (4 / 3)
    (ae_of_all _ fun ω ↦ ?_)
  by_cases h : ω.2 = 0
  · simp [h]
  · simp [h]; norm_num

private lemma rheeGlynnWitness_telescoping :
    let a : ℕ → ℝ := fun k ↦ 1 - (1 / 4 : ℝ) ^ (k + 1)
    (∫ ω, rheeGlynnWitnessIncrement 0 ω ∂rheeGlynnWitnessMeasure = a 0) ∧
      (∀ k, ∫ ω, rheeGlynnWitnessIncrement (k + 1) ω ∂rheeGlynnWitnessMeasure =
        a (k + 1) - a k) ∧
      Tendsto a atTop (𝓝 1) := by
  intro a
  obtain ⟨haux1, _⟩ := integral_rheeGlynnWitnessAux
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · rw [show rheeGlynnWitnessIncrement 0 =
      fun ω : ℕ × ℕ ↦ (3 / 4 : ℝ) * (if ω.2 = 0 then (4 / 3 : ℝ) else 0) from rfl,
      integral_const_mul, haux1]; norm_num [a]
  · rw [show rheeGlynnWitnessIncrement (k + 1) =
      fun ω : ℕ × ℕ ↦ ((3 / 16 : ℝ) * (1 / 4 : ℝ) ^ k) * (if ω.2 = 0 then (4 / 3 : ℝ) else 0)
      from rfl, integral_const_mul, haux1]; simp only [mul_one, a]; ring
  · have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [a] using tendsto_const_nhds.sub hpow0

/-- Active `[Nontrivial]` witness on $\Omega = \mathbb{N} \times \mathbb{N}$ satisfying all
independence, telescoping, $L^2$-variance, and expected-cost hypotheses. -/
theorem rheeGlynnWitness_unbiased_memLp_and_cost :
    Nontrivial (ℕ × ℕ) ∧
      (∀ k, IndepFun Prod.fst (rheeGlynnWitnessIncrement k) rheeGlynnWitnessMeasure) ∧
      estimatorBias
        (rheeGlynnSingleTerm 0 (geometricLevelPMF 0 2) Prod.fst rheeGlynnWitnessIncrement)
        1 rheeGlynnWitnessMeasure = 0 ∧
      MemLp (rheeGlynnSingleTerm 0 (geometricLevelPMF 0 2) Prod.fst rheeGlynnWitnessIncrement)
        2 rheeGlynnWitnessMeasure ∧
      Integrable (randomizedLevelCost 0 rheeGlynnWitnessCost Prod.fst) rheeGlynnWitnessMeasure ∧
      ∫ ω, randomizedLevelCost 0 rheeGlynnWitnessCost Prod.fst ω ∂rheeGlynnWitnessMeasure =
        3 / 2 := by
  have hindep_ξ : ∀ k, IndepFun Prod.fst (rheeGlynnWitnessIncrement k) rheeGlynnWitnessMeasure :=
    fun k ↦ indepFun_prod (X := id)
      (Y := fun m ↦ (if k = 0 then (3 / 4 : ℝ) else (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ (k - 1)) *
        (if m = 0 then (4 / 3 : ℝ) else 0)) measurable_id (measurable_of_countable _)
  have hindep_c : ∀ k, IndepFun Prod.fst (rheeGlynnWitnessCost k) rheeGlynnWitnessMeasure :=
    fun k ↦ indepFun_prod (X := id)
      (Y := fun m ↦ (2 : ℝ) ^ k * (if m = 0 then (4 / 3 : ℝ) else 0))
      measurable_id (measurable_of_countable _)
  have hprob : ∀ k, rheeGlynnWitnessMeasure.real (Prod.fst ⁻¹' {0 + k}) =
      geometricLevelPMF 0 2 (0 + k) := fun k ↦ by
    simpa using rheeGlynnWitnessMeasure_fst_singleton k
  obtain ⟨haux1, haux2⟩ := integral_rheeGlynnWitnessAux
  have hξ_L2 : ∀ k, MemLp (rheeGlynnWitnessIncrement (0 + k)) 2 rheeGlynnWitnessMeasure :=
    fun k ↦ by rw [zero_add]; exact memLp_rheeGlynnWitnessIndicator.const_mul _
  have hvar_le : ∀ k, ∫ ω, (rheeGlynnWitnessIncrement (0 + k) ω) ^ 2 ∂rheeGlynnWitnessMeasure ≤
      (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(0 + k : ℤ))) ^ (2 * (2 : ℝ)) := fun k ↦ by
    simp only [zero_add, rheeGlynnWitnessIncrement, mul_pow, integral_const_mul, haux2]
    have hstep : ((2 : ℝ) ^ (-(k : ℤ))) ^ (2 * (2 : ℝ)) = (1 / 16 : ℝ) ^ k := by
      rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_mul zero_le_two,
        Int.cast_neg, Int.cast_natCast, show -(k : ℝ) * (2 * 2) = (-4 : ℝ) * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
      congr 1; rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hstep]
    rcases k with _ | m
    · norm_num
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : ((1 / 4 : ℝ) ^ m) ^ 2 = (1 / 16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc ((3 / 16 : ℝ) * (1 / 4) ^ m) ^ 2 * (4 / 3)
          = (3 / 64) * (1 / 16) ^ m := by rw [mul_pow, hpow]; ring
        _ ≤ (1 / 12) * (1 / 16) ^ m := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) m]
        _ = (4 / 3) * (1 / 16) ^ (m + 1) := by rw [pow_succ]; ring
  have hsum_L2 := summable_integral_sq_div_geometricLevelPMF (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 2 * 2) hvar_le
  have hmem_L2 := memLp_rheeGlynnSingleTerm measurable_fst hprob
    (geometricLevelPMF_add_pos 0 (by norm_num)) (fun k ↦ by simpa using hindep_ξ k) hξ_L2 hsum_L2
  have hsum_L1 := summable_integral_abs_of_summable_integral_sq_div
    (geometricLevelPMF_add_pos 0 (by norm_num)) (hasSum_geometricLevelPMF_add 0 (by norm_num))
    hξ_L2 hsum_L2
  obtain ⟨ha0, hasucc, ha_lim⟩ := rheeGlynnWitness_telescoping
  have hbias := estimatorBias_rheeGlynnSingleTerm_eq_zero_of_indepFun measurable_fst hprob
    (geometricLevelPMF_add_pos 0 (by norm_num)) (fun k ↦ by simpa using hindep_ξ k)
    (fun k ↦ (hξ_L2 k).integrable one_le_two) hsum_L1 ha0
    (fun k ↦ by simpa only [zero_add] using hasucc k) ha_lim
  have hcost_int : ∀ k, Integrable (rheeGlynnWitnessCost (0 + k)) rheeGlynnWitnessMeasure :=
    fun k ↦ by
      rw [zero_add]; exact (memLp_rheeGlynnWitnessIndicator.integrable one_le_two).const_mul _
  have hcost_nn : ∀ k, ∀ᵐ ω ∂rheeGlynnWitnessMeasure, 0 ≤ rheeGlynnWitnessCost (0 + k) ω := by
    intro k; refine ae_of_all _ fun ω ↦ mul_nonneg (by positivity) ?_
    by_cases h : ω.2 = 0
    · simp [h]; norm_num
    · simp [h]
  have hcost_mean : ∀ k, ∫ ω, rheeGlynnWitnessCost (0 + k) ω ∂rheeGlynnWitnessMeasure =
      (2 : ℝ) ^ k := fun k ↦ by
    rw [zero_add, show rheeGlynnWitnessCost k =
      fun ω : ℕ × ℕ ↦ (2 : ℝ) ^ k * (if ω.2 = 0 then (4 / 3 : ℝ) else 0) from rfl,
      integral_const_mul, haux1, mul_one]
  have hhas_cost : HasSum (fun k ↦ geometricLevelPMF 0 2 (0 + k) *
      ∫ ω, rheeGlynnWitnessCost (0 + k) ω ∂rheeGlynnWitnessMeasure) (3 / 2) := by
    have hterm : (fun k ↦ geometricLevelPMF 0 2 (0 + k) *
        ∫ ω, rheeGlynnWitnessCost (0 + k) ω ∂rheeGlynnWitnessMeasure) =
        fun k ↦ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [hcost_mean, geometricLevelPMF_add]
      have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      rw [h2, mul_assoc, ← mul_pow]; norm_num
    rw [hterm, show (3 / 2 : ℝ) = (3 / 4 : ℝ) * (1 - 1 / 2)⁻¹ by norm_num]
    exact (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4)
  have hcost_res := integrable_and_integral_randomizedLevelCost_of_nonneg measurable_fst hprob
    (fun k ↦ by simpa using hindep_c k) hcost_int hcost_nn hhas_cost.summable
  exact ⟨⟨(0, 0), (0, 1), by simp⟩, hindep_ξ, hbias, hmem_L2, hcost_res.1,
    hcost_res.2.trans hhas_cost.tsum_eq⟩

/-- Sharpness of the asymptotic limit hypothesis $\lim_{l \to \infty} a_l = q$: dropping
`Tendsto a atTop (𝓝 0)` produces strictly nonzero bias `estimatorBias = 1 ≠ 0`. -/
theorem rheeGlynnWitness_sharpness_not_tendsto :
    let a : ℕ → ℝ := fun k ↦ 1 - (1 / 4 : ℝ) ^ (k + 1)
    (∫ ω, rheeGlynnWitnessIncrement 0 ω ∂rheeGlynnWitnessMeasure = a 0) ∧
      (∀ k, ∫ ω, rheeGlynnWitnessIncrement (k + 1) ω ∂rheeGlynnWitnessMeasure =
        a (k + 1) - a k) ∧
      ¬ Tendsto a atTop (𝓝 0) ∧
      estimatorBias
        (rheeGlynnSingleTerm 0 (geometricLevelPMF 0 2) Prod.fst rheeGlynnWitnessIncrement)
        0 rheeGlynnWitnessMeasure = 1 := by
  intro a
  obtain ⟨ha0, hasucc, ha_lim1⟩ := rheeGlynnWitness_telescoping
  obtain ⟨_, _, hbias1, _, _, _⟩ := rheeGlynnWitness_unbiased_memLp_and_cost
  rw [estimatorBias_apply, sub_eq_zero] at hbias1
  refine ⟨ha0, hasucc, fun h0 ↦ one_ne_zero (tendsto_nhds_unique ha_lim1 h0), ?_⟩
  rw [estimatorBias_apply, hbias1, sub_zero]

/-- Sharpness of $L^1$ increment summability: bounded alternating $\xi_k(\omega) = (-1)^k$ on
$\Omega = \mathbb{N}$ under `geometricMeasure rheeGlynnWitnessProb` fails to be integrable. -/
theorem not_integrable_rheeGlynnSingleTerm_alternating :
    let μ := geometricMeasure rheeGlynnWitnessProb
    let ξ : ℕ → ℕ → ℝ := fun k _ ↦ (-1 : ℝ) ^ k
    Nontrivial ℕ ∧ (∀ k ω, |ξ k ω| = 1) ∧ (∀ k, MemLp (ξ k) 2 μ) ∧
      (∀ k, IndepFun (id : ℕ → ℕ) (ξ k) μ) ∧
      ¬ Summable (fun k ↦ ∫ ω, |ξ k ω| ∂μ) ∧
      ¬ Integrable (rheeGlynnSingleTerm 0 (geometricLevelPMF 0 2) id ξ) μ := by
  intro μ ξ
  have habs : ∀ k ω, |ξ k ω| = 1 := fun k _ ↦ by simp [ξ]
  have hL2 : ∀ k, MemLp (ξ k) 2 μ := fun k ↦ memLp_const ((-1 : ℝ) ^ k)
  have hindep : ∀ k, IndepFun (id : ℕ → ℕ) (ξ k) μ := fun k ↦
    indepFun_const_right (id : ℕ → ℕ) ((-1 : ℝ) ^ k)
  have hnot_sum : ¬ Summable (fun k ↦ ∫ ω, |ξ k ω| ∂μ) := by
    simp_rw [habs, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact fun h ↦ zero_ne_one (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds)
  have hfact_abs : ∀ k, ∫ ω in (id : ℕ → ℕ) ⁻¹' {0 + k}, |ξ (0 + k) ω| ∂μ =
      geometricLevelPMF 0 2 (0 + k) * ∫ ω, |ξ (0 + k) ω| ∂μ := fun k ↦ by
    rw [← geometricMeasure_rheeGlynnWitnessProb_eq_geometricLevelPMF (0 + k)]
    exact ((hindep (0 + k)).comp measurable_id
      continuous_abs.measurable).setIntegral_preimage_singleton_eq
      measurable_id ((hL2 (0 + k)).integrable one_le_two).abs.1 (0 + k)
  have hnot_int : ¬ Integrable (rheeGlynnSingleTerm 0 (geometricLevelPMF 0 2) id ξ) μ := by
    rw [integrable_rheeGlynnSingleTerm_iff measurable_id
      (geometricLevelPMF_add_pos 0 (by norm_num))
      (fun k ↦ (hL2 (0 + k)).integrable one_le_two) hfact_abs]
    simpa using hnot_sum
  exact ⟨inferInstance, habs, hL2, hindep, hnot_sum, hnot_int⟩

end WitnessesAndSharpness

end ProbabilityTheory
