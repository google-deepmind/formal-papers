module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Inverse Binomial Estimators of Odds and Log Odds

Given independent inverse binomial (negative binomial) failure counts drawn from Bernoulli trials
with success probability `p ∈ (0, 1)` and complementary probability `1 - p`, this module develops,
under standard Lean axioms, unbiased point estimators of the odds `p / (1 - p)` and log odds
`log (p / (1 - p))` together with exact reciprocal and harmonic negative-binomial moment
identities and sharp relative-variance and variance bounds:

* `ibsOddsEstimator` and `ibsOddsEstimatorTrials`: the unbiased inverse-binomial estimator of
  `p / (1 - p)` from failure counts `(k₁, k₂)` under shape pair `(r + 1, r - 1)` (or total trial
  counts `(v₁, v₂)`), with `L²` integrability, unbiasedness, positivity of variance, and tight
  relative-variance bound `< (1 / (r - 1)) * (1 - p(1 - p) / (r - 1 + 2p)) < 1 / (r - 1)`.
* `ibsLogOddsEstimator`, `ibsLogOddsEstimatorTrials`, and `ibsLogOddsVarBound`: the harmonic-number
  unbiased estimator `-H_{r - 1 + k₁} + H_{r - 1 + k₂}` of `log (p / (1 - p))` under shape pair
  `(r, r)`, with `L²` integrability, unbiasedness, positivity of variance, and tight variance bound
  `< ibsLogOddsVarBound r p < 1 / (r - 5 / 4)`.
* Core negative-binomial reciprocal and harmonic moment theorems on
  `TauCeti.Probability.negativeBinomialMeasure`:
  `integral_inv_add_negativeBinomialMeasure`, `integral_sq_inv_add_negativeBinomialMeasure_lt`,
  `integral_harmonic_add_negativeBinomialMeasure`, and
  `variance_harmonic_add_negativeBinomialMeasure_add_lt`.

## References

* J. B. S. Haldane (1945), *On a method of estimating frequencies*, Biometrika 33(3), 222–225.
* E. L. Lehmann and G. Casella (1998), *Theory of Point Estimation*, 2nd ed., Springer, Chapter 2.
* L. Mendo (2025), *Estimating odds and log odds with guaranteed accuracy*, Statistical Papers
  66(1), 1–17.
* Luis Mendo, *Efficient estimation of relative risk, odds ratio and their logarithms for rare
  events*, arXiv:2604.04278 (2026) (source licensed under CC BY 4.0).

## Main declarations

* `ProbabilityTheory.ibsOddsEstimator`, `ProbabilityTheory.ibsOddsEstimatorTrials`,
  `ProbabilityTheory.ibsLogOddsEstimator`, `ProbabilityTheory.ibsLogOddsEstimatorTrials`,
  `ProbabilityTheory.ibsLogOddsVarBound`.
* `ProbabilityTheory.integral_inv_add_negativeBinomialMeasure`,
  `ProbabilityTheory.integral_sq_inv_add_negativeBinomialMeasure_lt`,
  `ProbabilityTheory.integral_harmonic_add_negativeBinomialMeasure`,
  `ProbabilityTheory.variance_harmonic_add_negativeBinomialMeasure_add_lt`.
* `ProbabilityTheory.memLp_ibsOddsEstimator`, `ProbabilityTheory.integral_ibsOddsEstimator`,
  `ProbabilityTheory.variance_ibsOddsEstimator_pos`,
  `ProbabilityTheory.variance_ibsOddsEstimator_div_sq_lt`,
  `ProbabilityTheory.variance_ibsOddsEstimator_div_sq_le`,
  `ProbabilityTheory.variance_ibsOddsEstimator_div_sq_lt_inv_sub_one`.
* `ProbabilityTheory.memLp_ibsLogOddsEstimator`,
  `ProbabilityTheory.integral_ibsLogOddsEstimator`,
  `ProbabilityTheory.variance_ibsLogOddsEstimator_pos`,
  `ProbabilityTheory.variance_ibsLogOddsEstimator_lt`,
  `ProbabilityTheory.ibsLogOddsVarBound_lt_inv_sub`,
  `ProbabilityTheory.variance_ibsLogOddsEstimator_lt_inv_sub`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Inverse-binomial odds and log-odds estimators -/

/-- The inverse-binomial odds estimator in failure-count coordinates `(k₁, k₂)` for shape
parameter `r`: `r (r - 1 + k₂) / ((r - 1)(r + k₁))`. -/
def ibsOddsEstimator (r k₁ k₂ : ℕ) : ℝ :=
  (r : ℝ) * ((r - 1 + k₂ : ℕ) : ℝ) / (((r - 1 : ℕ) : ℝ) * ((r + k₁ : ℕ) : ℝ))

theorem ibsOddsEstimator_def :
    ibsOddsEstimator = fun (r k₁ k₂ : ℕ) ↦
      (r : ℝ) * ((r - 1 + k₂ : ℕ) : ℝ) / (((r - 1 : ℕ) : ℝ) * ((r + k₁ : ℕ) : ℝ)) := by rfl

@[simp, grind =]
theorem ibsOddsEstimator_apply (r k₁ k₂ : ℕ) :
    ibsOddsEstimator r k₁ k₂ =
      (r : ℝ) * ((r - 1 + k₂ : ℕ) : ℝ) / (((r - 1 : ℕ) : ℝ) * ((r + k₁ : ℕ) : ℝ)) := by rfl

/-- The inverse-binomial odds estimator in total-trial coordinates `(v₁, v₂)` for shape parameter
`r`: `r v₂ / ((r - 1)(v₁ - 1))`. -/
def ibsOddsEstimatorTrials (r v₁ v₂ : ℕ) : ℝ :=
  (r : ℝ) * (v₂ : ℝ) / (((r - 1 : ℕ) : ℝ) * ((v₁ - 1 : ℕ) : ℝ))

theorem ibsOddsEstimatorTrials_def :
    ibsOddsEstimatorTrials = fun (r v₁ v₂ : ℕ) ↦
      (r : ℝ) * (v₂ : ℝ) / (((r - 1 : ℕ) : ℝ) * ((v₁ - 1 : ℕ) : ℝ)) := by rfl

@[simp, grind =]
theorem ibsOddsEstimatorTrials_apply (r v₁ v₂ : ℕ) :
    ibsOddsEstimatorTrials r v₁ v₂ =
      (r : ℝ) * (v₂ : ℝ) / (((r - 1 : ℕ) : ℝ) * ((v₁ - 1 : ℕ) : ℝ)) := by rfl

/-- Expressing total trials `(v₁, v₂) = (r + 1 + k₁, r - 1 + k₂)` in terms of failure counts
`(k₁, k₂)` recovers `ibsOddsEstimator`. -/
theorem ibsOddsEstimatorTrials_add (r k₁ k₂ : ℕ) :
    ibsOddsEstimatorTrials r (r + 1 + k₁) (r - 1 + k₂) = ibsOddsEstimator r k₁ k₂ := by
  have hsub : r + 1 + k₁ - 1 = r + k₁ := by omega
  rw [ibsOddsEstimatorTrials_apply, ibsOddsEstimator_apply, hsub]

/-- The inverse-binomial log-odds estimator in failure-count coordinates `(k₁, k₂)` for shape
parameter `r`: `-H_{r - 1 + k₁} + H_{r - 1 + k₂}`. -/
def ibsLogOddsEstimator (r k₁ k₂ : ℕ) : ℝ :=
  -(harmonic (r - 1 + k₁) : ℝ) + (harmonic (r - 1 + k₂) : ℝ)

theorem ibsLogOddsEstimator_def :
    ibsLogOddsEstimator = fun (r k₁ k₂ : ℕ) ↦
      -(harmonic (r - 1 + k₁) : ℝ) + (harmonic (r - 1 + k₂) : ℝ) := by rfl

@[simp, grind =]
theorem ibsLogOddsEstimator_apply (r k₁ k₂ : ℕ) :
    ibsLogOddsEstimator r k₁ k₂ =
      -(harmonic (r - 1 + k₁) : ℝ) + (harmonic (r - 1 + k₂) : ℝ) := by rfl

/-- The inverse-binomial log-odds estimator in total-trial coordinates `(v₁, v₂)`:
`-H_{v₁ - 1} + H_{v₂ - 1}`. -/
def ibsLogOddsEstimatorTrials (v₁ v₂ : ℕ) : ℝ :=
  -(harmonic (v₁ - 1) : ℝ) + (harmonic (v₂ - 1) : ℝ)

theorem ibsLogOddsEstimatorTrials_def :
    ibsLogOddsEstimatorTrials = fun (v₁ v₂ : ℕ) ↦
      -(harmonic (v₁ - 1) : ℝ) + (harmonic (v₂ - 1) : ℝ) := by rfl

@[simp, grind =]
theorem ibsLogOddsEstimatorTrials_apply (v₁ v₂ : ℕ) :
    ibsLogOddsEstimatorTrials v₁ v₂ =
      -(harmonic (v₁ - 1) : ℝ) + (harmonic (v₂ - 1) : ℝ) := by rfl

/-- For `1 ≤ r`, expressing total trials `(v₁, v₂) = (r + k₁, r + k₂)` in terms of failure counts
`(k₁, k₂)` recovers `ibsLogOddsEstimator`. -/
theorem ibsLogOddsEstimatorTrials_add {r : ℕ} (hr : 1 ≤ r) (k₁ k₂ : ℕ) :
    ibsLogOddsEstimatorTrials (r + k₁) (r + k₂) = ibsLogOddsEstimator r k₁ k₂ := by
  have h1 : r + k₁ - 1 = r - 1 + k₁ := by omega
  have h2 : r + k₂ - 1 = r - 1 + k₂ := by omega
  rw [ibsLogOddsEstimatorTrials_apply, ibsLogOddsEstimator_apply, h1, h2]

/-- Tight rational upper bound on the variance of `ibsLogOddsEstimator r` at Bernoulli parameter
`p ∈ (0, 1)` for `r ≥ 2`. -/
def ibsLogOddsVarBound (r : ℕ) (p : ℝ) : ℝ :=
  ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
      (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
    p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3))

theorem ibsLogOddsVarBound_def :
    ibsLogOddsVarBound = fun (r : ℕ) (p : ℝ) ↦
      ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3)) := by rfl

@[simp, grind =]
theorem ibsLogOddsVarBound_apply (r : ℕ) (p : ℝ) :
    ibsLogOddsVarBound r p =
      ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) /
          (((r : ℝ) - 1 + p) * ((r : ℝ) - p) * ((r : ℝ) - 1 / 2)) -
        p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3)) := by rfl

/-! ### Private negative-binomial summation and recurrence helpers -/

private lemma memLp_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    {f g : α → ℝ} (hf : MemLp f q μ) (hg : MemLp g q μ) :
    MemLp (fun x ↦ f x + g x) q μ := hf.add hg

private lemma memLp_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    {f g : α → ℝ} (hf : MemLp f q μ) (hg : MemLp g q μ) :
    MemLp (fun x ↦ f x - g x) q μ := hf.sub hg

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma rpow_add_one {p : ℝ} (hp : 0 < p) (r : ℝ) :
    Real.rpow p (r + 1) = Real.rpow p r * p := by
  change p ^ (r + 1) = p ^ r * p; rw [Real.rpow_add hp, Real.rpow_one]

private lemma rpow_one_eq (p : ℝ) : Real.rpow p 1 = p := Real.rpow_one p

private lemma integral_negBin_eq_tsum {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) :
    ∫ k, f k ∂(TauCeti.Probability.negativeBinomialMeasure r p) =
      ∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal r p k * f k := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  have hc : ∀ k, TauCeti.Probability.negativeBinomialWeight r p k ≠ ∞ := fun k ↦
    TauCeti.Probability.negativeBinomialMeasure_singleton hr hp hp1 k ▸ measure_ne_top _ _
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1, integral_sum_dirac hc]
  simp_rw [TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1, smul_eq_mul]

private lemma integrable_negBin_iff {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    {f : ℕ → ℝ} :
    Integrable f (TauCeti.Probability.negativeBinomialMeasure r p) ↔
      Summable (fun k : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal r p k * |f k|) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  have hc : ∀ k, TauCeti.Probability.negativeBinomialWeight r p k ≠ ∞ := fun k ↦
    TauCeti.Probability.negativeBinomialMeasure_singleton hr hp hp1 k ▸ measure_ne_top _ _
  rw [TauCeti.Probability.negativeBinomialMeasure_eq_sum_dirac hr hp hp1,
    integrable_sum_dirac_iff hc]
  simp_rw [TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1, Real.norm_eq_abs]

private lemma negBinWeightReal_nonneg {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (k : ℕ) : 0 ≤ TauCeti.Probability.negativeBinomialWeightReal r p k :=
  TauCeti.Probability.negativeBinomialWeight_toReal hr hp.le hp1 k ▸ ENNReal.toReal_nonneg

private lemma tsum_negBinWeightReal {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal r p k) = 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp hp1
  have h := integral_negBin_eq_tsum hr hp hp1 (fun _ ↦ 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h; exact h.symm

private lemma multichoose_nat_eq_choose {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (Ring.multichoose (r : ℝ) k : ℝ) = (Nat.choose (r - 1 + k) (r - 1) : ℝ) := by
  rw [Ring.multichoose_eq, show (r : ℝ) + (k : ℝ) - 1 = ((r - 1 + k : ℕ) : ℝ) by
    linarith [show ((r - 1 + k : ℕ) : ℝ) + 1 = (r : ℝ) + (k : ℝ) by
      exact_mod_cast (show r - 1 + k + 1 = r + k by omega)],
    Ring.choose_natCast, Nat.choose_symm_add]

private lemma negBinWeightReal_succ_mul_inv {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal ((r : ℝ) + 1) p k * (((r + k : ℕ) : ℝ))⁻¹ =
      (p / (r : ℝ)) * TauCeti.Probability.negativeBinomialWeightReal (r : ℝ) p k := by
  have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrk : (0 : ℝ) < ((r + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith) k,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr0.le k, rpow_add_one hp (r : ℝ),
    show (Ring.multichoose ((r : ℝ) + 1) k : ℝ) = (Nat.choose (r + k) r : ℝ) by
      simpa [Nat.cast_add, Nat.cast_one] using multichoose_nat_eq_choose (r := r + 1) (by omega) k,
    multichoose_nat_eq_choose hr k]
  have hcomb : ((r + k : ℕ) : ℝ) * (Nat.choose (r - 1 + k) (r - 1) : ℝ) =
      (Nat.choose (r + k) r : ℝ) * (r : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (r - 1 + k) (r - 1)
    rw [show r - 1 + k + 1 = r + k by omega, show r - 1 + 1 = r by omega] at h
    exact_mod_cast h
  have hrat : (Nat.choose (r + k) r : ℝ) * (((r + k : ℕ) : ℝ))⁻¹ =
      (Nat.choose (r - 1 + k) (r - 1) : ℝ) / (r : ℝ) := by
    field_simp [hr0.ne', hrk.ne']; linarith [hcomb]
  rw [show (Nat.choose (r + k) r : ℝ) * (Real.rpow p (r : ℝ) * p) * (1 - p) ^ k *
      (((r + k : ℕ) : ℝ))⁻¹ = ((Nat.choose (r + k) r : ℝ) * (((r + k : ℕ) : ℝ))⁻¹) *
      (Real.rpow p (r : ℝ) * p * (1 - p) ^ k) by ring, hrat]; ring

private lemma negBinWeightReal_add_one_zero {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) :
    TauCeti.Probability.negativeBinomialWeightReal (r + 1) p 0 =
      p * TauCeti.Probability.negativeBinomialWeightReal r p 0 := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith) 0,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr 0, rpow_add_one hp r]
  simp [mul_comm]

private lemma negBinWeightReal_add_one_succ {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal (r + 1) p (k + 1) =
      p * TauCeti.Probability.negativeBinomialWeightReal r p (k + 1) +
        (1 - p) * TauCeti.Probability.negativeBinomialWeightReal (r + 1) p k := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith) (k + 1),
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr (k + 1),
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by linarith) k,
    Ring.multichoose_succ_succ, rpow_add_one hp r, pow_succ]; ring

private lemma integral_negBin_add_one_eq {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    {g : ℕ → ℝ} (hg0 : Integrable g (TauCeti.Probability.negativeBinomialMeasure r p))
    (hg1 : Integrable (fun k ↦ g (k + 1))
      (TauCeti.Probability.negativeBinomialMeasure (r + 1) p)) :
    ∫ k, g k ∂(TauCeti.Probability.negativeBinomialMeasure (r + 1) p) =
      p * ∫ k, g k ∂(TauCeti.Probability.negativeBinomialMeasure r p) +
        (1 - p) * ∫ k, g (k + 1) ∂(TauCeti.Probability.negativeBinomialMeasure (r + 1) p) := by
  have hs0 : Summable (fun k ↦ TauCeti.Probability.negativeBinomialWeightReal r p k * g k) :=
    Summable.of_norm (((integrable_negBin_iff hr hp hp1).mp hg0).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negBinWeightReal_nonneg hr hp hp1 k)])
  have hs1 : Summable (fun k ↦
      TauCeti.Probability.negativeBinomialWeightReal (r + 1) p k * g (k + 1)) :=
    Summable.of_norm (((integrable_negBin_iff (by linarith) hp hp1).mp hg1).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (negBinWeightReal_nonneg (by linarith) hp hp1 k)])
  have hs0' := (summable_nat_add_iff 1).mpr hs0
  have hs_shift : Summable (fun k ↦
      TauCeti.Probability.negativeBinomialWeightReal (r + 1) p (k + 1) * g (k + 1)) :=
    ((hs0'.mul_left p).add (hs1.mul_left (1 - p))).congr fun k ↦ by
      rw [negBinWeightReal_add_one_succ hr hp k]; ring
  have hs_full : Summable (fun k ↦
      TauCeti.Probability.negativeBinomialWeightReal (r + 1) p k * g k) :=
    (summable_nat_add_iff 1).mp hs_shift
  rw [integral_negBin_eq_tsum (by linarith) hp hp1, integral_negBin_eq_tsum hr hp hp1,
    integral_negBin_eq_tsum (by linarith) hp hp1, hs_full.tsum_eq_zero_add,
    hs0.tsum_eq_zero_add, negBinWeightReal_add_one_zero hr hp]
  have htail : (∑' k : ℕ,
        TauCeti.Probability.negativeBinomialWeightReal (r + 1) p (k + 1) * g (k + 1)) =
      p * (∑' k : ℕ, TauCeti.Probability.negativeBinomialWeightReal r p (k + 1) * g (k + 1)) +
        (1 - p) * (∑' k : ℕ,
          TauCeti.Probability.negativeBinomialWeightReal (r + 1) p k * g (k + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0'.mul_left p).tsum_add (hs1.mul_left (1 - p))]
    congr 1; ext k; rw [negBinWeightReal_add_one_succ hr hp k]; ring
  rw [htail]; ring

/-! ### Core reciprocal negative-binomial moments and Beta integral bounds -/

/-- For `1 ≤ r` and `p ∈ (0, 1)`, the reciprocal moment `E[(r + K)⁻¹]` under
`negativeBinomialMeasure (r + 1) p` equals `p / r`. -/
theorem integral_inv_add_negativeBinomialMeasure {r : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    ∫ k, (((r + k : ℕ) : ℝ))⁻¹ ∂(TauCeti.Probability.negativeBinomialMeasure (r + 1) p) =
      p / (r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [integral_negBin_eq_tsum (by linarith) hp.1 hp.2.le]
  simp_rw [negBinWeightReal_succ_mul_inv hr hp.1]
  rw [tsum_mul_left, tsum_negBinWeightReal hr0 hp.1 hp.2.le, mul_one]

private def negBinInvMean (r : ℕ) (p : ℝ) : ℝ :=
  ∫ k, (((r + k : ℕ) : ℝ))⁻¹ ∂(TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p)

private def betaInvIntegral (r : ℕ) (p : ℝ) : ℝ :=
  p * ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)

private lemma integrable_inv_pow_negBin (r m : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) (q : ℕ) :
    Integrable (fun k : ℕ ↦ (((r + k : ℕ) : ℝ) ^ q)⁻¹)
      (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    (Nat.cast_nonneg m) hp.1 hp.2.le
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (r + k) with hz | hpos
  · rw [hz, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · norm_num
    · rw [zero_pow hq.ne', inv_zero]; norm_num
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hpos))

private lemma negBinInvMean_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    negBinInvMean 1 p = -p * Real.log p / (1 - p) := by
  have hq : |1 - p| < 1 := by rw [abs_of_nonneg (by linarith [hp.2])]; linarith [hp.1]
  have hp1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have hlog' : HasSum (fun k : ℕ ↦
      TauCeti.Probability.negativeBinomialWeightReal (1 : ℝ) p k * (((1 + k : ℕ) : ℝ))⁻¹)
      (-p * Real.log p / (1 - p)) := by
    rw [show -p * Real.log p / (1 - p) = p / (1 - p) * -Real.log (1 - (1 - p)) by
      rw [show 1 - (1 - p) = p by ring]; ring]
    refine ((Real.hasSum_pow_div_log_of_abs_lt_one hq).mul_left (p / (1 - p))).congr_fun fun k ↦ ?_
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one k,
      Ring.multichoose_one, rpow_one_eq, pow_succ, show ((1 + k : ℕ) : ℝ) = (k : ℝ) + 1 by
        push_cast; ring]
    field_simp [hp1]
  rw [negBinInvMean, Nat.cast_one, integral_negBin_eq_tsum zero_le_one hp.1 hp.2.le, hlog'.tsum_eq]

private lemma betaInvIntegral_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    betaInvIntegral 1 p = -p * Real.log p / (1 - p) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpos : ∀ v ∈ uIcc (0 : ℝ) 1, 0 < p + (1 - p) * v := fun v hv ↦ by
    rw [uIcc_of_le zero_le_one] at hv; nlinarith [hv.1, hp.1, hp1]
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ Real.log (p + (1 - p) * x) / (1 - p))
      (1 / (p + (1 - p) * v)) v := fun v hv ↦ by
    have hd : HasDerivAt (fun x ↦ p + (1 - p) * x) (1 - p) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - p)).const_add p
    simpa [show (1 - p) / (p + (1 - p) * v) / (1 - p) = 1 / (p + (1 - p) * v) by
      field_simp [hp1.ne', (hpos v hv).ne']] using (hd.log (hpos v hv).ne').div_const (1 - p)
  have hint : IntervalIntegrable (fun v ↦ 1 / (p + (1 - p) * v)) volume (0 : ℝ) 1 :=
    (continuousOn_const.div (by fun_prop) fun v hv ↦ (hpos v hv).ne').intervalIntegrable
  rw [betaInvIntegral, Nat.sub_self]
  simp_rw [pow_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show p + (1 - p) * 1 = 1 by ring, Real.log_one, zero_div, mul_zero, add_zero]; ring

private lemma negBinInvMean_recurrence {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (1 - p) * negBinInvMean (r + 1) p + p * negBinInvMean r p = p / (r : ℝ) := by
  have hrec := integral_negBin_add_one_eq (Nat.cast_nonneg r) hp.1 hp.2.le
    (g := fun k ↦ (((r + k : ℕ) : ℝ))⁻¹) (by simpa using integrable_inv_pow_negBin r r hp 1)
    (by
      rw [show (fun k : ℕ ↦ (((r + (k + 1) : ℕ) : ℝ))⁻¹) =
        fun k : ℕ ↦ ((((r + 1) + k : ℕ) : ℝ))⁻¹ by ext k; congr 2; omega]
      simpa [Nat.cast_add, Nat.cast_one] using integrable_inv_pow_negBin (r + 1) (r + 1) hp 1)
  rw [integral_inv_add_negativeBinomialMeasure hr hp,
    show (∫ k, (((r + (k + 1) : ℕ) : ℝ))⁻¹
      ∂TauCeti.Probability.negativeBinomialMeasure ((r : ℝ) + 1) p) = negBinInvMean (r + 1) p by
      rw [negBinInvMean, Nat.cast_add, Nat.cast_one]; congr 1; ext k; congr 2; omega] at hrec
  have hmean : ∫ k, (((r + k : ℕ) : ℝ))⁻¹
      ∂TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p = negBinInvMean r p := rfl
  rw [hmean] at hrec; linarith

private lemma integral_pow_zero_one {m : ℕ} (hm : 1 ≤ m) :
    ∫ v in (0 : ℝ)..1, v ^ (m - 1) = 1 / (m : ℝ) := by
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [integral_pow, hsub, one_pow, zero_pow (by omega), sub_zero,
    show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hsub]

private lemma betaInvIntegral_recurrence {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (1 - p) * betaInvIntegral (r + 1) p + p * betaInvIntegral r p = p / (r : ℝ) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpos : ∀ v ∈ uIcc (0 : ℝ) 1, 0 < p + (1 - p) * v := fun v hv ↦ by
    rw [uIcc_of_le zero_le_one] at hv; nlinarith [hv.1, hp.1, hp1]
  have hint1 : IntervalIntegrable (fun v : ℝ ↦ v ^ r / (p + (1 - p) * v)) volume 0 1 :=
    ((continuousOn_pow r).div (by fun_prop) fun v hv ↦ (hpos v hv).ne').intervalIntegrable
  have hint0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (r - 1) / (p + (1 - p) * v)) volume 0 1 :=
    ((continuousOn_pow (r - 1)).div (by fun_prop) fun v hv ↦ (hpos v hv).ne').intervalIntegrable
  rw [betaInvIntegral, betaInvIntegral, Nat.add_sub_cancel]
  have hlin : (1 - p) * (p * ∫ v in (0 : ℝ)..1, v ^ r / (p + (1 - p) * v)) +
        p * (p * ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)) =
      p * ((1 - p) * (∫ v in (0 : ℝ)..1, v ^ r / (p + (1 - p) * v)) +
        p * ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)) := by ring
  rw [hlin, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hint1.const_mul _) (hint0.const_mul _)]
  have hcongr : EqOn (fun v : ℝ ↦ (1 - p) * (v ^ r / (p + (1 - p) * v)) +
        p * (v ^ (r - 1) / (p + (1 - p) * v))) (fun v : ℝ ↦ v ^ (r - 1)) (uIcc 0 1) := by
    intro v hv; dsimp only
    have hpow : v ^ r = v ^ (r - 1) * v := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hpow]; field_simp [(hpos v hv).ne']; ring
  rw [intervalIntegral.integral_congr hcongr, integral_pow_zero_one hr]; ring

private lemma negBinInvMean_eq_betaInvIntegral {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    negBinInvMean r p = betaInvIntegral r p := by
  induction r, hr using Nat.le_induction with
  | base => rw [negBinInvMean_one hp, betaInvIntegral_one hp]
  | succ m hm ih =>
    have h1 := negBinInvMean_recurrence hm hp
    have h2 := betaInvIntegral_recurrence hm hp
    rw [ih] at h1
    exact mul_left_cancel₀ (sub_ne_zero.mpr hp.2.ne') (by linarith)

private lemma div_lt_negBinInvMean {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    p / (r : ℝ) < negBinInvMean r p := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < p + (1 - p) * v := fun v hv ↦ by nlinarith [hv.1, hp.1, hp1]
  have hint1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (r - 1) / (p + (1 - p) * v)) volume 0 1 := by
    refine ((continuousOn_pow (r - 1)).div (by fun_prop) fun v hv ↦ ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hv; exact (hpos v hv).ne'
  have hdiff : negBinInvMean r p - p / (r : ℝ) =
      p * ∫ v in (0 : ℝ)..1, (1 - p) * v ^ (r - 1) * (1 - v) / (p + (1 - p) * v) := by
    rw [negBinInvMean_eq_betaInvIntegral hr hp, betaInvIntegral,
      show p / (r : ℝ) = p * (1 / (r : ℝ)) by ring, ← integral_pow_zero_one hr, ← mul_sub,
      ← intervalIntegral.integral_sub hint1 (continuousOn_pow (r - 1)).intervalIntegrable]
    congr 1; refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv; field_simp [(hpos v hv).ne']; ring
  have hint_pos : 0 < ∫ v in (0 : ℝ)..1,
      (1 - p) * v ^ (r - 1) * (1 - v) / (p + (1 - p) * v) := by
    refine intervalIntegral.integral_pos zero_lt_one
      (((by fun_prop : ContinuousOn (fun v : ℝ ↦ (1 - p) * v ^ (r - 1) * (1 - v)) (Icc 0 1)).div
        (by fun_prop) fun v hv ↦ (hpos v hv).ne'))
      (fun v hv ↦ div_nonneg (mul_nonneg (mul_nonneg hp1.le (pow_nonneg hv.1.le _))
        (sub_nonneg.mpr hv.2)) (hpos v ⟨hv.1.le, hv.2⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, div_pos (mul_pos (mul_pos hp1 (pow_pos (by norm_num) _))
        (by norm_num)) (hpos (1 / 2) ⟨by norm_num, by norm_num⟩)⟩
  linarith [mul_pos hp.1 hint_pos]

private lemma negBinInvMean_lt_inv {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    negBinInvMean r p < 1 / (r : ℝ) := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < p + (1 - p) * v := fun v hv ↦ by nlinarith [hv.1, hp.1, hp1]
  have hint2 : IntervalIntegrable (fun v : ℝ ↦ p * (v ^ (r - 1) / (p + (1 - p) * v)))
      volume 0 1 := by
    refine (((continuousOn_pow (r - 1)).div (by fun_prop) fun v hv ↦
      ?_).intervalIntegrable).const_mul p
    rw [uIcc_of_le zero_le_one] at hv; exact (hpos v hv).ne'
  have hdiff : 1 / (r : ℝ) - negBinInvMean r p =
      ∫ v in (0 : ℝ)..1, (1 - p) * v ^ r / (p + (1 - p) * v) := by
    rw [negBinInvMean_eq_betaInvIntegral hr hp, betaInvIntegral, ← integral_pow_zero_one hr,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (continuousOn_pow (r - 1)).intervalIntegrable hint2]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    have hpow : v ^ r = v ^ (r - 1) * v := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    rw [hpow]; field_simp [(hpos v hv).ne']; ring
  have hint_pos : 0 < ∫ v in (0 : ℝ)..1, (1 - p) * v ^ r / (p + (1 - p) * v) := by
    refine intervalIntegral.integral_pos zero_lt_one
      (((by fun_prop : ContinuousOn (fun v : ℝ ↦ (1 - p) * v ^ r) (Icc 0 1)).div
        (by fun_prop) fun v hv ↦ (hpos v hv).ne'))
      (fun v hv ↦ div_nonneg (mul_nonneg hp1.le (pow_nonneg hv.1.le _))
        (hpos v ⟨hv.1.le, hv.2⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, div_pos (mul_pos hp1 (pow_pos (by norm_num) _))
        (hpos (1 / 2) ⟨by norm_num, by norm_num⟩)⟩
  linarith

private lemma negBinInvMean_lt_upper {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    negBinInvMean r p < p * ((r : ℝ) + p) / ((r : ℝ) * ((r : ℝ) - 1 + 2 * p)) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hpos : ∀ v ∈ Icc (0 : ℝ) 1, 0 < p + (1 - p) * v := fun v hv ↦ by nlinarith [hv.1, hp.1, hp1]
  let c₀ : ℝ := (1 - p) ^ 2 * ((r : ℝ) - 1) ^ 2
  let c₁ : ℝ := (1 - p) * p * ((r : ℝ) + 1) ^ 2 - (1 - p) ^ 2 * ((r : ℝ) - 1) ^ 2 +
    ((r : ℝ) - 1 + 2 * p) ^ 2
  let c₂ : ℝ := -(1 - p) * p * ((r : ℝ) + 1) ^ 2
  let P : ℝ → ℝ := fun v ↦ c₀ * v ^ (r - 2) + c₁ * v ^ (r - 1) + c₂ * v ^ r
  have hIP : (∫ v in (0 : ℝ)..1, P v) = ((r : ℝ) + p) * ((r : ℝ) - 1 + 2 * p) / (r : ℝ) := by
    have hi0 : IntervalIntegrable (fun v : ℝ ↦ c₀ * v ^ (r - 2)) volume 0 1 :=
      (continuousOn_pow (r - 2)).intervalIntegrable.const_mul c₀
    have hi1 : IntervalIntegrable (fun v : ℝ ↦ c₁ * v ^ (r - 1)) volume 0 1 :=
      (continuousOn_pow (r - 1)).intervalIntegrable.const_mul c₁
    have hi2 : IntervalIntegrable (fun v : ℝ ↦ c₂ * v ^ r) volume 0 1 :=
      (continuousOn_pow r).intervalIntegrable.const_mul c₂
    dsimp only [P]
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, show r - 2 = (r - 1) - 1 by omega,
      integral_pow_zero_one (by omega), integral_pow_zero_one hr1,
      show ∫ v in (0 : ℝ)..1, v ^ r = 1 / ((r + 1 : ℕ) : ℝ) from
        integral_pow_zero_one (m := r + 1) (by omega),
      Nat.cast_sub hr1, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    dsimp only [c₀, c₁, c₂]
    field_simp [(by linarith : (r : ℝ) - 1 ≠ 0), (by linarith : (r : ℝ) ≠ 0),
      (by linarith : (r : ℝ) + 1 ≠ 0)]
    ring
  let g : ℝ → ℝ := fun v ↦ p * (1 - p) ^ 2 * v ^ (r - 2) * (1 - v) *
    (((r : ℝ) + 1) * v - ((r : ℝ) - 1)) ^ 2 / (p + (1 - p) * v)
  have hP_sub : EqOn (fun v ↦ P v - ((r : ℝ) - 1 + 2 * p) ^ 2 * (v ^ (r - 1) / (p + (1 - p) * v)))
      g (uIcc 0 1) := fun v hv ↦ by
    rw [uIcc_of_le zero_le_one] at hv
    have hp1_pow : v ^ (r - 1) = v ^ (r - 2) * v := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    have hp2_pow : v ^ r = v ^ (r - 2) * v ^ 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add]
    dsimp only [P, g, c₀, c₁, c₂]
    rw [hp1_pow, hp2_pow]; field_simp [(hpos v hv).ne']; ring
  have hintR : IntervalIntegrable (fun v ↦ v ^ (r - 1) / (p + (1 - p) * v)) volume 0 1 := by
    refine ((continuousOn_pow (r - 1)).div (by fun_prop) fun v hv ↦ ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hv; exact (hpos v hv).ne'
  have hg_pos : 0 < ∫ v in (0 : ℝ)..1, g v := by
    refine intervalIntegral.integral_pos zero_lt_one
      (((by fun_prop : ContinuousOn (fun v : ℝ ↦ p * (1 - p) ^ 2 * v ^ (r - 2) * (1 - v) *
          (((r : ℝ) + 1) * v - ((r : ℝ) - 1)) ^ 2) (Icc 0 1)).div
        (by fun_prop) fun v hv ↦ (hpos v hv).ne'))
      (fun v hv ↦ div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.1.le (sq_nonneg _))
        (pow_nonneg hv.1.le _)) (sub_nonneg.mpr hv.2)) (sq_nonneg _)) (hpos v ⟨hv.1.le, hv.2⟩).le)
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, div_pos (mul_pos (mul_pos (mul_pos (mul_pos hp.1
        (sq_pos_of_pos hp1)) (pow_pos (by norm_num) _)) (by norm_num))
        (sq_pos_of_ne_zero (by linarith : ((r : ℝ) + 1) * (1 / 4 : ℝ) - ((r : ℝ) - 1) ≠ 0)))
        (hpos (1 / 4) ⟨by norm_num, by norm_num⟩)⟩
  have hdiff_int : (∫ v in (0 : ℝ)..1, g v) =
      ((r : ℝ) + p) * ((r : ℝ) - 1 + 2 * p) / (r : ℝ) -
        ((r : ℝ) - 1 + 2 * p) ^ 2 * ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v) := by
    rw [← intervalIntegral.integral_congr hP_sub,
      intervalIntegral.integral_sub ((by fun_prop : Continuous P).intervalIntegrable 0 1)
        (hintR.const_mul _),
      intervalIntegral.integral_const_mul, hIP]
  have hden1 : 0 < (r : ℝ) - 1 + 2 * p := by linarith [hp.1]
  have hr_pos : 0 < (r : ℝ) := by linarith
  have hlt := mul_lt_mul_of_pos_left (show ((r : ℝ) - 1 + 2 * p) ^ 2 *
      (∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)) <
      ((r : ℝ) + p) * ((r : ℝ) - 1 + 2 * p) / (r : ℝ) by linarith) hp.1
  rw [negBinInvMean_eq_betaInvIntegral hr1 hp, betaInvIntegral,
    lt_div_iff₀ (mul_pos hr_pos hden1)]
  have hmul_lt := mul_lt_mul_of_pos_right hlt hr_pos
  have hrhs_eq : p * (((r : ℝ) + p) * ((r : ℝ) - 1 + 2 * p) / (r : ℝ)) * (r : ℝ) =
      p * ((r : ℝ) + p) * ((r : ℝ) - 1 + 2 * p) := by field_simp [hr_pos.ne']
  have hlhs_eq : p * (((r : ℝ) - 1 + 2 * p) ^ 2 *
        ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)) * (r : ℝ) =
      (p * ∫ v in (0 : ℝ)..1, v ^ (r - 1) / (p + (1 - p) * v)) *
        ((r : ℝ) * ((r : ℝ) - 1 + 2 * p)) * ((r : ℝ) - 1 + 2 * p) := by ring
  rw [hrhs_eq, hlhs_eq] at hmul_lt
  exact lt_of_mul_lt_mul_right hmul_lt hden1.le

private lemma integral_sq_inv_eq_mul_negBinInvMean {r : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    ∫ k, (((r + k : ℕ) : ℝ) ^ 2)⁻¹
        ∂(TauCeti.Probability.negativeBinomialMeasure (r + 1) p) =
      (p / (r : ℝ)) * negBinInvMean r p := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [integral_negBin_eq_tsum (by linarith) hp.1 hp.2.le, negBinInvMean,
    integral_negBin_eq_tsum hr0 hp.1 hp.2.le, ← tsum_mul_left]
  congr 1; ext k
  rw [sq, mul_inv, ← mul_assoc, negBinWeightReal_succ_mul_inv hr hp.1 k, mul_assoc]

/-- For `2 ≤ r` and `p ∈ (0, 1)`, the inverse-square moment `E[((r + K)²)⁻¹]` under
`negativeBinomialMeasure (r + 1) p` is strictly bounded above by
`p² (r + p) / (r² (r - 1 + 2p))`. -/
theorem integral_sq_inv_add_negativeBinomialMeasure_lt {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    ∫ k, (((r + k : ℕ) : ℝ) ^ 2)⁻¹
        ∂(TauCeti.Probability.negativeBinomialMeasure (r + 1) p) <
      p ^ 2 * ((r : ℝ) + p) / ((r : ℝ) ^ 2 * ((r : ℝ) - 1 + 2 * p)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_sq_inv_eq_mul_negBinInvMean (by omega) hp]
  refine (mul_lt_mul_of_pos_left (negBinInvMean_lt_upper hr hp) (div_pos hp.1 hr_pos)).trans_eq ?_
  field_simp [hr_pos.ne']

/-! ### Core harmonic negative-binomial expectation and variance bounds -/

private lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]; push_cast
    linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity]

private lemma harmonic_add_le (m k : ℕ) :
    (harmonic (m + k) : ℝ) ≤ (harmonic m : ℝ) + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, harmonic_succ]; push_cast
    have hge : (1 : ℝ) ≤ (m : ℝ) + (j : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    have h1 : (((m : ℝ) + (j : ℝ) + 1)⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hge
    linarith

private lemma harmonic_add_sub_le (R a b : ℕ) (hR : 1 ≤ R) :
    |(harmonic (R - 1 + a) : ℝ) - (harmonic (R - 1 + b) : ℝ)| ≤
      |(a : ℝ) - (b : ℝ)| / (R : ℝ) := by
  have hmono : ∀ x y : ℕ, x ≤ y →
      (harmonic (R - 1 + y) : ℝ) - (harmonic (R - 1 + x) : ℝ) ≤
        ((y : ℝ) - (x : ℝ)) / (R : ℝ) := fun x y hxy ↦ by
    induction y, hxy using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.add_succ, harmonic_succ]; push_cast
      have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
      have hge : (R : ℝ) ≤ ((R - 1 : ℕ) : ℝ) + (m : ℝ) + 1 := by
        have : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast Nat.sub_add_cancel hR
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep : (((R - 1 : ℕ) : ℝ) + (m : ℝ) + 1)⁻¹ ≤ 1 / (R : ℝ) :=
        one_div (R : ℝ) ▸ inv_anti₀ hRpos hge
      linarith [show ((m : ℝ) + 1 - (x : ℝ)) / (R : ℝ) = ((m : ℝ) - (x : ℝ)) / (R : ℝ) + 1 / (R : ℝ)
        by ring]
  have hle : ∀ x y : ℕ, x ≤ y → (harmonic x : ℝ) ≤ (harmonic y : ℝ) := fun x y hxy ↦ by
    induction y, hxy using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      rw [harmonic_succ]; push_cast
      linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle _ _ (by omega))),
      abs_sub_comm (a : ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
    exact hmono a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (hle _ _ (by omega))),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
    exact hmono b a hba

private lemma memLp_natCast_negBin (r : ℝ) (_hr : 0 ≤ r) {p : ℝ} (_hp : p ∈ Ioo 0 1) (q : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) q (TauCeti.Probability.negativeBinomialMeasure r p) := by
  have hid_map := TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure (r := r) (p := p) q
  exact (memLp_map_measure_iff hid_map.aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mp hid_map

private lemma memLp_harmonic_add_negBin (m : ℕ) {r p : ℝ} (hr : 0 ≤ r) (hp : p ∈ Ioo 0 1)
    (q : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (harmonic (m + k) : ℝ)) q
      (TauCeti.Probability.negativeBinomialMeasure r p) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr hp.1 hp.2.le
  refine MemLp.mono (memLp_fun_add (memLp_const (harmonic m : ℝ)) (memLp_natCast_negBin r hr hp q))
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (harmonic_cast_nonneg _),
    abs_of_nonneg (add_nonneg (harmonic_cast_nonneg _) (Nat.cast_nonneg k))]
  exact harmonic_add_le m k

private lemma integral_harmonic_negBin_one {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∫ k, (harmonic k : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure 1 p) = -Real.log p := by
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
    zero_le_one hp.1 hp.2.le
  rw [integral_negBin_eq_tsum zero_le_one hp.1 hp.2.le]
  set q := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp.2
  have hq_abs : |q| < 1 := by rw [abs_of_nonneg hq0.le]; dsimp [q]; linarith [hp.1]
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
          TauCeti.Probability.negativeBinomialWeightReal 1 p k * (harmonic k : ℝ)) =
        -q ^ N * (harmonic N : ℝ) + ∑ k ∈ Finset.range N, q ^ (k + 1) / ((k : ℝ) + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one N,
        Ring.multichoose_one, rpow_one_eq, harmonic_succ]
      push_cast
      rw [show p = 1 - q by dsimp [q]; ring, div_eq_mul_inv]; ring
  have hsumm : Summable (fun k : ℕ ↦
      TauCeti.Probability.negativeBinomialWeightReal 1 p k * (harmonic k : ℝ)) :=
    ((integrable_negBin_iff zero_le_one hp.1 hp.2.le).mp
      ((memLp_harmonic_add_negBin 0 zero_le_one hp 1).integrable le_rfl)).congr fun k ↦ by
      simp [abs_of_nonneg (harmonic_cast_nonneg k)]
  have htail : Tendsto (fun N : ℕ ↦ -q ^ N * (harmonic N : ℝ)) atTop (𝓝 0) := by
    have hsum_k : Summable (fun k : ℕ ↦ q ^ k * (k : ℝ)) := by
      refine (((integrable_negBin_iff zero_le_one hp.1 hp.2.le).mp
        ((memLp_natCast_negBin 1 zero_le_one hp 1).integrable le_rfl)).mul_left p⁻¹).congr
        fun k ↦ ?_
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one k,
        Ring.multichoose_one, rpow_one_eq, abs_of_nonneg (Nat.cast_nonneg k),
        show 1 - p = q from rfl]
      field_simp [hp.1.ne']
    refine squeeze_zero_norm (fun N ↦ ?_) hsum_k.tendsto_atTop_zero
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hq0.le N),
      abs_of_nonneg (harmonic_cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left (by simpa using harmonic_add_le 0 N) (pow_nonneg hq0.le N)
  have hlog : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, q ^ (k + 1) / ((k : ℝ) + 1))
      atTop (𝓝 (-Real.log p)) := by
    simpa [show 1 - q = p by dsimp [q]; ring] using
      (Real.hasSum_pow_div_log_of_abs_lt_one hq_abs).tendsto_sum_nat
  have hadd := (htail.add hlog).congr (fun N ↦ (hpart N).symm)
  simp only [zero_add] at hadd
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hadd

private lemma harmonic_pred_succ {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (harmonic (r + k) : ℝ) = (harmonic (r - 1 + k) : ℝ) + (((r + k : ℕ) : ℝ))⁻¹ := by
  have heq : r + k = (r - 1 + k) + 1 := by omega
  have hr1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr
  conv_lhs => rw [heq, harmonic_succ]
  push_cast
  rw [show ((r - 1 : ℕ) : ℝ) + (k : ℝ) + 1 = (r : ℝ) + (k : ℝ) by linarith]

/-- For `1 ≤ r` and `p ∈ (0, 1)`, the expectation of the shifted harmonic number `H_{r - 1 + K}`
under `negativeBinomialMeasure r p` equals `H_{r - 1} - log p`. -/
theorem integral_harmonic_add_negativeBinomialMeasure {r : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    ∫ k, (harmonic (r - 1 + k) : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure r p) =
      (harmonic (r - 1) : ℝ) - Real.log p := by
  induction r, hr using Nat.le_induction with
  | base => simpa using integral_harmonic_negBin_one hp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hm0 hp.1 hp.2.le
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hm1 hp.1 hp.2.le
    have hrec := integral_negBin_add_one_eq hm0 hp.1 hp.2.le
      (g := fun k ↦ (harmonic (m - 1 + k) : ℝ))
      ((memLp_harmonic_add_negBin (m - 1) hm0 hp 1).integrable le_rfl)
      (by
        rw [show (fun k : ℕ ↦ (harmonic (m - 1 + (k + 1)) : ℝ)) =
          fun k : ℕ ↦ (harmonic (m + k) : ℝ) by ext k; congr 2; omega]
        exact (memLp_harmonic_add_negBin m hm1 hp 1).integrable le_rfl)
    have hstep : ∫ k, (harmonic (m + k) : ℝ)
          ∂(TauCeti.Probability.negativeBinomialMeasure ((m : ℝ) + 1) p) =
        (∫ k, (harmonic (m - 1 + k) : ℝ)
          ∂(TauCeti.Probability.negativeBinomialMeasure ((m : ℝ) + 1) p)) +
          ∫ k, (((m + k : ℕ) : ℝ))⁻¹
            ∂(TauCeti.Probability.negativeBinomialMeasure ((m : ℝ) + 1) p) := by
      rw [show (fun k : ℕ ↦ (harmonic (m + k) : ℝ)) =
          fun k : ℕ ↦ (harmonic (m - 1 + k) : ℝ) + (((m + k : ℕ) : ℝ))⁻¹ from
          funext fun k ↦ harmonic_pred_succ hm k,
        integral_add ((memLp_harmonic_add_negBin (m - 1) hm1 hp 1).integrable le_rfl)
          (by simpa [Nat.cast_add, Nat.cast_one] using integrable_inv_pow_negBin m (m + 1) hp 1)]
    rw [show (∫ k, (harmonic (m - 1 + (k + 1)) : ℝ)
          ∂(TauCeti.Probability.negativeBinomialMeasure ((m : ℝ) + 1) p)) =
        ∫ k, (harmonic (m + k) : ℝ)
          ∂(TauCeti.Probability.negativeBinomialMeasure ((m : ℝ) + 1) p) by
        congr 1; ext k; congr 2; omega, ih] at hrec
    rw [integral_inv_add_negativeBinomialMeasure hm hp] at hstep
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + ((m : ℝ))⁻¹ by
        simpa using harmonic_pred_succ hm 0]
    exact mul_left_cancel₀ hp.1.ne' (by linarith [hrec, hstep, div_eq_mul_inv p (m : ℝ)])

private def harmonicVar (r : ℕ) (p : ℝ) : ℝ :=
  variance (fun k : ℕ ↦ (harmonic (r - 1 + k) : ℝ))
    (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p)

private lemma harmonicVar_step {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    harmonicVar r p - harmonicVar (r + 1) p = 1 / (r : ℝ) ^ 2 - negBinInvMean r p / (r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let νr := TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p
  let νr1 := TauCeti.Probability.negativeBinomialMeasure ((r : ℝ) + 1) p
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr0 hp.1 hp.2.le
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr1 hp.1 hp.2.le
  let e : ℝ := (harmonic (r - 1) : ℝ) - Real.log p
  let e1 : ℝ := (harmonic r : ℝ) - Real.log p
  have he1_eq : e1 = e + (r : ℝ)⁻¹ := by
    dsimp [e, e1]; have h0 := harmonic_pred_succ hr 0; simp only [Nat.add_zero] at h0; linarith
  let D : ℕ → ℝ := fun k ↦ (harmonic (r - 1 + k) : ℝ) - e
  let D1 : ℕ → ℝ := fun k ↦ (harmonic (r + k) : ℝ) - e1
  have hD_step : ∀ k : ℕ, D1 k = D k + (((r + k : ℕ) : ℝ))⁻¹ - (r : ℝ)⁻¹ := fun k ↦ by
    dsimp [D, D1]; rw [harmonic_pred_succ hr k, he1_eq]; ring
  have hD_shift : ∀ k : ℕ, D (k + 1) = D1 k + (r : ℝ)⁻¹ := fun k ↦ by
    dsimp [D, D1]; rw [he1_eq, show r - 1 + (k + 1) = r + k by omega]; ring
  have hD1_int : ∫ k, D1 k ∂νr1 = 0 := by
    dsimp [D1, νr1]
    rw [integral_sub ((memLp_harmonic_add_negBin r hr1 hp 1).integrable le_rfl)
      (integrable_const e1), integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hmean := integral_harmonic_add_negativeBinomialMeasure (r := r + 1) (by omega) hp
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmean
    rw [hmean]; dsimp [e1]; ring
  have hD_zero : ∫ k, D k ∂νr = 0 := by
    dsimp [D, νr]
    rw [integral_sub ((memLp_harmonic_add_negBin (r - 1) hr0 hp 1).integrable le_rfl)
      (integrable_const e), integral_harmonic_add_negativeBinomialMeasure hr hp,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; dsimp [e]; ring
  have hvr : harmonicVar r p = ∫ k, (D k) ^ 2 ∂νr := by
    rw [harmonicVar, variance_eq_integral (measurable_of_countable _).aemeasurable,
      integral_harmonic_add_negativeBinomialMeasure hr hp]
  have hvr1 : harmonicVar (r + 1) p = ∫ k, (D1 k) ^ 2 ∂νr1 := by
    rw [harmonicVar, variance_eq_integral (measurable_of_countable _).aemeasurable]
    have hmean := integral_harmonic_add_negativeBinomialMeasure (r := r + 1) (by omega) hp
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmean ⊢; rw [hmean]
  have hD_memLp : MemLp D 2 νr :=
    memLp_fun_sub (memLp_harmonic_add_negBin (r - 1) hr0 hp 2) (memLp_const e)
  have hD1_memLp1 : MemLp D1 2 νr1 :=
    memLp_fun_sub (memLp_harmonic_add_negBin r hr1 hp 2) (memLp_const e1)
  have hrec := integral_negBin_add_one_eq hr0 hp.1 hp.2.le (g := fun k ↦ (D k) ^ 2)
    hD_memLp.integrable_sq
    ((by simpa only [hD_shift] using memLp_fun_add hD1_memLp1 (memLp_const (r : ℝ)⁻¹) :
      MemLp (fun k ↦ D (k + 1)) 2 νr1).integrable_sq)
  have hshift_int : ∫ k, (D (k + 1)) ^ 2 ∂νr1 = (∫ k, (D1 k) ^ 2 ∂νr1) + 1 / (r : ℝ) ^ 2 := by
    have hi1 := hD1_memLp1.integrable_sq
    have hi2 := (hD1_memLp1.integrable one_le_two).const_mul (2 * (r : ℝ)⁻¹)
    rw [show (fun k : ℕ ↦ (D (k + 1)) ^ 2) = fun k : ℕ ↦
        ((D1 k) ^ 2 + (2 * (r : ℝ)⁻¹) * D1 k) + 1 / (r : ℝ) ^ 2 by ext k; rw [hD_shift k]; ring,
      integral_add (integrable_fun_add hi1 hi2) (integrable_const _), integral_add hi1 hi2,
      integral_const_mul, hD1_int, mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hD1_inv_int : ∫ k, D1 k * (((r + k : ℕ) : ℝ))⁻¹ ∂νr1 =
      (p / (r : ℝ)) * (negBinInvMean r p - (r : ℝ)⁻¹) := by
    dsimp only [νr1]
    rw [integral_negBin_eq_tsum hr1 hp.1 hp.2.le,
      show (fun k : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal ((r : ℝ) + 1) p k *
          (D1 k * (((r + k : ℕ) : ℝ))⁻¹)) =
        fun k : ℕ ↦ (p / (r : ℝ)) * (TauCeti.Probability.negativeBinomialWeightReal (r : ℝ) p k *
          (D k + (((r + k : ℕ) : ℝ))⁻¹ - (r : ℝ)⁻¹)) from funext fun k ↦ by
        rw [hD_step k, ← mul_assoc, mul_right_comm _ _ (((r + k : ℕ) : ℝ))⁻¹,
          negBinWeightReal_succ_mul_inv hr hp.1 k, mul_assoc],
      tsum_mul_left, ← integral_negBin_eq_tsum hr0 hp.1 hp.2.le]
    have hinv_int : Integrable (fun k : ℕ ↦ (((r + k : ℕ) : ℝ))⁻¹) νr := by
      simpa using integrable_inv_pow_negBin r r hp 1
    rw [integral_sub (integrable_fun_add (hD_memLp.integrable one_le_two) hinv_int)
        (integrable_const _),
      integral_add (hD_memLp.integrable one_le_two) hinv_int, hD_zero, zero_add, integral_const,
      probReal_univ, smul_eq_mul, one_mul]; rfl
  have hD_sq_int : ∫ k, (D k) ^ 2 ∂νr1 =
      (∫ k, (D1 k) ^ 2 ∂νr1) + 1 / (r : ℝ) ^ 2 - (p / (r : ℝ)) * negBinInvMean r p := by
    have hi_sq := hD1_memLp1.integrable_sq
    have hi_lin := (hD1_memLp1.integrable one_le_two).const_mul (2 * (r : ℝ)⁻¹)
    have hi_cross : Integrable (fun k ↦ 2 * (D1 k * (((r + k : ℕ) : ℝ))⁻¹)) νr1 := by
      refine ((hD1_memLp1.integrable one_le_two).mono
        (measurable_of_countable _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k ↦ ?_)).const_mul 2
      have h1 : (((r + k : ℕ) : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r + k by omega))
      have h0 : 0 ≤ (((r + k : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (abs_nonneg (D1 k))
    have hi_inv1 : Integrable (fun k ↦ (((r + k : ℕ) : ℝ))⁻¹) νr1 := by
      simpa [Nat.cast_add, Nat.cast_one] using integrable_inv_pow_negBin r (r + 1) hp 1
    have hi_inv2 : Integrable (fun k ↦ (((r + k : ℕ) : ℝ) ^ 2)⁻¹) νr1 := by
      simpa [Nat.cast_add, Nat.cast_one] using integrable_inv_pow_negBin r (r + 1) hp 2
    have hi_c1 := integrable_fun_sub (integrable_const (1 / (r : ℝ) ^ 2))
      (hi_inv1.const_mul (2 * (r : ℝ)⁻¹))
    have hi_b := integrable_fun_sub (integrable_fun_add hi_sq hi_lin) hi_cross
    rw [show (fun k : ℕ ↦ (D k) ^ 2) = fun k ↦
        ((((D1 k) ^ 2 + (2 * (r : ℝ)⁻¹) * D1 k) - 2 * (D1 k * (((r + k : ℕ) : ℝ))⁻¹)) +
          (1 / (r : ℝ) ^ 2 - (2 * (r : ℝ)⁻¹) * (((r + k : ℕ) : ℝ))⁻¹)) +
          (((r + k : ℕ) : ℝ) ^ 2)⁻¹ from funext fun k ↦ by
        rw [show D k = D1 k + (r : ℝ)⁻¹ - (((r + k : ℕ) : ℝ))⁻¹ by linarith [hD_step k]]; ring,
      integral_add (integrable_fun_add hi_b hi_c1) hi_inv2, integral_add hi_b hi_c1,
      integral_sub (integrable_fun_add hi_sq hi_lin) hi_cross, integral_add hi_sq hi_lin,
      integral_sub (integrable_const _) (hi_inv1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hD1_int, hD1_inv_int]
    have hinv1 := integral_inv_add_negativeBinomialMeasure hr hp
    have hinv2 := integral_sq_inv_eq_mul_negBinInvMean hr hp
    dsimp only [νr1] at hinv1 hinv2 ⊢; rw [hinv1, hinv2]; field_simp [hr_pos.ne']; ring
  rw [hD_sq_int, hshift_int, ← hvr, ← hvr1] at hrec
  have hpr : p / (r : ℝ) * negBinInvMean r p = p * (negBinInvMean r p / (r : ℝ)) := by ring
  exact mul_left_cancel₀ hp.1.ne' (by linarith [hrec, hpr])

private lemma harmonicVar_pos {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < harmonicVar r p := by
  have hstep := harmonicVar_step hr hp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : negBinInvMean r p / (r : ℝ) < 1 / (r : ℝ) ^ 2 :=
    (div_lt_div_of_pos_right (negBinInvMean_lt_inv hr hp) hr_pos).trans_eq
      (by field_simp [hr_pos.ne'])
  linarith [show 0 ≤ harmonicVar (r + 1) p from variance_nonneg _ _]

private lemma variance_le_integral_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    variance X μ ≤ ∫ x, (X x - c) ^ 2 ∂μ := by
  have h1 : Integrable X μ := hX.integrable one_le_two
  have h2 : Integrable (fun x ↦ (X x) ^ 2) μ := hX.integrable_sq
  rw [variance_eq_sub hX, show ∫ x, (X ^ 2) x ∂μ = ∫ x, (X x) ^ 2 ∂μ from rfl,
    show (fun x ↦ (X x - c) ^ 2) = fun x ↦ ((X x) ^ 2 - (2 * c) * X x) + c ^ 2 by ext x; ring,
    integral_add (integrable_fun_sub h2 (h1.const_mul _)) (integrable_const _),
    integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  nlinarith [sq_nonneg ((∫ x, X x ∂μ) - c)]

private lemma integral_natCast_negBin {r p : ℝ} (hr : 0 ≤ r) (hp : p ∈ Ioo 0 1) :
    ∫ k : ℕ, (k : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure r p) = r * (1 - p) / p :=
  (integral_map (measurable_of_countable _).aemeasurable measurable_id.aestronglyMeasurable).symm
    |>.trans (TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr hp.1 hp.2.le)

private lemma integral_sq_natCast_negBin {r p : ℝ} (hr : 0 ≤ r) (hp : p ∈ Ioo 0 1) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂(TauCeti.Probability.negativeBinomialMeasure r p) =
      r * (1 - p) * (1 + r * (1 - p)) / p ^ 2 :=
  (integral_map (measurable_of_countable _).aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable).symm |>.trans
    (TauCeti.Probability.integral_sq_map_cast_negativeBinomialMeasure hr hp.1 hp.2.le)

private lemma tendsto_harmonicVar_atTop {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun R : ℕ ↦ harmonicVar R p) atTop (𝓝 0) := by
  have hbound : ∀ᶠ R : ℕ in atTop, 0 ≤ harmonicVar R p ∧
      harmonicVar R p ≤ (2 * (1 - p) / p ^ 2) * ((R : ℝ))⁻¹ + 2 * ((R : ℝ) ^ 2)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun R hR ↦ ⟨variance_nonneg _ _, ?_⟩⟩
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    let ν := TauCeti.Probability.negativeBinomialMeasure (R : ℝ) p
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hR0 hp.1 hp.2.le
    let μ : ℝ := (R : ℝ) * (1 - p) / p
    let m₀ : ℕ := ⌊μ⌋₊
    have hm_le : (m₀ : ℝ) ≤ μ :=
      Nat.floor_le (div_nonneg (mul_nonneg hR0 (sub_nonneg.mpr hp.2.le)) hp.1.le)
    have hm_lt : μ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one μ
    have hpt : ∀ k : ℕ, ((harmonic (R - 1 + k) : ℝ) - (harmonic (R - 1 + m₀) : ℝ)) ^ 2 ≤
        (2 * ((k : ℝ) - μ) ^ 2 + 2) / (R : ℝ) ^ 2 := fun k ↦ by
      have hsq : ((harmonic (R - 1 + k) : ℝ) - (harmonic (R - 1 + m₀) : ℝ)) ^ 2 ≤
          ((k : ℝ) - (m₀ : ℝ)) ^ 2 / (R : ℝ) ^ 2 := by
        simpa only [← sq, div_pow, sq_abs] using
          mul_self_le_mul_self (abs_nonneg _) (harmonic_add_sub_le R k m₀ hR)
      exact hsq.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (((k : ℝ) - μ) -
        (μ - (m₀ : ℝ))), show (μ - (m₀ : ℝ)) ^ 2 ≤ 1 by nlinarith]) (sq_nonneg _))
    have hdom_memLp : MemLp (fun k : ℕ ↦ (k : ℝ) - μ) 2 ν :=
      memLp_fun_sub (memLp_natCast_negBin (R : ℝ) hR0 hp 2) (memLp_const μ)
    have hvar_k : ∫ k, ((k : ℝ) - μ) ^ 2 ∂ν = (R : ℝ) * (1 - p) / p ^ 2 := by
      have h := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hR0 hp.1 hp.2.le
      rwa [← (hasLaw_map (measurable_of_countable _).aemeasurable :
          HasLaw (Nat.cast : ℕ → ℝ) (ν.map (Nat.cast : ℕ → ℝ)) ν).variance_eq,
        variance_eq_integral (measurable_of_countable _).aemeasurable,
        integral_natCast_negBin hR0 hp] at h
    refine ((variance_le_integral_sub_sq (memLp_harmonic_add_negBin (R - 1) hR0 hp 2)
        (harmonic (R - 1 + m₀) : ℝ)).trans (integral_mono
      ((memLp_fun_sub (memLp_harmonic_add_negBin (R - 1) hR0 hp 2) (memLp_const _)).integrable_sq)
      ((integrable_fun_add (hdom_memLp.integrable_sq.const_mul 2)
        (integrable_const 2)).div_const _) hpt)).trans_eq ?_
    rw [integral_div, integral_add (hdom_memLp.integrable_sq.const_mul 2) (integrable_const 2),
      integral_const_mul, hvar_k, integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [hRpos.ne', hp.1.ne']
  have h1 : Tendsto (fun R : ℕ ↦ ((R : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    (by simpa only [mul_zero, add_zero, inv_pow, zero_pow two_ne_zero] using
      (h1.const_mul _).add ((h1.pow 2).const_mul 2))

private lemma ibsLogOddsVarBound_eq_rat {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let u := p * (1 - p)
    let q := (r : ℝ) * ((r : ℝ) - 1) + u
    ibsLogOddsVarBound r p =
      ((4 * (r : ℝ) ^ 2 - (r : ℝ) - 1) * (2 * (r : ℝ) - 1) * (2 * (r : ℝ) - 3) -
          8 * u * q * (2 * (r : ℝ) - 4)) /
        (2 * q * (2 * (r : ℝ) - 1) ^ 2 * (2 * (r : ℝ) - 3)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hu0 : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hq : 0 < (r : ℝ) * ((r : ℝ) - 1) + p * (1 - p) := by nlinarith
  rw [ibsLogOddsVarBound_apply,
    show ((r : ℝ) - 1 + p) * ((r : ℝ) - p) = (r : ℝ) * ((r : ℝ) - 1) + p * (1 - p) by ring,
    show (r : ℝ) - 1 / 2 = (2 * (r : ℝ) - 1) / 2 by ring]
  set q : ℝ := (r : ℝ) * ((r : ℝ) - 1) + p * (1 - p)
  set a : ℝ := 2 * (r : ℝ) - 1; set b : ℝ := 2 * (r : ℝ) - 3
  have ha : a ≠ 0 := by dsimp [a]; linarith
  have hb : b ≠ 0 := by dsimp [b]; linarith
  rw [show ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) / (q * (a / 2)) =
        (4 * (r : ℝ) ^ 2 - (r : ℝ) - 1) * a * b / (2 * q * a ^ 2 * b) by
        field_simp [hq.ne', ha, hb]; ring,
    show p * (1 - p) / (a / 2) ^ 2 * (1 - 1 / b) =
        8 * (p * (1 - p)) * q * (2 * (r : ℝ) - 4) / (2 * q * a ^ 2 * b) by
        rw [show 2 * (r : ℝ) - 4 = b - 1 by dsimp [b]; ring]
        field_simp [hq.ne', ha, hb]; ring,
    ← sub_div]

private lemma ibsLogOddsVarBound_step_ge {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    1 / (m : ℝ) ^ 2 ≤ ibsLogOddsVarBound m p - ibsLogOddsVarBound (m + 1) p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set u := p * (1 - p); set t := 4 * u; set s := 1 - t
  have hu0 : 0 < u := mul_pos hp.1 (sub_pos.mpr hp.2)
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hs0 : 0 ≤ s := by dsimp [s, t]; nlinarith [sq_nonneg (2 * p - 1)]
  rw [ibsLogOddsVarBound_eq_rat (r := n + 2) (by omega) hp,
    ibsLogOddsVarBound_eq_rat (r := n + 2 + 1) (by omega) hp,
    show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring,
    show ((n + 2 + 1 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; ring]
  set r : ℝ := (n : ℝ) + 2; set q1 : ℝ := r * (r - 1) + u; set q2 : ℝ := (r + 1) * r + u
  rw [show ((n : ℝ) + 3) * ((n : ℝ) + 3 - 1) + u = q2 by dsimp [q2, r]; ring,
    show 2 * ((n : ℝ) + 3) - 3 = 2 * r - 1 by dsimp [r]; ring,
    show 2 * ((n : ℝ) + 3) - 1 = 2 * r + 1 by dsimp [r]; ring,
    show 2 * ((n : ℝ) + 3) - 4 = 2 * r - 2 by dsimp [r]; ring,
    show 4 * ((n : ℝ) + 3) ^ 2 - ((n : ℝ) + 3) - 1 = 4 * (r + 1) ^ 2 - (r + 1) - 1 by
      dsimp [r]; ring]
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hq1_pos : 0 < q1 := by dsimp [q1, r]; nlinarith
  have hq2_pos : 0 < q2 := by dsimp [q2, r]; nlinarith
  have hd1 : 0 < 2 * r - 3 := by dsimp [r]; linarith
  have hd2 : 0 < 2 * r - 1 := by dsimp [r]; linarith
  have hd3 : 0 < 2 * r + 1 := by dsimp [r]; linarith
  set A1 : ℝ := (4 * r ^ 2 - r - 1) * (2 * r - 1) * (2 * r - 3) - 8 * u * q1 * (2 * r - 4)
  set A2 : ℝ := (4 * (r + 1) ^ 2 - (r + 1) - 1) * (2 * r + 1) * (2 * r - 1) -
    8 * u * q2 * (2 * r - 2)
  set D : ℝ := 2 * r ^ 2 * q1 * q2 * (2 * r - 1) ^ 2 * (2 * r + 1) ^ 2 * (2 * r - 3)
  rw [← sub_nonneg, show (A1 / (2 * q1 * (2 * r - 1) ^ 2 * (2 * r - 3)) -
        A2 / (2 * q2 * (2 * r + 1) ^ 2 * (2 * r - 1))) - 1 / r ^ 2 =
      (A1 * q2 * (2 * r + 1) ^ 2 * r ^ 2 - A2 * q1 * (2 * r - 1) * (2 * r - 3) * r ^ 2 -
        2 * q1 * q2 * (2 * r - 1) ^ 2 * (2 * r + 1) ^ 2 * (2 * r - 3)) / D by
      dsimp only [D]; field_simp [hr_pos.ne', hq1_pos.ne', hq2_pos.ne', hd1.ne', hd2.ne', hd3.ne']]
  refine div_nonneg ?_ (by positivity)
  have hpoly : 8 * (A1 * q2 * (2 * r + 1) ^ 2 * r ^ 2 -
        A2 * q1 * (2 * r - 1) * (2 * r - 3) * r ^ 2 -
        2 * q1 * q2 * (2 * r - 1) ^ 2 * (2 * r + 1) ^ 2 * (2 * r - 3)) =
      (51840 * s ^ 3 + 149208 * s ^ 2 * t + 143439 * s * t ^ 2 + 46095 * t ^ 3) +
      (n : ℝ) * (288096 * s ^ 3 + 802216 * s ^ 2 * t + 737166 * s * t ^ 2 + 222958 * t ^ 3) +
      (n : ℝ) ^ 2 *
        (647584 * s ^ 3 + 1767366 * s ^ 2 * t + 1582580 * s * t ^ 2 + 462628 * t ^ 3) +
      (n : ℝ) ^ 3 *
        (789656 * s ^ 3 + 2127860 * s ^ 2 * t + 1876784 * s * t ^ 2 + 538488 * t ^ 3) +
      (n : ℝ) ^ 4 *
        (579400 * s ^ 3 + 1549008 * s ^ 2 * t + 1354728 * s * t ^ 2 + 385104 * t ^ 3) +
      (n : ℝ) ^ 5 *
        (264176 * s ^ 3 + 703168 * s ^ 2 * t + 612528 * s * t ^ 2 + 173536 * t ^ 3) +
      (n : ℝ) ^ 6 *
        (73504 * s ^ 3 + 195328 * s ^ 2 * t + 170016 * s * t ^ 2 + 48192 * t ^ 3) +
      (n : ℝ) ^ 7 *
        (11456 * s ^ 3 + 30464 * s ^ 2 * t + 26560 * s * t ^ 2 + 7552 * t ^ 3) +
      (n : ℝ) ^ 8 * (768 * s ^ 3 + 2048 * s ^ 2 * t + 1792 * s * t ^ 2 + 512 * t ^ 3) := by
    dsimp only [A1, A2, q1, q2, r]
    rw [show u = t / 4 by dsimp [t]; ring, show s = 1 - t from rfl]; ring
  linarith [show 0 ≤ 8 * (A1 * q2 * (2 * r + 1) ^ 2 * r ^ 2 -
      A2 * q1 * (2 * r - 1) * (2 * r - 3) * r ^ 2 -
      2 * q1 * q2 * (2 * r - 1) ^ 2 * (2 * r + 1) ^ 2 * (2 * r - 3)) by rw [hpoly]; positivity]

/-- For `2 ≤ r` and `p ∈ (0, 1)`, the rational bound `ibsLogOddsVarBound r p` is strictly less
than `1 / (r - 5 / 4)`. -/
theorem ibsLogOddsVarBound_lt_inv_sub {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ibsLogOddsVarBound r p < 1 / ((r : ℝ) - 5 / 4) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set u := p * (1 - p); set t := 4 * u
  have hu0 : 0 < u := mul_pos hp.1 (sub_pos.mpr hp.2)
  have ht0 : 0 < t := by dsimp [t]; linarith
  rw [ibsLogOddsVarBound_eq_rat hr hp, show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]
  set r : ℝ := (n : ℝ) + 2; set q : ℝ := r * (r - 1) + u
  set A : ℝ := (4 * r ^ 2 - r - 1) * (2 * r - 1) * (2 * r - 3) - 8 * u * q * (2 * r - 4)
  set a : ℝ := 2 * r - 1; set b : ℝ := 2 * r - 3; set c : ℝ := 4 * r - 5
  have hq_pos : 0 < q := by dsimp [q, r]; nlinarith
  have hc_pos : 0 < c := by dsimp [c, r]; linarith
  have hb_pos : 0 < b := by dsimp [b, r]; linarith
  have ha_pos : 0 < a := by dsimp [a, r]; linarith
  rw [← sub_pos, show 1 / (r - 5 / 4) - A / (2 * q * a ^ 2 * b) =
      (8 * q * a ^ 2 * b - A * c) / (2 * c * q * a ^ 2 * b) by
    rw [show r - 5 / 4 = c / 4 by dsimp [c]; ring]
    field_simp [hc_pos.ne', hq_pos.ne', ha_pos.ne', hb_pos.ne']; ring]
  refine div_pos ?_ (by positivity)
  have hpoly : 8 * q * a ^ 2 * b - A * c =
      (18 * t + 27) + (n : ℝ) * (3 * t ^ 2 + 84 * t + 93) +
      (n : ℝ) ^ 2 * (4 * t ^ 2 + 124 * t + 92) +
      (n : ℝ) ^ 3 * (76 * t + 28) + (n : ℝ) ^ 4 * (16 * t) := by
    dsimp only [A, q, a, b, c, r]; rw [show u = t / 4 by dsimp [t]; ring]; ring
  rw [hpoly]; positivity

private lemma ibsLogOddsVarBound_nonneg {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 ≤ ibsLogOddsVarBound r p := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hpq4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  rw [ibsLogOddsVarBound_apply]
  have hprod : ((r : ℝ) - 1 + p) * ((r : ℝ) - p) = (r : ℝ) * ((r : ℝ) - 1) + p * (1 - p) := by ring
  have hprod_pos : 0 < ((r : ℝ) - 1 + p) * ((r : ℝ) - p) := by rw [hprod]; nlinarith
  have hprod_le : ((r : ℝ) - 1 + p) * ((r : ℝ) - p) ≤ (r : ℝ) ^ 2 := by rw [hprod]; nlinarith
  have hhalf : 0 < (r : ℝ) - 1 / 2 := by linarith
  have ht1 := div_le_div_of_nonneg_left (show 0 ≤ (r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4 by nlinarith)
    (mul_pos hprod_pos hhalf) (mul_le_mul_of_nonneg_right hprod_le hhalf.le)
  have hsub1 : 1 - 1 / (2 * (r : ℝ) - 3) ≤ 1 := by
    have hpos : 0 < 1 / (2 * (r : ℝ) - 3) := one_div_pos.mpr (by linarith); linarith
  have ht2 : p * (1 - p) / ((r : ℝ) - 1 / 2) ^ 2 * (1 - 1 / (2 * (r : ℝ) - 3)) ≤
      (1 / 4) / ((r : ℝ) - 1 / 2) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsub1 (div_nonneg hpq.le (sq_nonneg _))).trans
      (by rw [mul_one]; exact div_le_div_of_nonneg_right hpq4 (sq_nonneg _))
  have hcmp : (1 / 4) / ((r : ℝ) - 1 / 2) ^ 2 ≤
      ((r : ℝ) ^ 2 - (r : ℝ) / 4 - 1 / 4) / ((r : ℝ) ^ 2 * ((r : ℝ) - 1 / 2)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hhalf) (mul_pos (by positivity) hhalf)]
    nlinarith [sq_nonneg ((r : ℝ) - 2)]
  linarith

private lemma tendsto_ibsLogOddsVarBound_atTop {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun R : ℕ ↦ ibsLogOddsVarBound R p) atTop (𝓝 0) := by
  have hbound : ∀ᶠ R : ℕ in atTop,
      0 ≤ ibsLogOddsVarBound R p ∧ ibsLogOddsVarBound R p ≤ 1 / ((R : ℝ) - 5 / 4) :=
    Filter.eventually_atTop.mpr ⟨2, fun R hR ↦
      ⟨ibsLogOddsVarBound_nonneg hR hp, (ibsLogOddsVarBound_lt_inv_sub hR hp).le⟩⟩
  have hlim : Tendsto (fun R : ℕ ↦ 1 / ((R : ℝ) - 5 / 4)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (-(5 / 4 : ℝ)) tendsto_natCast_atTop_atTop)).congr
      fun R ↦ (one_div _).symm
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hlim

/-- For `2 ≤ r` and `p ∈ (0, 1)`, the sum of the harmonic variances under
`negativeBinomialMeasure r p` and `negativeBinomialMeasure r (1 - p)` is strictly bounded above by
`ibsLogOddsVarBound r p`. -/
theorem variance_harmonic_add_negativeBinomialMeasure_add_lt {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    variance (fun k : ℕ ↦ (harmonic (r - 1 + k) : ℝ))
        (TauCeti.Probability.negativeBinomialMeasure r p) +
      variance (fun k : ℕ ↦ (harmonic (r - 1 + k) : ℝ))
        (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) <
      ibsLogOddsVarBound r p := by
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let f : ℕ → ℝ := fun m ↦ ibsLogOddsVarBound m p - (harmonicVar m p + harmonicVar m (1 - p))
  have hstep : ∀ m : ℕ, 2 ≤ m → f (m + 1) < f m := fun m hm ↦ by
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv1 : p / (m : ℝ) ^ 2 < negBinInvMean m p / (m : ℝ) :=
      (by field_simp [hm_pos.ne'] : p / (m : ℝ) ^ 2 = (p / (m : ℝ)) / (m : ℝ)).trans_lt
        (div_lt_div_of_pos_right (div_lt_negBinInvMean hm1 hp) hm_pos)
    have hdiv2 : (1 - p) / (m : ℝ) ^ 2 < negBinInvMean m (1 - p) / (m : ℝ) :=
      (by field_simp [hm_pos.ne'] : (1 - p) / (m : ℝ) ^ 2 = ((1 - p) / (m : ℝ)) / (m : ℝ)).trans_lt
        (div_lt_div_of_pos_right (div_lt_negBinInvMean hm1 hq) hm_pos)
    dsimp [f]
    linarith [harmonicVar_step hm1 hp, harmonicVar_step hm1 hq, ibsLogOddsVarBound_step_ge hm hp,
      show p / (m : ℝ) ^ 2 + (1 - p) / (m : ℝ) ^ 2 = 1 / (m : ℝ) ^ 2 by ring]
  have hanti : ∀ k : ℕ, f (k + (r + 1)) ≤ f (r + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + (r + 1) = (k + (r + 1)) + 1 by omega]
      exact (hstep (k + (r + 1)) (by omega)).le.trans ih
  have htend : Tendsto (fun k : ℕ ↦ f (k + (r + 1))) atTop (𝓝 0) := by
    have hf : Tendsto f atTop (𝓝 0) := by
      simpa only [sub_zero, add_zero] using (tendsto_ibsLogOddsVarBound_atTop hp).sub
        ((tendsto_harmonicVar_atTop hp).add (tendsto_harmonicVar_atTop hq))
    exact hf.comp (tendsto_add_atTop_nat (r + 1))
  have hpos : 0 < f r := lt_of_le_of_lt (le_of_tendsto' htend hanti) (hstep r hr)
  dsimp [f, harmonicVar] at hpos; linarith

/-! ### Universe-polymorphic estimator theorems -/

private lemma hasLaw_variance_fun_comp {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} (hX : HasLaw X μ P) {f : 𝓧 → ℝ}
    (hf : Measurable f) :
    variance (fun ω ↦ f (X ω)) P = variance f μ := by
  have h := hX.covariance_fun_comp hf.aemeasurable hf.aemeasurable
  have hcomp : (fun ω ↦ f (X ω)) = f ∘ X := rfl
  rwa [hcomp, covariance_self (hf.comp_aemeasurable hX.aemeasurable),
    covariance_self hf.aemeasurable] at h

private lemma integral_shift_negBin {m : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ∫ k, ((m + k : ℕ) : ℝ) ∂(TauCeti.Probability.negativeBinomialMeasure (m : ℝ) q) =
      (m : ℝ) / q := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hm0 hq.1 hq.2.le
  rw [show (fun k : ℕ ↦ ((m + k : ℕ) : ℝ)) = fun k : ℕ ↦ (m : ℝ) + (k : ℝ) by
      ext k; push_cast; ring,
    integral_add (integrable_const _) ((memLp_natCast_negBin (m : ℝ) hm0 hq 1).integrable le_rfl),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_natCast_negBin hm0 hq]
  field_simp [hq.1.ne']; ring

private lemma integral_sq_shift_negBin {m : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ∫ k, ((m + k : ℕ) : ℝ) ^ 2 ∂(TauCeti.Probability.negativeBinomialMeasure (m : ℝ) q) =
      (m : ℝ) * ((m : ℝ) + (1 - q)) / q ^ 2 := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  let ν := TauCeti.Probability.negativeBinomialMeasure (m : ℝ) q
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hm0 hq.1 hq.2.le
  have hk_memLp := memLp_natCast_negBin (m : ℝ) hm0 hq 2
  have hi1 := (hk_memLp.integrable one_le_two).const_mul (2 * (m : ℝ))
  rw [show (fun k : ℕ ↦ ((m + k : ℕ) : ℝ) ^ 2) =
      fun k : ℕ ↦ ((m : ℝ) ^ 2 + (2 * (m : ℝ)) * (k : ℝ)) + (k : ℝ) ^ 2 by
      ext k; push_cast; ring,
    integral_add (integrable_fun_add (integrable_const _) hi1) hk_memLp.integrable_sq,
    integral_add (integrable_const _) hi1, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_natCast_negBin hm0 hq, integral_sq_natCast_negBin hm0 hq]
  field_simp [hq.1.ne']; ring

private lemma indepFun_integral_comp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {μ₁ μ₂ : Measure ℕ} (hK₁ : HasLaw K₁ μ₁ P) (hK₂ : HasLaw K₂ μ₂ P)
    (hind : IndepFun K₁ K₂ P) (f₁ f₂ : ℕ → ℝ) :
    ∫ ω, f₁ (K₁ ω) * f₂ (K₂ ω) ∂P = (∫ k, f₁ k ∂μ₁) * (∫ k, f₂ k ∂μ₂) := by
  have h := (hind.comp (measurable_of_countable f₁) (measurable_of_countable f₂))
    |>.integral_mul_eq_mul_integral
      ((measurable_of_countable f₁).comp_aemeasurable hK₁.aemeasurable).aestronglyMeasurable
      ((measurable_of_countable f₂).comp_aemeasurable hK₂.aemeasurable).aestronglyMeasurable
  rw [show ((f₁ ∘ K₁) * (f₂ ∘ K₂)) = fun ω ↦ f₁ (K₁ ω) * f₂ (K₂ ω) from
      funext fun ω ↦ Pi.mul_apply _ _ ω,
    hK₁.integral_comp (measurable_of_countable f₁).aestronglyMeasurable,
    hK₂.integral_comp (measurable_of_countable f₂).aestronglyMeasurable] at h
  exact h

/-- The inverse-binomial odds estimator `ibsOddsEstimator r (K₁ ω) (K₂ ω)` belongs to `L²(P)` for
negative-binomial failure counts of shapes `r + 1` and `r - 1` (`r ≥ 2`, `p ∈ (0, 1)`). -/
theorem memLp_ibsOddsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P) :
    MemLp (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) 2 P := by
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  have hm0 : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hm0 hq.1 hq.2.le
  have hX₂_nu : MemLp (fun k : ℕ ↦ ((r - 1 + k : ℕ) : ℝ)) 2
      (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) := by
    rw [show (fun k : ℕ ↦ ((r - 1 + k : ℕ) : ℝ)) =
      fun k : ℕ ↦ ((r - 1 : ℕ) : ℝ) + (k : ℝ) by ext k; push_cast; ring]
    exact memLp_fun_add (memLp_const _) (memLp_natCast_negBin _ hm0 hq 2)
  have hdom : MemLp (fun ω ↦ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ((r - 1 + K₂ ω : ℕ) : ℝ)) 2 P :=
    (hK₂.memLp_comp hX₂_nu).const_mul _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) P :=
    ((measurable_of_countable (fun z : ℕ × ℕ ↦ ibsOddsEstimator r z.1 z.2)).comp_aemeasurable
      (hK₁.aemeasurable.prodMk hK₂.aemeasurable)).aestronglyMeasurable
  refine MemLp.mono hdom hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hinv : (((r + K₁ ω : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r + K₁ ω by omega))
  have h0 : 0 ≤ (((r + K₁ ω : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [ibsOddsEstimator_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    show (r : ℝ) * ((r - 1 + K₂ ω : ℕ) : ℝ) / (((r - 1 : ℕ) : ℝ) * ((r + K₁ ω : ℕ) : ℝ)) =
      ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * ((r - 1 + K₂ ω : ℕ) : ℝ) * (((r + K₁ ω : ℕ) : ℝ))⁻¹ by
      ring, abs_mul, abs_of_nonneg h0]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (abs_nonneg _)

/-- Unbiasedness of the inverse-binomial odds estimator: for `2 ≤ r`, `p ∈ (0, 1)`, and independent
negative-binomial failure counts `K₁ ~ NB(r + 1, p)` and `K₂ ~ NB(r - 1, 1 - p)`,
`E[ibsOddsEstimator r K₁ K₂] = p / (1 - p)`. -/
theorem integral_ibsOddsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    ∫ ω, ibsOddsEstimator r (K₁ ω) (K₂ ω) ∂P = p / (1 - p) := by
  have hr1 : 1 ≤ r := by omega
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let f₁ : ℕ → ℝ := fun k ↦ (((r + k : ℕ) : ℝ))⁻¹
  let f₂ : ℕ → ℝ := fun k ↦ ((r - 1 + k : ℕ) : ℝ)
  rw [show (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) =
      fun ω ↦ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * (f₁ (K₁ ω) * f₂ (K₂ ω)) by
      ext ω; rw [ibsOddsEstimator_apply]; dsimp [f₁, f₂]; ring,
    integral_const_mul, indepFun_integral_comp_mul hK₁ hK₂ hind f₁ f₂]
  dsimp [f₁, f₂]
  rw [Nat.cast_add, Nat.cast_one, integral_inv_add_negativeBinomialMeasure hr1 hp,
    integral_shift_negBin hq]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  field_simp [hr_ne, hr1_ne, hq_ne]

private lemma integral_sq_ibsOddsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    ∫ ω, (ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2 ∂P =
      ((r : ℝ) ^ 2 / ((r - 1 : ℕ) : ℝ) ^ 2) * ((p / (r : ℝ)) * negBinInvMean r p) *
        (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) + p) / (1 - p) ^ 2) := by
  have hr1 : 1 ≤ r := by omega
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let g₁ : ℕ → ℝ := fun k ↦ (((r + k : ℕ) : ℝ) ^ 2)⁻¹
  let g₂ : ℕ → ℝ := fun k ↦ ((r - 1 + k : ℕ) : ℝ) ^ 2
  rw [show (fun ω ↦ (ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2) =
      fun ω ↦ ((r : ℝ) ^ 2 / ((r - 1 : ℕ) : ℝ) ^ 2) * (g₁ (K₁ ω) * g₂ (K₂ ω)) by
      ext ω; rw [ibsOddsEstimator_apply]; dsimp [g₁, g₂]; ring,
    integral_const_mul, indepFun_integral_comp_mul hK₁ hK₂ hind g₁ g₂]
  dsimp [g₁, g₂]
  rw [Nat.cast_add, Nat.cast_one, integral_sq_inv_eq_mul_negBinInvMean hr1 hp,
    show ∫ k, ((r - 1 + k : ℕ) : ℝ) ^ 2
        ∂(TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) =
      ((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) + p) / (1 - p) ^ 2 by
      simpa only [show 1 - (1 - p) = p by ring] using integral_sq_shift_negBin (m := r - 1) hq,
    ← mul_assoc]

/-- The inverse-binomial odds estimator has strictly positive variance for `2 ≤ r` and
`p ∈ (0, 1)`. -/
theorem variance_ibsOddsEstimator_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    0 < variance (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) P := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  rw [variance_eq_sub (memLp_ibsOddsEstimator hr hp hK₁ hK₂),
    integral_ibsOddsEstimator hr hp hK₁ hK₂ hind,
    show ∫ ω, ((fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2) ω ∂P =
      ∫ ω, (ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2 ∂P from rfl,
    integral_sq_ibsOddsEstimator hr hp hK₁ hK₂ hind]
  have hlt1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (div_lt_negBinInvMean hr1 hp) (div_pos hp.1 hr_pos))
    (div_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hr1_pos)))
    (div_pos (mul_pos hr1_pos (add_pos hr1_pos hp.1)) (sq_pos_of_pos hq_pos))
  have hrew : ((r : ℝ) ^ 2 / ((r - 1 : ℕ) : ℝ) ^ 2) * ((p / (r : ℝ)) * (p / (r : ℝ))) *
        (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) + p) / (1 - p) ^ 2) - (p / (1 - p)) ^ 2 =
      p ^ 3 / (((r - 1 : ℕ) : ℝ) * (1 - p) ^ 2) := by
    field_simp [hr_pos.ne', hr1_pos.ne', hq_pos.ne']; ring
  linarith [show 0 < p ^ 3 / (((r - 1 : ℕ) : ℝ) * (1 - p) ^ 2) from
    div_pos (pow_pos hp.1 3) (mul_pos hr1_pos (sq_pos_of_pos hq_pos))]

/-- Sharp relative-variance bound for the inverse-binomial odds estimator: for `2 ≤ r` and
`p ∈ (0, 1)`, `Var[ibsOddsEstimator r K₁ K₂] / (p / (1 - p))² <
(1 / (r - 1)) * (1 - p(1 - p) / (r - 1 + 2p))`. -/
theorem variance_ibsOddsEstimator_div_sq_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) P / (p / (1 - p)) ^ 2 <
      1 / ((r : ℝ) - 1) * (1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)) := by
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
  have hr1_pos : 0 < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hodds_pos : 0 < (p / (1 - p)) ^ 2 := sq_pos_of_pos (div_pos hp.1 hq_pos)
  rw [variance_eq_sub (memLp_ibsOddsEstimator hr hp hK₁ hK₂),
    integral_ibsOddsEstimator hr hp hK₁ hK₂ hind,
    show ∫ ω, ((fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2) ω ∂P =
      ∫ ω, (ibsOddsEstimator r (K₁ ω) (K₂ ω)) ^ 2 ∂P from rfl,
    integral_sq_ibsOddsEstimator hr hp hK₁ hK₂ hind, sub_div, div_self hodds_pos.ne']
  have hc1 : 0 < (r : ℝ) ^ 2 / ((r - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hr1_cast]; exact div_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hr1_pos)
  have hc2 : 0 < ((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) + p) / (1 - p) ^ 2 := by
    rw [hr1_cast]; exact div_pos (mul_pos hr1_pos (add_pos hr1_pos hp.1)) (sq_pos_of_pos hq_pos)
  have hdiv := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (negBinInvMean_lt_upper hr hp) (div_pos hp.1 hr_pos)) hc1) hc2)
    hodds_pos
  have hid : ((r : ℝ) ^ 2 / ((r - 1 : ℕ) : ℝ) ^ 2) *
          ((p / (r : ℝ)) * (p * ((r : ℝ) + p) / ((r : ℝ) * ((r : ℝ) - 1 + 2 * p)))) *
          (((r - 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) + p) / (1 - p) ^ 2) /
        (p / (1 - p)) ^ 2 - 1 =
      1 / ((r : ℝ) - 1) * (1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)) := by
    rw [hr1_cast]
    have hden : (r : ℝ) - 1 + 2 * p ≠ 0 := by linarith [hp.1]
    rw [show ((r : ℝ) ^ 2 / ((r : ℝ) - 1) ^ 2) *
          ((p / (r : ℝ)) * (p * ((r : ℝ) + p) / ((r : ℝ) * ((r : ℝ) - 1 + 2 * p)))) *
          (((r : ℝ) - 1) * (((r : ℝ) - 1) + p) / (1 - p) ^ 2) / (p / (1 - p)) ^ 2 =
        (((r : ℝ) + p) * ((r : ℝ) - 1 + p)) / (((r : ℝ) - 1) * ((r : ℝ) - 1 + 2 * p)) by
        field_simp [hr_pos.ne', hr1_pos.ne', hp.1.ne', hq_pos.ne', hden],
      div_sub_one (mul_ne_zero hr1_pos.ne' hden),
      show 1 / ((r : ℝ) - 1) * (1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)) =
        (((r : ℝ) - 1 + 2 * p) - p * (1 - p)) / (((r : ℝ) - 1) * ((r : ℝ) - 1 + 2 * p)) by
        rw [one_sub_div hden, one_div_mul_eq_div, div_div, mul_comm ((r : ℝ) - 1 + 2 * p)]]
    congr 1; ring
  linarith

/-- Non-strict form of `variance_ibsOddsEstimator_div_sq_lt`. -/
theorem variance_ibsOddsEstimator_div_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) P / (p / (1 - p)) ^ 2 ≤
      1 / ((r : ℝ) - 1) * (1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p)) :=
  (variance_ibsOddsEstimator_div_sq_lt hr hp hK₁ hK₂ hind).le

/-- Uniform (`p`-independent) relative-variance bound for the inverse-binomial odds estimator:
`Var[ibsOddsEstimator r K₁ K₂] / (p / (1 - p))² < 1 / (r - 1)`. -/
theorem variance_ibsOddsEstimator_div_sq_lt_inv_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ}
    (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure ((r + 1 : ℕ) : ℝ) p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure ((r - 1 : ℕ) : ℝ) (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsOddsEstimator r (K₁ ω) (K₂ ω)) P / (p / (1 - p)) ^ 2 <
      1 / ((r : ℝ) - 1) := by
  have hr1_pos : 0 < (r : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr]
  have hfac : 1 - p * (1 - p) / ((r : ℝ) - 1 + 2 * p) < 1 := by
    rw [sub_lt_self_iff]; exact div_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (by linarith [hp.1])
  exact (variance_ibsOddsEstimator_div_sq_lt hr hp hK₁ hK₂ hind).trans
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hfac (one_div_pos.mpr hr1_pos))

/-- The inverse-binomial log-odds estimator `ibsLogOddsEstimator r (K₁ ω) (K₂ ω)` belongs to
`L²(P)` for negative-binomial failure counts of shape `r` (`p ∈ (0, 1)`). -/
theorem memLp_ibsLogOddsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P) :
    MemLp (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) 2 P := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  rw [show (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) =
      fun ω ↦ (harmonic (r - 1 + K₂ ω) : ℝ) - (harmonic (r - 1 + K₁ ω) : ℝ) by
      ext ω; rw [ibsLogOddsEstimator_apply]; ring]
  exact memLp_fun_sub (hK₂.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hq 2))
    (hK₁.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hp 2))

/-- Unbiasedness of the inverse-binomial log-odds estimator: for `2 ≤ r`, `p ∈ (0, 1)`, and
negative-binomial failure counts `K₁ ~ NB(r, p)` and `K₂ ~ NB(r, 1 - p)`,
`E[ibsLogOddsEstimator r K₁ K₂] = log (p / (1 - p))`. -/
theorem integral_ibsLogOddsEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P) :
    ∫ ω, ibsLogOddsEstimator r (K₁ ω) (K₂ ω) ∂P = Real.log (p / (1 - p)) := by
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let h : ℕ → ℝ := fun k ↦ (harmonic (r - 1 + k) : ℝ)
  rw [show (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) =
      fun ω ↦ (h ∘ K₂) ω - (h ∘ K₁) ω by ext ω; rw [ibsLogOddsEstimator_apply]; dsimp [h]; ring,
    integral_sub ((hK₂.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hq 2)).integrable
        one_le_two)
      ((hK₁.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hp 2)).integrable one_le_two),
    hK₂.integral_comp (measurable_of_countable h).aestronglyMeasurable,
    hK₁.integral_comp (measurable_of_countable h).aestronglyMeasurable]
  dsimp [h]
  rw [integral_harmonic_add_negativeBinomialMeasure hr1 hq,
    integral_harmonic_add_negativeBinomialMeasure hr1 hp, Real.log_div hp.1.ne' hq.1.ne']; ring

private lemma variance_ibsLogOddsEstimator_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P =
      harmonicVar r p + harmonicVar r (1 - p) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  let h : ℕ → ℝ := fun k ↦ (harmonic (r - 1 + k) : ℝ)
  let h₁ : ℕ → ℝ := fun k ↦ -h k
  have hindH : IndepFun (h₁ ∘ K₁) (h ∘ K₂) P :=
    hind.comp (measurable_of_countable h₁) (measurable_of_countable h)
  have h1 : MemLp (h₁ ∘ K₁) 2 P :=
    (hK₁.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hp 2)).neg
  have h2 : MemLp (h ∘ K₂) 2 P :=
    hK₂.memLp_comp (memLp_harmonic_add_negBin (r - 1) hr0 hq 2)
  have hneg : variance (h₁ ∘ K₁) P = variance (fun ω ↦ h (K₁ ω)) P :=
    variance_fun_neg (X := fun ω ↦ h (K₁ ω)) (μ := P)
  rw [show (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) =
      fun ω ↦ (h₁ ∘ K₁) ω + (h ∘ K₂) ω from
      funext fun ω ↦ ibsLogOddsEstimator_apply r (K₁ ω) (K₂ ω),
    hindH.variance_fun_add h1 h2, hneg,
    hasLaw_variance_fun_comp hK₁ (measurable_of_countable h),
    show (h ∘ K₂) = fun ω ↦ h (K₂ ω) from rfl,
    hasLaw_variance_fun_comp hK₂ (measurable_of_countable h)]
  rfl

/-- The inverse-binomial log-odds estimator has strictly positive variance for `2 ≤ r` and
`p ∈ (0, 1)`. -/
theorem variance_ibsLogOddsEstimator_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    0 < variance (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P := by
  have hq : 1 - p ∈ Ioo 0 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  rw [variance_ibsLogOddsEstimator_eq_add hp hK₁ hK₂ hind]
  exact add_pos (harmonicVar_pos (by omega) hp) (harmonicVar_pos (by omega) hq)

/-- Sharp variance bound for the inverse-binomial log-odds estimator: for `2 ≤ r`, `p ∈ (0, 1)`,
and independent `K₁ ~ NB(r, p)`, `K₂ ~ NB(r, 1 - p)`,
`Var[ibsLogOddsEstimator r K₁ K₂] < ibsLogOddsVarBound r p`. -/
theorem variance_ibsLogOddsEstimator_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P < ibsLogOddsVarBound r p := by
  rw [variance_ibsLogOddsEstimator_eq_add hp hK₁ hK₂ hind]
  exact variance_harmonic_add_negativeBinomialMeasure_add_lt hr hp

/-- Uniform (`p`-independent) variance bound for the inverse-binomial log-odds estimator:
`Var[ibsLogOddsEstimator r K₁ K₂] < 1 / (r - 5 / 4)`. -/
theorem variance_ibsLogOddsEstimator_lt_inv_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K₁ K₂ : Ω → ℕ} {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : p ∈ Ioo 0 1)
    (hK₁ : HasLaw K₁ (TauCeti.Probability.negativeBinomialMeasure r p) P)
    (hK₂ : HasLaw K₂ (TauCeti.Probability.negativeBinomialMeasure r (1 - p)) P)
    (hind : IndepFun K₁ K₂ P) :
    variance (fun ω ↦ ibsLogOddsEstimator r (K₁ ω) (K₂ ω)) P < 1 / ((r : ℝ) - 5 / 4) :=
  (variance_ibsLogOddsEstimator_lt hr hp hK₁ hK₂ hind).trans (ibsLogOddsVarBound_lt_inv_sub hr hp)

end ProbabilityTheory

end
