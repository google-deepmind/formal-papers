module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Two-Hypotheses Minimax Lower Bounds and Product KL Tensorization

Finite-product finiteness and real-valued tensorization corollaries for Kullback–Leibler divergence
(`InformationTheory.klDiv`) on top of `InformationTheory.klDiv_pi_eq_sum` and
`InformationTheory.klDiv_pi_const`, together with Le Cam / Tsybakov two-hypotheses minimax lower
bounds in total-variation, Pinsker, and Bretagnolle–Huber forms.

The two-hypotheses reduction operates on an arbitrary measurable observation space `(X, mX)` and an
arbitrary pseudometric target space `(E, d)` without `BorelSpace E` or second countability,
requiring only measurability of the single error event `{x | s ≤ dist (θhat x) θ₀}` (or `<`).
Total-variation bounds use `PaperLib`'s `[0, 1]`-normalized `ProbabilityTheory.probTvDist`
(`probTvDist P₀ P₁ = (1 / 2) * tvDist P₀ P₁ = ⨆ A (MeasurableSet A), |P₀.real A - P₁.real A|`).
Real-valued KL bounds guard `ENNReal.toReal` / `ENNReal.ofReal` with `≠ ∞` or `0 ≤ α`, and minimax
`iInf`/`iSup` theorems carry an explicit `Estim.Nonempty` hypothesis while establishing `BddAbove`
internally from the probability-measure assumption.

## Main declarations

- `InformationTheory.klDiv_pi_ne_top_iff`, `InformationTheory.toReal_klDiv_pi_eq_sum`,
  `InformationTheory.klDiv_pi_const_ne_top`, `InformationTheory.toReal_klDiv_pi_const`,
  `InformationTheory.toReal_klDiv_pi_fin_const`: finite-product KL finiteness and `.toReal` laws.
- `ProbabilityTheory.two_hypotheses_tv_sum_lower_bound`, `_lt`, `two_hypotheses_tv_lower_bound`,
  `_lt`, `two_hypotheses_pinsker_lower_bound`, `_lt`,
  `two_hypotheses_bretagnolleHuber_sqrt_lower_bound`, `_lt`,
  `two_hypotheses_bretagnolleHuber_lower_bound`, `_lt`: two-hypotheses TV, Pinsker, and
  Bretagnolle–Huber error-probability lower bounds (non-strict and strict threshold forms).
- `ProbabilityTheory.minimax_risk_ge_of_two_hypotheses_tv`, `_lt`,
  `minimax_risk_ge_of_two_hypotheses_pinsker`, `_lt`,
  `minimax_risk_ge_of_two_hypotheses_kl`, `_lt`,
  `minimax_risk_iid_ge_of_two_hypotheses_kl`, `_lt`: general and i.i.d. minimax `iInf`/`iSup`
  lower bounds.
- `ProbabilityTheory.gaussianShift_minimax_rate_lower_bound`, `_lt`,
  `two_hypotheses_sharpness_equal_targets`, `two_hypotheses_sharpness_klDiv_top`: exact $N^{-1/2}$
  Gaussian location rate witnesses and sharpness counterexamples.

## References

* Shamindra Shrotriya, Matey Neykov, *Adversarial Sign-Corrupted Isotonic Regression*,
  arXiv:2207.07075 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

/-! ### Finite-product KL finiteness and real-valued tensorization -/

namespace InformationTheory

section ProductTensorizationReal

/-- The Kullback–Leibler divergence between two finite products of probability measures is finite
if and only if every coordinate Kullback–Leibler divergence is finite. -/
theorem klDiv_pi_ne_top_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) ≠ ∞ ↔ ∀ i : ι, klDiv (μ i) (ν i) ≠ ∞ := by
  rw [klDiv_pi_eq_sum, ENNReal.sum_ne_top]
  simp

/-- Real-valued finite-product tensorization of Kullback–Leibler divergence: when every coordinate
divergence `klDiv (μ i) (ν i)` is finite,
`(klDiv (Measure.pi μ) (Measure.pi ν)).toReal = ∑ i, (klDiv (μ i) (ν i)).toReal`. -/
theorem toReal_klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hfin : ∀ i : ι, klDiv (μ i) (ν i) ≠ ∞) :
    (klDiv (Measure.pi μ) (Measure.pi ν)).toReal = ∑ i : ι, (klDiv (μ i) (ν i)).toReal := by
  rw [klDiv_pi_eq_sum, ENNReal.toReal_sum fun i _ ↦ hfin i]

/-- If two probability measures have finite Kullback–Leibler divergence, then their finite i.i.d.
product measures also have finite Kullback–Leibler divergence. -/
theorem klDiv_pi_const_ne_top {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    klDiv (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν) ≠ ∞ := by
  rw [klDiv_pi_const]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin

/-- Real-valued constant finite-product tensorization of Kullback–Leibler divergence:
`(klDiv (μ^{⊗ ι}) (ν^{⊗ ι})).toReal = Fintype.card ι * (klDiv μ ν).toReal`. -/
theorem toReal_klDiv_pi_const {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (klDiv (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι ↦ ν)).toReal =
      (Fintype.card ι : ℝ) * (klDiv μ ν).toReal := by
  rw [klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Real-valued `Fin n`-indexed i.i.d. tensorization of Kullback–Leibler divergence:
`(klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)).toReal =
  n * (klDiv μ ν).toReal`. -/
theorem toReal_klDiv_pi_fin_const {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    (klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)).toReal =
      (n : ℝ) * (klDiv μ ν).toReal := by
  simpa using toReal_klDiv_pi_const (ι := Fin n) μ ν

end ProductTensorizationReal

end InformationTheory

/-! ### Two-hypotheses total-variation, Pinsker, and Bretagnolle–Huber lower bounds -/

namespace ProbabilityTheory

section SeparationHelpers

variable {X E : Type*} [PseudoMetricSpace E]

private lemma compl_le_dist_subset {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁)
    (θhat : X → E) :
    {x | s ≤ dist (θhat x) θ₀}ᶜ ⊆ {x | s ≤ dist (θhat x) θ₁} := by
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
  have htri : dist θ₀ θ₁ ≤ dist (θhat x) θ₀ + dist (θhat x) θ₁ := by
    rw [dist_comm (θhat x) θ₀]
    exact dist_triangle θ₀ (θhat x) θ₁
  linarith

private lemma compl_lt_dist_subset {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁)
    (θhat : X → E) :
    {x | s < dist (θhat x) θ₀}ᶜ ⊆ {x | s < dist (θhat x) θ₁} := by
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hx ⊢
  have htri : dist θ₀ θ₁ ≤ dist (θhat x) θ₀ + dist (θhat x) θ₁ := by
    rw [dist_comm (θhat x) θ₀]
    exact dist_triangle θ₀ (θhat x) θ₁
  linarith

end SeparationHelpers

section TwoHypothesesReduction

variable {X : Type*} [MeasurableSpace X]

private lemma one_sub_probTvDist_le_add_of_compl_subset
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hsub : A₀ᶜ ⊆ A₁) :
    1 - probTvDist P₀ P₁ ≤ P₀.real A₀ + P₁.real A₁ := by
  have hmono : P₁.real A₀ᶜ ≤ P₁.real A₁ := measureReal_mono hsub
  have hcompl : P₁.real A₀ᶜ = 1 - P₁.real A₀ := probReal_compl_eq_one_sub hA₀
  have htv : |P₀.real A₀ - P₁.real A₀| ≤ probTvDist P₀ P₁ :=
    abs_measureReal_sub_le_probTvDist P₀ P₁ hA₀
  linarith [neg_le_abs (P₀.real A₀ - P₁.real A₀)]

private lemma half_sub_probTvDist_le_max_of_compl_subset
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hsub : A₀ᶜ ⊆ A₁) :
    (1 - probTvDist P₀ P₁) / 2 ≤ max (P₀.real A₀) (P₁.real A₁) := by
  have hsum := one_sub_probTvDist_le_add_of_compl_subset P₀ P₁ hA₀ hsub
  linarith [le_max_left (P₀.real A₀) (P₁.real A₁), le_max_right (P₀.real A₀) (P₁.real A₁)]

private lemma pinsker_le_max_of_compl_subset
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hfin : klDiv P₁ P₀ ≠ ∞)
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hsub : A₀ᶜ ⊆ A₁) :
    (1 - Real.sqrt ((klDiv P₁ P₀).toReal / 2)) / 2 ≤ max (P₀.real A₀) (P₁.real A₁) := by
  have htv := half_sub_probTvDist_le_max_of_compl_subset P₀ P₁ hA₀ hsub
  have hpin : probTvDist P₀ P₁ ≤ Real.sqrt ((klDiv P₁ P₀).toReal / 2) := by
    rw [probTvDist_comm]
    exact probTvDist_le_sqrt_half_klDiv hfin
  linarith

private lemma bretagnolleHuber_sqrt_le_max_of_compl_subset
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hfin : klDiv P₁ P₀ ≠ ∞)
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hsub : A₀ᶜ ⊆ A₁) :
    (1 - Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))) / 2 ≤
      max (P₀.real A₀) (P₁.real A₁) := by
  have hbh := one_sub_sqrt_one_sub_exp_le_measureReal_compl_add (μ := P₁) (ν := P₀) hfin hA₀
  have hmono : P₁.real A₀ᶜ ≤ P₁.real A₁ := measureReal_mono hsub
  linarith [le_max_left (P₀.real A₀) (P₁.real A₁), le_max_right (P₀.real A₀) (P₁.real A₁)]

private lemma bretagnolleHuber_le_max_of_compl_subset
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hfin : klDiv P₁ P₀ ≠ ∞)
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hsub : A₀ᶜ ⊆ A₁) :
    (1 / 4 : ℝ) * Real.exp (-(klDiv P₁ P₀).toReal) ≤ max (P₀.real A₀) (P₁.real A₁) := by
  have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (μ := P₁) (ν := P₀) hfin hA₀
  have hmono : P₁.real A₀ᶜ ≤ P₁.real A₁ := measureReal_mono hsub
  linarith [le_max_left (P₀.real A₀) (P₁.real A₁), le_max_right (P₀.real A₀) (P₁.real A₁)]

variable {E : Type*} [PseudoMetricSpace E]

/-- **Le Cam / Tsybakov two-hypotheses total-variation sum lower bound (non-strict threshold)**:
for probability measures `P₀, P₁` on `X`, targets `θ₀, θ₁` in a pseudometric space `E` with
`2 * s ≤ dist θ₀ θ₁`, and any estimator `θhat : X → E` with measurable error event
`{x | s ≤ dist (θhat x) θ₀}`, the sum of error probabilities is at least
`1 - probTvDist P₀ P₁`. Here `probTvDist P₀ P₁ = (1 / 2) * tvDist P₀ P₁ =
⨆ A (MeasurableSet A), |P₀.real A - P₁.real A|`. -/
theorem two_hypotheses_tv_sum_lower_bound
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁)
    (θhat : X → E) (hmeas : MeasurableSet {x | s ≤ dist (θhat x) θ₀}) :
    1 - probTvDist P₀ P₁ ≤
      P₀.real {x | s ≤ dist (θhat x) θ₀} + P₁.real {x | s ≤ dist (θhat x) θ₁} :=
  one_sub_probTvDist_le_add_of_compl_subset P₀ P₁ hmeas (compl_le_dist_subset hsep θhat)

/-- **Le Cam / Tsybakov two-hypotheses total-variation sum lower bound (strict threshold)**:
when `2 * s < dist θ₀ θ₁` and `{x | s < dist (θhat x) θ₀}` is measurable, the sum of strict error
probabilities under `P₀` and `P₁` is at least `1 - probTvDist P₀ P₁`. -/
theorem two_hypotheses_tv_sum_lower_bound_lt
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁)
    (θhat : X → E) (hmeas : MeasurableSet {x | s < dist (θhat x) θ₀}) :
    1 - probTvDist P₀ P₁ ≤
      P₀.real {x | s < dist (θhat x) θ₀} + P₁.real {x | s < dist (θhat x) θ₁} :=
  one_sub_probTvDist_le_add_of_compl_subset P₀ P₁ hmeas (compl_lt_dist_subset hsep θhat)

/-- **Le Cam / Tsybakov two-hypotheses total-variation minimax reduction (non-strict threshold)**:
when `2 * s ≤ dist θ₀ θ₁` and `{x | s ≤ dist (θhat x) θ₀}` is measurable, the maximum error
probability across `P₀` and `P₁` is at least `(1 - probTvDist P₀ P₁) / 2`. -/
theorem two_hypotheses_tv_lower_bound
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁)
    (θhat : X → E) (hmeas : MeasurableSet {x | s ≤ dist (θhat x) θ₀}) :
    (1 - probTvDist P₀ P₁) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
  half_sub_probTvDist_le_max_of_compl_subset P₀ P₁ hmeas (compl_le_dist_subset hsep θhat)

/-- **Le Cam / Tsybakov two-hypotheses total-variation minimax reduction (strict threshold)**:
when `2 * s < dist θ₀ θ₁` and `{x | s < dist (θhat x) θ₀}` is measurable, the maximum strict error
probability across `P₀` and `P₁` is at least `(1 - probTvDist P₀ P₁) / 2`. -/
theorem two_hypotheses_tv_lower_bound_lt
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁)
    (θhat : X → E) (hmeas : MeasurableSet {x | s < dist (θhat x) θ₀}) :
    (1 - probTvDist P₀ P₁) / 2 ≤
      max (P₀.real {x | s < dist (θhat x) θ₀}) (P₁.real {x | s < dist (θhat x) θ₁}) :=
  half_sub_probTvDist_le_max_of_compl_subset P₀ P₁ hmeas (compl_lt_dist_subset hsep θhat)

/-- **Two-hypotheses Pinsker lower bound (non-strict threshold)**: when `2 * s ≤ dist θ₀ θ₁`,
`klDiv P₁ P₀ ≠ ∞`, and `{x | s ≤ dist (θhat x) θ₀}` is measurable, the maximum error probability
across `P₀` and `P₁` is at least `(1 - √((klDiv P₁ P₀).toReal / 2)) / 2`. -/
theorem two_hypotheses_pinsker_lower_bound
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s ≤ dist (θhat x) θ₀}) :
    (1 - Real.sqrt ((klDiv P₁ P₀).toReal / 2)) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
  pinsker_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_le_dist_subset hsep θhat)

/-- **Two-hypotheses Pinsker lower bound (strict threshold)**: when `2 * s < dist θ₀ θ₁`,
`klDiv P₁ P₀ ≠ ∞`, and `{x | s < dist (θhat x) θ₀}` is measurable, the maximum strict error
probability across `P₀` and `P₁` is at least `(1 - √((klDiv P₁ P₀).toReal / 2)) / 2`. -/
theorem two_hypotheses_pinsker_lower_bound_lt
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s < dist (θhat x) θ₀}) :
    (1 - Real.sqrt ((klDiv P₁ P₀).toReal / 2)) / 2 ≤
      max (P₀.real {x | s < dist (θhat x) θ₀}) (P₁.real {x | s < dist (θhat x) θ₁}) :=
  pinsker_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_lt_dist_subset hsep θhat)

/-- **Sharp square-root Bretagnolle–Huber two-hypotheses lower bound (non-strict threshold)**:
when `2 * s ≤ dist θ₀ θ₁`, `klDiv P₁ P₀ ≠ ∞`, and `{x | s ≤ dist (θhat x) θ₀}` is measurable, the
maximum error probability across `P₀` and `P₁` is at least
`(1 - √(1 - exp (-(klDiv P₁ P₀).toReal))) / 2`. -/
theorem two_hypotheses_bretagnolleHuber_sqrt_lower_bound
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s ≤ dist (θhat x) θ₀}) :
    (1 - Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))) / 2 ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
  bretagnolleHuber_sqrt_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_le_dist_subset hsep θhat)

/-- **Sharp square-root Bretagnolle–Huber two-hypotheses lower bound (strict threshold)**:
when `2 * s < dist θ₀ θ₁`, `klDiv P₁ P₀ ≠ ∞`, and `{x | s < dist (θhat x) θ₀}` is measurable, the
maximum strict error probability across `P₀` and `P₁` is at least
`(1 - √(1 - exp (-(klDiv P₁ P₀).toReal))) / 2`. -/
theorem two_hypotheses_bretagnolleHuber_sqrt_lower_bound_lt
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s < dist (θhat x) θ₀}) :
    (1 - Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))) / 2 ≤
      max (P₀.real {x | s < dist (θhat x) θ₀}) (P₁.real {x | s < dist (θhat x) θ₁}) :=
  bretagnolleHuber_sqrt_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_lt_dist_subset hsep θhat)

/-- **Exponential Bretagnolle–Huber two-hypotheses lower bound (non-strict threshold)**:
when `2 * s ≤ dist θ₀ θ₁`, `klDiv P₁ P₀ ≠ ∞`, and `{x | s ≤ dist (θhat x) θ₀}` is measurable, the
maximum error probability across `P₀` and `P₁` is at least
`(1 / 4) * exp (-(klDiv P₁ P₀).toReal)`. -/
theorem two_hypotheses_bretagnolleHuber_lower_bound
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s ≤ dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s ≤ dist (θhat x) θ₀}) :
    (1 / 4 : ℝ) * Real.exp (-(klDiv P₁ P₀).toReal) ≤
      max (P₀.real {x | s ≤ dist (θhat x) θ₀}) (P₁.real {x | s ≤ dist (θhat x) θ₁}) :=
  bretagnolleHuber_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_le_dist_subset hsep θhat)

/-- **Exponential Bretagnolle–Huber two-hypotheses lower bound (strict threshold)**:
when `2 * s < dist θ₀ θ₁`, `klDiv P₁ P₀ ≠ ∞`, and `{x | s < dist (θhat x) θ₀}` is measurable, the
maximum strict error probability across `P₀` and `P₁` is at least
`(1 / 4) * exp (-(klDiv P₁ P₀).toReal)`. -/
theorem two_hypotheses_bretagnolleHuber_lower_bound_lt
    (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {θ₀ θ₁ : E} {s : ℝ} (hsep : 2 * s < dist θ₀ θ₁) (hfin : klDiv P₁ P₀ ≠ ∞)
    (θhat : X → E) (hmeas : MeasurableSet {x | s < dist (θhat x) θ₀}) :
    (1 / 4 : ℝ) * Real.exp (-(klDiv P₁ P₀).toReal) ≤
      max (P₀.real {x | s < dist (θhat x) θ₀}) (P₁.real {x | s < dist (θhat x) θ₁}) :=
  bretagnolleHuber_le_max_of_compl_subset P₀ P₁ hfin hmeas (compl_lt_dist_subset hsep θhat)

end TwoHypothesesReduction

/-! ### Minimax `iInf`/`iSup` lower bounds over estimator classes and parameter sets -/

section MinimaxHelpers

variable {β X : Type*} [MeasurableSpace X]

private lemma bddAbove_measureReal_event {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (S : β → Set X) :
    BddAbove (range fun θ : Θ ↦ (P θ.val).real (S θ.val)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨θ, rfl⟩
  have := hP θ.val θ.property
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma le_iInf_iSup_of_two_points {E : Type*} {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ)
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (event : (X → E) → β → Set X) {c : ℝ}
    (hbound : ∀ θhat ∈ Estim, c ≤ max ((P θ₀).real (event θhat θ₀)) ((P θ₁).real (event θhat θ₁))) :
    c ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real (event θhat.val θ.val) := by
  have : Nonempty Estim := hEstim.to_subtype
  refine le_ciInf fun θhat ↦ ?_
  have hbdd := bddAbove_measureReal_event hP (event θhat.val)
  exact (hbound θhat.val θhat.property).trans
    (max_le (le_ciSup hbdd ⟨θ₀, hθ₀⟩) (le_ciSup hbdd ⟨θ₁, hθ₁⟩))

private lemma klDiv_ne_top_and_toReal_le {P₁ P₀ : Measure X} {α : ℝ} (hα : 0 ≤ α)
    (hkl : klDiv P₁ P₀ ≤ ENNReal.ofReal α) :
    klDiv P₁ P₀ ≠ ∞ ∧ (klDiv P₁ P₀).toReal ≤ α :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl,
    by simpa [ENNReal.toReal_ofReal hα] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl⟩

end MinimaxHelpers

section MinimaxLowerBounds

variable {β X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]

/-- **Two-hypotheses total-variation minimax lower bound (non-strict threshold)**: for any
statistical model `(P θ)_{θ ∈ Θ}` of probability measures, target map `T : β → E`, two hypotheses
`θ₀, θ₁ ∈ Θ` with `2 * s ≤ dist (T θ₀) (T θ₁)`, and nonempty estimator class `Estim` with
measurable error event at `θ₀`, the minimax error probability is at least
`(1 - probTvDist (P θ₀) (P θ₁)) / 2`. -/
theorem minimax_risk_ge_of_two_hypotheses_tv {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s : ℝ} (hsep : 2 * s ≤ dist (T θ₀) (T θ₁))
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s ≤ dist (θhat x) (T θ₀)}) :
    (1 - probTvDist (P θ₀) (P θ₁)) / 2 ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s ≤ dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  exact le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s ≤ dist (θhat x) (T θ)})
    fun θhat hθhat ↦ two_hypotheses_tv_lower_bound (P θ₀) (P θ₁) hsep θhat (hmeas θhat hθhat)

/-- **Two-hypotheses total-variation minimax lower bound (strict threshold)**: for
`2 * s < dist (T θ₀) (T θ₁)` and nonempty estimator class `Estim` with measurable strict error
event at `θ₀`, the minimax strict error probability is at least
`(1 - probTvDist (P θ₀) (P θ₁)) / 2`. -/
theorem minimax_risk_ge_of_two_hypotheses_tv_lt {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s : ℝ} (hsep : 2 * s < dist (T θ₀) (T θ₁))
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s < dist (θhat x) (T θ₀)}) :
    (1 - probTvDist (P θ₀) (P θ₁)) / 2 ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s < dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  exact le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s < dist (θhat x) (T θ)})
    fun θhat hθhat ↦ two_hypotheses_tv_lower_bound_lt (P θ₀) (P θ₁) hsep θhat (hmeas θhat hθhat)

/-- **Two-hypotheses Pinsker minimax lower bound (non-strict threshold)**: if `θ₀, θ₁ ∈ Θ` satisfy
`2 * s ≤ dist (T θ₀) (T θ₁)` and `klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α` with `0 ≤ α`, then over
every nonempty estimator class `Estim` with measurable error event at `θ₀`,
`(1 - √(α / 2)) / 2 ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {x | s ≤ dist (θhat.1 x) (T θ.1)}`. -/
theorem minimax_risk_ge_of_two_hypotheses_pinsker {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s ≤ dist (T θ₀) (T θ₁)) (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s ≤ dist (θhat x) (T θ₀)}) :
    (1 - Real.sqrt (α / 2)) / 2 ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s ≤ dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  obtain ⟨hfin, hle⟩ := klDiv_ne_top_and_toReal_le hα hkl
  refine le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s ≤ dist (θhat x) (T θ)}) fun θhat hθhat ↦ ?_
  linarith [Real.sqrt_le_sqrt (show (klDiv (P θ₁) (P θ₀)).toReal / 2 ≤ α / 2 by linarith),
    two_hypotheses_pinsker_lower_bound (P θ₀) (P θ₁) hsep hfin θhat (hmeas θhat hθhat)]

/-- **Two-hypotheses Pinsker minimax lower bound (strict threshold)**: if `θ₀, θ₁ ∈ Θ` satisfy
`2 * s < dist (T θ₀) (T θ₁)` and `klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α` with `0 ≤ α`, then over
every nonempty estimator class `Estim` with measurable strict error event at `θ₀`,
`(1 - √(α / 2)) / 2 ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {x | s < dist (θhat.1 x) (T θ.1)}`. -/
theorem minimax_risk_ge_of_two_hypotheses_pinsker_lt {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s < dist (T θ₀) (T θ₁)) (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s < dist (θhat x) (T θ₀)}) :
    (1 - Real.sqrt (α / 2)) / 2 ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s < dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  obtain ⟨hfin, hle⟩ := klDiv_ne_top_and_toReal_le hα hkl
  refine le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s < dist (θhat x) (T θ)}) fun θhat hθhat ↦ ?_
  linarith [Real.sqrt_le_sqrt (show (klDiv (P θ₁) (P θ₀)).toReal / 2 ≤ α / 2 by linarith),
    two_hypotheses_pinsker_lower_bound_lt (P θ₀) (P θ₁) hsep hfin θhat (hmeas θhat hθhat)]

/-- **Two-hypotheses Bretagnolle–Huber KL minimax lower bound (non-strict threshold)**:
if `θ₀, θ₁ ∈ Θ` satisfy `2 * s ≤ dist (T θ₀) (T θ₁)` and `klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α`
with `0 ≤ α`, then over every nonempty estimator class `Estim` with measurable error event at `θ₀`,
`(1 / 4) * exp (-α) ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {x | s ≤ dist (θhat.1 x) (T θ.1)}`. -/
theorem minimax_risk_ge_of_two_hypotheses_kl {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s ≤ dist (T θ₀) (T θ₁)) (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s ≤ dist (θhat x) (T θ₀)}) :
    (1 / 4 : ℝ) * Real.exp (-α) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s ≤ dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  obtain ⟨hfin, hle⟩ := klDiv_ne_top_and_toReal_le hα hkl
  refine le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s ≤ dist (θhat x) (T θ)}) fun θhat hθhat ↦ ?_
  nlinarith [Real.exp_le_exp.mpr (neg_le_neg hle),
    two_hypotheses_bretagnolleHuber_lower_bound (P θ₀) (P θ₁) hsep hfin θhat (hmeas θhat hθhat)]

/-- **Two-hypotheses Bretagnolle–Huber KL minimax lower bound (strict threshold)**:
if `θ₀, θ₁ ∈ Θ` satisfy `2 * s < dist (T θ₀) (T θ₁)` and `klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α`
with `0 ≤ α`, then over every nonempty estimator class `Estim` with measurable strict error event
at `θ₀`,
`(1 / 4) * exp (-α) ≤ ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.1).real {x | s < dist (θhat.1 x) (T θ.1)}`. -/
theorem minimax_risk_ge_of_two_hypotheses_kl_lt {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s < dist (T θ₀) (T θ₁)) (hkl : klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set (X → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s < dist (θhat x) (T θ₀)}) :
    (1 / 4 : ℝ) * Real.exp (-α) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real {x | s < dist (θhat.val x) (T θ.val)} := by
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  obtain ⟨hfin, hle⟩ := klDiv_ne_top_and_toReal_le hα hkl
  refine le_iInf_iSup_of_two_points hP hθ₀ hθ₁ hEstim
    (fun θhat θ ↦ {x | s < dist (θhat x) (T θ)}) fun θhat hθhat ↦ ?_
  nlinarith [Real.exp_le_exp.mpr (neg_le_neg hle),
    two_hypotheses_bretagnolleHuber_lower_bound_lt (P θ₀) (P θ₁) hsep hfin θhat
      (hmeas θhat hθhat)]

/-- **`n`-sample i.i.d. two-hypotheses KL minimax lower bound (non-strict threshold)**:
combining finite-product KL tensorization with `minimax_risk_ge_of_two_hypotheses_kl`, if
`θ₀, θ₁ ∈ Θ` satisfy `2 * s ≤ dist (T θ₀) (T θ₁)` and
`(n : ℝ≥0∞) * klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α` with `0 ≤ α`, then over every nonempty
estimator class `Estim` on `Fin n → X` with measurable error event at `θ₀`, the minimax error
probability is at least `(1 / 4) * exp (-α)`. -/
theorem minimax_risk_iid_ge_of_two_hypotheses_kl {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E) (n : ℕ)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s ≤ dist (T θ₀) (T θ₁))
    (hkl : (n : ℝ≥0∞) * klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set ((Fin n → X) → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s ≤ dist (θhat x) (T θ₀)}) :
    (1 / 4 : ℝ) * Real.exp (-α) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ,
        (Measure.pi fun _ : Fin n ↦ P θ.val).real {x | s ≤ dist (θhat.val x) (T θ.val)} := by
  have hPpi : ∀ θ ∈ Θ, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P θ) := fun θ hθ ↦ by
    have := hP θ hθ; infer_instance
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  exact minimax_risk_ge_of_two_hypotheses_kl hPpi T hθ₀ hθ₁ hα hsep
    (by simpa [klDiv_pi_const] using hkl) hEstim hmeas

/-- **`n`-sample i.i.d. two-hypotheses KL minimax lower bound (strict threshold)**:
if `θ₀, θ₁ ∈ Θ` satisfy `2 * s < dist (T θ₀) (T θ₁)` and
`(n : ℝ≥0∞) * klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α` with `0 ≤ α`, then over every nonempty
estimator class `Estim` on `Fin n → X` with measurable strict error event at `θ₀`, the minimax
strict error probability is at least `(1 / 4) * exp (-α)`. -/
theorem minimax_risk_iid_ge_of_two_hypotheses_kl_lt {Θ : Set β} {P : β → Measure X}
    (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (T : β → E) (n : ℕ)
    {θ₀ θ₁ : β} (hθ₀ : θ₀ ∈ Θ) (hθ₁ : θ₁ ∈ Θ) {s α : ℝ} (hα : 0 ≤ α)
    (hsep : 2 * s < dist (T θ₀) (T θ₁))
    (hkl : (n : ℝ≥0∞) * klDiv (P θ₁) (P θ₀) ≤ ENNReal.ofReal α)
    {Estim : Set ((Fin n → X) → E)} (hEstim : Estim.Nonempty)
    (hmeas : ∀ θhat ∈ Estim, MeasurableSet {x | s < dist (θhat x) (T θ₀)}) :
    (1 / 4 : ℝ) * Real.exp (-α) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ,
        (Measure.pi fun _ : Fin n ↦ P θ.val).real {x | s < dist (θhat.val x) (T θ.val)} := by
  have hPpi : ∀ θ ∈ Θ, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P θ) := fun θ hθ ↦ by
    have := hP θ hθ; infer_instance
  have := hP θ₀ hθ₀; have := hP θ₁ hθ₁
  exact minimax_risk_ge_of_two_hypotheses_kl_lt hPpi T hθ₀ hθ₁ hα hsep
    (by simpa [klDiv_pi_const] using hkl) hEstim hmeas

end MinimaxLowerBounds

/-! ### Gaussian shift location minimax rate witnesses and sharpness counterexamples -/

section Witnesses

private lemma klDiv_gaussianShift_sqrt_inv {N : ℕ} (hN : 0 < N) :
    (N : ℝ≥0∞) * klDiv (gaussianReal (Real.sqrt N)⁻¹ 1) (gaussianReal 0 1) =
      ENNReal.ofReal (1 / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [klDiv_gaussianReal_same_var _ _ one_ne_zero, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul hNpos.le]
  congr 1
  simp only [sub_zero, NNReal.coe_one, mul_one, inv_pow, Real.sq_sqrt hNpos.le]
  field_simp [hNpos.ne']

private lemma iInf_iSup_eq_zero_of_zero_estimator {β X E : Type*} [MeasurableSpace X]
    {Θ : Set β} {P : β → Measure X} (hP : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    {θ₀ : β} (hθ₀ : θ₀ ∈ Θ) {Estim : Set (X → E)} (event : (X → E) → β → Set X)
    (θhat₀ : X → E) (hθhat₀ : θhat₀ ∈ Estim) (hempty : ∀ θ ∈ Θ, event θhat₀ θ = ∅) :
    (⨅ θhat : Estim, ⨆ θ : Θ, (P θ.val).real (event θhat.val θ.val)) = 0 := by
  have : Nonempty Estim := ⟨⟨θhat₀, hθhat₀⟩⟩
  have : Nonempty Θ := ⟨⟨θ₀, hθ₀⟩⟩
  have hge : ∀ θhat : Estim, 0 ≤ ⨆ θ : Θ, (P θ.val).real (event θhat.val θ.val) := fun θhat ↦
    le_ciSup_of_le (bddAbove_measureReal_event hP (event θhat.val)) ⟨θ₀, hθ₀⟩ measureReal_nonneg
  refine le_antisymm ?_ (le_ciInf hge)
  refine ciInf_le_of_le ⟨0, by rintro _ ⟨θhat, rfl⟩; exact hge θhat⟩ ⟨θhat₀, hθhat₀⟩ ?_
  refine ciSup_le fun θ ↦ ?_
  rw [hempty θ.val θ.property, measureReal_empty]

/-- **Gaussian shift location $N^{-1/2}$ minimax rate witness (non-strict threshold)**:
for i.i.d. unit-variance Gaussian samples `Measure.pi fun _ : Fin N ↦ gaussianReal θ 1` (`0 < N`),
testing `θ₀ = 0` against `θ₁ = (Real.sqrt N)⁻¹` yields both the Bretagnolle–Huber lower bound
`(1 / 4) * exp (-(1 / 2))` and the Pinsker lower bound `1 / 4` on the minimax probability of
estimation error at least `(2 * Real.sqrt N)⁻¹` over all measurable estimators. -/
theorem gaussianShift_minimax_rate_lower_bound {N : ℕ} (hN : 0 < N) :
    let Estim : Set ((Fin N → ℝ) → ℝ) := {θhat | Measurable θhat}
    let Θ : Set ℝ := univ
    (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤
      (⨅ θhat : Estim, ⨆ θ : Θ,
        (Measure.pi fun _ : Fin N ↦ gaussianReal θ.val 1).real
          {x | (2 * Real.sqrt N)⁻¹ ≤ dist (θhat.val x) θ.val}) ∧
    (1 / 4 : ℝ) ≤
      (⨅ θhat : Estim, ⨆ θ : Θ,
        (Measure.pi fun _ : Fin N ↦ gaussianReal θ.val 1).real
          {x | (2 * Real.sqrt N)⁻¹ ≤ dist (θhat.val x) θ.val}) := by
  intro Estim Θ
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsep : 2 * (2 * Real.sqrt N)⁻¹ ≤ dist (0 : ℝ) (Real.sqrt N)⁻¹ := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    field_simp [hsqrt_pos.ne']
    exact le_rfl
  have hEstim : Estim.Nonempty := ⟨fun _ ↦ 0, measurable_const⟩
  have hmeas : ∀ θhat ∈ Estim,
      MeasurableSet {x : Fin N → ℝ | (2 * Real.sqrt N)⁻¹ ≤ dist (θhat x) 0} := fun θhat hθhat ↦
    measurableSet_le measurable_const (hθhat.dist measurable_const)
  have hP : ∀ θ ∈ Θ, IsProbabilityMeasure (gaussianReal θ 1) := fun _ _ ↦ inferInstance
  have hkl : (N : ℝ≥0∞) * klDiv (gaussianReal (Real.sqrt N)⁻¹ 1) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / 2) := (klDiv_gaussianShift_sqrt_inv hN).le
  refine ⟨minimax_risk_iid_ge_of_two_hypotheses_kl hP id N (mem_univ 0) (mem_univ _)
      (by norm_num) hsep hkl hEstim hmeas, ?_⟩
  have hPpi : ∀ θ ∈ Θ, IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ gaussianReal θ 1) :=
    fun _ _ ↦ inferInstance
  have hpin := minimax_risk_ge_of_two_hypotheses_pinsker hPpi id (mem_univ 0) (mem_univ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hsep (by simpa [klDiv_pi_const] using hkl) hEstim hmeas
  have hconst : (1 - Real.sqrt ((1 / 2 : ℝ) / 2)) / 2 = 1 / 4 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [hconst] at hpin

/-- **Gaussian shift location $N^{-1/2}$ minimax rate witness (strict threshold)**:
for i.i.d. unit-variance Gaussian samples (`0 < N`) and every threshold `s < (2 * Real.sqrt N)⁻¹`
(in particular `s = (4 * Real.sqrt N)⁻¹`), the minimax strict error probability over all measurable
estimators is at least `(1 / 4) * exp (-(1 / 2))`. -/
theorem gaussianShift_minimax_rate_lower_bound_lt {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : s < (2 * Real.sqrt N)⁻¹) :
    let Estim : Set ((Fin N → ℝ) → ℝ) := {θhat | Measurable θhat}
    let Θ : Set ℝ := univ
    (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ)) ≤
      ⨅ θhat : Estim, ⨆ θ : Θ,
        (Measure.pi fun _ : Fin N ↦ gaussianReal θ.val 1).real
          {x | s < dist (θhat.val x) θ.val} := by
  intro Estim Θ
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hsep : 2 * s < dist (0 : ℝ) (Real.sqrt N)⁻¹ := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hsqrt_pos)]
    have h2 : 2 * (2 * Real.sqrt N)⁻¹ = (Real.sqrt N)⁻¹ := by field_simp [hsqrt_pos.ne']
    linarith
  have hEstim : Estim.Nonempty := ⟨fun _ ↦ 0, measurable_const⟩
  have hmeas : ∀ θhat ∈ Estim,
      MeasurableSet {x : Fin N → ℝ | s < dist (θhat x) 0} := fun θhat hθhat ↦
    measurableSet_lt measurable_const (hθhat.dist measurable_const)
  have hP : ∀ θ ∈ Θ, IsProbabilityMeasure (gaussianReal θ 1) := fun _ _ ↦ inferInstance
  exact minimax_risk_iid_ge_of_two_hypotheses_kl_lt hP id N (mem_univ 0) (mem_univ _)
    (by norm_num) hsep (klDiv_gaussianShift_sqrt_inv hN).le hEstim hmeas

/-- **Sharpness of the target-separation hypothesis**: when `θ₀ = θ₁ = 0` (`dist θ₀ θ₁ = 0`),
for every `s > 0` and every `N : ℕ`, the Gaussian shift model on `Θ = {0}` has zero KL divergence
(`(1 / 4) * exp 0 = 1 / 4 > 0`), yet the constant measurable estimator `fun _ ↦ 0` achieves zero
error probability, so the minimax risk vanishes. -/
theorem two_hypotheses_sharpness_equal_targets (N : ℕ) {s : ℝ} (hs : 0 < s) :
    let Estim : Set ((Fin N → ℝ) → ℝ) := {θhat | Measurable θhat}
    let Θ : Set ℝ := {0}
    (⨅ θhat : Estim, ⨆ θ : Θ,
      (Measure.pi fun _ : Fin N ↦ gaussianReal θ.val 1).real
        {x | s ≤ dist (θhat.val x) θ.val}) = 0 ∧
    (⨅ θhat : Estim, ⨆ θ : Θ,
      (Measure.pi fun _ : Fin N ↦ gaussianReal θ.val 1).real
        {x | s < dist (θhat.val x) θ.val}) = 0 := by
  intro Estim Θ
  have hPpi : ∀ θ ∈ Θ, IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ gaussianReal θ 1) :=
    fun _ _ ↦ inferInstance
  refine ⟨iInf_iSup_eq_zero_of_zero_estimator hPpi (mem_singleton 0)
      (fun θhat θ ↦ {x | s ≤ dist (θhat x) θ}) (fun _ ↦ 0) measurable_const fun θ hθ ↦ ?_,
    iInf_iSup_eq_zero_of_zero_estimator hPpi (mem_singleton 0)
      (fun θhat θ ↦ {x | s < dist (θhat x) θ}) (fun _ ↦ 0) measurable_const fun θ hθ ↦ ?_⟩
  · ext x; simp [mem_singleton_iff.mp hθ, not_le.mpr hs]
  · ext x; simp [mem_singleton_iff.mp hθ, not_lt.mpr hs.le]

/-- **Sharpness of the finite-KL hypothesis**: for mutually singular Dirac measures
`P₀ = Measure.dirac 0` and `P₁ = Measure.dirac 1` on `ℝ` with `θ₀ = 0`, `θ₁ = 1`, and `s = 1 / 2`
(`2 * s ≤ dist θ₀ θ₁`), we have `klDiv P₁ P₀ = ∞`, so `(klDiv P₁ P₀).toReal = 0` and
`(1 / 4) * exp (-(klDiv P₁ P₀).toReal) = 1 / 4 > 0`, while the identity estimator `id` achieves
zero error probability under both `P₀` and `P₁`. -/
theorem two_hypotheses_sharpness_klDiv_top :
    let P₀ : Measure ℝ := Measure.dirac 0
    let P₁ : Measure ℝ := Measure.dirac 1
    klDiv P₁ P₀ = ∞ ∧
    max (P₀.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 0})
        (P₁.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 1}) = 0 ∧
    max (P₀.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 0})
        (P₁.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 1}) <
      (1 / 4 : ℝ) * Real.exp (-(klDiv P₁ P₀).toReal) := by
  intro P₀ P₁
  have htop : klDiv P₁ P₀ = ∞ := by
    refine klDiv_of_not_ac fun hac ↦ ?_
    have h0 : P₀ {1} = 0 := by simp [P₀]
    have h1 : P₁ {1} = 1 := by simp [P₁]
    exact one_ne_zero (h1.symm.trans (hac h0))
  have hP₀ : P₀.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 0} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _
      (measurableSet_le measurable_const (measurable_id.dist measurable_const))]
    simp [Set.indicator_of_notMem]
  have hP₁ : P₁.real {x : ℝ | (1 / 2 : ℝ) ≤ dist (id x) 1} = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _
      (measurableSet_le measurable_const (measurable_id.dist measurable_const))]
    simp [Set.indicator_of_notMem]
  refine ⟨htop, ?_, ?_⟩
  · rw [hP₀, hP₁, max_self]
  · rw [hP₀, hP₁, max_self, htop]
    simp

end Witnesses

end ProbabilityTheory
