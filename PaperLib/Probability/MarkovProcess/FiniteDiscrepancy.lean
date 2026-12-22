module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.SeparationDiscrepancy

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import PaperLib.Probability.MixingCutoff.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Finite-State Expectation, Variance, and Discrepancy Hierarchy

Develops finite-state weighted expectation and variance (`ctmcExpect`, `ctmcVar`), the vector
probability-discrepancy dictionary (`klDivVec`, `l2DivVec`, `sepDistVec`, `linfDivVec`) with
measure-theoretic bridges (`InformationTheory.klDiv`, `InformationTheory.chiSqDiv`,
`ProbabilityTheory.separationDiscrepancy`), the non-asymptotic comparison hierarchy, left-endpoint
blow-up lower bounds, the distinguishing-statistic total-variation lower bound, and non-vacuity
witnesses on nontrivial finite state spaces.

## Main declarations

* `ProbabilityTheory.ctmcExpect`, `ProbabilityTheory.ctmcVar`,
  `ProbabilityTheory.ctmcVar_eq_l2Inner_sub_sq`, `ProbabilityTheory.exists_ctmcVar_pos`:
  weighted finite-state expectation and variance, second-moment identity, and positive-variance
  witness on nontrivial carriers.
* `ProbabilityTheory.klDivVec`, `ProbabilityTheory.ofReal_klDivVec_eq_klDiv`,
  `ProbabilityTheory.klDivVec_eq_toReal_klDiv`, `ProbabilityTheory.l2DivVec`,
  `ProbabilityTheory.l2DivVec_sq_eq_sum_sq_div_sub_one`,
  `ProbabilityTheory.l2DivVec_sq_eq_ctmcVar_div`,
  `ProbabilityTheory.ofReal_l2DivVec_sq_eq_chiSqDiv`,
  `ProbabilityTheory.l2DivVec_sq_eq_toReal_chiSqDiv`, `ProbabilityTheory.sepDistVec`,
  `ProbabilityTheory.sepDistVec_eq_separationDiscrepancy`, `ProbabilityTheory.linfDivVec`:
  vector relative entropy, $\ell^2(\pi)$ chi-squared discrepancy, separation discrepancy, and
  $\ell^\infty(\pi)$ relative discrepancy with measure bridges.
* `ProbabilityTheory.tvDistVec_le_half_l2DivVec`,
  `ProbabilityTheory.two_mul_tvDistVec_sq_le_klDivVec`,
  `ProbabilityTheory.klDivVec_le_l2DivVec_sq`, `ProbabilityTheory.tvDistVec_le_sepDistVec`,
  `ProbabilityTheory.sepDistVec_le_linfDivVec`,
  `ProbabilityTheory.tvDistVec_sq_div_one_sub_le_l2DivVec_sq`,
  `ProbabilityTheory.tendsto_sq_div_one_sub_nhdsWithin_one`,
  `ProbabilityTheory.neg_log_one_sub_tvDistVec_sq_le_klDivVec`,
  `ProbabilityTheory.tendsto_neg_log_one_sub_sq_nhdsWithin_one`:
  discrepancy comparison hierarchy and left-endpoint $\chi^2$ and Bretagnolle–Huber blow-up bounds.
* `ProbabilityTheory.sq_sub_ctmcExpect_le_tvDistVec_mul`,
  `ProbabilityTheory.div_le_tvDistVec_of_pos`,
  `ProbabilityTheory.exists_klDivVec_pos_and_l2DivVec_pos`:
  distinguishing-statistic total-variation lower bounds and nontrivial positive discrepancy witness.

## References

* Justin Salez, *Universality of cutoff for exclusion with reservoirs*, arXiv:2201.03463 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal Topology
open Filter Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Finite-state expectation and variance -/

section ExpectAndVar

variable {S : Type*} [Fintype S]

/-- Weighted finite-state expectation $\sum_{x \in S} \pi(x)\,f(x)$ of $f$ against $\pi$. -/
def ctmcExpect (π f : S → ℝ) : ℝ := ∑ x : S, π x * f x

theorem ctmcExpect_def (π f : S → ℝ) : ctmcExpect π f = ∑ x : S, π x * f x := rfl

@[simp, grind =] theorem ctmcExpect_zero (π : S → ℝ) : ctmcExpect π 0 = 0 := by
  simp [ctmcExpect_def]

/-- For a probability distribution $\pi$, `ctmcExpect π (fun _ ↦ c) = c`. -/
theorem ctmcExpect_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    ctmcExpect π (fun _ ↦ c) = c := by
  rw [ctmcExpect_def, ← sum_mul, hπ.sum_eq_one, one_mul]

/-- Bridge between `ctmcExpect` and `l2Inner` against the constant function $1$. -/
theorem ctmcExpect_eq_l2Inner_one (π f : S → ℝ) : ctmcExpect π f = l2Inner π f 1 := by
  simp [ctmcExpect_def, l2Inner_def]

theorem ctmcExpect_add (π f g : S → ℝ) :
    ctmcExpect π (f + g) = ctmcExpect π f + ctmcExpect π g := by
  simp only [ctmcExpect_def, Pi.add_apply, mul_add, sum_add_distrib]

theorem ctmcExpect_sub (π f g : S → ℝ) :
    ctmcExpect π (f - g) = ctmcExpect π f - ctmcExpect π g := by
  simp only [ctmcExpect_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem ctmcExpect_neg (π f : S → ℝ) : ctmcExpect π (-f) = -ctmcExpect π f := by
  simp only [ctmcExpect_def, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem ctmcExpect_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    ctmcExpect π (c • f) = c * ctmcExpect π f := by
  simp only [ctmcExpect_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `ctmcExpect π f` when $\pi \ge 0$ and $f \ge 0$ pointwise. -/
theorem ctmcExpect_nonneg {π f : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ctmcExpect π f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hf x)

/-- Monotonicity of `ctmcExpect π` when $\pi \ge 0$ pointwise. -/
theorem ctmcExpect_mono {π f g : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (hfg : ∀ x, f x ≤ g x) :
    ctmcExpect π f ≤ ctmcExpect π g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (hπ x)

/-- Weighted finite-state variance $\sum_{x \in S} \pi(x)\,(f(x) - E_\pi[f])^2$. -/
def ctmcVar (π f : S → ℝ) : ℝ := ∑ x : S, π x * (f x - ctmcExpect π f) ^ 2

theorem ctmcVar_def (π f : S → ℝ) :
    ctmcVar π f = ∑ x : S, π x * (f x - ctmcExpect π f) ^ 2 := rfl

@[simp, grind =] theorem ctmcVar_zero (π : S → ℝ) : ctmcVar π 0 = 0 := by simp [ctmcVar_def]

/-- Nonnegativity of `ctmcVar π f` whenever $\pi \ge 0$ pointwise. -/
theorem ctmcVar_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) : 0 ≤ ctmcVar π f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sq_nonneg _)

/-- For a probability distribution $\pi$, the variance of any constant function vanishes. -/
theorem ctmcVar_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    ctmcVar π (fun _ ↦ c) = 0 := by
  simp [ctmcVar_def, ctmcExpect_const hπ]

/-- Second-moment identity $\mathrm{Var}_\pi(f) = \langle f, f \rangle_\pi - E_\pi[f]^2$. -/
theorem ctmcVar_eq_l2Inner_sub_sq {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    ctmcVar π f = l2Inner π f f - ctmcExpect π f ^ 2 := by
  have hexp : ∑ x : S, π x * (f x - ctmcExpect π f) ^ 2 =
      (∑ x : S, π x * (f x * f x)) - 2 * ctmcExpect π f * (∑ x : S, π x * f x) +
        ctmcExpect π f ^ 2 * ∑ x : S, π x := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [ctmcVar_def, hexp, ← l2Inner_def, ← ctmcExpect_def, hπ.sum_eq_one]; ring

/-- Translation invariance: adding a constant leaves `ctmcVar π` unchanged when `IsProbDist π`. -/
theorem ctmcVar_add_const {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) (c : ℝ) :
    ctmcVar π (fun x ↦ f x + c) = ctmcVar π f := by
  have hm : ctmcExpect π (fun x ↦ f x + c) = ctmcExpect π f + c := by
    change ctmcExpect π (f + fun _ ↦ c) = _; rw [ctmcExpect_add, ctmcExpect_const hπ]
  simp only [ctmcVar_def, hm, add_sub_add_right_eq_sub]

/-- Quadratic homogeneity of `ctmcVar π` under scalar multiplication. -/
theorem ctmcVar_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    ctmcVar π (c • f) = c ^ 2 * ctmcVar π f := by
  rw [ctmcVar_def, ctmcExpect_smul, ctmcVar_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On a nontrivial finite type with $\pi > 0$, there exists $f$ with `0 < ctmcVar π f`. -/
theorem exists_ctmcVar_pos [Nontrivial S] {π : S → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    ∃ f : S → ℝ, 0 < ctmcVar π f := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
  let f : S → ℝ := fun x ↦ if x = x₀ then 1 else 0
  refine ⟨f, ?_⟩; set m := ctmcExpect π f
  have hpos : 0 < π x₀ * (f x₀ - m) ^ 2 + π x₁ * (f x₁ - m) ^ 2 := by
    have hf0 : f x₀ = 1 := by simp [f]
    have hf1 : f x₁ = 0 := by simp [f, hne.symm]
    rw [hf0, hf1]; rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simpa using hπ_pos x₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hπ_pos x₀).le (sq_nonneg _))
        (mul_pos (hπ_pos x₁) (sq_pos_of_ne_zero (by simpa using hm0)))
  have hpair : ∑ x ∈ ({x₀, x₁} : Finset S), π x * (f x - m) ^ 2 =
      π x₀ * (f x₀ - m) ^ 2 + π x₁ * (f x₁ - m) ^ 2 := by simp [hne]
  exact (hpair ▸ hpos).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun x _ _ ↦ mul_nonneg (hπ_pos x).le (sq_nonneg _))

end ExpectAndVar

/-! ### 2. Finite-vector discrepancy dictionary and measure bridges -/

section DiscrepancyDict

variable {S : Type*} [Fintype S]

/-- Finite-vector Kullback–Leibler divergence $\sum_{x \in S} \mu(x) \log(\mu(x) / \pi(x))$. -/
noncomputable def klDivVec (μ π : S → ℝ) : ℝ := ∑ x : S, μ x * Real.log (μ x / π x)

theorem klDivVec_def (μ π : S → ℝ) : klDivVec μ π = ∑ x : S, μ x * Real.log (μ x / π x) := rfl

@[simp, grind =] theorem klDivVec_self (π : S → ℝ) : klDivVec π π = 0 := by
  rw [klDivVec_def]; exact sum_eq_zero fun x _ ↦ by by_cases hx : π x = 0 <;> simp [hx]

/-- Nonnegativity of `klDivVec μ π` for probability distributions $\mu, \pi$ with $\pi > 0$. -/
theorem klDivVec_nonneg {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : 0 ≤ klDivVec μ π := by
  have hterm (x : S) : μ x - π x ≤ μ x * Real.log (μ x / π x) := by
    rcases (hμ.nonneg x).eq_or_lt with hx0 | hx_pos
    · rw [← hx0]; simp [(hπ_pos x).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hπ_pos x) hx_pos)
      rw [Real.log_div (hπ_pos x).ne' hx_pos.ne', ← neg_sub,
        ← Real.log_div hx_pos.ne' (hπ_pos x).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hx_pos.ne', mul_one] at hmul; linarith
  have h0 : (0 : ℝ) = ∑ x : S, (μ x - π x) := by
    rw [sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self]
  exact h0.trans_le (sum_le_sum fun x _ ↦ hterm x)

private lemma toPMF_toMeasure_real_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {p : S → ℝ} (hp : IsProbDist p) (x : S) : hp.toPMF.toMeasure.real {x} = p x := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

private lemma toPMF_toMeasure_singleton_ne_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (x : S) :
    hπ.toPMF.toMeasure {x} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hπ.toPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne'

/-- Extended-nonnegative measure bridge between `klDivVec` and `InformationTheory.klDiv`. -/
theorem ofReal_klDivVec_eq_klDiv [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    ENNReal.ofReal (klDivVec μ π) =
      InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (toPMF_toMeasure_singleton_ne_zero hπ hπ_pos)]
  simp only [toPMF_toMeasure_real_singleton hμ, toPMF_toMeasure_real_singleton hπ,
    probReal_univ, add_sub_cancel_right, klDivVec_def]

/-- Measure bridge identifying `klDivVec μ π` with `(klDiv ...).toReal` when $\pi > 0$. -/
theorem klDivVec_eq_toReal_klDiv [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    klDivVec μ π = (InformationTheory.klDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure).toReal := by
  rw [← ofReal_klDivVec_eq_klDiv hμ hπ hπ_pos,
    ENNReal.toReal_ofReal (klDivVec_nonneg hμ hπ hπ_pos)]

/-- Finite-vector $\ell^2(\pi)$ chi-squared discrepancy. -/
noncomputable def l2DivVec (μ π : S → ℝ) : ℝ := √(∑ x : S, π x * (μ x / π x - 1) ^ 2)

theorem l2DivVec_def (μ π : S → ℝ) : l2DivVec μ π = √(∑ x : S, π x * (μ x / π x - 1) ^ 2) := rfl

theorem l2DivVec_nonneg (μ π : S → ℝ) : 0 ≤ l2DivVec μ π := Real.sqrt_nonneg _

@[simp, grind =] theorem l2DivVec_self (π : S → ℝ) : l2DivVec π π = 0 := by
  rw [l2DivVec_def, show (∑ x : S, π x * (π x / π x - 1) ^ 2) = 0 from
    sum_eq_zero fun x _ ↦ by by_cases hx : π x = 0 <;> simp [hx], Real.sqrt_zero]

/-- Squared $\ell^2(\pi)$ discrepancy formula when $\pi \ge 0$ pointwise. -/
theorem l2DivVec_sq {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (μ : S → ℝ) :
    l2DivVec μ π ^ 2 = ∑ x : S, π x * (μ x / π x - 1) ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sq_nonneg _))

/-- Second-moment ratio expansion `l2DivVec μ π ^ 2 = (∑ x, μ x ^ 2 / π x) - 1` when $\pi > 0$. -/
theorem l2DivVec_sq_eq_sum_sq_div_sub_one {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : l2DivVec μ π ^ 2 = (∑ x : S, μ x ^ 2 / π x) - 1 := by
  rw [l2DivVec_sq hπ.nonneg]
  have hterm (x : S) : π x * (μ x / π x - 1) ^ 2 = μ x ^ 2 / π x - 2 * μ x + π x := by
    have hne : π x ≠ 0 := (hπ_pos x).ne'; field_simp [hne]; ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ.sum_eq_one, hπ.sum_eq_one]; ring

/-- Variance representation `l2DivVec μ π ^ 2 = ctmcVar π (fun x ↦ μ x / π x)` when $\pi > 0$. -/
theorem l2DivVec_sq_eq_ctmcVar_div {μ π : S → ℝ} (hsum : ∑ x : S, μ x = 1) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : l2DivVec μ π ^ 2 = ctmcVar π (fun x ↦ μ x / π x) := by
  have hm : ctmcExpect π (fun x ↦ μ x / π x) = 1 := by
    rw [ctmcExpect_def, ← hsum]; exact sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (hπ_pos x).ne'
  rw [l2DivVec_sq hπ.nonneg, ctmcVar_def, hm]

/-- Extended-nonnegative measure bridge between `l2DivVec ^ 2` and `InformationTheory.chiSqDiv`. -/
theorem ofReal_l2DivVec_sq_eq_chiSqDiv [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    ENNReal.ofReal (l2DivVec μ π ^ 2) =
      InformationTheory.chiSqDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure := by
  set P := hμ.toPMF.toMeasure; set Q := hπ.toPMF.toMeasure
  have hQ_ne : ∀ x : S, Q {x} ≠ 0 := toPMF_toMeasure_singleton_ne_zero hπ hπ_pos
  rw [InformationTheory.chiSqDiv_of_ac
      (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_ne),
    lintegral_fintype, l2DivVec_sq hπ.nonneg,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg _)]
  refine sum_congr rfl fun x _ ↦ ?_
  have hrn : (P.rnDeriv Q x).toReal = μ x / π x := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (hQ_ne x) (measure_ne_top Q _), ENNReal.toReal_div,
      ← measureReal_def, ← measureReal_def, toPMF_toMeasure_real_singleton hμ,
      toPMF_toMeasure_real_singleton hπ]
  have hQx : Q {x} = ENNReal.ofReal (π x) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hπ.toPMF_apply]
  rw [hrn, hQx, mul_comm (π x), ENNReal.ofReal_mul (sq_nonneg _)]

/-- Measure bridge identifying `l2DivVec μ π ^ 2` with `(chiSqDiv ...).toReal` when $\pi > 0$. -/
theorem l2DivVec_sq_eq_toReal_chiSqDiv [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    l2DivVec μ π ^ 2 =
      (InformationTheory.chiSqDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure).toReal := by
  rw [← ofReal_l2DivVec_sq_eq_chiSqDiv hμ hπ hπ_pos, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Finite-vector separation discrepancy $\max_{x \in S} (1 - \mu(x)/\pi(x))$ on nonempty $S$. -/
noncomputable def sepDistVec [Nonempty S] (μ π : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun x ↦ 1 - μ x / π x)

theorem sepDistVec_def [Nonempty S] (μ π : S → ℝ) :
    sepDistVec μ π = univ.sup' univ_nonempty (fun x ↦ 1 - μ x / π x) := rfl

@[simp, grind =] theorem sepDistVec_le_iff [Nonempty S] (μ π : S → ℝ) (c : ℝ) :
    sepDistVec μ π ≤ c ↔ ∀ x : S, 1 - μ x / π x ≤ c := by simp [sepDistVec_def]

/-- Pointwise upper bound $1 - \mu(x)/\pi(x) \le \mathrm{sepDistVec}(\mu, \pi)$. -/
theorem le_sepDistVec [Nonempty S] (μ π : S → ℝ) (x : S) :
    1 - μ x / π x ≤ sepDistVec μ π := le_sup' (fun y ↦ 1 - μ y / π y) (mem_univ x)

/-- Reflexivity `sepDistVec π π = 0` when $\pi > 0$ pointwise. -/
theorem sepDistVec_self [Nonempty S] {π : S → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    sepDistVec π π = 0 :=
  le_antisymm ((sepDistVec_le_iff π π 0).mpr fun x ↦ by simp [(hπ_pos x).ne'])
    (by obtain ⟨x⟩ := ‹Nonempty S›; simpa [(hπ_pos x).ne'] using le_sepDistVec π π x)

/-- Measure bridge identifying `sepDistVec μ π` with `separationDiscrepancy` when $\pi > 0$. -/
theorem sepDistVec_eq_separationDiscrepancy [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) :
    sepDistVec μ π = separationDiscrepancy hμ.toPMF.toMeasure hπ.toPMF.toMeasure :=
  (separationDiscrepancy_isProbDist_eq_sup' hμ hπ hπ_pos).symm

/-- Nonnegativity of `sepDistVec μ π` for probability distributions $\mu, \pi$ with $\pi > 0$. -/
theorem sepDistVec_nonneg [Nonempty S] {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : 0 ≤ sepDistVec μ π := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [sepDistVec_eq_separationDiscrepancy hμ hπ hπ_pos]; exact separationDiscrepancy_nonneg _ _

/-- Unit upper bound `sepDistVec μ π ≤ 1` when $\mu \ge 0$ and $\pi > 0$ pointwise. -/
theorem sepDistVec_le_one [Nonempty S] {μ π : S → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hπ_pos : ∀ x, 0 < π x) : sepDistVec μ π ≤ 1 :=
  (sepDistVec_le_iff μ π 1).mpr fun x ↦ sub_le_self 1 (div_nonneg (hμ x) (hπ_pos x).le)

/-- Finite-vector $\ell^\infty(\pi)$ relative discrepancy $\max_{x \in S} |\mu(x)/\pi(x) - 1|$. -/
noncomputable def linfDivVec [Nonempty S] (μ π : S → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun x ↦ |μ x / π x - 1|)

theorem linfDivVec_def [Nonempty S] (μ π : S → ℝ) :
    linfDivVec μ π = univ.sup' univ_nonempty (fun x ↦ |μ x / π x - 1|) := rfl

theorem linfDivVec_nonneg [Nonempty S] (μ π : S → ℝ) : 0 ≤ linfDivVec μ π := by
  obtain ⟨x⟩ := ‹Nonempty S›
  exact (abs_nonneg _).trans (le_sup' (fun y ↦ |μ y / π y - 1|) (mem_univ x))

@[simp, grind =] theorem linfDivVec_le_iff [Nonempty S] (μ π : S → ℝ) (c : ℝ) :
    linfDivVec μ π ≤ c ↔ ∀ x : S, |μ x / π x - 1| ≤ c := by simp [linfDivVec_def]

/-- Pointwise upper bound $|\mu(x)/\pi(x) - 1| \le \mathrm{linfDivVec}(\mu, \pi)$. -/
theorem le_linfDivVec [Nonempty S] (μ π : S → ℝ) (x : S) :
    |μ x / π x - 1| ≤ linfDivVec μ π := le_sup' (fun y ↦ |μ y / π y - 1|) (mem_univ x)

/-- Reflexivity `linfDivVec π π = 0` when $\pi > 0$ pointwise. -/
theorem linfDivVec_self [Nonempty S] {π : S → ℝ} (hπ_pos : ∀ x, 0 < π x) :
    linfDivVec π π = 0 :=
  le_antisymm ((linfDivVec_le_iff π π 0).mpr fun x ↦ by simp [(hπ_pos x).ne'])
    (linfDivVec_nonneg π π)

end DiscrepancyDict

/-! ### 3. Discrepancy comparison hierarchy and blow-up bounds -/

section DiscrepancyBounds

variable {S : Type*} [Fintype S]

/-- Cauchy–Schwarz / $\chi^2$ comparison:
$d_{\mathrm{TV}}(\mu, \pi) \le \frac{1}{2} d_{2,\pi}(\mu, \pi)$ when $\pi > 0$. -/
theorem tvDistVec_le_half_l2DivVec {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : tvDistVec μ π ≤ (1 / 2 : ℝ) * l2DivVec μ π := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  set P := hμ.toPMF.toMeasure; set Q := hπ.toPMF.toMeasure
  have hχ : InformationTheory.chiSqDiv P Q ≠ ∞ := by
    rw [← ofReal_l2DivVec_sq_eq_chiSqDiv hμ hπ hπ_pos]; exact ENNReal.ofReal_ne_top
  have hreal {p : S → ℝ} (hp : IsProbDist p) (A : Finset S) :
      hp.toPMF.toMeasure.real (A : Set S) = ∑ x ∈ A, p x := by
    rw [measureReal_def, PMF.toMeasure_apply_finset]; simp_rw [hp.toPMF_apply]
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    exact sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (hp.nonneg x)
  rw [tvDistVec_eq_sup' (hμ.sum_eq_one.trans hπ.sum_eq_one.symm)]
  refine sup'_le _ _ fun A _ ↦ ?_
  rw [sum_sub_distrib, ← hreal hμ A, ← hreal hπ A]
  refine (InformationTheory.abs_measureReal_sub_measureReal_le_half_sqrt_chiSqDiv A.measurableSet
    hχ).trans_eq ?_
  rw [← l2DivVec_sq_eq_toReal_chiSqDiv hμ hπ hπ_pos, Real.sqrt_sq (l2DivVec_nonneg μ π), one_div]

/-- Finite-vector Pinsker's inequality:
$2\,d_{\mathrm{TV}}(\mu, \pi)^2 \le D_{\mathrm{KL}}(\mu \Vert \pi)$. -/
theorem two_mul_tvDistVec_sq_le_klDivVec {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : 2 * tvDistVec μ π ^ 2 ≤ klDivVec μ π := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  set P := hμ.toPMF.toMeasure; set Q := hπ.toPMF.toMeasure
  have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := Q)
  rw [← ofReal_tvDist P Q, ← two_mul_tvDistVec_eq_tvDist hμ hπ,
    ← ENNReal.ofReal_pow (mul_nonneg zero_le_two (tvDistVec_nonneg μ π)),
    ← ofReal_klDivVec_eq_klDiv hμ hπ hπ_pos, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two] at hpin
  linarith [(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg zero_le_two (klDivVec_nonneg hμ hπ hπ_pos))).mp hpin]

/-- Relative entropy is bounded above by squared $\ell^2(\pi)$ discrepancy. -/
theorem klDivVec_le_l2DivVec_sq {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : klDivVec μ π ≤ l2DivVec μ π ^ 2 := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hle := InformationTheory.klDiv_le_chiSqDiv hμ.toPMF.toMeasure hπ.toPMF.toMeasure
  rw [← ofReal_klDivVec_eq_klDiv hμ hπ hπ_pos, ← ofReal_l2DivVec_sq_eq_chiSqDiv hμ hπ hπ_pos] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle

/-- Total-variation distance is bounded above by separation discrepancy on nonempty $S$. -/
theorem tvDistVec_le_sepDistVec [Nonempty S] {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) : tvDistVec μ π ≤ sepDistVec μ π := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [tvDistVec_apply, sepDistVec_eq_separationDiscrepancy hμ hπ hπ_pos]
  exact half_sum_abs_sub_le_separationDiscrepancy_isProbDist hμ hπ

/-- Separation discrepancy is bounded above by $\ell^\infty(\pi)$ discrepancy on nonempty $S$. -/
theorem sepDistVec_le_linfDivVec [Nonempty S] (μ π : S → ℝ) : sepDistVec μ π ≤ linfDivVec μ π :=
  (sepDistVec_le_iff μ π _).mpr fun x ↦
    (show 1 - μ x / π x ≤ |μ x / π x - 1| by rw [abs_sub_comm]; exact le_abs_self _).trans
      (le_linfDivVec μ π x)

/-- **$\chi^2$ blow-up lower bound**: whenever $d_{\mathrm{TV}}(\mu, \pi) < 1$ and $\pi > 0$,
$d_{\mathrm{TV}}(\mu, \pi)^2 / (1 - d_{\mathrm{TV}}(\mu, \pi)) \le d_{2,\pi}(\mu, \pi)^2$. -/
theorem tvDistVec_sq_div_one_sub_le_l2DivVec_sq {μ π : S → ℝ} (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hlt : tvDistVec μ π < 1) :
    tvDistVec μ π ^ 2 / (1 - tvDistVec μ π) ≤ l2DivVec μ π ^ 2 := by
  classical
  set A : Finset S := univ.filter (fun x ↦ π x < μ x)
  have hpos : ∑ x ∈ A, |μ x - π x| = ∑ x ∈ A, (μ x - π x) :=
    sum_congr rfl fun x hx ↦ abs_of_pos (sub_pos.mpr (mem_filter.mp hx).2)
  have hneg : ∑ x ∈ Aᶜ, |μ x - π x| = -∑ x ∈ Aᶜ, (μ x - π x) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x hx ↦ abs_of_nonpos (sub_nonpos.mpr
      (not_lt.mp fun h ↦ (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ x, h⟩)))
  have hzero : ∑ x : S, (μ x - π x) = 0 := by
    rw [sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self]
  have htv_eq : tvDistVec μ π = ∑ x ∈ A, (μ x - π x) := by
    have hsplit := sum_add_sum_compl A (fun x ↦ |μ x - π x|)
    have hsplit2 := sum_add_sum_compl A (fun x ↦ μ x - π x)
    rw [tvDistVec_apply, ← hsplit, hpos, hneg]; linarith
  have hA_π_le : ∑ x ∈ A, π x ≤ 1 - tvDistVec μ π := by
    have hA_μ_le : ∑ x ∈ A, μ x ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ ↦ hμ.nonneg x).trans_eq
        hμ.sum_eq_one
    rw [htv_eq, sum_sub_distrib]; linarith
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun x ↦ √(π x)) (fun x ↦ √(π x) * (μ x / π x - 1))
  have hlhs : ∑ x ∈ A, √(π x) * (√(π x) * (μ x / π x - 1)) = tvDistVec μ π := by
    rw [htv_eq]; exact sum_congr rfl fun x _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hπ_pos x).le, mul_sub,
        mul_div_cancel₀ _ (hπ_pos x).ne', mul_one]
  have hrhs1 : ∑ x ∈ A, √(π x) ^ 2 = ∑ x ∈ A, π x :=
    sum_congr rfl fun x _ ↦ Real.sq_sqrt (hπ_pos x).le
  have hrhs2 : ∑ x ∈ A, (√(π x) * (μ x / π x - 1)) ^ 2 ≤ l2DivVec μ π ^ 2 := by
    rw [l2DivVec_sq hπ.nonneg]
    exact (sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ_pos x).le]).trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        fun x _ _ ↦ mul_nonneg (hπ.nonneg x) (sq_nonneg _))
  rw [hlhs, hrhs1] at hcs; rw [div_le_iff₀ (sub_pos.mpr hlt)]
  exact hcs.trans ((mul_le_mul hA_π_le hrhs2 (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr hlt.le)).trans_eq (mul_comm _ _))

/-- Left-neighborhood blow-up of $x \mapsto x^2 / (1 - x)$ as $x \to 1^-$. -/
theorem tendsto_sq_div_one_sub_nhdsWithin_one :
    Tendsto (fun x : ℝ ↦ x ^ 2 / (1 - x)) (𝓝[<] 1) atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [Ioo_mem_nhdsLT (max_lt (by norm_num : (1 / 2 : ℝ) < 1)
    (sub_lt_self 1 (by positivity : 0 < (4 * M)⁻¹)))] with x hx
  have hx_half : (1 / 2 : ℝ) < x := (le_max_left _ _).trans_lt hx.1
  have hx_sub : 1 - x < (4 * M)⁻¹ := by linarith [(le_max_right (1 / 2) _).trans_lt hx.1]
  refine (le_max_left B 1).trans ((le_div_iff₀ (sub_pos.mpr hx.2)).mpr ?_)
  have h1 : M * (1 - x) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hx_sub.le hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  nlinarith

/-- **Bretagnolle–Huber relative-entropy blow-up lower bound**. -/
theorem neg_log_one_sub_tvDistVec_sq_le_klDivVec {μ π : S → ℝ} (hμ : IsProbDist μ)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hlt : tvDistVec μ π < 1) :
    -Real.log (1 - tvDistVec μ π ^ 2) ≤ klDivVec μ π := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have htv : MeasureTheory.tvDist hμ.toPMF.toMeasure hπ.toPMF.toMeasure < 2 := by
    rw [← two_mul_tvDistVec_eq_tvDist hμ hπ]; linarith
  have hbh := InformationTheory.ofReal_neg_log_one_sub_tvDist_sq_div_four_le_klDiv htv
  rw [← two_mul_tvDistVec_eq_tvDist hμ hπ,
    show (2 * tvDistVec μ π) ^ 2 / 4 = tvDistVec μ π ^ 2 by ring,
    ← ofReal_klDivVec_eq_klDiv hμ hπ hπ_pos] at hbh
  exact (ENNReal.ofReal_le_ofReal_iff (klDivVec_nonneg hμ hπ hπ_pos)).mp hbh

/-- Left-neighborhood blow-up of $x \mapsto -\log(1 - x^2)$ as $x \to 1^-$. -/
theorem tendsto_neg_log_one_sub_sq_nhdsWithin_one :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - x ^ 2)) (𝓝[<] 1) atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set δ : ℝ := min (1 / 2) (Real.exp (-B) / 2)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 (lt_min (by norm_num) (by positivity) : 0 < δ))]
    with x hx
  have hx_lo : (1 / 2 : ℝ) < x := by linarith [min_le_left (1 / 2) (Real.exp (-B) / 2), hx.1]
  have h1x2_lt : 1 - x ^ 2 < Real.exp (-B) :=
    (show 1 - x ^ 2 < δ * 2 by nlinarith [hx.1, hx.2]).trans_le
      (by linarith [min_le_right (1 / 2) (Real.exp (-B) / 2)])
  have hlog := Real.log_lt_log (by nlinarith [hx.2]) h1x2_lt; rw [Real.log_exp] at hlog; linarith

end DiscrepancyBounds

/-! ### 4. Distinguishing-statistic total-variation lower bound -/

section DistinguishingStatistic

variable {S : Type*} [Fintype S]

private lemma sum_centered_midpoint_sq {ρ : S → ℝ} (hρ : IsProbDist ρ) (f : S → ℝ) (m : ℝ) :
    ∑ x : S, ρ x * (f x - m) ^ 2 = ctmcVar ρ f + (ctmcExpect ρ f - m) ^ 2 := by
  set μf := ctmcExpect ρ f
  have hexp : ∑ x : S, ρ x * (f x - m) ^ 2 =
      (∑ x : S, ρ x * (f x - μf) ^ 2) + 2 * (μf - m) * (∑ x : S, ρ x * (f x - μf)) +
        (μf - m) ^ 2 * ∑ x : S, ρ x := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hmean0 : ∑ x : S, ρ x * (f x - μf) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← ctmcExpect_def, ← sum_mul, hρ.sum_eq_one, one_mul]
    exact sub_self _
  rw [hexp, ← ctmcVar_def, hmean0, hρ.sum_eq_one]; ring

/-- **Distinguishing-statistic total-variation inequality**:
$(E_\mu[f] - E_\pi[f])^2 \le d_{\mathrm{TV}}(\mu, \pi)
\bigl((E_\mu[f] - E_\pi[f])^2 + 2\,\mathrm{Var}_\mu(f) + 2\,\mathrm{Var}_\pi(f)\bigr)$. -/
theorem sq_sub_ctmcExpect_le_tvDistVec_mul {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (f : S → ℝ) :
    (ctmcExpect μ f - ctmcExpect π f) ^ 2 ≤
      tvDistVec μ π * ((ctmcExpect μ f - ctmcExpect π f) ^ 2 +
        2 * ctmcVar μ f + 2 * ctmcVar π f) := by
  set m : ℝ := (ctmcExpect μ f + ctmcExpect π f) / 2; set g : S → ℝ := fun x ↦ f x - m
  have hdiff_eq : ctmcExpect μ f - ctmcExpect π f = ∑ x : S, g x * (μ x - π x) := by
    have hsplit : ∑ x : S, g x * (μ x - π x) =
        (∑ x : S, μ x * f x) - (∑ x : S, π x * f x) - m * (∑ x : S, μ x - ∑ x : S, π x) := by
      simp only [g, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, ← ctmcExpect_def, ← ctmcExpect_def, hμ.sum_eq_one, hπ.sum_eq_one]; ring
  have habs_le : |ctmcExpect μ f - ctmcExpect π f| ≤
      ∑ x : S, √(|μ x - π x|) * (|g x| * √(|μ x - π x|)) := by
    rw [hdiff_eq]; refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ ?_)
    have hsq := Real.mul_self_sqrt (abs_nonneg (μ x - π x))
    rw [abs_mul]; linear_combination -(|g x| * hsq)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x ↦ √(|μ x - π x|))
    (fun x ↦ |g x| * √(|μ x - π x|))
  have hterm1 : ∑ x : S, √(|μ x - π x|) ^ 2 = 2 * tvDistVec μ π := by
    rw [tvDistVec_apply, show (2 : ℝ) * ((1 / 2) * ∑ x : S, |μ x - π x|) =
      ∑ x : S, |μ x - π x| by ring]
    exact sum_congr rfl fun x _ ↦ Real.sq_sqrt (abs_nonneg _)
  have hterm2 : ∑ x : S, (|g x| * √(|μ x - π x|)) ^ 2 ≤
      ∑ x : S, μ x * g x ^ 2 + ∑ x : S, π x * g x ^ 2 := by
    rw [← sum_add_distrib]; refine sum_le_sum fun x _ ↦ ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _), ← add_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hμ.nonneg x), abs_of_nonneg (hπ.nonneg x)]))
      (sq_nonneg _)
  rw [hterm1] at hcs
  have hcomb : ∑ x : S, μ x * g x ^ 2 + ∑ x : S, π x * g x ^ 2 =
      ctmcVar μ f + ctmcVar π f + (ctmcExpect μ f - ctmcExpect π f) ^ 2 / 2 := by
    rw [sum_centered_midpoint_sq hμ f m, sum_centered_midpoint_sq hπ f m]; dsimp only [m]; ring
  have hsq1 : (ctmcExpect μ f - ctmcExpect π f) ^ 2 ≤
      (2 * tvDistVec μ π) * (∑ x : S, (|g x| * √(|μ x - π x|)) ^ 2) := by
    rw [← sq_abs (ctmcExpect μ f - ctmcExpect π f)]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans hcs
  exact hsq1.trans ((mul_le_mul_of_nonneg_left hterm2
    (mul_nonneg zero_le_two (tvDistVec_nonneg μ π))).trans_eq (by rw [hcomb]; ring))

/-- **Ratio form of the distinguishing-statistic total-variation lower bound**. -/
theorem div_le_tvDistVec_of_pos {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    {f : S → ℝ}
    (hpos : 0 < (ctmcExpect μ f - ctmcExpect π f) ^ 2 + 2 * ctmcVar μ f + 2 * ctmcVar π f) :
    (ctmcExpect μ f - ctmcExpect π f) ^ 2 /
      ((ctmcExpect μ f - ctmcExpect π f) ^ 2 + 2 * ctmcVar μ f + 2 * ctmcVar π f) ≤
      tvDistVec μ π :=
  (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using sq_sub_ctmcExpect_le_tvDistVec_mul hμ hπ f)

end DistinguishingStatistic

/-! ### 5. Non-vacuity witnesses on nontrivial finite state spaces -/

section DiscrepancyWitnesses

/-- On every nontrivial finite type $S$, there exist probability distributions $\mu, \pi$ on $S$
with $\pi > 0$ pointwise such that all vector discrepancies (`tvDistVec`, `klDivVec`, `l2DivVec`,
`sepDistVec`, `linfDivVec`) are strictly positive. -/
theorem exists_klDivVec_pos_and_l2DivVec_pos {S : Type*} [Fintype S] [Nontrivial S] :
    ∃ μ π : S → ℝ, IsProbDist μ ∧ IsProbDist π ∧ (∀ x, 0 < π x) ∧
      0 < tvDistVec μ π ∧ 0 < klDivVec μ π ∧ 0 < l2DivVec μ π ∧
      0 < sepDistVec μ π ∧ 0 < linfDivVec μ π := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne S
  set c : ℝ := (Fintype.card S : ℝ)⁻¹
  have hc_pos : 0 < c := by positivity
  let μ : S → ℝ := Pi.single x₀ 1
  let π : S → ℝ := fun _ ↦ c
  have hμ : IsProbDist μ := isProbDist_pi_single x₀
  have hπ : IsProbDist π := ⟨fun _ ↦ hc_pos.le, by
    simp only [π, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)⟩
  have hπ_pos : ∀ x, 0 < π x := fun _ ↦ hc_pos
  have htv_pos : 0 < tvDistVec μ π := by
    rw [tvDistVec_apply]
    have hx₁ : 0 < |μ x₁ - π x₁| := by
      simp only [μ, π, Pi.single_eq_of_ne hne.symm, zero_sub, abs_neg, abs_of_pos hc_pos]
      exact hc_pos
    have hsum_pos : 0 < ∑ x : S, |μ x - π x| :=
      lt_of_lt_of_le hx₁
        (single_le_sum (f := fun x ↦ |μ x - π x|) (fun _ _ ↦ abs_nonneg _) (mem_univ x₁))
    linarith
  have hkl_pos : 0 < klDivVec μ π :=
    (mul_pos zero_lt_two (sq_pos_of_pos htv_pos)).trans_le
      (two_mul_tvDistVec_sq_le_klDivVec hμ hπ hπ_pos)
  have hl2_pos : 0 < l2DivVec μ π := by
    linarith [tvDistVec_le_half_l2DivVec hμ hπ hπ_pos]
  have hsep_pos : 0 < sepDistVec μ π :=
    htv_pos.trans_le (tvDistVec_le_sepDistVec hμ hπ hπ_pos)
  have hlinf_pos : 0 < linfDivVec μ π :=
    hsep_pos.trans_le (sepDistVec_le_linfDivVec μ π)
  exact ⟨μ, π, hμ, hπ, hπ_pos, htv_pos, hkl_pos, hl2_pos, hsep_pos, hlinf_pos⟩

end DiscrepancyWitnesses

end ProbabilityTheory
