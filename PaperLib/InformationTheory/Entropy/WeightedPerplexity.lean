/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bounded Surprisal, Weighted Perplexity, and Tail-Mass Lower Bounds

Logarithmic surprisal $-\log \alpha$ on positive scores, weighted average surprisal and weighted
perplexity over finite weighted index sets, exact range and endpoint rigidity characterizations,
weighted sublevel (survival) fractions, finite weighted Markov inequalities, and sharp
perplexity-to-tail lower bounds with equality characterization and $\varepsilon$-sharpness on
two-point spaces.

## Main declarations

- `surprisal`, `surprisal_def`, `surprisal_one`, `surprisal_inv`, `exp_neg_surprisal`,
  `exp_surprisal`, `strictAntiOn_surprisal`, `surprisal_le_surprisal_iff`,
  `surprisal_lt_surprisal_iff`, `surprisal_le_iff`, `le_surprisal_iff`, `surprisal_nonneg`,
  `surprisal_mem_Icc`, `surprisal_min`, `surprisal_one_div_one_add`,
  `surprisal_inv_card_eq_pmfShannonEntropyReal_uniformFintype`.
- `weightedMean`, `weightedMean_def`, `weightedMean_const`, `weightedMean_nonneg`,
  `weightedMean_pos`, `weightedMean_le`, `le_weightedMean`, `weightedSurprisal`,
  `weightedSurprisal_def`, `weightedPerplexity`, `weightedPerplexity_def`,
  `log_weightedPerplexity`, `weightedPerplexity_pos`, `one_le_weightedPerplexity`,
  `weightedPerplexity_le_inv`, `weightedSurprisal_const`, `weightedPerplexity_const`,
  `weightedSurprisal_smul_left`, `weightedPerplexity_smul_left`,
  `weightedSurprisal_congr_of_ne_zero`, `weightedPerplexity_congr_of_ne_zero`,
  `weightedSurprisal_pmf`, `weightedPerplexity_pmf`, `weightedSurprisal_pmf_self`,
  `weightedPerplexity_pmf_self`, `weightedSurprisal_mem_Icc`, `weightedPerplexity_mem_Icc`,
  `weightedPerplexity_eq_one_iff`, `weightedPerplexity_eq_inv_iff`.
- `weightedThresholdFrac`, `weightedThresholdFrac_def`, `weightedSublevelFraction`,
  `weightedSublevelFraction_def`, `weightedSublevelFraction_eq_sum_filter`,
  `weightedSublevelFraction_eq_surprisal_ge`, `weightedSublevelFraction_mem_Icc`,
  `weightedSublevelFraction_mono`, `weightedSublevelFraction_one`, `weighted_markov_le`,
  `weighted_markov_survival_le`, `weighted_markov_survival_pos`,
  `weighted_expectation_surprisal_gap`, `one_sub_surprisal_gap_div_le_weightedSublevelFraction`,
  `log_weightedPerplexity_le_surprisal_add_mul`, `log_weightedPerplexity_sub_surprisal_div_le`,
  `log_weightedPerplexity_sub_surprisal_div_pos`, `weightedSublevelFraction_pos_of_surprisal_lt`,
  `log_weightedPerplexity_sub_surprisal_div_eq_iff`,
  `weightedPerplexity_sub_surprisal_div_le_weightedThresholdFrac`,
  `weightedThresholdFrac_pos_of_surprisal_lt`,
  `exists_fin_two_weightedSublevelFraction_sub_lt`,
  `exists_fin_two_weightedPerplexity_strict_tail_witness`,
  `exists_fin_three_weightedPerplexity_strict_tail_witness`.

## References

* Madhuparna Das, Soumya Banerjee, *Proof Perplexity: A Probabilistic Approach to Measuring
  non-triviality in Machine Generated Proofs*, arXiv:2610.22612 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset Set

namespace InformationTheory

/-! ### 1. Logarithmic surprisal on positive scores -/

section Surprisal

/-- Natural-base logarithmic surprisal $s(\alpha) = -\log \alpha$ of a real score $\alpha$. -/
def surprisal (α : ℝ) : ℝ := -Real.log α

/-- Definitional unfolding of `InformationTheory.surprisal`. -/
lemma surprisal_def (α : ℝ) : surprisal α = -Real.log α := rfl

@[simp, grind =] lemma surprisal_one : surprisal 1 = 0 := by
  simp [surprisal_def]

@[simp, grind =] lemma surprisal_inv (x : ℝ) : surprisal x⁻¹ = Real.log x := by
  simp [surprisal_def]

lemma surprisal_one_div (x : ℝ) : surprisal (1 / x) = Real.log x := by
  rw [one_div, surprisal_inv]

/-- Recovering a positive score $\alpha > 0$ from its surprisal via $\exp(-s(\alpha)) = \alpha$. -/
lemma exp_neg_surprisal {α : ℝ} (hα : 0 < α) : Real.exp (-surprisal α) = α := by
  rw [surprisal_def, neg_neg, Real.exp_log hα]

/-- Exponentiating the surprisal of a positive score $\alpha > 0$ yields $\alpha^{-1}$. -/
lemma exp_surprisal {α : ℝ} (hα : 0 < α) : Real.exp (surprisal α) = α⁻¹ := by
  rw [surprisal_def, Real.exp_neg, Real.exp_log hα]

/-- Surprisal is strictly antitone on $(0, \infty)$. -/
theorem strictAntiOn_surprisal : StrictAntiOn surprisal (Set.Ioi 0) :=
  fun _ ha _ _ hab ↦ neg_lt_neg (Real.log_lt_log ha hab)

/-- For positive $\alpha, \beta > 0$, $s(\alpha) \le s(\beta) \iff \beta \le \alpha$. -/
theorem surprisal_le_surprisal_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    surprisal α ≤ surprisal β ↔ β ≤ α :=
  strictAntiOn_surprisal.le_iff_ge hα hβ

/-- For positive $\alpha, \beta > 0$, $s(\alpha) < s(\beta) \iff \beta < \alpha$. -/
theorem surprisal_lt_surprisal_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    surprisal α < surprisal β ↔ β < α :=
  strictAntiOn_surprisal.lt_iff_gt hα hβ

/-- For positive $\alpha, \beta > 0$, $s(\alpha) = s(\beta) \iff \alpha = \beta$. -/
theorem surprisal_eq_surprisal_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    surprisal α = surprisal β ↔ α = β :=
  strictAntiOn_surprisal.injOn.eq_iff hα hβ

/-- For positive $p > 0$ and any $c \in \mathbb{R}$,
$s(p) \le c \iff \exp(-c) \le p$. -/
theorem surprisal_le_iff {p c : ℝ} (hp : 0 < p) :
    surprisal p ≤ c ↔ Real.exp (-c) ≤ p := by
  rw [surprisal_def, neg_le, ← Real.exp_le_exp, Real.exp_log hp]

/-- For positive $p > 0$ and any $c \in \mathbb{R}$,
$c \le s(p) \iff p \le \exp(-c)$. -/
theorem le_surprisal_iff {p c : ℝ} (hp : 0 < p) :
    c ≤ surprisal p ↔ p ≤ Real.exp (-c) := by
  rw [surprisal_def, le_neg, ← Real.exp_le_exp, Real.exp_log hp]

/-- Surprisal is nonnegative on $(0, 1]$. -/
theorem surprisal_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 0 ≤ surprisal α := by
  simpa [surprisal_one] using (surprisal_le_surprisal_iff zero_lt_one hα0).2 hα1

/-- For positive $\alpha > 0$, $s(\alpha) = 0$ if and only if $\alpha = 1$. -/
theorem surprisal_eq_zero_iff {α : ℝ} (hα : 0 < α) : surprisal α = 0 ↔ α = 1 := by
  simpa [surprisal_one] using surprisal_eq_surprisal_iff hα zero_lt_one

/-- For $\alpha \in [\alpha_{\min}, 1]$ with $\alpha_{\min} > 0$, one has
$s(\alpha) \in [0, s(\alpha_{\min})]$. -/
theorem surprisal_mem_Icc {α α_min : ℝ} (hmin : 0 < α_min) (hα : α ∈ Set.Icc α_min 1) :
    surprisal α ∈ Set.Icc 0 (surprisal α_min) := by
  have hα_pos : 0 < α := lt_of_lt_of_le hmin hα.1
  exact ⟨surprisal_nonneg hα_pos hα.2, (surprisal_le_surprisal_iff hα_pos hmin).2 hα.1⟩

/-- Minimum-to-maximum duality for surprisal on $(0, \infty)$:
$s(\min(a, b)) = \max(s(a), s(b))$. -/
theorem surprisal_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    surprisal (min a b) = max (surprisal a) (surprisal b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left ((surprisal_le_surprisal_iff hb ha).2 hab)]
  · rw [min_eq_right hba, max_eq_right ((surprisal_le_surprisal_iff ha hb).2 hba)]

/-- Uniform-pool baseline surprisal: $s(1 / (1 + M)) = \log(1 + M)$ for every $M \in \mathbb{N}$. -/
lemma surprisal_one_div_one_add (M : ℕ) :
    surprisal (1 / (1 + (M : ℝ))) = Real.log (1 + (M : ℝ)) :=
  surprisal_one_div (1 + (M : ℝ))

/-- Bridge between uniform-pool surprisal and uniform discrete Shannon entropy: when
$|X| = M + 1$, $s(1 / (1 + M))$ equals $H_{\mathbb{R}}(\mathrm{uniformFintype}(X))$. -/
theorem surprisal_inv_card_eq_pmfShannonEntropyReal_uniformFintype {X : Type*} [Fintype X]
    [Nonempty X] {M : ℕ} (hcard : Fintype.card X = M + 1) :
    surprisal (1 / (1 + (M : ℝ))) = pmfShannonEntropyReal (PMF.uniformFintype X) := by
  rw [surprisal_one_div_one_add, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, hcard]
  push_cast
  ring_nf

end Surprisal

/-! ### 2. Weighted average surprisal and weighted perplexity -/

section WeightedPerplexity

variable {ι : Type*}

/-- Weighted mean $(\sum_{i \in s} w_i f_i) / \sum_{i \in s} w_i$ of $f : \iota \to \mathbb{R}$
with respect to weights $w : \iota \to \mathbb{R}$ over a finite set $s$. Totalized to `0` when
$\sum_{i \in s} w_i = 0$; identities explicitly guard total weight. -/
def weightedMean (w f : ι → ℝ) (s : Finset ι) : ℝ :=
  (∑ i ∈ s, w i * f i) / ∑ i ∈ s, w i

/-- Definitional unfolding of `InformationTheory.weightedMean`. -/
lemma weightedMean_def (w f : ι → ℝ) (s : Finset ι) :
    weightedMean w f s = (∑ i ∈ s, w i * f i) / ∑ i ∈ s, w i := rfl

@[simp] lemma weightedMean_const {w : ι → ℝ} {s : Finset ι}
    (hw : ∑ i ∈ s, w i ≠ 0) (c : ℝ) : weightedMean w (fun _ ↦ c) s = c := by
  rw [weightedMean_def, ← Finset.sum_mul, mul_div_cancel_left₀ _ hw]

/-- Nonnegativity of `InformationTheory.weightedMean` for nonnegative weights and values. -/
theorem weightedMean_nonneg {w f : ι → ℝ} {s : Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ weightedMean w f s :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hf i hi))
    (Finset.sum_nonneg hw)

/-- Strict positivity of `InformationTheory.weightedMean` for nonnegative weights with positive
total weight and strictly positive values on $s$. -/
theorem weightedMean_pos {w f : ι → ℝ} {s : Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) (hf : ∀ i ∈ s, 0 < f i) :
    0 < weightedMean w f s := by
  rw [weightedMean_def]
  refine div_pos ?_ hw_sum
  by_contra hle
  push Not at hle
  have hnn : ∀ i ∈ s, 0 ≤ w i * f i := fun i hi ↦ mul_nonneg (hw i hi) (hf i hi).le
  have hsum0 : ∑ i ∈ s, w i * f i = 0 := le_antisymm hle (Finset.sum_nonneg hnn)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0
  have hw0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦
    (mul_eq_zero.1 (hzero i hi)).resolve_right (hf i hi).ne'
  linarith

/-- Upper bound for `InformationTheory.weightedMean` under nonnegative weights and positive total
weight. -/
theorem weightedMean_le {w f : ι → ℝ} {s : Finset ι} {M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) (hf : ∀ i ∈ s, f i ≤ M) :
    weightedMean w f s ≤ M := by
  rw [weightedMean_def, div_le_iff₀ hw_sum, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

/-- Lower bound for `InformationTheory.weightedMean` under nonnegative weights and positive total
weight. -/
theorem le_weightedMean {w f : ι → ℝ} {s : Finset ι} {m : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) (hf : ∀ i ∈ s, m ≤ f i) :
    m ≤ weightedMean w f s := by
  rw [weightedMean_def, le_div_iff₀ hw_sum, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

/-- Weighted average surprisal $\bar{s}_w(\alpha) = \bigl(\sum_i w_i s(\alpha_i)\bigr) / \sum_i w_i$
of a score profile $\alpha : \iota \to \mathbb{R}$ with weights $w : \iota \to \mathbb{R}$ on a
finite index type $\iota$. -/
def weightedSurprisal [Fintype ι] (w α : ι → ℝ) : ℝ :=
  weightedMean w (fun i ↦ surprisal (α i)) Finset.univ

/-- Definitional unfolding of `InformationTheory.weightedSurprisal`. -/
lemma weightedSurprisal_def [Fintype ι] (w α : ι → ℝ) :
    weightedSurprisal w α = (∑ i, w i * surprisal (α i)) / ∑ i, w i := rfl

/-- Weighted perplexity $\mathrm{PPL}_w(\alpha) = \exp(\bar{s}_w(\alpha))$ of a score profile
$\alpha : \iota \to \mathbb{R}$ with weights $w : \iota \to \mathbb{R}$. -/
def weightedPerplexity [Fintype ι] (w α : ι → ℝ) : ℝ :=
  Real.exp (weightedSurprisal w α)

/-- Definitional unfolding of `InformationTheory.weightedPerplexity`. -/
lemma weightedPerplexity_def [Fintype ι] (w α : ι → ℝ) :
    weightedPerplexity w α = Real.exp (weightedSurprisal w α) := rfl

@[simp, grind =] lemma log_weightedPerplexity [Fintype ι] (w α : ι → ℝ) :
    Real.log (weightedPerplexity w α) = weightedSurprisal w α := by
  rw [weightedPerplexity_def, Real.log_exp]

/-- Weighted perplexity is always strictly positive. -/
lemma weightedPerplexity_pos [Fintype ι] (w α : ι → ℝ) : 0 < weightedPerplexity w α :=
  Real.exp_pos _

@[simp] lemma weightedSurprisal_const [Fintype ι] {w : ι → ℝ} (hw : ∑ i, w i ≠ 0)
    (c : ℝ) : weightedSurprisal w (fun _ ↦ c) = surprisal c := by
  rw [weightedSurprisal_def, ← Finset.sum_mul, mul_div_cancel_left₀ _ hw]

@[simp] lemma weightedPerplexity_const [Fintype ι] {w : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : ∑ i, w i ≠ 0) : weightedPerplexity w (fun _ ↦ c) = c⁻¹ := by
  rw [weightedPerplexity_def, weightedSurprisal_const hw, exp_surprisal hc]

/-- Weighted average surprisal is invariant under nonzero scalar rescaling of the weights. -/
theorem weightedSurprisal_smul_left [Fintype ι] {c : ℝ} (hc : c ≠ 0) (w α : ι → ℝ) :
    weightedSurprisal (c • w) α = weightedSurprisal w α := by
  rw [weightedSurprisal_def, weightedSurprisal_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Weighted perplexity is invariant under nonzero scalar rescaling of the weights. -/
theorem weightedPerplexity_smul_left [Fintype ι] {c : ℝ} (hc : c ≠ 0) (w α : ι → ℝ) :
    weightedPerplexity (c • w) α = weightedPerplexity w α := by
  rw [weightedPerplexity_def, weightedPerplexity_def, weightedSurprisal_smul_left hc]

/-- Scores at zero-weight indices do not affect `InformationTheory.weightedSurprisal`. -/
theorem weightedSurprisal_congr_of_ne_zero [Fintype ι] {w α β : ι → ℝ}
    (h : ∀ i, w i ≠ 0 → α i = β i) : weightedSurprisal w α = weightedSurprisal w β := by
  rw [weightedSurprisal_def, weightedSurprisal_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · rw [h i hwi]

/-- Scores at zero-weight indices do not affect `InformationTheory.weightedPerplexity`. -/
theorem weightedPerplexity_congr_of_ne_zero [Fintype ι] {w α β : ι → ℝ}
    (h : ∀ i, w i ≠ 0 → α i = β i) : weightedPerplexity w α = weightedPerplexity w β := by
  rw [weightedPerplexity_def, weightedPerplexity_def, weightedSurprisal_congr_of_ne_zero h]

/-- Specialization of `InformationTheory.weightedSurprisal` to a finite `PMF` weight profile. -/
theorem weightedSurprisal_pmf [Fintype ι] (p : PMF ι) (α : ι → ℝ) :
    weightedSurprisal (fun i ↦ (p i).toReal) α = ∑ i, (p i).toReal * surprisal (α i) := by
  rw [weightedSurprisal_def, p.sum_toReal_eq_one, div_one]

/-- Specialization of `InformationTheory.weightedPerplexity` to a finite `PMF` weight profile. -/
theorem weightedPerplexity_pmf [Fintype ι] (p : PMF ι) (α : ι → ℝ) :
    weightedPerplexity (fun i ↦ (p i).toReal) α =
      Real.exp (∑ i, (p i).toReal * surprisal (α i)) := by
  rw [weightedPerplexity_def, weightedSurprisal_pmf]

/-- Self-weighted average surprisal of a finite `PMF` equals its real Shannon entropy. -/
theorem weightedSurprisal_pmf_self [Fintype ι] (p : PMF ι) :
    weightedSurprisal (fun i ↦ (p i).toReal) (fun i ↦ (p i).toReal) = pmfShannonEntropyReal p := by
  rw [weightedSurprisal_pmf, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [surprisal_def, Real.negMulLog]; ring

/-- Self-weighted perplexity of a finite `PMF` equals $\exp(H_{\mathbb{R}}(p))$. -/
theorem weightedPerplexity_pmf_self [Fintype ι] (p : PMF ι) :
    weightedPerplexity (fun i ↦ (p i).toReal) (fun i ↦ (p i).toReal) =
      Real.exp (pmfShannonEntropyReal p) := by
  rw [weightedPerplexity_def, weightedSurprisal_pmf_self]

/-- Sharp range bounds for weighted average surprisal when active scores lie in
$[\alpha_{\min}, 1]$ with $\alpha_{\min} > 0$. -/
theorem weightedSurprisal_mem_Icc [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedSurprisal w α ∈ Set.Icc 0 (surprisal α_min) := by
  rw [weightedSurprisal_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hw_sum.le,
    (div_le_iff₀ hw_sum).2 ?_⟩
  · by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_nonneg (hw i) (surprisal_mem_Icc hmin (hα i hwi)).1
  · rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_le_mul_of_nonneg_left (surprisal_mem_Icc hmin (hα i hwi)).2 (hw i)

/-- Convenience form of `InformationTheory.weightedSurprisal_mem_Icc` when every index lies in
$[\alpha_{\min}, 1]$. -/
theorem weightedSurprisal_mem_Icc_of_mem [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) :
    weightedSurprisal w α ∈ Set.Icc 0 (surprisal α_min) :=
  weightedSurprisal_mem_Icc hw hw_sum hmin fun i _ ↦ hα i

/-- Sharp range bounds for weighted perplexity: when active scores lie in $[\alpha_{\min}, 1]$ with
$\alpha_{\min} > 0$, one has $\mathrm{PPL}_w(\alpha) \in [1, \alpha_{\min}^{-1}]$. -/
theorem weightedPerplexity_mem_Icc [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α ∈ Set.Icc 1 α_min⁻¹ := by
  have hmem := weightedSurprisal_mem_Icc hw hw_sum hmin hα
  rw [weightedPerplexity_def]
  exact ⟨by simpa using Real.exp_le_exp.2 hmem.1,
    by simpa [exp_surprisal hmin] using Real.exp_le_exp.2 hmem.2⟩

/-- Convenience form of `InformationTheory.weightedPerplexity_mem_Icc` when every index lies in
$[\alpha_{\min}, 1]$. -/
theorem weightedPerplexity_mem_Icc_of_mem [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α ∈ Set.Icc 1 α_min⁻¹ :=
  weightedPerplexity_mem_Icc hw hw_sum hmin fun i _ ↦ hα i

/-- Lower bound `1 ≤ weightedPerplexity w α` whenever active scores lie in `(0, 1]`. -/
theorem one_le_weightedPerplexity [Fintype ι] {w α : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i)
    (hα : ∀ i, w i ≠ 0 → 0 < α i ∧ α i ≤ 1) :
    1 ≤ weightedPerplexity w α := by
  rw [weightedPerplexity_def, Real.one_le_exp_iff, weightedSurprisal_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hw_sum.le
  by_cases hwi : w i = 0
  · simp [hwi]
  · exact mul_nonneg (hw i) (surprisal_nonneg (hα i hwi).1 (hα i hwi).2)

/-- Upper bound `weightedPerplexity w α ≤ α_min⁻¹` whenever active scores are bounded below by
`α_min > 0`. -/
theorem weightedPerplexity_le_inv [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α_min ≤ α i) :
    weightedPerplexity w α ≤ α_min⁻¹ := by
  rw [weightedPerplexity_def, ← exp_surprisal hmin, Real.exp_le_exp, weightedSurprisal_def,
    div_le_iff₀ hw_sum, mul_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hαi : 0 < α i := lt_of_lt_of_le hmin (hα i hwi)
    exact mul_le_mul_of_nonneg_left ((surprisal_le_surprisal_iff hαi hmin).2 (hα i hwi)) (hw i)

/-- Lower-endpoint rigidity for weighted average surprisal: under active scores in
$[\alpha_{\min}, 1]$, $\bar{s}_w(\alpha) = 0$ if and only if $\alpha_i = 1$ for all active
indices $i$. -/
theorem weightedSurprisal_eq_zero_iff [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedSurprisal w α = 0 ↔ ∀ i, w i ≠ 0 → α i = 1 := by
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * surprisal (α i) := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_nonneg (hw i) (surprisal_mem_Icc hmin (hα i hwi)).1
  rw [weightedSurprisal_def, div_eq_zero_iff, or_iff_left hw_sum.ne',
    Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine ⟨fun h i hwi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hmul := h i (Finset.mem_univ i)
    have hs0 : surprisal (α i) = 0 := (mul_eq_zero.1 hmul).resolve_left hwi
    exact (surprisal_eq_zero_iff (lt_of_lt_of_le hmin (hα i hwi).1)).1 hs0
  · by_cases hwi : w i = 0
    · simp [hwi]
    · simp [h i hwi]

/-- Lower-endpoint rigidity for weighted perplexity: under active scores in $[\alpha_{\min}, 1]$,
$\mathrm{PPL}_w(\alpha) = 1$ if and only if $\alpha_i = 1$ for all active indices $i$. -/
theorem weightedPerplexity_eq_one_iff [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α = 1 ↔ ∀ i, w i ≠ 0 → α i = 1 := by
  rw [weightedPerplexity_def, Real.exp_eq_one_iff]
  exact weightedSurprisal_eq_zero_iff hw hw_sum hmin hα

/-- Convenience form of `InformationTheory.weightedPerplexity_eq_one_iff` when every index lies in
$[\alpha_{\min}, 1]$. -/
theorem weightedPerplexity_eq_one_iff_of_mem [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α = 1 ↔ ∀ i, w i ≠ 0 → α i = 1 :=
  weightedPerplexity_eq_one_iff hw hw_sum hmin fun i _ ↦ hα i

/-- Upper-endpoint rigidity for weighted average surprisal: under active scores in
$[\alpha_{\min}, 1]$, $\bar{s}_w(\alpha) = s(\alpha_{\min})$ if and only if
$\alpha_i = \alpha_{\min}$ for all active indices $i$. -/
theorem weightedSurprisal_eq_surprisal_iff [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedSurprisal w α = surprisal α_min ↔ ∀ i, w i ≠ 0 → α i = α_min := by
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ w i * (surprisal α_min - surprisal (α i)) := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_nonneg (hw i) (sub_nonneg.2 (surprisal_mem_Icc hmin (hα i hwi)).2)
  have hiff : weightedSurprisal w α = surprisal α_min ↔
      ∑ i, w i * (surprisal α_min - surprisal (α i)) = 0 := by
    rw [weightedSurprisal_def, div_eq_iff hw_sum.ne']
    have hdiff : ∑ i, w i * (surprisal α_min - surprisal (α i)) =
        surprisal α_min * (∑ i, w i) - ∑ i, w i * surprisal (α i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hdiff, sub_eq_zero, eq_comm]
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  refine ⟨fun h i hwi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hmul := h i (Finset.mem_univ i)
    have hsub : surprisal α_min - surprisal (α i) = 0 := (mul_eq_zero.1 hmul).resolve_left hwi
    exact (surprisal_eq_surprisal_iff (lt_of_lt_of_le hmin (hα i hwi).1) hmin).1
      (sub_eq_zero.1 hsub).symm
  · by_cases hwi : w i = 0
    · simp [hwi]
    · simp [h i hwi]

/-- Upper-endpoint rigidity for weighted perplexity: under active scores in $[\alpha_{\min}, 1]$,
$\mathrm{PPL}_w(\alpha) = \alpha_{\min}^{-1}$ if and only if $\alpha_i = \alpha_{\min}$ for all
active indices $i$. -/
theorem weightedPerplexity_eq_inv_iff [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α = α_min⁻¹ ↔ ∀ i, w i ≠ 0 → α i = α_min := by
  rw [weightedPerplexity_def, ← exp_surprisal hmin, Real.exp_eq_exp]
  exact weightedSurprisal_eq_surprisal_iff hw hw_sum hmin hα

/-- Convenience form of `InformationTheory.weightedPerplexity_eq_inv_iff` when every index lies in
$[\alpha_{\min}, 1]$. -/
theorem weightedPerplexity_eq_inv_iff_of_mem [Fintype ι] {w α : ι → ℝ} {α_min : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) :
    weightedPerplexity w α = α_min⁻¹ ↔ ∀ i, w i ≠ 0 → α i = α_min :=
  weightedPerplexity_eq_inv_iff hw hw_sum hmin fun i _ ↦ hα i

end WeightedPerplexity

/-! ### 3. Weighted sublevel fraction, finite Markov inequality, and perplexity tail bounds -/

section TailBounds

variable {ι : Type*}

/-- Weighted sublevel fraction
$\bigl(\sum_{i \in s,\, p_i \le \theta} w_i\bigr) / \sum_{i \in s} w_i$ over a finite set $s$. -/
def weightedThresholdFrac (w p : ι → ℝ) (s : Finset ι) (θ : ℝ) : ℝ :=
  (∑ i ∈ s with p i ≤ θ, w i) / ∑ i ∈ s, w i

/-- Definitional unfolding of `InformationTheory.weightedThresholdFrac`. -/
lemma weightedThresholdFrac_def (w p : ι → ℝ) (s : Finset ι) (θ : ℝ) :
    weightedThresholdFrac w p s θ = (∑ i ∈ s with p i ≤ θ, w i) / ∑ i ∈ s, w i := rfl

/-- Weighted sublevel fraction
$\beta_w(\alpha, \theta) = \bigl(\sum_{i : \alpha_i \le \theta} w_i\bigr) / \sum_i w_i$ of total
weight carried by indices whose score does not exceed $\theta$. -/
def weightedSublevelFraction [Fintype ι] (w α : ι → ℝ) (θ : ℝ) : ℝ :=
  weightedThresholdFrac w α Finset.univ θ

/-- Definitional unfolding of `InformationTheory.weightedSublevelFraction`. -/
lemma weightedSublevelFraction_def [Fintype ι] (w α : ι → ℝ) (θ : ℝ) :
    weightedSublevelFraction w α θ = (∑ i, Set.indicator {i | α i ≤ θ} w i) / ∑ i, w i := by
  classical
  rw [weightedSublevelFraction, weightedThresholdFrac_def, Finset.sum_filter]
  simp only [Set.indicator, Set.mem_ofPred_eq]

/-- Expression of `InformationTheory.weightedSublevelFraction` using a filtered finite sum when
the threshold predicate is decidable. -/
lemma weightedSublevelFraction_eq_sum_filter [Fintype ι] (w α : ι → ℝ) (θ : ℝ)
    [DecidablePred (fun i ↦ α i ≤ θ)] :
    weightedSublevelFraction w α θ = (∑ i with α i ≤ θ, w i) / ∑ i, w i := by
  rw [weightedSublevelFraction_def, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : α i ≤ θ <;> simp [Set.indicator, hi]

/-- Weighted sublevel fraction is invariant under nonzero scalar rescaling of the weights. -/
theorem weightedSublevelFraction_smul_left [Fintype ι] {c : ℝ} (hc : c ≠ 0) (w α : ι → ℝ)
    (θ : ℝ) : weightedSublevelFraction (c • w) α θ = weightedSublevelFraction w α θ := by
  rw [weightedSublevelFraction_def, weightedSublevelFraction_def]
  have hnum : ∑ i, Set.indicator {i | α i ≤ θ} (c • w) i =
      c * ∑ i, Set.indicator {i | α i ≤ θ} w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : α i ≤ θ <;> simp [Set.indicator, hi]
  have hden : ∑ i, (c • w) i = c * ∑ i, w i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ hc

/-- Scores at zero-weight indices do not affect `InformationTheory.weightedSublevelFraction`. -/
theorem weightedSublevelFraction_congr_of_ne_zero [Fintype ι] {w α β : ι → ℝ} {θ : ℝ}
    (h : ∀ i, w i ≠ 0 → α i = β i) :
    weightedSublevelFraction w α θ = weightedSublevelFraction w β θ := by
  rw [weightedSublevelFraction_def, weightedSublevelFraction_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [Set.indicator, hwi]
  · simp [Set.indicator, h i hwi]

/-- Specialization of `InformationTheory.weightedSublevelFraction` to a finite `PMF` weight
profile. -/
theorem weightedSublevelFraction_pmf [Fintype ι] (p : PMF ι) (α : ι → ℝ) (θ : ℝ) :
    weightedSublevelFraction (fun i ↦ (p i).toReal) α θ =
      ∑ i, Set.indicator {i | α i ≤ θ} (fun i ↦ (p i).toReal) i := by
  rw [weightedSublevelFraction_def, p.sum_toReal_eq_one, div_one]

/-- Survival equivalence: for positive scores $\alpha_i > 0$ and threshold $\theta > 0$, the
weighted sublevel fraction $\beta_w(\alpha, \theta)$ equals the weighted surprisal survival
fraction at threshold $s(\theta)$. -/
theorem weightedSublevelFraction_eq_surprisal_ge [Fintype ι] {w α : ι → ℝ} {θ : ℝ}
    (hα : ∀ i, 0 < α i) (hθ : 0 < θ) :
    weightedSublevelFraction w α θ =
      (∑ i, Set.indicator {i | surprisal θ ≤ surprisal (α i)} w i) / ∑ i, w i := by
  rw [weightedSublevelFraction_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : ({j : ι | α j ≤ θ} : Set ι) = {j : ι | surprisal θ ≤ surprisal (α j)} := by
    ext j
    exact (surprisal_le_surprisal_iff hθ (hα j)).symm
  rw [hset]

/-- Under nonnegative weights with positive total mass, the weighted sublevel fraction lies in
$[0, 1]$. -/
theorem weightedSublevelFraction_mem_Icc [Fintype ι] {w α : ι → ℝ} {θ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) :
    weightedSublevelFraction w α θ ∈ Set.Icc 0 1 := by
  rw [weightedSublevelFraction_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ hw j) i)
    hw_sum.le, (div_le_one hw_sum).2 (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  by_cases hi : α i ≤ θ <;> simp [Set.indicator, hi, hw i]

/-- Under nonnegative weights with positive total mass, $\theta \mapsto \beta_w(\alpha, \theta)$
is monotone. -/
theorem weightedSublevelFraction_mono [Fintype ι] {w α : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) :
    Monotone (weightedSublevelFraction w α) := by
  intro θ₁ θ₂ hθ
  rw [weightedSublevelFraction_def, weightedSublevelFraction_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hw_sum.le
  by_cases h1 : α i ≤ θ₁
  · have h2 : α i ≤ θ₂ := h1.trans hθ
    simp [Set.indicator, h1, h2]
  · by_cases h2 : α i ≤ θ₂ <;> simp [Set.indicator, h1, h2, hw i]

/-- If every active score satisfies $\alpha_i \le \theta$, then $\beta_w(\alpha, \theta) = 1$. -/
theorem weightedSublevelFraction_eq_one_of_le [Fintype ι] {w α : ι → ℝ} {θ : ℝ}
    (hw_sum : 0 < ∑ i, w i) (hα : ∀ i, w i ≠ 0 → α i ≤ θ) :
    weightedSublevelFraction w α θ = 1 := by
  rw [weightedSublevelFraction_def, div_eq_one_iff_eq hw_sum.ne']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [Set.indicator, hwi]
  · simp [Set.indicator, hα i hwi]

/-- Boundary evaluation at $\theta = 1$: if $\alpha_i \le 1$ for all $i$ and $\sum_i w_i > 0$,
then $\beta_w(\alpha, 1) = 1$. -/
theorem weightedSublevelFraction_one [Fintype ι] {w α : ι → ℝ}
    (hw_sum : 0 < ∑ i, w i) (hα : ∀ i, α i ≤ 1) :
    weightedSublevelFraction w α 1 = 1 :=
  weightedSublevelFraction_eq_one_of_le hw_sum fun i _ ↦ hα i

/-- If every active score strictly exceeds $\theta$, then $\beta_w(\alpha, \theta) = 0$. -/
theorem weightedSublevelFraction_eq_zero_of_lt [Fintype ι] {w α : ι → ℝ} {θ : ℝ}
    (hα : ∀ i, w i ≠ 0 → θ < α i) :
    weightedSublevelFraction w α θ = 0 := by
  rw [weightedSublevelFraction_def]
  have hnum : ∑ i, Set.indicator {i | α i ≤ θ} w i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [Set.indicator, hwi]
    · simp [Set.indicator, not_le.2 (hα i hwi)]
  rw [hnum, zero_div]

/-- Finite weighted Markov inequality: for nonnegative weights with positive total mass, a
function $f : \iota \to \mathbb{R}$ nonnegative on active indices, and any $y > 0$,
$\bigl(\sum_{i : y \le f(i)} w_i\bigr) / \sum_i w_i \le
\bigl(\sum_i w_i f(i)\bigr) / \bigl((\sum_i w_i)\, y\bigr)$. -/
theorem weighted_markov_le [Fintype ι] {w f : ι → ℝ} {y : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hf : ∀ i, w i ≠ 0 → 0 ≤ f i) (hy : 0 < y) :
    (∑ i, Set.indicator {i | y ≤ f i} w i) / ∑ i, w i ≤
      (∑ i, w i * f i) / ((∑ i, w i) * y) := by
  have hmul : (∑ i, Set.indicator {i | y ≤ f i} w i) * y ≤ ∑ i, w i * f i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [Set.indicator, hwi]
    · by_cases hyi : y ≤ f i
      · simpa [Set.indicator, hyi] using mul_le_mul_of_nonneg_left hyi (hw i)
      · simpa [Set.indicator, hyi] using mul_nonneg (hw i) (hf i hwi)
  rw [div_le_div_iff₀ hw_sum (mul_pos hw_sum hy)]
  have hscaled := mul_le_mul_of_nonneg_right hmul hw_sum.le
  linarith

/-- Abstract weighted-Markov survival lower bound on a finite set $s$: if weights are nonnegative
with positive total mass, $f(i) \le M$ on $s$, and $\kappa < M$, then
$(\bar{f}_w - \kappa) / (M - \kappa) \le \bigl(\sum_{i \in s,\, \kappa \le f(i)} w_i\bigr) /
\sum_{i \in s} w_i$. -/
theorem weighted_markov_survival_le {w f : ι → ℝ} {s : Finset ι} {κ M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    (hf : ∀ i ∈ s, f i ≤ M) (hκM : κ < M) :
    (weightedMean w f s - κ) / (M - κ) ≤ (∑ i ∈ s with κ ≤ f i, w i) / ∑ i ∈ s, w i := by
  have hgap : 0 < M - κ := sub_pos.2 hκM
  rw [weightedMean_def, div_le_div_iff₀ hgap hw_sum]
  have hsum_split : ∑ i ∈ s, w i * f i ≤
      (∑ i ∈ s with κ ≤ f i, w i) * M + (∑ i ∈ s with ¬ κ ≤ f i, w i) * κ := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hfi : κ ≤ f i
    · simpa [hfi] using mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
    · have hlt : f i < κ := not_le.1 hfi
      simpa [hfi] using mul_le_mul_of_nonneg_left hlt.le (hw i hi)
  have hpart : (∑ i ∈ s with κ ≤ f i, w i) + (∑ i ∈ s with ¬ κ ≤ f i, w i) = ∑ i ∈ s, w i := by
    classical
    simpa [Finset.sum_filter] using
      Finset.sum_filter_add_sum_filter_not s (fun i ↦ κ ≤ f i) w
  have hmul_le : (∑ i ∈ s, w i * f i) - κ * ∑ i ∈ s, w i ≤
      (∑ i ∈ s with κ ≤ f i, w i) * (M - κ) := by
    calc
      (∑ i ∈ s, w i * f i) - κ * ∑ i ∈ s, w i
          ≤ (∑ i ∈ s with κ ≤ f i, w i) * M + (∑ i ∈ s with ¬ κ ≤ f i, w i) * κ -
              κ * ((∑ i ∈ s with κ ≤ f i, w i) + (∑ i ∈ s with ¬ κ ≤ f i, w i)) := by
            rw [hpart]; exact sub_le_sub_right hsum_split _
      _ = (∑ i ∈ s with κ ≤ f i, w i) * (M - κ) := by ring
  have hdiv_lhs : ((∑ i ∈ s, w i * f i) / ∑ i ∈ s, w i - κ) * ∑ i ∈ s, w i =
      (∑ i ∈ s, w i * f i) - κ * ∑ i ∈ s, w i := by
    field_simp [hw_sum.ne']
  linarith [hmul_le, hdiv_lhs]

/-- Strict positivity of the weighted survival fraction when the weighted mean strictly exceeds
$\kappa < M$ and values on $s$ are bounded above by $M$. -/
theorem weighted_markov_survival_pos {w f : ι → ℝ} {s : Finset ι} {κ M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    (hf : ∀ i ∈ s, f i ≤ M) (hκM : κ < M) (hmean : κ < weightedMean w f s) :
    0 < (∑ i ∈ s with κ ≤ f i, w i) / ∑ i ∈ s, w i :=
  (div_pos (sub_pos.2 hmean) (sub_pos.2 hκM)).trans_le
    (weighted_markov_survival_le hw hw_sum hf hκM)

/-- Weighted expectation identity for the nonnegative surprisal slack
$Y_i = s(\alpha_{\min}) - s(\alpha_i)$: its $w$-weighted mean equals
$s(\alpha_{\min}) - \log \mathrm{PPL}_w(\alpha)$. -/
theorem weighted_expectation_surprisal_gap [Fintype ι] {w α : ι → ℝ} (hw_sum : ∑ i, w i ≠ 0)
    (α_min : ℝ) :
    (∑ i, w i * (surprisal α_min - surprisal (α i))) / ∑ i, w i =
      surprisal α_min - Real.log (weightedPerplexity w α) := by
  rw [log_weightedPerplexity, weightedSurprisal_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div]
  rw [mul_div_cancel_left₀ _ hw_sum]

/-- Reversed-Markov perplexity-to-tail lower bound: applying `weighted_markov_le` to the
nonnegative surprisal slack $Y_i = s(\alpha_{\min}) - s(\alpha_i)$ at threshold
$y = s(\alpha_{\min}) - s(\theta) > 0$ yields
$1 - \bigl(s(\alpha_{\min}) - \log \mathrm{PPL}_w(\alpha)\bigr) /
\bigl(s(\alpha_{\min}) - s(\theta)\bigr) \le \beta_w(\alpha, \theta)$. -/
theorem one_sub_surprisal_gap_div_le_weightedSublevelFraction [Fintype ι] {w α : ι → ℝ}
    {α_min θ : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    1 - (surprisal α_min - Real.log (weightedPerplexity w α)) /
        (surprisal α_min - surprisal θ) ≤
      weightedSublevelFraction w α θ := by
  let Y : ι → ℝ := fun i ↦ surprisal α_min - surprisal (α i)
  let y : ℝ := surprisal α_min - surprisal θ
  have hθ_pos : 0 < θ := hmin.trans hθ.1
  have hy : 0 < y := sub_pos.2 ((surprisal_lt_surprisal_iff hθ_pos hmin).2 hθ.1)
  have hY_nn : ∀ i, w i ≠ 0 → 0 ≤ Y i := fun i hwi ↦
    sub_nonneg.2 (surprisal_mem_Icc hmin (hα i hwi)).2
  have hmarkov := weighted_markov_le hw hw_sum hY_nn hy
  have hcomp : 1 - weightedSublevelFraction w α θ ≤
      (∑ i, Set.indicator {i | y ≤ Y i} w i) / ∑ i, w i := by
    rw [weightedSublevelFraction_def, one_sub_div hw_sum.ne']
    refine div_le_div_of_nonneg_right ?_ hw_sum.le
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [Set.indicator, hwi]
    · by_cases hi : α i ≤ θ
      · have hnn : 0 ≤ Set.indicator {j | y ≤ Y j} w i :=
          Set.indicator_nonneg (fun j _ ↦ hw j) i
        simpa [Set.indicator, hi] using hnn
      · have hgt : θ < α i := not_le.1 hi
        have hαi_pos : 0 < α i := lt_of_lt_of_le hmin (hα i hwi).1
        have hlt : surprisal (α i) < surprisal θ :=
          (surprisal_lt_surprisal_iff hαi_pos hθ_pos).2 hgt
        have hyi : y ≤ Y i := by dsimp only [y, Y]; linarith
        simp [Set.indicator, hi, hyi]
  have hexp : (∑ i, w i * Y i) / ((∑ i, w i) * y) =
      (surprisal α_min - Real.log (weightedPerplexity w α)) / y := by
    rw [← div_div, weighted_expectation_surprisal_gap hw_sum.ne' α_min]
  linarith [hcomp.trans (hmarkov.trans_eq hexp)]

/-- **Perplexity-to-tail upper bound on log-perplexity**: for active scores in $[\alpha_{\min}, 1]$
and any threshold $\theta \in (\alpha_{\min}, 1)$,
$\log \mathrm{PPL}_w(\alpha) \le s(\theta) +
\beta_w(\alpha, \theta)\,(s(\alpha_{\min}) - s(\theta))$. -/
theorem log_weightedPerplexity_le_surprisal_add_mul [Fintype ι] {w α : ι → ℝ} {α_min θ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    Real.log (weightedPerplexity w α) ≤
      surprisal θ + weightedSublevelFraction w α θ * (surprisal α_min - surprisal θ) := by
  have hθ_pos : 0 < θ := hmin.trans hθ.1
  have hgap_pos : 0 < surprisal α_min - surprisal θ :=
    sub_pos.2 ((surprisal_lt_surprisal_iff hθ_pos hmin).2 hθ.1)
  have hrm := one_sub_surprisal_gap_div_le_weightedSublevelFraction hw hw_sum hmin hα hθ
  have hmul := mul_le_mul_of_nonneg_right hrm hgap_pos.le
  have hne : surprisal α_min - surprisal θ ≠ 0 := hgap_pos.ne'
  have hlhs : (1 - (surprisal α_min - Real.log (weightedPerplexity w α)) /
      (surprisal α_min - surprisal θ)) * (surprisal α_min - surprisal θ) =
      Real.log (weightedPerplexity w α) - surprisal θ := by
    field_simp
    ring
  linarith

/-- Convenience form of `InformationTheory.log_weightedPerplexity_le_surprisal_add_mul` when every
index lies in $[\alpha_{\min}, 1]$. -/
theorem log_weightedPerplexity_le_surprisal_add_mul_of_mem [Fintype ι] {w α : ι → ℝ}
    {α_min θ : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    Real.log (weightedPerplexity w α) ≤
      surprisal θ + weightedSublevelFraction w α θ * (surprisal α_min - surprisal θ) :=
  log_weightedPerplexity_le_surprisal_add_mul hw hw_sum hmin (fun i _ ↦ hα i) hθ

/-- **Main perplexity-to-tail lower bound**: for active scores in $[\alpha_{\min}, 1]$ and any
threshold $\theta \in (\alpha_{\min}, 1)$,
$(\log \mathrm{PPL}_w(\alpha) - s(\theta)) / (s(\alpha_{\min}) - s(\theta)) \le
\beta_w(\alpha, \theta)$. -/
theorem log_weightedPerplexity_sub_surprisal_div_le [Fintype ι] {w α : ι → ℝ} {α_min θ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    (Real.log (weightedPerplexity w α) - surprisal θ) / (surprisal α_min - surprisal θ) ≤
      weightedSublevelFraction w α θ := by
  have hθ_pos : 0 < θ := hmin.trans hθ.1
  have hgap_pos : 0 < surprisal α_min - surprisal θ :=
    sub_pos.2 ((surprisal_lt_surprisal_iff hθ_pos hmin).2 hθ.1)
  rw [div_le_iff₀ hgap_pos]
  linarith [log_weightedPerplexity_le_surprisal_add_mul hw hw_sum hmin hα hθ]

/-- Convenience form of `InformationTheory.log_weightedPerplexity_sub_surprisal_div_le` when every
index lies in $[\alpha_{\min}, 1]$. -/
theorem log_weightedPerplexity_sub_surprisal_div_le_of_mem [Fintype ι] {w α : ι → ℝ}
    {α_min θ : ℝ} (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    (Real.log (weightedPerplexity w α) - surprisal θ) / (surprisal α_min - surprisal θ) ≤
      weightedSublevelFraction w α θ :=
  log_weightedPerplexity_sub_surprisal_div_le hw hw_sum hmin (fun i _ ↦ hα i) hθ

/-- Whenever $s(\theta) < \log \mathrm{PPL}_w(\alpha)$ for $\theta \in (\alpha_{\min}, 1)$, the
perplexity-to-tail lower bound is strictly positive. -/
theorem log_weightedPerplexity_sub_surprisal_div_pos [Fintype ι] {w α : ι → ℝ} {α_min θ : ℝ}
    (hmin : 0 < α_min) (hθ : θ ∈ Set.Ioo α_min 1)
    (hgt : surprisal θ < Real.log (weightedPerplexity w α)) :
    0 < (Real.log (weightedPerplexity w α) - surprisal θ) / (surprisal α_min - surprisal θ) :=
  div_pos (sub_pos.2 hgt) (sub_pos.2 ((surprisal_lt_surprisal_iff (hmin.trans hθ.1) hmin).2 hθ.1))

/-- Strictly positive tail-mass corollary: whenever $s(\theta) < \log \mathrm{PPL}_w(\alpha)$ for
active scores in $[\alpha_{\min}, 1]$ and $\theta \in (\alpha_{\min}, 1)$, one has
$0 < \beta_w(\alpha, \theta)$. -/
theorem weightedSublevelFraction_pos_of_surprisal_lt [Fintype ι] {w α : ι → ℝ} {α_min θ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1)
    (hgt : surprisal θ < Real.log (weightedPerplexity w α)) :
    0 < weightedSublevelFraction w α θ :=
  (log_weightedPerplexity_sub_surprisal_div_pos hmin hθ hgt).trans_le
    (log_weightedPerplexity_sub_surprisal_div_le hw hw_sum hmin hα hθ)

/-- **Perplexity-to-invention-fraction bound on an arbitrary finite set $s$**: for
$0 < \alpha_{\min} < \theta$, scores $p_i \ge \alpha_{\min}$ on $s$, and nonnegative
weights $w_i \ge 0$ with $\sum_{i \in s} w_i > 0$,
$\bigl(\bar{s}_{w, s}(p) - s(\theta)\bigr) / \bigl(s(\alpha_{\min}) - s(\theta)\bigr) \le
\mathrm{weightedThresholdFrac}\; w\; p\; s\; \theta$,
expressed via `Real.log (Real.exp (weightedMean w (fun i ↦ surprisal (p i)) s))`. -/
theorem weightedPerplexity_sub_surprisal_div_le_weightedThresholdFrac {w p : ι → ℝ}
    {s : Finset ι} {α_min θ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    (hmin : 0 < α_min) (hαθ : α_min < θ)
    (hp : ∀ i ∈ s, α_min ≤ p i) :
    (Real.log (Real.exp (weightedMean w (fun i ↦ surprisal (p i)) s)) - surprisal θ) /
        (surprisal α_min - surprisal θ) ≤
      weightedThresholdFrac w p s θ := by
  have hθ_pos : 0 < θ := hmin.trans hαθ
  have hκM : surprisal θ < surprisal α_min := (surprisal_lt_surprisal_iff hθ_pos hmin).2 hαθ
  have hf : ∀ i ∈ s, surprisal (p i) ≤ surprisal α_min := fun i hi ↦
    (surprisal_le_surprisal_iff (lt_of_lt_of_le hmin (hp i hi)) hmin).2 (hp i hi)
  have hmarkov := weighted_markov_survival_le hw hw_sum hf hκM
  have hfilter : (∑ i ∈ s with surprisal θ ≤ surprisal (p i), w i) =
      ∑ i ∈ s with p i ≤ θ, w i := by
    refine Finset.sum_congr (Finset.filter_congr fun i hi ↦ ?_) fun _ _ ↦ rfl
    have hpi_pos : 0 < p i := lt_of_lt_of_le hmin (hp i hi)
    exact surprisal_le_surprisal_iff hθ_pos hpi_pos
  rw [Real.log_exp]
  simpa only [weightedThresholdFrac_def, hfilter] using hmarkov

/-- Strictly positive variant of
`InformationTheory.weightedPerplexity_sub_surprisal_div_le_weightedThresholdFrac` when
$s(\theta) < \log \exp(\bar{s}_{w, s}(p))$. -/
theorem weightedThresholdFrac_pos_of_surprisal_lt {w p : ι → ℝ} {s : Finset ι}
    {α_min θ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    (hmin : 0 < α_min) (hαθ : α_min < θ)
    (hp : ∀ i ∈ s, α_min ≤ p i)
    (hgt : surprisal θ < Real.log (Real.exp (weightedMean w (fun i ↦ surprisal (p i)) s))) :
    0 < weightedThresholdFrac w p s θ := by
  have hgap : 0 < surprisal α_min - surprisal θ :=
    sub_pos.2 ((surprisal_lt_surprisal_iff (hmin.trans hαθ) hmin).2 hαθ)
  exact (div_pos (sub_pos.2 hgt) hgap).trans_le
    (weightedPerplexity_sub_surprisal_div_le_weightedThresholdFrac hw hw_sum hmin hαθ hp)

/-- **Exact equality characterization** in the perplexity-to-tail lower bound: for active scores in
$[\alpha_{\min}, 1]$ and $\theta \in (\alpha_{\min}, 1)$, equality holds if and only if
$\alpha_i = \alpha_{\min}$ for every active index $i$. -/
theorem log_weightedPerplexity_sub_surprisal_div_eq_iff [Fintype ι] {w α : ι → ℝ} {α_min θ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hmin : 0 < α_min)
    (hα : ∀ i, w i ≠ 0 → α i ∈ Set.Icc α_min 1) (hθ : θ ∈ Set.Ioo α_min 1) :
    (Real.log (weightedPerplexity w α) - surprisal θ) / (surprisal α_min - surprisal θ) =
        weightedSublevelFraction w α θ ↔
      ∀ i, w i ≠ 0 → α i = α_min := by
  have hθ_pos : 0 < θ := hmin.trans hθ.1
  have hgap_pos : 0 < surprisal α_min - surprisal θ :=
    sub_pos.2 ((surprisal_lt_surprisal_iff hθ_pos hmin).2 hθ.1)
  let gap : ι → ℝ := fun i ↦
    w i * surprisal θ + Set.indicator {j | α j ≤ θ} w i * (surprisal α_min - surprisal θ) -
      w i * surprisal (α i)
  have hgap_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ gap i := fun i _ ↦ by
    dsimp only [gap]
    by_cases hwi : w i = 0
    · simp [Set.indicator, hwi]
    · by_cases hi : α i ≤ θ
      · have hle : surprisal (α i) ≤ surprisal α_min := (surprisal_mem_Icc hmin (hα i hwi)).2
        have hmul : w i * surprisal (α i) ≤ w i * surprisal α_min :=
          mul_le_mul_of_nonneg_left hle (hw i)
        simp only [Set.indicator_of_mem (show i ∈ {j | α j ≤ θ} from hi)]
        linarith
      · have hgt : θ < α i := not_le.1 hi
        have hαi_pos : 0 < α i := lt_of_lt_of_le hmin (hα i hwi).1
        have hlt : surprisal (α i) < surprisal θ :=
          (surprisal_lt_surprisal_iff hαi_pos hθ_pos).2 hgt
        have hmul : w i * surprisal (α i) ≤ w i * surprisal θ :=
          mul_le_mul_of_nonneg_left hlt.le (hw i)
        simp only [Set.indicator_of_notMem (show i ∉ {j | α j ≤ θ} from hi), zero_mul, add_zero]
        linarith
  have hsum_gap : ∑ i, gap i =
      (surprisal θ + weightedSublevelFraction w α θ * (surprisal α_min - surprisal θ) -
        Real.log (weightedPerplexity w α)) * ∑ i, w i := by
    dsimp only [gap]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      log_weightedPerplexity, weightedSurprisal_def, weightedSublevelFraction_def]
    have hne : ∑ i, w i ≠ 0 := hw_sum.ne'
    field_simp
  have hiff : (Real.log (weightedPerplexity w α) - surprisal θ) / (surprisal α_min - surprisal θ) =
      weightedSublevelFraction w α θ ↔ ∑ i, gap i = 0 := by
    rw [div_eq_iff hgap_pos.ne', hsum_gap, mul_eq_zero, or_iff_left hw_sum.ne', sub_eq_zero]
    constructor <;> intro h <;> linarith
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg hgap_nn]
  refine ⟨fun h i hwi ↦ ?_, fun h i _ ↦ ?_⟩
  · have hgi := h i (Finset.mem_univ i)
    dsimp only [gap] at hgi
    have hwi_pos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
    have hαi_pos : 0 < α i := lt_of_lt_of_le hmin (hα i hwi).1
    by_cases hi : α i ≤ θ
    · simp only [Set.indicator_of_mem (show i ∈ {j | α j ≤ θ} from hi)] at hgi
      have hmul0 : w i * (surprisal α_min - surprisal (α i)) = 0 := by linarith
      have hsub0 : surprisal α_min - surprisal (α i) = 0 := (mul_eq_zero.1 hmul0).resolve_left hwi
      exact (surprisal_eq_surprisal_iff hαi_pos hmin).1 (sub_eq_zero.1 hsub0).symm
    · simp only [Set.indicator_of_notMem (show i ∉ {j | α j ≤ θ} from hi), zero_mul, add_zero]
        at hgi
      have hlt : surprisal (α i) < surprisal θ :=
        (surprisal_lt_surprisal_iff hαi_pos hθ_pos).2 (not_le.1 hi)
      have hpos : 0 < w i * (surprisal θ - surprisal (α i)) := mul_pos hwi_pos (sub_pos.2 hlt)
      linarith
  · dsimp only [gap]
    by_cases hwi : w i = 0
    · simp [Set.indicator, hwi]
    · have hi : α i ≤ θ := by rw [h i hwi]; exact hθ.1.le
      simp only [Set.indicator_of_mem (show i ∈ {j | α j ≤ θ} from hi), h i hwi]
      ring

/-- **$\varepsilon$-sharpness on `Fin 2`**: for any $\alpha_{\min} > 0$,
$\theta \in (\alpha_{\min}, 1)$, target tail fraction $\beta_0 \in (0, 1)$, and $\varepsilon > 0$,
there exist strictly positive weights $w$ and scores $\alpha$ in $[\alpha_{\min}, 1]$ on `Fin 2`
with $\beta_w(\alpha, \theta) = \beta_0$ whose perplexity-to-tail lower bound lies strictly within
$\varepsilon$ of $\beta_0$. -/
theorem exists_fin_two_weightedSublevelFraction_sub_lt {α_min θ β₀ ε : ℝ}
    (hmin : 0 < α_min) (hθ : θ ∈ Set.Ioo α_min 1) (hβ : β₀ ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∃ w α : Fin 2 → ℝ,
      (∀ i, 0 < w i) ∧
      (∀ i, α i ∈ Set.Icc α_min 1) ∧
      weightedSublevelFraction w α θ = β₀ ∧
      β₀ - ε < (Real.log (weightedPerplexity w α) - surprisal θ) /
        (surprisal α_min - surprisal θ) := by
  have hθ_pos : 0 < θ := hmin.trans hθ.1
  have hgap_pos : 0 < surprisal α_min - surprisal θ :=
    sub_pos.2 ((surprisal_lt_surprisal_iff hθ_pos hmin).2 hθ.1)
  have h1β : 0 < 1 - β₀ := sub_pos.2 hβ.2
  let δ : ℝ := ε * (surprisal α_min - surprisal θ) / (1 - β₀)
  have hδ : 0 < δ := div_pos (mul_pos hε hgap_pos) h1β
  let c : ℝ := min ((θ + 1) / 2) (θ * Real.exp (δ / 2))
  have hc_gt : θ < c := by
    refine lt_min (by linarith [hθ.2]) ?_
    have hexp : 1 < Real.exp (δ / 2) := Real.one_lt_exp_iff.2 (half_pos hδ)
    nlinarith
  have hc_lt1 : c < 1 := (min_le_left _ _).trans_lt (by linarith [hθ.2])
  have hc_pos : 0 < c := hθ_pos.trans hc_gt
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then β₀ else 1 - β₀
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then α_min else c
  refine ⟨w, α, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [w] using hβ.1
    · simpa [w] using h1β
  · intro i
    fin_cases i
    · exact ⟨le_rfl, (hθ.1.trans hθ.2).le⟩
    · exact ⟨(hθ.1.trans hc_gt).le, hc_lt1.le⟩
  · rw [weightedSublevelFraction_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : α 0 ≤ θ := by simpa [α] using hθ.1.le
    have h1 : ¬ α 1 ≤ θ := by simpa [α] using not_le.2 hc_gt
    simp [w, Set.indicator, h0, h1]
  · have hsum_w : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]
    have hlog : Real.log (weightedPerplexity w α) =
        β₀ * surprisal α_min + (1 - β₀) * surprisal c := by
      rw [log_weightedPerplexity, weightedSurprisal_def, hsum_w, div_one, Fin.sum_univ_two]
      simp [w, α]
    have hc_le : c ≤ θ * Real.exp (δ / 2) := min_le_right _ _
    have hdiv_le : c / θ ≤ Real.exp (δ / 2) := (div_le_iff₀ hθ_pos).2 (by linarith)
    have hlog_div : Real.log (c / θ) ≤ δ / 2 := by
      have h := Real.log_le_log (div_pos hc_pos hθ_pos) hdiv_le
      rwa [Real.log_exp] at h
    have hdiff_surp : surprisal θ - surprisal c = Real.log (c / θ) := by
      rw [surprisal_def, surprisal_def, Real.log_div hc_pos.ne' hθ_pos.ne']
      ring
    have hstrict : (1 - β₀) * (surprisal θ - surprisal c) <
        ε * (surprisal α_min - surprisal θ) := by
      have h1 : surprisal θ - surprisal c < δ := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 h1β
      have h3 : (1 - β₀) * δ = ε * (surprisal α_min - surprisal θ) := by
        dsimp only [δ]
        field_simp
      linarith
    rw [lt_div_iff₀ hgap_pos, hlog]
    linarith

/-! ### 4. Nontrivial `Fin 2` witness -/

/-- Concrete nontrivial witness on `Fin 2` with strictly positive weights, distinct scores in
$[\alpha_{\min}, 1]$, $s(\theta) < \log \mathrm{PPL}_w(\alpha)$, and
$0 < \beta_w(\alpha, \theta) < 1$. -/
theorem exists_fin_two_weightedPerplexity_strict_tail_witness :
    ∃ (α_min θ : ℝ) (w α : Fin 2 → ℝ),
      0 < α_min ∧
      θ ∈ Set.Ioo α_min 1 ∧
      (∀ i, 0 < w i) ∧
      (∀ i, α i ∈ Set.Icc α_min 1) ∧
      α 0 ≠ α 1 ∧
      surprisal θ < Real.log (weightedPerplexity w α) ∧
      weightedSublevelFraction w α θ ∈ Set.Ioo 0 1 := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 / 16 : ℝ) else 1
  refine ⟨1 / 16, 1 / 2, w, α, by norm_num, by constructor <;> norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [w]
  · intro i
    fin_cases i <;> simp [α] <;> norm_num
  · simp [α]
  · have hsum_w : ∑ i : Fin 2, w i = 3 := by simp [Fin.sum_univ_two, w]; norm_num
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 : surprisal (1 / 2 : ℝ) = Real.log 2 := surprisal_one_div 2
    have hlog_ppl : Real.log (weightedPerplexity w α) = 4 * Real.log 2 / 3 := by
      rw [log_weightedPerplexity, weightedSurprisal_def, hsum_w, Fin.sum_univ_two]
      simp [w, α, hlog16]
    rw [hlog2, hlog_ppl]
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  · rw [weightedSublevelFraction_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : α 0 ≤ (1 / 2 : ℝ) := by simp [α]; norm_num
    have h1 : ¬ α 1 ≤ (1 / 2 : ℝ) := by simp [α]; norm_num
    simp only [w, Set.indicator, Set.mem_ofPred_eq, h0, h1, ↓reduceIte, Fin.isValue,
      one_ne_zero]
    constructor <;> norm_num

/-- Concrete nontrivial witness on `Fin 3` with strictly positive weights, three distinct scores in
$[\alpha_{\min}, 1]$, $s(\theta) < \log \mathrm{PPL}_w(\alpha)$, and
$0 < \beta_w(\alpha, \theta) < 1$. -/
theorem exists_fin_three_weightedPerplexity_strict_tail_witness :
    ∃ (α_min θ : ℝ) (w α : Fin 3 → ℝ),
      0 < α_min ∧
      θ ∈ Set.Ioo α_min 1 ∧
      (∀ i, 0 < w i) ∧
      (∀ i, α i ∈ Set.Icc α_min 1) ∧
      Function.Injective α ∧
      surprisal θ < Real.log (weightedPerplexity w α) ∧
      weightedSublevelFraction w α θ ∈ Set.Ioo 0 1 := by
  let w : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 1
  let α : Fin 3 → ℝ := fun i ↦ if i = 0 then (1 / 16 : ℝ) else if i = 1 then (1 / 4 : ℝ) else 1
  refine ⟨1 / 16, 1 / 2, w, α, by norm_num, by constructor <;> norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [w]
  · intro i
    fin_cases i <;> simp [α] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  · have hsum_w : ∑ i : Fin 3, w i = 4 := by simp [Fin.sum_univ_three, w]; norm_num
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog2 : surprisal (1 / 2 : ℝ) = Real.log 2 := surprisal_one_div 2
    have hlog_ppl : Real.log (weightedPerplexity w α) = 5 * Real.log 2 / 2 := by
      rw [log_weightedPerplexity, weightedSurprisal_def, hsum_w, Fin.sum_univ_three]
      dsimp only [w, α]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
      rw [surprisal_one_div, surprisal_one_div, surprisal_one, hlog16, hlog4]
      ring
    rw [hlog2, hlog_ppl]
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  · rw [weightedSublevelFraction_def, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : α 0 ≤ (1 / 2 : ℝ) := by simp [α]; norm_num
    have h1 : α 1 ≤ (1 / 2 : ℝ) := by simp [α]; norm_num
    have h2 : ¬ α 2 ≤ (1 / 2 : ℝ) := by simp [α]; norm_num
    simp only [w, Set.indicator, Set.mem_ofPred_eq, h0, h1, h2, ↓reduceIte, Fin.isValue,
      one_ne_zero, Fin.reduceEq]
    constructor <;> norm_num

end TailBounds

end InformationTheory
