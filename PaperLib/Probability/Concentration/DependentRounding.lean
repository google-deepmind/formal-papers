module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dependent Rounding and Negative-Correlation Chernoff Bounds

This module formalizes dependent rounding of fractional vectors on finite ground sets (Srinivasan,
2001; Gandhi, Khuller, Parthasarathy, and Srinivasan, 2006) together with Panconesi–Srinivasan
(1997) moment-generating function domination and multiplicative Chernoff tail inequalities under
negative cylinder correlation, entirely under standard Lean axioms.

Given a finite type `α` and a marginal vector `y : α → ℝ` taking values in `[0, 1]`, a probability
mass function `P : PMF (Finset α)` is a *dependent rounding* of `y` (`IsDependentRounding y P`) if
it satisfies:

1. **Marginal preservation**: `ℙ[a ∈ C] = y a` for every `a : α`.
2. **Cardinality (degree) preservation**: every `C ∈ P.support` satisfies
   `|C| = ⌊∑ a, y a⌋` or `|C| = ⌈∑ a, y a⌉`.
3. **Negative correlation on zeros**: `ℙ[Disjoint C W] ≤ ∏ a ∈ W, (1 - y a)` for every
   `W : Finset α`.
4. **Negative correlation on ones**: `ℙ[W ⊆ C] ≤ ∏ a ∈ W, y a` for every `W : Finset α`.

## Main declarations

- `ProbabilityTheory.finsetPMFProb`, `ProbabilityTheory.finsetPMFExpect`,
  `ProbabilityTheory.mixFinsetPMF`: real-valued event probability, expectation, averaging,
  Markov inequality, and convex mixtures for `PMF (Finset α)`.
- `ProbabilityTheory.IsDependentRounding`: predicate characterizing dependent rounding on
  `PMF (Finset α)`, with projections and support/expectation lemmas.
- `ProbabilityTheory.exists_dependentRounding`: constructive existence of a dependent rounding
  for every `y : α → [0, 1]` by pairwise pipage induction on the number of fractional coordinates.
- `ProbabilityTheory.finsetPMFExpect_exp_neg_le_of_negCorr_zero`,
  `ProbabilityTheory.finsetPMFExpect_exp_le_of_negCorr_one`,
  `ProbabilityTheory.IsDependentRounding.mgf_le`,
  `ProbabilityTheory.IsDependentRounding.mgf_le_exp`,
  `ProbabilityTheory.IsDependentRounding.mgf_pos_le`,
  `ProbabilityTheory.IsDependentRounding.mgf_pos_le_exp`: Panconesi–Srinivasan exponential
  moment-generating function domination from negative correlation.
- `ProbabilityTheory.IsDependentRounding.prob_card_inter_le_chernoff`,
  `ProbabilityTheory.IsDependentRounding.prob_card_inter_le_exp_neg_sq`,
  `ProbabilityTheory.IsDependentRounding.prob_card_inter_ge_chernoff`: multiplicative lower-tail
  and upper-tail Chernoff inequalities for intersection cardinalities `|C ∩ S|`.
- `ProbabilityTheory.exists_nontrivial_dependentRounding_witness`: concrete witness on `Fin 2`
  demonstrating exact cardinality preservation and strict negative correlation.

## References

- A. Panconesi and A. Srinivasan, *Randomized distributed edge coloring via an extension of the
  Chernoff–Hoeffding bounds*, SIAM J. Comput. 26 (1997), 350–368.
- A. Srinivasan, *Distributions on level-sets with applications to approximation algorithms*,
  Proc. 42nd IEEE FOCS (2001), 588–597.
- R. Gandhi, S. Khuller, S. Parthasarathy, and A. Srinivasan, *Dependent rounding and its
  applications to approximation algorithms*, J. ACM 53 (2006), 324–360.
* Thanh Nguyen, Haoyu Song, Young-San Lin, *A few good choices*, arXiv:2506.22133 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace ProbabilityTheory

section FinsetPMF

variable {α : Type*} [Fintype α]

/-- Real-valued probability of an event `E : Set (Finset α)` under `P : PMF (Finset α)`. -/
noncomputable def finsetPMFProb (P : PMF (Finset α)) (E : Set (Finset α)) : ℝ :=
  ∑ C : Finset α, E.indicator (fun C ↦ (P C).toReal) C

/-- Real-valued expectation of `f : Finset α → ℝ` under `P : PMF (Finset α)`. -/
noncomputable def finsetPMFExpect (P : PMF (Finset α)) (f : Finset α → ℝ) : ℝ :=
  ∑ C : Finset α, (P C).toReal * f C

/-- Unfolding lemma for `finsetPMFProb`. -/
theorem finsetPMFProb_def (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E = ∑ C : Finset α, E.indicator (fun C ↦ (P C).toReal) C :=
  rfl

/-- Unfolding lemma for `finsetPMFExpect`. -/
theorem finsetPMFExpect_def (P : PMF (Finset α)) (f : Finset α → ℝ) :
    finsetPMFExpect P f = ∑ C : Finset α, (P C).toReal * f C :=
  rfl

/-- The `ℝ≥0∞` masses of a `PMF (Finset α)` sum to `1`. -/
private lemma finsetPMF_sum_eq_one (P : PMF (Finset α)) : ∑ C : Finset α, P C = 1 :=
  (hasSum_fintype fun C ↦ P C).unique P.hasSum_coe_one

/-- The real probabilities of a `PMF (Finset α)` sum to `1`. -/
theorem finsetPMF_sum_toReal (P : PMF (Finset α)) :
    ∑ C : Finset α, (P C).toReal = 1 := by
  have h := congr_arg ENNReal.toReal (finsetPMF_sum_eq_one P)
  rw [ENNReal.toReal_sum (fun C _ ↦ P.apply_ne_top C), ENNReal.toReal_one] at h
  exact h

/-- `finsetPMFProb` equals the expectation of the event indicator. -/
theorem finsetPMFProb_eq_expect_indicator (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E = finsetPMFExpect P (E.indicator 1) :=
  Finset.sum_congr rfl fun C _ ↦ by by_cases hC : C ∈ E <;> simp [hC]

/-- For decidable membership, `finsetPMFProb` equals the filtered sum of point masses. -/
theorem finsetPMFProb_eq_sum_filter (P : PMF (Finset α)) (E : Set (Finset α))
    [DecidablePred (· ∈ E)] :
    finsetPMFProb P E = ∑ C ∈ Finset.univ.filter (· ∈ E), (P C).toReal := by
  rw [finsetPMFProb_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun C _ ↦ by by_cases hC : C ∈ E <;> simp [hC]

/-- Event probabilities are nonnegative. -/
theorem finsetPMFProb_nonneg (P : PMF (Finset α)) (E : Set (Finset α)) :
    0 ≤ finsetPMFProb P E :=
  Finset.sum_nonneg fun C _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) C

/-- Event probabilities are monotone in the event. -/
theorem finsetPMFProb_mono (P : PMF (Finset α)) {E F : Set (Finset α)} (hEF : E ⊆ F) :
    finsetPMFProb P E ≤ finsetPMFProb P F := by
  refine Finset.sum_le_sum fun C _ ↦ ?_
  by_cases hE : C ∈ E
  · simp [hE, hEF hE]
  · simp only [Set.indicator_of_notMem hE]
    exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) C

/-- The probability of the empty event is `0`. -/
@[simp]
theorem finsetPMFProb_empty (P : PMF (Finset α)) : finsetPMFProb P ∅ = 0 := by
  simp [finsetPMFProb]

/-- The probability of the full event is `1`. -/
@[simp]
theorem finsetPMFProb_univ (P : PMF (Finset α)) : finsetPMFProb P Set.univ = 1 := by
  simpa [finsetPMFProb] using finsetPMF_sum_toReal P

/-- Event probabilities are at most `1`. -/
theorem finsetPMFProb_le_one (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E ≤ 1 := by
  simpa using finsetPMFProb_mono P (Set.subset_univ E)

/-- The probabilities of an event and its complement sum to `1`. -/
theorem finsetPMFProb_add_compl (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E + finsetPMFProb P Eᶜ = 1 := by
  rw [finsetPMFProb_def, finsetPMFProb_def, ← Finset.sum_add_distrib]
  have h : ∀ C : Finset α, E.indicator (fun D ↦ (P D).toReal) C +
      Eᶜ.indicator (fun D ↦ (P D).toReal) C = (P C).toReal :=
    fun C ↦ by by_cases hC : C ∈ E <;> simp [hC]
  simp_rw [h]
  exact finsetPMF_sum_toReal P

/-- An event has probability `0` if and only if it is disjoint from the support of `P`. -/
theorem finsetPMFProb_eq_zero_iff (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E = 0 ↔ Disjoint P.support E := by
  rw [finsetPMFProb_def,
    Finset.sum_eq_zero_iff_of_nonneg fun C _ ↦
      Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) C, Set.disjoint_left]
  refine ⟨fun h C hC hCE ↦ ?_, fun h C _ ↦ ?_⟩
  · have h0 := h C (Finset.mem_univ C)
    rw [Set.indicator_of_mem hCE, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.elim hC (P.apply_ne_top C)
  · by_cases hCE : C ∈ E
    · rw [Set.indicator_of_mem hCE, (P.apply_eq_zero_iff C).mpr (fun hC ↦ h hC hCE),
        ENNReal.toReal_zero]
    · exact Set.indicator_of_notMem hCE _

/-- An event has probability `1` if and only if it contains the support of `P`. -/
theorem finsetPMFProb_eq_one_iff (P : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb P E = 1 ↔ P.support ⊆ E := by
  have hcompl := finsetPMFProb_add_compl P E
  constructor
  · intro h
    exact Set.disjoint_compl_right_iff_subset.mp
      ((finsetPMFProb_eq_zero_iff P Eᶜ).mp (by linarith))
  · intro h
    have h0 := (finsetPMFProb_eq_zero_iff P Eᶜ).mpr (Set.disjoint_compl_right_iff_subset.mpr h)
    linarith

/-- Event probability under a point mass `PMF.pure C`. -/
@[simp]
theorem finsetPMFProb_pure (C : Finset α) (E : Set (Finset α)) :
    finsetPMFProb (PMF.pure C) E = E.indicator 1 C := by
  rw [finsetPMFProb_def, Finset.sum_eq_single C]
  · by_cases hC : C ∈ E <;> simp [hC]
  · intro D _ hDC; by_cases hD : D ∈ E <;> simp [hD, hDC]
  · intro h; exact (h (Finset.mem_univ C)).elim

/-- Expectation of a constant function is that constant. -/
@[simp]
theorem finsetPMFExpect_const (P : PMF (Finset α)) (c : ℝ) :
    finsetPMFExpect P (fun _ ↦ c) = c := by
  rw [finsetPMFExpect_def, ← Finset.sum_mul, finsetPMF_sum_toReal, one_mul]

/-- Expectation under a point mass `PMF.pure C`. -/
@[simp]
theorem finsetPMFExpect_pure (C : Finset α) (f : Finset α → ℝ) :
    finsetPMFExpect (PMF.pure C) f = f C := by
  rw [finsetPMFExpect_def, Finset.sum_eq_single C]
  · simp
  · intro D _ hDC; simp [hDC]
  · intro h; exact (h (Finset.mem_univ C)).elim

/-- Expectation is additive. -/
theorem finsetPMFExpect_add (P : PMF (Finset α)) (f g : Finset α → ℝ) :
    finsetPMFExpect P (fun C ↦ f C + g C) = finsetPMFExpect P f + finsetPMFExpect P g := by
  simp_rw [finsetPMFExpect_def, mul_add, Finset.sum_add_distrib]

/-- Expectation commutes with scalar multiplication. -/
theorem finsetPMFExpect_const_mul (P : PMF (Finset α)) (c : ℝ) (f : Finset α → ℝ) :
    finsetPMFExpect P (fun C ↦ c * f C) = c * finsetPMFExpect P f := by
  rw [finsetPMFExpect_def, finsetPMFExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Expectation commutes with finite sums. -/
theorem finsetPMFExpect_sum {ι : Type*} (P : PMF (Finset α)) (s : Finset ι)
    (f : ι → Finset α → ℝ) :
    finsetPMFExpect P (fun C ↦ ∑ i ∈ s, f i C) = ∑ i ∈ s, finsetPMFExpect P (f i) := by
  simp_rw [finsetPMFExpect_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation is monotone for functions ordered on `P.support`. -/
theorem finsetPMFExpect_mono (P : PMF (Finset α)) {f g : Finset α → ℝ}
    (h : ∀ C ∈ P.support, f C ≤ g C) :
    finsetPMFExpect P f ≤ finsetPMFExpect P g := by
  refine Finset.sum_le_sum fun C _ ↦ ?_
  by_cases hC : C ∈ P.support
  · exact mul_le_mul_of_nonneg_left (h C hC) ENNReal.toReal_nonneg
  · rw [(P.apply_eq_zero_iff C).mpr hC, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Expectation depends only on values on `P.support`. -/
theorem finsetPMFExpect_congr (P : PMF (Finset α)) {f g : Finset α → ℝ}
    (h : ∀ C ∈ P.support, f C = g C) :
    finsetPMFExpect P f = finsetPMFExpect P g :=
  le_antisymm (finsetPMFExpect_mono P fun C hC ↦ (h C hC).le)
    (finsetPMFExpect_mono P fun C hC ↦ (h C hC).ge)

/-- Averaging principle: some point in `P.support` attains at most the expectation. -/
theorem exists_support_le_finsetPMFExpect (P : PMF (Finset α)) (f : Finset α → ℝ) :
    ∃ C ∈ P.support, f C ≤ finsetPMFExpect P f := by
  by_contra h
  push Not at h
  obtain ⟨C₀, hC₀⟩ := P.support_nonempty
  have hlt : finsetPMFExpect P (fun _ ↦ finsetPMFExpect P f) < finsetPMFExpect P f := by
    refine Finset.sum_lt_sum (fun C _ ↦ ?_) ⟨C₀, Finset.mem_univ C₀, ?_⟩
    · by_cases hC : C ∈ P.support
      · exact mul_le_mul_of_nonneg_left (h C hC).le ENNReal.toReal_nonneg
      · rw [(P.apply_eq_zero_iff C).mpr hC, ENNReal.toReal_zero, zero_mul, zero_mul]
    · exact mul_lt_mul_of_pos_left (h C₀ hC₀)
        (ENNReal.toReal_pos ((P.mem_support_iff C₀).mp hC₀) (P.apply_ne_top C₀))
  rw [finsetPMFExpect_const] at hlt
  exact lt_irrefl _ hlt

/-- Averaging principle: some point in `P.support` attains at least the expectation. -/
theorem exists_support_ge_finsetPMFExpect (P : PMF (Finset α)) (f : Finset α → ℝ) :
    ∃ C ∈ P.support, finsetPMFExpect P f ≤ f C := by
  obtain ⟨C, hC, hle⟩ := exists_support_le_finsetPMFExpect P (fun D ↦ -f D)
  have hneg : finsetPMFExpect P (fun D ↦ -f D) = -finsetPMFExpect P f := by
    simpa [neg_one_mul] using finsetPMFExpect_const_mul P (-1) f
  exact ⟨C, hC, by linarith⟩

/-- Markov's inequality for a nonnegative function on `P.support`. -/
theorem finsetPMFProb_ge_le_div (P : PMF (Finset α)) {f : Finset α → ℝ}
    (hf : ∀ C ∈ P.support, 0 ≤ f C) {a : ℝ} (ha : 0 < a) :
    finsetPMFProb P {C | a ≤ f C} ≤ finsetPMFExpect P f / a := by
  rw [le_div_iff₀ ha]
  have hmul : finsetPMFProb P {C | a ≤ f C} * a =
      finsetPMFExpect P (fun C ↦ ({D | a ≤ f D} : Set (Finset α)).indicator (fun _ ↦ a) C) := by
    rw [finsetPMFProb_def, finsetPMFExpect_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun C _ ↦ by by_cases hC : a ≤ f C <;> simp [hC]
  rw [hmul]
  refine finsetPMFExpect_mono P fun C hC ↦ ?_
  by_cases hle : a ≤ f C
  · simp [hle]
  · simpa [hle] using hf C hC

/-- Convex combination `p • P₁ + (1 - p) • P₂` of two probability mass functions on `Finset α`. -/
noncomputable def mixFinsetPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) : PMF (Finset α) :=
  PMF.ofFintype (fun C ↦ ENNReal.ofReal p * P₁ C + ENNReal.ofReal (1 - p) * P₂ C) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      finsetPMF_sum_eq_one P₁, finsetPMF_sum_eq_one P₂, mul_one, mul_one,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp)

/-- Pointwise evaluation of a convex mixture `mixFinsetPMF`. -/
@[simp]
theorem mixFinsetPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) (C : Finset α) :
    mixFinsetPMF p hp0 hp1 P₁ P₂ C =
      ENNReal.ofReal p * P₁ C + ENNReal.ofReal (1 - p) * P₂ C :=
  rfl

/-- Real-valued point mass of a convex mixture `mixFinsetPMF`. -/
theorem mixFinsetPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) (C : Finset α) :
    (mixFinsetPMF p hp0 hp1 P₁ P₂ C).toReal =
      p * (P₁ C).toReal + (1 - p) * (P₂ C).toReal := by
  have h1 : ENNReal.ofReal p * P₁ C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P₁.apply_ne_top C)
  have h2 : ENNReal.ofReal (1 - p) * P₂ C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P₂.apply_ne_top C)
  rw [mixFinsetPMF_apply, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- The support of a convex mixture is contained in the union of the component supports. -/
theorem support_mixFinsetPMF_subset (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) :
    (mixFinsetPMF p hp0 hp1 P₁ P₂).support ⊆ P₁.support ∪ P₂.support := by
  intro C hC
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 := (P₁.apply_eq_zero_iff C).mpr hnot.1
  have h2 := (P₂.apply_eq_zero_iff C).mpr hnot.2
  exact hC (by simp [h1, h2])

/-- Event probability under a convex mixture is the convex combination of component
probabilities. -/
@[simp]
theorem finsetPMFProb_mixFinsetPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) (E : Set (Finset α)) :
    finsetPMFProb (mixFinsetPMF p hp0 hp1 P₁ P₂) E =
      p * finsetPMFProb P₁ E + (1 - p) * finsetPMFProb P₂ E := by
  simp_rw [finsetPMFProb_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : C ∈ E
  · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, Set.indicator_of_mem hC,
      mixFinsetPMF_toReal]
  · simp [hC]

/-- Expectation under a convex mixture is the convex combination of component expectations. -/
@[simp]
theorem finsetPMFExpect_mixFinsetPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ P₂ : PMF (Finset α)) (f : Finset α → ℝ) :
    finsetPMFExpect (mixFinsetPMF p hp0 hp1 P₁ P₂) f =
      p * finsetPMFExpect P₁ f + (1 - p) * finsetPMFExpect P₂ f := by
  simp_rw [finsetPMFExpect_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [mixFinsetPMF_toReal]
  ring

end FinsetPMF

section DependentRounding

variable {α : Type*} [Fintype α]

/-- A probability mass function `P : PMF (Finset α)` is a *dependent rounding* of a marginal
vector `y : α → ℝ` if it preserves all single-element marginals, concentrates cardinality on
`{⌊∑ a, y a⌋, ⌈∑ a, y a⌉}`, and satisfies negative cylinder correlation on both zeros and ones. -/
def IsDependentRounding (y : α → ℝ) (P : PMF (Finset α)) : Prop :=
  (∀ a : α, finsetPMFProb P {C | a ∈ C} = y a) ∧
  (∀ C ∈ P.support,
    C.card = Nat.floor (∑ a : α, y a) ∨ C.card = Nat.ceil (∑ a : α, y a)) ∧
  (∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a)) ∧
  (∀ W : Finset α, finsetPMFProb P {C | W ⊆ C} ≤ ∏ a ∈ W, y a)

/-- Characterization of `IsDependentRounding` as the four defining axioms. -/
theorem isDependentRounding_iff {y : α → ℝ} {P : PMF (Finset α)} :
    IsDependentRounding y P ↔
      (∀ a : α, finsetPMFProb P {C | a ∈ C} = y a) ∧
      (∀ C ∈ P.support,
        C.card = Nat.floor (∑ a : α, y a) ∨ C.card = Nat.ceil (∑ a : α, y a)) ∧
      (∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a)) ∧
      (∀ W : Finset α, finsetPMFProb P {C | W ⊆ C} ≤ ∏ a ∈ W, y a) :=
  Iff.rfl

/-- Marginal preservation projection of `IsDependentRounding`. -/
theorem IsDependentRounding.marginal {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (a : α) : finsetPMFProb P {C | a ∈ C} = y a := h.1 a

/-- Cardinality preservation projection of `IsDependentRounding`. -/
theorem IsDependentRounding.card_mem_floor_ceil {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) {C : Finset α} (hC : C ∈ P.support) :
    C.card = Nat.floor (∑ a : α, y a) ∨ C.card = Nat.ceil (∑ a : α, y a) := h.2.1 C hC

/-- Negative correlation on zeros projection of `IsDependentRounding`. -/
theorem IsDependentRounding.negCorr_zero {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (W : Finset α) :
    finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a) := h.2.2.1 W

/-- Negative correlation on ones projection of `IsDependentRounding`. -/
theorem IsDependentRounding.negCorr_one {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (W : Finset α) :
    finsetPMFProb P {C | W ⊆ C} ≤ ∏ a ∈ W, y a := h.2.2.2 W

/-- Any vector admitting a dependent rounding takes values in `[0, 1]`. -/
theorem IsDependentRounding.mem_Icc {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (a : α) : y a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← h.marginal a]
  exact ⟨finsetPMFProb_nonneg P _, finsetPMFProb_le_one P _⟩

/-- Coordinates with marginal `1` belong to every subset in `P.support`. -/
theorem IsDependentRounding.mem_support_of_eq_one {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) {a : α} (ha : y a = 1) {C : Finset α} (hC : C ∈ P.support) :
    a ∈ C :=
  (finsetPMFProb_eq_one_iff P {D | a ∈ D}).mp ((h.marginal a).trans ha) hC

/-- Coordinates with marginal `0` are excluded from every subset in `P.support`. -/
theorem IsDependentRounding.notMem_support_of_eq_zero {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) {a : α} (ha : y a = 0) {C : Finset α} (hC : C ∈ P.support) :
    a ∉ C :=
  Set.disjoint_left.mp ((finsetPMFProb_eq_zero_iff P {D | a ∈ D}).mp ((h.marginal a).trans ha)) hC

/-- When the total marginal weight is a natural number `k`, every subset in `P.support` has
exact cardinality `k`. -/
theorem IsDependentRounding.card_eq_of_sum_eq_nat {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) {k : ℕ} (hk : ∑ a : α, y a = (k : ℝ))
    {C : Finset α} (hC : C ∈ P.support) : C.card = k := by
  rcases h.card_mem_floor_ceil hC with hfl | hce
  · simpa [hk] using hfl
  · simpa [hk] using hce

/-- Expected intersection size with any fixed subset `S` equals `∑ a ∈ S, y a`. -/
theorem IsDependentRounding.expect_card_inter [DecidableEq α] {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) :
    finsetPMFExpect P (fun C ↦ ((C ∩ S).card : ℝ)) = ∑ a ∈ S, y a := by
  have hcard : ∀ C : Finset α,
      ((C ∩ S).card : ℝ) = ∑ a ∈ S, ({D : Finset α | a ∈ D}).indicator (1 : Finset α → ℝ) C := by
    intro C
    have h1 : (C ∩ S).card = ∑ a ∈ S, if a ∈ C then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_boole, Nat.cast_id]
    rw [h1, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ C <;> simp [ha]
  simp_rw [hcard]
  rw [finsetPMFExpect_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← finsetPMFProb_eq_expect_indicator, h.marginal a]

/-- Expected cardinality of a dependent rounding equals `∑ a, y a`. -/
theorem IsDependentRounding.expect_card {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) :
    finsetPMFExpect P (fun C ↦ (C.card : ℝ)) = ∑ a : α, y a := by
  classical
  simpa using h.expect_card_inter Finset.univ

omit [Fintype α] in
/-- Pairwise pipage product inequality: shifting two coordinates in opposite directions with
balanced convex weight `p * δ₁ = (1 - p) * δ₂` decreases the convex combination of every subset
product. -/
private lemma mix_prod_pair_le [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {i j : α} (hij : i ≠ j) {p δ₁ δ₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbal : p * δ₁ = (1 - p) * δ₂) (W : Finset α) :
    p * (∏ a ∈ W, if a = i then f i + δ₁ else if a = j then f j - δ₁ else f a) +
      (1 - p) * (∏ a ∈ W, if a = i then f i - δ₂ else if a = j then f j + δ₂ else f a) ≤
        ∏ a ∈ W, f a := by
  set f₁ : α → ℝ := fun a ↦ if a = i then f i + δ₁ else if a = j then f j - δ₁ else f a
  set f₂ : α → ℝ := fun a ↦ if a = i then f i - δ₂ else if a = j then f j + δ₂ else f a
  have h1i : f₁ i = f i + δ₁ := by simp [f₁]
  have h1j : f₁ j = f j - δ₁ := by simp [f₁, hij.symm]
  have h2i : f₂ i = f i - δ₂ := by simp [f₂]
  have h2j : f₂ j = f j + δ₂ := by simp [f₂, hij.symm]
  have h1o : ∀ a, a ≠ i → a ≠ j → f₁ a = f a := fun a hai haj ↦ by simp [f₁, hai, haj]
  have h2o : ∀ a, a ≠ i → a ≠ j → f₂ a = f a := fun a hai haj ↦ by simp [f₂, hai, haj]
  by_cases hi : i ∈ W
  · by_cases hj : j ∈ W
    · set R := (W.erase i).erase j
      have hj' : j ∈ W.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hR1 : ∏ a ∈ R, f₁ a = ∏ a ∈ R, f a := Finset.prod_congr rfl fun a ha ↦
        h1o a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
      have hR2 : ∏ a ∈ R, f₂ a = ∏ a ∈ R, f a := Finset.prod_congr rfl fun a ha ↦
        h2o a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
      rw [← Finset.mul_prod_erase W f₁ hi, ← Finset.mul_prod_erase (W.erase i) f₁ hj',
        ← Finset.mul_prod_erase W f₂ hi, ← Finset.mul_prod_erase (W.erase i) f₂ hj',
        ← Finset.mul_prod_erase W f hi, ← Finset.mul_prod_erase (W.erase i) f hj',
        h1i, h1j, h2i, h2j, hR1, hR2]
      have hquad : p * ((f i + δ₁) * (f j - δ₁)) + (1 - p) * ((f i - δ₂) * (f j + δ₂)) ≤
          f i * f j := by
        have hid : p * ((f i + δ₁) * (f j - δ₁)) + (1 - p) * ((f i - δ₂) * (f j + δ₂)) =
            f i * f j - (p * δ₁ ^ 2 + (1 - p) * δ₂ ^ 2) := by
          linear_combination (f j - f i) * hbal
        rw [hid]
        nlinarith [sq_nonneg δ₁, sq_nonneg δ₂]
      calc
        p * ((f i + δ₁) * ((f j - δ₁) * ∏ a ∈ R, f a)) +
            (1 - p) * ((f i - δ₂) * ((f j + δ₂) * ∏ a ∈ R, f a))
            = (p * ((f i + δ₁) * (f j - δ₁)) + (1 - p) * ((f i - δ₂) * (f j + δ₂))) *
                ∏ a ∈ R, f a := by ring
        _ ≤ (f i * f j) * ∏ a ∈ R, f a :=
              mul_le_mul_of_nonneg_right hquad (Finset.prod_nonneg fun a _ ↦ hf a)
        _ = f i * (f j * ∏ a ∈ R, f a) := by ring
    · have hR1 : ∏ a ∈ W.erase i, f₁ a = ∏ a ∈ W.erase i, f a := Finset.prod_congr rfl fun a ha ↦
        h1o a (Finset.ne_of_mem_erase ha) (fun h ↦ hj (h ▸ Finset.mem_of_mem_erase ha))
      have hR2 : ∏ a ∈ W.erase i, f₂ a = ∏ a ∈ W.erase i, f a := Finset.prod_congr rfl fun a ha ↦
        h2o a (Finset.ne_of_mem_erase ha) (fun h ↦ hj (h ▸ Finset.mem_of_mem_erase ha))
      rw [← Finset.mul_prod_erase W f₁ hi, ← Finset.mul_prod_erase W f₂ hi,
        ← Finset.mul_prod_erase W f hi, h1i, h2i, hR1, hR2]
      exact le_of_eq (by linear_combination (∏ a ∈ W.erase i, f a) * hbal)
  · by_cases hj : j ∈ W
    · have hR1 : ∏ a ∈ W.erase j, f₁ a = ∏ a ∈ W.erase j, f a := Finset.prod_congr rfl fun a ha ↦
        h1o a (fun h ↦ hi (h ▸ Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
      have hR2 : ∏ a ∈ W.erase j, f₂ a = ∏ a ∈ W.erase j, f a := Finset.prod_congr rfl fun a ha ↦
        h2o a (fun h ↦ hi (h ▸ Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)
      rw [← Finset.mul_prod_erase W f₁ hj, ← Finset.mul_prod_erase W f₂ hj,
        ← Finset.mul_prod_erase W f hj, h1j, h2j, hR1, hR2]
      exact le_of_eq (by linear_combination -(∏ a ∈ W.erase j, f a) * hbal)
    · have hR1 : ∏ a ∈ W, f₁ a = ∏ a ∈ W, f a :=
        Finset.prod_congr rfl fun a ha ↦ h1o a (fun h ↦ hi (h ▸ ha)) (fun h ↦ hj (h ▸ ha))
      have hR2 : ∏ a ∈ W, f₂ a = ∏ a ∈ W, f a :=
        Finset.prod_congr rfl fun a ha ↦ h2o a (fun h ↦ hi (h ▸ ha)) (fun h ↦ hj (h ▸ ha))
      rw [hR1, hR2]
      linarith

/-- Existence of dependent rounding (Srinivasan, 2001; Gandhi–Khuller–Parthasarathy–Srinivasan,
2006): every vector `y : α → ℝ` with coordinates in `[0, 1]` admits a dependent rounding
`P : PMF (Finset α)`. -/
theorem exists_dependentRounding {y : α → ℝ} (hy : ∀ a, y a ∈ Set.Icc (0 : ℝ) 1) :
    ∃ P : PMF (Finset α), IsDependentRounding y P := by
  classical
  let frac : (α → ℝ) → Finset α := fun z ↦ Finset.univ.filter fun a ↦ 0 < z a ∧ z a < 1
  suffices ∀ n : ℕ, ∀ z : α → ℝ, (∀ a, z a ∈ Set.Icc (0 : ℝ) 1) → (frac z).card = n →
      ∃ P : PMF (Finset α), IsDependentRounding z P from
    this (frac y).card y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hcard
    by_cases hn0 : n = 0
    · have hfrac_empty : frac z = ∅ := Finset.card_eq_zero.mp (hcard.trans hn0)
      let S : Finset α := Finset.univ.filter fun a ↦ z a = 1
      have hmemS : ∀ a, a ∈ S ↔ z a = 1 := fun a ↦ by simp [S]
      have hnotS : ∀ a, a ∉ S ↔ z a = 0 := fun a ↦ by
        rw [hmemS]
        have hnot : ¬ (0 < z a ∧ z a < 1) := fun hlt ↦
          Finset.notMem_empty a (hfrac_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
        rcases (hz a).1.eq_or_lt with h0 | hp
        · simp [← h0]
        · rcases (hz a).2.eq_or_lt with h1 | hlt1
          · simp [h1]
          · exact (hnot ⟨hp, hlt1⟩).elim
      have hsum : ∑ a : α, z a = (S.card : ℝ) := by
        have h1 : ∀ a : α, z a = if a ∈ S then 1 else 0 := fun a ↦ by
          by_cases ha : a ∈ S
          · simp [ha, (hmemS a).mp ha]
          · simp [ha, (hnotS a).mp ha]
        simp [h1]
      refine ⟨PMF.pure S, fun a ↦ ?_, fun C hC ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
      · rw [finsetPMFProb_pure]; by_cases ha : a ∈ S <;> simp [ha, (hmemS a).mp, (hnotS a).mp]
      · left; simp [(PMF.mem_support_pure_iff S C).mp hC, hsum]
      · rw [finsetPMFProb_pure]
        by_cases hdisj : Disjoint S W
        · have hprod : ∏ a ∈ W, (1 - z a) = 1 := Finset.prod_eq_one fun a ha ↦ by
            simp [(hnotS a).mp (Finset.disjoint_right.mp hdisj ha)]
          simp [hdisj, hprod]
        · simp only [Set.indicator_of_notMem (show S ∉ {C | Disjoint C W} from hdisj)]
          exact Finset.prod_nonneg fun a _ ↦ sub_nonneg.mpr (hz a).2
      · rw [finsetPMFProb_pure]
        by_cases hsub : W ⊆ S
        · have hprod : ∏ a ∈ W, z a = 1 := Finset.prod_eq_one fun a ha ↦ (hmemS a).mp (hsub ha)
          simp [hsub, hprod]
        · simp only [Set.indicator_of_notMem (show S ∉ {C | W ⊆ C} from hsub)]
          exact Finset.prod_nonneg fun a _ ↦ (hz a).1
    · by_cases hn1 : n = 1
      · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
        have hi_mem : i ∈ frac z := by rw [hi_eq]; exact Finset.mem_singleton_self i
        have hi_frac : 0 < z i ∧ z i < 1 := (Finset.mem_filter.mp hi_mem).2
        let S : Finset α := Finset.univ.filter fun a ↦ z a = 1
        have hiS : i ∉ S := by simp [S, ne_of_lt hi_frac.2]
        have hmemS : ∀ a, a ∈ S ↔ z a = 1 := fun a ↦ by simp [S]
        have hnotS_ne : ∀ a, a ≠ i → a ∉ S → z a = 0 := fun a hai haS ↦ by
          have hnot : ¬ (0 < z a ∧ z a < 1) := fun hlt ↦
            hai (Finset.mem_singleton.mp
              (hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩))
          rcases (hz a).1.eq_or_lt with h0 | hp
          · exact h0.symm
          · rcases (hz a).2.eq_or_lt with h1 | hlt1
            · exact (haS ((hmemS a).mpr h1)).elim
            · exact (hnot ⟨hp, hlt1⟩).elim
        have hsum : ∑ a : α, z a = (S.card : ℝ) + z i := by
          have h1 : ∀ a : α,
              z a = (if a ∈ S then (1 : ℝ) else 0) + (if a = i then z i else 0) := fun a ↦ by
            by_cases hai : a = i
            · subst hai; simp [hiS]
            · by_cases haS : a ∈ S <;> simp [hai, haS, (hmemS a).mp, hnotS_ne a hai]
          rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_add_distrib]
          simp
        have hfloor : Nat.floor (∑ a : α, z a) = S.card := by
          rw [hsum, Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (hz i).1)]
          exact ⟨by linarith, by linarith⟩
        have hceil : Nat.ceil (∑ a : α, z a) = S.card + 1 := by
          rw [hsum, Nat.ceil_eq_iff (Nat.succ_ne_zero S.card)]
          push_cast
          exact ⟨by linarith, by linarith⟩
        let P : PMF (Finset α) :=
          mixFinsetPMF (z i) (hz i).1 (hz i).2 (PMF.pure (insert i S)) (PMF.pure S)
        refine ⟨P, fun a ↦ ?_, fun C hC ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
        · simp only [P, finsetPMFProb_mixFinsetPMF, finsetPMFProb_pure]
          by_cases hai : a = i
          · subst hai; simp [hiS]
          · by_cases haS : a ∈ S
            · simp [haS, Finset.mem_insert_of_mem haS, (hmemS a).mp haS]
            · simp [hai, haS, hnotS_ne a hai haS]
        · rcases support_mixFinsetPMF_subset (z i) (hz i).1 (hz i).2
              (PMF.pure (insert i S)) (PMF.pure S) hC with h1 | h2
          · right
            rw [(PMF.mem_support_pure_iff _ _).mp h1, Finset.card_insert_of_notMem hiS, hceil]
          · left; rw [(PMF.mem_support_pure_iff _ _).mp h2, hfloor]
        · simp only [P, finsetPMFProb_mixFinsetPMF, finsetPMFProb_pure]
          by_cases hdisj : Disjoint S W
          · by_cases hiW : i ∈ W
            · have hnot : ¬ Disjoint (insert i S) W := fun hd ↦
                Finset.disjoint_left.mp hd (Finset.mem_insert_self i S) hiW
              have hprod : ∏ a ∈ W, (1 - z a) = 1 - z i := by
                rw [← Finset.mul_prod_erase W (fun a ↦ 1 - z a) hiW, Finset.prod_eq_one
                  (fun a ha ↦ by simp [hnotS_ne a (Finset.ne_of_mem_erase ha)
                    (Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase ha))]), mul_one]
              simp [hnot, hdisj, hprod]
            · have hdisj' : Disjoint (insert i S) W :=
                Finset.disjoint_insert_left.mpr ⟨hiW, hdisj⟩
              have hprod : ∏ a ∈ W, (1 - z a) = 1 := Finset.prod_eq_one fun a ha ↦ by
                simp [hnotS_ne a (fun h ↦ hiW (h ▸ ha)) (Finset.disjoint_right.mp hdisj ha)]
              simp [hdisj', hdisj, hprod]
          · have hnot : ¬ Disjoint (insert i S) W := fun hd ↦
              hdisj (Finset.disjoint_insert_left.mp hd).2
            simp only [Set.indicator_of_notMem (show insert i S ∉ {C | Disjoint C W} from hnot),
              Set.indicator_of_notMem (show S ∉ {C | Disjoint C W} from hdisj),
              mul_zero, add_zero]
            exact Finset.prod_nonneg fun a _ ↦ sub_nonneg.mpr (hz a).2
        · simp only [P, finsetPMFProb_mixFinsetPMF, finsetPMFProb_pure]
          by_cases hsub : W ⊆ insert i S
          · by_cases hiW : i ∈ W
            · have hnot : ¬ W ⊆ S := fun h ↦ hiS (h hiW)
              have hprod : ∏ a ∈ W, z a = z i := by
                rw [← Finset.mul_prod_erase W z hiW, Finset.prod_eq_one (fun a ha ↦ by
                  rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase ha)) with h | h
                  · exact (Finset.ne_of_mem_erase ha h).elim
                  · exact (hmemS a).mp h), mul_one]
              simp [hsub, hnot, hprod]
            · have hsubS : W ⊆ S := fun a ha ↦
                (Finset.mem_insert.mp (hsub ha)).resolve_left (fun h ↦ hiW (h ▸ ha))
              have hprod : ∏ a ∈ W, z a = 1 :=
                Finset.prod_eq_one fun a ha ↦ (hmemS a).mp (hsubS ha)
              simp [hsub, hsubS, hprod]
          · have hnotS : ¬ W ⊆ S := fun h ↦ hsub (h.trans (Finset.subset_insert i S))
            simp only [Set.indicator_of_notMem (show insert i S ∉ {C | W ⊆ C} from hsub),
              Set.indicator_of_notMem (show S ∉ {C | W ⊆ C} from hnotS), mul_zero, add_zero]
            exact Finset.prod_nonneg fun a _ ↦ (hz a).1
      · obtain ⟨i, hi_mem, j, hj_mem, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (frac z).card)
        have hi : 0 < z i ∧ z i < 1 := (Finset.mem_filter.mp hi_mem).2
        have hj : 0 < z j ∧ z j < 1 := (Finset.mem_filter.mp hj_mem).2
        set δ₁ : ℝ := min (1 - z i) (z j)
        set δ₂ : ℝ := min (z i) (1 - z j)
        have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr hi.2) hj.1
        have hδ₂ : 0 < δ₂ := lt_min hi.1 (sub_pos.mpr hj.2)
        have hsum_pos : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
        set p : ℝ := δ₂ / (δ₁ + δ₂)
        have hp0 : 0 ≤ p := div_nonneg hδ₂.le hsum_pos.le
        have hp1 : p ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
        have hbal : p * δ₁ = (1 - p) * δ₂ := by
          have hne : δ₁ + δ₂ ≠ 0 := hsum_pos.ne'
          simp only [p]; field_simp [hne]; ring
        set z₁ : α → ℝ := fun a ↦ if a = i then z i + δ₁ else if a = j then z j - δ₁ else z a
        set z₂ : α → ℝ := fun a ↦ if a = i then z i - δ₂ else if a = j then z j + δ₂ else z a
        have hz₁ : ∀ a, z₁ a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
          by_cases hai : a = i
          · subst hai; simp only [z₁, ite_true]
            exact ⟨by linarith, by linarith [min_le_left (1 - z a) (z j)]⟩
          · by_cases haj : a = j
            · subst haj; simp only [z₁, hai, ite_false, ite_true]
              exact ⟨by linarith [min_le_right (1 - z i) (z a)], by linarith [hj.2]⟩
            · simp only [z₁, hai, haj, ite_false]; exact hz a
        have hz₂ : ∀ a, z₂ a ∈ Set.Icc (0 : ℝ) 1 := fun a ↦ by
          by_cases hai : a = i
          · subst hai; simp only [z₂, ite_true]
            exact ⟨by linarith [min_le_left (z a) (1 - z j)], by linarith [hi.2]⟩
          · by_cases haj : a = j
            · subst haj; simp only [z₂, hai, ite_false, ite_true]
              exact ⟨by linarith, by linarith [min_le_right (z i) (1 - z a)]⟩
            · simp only [z₂, hai, haj, ite_false]; exact hz a
        have hlt₁ : (frac z₁).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩)
          · by_cases hai : a = i
            · exact hai ▸ hi_mem
            · by_cases haj : a = j
              · exact haj ▸ hj_mem
              · have hlt := (Finset.mem_filter.mp ha).2
                simp only [z₁, hai, haj, ite_false] at hlt
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
          · rcases min_cases (1 - z i) (z j) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · have hlt := (Finset.mem_filter.mp (heq.symm ▸ hi_mem)).2.2
              simp only [z₁, ite_true, δ₁, hmin] at hlt; linarith
            · have hlt := (Finset.mem_filter.mp (heq.symm ▸ hj_mem)).2.1
              simp only [z₁, hij.symm, ite_false, ite_true, δ₁, hmin] at hlt; linarith
        have hlt₂ : (frac z₂).card < n := by
          rw [← hcard]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩)
          · by_cases hai : a = i
            · exact hai ▸ hi_mem
            · by_cases haj : a = j
              · exact haj ▸ hj_mem
              · have hlt := (Finset.mem_filter.mp ha).2
                simp only [z₂, hai, haj, ite_false] at hlt
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩
          · rcases min_cases (z i) (1 - z j) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · have hlt := (Finset.mem_filter.mp (heq.symm ▸ hi_mem)).2.1
              simp only [z₂, ite_true, δ₂, hmin] at hlt; linarith
            · have hlt := (Finset.mem_filter.mp (heq.symm ▸ hj_mem)).2.2
              simp only [z₂, hij.symm, ite_false, ite_true, δ₂, hmin] at hlt; linarith
        obtain ⟨P₁, hP₁⟩ := ih (frac z₁).card hlt₁ z₁ hz₁ rfl
        obtain ⟨P₂, hP₂⟩ := ih (frac z₂).card hlt₂ z₂ hz₂ rfl
        have hsum₁ : ∑ a : α, z₁ a = ∑ a : α, z a := by
          have h1 : ∀ a : α,
              z₁ a = z a + (if a = i then δ₁ else 0) + (if a = j then -δ₁ else 0) := fun a ↦ by
            by_cases hai : a = i
            · subst hai; simp [z₁, hij]
            · by_cases haj : a = j
              · subst haj; simp [z₁, hai]; ring
              · simp [z₁, hai, haj]
          simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
        have hsum₂ : ∑ a : α, z₂ a = ∑ a : α, z a := by
          have h2 : ∀ a : α,
              z₂ a = z a + (if a = i then -δ₂ else 0) + (if a = j then δ₂ else 0) := fun a ↦ by
            by_cases hai : a = i
            · subst hai; simp [z₂, hij]; ring
            · by_cases haj : a = j
              · subst haj; simp [z₂, hai]
              · simp [z₂, hai, haj]
          simp_rw [h2]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
        refine ⟨mixFinsetPMF p hp0 hp1 P₁ P₂, fun a ↦ ?_, fun C hC ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
        · rw [finsetPMFProb_mixFinsetPMF, hP₁.marginal a, hP₂.marginal a]
          by_cases hai : a = i
          · subst hai; simp only [z₁, z₂, ite_true]; linarith
          · by_cases haj : a = j
            · subst haj; simp only [z₁, z₂, hai, ite_false, ite_true]; linarith
            · simp only [z₁, z₂, hai, haj, ite_false]; linarith
        · rcases support_mixFinsetPMF_subset p hp0 hp1 P₁ P₂ hC with h1 | h2
          · simpa [hsum₁] using hP₁.card_mem_floor_ceil h1
          · simpa [hsum₂] using hP₂.card_mem_floor_ceil h2
        · rw [finsetPMFProb_mixFinsetPMF]
          have hrew₁ : ∏ a ∈ W, (1 - z₁ a) = ∏ a ∈ W, if a = i then (1 - z i) + (-δ₁)
              else if a = j then (1 - z j) - (-δ₁) else 1 - z a :=
            Finset.prod_congr rfl fun a _ ↦ by
              by_cases hai : a = i
              · subst hai; simp [z₁]; ring
              · by_cases haj : a = j
                · subst haj; simp [z₁, hai]; ring
                · simp [z₁, hai, haj]
          have hrew₂ : ∏ a ∈ W, (1 - z₂ a) = ∏ a ∈ W, if a = i then (1 - z i) - (-δ₂)
              else if a = j then (1 - z j) + (-δ₂) else 1 - z a :=
            Finset.prod_congr rfl fun a _ ↦ by
              by_cases hai : a = i
              · subst hai; simp [z₂]; ring
              · by_cases haj : a = j
                · subst haj; simp [z₂, hai]; ring
                · simp [z₂, hai, haj]
          calc
            p * finsetPMFProb P₁ {C | Disjoint C W} +
                (1 - p) * finsetPMFProb P₂ {C | Disjoint C W}
                ≤ p * (∏ a ∈ W, (1 - z₁ a)) + (1 - p) * (∏ a ∈ W, (1 - z₂ a)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hP₁.negCorr_zero W) hp0)
                    (mul_le_mul_of_nonneg_left (hP₂.negCorr_zero W) (sub_nonneg.mpr hp1))
            _ ≤ ∏ a ∈ W, (1 - z a) := by
                  rw [hrew₁, hrew₂]
                  exact mix_prod_pair_le (fun a ↦ sub_nonneg.mpr (hz a).2) hij hp0 hp1
                    (by linarith) W
        · rw [finsetPMFProb_mixFinsetPMF]
          exact (add_le_add (mul_le_mul_of_nonneg_left (hP₁.negCorr_one W) hp0)
              (mul_le_mul_of_nonneg_left (hP₂.negCorr_one W) (sub_nonneg.mpr hp1))).trans
            (mix_prod_pair_le (fun a ↦ (hz a).1) hij hp0 hp1 hbal W)

end DependentRounding

section Chernoff

variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- Pointwise powerset expansion of `exp (-t * |C ∩ S|)` via disjointness indicators. -/
private lemma exp_neg_mul_card_inter_eq_sum_powerset [DecidableEq α] (C S : Finset α) (t : ℝ) :
    Real.exp (-t * ((C ∩ S).card : ℝ)) =
      Real.exp (-t * (S.card : ℝ)) *
        ∑ W ∈ S.powerset,
          (Real.exp t - 1) ^ W.card * ({D : Finset α | Disjoint D W}).indicator 1 C := by
  have hsplit : (C ∩ S).card + (S \ C).card = S.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff S C
  have hcast : ((C ∩ S).card : ℝ) = (S.card : ℝ) - ((S \ C).card : ℝ) := by
    have h := congr_arg (Nat.cast (R := ℝ)) hsplit
    push_cast at h
    linarith
  have hsdiff : ((S \ C).card : ℝ) = ∑ a ∈ S, if a ∉ C then (1 : ℝ) else 0 := by
    rw [Finset.sdiff_eq_filter, Finset.sum_boole]
  have hexp : Real.exp (t * ((S \ C).card : ℝ)) =
      ∏ a ∈ S, (1 + (Real.exp t - 1) * (if a ∉ C then (1 : ℝ) else 0)) := by
    rw [hsdiff, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun a _ ↦ by by_cases ha : a ∈ C <;> simp [ha]
  have hpow : ∏ a ∈ S, (1 + (Real.exp t - 1) * (if a ∉ C then (1 : ℝ) else 0)) =
      ∑ W ∈ S.powerset,
        (Real.exp t - 1) ^ W.card * ({D : Finset α | Disjoint D W}).indicator 1 C := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases hdisj : Disjoint C W
    · simp only [Set.indicator_of_mem (show C ∈ {D | Disjoint D W} from hdisj), Pi.one_apply]
      exact Finset.prod_eq_one fun a ha ↦ by simp [Finset.disjoint_right.mp hdisj ha]
    · simp only [Set.indicator_of_notMem (show C ∉ {D | Disjoint D W} from hdisj)]
      obtain ⟨a, haC, haW⟩ := Finset.not_disjoint_iff.mp hdisj
      exact Finset.prod_eq_zero haW (by simp [haC])
  calc
    Real.exp (-t * ((C ∩ S).card : ℝ))
        = Real.exp (-t * (S.card : ℝ) + t * ((S \ C).card : ℝ)) := by rw [hcast]; ring_nf
    _ = Real.exp (-t * (S.card : ℝ)) * Real.exp (t * ((S \ C).card : ℝ)) := Real.exp_add _ _
    _ = _ := by rw [hexp, hpow]

omit [Fintype α] in
/-- Pointwise powerset expansion of `exp (t * |C ∩ S|)` via containment indicators. -/
private lemma exp_mul_card_inter_eq_sum_powerset [DecidableEq α] (C S : Finset α) (t : ℝ) :
    Real.exp (t * ((C ∩ S).card : ℝ)) =
      ∑ W ∈ S.powerset,
        (Real.exp t - 1) ^ W.card * ({D : Finset α | W ⊆ D}).indicator 1 C := by
  have hinter : ((C ∩ S).card : ℝ) = ∑ a ∈ S, if a ∈ C then (1 : ℝ) else 0 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_boole]
  have hexp : Real.exp (t * ((C ∩ S).card : ℝ)) =
      ∏ a ∈ S, (1 + (Real.exp t - 1) * (if a ∈ C then (1 : ℝ) else 0)) := by
    rw [hinter, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun a _ ↦ by by_cases ha : a ∈ C <;> simp [ha]
  rw [hexp, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  by_cases hsub : W ⊆ C
  · simp only [Set.indicator_of_mem (show C ∈ {D | W ⊆ D} from hsub), Pi.one_apply]
    exact Finset.prod_eq_one fun a ha ↦ by simp [hsub ha]
  · simp only [Set.indicator_of_notMem (show C ∉ {D | W ⊆ D} from hsub)]
    obtain ⟨a, haW, haC⟩ := Finset.not_subset.mp hsub
    exact Finset.prod_eq_zero haW (by simp [haC])

/-- Panconesi–Srinivasan lower-tail MGF domination from negative correlation on zeros, stated
without `[DecidableEq α]` using `Set.ncard`. -/
theorem finsetPMFExpect_exp_neg_ncard_le_of_negCorr_zero {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a))
    (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) := by
  classical
  have hncard : ∀ C : Finset α, (((C : Set α) ∩ (S : Set α)).ncard : ℝ) = ((C ∩ S).card : ℝ) :=
    fun C ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]
  simp_rw [hncard, exp_neg_mul_card_inter_eq_sum_powerset]
  rw [finsetPMFExpect_const_mul, finsetPMFExpect_sum]
  have hexp_nonneg : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  calc
    Real.exp (-t * (S.card : ℝ)) *
        ∑ W ∈ S.powerset, finsetPMFExpect P (fun C ↦
          (Real.exp t - 1) ^ W.card * ({D : Finset α | Disjoint D W}).indicator 1 C)
        ≤ Real.exp (-t * (S.card : ℝ)) *
            ∑ W ∈ S.powerset, (Real.exp t - 1) ^ W.card * ∏ a ∈ W, (1 - y a) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ ↦ ?_) (Real.exp_pos _).le
          rw [finsetPMFExpect_const_mul, ← finsetPMFProb_eq_expect_indicator]
          exact mul_le_mul_of_nonneg_left (hneg W) (pow_nonneg hexp_nonneg W.card)
    _ = (∏ _a ∈ S, Real.exp (-t)) * ∏ a ∈ S, (1 + (Real.exp t - 1) * (1 - y a)) := by
          congr 1
          · rw [Finset.prod_const, ← Real.exp_natCast_mul]; congr 1; ring
          · rw [Finset.prod_one_add]
            exact Finset.sum_congr rfl fun W _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          have hinv : Real.exp (-t) * Real.exp t = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination (1 - y a) * hinv

/-- Panconesi–Srinivasan lower-tail MGF domination from negative correlation on zeros. -/
theorem finsetPMFExpect_exp_neg_le_of_negCorr_zero [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a))
    (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * ((C ∩ S).card : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) := by
  have h := finsetPMFExpect_exp_neg_ncard_le_of_negCorr_zero hneg S ht
  have heq : ∀ C : Finset α, (((C : Set α) ∩ (S : Set α)).ncard : ℝ) = ((C ∩ S).card : ℝ) :=
    fun C ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]
  simpa only [heq] using h

/-- Exponential relaxation of the lower-tail MGF bound under negative correlation on zeros. -/
theorem finsetPMFExpect_exp_neg_le_exp_of_negCorr_zero [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a))
    (S : Finset α) (hy : ∀ a ∈ S, y a ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * ((C ∩ S).card : ℝ))) ≤
      Real.exp ((Real.exp (-t) - 1) * ∑ a ∈ S, y a) := by
  calc
    finsetPMFExpect P (fun C ↦ Real.exp (-t * ((C ∩ S).card : ℝ)))
        ≤ ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) :=
          finsetPMFExpect_exp_neg_le_of_negCorr_zero hneg S ht
    _ ≤ ∏ a ∈ S, Real.exp (y a * (Real.exp (-t) - 1)) := by
          refine Finset.prod_le_prod₀ (fun a ha ↦ ?_) (fun a _ ↦ ?_)
          · have h1 := Real.exp_pos (-t)
            have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
            nlinarith [hy a ha]
          · simpa [show 1 - y a + y a * Real.exp (-t) = y a * (Real.exp (-t) - 1) + 1 by ring]
              using Real.add_one_le_exp (y a * (Real.exp (-t) - 1))
    _ = Real.exp ((Real.exp (-t) - 1) * ∑ a ∈ S, y a) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          exact congr_arg Real.exp (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Panconesi–Srinivasan upper-tail MGF domination from negative correlation on ones. -/
theorem finsetPMFExpect_exp_le_of_negCorr_one [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | W ⊆ C} ≤ ∏ a ∈ W, y a)
    (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp t) := by
  simp_rw [exp_mul_card_inter_eq_sum_powerset]
  rw [finsetPMFExpect_sum]
  have hexp_nonneg : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  calc
    ∑ W ∈ S.powerset, finsetPMFExpect P (fun C ↦
        (Real.exp t - 1) ^ W.card * ({D : Finset α | W ⊆ D}).indicator 1 C)
        ≤ ∑ W ∈ S.powerset, (Real.exp t - 1) ^ W.card * ∏ a ∈ W, y a := by
          refine Finset.sum_le_sum fun W _ ↦ ?_
          rw [finsetPMFExpect_const_mul, ← finsetPMFProb_eq_expect_indicator]
          exact mul_le_mul_of_nonneg_left (hneg W) (pow_nonneg hexp_nonneg W.card)
    _ = ∏ a ∈ S, (1 + (Real.exp t - 1) * y a) := by
          rw [Finset.prod_one_add]
          exact Finset.sum_congr rfl fun W _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = ∏ a ∈ S, (1 - y a + y a * Real.exp t) := Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Exponential relaxation of the upper-tail MGF bound under negative correlation on ones. -/
theorem finsetPMFExpect_exp_le_exp_of_negCorr_one [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | W ⊆ C} ≤ ∏ a ∈ W, y a)
    (S : Finset α) (hy : ∀ a ∈ S, 0 ≤ y a) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) ≤
      Real.exp ((Real.exp t - 1) * ∑ a ∈ S, y a) := by
  calc
    finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ)))
        ≤ ∏ a ∈ S, (1 - y a + y a * Real.exp t) :=
          finsetPMFExpect_exp_le_of_negCorr_one hneg S ht
    _ ≤ ∏ a ∈ S, Real.exp (y a * (Real.exp t - 1)) := by
          refine Finset.prod_le_prod₀ (fun a ha ↦ ?_) (fun a _ ↦ ?_)
          · nlinarith [sub_nonneg.mpr (Real.one_le_exp ht), hy a ha]
          · simpa [show 1 - y a + y a * Real.exp t = y a * (Real.exp t - 1) + 1 by ring]
              using Real.add_one_le_exp (y a * (Real.exp t - 1))
    _ = Real.exp ((Real.exp t - 1) * ∑ a ∈ S, y a) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          exact congr_arg Real.exp (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Lower-tail MGF bound for a dependent rounding, stated without `[DecidableEq α]`. -/
theorem IsDependentRounding.mgf_ncard_le {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) :=
  finsetPMFExpect_exp_neg_ncard_le_of_negCorr_zero h.negCorr_zero S ht

/-- Lower-tail MGF domination for a dependent rounding. -/
theorem IsDependentRounding.mgf_le [DecidableEq α] {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * ((C ∩ S).card : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp (-t)) :=
  finsetPMFExpect_exp_neg_le_of_negCorr_zero h.negCorr_zero S ht

/-- Exponential lower-tail MGF bound for a dependent rounding. -/
theorem IsDependentRounding.mgf_le_exp [DecidableEq α] {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (-t * ((C ∩ S).card : ℝ))) ≤
      Real.exp ((Real.exp (-t) - 1) * ∑ a ∈ S, y a) :=
  finsetPMFExpect_exp_neg_le_exp_of_negCorr_zero h.negCorr_zero S (fun a _ ↦ (h.mem_Icc a).2) ht

/-- Upper-tail MGF domination for a dependent rounding. -/
theorem IsDependentRounding.mgf_pos_le [DecidableEq α] {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) ≤
      ∏ a ∈ S, (1 - y a + y a * Real.exp t) :=
  finsetPMFExpect_exp_le_of_negCorr_one h.negCorr_one S ht

/-- Exponential upper-tail MGF bound for a dependent rounding. -/
theorem IsDependentRounding.mgf_pos_le_exp [DecidableEq α] {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {t : ℝ} (ht : 0 ≤ t) :
    finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) ≤
      Real.exp ((Real.exp t - 1) * ∑ a ∈ S, y a) :=
  finsetPMFExpect_exp_le_exp_of_negCorr_one h.negCorr_one S (fun a _ ↦ (h.mem_Icc a).1) ht

/-- Panconesi–Srinivasan multiplicative lower-tail Chernoff bound from negative correlation on
zeros, stated without `[DecidableEq α]`. -/
theorem prob_ncard_inter_le_chernoff_of_negCorr_zero {y : α → ℝ} {P : PMF (Finset α)}
    (hneg : ∀ W : Finset α, finsetPMFProb P {C | Disjoint C W} ≤ ∏ a ∈ W, (1 - y a))
    (S : Finset α) (hy : ∀ a ∈ S, y a ≤ 1) {μ δ : ℝ} (hμ_le : μ ≤ ∑ a ∈ S, y a)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    finsetPMFProb P {C | (((C : Set α) ∩ (S : Set α)).ncard : ℝ) ≤ (1 - δ) * μ} ≤
      (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ := by
  classical
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  set t : ℝ := -Real.log (1 - δ)
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos h1δ_pos.le (by linarith))
  have hncard : ∀ C : Finset α, (((C : Set α) ∩ (S : Set α)).ncard : ℝ) = ((C ∩ S).card : ℝ) :=
    fun C ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]
  have hmgf : finsetPMFExpect P
      (fun C ↦ Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))) ≤
      Real.exp (-δ * μ) := by
    simp_rw [hncard]
    refine (finsetPMFExpect_exp_neg_le_exp_of_negCorr_zero hneg S hy ht).trans
      (Real.exp_le_exp.mpr ?_)
    have hexp : Real.exp (-t) = 1 - δ := by simp [t, Real.exp_log h1δ_pos]
    rw [hexp]; nlinarith
  have hsub : {C : Finset α | (((C : Set α) ∩ (S : Set α)).ncard : ℝ) ≤ (1 - δ) * μ} ⊆
      {C : Finset α | Real.exp (-t * ((1 - δ) * μ)) ≤
        Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))} :=
    fun C hC ↦ Real.exp_le_exp.mpr (by nlinarith [ht, show (((C : Set α) ∩ (S : Set α)).ncard : ℝ)
      ≤ (1 - δ) * μ from hC])
  have hrhs : Real.exp (-δ * μ) / Real.exp (-t * ((1 - δ) * μ)) =
      (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ := by
    have hbase : Real.exp (-δ) / (1 - δ) ^ (1 - δ) =
        Real.exp (-δ - Real.log (1 - δ) * (1 - δ)) := by
      rw [Real.rpow_def_of_pos h1δ_pos, Real.exp_sub]
    rw [hbase, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_sub]
    congr 1; simp only [t]; ring
  calc
    finsetPMFProb P {C | (((C : Set α) ∩ (S : Set α)).ncard : ℝ) ≤ (1 - δ) * μ}
        ≤ finsetPMFProb P {C | Real.exp (-t * ((1 - δ) * μ)) ≤
            Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))} :=
          finsetPMFProb_mono P hsub
    _ ≤ finsetPMFExpect P (fun C ↦ Real.exp (-t * (((C : Set α) ∩ (S : Set α)).ncard : ℝ))) /
          Real.exp (-t * ((1 - δ) * μ)) :=
          finsetPMFProb_ge_le_div P (fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ Real.exp (-δ * μ) / Real.exp (-t * ((1 - δ) * μ)) :=
          div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ := hrhs

/-- Multiplicative lower-tail Chernoff bound for a dependent rounding, stated without
`[DecidableEq α]`. -/
theorem IsDependentRounding.prob_ncard_inter_le_chernoff {y : α → ℝ} {P : PMF (Finset α)}
    (h : IsDependentRounding y P) (S : Finset α) {μ δ : ℝ} (hμ_le : μ ≤ ∑ a ∈ S, y a)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    finsetPMFProb P {C | (((C : Set α) ∩ (S : Set α)).ncard : ℝ) ≤ (1 - δ) * μ} ≤
      (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ :=
  prob_ncard_inter_le_chernoff_of_negCorr_zero h.negCorr_zero S (fun a _ ↦ (h.mem_Icc a).2)
    hμ_le hδ0 hδ1

/-- Panconesi–Srinivasan multiplicative lower-tail Chernoff bound for dependent rounding. -/
theorem IsDependentRounding.prob_card_inter_le_chernoff [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)} (h : IsDependentRounding y P) (S : Finset α)
    {μ δ : ℝ} (hμ_le : μ ≤ ∑ a ∈ S, y a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    finsetPMFProb P {C | ((C ∩ S).card : ℝ) ≤ (1 - δ) * μ} ≤
      (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ := by
  have heq : ∀ C : Finset α, (((C : Set α) ∩ (S : Set α)).ncard : ℝ) = ((C ∩ S).card : ℝ) :=
    fun C ↦ by rw [← Finset.coe_inter, Set.ncard_coe_finset]
  simpa only [heq] using h.prob_ncard_inter_le_chernoff S hμ_le hδ0 hδ1

/-- Elementary entropy inequality `δ ^ 2 / 2 ≤ (1 - δ) * log (1 - δ) + δ` for `δ ∈ [0, 1)`. -/
private lemma lower_chernoff_rate_ge_sq_div_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - u) - u) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hsum :=
      ((h1.mul (h1.log h1u)).add (hasDerivAt_id u)).sub ((hasDerivAt_pow 2 u).div_const 2)
    have hfn : (((fun x : ℝ ↦ 1 - x) * fun y ↦ Real.log (1 - y)) + id - fun x ↦ x ^ 2 / 2) = g :=
      funext fun x ↦ by simp [g]
    rw [hfn] at hsum
    convert hsum using 1
    push_cast
    field_simp [h1u]
    ring
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu' : u ∈ Set.Ico (0 : ℝ) 1 := interior_subset hu
    rw [(hg_deriv u hu').deriv]
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hu'.2)]
  have hge := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [g, sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hge
  linarith

/-- Simplified Gaussian-form lower-tail Chernoff bound `exp (-δ ^ 2 * μ / 2)` for dependent
rounding. -/
theorem IsDependentRounding.prob_card_inter_le_exp_neg_sq [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)} (h : IsDependentRounding y P) (S : Finset α)
    {μ δ : ℝ} (hμ0 : 0 ≤ μ) (hμ_le : μ ≤ ∑ a ∈ S, y a) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    finsetPMFProb P {C | ((C ∩ S).card : ℝ) ≤ (1 - δ) * μ} ≤
      Real.exp (-δ ^ 2 * μ / 2) := by
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hbase : Real.exp (-δ) / (1 - δ) ^ (1 - δ) ≤ Real.exp (-δ ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos h1δ_pos, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [lower_chernoff_rate_ge_sq_div_two hδ0 hδ1])
  calc
    finsetPMFProb P {C | ((C ∩ S).card : ℝ) ≤ (1 - δ) * μ}
        ≤ (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ :=
          h.prob_card_inter_le_chernoff S hμ_le hδ0 hδ1
    _ ≤ (Real.exp (-δ ^ 2 / 2)) ^ μ :=
          Real.rpow_le_rpow (div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1δ_pos.le _))
            hbase hμ0
    _ = Real.exp (-δ ^ 2 * μ / 2) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring

/-- Panconesi–Srinivasan multiplicative upper-tail Chernoff bound for dependent rounding. -/
theorem IsDependentRounding.prob_card_inter_ge_chernoff [DecidableEq α]
    {y : α → ℝ} {P : PMF (Finset α)} (h : IsDependentRounding y P) (S : Finset α)
    {μ δ : ℝ} (hμ_ge : ∑ a ∈ S, y a ≤ μ) (hδ0 : 0 ≤ δ) :
    finsetPMFProb P {C | (1 + δ) * μ ≤ ((C ∩ S).card : ℝ)} ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ μ := by
  have h1δ_pos : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmgf : finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) ≤
      Real.exp (δ * μ) := by
    refine (h.mgf_pos_le_exp S ht).trans (Real.exp_le_exp.mpr ?_)
    rw [Real.exp_log h1δ_pos]; nlinarith
  have hsub : {C : Finset α | (1 + δ) * μ ≤ ((C ∩ S).card : ℝ)} ⊆
      {C : Finset α | Real.exp (t * ((1 + δ) * μ)) ≤ Real.exp (t * ((C ∩ S).card : ℝ))} :=
    fun C hC ↦ Real.exp_le_exp.mpr (by nlinarith [ht, show (1 + δ) * μ ≤ ((C ∩ S).card : ℝ)
      from hC])
  have hrhs : Real.exp (δ * μ) / Real.exp (t * ((1 + δ) * μ)) =
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ μ := by
    have hbase : Real.exp δ / (1 + δ) ^ (1 + δ) =
        Real.exp (δ - Real.log (1 + δ) * (1 + δ)) := by
      rw [Real.rpow_def_of_pos h1δ_pos, Real.exp_sub]
    rw [hbase, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_sub]
    congr 1; simp only [t]; ring
  calc
    finsetPMFProb P {C | (1 + δ) * μ ≤ ((C ∩ S).card : ℝ)}
        ≤ finsetPMFProb P {C | Real.exp (t * ((1 + δ) * μ)) ≤
            Real.exp (t * ((C ∩ S).card : ℝ))} := finsetPMFProb_mono P hsub
    _ ≤ finsetPMFExpect P (fun C ↦ Real.exp (t * ((C ∩ S).card : ℝ))) /
          Real.exp (t * ((1 + δ) * μ)) :=
          finsetPMFProb_ge_le_div P (fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ Real.exp (δ * μ) / Real.exp (t * ((1 + δ) * μ)) :=
          div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ μ := hrhs

end Chernoff

section Witness

/-- Concrete nontrivial witness on `Fin 2` with constant fractional marginal `1 / 2`: the uniform
distribution over singletons `{{0}, {1}}` is a dependent rounding with exact cardinality `1` and
strict negative correlation (`0 < 1 / 4`) on both zeros and ones. -/
theorem exists_nontrivial_dependentRounding_witness :
    ∃ P : PMF (Finset (Fin 2)),
      IsDependentRounding (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) P ∧
      (∀ C ∈ P.support, C.card = 1) ∧
      finsetPMFProb P {C | Disjoint C Finset.univ} < ∏ _a : Fin 2, (1 - (1 / 2 : ℝ)) ∧
      finsetPMFProb P {C | Finset.univ ⊆ C} < ∏ _a : Fin 2, (1 / 2 : ℝ) := by
  let P : PMF (Finset (Fin 2)) :=
    mixFinsetPMF (1 / 2) (by norm_num) (by norm_num) (PMF.pure {0}) (PMF.pure {1})
  have hcard : ∀ C ∈ P.support, C.card = 1 := fun C hC ↦ by
    rcases support_mixFinsetPMF_subset (1 / 2) (by norm_num) (by norm_num)
        (PMF.pure {0}) (PMF.pure {1}) hC with h1 | h2
    · simp [(PMF.mem_support_pure_iff _ _).mp h1]
    · simp [(PMF.mem_support_pure_iff _ _).mp h2]
  have hW_cases : ∀ W : Finset (Fin 2), W = ∅ ∨ W = {0} ∨ W = {1} ∨ W = Finset.univ := fun W ↦ by
    by_cases h0 : (0 : Fin 2) ∈ W <;> by_cases h1 : (1 : Fin 2) ∈ W
    · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1])))
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1])))
    · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])
  have hdep : IsDependentRounding (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) P := by
    refine ⟨fun a ↦ ?_, fun C hC ↦ ?_, fun W ↦ ?_, fun W ↦ ?_⟩
    · fin_cases a
      · simp [P]
      · simp [P]; norm_num
    · left
      have hsum : (∑ _a : Fin 2, (1 / 2 : ℝ)) = 1 := by norm_num
      rw [hsum, Nat.floor_one]
      exact hcard C hC
    · rcases hW_cases W with rfl | rfl | rfl | rfl <;> simp [P] <;> norm_num
    · rcases hW_cases W with rfl | rfl | rfl | rfl
      · simp [P]
      · simp [P]
      · simp [P]; norm_num
      · have h0 : ¬ (Finset.univ ⊆ ({0} : Finset (Fin 2))) := by decide
        have h1 : ¬ (Finset.univ ⊆ ({1} : Finset (Fin 2))) := by decide
        simp only [P, finsetPMFProb_mixFinsetPMF, finsetPMFProb_pure,
          Set.indicator_of_notMem (show ({0} : Finset (Fin 2)) ∉ {C | Finset.univ ⊆ C} from h0),
          Set.indicator_of_notMem (show ({1} : Finset (Fin 2)) ∉ {C | Finset.univ ⊆ C} from h1)]
        norm_num
  refine ⟨P, hdep, hcard, ?_, ?_⟩
  · simp [P]; norm_num
  · have h0 : ¬ (Finset.univ ⊆ ({0} : Finset (Fin 2))) := by decide
    have h1 : ¬ (Finset.univ ⊆ ({1} : Finset (Fin 2))) := by decide
    simp only [P, finsetPMFProb_mixFinsetPMF, finsetPMFProb_pure,
      Set.indicator_of_notMem (show ({0} : Finset (Fin 2)) ∉ {C | Finset.univ ⊆ C} from h0),
      Set.indicator_of_notMem (show ({1} : Finset (Fin 2)) ∉ {C | Finset.univ ⊆ C} from h1)]
    norm_num

end Witness

end ProbabilityTheory
