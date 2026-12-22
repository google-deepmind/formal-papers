module

public import PaperLib.Probability.Decision.Capacity.Core

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric Ambiguity Envelopes and Core Identifications

This module formalizes four canonical parametric ambiguity models on finite sample spaces—complete
ignorance, $\varepsilon$-contamination, closed total-variation neighborhoods, and interval belief
bounds—proving convexity (and total monotonicity where applicable), identifying their credal cores
with the defining probability sets, and exhibiting concrete core membership and non-membership
witnesses on $\mathrm{Fin}\,4$, proved under standard Lean axioms:

1. **Subset subtype helper**: `PaperLib.ProbabilityTheory.subtype_inter_eq_univ_iff`
   characterizing when `(K ∩ C).subtype (fun x ↦ x ∈ C)` equals `Finset.univ`.
2. **Complete ignorance**: `PaperLib.ProbabilityTheory.ignoranceSet`,
   `PaperLib.ProbabilityTheory.ignoranceCapacity`, total monotonicity
   (`PaperLib.ProbabilityTheory.isBeliefFunction_ignoranceCapacity`), convexity
   (`PaperLib.ProbabilityTheory.isConvexCapacity_ignoranceCapacity`), and core identification
   (`PaperLib.ProbabilityTheory.capacityCore_ignoranceCapacity`).
3. **$\varepsilon$-contamination**: `PaperLib.ProbabilityTheory.contaminationSet`,
   `PaperLib.ProbabilityTheory.contaminationCapacity`, total monotonicity
   (`PaperLib.ProbabilityTheory.isBeliefFunction_contaminationCapacity`), convexity
   (`PaperLib.ProbabilityTheory.isConvexCapacity_contaminationCapacity`), and core
   identification (`PaperLib.ProbabilityTheory.capacityCore_contaminationCapacity`).
4. **Closed total-variation neighborhood**: `PaperLib.ProbabilityTheory.finsetTvDist`,
   `PaperLib.ProbabilityTheory.variationNbhdSet`,
   `PaperLib.ProbabilityTheory.variationNbhdCapacity`, convexity
   (`PaperLib.ProbabilityTheory.isConvexCapacity_variationNbhdCapacity`), and core
   identification (`PaperLib.ProbabilityTheory.capacityCore_variationNbhdCapacity`).
5. **Interval belief bounds**: `PaperLib.ProbabilityTheory.intervalBeliefSet`,
   `PaperLib.ProbabilityTheory.intervalBeliefCapacity`, alternate upper-sum formula
   (`PaperLib.ProbabilityTheory.intervalBeliefCapacity_apply_eq_sub_compl`), convexity
   (`PaperLib.ProbabilityTheory.isConvexCapacity_intervalBeliefCapacity`), core identification
   (`PaperLib.ProbabilityTheory.capacityCore_intervalBeliefCapacity`), nonemptiness
   (`PaperLib.ProbabilityTheory.intervalBeliefSet_nonempty`), and singleton reachability
   identities.
6. **Separation counterexample**: a four-state counterexample showing that total-variation
   capacities need not be belief functions
   (`PaperLib.ProbabilityTheory.exists_variationNbhdCapacity_not_isBeliefFunction_fin_four`).

## Main definitions

- `PaperLib.ProbabilityTheory.ignoranceSet`: complete-ignorance (vacuous) credal set.
- `PaperLib.ProbabilityTheory.ignoranceCapacity`: complete-ignorance capacity.
- `PaperLib.ProbabilityTheory.contaminationSet`: $\varepsilon$-contamination credal set.
- `PaperLib.ProbabilityTheory.contaminationCapacity`: $\varepsilon$-contamination capacity.
- `PaperLib.ProbabilityTheory.finsetTvDist`: eventwise supremum total-variation distance.
- `PaperLib.ProbabilityTheory.variationNbhdSet`: closed total-variation neighborhood credal set.
- `PaperLib.ProbabilityTheory.variationNbhdCapacity`: closed total-variation neighborhood
  capacity.
- `PaperLib.ProbabilityTheory.intervalBeliefSet`: interval belief credal set.
- `PaperLib.ProbabilityTheory.intervalBeliefCapacity`: interval belief capacity.

## Main results

- `PaperLib.ProbabilityTheory.subtype_inter_eq_univ_iff`: characterization of
  `(K ∩ C).subtype _ = univ`.
- `PaperLib.ProbabilityTheory.isBeliefFunction_ignoranceCapacity`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_ignoranceCapacity`,
  `PaperLib.ProbabilityTheory.capacityCore_ignoranceCapacity`,
  `PaperLib.ProbabilityTheory.sInf_ignoranceSet_sum_eq`: complete ignorance model.
- `PaperLib.ProbabilityTheory.isBeliefFunction_contaminationCapacity`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_contaminationCapacity`,
  `PaperLib.ProbabilityTheory.capacityCore_contaminationCapacity`,
  `PaperLib.ProbabilityTheory.sInf_contaminationSet_sum_eq`: $\varepsilon$-contamination model.
- `PaperLib.ProbabilityTheory.finsetTvDist_le_iff`,
  `PaperLib.ProbabilityTheory.finsetTvDist_nonneg`,
  `PaperLib.ProbabilityTheory.finsetTvDist_comm`,
  `PaperLib.ProbabilityTheory.finsetTvDist_self`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_variationNbhdCapacity`,
  `PaperLib.ProbabilityTheory.capacityCore_variationNbhdCapacity`,
  `PaperLib.ProbabilityTheory.sInf_variationNbhdSet_sum_eq`: closed total-variation neighborhood
  model.
- `PaperLib.ProbabilityTheory.intervalBeliefCapacity_apply_eq_sub_compl`,
  `PaperLib.ProbabilityTheory.isConvexCapacity_intervalBeliefCapacity`,
  `PaperLib.ProbabilityTheory.capacityCore_intervalBeliefCapacity`,
  `PaperLib.ProbabilityTheory.intervalBeliefSet_nonempty`,
  `PaperLib.ProbabilityTheory.sInf_intervalBeliefSet_sum_eq`,
  `PaperLib.ProbabilityTheory.intervalBeliefCapacity_singleton_eq`,
  `PaperLib.ProbabilityTheory.one_sub_intervalBeliefCapacity_compl_singleton_eq`: interval belief
  model.
- `PaperLib.ProbabilityTheory.exists_variationNbhdCapacity_not_isBeliefFunction_fin_four`:
  concrete four-state separation counterexample.

## References

- Peter Walley (1991), *Statistical Reasoning with Imprecise Probabilities*, Springer,
  doi:10.1007/978-1-4899-3472-7.
- Peter J. Huber and Volker Strassen (1973), "Minimax Tests and the Neyman-Pearson Lemma for
  Capacities", *The Annals of Statistics*, doi:10.1214/aos/1176342363.
- Larry Wasserman and Joseph B. Kadane (1990), "Bayes' Theorem for Choquet Capacities", *The
  Annals of Statistics*, doi:10.1214/aos/1176347752.
* Larry G Epstein, Kaushil Patel, *Identifying Heterogeneous Decision Rules From Choices When
  Menus Are Unobserved*, arXiv:2405.09500 (2024) (source licensed under CC BY 4.0).
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

private lemma max_zero_add_max_zero_le {a b u v : ℝ}
    (hsum : a + b = u + v) (hau : a ≤ u) (hbu : b ≤ u) :
    max a 0 + max b 0 ≤ max u 0 + max v 0 := by
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · rw [max_eq_right ha, max_eq_right hb, add_zero]
    exact add_nonneg (le_max_right u 0) (le_max_right v 0)
  · push Not at hb
    rw [max_eq_right ha, max_eq_left hb.le, zero_add]
    exact (hbu.trans (le_max_left u 0)).trans (le_add_of_nonneg_right (le_max_right v 0))
  · push Not at ha
    rw [max_eq_left ha.le, max_eq_right hb, add_zero]
    exact (hau.trans (le_max_left u 0)).trans (le_add_of_nonneg_right (le_max_right v 0))
  · push Not at ha hb
    rw [max_eq_left ha.le, max_eq_left hb.le, hsum]
    exact add_le_add (le_max_left u 0) (le_max_left v 0)

private lemma max_self_add (a b : ℝ) : max a (a + b) = a + max b 0 := by
  by_cases hb : b ≤ 0
  · rw [max_eq_left (add_le_of_nonpos_right hb), max_eq_right hb, add_zero]
  · push Not at hb
    rw [max_eq_right (le_add_of_nonneg_right hb.le), max_eq_left hb.le]

/-! ### 1. Subset subtype helper -/

section SubtypeHelper

/-- A subtype finset `(K ∩ C).subtype (fun x ↦ x ∈ C)` equals `Finset.univ` if and only if
`C ⊆ K`. -/
theorem subtype_inter_eq_univ_iff {X : Type*} [DecidableEq X] (K C : Finset X) :
    (K ∩ C).subtype (fun x ↦ x ∈ C) = Finset.univ ↔ C ⊆ K := by
  rw [Finset.ext_iff, Finset.subset_iff]
  simp only [Finset.mem_subtype, Finset.mem_inter, Finset.mem_univ, iff_true, Subtype.forall]
  exact ⟨fun h x hx ↦ (h x hx).1, fun h x hx ↦ ⟨h hx, hx⟩⟩

end SubtypeHelper

/-! ### 2. Complete ignorance model -/

section CompleteIgnorance

/-- The complete-ignorance (vacuous) credal set on a finite type `X`, consisting of all
probability distributions on `X`. -/
def ignoranceSet (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {p | IsProbDist p}

/-- Definitional equality for `PaperLib.ProbabilityTheory.ignoranceSet`. -/
theorem ignoranceSet_def (X : Type*) [Fintype X] :
    ignoranceSet X = {p | IsProbDist p} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.ignoranceSet`. -/
@[simp, grind =]
theorem mem_ignoranceSet_iff {X : Type*} [Fintype X] {p : X → ℝ} :
    p ∈ ignoranceSet X ↔ IsProbDist p := by
  exact Iff.rfl

/-- The complete-ignorance (vacuous) capacity on a nonempty finite type `X`, assigning `1` to
`Finset.univ` and `0` to all proper subsets. -/
def ignoranceCapacity (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    FiniteCapacity X :=
  FiniteCapacity.unanimity Finset.univ_nonempty

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.ignoranceCapacity`. -/
theorem ignoranceCapacity_def (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    ⇑(ignoranceCapacity X) = fun K : Finset X ↦ if K = Finset.univ then 1 else 0 := by
  ext K
  rw [ignoranceCapacity, FiniteCapacity.unanimity_apply]
  simp only [Finset.univ_subset_iff]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.ignoranceCapacity`. -/
@[simp, grind =]
theorem ignoranceCapacity_apply (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (K : Finset X) :
    ignoranceCapacity X K = if K = Finset.univ then 1 else 0 := by
  rw [ignoranceCapacity, FiniteCapacity.unanimity_apply]
  simp only [Finset.univ_subset_iff]

/-- The complete-ignorance capacity is a Dempster–Shafer belief function. -/
theorem isBeliefFunction_ignoranceCapacity (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    IsBeliefFunction (ignoranceCapacity X) := by
  exact isBeliefFunction_unanimity Finset.univ_nonempty

/-- The complete-ignorance capacity is convex ($2$-monotone). -/
theorem isConvexCapacity_ignoranceCapacity (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    IsConvexCapacity (ignoranceCapacity X) :=
  (isBeliefFunction_ignoranceCapacity X).isConvexCapacity

/-- The core of the complete-ignorance capacity equals
`PaperLib.ProbabilityTheory.ignoranceSet`. -/
theorem capacityCore_ignoranceCapacity (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    capacityCore (ignoranceCapacity X) = ignoranceSet X := by
  ext p
  rw [mem_capacityCore_iff, mem_ignoranceSet_iff]
  refine ⟨fun ⟨hp, _⟩ ↦ hp, fun hp ↦ ⟨hp, fun K ↦ ?_⟩⟩
  rw [ignoranceCapacity_apply]
  split_ifs with hK
  · rw [hK, hp.sum_eq_one]
  · exact Finset.sum_nonneg fun x _ ↦ hp.nonneg x

/-- Lower-envelope representation of `PaperLib.ProbabilityTheory.ignoranceCapacity` over
`PaperLib.ProbabilityTheory.ignoranceSet`. -/
theorem sInf_ignoranceSet_sum_eq (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (K : Finset X) :
    sInf {r : ℝ | ∃ p ∈ ignoranceSet X, r = ∑ x ∈ K, p x} = ignoranceCapacity X K := by
  rw [← capacityCore_ignoranceCapacity X]
  exact (isConvexCapacity_ignoranceCapacity X).sInf_capacityCore_sum_eq K

end CompleteIgnorance

/-! ### 3. $\varepsilon$-contamination model -/

section Contamination

/-- The $\varepsilon$-contamination credal set centered at `p₀ : X → ℝ` with contamination level
`ε : ℝ`, consisting of all convex combinations `(1 - ε) * p₀ + ε * q` for probability
distributions `q`. -/
def contaminationSet {X : Type*} [Fintype X] (p₀ : X → ℝ) (ε : ℝ) : Set (X → ℝ) :=
  {p | ∃ q : X → ℝ, IsProbDist q ∧ p = fun x ↦ (1 - ε) * p₀ x + ε * q x}

/-- Definitional equality for `PaperLib.ProbabilityTheory.contaminationSet`. -/
theorem contaminationSet_def {X : Type*} [Fintype X] (p₀ : X → ℝ) (ε : ℝ) :
    contaminationSet p₀ ε =
      {p | ∃ q : X → ℝ, IsProbDist q ∧ p = fun x ↦ (1 - ε) * p₀ x + ε * q x} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.contaminationSet`. -/
@[grind =]
theorem mem_contaminationSet_iff {X : Type*} [Fintype X] {p₀ : X → ℝ} {ε : ℝ} {p : X → ℝ} :
    p ∈ contaminationSet p₀ ε ↔
      ∃ q : X → ℝ, IsProbDist q ∧ p = fun x ↦ (1 - ε) * p₀ x + ε * q x := by
  exact Iff.rfl

/-- The $\varepsilon$-contamination capacity associated with a baseline probability distribution
`p₀` and contamination weight `ε ∈ [0, 1]`, formed as the convex mixture
`(1 - ε) * ofProbDist hp₀ + ε * ignoranceCapacity X`. -/
def contaminationCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    FiniteCapacity X :=
  (FiniteCapacity.ofProbDist hp₀).mix (@ignoranceCapacity X _ _ hp₀.nonempty)
    (sub_nonneg.mpr hε1) (sub_le_self 1 hε0)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.contaminationCapacity`. -/
theorem contaminationCapacity_def {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ⇑(contaminationCapacity hp₀ hε0 hε1) =
      fun K ↦ (1 - ε) * (∑ x ∈ K, p₀ x) + ε * (if K = Finset.univ then 1 else 0) := by
  ext K
  rw [contaminationCapacity, FiniteCapacity.mix_apply, FiniteCapacity.ofProbDist_apply,
    ignoranceCapacity_apply, sub_sub_cancel]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.contaminationCapacity`. -/
@[simp, grind =]
theorem contaminationCapacity_apply {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (K : Finset X) :
    contaminationCapacity hp₀ hε0 hε1 K =
      (1 - ε) * (∑ x ∈ K, p₀ x) + ε * (if K = Finset.univ then 1 else 0) := by
  rw [contaminationCapacity, FiniteCapacity.mix_apply, FiniteCapacity.ofProbDist_apply,
    ignoranceCapacity_apply, sub_sub_cancel]

/-- Every $\varepsilon$-contamination capacity is a Dempster–Shafer belief function. -/
theorem isBeliefFunction_contaminationCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBeliefFunction (contaminationCapacity hp₀ hε0 hε1) := by
  exact isBeliefFunction_mix (isBeliefFunction_ofProbDist hp₀)
    (@isBeliefFunction_ignoranceCapacity X _ _ hp₀.nonempty)
    (sub_nonneg.mpr hε1) (sub_le_self 1 hε0)

/-- Every $\varepsilon$-contamination capacity is convex ($2$-monotone). -/
theorem isConvexCapacity_contaminationCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsConvexCapacity (contaminationCapacity hp₀ hε0 hε1) :=
  (isBeliefFunction_contaminationCapacity hp₀ hε0 hε1).isConvexCapacity

/-- The core of the $\varepsilon$-contamination capacity equals
`PaperLib.ProbabilityTheory.contaminationSet`. -/
theorem capacityCore_contaminationCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    capacityCore (contaminationCapacity hp₀ hε0 hε1) = contaminationSet p₀ ε := by
  rw [contaminationCapacity,
    (isConvexCapacity_ofProbDist hp₀).capacityCore_mix_eq
      (@isConvexCapacity_ignoranceCapacity X _ _ hp₀.nonempty)
      (sub_nonneg.mpr hε1) (sub_le_self 1 hε0),
    capacityCore_ofProbDist hp₀, @capacityCore_ignoranceCapacity X _ _ hp₀.nonempty]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_ignoranceSet_iff,
    mem_contaminationSet_iff, sub_sub_cancel]
  constructor
  · rintro ⟨p₁, rfl, q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p₀, rfl, q, hq, rfl⟩

/-- Lower-envelope representation of `PaperLib.ProbabilityTheory.contaminationCapacity` over
`PaperLib.ProbabilityTheory.contaminationSet`. -/
theorem sInf_contaminationSet_sum_eq {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (K : Finset X) :
    sInf {r : ℝ | ∃ p ∈ contaminationSet p₀ ε, r = ∑ x ∈ K, p x} =
      contaminationCapacity hp₀ hε0 hε1 K := by
  rw [← capacityCore_contaminationCapacity hp₀ hε0 hε1]
  exact (isConvexCapacity_contaminationCapacity hp₀ hε0 hε1).sInf_capacityCore_sum_eq K

end Contamination

/-! ### 4. Closed total-variation neighborhood model -/

section VariationNeighborhood

/-- Eventwise supremum total-variation distance
$\sup_{K \subseteq X} \bigl|\sum_{x \in K} p'(x) - \sum_{x \in K} p(x)\bigr|$ between two
functions `p', p : X → ℝ` on a finite type `X`. -/
def finsetTvDist {X : Type*} [Fintype X] (p' p : X → ℝ) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun K : Finset X ↦ |∑ x ∈ K, p' x - ∑ x ∈ K, p x|

/-- Definitional equality for `PaperLib.ProbabilityTheory.finsetTvDist`. -/
theorem finsetTvDist_def {X : Type*} [Fintype X] (p' p : X → ℝ) :
    finsetTvDist p' p =
      Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩
        fun K : Finset X ↦ |∑ x ∈ K, p' x - ∑ x ∈ K, p x| := by
  rfl

/-- Characterization of `finsetTvDist p' p ≤ ε` via eventwise absolute differences across all
subsets `K : Finset X`. -/
theorem finsetTvDist_le_iff {X : Type*} [Fintype X] (p' p : X → ℝ) (ε : ℝ) :
    finsetTvDist p' p ≤ ε ↔ ∀ K : Finset X, |∑ x ∈ K, p' x - ∑ x ∈ K, p x| ≤ ε := by
  rw [finsetTvDist_def, Finset.sup'_le_iff ⟨∅, Finset.mem_univ ∅⟩ _]
  exact ⟨fun h K ↦ h K (Finset.mem_univ K), fun h K _ ↦ h K⟩

/-- `PaperLib.ProbabilityTheory.finsetTvDist` is nonnegative. -/
theorem finsetTvDist_nonneg {X : Type*} [Fintype X] (p' p : X → ℝ) :
    0 ≤ finsetTvDist p' p := by
  have h0 : |∑ x ∈ (∅ : Finset X), p' x - ∑ x ∈ (∅ : Finset X), p x| = 0 := by simp
  rw [← h0, finsetTvDist_def]
  exact Finset.le_sup' (fun K : Finset X ↦ |∑ x ∈ K, p' x - ∑ x ∈ K, p x|) (Finset.mem_univ ∅)

/-- Symmetry of `PaperLib.ProbabilityTheory.finsetTvDist`. -/
theorem finsetTvDist_comm {X : Type*} [Fintype X] (p' p : X → ℝ) :
    finsetTvDist p' p = finsetTvDist p p' := by
  simp only [finsetTvDist_def, abs_sub_comm]

/-- `PaperLib.ProbabilityTheory.finsetTvDist` vanishes on identical arguments. -/
theorem finsetTvDist_self {X : Type*} [Fintype X] (p : X → ℝ) :
    finsetTvDist p p = 0 := by
  refine le_antisymm ?_ (finsetTvDist_nonneg p p)
  rw [finsetTvDist_le_iff]
  intro K
  simp

/-- The closed total-variation neighborhood credal set of radius `ε` around `p₀ : X → ℝ`. -/
def variationNbhdSet {X : Type*} [Fintype X] (p₀ : X → ℝ) (ε : ℝ) : Set (X → ℝ) :=
  {p | IsProbDist p ∧ finsetTvDist p p₀ ≤ ε}

/-- Definitional equality for `PaperLib.ProbabilityTheory.variationNbhdSet`. -/
theorem variationNbhdSet_def {X : Type*} [Fintype X] (p₀ : X → ℝ) (ε : ℝ) :
    variationNbhdSet p₀ ε = {p | IsProbDist p ∧ finsetTvDist p p₀ ≤ ε} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.variationNbhdSet`. -/
@[grind =]
theorem mem_variationNbhdSet_iff {X : Type*} [Fintype X] {p₀ : X → ℝ} {ε : ℝ} {p : X → ℝ} :
    p ∈ variationNbhdSet p₀ ε ↔ IsProbDist p ∧ finsetTvDist p p₀ ≤ ε := by
  exact Iff.rfl

/-- The closed total-variation neighborhood capacity associated with a baseline probability
distribution `p₀` and radius `ε ≥ 0`, assigning `1` to `Finset.univ` and
`max ((∑ x ∈ K, p₀ x) - ε) 0` to proper subsets `K`. -/
def variationNbhdCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) : FiniteCapacity X where
  toFun K := if K = Finset.univ then 1 else max ((∑ x ∈ K, p₀ x) - ε) 0
  map_empty' := by
    obtain ⟨x₀⟩ := hp₀.nonempty
    have hne : (∅ : Finset X) ≠ Finset.univ := fun h ↦ by
      have hm := Finset.mem_univ x₀
      rw [← h] at hm
      exact Finset.notMem_empty x₀ hm
    rw [ite_eq_right hne, Finset.sum_empty, zero_sub]
    exact max_eq_right (neg_nonpos.mpr hε)
  map_univ' := ite_eq_left rfl
  mono' A B hAB := by
    dsimp only
    split_ifs with hA hB hB
    · exact le_rfl
    · exact absurd (Finset.univ_subset_iff.mp (hA ▸ hAB)) hB
    · refine max_le ?_ zero_le_one
      have hsum : ∑ x ∈ A, p₀ x ≤ 1 :=
        hp₀.sum_eq_one ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          fun x _ _ ↦ hp₀.nonneg x
      linarith
    · exact max_le_max
        (sub_le_sub_right
          (Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hp₀.nonneg x) ε)
        le_rfl

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.variationNbhdCapacity`. -/
theorem variationNbhdCapacity_def {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) :
    ⇑(variationNbhdCapacity hp₀ hε) =
      fun K ↦ if K = Finset.univ then 1 else max ((∑ x ∈ K, p₀ x) - ε) 0 := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.variationNbhdCapacity`. -/
@[simp, grind =]
theorem variationNbhdCapacity_apply {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) (K : Finset X) :
    variationNbhdCapacity hp₀ hε K =
      if K = Finset.univ then 1 else max ((∑ x ∈ K, p₀ x) - ε) 0 := by
  rfl

/-- Every closed total-variation neighborhood capacity is convex ($2$-monotone). -/
theorem isConvexCapacity_variationNbhdCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) :
    IsConvexCapacity (variationNbhdCapacity hp₀ hε) := by
  rw [isConvexCapacity_iff]
  intro A B
  simp only [variationNbhdCapacity_apply]
  by_cases hAB : A ∪ B = Finset.univ
  · rw [ite_eq_left hAB]
    by_cases hA : A = Finset.univ
    · subst hA
      rw [ite_eq_left rfl, Finset.univ_inter]
    · by_cases hB : B = Finset.univ
      · subst hB
        rw [ite_eq_left rfl, Finset.inter_univ]
        exact le_of_eq (add_comm _ 1)
      · have hAiB : A ∩ B ≠ Finset.univ :=
          fun h ↦ hA (Finset.univ_subset_iff.mp (h ▸ Finset.inter_subset_left))
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hAiB]
        have hsum_ui :
            ∑ x ∈ A ∪ B, p₀ x + ∑ x ∈ A ∩ B, p₀ x = ∑ x ∈ A, p₀ x + ∑ x ∈ B, p₀ x :=
          Finset.sum_union_inter
        rw [hAB, hp₀.sum_eq_one] at hsum_ui
        have hsum_le : ∀ S : Finset X, ∑ x ∈ S, p₀ x ≤ 1 := fun S ↦
          hp₀.sum_eq_one ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun x _ _ ↦ hp₀.nonneg x
        have hA_le := hsum_le A
        have hB_le := hsum_le B
        by_cases ha : (∑ x ∈ A, p₀ x) - ε ≤ 0 <;> by_cases hb : (∑ x ∈ B, p₀ x) - ε ≤ 0
        · rw [max_eq_right ha, max_eq_right hb, add_zero]
          exact add_nonneg zero_le_one (le_max_right _ 0)
        · push Not at hb
          rw [max_eq_right ha, max_eq_left hb.le, zero_add]
          exact le_add_of_le_of_nonneg (by linarith) (le_max_right _ 0)
        · push Not at ha
          rw [max_eq_left ha.le, max_eq_right hb, add_zero]
          exact le_add_of_le_of_nonneg (by linarith) (le_max_right _ 0)
        · push Not at ha hb
          rw [max_eq_left ha.le, max_eq_left hb.le]
          have hle_v : ((∑ x ∈ A, p₀ x) - ε) + ((∑ x ∈ B, p₀ x) - ε) ≤
              1 + ((∑ x ∈ A ∩ B, p₀ x) - ε) := by
            linarith
          exact hle_v.trans (add_le_add le_rfl (le_max_left _ 0))
  · have hA : A ≠ Finset.univ :=
      fun h ↦ hAB (Finset.univ_subset_iff.mp (h ▸ Finset.subset_union_left))
    have hB : B ≠ Finset.univ :=
      fun h ↦ hAB (Finset.univ_subset_iff.mp (h ▸ Finset.subset_union_right))
    have hAiB : A ∩ B ≠ Finset.univ :=
      fun h ↦ hA (Finset.univ_subset_iff.mp (h ▸ Finset.inter_subset_left))
    rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hAB, ite_eq_right hAiB]
    have hsum_ui :
        ∑ x ∈ A, p₀ x + ∑ x ∈ B, p₀ x = ∑ x ∈ A ∪ B, p₀ x + ∑ x ∈ A ∩ B, p₀ x :=
      Finset.sum_union_inter.symm
    have hau : (∑ x ∈ A, p₀ x) - ε ≤ (∑ x ∈ A ∪ B, p₀ x) - ε :=
      sub_le_sub_right
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ ↦ hp₀.nonneg x) ε
    have hbu : (∑ x ∈ B, p₀ x) - ε ≤ (∑ x ∈ A ∪ B, p₀ x) - ε :=
      sub_le_sub_right
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun x _ _ ↦ hp₀.nonneg x) ε
    exact max_zero_add_max_zero_le (by linarith) hau hbu

/-- The core of the closed total-variation neighborhood capacity equals
`PaperLib.ProbabilityTheory.variationNbhdSet`. -/
theorem capacityCore_variationNbhdCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) :
    capacityCore (variationNbhdCapacity hp₀ hε) = variationNbhdSet p₀ ε := by
  ext p
  rw [mem_capacityCore_iff, mem_variationNbhdSet_iff]
  refine ⟨fun ⟨hp, hdom⟩ ↦ ⟨hp, (finsetTvDist_le_iff p p₀ ε).mpr fun K ↦ ?_⟩,
    fun ⟨hp, htv⟩ ↦ ⟨hp, fun K ↦ ?_⟩⟩
  · have hbound : ∀ A : Finset X, ∑ x ∈ A, p₀ x - ∑ x ∈ A, p x ≤ ε := by
      intro A
      by_cases hA : A = Finset.univ
      · subst hA
        rw [hp₀.sum_eq_one, hp.sum_eq_one, sub_self]
        exact hε
      · have hle := hdom A
        rw [variationNbhdCapacity_apply, ite_eq_right hA] at hle
        linarith [le_max_left ((∑ x ∈ A, p₀ x) - ε) 0]
    have h1 : ∑ x ∈ K, p₀ x - ∑ x ∈ K, p x ≤ ε := hbound K
    have hp_sdiff : ∑ x ∈ Finset.univ \ K, p x + ∑ x ∈ K, p x = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ K), hp.sum_eq_one]
    have hp₀_sdiff : ∑ x ∈ Finset.univ \ K, p₀ x + ∑ x ∈ K, p₀ x = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ K), hp₀.sum_eq_one]
    have h2 : ∑ x ∈ K, p x - ∑ x ∈ K, p₀ x ≤ ε := by
      have hcompl := hbound (Finset.univ \ K)
      linarith
    exact abs_le.mpr ⟨by linarith, h2⟩
  · rw [variationNbhdCapacity_apply]
    split_ifs with hK
    · rw [hK, hp.sum_eq_one]
    · refine max_le ?_ (Finset.sum_nonneg fun x _ ↦ hp.nonneg x)
      have habs := (finsetTvDist_le_iff p p₀ ε).mp htv K
      rw [abs_sub_comm] at habs
      linarith [le_abs_self (∑ x ∈ K, p₀ x - ∑ x ∈ K, p x)]

/-- Lower-envelope representation of `PaperLib.ProbabilityTheory.variationNbhdCapacity` over
`PaperLib.ProbabilityTheory.variationNbhdSet`. -/
theorem sInf_variationNbhdSet_sum_eq {X : Type*} [Fintype X] [DecidableEq X]
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) {ε : ℝ} (hε : 0 ≤ ε) (K : Finset X) :
    sInf {r : ℝ | ∃ p ∈ variationNbhdSet p₀ ε, r = ∑ x ∈ K, p x} =
      variationNbhdCapacity hp₀ hε K := by
  rw [← capacityCore_variationNbhdCapacity hp₀ hε]
  exact (isConvexCapacity_variationNbhdCapacity hp₀ hε).sInf_capacityCore_sum_eq K

end VariationNeighborhood

/-! ### 5. Interval belief model -/

section IntervalBelief

/-- The interval belief (probability interval) credal set determined by lower and upper
pointwise probability bounds `l, u : X → ℝ`. -/
def intervalBeliefSet {X : Type*} [Fintype X] (l u : X → ℝ) : Set (X → ℝ) :=
  {p | IsProbDist p ∧ ∀ x, l x ≤ p x ∧ p x ≤ u x}

/-- Definitional equality for `PaperLib.ProbabilityTheory.intervalBeliefSet`. -/
theorem intervalBeliefSet_def {X : Type*} [Fintype X] (l u : X → ℝ) :
    intervalBeliefSet l u = {p | IsProbDist p ∧ ∀ x, l x ≤ p x ∧ p x ≤ u x} := by
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.intervalBeliefSet`. -/
@[grind =]
theorem mem_intervalBeliefSet_iff {X : Type*} [Fintype X] {l u : X → ℝ} {p : X → ℝ} :
    p ∈ intervalBeliefSet l u ↔ IsProbDist p ∧ ∀ x, l x ≤ p x ∧ p x ≤ u x := by
  exact Iff.rfl

/-- The interval belief capacity associated with lower and upper pointwise bounds `l, u : X → ℝ`
satisfying `0 ≤ l x ≤ u x` and `∑ x, l x ≤ 1 ≤ ∑ x, u x`, assigning
`max (∑ x ∈ K, l x) (1 - ∑ x ∈ Finset.univ \ K, u x)` to each subset `K : Finset X`. -/
def intervalBeliefCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) : FiniteCapacity X where
  toFun K := max (∑ x ∈ K, l x) (1 - ∑ x ∈ Finset.univ \ K, u x)
  map_empty' := by
    rw [Finset.sum_empty, Finset.sdiff_empty]
    exact max_eq_left (sub_nonpos.mpr hu1)
  map_univ' := by
    rw [Finset.sdiff_self, Finset.sum_empty, sub_zero]
    exact max_eq_right hl1
  mono' A B hAB := by
    dsimp only
    refine max_le_max (Finset.sum_le_sum_of_subset_of_nonneg hAB fun x _ _ ↦ hl x) ?_
    refine sub_le_sub_left ?_ 1
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl Finset.univ) hAB)
      fun x _ _ ↦ (hl x).trans (hlu x)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.intervalBeliefCapacity`. -/
theorem intervalBeliefCapacity_def {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) :
    ⇑(intervalBeliefCapacity hl hlu hl1 hu1) =
      fun K ↦ max (∑ x ∈ K, l x) (1 - ∑ x ∈ Finset.univ \ K, u x) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.intervalBeliefCapacity`. -/
@[simp, grind =]
theorem intervalBeliefCapacity_apply {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) (K : Finset X) :
    intervalBeliefCapacity hl hlu hl1 hu1 K =
      max (∑ x ∈ K, l x) (1 - ∑ x ∈ Finset.univ \ K, u x) := by
  rfl

/-- Equivalent evaluation of `PaperLib.ProbabilityTheory.intervalBeliefCapacity` in terms of
the total upper mass `∑ x, u x`. -/
theorem intervalBeliefCapacity_apply_eq_sub_compl {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) (K : Finset X) :
    intervalBeliefCapacity hl hlu hl1 hu1 K =
      max (∑ x ∈ K, l x) ((∑ x ∈ K, u x) - ((∑ x, u x) - 1)) := by
  rw [intervalBeliefCapacity_apply]
  have hsdiff : ∑ x ∈ Finset.univ \ K, u x + ∑ x ∈ K, u x = ∑ x, u x :=
    Finset.sum_sdiff (Finset.subset_univ K)
  have heq : 1 - ∑ x ∈ Finset.univ \ K, u x = (∑ x ∈ K, u x) - ((∑ x, u x) - 1) := by
    linarith
  rw [heq]

/-- Every interval belief capacity is convex ($2$-monotone). -/
theorem isConvexCapacity_intervalBeliefCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) :
    IsConvexCapacity (intervalBeliefCapacity hl hlu hl1 hu1) := by
  rw [isConvexCapacity_iff]
  intro A B
  let h : Finset X → ℝ := fun K ↦ 1 - (∑ x, u x) + ∑ x ∈ K, (u x - l x)
  have hval : ∀ K : Finset X,
      intervalBeliefCapacity hl hlu hl1 hu1 K = (∑ x ∈ K, l x) + max (h K) 0 := by
    intro K
    rw [intervalBeliefCapacity_apply_eq_sub_compl]
    have hsub : ∑ x ∈ K, (u x - l x) = ∑ x ∈ K, u x - ∑ x ∈ K, l x :=
      Finset.sum_sub_distrib u l
    have heq : (∑ x ∈ K, u x) - ((∑ x, u x) - 1) = (∑ x ∈ K, l x) + h K := by
      dsimp only [h]
      linarith
    rw [heq, max_self_add]
  rw [hval A, hval B, hval (A ∪ B), hval (A ∩ B)]
  have hl_ui : ∑ x ∈ A, l x + ∑ x ∈ B, l x = ∑ x ∈ A ∪ B, l x + ∑ x ∈ A ∩ B, l x :=
    Finset.sum_union_inter.symm
  have hul_ui :
      ∑ x ∈ A, (u x - l x) + ∑ x ∈ B, (u x - l x) =
        ∑ x ∈ A ∪ B, (u x - l x) + ∑ x ∈ A ∩ B, (u x - l x) :=
    Finset.sum_union_inter.symm
  have hsum : h A + h B = h (A ∪ B) + h (A ∩ B) := by
    dsimp only [h]
    linarith
  have hau : h A ≤ h (A ∪ B) := add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun x _ _ ↦ sub_nonneg.mpr (hlu x))
  have hbu : h B ≤ h (A ∪ B) := add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun x _ _ ↦ sub_nonneg.mpr (hlu x))
  have hmax := max_zero_add_max_zero_le hsum hau hbu
  linarith

/-- The core of the interval belief capacity equals
`PaperLib.ProbabilityTheory.intervalBeliefSet`. -/
theorem capacityCore_intervalBeliefCapacity {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) :
    capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) = intervalBeliefSet l u := by
  ext p
  rw [mem_capacityCore_iff, mem_intervalBeliefSet_iff]
  refine ⟨fun ⟨hp, hdom⟩ ↦ ⟨hp, fun x ↦ ⟨?_, ?_⟩⟩, fun ⟨hp, hbounds⟩ ↦ ⟨hp, fun K ↦ ?_⟩⟩
  · have h1 := hdom {x}
    rw [intervalBeliefCapacity_apply, Finset.sum_singleton, Finset.sum_singleton] at h1
    exact (le_max_left _ _).trans h1
  · have h2 := hdom (Finset.univ.erase x)
    rw [intervalBeliefCapacity_apply] at h2
    have hsdiff : Finset.univ \ Finset.univ.erase x = {x} := by
      ext y
      simp [and_comm]
    have hsum_p : p x + ∑ y ∈ Finset.univ.erase x, p y = 1 := by
      rw [Finset.add_sum_erase Finset.univ p (Finset.mem_univ x), hp.sum_eq_one]
    rw [hsdiff, Finset.sum_singleton] at h2
    have hle := (le_max_right _ _).trans h2
    linarith
  · rw [intervalBeliefCapacity_apply]
    have hlK : ∑ x ∈ K, l x ≤ ∑ x ∈ K, p x :=
      Finset.sum_le_sum fun x _ ↦ (hbounds x).1
    have huK : ∑ x ∈ Finset.univ \ K, p x ≤ ∑ x ∈ Finset.univ \ K, u x :=
      Finset.sum_le_sum fun x _ ↦ (hbounds x).2
    have hp_sdiff : ∑ x ∈ Finset.univ \ K, p x + ∑ x ∈ K, p x = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ K), hp.sum_eq_one]
    exact max_le hlK (by linarith)

/-- Every consistent interval belief specification `0 ≤ l ≤ u` with `∑ x, l x ≤ 1 ≤ ∑ x, u x`
admits at least one probability distribution in
`PaperLib.ProbabilityTheory.intervalBeliefSet`. -/
theorem intervalBeliefSet_nonempty {X : Type*} [Fintype X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) :
    (intervalBeliefSet l u).Nonempty := by
  classical
  rw [← capacityCore_intervalBeliefCapacity hl hlu hl1 hu1]
  exact (isConvexCapacity_intervalBeliefCapacity hl hlu hl1 hu1).capacityCore_nonempty

/-- Lower-envelope representation of `PaperLib.ProbabilityTheory.intervalBeliefCapacity` over
`PaperLib.ProbabilityTheory.intervalBeliefSet`. -/
theorem sInf_intervalBeliefSet_sum_eq {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) (K : Finset X) :
    sInf {r : ℝ | ∃ p ∈ intervalBeliefSet l u, r = ∑ x ∈ K, p x} =
      intervalBeliefCapacity hl hlu hl1 hu1 K := by
  rw [← capacityCore_intervalBeliefCapacity hl hlu hl1 hu1]
  exact (isConvexCapacity_intervalBeliefCapacity hl hlu hl1 hu1).sInf_capacityCore_sum_eq K

/-- Under the lower reachability condition `1 ≤ l x + ∑ y ∈ Finset.univ.erase x, u y`, the
interval belief capacity attains `l x` on the singleton `{x}`. -/
theorem intervalBeliefCapacity_singleton_eq {X : Type*} [Fintype X] [DecidableEq X]
    {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) {x : X}
    (hreach : 1 ≤ l x + ∑ y ∈ Finset.univ.erase x, u y) :
    intervalBeliefCapacity hl hlu hl1 hu1 {x} = l x := by
  rw [intervalBeliefCapacity_apply, Finset.sum_singleton]
  have hsdiff : Finset.univ \ ({x} : Finset X) = Finset.univ.erase x := by
    ext y
    simp [and_comm]
  rw [hsdiff]
  exact max_eq_left (by linarith)

/-- Under the upper reachability condition `u x + ∑ y ∈ Finset.univ.erase x, l y ≤ 1`, the
conjugate upper capacity of `intervalBeliefCapacity` attains `u x` on `{x}`. -/
theorem one_sub_intervalBeliefCapacity_compl_singleton_eq {X : Type*} [Fintype X]
    [DecidableEq X] {l u : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
    (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x) {x : X}
    (hreach : u x + ∑ y ∈ Finset.univ.erase x, l y ≤ 1) :
    1 - intervalBeliefCapacity hl hlu hl1 hu1 (Finset.univ.erase x) = u x := by
  rw [intervalBeliefCapacity_apply]
  have hsdiff : Finset.univ \ Finset.univ.erase x = {x} := by
    ext y
    simp [and_comm]
  rw [hsdiff, Finset.sum_singleton, max_eq_right (by linarith)]
  ring

end IntervalBelief

/-! ### 6. Concrete nontrivial witnesses on `Fin 2`, `Fin 3`, and `Fin 4` -/

section Witnesses

private lemma sum_pair_eq {X : Type*} [DecidableEq X] (f : X → ℝ) {a b : X} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset X), f x = f a + f b := by
  rw [Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton]

private lemma sum_triple_eq {X : Type*} [DecidableEq X] (f : X → ℝ) {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x ∈ ({a, b, c} : Finset X), f x = f a + f b + f c := by
  have ha : a ∉ ({b, c} : Finset X) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hac⟩
  rw [Finset.sum_insert ha, sum_pair_eq f hbc, add_assoc]

/-- Concrete nontrivial witness on $\mathrm{Fin}\,2$ instantiating all four ambiguity capacities
(complete ignorance, $\varepsilon$-contamination, closed total-variation neighborhood, and interval
belief), verifying core identification and explicit core membership and non-membership. -/
private theorem exists_ambiguity_core_witness_fin_two :
    ∃ (p₀ l u : Fin 2 → ℝ) (hp₀ : IsProbDist p₀)
      (hε0 : (0 : ℝ) ≤ 1 / 2) (hε1 : (1 / 2 : ℝ) ≤ 1)
      (hδ : (0 : ℝ) ≤ 1 / 4)
      (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
      (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x),
      capacityCore (ignoranceCapacity (Fin 2)) = ignoranceSet (Fin 2) ∧
      capacityCore (contaminationCapacity hp₀ hε0 hε1) = contaminationSet p₀ (1 / 2) ∧
      capacityCore (variationNbhdCapacity hp₀ hδ) = variationNbhdSet p₀ (1 / 4) ∧
      capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) = intervalBeliefSet l u ∧
      binaryPrior (1 / 5) ∈ capacityCore (ignoranceCapacity (Fin 2)) ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ capacityCore (ignoranceCapacity (Fin 2)) ∧
      binaryPrior (3 / 4) ∈ capacityCore (contaminationCapacity hp₀ hε0 hε1) ∧
      binaryPrior (1 / 8) ∉ capacityCore (contaminationCapacity hp₀ hε0 hε1) ∧
      binaryPrior (3 / 4) ∈ capacityCore (variationNbhdCapacity hp₀ hδ) ∧
      binaryPrior (1 / 8) ∉ capacityCore (variationNbhdCapacity hp₀ hδ) ∧
      binaryPrior (3 / 4) ∈ capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) ∧
      binaryPrior (1 / 8) ∉ capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) := by
  let p₀ : Fin 2 → ℝ := binaryPrior (1 / 2)
  have hp₀ : IsProbDist p₀ := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hε0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hδ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let u : Fin 2 → ℝ := fun _ ↦ 3 / 4
  have hl : ∀ x, 0 ≤ l x := fun _ ↦ by norm_num
  have hlu : ∀ x, l x ≤ u x := fun _ ↦ by norm_num
  have hl1 : ∑ x, l x ≤ 1 := by
    rw [Fin.sum_univ_two]
    norm_num [l]
  have hu1 : 1 ≤ ∑ x, u x := by
    rw [Fin.sum_univ_two]
    norm_num [u]
  refine ⟨p₀, l, u, hp₀, hε0, hε1, hδ, hl, hlu, hl1, hu1,
    capacityCore_ignoranceCapacity (Fin 2),
    capacityCore_contaminationCapacity hp₀ hε0 hε1,
    capacityCore_variationNbhdCapacity hp₀ hδ,
    capacityCore_intervalBeliefCapacity hl hlu hl1 hu1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [capacityCore_ignoranceCapacity, mem_ignoranceSet_iff]
    exact isProbDist_binaryPrior (by norm_num) (by norm_num)
  · rw [capacityCore_ignoranceCapacity, mem_ignoranceSet_iff, isProbDist_iff, Fin.sum_univ_two]
    norm_num
  · rw [capacityCore_contaminationCapacity, mem_contaminationSet_iff]
    refine ⟨binaryPrior 1, isProbDist_binaryPrior (by norm_num) (by norm_num), ?_⟩
    ext x
    fin_cases x <;> simp [p₀] <;> norm_num
  · rw [capacityCore_contaminationCapacity, mem_contaminationSet_iff]
    rintro ⟨q, hq, hEq⟩
    have h0 := congrFun hEq 0
    have hq0 := hq.nonneg 0
    simp only [p₀, binaryPrior_zero] at h0
    linarith
  · rw [capacityCore_variationNbhdCapacity, mem_variationNbhdSet_iff]
    refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num),
      (finsetTvDist_le_iff _ _ _).mpr fun K ↦ ?_⟩
    have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {0, 1} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl
    · simp
    · simp only [Finset.sum_singleton, p₀, binaryPrior_zero]
      norm_num
    · simp only [Finset.sum_singleton, p₀, binaryPrior_one]
      norm_num
    · have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
      rw [huniv, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [p₀, binaryPrior_zero, binaryPrior_one]
      norm_num
  · rw [capacityCore_variationNbhdCapacity, mem_variationNbhdSet_iff]
    rintro ⟨_, htv⟩
    have h0 := (finsetTvDist_le_iff _ _ _).mp htv {0}
    simp only [Finset.sum_singleton, p₀, binaryPrior_zero] at h0
    norm_num at h0
  · rw [capacityCore_intervalBeliefCapacity, mem_intervalBeliefSet_iff]
    refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), fun x ↦ ?_⟩
    fin_cases x <;> simp [l, u] <;> norm_num
  · rw [capacityCore_intervalBeliefCapacity, mem_intervalBeliefSet_iff]
    rintro ⟨_, hbounds⟩
    have h0 := (hbounds 0).1
    simp only [binaryPrior_zero, l] at h0
    norm_num at h0

/-- Concrete nontrivial witness on $\mathrm{Fin}\,3$ instantiating all four ambiguity capacities
and verifying explicit core membership and non-membership across all four credal sets. -/
private theorem exists_ambiguity_core_witness_fin_three :
    ∃ (p₀ l u : Fin 3 → ℝ) (hp₀ : IsProbDist p₀)
      (hε0 : (0 : ℝ) ≤ 1 / 3) (hε1 : (1 / 3 : ℝ) ≤ 1)
      (hl : ∀ x, 0 ≤ l x) (hlu : ∀ x, l x ≤ u x)
      (hl1 : ∑ x, l x ≤ 1) (hu1 : 1 ≤ ∑ x, u x),
      capacityCore (ignoranceCapacity (Fin 3)) = ignoranceSet (Fin 3) ∧
      capacityCore (contaminationCapacity hp₀ hε0 hε1) = contaminationSet p₀ (1 / 3) ∧
      capacityCore (variationNbhdCapacity hp₀ hε0) = variationNbhdSet p₀ (1 / 3) ∧
      capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) = intervalBeliefSet l u ∧
      (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 4) ∈
        capacityCore (ignoranceCapacity (Fin 3)) ∧
      (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∉ capacityCore (ignoranceCapacity (Fin 3)) ∧
      (fun i : Fin 3 ↦ if i = 0 then (4 / 9 : ℝ) else 5 / 18) ∈
        capacityCore (contaminationCapacity hp₀ hε0 hε1) ∧
      (fun i : Fin 3 ↦ if i = 0 then (1 / 9 : ℝ) else 4 / 9) ∉
        capacityCore (contaminationCapacity hp₀ hε0 hε1) ∧
      (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 4) ∈
        capacityCore (variationNbhdCapacity hp₀ hε0) ∧
      Pi.single (0 : Fin 3) (1 : ℝ) ∉ capacityCore (variationNbhdCapacity hp₀ hε0) ∧
      (fun i : Fin 3 ↦ if i = 0 then (1 / 2 : ℝ) else 1 / 4) ∈
        capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) ∧
      (fun i : Fin 3 ↦ if i = 0 then (2 / 3 : ℝ) else 1 / 6) ∉
        capacityCore (intervalBeliefCapacity hl hlu hl1 hu1) := by
  let p₀ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hp₀ : IsProbDist p₀ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [Fin.sum_univ_three]
    norm_num [p₀]⟩
  have hε0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hε1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  let l : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 6 else 1 / 4
  let u : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hl : ∀ x, 0 ≤ l x := fun x ↦ by fin_cases x <;> norm_num [l]
  have hlu : ∀ x, l x ≤ u x := fun x ↦ by fin_cases x <;> norm_num [l, u]
  have hl1 : ∑ x, l x ≤ 1 := by
    rw [Fin.sum_univ_three]
    norm_num [l]
  have hu1 : 1 ≤ ∑ x, u x := by
    rw [Fin.sum_univ_three]
    norm_num [u]
  let pIn : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 4
  have hpIn : IsProbDist pIn := isProbDist_iff.mpr ⟨fun x ↦ by fin_cases x <;> norm_num [pIn], by
    rw [Fin.sum_univ_three]
    norm_num [pIn]⟩
  refine ⟨p₀, l, u, hp₀, hε0, hε1, hl, hlu, hl1, hu1,
    capacityCore_ignoranceCapacity (Fin 3),
    capacityCore_contaminationCapacity hp₀ hε0 hε1,
    capacityCore_variationNbhdCapacity hp₀ hε0,
    capacityCore_intervalBeliefCapacity hl hlu hl1 hu1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [capacityCore_ignoranceCapacity, mem_ignoranceSet_iff]
  · rw [capacityCore_ignoranceCapacity, mem_ignoranceSet_iff, isProbDist_iff, Fin.sum_univ_three]
    norm_num
  · rw [capacityCore_contaminationCapacity, mem_contaminationSet_iff]
    let q : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 / 3 else 1 / 6
    have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun x ↦ by fin_cases x <;> norm_num [q], by
      rw [Fin.sum_univ_three]
      norm_num [q]⟩
    refine ⟨q, hq, ?_⟩
    ext x
    fin_cases x <;> simp [p₀, q] <;> norm_num
  · rw [capacityCore_contaminationCapacity, mem_contaminationSet_iff]
    rintro ⟨q, hq, hEq⟩
    have h0 := congrFun hEq 0
    have hq0 := hq.nonneg 0
    simp only [↓reduceIte, p₀] at h0
    linarith
  · rw [capacityCore_variationNbhdCapacity, mem_variationNbhdSet_iff]
    refine ⟨hpIn, (finsetTvDist_le_iff _ _ _).mpr fun K ↦ ?_⟩
    have hK : K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = {2} ∨
        K = {0, 1} ∨ K = {0, 2} ∨ K = {1, 2} ∨ K = {0, 1, 2} := by
      revert K
      decide
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp only [Finset.sum_singleton, p₀]
      norm_num
    · simp only [Finset.sum_singleton, p₀]
      norm_num
    · simp only [Finset.sum_singleton, p₀]
      norm_num
    · rw [sum_pair_eq pIn (by decide), sum_pair_eq p₀ (by decide)]
      norm_num [pIn, p₀]
    · rw [sum_pair_eq pIn (by decide), sum_pair_eq p₀ (by decide)]
      norm_num [pIn, p₀]
    · rw [sum_pair_eq pIn (by decide), sum_pair_eq p₀ (by decide)]
      norm_num [pIn, p₀]
    · have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, hpIn.sum_eq_one, hp₀.sum_eq_one, sub_self, abs_zero]
      norm_num
  · rw [capacityCore_variationNbhdCapacity, mem_variationNbhdSet_iff]
    rintro ⟨_, htv⟩
    have h12 := (finsetTvDist_le_iff _ _ _).mp htv {1, 2}
    rw [sum_pair_eq (Pi.single (0 : Fin 3) (1 : ℝ)) (by decide), sum_pair_eq p₀ (by decide)] at h12
    simp only [Pi.single_apply, p₀] at h12
    norm_num at h12
  · rw [capacityCore_intervalBeliefCapacity, mem_intervalBeliefSet_iff]
    refine ⟨hpIn, fun x ↦ ?_⟩
    fin_cases x <;> simp [l, u] <;> norm_num
  · rw [capacityCore_intervalBeliefCapacity, mem_intervalBeliefSet_iff]
    rintro ⟨_, hbounds⟩
    have h0 := (hbounds 0).2
    simp only [u] at h0
    norm_num at h0

/-- Four-state counterexample showing that a closed total-variation neighborhood capacity need not
be a Dempster–Shafer belief function: on $\mathrm{Fin}\,4$ with uniform baseline distribution and
radius $1/8$, `variationNbhdCapacity` is convex yet fails $3$-monotonicity. -/
theorem exists_variationNbhdCapacity_not_isBeliefFunction_fin_four :
    ∃ (p₀ : Fin 4 → ℝ) (hp₀ : IsProbDist p₀) (hε : (0 : ℝ) ≤ 1 / 8),
      IsConvexCapacity (variationNbhdCapacity hp₀ hε) ∧
        ¬ IsBeliefFunction (variationNbhdCapacity hp₀ hε) := by
  let p₀ : Fin 4 → ℝ := fun _ ↦ 1 / 4
  have hp₀ : IsProbDist p₀ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    rw [Fin.sum_univ_four]
    norm_num [p₀]⟩
  have hε : (0 : ℝ) ≤ 1 / 8 := by norm_num
  refine ⟨p₀, hp₀, hε, isConvexCapacity_variationNbhdCapacity hp₀ hε, fun hbel ↦ ?_⟩
  let K : Fin 3 → Finset (Fin 4) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {0, 2} else {1, 2}
  have hspec := (isBeliefFunction_def _).mp hbel 3 K
  have hpow : (Finset.univ : Finset (Fin 3)).powerset.filter Finset.Nonempty =
      ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  have hbi : (Finset.univ : Finset (Fin 3)).biUnion K = {0, 1, 2} := by
    decide
  rw [hpow, hbi] at hspec
  have hn : ({0} : Finset (Fin 3)) ∉
        ({{1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ({1} : Finset (Fin 3)) ∉
        ({{2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ({2} : Finset (Fin 3)) ∉
        ({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ({0, 1} : Finset (Fin 3)) ∉
        ({{0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ({0, 2} : Finset (Fin 3)) ∉
        ({{1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ({1, 2} : Finset (Fin 3)) ∉ ({{0, 1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  rw [Finset.sum_insert hn.1, Finset.sum_insert hn.2.1, Finset.sum_insert hn.2.2.1,
    Finset.sum_insert hn.2.2.2.1, Finset.sum_insert hn.2.2.2.2.1, Finset.sum_insert hn.2.2.2.2.2,
    Finset.sum_singleton] at hspec
  have hf : ({0} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0, 1} ∧
      ({1} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0, 2} ∧
      ({2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {1, 2} ∧
      ({0, 1} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {0} ∧
      ({0, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {1} ∧
      ({1, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = {2} ∧
      ({0, 1, 2} : Finset (Fin 3)).fold (· ∩ ·) Finset.univ K = ∅ := by
    decide
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2] at hspec
  have hc : ({0} : Finset (Fin 3)).card = 1 ∧ ({1} : Finset (Fin 3)).card = 1 ∧
      ({2} : Finset (Fin 3)).card = 1 ∧ ({0, 1} : Finset (Fin 3)).card = 2 ∧
      ({0, 2} : Finset (Fin 3)).card = 2 ∧ ({1, 2} : Finset (Fin 3)).card = 2 ∧
      ({0, 1, 2} : Finset (Fin 3)).card = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2] at hspec
  simp only [variationNbhdCapacity_apply] at hspec
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide)] at hspec
  rw [sum_pair_eq p₀ (by decide), sum_pair_eq p₀ (by decide), sum_pair_eq p₀ (by decide),
    sum_triple_eq p₀ (by decide) (by decide) (by decide),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty] at hspec
  norm_num [p₀] at hspec

end Witnesses

end PaperLib.ProbabilityTheory
