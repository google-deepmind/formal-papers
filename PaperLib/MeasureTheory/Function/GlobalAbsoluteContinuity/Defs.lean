module

public import PaperLib.Analysis.Convolution.WeightedMollification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global and Local Absolute Continuity on Arbitrary Real Domains

This module defines global absolute continuity `MeasureTheory.AbsolutelyContinuousOn` on arbitrary
subsets $S \subseteq \mathbb{R}$ and establishes its equivalence with open-interval and countable
open-interval formulations, its exact identification with `AbsolutelyContinuousOnInterval` on
compact intervals, the compact-subset characterization of
`MeasureTheory.LocallyAbsolutelyContinuousOn` on order-connected sets, algebraic closure
properties, and separation benchmarks.

## Main declarations

- `MeasureTheory.AbsolutelyContinuousOn`, `MeasureTheory.absolutelyContinuousOn_def`,
  `MeasureTheory.absolutelyContinuousOn_iff`: global absolute continuity on a subset
  $S \subseteq \mathbb{R}$ with values in a pseudometric space $X$.
- `MeasureTheory.absolutelyContinuousOn_iff_Ioo`,
  `MeasureTheory.absolutelyContinuousOn_iff_strict_Ioo`,
  `MeasureTheory.AbsolutelyContinuousOn.tsum_dist_le_of_pairwiseDisjoint_Ioo`,
  `MeasureTheory.absolutelyContinuousOn_iff_tsum_Ioo`: finite and countable open-interval
  equivalences.
- `MeasureTheory.absolutelyContinuousOn_uIcc_iff`,
  `MeasureTheory.absolutelyContinuousOn_Icc_iff`: identification with Mathlib's
  `AbsolutelyContinuousOnInterval` on compact intervals.
- `MeasureTheory.AbsolutelyContinuousOn.mono`,
  `MeasureTheory.AbsolutelyContinuousOn.uniformContinuousOn`,
  `MeasureTheory.AbsolutelyContinuousOn.locallyAbsolutelyContinuousOn`,
  `MeasureTheory.locallyAbsolutelyContinuousOn_iff_forall_isCompact`: monotonicity, uniform
  continuity, and the compact-subset characterization of local absolute continuity on intervals.
- Algebraic closure and Lipschitz composition lemmas for `AbsolutelyContinuousOn` and
  `LocallyAbsolutelyContinuousOn`, plus
  `MeasureTheory.LocallyAbsolutelyContinuousOn.locallyIntegrableOn_deriv`.
- `MeasureTheory.absolutelyContinuousOn_id`,
  `MeasureTheory.locallyAbsolutelyContinuousOn_sq_univ`,
  `MeasureTheory.not_absolutelyContinuousOn_sq_univ`: non-vacuity and separation benchmarks
  showing $x \mapsto x$ is globally AC on $\mathbb{R}$, whereas $x \mapsto x^2$ is locally AC on
  $\mathbb{R}$ without being globally AC on $\mathbb{R}$.

## References

* Gourav Banerjee, *Necessary And Sufficient Characterization Of Absolutely Continuous Functions
  Defined Over Unbounded Intervals*, arXiv:2510.20843 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology Metric Function
open scoped NNReal

namespace MeasureTheory

section GlobalAbsoluteContinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- A function $f \colon \mathbb{R} \to X$ is *globally absolutely continuous on $S$* if for every
$\varepsilon > 0$ there exists $\delta > 0$ such that for every finite family of pairs
$(a_i, b_i) \in S \times S$ ($i < n$) whose half-open intervals $\mathrm{uIoc}(a_i, b_i)$ are
pairwise disjoint and satisfy $\sum_{i < n} \mathrm{dist}(a_i, b_i) < \delta$, one has
$\sum_{i < n} \mathrm{dist}(f(a_i), f(b_i)) < \varepsilon$. -/
def AbsolutelyContinuousOn (f : ℝ → X) (S : Set ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
    (∀ i < n, a i ∈ S ∧ b i ∈ S) →
    Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.uIoc (a i) (b i)) →
    ∑ i ∈ Finset.range n, dist (a i) (b i) < δ →
    ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε

/-- Definitional equality for `MeasureTheory.AbsolutelyContinuousOn`. -/
theorem absolutelyContinuousOn_def (f : ℝ → X) (S : Set ℝ) :
    AbsolutelyContinuousOn f S =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
        (∀ i < n, a i ∈ S ∧ b i ∈ S) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.uIoc (a i) (b i)) →
        ∑ i ∈ Finset.range n, dist (a i) (b i) < δ →
        ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε) :=
  rfl

/-- Definitional characterization of `MeasureTheory.AbsolutelyContinuousOn`. -/
@[grind =]
theorem absolutelyContinuousOn_iff {f : ℝ → X} {S : Set ℝ} :
    AbsolutelyContinuousOn f S ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
        (∀ i < n, a i ∈ S ∧ b i ∈ S) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.uIoc (a i) (b i)) →
        ∑ i ∈ Finset.range n, dist (a i) (b i) < δ →
        ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε :=
  Iff.rfl

private lemma pairwiseDisjoint_Ioc_of_pairwiseDisjoint_Ioo {s : Set ℕ} {a b : ℕ → ℝ}
    (hdisj : s.PairwiseDisjoint (fun i ↦ Ioo (a i) (b i))) :
    s.PairwiseDisjoint (fun i ↦ Ioc (a i) (b i)) := by
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hy : (max (a i) (a j) + x) / 2 ∈ Ioo (a i) (b i) ∩ Ioo (a j) (b j) := by
    have ha_lt : max (a i) (a j) < x := max_lt hxi.1 hxj.1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [le_max_left (a i) (a j)]
    · linarith [hxi.2]
    · linarith [le_max_right (a i) (a j)]
    · linarith [hxj.2]
  exact Set.disjoint_left.mp (hdisj hi hj hij) hy.1 hy.2

/-- Strict open-interval characterization of `MeasureTheory.AbsolutelyContinuousOn`: it suffices
to test finite collections of pairwise disjoint non-degenerate open intervals `(a i, b i)` with
`a i < b i` and endpoints in `S`. -/
theorem absolutelyContinuousOn_iff_strict_Ioo {f : ℝ → X} {S : Set ℝ} :
    AbsolutelyContinuousOn f S ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
        (∀ i < n, a i < b i ∧ a i ∈ S ∧ b i ∈ S) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (a i) (b i)) →
        ∑ i ∈ Finset.range n, (b i - a i) < δ →
        ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
    have hdisj_uIoc :
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.uIoc (a i) (b i)) := by
      have hIoc := pairwiseDisjoint_Ioc_of_pairwiseDisjoint_Ioo hdisj
      intro i hi j hj hij
      have h1 := hab i (Finset.mem_range.mp hi)
      have h2 := hab j (Finset.mem_range.mp hj)
      have hd := hIoc hi hj hij
      dsimp only [Function.onFun] at hd ⊢
      rwa [uIoc_of_le h1.1.le, uIoc_of_le h2.1.le]
    have hdist_eq :
        ∑ i ∈ Finset.range n, dist (a i) (b i) = ∑ i ∈ Finset.range n, (b i - a i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (hab i (Finset.mem_range.mp hi)).1.le)]
    exact h n a b (fun i hi ↦ (hab i hi).2) hdisj_uIoc (hdist_eq ▸ hsum)
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
    let s : Finset ℕ := (Finset.range n).filter (fun i ↦ a i ≠ b i)
    let e := s.orderIsoOfFin rfl
    let idx : ℕ → ℕ := fun k ↦ if hk : k < s.card then (e ⟨k, hk⟩).val else 0
    let a' : ℕ → ℝ := fun k ↦ min (a (idx k)) (b (idx k))
    let b' : ℕ → ℝ := fun k ↦ max (a (idx k)) (b (idx k))
    have hidx_eq : ∀ (k : ℕ) (hk : k < s.card), idx k = (e ⟨k, hk⟩).val := fun k hk ↦ by
      simp [idx, hk]
    have hidx_mem : ∀ k < s.card, idx k ∈ s := fun k hk ↦ by
      rw [hidx_eq k hk]
      exact (e ⟨k, hk⟩).property
    have hab' : ∀ k < s.card, a' k < b' k ∧ a' k ∈ S ∧ b' k ∈ S := by
      intro k hk
      have hmem := Finset.mem_filter.mp (hidx_mem k hk)
      have hin := Finset.mem_range.mp hmem.1
      have hne : a (idx k) ≠ b (idx k) := hmem.2
      refine ⟨lt_of_le_of_ne min_le_max ?_, ?_, ?_⟩
      · intro heq
        rcases le_total (a (idx k)) (b (idx k)) with hle | hle
        · simp only [a', b', min_eq_left hle, max_eq_right hle] at heq; exact hne heq
        · simp only [a', b', min_eq_right hle, max_eq_left hle] at heq; exact hne heq.symm
      · rcases le_total (a (idx k)) (b (idx k)) with hle | hle
        · dsimp only [a']; rw [min_eq_left hle]; exact (hab (idx k) hin).1
        · dsimp only [a']; rw [min_eq_right hle]; exact (hab (idx k) hin).2
      · rcases le_total (a (idx k)) (b (idx k)) with hle | hle
        · dsimp only [b']; rw [max_eq_right hle]; exact (hab (idx k) hin).2
        · dsimp only [b']; rw [max_eq_left hle]; exact (hab (idx k) hin).1
    have hdisj' :
        Set.PairwiseDisjoint (↑(Finset.range s.card) : Set ℕ) (fun k ↦ Set.Ioo (a' k) (b' k)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk₁' : k₁ < s.card := Finset.mem_range.mp hk₁
      have hk₂' : k₂ < s.card := Finset.mem_range.mp hk₂
      have hm₁ := Finset.mem_filter.mp (hidx_mem k₁ hk₁')
      have hm₂ := Finset.mem_filter.mp (hidx_mem k₂ hk₂')
      have hidx_ne : idx k₁ ≠ idx k₂ := by
        intro heq
        apply hne
        have he1 : e ⟨k₁, hk₁'⟩ = e ⟨k₂, hk₂'⟩ := by
          apply Subtype.ext
          rw [hidx_eq k₁ hk₁', hidx_eq k₂ hk₂'] at heq
          exact heq
        exact congrArg Fin.val (e.injective he1)
      have hu := hdisj (Finset.mem_coe.mpr hm₁.1) (Finset.mem_coe.mpr hm₂.1) hidx_ne
      exact hu.mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
    have hsum_len :
        ∑ k ∈ Finset.range s.card, (b' k - a' k) = ∑ i ∈ Finset.range n, dist (a i) (b i) := by
      have hstep : ∀ k ∈ Finset.range s.card,
          b' k - a' k = dist (a (idx k)) (b (idx k)) := fun k _ ↦ by
        simp only [b', a', max_sub_min_eq_abs', Real.dist_eq]
      rw [Finset.sum_congr rfl hstep]
      have hfin : ∑ k ∈ Finset.range s.card, dist (a (idx k)) (b (idx k)) =
          ∑ i ∈ s, dist (a i) (b i) := by
        rw [← Finset.sum_coe_sort s (fun i ↦ dist (a i) (b i)),
          ← Equiv.sum_comp e.toEquiv, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [idx, Finset.mem_range.mp hk]
      rw [hfin]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi his ↦ by
        have heq : a i = b i := by
          by_contra hne
          exact his (Finset.mem_filter.mpr ⟨hi, hne⟩)
        simp [heq]
    have hsum_dist :
        ∑ k ∈ Finset.range s.card, dist (f (a' k)) (f (b' k)) =
          ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) := by
      have hstep : ∀ k ∈ Finset.range s.card,
          dist (f (a' k)) (f (b' k)) = dist (f (a (idx k))) (f (b (idx k))) := fun k _ ↦ by
        rcases le_total (a (idx k)) (b (idx k)) with hle | hle
        · simp only [a', b', min_eq_left hle, max_eq_right hle]
        · simp only [a', b', min_eq_right hle, max_eq_left hle, dist_comm]
      rw [Finset.sum_congr rfl hstep]
      have hfin : ∑ k ∈ Finset.range s.card, dist (f (a (idx k))) (f (b (idx k))) =
          ∑ i ∈ s, dist (f (a i)) (f (b i)) := by
        rw [← Finset.sum_coe_sort s (fun i ↦ dist (f (a i)) (f (b i))),
          ← Equiv.sum_comp e.toEquiv, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [idx, Finset.mem_range.mp hk]
      rw [hfin]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi his ↦ by
        have heq : a i = b i := by
          by_contra hne
          exact his (Finset.mem_filter.mpr ⟨hi, hne⟩)
        simp [heq]
    rw [← hsum_dist]
    exact h s.card a' b' hab' hdisj' (hsum_len ▸ hsum)

/-- Open-interval characterization of `MeasureTheory.AbsolutelyContinuousOn` for ordered
endpoints `a i ≤ b i`. -/
theorem absolutelyContinuousOn_iff_Ioo {f : ℝ → X} {S : Set ℝ} :
    AbsolutelyContinuousOn f S ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
        (∀ i < n, a i ≤ b i ∧ a i ∈ S ∧ b i ∈ S) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (a i) (b i)) →
        ∑ i ∈ Finset.range n, (b i - a i) < δ →
        ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := absolutelyContinuousOn_iff_strict_Ioo.mp hf ε hε
    refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
    let s : Finset ℕ := (Finset.range n).filter (fun i ↦ a i < b i)
    let e := s.orderIsoOfFin rfl
    let idx : ℕ → ℕ := fun k ↦ if hk : k < s.card then (e ⟨k, hk⟩).val else 0
    let a' : ℕ → ℝ := fun k ↦ a (idx k)
    let b' : ℕ → ℝ := fun k ↦ b (idx k)
    have hidx_eq : ∀ (k : ℕ) (hk : k < s.card), idx k = (e ⟨k, hk⟩).val := fun k hk ↦ by
      simp [idx, hk]
    have hidx_mem : ∀ k < s.card, idx k ∈ s := fun k hk ↦ by
      rw [hidx_eq k hk]
      exact (e ⟨k, hk⟩).property
    have hab' : ∀ k < s.card, a' k < b' k ∧ a' k ∈ S ∧ b' k ∈ S := fun k hk ↦ by
      have hm := Finset.mem_filter.mp (hidx_mem k hk)
      exact ⟨hm.2, (hab (idx k) (Finset.mem_range.mp hm.1)).2⟩
    have hdisj' :
        Set.PairwiseDisjoint (↑(Finset.range s.card) : Set ℕ) (fun k ↦ Set.Ioo (a' k) (b' k)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk₁' := Finset.mem_range.mp hk₁
      have hk₂' := Finset.mem_range.mp hk₂
      have hm₁ := Finset.mem_filter.mp (hidx_mem k₁ hk₁')
      have hm₂ := Finset.mem_filter.mp (hidx_mem k₂ hk₂')
      have hidx_ne : idx k₁ ≠ idx k₂ := by
        intro heq
        apply hne
        have he1 : e ⟨k₁, hk₁'⟩ = e ⟨k₂, hk₂'⟩ := by
          apply Subtype.ext
          rw [hidx_eq k₁ hk₁', hidx_eq k₂ hk₂'] at heq
          exact heq
        exact congrArg Fin.val (e.injective he1)
      exact hdisj (Finset.mem_coe.mpr hm₁.1) (Finset.mem_coe.mpr hm₂.1) hidx_ne
    have hsum_len :
        ∑ k ∈ Finset.range s.card, (b' k - a' k) = ∑ i ∈ Finset.range n, (b i - a i) := by
      have hfin : ∑ k ∈ Finset.range s.card, (b' k - a' k) = ∑ i ∈ s, (b i - a i) := by
        rw [← Finset.sum_coe_sort s (fun i ↦ b i - a i),
          ← Equiv.sum_comp e.toEquiv, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [a', b', idx, Finset.mem_range.mp hk]
      rw [hfin]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi his ↦ by
        have hle := (hab i (Finset.mem_range.mp hi)).1
        have heq : a i = b i := le_antisymm hle (not_lt.mp fun hlt ↦
          his (Finset.mem_filter.mpr ⟨hi, hlt⟩))
        simp [heq]
    have hsum_dist :
        ∑ k ∈ Finset.range s.card, dist (f (a' k)) (f (b' k)) =
          ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) := by
      have hfin : ∑ k ∈ Finset.range s.card, dist (f (a' k)) (f (b' k)) =
          ∑ i ∈ s, dist (f (a i)) (f (b i)) := by
        rw [← Finset.sum_coe_sort s (fun i ↦ dist (f (a i)) (f (b i))),
          ← Equiv.sum_comp e.toEquiv, Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [a', b', idx, Finset.mem_range.mp hk]
      rw [hfin]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi his ↦ by
        have hle := (hab i (Finset.mem_range.mp hi)).1
        have heq : a i = b i := le_antisymm hle (not_lt.mp fun hlt ↦
          his (Finset.mem_filter.mpr ⟨hi, hlt⟩))
        simp [heq]
    rw [← hsum_dist]
    exact h s.card a' b' hab' hdisj' (hsum_len ▸ hsum)
  · intro hf
    rw [absolutelyContinuousOn_iff_strict_Ioo]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun n a b hab hdisj hsum ↦
      h n a b (fun i hi ↦ ⟨(hab i hi).1.le, (hab i hi).2⟩) hdisj hsum⟩

/-- Countable (`ℕ`-indexed) consequence of global absolute continuity on pairwise disjoint open
intervals `(a i, b i)` with endpoints in `S`. -/
theorem AbsolutelyContinuousOn.tsum_dist_le_of_pairwiseDisjoint_Ioo {f : ℝ → X} {S : Set ℝ}
    {ε δ : ℝ}
    (hδ : ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∀ i < n, a i ≤ b i ∧ a i ∈ S ∧ b i ∈ S) →
      Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (a i) (b i)) →
      ∑ i ∈ Finset.range n, (b i - a i) < δ →
      ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) < ε)
    {a b : ℕ → ℝ} (hab : ∀ i, a i ≤ b i ∧ a i ∈ S ∧ b i ∈ S)
    (hdisj : Pairwise (Disjoint on fun i : ℕ ↦ Set.Ioo (a i) (b i)))
    (hsumm : Summable (fun i ↦ b i - a i)) (hsum_lt : ∑' i, (b i - a i) < δ) :
    Summable (fun i ↦ dist (f (a i)) (f (b i))) ∧
      ∑' i, dist (f (a i)) (f (b i)) ≤ ε := by
  have hbound : ∀ n : ℕ, ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) ≤ ε := fun n ↦ by
    have hle : ∑ i ∈ Finset.range n, (b i - a i) ≤ ∑' i, (b i - a i) :=
      hsumm.sum_le_tsum (Finset.range n) (fun i _ ↦ sub_nonneg.mpr (hab i).1)
    exact (hδ n a b (fun i _ ↦ hab i) (hdisj.set_pairwise _) (hle.trans_lt hsum_lt)).le
  exact ⟨summable_of_sum_range_le (fun _ ↦ dist_nonneg) hbound,
    Real.tsum_le_of_sum_range_le (fun _ ↦ dist_nonneg) hbound⟩

/-- Countable open-interval characterization of `MeasureTheory.AbsolutelyContinuousOn`. -/
theorem absolutelyContinuousOn_iff_tsum_Ioo {f : ℝ → X} {S : Set ℝ} :
    AbsolutelyContinuousOn f S ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (a b : ℕ → ℝ),
        (∀ i, a i ≤ b i ∧ a i ∈ S ∧ b i ∈ S) →
        Pairwise (Disjoint on fun i : ℕ ↦ Set.Ioo (a i) (b i)) →
        Summable (fun i ↦ b i - a i) →
        ∑' i, (b i - a i) < δ →
        Summable (fun i ↦ dist (f (a i)) (f (b i))) ∧
          ∑' i, dist (f (a i)) (f (b i)) < ε := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := (absolutelyContinuousOn_iff_Ioo.mp hf) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun a b hab hdisj hsumm hsum_lt ↦ ?_⟩
    have hres := AbsolutelyContinuousOn.tsum_dist_le_of_pairwiseDisjoint_Ioo h hab hdisj
      hsumm hsum_lt
    exact ⟨hres.1, hres.2.trans_lt (half_lt_self hε)⟩
  · intro hf
    rw [absolutelyContinuousOn_iff_Ioo]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hε
    · let a' : ℕ → ℝ := fun i ↦ if i < n then a i else a 0
      let b' : ℕ → ℝ := fun i ↦ if i < n then b i else a 0
      have ha0 : a 0 ∈ S := (hab 0 hn).2.1
      have hab' : ∀ i, a' i ≤ b' i ∧ a' i ∈ S ∧ b' i ∈ S := fun i ↦ by
        by_cases hi : i < n
        · simp only [a', b', hi, ↓reduceIte]; exact hab i hi
        · simp only [a', b', hi, ↓reduceIte]; exact ⟨le_rfl, ha0, ha0⟩
      have hdisj' : Pairwise (Disjoint on fun i : ℕ ↦ Set.Ioo (a' i) (b' i)) := by
        intro i j hij
        by_cases hi : i < n
        · by_cases hj : j < n
          · simpa only [Function.onFun, a', b', hi, hj, ↓reduceIte] using
              hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hij
          · simp [Function.onFun, a', b', hj]
        · simp [Function.onFun, a', b', hi]
      have hsupp_len : ∀ i ∉ Finset.range n, b' i - a' i = 0 := fun i hi ↦ by
        simp only [Finset.mem_range] at hi
        simp [a', b', hi]
      have hsupp_dist : ∀ i ∉ Finset.range n, dist (f (a' i)) (f (b' i)) = 0 := fun i hi ↦ by
        simp only [Finset.mem_range] at hi
        simp [a', b', hi]
      have hsumm' : Summable (fun i ↦ b' i - a' i) :=
        summable_of_ne_finset_zero hsupp_len
      have hsum_eq : ∑' i, (b' i - a' i) = ∑ i ∈ Finset.range n, (b i - a i) := by
        rw [tsum_eq_sum hsupp_len]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [a', b', Finset.mem_range.mp hi]
      have htsum_eq : ∑' i, dist (f (a' i)) (f (b' i)) =
          ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) := by
        rw [tsum_eq_sum hsupp_dist]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [a', b', Finset.mem_range.mp hi]
      rw [← htsum_eq]
      exact (h a' b' hab' hdisj' hsumm' (hsum_eq ▸ hsum)).2

/-- On a compact interval `Set.uIcc a b`, global absolute continuity coincides with Mathlib's
`AbsolutelyContinuousOnInterval`. -/
@[simp]
theorem absolutelyContinuousOn_uIcc_iff {f : ℝ → X} {a b : ℝ} :
    AbsolutelyContinuousOn f (Set.uIcc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOn_iff, absolutelyContinuousOnInterval_iff]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun E hE hsum ↦ ?_⟩
    exact h E.1 (fun i ↦ (E.2 i).1) (fun i ↦ (E.2 i).2)
      (fun i hi ↦ hE.1 i (Finset.mem_range.mpr hi)) hE.2 hsum
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun n x y hxy hdisj hsum ↦ ?_⟩
    exact h (n, fun i ↦ (x i, y i)) ⟨fun i hi ↦ hxy i (Finset.mem_range.mp hi), hdisj⟩ hsum

/-- On an ordered compact interval `Set.Icc a b` (`a ≤ b`), global absolute continuity coincides
with `AbsolutelyContinuousOnInterval`. -/
theorem absolutelyContinuousOn_Icc_iff {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOn f (Set.Icc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  simpa only [uIcc_of_le hab] using absolutelyContinuousOn_uIcc_iff (f := f) (a := a) (b := b)

/-- Antitonicity of `MeasureTheory.AbsolutelyContinuousOn` in the domain `S`. -/
theorem AbsolutelyContinuousOn.mono {f : ℝ → X} {S T : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) (hTS : T ⊆ S) :
    AbsolutelyContinuousOn f T := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  exact ⟨δ, hδ, fun n a b hab hdisj hsum ↦
    h n a b (fun i hi ↦ ⟨hTS (hab i hi).1, hTS (hab i hi).2⟩) hdisj hsum⟩

/-- Congruence of `MeasureTheory.AbsolutelyContinuousOn` under pointwise equality on `S`. -/
theorem AbsolutelyContinuousOn.congr {f g : ℝ → X} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) (hfg : Set.EqOn f g S) :
    AbsolutelyContinuousOn g S := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
  have hsum_eq : ∑ i ∈ Finset.range n, dist (g (a i)) (g (b i)) =
      ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := hab i (Finset.mem_range.mp hi)
      rw [hfg hi'.1, hfg hi'.2]
  rw [hsum_eq]
  exact h n a b hab hdisj hsum

/-- Congruence equivalence for `MeasureTheory.AbsolutelyContinuousOn`. -/
theorem absolutelyContinuousOn_congr {f g : ℝ → X} {S : Set ℝ} (hfg : Set.EqOn f g S) :
    AbsolutelyContinuousOn f S ↔ AbsolutelyContinuousOn g S :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Every function is globally absolutely continuous on the empty set. -/
@[simp]
theorem absolutelyContinuousOn_empty (f : ℝ → X) :
    AbsolutelyContinuousOn f ∅ := fun ε hε ↦ by
  refine ⟨1, one_pos, fun n a b hab _ _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hε
  · exact absurd (hab 0 hn).1 (Set.notMem_empty _)

/-- Every function is globally absolutely continuous on any subsingleton set. -/
theorem AbsolutelyContinuousOn.of_subsingleton {f : ℝ → X} {S : Set ℝ} (hS : S.Subsingleton) :
    AbsolutelyContinuousOn f S := fun ε hε ↦ by
  refine ⟨1, one_pos, fun n a b hab _ _ ↦ ?_⟩
  have hzero : ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := hab i (Finset.mem_range.mp hi)
      rw [hS hi'.1 hi'.2, dist_self]
  simpa [hzero] using hε

/-- Every globally absolutely continuous function on `S` is uniformly continuous on `S`. -/
theorem AbsolutelyContinuousOn.uniformContinuousOn {f : ℝ → X} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) :
    UniformContinuousOn f S := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 1) : Set ℕ)
      (fun _ ↦ Set.uIoc x y) := by
    rw [Finset.range_one, Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton 0 _
  have hres := h 1 (fun _ ↦ x) (fun _ ↦ y) (fun _ _ ↦ ⟨hx, hy⟩) hdisj
    (by simpa [dist_comm] using hxy)
  simpa using hres

/-- Every globally absolutely continuous function on `S` is continuous on `S`. -/
theorem AbsolutelyContinuousOn.continuousOn {f : ℝ → X} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) :
    ContinuousOn f S :=
  hf.uniformContinuousOn.continuousOn

/-- Global absolute continuity on `S` implies local absolute continuity on `S`. -/
theorem AbsolutelyContinuousOn.locallyAbsolutelyContinuousOn {f : ℝ → X} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) :
    LocallyAbsolutelyContinuousOn f S := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro _ _ hab hsub
  exact (absolutelyContinuousOn_Icc_iff hab).mp (hf.mono hsub)

/-- A function Lipschitz on `S` is globally absolutely continuous on `S`. -/
theorem _root_.LipschitzOnWith.absolutelyContinuousOn {f : ℝ → X} {K : ℝ≥0} {S : Set ℝ}
    (hf : LipschitzOnWith K f S) :
    AbsolutelyContinuousOn f S := fun ε hε ↦ by
  refine ⟨ε / ((K : ℝ) + 1), by positivity, fun n a b hab _ hsum ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ) * dist (a i) (b i) :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi' := hab i (Finset.mem_range.mp hi)
          exact hf.dist_le_mul _ hi'.1 _ hi'.2
    _ = (K : ℝ) * ∑ i ∈ Finset.range n, dist (a i) (b i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := by gcongr
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by gcongr; linarith
    _ = ε := by field

/-- A globally Lipschitz function is globally absolutely continuous on every `S : Set ℝ`. -/
theorem _root_.LipschitzWith.absolutelyContinuousOn {f : ℝ → X} {K : ℝ≥0}
    (hf : LipschitzWith K f) (S : Set ℝ) :
    AbsolutelyContinuousOn f S :=
  hf.lipschitzOnWith.absolutelyContinuousOn

/-- Post-composition with a function Lipschitz on `t` preserves global absolute continuity when
`g` maps `S` into `t`. -/
theorem _root_.LipschitzOnWith.comp_absolutelyContinuousOn {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} {t : Set X} (hf : LipschitzOnWith K f t)
    {g : ℝ → X} {S : Set ℝ} (hg_maps : Set.MapsTo g S t) (hg : AbsolutelyContinuousOn g S) :
    AbsolutelyContinuousOn (f ∘ g) S := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hg (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist (f (g (a i))) (f (g (b i)))
      ≤ ∑ i ∈ Finset.range n, (K : ℝ) * dist (g (a i)) (g (b i)) :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi' := hab i (Finset.mem_range.mp hi)
          exact hf.dist_le_mul _ (hg_maps hi'.1) _ (hg_maps hi'.2)
    _ = (K : ℝ) * ∑ i ∈ Finset.range n, dist (g (a i)) (g (b i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := by
        gcongr; exact (h n a b hab hdisj hsum).le
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by gcongr; linarith
    _ = ε := by field

/-- Post-composition with a globally Lipschitz function preserves global absolute continuity. -/
theorem _root_.LipschitzWith.comp_absolutelyContinuousOn {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) {g : ℝ → X} {S : Set ℝ}
    (hg : AbsolutelyContinuousOn g S) :
    AbsolutelyContinuousOn (f ∘ g) S :=
  hf.lipschitzOnWith.comp_absolutelyContinuousOn (Set.mapsTo_univ g S) hg

/-- Every constant function is globally absolutely continuous on any `S : Set ℝ`. -/
@[simp]
theorem absolutelyContinuousOn_const (c : X) (S : Set ℝ) :
    AbsolutelyContinuousOn (fun _ : ℝ ↦ c) S :=
  (LipschitzWith.const c).absolutelyContinuousOn S

section AlgebraicClosure

variable {F : Type*} [SeminormedAddCommGroup F]

/-- Global absolute continuity is closed under pointwise addition. -/
@[to_fun]
theorem AbsolutelyContinuousOn.add {f g : ℝ → F} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) (hg : AbsolutelyContinuousOn g S) :
    AbsolutelyContinuousOn (f + g) S := fun ε hε ↦ by
  obtain ⟨δ₁, hδ₁, hfδ⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hgδ⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n a b hab hdisj hsum ↦ ?_⟩
  have h1 := hfδ n a b hab hdisj (hsum.trans_le (min_le_left _ _))
  have h2 := hgδ n a b hab hdisj (hsum.trans_le (min_le_right _ _))
  calc
    ∑ i ∈ Finset.range n, dist ((f + g) (a i)) ((f + g) (b i))
      ≤ ∑ i ∈ Finset.range n, (dist (f (a i)) (f (b i)) + dist (g (a i)) (g (b i))) :=
        Finset.sum_le_sum fun i _ ↦ dist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) +
          ∑ i ∈ Finset.range n, dist (g (a i)) (g (b i)) := Finset.sum_add_distrib
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Global absolute continuity is closed under pointwise negation. -/
@[to_fun]
theorem AbsolutelyContinuousOn.neg {f : ℝ → F} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) :
    AbsolutelyContinuousOn (-f) S := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using h n a b hab hdisj hsum

/-- Global absolute continuity is closed under pointwise subtraction. -/
@[to_fun]
theorem AbsolutelyContinuousOn.sub {f g : ℝ → F} {S : Set ℝ}
    (hf : AbsolutelyContinuousOn f S) (hg : AbsolutelyContinuousOn g S) :
    AbsolutelyContinuousOn (f - g) S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Global absolute continuity is closed under scalar multiplication by a constant. -/
theorem AbsolutelyContinuousOn.const_smul {M : Type*} [SeminormedRing M] [Module M F]
    [NormSMulClass M F] {f : ℝ → F} {S : Set ℝ} (c : M) (hf : AbsolutelyContinuousOn f S) :
    AbsolutelyContinuousOn (fun x ↦ c • f x) S := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hf (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist (c • f (a i)) (c • f (b i))
      ≤ ∑ i ∈ Finset.range n, ‖c‖ * dist (f (a i)) (f (b i)) :=
        Finset.sum_le_sum fun i _ ↦ (dist_smul₀ c (f (a i)) (f (b i))).le
    _ = ‖c‖ * ∑ i ∈ Finset.range n, dist (f (a i)) (f (b i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖c‖ * (ε / (‖c‖ + 1)) := by
        gcongr; exact (h n a b hab hdisj hsum).le
    _ < (‖c‖ + 1) * (ε / (‖c‖ + 1)) := by gcongr; linarith
    _ = ε := by field

/-- Global absolute continuity is closed under multiplication by a real constant. -/
theorem AbsolutelyContinuousOn.const_mul {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ)
    (hf : AbsolutelyContinuousOn f S) :
    AbsolutelyContinuousOn (fun x ↦ c * f x) S :=
  hf.const_smul c

end AlgebraicClosure

end GlobalAbsoluteContinuity

section LocalAbsoluteContinuityExtensions

variable {X : Type*} [PseudoMetricSpace X]

/-- On `Set.uIcc a b`, `MeasureTheory.LocallyAbsolutelyContinuousOn` coincides with
`AbsolutelyContinuousOnInterval`. -/
theorem locallyAbsolutelyContinuousOn_uIcc_iff {f : ℝ → X} {a b : ℝ} :
    LocallyAbsolutelyContinuousOn f (Set.uIcc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  rw [locallyAbsolutelyContinuousOn_iff]
  constructor
  · intro hf
    rcases le_total a b with hab | hba
    · exact hf hab (by rw [uIcc_of_le hab])
    · exact (hf hba (by rw [uIcc_comm, uIcc_of_le hba])).symm
  · intro hf c d hcd hsub
    exact hf.mono (by rwa [uIcc_of_le hcd])

/-- On `Set.Icc a b` (`a ≤ b`), `MeasureTheory.LocallyAbsolutelyContinuousOn` coincides with
`AbsolutelyContinuousOnInterval`. -/
theorem locallyAbsolutelyContinuousOn_Icc_iff {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    LocallyAbsolutelyContinuousOn f (Set.Icc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  simpa only [uIcc_of_le hab] using
    locallyAbsolutelyContinuousOn_uIcc_iff (f := f) (a := a) (b := b)

/-- Compact-subset characterization of `MeasureTheory.LocallyAbsolutelyContinuousOn` on an
order-connected subset (an interval) `I ⊆ ℝ`: `f` is locally absolutely continuous on `I` if and
only if `f` is globally absolutely continuous on every compact subset `K ⊆ I`. -/
theorem locallyAbsolutelyContinuousOn_iff_forall_isCompact {f : ℝ → X} {I : Set ℝ}
    (hI : I.OrdConnected) :
    LocallyAbsolutelyContinuousOn f I ↔
      ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K := by
  rw [locallyAbsolutelyContinuousOn_iff]
  constructor
  · intro hf K hK hKI
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact absolutelyContinuousOn_empty f
    · have ha : sInf K ∈ K := IsCompact.sInf_mem hK hKne
      have hb : sSup K ∈ K := IsCompact.sSup_mem hK hKne
      have hab : sInf K ≤ sSup K := csInf_le hK.bddBelow hb
      have hKsub : K ⊆ Set.Icc (sInf K) (sSup K) := fun x hx ↦
        ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
      have hIsub : Set.Icc (sInf K) (sSup K) ⊆ I := hI.out (hKI ha) (hKI hb)
      exact ((absolutelyContinuousOn_Icc_iff hab).mpr (hf hab hIsub)).mono hKsub
  · intro h a b hab hsub
    exact (absolutelyContinuousOn_Icc_iff hab).mp (h isCompact_Icc hsub)

/-- Congruence of `MeasureTheory.LocallyAbsolutelyContinuousOn` under pointwise equality on `S`. -/
theorem LocallyAbsolutelyContinuousOn.congr {f g : ℝ → X} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) (hfg : Set.EqOn f g S) :
    LocallyAbsolutelyContinuousOn g S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf ⊢
  intro a b hab hsub
  exact (hf hab hsub).congr (hfg.mono (by rwa [uIcc_of_le hab]))

/-- Congruence equivalence for `MeasureTheory.LocallyAbsolutelyContinuousOn`. -/
theorem locallyAbsolutelyContinuousOn_congr {f g : ℝ → X} {S : Set ℝ} (hfg : Set.EqOn f g S) :
    LocallyAbsolutelyContinuousOn f S ↔ LocallyAbsolutelyContinuousOn g S :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Every function is locally absolutely continuous on the empty set. -/
theorem locallyAbsolutelyContinuousOn_empty (f : ℝ → X) :
    LocallyAbsolutelyContinuousOn f ∅ :=
  (absolutelyContinuousOn_empty f).locallyAbsolutelyContinuousOn

/-- Every function is locally absolutely continuous on any subsingleton set. -/
theorem LocallyAbsolutelyContinuousOn.of_subsingleton {f : ℝ → X} {S : Set ℝ}
    (hS : S.Subsingleton) :
    LocallyAbsolutelyContinuousOn f S :=
  (AbsolutelyContinuousOn.of_subsingleton hS).locallyAbsolutelyContinuousOn

/-- A function Lipschitz on `S` is locally absolutely continuous on `S`. -/
theorem _root_.LipschitzOnWith.locallyAbsolutelyContinuousOn {f : ℝ → X} {K : ℝ≥0} {S : Set ℝ}
    (hf : LipschitzOnWith K f S) :
    LocallyAbsolutelyContinuousOn f S :=
  hf.absolutelyContinuousOn.locallyAbsolutelyContinuousOn

/-- Post-composition with a function Lipschitz on `t` preserves local absolute continuity when `g`
maps `S` into `t`. -/
theorem _root_.LipschitzOnWith.comp_locallyAbsolutelyContinuousOn {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} {t : Set X} (hf : LipschitzOnWith K f t)
    {g : ℝ → X} {S : Set ℝ} (hg_maps : Set.MapsTo g S t)
    (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f ∘ g) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hg ⊢
  intro a b hab hsub
  exact hf.comp_absolutelyContinuousOnInterval
    (hg_maps.mono_left (by rwa [uIcc_of_le hab])) (hg hab hsub)

/-- Post-composition with a globally Lipschitz function preserves local absolute continuity. -/
theorem _root_.LipschitzWith.comp_locallyAbsolutelyContinuousOn {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) {g : ℝ → X} {S : Set ℝ}
    (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f ∘ g) S :=
  hf.lipschitzOnWith.comp_locallyAbsolutelyContinuousOn (Set.mapsTo_univ g S) hg

/-- Every constant function is locally absolutely continuous on any `S : Set ℝ`. -/
theorem locallyAbsolutelyContinuousOn_const (c : X) (S : Set ℝ) :
    LocallyAbsolutelyContinuousOn (fun _ : ℝ ↦ c) S :=
  (LipschitzWith.const c).locallyAbsolutelyContinuousOn S

section LocalAlgebraicClosure

variable {F : Type*} [SeminormedAddCommGroup F]

/-- Local absolute continuity is closed under pointwise addition. -/
@[to_fun]
theorem LocallyAbsolutelyContinuousOn.add {f g : ℝ → F} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f + g) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf hg ⊢
  intro _ _ hab hsub
  exact (hf hab hsub).add (hg hab hsub)

/-- Local absolute continuity is closed under pointwise negation. -/
@[to_fun]
theorem LocallyAbsolutelyContinuousOn.neg {f : ℝ → F} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) :
    LocallyAbsolutelyContinuousOn (-f) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf ⊢
  intro _ _ hab hsub
  exact (hf hab hsub).neg

/-- Local absolute continuity is closed under pointwise subtraction. -/
@[to_fun]
theorem LocallyAbsolutelyContinuousOn.sub {f g : ℝ → F} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f - g) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf hg ⊢
  intro _ _ hab hsub
  exact (hf hab hsub).sub (hg hab hsub)

/-- Local absolute continuity is closed under scalar multiplication by a constant. -/
theorem LocallyAbsolutelyContinuousOn.const_smul {M : Type*} [SeminormedRing M] [Module M F]
    [NormSMulClass M F] {f : ℝ → F} {S : Set ℝ} (c : M) (hf : LocallyAbsolutelyContinuousOn f S) :
    LocallyAbsolutelyContinuousOn (fun x ↦ c • f x) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf ⊢
  intro _ _ hab hsub
  exact (hf hab hsub).const_smul c

/-- Local absolute continuity is closed under multiplication by a real constant. -/
theorem LocallyAbsolutelyContinuousOn.const_mul {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ)
    (hf : LocallyAbsolutelyContinuousOn f S) :
    LocallyAbsolutelyContinuousOn (fun x ↦ c * f x) S :=
  hf.const_smul c

/-- Local absolute continuity is closed under pointwise scalar multiplication. -/
@[to_fun]
theorem LocallyAbsolutelyContinuousOn.smul {M : Type*} [SeminormedRing M] [Module M F]
    [NormSMulClass M F] {f : ℝ → M} {g : ℝ → F} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f • g) S := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf hg ⊢
  intro _ _ hab hsub
  exact (hf hab hsub).smul (hg hab hsub)

/-- Local absolute continuity is closed under pointwise multiplication of real functions. -/
@[to_fun]
theorem LocallyAbsolutelyContinuousOn.mul {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : LocallyAbsolutelyContinuousOn f S) (hg : LocallyAbsolutelyContinuousOn g S) :
    LocallyAbsolutelyContinuousOn (f * g) S :=
  hf.smul hg

end LocalAlgebraicClosure

/-- If `f : ℝ → ℝ` is locally absolutely continuous on an order-connected set `I`, then `deriv f`
is integrable on every compact subset `K ⊆ I`. -/
theorem LocallyAbsolutelyContinuousOn.integrableOn_deriv_of_isCompact {f : ℝ → ℝ} {I K : Set ℝ}
    (hI : I.OrdConnected) (hf : LocallyAbsolutelyContinuousOn f I) (hK : IsCompact K)
    (hKI : K ⊆ I) :
    IntegrableOn (deriv f) K volume := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact integrableOn_empty
  · have ha : sInf K ∈ K := IsCompact.sInf_mem hK hKne
    have hb : sSup K ∈ K := IsCompact.sSup_mem hK hKne
    have hab : sInf K ≤ sSup K := csInf_le hK.bddBelow hb
    have hKsub : K ⊆ Set.Icc (sInf K) (sSup K) := fun x hx ↦
      ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
    have hIsub : Set.Icc (sInf K) (sSup K) ⊆ I := hI.out (hKI ha) (hKI hb)
    rw [locallyAbsolutelyContinuousOn_iff] at hf
    have hint : IntegrableOn (deriv f) (Set.Icc (sInf K) (sSup K)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf hab hIsub).intervalIntegrable_deriv
    exact hint.mono_set hKsub

/-- If `f : ℝ → ℝ` is locally absolutely continuous on an order-connected set `I`, then `deriv f`
is locally integrable on `I`. -/
theorem LocallyAbsolutelyContinuousOn.locallyIntegrableOn_deriv {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : LocallyAbsolutelyContinuousOn f I) :
    LocallyIntegrableOn (deriv f) I volume := by
  rw [locallyAbsolutelyContinuousOn_iff] at hf
  intro x hx
  by_cases hleft : ∃ y ∈ I, y < x
  · obtain ⟨y, hyI, hyx⟩ := hleft
    by_cases hright : ∃ z ∈ I, x < z
    · obtain ⟨z, hzI, hxz⟩ := hright
      have hsub : Set.Icc y z ⊆ I := hI.out hyI hzI
      have hint : IntegrableOn (deriv f) (Set.Icc y z) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (hyx.le.trans hxz.le)).mp
          (hf (hyx.le.trans hxz.le) hsub).intervalIntegrable_deriv
      refine ⟨Set.Icc y z, nhdsWithin_le_nhds (Icc_mem_nhds hyx hxz), hint⟩
    · push Not at hright
      have hsub : Set.Icc y x ⊆ I := hI.out hyI hx
      have hint : IntegrableOn (deriv f) (Set.Icc y x) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hyx.le).mp
          (hf hyx.le hsub).intervalIntegrable_deriv
      have hmem : Set.Icc y x ∈ 𝓝[I] x := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Ioi y, isOpen_Ioi, hyx, fun t ⟨hty, htI⟩ ↦ ⟨hty.le, hright t htI⟩⟩
      exact ⟨Set.Icc y x, hmem, hint⟩
  · push Not at hleft
    by_cases hright : ∃ z ∈ I, x < z
    · obtain ⟨z, hzI, hxz⟩ := hright
      have hsub : Set.Icc x z ⊆ I := hI.out hx hzI
      have hint : IntegrableOn (deriv f) (Set.Icc x z) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hxz.le).mp
          (hf hxz.le hsub).intervalIntegrable_deriv
      have hmem : Set.Icc x z ∈ 𝓝[I] x := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio z, isOpen_Iio, hxz, fun t ⟨htz, htI⟩ ↦ ⟨hleft t htI, htz.le⟩⟩
      exact ⟨Set.Icc x z, hmem, hint⟩
    · push Not at hright
      have hIeq : I = {x} := Set.Subset.antisymm
        (fun t ht ↦ le_antisymm (hright t ht) (hleft t ht))
        (Set.singleton_subset_iff.mpr hx)
      refine ⟨{x}, ?_, by simp⟩
      rw [hIeq, mem_nhdsWithin]
      exact ⟨Set.univ, isOpen_univ, mem_univ x, fun _ ht ↦ ht.2⟩

end LocalAbsoluteContinuityExtensions

section Benchmarks

/-- Positive benchmark: the identity map `x ↦ x` is globally absolutely continuous on every
subset `S ⊆ ℝ`. -/
theorem absolutelyContinuousOn_id (S : Set ℝ) :
    AbsolutelyContinuousOn (fun x : ℝ ↦ x) S :=
  LipschitzWith.id.absolutelyContinuousOn S

/-- Positive local benchmark: `x ↦ x ^ 2` is locally absolutely continuous on `ℝ`. -/
theorem locallyAbsolutelyContinuousOn_sq_univ :
    LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ x ^ 2) Set.univ := by
  rw [locallyAbsolutelyContinuousOn_iff]
  intro a b hab _
  exact (contDiff_id.pow 2).contDiffOn.absolutelyContinuousOnInterval

/-- Separation benchmark: `x ↦ x ^ 2` is not globally absolutely continuous on `ℝ` (even though it
is `C^∞` and locally absolutely continuous on `ℝ`). -/
theorem not_absolutelyContinuousOn_sq_univ :
    ¬ AbsolutelyContinuousOn (fun x : ℝ ↦ x ^ 2) Set.univ := by
  intro h
  obtain ⟨δ, hδ, hstep⟩ := h 1 one_pos
  let a : ℝ := 2 / δ
  let b : ℝ := a + δ / 2
  have hba : 0 ≤ b - a := by dsimp only [b]; linarith
  have hdist : dist a b = δ / 2 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hba]
    dsimp only [b]; ring
  have hlt : ∑ _i ∈ Finset.range 1, dist a b < δ := by
    rw [Finset.sum_range_one, hdist]
    linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 1) : Set ℕ) (fun _ ↦ Set.uIoc a b) := by
    rw [Finset.range_one, Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton 0 _
  have hres := hstep 1 (fun _ ↦ a) (fun _ ↦ b) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) hdisj hlt
  rw [Finset.sum_range_one, Real.dist_eq] at hres
  have hsq : b ^ 2 - a ^ 2 = 2 + (δ / 2) ^ 2 := by
    have ha_mul : a * δ = 2 := div_mul_cancel₀ (2 : ℝ) hδ.ne'
    dsimp only [b]
    nlinarith [ha_mul]
  have habs : |a ^ 2 - b ^ 2| = 2 + (δ / 2) ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by rw [hsq]; positivity), hsq]
  linarith [sq_nonneg (δ / 2)]

end Benchmarks

end MeasureTheory
