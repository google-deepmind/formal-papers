/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SubmodularityRatio.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Supermodularity Ratio and Batch Greedy Maximization

This module develops the theory of the supermodularity ratio $\eta_{U, q}(f)$ of a real-valued set
function `f : Finset E → ℝ` and batch greedy subset maximization under standard Lean axioms
(Jagalur-Mohan and Marzouk, 2021): supermodular active pairs
(`Optimization.activeSupermodularPairs`), supermodularity ratio
(`Optimization.supermodularityRatio`), multiplicative lower bound, `[0, 1]` range, antitonicity,
supermodularity equivalence (`Optimization.isSubmodular_neg_iff_one_le_supermodularityRatio`), a
nontrivial fractional witness, batch greedy trajectories (`Optimization.batchGreedyBatch`,
`Optimization.batchGreedyStep`, `Optimization.batchGreedySeq`, `Optimization.batchGreedySet`), and
product approximation bounds (`Optimization.batch_greedy_approx`,
`Optimization.batch_greedy_approx_of_sum_eq`, `Optimization.batch_greedy_approx_sup'`,
`Optimization.batch_greedy_approx_sup'_of_sum_eq`).

## Main declarations

- `Optimization.activeSupermodularPairs`, `Optimization.supermodularityRatio`,
  `Optimization.supermodularityRatio_le_one`,
  `Optimization.supermodularityRatio_mul_sum_marginalReturn_le`,
  `Optimization.supermodularityRatio_nonneg`, `Optimization.supermodularityRatio_anti_set`,
  `Optimization.supermodularityRatio_anti_card`.
- `Optimization.one_le_supermodularityRatio_of_isSubmodular_neg`,
  `Optimization.isSubmodular_neg_iff_one_le_supermodularityRatio_two`,
  `Optimization.isSubmodular_neg_iff_one_le_supermodularityRatio`,
  `Optimization.exists_nontrivial_monotone_supermodularityRatio_eq_half`.
- `Optimization.batch_greedy_defect_le_prod`, `Optimization.batchGreedyBatch`,
  `Optimization.batchGreedyStep`, `Optimization.batchGreedySeq`, `Optimization.batchGreedySet`,
  `Optimization.card_batchGreedySet`, `Optimization.card_batchGreedySet_eq_of_sum_eq`.
- `Optimization.div_mul_sum_marginalReturn_le_batchGreedyBatch`,
  `Optimization.batch_greedy_approx`, `Optimization.batch_greedy_approx_of_sum_eq`,
  `Optimization.batch_greedy_approx_sup'`, `Optimization.batch_greedy_approx_sup'_of_sum_eq`.

## References

* Zheyuan Lai, Michael C. H. Choi, *Information-theoretic coordinate subset and partition
  selection of multivariate Markov chains via submodular optimization*, arXiv:2503.23340 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Supermodular active disjoint pairs and the supermodularity ratio -/

section SupermodularityRatioDefs
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Active disjoint subset pairs `(L, S)` for the supermodularity ratio of `f` with respect to `U`
and cardinality cap `q`: pairs with `L ⊆ U`, `S.card ≤ q`, `Disjoint L S`, and
`∑ x ∈ S, marginalReturn f x L ≠ 0`. -/
noncomputable def activeSupermodularPairs (f : Finset E → ℝ) (U : Finset E) (q : ℕ) :
    Finset (Finset E × Finset E) :=
  {p ∈ U.powerset ×ˢ (Finset.univ : Finset E).powerset |
    p.2.card ≤ q ∧ Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, marginalReturn f x p.1 ≠ 0}

/-- Definitional formula for `Optimization.activeSupermodularPairs`. -/
theorem activeSupermodularPairs_def (f : Finset E → ℝ) (U : Finset E) (q : ℕ) :
    activeSupermodularPairs f U q = {p ∈ U.powerset ×ˢ (Finset.univ : Finset E).powerset |
      p.2.card ≤ q ∧ Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, marginalReturn f x p.1 ≠ 0} := rfl

/-- Membership characterization for `Optimization.activeSupermodularPairs`. -/
@[simp, grind =] theorem mem_activeSupermodularPairs_iff {f : Finset E → ℝ} {U : Finset E} {q : ℕ}
    {p : Finset E × Finset E} : p ∈ activeSupermodularPairs f U q ↔
      p.1 ⊆ U ∧ p.2.card ≤ q ∧ Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, marginalReturn f x p.1 ≠ 0 := by
  simp [activeSupermodularPairs]

/-- The supermodularity ratio $\eta_{U, q}(f)$ of `f : Finset E → ℝ` with respect to `U` and
batch-size cap `q`: the minimum of `contractSetFn f L S / (∑ x ∈ S, marginalReturn f x L)` over
`activeSupermodularPairs f U q`, defaulting to `1` when empty. -/
noncomputable def supermodularityRatio (f : Finset E → ℝ) (U : Finset E) (q : ℕ) : ℝ :=
  if h : (activeSupermodularPairs f U q).Nonempty then
    (activeSupermodularPairs f U q).inf' h
      (fun p ↦ contractSetFn f p.1 p.2 / ∑ x ∈ p.2, marginalReturn f x p.1)
  else 1

/-- Definitional formula for `Optimization.supermodularityRatio`. -/
theorem supermodularityRatio_def (f : Finset E → ℝ) (U : Finset E) (q : ℕ) :
    supermodularityRatio f U q = if h : (activeSupermodularPairs f U q).Nonempty then
      (activeSupermodularPairs f U q).inf' h
        (fun p ↦ contractSetFn f p.1 p.2 / ∑ x ∈ p.2, marginalReturn f x p.1) else 1 := rfl

/-- When `activeSupermodularPairs f U q` is empty, `supermodularityRatio f U q = 1`. -/
theorem supermodularityRatio_of_active_empty {f : Finset E → ℝ} {U : Finset E} {q : ℕ}
    (h : activeSupermodularPairs f U q = ∅) : supermodularityRatio f U q = 1 := by
  simp [supermodularityRatio, h]

/-- Any active pair `(L, S)` upper-bounds `supermodularityRatio f U q` by its gain ratio. -/
theorem supermodularityRatio_le_div_of_mem {f : Finset E → ℝ} {U L S : Finset E} {q : ℕ}
    (h : (L, S) ∈ activeSupermodularPairs f U q) :
    supermodularityRatio f U q ≤ contractSetFn f L S / ∑ x ∈ S, marginalReturn f x L := by
  have hne : (activeSupermodularPairs f U q).Nonempty := ⟨(L, S), h⟩
  simp only [supermodularityRatio_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ h

/-- When active pairs exist, `c ≤ η_{U, q}(f)` iff `c` bounds every active pair's ratio. -/
theorem le_supermodularityRatio_iff_of_nonempty {f : Finset E → ℝ} {U : Finset E} {q : ℕ}
    (hne : (activeSupermodularPairs f U q).Nonempty) {c : ℝ} :
    c ≤ supermodularityRatio f U q ↔ ∀ L S : Finset E, L ⊆ U → S.card ≤ q → Disjoint L S →
      ∑ x ∈ S, marginalReturn f x L ≠ 0 →
        c ≤ contractSetFn f L S / ∑ x ∈ S, marginalReturn f x L := by
  simp only [supermodularityRatio_def, hne, ↓reduceDIte, Finset.le_inf'_iff]
  refine ⟨fun hc L S hLU hSq hLS hne0 ↦
    hc (L, S) (mem_activeSupermodularPairs_iff.mpr ⟨hLU, hSq, hLS, hne0⟩), fun hc p hp ↦ ?_⟩
  rcases mem_activeSupermodularPairs_iff.mp hp with ⟨hLU, hSq, hLS, hne0⟩
  exact hc p.1 p.2 hLU hSq hLS hne0

/-- Any `c ≤ 1` bounding all active disjoint pairs `(L, S)` satisfies `c ≤ η_{U, q}(f)`. -/
theorem le_supermodularityRatio_of_le_one {f : Finset E → ℝ} {U : Finset E} {q : ℕ} {c : ℝ}
    (hc1 : c ≤ 1) (h : ∀ L S : Finset E, L ⊆ U → S.card ≤ q → Disjoint L S →
      ∑ x ∈ S, marginalReturn f x L ≠ 0 →
        c ≤ contractSetFn f L S / ∑ x ∈ S, marginalReturn f x L) :
    c ≤ supermodularityRatio f U q := by
  by_cases hne : (activeSupermodularPairs f U q).Nonempty
  · exact (le_supermodularityRatio_iff_of_nonempty hne).mpr h
  · simpa [supermodularityRatio_def, hne] using hc1

/-! ### 2. Monotone bounds and characterization of supermodularity -/

/-- Multiplicative supermodularity-ratio lower bound for monotone `f` on disjoint `L ⊆ U`,
`S.card ≤ q`. -/
theorem supermodularityRatio_mul_sum_marginalReturn_le {f : Finset E → ℝ}
    (hf : Monotone f) {U L S : Finset E} {q : ℕ} (hLU : L ⊆ U) (hSq : S.card ≤ q)
    (hLS : Disjoint L S) :
    supermodularityRatio f U q * ∑ x ∈ S, marginalReturn f x L ≤ contractSetFn f L S := by
  have hsum : 0 ≤ ∑ x ∈ S, marginalReturn f x L :=
    Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x L
  by_cases hzero : ∑ x ∈ S, marginalReturn f x L = 0
  · rw [hzero, mul_zero, contractSetFn_def]
    exact sub_nonneg.mpr (hf Finset.subset_union_right)
  · have hmem : (L, S) ∈ activeSupermodularPairs f U q :=
      mem_activeSupermodularPairs_iff.mpr ⟨hLU, hSq, hLS, hzero⟩
    exact (le_div_iff₀ (lt_of_le_of_ne hsum (Ne.symm hzero))).mp
      (supermodularityRatio_le_div_of_mem hmem)

/-- The supermodularity ratio of any monotone set function is nonnegative. -/
theorem supermodularityRatio_nonneg {f : Finset E → ℝ} (hf : Monotone f)
    (U : Finset E) (q : ℕ) : 0 ≤ supermodularityRatio f U q := by
  refine le_supermodularityRatio_of_le_one zero_le_one fun L S _ _ _ _ ↦ div_nonneg ?_
    (Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x L)
  rw [contractSetFn_def]
  exact sub_nonneg.mpr (hf Finset.subset_union_right)

/-- For any set function `f`, subset `U`, and `q : ℕ`, `supermodularityRatio f U q ≤ 1`. -/
theorem supermodularityRatio_le_one (f : Finset E → ℝ) (U : Finset E) (q : ℕ) :
    supermodularityRatio f U q ≤ 1 := by
  by_cases hne : (activeSupermodularPairs f U q).Nonempty
  · obtain ⟨⟨L, S⟩, hmem⟩ := hne
    rcases mem_activeSupermodularPairs_iff.mp hmem with ⟨hLU, hSq, hLS, hsum0⟩
    obtain ⟨x, hxS, hx0⟩ : ∃ x ∈ S, marginalReturn f x L ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum0 (Finset.sum_eq_zero hall)
    have hq1 : 1 ≤ q := (Finset.one_le_card.mpr ⟨x, hxS⟩).trans hSq
    have hcx : contractSetFn f L {x} = marginalReturn f x L := by
      rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
    have hx_mem : (L, ({x} : Finset E)) ∈ activeSupermodularPairs f U q :=
      mem_activeSupermodularPairs_iff.mpr ⟨hLU, by simpa using hq1,
        Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hLS hxS), by simpa using hx0⟩
    simpa [hcx, div_self hx0] using supermodularityRatio_le_div_of_mem hx_mem
  · simp [supermodularityRatio_def, hne]

/-- At batch-size cap `q = 0`, the supermodularity ratio equals `1`. -/
@[simp, grind =] theorem supermodularityRatio_zero (f : Finset E → ℝ) (U : Finset E) :
    supermodularityRatio f U 0 = 1 := by
  apply supermodularityRatio_of_active_empty
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rcases mem_activeSupermodularPairs_iff.mp hp with ⟨_, hcard, _, hsum⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at hcard
  simp [hcard] at hsum

/-- At batch-size cap `q = 1`, the supermodularity ratio equals `1`. -/
@[simp, grind =] theorem supermodularityRatio_one (f : Finset E → ℝ) (U : Finset E) :
    supermodularityRatio f U 1 = 1 := by
  apply le_antisymm (supermodularityRatio_le_one f U 1)
  refine le_supermodularityRatio_of_le_one le_rfl fun L S _ hS1 _ hsum ↦ ?_
  have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hsum (by simp [h0])
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.one_le_card.mpr hne))
  have hx0 : marginalReturn f x L ≠ 0 := by simpa using hsum
  have hcx : contractSetFn f L {x} = marginalReturn f x L := by
    rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]
  simp [hcx, div_self hx0]

/-- Enlarging `U` can only decrease the supermodularity ratio. -/
theorem supermodularityRatio_anti_set (f : Finset E → ℝ) {U₁ U₂ : Finset E} (q : ℕ)
    (hU : U₁ ⊆ U₂) : supermodularityRatio f U₂ q ≤ supermodularityRatio f U₁ q := by
  by_cases hne₁ : (activeSupermodularPairs f U₁ q).Nonempty
  · exact (le_supermodularityRatio_iff_of_nonempty hne₁).mpr fun L S hLU₁ hSq hLS hne0 ↦
      supermodularityRatio_le_div_of_mem
        (mem_activeSupermodularPairs_iff.mpr ⟨hLU₁.trans hU, hSq, hLS, hne0⟩)
  · simpa [supermodularityRatio_def, hne₁] using supermodularityRatio_le_one f U₂ q

/-- Increasing `q` can only decrease the supermodularity ratio. -/
theorem supermodularityRatio_anti_card (f : Finset E → ℝ) (U : Finset E) {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) : supermodularityRatio f U q₂ ≤ supermodularityRatio f U q₁ := by
  by_cases hne₁ : (activeSupermodularPairs f U q₁).Nonempty
  · exact (le_supermodularityRatio_iff_of_nonempty hne₁).mpr fun L S hLU hSq₁ hLS hne0 ↦
      supermodularityRatio_le_div_of_mem
        (mem_activeSupermodularPairs_iff.mpr ⟨hLU, hSq₁.trans hq, hLS, hne0⟩)
  · simpa [supermodularityRatio_def, hne₁] using supermodularityRatio_le_one f U q₂

/-- Every monotone supermodular set function (`TauCeti.IsSubmodular (fun S ↦ -f S)`) has
supermodularity ratio at least `1` for all `U` and `q`. -/
theorem one_le_supermodularityRatio_of_isSubmodular_neg {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sup : TauCeti.IsSubmodular (fun S ↦ -f S))
    (U : Finset E) (q : ℕ) : 1 ≤ supermodularityRatio f U q := by
  refine le_supermodularityRatio_of_le_one le_rfl fun L S _ _ _ hne0 ↦ ?_
  have hpos : 0 < ∑ x ∈ S, marginalReturn f x L :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hf_mono.marginalReturn_nonneg x L) (Ne.symm hne0)
  have hneg_le := submodular_le_sum_singleton
    (contractSetFn_empty_right (fun T ↦ -f T) L) (hf_sup.contractSetFn L) S
  have hlhs : contractSetFn (fun T ↦ -f T) L S = -contractSetFn f L S := by
    rw [contractSetFn_def, contractSetFn_def]; ring
  have hrhs : ∑ x ∈ S, contractSetFn (fun T ↦ -f T) L {x} =
      -∑ x ∈ S, marginalReturn f x L := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [contractSetFn_def, marginalReturn_def, Finset.singleton_union]; ring
  rw [hlhs, hrhs, neg_le_neg_iff] at hneg_le
  exact (one_le_div hpos).mpr hneg_le

/-- Every monotone supermodular set function (`TauCeti.IsSubmodular (fun S ↦ -f S)`) has
supermodularity ratio equal to `1` for all `U` and `q`. -/
theorem supermodularityRatio_eq_one_of_isSubmodular_neg {f : Finset E → ℝ}
    (hf_mono : Monotone f) (hf_sup : TauCeti.IsSubmodular (fun S ↦ -f S))
    (U : Finset E) (q : ℕ) : supermodularityRatio f U q = 1 :=
  le_antisymm (supermodularityRatio_le_one f U q)
    (one_le_supermodularityRatio_of_isSubmodular_neg hf_mono hf_sup U q)

/-- A monotone set function `f : Finset E → ℝ` is supermodular (`-f` submodular) if and only if
`1 ≤ supermodularityRatio f U 2` for every subset `U`. -/
theorem isSubmodular_neg_iff_one_le_supermodularityRatio_two {f : Finset E → ℝ} (hf : Monotone f) :
    TauCeti.IsSubmodular (fun S ↦ -f S) ↔ ∀ U : Finset E, 1 ≤ supermodularityRatio f U 2 := by
  refine ⟨fun hsup U ↦ one_le_supermodularityRatio_of_isSubmodular_neg hf hsup U 2, fun h ↦ ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  have hstep : ∀ (A : Finset E) (d e : E), d ∉ A → e ∉ insert d A →
      marginalReturn f e A ≤ marginalReturn f e (insert d A) := fun A d e hdA he_ins ↦ by
    have hed : e ≠ d := fun heq ↦ he_ins (by simp [heq])
    have heA : e ∉ A := fun hmem ↦ he_ins (Finset.mem_insert_of_mem hmem)
    have hdisj : Disjoint A ({d, e} : Finset E) := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      exact ⟨hdA, heA⟩
    have hmul := supermodularityRatio_mul_sum_marginalReturn_le hf
      (U := A) subset_rfl Finset.card_le_two hdisj
    have hsum_nonneg : 0 ≤ ∑ x ∈ ({d, e} : Finset E), marginalReturn f x A :=
      Finset.sum_nonneg fun x _ ↦ hf.marginalReturn_nonneg x A
    have hle1 := mul_le_mul_of_nonneg_right (h A) hsum_nonneg
    have hsum : ∑ x ∈ ({d, e} : Finset E), marginalReturn f x A =
        marginalReturn f d A + marginalReturn f e A := Finset.sum_pair hed.symm
    have hcon : contractSetFn f A {d, e} =
        marginalReturn f e (insert d A) + marginalReturn f d A := by
      have hunion : ({d, e} : Finset E) ∪ A = insert e (insert d A) := by
        ext x; simp [or_left_comm]
      rw [contractSetFn_def, hunion, marginalReturn_def, marginalReturn_def]; ring
    linarith
  intro A B hAB e heB
  simp only [marginalReturn_neg, neg_le_neg_iff]
  have hdiff : ∀ D : Finset E, Disjoint A D → e ∉ A ∪ D →
      marginalReturn f e A ≤ marginalReturn f e (A ∪ D) := fun D ↦ by
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert d D' hdD ih =>
      intro hAD heAD
      rw [Finset.disjoint_insert_right] at hAD
      have hdAD' : d ∉ A ∪ D' := by simp [hAD.1, hdD]
      have he_ins : e ∉ insert d (A ∪ D') := by simpa [Finset.union_insert] using heAD
      calc
        marginalReturn f e A ≤ marginalReturn f e (A ∪ D') :=
          ih hAD.2 (fun hm ↦ he_ins (Finset.mem_insert_of_mem hm))
        _ ≤ marginalReturn f e (insert d (A ∪ D')) := hstep (A ∪ D') d e hdAD' he_ins
        _ = marginalReturn f e (A ∪ insert d D') := by rw [Finset.union_insert]
  have hBA : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hBA]
  exact hdiff (B \ A) Finset.disjoint_sdiff (by rwa [hBA])

/-- **Supermodularity Ratio Characterization**: a monotone set function `f : Finset E → ℝ` is
supermodular (`TauCeti.IsSubmodular (fun S ↦ -f S)`) if and only if
`1 ≤ supermodularityRatio f U q` for every subset `U` and every `q ≥ 1`. -/
theorem isSubmodular_neg_iff_one_le_supermodularityRatio {f : Finset E → ℝ} (hf : Monotone f) :
    TauCeti.IsSubmodular (fun S ↦ -f S) ↔
      ∀ (U : Finset E) (q : ℕ), 1 ≤ q → 1 ≤ supermodularityRatio f U q :=
  ⟨fun hsup U q _ ↦ one_le_supermodularityRatio_of_isSubmodular_neg hf hsup U q,
    fun h ↦ (isSubmodular_neg_iff_one_le_supermodularityRatio_two hf).mpr fun U ↦ h U 2 (by omega)⟩

/-- Nontrivial monotone non-supermodular witness on `Fin 2` (`f S = if S.Nonempty then 1 else 0`)
having strictly fractional supermodularity ratio `supermodularityRatio f ∅ 2 = 1 / 2`. -/
theorem exists_nontrivial_monotone_supermodularityRatio_eq_half :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nontrivial E) (f : Finset E → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ ¬ TauCeti.IsSubmodular (fun S ↦ -f S) ∧
        supermodularityRatio f ∅ 2 = 1 / 2 := by
  let capFn : Finset (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, capFn, by simp [capFn], ?_, ?_, ?_⟩
  · intro A B hAB; dsimp [capFn]
    by_cases hA : A.Nonempty
    · simp [hA, hA.mono hAB]
    · by_cases hB : B.Nonempty <;> simp [hA, hB]
  · intro hsup
    have h := hsup.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hu : (({0} : Finset (Fin 2)) ⊔ ({1} : Finset (Fin 2))).Nonempty := ⟨0, by simp⟩
    have hi : ¬ (({0} : Finset (Fin 2)) ⊓ ({1} : Finset (Fin 2))).Nonempty := by decide
    simp only [capFn, hu, hi, Finset.singleton_nonempty, ↓reduceIte] at h
    norm_num at h
  · apply le_antisymm
    · have hsum_univ : ∑ x ∈ (Finset.univ : Finset (Fin 2)), marginalReturn capFn x ∅ = 2 := by
        rw [Fin.sum_univ_two]; simp [capFn, marginalReturn_def]; norm_num
      have hcon_univ : contractSetFn capFn ∅ Finset.univ = 1 := by simp [capFn, contractSetFn_def]
      have hmem : ((∅ : Finset (Fin 2)), (Finset.univ : Finset (Fin 2))) ∈
          activeSupermodularPairs capFn ∅ 2 :=
        mem_activeSupermodularPairs_iff.mpr ⟨subset_rfl, by decide,
          Finset.disjoint_empty_left _, by rw [hsum_univ]; norm_num⟩
      have h := supermodularityRatio_le_div_of_mem hmem
      rw [hcon_univ, hsum_univ] at h
      linarith
    · refine le_supermodularityRatio_of_le_one (by norm_num) fun L S hL _ _ hne0 ↦ ?_
      rcases Finset.subset_empty.mp hL with rfl
      have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hne0 (by simp [h0])
      have hcard_le : S.card ≤ 2 := (Finset.card_le_univ S).trans (by decide)
      have hsum : ∑ x ∈ S, marginalReturn capFn x ∅ = (S.card : ℝ) := by
        have hmr : ∀ x ∈ S, marginalReturn capFn x ∅ = 1 := fun x _ ↦ by
          simp [capFn, marginalReturn_def]
        rw [Finset.sum_congr rfl hmr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcon : contractSetFn capFn ∅ S = 1 := by simp [capFn, contractSetFn_def, hSne]
      rw [hcon, hsum, le_div_iff₀ (Nat.cast_pos.mpr hSne.card_pos)]
      have hc2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
      linarith

end SupermodularityRatioDefs

/-! ### 3. Batch greedy trajectory and combinatorial averaging -/

section BatchGreedyDefect

/-- Exact inductive remainder bound for a variable-rate step-gain sequence satisfying
`α i * (P - ∑ j < i, A j) ≤ A i` and `α i ≤ 1` for each `i < l`. -/
theorem batch_greedy_defect_le_prod {P : ℝ} {α A : ℕ → ℝ} {l : ℕ}
    (hα : ∀ i < l, α i ≤ 1)
    (hstep : ∀ i < l, α i * (P - ∑ j ∈ Finset.range i, A j) ≤ A i) :
    P - ∑ j ∈ Finset.range l, A j ≤ (∏ i ∈ Finset.range l, (1 - α i)) * P := by
  induction l with
  | zero => simp
  | succ i ih =>
    have hi : i < i + 1 := Nat.lt_succ_self i
    have hAi := hstep i hi
    have hbase : 0 ≤ 1 - α i := sub_nonneg.mpr (hα i hi)
    have hih := ih (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    let rem := P - ∑ j ∈ Finset.range i, A j
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    calc
      P - (∑ j ∈ Finset.range i, A j + A i) = rem - A i := by ring
      _ ≤ rem - α i * rem := by linarith
      _ = (1 - α i) * rem := by ring
      _ ≤ (1 - α i) * ((∏ j ∈ Finset.range i, (1 - α j)) * P) :=
        mul_le_mul_of_nonneg_left hih hbase
      _ = ((∏ j ∈ Finset.range i, (1 - α j)) * (1 - α i)) * P := by ring

private lemma card_powersetCard_filter_mem {E : Type*} [DecidableEq E] {R : Finset E} {x : E}
    (hx : x ∈ R) (k : ℕ) :
    ({Q ∈ R.powersetCard (k + 1) | x ∈ Q}).card = (R.card - 1).choose k := by
  have heq : {Q ∈ R.powersetCard (k + 1) | x ∈ Q} =
      ((R.erase x).powersetCard k).image (insert x) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hQR, hQcard⟩, hxQ⟩
      refine ⟨Q.erase x, ⟨Finset.erase_subset_erase x hQR, ?_⟩, Finset.insert_erase hxQ⟩
      rw [Finset.card_erase_of_mem hxQ, hQcard]; rfl
    · rintro ⟨Q', ⟨hQ'R, hQ'card⟩, rfl⟩
      have hxQ' : x ∉ Q' := fun hm ↦ Finset.notMem_erase x R (hQ'R hm)
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hQ'R.trans (Finset.erase_subset x R)⟩, ?_⟩,
        Finset.mem_insert_self x Q'⟩
      rw [Finset.card_insert_of_notMem hxQ', hQ'card]
  have hinj : Set.InjOn (insert x) (((R.erase x).powersetCard k : Finset (Finset E)) :
      Set (Finset E)) := fun Q₁ hQ₁ Q₂ hQ₂ hins ↦ by
    have hx₁ : x ∉ Q₁ := fun hm ↦ Finset.notMem_erase x R ((Finset.mem_powersetCard.mp hQ₁).1 hm)
    have hx₂ : x ∉ Q₂ := fun hm ↦ Finset.notMem_erase x R ((Finset.mem_powersetCard.mp hQ₂).1 hm)
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using congrArg (fun S ↦ S.erase x) hins
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

private lemma sum_powersetCard_sum_eq {E : Type*} (R : Finset E) (k : ℕ) (g : E → ℝ) :
    ∑ Q ∈ R.powersetCard (k + 1), ∑ x ∈ Q, g x =
      ((R.card - 1).choose k : ℝ) * ∑ x ∈ R, g x := by
  classical
  have h1 : ∀ Q ∈ R.powersetCard (k + 1),
      ∑ x ∈ Q, g x = ∑ x ∈ R, if x ∈ Q then g x else 0 := fun Q hQ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hQ).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_filter_mem hx k, nsmul_eq_mul]

end BatchGreedyDefect

section BatchGreedyEngine
variable {E : Type*} [DecidableEq E]

/-- The batch `Q ⊆ U \ S` of size `min q (U \ S).card` maximizing
`Q ↦ ∑ x ∈ Q, marginalReturn f x S` over `(U \ S).powersetCard (min q (U \ S).card)`. -/
noncomputable def batchGreedyBatch (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) : Finset E :=
  Classical.choose (Finset.exists_max_image ((U \ S).powersetCard (min q (U \ S).card))
    (fun Q ↦ ∑ x ∈ Q, marginalReturn f x S)
    (Finset.powersetCard_nonempty.mpr (Nat.min_le_right q (U \ S).card)))

private lemma batchGreedyBatch_spec (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    batchGreedyBatch f U S q ∈ (U \ S).powersetCard (min q (U \ S).card) ∧
      ∀ Q ∈ (U \ S).powersetCard (min q (U \ S).card),
        ∑ x ∈ Q, marginalReturn f x S ≤ ∑ x ∈ batchGreedyBatch f U S q, marginalReturn f x S :=
  Classical.choose_spec (Finset.exists_max_image ((U \ S).powersetCard (min q (U \ S).card))
    (fun Q ↦ ∑ x ∈ Q, marginalReturn f x S)
    (Finset.powersetCard_nonempty.mpr (Nat.min_le_right q (U \ S).card)))

/-- `batchGreedyBatch f U S q` belongs to `(U \ S).powersetCard (min q (U \ S).card)`. -/
theorem batchGreedyBatch_mem_powersetCard (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    batchGreedyBatch f U S q ∈ (U \ S).powersetCard (min q (U \ S).card) :=
  (batchGreedyBatch_spec f U S q).1

/-- `batchGreedyBatch f U S q` is contained in `U \ S`. -/
theorem batchGreedyBatch_subset_sdiff (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    batchGreedyBatch f U S q ⊆ U \ S :=
  (Finset.mem_powersetCard.mp (batchGreedyBatch_mem_powersetCard f U S q)).1

/-- `batchGreedyBatch f U S q` is contained in `U`. -/
theorem batchGreedyBatch_subset (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    batchGreedyBatch f U S q ⊆ U :=
  (batchGreedyBatch_subset_sdiff f U S q).trans Finset.sdiff_subset

/-- `batchGreedyBatch f U S q` is disjoint from `S`. -/
theorem disjoint_batchGreedyBatch (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    Disjoint S (batchGreedyBatch f U S q) :=
  Finset.disjoint_sdiff.mono_right (batchGreedyBatch_subset_sdiff f U S q)

/-- Exact cardinality `min q (U \ S).card` of `batchGreedyBatch f U S q`. -/
theorem card_batchGreedyBatch (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    (batchGreedyBatch f U S q).card = min q (U \ S).card :=
  (Finset.mem_powersetCard.mp (batchGreedyBatch_mem_powersetCard f U S q)).2

/-- `batchGreedyBatch f U S q` has cardinality at most `q`. -/
theorem card_batchGreedyBatch_le (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    (batchGreedyBatch f U S q).card ≤ q :=
  (card_batchGreedyBatch f U S q).trans_le (Nat.min_le_left q (U \ S).card)

/-- `batchGreedyBatch f U S q` maximizes `Q ↦ ∑ x ∈ Q, marginalReturn f x S` among all `Q ⊆ U \ S`
of cardinality `min q (U \ S).card`. -/
theorem sum_marginalReturn_le_batchGreedyBatch {f : Finset E → ℝ} {U S Q : Finset E} {q : ℕ}
    (hQ : Q ⊆ U \ S) (hQcard : Q.card = min q (U \ S).card) :
    ∑ x ∈ Q, marginalReturn f x S ≤ ∑ x ∈ batchGreedyBatch f U S q, marginalReturn f x S :=
  (batchGreedyBatch_spec f U S q).2 Q (Finset.mem_powersetCard.mpr ⟨hQ, hQcard⟩)

/-- One batch greedy step adjoining `batchGreedyBatch f U S q` to `S`. -/
noncomputable def batchGreedyStep (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) : Finset E :=
  S ∪ batchGreedyBatch f U S q

/-- Definitional formula for `Optimization.batchGreedyStep`. -/
theorem batchGreedyStep_def (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    batchGreedyStep f U S q = S ∪ batchGreedyBatch f U S q := rfl

/-- On `U = ∅`, `batchGreedyStep` leaves `S` unchanged. -/
theorem batchGreedyStep_of_empty (f : Finset E → ℝ) (S : Finset E) (q : ℕ) :
    batchGreedyStep f ∅ S q = S := by
  simp [batchGreedyStep_def, Finset.subset_empty.mp (batchGreedyBatch_subset f ∅ S q)]

/-- Each batch greedy step contains `S`. -/
theorem subset_batchGreedyStep (f : Finset E → ℝ) (U S : Finset E) (q : ℕ) :
    S ⊆ batchGreedyStep f U S q := Finset.subset_union_left

/-- If `S ⊆ U`, then `batchGreedyStep f U S q ⊆ U`. -/
theorem batchGreedyStep_subset {f : Finset E → ℝ} {U S : Finset E} (hSU : S ⊆ U) (q : ℕ) :
    batchGreedyStep f U S q ⊆ U := Finset.union_subset hSU (batchGreedyBatch_subset f U S q)

/-- Exact cardinality transition of `batchGreedyStep f U S q` when `S ⊆ U`. -/
theorem card_batchGreedyStep {f : Finset E → ℝ} {U S : Finset E} (hSU : S ⊆ U) (q : ℕ) :
    (batchGreedyStep f U S q).card = min (S.card + q) U.card := by
  rw [batchGreedyStep_def, Finset.card_union_of_disjoint (disjoint_batchGreedyBatch f U S q),
    card_batchGreedyBatch, Finset.card_sdiff_of_subset hSU]
  have hle : S.card ≤ U.card := Finset.card_le_card hSU
  omega

/-- Iterated batch greedy subset sequence starting from `∅` over `U` with batch sizes `q`. -/
noncomputable def batchGreedySeq (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) : ℕ → Finset E
  | 0 => ∅
  | i + 1 => batchGreedyStep f U (batchGreedySeq f U q i) (q i)

/-- Initial empty set of `Optimization.batchGreedySeq`. -/
@[simp, grind =] theorem batchGreedySeq_zero (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) :
    batchGreedySeq f U q 0 = ∅ := rfl

/-- Step recurrence for `Optimization.batchGreedySeq`. -/
theorem batchGreedySeq_succ (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (i : ℕ) :
    batchGreedySeq f U q (i + 1) = batchGreedyStep f U (batchGreedySeq f U q i) (q i) := rfl

/-- The subset selected after `l` batch greedy iterations over `U` with batch schedule `q`. -/
noncomputable def batchGreedySet (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    Finset E := batchGreedySeq f U q l

/-- Definitional formula for `Optimization.batchGreedySet`. -/
theorem batchGreedySet_def (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    batchGreedySet f U q l = batchGreedySeq f U q l := rfl

/-- Zero-step batch greedy output is `∅`. -/
@[simp, grind =] theorem batchGreedySet_zero (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) :
    batchGreedySet f U q 0 = ∅ := rfl

/-- On an empty candidate ground set `U = ∅`, `batchGreedySet` outputs `∅`. -/
@[simp, grind =] theorem batchGreedySet_of_empty (f : Finset E → ℝ) (q : ℕ → ℕ) (l : ℕ) :
    batchGreedySet f ∅ q l = ∅ := by
  induction l with
  | zero => rfl
  | succ i ih =>
    change batchGreedyStep f ∅ (batchGreedySet f ∅ q i) (q i) = ∅
    rw [ih, batchGreedyStep_of_empty]

/-- `batchGreedySeq f U q` is monotone under set inclusion. -/
theorem batchGreedySeq_mono (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) :
    Monotone (batchGreedySeq f U q) :=
  monotone_nat_of_le_succ fun i ↦ subset_batchGreedyStep f U (batchGreedySeq f U q i) (q i)

/-- `batchGreedySet f U q` is monotone in the step count. -/
theorem batchGreedySet_mono (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) :
    Monotone (batchGreedySet f U q) := batchGreedySeq_mono f U q

/-- Every iterate `batchGreedySeq f U q i` is contained in `U`. -/
theorem batchGreedySeq_subset (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (i : ℕ) :
    batchGreedySeq f U q i ⊆ U := by
  induction i with
  | zero => exact Finset.empty_subset U
  | succ j ih => exact batchGreedyStep_subset ih (q j)

/-- `batchGreedySet f U q l` is contained in `U`. -/
theorem batchGreedySet_subset (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    batchGreedySet f U q l ⊆ U := batchGreedySeq_subset f U q l

/-- Exact cardinality `min (∑ i ∈ Finset.range l, q i) U.card` of `batchGreedySeq f U q l`. -/
theorem card_batchGreedySeq (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    (batchGreedySeq f U q l).card = min (∑ i ∈ Finset.range l, q i) U.card := by
  induction l with
  | zero => simp
  | succ i ih =>
    rw [batchGreedySeq_succ, card_batchGreedyStep (batchGreedySeq_subset f U q i) (q i), ih,
      Finset.sum_range_succ]
    omega

/-- Exact cardinality `min (∑ i ∈ Finset.range l, q i) U.card` of `batchGreedySet f U q l`. -/
theorem card_batchGreedySet (f : Finset E → ℝ) (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    (batchGreedySet f U q l).card = min (∑ i ∈ Finset.range l, q i) U.card :=
  card_batchGreedySeq f U q l

/-- When `∑ i ∈ Finset.range l, q i = m` and `m ≤ U.card`, `(batchGreedySet f U q l).card = m`. -/
theorem card_batchGreedySet_eq_of_sum_eq (f : Finset E → ℝ) {U : Finset E} {q : ℕ → ℕ}
    {l m : ℕ} (hsum : ∑ i ∈ Finset.range l, q i = m) (hmU : m ≤ U.card) :
    (batchGreedySet f U q l).card = m := by
  rw [card_batchGreedySet, hsum, Nat.min_eq_left hmU]

/-- Telescoping sum of batch step increments along `batchGreedySeq` when `f ∅ = 0`. -/
theorem sum_step_gains_batchGreedySeq (f : Finset E → ℝ) (h0 : f ∅ = 0)
    (U : Finset E) (q : ℕ → ℕ) (l : ℕ) :
    ∑ i ∈ Finset.range l, (f (batchGreedySeq f U q (i + 1)) - f (batchGreedySeq f U q i)) =
      f (batchGreedySet f U q l) := by
  induction l with
  | zero => simp [h0]
  | succ j ih => rw [Finset.sum_range_succ, ih]; simp [batchGreedySet_def]

/-- **Batch Greedy Combinatorial Averaging Inequality**: for monotone `f`, `1 ≤ m`, `q ≤ m`, and
`R ⊆ U \ S` with `R.card ≤ m`, the selected batch `Q = batchGreedyBatch f U S q` satisfies
`(q : ℝ) / m * ∑ x ∈ R, marginalReturn f x S ≤ ∑ x ∈ Q, marginalReturn f x S`. -/
theorem div_mul_sum_marginalReturn_le_batchGreedyBatch {f : Finset E → ℝ}
    (hf : Monotone f) {U S R : Finset E} {q m : ℕ} (hm : 1 ≤ m) (hq : q ≤ m)
    (hR : R ⊆ U \ S) (hRm : R.card ≤ m) :
    (q : ℝ) / m * ∑ x ∈ R, marginalReturn f x S ≤
      ∑ x ∈ batchGreedyBatch f U S q, marginalReturn f x S := by
  let g : E → ℝ := fun x ↦ marginalReturn f x S
  let Q₀ := batchGreedyBatch f U S q
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ hf.marginalReturn_nonneg x S
  have hM_nonneg : 0 ≤ ∑ x ∈ Q₀, g x := Finset.sum_nonneg fun x _ ↦ hg_nonneg x
  have hR_nonneg : 0 ≤ ∑ x ∈ R, g x := Finset.sum_nonneg fun x _ ↦ hg_nonneg x
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hqm_le_one : (q : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hq)
  have hQ₀_card : Q₀.card = min q (U \ S).card := card_batchGreedyBatch f U S q
  by_cases hcard : R.card ≤ Q₀.card
  · have hsum_le : ∑ x ∈ R, g x ≤ ∑ x ∈ Q₀, g x := by
      by_cases hUS : (U \ S).card ≤ q
      · have hQ₀_eq : Q₀ = U \ S := Finset.eq_of_subset_of_card_le
          (batchGreedyBatch_subset_sdiff f U S q) (by omega)
        rw [hQ₀_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hR fun x _ _ ↦ hg_nonneg x
      · push Not at hUS
        have hsdiff_card : q - R.card ≤ ((U \ S) \ R).card := by
          rw [Finset.card_sdiff_of_subset hR]; omega
        obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hsdiff_card
        have hdisj_RP : Disjoint R P := Finset.disjoint_sdiff.mono_right hP_sub
        have hRP_sub : R ∪ P ⊆ U \ S := Finset.union_subset hR (hP_sub.trans Finset.sdiff_subset)
        have hRP_card : (R ∪ P).card = min q (U \ S).card := by
          rw [Finset.card_union_of_disjoint hdisj_RP, hP_card]; omega
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun x _ _ ↦ hg_nonneg x).trans (sum_marginalReturn_le_batchGreedyBatch hRP_sub hRP_card)
    exact (mul_le_mul_of_nonneg_right hqm_le_one hR_nonneg).trans (by simpa using hsum_le)
  · push Not at hcard
    have hR_le_US : R.card ≤ (U \ S).card := Finset.card_le_card hR
    have hq_lt_R : q < R.card := by omega
    cases q with
    | zero => simpa using hM_nonneg
    | succ k =>
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show R.card ≠ 0 by omega)
      have havg : ∑ Q ∈ R.powersetCard (k + 1), ∑ x ∈ Q, g x ≤
          (R.card.choose (k + 1) : ℝ) * ∑ x ∈ Q₀, g x := by
        calc
          ∑ Q ∈ R.powersetCard (k + 1), ∑ x ∈ Q, g x ≤
              ∑ _Q ∈ R.powersetCard (k + 1), ∑ x ∈ Q₀, g x := Finset.sum_le_sum fun Q hQ ↦ by
            rcases Finset.mem_powersetCard.mp hQ with ⟨hQR, hQc⟩
            exact sum_marginalReturn_le_batchGreedyBatch (hQR.trans hR) (by omega)
          _ = (R.card.choose (k + 1) : ℝ) * ∑ x ∈ Q₀, g x := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [sum_powersetCard_sum_eq] at havg
      have hmul_R := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg R.card)
      have hbinom_nat : R.card * (R.card - 1).choose k = R.card.choose (k + 1) * (k + 1) := by
        rw [hn, Nat.succ_sub_one]
        exact Nat.add_one_mul_choose_eq n k
      have hbinom_real : (R.card : ℝ) * ((R.card - 1).choose k : ℝ) =
          (R.card.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hbinom_nat
      have hch_pos : (0 : ℝ) < (R.card.choose (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hq_lt_R.le)
      have hscaled : (R.card.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ x ∈ R, g x) ≤
          (R.card.choose (k + 1) : ℝ) * ((R.card : ℝ) * ∑ x ∈ Q₀, g x) := by
        calc
          (R.card.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ x ∈ R, g x) =
              ((R.card : ℝ) * ((R.card - 1).choose k : ℝ)) * ∑ x ∈ R, g x := by
            rw [hbinom_real, mul_assoc]
          _ ≤ (R.card : ℝ) * ((R.card.choose (k + 1) : ℝ) * ∑ x ∈ Q₀, g x) := by
            simpa [mul_assoc] using hmul_R
          _ = (R.card.choose (k + 1) : ℝ) * ((R.card : ℝ) * ∑ x ∈ Q₀, g x) := by ring
      have hcancel := le_of_mul_le_mul_left hscaled hch_pos
      have hRm_mul : (R.card : ℝ) * ∑ x ∈ Q₀, g x ≤ (m : ℝ) * ∑ x ∈ Q₀, g x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRm) hM_nonneg
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      linarith

/-! ### 4. Jagalur-Mohan & Marzouk batch greedy approximation bounds -/

section FintypeBatchGreedy
variable [Fintype E]

/-- **Batch Greedy Approximation Guarantee** (Jagalur-Mohan and Marzouk, 2021): for any monotone
set function `f : Finset E → ℝ` with `f ∅ = 0`, finite ground subset `U`, cardinality budget
`1 ≤ m`, step count `l`, and batch-size schedule `q : ℕ → ℕ` with `q i ≤ m` for all `i < l`, the
`l`-step batch greedy output `batchGreedySet f U q l` satisfies
`(1 - ∏ i ∈ Finset.range l, (1 - q_i * η_{U, q_i}(f) * γ_{U, m}(f) / m)) * f T ≤ f S_l`
for every `T ⊆ U` with `T.card ≤ m`. -/
theorem batch_greedy_approx {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    (U : Finset E) {m l : ℕ} (hm : 1 ≤ m) {q : ℕ → ℕ} (hq : ∀ i < l, q i ≤ m)
    {T : Finset E} (hTU : T ⊆ U) (hTm : T.card ≤ m) :
    (1 - ∏ i ∈ Finset.range l,
        (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
      f T ≤ f (batchGreedySet f U q l) := by
  let seq := batchGreedySeq f U q
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  let γ := submodularityRatio f U m
  let α : ℕ → ℝ := fun i ↦ (q i : ℝ) * supermodularityRatio f U (q i) * γ / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hγ0 : 0 ≤ γ := hf.submodularityRatio_nonneg U m
  have hγ1 : γ ≤ 1 := submodularityRatio_le_one f U hm
  have hα_le : ∀ i < l, α i ≤ 1 := fun i hi ↦ by
    have hη1 : supermodularityRatio f U (q i) ≤ 1 := supermodularityRatio_le_one f U (q i)
    have hqi : (q i : ℝ) ≤ m := by exact_mod_cast hq i hi
    have hprod1 : supermodularityRatio f U (q i) * γ ≤ 1 := by nlinarith
    have hnum : (q i : ℝ) * (supermodularityRatio f U (q i) * γ) ≤ m :=
      (mul_le_mul_of_nonneg_left hprod1 (Nat.cast_nonneg (q i))).trans (by linarith)
    exact (div_le_one hm_pos).mpr (by linarith)
  have hstep : ∀ i < l, α i * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := fun i hi ↦ by
    rw [sum_step_gains_batchGreedySeq f h0 U q i]
    let Si := seq i
    let Qi := batchGreedyBatch f U Si (q i)
    let Ri := T \ Si
    let ηi := supermodularityRatio f U (q i)
    have hη0 : 0 ≤ ηi := supermodularityRatio_nonneg hf U (q i)
    have hSiU : Si ⊆ U := batchGreedySeq_subset f U q i
    have hRi_sdiff : Ri ⊆ U \ Si := Finset.sdiff_subset_sdiff hTU subset_rfl
    have hRi_card : Ri.card ≤ m := (Finset.card_le_card Finset.sdiff_subset).trans hTm
    have hT_le_con : f T - f Si ≤ contractSetFn f Si Ri := by
      rw [contractSetFn_def]
      have hsubT : T ⊆ Ri ∪ Si := fun x hx ↦ by
        by_cases hxS : x ∈ Si
        · exact Finset.mem_union_right _ hxS
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      linarith [hf hsubT]
    have hsub_step : γ * (f T - f Si) ≤ ∑ x ∈ Ri, marginalReturn f x Si :=
      (mul_le_mul_of_nonneg_left hT_le_con hγ0).trans
        (hf.submodularityRatio_mul_contractSetFn_le hSiU hRi_card Finset.disjoint_sdiff)
    have hcomb_step :=
      div_mul_sum_marginalReturn_le_batchGreedyBatch hf hm (hq i hi) hRi_sdiff hRi_card
    have hsup_step : ηi * ∑ x ∈ Qi, marginalReturn f x Si ≤ A i := by
      have hsup := supermodularityRatio_mul_sum_marginalReturn_le hf hSiU
        (card_batchGreedyBatch_le f U Si (q i)) (disjoint_batchGreedyBatch f U Si (q i))
      have hAi_eq : contractSetFn f Si Qi = A i := by
        dsimp [A, seq, Si, Qi]
        rw [contractSetFn_def, batchGreedySeq_succ, batchGreedyStep_def, Finset.union_comm]
      rwa [hAi_eq] at hsup
    have hqη_nonneg : 0 ≤ ηi * ((q i : ℝ) / m) :=
      mul_nonneg hη0 (div_nonneg (Nat.cast_nonneg (q i)) hm_pos.le)
    calc
      α i * (f T - f Si) = (ηi * ((q i : ℝ) / m)) * (γ * (f T - f Si)) := by dsimp [α, ηi]; ring
      _ ≤ (ηi * ((q i : ℝ) / m)) * ∑ x ∈ Ri, marginalReturn f x Si :=
        mul_le_mul_of_nonneg_left hsub_step hqη_nonneg
      _ = ηi * ((q i : ℝ) / m * ∑ x ∈ Ri, marginalReturn f x Si) := by ring
      _ ≤ ηi * ∑ x ∈ Qi, marginalReturn f x Si := mul_le_mul_of_nonneg_left hcomb_step hη0
      _ ≤ A i := hsup_step
  have hdef := batch_greedy_defect_le_prod hα_le hstep
  rw [sum_step_gains_batchGreedySeq f h0 U q l] at hdef
  linarith

/-- Specialization of `batch_greedy_approx` when `∑ i ∈ Finset.range l, q i = m`. -/
theorem batch_greedy_approx_of_sum_eq {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    (U : Finset E) {m l : ℕ} (hm : 1 ≤ m) {q : ℕ → ℕ} (hsum : ∑ i ∈ Finset.range l, q i = m)
    {T : Finset E} (hTU : T ⊆ U) (hTm : T.card ≤ m) :
    (1 - ∏ i ∈ Finset.range l,
        (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
      f T ≤ f (batchGreedySet f U q l) :=
  batch_greedy_approx h0 hf U hm
    (fun _ hi ↦ hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi))
    hTU hTm

/-- Supremum formulation of `batch_greedy_approx` over `U.powersetCard m` when nonempty. -/
theorem batch_greedy_approx_sup' {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    {U : Finset E} {m l : ℕ} (hm : 1 ≤ m) (hne : (U.powersetCard m).Nonempty)
    {q : ℕ → ℕ} (hq : ∀ i < l, q i ≤ m) :
    (1 - ∏ i ∈ Finset.range l,
        (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
      (U.powersetCard m).sup' hne f ≤ f (batchGreedySet f U q l) := by
  obtain ⟨T, hT, hsup⟩ := Finset.exists_mem_eq_sup' hne f
  rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTm⟩
  rw [hsup]
  exact batch_greedy_approx h0 hf U hm hq hTU hTm.le

/-- Combined cardinality and `U.powersetCard m` optimum guarantee when
`∑ i ∈ Finset.range l, q i = m` and `1 ≤ m ≤ U.card`. -/
theorem batch_greedy_approx_sup'_of_sum_eq {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : Monotone f)
    {U : Finset E} {m l : ℕ} (hm : 1 ≤ m) (hmU : m ≤ U.card) {q : ℕ → ℕ}
    (hsum : ∑ i ∈ Finset.range l, q i = m) :
    (batchGreedySet f U q l).card = m ∧
      (1 - ∏ i ∈ Finset.range l,
          (1 - (q i : ℝ) * supermodularityRatio f U (q i) * submodularityRatio f U m / m)) *
        (U.powersetCard m).sup' (Finset.powersetCard_nonempty.mpr hmU) f ≤
          f (batchGreedySet f U q l) :=
  ⟨card_batchGreedySet_eq_of_sum_eq f hsum hmU,
    batch_greedy_approx_sup' h0 hf hm (Finset.powersetCard_nonempty.mpr hmU) fun _ hi ↦
      hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)⟩

end FintypeBatchGreedy

end BatchGreedyEngine

end Optimization
