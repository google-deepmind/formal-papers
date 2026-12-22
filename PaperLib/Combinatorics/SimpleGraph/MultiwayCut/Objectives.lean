/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Canonical Multiway Graph Cut Objectives, Optimal Values, and Structural Bounds

This module extends `PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Basic` with the canonical
family of graph $k$-cut optimization objectives, proper-$k$-cut extrema, label-permutation
invariance, and structural bounds comparing Max-$k$-Cut, Judicious-$k$-Partition,
AntiCheeger-$k$-Cut, Cheeger, and Normalized cut values:

1. **Multiway cut objectives**: defines the seven main objectives
   (`PaperLib.SimpleGraph.judiciousPartitionObj`, `PaperLib.SimpleGraph.antiCheegerCutObj`,
   `PaperLib.SimpleGraph.minMaxCutObj`, `PaperLib.SimpleGraph.normalizedCutObj`,
   `PaperLib.SimpleGraph.ratioCutObj`, `PaperLib.SimpleGraph.cheegerCutObj`,
   `PaperLib.SimpleGraph.sparsestCutObj`) together with the four auxiliary objectives
   (`PaperLib.SimpleGraph.maxMinCutObj`, `PaperLib.SimpleGraph.antiCheegerTwoObj`,
   `PaperLib.SimpleGraph.cheegerTwoObj`, `PaperLib.SimpleGraph.sparsestTwoObj`), their `_def`
   equations, zero-weight identities, and nonnegativity under nonnegative edge weights.
2. **Proper $k$-cut finset and exact extrema (`PaperLib.SimpleGraph.properCuts`,
   `PaperLib.SimpleGraph.properCuts_nonempty_iff`)**: defines all nine optimal objective values via
   `Finset.sup'`/`Finset.inf'` whenever `0 < k` and `k ≤ Fintype.card V`, avoiding `sInf`/`sSup`.
3. **Label-permutation invariance (`σ : Equiv.Perm (Fin k)`)**: proves invariance of segments,
   properness, cut edges, cut values, and all eleven objectives.
4. **Structural bounds**: proves the Max-$k$-Cut lower bound on Judicious-$k$-Partition, the
   Max-$k$-Cut upper bound on AntiCheeger-$k$-Cut (for single cuts and optima), and the $k = 2$
   inequality `cheegerCutObj ≤ normalizedCutObj`.
5. **Concrete witnesses**: evaluates the objectives on $K_4$ and $K_3$, exhibiting bound
   sharpness and strict separation.

## Main declarations

- `PaperLib.SimpleGraph.judiciousPartitionObj`, `PaperLib.SimpleGraph.antiCheegerCutObj`,
  `PaperLib.SimpleGraph.minMaxCutObj`, `PaperLib.SimpleGraph.normalizedCutObj`,
  `PaperLib.SimpleGraph.ratioCutObj`, `PaperLib.SimpleGraph.cheegerCutObj`,
  `PaperLib.SimpleGraph.sparsestCutObj`, `PaperLib.SimpleGraph.maxMinCutObj`,
  `PaperLib.SimpleGraph.antiCheegerTwoObj`, `PaperLib.SimpleGraph.cheegerTwoObj`,
  `PaperLib.SimpleGraph.sparsestTwoObj`
- `PaperLib.SimpleGraph.properCuts`, `PaperLib.SimpleGraph.mem_properCuts_iff`,
  `PaperLib.SimpleGraph.properCuts_nonempty_iff`
- `PaperLib.SimpleGraph.optimalMaxCut`, `PaperLib.SimpleGraph.optimalMinCut`,
  `PaperLib.SimpleGraph.optimalJudiciousPartition`,
  `PaperLib.SimpleGraph.optimalAntiCheegerCut`, `PaperLib.SimpleGraph.optimalMinMaxCut`,
  `PaperLib.SimpleGraph.optimalNormalizedCut`, `PaperLib.SimpleGraph.optimalRatioCut`,
  `PaperLib.SimpleGraph.optimalCheegerCut`, `PaperLib.SimpleGraph.optimalSparsestCut`,
  `PaperLib.SimpleGraph.optimalMinCut_le_optimalMaxCut`
- `PaperLib.SimpleGraph.segment_comp_perm`,
  `PaperLib.SimpleGraph.isProperCut_comp_perm_iff`,
  `PaperLib.SimpleGraph.multiCutEdges_comp_perm`, `PaperLib.SimpleGraph.cutValue_comp_perm`
- `PaperLib.SimpleGraph.inv_k_mul_half_totalVolume_sub_cutValue_le_judiciousPartitionObj`,
  `PaperLib.SimpleGraph.inv_k_mul_half_totalVolume_sub_optimalMaxCut_le_optimalJudiciousPartition`,
  `PaperLib.SimpleGraph.antiCheegerCutObj_le_two_mul_cutValue_div_totalVolume`,
  `PaperLib.SimpleGraph.optimalAntiCheegerCut_le_two_mul_optimalMaxCut_div_totalVolume`,
  `PaperLib.SimpleGraph.cheegerCutObj_le_normalizedCutObj_finTwo`
- `PaperLib.SimpleGraph.objectives_witness_complete_finFour`,
  `PaperLib.SimpleGraph.objectives_witness_complete_finThree`

## References

- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  DOI `10.1007/978-3-642-24488-9`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1993, DOI `10.1007/978-3-642-78240-4`.
- A. Frieze and M. Jerrum, *Improved approximation algorithms for Max k-Cut and Max Bisection*,
  Lecture Notes in Computer Science, Springer, 1995, pp. 1–13, DOI `10.1007/3-540-59408-6_37`.
- B. Bollobás and A. D. Scott, *Exact Bounds for Judicious Partitions of Graphs*, Combinatorica
  19 (1999), no. 4, 473–486, DOI `10.1007/s004939970002`.
- B. Bollobás and A. D. Scott, *Problems and results on judicious partitions*, Random Structures &
  Algorithms 21 (2002), no. 3–4, 414–430, DOI `10.1002/rsa.10062`.
- G. Călinescu, H. Karloff, and Y. Rabani, *An Improved Approximation Algorithm for Multiway Cut*,
  J. Comput. System Sci. 60 (2000), no. 3, 564–574, DOI `10.1006/jcss.1999.1687`.
* Sihong Shao, Chuan Yang, *A Parallel Evolutionary Algorithm Framework for Graph $k$-CUT
  Problems*, arXiv:2607.17158 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Helpers and Canonical Multiway Cut Objectives -/

section Helpers

variable {V : Type*} {k : ℕ}

/-- Nonnegativity of `cutBoundary G w S` when edge weights on `G` are nonnegative. -/
lemma cutBoundary_nonneg {R : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {w : Sym2 V → R} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (S : Finset V) : 0 ≤ cutBoundary G w S := by
  classical
  rw [cutBoundary_eq_sum_edgeFinset]
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact hw u v (by simpa [mem_edgeFinset, mem_edgeSet] using (Finset.mem_filter.mp he).1)

private lemma weightedDeg_zero {R : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid R] (u : V) : weightedDeg G (0 : Sym2 V → R) u = 0 := by simp [weightedDeg_def]

private lemma subsetVolume_zero {R : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [AddCommMonoid R] (S : Finset V) :
    subsetVolume G (0 : Sym2 V → R) S = 0 := by simp [subsetVolume_def, weightedDeg_zero]

private lemma sup'_univ_comp_perm {α : Type*} [LinearOrder α] (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) (f : Fin k → α) :
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun p ↦ f (σ.symm p)) =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ Finset.le_sup' f (Finset.mem_univ _))
    (Finset.sup'_le _ _ fun p _ ↦ ?_)
  simpa using Finset.le_sup' (fun q ↦ f (σ.symm q)) (Finset.mem_univ (σ p))

private lemma inf'_univ_comp_perm {α : Type*} [LinearOrder α] (hk : 0 < k)
    (σ : Equiv.Perm (Fin k)) (f : Fin k → α) :
    Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun p ↦ f (σ.symm p)) =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f := by
  refine le_antisymm (Finset.le_inf' _ _ fun p _ ↦ ?_)
    (Finset.le_inf' _ _ fun p _ ↦ Finset.inf'_le f (Finset.mem_univ _))
  simpa using Finset.inf'_le (fun q ↦ f (σ.symm q)) (Finset.mem_univ (σ p))

end Helpers

section Objectives

variable {V : Type*} {k : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Objective function for Judicious-$k$-Partition:
$\frac{1}{2} \max_{p} (\mathrm{vol}(S_p) - \mathrm{cut}(\partial S_p))$. -/
noncomputable def judiciousPartitionObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  (1 / 2 : ℝ) * Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    subsetVolume G w (segment label p) - cutBoundary G w (segment label p)

lemma judiciousPartitionObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    judiciousPartitionObj G w label hk = (1 / 2 : ℝ) * Finset.univ.sup'
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
        subsetVolume G w (segment label p) - cutBoundary G w (segment label p) := by rfl

@[simp, grind =]
lemma judiciousPartitionObj_zero (label : V → Fin k) (hk : 0 < k) :
    judiciousPartitionObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [judiciousPartitionObj_def]
  simp_rw [subsetVolume_zero, cutBoundary_zero, Pi.zero_apply, sub_self]
  exact mul_eq_zero_of_right _ (Finset.sup'_const _ 0)

lemma judiciousPartitionObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ judiciousPartitionObj G w label hk :=
  mul_nonneg (by positivity) <| Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hk⟩)
    (sub_nonneg.mpr (cutBoundary_le_subsetVolume G hw _))

/-- Objective function for AntiCheeger-$k$-Cut:
$\min_{p} \frac{\mathrm{cut}(\partial S_p)}{\mathrm{vol}(S_p)}$. -/
noncomputable def antiCheegerCutObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

lemma antiCheegerCutObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    antiCheegerCutObj G w label hk = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) / subsetVolume G w (segment label p) := by rfl

@[simp, grind =]
lemma antiCheegerCutObj_zero (label : V → Fin k) (hk : 0 < k) :
    antiCheegerCutObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [antiCheegerCutObj_def]; simp_rw [subsetVolume_zero, cutBoundary_zero, Pi.zero_apply, div_zero]
  exact Finset.inf'_const _ 0

lemma antiCheegerCutObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ antiCheegerCutObj G w label hk :=
  Finset.le_inf' _ _ fun _ _ ↦ div_nonneg (cutBoundary_nonneg hw _) (subsetVolume_nonneg hw _)

/-- Objective function for MinMax-$k$-Cut: $\max_p \mathrm{cut}(\partial S_p)$. -/
noncomputable def minMaxCutObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦ cutBoundary G w (segment label p)

lemma minMaxCutObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    minMaxCutObj G w label hk = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) := by rfl

@[simp, grind =]
lemma minMaxCutObj_zero (label : V → Fin k) (hk : 0 < k) :
    minMaxCutObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [minMaxCutObj_def]; simp_rw [cutBoundary_zero, Pi.zero_apply]; exact Finset.sup'_const _ 0

lemma minMaxCutObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ minMaxCutObj G w label hk :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hk⟩) (cutBoundary_nonneg hw _)

/-- Objective function for Normalized-$k$-Cut:
$\sum_p \frac{\mathrm{cut}(\partial S_p)}{\mathrm{vol}(S_p)}$. -/
noncomputable def normalizedCutObj (w : Sym2 V → ℝ) (label : V → Fin k) : ℝ :=
  ∑ p : Fin k, cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

lemma normalizedCutObj_def (w : Sym2 V → ℝ) (label : V → Fin k) : normalizedCutObj G w label =
    ∑ p : Fin k, cutBoundary G w (segment label p) / subsetVolume G w (segment label p) := by rfl

@[simp, grind =]
lemma normalizedCutObj_zero (label : V → Fin k) :
    normalizedCutObj G (0 : Sym2 V → ℝ) label = 0 := by
  simp only [normalizedCutObj_def, subsetVolume_zero, cutBoundary_zero, Pi.zero_apply, div_zero,
    Finset.sum_const_zero]

lemma normalizedCutObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) : 0 ≤ normalizedCutObj G w label :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (cutBoundary_nonneg hw _) (subsetVolume_nonneg hw _)

/-- Objective function for Ratio-$k$-Cut: $\sum_p \frac{\mathrm{cut}(\partial S_p)}{|S_p|}$. -/
noncomputable def ratioCutObj (w : Sym2 V → ℝ) (label : V → Fin k) : ℝ :=
  ∑ p : Fin k, cutBoundary G w (segment label p) / ((segment label p).card : ℝ)

lemma ratioCutObj_def (w : Sym2 V → ℝ) (label : V → Fin k) : ratioCutObj G w label =
    ∑ p : Fin k, cutBoundary G w (segment label p) / ((segment label p).card : ℝ) := by rfl

@[simp, grind =]
lemma ratioCutObj_zero (label : V → Fin k) : ratioCutObj G (0 : Sym2 V → ℝ) label = 0 := by
  simp only [ratioCutObj_def, cutBoundary_zero, Pi.zero_apply, zero_div, Finset.sum_const_zero]

lemma ratioCutObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) : 0 ≤ ratioCutObj G w label :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (cutBoundary_nonneg hw _) (Nat.cast_nonneg _)

/-- Objective function for Cheeger-$k$-Cut:
$\max_p \frac{\mathrm{cut}(\partial S_p)}{\min\{\mathrm{vol}(S_p), \mathrm{vol}(S_p^c)\}}$. -/
noncomputable def cheegerCutObj [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k)
    (hk : 0 < k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    cutBoundary G w (segment label p) /
      min (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ)

lemma cheegerCutObj_def [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    cheegerCutObj G w label hk = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) /
        min (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ) := by
  rfl

@[simp, grind =]
lemma cheegerCutObj_zero [DecidableEq V] (label : V → Fin k) (hk : 0 < k) :
    cheegerCutObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [cheegerCutObj_def]; simp_rw [subsetVolume_zero, min_self, cutBoundary_zero, Pi.zero_apply,
    div_zero]; exact Finset.sup'_const _ 0

lemma cheegerCutObj_nonneg [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (hk : 0 < k) :
    0 ≤ cheegerCutObj G w label hk :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hk⟩) <| div_nonneg (cutBoundary_nonneg hw _)
    (le_min (subsetVolume_nonneg hw _) (subsetVolume_nonneg hw _))

/-- Objective function for Sparsest-$k$-Cut:
$\sum_p \frac{\mathrm{cut}(\partial S_p)}{\min\{(k-1)|S_p|, |S_p^c|\}}$. -/
noncomputable def sparsestCutObj [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k) : ℝ :=
  ∑ p : Fin k, cutBoundary G w (segment label p) /
    ((min ((k - 1) * (segment label p).card) (segment label p)ᶜ.card : ℕ) : ℝ)

lemma sparsestCutObj_def [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k) :
    sparsestCutObj G w label = ∑ p : Fin k, cutBoundary G w (segment label p) /
      ((min ((k - 1) * (segment label p).card) (segment label p)ᶜ.card : ℕ) : ℝ) := by rfl

@[simp, grind =]
lemma sparsestCutObj_zero [DecidableEq V] (label : V → Fin k) :
    sparsestCutObj G (0 : Sym2 V → ℝ) label = 0 := by
  simp only [sparsestCutObj_def, cutBoundary_zero, Pi.zero_apply, zero_div, Finset.sum_const_zero]

lemma sparsestCutObj_nonneg [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) : 0 ≤ sparsestCutObj G w label :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg (cutBoundary_nonneg hw _) (Nat.cast_nonneg _)

/-- Auxiliary MaxMin-$k$-Cut objective: $\min_p \mathrm{cut}(\partial S_p)$. -/
noncomputable def maxMinCutObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦ cutBoundary G w (segment label p)

lemma maxMinCutObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    maxMinCutObj G w label hk = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) := by rfl

@[simp, grind =]
lemma maxMinCutObj_zero (label : V → Fin k) (hk : 0 < k) :
    maxMinCutObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [maxMinCutObj_def]; simp_rw [cutBoundary_zero, Pi.zero_apply]; exact Finset.inf'_const _ 0

lemma maxMinCutObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ maxMinCutObj G w label hk :=
  Finset.le_inf' _ _ fun _ _ ↦ cutBoundary_nonneg hw _

/-- Auxiliary AntiCheeger$_2$-$k$-Cut objective:
$\min_p \frac{\mathrm{cut}(\partial S_p)}{\max\{\mathrm{vol}(S_p), \mathrm{vol}(S_p^c)\}}$. -/
noncomputable def antiCheegerTwoObj [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k)
    (hk : 0 < k) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    cutBoundary G w (segment label p) /
      max (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ)

lemma antiCheegerTwoObj_def [DecidableEq V] (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    antiCheegerTwoObj G w label hk = Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) /
        max (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ) := by
  rfl

@[simp, grind =]
lemma antiCheegerTwoObj_zero [DecidableEq V] (label : V → Fin k) (hk : 0 < k) :
    antiCheegerTwoObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [antiCheegerTwoObj_def]; simp_rw [subsetVolume_zero, max_self, cutBoundary_zero, Pi.zero_apply,
    div_zero]; exact Finset.inf'_const _ 0

lemma antiCheegerTwoObj_nonneg [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (hk : 0 < k) :
    0 ≤ antiCheegerTwoObj G w label hk :=
  Finset.le_inf' _ _ fun _ _ ↦
    div_nonneg (cutBoundary_nonneg hw _) (le_sup_of_le_left (subsetVolume_nonneg hw _))

/-- Auxiliary Cheeger$_2$-$k$-Cut objective:
$\max_p \frac{\mathrm{cut}(\partial S_p)}{\mathrm{vol}(S_p)}$. -/
noncomputable def cheegerTwoObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

lemma cheegerTwoObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    cheegerTwoObj G w label hk = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) / subsetVolume G w (segment label p) := by rfl

@[simp, grind =]
lemma cheegerTwoObj_zero (label : V → Fin k) (hk : 0 < k) :
    cheegerTwoObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [cheegerTwoObj_def]; simp_rw [subsetVolume_zero, cutBoundary_zero, Pi.zero_apply, div_zero]
  exact Finset.sup'_const _ 0

lemma cheegerTwoObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ cheegerTwoObj G w label hk :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hk⟩)
    (div_nonneg (cutBoundary_nonneg hw _) (subsetVolume_nonneg hw _))

/-- Auxiliary Sparsest$_2$-$k$-Cut objective: $\max_p \frac{\mathrm{cut}(\partial S_p)}{|S_p|}$. -/
noncomputable def sparsestTwoObj (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    cutBoundary G w (segment label p) / ((segment label p).card : ℝ)

lemma sparsestTwoObj_def (w : Sym2 V → ℝ) (label : V → Fin k) (hk : 0 < k) :
    sparsestTwoObj G w label hk = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
      cutBoundary G w (segment label p) / ((segment label p).card : ℝ) := by rfl

@[simp, grind =]
lemma sparsestTwoObj_zero (label : V → Fin k) (hk : 0 < k) :
    sparsestTwoObj G (0 : Sym2 V → ℝ) label hk = 0 := by
  rw [sparsestTwoObj_def]; simp_rw [cutBoundary_zero, Pi.zero_apply, zero_div]
  exact Finset.sup'_const _ 0

lemma sparsestTwoObj_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (label : V → Fin k) (hk : 0 < k) : 0 ≤ sparsestTwoObj G w label hk :=
  Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hk⟩)
    (div_nonneg (cutBoundary_nonneg hw _) (Nat.cast_nonneg _))

end Objectives

/-! ### 2. Proper $k$-Cut Finset and Exact Optimal Values -/

section ProperCuts

variable {V : Type*} {k : ℕ}

/-- The finite set of all proper $k$-cut labelings `V → Fin k`. -/
noncomputable def properCuts (V : Type*) [Fintype V] (k : ℕ) : Finset (V → Fin k) := by
  classical exact Finset.univ.filter IsProperCut

@[simp, grind =]
lemma mem_properCuts_iff [Fintype V] {label : V → Fin k} :
    label ∈ properCuts V k ↔ IsProperCut label := by classical simp [properCuts]

/-- For `0 < k`, the finite set of proper $k$-cuts on `V` is nonempty iff `k ≤ Fintype.card V`. -/
theorem properCuts_nonempty_iff [Fintype V] (hk : 0 < k) :
    (properCuts V k).Nonempty ↔ k ≤ Fintype.card V := by
  simp only [Finset.Nonempty, mem_properCuts_iff]; exact exists_isProperCut_iff hk

end ProperCuts

section OptimalValues

variable {V : Type*} {k : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Exact optimal value of Max-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalMaxCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).sup' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ cutValue G w label

lemma optimalMaxCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMaxCut G w hk hcard = (properCuts V k).sup'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ cutValue G w label := by rfl

@[simp, grind =]
lemma optimalMaxCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMaxCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  have hcut : ∀ l : V → Fin k, cutValue G (0 : Sym2 V → ℝ) l = 0 := fun _ ↦ by simp [cutValue_def]
  simp only [optimalMaxCut_def, hcut, Finset.sup'_const]

lemma le_optimalMaxCut_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    cutValue G w label ≤ optimalMaxCut G w hk hcard :=
  Finset.le_sup' (fun l ↦ cutValue G w l) (mem_properCuts_iff.mpr hprop)

lemma optimalMaxCut_le_iff (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) {b : ℝ} :
    optimalMaxCut G w hk hcard ≤ b ↔
      ∀ label : V → Fin k, IsProperCut label → cutValue G w label ≤ b := by
  simp [optimalMaxCut_def, Finset.sup'_le_iff]

lemma exists_isProperCut_eq_optimalMaxCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) :
    ∃ label : V → Fin k, IsProperCut label ∧ optimalMaxCut G w hk hcard = cutValue G w label := by
  obtain ⟨l, hm, heq⟩ :=
    Finset.exists_mem_eq_sup' ((properCuts_nonempty_iff hk).mpr hcard) (fun l ↦ cutValue G w l)
  exact ⟨l, mem_properCuts_iff.mp hm, heq⟩

lemma optimalMaxCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalMaxCut G w hk hcard := by
  obtain ⟨label, hmem⟩ := (properCuts_nonempty_iff hk).mpr hcard
  exact (cutValue_nonneg hw label).trans
    (le_optimalMaxCut_of_isProperCut G w hk hcard (mem_properCuts_iff.mp hmem))

/-- Exact optimal value of Min-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalMinCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ cutValue G w label

lemma optimalMinCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMinCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ cutValue G w label := by rfl

@[simp, grind =]
lemma optimalMinCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMinCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  have hcut : ∀ l : V → Fin k, cutValue G (0 : Sym2 V → ℝ) l = 0 := fun _ ↦ by simp [cutValue_def]
  simp only [optimalMinCut_def, hcut, Finset.inf'_const]

lemma optimalMinCut_le_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    optimalMinCut G w hk hcard ≤ cutValue G w label :=
  Finset.inf'_le (fun l ↦ cutValue G w l) (mem_properCuts_iff.mpr hprop)

lemma optimalMinCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalMinCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ cutValue_nonneg hw label

/-- On any graph admitting a proper $k$-cut, `optimalMinCut ≤ optimalMaxCut`. -/
theorem optimalMinCut_le_optimalMaxCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : optimalMinCut G w hk hcard ≤ optimalMaxCut G w hk hcard := by
  obtain ⟨label, hmem⟩ := (properCuts_nonempty_iff hk).mpr hcard
  have hprop := mem_properCuts_iff.mp hmem
  exact (optimalMinCut_le_of_isProperCut G w hk hcard hprop).trans
    (le_optimalMaxCut_of_isProperCut G w hk hcard hprop)

/-- Exact optimal value of Judicious-$k$-Partition over all proper $k$-cuts. -/
noncomputable def optimalJudiciousPartition (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    judiciousPartitionObj G w label hk

lemma optimalJudiciousPartition_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalJudiciousPartition G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
        judiciousPartitionObj G w label hk := by rfl

@[simp, grind =]
lemma optimalJudiciousPartition_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalJudiciousPartition G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalJudiciousPartition_def, judiciousPartitionObj_zero, Finset.inf'_const]

lemma optimalJudiciousPartition_le_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    optimalJudiciousPartition G w hk hcard ≤ judiciousPartitionObj G w label hk :=
  Finset.inf'_le (fun l ↦ judiciousPartitionObj G w l hk) (mem_properCuts_iff.mpr hprop)

lemma le_optimalJudiciousPartition_iff (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {a : ℝ} : a ≤ optimalJudiciousPartition G w hk hcard ↔
      ∀ label : V → Fin k, IsProperCut label → a ≤ judiciousPartitionObj G w label hk := by
  simp [optimalJudiciousPartition_def, Finset.le_inf'_iff]

lemma optimalJudiciousPartition_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalJudiciousPartition G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ judiciousPartitionObj_nonneg G hw label hk

/-- Exact optimal value of AntiCheeger-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalAntiCheegerCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).sup' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    antiCheegerCutObj G w label hk

lemma optimalAntiCheegerCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalAntiCheegerCut G w hk hcard = (properCuts V k).sup'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
        antiCheegerCutObj G w label hk := by
  rfl

@[simp, grind =]
lemma optimalAntiCheegerCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalAntiCheegerCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalAntiCheegerCut_def, antiCheegerCutObj_zero, Finset.sup'_const]

lemma le_optimalAntiCheegerCut_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    antiCheegerCutObj G w label hk ≤ optimalAntiCheegerCut G w hk hcard :=
  Finset.le_sup' (fun l ↦ antiCheegerCutObj G w l hk) (mem_properCuts_iff.mpr hprop)

lemma optimalAntiCheegerCut_le_iff (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V)
    {b : ℝ} : optimalAntiCheegerCut G w hk hcard ≤ b ↔
      ∀ label : V → Fin k, IsProperCut label → antiCheegerCutObj G w label hk ≤ b := by
  simp [optimalAntiCheegerCut_def, Finset.sup'_le_iff]

lemma optimalAntiCheegerCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalAntiCheegerCut G w hk hcard := by
  obtain ⟨label, hmem⟩ := (properCuts_nonempty_iff hk).mpr hcard
  exact (antiCheegerCutObj_nonneg G hw label hk).trans
    (le_optimalAntiCheegerCut_of_isProperCut G w hk hcard (mem_properCuts_iff.mp hmem))

/-- Exact optimal value of MinMax-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalMinMaxCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    minMaxCutObj G w label hk

lemma optimalMinMaxCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMinMaxCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ minMaxCutObj G w label hk := by rfl

@[simp, grind =]
lemma optimalMinMaxCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalMinMaxCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalMinMaxCut_def, minMaxCutObj_zero, Finset.inf'_const]

lemma optimalMinMaxCut_le_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V)
    {label : V → Fin k} (hprop : IsProperCut label) :
    optimalMinMaxCut G w hk hcard ≤ minMaxCutObj G w label hk :=
  Finset.inf'_le (fun l ↦ minMaxCutObj G w l hk) (mem_properCuts_iff.mpr hprop)

lemma optimalMinMaxCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalMinMaxCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ minMaxCutObj_nonneg G hw label hk

/-- Exact optimal value of Normalized-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalNormalizedCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    normalizedCutObj G w label

lemma optimalNormalizedCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalNormalizedCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ normalizedCutObj G w label := by rfl

@[simp, grind =]
lemma optimalNormalizedCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalNormalizedCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalNormalizedCut_def, normalizedCutObj_zero, Finset.inf'_const]

lemma optimalNormalizedCut_le_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    optimalNormalizedCut G w hk hcard ≤ normalizedCutObj G w label :=
  Finset.inf'_le (fun l ↦ normalizedCutObj G w l) (mem_properCuts_iff.mpr hprop)

lemma optimalNormalizedCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalNormalizedCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ normalizedCutObj_nonneg G hw label

/-- Exact optimal value of Ratio-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalRatioCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ ratioCutObj G w label

lemma optimalRatioCut_def (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalRatioCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ ratioCutObj G w label := by rfl

@[simp, grind =]
lemma optimalRatioCut_zero (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalRatioCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalRatioCut_def, ratioCutObj_zero, Finset.inf'_const]

lemma optimalRatioCut_le_of_isProperCut (w : Sym2 V → ℝ) (hk : 0 < k) (hcard : k ≤ Fintype.card V)
    {label : V → Fin k} (hprop : IsProperCut label) :
    optimalRatioCut G w hk hcard ≤ ratioCutObj G w label :=
  Finset.inf'_le (fun l ↦ ratioCutObj G w l) (mem_properCuts_iff.mpr hprop)

lemma optimalRatioCut_nonneg {w : Sym2 V → ℝ} (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v))
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) : 0 ≤ optimalRatioCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ ratioCutObj_nonneg G hw label

/-- Exact optimal value of Cheeger-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalCheegerCut [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    cheegerCutObj G w label hk

lemma optimalCheegerCut_def [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : optimalCheegerCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ cheegerCutObj G w label hk := by rfl

@[simp, grind =]
lemma optimalCheegerCut_zero [DecidableEq V] (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalCheegerCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalCheegerCut_def, cheegerCutObj_zero, Finset.inf'_const]

lemma optimalCheegerCut_le_of_isProperCut [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    optimalCheegerCut G w hk hcard ≤ cheegerCutObj G w label hk :=
  Finset.inf'_le (fun l ↦ cheegerCutObj G w l hk) (mem_properCuts_iff.mpr hprop)

lemma optimalCheegerCut_nonneg [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    0 ≤ optimalCheegerCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ cheegerCutObj_nonneg G hw label hk

/-- Exact optimal value of Sparsest-$k$-Cut over all proper $k$-cuts. -/
noncomputable def optimalSparsestCut [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : ℝ :=
  (properCuts V k).inf' ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦
    sparsestCutObj G w label

lemma optimalSparsestCut_def [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) : optimalSparsestCut G w hk hcard = (properCuts V k).inf'
      ((properCuts_nonempty_iff hk).mpr hcard) fun label ↦ sparsestCutObj G w label := by rfl

@[simp, grind =]
lemma optimalSparsestCut_zero [DecidableEq V] (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    optimalSparsestCut G (0 : Sym2 V → ℝ) hk hcard = 0 := by
  simp only [optimalSparsestCut_def, sparsestCutObj_zero, Finset.inf'_const]

lemma optimalSparsestCut_le_of_isProperCut [DecidableEq V] (w : Sym2 V → ℝ) (hk : 0 < k)
    (hcard : k ≤ Fintype.card V) {label : V → Fin k} (hprop : IsProperCut label) :
    optimalSparsestCut G w hk hcard ≤ sparsestCutObj G w label :=
  Finset.inf'_le (fun l ↦ sparsestCutObj G w l) (mem_properCuts_iff.mpr hprop)

lemma optimalSparsestCut_nonneg [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    0 ≤ optimalSparsestCut G w hk hcard :=
  Finset.le_inf' _ _ fun label _ ↦ sparsestCutObj_nonneg G hw label

end OptimalValues

/-! ### 3. Label-Permutation Invariance -/

section PermutationBasic

variable {V : Type*} {k : ℕ}

@[simp, grind =]
lemma segment_comp_perm [Fintype V] (σ : Equiv.Perm (Fin k)) (label : V → Fin k) (p : Fin k) :
    segment (σ ∘ label) p = segment label (σ.symm p) := by
  ext v; simp only [mem_segment_iff, Function.comp_apply]; exact σ.eq_symm_apply.symm

@[grind =]
lemma isProperCut_comp_perm_iff [Fintype V] (σ : Equiv.Perm (Fin k)) (label : V → Fin k) :
    IsProperCut (σ ∘ label) ↔ IsProperCut label := by
  simp only [isProperCut_iff, segment_comp_perm]
  exact ⟨fun h p ↦ by simpa using h (σ p), fun h p ↦ h (σ.symm p)⟩

end PermutationBasic

section PermutationObjectives

variable {V R : Type*} {k : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

@[simp, grind =]
lemma multiCutEdges_comp_perm (σ : Equiv.Perm (Fin k)) (label : V → Fin k) :
    multiCutEdges G (σ ∘ label) = multiCutEdges G label := by
  ext e; induction e using Sym2.inductionOn with | _ u v => simp [σ.injective.ne_iff]

@[simp, grind =]
lemma cutValue_comp_perm (w : Sym2 V → R) [AddCommMonoid R] (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) : cutValue G w (σ ∘ label) = cutValue G w label := by
  simp only [cutValue_def, multiCutEdges_comp_perm]

@[simp, grind =]
lemma judiciousPartitionObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) (hk : 0 < k) :
    judiciousPartitionObj G w (σ ∘ label) hk = judiciousPartitionObj G w label hk := by
  simp only [judiciousPartitionObj_def, segment_comp_perm]; congr 1
  exact sup'_univ_comp_perm hk σ fun p ↦
    subsetVolume G w (segment label p) - cutBoundary G w (segment label p)

@[simp, grind =]
lemma antiCheegerCutObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) (hk : 0 < k) :
    antiCheegerCutObj G w (σ ∘ label) hk = antiCheegerCutObj G w label hk := by
  simp only [antiCheegerCutObj_def, segment_comp_perm]
  exact inf'_univ_comp_perm hk σ fun p ↦
    cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

@[simp, grind =]
lemma minMaxCutObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k)
    (hk : 0 < k) : minMaxCutObj G w (σ ∘ label) hk = minMaxCutObj G w label hk := by
  simp only [minMaxCutObj_def, segment_comp_perm]
  exact sup'_univ_comp_perm hk σ fun p ↦ cutBoundary G w (segment label p)

@[simp, grind =]
lemma normalizedCutObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k) :
    normalizedCutObj G w (σ ∘ label) = normalizedCutObj G w label := by
  simp only [normalizedCutObj_def, segment_comp_perm]
  exact Equiv.sum_comp σ.symm fun p ↦
    cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

@[simp, grind =]
lemma ratioCutObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k) :
    ratioCutObj G w (σ ∘ label) = ratioCutObj G w label := by
  simp only [ratioCutObj_def, segment_comp_perm]
  exact Equiv.sum_comp σ.symm fun p ↦
    cutBoundary G w (segment label p) / ((segment label p).card : ℝ)

@[simp, grind =]
lemma cheegerCutObj_comp_perm [DecidableEq V] (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) (hk : 0 < k) :
    cheegerCutObj G w (σ ∘ label) hk = cheegerCutObj G w label hk := by
  simp only [cheegerCutObj_def, segment_comp_perm]
  exact sup'_univ_comp_perm hk σ fun p ↦ cutBoundary G w (segment label p) /
    min (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ)

@[simp, grind =]
lemma sparsestCutObj_comp_perm [DecidableEq V] (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) : sparsestCutObj G w (σ ∘ label) = sparsestCutObj G w label := by
  simp only [sparsestCutObj_def, segment_comp_perm]
  exact Equiv.sum_comp σ.symm fun p ↦ cutBoundary G w (segment label p) /
    ((min ((k - 1) * (segment label p).card) (segment label p)ᶜ.card : ℕ) : ℝ)

@[simp, grind =]
lemma maxMinCutObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k)
    (hk : 0 < k) : maxMinCutObj G w (σ ∘ label) hk = maxMinCutObj G w label hk := by
  simp only [maxMinCutObj_def, segment_comp_perm]
  exact inf'_univ_comp_perm hk σ fun p ↦ cutBoundary G w (segment label p)

@[simp, grind =]
lemma antiCheegerTwoObj_comp_perm [DecidableEq V] (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k))
    (label : V → Fin k) (hk : 0 < k) :
    antiCheegerTwoObj G w (σ ∘ label) hk = antiCheegerTwoObj G w label hk := by
  simp only [antiCheegerTwoObj_def, segment_comp_perm]
  exact inf'_univ_comp_perm hk σ fun p ↦ cutBoundary G w (segment label p) /
    max (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ)

@[simp, grind =]
lemma cheegerTwoObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k)
    (hk : 0 < k) : cheegerTwoObj G w (σ ∘ label) hk = cheegerTwoObj G w label hk := by
  simp only [cheegerTwoObj_def, segment_comp_perm]
  exact sup'_univ_comp_perm hk σ fun p ↦
    cutBoundary G w (segment label p) / subsetVolume G w (segment label p)

@[simp, grind =]
lemma sparsestTwoObj_comp_perm (w : Sym2 V → ℝ) (σ : Equiv.Perm (Fin k)) (label : V → Fin k)
    (hk : 0 < k) : sparsestTwoObj G w (σ ∘ label) hk = sparsestTwoObj G w label hk := by
  simp only [sparsestTwoObj_def, segment_comp_perm]
  exact sup'_univ_comp_perm hk σ fun p ↦
    cutBoundary G w (segment label p) / ((segment label p).card : ℝ)

end PermutationObjectives

/-! ### 4. Structural Bounds Among Cut Objectives -/

section Bounds

variable {V : Type*} {k : ℕ} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Lower bound relating Judicious-$k$-Partition to the cut value of any $k$-way labeling:
$\frac{1}{k} \left(\frac{1}{2}\mathrm{vol}(V) - \mathrm{cut}(\vec{S})\right) \le
\frac{1}{2}\max_p (\mathrm{vol}(S_p) - \mathrm{cut}(\partial S_p))$. -/
theorem inv_k_mul_half_totalVolume_sub_cutValue_le_judiciousPartitionObj (w : Sym2 V → ℝ)
    (label : V → Fin k) (hk : 0 < k) :
    (1 / (k : ℝ)) * ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - cutValue G w label) ≤
      judiciousPartitionObj G w label hk := by
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun p ↦
    subsetVolume G w (segment label p) - cutBoundary G w (segment label p)
  have hsum : subsetVolume G w Finset.univ - 2 * cutValue G w label ≤ (k : ℝ) * M := by
    rw [← sum_subsetVolume_sub_cutBoundary_eq G w label]
    calc
      ∑ p : Fin k, (subsetVolume G w (segment label p) - cutBoundary G w (segment label p)) ≤
          ∑ _ : Fin k, M := Finset.sum_le_sum fun p _ ↦
        Finset.le_sup' (fun q ↦ subsetVolume G w (segment label q) -
          cutBoundary G w (segment label q)) (Finset.mem_univ p)
      _ = (k : ℝ) * M := by simp
  have hdiv : (1 / (k : ℝ)) * (subsetVolume G w Finset.univ - 2 * cutValue G w label) ≤ M := by
    rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hk)]; exact hsum
  rw [judiciousPartitionObj_def]
  change (1 / (k : ℝ)) * ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - cutValue G w label) ≤
    (1 / 2 : ℝ) * M
  linarith

/-- Optimal Max-$k$-Cut lower bound on `optimalJudiciousPartition`:
$\frac{1}{k} \left(\frac{1}{2}\mathrm{vol}(V) - \textsc{Max}\text{-}k\text{-}\textsc{Cut}(G)\right)
\le \textsc{Judicious}\text{-}k\text{-}\textsc{Partition}(G)$. -/
theorem inv_k_mul_half_totalVolume_sub_optimalMaxCut_le_optimalJudiciousPartition (w : Sym2 V → ℝ)
    (hk : 0 < k) (hcard : k ≤ Fintype.card V) :
    (1 / (k : ℝ)) *
        ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - optimalMaxCut G w hk hcard) ≤
      optimalJudiciousPartition G w hk hcard := by
  refine (le_optimalJudiciousPartition_iff G w hk hcard).mpr fun label hprop ↦ ?_
  have hcut := le_optimalMaxCut_of_isProperCut G w hk hcard hprop
  have hmono : (1 / (k : ℝ)) *
      ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - optimalMaxCut G w hk hcard) ≤
      (1 / (k : ℝ)) * ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - cutValue G w label) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hcut _) (by positivity)
  exact hmono.trans (inv_k_mul_half_totalVolume_sub_cutValue_le_judiciousPartitionObj G w label hk)

/-- Upper bound on AntiCheeger-$k$-Cut in terms of the cut value and total volume:
for nonnegative edge weights and positive total volume,
$\min_p \frac{\mathrm{cut}(\partial S_p)}{\mathrm{vol}(S_p)} \le
\frac{2\,\mathrm{cut}(\vec{S})}{\mathrm{vol}(V)}$. -/
theorem antiCheegerCutObj_le_two_mul_cutValue_div_totalVolume {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin k) (hk : 0 < k)
    (hvol : 0 < subsetVolume G w Finset.univ) :
    antiCheegerCutObj G w label hk ≤ (2 * cutValue G w label) / subsetVolume G w Finset.univ := by
  let α : ℝ := antiCheegerCutObj G w label hk
  have hterm : ∀ p : Fin k,
      α * subsetVolume G w (segment label p) ≤ cutBoundary G w (segment label p) := by
    intro p
    by_cases hp0 : subsetVolume G w (segment label p) = 0
    · rw [hp0, mul_zero]; exact cutBoundary_nonneg hw _
    · have hppos := lt_of_le_of_ne (subsetVolume_nonneg hw _) (Ne.symm hp0)
      exact (le_div_iff₀ hppos).mp (Finset.inf'_le _ (Finset.mem_univ p))
  have hsum : α * subsetVolume G w Finset.univ ≤ 2 * cutValue G w label := by
    calc
      α * subsetVolume G w Finset.univ = α * ∑ p : Fin k, subsetVolume G w (segment label p) := by
        rw [sum_subsetVolume_segment_eq_totalVolume]
      _ = ∑ p : Fin k, α * subsetVolume G w (segment label p) := by rw [Finset.mul_sum]
      _ ≤ ∑ p : Fin k, cutBoundary G w (segment label p) := Finset.sum_le_sum fun p _ ↦ hterm p
      _ = 2 * cutValue G w label := (two_mul_cutValue_eq_sum_cutBoundary G w label).symm
  exact (le_div_iff₀ hvol).mpr hsum

/-- Optimal Max-$k$-Cut upper bound on `optimalAntiCheegerCut`:
$\textsc{AntiCheeger}\text{-}k\text{-}\textsc{Cut}(G) \le
\frac{2\,\textsc{Max}\text{-}k\text{-}\textsc{Cut}(G)}{\mathrm{vol}(V)}$. -/
theorem optimalAntiCheegerCut_le_two_mul_optimalMaxCut_div_totalVolume {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (hk : 0 < k) (hcard : k ≤ Fintype.card V)
    (hvol : 0 < subsetVolume G w Finset.univ) :
    optimalAntiCheegerCut G w hk hcard ≤
      (2 * optimalMaxCut G w hk hcard) / subsetVolume G w Finset.univ := by
  refine (optimalAntiCheegerCut_le_iff G w hk hcard).mpr fun label hprop ↦ ?_
  have hbound := antiCheegerCutObj_le_two_mul_cutValue_div_totalVolume G hw label hk hvol
  have hcut := le_optimalMaxCut_of_isProperCut G w hk hcard hprop
  refine hbound.trans (div_le_div_of_nonneg_right ?_ hvol.le); linarith

/-- For $k = 2$ and nonnegative edge weights, `cheegerCutObj ≤ normalizedCutObj`. -/
theorem cheegerCutObj_le_normalizedCutObj_finTwo [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (label : V → Fin 2) :
    cheegerCutObj G w label (by decide) ≤ normalizedCutObj G w label := by
  let a : ℝ := cutBoundary G w (segment label 0)
  let b : ℝ := subsetVolume G w (segment label 0)
  let c : ℝ := subsetVolume G w (segment label 1)
  have ha : 0 ≤ a := cutBoundary_nonneg hw _
  have hb : 0 ≤ b := subsetVolume_nonneg hw _
  have hc : 0 ≤ c := subsetVolume_nonneg hw _
  have h1c : cutBoundary G w (segment label 1) = a := by
    rw [← segment_zero_compl_finTwo label, cutBoundary_compl]
  have hcheeg : cheegerCutObj G w label (by decide) = a / min b c := by
    rw [cheegerCutObj_def]
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
    · fin_cases p
      · simp [a, b, c, segment_zero_compl_finTwo]
      · simp [a, b, c, h1c, segment_one_compl_finTwo, min_comm]
    · have h0 := Finset.le_sup' (fun p : Fin 2 ↦ cutBoundary G w (segment label p) /
          min (subsetVolume G w (segment label p)) (subsetVolume G w (segment label p)ᶜ))
        (Finset.mem_univ (0 : Fin 2))
      simpa [a, b, c, segment_zero_compl_finTwo] using h0
  have hnorm : normalizedCutObj G w label = a / b + a / c := by
    rw [normalizedCutObj_def, Fin.sum_univ_two]; simp [a, b, c, h1c]
  rw [hcheeg, hnorm]
  rcases le_total b c with hbc | hcb
  · rw [min_eq_left hbc]; exact le_add_of_nonneg_right (div_nonneg ha hc)
  · rw [min_eq_right hcb]; exact le_add_of_nonneg_left (div_nonneg ha hb)

/-- For $k = 2$ and nonnegative edge weights on graphs with at least two vertices,
`optimalCheegerCut ≤ optimalNormalizedCut`. -/
theorem optimalCheegerCut_le_optimalNormalizedCut_finTwo [DecidableEq V] {w : Sym2 V → ℝ}
    (hw : ∀ u v, G.Adj u v → 0 ≤ w s(u, v)) (hcard : 2 ≤ Fintype.card V) :
    optimalCheegerCut G w (by decide) hcard ≤ optimalNormalizedCut G w (by decide) hcard := by
  refine Finset.le_inf' _ _ fun label hmem ↦ ?_
  exact (optimalCheegerCut_le_of_isProperCut G w (by decide) hcard
    (mem_properCuts_iff.mp hmem)).trans (cheegerCutObj_le_normalizedCutObj_finTwo G hw label)

end Bounds

/-! ### 5. Concrete Evaluation and Bound-Sharpness Witnesses -/

section Witnesses

private lemma subsetVolume_top_const_one {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    subsetVolume (⊤ : SimpleGraph V) (fun _ ↦ (1 : ℝ)) S =
      (S.card : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hdeg : ∀ u : V, weightedDeg (⊤ : SimpleGraph V) (fun _ ↦ (1 : ℝ)) u =
      ((Fintype.card V - 1 : ℕ) : ℝ) := fun u ↦ by
    rw [weightedDeg_def, neighborFinset_top, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_compl, Finset.card_singleton]
  simp [subsetVolume_def, hdeg]

private lemma cutBoundary_top_const_one {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    cutBoundary (⊤ : SimpleGraph V) (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) * (Sᶜ.card : ℝ) := by
  rw [cutBoundary_eq_sum_neighborFinset]
  have hterm : ∀ u ∈ S,
      (∑ v ∈ (⊤ : SimpleGraph V).neighborFinset u with v ∉ S, (1 : ℝ)) = (Sᶜ.card : ℝ) := by
    intro u hu; rw [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext v
    simp only [Finset.mem_filter, neighborFinset_top, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨fun hvu ↦ hv (hvu ▸ hu), hv⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma sup'_univ_finTwo (hk : 0 < 2) (f : Fin 2 → ℝ) :
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases p <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma inf'_univ_finTwo (hk : 0 < 2) (f : Fin 2 → ℝ) :
    Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f = min (f 0) (f 1) := by
  refine le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun p _ ↦ ?_)
  fin_cases p <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma sup'_univ_finThree (hk : 0 < 3) (f : Fin 3 → ℝ) :
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f = max (f 0) (max (f 1) (f 2)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2))))
  fin_cases p <;>
    [exact le_max_left _ _; exact le_max_of_le_right (le_max_left _ _);
      exact le_max_of_le_right (le_max_right _ _)]

private lemma inf'_univ_finThree (hk : 0 < 3) (f : Fin 3 → ℝ) :
    Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f = min (f 0) (min (f 1) (f 2)) := by
  refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ 0))
    (le_min (Finset.inf'_le f (Finset.mem_univ 1)) (Finset.inf'_le f (Finset.mem_univ 2))))
    (Finset.le_inf' _ _ fun p _ ↦ ?_)
  fin_cases p <;>
    [exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _);
      exact (min_le_right _ _).trans (min_le_right _ _)]

/-- Evaluation and bound sharpness witness on $K_4$ for the balanced $2$-cut
`fun v ↦ if v.1 < 2 then 0 else 1` with unit edge weights: every main objective is strictly
positive and both Max-$2$-Cut bounds hold with equality. -/
theorem objectives_witness_complete_finFour :
    let G : SimpleGraph (Fin 4) := ⊤
    let w : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    let l : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
    IsProperCut l ∧ cutValue G w l = 4 ∧ judiciousPartitionObj G w l (by decide) = 1 ∧
      antiCheegerCutObj G w l (by decide) = 2 / 3 ∧ normalizedCutObj G w l = 4 / 3 ∧
      cheegerCutObj G w l (by decide) = 2 / 3 ∧ sparsestCutObj G w l = 4 ∧
      0 < judiciousPartitionObj G w l (by decide) ∧ 0 < antiCheegerCutObj G w l (by decide) ∧
      0 < normalizedCutObj G w l ∧ 0 < cheegerCutObj G w l (by decide) ∧
      0 < sparsestCutObj G w l ∧
      (1 / (2 : ℝ)) * ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - cutValue G w l) =
        judiciousPartitionObj G w l (by decide) ∧
      antiCheegerCutObj G w l (by decide) =
        (2 * cutValue G w l) / subsetVolume G w Finset.univ := by
  intro G w l
  have hprop : IsProperCut l := (isProperCut_iff_surjective l).mpr fun p ↦ by
    fin_cases p <;> [exact ⟨0, by simp [l]⟩; exact ⟨2, by simp [l]⟩]
  have hc0 : (segment l 0).card = 2 := by decide
  have hc1 : (segment l 1).card = 2 := by decide
  have hcc0 : (segment l 0)ᶜ.card = 2 := by decide
  have hcc1 : (segment l 1)ᶜ.card = 2 := by decide
  have hvolU : subsetVolume G w Finset.univ = 12 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one]; norm_num
  have hv0 : subsetVolume G w (segment l 0) = 6 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one, hc0]; norm_num
  have hv1 : subsetVolume G w (segment l 1) = 6 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one, hc1]; norm_num
  have hb0 : cutBoundary G w (segment l 0) = 4 := by
    dsimp only [G, w]; rw [cutBoundary_top_const_one, hc0, hcc0]; norm_num
  have hb1 : cutBoundary G w (segment l 1) = 4 := by
    dsimp only [G, w]; rw [cutBoundary_top_const_one, hc1, hcc1]; norm_num
  have hcut : cutValue G w l = 4 := by
    have hhalf := half_sum_cutBoundary_eq_cutValue G w l
    rw [Fin.sum_univ_two, hb0, hb1] at hhalf; linarith
  have hjp : judiciousPartitionObj G w l (by decide) = 1 := by
    rw [judiciousPartitionObj_def, sup'_univ_finTwo (by decide), hv0, hv1, hb0, hb1]; norm_num
  have hac : antiCheegerCutObj G w l (by decide) = 2 / 3 := by
    rw [antiCheegerCutObj_def, inf'_univ_finTwo (by decide), hv0, hv1, hb0, hb1]; norm_num
  have hnc : normalizedCutObj G w l = 4 / 3 := by
    rw [normalizedCutObj_def, Fin.sum_univ_two, hv0, hv1, hb0, hb1]; norm_num
  have hch : cheegerCutObj G w l (by decide) = 2 / 3 := by
    rw [cheegerCutObj_def, sup'_univ_finTwo (by decide), segment_zero_compl_finTwo,
      segment_one_compl_finTwo, hv0, hv1, hb0, hb1]; norm_num
  have hsp : sparsestCutObj G w l = 4 := by
    rw [sparsestCutObj_def, Fin.sum_univ_two, hc0, hc1, hcc0, hcc1, hb0, hb1]; norm_num
  refine ⟨hprop, hcut, hjp, hac, hnc, hch, hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hcut, hvolU, hjp, hac, hnc, hch, hsp] <;> norm_num

/-- Evaluation and strict-gap witness on $K_3$ for both $k = 2$ (strict inequalities in the
Max-$2$-Cut bounds and `cheeger < normalized`) and $k = 3$ (achieving `judiciousPartitionObj = 0`
and `antiCheegerCutObj = 1`). -/
theorem objectives_witness_complete_finThree :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let l₂ : Fin 3 → Fin 2 := fun v ↦ if v.val = 0 then 0 else 1
    let l₃ : Fin 3 → Fin 3 := id
    (IsProperCut l₂ ∧ judiciousPartitionObj G w l₂ (by decide) = 1 ∧
      antiCheegerCutObj G w l₂ (by decide) = 1 / 2 ∧ normalizedCutObj G w l₂ = 3 / 2 ∧
      cheegerCutObj G w l₂ (by decide) = 1 ∧ sparsestCutObj G w l₂ = 4 ∧
      (1 / (2 : ℝ)) * ((1 / 2 : ℝ) * subsetVolume G w Finset.univ - cutValue G w l₂) <
        judiciousPartitionObj G w l₂ (by decide) ∧
      antiCheegerCutObj G w l₂ (by decide) <
        (2 * cutValue G w l₂) / subsetVolume G w Finset.univ ∧
      cheegerCutObj G w l₂ (by decide) < normalizedCutObj G w l₂) ∧
    (IsProperCut l₃ ∧ judiciousPartitionObj G w l₃ (by decide) = 0 ∧
      antiCheegerCutObj G w l₃ (by decide) = 1 ∧ normalizedCutObj G w l₃ = 3 ∧
      cheegerCutObj G w l₃ (by decide) = 1 ∧ sparsestCutObj G w l₃ = 3) := by
  intro G w l₂ l₃
  have hvolU : subsetVolume G w Finset.univ = 6 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one]; norm_num
  have hp2 : IsProperCut l₂ := (isProperCut_iff_surjective l₂).mpr fun p ↦ by
    fin_cases p <;> [exact ⟨0, by simp [l₂]⟩; exact ⟨1, by simp [l₂]⟩]
  have hc20 : (segment l₂ 0).card = 1 := by decide
  have hc21 : (segment l₂ 1).card = 2 := by decide
  have hcc20 : (segment l₂ 0)ᶜ.card = 2 := by decide
  have hcc21 : (segment l₂ 1)ᶜ.card = 1 := by decide
  have hv20 : subsetVolume G w (segment l₂ 0) = 2 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one, hc20]; norm_num
  have hv21 : subsetVolume G w (segment l₂ 1) = 4 := by
    dsimp only [G, w]; rw [subsetVolume_top_const_one, hc21]; norm_num
  have hb20 : cutBoundary G w (segment l₂ 0) = 2 := by
    dsimp only [G, w]; rw [cutBoundary_top_const_one, hc20, hcc20]; norm_num
  have hb21 : cutBoundary G w (segment l₂ 1) = 2 := by
    dsimp only [G, w]; rw [cutBoundary_top_const_one, hc21, hcc21]; norm_num
  have hcut2 : cutValue G w l₂ = 2 := by
    have hhalf := half_sum_cutBoundary_eq_cutValue G w l₂
    rw [Fin.sum_univ_two, hb20, hb21] at hhalf; linarith
  have hjp2 : judiciousPartitionObj G w l₂ (by decide) = 1 := by
    rw [judiciousPartitionObj_def, sup'_univ_finTwo (by decide), hv20, hv21, hb20, hb21]; norm_num
  have hac2 : antiCheegerCutObj G w l₂ (by decide) = 1 / 2 := by
    rw [antiCheegerCutObj_def, inf'_univ_finTwo (by decide), hv20, hv21, hb20, hb21]; norm_num
  have hnc2 : normalizedCutObj G w l₂ = 3 / 2 := by
    rw [normalizedCutObj_def, Fin.sum_univ_two, hv20, hv21, hb20, hb21]; norm_num
  have hch2 : cheegerCutObj G w l₂ (by decide) = 1 := by
    rw [cheegerCutObj_def, sup'_univ_finTwo (by decide), segment_zero_compl_finTwo,
      segment_one_compl_finTwo, hv20, hv21, hb20, hb21]; norm_num
  have hsp2 : sparsestCutObj G w l₂ = 4 := by
    rw [sparsestCutObj_def, Fin.sum_univ_two, hc20, hc21, hcc20, hcc21, hb20, hb21]; norm_num
  have hp3 : IsProperCut l₃ := (isProperCut_iff_surjective l₃).mpr Function.surjective_id
  have hseg3 : ∀ p : Fin 3, segment l₃ p = {p} := fun p ↦ by ext u; simp [mem_segment_iff, l₃]
  have hc3 : ∀ p : Fin 3, (segment l₃ p).card = 1 := fun p ↦ by rw [hseg3 p, Finset.card_singleton]
  have hcc3 : ∀ p : Fin 3, (segment l₃ p)ᶜ.card = 2 := fun p ↦ by
    rw [hseg3 p, Finset.card_compl, Finset.card_singleton]; decide
  have hv3 : ∀ p : Fin 3, subsetVolume G w (segment l₃ p) = 2 := fun p ↦ by
    dsimp only [G, w]; rw [subsetVolume_top_const_one, hc3 p]; norm_num
  have hb3 : ∀ p : Fin 3, cutBoundary G w (segment l₃ p) = 2 := fun p ↦ by
    dsimp only [G, w]; rw [cutBoundary_top_const_one, hc3 p, hcc3 p]; norm_num
  have hvc3 : ∀ p : Fin 3, subsetVolume G w (segment l₃ p)ᶜ = 4 := fun p ↦ by
    have hadd := subsetVolume_add_compl G w (segment l₃ p); rw [hv3 p, hvolU] at hadd; linarith
  have hjp3 : judiciousPartitionObj G w l₃ (by decide) = 0 := by
    rw [judiciousPartitionObj_def, sup'_univ_finThree (by decide)]; simp only [hv3, hb3]; norm_num
  have hac3 : antiCheegerCutObj G w l₃ (by decide) = 1 := by
    rw [antiCheegerCutObj_def, inf'_univ_finThree (by decide)]; simp only [hv3, hb3]; norm_num
  have hnc3 : normalizedCutObj G w l₃ = 3 := by
    rw [normalizedCutObj_def, Fin.sum_univ_three]; simp only [hv3, hb3]; norm_num
  have hch3 : cheegerCutObj G w l₃ (by decide) = 1 := by
    rw [cheegerCutObj_def, sup'_univ_finThree (by decide)]; simp only [hv3, hvc3, hb3]; norm_num
  have hsp3 : sparsestCutObj G w l₃ = 3 := by
    rw [sparsestCutObj_def, Fin.sum_univ_three]; simp only [hc3, hcc3, hb3]; norm_num
  refine ⟨⟨hp2, hjp2, hac2, hnc2, hch2, hsp2, ?_, ?_, ?_⟩,
    ⟨hp3, hjp3, hac3, hnc3, hch3, hsp3⟩⟩ <;>
    simp only [hcut2, hvolU, hjp2, hac2, hnc2, hch2] <;> norm_num

end Witnesses

end PaperLib.SimpleGraph
