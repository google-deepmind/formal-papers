/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphical Multiple Testing Procedures and Weighted Bonferroni Subgraphs

This module develops the theory of directed graphical multiple testing procedures, the step-down
graph updating rules of Bretz, Maurer, Brannath, and Posch (2009), regularity preservation under
arbitrary node rejection, and inductive subgraph invariance for canonical weighted Bonferroni graphs
on a hypothesis index type `ι`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Statistics.TestingGraph`: directed weighted graph with active hypothesis set `active : Finset ι`,
  local significance levels `locLevel : ι → ℝ`, and transition weights `trans : ι → ι → ℝ`.
- `Statistics.IsRegularTestingGraph`: regularity predicate requiring nonnegative local levels
  summing to at most `α`, transition weights in `[0, 1]` with zero diagonal, and active row sums
  at most `1`.
- `Statistics.graphicalUpdateLocLevel`, `Statistics.graphicalUpdateTrans`,
  `Statistics.graphicalStepUpdate`: Bretz–Maurer–Brannath–Posch one-step updating rules upon
  rejecting an active hypothesis `j`.
- `Statistics.weightedLocalLevel`, `Statistics.weightedTransition`,
  `Statistics.weightedGraphOn`, `Statistics.initialWeightedGraph`: canonical weighted Bonferroni
  testing graphs on an active subset `I` and on `Finset.univ`.
- `Statistics.testingGraphWitness`: concrete three-hypothesis non-symmetric gatekeeping graph at
  level `α = 1 / 20`.

## Main results

- `Statistics.isRegularTestingGraph_iff`: structural characterization of `IsRegularTestingGraph`.
- `Statistics.sum_graphicalUpdateLocLevel_le`, `Statistics.sum_graphicalUpdateTrans_le_one`,
  `Statistics.isRegularTestingGraph_graphicalStepUpdate`: regularity preservation under arbitrary
  active-node rejection.
- `Statistics.sum_weightedLocalLevel_eq`, `Statistics.sum_weightedLocalLevel_le`,
  `Statistics.sum_weightedTransition_eq_one`, `Statistics.sum_weightedTransition_le_one`,
  `Statistics.isRegularTestingGraph_weightedGraphOn`,
  `Statistics.isRegularTestingGraph_initialWeightedGraph`: conservation laws and regularity for
  canonical weighted Bonferroni graphs.
- `Statistics.graphicalUpdateLocLevel_weightedGraphOn`,
  `Statistics.graphicalUpdateTrans_weightedGraphOn`,
  `Statistics.graphicalStepUpdate_weightedGraphOn`: inductive subgraph invariance of weighted
  Bonferroni graphs under step-down rejection.
- `Statistics.isRegularTestingGraph_testingGraphWitness`,
  `Statistics.isRegularTestingGraph_graphicalStepUpdate_witness`: non-vacuity and explicit step
  update calculation for the three-hypothesis gatekeeping graph.

## References

* F. Bretz, W. Maurer, W. Brannath, and M. Posch, *A graphical approach to sequentially rejective
  multiple test procedures*, *Statistics in Medicine* 28(4) (2009), 586–604,
  doi:10.1002/sim.3495.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer Texts in
  Statistics, Springer, New York, 2005, doi:10.1007/0-387-27605-x.
* Beibei Li, Wenge Guo, *Weighted Holm Procedures: Theory, Properties, and Recommendations*,
  arXiv:2604.20016 (2026) (source licensed under CC BY 4.0).

## Tags

multiple testing, graphical procedure, weighted Bonferroni, gatekeeping, step-down procedure
-/

public section

namespace Statistics

/-! ### Directed graphical testing graph and regularity conditions -/

section GraphicalBase

variable {ι : Type*}

/-- Directed weighted graph underlying a graphical multiple testing procedure on index type `ι`:
an active hypothesis subset `active ⊆ ι`, local significance levels `locLevel`, and directed
transition weights `trans` specifying the fraction of `locLevel i` reallocated to `j` upon
rejecting `i`. -/
@[ext]
structure TestingGraph (ι : Type*) where
  /-- Current active (unrejected) hypothesis subset. -/
  active : Finset ι
  /-- Local significance levels assigned to hypotheses. -/
  locLevel : ι → ℝ
  /-- Directed transition coefficients `g_{ij}` between hypotheses. -/
  trans : ι → ι → ℝ

/-- Regularity conditions on a testing graph `g` at global significance level `α`:
nonnegative local levels on `g.active` summing to at most `α`, transition coefficients in
`[0, 1]` with zero diagonal, and active row sums at most `1`. -/
@[mk_iff]
class IsRegularTestingGraph (α : ℝ) (g : TestingGraph ι) : Prop where
  /-- Every active local significance level is nonnegative. -/
  locLevel_nonneg : ∀ i ∈ g.active, 0 ≤ g.locLevel i
  /-- Active local significance levels sum to at most `α`. -/
  sum_locLevel_le : ∑ i ∈ g.active, g.locLevel i ≤ α
  /-- All transition coefficients are nonnegative. -/
  trans_nonneg : ∀ i j, 0 ≤ g.trans i j
  /-- All transition coefficients are at most `1`. -/
  trans_le_one : ∀ i j, g.trans i j ≤ 1
  /-- Self-transition weights vanish (`g_{ii} = 0`). -/
  trans_self : ∀ i, g.trans i i = 0
  /-- Outgoing transition weights across active nodes sum to at most `1`. -/
  sum_trans_le_one : ∀ i ∈ g.active, ∑ j ∈ g.active, g.trans i j ≤ 1

end GraphicalBase

/-! ### Graphical updating rules and general regularity preservation -/

section GraphicalUpdate

private lemma trans_mul_trans_le_one {ι : Type*} {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) (l j : ι) :
    g.trans l j * g.trans j l ≤ 1 := by
  simpa using mul_le_mul (hg.trans_le_one l j) (hg.trans_le_one j l)
    (hg.trans_nonneg j l) zero_le_one

private lemma trans_add_trans_le_one {ι : Type*} {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {i a b : ι}
    (hi : i ∈ g.active) (ha : a ∈ g.active) (hb : b ∈ g.active) (hab : a ≠ b) :
    g.trans i a + g.trans i b ≤ 1 := by
  classical
  have hsub : ({a, b} : Finset ι) ⊆ g.active :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  calc g.trans i a + g.trans i b
      = ∑ r ∈ ({a, b} : Finset ι), g.trans i r := (Finset.sum_pair hab).symm
    _ ≤ ∑ r ∈ g.active, g.trans i r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hg.trans_nonneg i r
    _ ≤ 1 := hg.sum_trans_le_one i hi

private lemma sum_trans_le_one_sub {ι : Type*} {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {i a : ι} {s : Finset ι}
    (hi : i ∈ g.active) (ha : a ∈ g.active) (has : a ∉ s) (hs : s ⊆ g.active) :
    ∑ k ∈ s, g.trans i k ≤ 1 - g.trans i a := by
  classical
  have hle : g.trans i a + ∑ k ∈ s, g.trans i k ≤ ∑ r ∈ g.active, g.trans i r := by
    rw [← Finset.sum_insert has]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset ha hs)
      fun r _ _ ↦ hg.trans_nonneg i r
  linarith [hg.sum_trans_le_one i hi]

variable {ι : Type*} [DecidableEq ι]

/-- Updated local significance levels after rejecting hypothesis `j`:
`α_l + α_j g_{jl}` for remaining active indices `l ∈ g.active.erase j`, and `0` elsewhere. -/
@[expose] noncomputable def graphicalUpdateLocLevel (g : TestingGraph ι) (j l : ι) : ℝ :=
  if l ∈ g.active.erase j then g.locLevel l + g.locLevel j * g.trans j l else 0

/-- Formula for `graphicalUpdateLocLevel` at a remaining active index `l ∈ g.active.erase j`. -/
@[simp]
theorem graphicalUpdateLocLevel_of_mem (g : TestingGraph ι) {j l : ι}
    (hl : l ∈ g.active.erase j) :
    graphicalUpdateLocLevel g j l = g.locLevel l + g.locLevel j * g.trans j l := by
  simp only [graphicalUpdateLocLevel, hl, ↓reduceIte]

/-- Zero value of `graphicalUpdateLocLevel` outside `g.active.erase j`. -/
@[simp]
theorem graphicalUpdateLocLevel_of_notMem (g : TestingGraph ι) {j l : ι}
    (hl : l ∉ g.active.erase j) :
    graphicalUpdateLocLevel g j l = 0 := by
  simp only [graphicalUpdateLocLevel, hl, ↓reduceIte]

/-- Nonnegativity of `graphicalUpdateLocLevel` for a regular testing graph when `j ∈ g.active`. -/
theorem graphicalUpdateLocLevel_nonneg {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {j : ι} (hj : j ∈ g.active) (l : ι) :
    0 ≤ graphicalUpdateLocLevel g j l := by
  by_cases hl : l ∈ g.active.erase j
  · rw [graphicalUpdateLocLevel_of_mem g hl]
    exact add_nonneg (hg.locLevel_nonneg l (Finset.mem_of_mem_erase hl))
      (mul_nonneg (hg.locLevel_nonneg j hj) (hg.trans_nonneg j l))
  · rw [graphicalUpdateLocLevel_of_notMem g hl]

/-- Updated transition coefficients after rejecting hypothesis `j`:
`(g_{lk} + g_{lj} g_{jk}) / (1 - g_{lj} g_{jl})` for distinct `l, k ∈ g.active.erase j`, and
`0` otherwise. -/
@[expose] noncomputable def graphicalUpdateTrans (g : TestingGraph ι) (j l k : ι) : ℝ :=
  if l ∈ g.active.erase j ∧ k ∈ g.active.erase j ∧ l ≠ k then
    (g.trans l k + g.trans l j * g.trans j k) / (1 - g.trans l j * g.trans j l)
  else 0

/-- Formula for `graphicalUpdateTrans` on distinct remaining active indices `l, k`. -/
@[simp]
theorem graphicalUpdateTrans_of_mem (g : TestingGraph ι) {j l k : ι}
    (hl : l ∈ g.active.erase j) (hk : k ∈ g.active.erase j) (hlk : l ≠ k) :
    graphicalUpdateTrans g j l k =
      (g.trans l k + g.trans l j * g.trans j k) / (1 - g.trans l j * g.trans j l) := by
  simp [graphicalUpdateTrans, hl, hk, hlk]

/-- Self-transition coefficients vanish after updating (`g'_{ll} = 0`). -/
@[simp]
theorem graphicalUpdateTrans_self (g : TestingGraph ι) (j l : ι) :
    graphicalUpdateTrans g j l l = 0 := by
  simp [graphicalUpdateTrans]

/-- Zero value of `graphicalUpdateTrans` outside distinct pairs of `g.active.erase j`. -/
theorem graphicalUpdateTrans_of_not (g : TestingGraph ι) {j l k : ι}
    (h : ¬(l ∈ g.active.erase j ∧ k ∈ g.active.erase j ∧ l ≠ k)) :
    graphicalUpdateTrans g j l k = 0 := by
  simp only [graphicalUpdateTrans, h, ↓reduceIte]

/-- Nonnegativity of every updated transition coefficient for a regular testing graph. -/
theorem graphicalUpdateTrans_nonneg {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) (j l k : ι) :
    0 ≤ graphicalUpdateTrans g j l k := by
  by_cases h : l ∈ g.active.erase j ∧ k ∈ g.active.erase j ∧ l ≠ k
  · rcases h with ⟨hl, hk, hlk⟩
    rw [graphicalUpdateTrans_of_mem g hl hk hlk]
    exact div_nonneg
      (add_nonneg (hg.trans_nonneg l k) (mul_nonneg (hg.trans_nonneg l j) (hg.trans_nonneg j k)))
      (sub_nonneg.mpr (trans_mul_trans_le_one hg l j))
  · rw [graphicalUpdateTrans_of_not g h]

/-- Upper bound `≤ 1` on every updated transition coefficient when `j ∈ g.active` in a regular
testing graph. -/
theorem graphicalUpdateTrans_le_one {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {j : ι} (hj : j ∈ g.active) (l k : ι) :
    graphicalUpdateTrans g j l k ≤ 1 := by
  by_cases h : l ∈ g.active.erase j ∧ k ∈ g.active.erase j ∧ l ≠ k
  · rcases h with ⟨hl, hk, hlk⟩
    rw [graphicalUpdateTrans_of_mem g hl hk hlk]
    have hl_act : l ∈ g.active := Finset.mem_of_mem_erase hl
    have hk_act : k ∈ g.active := Finset.mem_of_mem_erase hk
    have hrow_l : g.trans l k + g.trans l j ≤ 1 :=
      trans_add_trans_le_one hg hl_act hk_act hj (Finset.ne_of_mem_erase hk)
    have hrow_j : g.trans j l + g.trans j k ≤ 1 :=
      trans_add_trans_le_one hg hj hl_act hk_act hlk
    have hnum_le : g.trans l k + g.trans l j * g.trans j k ≤
        1 - g.trans l j * g.trans j l := by
      have hmul : g.trans l j * g.trans j k ≤ g.trans l j * (1 - g.trans j l) :=
        mul_le_mul_of_nonneg_left (by linarith) (hg.trans_nonneg l j)
      linarith
    exact div_le_one_of_le₀ hnum_le (sub_nonneg.mpr (trans_mul_trans_le_one hg l j))
  · rw [graphicalUpdateTrans_of_not g h]
    exact zero_le_one

/-- Full one-step graphical testing update upon rejecting hypothesis `j`. -/
@[expose] noncomputable def graphicalStepUpdate (g : TestingGraph ι) (j : ι) : TestingGraph ι where
  active := g.active.erase j
  locLevel := graphicalUpdateLocLevel g j
  trans := graphicalUpdateTrans g j

/-- Active hypothesis set of `graphicalStepUpdate g j`. -/
@[simp]
theorem graphicalStepUpdate_active (g : TestingGraph ι) (j : ι) :
    (graphicalStepUpdate g j).active = g.active.erase j :=
  rfl

/-- Local significance levels of `graphicalStepUpdate g j`. -/
@[simp]
theorem graphicalStepUpdate_locLevel (g : TestingGraph ι) (j : ι) :
    (graphicalStepUpdate g j).locLevel = graphicalUpdateLocLevel g j :=
  rfl

/-- Transition matrix of `graphicalStepUpdate g j`. -/
@[simp]
theorem graphicalStepUpdate_trans (g : TestingGraph ι) (j : ι) :
    (graphicalStepUpdate g j).trans = graphicalUpdateTrans g j :=
  rfl

/-- Total updated local significance level over `g.active.erase j` does not exceed `α`. -/
theorem sum_graphicalUpdateLocLevel_le {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {j : ι} (hj : j ∈ g.active) :
    ∑ l ∈ g.active.erase j, graphicalUpdateLocLevel g j l ≤ α := by
  have hcongr : ∑ l ∈ g.active.erase j, graphicalUpdateLocLevel g j l =
      ∑ l ∈ g.active.erase j, (g.locLevel l + g.locLevel j * g.trans j l) :=
    Finset.sum_congr rfl fun l hl ↦ graphicalUpdateLocLevel_of_mem g hl
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrow : ∑ l ∈ g.active.erase j, g.trans j l ≤ 1 := by
    calc ∑ l ∈ g.active.erase j, g.trans j l
        = ∑ l ∈ g.active, g.trans j l := by
            rw [← Finset.add_sum_erase g.active (fun l ↦ g.trans j l) hj,
              hg.trans_self j, zero_add]
      _ ≤ 1 := hg.sum_trans_le_one j hj
  have hmul : g.locLevel j * ∑ l ∈ g.active.erase j, g.trans j l ≤ g.locLevel j := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hrow (hg.locLevel_nonneg j hj)
  have hsum : (∑ l ∈ g.active.erase j, g.locLevel l) + g.locLevel j =
      ∑ l ∈ g.active, g.locLevel l := by
    rw [add_comm]
    exact Finset.add_sum_erase g.active g.locLevel hj
  linarith [hg.sum_locLevel_le]

/-- For every remaining active node `l ∈ g.active.erase j`, the updated transition row sum over
`g.active.erase j` is at most `1`. -/
theorem sum_graphicalUpdateTrans_le_one {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {j : ι} (hj : j ∈ g.active)
    {l : ι} (hl : l ∈ g.active.erase j) :
    ∑ k ∈ g.active.erase j, graphicalUpdateTrans g j l k ≤ 1 := by
  have hl_act : l ∈ g.active := Finset.mem_of_mem_erase hl
  have hdenom : 0 ≤ 1 - g.trans l j * g.trans j l := sub_nonneg.mpr (trans_mul_trans_le_one hg l j)
  -- Step 1: Drop the vanishing diagonal term and pull out the shared denominator.
  rw [← Finset.add_sum_erase (g.active.erase j) (fun k ↦ graphicalUpdateTrans g j l k) hl,
    graphicalUpdateTrans_self, zero_add]
  have hcongr : ∑ k ∈ (g.active.erase j).erase l, graphicalUpdateTrans g j l k =
      (∑ k ∈ (g.active.erase j).erase l, (g.trans l k + g.trans l j * g.trans j k)) /
        (1 - g.trans l j * g.trans j l) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact graphicalUpdateTrans_of_mem g hl (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk).symm
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 2: Bound the off-diagonal row sums from rows `l` and `j`, then divide.
  have hsub : (g.active.erase j).erase l ⊆ g.active :=
    (Finset.erase_subset l _).trans (Finset.erase_subset j _)
  have hj_not : j ∉ (g.active.erase j).erase l := fun h ↦
    Finset.notMem_erase j g.active (Finset.mem_of_mem_erase h)
  have hsum_l : ∑ k ∈ (g.active.erase j).erase l, g.trans l k ≤ 1 - g.trans l j :=
    sum_trans_le_one_sub hg hl_act hj hj_not hsub
  have hsum_j : ∑ k ∈ (g.active.erase j).erase l, g.trans j k ≤ 1 - g.trans j l :=
    sum_trans_le_one_sub hg hj hl_act (Finset.notMem_erase l _) hsub
  have hnum_le : (∑ k ∈ (g.active.erase j).erase l, g.trans l k) +
      g.trans l j * ∑ k ∈ (g.active.erase j).erase l, g.trans j k ≤
      1 - g.trans l j * g.trans j l := by
    have hmul : g.trans l j * ∑ k ∈ (g.active.erase j).erase l, g.trans j k ≤
        g.trans l j * (1 - g.trans j l) :=
      mul_le_mul_of_nonneg_left hsum_j (hg.trans_nonneg l j)
    linarith
  exact div_le_one_of_le₀ hnum_le hdenom

/-- **Regularity preservation under Step 4 graph updates**: rejecting any active node `j` from a
regular testing graph `g` produces another regular testing graph at the same level `α`. -/
theorem isRegularTestingGraph_graphicalStepUpdate {α : ℝ} {g : TestingGraph ι}
    (hg : IsRegularTestingGraph α g) {j : ι} (hj : j ∈ g.active) :
    IsRegularTestingGraph α (graphicalStepUpdate g j) where
  locLevel_nonneg l _ := graphicalUpdateLocLevel_nonneg hg hj l
  sum_locLevel_le := sum_graphicalUpdateLocLevel_le hg hj
  trans_nonneg := graphicalUpdateTrans_nonneg hg j
  trans_le_one := graphicalUpdateTrans_le_one hg hj
  trans_self := graphicalUpdateTrans_self g j
  sum_trans_le_one _ hl := sum_graphicalUpdateTrans_le_one hg hj hl

end GraphicalUpdate

/-! ### Canonical weighted Bonferroni graphs and subgraph invariance -/

section WeightedBonferroniGraph

variable {ι : Type*} [DecidableEq ι]

/-- The weighted Bonferroni local significance level
`(w l / ∑ r ∈ I, w r) * α` for `l ∈ I`, and `0` for `l ∉ I`. -/
@[expose] noncomputable def weightedLocalLevel (w : ι → ℝ) (α : ℝ) (I : Finset ι) (l : ι) : ℝ :=
  if l ∈ I then (w l / ∑ r ∈ I, w r) * α else 0

/-- Formula for `weightedLocalLevel` at an active index `l ∈ I`. -/
@[simp]
theorem weightedLocalLevel_of_mem (w : ι → ℝ) (α : ℝ) {I : Finset ι} {l : ι} (hl : l ∈ I) :
    weightedLocalLevel w α I l = (w l / ∑ r ∈ I, w r) * α := by
  simp only [weightedLocalLevel, hl, ↓reduceIte]

/-- Zero value of `weightedLocalLevel` outside `I`. -/
@[simp]
theorem weightedLocalLevel_of_notMem (w : ι → ℝ) (α : ℝ) {I : Finset ι} {l : ι} (hl : l ∉ I) :
    weightedLocalLevel w α I l = 0 := by
  simp only [weightedLocalLevel, hl, ↓reduceIte]

/-- Nonnegativity of `weightedLocalLevel` when weights on `I` and `α` are nonnegative. -/
theorem weightedLocalLevel_nonneg {w : ι → ℝ} {I : Finset ι} (hw : ∀ i ∈ I, 0 ≤ w i)
    {α : ℝ} (hα : 0 ≤ α) (l : ι) :
    0 ≤ weightedLocalLevel w α I l := by
  by_cases hl : l ∈ I
  · rw [weightedLocalLevel_of_mem w α hl]
    exact mul_nonneg (div_nonneg (hw l hl) (Finset.sum_nonneg hw)) hα
  · rw [weightedLocalLevel_of_notMem w α hl]

private lemma sum_weightedLocalLevel_eq_of_sum_ne_zero {w : ι → ℝ} {I : Finset ι}
    (hsum : ∑ r ∈ I, w r ≠ 0) (α : ℝ) :
    ∑ l ∈ I, weightedLocalLevel w α I l = α := by
  calc ∑ l ∈ I, weightedLocalLevel w α I l
      = ∑ l ∈ I, (w l / ∑ r ∈ I, w r) * α :=
          Finset.sum_congr rfl fun l hl ↦ weightedLocalLevel_of_mem w α hl
    _ = ((∑ l ∈ I, w l) / ∑ r ∈ I, w r) * α := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = α := by rw [div_self hsum, one_mul]

/-- Exact conservation of local significance levels on any nonempty active set `I` with strictly
positive weights: `∑ l ∈ I, weightedLocalLevel w α I l = α`. -/
theorem sum_weightedLocalLevel_eq {w : ι → ℝ} {I : Finset ι}
    (hI : I.Nonempty) (hw : ∀ i ∈ I, 0 < w i) (α : ℝ) :
    ∑ l ∈ I, weightedLocalLevel w α I l = α :=
  sum_weightedLocalLevel_eq_of_sum_ne_zero (Finset.sum_pos hw hI).ne' α

/-- Budget bound `∑ l ∈ I, weightedLocalLevel w α I l ≤ α` for nonnegative weights and `α ≥ 0`. -/
theorem sum_weightedLocalLevel_le {w : ι → ℝ} {I : Finset ι}
    (hw : ∀ i ∈ I, 0 ≤ w i) {α : ℝ} (hα : 0 ≤ α) :
    ∑ l ∈ I, weightedLocalLevel w α I l ≤ α := by
  by_cases hsum : ∑ r ∈ I, w r = 0
  · have hzero : ∑ l ∈ I, weightedLocalLevel w α I l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [weightedLocalLevel_of_mem w α hl, hsum, div_zero, zero_mul]
    linarith
  · have hsum_pos : 0 < ∑ r ∈ I, w r :=
      lt_of_le_of_ne (Finset.sum_nonneg hw) (Ne.symm hsum)
    exact (sum_weightedLocalLevel_eq_of_sum_ne_zero hsum_pos.ne' α).le

/-- The weighted Bonferroni transition coefficient `w k / ∑ r ∈ I.erase l, w r` for distinct
`l, k ∈ I`, and `0` otherwise. -/
@[expose] noncomputable def weightedTransition (w : ι → ℝ) (I : Finset ι) (l k : ι) : ℝ :=
  if l ∈ I ∧ k ∈ I ∧ l ≠ k then w k / ∑ r ∈ I.erase l, w r else 0

/-- Formula for `weightedTransition` on distinct active indices `l, k ∈ I`. -/
@[simp]
theorem weightedTransition_of_mem (w : ι → ℝ) {I : Finset ι} {l k : ι}
    (hl : l ∈ I) (hk : k ∈ I) (hlk : l ≠ k) :
    weightedTransition w I l k = w k / ∑ r ∈ I.erase l, w r := by
  simp [weightedTransition, hl, hk, hlk]

/-- Self-transition weights vanish in a weighted Bonferroni graph. -/
@[simp]
theorem weightedTransition_self (w : ι → ℝ) (I : Finset ι) (l : ι) :
    weightedTransition w I l l = 0 := by
  simp [weightedTransition]

/-- Zero value of `weightedTransition` when the source vertex is outside `I`. -/
theorem weightedTransition_of_notMem_left (w : ι → ℝ) {I : Finset ι} {l k : ι} (hl : l ∉ I) :
    weightedTransition w I l k = 0 := by
  have h : ¬(l ∈ I ∧ k ∈ I ∧ l ≠ k) := fun h' ↦ hl h'.1
  simp only [weightedTransition, h, ↓reduceIte]

/-- Zero value of `weightedTransition` when the target vertex is outside `I`. -/
theorem weightedTransition_of_notMem_right (w : ι → ℝ) {I : Finset ι} {l k : ι} (hk : k ∉ I) :
    weightedTransition w I l k = 0 := by
  have h : ¬(l ∈ I ∧ k ∈ I ∧ l ≠ k) := fun h' ↦ hk h'.2.1
  simp only [weightedTransition, h, ↓reduceIte]

/-- Zero value of `weightedTransition` off distinct active pairs. -/
theorem weightedTransition_of_not (w : ι → ℝ) {I : Finset ι} {l k : ι}
    (h : ¬(l ∈ I ∧ k ∈ I ∧ l ≠ k)) :
    weightedTransition w I l k = 0 := by
  simp only [weightedTransition, h, ↓reduceIte]

/-- Nonnegativity of `weightedTransition` when weights on `I` are nonnegative. -/
theorem weightedTransition_nonneg {w : ι → ℝ} {I : Finset ι}
    (hw : ∀ i ∈ I, 0 ≤ w i) (l k : ι) :
    0 ≤ weightedTransition w I l k := by
  by_cases h : l ∈ I ∧ k ∈ I ∧ l ≠ k
  · rcases h with ⟨hl, hk, hlk⟩
    rw [weightedTransition_of_mem w hl hk hlk]
    exact div_nonneg (hw k hk) (Finset.sum_nonneg fun r hr ↦ hw r (Finset.mem_of_mem_erase hr))
  · rw [weightedTransition_of_not w h]

/-- Upper bound `weightedTransition ≤ 1` when weights on `I` are nonnegative. -/
theorem weightedTransition_le_one {w : ι → ℝ} {I : Finset ι}
    (hw : ∀ i ∈ I, 0 ≤ w i) (l k : ι) :
    weightedTransition w I l k ≤ 1 := by
  by_cases h : l ∈ I ∧ k ∈ I ∧ l ≠ k
  · rcases h with ⟨hl, hk, hlk⟩
    rw [weightedTransition_of_mem w hl hk hlk]
    have hk_er : k ∈ I.erase l := Finset.mem_erase.mpr ⟨hlk.symm, hk⟩
    have hle : w k ≤ ∑ r ∈ I.erase l, w r :=
      Finset.single_le_sum (fun r hr ↦ hw r (Finset.mem_of_mem_erase hr)) hk_er
    exact div_le_one_of_le₀ hle
      (Finset.sum_nonneg fun r hr ↦ hw r (Finset.mem_of_mem_erase hr))
  · rw [weightedTransition_of_not w h]
    exact zero_le_one

private lemma sum_weightedTransition_of_mem (w : ι → ℝ) {I : Finset ι} {l : ι} (hl : l ∈ I) :
    ∑ k ∈ I, weightedTransition w I l k =
      (∑ k ∈ I.erase l, w k) / ∑ r ∈ I.erase l, w r := by
  rw [← Finset.add_sum_erase I (fun k ↦ weightedTransition w I l k) hl,
    weightedTransition_self, zero_add, Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk ↦
    weightedTransition_of_mem w hl (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm

/-- When `l ∈ I`, `I.erase l` is nonempty, and weights are strictly positive on `I`, outgoing
transition weights from `l` sum to `1`. -/
theorem sum_weightedTransition_eq_one {w : ι → ℝ} {I : Finset ι} {l : ι}
    (hl : l ∈ I) (hI : (I.erase l).Nonempty) (hw : ∀ i ∈ I, 0 < w i) :
    ∑ k ∈ I, weightedTransition w I l k = 1 := by
  have hsum_pos : 0 < ∑ r ∈ I.erase l, w r :=
    Finset.sum_pos (fun r hr ↦ hw r (Finset.mem_of_mem_erase hr)) hI
  rw [sum_weightedTransition_of_mem w hl, div_self hsum_pos.ne']

/-- Outgoing weighted Bonferroni transition weights always sum to at most `1`. -/
theorem sum_weightedTransition_le_one (w : ι → ℝ) (I : Finset ι) (l : ι) :
    ∑ k ∈ I, weightedTransition w I l k ≤ 1 := by
  by_cases hl : l ∈ I
  · rw [sum_weightedTransition_of_mem w hl]
    exact div_self_le_one (∑ r ∈ I.erase l, w r)
  · have hzero : ∑ k ∈ I, weightedTransition w I l k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ weightedTransition_of_notMem_left w hl
    linarith

/-- The canonical weighted Bonferroni testing graph on active set `I`. -/
@[expose] noncomputable def weightedGraphOn (w : ι → ℝ) (α : ℝ) (I : Finset ι) :
    TestingGraph ι where
  active := I
  locLevel := weightedLocalLevel w α I
  trans := weightedTransition w I

/-- Active hypothesis set of `weightedGraphOn w α I`. -/
@[simp]
theorem weightedGraphOn_active (w : ι → ℝ) (α : ℝ) (I : Finset ι) :
    (weightedGraphOn w α I).active = I :=
  rfl

/-- Local significance levels of `weightedGraphOn w α I`. -/
@[simp]
theorem weightedGraphOn_locLevel (w : ι → ℝ) (α : ℝ) (I : Finset ι) :
    (weightedGraphOn w α I).locLevel = weightedLocalLevel w α I :=
  rfl

/-- Transition matrix of `weightedGraphOn w α I`. -/
@[simp]
theorem weightedGraphOn_trans (w : ι → ℝ) (α : ℝ) (I : Finset ι) :
    (weightedGraphOn w α I).trans = weightedTransition w I :=
  rfl

/-- The initial weighted Bonferroni testing graph on all hypotheses `Finset.univ`. -/
@[expose] noncomputable def initialWeightedGraph [Fintype ι] (w : ι → ℝ) (α : ℝ) :
    TestingGraph ι :=
  weightedGraphOn w α Finset.univ

/-- Definitional equality for `initialWeightedGraph`. -/
theorem initialWeightedGraph_def [Fintype ι] (w : ι → ℝ) (α : ℝ) :
    initialWeightedGraph w α = weightedGraphOn w α Finset.univ :=
  rfl

/-- Active hypothesis set of `initialWeightedGraph w α`. -/
@[simp]
theorem initialWeightedGraph_active [Fintype ι] (w : ι → ℝ) (α : ℝ) :
    (initialWeightedGraph w α).active = Finset.univ :=
  rfl

/-- Local significance levels of `initialWeightedGraph w α`. -/
@[simp]
theorem initialWeightedGraph_locLevel [Fintype ι] (w : ι → ℝ) (α : ℝ) :
    (initialWeightedGraph w α).locLevel = weightedLocalLevel w α Finset.univ :=
  rfl

/-- Transition matrix of `initialWeightedGraph w α`. -/
@[simp]
theorem initialWeightedGraph_trans [Fintype ι] (w : ι → ℝ) (α : ℝ) :
    (initialWeightedGraph w α).trans = weightedTransition w Finset.univ :=
  rfl

/-- `weightedGraphOn w α I` is a regular testing graph whenever `w ≥ 0` on `I` and `α ≥ 0`. -/
theorem isRegularTestingGraph_weightedGraphOn {w : ι → ℝ} {I : Finset ι}
    (hw : ∀ i ∈ I, 0 ≤ w i) {α : ℝ} (hα : 0 ≤ α) :
    IsRegularTestingGraph α (weightedGraphOn w α I) where
  locLevel_nonneg i _ := weightedLocalLevel_nonneg hw hα i
  sum_locLevel_le := sum_weightedLocalLevel_le hw hα
  trans_nonneg := weightedTransition_nonneg hw
  trans_le_one := weightedTransition_le_one hw
  trans_self := weightedTransition_self w I
  sum_trans_le_one i _ := sum_weightedTransition_le_one w I i

/-- `initialWeightedGraph w α` is a regular testing graph whenever `w ≥ 0` and `α ≥ 0`. -/
theorem isRegularTestingGraph_initialWeightedGraph [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {α : ℝ} (hα : 0 ≤ α) :
    IsRegularTestingGraph α (initialWeightedGraph w α) :=
  isRegularTestingGraph_weightedGraphOn (fun i _ ↦ hw i) hα

/-- Updating the local significance levels of `weightedGraphOn w α I` after rejecting `j ∈ I`
yields `weightedLocalLevel w α (I.erase j)`. -/
theorem graphicalUpdateLocLevel_weightedGraphOn {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) {I : Finset ι} {j : ι} (hj : j ∈ I) :
    graphicalUpdateLocLevel (weightedGraphOn w α I) j =
      weightedLocalLevel w α (I.erase j) := by
  funext l
  by_cases hl : l ∈ I.erase j
  · have hlI : l ∈ I := Finset.mem_of_mem_erase hl
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    rw [graphicalUpdateLocLevel_of_mem _ hl, weightedLocalLevel_of_mem w α hl]
    simp only [weightedGraphOn_locLevel, weightedGraphOn_trans,
      weightedLocalLevel_of_mem w α hlI, weightedLocalLevel_of_mem w α hj,
      weightedTransition_of_mem w hj hlI hlj.symm]
    set B := ∑ r ∈ I.erase j, w r
    have hS : ∑ r ∈ I, w r = w j + B := (Finset.add_sum_erase I w hj).symm
    have hB_pos : 0 < B := Finset.sum_pos (fun r _ ↦ hw r) ⟨l, hl⟩
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hS_ne : w j + B ≠ 0 := (add_pos (hw j) hB_pos).ne'
    rw [hS]
    field_simp
    ring
  · rw [graphicalUpdateLocLevel_of_notMem _ hl, weightedLocalLevel_of_notMem w α hl]

/-- Updating the transition matrix of `weightedGraphOn w α I` after rejecting `j ∈ I` yields
`weightedTransition w (I.erase j)`. -/
theorem graphicalUpdateTrans_weightedGraphOn {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) {I : Finset ι} {j : ι} (hj : j ∈ I) :
    graphicalUpdateTrans (weightedGraphOn w α I) j =
      weightedTransition w (I.erase j) := by
  funext l k
  by_cases h : l ∈ I.erase j ∧ k ∈ I.erase j ∧ l ≠ k
  · rcases h with ⟨hl_er, hk_er, hlk⟩
    have hlI : l ∈ I := Finset.mem_of_mem_erase hl_er
    have hkI : k ∈ I := Finset.mem_of_mem_erase hk_er
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl_er
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk_er
    -- Step 1: Expand all weighted transitions in terms of `C = ∑_{r ∈ (I \ {j}) \ {l}} w r`.
    rw [graphicalUpdateTrans_of_mem _ hl_er hk_er hlk,
      weightedTransition_of_mem w hl_er hk_er hlk]
    simp only [weightedGraphOn_trans,
      weightedTransition_of_mem w hlI hkI hlk,
      weightedTransition_of_mem w hlI hj hlj,
      weightedTransition_of_mem w hj hkI hkj.symm,
      weightedTransition_of_mem w hj hlI hlj.symm]
    set C := ∑ r ∈ (I.erase j).erase l, w r
    have hB : ∑ r ∈ I.erase j, w r = w l + C :=
      (Finset.add_sum_erase (I.erase j) w hl_er).symm
    have hA : ∑ r ∈ I.erase l, w r = w j + C := by
      have hj_erl : j ∈ I.erase l := Finset.mem_erase.mpr ⟨hlj.symm, hj⟩
      rw [← Finset.add_sum_erase (I.erase l) w hj_erl, Finset.erase_right_comm]
    -- Step 2: Verify positivity of denominators and clear fractions.
    have hC_pos : 0 < C :=
      Finset.sum_pos (fun r _ ↦ hw r) ⟨k, Finset.mem_erase.mpr ⟨hlk.symm, hk_er⟩⟩
    have hA_ne : w j + C ≠ 0 := (add_pos (hw j) hC_pos).ne'
    have hB_ne : w l + C ≠ 0 := (add_pos (hw l) hC_pos).ne'
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have hsum_ne : C + w j + w l ≠ 0 := (add_pos (add_pos hC_pos (hw j)) (hw l)).ne'
    have hdenom_eq :
        1 - w j / (w j + C) * (w l / (w l + C)) =
          C * (C + w j + w l) / ((w j + C) * (w l + C)) := by
      field_simp
      ring
    rw [hA, hB, hdenom_eq]
    field_simp
    ring
  · rw [graphicalUpdateTrans_of_not _ h, weightedTransition_of_not w h]

/-- Inductive weighted-subgraph invariance: rejecting an active node `j ∈ I` from
`weightedGraphOn w α I` produces `weightedGraphOn w α (I.erase j)`. -/
theorem graphicalStepUpdate_weightedGraphOn {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) {I : Finset ι} {j : ι} (hj : j ∈ I) :
    graphicalStepUpdate (weightedGraphOn w α I) j =
      weightedGraphOn w α (I.erase j) := by
  ext
  · rfl
  · exact congrFun (graphicalUpdateLocLevel_weightedGraphOn hw α hj) _
  · exact congrFun (congrFun (graphicalUpdateTrans_weightedGraphOn hw α hj) _) _

end WeightedBonferroniGraph

/-! ### Non-vacuity witness on a three-hypothesis non-symmetric gatekeeping graph -/

section Witness

/-- A concrete three-hypothesis non-symmetric gatekeeping graph at level `α = 1 / 20`, with
initial levels `(1/40, 1/40, 0)` and transition rows `(0, 1/2, 1/2)`, `(1/2, 0, 1/2)`, and
`(0, 0, 0)`. -/
@[expose] noncomputable def testingGraphWitness : TestingGraph (Fin 3) where
  active := Finset.univ
  locLevel := fun i ↦ match i with | 0 => 1 / 40 | 1 => 1 / 40 | 2 => 0
  trans := fun i j ↦
    match i, j with
    | 0, 1 => 1 / 2
    | 0, 2 => 1 / 2
    | 1, 0 => 1 / 2
    | 1, 2 => 1 / 2
    | _, _ => 0

/-- `testingGraphWitness` is a regular testing graph at level `1 / 20`. -/
theorem isRegularTestingGraph_testingGraphWitness :
    IsRegularTestingGraph (1 / 20 : ℝ) testingGraphWitness where
  locLevel_nonneg i _ := by
    fin_cases i <;> norm_num [testingGraphWitness]
  sum_locLevel_le := by
    have hact : testingGraphWitness.active = Finset.univ := rfl
    rw [hact, Fin.sum_univ_three]
    norm_num [testingGraphWitness]
  trans_nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num [testingGraphWitness]
  trans_le_one i j := by
    fin_cases i <;> fin_cases j <;> norm_num [testingGraphWitness]
  trans_self i := by
    fin_cases i <;> norm_num [testingGraphWitness]
  sum_trans_le_one i _ := by
    have hact : testingGraphWitness.active = Finset.univ := rfl
    rw [hact, Fin.sum_univ_three]
    fin_cases i <;> norm_num [testingGraphWitness]

/-- Rejecting hypothesis `0` in `testingGraphWitness` preserves `IsRegularTestingGraph (1 / 20)`
and yields active set `{1, 2}`, updated levels `3 / 80`, `1 / 80`, and updated transition
`g₁₂ = 1`, `g₂₁ = 0`. -/
theorem isRegularTestingGraph_graphicalStepUpdate_witness :
    IsRegularTestingGraph (1 / 20 : ℝ) (graphicalStepUpdate testingGraphWitness 0) ∧
      (graphicalStepUpdate testingGraphWitness 0).active = ({1, 2} : Finset (Fin 3)) ∧
      (graphicalStepUpdate testingGraphWitness 0).locLevel 1 = 3 / 80 ∧
      (graphicalStepUpdate testingGraphWitness 0).locLevel 2 = 1 / 80 ∧
      (graphicalStepUpdate testingGraphWitness 0).trans 1 2 = 1 ∧
      (graphicalStepUpdate testingGraphWitness 0).trans 2 1 = 0 := by
  have hact0 : testingGraphWitness.active = Finset.univ := rfl
  have h0 : (0 : Fin 3) ∈ testingGraphWitness.active := by rw [hact0]; exact Finset.mem_univ 0
  have hact : (graphicalStepUpdate testingGraphWitness 0).active = ({1, 2} : Finset (Fin 3)) := by
    rw [graphicalStepUpdate_active, hact0]
    decide
  have h1 : (1 : Fin 3) ∈ testingGraphWitness.active.erase 0 := by rw [hact0]; decide
  have h2 : (2 : Fin 3) ∈ testingGraphWitness.active.erase 0 := by rw [hact0]; decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨isRegularTestingGraph_graphicalStepUpdate isRegularTestingGraph_testingGraphWitness h0,
    hact, ?_, ?_, ?_, ?_⟩
  · rw [graphicalStepUpdate_locLevel, graphicalUpdateLocLevel_of_mem _ h1]
    norm_num [testingGraphWitness]
  · rw [graphicalStepUpdate_locLevel, graphicalUpdateLocLevel_of_mem _ h2]
    norm_num [testingGraphWitness]
  · rw [graphicalStepUpdate_trans, graphicalUpdateTrans_of_mem _ h1 h2 h12]
    norm_num [testingGraphWitness]
  · rw [graphicalStepUpdate_trans, graphicalUpdateTrans_of_mem _ h2 h1 h21]
    norm_num [testingGraphWitness]

end Witness

end Statistics
