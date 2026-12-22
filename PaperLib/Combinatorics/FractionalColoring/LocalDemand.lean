module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Independent-Set Distributions, Local Demand Colorings, and Peeling Bounds

This module develops the probabilistic and measure-theoretic formulations of fractional vertex
coloring on simple graphs, together with structural upper bounds and reductions for the fractional
chromatic number.

## Main declarations

- **Independent-set probability distributions**:
  `SimpleGraph.indepVertexProb`, `SimpleGraph.indepVertexProb_def`,
  `SimpleGraph.indepVertexProb_nonneg`, `SimpleGraph.indepVertexProb_le_one`,
  `SimpleGraph.sum_indepVertexProb_eq_sum_card`,
  `SimpleGraph.exists_isIndepSet_sum_indepVertexProb_le_card`,
  `SimpleGraph.one_le_fractionalChromaticNumber_of_nonempty`,
  `SimpleGraph.fractionalChromaticNumber_le_of_indepProb`,
  `SimpleGraph.fractionalChromaticNumber_le_inv_of_indepProb`,
  `SimpleGraph.exists_indepProb_fractionalChromaticNumber`, and
  `SimpleGraph.fractionalChromaticNumber_le_iff_exists_indepProb`.
- **Measurable local demand colorings ($h$-colorings)**:
  `SimpleGraph.IsDemandFunction`, `SimpleGraph.IsDemandColoring`,
  `SimpleGraph.HasDemandColoring`, monotonicity and graph-isomorphism invariance
  (`SimpleGraph.HasDemandColoring.mono_demand`, `SimpleGraph.HasDemandColoring.anti_graph`,
  `SimpleGraph.HasDemandColoring.induce`, `SimpleGraph.Iso.hasDemandColoring_iff`), and the
  Dvořák–Sereni–Volec / Kelly–Postle equivalence
  `SimpleGraph.hasDemandColoring_iff_exists_indepProb`.
- **Structural bounds and reductions for `SimpleGraph.fractionalChromaticNumber`**:
  `SimpleGraph.fractionalChromaticNumber_le_max_deleteVertex`,
  `SimpleGraph.exists_induce_minDegree_ge_and_fractionalChromaticNumber_le`,
  `SimpleGraph.fractionalChromaticNumber_eq_induce_pos_degree`,
  `SimpleGraph.fractionalChromaticNumber_le_of_forall_connectedComponent`, and
  `SimpleGraph.fractionalChromaticNumber_eq_sup'_connectedComponent`.
- **Complete-graph demand criterion and concrete nontrivial witnesses**:
  `SimpleGraph.hasDemandColoring_completeGraph_iff`,
  `SimpleGraph.hasDemandColoring_cycleGraph_five_two_fifths`,
  `SimpleGraph.not_hasDemandColoring_cycleGraph_five_one_half`,
  `SimpleGraph.hasDemandColoring_completeGraph_fin_three_one_third`, and
  `SimpleGraph.not_hasDemandColoring_completeGraph_fin_three_one_half`.

## References

* Anders Martinsson, Raphael Steiner, *Local Shearer bound*, arXiv:2501.00567 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. Independent-Set Probability Distributions and Fractional Chromatic Number -/

section IndepProb

variable {V : Type*}

/-- The vertex inclusion probability (or total weight) assigned by `p : G.indepSets → ℝ` to
independent sets of `G` containing vertex `v`. -/
noncomputable def indepVertexProb [Fintype V] (G : SimpleGraph V) (p : G.indepSets → ℝ)
    (v : V) : ℝ := by
  classical
  exact ∑ I : G.indepSets, if v ∈ I.val then p I else 0

/-- Pointwise sum formula for `SimpleGraph.indepVertexProb`. -/
theorem indepVertexProb_def [Fintype V] (G : SimpleGraph V) (p : G.indepSets → ℝ) (v : V)
    [∀ I : G.indepSets, Decidable (v ∈ I.val)] :
    G.indepVertexProb p v = ∑ I : G.indepSets, if v ∈ I.val then p I else 0 := by
  dsimp [indepVertexProb]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Evaluating `SimpleGraph.indepVertexProb` on the zero weight function yields `0`. -/
@[simp, grind =]
theorem indepVertexProb_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    G.indepVertexProb 0 v = 0 := by
  classical simp [indepVertexProb_def]

/-- If `p` is nonnegative on every independent set of `G`, then `G.indepVertexProb p v` is
nonnegative at every vertex `v`. -/
theorem indepVertexProb_nonneg [Fintype V] {G : SimpleGraph V} {p : G.indepSets → ℝ}
    (hp : ∀ I : G.indepSets, 0 ≤ p I) (v : V) : 0 ≤ G.indepVertexProb p v := by
  classical
  rw [indepVertexProb_def]
  exact Finset.sum_nonneg fun I _ ↦ by split_ifs; exacts [hp I, le_rfl]

/-- Under a probability distribution `p` on `G.indepSets`, every vertex inclusion probability is
at most `1`. -/
theorem indepVertexProb_le_one [Fintype V] {G : SimpleGraph V} {p : G.indepSets → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : V) : G.indepVertexProb p v ≤ 1 := by
  classical
  rw [indepVertexProb_def, ← hp.sum_eq_one]
  exact Finset.sum_le_sum fun I _ ↦ by split_ifs; exacts [le_rfl, hp.nonneg I]

/-- Linearity of expectation for vertex inclusion: summing `G.indepVertexProb p v` over all
vertices equals `∑ I : G.indepSets, p I * |I|`. -/
theorem sum_indepVertexProb_eq_sum_card [Fintype V] (G : SimpleGraph V)
    (p : G.indepSets → ℝ) :
    ∑ v : V, G.indepVertexProb p v = ∑ I : G.indepSets, p I * (I.val.card : ℝ) := by
  classical
  calc
    ∑ v : V, G.indepVertexProb p v
        = ∑ v : V, ∑ I : G.indepSets, if v ∈ I.val then p I else 0 :=
          Finset.sum_congr rfl fun v _ ↦ G.indepVertexProb_def p v
    _ = ∑ I : G.indepSets, ∑ v : V, if v ∈ I.val then p I else 0 := Finset.sum_comm
    _ = ∑ I : G.indepSets, p I * (I.val.card : ℝ) :=
          Finset.sum_congr rfl fun I _ ↦ by simp [Finset.sum_ite_mem, mul_comm]

/-- First-moment bound: for any probability distribution `p` on `G.indepSets`, there exists an
independent set `S ∈ G.indepSets` whose cardinality is at least `∑ v : V, G.indepVertexProb p v`. -/
theorem exists_isIndepSet_sum_indepVertexProb_le_card [Fintype V] {G : SimpleGraph V}
    {p : G.indepSets → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    ∃ S ∈ G.indepSets, ∑ v : V, G.indepVertexProb p v ≤ (S.card : ℝ) := by
  let M : ℝ := ∑ v : V, G.indepVertexProb p v
  by_contra! hlt
  obtain ⟨I₀, hI₀_pos⟩ := hp.exists_pos
  have hlt_sum : ∑ I : G.indepSets, p I * (I.val.card : ℝ) < ∑ I : G.indepSets, p I * M := by
    refine Finset.sum_lt_sum (fun I _ ↦ ?_) ⟨I₀, Finset.mem_univ I₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hlt I.val I.property).le (hp.nonneg I)
    · exact mul_lt_mul_of_pos_left (hlt I₀.val I₀.property) hI₀_pos
  rw [← G.sum_indepVertexProb_eq_sum_card p, ← Finset.sum_mul, hp.sum_eq_one, one_mul] at hlt_sum
  exact lt_irrefl M hlt_sum

/-- On any nonempty finite vertex type, the fractional chromatic number is at least `1`. -/
theorem one_le_fractionalChromaticNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.fractionalChromaticNumber := by
  let v₀ : V := Classical.arbitrary V
  exact le_fractionalChromaticNumber_of_forall fun γ hγ ↦
    (hγ.one_le_vertexWeight v₀).trans (vertexWeight_le_totalWeight (fun _ hS ↦ hγ.nonneg hS) v₀)

private lemma vertexWeight_eq_sum_indepSets_subtype [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ I : G.indepSets, if v ∈ I.val then γ I.val else 0 := by
  have h1 : G.vertexWeight γ v = ∑ S ∈ G.indepSets.filter (v ∈ ·), γ S := by
    rw [vertexWeight_def]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp [mem_indepSets_iff]
  rw [h1, Finset.sum_filter, ← Finset.sum_coe_sort G.indepSets]

/-- If a probability distribution `p` on `G.indepSets` covers every vertex with probability at
least `1 / r` (`r > 0`), then `G.fractionalChromaticNumber ≤ r`. -/
theorem fractionalChromaticNumber_le_of_indepProb [Fintype V] {G : SimpleGraph V}
    {p : G.indepSets → ℝ} (hp : ProbabilityTheory.IsProbDist p) {r : ℝ} (hr : 0 < r)
    (hcov : ∀ v : V, 1 / r ≤ G.indepVertexProb p v) :
    G.fractionalChromaticNumber ≤ r := by
  classical
  let γ : Finset V → ℝ := fun S ↦ if hS : S ∈ G.indepSets then r * p ⟨S, hS⟩ else 0
  have hγ_apply (I : G.indepSets) : γ I.val = r * p I :=
      dite_eq_left_of_eq_true (eq_true I.property)
  have hγ_fc : G.IsFractionalColoring γ := by
    rw [isFractionalColoring_def]
    refine ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩
    · rw [hγ_apply ⟨S, hS⟩]; exact mul_nonneg hr.le (hp.nonneg ⟨S, hS⟩)
    · rw [vertexWeight_eq_sum_indepSets_subtype]
      have hvw : (∑ I : G.indepSets, if v ∈ I.val then γ I.val else 0) =
          r * G.indepVertexProb p v := by
        rw [indepVertexProb_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        split_ifs; exacts [hγ_apply I, by simp]
      rw [hvw]
      exact (mul_one_div_cancel hr.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (hcov v) hr.le)
  have htot : G.totalWeight γ = r := by
    rw [totalWeight_def, ← Finset.sum_coe_sort G.indepSets]
    calc
      ∑ I : G.indepSets, γ I.val = ∑ I : G.indepSets, r * p I :=
        Finset.sum_congr rfl fun I _ ↦ hγ_apply I
      _ = r * ∑ I : G.indepSets, p I := (Finset.mul_sum ..).symm
      _ = r := by rw [hp.sum_eq_one, mul_one]
  exact (fractionalChromaticNumber_le_totalWeight hγ_fc).trans_eq htot

/-- If a probability distribution `p` on `G.indepSets` covers every vertex with probability at
least `q > 0`, then `G.fractionalChromaticNumber ≤ 1 / q`. -/
theorem fractionalChromaticNumber_le_inv_of_indepProb [Fintype V] {G : SimpleGraph V}
    {p : G.indepSets → ℝ} (hp : ProbabilityTheory.IsProbDist p) {q : ℝ} (hq : 0 < q)
    (hcov : ∀ v : V, q ≤ G.indepVertexProb p v) :
    G.fractionalChromaticNumber ≤ 1 / q :=
  fractionalChromaticNumber_le_of_indepProb hp (one_div_pos.mpr hq) fun v ↦ by
    simpa [one_div_one_div] using hcov v

/-- On any nonempty finite graph `G`, there exists a probability distribution on `G.indepSets`
covering every vertex with probability at least `1 / G.fractionalChromaticNumber`. -/
theorem exists_indepProb_fractionalChromaticNumber [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
      ∀ v : V, 1 / G.fractionalChromaticNumber ≤ G.indepVertexProb p v := by
  classical
  have hpos : 0 < G.fractionalChromaticNumber :=
    lt_of_lt_of_le zero_lt_one G.one_le_fractionalChromaticNumber_of_nonempty
  obtain ⟨γ, hγ, htot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  let p : G.indepSets → ℝ := fun I ↦ γ I.val / G.fractionalChromaticNumber
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun I ↦ div_nonneg (hγ.nonneg I.property) hpos.le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_coe_sort G.indepSets, ← totalWeight_def, htot,
      div_self hpos.ne']
  refine ⟨p, hp, fun v ↦ ?_⟩
  rw [indepVertexProb_def]
  have hvw : (∑ I : G.indepSets, if v ∈ I.val then p I else 0) =
      G.vertexWeight γ v / G.fractionalChromaticNumber := by
    rw [vertexWeight_eq_sum_indepSets_subtype, Finset.sum_div]
    exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp [p]
  exact hvw ▸ div_le_div_of_nonneg_right (hγ.one_le_vertexWeight v) hpos.le

/-- Probabilistic characterization of `G.fractionalChromaticNumber` on nonempty finite graphs:
for any `r > 0`, `G.fractionalChromaticNumber ≤ r` holds if and only if some probability
distribution on `G.indepSets` covers every vertex with probability at least `1 / r`. -/
theorem fractionalChromaticNumber_le_iff_exists_indepProb [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) :
    G.fractionalChromaticNumber ≤ r ↔
      ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, 1 / r ≤ G.indepVertexProb p v := by
  refine ⟨fun hle ↦ ?_, fun ⟨p, hp, hcov⟩ ↦
    fractionalChromaticNumber_le_of_indepProb hp hr hcov⟩
  obtain ⟨p, hp, hcov⟩ := G.exists_indepProb_fractionalChromaticNumber
  have hpos : 0 < G.fractionalChromaticNumber :=
    lt_of_lt_of_le zero_lt_one G.one_le_fractionalChromaticNumber_of_nonempty
  exact ⟨p, hp, fun v ↦ (one_div_le_one_div_of_le hpos hle).trans (hcov v)⟩

end IndepProb

/-! ### 2. Measurable Local Demand Colorings ($h$-Colorings) -/

section DemandColoring

/-- A vertex function `h : V → ℝ` is a demand function if `h v ∈ [0, 1]` for every vertex `v`. -/
def IsDemandFunction {V : Type*} (h : V → ℝ) : Prop :=
  ∀ v : V, h v ∈ Set.Icc (0 : ℝ) 1

/-- Unfolding formula for `SimpleGraph.IsDemandFunction`. -/
theorem isDemandFunction_def {V : Type*} (h : V → ℝ) :
    IsDemandFunction h = (∀ v : V, h v ∈ Set.Icc (0 : ℝ) 1) := rfl

/-- Pointwise characterization of `SimpleGraph.IsDemandFunction`. -/
@[simp, grind =]
theorem isDemandFunction_iff {V : Type*} {h : V → ℝ} :
    IsDemandFunction h ↔ ∀ v : V, h v ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Every value of a demand function is nonnegative. -/
theorem IsDemandFunction.nonneg {V : Type*} {h : V → ℝ} (hh : IsDemandFunction h) (v : V) :
    0 ≤ h v := (hh v).1

/-- Every value of a demand function is at most `1`. -/
theorem IsDemandFunction.le_one {V : Type*} {h : V → ℝ} (hh : IsDemandFunction h) (v : V) :
    h v ≤ 1 := (hh v).2

/-- An assignment `c : V → Set ℝ` is a measurable demand coloring ($h$-coloring) of `G` for
`h : V → ℝ` if every `c v` is Lebesgue-measurable, contained in `[0, 1]`, and has Lebesgue measure
at least `h v`, and adjacent vertices receive disjoint sets. -/
def IsDemandColoring {V : Type*} (G : SimpleGraph V) (h : V → ℝ) (c : V → Set ℝ) : Prop :=
  (∀ v : V, MeasurableSet (c v) ∧ c v ⊆ Set.Icc (0 : ℝ) 1 ∧
    h v ≤ MeasureTheory.volume.real (c v)) ∧
  ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (c u) (c v)

/-- Unfolding formula for `SimpleGraph.IsDemandColoring`. -/
theorem isDemandColoring_def {V : Type*} (G : SimpleGraph V) (h : V → ℝ) (c : V → Set ℝ) :
    G.IsDemandColoring h c =
      ((∀ v : V, MeasurableSet (c v) ∧ c v ⊆ Set.Icc (0 : ℝ) 1 ∧
        h v ≤ MeasureTheory.volume.real (c v)) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (c u) (c v)) := rfl

/-- Characterization of `SimpleGraph.IsDemandColoring`. -/
@[simp, grind =]
theorem isDemandColoring_iff {V : Type*} {G : SimpleGraph V} {h : V → ℝ} {c : V → Set ℝ} :
    G.IsDemandColoring h c ↔
      (∀ v : V, MeasurableSet (c v) ∧ c v ⊆ Set.Icc (0 : ℝ) 1 ∧
        h v ≤ MeasureTheory.volume.real (c v)) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (c u) (c v) := Iff.rfl

/-- Every vertex color set in a demand coloring is Lebesgue-measurable. -/
theorem IsDemandColoring.measurableSet {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    {c : V → Set ℝ} (hc : G.IsDemandColoring h c) (v : V) : MeasurableSet (c v) := (hc.1 v).1

/-- Every vertex color set in a demand coloring is contained in `[0, 1]`. -/
theorem IsDemandColoring.subset_Icc {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    {c : V → Set ℝ} (hc : G.IsDemandColoring h c) (v : V) : c v ⊆ Set.Icc (0 : ℝ) 1 :=
  (hc.1 v).2.1

/-- Every vertex color set in a demand coloring has Lebesgue measure at least `h v`. -/
theorem IsDemandColoring.le_volume_real {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    {c : V → Set ℝ} (hc : G.IsDemandColoring h c) (v : V) :
    h v ≤ MeasureTheory.volume.real (c v) := (hc.1 v).2.2

/-- Adjacent vertices receive disjoint color sets in a demand coloring. -/
theorem IsDemandColoring.disjoint {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    {c : V → Set ℝ} (hc : G.IsDemandColoring h c) {u v : V} (hadj : G.Adj u v) :
    Disjoint (c u) (c v) := hc.2 hadj

/-- Pointwise lowering of demands preserves `IsDemandColoring`. -/
theorem IsDemandColoring.mono_demand {V : Type*} {G : SimpleGraph V} {h₁ h₂ : V → ℝ}
    {c : V → Set ℝ} (hc : G.IsDemandColoring h₂ c) (hle : h₁ ≤ h₂) :
    G.IsDemandColoring h₁ c :=
  ⟨fun v ↦ ⟨hc.measurableSet v, hc.subset_Icc v, (hle v).trans (hc.le_volume_real v)⟩, hc.2⟩

/-- Passing to a spanning subgraph preserves `IsDemandColoring`. -/
theorem IsDemandColoring.anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {h : V → ℝ}
    {c : V → Set ℝ} (hle : G₁ ≤ G₂) (hc : G₂.IsDemandColoring h c) :
    G₁.IsDemandColoring h c :=
  ⟨hc.1, fun _ _ hadj ↦ hc.disjoint (hle hadj)⟩

/-- A simple graph `G` admits a measurable demand coloring ($h$-coloring) for `h : V → ℝ` if some
assignment `c : V → Set ℝ` satisfies `G.IsDemandColoring h c`. -/
def HasDemandColoring {V : Type*} (G : SimpleGraph V) (h : V → ℝ) : Prop :=
  ∃ c : V → Set ℝ, G.IsDemandColoring h c

/-- Unfolding formula for `SimpleGraph.HasDemandColoring`. -/
theorem hasDemandColoring_def {V : Type*} (G : SimpleGraph V) (h : V → ℝ) :
    G.HasDemandColoring h = ∃ c : V → Set ℝ, G.IsDemandColoring h c := rfl

/-- Existential characterization of `SimpleGraph.HasDemandColoring`. -/
@[simp, grind =]
theorem hasDemandColoring_iff {V : Type*} {G : SimpleGraph V} {h : V → ℝ} :
    G.HasDemandColoring h ↔ ∃ c : V → Set ℝ, G.IsDemandColoring h c := Iff.rfl

/-- Any simple graph admits a demand coloring for the zero demand function. -/
theorem hasDemandColoring_zero {V : Type*} (G : SimpleGraph V) :
    G.HasDemandColoring 0 :=
  ⟨fun _ ↦ ∅, ⟨fun _ ↦ ⟨MeasurableSet.empty, Set.empty_subset _, by simp⟩,
    fun _ _ _ ↦ disjoint_bot_left⟩⟩

/-- If `G` admits an `h`-coloring, then `h v ≤ 1` for every vertex `v`. -/
theorem HasDemandColoring.demand_le_one {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    (hc : G.HasDemandColoring h) (v : V) : h v ≤ 1 := by
  obtain ⟨c, hc⟩ := hc
  have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  calc
    h v ≤ MeasureTheory.volume.real (c v) := hc.le_volume_real v
    _ ≤ MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.measureReal_mono (hc.subset_Icc v) hfin
    _ = 1 := by simp

/-- Pointwise lowering of demands preserves `HasDemandColoring`. -/
theorem HasDemandColoring.mono_demand {V : Type*} {G : SimpleGraph V} {h₁ h₂ : V → ℝ}
    (hc : G.HasDemandColoring h₂) (hle : h₁ ≤ h₂) : G.HasDemandColoring h₁ :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.mono_demand hle⟩

/-- Spanning subgraphs inherit `HasDemandColoring`. -/
theorem HasDemandColoring.anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {h : V → ℝ}
    (hle : G₁ ≤ G₂) (hc : G₂.HasDemandColoring h) : G₁.HasDemandColoring h :=
  let ⟨c, hc⟩ := hc; ⟨c, hc.anti_graph hle⟩

/-- Restricting a demand coloring of `G` to a vertex subset `s` yields a demand coloring of the
induced subgraph `G.induce s`. -/
theorem HasDemandColoring.induce {V : Type*} {G : SimpleGraph V} {h : V → ℝ}
    (hc : G.HasDemandColoring h) (s : Set V) :
    (G.induce s).HasDemandColoring (fun u : s ↦ h u.val) :=
  let ⟨c, hc⟩ := hc; ⟨fun u ↦ c u.val, ⟨fun u ↦ hc.1 u.val, fun _ _ hadj ↦ hc.disjoint hadj⟩⟩

/-- Graph isomorphism invariance of `HasDemandColoring`. -/
theorem Iso.hasDemandColoring_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {h : V₂ → ℝ} :
    G₁.HasDemandColoring (h ∘ e) ↔ G₂.HasDemandColoring h := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c (e.symm v), ?_⟩, fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c (e v), ?_⟩⟩
  · refine ⟨fun v ↦ ?_, fun u v hadj ↦ hc.disjoint (e.symm.map_rel_iff.mpr hadj)⟩
    have hv := hc.1 (e.symm v)
    simpa [Function.comp_apply, e.apply_symm_apply] using hv
  · exact ⟨fun v ↦ hc.1 (e v), fun u v hadj ↦ hc.disjoint (e.map_rel_iff.mpr hadj)⟩

/-- **Dvořák–Sereni–Volec / Kelly–Postle equivalence**: a finite simple graph `G` admits a
measurable demand coloring for `h : V → ℝ` if and only if there exists a probability distribution
`p` on `G.indepSets` covering every vertex `v` with probability at least `h v`. -/
theorem hasDemandColoring_iff_exists_indepProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : V → ℝ) :
    G.HasDemandColoring h ↔
      ∃ p : G.indepSets → ℝ, ProbabilityTheory.IsProbDist p ∧
        ∀ v : V, h v ≤ G.indepVertexProb p v := by
  classical
  have hIcc_ne_top : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  constructor
  · rintro ⟨c, hc⟩
    let fib : ℝ → Finset V := fun x ↦ Finset.univ.filter fun v : V ↦ x ∈ c v
    have hfib_indep (x : ℝ) : fib x ∈ G.indepSets := by
      rw [mem_indepSets_iff]
      intro u hu v hv _ hadj
      simp only [fib, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
      exact Set.disjoint_left.mp (hc.disjoint hadj) hu hv
    let A : G.indepSets → Set ℝ := fun I ↦
      Set.Icc (0 : ℝ) 1 ∩ ⋂ v : V, if v ∈ I.val then c v else (c v)ᶜ
    have hmem_A (I : G.indepSets) (x : ℝ) :
        x ∈ A I ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ fib x = I.val := by
      simp only [A, Set.mem_inter_iff, Set.mem_iInter, fib, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
      by_cases hv : v ∈ I.val <;> simp [hv]
    have hA_meas (I : G.indepSets) : MeasurableSet (A I) :=
      measurableSet_Icc.inter <| MeasurableSet.iInter fun v ↦ by
        split_ifs
        · exact hc.measurableSet v
        · exact (hc.measurableSet v).compl
    have hA_ne_top (I : G.indepSets) : MeasureTheory.volume (A I) ≠ ∞ :=
      MeasureTheory.measure_ne_top_of_subset Set.inter_subset_left hIcc_ne_top
    have hA_disj : Pairwise (Function.onFun Disjoint A) := fun I₁ I₂ hne ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne <| Subtype.ext <| ((hmem_A I₁ x).mp hx₁).2.symm.trans ((hmem_A I₂ x).mp hx₂).2
    have hA_iUnion : (⋃ I : G.indepSets, A I) = Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_iUnion, hmem_A]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨⟨fib x, hfib_indep x⟩, hx, rfl⟩⟩
    let p : G.indepSets → ℝ := fun I ↦ MeasureTheory.volume.real (A I)
    have hp : ProbabilityTheory.IsProbDist p := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun _ ↦ MeasureTheory.measureReal_nonneg, ?_⟩
      rw [← MeasureTheory.measureReal_iUnion_fintype hA_disj hA_meas hA_ne_top, hA_iUnion]
      simp
    refine ⟨p, hp, fun v ↦ ?_⟩
    let Fv : Finset G.indepSets := Finset.univ.filter fun I : G.indepSets ↦ v ∈ I.val
    have hA_cv : (⋃ I ∈ Fv, A I) = c v := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, hmem_A, Fv]
      refine ⟨fun ⟨I, hvI, _, hfib⟩ ↦ ?_, fun hxv ↦ ?_⟩
      · have hmem : v ∈ fib x := hfib.symm ▸ hvI
        simpa [fib] using hmem
      · refine ⟨⟨fib x, hfib_indep x⟩, by simpa [fib] using hxv, hc.subset_Icc v hxv, rfl⟩
    have hdisj_Fv : (Fv : Set G.indepSets).PairwiseDisjoint A :=
      fun _ _ _ _ hne ↦ hA_disj hne
    have hprob_v : G.indepVertexProb p v = MeasureTheory.volume.real (c v) := by
      rw [indepVertexProb_def, ← Finset.sum_filter,
        ← MeasureTheory.measureReal_biUnion_finset hdisj_Fv (fun I _ ↦ hA_meas I)
          (fun I _ ↦ hA_ne_top I),
        hA_cv]
    exact hprob_v ▸ hc.le_volume_real v
  · rintro ⟨p, hp, hcov⟩
    let m : ℕ := Fintype.card G.indepSets
    let e : Fin m ≃ G.indepSets := (Fintype.equivFin G.indepSets).symm
    let s : Fin m → ℝ := fun k ↦ ∑ j : Fin m, if j < k then p (e j) else 0
    let J : Fin m → Set ℝ := fun k ↦ Set.Ico (s k) (s k + p (e k))
    have hs_nonneg (k : Fin m) : 0 ≤ s k :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hp.nonneg (e j), le_rfl]
    have hs_step {k l : Fin m} (hkl : k < l) : s k + p (e k) ≤ s l := by
      have hek : p (e k) = ∑ j : Fin m, if j = k then p (e j) else 0 := by simp
      rw [hek, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · simp [hjk, hjk.ne, hjk.trans hkl]
      · simp [hkl]
      · have hnjk : ¬ j < k := not_lt_of_gt hkj
        by_cases hjl : j < l <;> simp [hnjk, hkj.ne', hjl, hp.nonneg (e j)]
    have hs_le_one (k : Fin m) : s k + p (e k) ≤ 1 := by
      have hek : p (e k) = ∑ j : Fin m, if j = k then p (e j) else 0 := by simp
      rw [hek, ← Finset.sum_add_distrib, ← hp.sum_eq_one, ← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne j k with rfl | hne
      · simp
      · by_cases hjk : j < k
        · simp [hne, hjk]
        · simp [hne, hjk, hp.nonneg (e j)]
    have hJ_sub (k : Fin m) : J k ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨(hs_nonneg k).trans hx.1, hx.2.le.trans (hs_le_one k)⟩
    have hJ_ne_top (k : Fin m) : MeasureTheory.volume (J k) ≠ ∞ :=
      MeasureTheory.measure_ne_top_of_subset (hJ_sub k) hIcc_ne_top
    have hJ_vol (k : Fin m) : MeasureTheory.volume.real (J k) = p (e k) := by
      rw [Real.volume_real_Ico_of_le (le_add_of_nonneg_right (hp.nonneg (e k)))]
      ring
    have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
      have hlt_disj : ∀ {a b : Fin m}, a < b → Disjoint (J a) (J b) := fun {a b} hab ↦
        Set.disjoint_left.mpr fun x hxa hxb ↦
          lt_irrefl x ((hxa.2.trans_le (hs_step hab)).trans_le hxb.1)
      exact fun k l hne ↦ (lt_or_gt_of_ne hne).elim hlt_disj fun hlk ↦ (hlt_disj hlk).symm
    let K : V → Finset (Fin m) := fun v ↦ Finset.univ.filter fun k : Fin m ↦ v ∈ (e k).val
    let c : V → Set ℝ := fun v ↦ ⋃ k ∈ K v, J k
    refine ⟨c, ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩⟩
    · refine ⟨Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico,
        Set.iUnion₂_subset fun k _ ↦ hJ_sub k, ?_⟩
      have hdisj_Kv : ((K v : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint J :=
        fun _ _ _ _ hne ↦ hJ_disj hne
      have hvol_cv : MeasureTheory.volume.real (c v) = G.indepVertexProb p v := by
        rw [MeasureTheory.measureReal_biUnion_finset hdisj_Kv
            (fun _ _ ↦ measurableSet_Ico) (fun k _ ↦ hJ_ne_top k),
          Finset.sum_congr rfl fun k _ ↦ hJ_vol k,
          Finset.sum_filter, indepVertexProb_def, ← Equiv.sum_comp e]
      exact hvol_cv ▸ hcov v
    · refine Set.disjoint_left.mpr fun x hxu hxv ↦ ?_
      simp only [c, K, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxv
      obtain ⟨k, huk, hxk⟩ := hxu
      obtain ⟨l, hvl, hxl⟩ := hxv
      rcases eq_or_ne k l with rfl | hne
      · exact (mem_indepSets_iff.mp (e k).property) huk hvl hadj.ne hadj
      · exact Set.disjoint_left.mp (hJ_disj hne) hxk hxl

/-- On any nonempty finite graph `G` and for any `r > 0`, `G.fractionalChromaticNumber ≤ r` holds
if and only if `G` admits a constant `(1 / r)`-demand coloring. -/
theorem fractionalChromaticNumber_le_iff_hasDemandColoring {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) :
    G.fractionalChromaticNumber ≤ r ↔ G.HasDemandColoring (fun _ ↦ 1 / r) :=
  (G.fractionalChromaticNumber_le_iff_exists_indepProb hr).trans
    (G.hasDemandColoring_iff_exists_indepProb _).symm

end DemandColoring

/-! ### 3. Structural Reductions and Peeling Bounds -/

section StructuralBounds

private lemma exists_subset_measurableSet_volume_real_eq {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hrA : r ≤ MeasureTheory.volume.real A) :
    ∃ B : Set ℝ, B ⊆ A ∧ MeasurableSet B ∧ MeasureTheory.volume.real B = r := by
  have hIcc_ne_top : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let f : ℝ → ℝ := fun t ↦ MeasureTheory.volume.real (A ∩ Set.Iic t)
  have hf_step {s t : ℝ} (hst : s ≤ t) : 0 ≤ f t - f s ∧ f t - f s ≤ t - s := by
    have hsub : A ∩ Set.Iic s ⊆ A ∩ Set.Iic t :=
      Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hst)
    have hfin_t : MeasureTheory.volume (A ∩ Set.Iic t) ≠ ∞ :=
      MeasureTheory.measure_ne_top_of_subset (Set.inter_subset_left.trans hA_sub) hIcc_ne_top
    have hsdiff : MeasureTheory.volume.real ((A ∩ Set.Iic t) \ (A ∩ Set.Iic s)) = f t - f s :=
      MeasureTheory.measureReal_sdiff hsub (hA_meas.inter measurableSet_Iic) hfin_t
    rw [← hsdiff]
    refine ⟨MeasureTheory.measureReal_nonneg, ?_⟩
    have hsub_Ioc : (A ∩ Set.Iic t) \ (A ∩ Set.Iic s) ⊆ Set.Ioc s t := fun x ⟨⟨_, hxt⟩, hns⟩ ↦
      ⟨lt_of_not_ge fun hxs ↦ hns ⟨‹_›, hxs⟩, hxt⟩
    have hIoc_fin : MeasureTheory.volume (Set.Ioc s t) ≠ ∞ := by simp
    exact (MeasureTheory.measureReal_mono hsub_Ioc hIoc_fin).trans_eq
      (Real.volume_real_Ioc_of_le hst)
  have hf_lip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · obtain ⟨h0, hle⟩ := hf_step hxy
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨h0, hle⟩ := hf_step hyx
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      exact hle
  have hf0 : f 0 = 0 := by
    refine le_antisymm ?_ MeasureTheory.measureReal_nonneg
    have hsub0 : A ∩ Set.Iic 0 ⊆ ({0} : Set ℝ) := fun x ⟨hxA, hx0⟩ ↦
      Set.mem_singleton_iff.mpr (le_antisymm hx0 (hA_sub hxA).1)
    have hfin0 : MeasureTheory.volume ({0} : Set ℝ) ≠ ∞ := by simp
    have hvol0 : MeasureTheory.volume.real ({0} : Set ℝ) = 0 := by
      rw [← Set.Icc_self (0 : ℝ), Real.volume_real_Icc_of_le le_rfl, sub_self]
    exact (MeasureTheory.measureReal_mono hsub0 hfin0).trans_eq hvol0
  have hf1 : f 1 = MeasureTheory.volume.real A := by
    have heq : A ∩ Set.Iic 1 = A := Set.inter_eq_left.mpr fun x hx ↦ (hA_sub hx).2
    dsimp only [f]; rw [heq]
  have hmem : r ∈ Set.Icc (f 0) (f 1) := ⟨hf0.trans_le hr0, hrA.trans_eq hf1.symm⟩
  obtain ⟨t, _, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf_lip.continuous.continuousOn hmem
  exact ⟨A ∩ Set.Iic t, Set.inter_subset_left, hA_meas.inter measurableSet_Iic, hft⟩

private lemma fractionalChromaticNumber_fintype_congr {W : Type*} (inst₁ inst₂ : Fintype W)
    (H : SimpleGraph W) :
    @fractionalChromaticNumber W inst₁ H = @fractionalChromaticNumber W inst₂ H :=
  congrArg (fun inst ↦ @fractionalChromaticNumber W inst H) (Subsingleton.elim inst₁ inst₂)

universe u

variable {V : Type u}

/-- **Single-vertex deletion bound**: for any vertex `v` of a finite simple graph `G`,
`χ_f(G) ≤ max(χ_f(G - v), deg_G(v) + 1)`. -/
theorem fractionalChromaticNumber_le_max_deleteVertex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) [Fintype {u : V // u ≠ v}] :
    G.fractionalChromaticNumber ≤
      max (G.deleteVertex v).fractionalChromaticNumber ((G.degree v : ℝ) + 1) := by
  classical
  have : Nonempty V := ⟨v⟩
  let M : ℝ := max (G.deleteVertex v).fractionalChromaticNumber ((G.degree v : ℝ) + 1)
  have hdeg_nonneg : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
  have h1_le_M : 1 ≤ M := (by linarith : (1 : ℝ) ≤ (G.degree v : ℝ) + 1).trans (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one h1_le_M
  rw [G.fractionalChromaticNumber_le_iff_hasDemandColoring hM_pos]
  by_cases hne : Nonempty {u : V // u ≠ v}
  · have hdel_le : (G.deleteVertex v).fractionalChromaticNumber ≤ M := le_max_left _ _
    obtain ⟨c₀, hc₀⟩ :=
      ((G.deleteVertex v).fractionalChromaticNumber_le_iff_hasDemandColoring hM_pos).mp hdel_le
    have htrunc (u : {u : V // u ≠ v}) :
        ∃ B : Set ℝ, B ⊆ c₀ u ∧ MeasurableSet B ∧ MeasureTheory.volume.real B = 1 / M :=
      exists_subset_measurableSet_volume_real_eq (hc₀.measurableSet u) (hc₀.subset_Icc u)
        (one_div_nonneg.mpr hM_pos.le) (hc₀.le_volume_real u)
    choose c₁ hc₁_sub hc₁_meas hc₁_vol using htrunc
    let N : Finset {u : V // u ≠ v} :=
      Finset.univ.filter fun u : {u : V // u ≠ v} ↦ G.Adj v u.val
    let U : Set ℝ := ⋃ u ∈ N, c₁ u
    let c : V → Set ℝ := fun w ↦ if hw : w ≠ v then c₁ ⟨w, hw⟩ else Set.Icc (0 : ℝ) 1 \ U
    have hc_of_ne {w : V} (hw : w ≠ v) : c w = c₁ ⟨w, hw⟩ :=
      dite_eq_left_of_eq_true (eq_true hw)
    have hc_self : c v = Set.Icc (0 : ℝ) 1 \ U :=
      dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun u _ ↦ hc₁_meas u
    have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.iUnion₂_subset fun u _ ↦ (hc₁_sub u).trans (hc₀.subset_Icc u)
    have hN_card : N.card = G.degree v := by
      rw [← G.card_neighborFinset_eq_degree v]
      have hmap : N.map ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset v := by
        ext w
        simp only [N, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, mem_neighborFinset]
        exact ⟨fun ⟨u, hne_u, hadj, huw⟩ ↦ huw ▸ hadj,
          fun hadj ↦ ⟨w, hadj.ne', hadj, rfl⟩⟩
      rw [← hmap, Finset.card_map]
    refine ⟨c, ⟨fun w ↦ ?_, fun x y hadj ↦ ?_⟩⟩
    · rcases eq_or_ne v w with rfl | hvw
      · rw [hc_self]
        refine ⟨measurableSet_Icc.diff hU_meas, Set.sdiff_subset, ?_⟩
        have hIcc_fin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
        rw [MeasureTheory.measureReal_sdiff hU_sub hU_meas hIcc_fin]
        have hIcc_vol : MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp
        have hU_le : MeasureTheory.volume.real U ≤ (G.degree v : ℝ) * (1 / M) := by
          calc
            MeasureTheory.volume.real U ≤ ∑ u ∈ N, MeasureTheory.volume.real (c₁ u) :=
              MeasureTheory.measureReal_biUnion_finset_le N c₁
            _ = ∑ _u ∈ N, (1 / M) := Finset.sum_congr rfl fun u _ ↦ hc₁_vol u
            _ = (G.degree v : ℝ) * (1 / M) := by simp [hN_card]
        have hdeg_le_M : (G.degree v : ℝ) + 1 ≤ M := le_max_right _ _
        have hsum_le : (G.degree v : ℝ) * (1 / M) + 1 / M ≤ 1 := by
          calc
            (G.degree v : ℝ) * (1 / M) + 1 / M = ((G.degree v : ℝ) + 1) * (1 / M) := by ring
            _ ≤ M * (1 / M) := mul_le_mul_of_nonneg_right hdeg_le_M (one_div_nonneg.mpr hM_pos.le)
            _ = 1 := mul_one_div_cancel hM_pos.ne'
        linarith
      · rw [hc_of_ne hvw.symm]
        exact ⟨hc₁_meas ⟨w, hvw.symm⟩, (hc₁_sub ⟨w, hvw.symm⟩).trans (hc₀.subset_Icc ⟨w, hvw.symm⟩),
          (hc₁_vol ⟨w, hvw.symm⟩).symm.le⟩
    · rcases eq_or_ne v x with rfl | hvx <;> rcases eq_or_ne v y with rfl | hvy
      · exact False.elim (hadj.ne rfl)
      · rw [hc_self, hc_of_ne hvy.symm]
        have hyN : (⟨y, hvy.symm⟩ : {u : V // u ≠ v}) ∈ N :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        exact Set.disjoint_left.mpr fun _ hzv hzy ↦ hzv.2 (Set.subset_biUnion_of_mem hyN hzy)
      · rw [hc_of_ne hvx.symm, hc_self]
        have hxN : (⟨x, hvx.symm⟩ : {u : V // u ≠ v}) ∈ N :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
        exact Set.disjoint_left.mpr fun _ hzx hzv ↦ hzv.2 (Set.subset_biUnion_of_mem hxN hzx)
      · rw [hc_of_ne hvx.symm, hc_of_ne hvy.symm]
        have hadj' : (G.deleteVertex v).Adj ⟨x, hvx.symm⟩ ⟨y, hvy.symm⟩ := hadj
        exact (hc₀.disjoint hadj').mono (hc₁_sub ⟨x, hvx.symm⟩) (hc₁_sub ⟨y, hvy.symm⟩)
  · rw [not_nonempty_iff] at hne
    refine ⟨fun _ ↦ Set.Icc (0 : ℝ) 1, ⟨fun _ ↦ ⟨measurableSet_Icc, Set.Subset.rfl, ?_⟩,
      fun x y hadj ↦ ?_⟩⟩
    · have hvol : MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp
      rw [hvol]
      exact div_le_one_of_le₀ h1_le_M hM_pos.le
    · have hx : x = v := by by_contra hxv; exact hne.false ⟨x, hxv⟩
      have hy : y = v := by by_contra hyv; exact hne.false ⟨y, hyv⟩
      exact False.elim (hadj.ne (hx.trans hy.symm))

private lemma degree_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (u : V₁) :
    G₁.degree u = G₂.degree (e u) := by
  rw [← G₁.card_neighborFinset_eq_degree u, ← G₂.card_neighborFinset_eq_degree (e u)]
  have hmap : (G₁.neighborFinset u).map e.toEquiv.toEmbedding = G₂.neighborFinset (e u) := by
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨x, hadj, hxw⟩ ↦ hxw ▸ e.map_rel_iff.mpr hadj,
      fun hadj ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hadj), e.apply_symm_apply w⟩⟩
  rw [← hmap, Finset.card_map]

/-- **Iterated $D$-core peeling bound**: for every `D : ℕ`, any finite simple graph `G` has an
induced subgraph `G[S]` of minimum degree at least `D` (allowing `S = ∅`) such that
`χ_f(G) ≤ max(χ_f(G[S]), D + 1)`. -/
theorem exists_induce_minDegree_ge_and_fractionalChromaticNumber_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) :
    ∃ S : Finset V,
      (∀ u : (S : Set V), D ≤ (G.induce (S : Set V)).degree u) ∧
      G.fractionalChromaticNumber ≤
        max (G.induce (S : Set V)).fractionalChromaticNumber ((D : ℝ) + 1) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n →
      ∃ S : Finset W,
        (∀ u : (S : Set W), D ≤ (H.induce (S : Set W)).degree u) ∧
        H.fractionalChromaticNumber ≤
          max (H.induce (S : Set W)).fractionalChromaticNumber ((D : ℝ) + 1) from
    h (Fintype.card V) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hn
    by_cases hall : ∀ u : W, D ≤ H.degree u
    · let S : Finset W := Finset.univ
      let e : H.induce (S : Set W) ≃g H :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun w ↦ ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      refine ⟨S, fun u ↦ ?_, ?_⟩
      · rw [degree_eq_of_iso e u]
        exact hall u.val
      · rw [← e.fractionalChromaticNumber_eq]
        exact le_max_left _ _
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      let _ : Fintype {u : W // u ≠ v} := Fintype.ofFinite _
      have hcard_lt : Fintype.card {u : W // u ≠ v} < n := by
        classical
        rw [← hn, ← Finset.card_univ, ← Finset.card_univ (α := W),
          ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
        intro hEq
        have hv_mem : v ∈ (Finset.univ : Finset {u : W // u ≠ v}).map
            ⟨Subtype.val, Subtype.val_injective⟩ := hEq ▸ Finset.mem_univ v
        obtain ⟨u, _, huv⟩ := Finset.mem_map.mp hv_mem
        exact u.property huv
      obtain ⟨S', hS'_deg, hS'_chi⟩ := ih _ hcard_lt (H.deleteVertex v) rfl
      let S : Finset W := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      let e : (H.deleteVertex v).induce (S' : Set {u : W // u ≠ v}) ≃g H.induce (S : Set W) :=
        { toEquiv :=
            { toFun := fun x ↦ ⟨x.val.val, Finset.mem_coe.mpr <|
                Finset.mem_map.mpr ⟨x.val, Finset.mem_coe.mp x.property, rfl⟩⟩
              invFun := fun y ↦
                have hy : ∃ u ∈ S', u.val = y.val :=
                    Finset.mem_map.mp (Finset.mem_coe.mp y.property)
                let u₀ : {u : W // u ≠ v} :=
                  ⟨y.val, fun hvy ↦ by obtain ⟨u, _, huy⟩ := hy; exact u.property (huy.trans hvy)⟩
                ⟨u₀, Finset.mem_coe.mpr <| by
                  obtain ⟨u, huS', huy⟩ := hy
                  exact (Subtype.ext huy : u = u₀) ▸ huS'⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      refine ⟨S, fun u ↦ ?_, ?_⟩
      · rw [degree_eq_of_iso e.symm u]; exact hS'_deg (e.symm u)
      · have hdel := H.fractionalChromaticNumber_le_max_deleteVertex v
        rw [e.fractionalChromaticNumber_eq] at hS'_chi
        have hv_le : (H.degree v : ℝ) + 1 ≤ (D : ℝ) + 1 := by
          exact_mod_cast (by omega : H.degree v + 1 ≤ D + 1)
        exact hdel.trans (max_le hS'_chi (hv_le.trans (le_max_right _ _)))

/-- **Isolated-vertex invariance**: if `G` has at least one vertex of positive degree, deleting all
isolated vertices preserves `G.fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_eq_induce_pos_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpos : ∃ v : V, 0 < G.degree v)
    [Fintype {v : V | 0 < G.degree v}] :
    G.fractionalChromaticNumber =
      (G.induce {v : V | 0 < G.degree v}).fractionalChromaticNumber := by
  refine le_antisymm ?_ (G.fractionalChromaticNumber_induce_le _)
  classical
  obtain ⟨v₀, hv₀⟩ := hpos
  let W := {v : V | 0 < G.degree v}
  have : Nonempty W := ⟨⟨v₀, hv₀⟩⟩
  let r : ℝ := (G.induce W).fractionalChromaticNumber
  have hr_ge_one : 1 ≤ r := (G.induce W).one_le_fractionalChromaticNumber_of_nonempty
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  obtain ⟨p₀, hp₀, hcov₀⟩ := (G.induce W).exists_indepProb_fractionalChromaticNumber
  let isoSet : Finset V := Finset.univ.filter fun v : V ↦ G.degree v = 0
  let liftSet : (G.induce W).indepSets → Finset V := fun I₀ ↦
    I₀.val.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ isoSet
  have hlift_indep (I₀ : (G.induce W).indepSets) : liftSet I₀ ∈ G.indepSets := by
    rw [mem_indepSets_iff]
    intro x hx y hy hxy hadj
    simp only [liftSet, Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
      Function.Embedding.coeFn_mk, isoSet, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ,
      true_and] at hx hy
    have hx_pos : 0 < G.degree x := (G.degree_pos x).mpr fun hiso ↦ hiso y hadj
    have hy_pos : 0 < G.degree y := (G.degree_pos y).mpr fun hiso ↦ hiso x hadj.symm
    rcases hx with ⟨x', hx', rfl⟩ | hx0
    · rcases hy with ⟨y', hy', rfl⟩ | hy0
      · exact (mem_indepSets_iff.mp I₀.property) hx' hy' (Subtype.coe_ne_coe.mp hxy) hadj
      · omega
    · omega
  let Φ : (G.induce W).indepSets → G.indepSets := fun I₀ ↦ ⟨liftSet I₀, hlift_indep I₀⟩
  have hΦ_inj : Function.Injective Φ := fun I₁ I₂ hEq ↦ Subtype.ext <| Finset.ext fun w ↦ by
    have hw_mem (I₀ : (G.induce W).indepSets) : w.val ∈ (Φ I₀).val ↔ w ∈ I₀.val := by
      simp only [Φ, liftSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        isoSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.ne_of_gt w.property, or_false]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ (Subtype.ext huw : u = w) ▸ hu, fun hwI ↦ ⟨w, hwI, rfl⟩⟩
    rw [← hw_mem I₁, ← hw_mem I₂, hEq]
  let p : G.indepSets → ℝ := fun I ↦
    if hI : ∃ I₀ : (G.induce W).indepSets, Φ I₀ = I then p₀ hI.choose else 0
  have hp_apply (I₀ : (G.induce W).indepSets) : p (Φ I₀) = p₀ I₀ := by
    have hex : ∃ J₀ : (G.induce W).indepSets, Φ J₀ = Φ I₀ := ⟨I₀, rfl⟩
    simp only [p, hex, ↓reduceDIte]
    exact congrArg p₀ (hΦ_inj hex.choose_spec)
  have hp_zero {I : G.indepSets} (hnot : ¬ ∃ I₀, Φ I₀ = I) : p I = 0 :=
    dite_eq_right_of_eq_false (eq_false hnot)
  have hp_dist : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun I ↦ ?_, ?_⟩
    · by_cases hex : ∃ I₀, Φ I₀ = I
      · obtain ⟨I₀, rfl⟩ := hex; rw [hp_apply]; exact hp₀.nonneg I₀
      · rw [hp_zero hex]
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Φ)) (fun I _ hnot ↦
          hp_zero fun ⟨I₀, hEq⟩ ↦ hnot (Finset.mem_image.mpr ⟨I₀, Finset.mem_univ _, hEq⟩)),
        Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
      exact (Finset.sum_congr rfl fun I₀ _ ↦ hp_apply I₀).trans hp₀.sum_eq_one
  refine fractionalChromaticNumber_le_of_indepProb hp_dist hr_pos fun v ↦ ?_
  rw [indepVertexProb_def]
  have hsum_img : (∑ I : G.indepSets, if v ∈ I.val then p I else 0) =
      ∑ I₀ : (G.induce W).indepSets, if v ∈ (Φ I₀).val then p₀ I₀ else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Φ)) (fun I _ hnot ↦ by
        have hz : p I = 0 := hp_zero fun ⟨I₀, hEq⟩ ↦
          hnot (Finset.mem_image.mpr ⟨I₀, Finset.mem_univ _, hEq⟩)
        simp [hz]),
      Finset.sum_image (fun _ _ _ _ h ↦ hΦ_inj h)]
    exact Finset.sum_congr rfl fun I₀ _ ↦ by rw [hp_apply]
  rw [hsum_img]
  by_cases hv_pos : 0 < G.degree v
  · let w : W := ⟨v, hv_pos⟩
    have hmem_iff (I₀ : (G.induce W).indepSets) : v ∈ (Φ I₀).val ↔ w ∈ I₀.val := by
      simp only [Φ, liftSet, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        isoSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.ne_of_gt hv_pos, or_false]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ (Subtype.ext huv : u = w) ▸ hu, fun hwI ↦ ⟨w, hwI, rfl⟩⟩
    have heq : (∑ I₀ : (G.induce W).indepSets, if v ∈ (Φ I₀).val then p₀ I₀ else 0) =
        (G.induce W).indepVertexProb p₀ w := by
      rw [(G.induce W).indepVertexProb_def p₀ w]
      exact Finset.sum_congr rfl fun I₀ _ ↦ by simp [hmem_iff I₀]
    exact heq ▸ hcov₀ w
  · have hv0 : G.degree v = 0 := Nat.eq_zero_of_not_pos hv_pos
    have hv_mem (I₀ : (G.induce W).indepSets) : v ∈ (Φ I₀).val :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
    simp only [hv_mem, ↓reduceIte, hp₀.sum_eq_one]
    exact div_le_one_of_le₀ hr_ge_one hr_pos.le

/-- **Connected-component upper bound**: if `0 ≤ B` bounds the fractional chromatic number of every
connected component of `G`, then `G.fractionalChromaticNumber ≤ B`. -/
theorem fractionalChromaticNumber_le_of_forall_connectedComponent [Fintype V]
    (G : SimpleGraph V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : G.ConnectedComponent, ∀ [Fintype c.supp],
      (G.induce c.supp).fractionalChromaticNumber ≤ B) :
    G.fractionalChromaticNumber ≤ B := by
  classical
  by_cases hne : Nonempty V
  · let v₀ : V := Classical.arbitrary V
    have hmem_self (w : V) : w ∈ (G.connectedComponentMk w).supp :=
      (ConnectedComponent.mem_supp_iff _ w).mpr rfl
    let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
    have hc₀_ne : Nonempty c₀.supp := ⟨⟨v₀, hmem_self v₀⟩⟩
    have h1_le_B : 1 ≤ B :=
      (G.induce c₀.supp).one_le_fractionalChromaticNumber_of_nonempty.trans (h c₀)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one h1_le_B
    rw [G.fractionalChromaticNumber_le_iff_hasDemandColoring hB_pos]
    have hcomp (c : G.ConnectedComponent) :
        (G.induce c.supp).HasDemandColoring (fun _ ↦ 1 / B) := by
      obtain ⟨v, rfl⟩ := c.exists_rep
      have : Nonempty (G.connectedComponentMk v).supp := ⟨⟨v, hmem_self v⟩⟩
      exact ((G.induce (G.connectedComponentMk v).supp
        ).fractionalChromaticNumber_le_iff_hasDemandColoring hB_pos).mp (h _)
    choose fc hfc using hcomp
    let col : V → Set ℝ := fun w ↦ fc (G.connectedComponentMk w) ⟨w, hmem_self w⟩
    refine ⟨col, ⟨fun v ↦ (hfc (G.connectedComponentMk v)).1 ⟨v, hmem_self v⟩,
      fun u v hadj ↦ ?_⟩⟩
    have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hu_mem : u ∈ (G.connectedComponentMk v).supp :=
      (ConnectedComponent.mem_supp_iff _ u).mpr hcomp_eq
    have hfc_eq : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂) (hu₁ : u ∈ c₁.supp)
        (hu₂ : u ∈ c₂.supp), fc c₁ ⟨u, hu₁⟩ = fc c₂ ⟨u, hu₂⟩ := by
      intro c₁ c₂ hc hu₁ hu₂; subst hc; rfl
    dsimp only [col]
    rw [hfc_eq hcomp_eq (hmem_self u) hu_mem]
    have hadj' : (G.induce (G.connectedComponentMk v).supp).Adj ⟨u, hu_mem⟩ ⟨v, hmem_self v⟩ :=
      hadj
    exact (hfc (G.connectedComponentMk v)).disjoint hadj'
  · rw [not_nonempty_iff] at hne
    exact G.fractionalChromaticNumber_of_isEmpty ▸ hB

/-- **Connected-component maximization**: on any nonempty finite simple graph `G`,
`G.fractionalChromaticNumber` equals the maximum of `(G.induce c.supp).fractionalChromaticNumber`
over all connected components `c` of `G`. -/
theorem fractionalChromaticNumber_eq_sup'_connectedComponent [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.fractionalChromaticNumber =
      Finset.univ.sup' (⟨G.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩)
        (fun c : G.ConnectedComponent ↦ (G.induce c.supp).fractionalChromaticNumber) := by
  let hne_univ : (Finset.univ : Finset G.ConnectedComponent).Nonempty :=
    ⟨G.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
  let f : G.ConnectedComponent → ℝ :=
    fun c ↦ (G.induce c.supp).fractionalChromaticNumber
  refine le_antisymm ?_
    (Finset.sup'_le hne_univ f fun c _ ↦ G.fractionalChromaticNumber_induce_le _)
  have hB_nonneg : 0 ≤ Finset.univ.sup' hne_univ f :=
    (G.induce (G.connectedComponentMk (Classical.arbitrary V)).supp
      ).fractionalChromaticNumber_nonneg.trans
      (Finset.le_sup' f (Finset.mem_univ (G.connectedComponentMk (Classical.arbitrary V))))
  refine G.fractionalChromaticNumber_le_of_forall_connectedComponent hB_nonneg fun c inst ↦ ?_
  rw [fractionalChromaticNumber_fintype_congr inst _ (G.induce c.supp)]
  exact Finset.le_sup' f (Finset.mem_univ c)

end StructuralBounds

/-! ### 4. Complete-Graph Demand Criterion and Concrete Nontrivial Witnesses -/

section Examples

/-- On a finite vertex type `V`, a nonnegative vertex function `h : V → ℝ` is a realizable demand on
`completeGraph V` if and only if `∑ v : V, h v ≤ 1`. -/
theorem hasDemandColoring_completeGraph_iff {V : Type*} [Fintype V] {h : V → ℝ}
    (hh : ∀ v : V, 0 ≤ h v) :
    (completeGraph V).HasDemandColoring h ↔ ∑ v : V, h v ≤ 1 := by
  classical
  rw [hasDemandColoring_iff_exists_indepProb]
  have hcard_one (I : (completeGraph V).indepSets) : I.val.card ≤ 1 :=
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra huv
      exact (mem_indepSets_iff.mp I.property) hu hv huv huv
  constructor
  · rintro ⟨p, hp, hcov⟩
    calc
      ∑ v : V, h v ≤ ∑ v : V, (completeGraph V).indepVertexProb p v :=
        Finset.sum_le_sum fun v _ ↦ hcov v
      _ = ∑ I : (completeGraph V).indepSets, p I * (I.val.card : ℝ) :=
        (completeGraph V).sum_indepVertexProb_eq_sum_card p
      _ ≤ ∑ I : (completeGraph V).indepSets, p I * 1 :=
        Finset.sum_le_sum fun I _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_one I) (hp.nonneg I)
      _ = 1 := by simp only [mul_one]; exact hp.sum_eq_one
  · intro hsum
    let p : (completeGraph V).indepSets → ℝ := fun I ↦
      if I.val = ∅ then 1 - ∑ v : V, h v
      else if h1 : ∃ v : V, I.val = {v} then h h1.choose else 0
    have hp_empty : p ⟨∅, (completeGraph V).empty_mem_indepSets⟩ = 1 - ∑ v : V, h v := by simp [p]
    have hp_sing (v : V) : p ⟨{v}, (completeGraph V).singleton_mem_indepSets v⟩ = h v := by
      have hex : ∃ u : V, ({v} : Finset V) = {u} := ⟨v, rfl⟩
      simp only [p, (Finset.singleton_nonempty v).ne_empty, ↓reduceIte, hex, ↓reduceDIte]
      exact congrArg h (Finset.singleton_injective hex.choose_spec.symm)
    have hI_cases (I : (completeGraph V).indepSets) :
        I = ⟨∅, (completeGraph V).empty_mem_indepSets⟩ ∨
          ∃ v : V, I = ⟨{v}, (completeGraph V).singleton_mem_indepSets v⟩ := by
      have hle1 := hcard_one I
      rcases Nat.eq_zero_or_eq_succ_pred I.val.card with h0 | h1
      · exact Or.inl (Subtype.ext (Finset.card_eq_zero.mp h0))
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : I.val.card = 1)
        exact Or.inr ⟨v, Subtype.ext hv⟩
    have hp_dist : ProbabilityTheory.IsProbDist p := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun I ↦ ?_, ?_⟩
      · rcases hI_cases I with rfl | ⟨v, rfl⟩
        · rw [hp_empty]; linarith
        · rw [hp_sing]; exact hh v
      · let e0 : (completeGraph V).indepSets := ⟨∅, (completeGraph V).empty_mem_indepSets⟩
        let sng : V ↪ (completeGraph V).indepSets :=
          ⟨fun v ↦ ⟨{v}, (completeGraph V).singleton_mem_indepSets v⟩,
            fun _ _ huv ↦ Finset.singleton_injective (congrArg Subtype.val huv)⟩
        have he0_notMem : e0 ∉ Finset.univ.map sng := by
          simp only [Finset.mem_map, Finset.mem_univ, true_and]
          exact fun ⟨v, hv⟩ ↦ (Finset.singleton_nonempty v).ne_empty (congrArg Subtype.val hv)
        have huniv : (Finset.univ : Finset (completeGraph V).indepSets) =
            insert e0 (Finset.univ.map sng) := by
          ext I
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff, e0,
            sng]
          exact (hI_cases I).imp id fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩
        rw [huniv, Finset.sum_insert he0_notMem, Finset.sum_map]
        have hsum_sng : (∑ x : V, p (sng x)) = ∑ x : V, h x :=
          Finset.sum_congr rfl fun x _ ↦ hp_sing x
        rw [hp_empty, hsum_sng]; ring
    refine ⟨p, hp_dist, fun v ↦ ?_⟩
    rw [indepVertexProb_def]
    let Iv : (completeGraph V).indepSets := ⟨{v}, (completeGraph V).singleton_mem_indepSets v⟩
    have hsingle : (∑ I : (completeGraph V).indepSets, if v ∈ I.val then p I else 0) = p Iv := by
      rw [Finset.sum_eq_single Iv]
      · simp [Iv]
      · intro I _ hne
        rcases hI_cases I with rfl | ⟨u, rfl⟩
        · simp
        · have huv : v ≠ u := fun hvu ↦ hne (by subst hvu; rfl)
          simp [huv]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ Iv))
    rw [hsingle, hp_sing]

/-- Nontrivial positive witness on `cycleGraph 5`: the constant demand `2 / 5` is a valid demand
function and `cycleGraph 5` admits a measurable `(2 / 5)`-demand coloring. -/
theorem hasDemandColoring_cycleGraph_five_two_fifths :
    IsDemandFunction (fun _ : Fin 5 ↦ (2 / 5 : ℝ)) ∧
      (cycleGraph 5).HasDemandColoring (fun _ ↦ 2 / 5) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hdc := ((cycleGraph 5).fractionalChromaticNumber_le_iff_hasDemandColoring
    (r := 5 / 2) (by norm_num)).mp fractionalChromaticNumber_cycleGraph_five.le
  exact hdc.mono_demand fun _ ↦ by norm_num

/-- Nontrivial negative witness on `cycleGraph 5`: although the constant function `1 / 2` is a
demand function, `cycleGraph 5` does not admit a measurable `(1 / 2)`-demand coloring. -/
theorem not_hasDemandColoring_cycleGraph_five_one_half :
    IsDemandFunction (fun _ : Fin 5 ↦ (1 / 2 : ℝ)) ∧
      ¬ (cycleGraph 5).HasDemandColoring (fun _ ↦ 1 / 2) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun hdc ↦ ?_⟩
  have hle := ((cycleGraph 5).fractionalChromaticNumber_le_iff_hasDemandColoring
    (r := 2) (by norm_num)).mpr (hdc : (cycleGraph 5).HasDemandColoring (fun _ ↦ 1 / (2 : ℝ)))
  rw [fractionalChromaticNumber_cycleGraph_five] at hle; norm_num at hle

/-- Nontrivial positive witness on `completeGraph (Fin 3)`: the constant demand `1 / 3` is a valid
demand function and `completeGraph (Fin 3)` admits a measurable `(1 / 3)`-demand coloring. -/
theorem hasDemandColoring_completeGraph_fin_three_one_third :
    IsDemandFunction (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      (completeGraph (Fin 3)).HasDemandColoring (fun _ ↦ 1 / 3) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hasDemandColoring_completeGraph_iff (fun _ ↦ by norm_num)]; norm_num [Fin.sum_univ_three]

/-- Nontrivial negative witness on `completeGraph (Fin 3)`: although the constant function `1 / 2`
is a demand function, `completeGraph (Fin 3)` does not admit a measurable `(1 / 2)`-demand
coloring. -/
theorem not_hasDemandColoring_completeGraph_fin_three_one_half :
    IsDemandFunction (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∧
      ¬ (completeGraph (Fin 3)).HasDemandColoring (fun _ ↦ 1 / 2) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hasDemandColoring_completeGraph_iff (fun _ ↦ by norm_num)]; norm_num [Fin.sum_univ_three]

/-- Nontrivial inhomogeneous positive witness on `completeGraph (Fin 3)`: the non-constant demand
`(1 / 2, 1 / 3, 1 / 6)` on `Fin 3` is realizable on `K_3`. -/
theorem hasDemandColoring_completeGraph_fin_three_inhomogeneous :
    (completeGraph (Fin 3)).HasDemandColoring ![1 / 2, 1 / 3, 1 / 6] := by
  rw [hasDemandColoring_completeGraph_iff (fun i ↦ by fin_cases i <;> norm_num)]
  norm_num [Fin.sum_univ_three]

/-- Nontrivial negative witness for `IsDemandFunction` on `Fin 3`. -/
theorem exists_not_isDemandFunction_fin_three :
    ∃ h : Fin 3 → ℝ, ¬ IsDemandFunction h :=
  ⟨fun _ ↦ 2, fun hh ↦ by linarith [hh.le_one 0]⟩

end Examples

end SimpleGraph
