/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Inhomogeneous Independent-Edge Random Graphs on `SimpleGraph V`

Inhomogeneous independent-edge random graphs on `SimpleGraph V` over arbitrary vertex types `V`:

1. **Configuration bijection and measurability**: canonical equivalence
   `SimpleGraph.topBondOpenGraphEquiv` between Boolean edge configurations on the complete graph
   `⊤` and `SimpleGraph V`, measurability of `SimpleGraph.bondOpenGraph`, and singleton
   measurability `SimpleGraph.measurableSet_singleton` over countable `V`.
2. **Inhomogeneous random graph law (`SimpleGraph.inhomogRandom`)**: probability-measure instance,
   reduction to `SimpleGraph.binomialRandom` for constant edge probabilities, boundary Dirac laws
   at `0` and `1`, exact finite-graph singleton probabilities, marginal edge probabilities
   `(inhomogRandom V p).real {G | G.Adj u v} = (p s(u, v) : ℝ)`, and deterministic realization of
   `SimpleGraph.geometricGraph` from distance-threshold indicators.

## Main declarations

- `SimpleGraph.topBondOpenGraphEquiv`, `SimpleGraph.topBondOpenGraphEquiv_apply`,
  `SimpleGraph.topBondOpenGraphEquiv_symm_apply`,
  `SimpleGraph.topBondOpenGraphEquiv_symm_apply_eq_true`.
- `SimpleGraph.measurable_bondOpenGraph`, `SimpleGraph.measurableSet_singleton`.
- `SimpleGraph.inhomogRandom`, `SimpleGraph.inhomogRandom_def`,
  `SimpleGraph.instIsProbabilityMeasureInhomogRandom`, `SimpleGraph.inhomogRandom_const`,
  `SimpleGraph.inhomogRandom_zero`, `SimpleGraph.inhomogRandom_one`,
  `SimpleGraph.inhomogRandom_real_singleton`, `SimpleGraph.inhomogRandom_real_adj`,
  `SimpleGraph.inhomogRandom_indicator_dist_le`,
  `SimpleGraph.inhomogRandom_eq_inhomogeneousRandomMeasure`.

## References

* O. K. Kazemi, S. M. Taheri, *Entropy of spatial network with applications to non-extensive
  statistical mechanics*, arXiv:2502.13225 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace SimpleGraph

section InhomogRandom

/-- Canonical equivalence between edge-openness configurations on the complete graph `⊤` and
simple graphs on `V`. -/
noncomputable def topBondOpenGraphEquiv (V : Type*) :
    ((⊤ : SimpleGraph V).edgeSet → Bool) ≃ SimpleGraph V where
  toFun := (⊤ : SimpleGraph V).bondOpenGraph
  invFun G e := @decide (e.val ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
      simp only [bondOpenGraph_edgeSet, Set.mem_ofPred_eq]
      cases hω : ω ⟨s(u, v), he⟩ <;> simp [huv, hω]
  right_inv G := by
    ext u v
    simp only [bondOpenGraph_adj, top_adj, decide_eq_true_eq, mem_edgeSet]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨G.ne_of_adj hadj, hadj⟩⟩

/-- Forward evaluation of `SimpleGraph.topBondOpenGraphEquiv`. -/
@[simp]
theorem topBondOpenGraphEquiv_apply (V : Type*) (ω : (⊤ : SimpleGraph V).edgeSet → Bool) :
    topBondOpenGraphEquiv V ω = (⊤ : SimpleGraph V).bondOpenGraph ω := rfl

/-- Inverse evaluation of `SimpleGraph.topBondOpenGraphEquiv`. -/
@[simp]
theorem topBondOpenGraphEquiv_symm_apply (V : Type*) (G : SimpleGraph V)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    (topBondOpenGraphEquiv V).symm G e =
      @decide (e.val ∈ G.edgeSet) (Classical.propDecidable _) := rfl

/-- Characterization of when `(topBondOpenGraphEquiv V).symm G e` is `true`. -/
@[grind =]
theorem topBondOpenGraphEquiv_symm_apply_eq_true (V : Type*) (G : SimpleGraph V)
    (e : (⊤ : SimpleGraph V).edgeSet) :
    (topBondOpenGraphEquiv V).symm G e = true ↔ e.val ∈ G.edgeSet := by
  simp

/-- Forming the open bond subgraph `G.bondOpenGraph` is measurable on `G.edgeSet → Bool`. -/
@[fun_prop]
theorem measurable_bondOpenGraph {V : Type*} (G : SimpleGraph V) :
    Measurable G.bondOpenGraph := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  by_cases huv : G.Adj u v
  · have heq : (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).Adj u v) =
        fun ω ↦ ω ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = true := by
      ext ω; simp [huv]
    rw [heq]
    exact (measurable_of_countable (· = true)).comp (measurable_pi_apply _)
  · have heq : (fun ω : G.edgeSet → Bool ↦ (G.bondOpenGraph ω).Adj u v) = fun _ ↦ False := by
      ext ω; simp [huv]
    rw [heq]
    exact measurable_const

/-- In the coordinate-evaluation `σ`-algebra on `SimpleGraph V` over a countable vertex type
`V`, every singleton graph `{G}` is measurable. -/
theorem measurableSet_singleton {V : Type*} [Countable V] (G : SimpleGraph V) :
    MeasurableSet ({G} : Set (SimpleGraph V)) := by
  have h : ({G} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V, {H : SimpleGraph V | H.Adj u v ↔ G.Adj u v} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq, SimpleGraph.ext_iff,
      _root_.funext_iff, eq_iff_iff]
  rw [h]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  by_cases huv : G.Adj u v
  · simp only [huv, iff_true]
    exact measurableSet_setOfPred.2 (measurable_iff_adj.mp measurable_id u v)
  · simp only [huv, iff_false]
    exact (measurableSet_setOfPred.2 (measurable_iff_adj.mp measurable_id u v)).compl

/-- Inhomogeneous independent-edge random graph law on `SimpleGraph V` with edge probabilities
`p : Sym2 V → unitInterval`. -/
noncomputable def inhomogRandom (V : Type*) (p : Sym2 V → unitInterval) :
    Measure (SimpleGraph V) :=
  (bernoulliProdMeasure (fun e : (⊤ : SimpleGraph V).edgeSet ↦ p e.val)).map
    (⊤ : SimpleGraph V).bondOpenGraph

/-- Definitional expansion of `SimpleGraph.inhomogRandom`. -/
theorem inhomogRandom_def (V : Type*) (p : Sym2 V → unitInterval) :
    inhomogRandom V p =
      (bernoulliProdMeasure (fun e : (⊤ : SimpleGraph V).edgeSet ↦ p e.val)).map
        (⊤ : SimpleGraph V).bondOpenGraph := rfl

/-- Every inhomogeneous random graph law is a probability measure. -/
instance instIsProbabilityMeasureInhomogRandom (V : Type*) (p : Sym2 V → unitInterval) :
    IsProbabilityMeasure (inhomogRandom V p) :=
  ⟨by
    rw [inhomogRandom_def, Measure.map_apply (measurable_bondOpenGraph ⊤) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- For a constant edge probability `q`, `inhomogRandom` reduces to `SimpleGraph.binomialRandom`
over any countable vertex type `V`. -/
theorem inhomogRandom_const (V : Type*) [Countable V] (q : unitInterval) :
    inhomogRandom V (fun _ ↦ q) = SimpleGraph.binomialRandom V q := by
  rw [inhomogRandom_def, ← bernoulliHomMeasure_def, ← bondMeasure_def, map_bondOpenGraph_top]

/-- At zero edge probabilities, `inhomogRandom V 0` is the Dirac mass at the edgeless graph `⊥`.
-/
@[simp]
theorem inhomogRandom_zero (V : Type*) : inhomogRandom V 0 = Measure.dirac ⊥ := by
  rw [inhomogRandom_def]
  have h0 : (fun e : (⊤ : SimpleGraph V).edgeSet ↦ (0 : Sym2 V → unitInterval) e.val) = 0 := rfl
  rw [h0, bernoulliProdMeasure_zero, Measure.map_dirac' (measurable_bondOpenGraph ⊤),
    bondOpenGraph_false]

/-- At unit edge probabilities, `inhomogRandom V 1` is the Dirac mass at the complete graph `⊤`.
-/
@[simp]
theorem inhomogRandom_one (V : Type*) : inhomogRandom V 1 = Measure.dirac ⊤ := by
  rw [inhomogRandom_def]
  have h1 : (fun e : (⊤ : SimpleGraph V).edgeSet ↦ (1 : Sym2 V → unitInterval) e.val) = 1 := rfl
  rw [h1, bernoulliProdMeasure_one, Measure.map_dirac' (measurable_bondOpenGraph ⊤),
    bondOpenGraph_true]

/-- Over a finite vertex type, the singleton probability of `G` under `inhomogRandom V p`
factors over the edges of `⊤`. -/
theorem inhomogRandom_real_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (G : SimpleGraph V) :
    (inhomogRandom V p).real {G} =
      ∏ e : (⊤ : SimpleGraph V).edgeSet,
        by classical exact if e.val ∈ G.edgeSet then (p e.val : ℝ) else 1 - (p e.val : ℝ) := by
  rw [inhomogRandom_def,
    map_measureReal_apply (measurable_bondOpenGraph ⊤) (measurableSet_singleton G)]
  have hpre : (⊤ : SimpleGraph V).bondOpenGraph ⁻¹' {G} =
      {(topBondOpenGraphEquiv V).symm G} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← topBondOpenGraphEquiv_apply V ω]
    exact ⟨fun h ↦ (Equiv.eq_symm_apply (topBondOpenGraphEquiv V)).mpr h,
      fun h ↦ (Equiv.eq_symm_apply (topBondOpenGraphEquiv V)).mp h⟩
  rw [hpre, bernoulliProdMeasure_real_singleton]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  classical simp [topBondOpenGraphEquiv_symm_apply]

/-- For distinct vertices `u ≠ v`, the marginal edge probability under `inhomogRandom V p` is
`(p s(u, v) : ℝ)`. -/
theorem inhomogRandom_real_adj (V : Type*) (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) :
    (inhomogRandom V p).real {G : SimpleGraph V | G.Adj u v} = (p s(u, v) : ℝ) := by
  have hadj_meas : MeasurableSet {G : SimpleGraph V | G.Adj u v} :=
    measurableSet_setOfPred.2 (measurable_iff_adj.1 measurable_id u v)
  rw [inhomogRandom_def, map_measureReal_apply (measurable_bondOpenGraph ⊤) hadj_meas]
  have hpre : (⊤ : SimpleGraph V).bondOpenGraph ⁻¹' {G : SimpleGraph V | G.Adj u v} =
      {ω : (⊤ : SimpleGraph V).edgeSet → Bool |
        ω ⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩ = true} := by
    ext ω
    simp [huv]
  rw [hpre, bernoulliProdMeasure_real_eval_true]

private lemma bernoulliProdMeasure_eq_dirac_of_real_eq_ite {ι : Type*} (q : ι → unitInterval)
    (ω : ι → Bool) (hq : ∀ i : ι, (q i : ℝ) = if ω i then 1 else 0) :
    bernoulliProdMeasure q = Measure.dirac ω := by
  rw [bernoulliProdMeasure_def]
  have hcoord : (fun i : ι ↦ bernoulliMeasure true false (q i)) =
      fun i : ι ↦ Measure.dirac (ω i) := by
    ext i
    cases hi : ω i
    · have hqi : q i = 0 := Subtype.ext (by simpa [hi] using hq i)
      simp [hqi]
    · have hqi : q i = 1 := Subtype.ext (by simpa [hi] using hq i)
      simp [hqi]
  rw [hcoord, Measure.infinitePi_dirac]

/-- When edge probabilities are deterministic indicators `Dist.dist (Ψ u) (Ψ v) ≤ r`,
`inhomogRandom` collapses to the Dirac mass at `SimpleGraph.geometricGraph Ψ r`. -/
theorem inhomogRandom_indicator_dist_le {V X : Type*} [PseudoMetricSpace X]
    (Ψ : V → X) (r : ℝ) (p : Sym2 V → unitInterval)
    (hp : ∀ u v : V, (p s(u, v) : ℝ) = if Dist.dist (Ψ u) (Ψ v) ≤ r then 1 else 0) :
    inhomogRandom V p = Measure.dirac (SimpleGraph.geometricGraph Ψ r) := by
  let ω₀ : (⊤ : SimpleGraph V).edgeSet → Bool :=
    (topBondOpenGraphEquiv V).symm (SimpleGraph.geometricGraph Ψ r)
  have hq : ∀ e : (⊤ : SimpleGraph V).edgeSet, (p e.val : ℝ) = if ω₀ e then 1 else 0 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
      have hmem : ω₀ ⟨s(u, v), he⟩ = true ↔ Dist.dist (Ψ u) (Ψ v) ≤ r := by
        simp [ω₀, huv]
      rw [hp u v]
      by_cases hd : Dist.dist (Ψ u) (Ψ v) ≤ r
      · have hω : ω₀ ⟨s(u, v), he⟩ = true := hmem.mpr hd
        simp [hd, hω]
      · have hω : ω₀ ⟨s(u, v), he⟩ = false := Bool.eq_false_iff.mpr (mt hmem.mp hd)
        simp [hd, hω]
  rw [inhomogRandom_def, bernoulliProdMeasure_eq_dirac_of_real_eq_ite _ ω₀ hq,
    Measure.map_dirac' (measurable_bondOpenGraph ⊤)]
  exact congrArg Measure.dirac ((topBondOpenGraphEquiv V).apply_symm_apply _)

/-- For a finite vertex type `V`, `SimpleGraph.inhomogRandom V p` coincides with
`SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem inhomogRandom_eq_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    inhomogRandom V p = inhomogeneousRandomMeasure V p := by
  classical
  ext A _
  have hfin : A.Finite := Set.toFinite A
  have hA_eq : A = ⋃ G ∈ hfin.toFinset, ({G} : Set (SimpleGraph V)) := by
    ext G; simp
  have hsum : ∀ μ : Measure (SimpleGraph V), μ A = ∑ G ∈ hfin.toFinset, μ {G} := fun μ ↦ by
    conv_lhs => rw [hA_eq]
    exact measure_biUnion_finset (fun G _ H _ hGH ↦ Set.disjoint_singleton.mpr hGH)
      fun G _ ↦ SimpleGraph.measurableSet_singleton G
  rw [hsum, hsum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top _ _),
    ← ofReal_measureReal (h := measure_ne_top _ _)]
  congr 1
  rw [inhomogRandom_real_singleton, inhomogeneousRandomMeasure_real_singleton,
    inhomogeneousWeight_def]
  let eEquiv : (⊤ : SimpleGraph V).edgeSet ≃ nonDiagSym2Finset V :=
    { toFun := fun e ↦ ⟨e.val, mem_nonDiagSym2Finset_iff.mpr
        ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.property)⟩
      invFun := fun e ↦ ⟨e.val, by
        rcases e with ⟨e, he⟩
        have hnd := mem_nonDiagSym2Finset_iff.mp he
        induction e using Sym2.ind with | _ u v =>
        exact (⊤ : SimpleGraph V).mem_edgeSet.mpr (by simpa using hnd)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let w : Sym2 V → ℝ := fun e ↦ if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)
  have h1 : (∏ e : (⊤ : SimpleGraph V).edgeSet,
        by classical exact if e.val ∈ G.edgeSet then (p e.val : ℝ) else 1 - (p e.val : ℝ)) =
      ∏ e : (⊤ : SimpleGraph V).edgeSet, w e.val := rfl
  have h2 : (∏ e ∈ nonDiagSym2Finset V,
        if e ∈ G.edgeSet then (p e : ℝ) else 1 - (p e : ℝ)) =
      ∏ e ∈ nonDiagSym2Finset V, w e := rfl
  rw [h1, h2]
  exact (Fintype.prod_equiv eEquiv _ (fun e : nonDiagSym2Finset V ↦ w e.val) fun _ ↦ rfl).trans
    (Finset.prod_coe_sort (nonDiagSym2Finset V) w)

end InhomogRandom

end SimpleGraph
