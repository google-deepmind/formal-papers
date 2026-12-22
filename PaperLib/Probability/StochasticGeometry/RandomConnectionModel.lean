/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticGeometry.InhomogeneousRandomGraph
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The Spatial Random Connection Model and Conditional Markov Kernel

This module develops the spatial random connection model (RCM) over a pseudometric space `(X, d)`
equipped with a sampling probability measure `ν` and a radial connection function
`g : ℝ → unitInterval`:

1. **Conditional random connection laws and Markov kernel**: radial edge-probability profile
   `ProbabilityTheory.rcmEdgeProb`, conditional graph laws `ProbabilityTheory.rcmCondLaw` with
   exact singleton and marginal edge probabilities and constant/threshold specializations,
   measurability `ProbabilityTheory.measurable_rcmCondLaw`, and the Markov kernel
   `ProbabilityTheory.rcmCondKernel`.
2. **Unconditional spatial random connection law (`ProbabilityTheory.rcmLaw`)**: mixture of
   `rcmCondLaw` against `uniformSampleMeasure V ν`, probability-measure theorem
   `ProbabilityTheory.instIsProbabilityMeasureRcmLaw`, reductions to `SimpleGraph.binomialRandom`
   and `SimpleGraph.geometricGraph`, expected pair connection probability
   `ProbabilityTheory.rcmAvgEdgeProb`, singleton disintegration
   `ProbabilityTheory.rcmLaw_real_singleton`, and marginal edge probability identity
   `ProbabilityTheory.rcmLaw_real_adj`.

## Main declarations

- `ProbabilityTheory.rcmEdgeProb`, `ProbabilityTheory.rcmEdgeProb_def`,
  `ProbabilityTheory.rcmEdgeProb_mk`.
- `ProbabilityTheory.rcmCondLaw`, `ProbabilityTheory.rcmCondLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureRcmCondLaw`,
  `ProbabilityTheory.rcmCondLaw_real_singleton`, `ProbabilityTheory.rcmCondLaw_real_adj`,
  `ProbabilityTheory.rcmCondLaw_const`, `ProbabilityTheory.rcmCondLaw_indicator_dist_le`,
  `ProbabilityTheory.measurable_rcmCondLaw`, `ProbabilityTheory.rcmCondKernel`,
  `ProbabilityTheory.rcmCondKernel_def`, `ProbabilityTheory.rcmCondKernel_apply`,
  `ProbabilityTheory.instIsMarkovKernelRcmCondKernel`.
- `ProbabilityTheory.rcmLaw`, `ProbabilityTheory.rcmLaw_def`,
  `ProbabilityTheory.aemeasurable_rcmCondLaw`,
  `ProbabilityTheory.instIsProbabilityMeasureRcmLaw`, `ProbabilityTheory.rcmLaw_const`,
  `ProbabilityTheory.rcmLaw_indicator_dist_le`, `ProbabilityTheory.rcmAvgEdgeProb`,
  `ProbabilityTheory.rcmAvgEdgeProb_def`, `ProbabilityTheory.coe_rcmAvgEdgeProb`,
  `ProbabilityTheory.rcmLaw_real_singleton`, `ProbabilityTheory.rcmLaw_real_adj`.

## References

* O. K. Kazemi, S. M. Taheri, *Entropy of spatial network with applications to non-extensive
  statistical mechanics*, arXiv:2502.13225 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory SimpleGraph
open scoped ENNReal unitInterval

section SpatialRCM

/-- Edge probability profile induced by connection function `g : ℝ → unitInterval` and vertex
positions `x : V → X`. -/
def rcmEdgeProb (g : ℝ → unitInterval) {{X : Type*}} [PseudoMetricSpace X] {V : Type*}
    (x : V → X) : Sym2 V → unitInterval :=
  Sym2.lift ⟨fun u v ↦ g (Dist.dist (x u) (x v)), fun u v ↦ by
    dsimp only; rw [_root_.dist_comm]⟩

/-- Definitional expansion of `ProbabilityTheory.rcmEdgeProb`. -/
theorem rcmEdgeProb_def (g : ℝ → unitInterval) {{X : Type*}} [PseudoMetricSpace X]
    {V : Type*} (x : V → X) :
    rcmEdgeProb g x =
      Sym2.lift ⟨fun u v ↦ g (Dist.dist (x u) (x v)), fun u v ↦ by
        dsimp only; rw [_root_.dist_comm]⟩ := rfl

/-- Evaluation of `ProbabilityTheory.rcmEdgeProb` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem rcmEdgeProb_mk (g : ℝ → unitInterval) {{X : Type*}} [PseudoMetricSpace X]
    {V : Type*} (x : V → X) (u v : V) :
    rcmEdgeProb g x s(u, v) = g (Dist.dist (x u) (x v)) := rfl

/-- Conditional spatial random connection graph law given vertex positions `x : V → X`. -/
noncomputable def rcmCondLaw (V : Type*) {{X : Type*}} [PseudoMetricSpace X]
    (g : ℝ → unitInterval) (x : V → X) : Measure (SimpleGraph V) :=
  SimpleGraph.inhomogRandom V (rcmEdgeProb g x)

/-- Definitional expansion of `ProbabilityTheory.rcmCondLaw`. -/
theorem rcmCondLaw_def (V : Type*) {{X : Type*}} [PseudoMetricSpace X]
    (g : ℝ → unitInterval) (x : V → X) :
    rcmCondLaw V g x = SimpleGraph.inhomogRandom V (rcmEdgeProb g x) := rfl

/-- Every conditional spatial random connection graph law is a probability measure. -/
instance instIsProbabilityMeasureRcmCondLaw (V : Type*) {{X : Type*}} [PseudoMetricSpace X]
    (g : ℝ → unitInterval) (x : V → X) : IsProbabilityMeasure (rcmCondLaw V g x) := by
  rw [rcmCondLaw_def]; infer_instance

/-- Over a finite vertex type, the conditional singleton probability of `G` under `rcmCondLaw`
factors over the edges of `⊤`. -/
theorem rcmCondLaw_real_singleton (V : Type*) [Fintype V] [DecidableEq V] {{X : Type*}}
    [PseudoMetricSpace X] (g : ℝ → unitInterval) (x : V → X) (G : SimpleGraph V) :
    (rcmCondLaw V g x).real {G} =
      ∏ e : (⊤ : SimpleGraph V).edgeSet,
        by classical exact if e.val ∈ G.edgeSet then (rcmEdgeProb g x e.val : ℝ)
          else 1 - (rcmEdgeProb g x e.val : ℝ) := by
  rw [rcmCondLaw_def, SimpleGraph.inhomogRandom_real_singleton]

/-- Given vertex positions `x : V → X`, distinct vertices `u ≠ v` are adjacent with probability
`(g (Dist.dist (x u) (x v)) : ℝ)`. -/
theorem rcmCondLaw_real_adj (V : Type*) {{X : Type*}} [PseudoMetricSpace X]
    (g : ℝ → unitInterval) (x : V → X) {u v : V} (huv : u ≠ v) :
    (rcmCondLaw V g x).real {G : SimpleGraph V | G.Adj u v} =
      (g (Dist.dist (x u) (x v)) : ℝ) := by
  rw [rcmCondLaw_def, SimpleGraph.inhomogRandom_real_adj V (rcmEdgeProb g x) huv, rcmEdgeProb_mk]

/-- For a constant connection function `q`, `rcmCondLaw` agrees with `SimpleGraph.binomialRandom`
over any countable vertex type `V`. -/
theorem rcmCondLaw_const (V : Type*) [Countable V] {{X : Type*}} [PseudoMetricSpace X]
    (q : unitInterval) (x : V → X) :
    rcmCondLaw V (fun _ ↦ q) x = SimpleGraph.binomialRandom V q := by
  have heq : rcmEdgeProb (fun _ ↦ q) x = fun _ ↦ q := by
    ext e; induction e using Sym2.ind; rfl
  rw [rcmCondLaw_def, heq, SimpleGraph.inhomogRandom_const]

/-- When `g` is the distance-threshold indicator `Dist.dist ≤ r`, `rcmCondLaw` is the Dirac mass
at `SimpleGraph.geometricGraph x r`. -/
theorem rcmCondLaw_indicator_dist_le (V : Type*) {{X : Type*}} [PseudoMetricSpace X]
    (g : ℝ → unitInterval) (r : ℝ) (hg : ∀ d : ℝ, (g d : ℝ) = if d ≤ r then 1 else 0)
    (x : V → X) :
    rcmCondLaw V g x = Measure.dirac (SimpleGraph.geometricGraph x r) := by
  rw [rcmCondLaw_def]
  exact SimpleGraph.inhomogRandom_indicator_dist_le x r (rcmEdgeProb g x) fun u v ↦ by
    rw [rcmEdgeProb_mk, hg]

/-- Measurability of the conditional random connection law `rcmCondLaw V g` on `V → X` for finite
`V` and measurable `g : ℝ → unitInterval`. -/
@[fun_prop]
theorem measurable_rcmCondLaw (V : Type*) [Finite V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {g : ℝ → unitInterval} (hg : Measurable g) :
    Measurable (rcmCondLaw V g : (V → X) → Measure (SimpleGraph V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (SimpleGraph.topBondOpenGraphEquiv V)
  refine Measure.measurable_measure.mpr fun s _ ↦ ?_
  have hs_union : s = ⋃ G ∈ s.toFinset, ({G} : Set (SimpleGraph V)) := by
    ext G; simp
  have hsum : (fun x : V → X ↦ rcmCondLaw V g x s) =
      fun x : V → X ↦ ∑ G ∈ s.toFinset, rcmCondLaw V g x {G} := by
    ext x
    conv_lhs => rw [hs_union]
    exact measure_biUnion_finset (fun G _ H _ hGH ↦ Set.disjoint_singleton.mpr hGH)
      fun G _ ↦ SimpleGraph.measurableSet_singleton G
  rw [hsum]
  refine Finset.measurable_sum s.toFinset fun G _ ↦ ?_
  have hcoe : (fun x : V → X ↦ rcmCondLaw V g x {G}) =
      fun x : V → X ↦ ENNReal.ofReal ((rcmCondLaw V g x).real {G}) := by
    ext x; exact (ofReal_measureReal (h := measure_ne_top _ _)).symm
  rw [hcoe]
  refine ENNReal.measurable_ofReal.comp ?_
  simp_rw [rcmCondLaw_real_singleton]
  refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hmeas_edge : Measurable (fun x : V → X ↦ (rcmEdgeProb g x s(u, v) : ℝ)) := by
      simp only [rcmEdgeProb_mk]
      exact continuous_subtypeVal.measurable.comp
        (hg.comp (measurable_dist.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))))
    by_cases hmem : s(u, v) ∈ G.edgeSet
    · simp only [hmem, ↓reduceIte]; exact hmeas_edge
    · simp only [hmem, ↓reduceIte]; exact measurable_const.sub hmeas_edge

/-- Conditional random connection Markov kernel from vertex configurations `V → X` to
`SimpleGraph V`. -/
noncomputable def rcmCondKernel (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (g : ℝ → unitInterval) (hg : Measurable g) :
    Kernel (V → X) (SimpleGraph V) where
  toFun := rcmCondLaw V g
  measurable' := measurable_rcmCondLaw V hg

/-- Definitional expansion of `ProbabilityTheory.rcmCondKernel`. -/
theorem rcmCondKernel_def (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (g : ℝ → unitInterval) (hg : Measurable g) :
    (rcmCondKernel V g hg : Kernel (V → X) (SimpleGraph V)) =
      ⟨rcmCondLaw V g, measurable_rcmCondLaw V hg⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.rcmCondKernel`. -/
@[simp, grind =]
theorem rcmCondKernel_apply (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (g : ℝ → unitInterval) (hg : Measurable g) (x : V → X) :
    rcmCondKernel V g hg x = rcmCondLaw V g x := rfl

/-- `ProbabilityTheory.rcmCondKernel` is a Markov kernel. -/
instance instIsMarkovKernelRcmCondKernel (V : Type*) [Fintype V] {{X : Type*}}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (g : ℝ → unitInterval) (hg : Measurable g) :
    IsMarkovKernel (rcmCondKernel V g hg : Kernel (V → X) (SimpleGraph V)) :=
  ⟨fun x ↦ by rw [rcmCondKernel_apply]; infer_instance⟩

/-- Unconditional spatial random connection graph law on `SimpleGraph V` for i.i.d. vertex
positions drawn from `ν` and connection function `g : ℝ → unitInterval`. -/
noncomputable def rcmLaw (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) : Measure (SimpleGraph V) :=
  (uniformSampleMeasure V ν).bind (rcmCondLaw V g)

/-- Definitional expansion of `ProbabilityTheory.rcmLaw`. -/
theorem rcmLaw_def (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) :
    rcmLaw V ν g = (uniformSampleMeasure V ν).bind (rcmCondLaw V g) := rfl

/-- Almost-everywhere measurability of `rcmCondLaw V g` under `uniformSampleMeasure V ν`. -/
@[fun_prop]
theorem aemeasurable_rcmCondLaw (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) {g : ℝ → unitInterval} (hg : Measurable g) :
    AEMeasurable (rcmCondLaw V g : (V → X) → Measure (SimpleGraph V))
      (uniformSampleMeasure V ν) :=
  (measurable_rcmCondLaw V hg).aemeasurable

/-- For a probability measure `ν` and measurable connection function `g`, `rcmLaw V ν g` is a
probability measure. -/
theorem instIsProbabilityMeasureRcmLaw (V : Type*) [Fintype V] {{X : Type*}}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (ν : Measure X) [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) :
    IsProbabilityMeasure (rcmLaw V ν g) := by
  rw [rcmLaw_def]
  exact ⟨by rw [Measure.bind_apply MeasurableSet.univ (aemeasurable_rcmCondLaw V ν hg)]; simp⟩

/-- For a constant connection function `q` and probability measure `ν`, `rcmLaw V ν (fun _ ↦ q)`
equals `SimpleGraph.binomialRandom V q`. -/
theorem rcmLaw_const (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (q : unitInterval) :
    rcmLaw V ν (fun _ ↦ q) = SimpleGraph.binomialRandom V q := by
  rw [rcmLaw_def, show (rcmCondLaw V (fun _ ↦ q) : (V → X) → Measure (SimpleGraph V)) =
      fun _ ↦ SimpleGraph.binomialRandom V q from funext (rcmCondLaw_const V q),
    Measure.bind_const, measure_univ, one_smul]

/-- When `g` is the distance-threshold indicator `Dist.dist ≤ r`, `rcmLaw V ν g` reduces to the
random geometric graph law `(uniformSampleMeasure V ν).map (fun x ↦ geometricGraph x r)`. -/
theorem rcmLaw_indicator_dist_le (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) (g : ℝ → unitInterval) (r : ℝ)
    (hg : ∀ d : ℝ, (g d : ℝ) = if d ≤ r then 1 else 0) :
    rcmLaw V ν g =
      (uniformSampleMeasure V ν).map (fun x : V → X ↦ SimpleGraph.geometricGraph x r) := by
  have hmeas : Measurable (fun x : V → X ↦ SimpleGraph.geometricGraph x r) := by
    refine measurable_iff_adj.mpr fun u v ↦ ?_
    simp only [geometricGraph_adj]
    exact measurable_const.and (measurableSet_setOfPred.mp (measurableSet_Iic.preimage
      (measurable_dist.comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v)))))
  rw [rcmLaw_def, show (rcmCondLaw V g : (V → X) → Measure (SimpleGraph V)) =
      fun x ↦ Measure.dirac (SimpleGraph.geometricGraph x r) from
      funext (rcmCondLaw_indicator_dist_le V g r hg),
    Measure.bind_dirac_eq_map _ hmeas]

/-- Expected edge probability `∫ p : X × X, (g (Dist.dist p.1 p.2) : ℝ) ∂(ν.prod ν)` of the
spatial random connection model. -/
noncomputable def rcmAvgEdgeProb {{X : Type*}} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (g : ℝ → unitInterval) : unitInterval :=
  ⟨∫ p : X × X, (g (Dist.dist p.1 p.2) : ℝ) ∂(ν.prod ν),
    integral_nonneg fun p ↦ (g (Dist.dist p.1 p.2)).property.1,
    by
      by_cases hint : Integrable (fun p : X × X ↦ (g (Dist.dist p.1 p.2) : ℝ)) (ν.prod ν)
      · calc ∫ p : X × X, (g (Dist.dist p.1 p.2) : ℝ) ∂(ν.prod ν)
            ≤ ∫ _ : X × X, (1 : ℝ) ∂(ν.prod ν) :=
              integral_mono hint (integrable_const 1) fun p ↦ (g (Dist.dist p.1 p.2)).property.2
          _ = 1 := by simp
      · rw [integral_undef hint]; exact zero_le_one⟩

/-- Definitional expansion of `ProbabilityTheory.rcmAvgEdgeProb`. -/
theorem rcmAvgEdgeProb_def {{X : Type*}} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (g : ℝ → unitInterval) :
    rcmAvgEdgeProb ν g =
      ⟨∫ p : X × X, (g (Dist.dist p.1 p.2) : ℝ) ∂(ν.prod ν), (rcmAvgEdgeProb ν g).property⟩ := rfl

/-- Real coercion of `ProbabilityTheory.rcmAvgEdgeProb`. -/
@[simp, grind =]
theorem coe_rcmAvgEdgeProb {{X : Type*}} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (g : ℝ → unitInterval) :
    (rcmAvgEdgeProb ν g : ℝ) = ∫ p : X × X, (g (Dist.dist p.1 p.2) : ℝ) ∂(ν.prod ν) := rfl

private lemma bind_measureReal_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : α → Measure β) [∀ a, IsProbabilityMeasure (κ a)]
    (hκ : Measurable κ) {s : Set β} (hs : MeasurableSet s) :
    (μ.bind κ).real s = ∫ a, (κ a).real s ∂μ := by
  have hmeas : Measurable (fun a ↦ κ a s) := (Measure.measurable_coe hs).comp hκ
  rw [measureReal_def, Measure.bind_apply hs hκ.aemeasurable,
    ← integral_toReal hmeas.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Disintegration formula for singleton graph probabilities under `rcmLaw V ν g`. -/
theorem rcmLaw_real_singleton (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (ν : Measure X) {g : ℝ → unitInterval} (hg : Measurable g) (G : SimpleGraph V) :
    (rcmLaw V ν g).real {G} =
      ∫ x, (rcmCondLaw V g x).real {G} ∂(uniformSampleMeasure V ν) := by
  rw [rcmLaw_def]
  exact bind_measureReal_apply (uniformSampleMeasure V ν) (rcmCondLaw V g)
    (measurable_rcmCondLaw V hg) (SimpleGraph.measurableSet_singleton G)

/-- Marginal edge probability under `rcmLaw V ν g` for distinct vertices `u ≠ v`:
`(rcmLaw V ν g).real {G | G.Adj u v} = (rcmAvgEdgeProb ν g : ℝ)`. -/
theorem rcmLaw_real_adj (V : Type*) [Fintype V] {{X : Type*}} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} [IsProbabilityMeasure ν] {g : ℝ → unitInterval} (hg : Measurable g)
    {u v : V} (huv : u ≠ v) :
    (rcmLaw V ν g).real {G : SimpleGraph V | G.Adj u v} = (rcmAvgEdgeProb ν g : ℝ) := by
  have hadj_meas : MeasurableSet {G : SimpleGraph V | G.Adj u v} :=
    measurableSet_setOfPred.2 (measurable_iff_adj.1 measurable_id u v)
  rw [rcmLaw_def, bind_measureReal_apply (uniformSampleMeasure V ν) (rcmCondLaw V g)
    (measurable_rcmCondLaw V hg) hadj_meas]
  simp_rw [rcmCondLaw_real_adj V g _ huv]
  have hmp : MeasurePreserving (fun x : V → X ↦ (x u, x v))
      (uniformSampleMeasure V ν) (ν.prod ν) := by
    rw [uniformSampleMeasure_def]
    exact TauCeti.measurePreserving_eval_pair (fun _ : V ↦ ν) huv
  have hmeas_pair : Measurable (fun p : X × X ↦ (g (Dist.dist p.1 p.2) : ℝ)) :=
    continuous_subtypeVal.measurable.comp (hg.comp measurable_dist)
  rw [coe_rcmAvgEdgeProb, ← hmp.map_eq,
    integral_map (f := fun p : X × X ↦ (g (Dist.dist p.1 p.2) : ℝ))
      hmp.measurable.aemeasurable (hmp.map_eq ▸ hmeas_pair.aestronglyMeasurable)]

end SpatialRCM

end ProbabilityTheory
