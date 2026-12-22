/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Compact Wasserstein Spaces, Polish $W_1$, Empirical Simplices, and Birkhoff $W_1$ Matching

This module develops the topological, Polish, and empirical-approximation infrastructure for
finite-moment Wasserstein spaces `TauCeti.WassersteinSpace p X`, with special emphasis on $p = 1$,
compact ground spaces, the $N$-point empirical probability simplex $\mathcal{P}_N(X)$, and exact
$W_1$ Birkhoff–von Neumann empirical matching. All public declarations live in
`namespace PaperLib.MeasureTheory` and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.wassersteinSpaceHomeomorphProbabilityMeasure`: homeomorphism between
  `TauCeti.WassersteinSpace p X` and `ProbabilityMeasure X` for `1 ≤ p < ∞` over a compact metric
  Borel space `X`.
- `PaperLib.MeasureTheory.empiricalSimplex`: the $N$-point empirical probability simplex
  $\mathcal{P}_N(X)$ inside `TauCeti.WassersteinSpace p X`, defined as the range of
  `MeasureTheory.empiricalMeasureToWassersteinSpace p`.
- `PaperLib.MeasureTheory.optimalW1EmpiricalPerm`: canonical measurable selector of a permutation
  $\sigma \in S_N$ minimizing the average $W_1$ mismatch cost.

## Main results

- `PaperLib.MeasureTheory.hasFiniteMoment_of_compactSpace`,
  `PaperLib.MeasureTheory.wassersteinSpaceHomeomorphProbabilityMeasure_apply`,
  `PaperLib.MeasureTheory.coe_wassersteinSpaceHomeomorphProbabilityMeasure_symm`,
  `PaperLib.MeasureTheory.compactSpace_wassersteinSpace`,
  `PaperLib.MeasureTheory.polishSpace_wassersteinSpace`,
  `PaperLib.MeasureTheory.borelSpace_wassersteinSpace`,
  `PaperLib.MeasureTheory.polishSpace_wassersteinSpace_one`,
  `PaperLib.MeasureTheory.borelSpace_wassersteinSpace_one`: compactness, Polishness, and standard
  Borel structure of `TauCeti.WassersteinSpace p X`.
- `PaperLib.MeasureTheory.lipschitzWith_one_empiricalMeasureToWassersteinSpace`,
  `PaperLib.MeasureTheory.continuous_empiricalMeasureToWassersteinSpace_of_one_le`,
  `PaperLib.MeasureTheory.empiricalSimplex_def`, `PaperLib.MeasureTheory.mem_empiricalSimplex_iff`,
  `PaperLib.MeasureTheory.empiricalMeasureToWassersteinSpace_mem_empiricalSimplex`,
  `PaperLib.MeasureTheory.isClosed_empiricalSimplex`,
  `PaperLib.MeasureTheory.polishSpace_empiricalSimplex`,
  `PaperLib.MeasureTheory.polishSpace_empiricalSimplex_one`,
  `PaperLib.MeasureTheory.standardBorelSpace_empiricalSimplex`,
  `PaperLib.MeasureTheory.standardBorelSpace_empiricalSimplex_one`,
  `PaperLib.MeasureTheory.completeSpace_empiricalSimplex`,
  `PaperLib.MeasureTheory.completeSpace_empiricalSimplex_one`,
  `PaperLib.MeasureTheory.compactSpace_empiricalSimplex`,
  `PaperLib.MeasureTheory.exists_tendsto_empiricalSimplex`,
  `PaperLib.MeasureTheory.exists_tendsto_empiricalSimplex_one`: Lipschitz continuity, closedness,
  Polish/compact inheritance, and density of the $N$-point empirical simplex.
- `PaperLib.MeasureTheory.wassersteinEDist_one_empiricalMeasureOfFintype`,
  `PaperLib.MeasureTheory.dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm`,
  `PaperLib.MeasureTheory.optimalW1EmpiricalPerm_cost_eq`,
  `PaperLib.MeasureTheory.optimalW1EmpiricalPerm_dist_eq`,
  `PaperLib.MeasureTheory.measurable_optimalW1EmpiricalPerm`: exact Birkhoff–von Neumann $W_1$
  empirical matching and measurable selector.
- `PaperLib.MeasureTheory.exists_empiricalSimplex_prod_snd_tendsto`: empirical product coupling
  lift on compact spaces with exact second marginals.
- `PaperLib.MeasureTheory.not_mem_empiricalSimplex_two_one_third_two_thirds`: denominator
  sharpness witness on `ℝ`.

## References

- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin (2009), `doi:10.1007/978-3-540-71050-9`,
  ISBN `978-3-540-71049-3`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland (2021), `doi:10.1007/978-3-030-61871-1`,
  ISBN `978-3-030-61871-1`.
- G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in Machine
  Learning **11** (2019), no. 5–6, 355–607, `doi:10.1561/9781680835519`,
  ISBN `978-1-68083-550-2`.
* Erhan Bayraktar, Ali D. Kara, *Infinite Horizon Average Cost Optimality Criteria for
  Mean-Field Control*, arXiv:2309.11744 (2023) (source licensed under CC BY 4.0).

## Tags

Wasserstein space, empirical measure, Polish space, Birkhoff-von Neumann, optimal transport
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace
open _root_.MeasureTheory _root_.ProbabilityTheory _root_.BoundedContinuousFunction
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PaperLib.MeasureTheory

/-! ### 1. Compact Wasserstein Spaces and Polish $W_p$ -/

section CompactAndPolish

private theorem t2Space_wassersteinSpace {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    T2Space (TauCeti.WassersteinSpace p X) :=
  T2Space.of_injective_continuous TauCeti.WassersteinSpace.toProbabilityMeasure_injective
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

/-- Every Borel probability measure on a compact metric space has finite `p`-moment for any
`p ≠ ∞`. -/
theorem hasFiniteMoment_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} (_ : p ≠ ∞)
    (μ : ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (μ : Measure X) :=
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  TauCeti.hasFiniteMoment_of_boundedSpace (μ : Measure X)

/-- On a compact metric Borel space with `1 ≤ p < ∞`, the canonical inclusion of
`TauCeti.WassersteinSpace p X` into `ProbabilityMeasure X` is a homeomorphism. -/
@[expose] def wassersteinSpaceHomeomorphProbabilityMeasure {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    TauCeti.WassersteinSpace p X ≃ₜ ProbabilityMeasure X where
  toFun := TauCeti.WassersteinSpace.toProbabilityMeasure
  invFun μ := TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace hp μ)
  left_inv μ := TauCeti.WassersteinSpace.ext (TauCeti.WassersteinSpace.coe_mk _ _)
  right_inv _ := TauCeti.WassersteinSpace.coe_mk _ _
  continuous_toFun := by
    have : PolishSpace X := inferInstance
    have : StandardBorelSpace X := standardBorel_of_polish
    exact TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  continuous_invFun := by
    have : PolishSpace X := inferInstance
    have : StandardBorelSpace X := standardBorel_of_polish
    rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
    · have : IsEmpty (ProbabilityMeasure X) :=
        ⟨fun μ ↦ (nonempty_of_isProbabilityMeasure (μ : Measure X)).elim isEmptyElim⟩
      exact continuous_of_discreteTopology
    · refine continuous_iff_continuousAt.2 fun μ ↦ ?_
      change Tendsto
        (fun ν : ProbabilityMeasure X ↦
          TauCeti.WassersteinSpace.mk ν (hasFiniteMoment_of_compactSpace hp ν))
        (𝓝 μ)
        (𝓝 (TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace hp μ)))
      rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp x₀]
      refine ⟨?_, ?_⟩
      · simp_rw [TauCeti.WassersteinSpace.coe_mk]
        exact tendsto_id
      · let f_cont : C(X, ℝ) :=
          ⟨fun y ↦ dist x₀ y ^ p.toReal,
            (continuous_const.dist continuous_id).rpow_const fun _ ↦ Or.inr ENNReal.toReal_nonneg⟩
        let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f_cont
        have hf_nonneg : ∀ y, 0 ≤ f y := fun y ↦ Real.rpow_nonneg dist_nonneg _
        have hlint_eq : ∀ ν : ProbabilityMeasure X,
            ∫⁻ y, edist x₀ y ^ p.toReal ∂(ν : Measure X) =
              ENNReal.ofReal (∫ y, f y ∂(ν : Measure X)) := fun ν ↦ by
          rw [ofReal_integral_eq_lintegral_ofReal
            (f.integrable (ν : Measure X)) (ae_of_all _ hf_nonneg)]
          refine lintegral_congr fun y ↦ ?_
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
          rfl
        simp_rw [TauCeti.WassersteinSpace.coe_mk, hlint_eq]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          ((ProbabilityMeasure.continuous_integral f).tendsto μ)

/-- Evaluation of `PaperLib.MeasureTheory.wassersteinSpaceHomeomorphProbabilityMeasure`. -/
@[simp, grind =]
theorem wassersteinSpaceHomeomorphProbabilityMeasure_apply {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (μ : TauCeti.WassersteinSpace p X) :
    wassersteinSpaceHomeomorphProbabilityMeasure hp μ =
      TauCeti.WassersteinSpace.toProbabilityMeasure μ :=
  rfl

/-- Underlying probability measure of the inverse of
`PaperLib.MeasureTheory.wassersteinSpaceHomeomorphProbabilityMeasure`. -/
@[simp, grind =]
theorem coe_wassersteinSpaceHomeomorphProbabilityMeasure_symm {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (μ : ProbabilityMeasure X) :
    ((wassersteinSpaceHomeomorphProbabilityMeasure hp).symm μ : ProbabilityMeasure X) = μ :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- For `1 ≤ p < ∞` over a compact metric Borel space `X`, `TauCeti.WassersteinSpace p X` is
compact. -/
theorem compactSpace_wassersteinSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    CompactSpace (TauCeti.WassersteinSpace p X) :=
  (wassersteinSpaceHomeomorphProbabilityMeasure hp).symm.compactSpace

private def momentProdMap {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (x₀ : X) :
    TauCeti.WassersteinSpace p X → ProbabilityMeasure X × ℝ := fun μ ↦
  ((μ : ProbabilityMeasure X),
    ∫ y, dist y x₀ ^ p.toReal ∂((μ : ProbabilityMeasure X) : Measure X))

private theorem isEmbedding_momentProdMap {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x₀ : X) :
    Topology.IsEmbedding (momentProdMap (X := X) p x₀) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have hcont : Continuous (momentProdMap (X := X) p x₀) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.prodMk
      (TauCeti.WassersteinSpace.continuous_integral_dist_rpow x₀)
  refine ⟨isInducing_iff_nhds.2 fun μ ↦ le_antisymm hcont.continuousAt.tendsto.le_comap ?_,
    fun _ _ h ↦ TauCeti.WassersteinSpace.toProbabilityMeasure_injective (congrArg Prod.fst h)⟩
  change Tendsto id (Filter.comap (momentProdMap p x₀) (𝓝 (momentProdMap p x₀ μ))) (𝓝 μ)
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp x₀]
  have hcomap : Tendsto (momentProdMap p x₀)
      (Filter.comap (momentProdMap p x₀) (𝓝 (momentProdMap p x₀ μ))) (𝓝 (momentProdMap p x₀ μ)) :=
    tendsto_comap
  refine ⟨(continuous_fst.tendsto _).comp hcomap, ?_⟩
  have hlint : ∀ ν : TauCeti.WassersteinSpace p X,
      ∫⁻ y, edist x₀ y ^ p.toReal ∂((ν : ProbabilityMeasure X) : Measure X) =
        ENNReal.ofReal (momentProdMap p x₀ ν).2 := fun ν ↦ by
    dsimp only [momentProdMap]
    rw [ofReal_integral_eq_lintegral_ofReal (TauCeti.WassersteinSpace.integrable_dist_rpow ν x₀)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
    refine lintegral_congr fun y ↦ ?_
    rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
  simp_rw [hlint]
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_snd.tendsto _).comp hcomap)

private def truncMomentBCF {X : Type*} [PseudoMetricSpace X] (p : ℝ≥0∞) (x₀ : X)
    (n : ℕ) : X →ᵇ ℝ :=
  ⟨⟨fun y ↦ min (dist y x₀ ^ p.toReal) (n : ℝ),
      ((continuous_id.dist continuous_const).rpow_const
        fun _ ↦ Or.inr ENNReal.toReal_nonneg).min continuous_const⟩,
    (n : ℝ), fun y z ↦ by
      rw [Real.dist_eq]
      have hy0 : 0 ≤ min (dist y x₀ ^ p.toReal) (n : ℝ) :=
        le_min (Real.rpow_nonneg dist_nonneg _) (Nat.cast_nonneg n)
      have hz0 : 0 ≤ min (dist z x₀ ^ p.toReal) (n : ℝ) :=
        le_min (Real.rpow_nonneg dist_nonneg _) (Nat.cast_nonneg n)
      exact abs_sub_le_iff.2 ⟨by linarith [min_le_right (dist y x₀ ^ p.toReal) (n : ℝ)],
        by linarith [min_le_right (dist z x₀ ^ p.toReal) (n : ℝ)]⟩⟩

private theorem lintegral_edist_rpow_eq_iSup_truncMoment {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : ℝ≥0∞) (x₀ : X) (ν : ProbabilityMeasure X) :
    ∫⁻ y, edist x₀ y ^ p.toReal ∂(ν : Measure X) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ y, truncMomentBCF p x₀ n y ∂(ν : Measure X)) := by
  have hm : ∀ n : ℕ, Measurable fun y ↦ ENNReal.ofReal (truncMomentBCF p x₀ n y) := fun n ↦
    (truncMomentBCF p x₀ n).continuous.measurable.ennreal_ofReal
  have hmono : Monotone fun n (y : X) ↦ ENNReal.ofReal (truncMomentBCF p x₀ n y) :=
    fun a b hab y ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hab))
  have hgn : ∀ n, ENNReal.ofReal (∫ y, truncMomentBCF p x₀ n y ∂(ν : Measure X)) =
      ∫⁻ y, ENNReal.ofReal (truncMomentBCF p x₀ n y) ∂(ν : Measure X) := fun n ↦
    ofReal_integral_eq_lintegral_ofReal ((truncMomentBCF p x₀ n).integrable (ν : Measure X))
      (ae_of_all _ fun y ↦ le_min (Real.rpow_nonneg dist_nonneg _) (Nat.cast_nonneg n))
  simp_rw [hgn]
  rw [← lintegral_iSup hm hmono]
  refine lintegral_congr fun y ↦ ?_
  rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
  refine (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)).antisymm' ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (dist y x₀ ^ p.toReal)
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))

private theorem isGdelta_range_momentProdMap {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (x₀ : X) :
    IsGδ (Set.range (momentProdMap (X := X) p x₀)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  let g : ℕ → ProbabilityMeasure X → ℝ := fun n ν ↦ ∫ y, truncMomentBCF p x₀ n y ∂(ν : Measure X)
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    ProbabilityMeasure.continuous_integral (truncMomentBCF p x₀ n)
  have hg_nonneg : ∀ n ν, 0 ≤ g n ν := fun n ν ↦
    integral_nonneg fun y ↦ le_min (Real.rpow_nonneg dist_nonneg _) (Nat.cast_nonneg n)
  have hrange : Set.range (momentProdMap (X := X) p x₀) =
      {z : ProbabilityMeasure X × ℝ | 0 ≤ z.2} ∩
        (⋂ n : ℕ, {z : ProbabilityMeasure X × ℝ | g n z.1 ≤ z.2}) ∩
        (⋂ k : ℕ, ⋃ n : ℕ, {z : ProbabilityMeasure X × ℝ |
          z.2 - ((k : ℝ) + 1)⁻¹ < g n z.1}) := by
    ext ⟨ν, m⟩
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨μ, hμ⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hμ
      have hm0 : 0 ≤ (momentProdMap p x₀ μ).2 :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg _
      have hint_le : ∀ n, g n (μ : ProbabilityMeasure X) ≤ (momentProdMap p x₀ μ).2 := fun n ↦
        integral_mono ((truncMomentBCF p x₀ n).integrable _)
          (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀) (fun y ↦ min_le_left _ _)
      have hsup_eq : ENNReal.ofReal (momentProdMap p x₀ μ).2 =
          ⨆ n : ℕ, ENNReal.ofReal (g n μ) := by
        dsimp only [momentProdMap]
        rw [← lintegral_edist_rpow_eq_iSup_truncMoment p x₀ (μ : ProbabilityMeasure X),
          ofReal_integral_eq_lintegral_ofReal
            (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀)
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)]
        refine lintegral_congr fun y ↦ ?_
        rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
      refine ⟨⟨hm0, hint_le⟩, fun k ↦ ?_⟩
      by_cases hneg : (momentProdMap p x₀ μ).2 - ((k : ℝ) + 1)⁻¹ < 0
      · exact ⟨0, hneg.trans_le (hg_nonneg 0 _)⟩
      · have hpos : 0 ≤ (momentProdMap p x₀ μ).2 - ((k : ℝ) + 1)⁻¹ := not_lt.1 hneg
        have hkpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        have hlt : ENNReal.ofReal ((momentProdMap p x₀ μ).2 - ((k : ℝ) + 1)⁻¹) <
            ⨆ n : ℕ, ENNReal.ofReal (g n μ) := by
          rw [← hsup_eq, ENNReal.ofReal_lt_ofReal_iff (hpos.trans_lt (sub_lt_self _ hkpos))]
          exact sub_lt_self _ hkpos
        obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
        exact ⟨n, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos).1 hn⟩
    · rintro ⟨⟨hm0, hle⟩, hgt⟩
      have hI_le : ∫⁻ y, edist x₀ y ^ p.toReal ∂(ν : Measure X) ≤ ENNReal.ofReal m := by
        rw [lintegral_edist_rpow_eq_iSup_truncMoment]
        exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hle n)
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
      have hmom : TauCeti.HasFiniteMoment p (ν : Measure X) :=
        (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀
          (ν : Measure X)).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le)
      have hI_ge : ENNReal.ofReal m ≤ ∫⁻ y, edist x₀ y ^ p.toReal ∂(ν : Measure X) := by
        have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (m - ((k : ℝ) + 1)⁻¹)) atTop
            (𝓝 (ENNReal.ofReal m)) :=
          (ENNReal.continuous_ofReal.tendsto m).comp <| by
            simpa only [one_div, sub_zero] using
              (tendsto_const_nhds (x := m)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
        obtain ⟨n, hn⟩ := hgt k
        rw [lintegral_edist_rpow_eq_iSup_truncMoment]
        exact (ENNReal.ofReal_le_ofReal hn.le).trans (le_iSup (fun i ↦ ENNReal.ofReal (g i ν)) n)
      let μ : TauCeti.WassersteinSpace p X := TauCeti.WassersteinSpace.mk ν hmom
      refine ⟨μ, Prod.ext (TauCeti.WassersteinSpace.coe_mk ν hmom) ?_⟩
      have hint_ν : AEStronglyMeasurable (fun y : X ↦ dist y x₀ ^ p.toReal) (ν : Measure X) := by
        simpa only [μ, TauCeti.WassersteinSpace.coe_mk] using
          (TauCeti.WassersteinSpace.integrable_dist_rpow μ x₀).aestronglyMeasurable
      have hreal : (momentProdMap p x₀ μ).2 =
          (∫⁻ y, edist x₀ y ^ p.toReal ∂(ν : Measure X)).toReal := by
        dsimp only [momentProdMap]
        rw [TauCeti.WassersteinSpace.coe_mk,
          integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _) hint_ν]
        congr 1
        refine lintegral_congr fun y ↦ ?_
        rw [edist_dist, dist_comm, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
      rw [hreal, le_antisymm hI_le hI_ge, ENNReal.toReal_ofReal hm0]
  rw [hrange]
  exact ((isClosed_le continuous_const continuous_snd).isGδ.inter
    (IsGδ.iInter fun n ↦
      (isClosed_le ((hg_cont n).comp continuous_fst) continuous_snd).isGδ)).inter
    (IsGδ.iInter fun k ↦ (isOpen_iUnion fun n ↦
      isOpen_lt (continuous_snd.sub continuous_const)
        ((hg_cont n).comp continuous_fst)).isGδ)

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X` (not necessarily complete in the given
metric), `TauCeti.WassersteinSpace p X` is a Polish space. -/
theorem polishSpace_wassersteinSpace {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    PolishSpace (TauCeti.WassersteinSpace p X) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have : IsEmpty (TauCeti.WassersteinSpace p X) := TauCeti.WassersteinSpace.isEmpty_of_isEmpty
    have : IsEmpty (ProbabilityMeasure X) :=
      ⟨fun μ ↦ (nonempty_of_isProbabilityMeasure (μ : Measure X)).elim isEmptyElim⟩
    let e : TauCeti.WassersteinSpace p X ≃ₜ ProbabilityMeasure X :=
      ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    exact e.isClosedEmbedding.polishSpace
  · have : PolishSpace (Set.range (momentProdMap (X := X) p x₀)) :=
      (isGdelta_range_momentProdMap hp x₀).polishSpace
    exact (isEmbedding_momentProdMap hp x₀).toHomeomorph.isClosedEmbedding.polishSpace

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X`, `TauCeti.WassersteinSpace p X` is a
Borel space (its Giry subtype measurable structure coincides with the Wasserstein Borel
`σ`-algebra). -/
theorem borelSpace_wassersteinSpace {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    BorelSpace (TauCeti.WassersteinSpace p X) :=
  TauCeti.WassersteinSpace.borelSpace hp

/-- Over a Polish metric Borel space `X`, `TauCeti.WassersteinSpace 1 X` is a Polish space. -/
theorem polishSpace_wassersteinSpace_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (TauCeti.WassersteinSpace 1 X) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  polishSpace_wassersteinSpace ENNReal.one_ne_top

/-- Over a Polish metric Borel space `X`, `TauCeti.WassersteinSpace 1 X` is a Borel space. -/
theorem borelSpace_wassersteinSpace_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    BorelSpace (TauCeti.WassersteinSpace 1 X) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  borelSpace_wassersteinSpace ENNReal.one_ne_top

end CompactAndPolish

/-! ### 2. The $N$-Point Empirical Probability Simplex $\mathcal{P}_N(X)$ -/

section EmpiricalSimplex

private theorem isTightMeasureSet_of_tendsto_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {v : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hv : Tendsto v atTop (𝓝 μ)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure X) : Measure X) | ν ∈ range v} := by
  let _ : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  have : CompleteSpace X := TopologicalSpace.complete_completelyMetrizableMetric X
  refine _root_.MeasureTheory.isTightMeasureSet_of_isCompact_closure ?_
  have hcomp : IsCompact (insert μ (range v)) := hv.isCompact_insert_range
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hcomp.isClosed)

private theorem empiricalMeasureToWassersteinSpace_tendsto_of_tendsto {X : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {N : ℕ} [NeZero N]
    {x : ℕ → Fin N → X} {x₀ : Fin N → X} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ empiricalMeasureToWassersteinSpace p (x k)) atTop
      (𝓝 (empiricalMeasureToWassersteinSpace p x₀)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  let y₀ : X := x₀ ⟨0, NeZero.pos N⟩
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp y₀]
  refine ⟨?_, ?_⟩
  · simp_rw [coe_empiricalMeasureToWassersteinSpace]
    exact (TauCeti.Probability.continuous_empiricalMeasureOfFintype.tendsto x₀).comp hx
  · have hg : Measurable (fun y : X ↦ edist y₀ y ^ p.toReal) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (continuous_const.edist continuous_id).measurable
    have hval : ∀ z : Fin N → X,
        ∫⁻ y, edist y₀ y ^ p.toReal
            ∂((empiricalMeasureToWassersteinSpace p z : ProbabilityMeasure X) : Measure X) =
          ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist y₀ (z i) ^ p.toReal := fun z ↦ by
      rw [coe_empiricalMeasureToWassersteinSpace]
      simpa only [Fintype.card_fin] using
        TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := z) hg
    simp_rw [hval]
    have hinv_ne : ((N : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne N))
    have hcont : Continuous (fun z : Fin N → X ↦
        ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist y₀ (z i) ^ p.toReal) :=
      (ENNReal.continuous_const_mul hinv_ne).comp (continuous_finsetSum Finset.univ fun i _ ↦
        ENNReal.continuous_rpow_const.comp
          ((continuous_const.edist continuous_id).comp (continuous_apply i)))
    exact (hcont.tendsto x₀).comp hx

/-- `empiricalMeasureToWassersteinSpace p` is `1`-Lipschitz from `Fin N → X` (equipped with the
product sup distance) into `TauCeti.WassersteinSpace p X` for `1 ≤ p`. -/
theorem lipschitzWith_one_empiricalMeasureToWassersteinSpace {N : ℕ} [NeZero N] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LipschitzWith 1 (empiricalMeasureToWassersteinSpace (N := N) (X := X) p) := by
  intro x y
  rw [ENNReal.coe_one, one_mul, TauCeti.WassersteinSpace.edist_def,
    coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace]
  let U : Measure (Fin N) := uniformOn Set.univ
  let π : Measure (X × X) := U.map fun i ↦ (x i, y i)
  have hπ : TauCeti.IsCoupling π
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd (measurable_of_countable _),
          TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]; rfl⟩
  have hπprob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine (TauCeti.wassersteinEDist_le hπ p).trans ?_
  have hbound : ∀ᵐ z ∂π, ‖edist z.1 z.2‖ₑ ≤ ‖(fun _ : X × X ↦ edist x y) z‖ₑ := by
    rw [ae_iff]
    have hpre : ((fun i : Fin N ↦ (x i, y i)) ⁻¹'
        {z : X × X | ¬ ‖edist z.1 z.2‖ₑ ≤ ‖edist x y‖ₑ}) = ∅ := by
      ext i
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
        eNorm_eq_self]
      exact edist_le_pi_edist x y i
    have hmeas_set : MeasurableSet {z : X × X | ¬ ‖edist z.1 z.2‖ₑ ≤ ‖edist x y‖ₑ} :=
      (measurableSet_le measurable_edist.eNorm measurable_const).compl
    dsimp only [π]
    rw [Measure.map_apply (measurable_of_countable _) hmeas_set, hpre, measure_empty]
  refine (eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable hbound).trans ?_
  rw [eLpNorm_const (edist x y) (zero_lt_one.trans_le Fact.out).ne'
    (IsProbabilityMeasure.ne_zero π)]
  simp

/-- `empiricalMeasureToWassersteinSpace p` is continuous from `Fin N → X` to
`TauCeti.WassersteinSpace p X` for every `1 ≤ p`. -/
@[fun_prop]
theorem continuous_empiricalMeasureToWassersteinSpace_of_one_le {N : ℕ} [NeZero N] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (empiricalMeasureToWassersteinSpace (N := N) (X := X) p) :=
  (lipschitzWith_one_empiricalMeasureToWassersteinSpace p).continuous

/-- The **$N$-point empirical probability simplex** $\mathcal{P}_N(X)$ inside
`TauCeti.WassersteinSpace p X`, defined as the range of `empiricalMeasureToWassersteinSpace p`. -/
@[expose] def empiricalSimplex (N : ℕ) [NeZero N] (p : ℝ≥0∞) (X : Type*) [MeasurableSpace X]
    [PseudoMetricSpace X] [OpensMeasurableSpace X] : Set (TauCeti.WassersteinSpace p X) :=
  Set.range (empiricalMeasureToWassersteinSpace (N := N) p)

/-- Definitional equation for `PaperLib.MeasureTheory.empiricalSimplex`. -/
theorem empiricalSimplex_def (N : ℕ) [NeZero N] (p : ℝ≥0∞) (X : Type*) [MeasurableSpace X]
    [PseudoMetricSpace X] [OpensMeasurableSpace X] :
    empiricalSimplex N p X = Set.range (empiricalMeasureToWassersteinSpace (N := N) p) :=
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.empiricalSimplex`. -/
@[grind =]
theorem mem_empiricalSimplex_iff {N : ℕ} [NeZero N] {p : ℝ≥0∞} {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [OpensMeasurableSpace X] {μ : TauCeti.WassersteinSpace p X} :
    μ ∈ empiricalSimplex N p X ↔ ∃ x : Fin N → X, empiricalMeasureToWassersteinSpace p x = μ :=
  Iff.rfl

/-- Every empirical measure of an `N`-tuple belongs to
`PaperLib.MeasureTheory.empiricalSimplex N p X`. -/
theorem empiricalMeasureToWassersteinSpace_mem_empiricalSimplex {N : ℕ} [NeZero N] (p : ℝ≥0∞)
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (x : Fin N → X) :
    empiricalMeasureToWassersteinSpace p x ∈ empiricalSimplex N p X :=
  ⟨x, rfl⟩

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X`, the $N$-point empirical simplex
`PaperLib.MeasureTheory.empiricalSimplex N p X` is closed in `TauCeti.WassersteinSpace p X`. -/
theorem isClosed_empiricalSimplex {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) [NeZero N] :
    IsClosed (empiricalSimplex N p X) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : T2Space (TauCeti.WassersteinSpace p X) := t2Space_wassersteinSpace
  refine IsSeqClosed.isClosed fun u μ hu_mem hu_lim ↦ ?_
  choose x hx using fun k ↦ mem_empiricalSimplex_iff.1 (hu_mem k)
  have hv_lim : Tendsto (fun k ↦ (u k : ProbabilityMeasure X)) atTop
      (𝓝 (μ : ProbabilityMeasure X)) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hu_lim
  have htight := isTightMeasureSet_of_tendsto_polish hv_lim
  have hε_pos : (0 : ℝ≥0∞) < (2 * (N : ℝ≥0∞))⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top N))
  obtain ⟨K, hK_comp, hK_mass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight ((2 * (N : ℝ≥0∞))⁻¹) hε_pos
  have hx_mem : ∀ k (i : Fin N), x k i ∈ K := by
    intro k i
    by_contra hi
    have hNpos : (0 : ℝ≥0∞) < N := Nat.cast_pos.2 (NeZero.pos N)
    have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    have hlt : (2 * (N : ℝ≥0∞))⁻¹ < (N : ℝ≥0∞)⁻¹ := by
      refine ENNReal.inv_lt_inv.2 ?_
      rw [two_mul]
      exact ENNReal.lt_add_right hNtop hNpos.ne'
    have hge : (N : ℝ≥0∞)⁻¹ ≤ ((u k : ProbabilityMeasure X) : Measure X) Kᶜ := by
      rw [← hx k, coe_empiricalMeasureToWassersteinSpace,
        TauCeti.Probability.empiricalMeasureOfFintype_apply hK_comp.isClosed.measurableSet.compl,
        Fintype.card_fin]
      refine le_mul_of_one_le_right' ?_
      have hsingle : (1 : ℝ≥0∞) ≤ Kᶜ.indicator (1 : X → ℝ≥0∞) (x k i) := by
        simp [Set.mem_compl_iff, hi]
      exact hsingle.trans (Finset.single_le_sum
        (f := fun j ↦ Kᶜ.indicator (1 : X → ℝ≥0∞) (x k j))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    have hle := hK_mass ((u k : ProbabilityMeasure X) : Measure X) ⟨u k, ⟨k, rfl⟩, rfl⟩
    exact hlt.not_ge (hge.trans hle)
  have hKpi_comp : IsCompact (Set.univ.pi fun _ : Fin N ↦ K) := isCompact_univ_pi fun _ ↦ hK_comp
  obtain ⟨x₀, -, φ, hφ, hx₀_lim⟩ :=
    hKpi_comp.isSeqCompact (x := x) fun k ↦ Set.mem_univ_pi.2 (hx_mem k)
  have hemp_lim := empiricalMeasureToWassersteinSpace_tendsto_of_tendsto hp hx₀_lim
  have hsub_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 μ) := hu_lim.comp hφ.tendsto_atTop
  have hsame : Tendsto (fun k ↦ empiricalMeasureToWassersteinSpace p (x (φ k))) atTop (𝓝 μ) := by
    simpa only [hx] using hsub_lim
  exact ⟨x₀, tendsto_nhds_unique hemp_lim hsame⟩

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X`, `↥(empiricalSimplex N p X)` is a
Polish space. -/
theorem polishSpace_empiricalSimplex {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) [NeZero N] :
    PolishSpace (↥(empiricalSimplex N p X)) := by
  have : PolishSpace (TauCeti.WassersteinSpace p X) := polishSpace_wassersteinSpace hp
  exact (isClosed_empiricalSimplex hp N).polishSpace

/-- Over a Polish metric Borel space `X`, `↥(empiricalSimplex N 1 X)` is a Polish space. -/
theorem polishSpace_empiricalSimplex_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (N : ℕ) [NeZero N] :
    PolishSpace (↥(empiricalSimplex N 1 X)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  polishSpace_empiricalSimplex ENNReal.one_ne_top N

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X`, `↥(empiricalSimplex N p X)` is a
standard Borel space. -/
theorem standardBorelSpace_empiricalSimplex {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) [NeZero N] :
    StandardBorelSpace (↥(empiricalSimplex N p X)) := by
  have : BorelSpace (TauCeti.WassersteinSpace p X) := borelSpace_wassersteinSpace hp
  have : PolishSpace (↥(empiricalSimplex N p X)) := polishSpace_empiricalSimplex hp N
  exact standardBorel_of_polish

/-- Over a Polish metric Borel space `X`, `↥(empiricalSimplex N 1 X)` is a standard Borel
space. -/
theorem standardBorelSpace_empiricalSimplex_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (N : ℕ) [NeZero N] :
    StandardBorelSpace (↥(empiricalSimplex N 1 X)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  standardBorelSpace_empiricalSimplex ENNReal.one_ne_top N

/-- Over a complete Polish metric Borel space `X` with `1 ≤ p < ∞`, `↥(empiricalSimplex N p X)`
is a complete metric space. -/
theorem completeSpace_empiricalSimplex {X : Type*} [MetricSpace X] [PolishSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) [NeZero N] :
    CompleteSpace (↥(empiricalSimplex N p X)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  exact (isClosed_empiricalSimplex hp N).completeSpace_coe

/-- Over a complete Polish metric Borel space `X`, `↥(empiricalSimplex N 1 X)` is a complete
metric space. -/
theorem completeSpace_empiricalSimplex_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] (N : ℕ) [NeZero N] :
    CompleteSpace (↥(empiricalSimplex N 1 X)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  completeSpace_empiricalSimplex ENNReal.one_ne_top N

/-- Over a compact metric Borel space `X` with `1 ≤ p`, `↥(empiricalSimplex N p X)` is
compact. -/
theorem compactSpace_empiricalSimplex {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (N : ℕ) [NeZero N] :
    CompactSpace (↥(empiricalSimplex N p X)) := by
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace X := standardBorel_of_polish
  exact isCompact_iff_compactSpace.1
    (isCompact_range (continuous_empiricalMeasureToWassersteinSpace_of_one_le p))

private theorem tendsto_pad_empiricalMeasureToWassersteinSpace {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {M : ℕ} [NeZero M] (a : Fin M → X) :
    ∃ b : ∀ n : ℕ, Fin (n + 1) → X,
      Tendsto (fun n ↦ empiricalMeasureToWassersteinSpace p (b n)) atTop
        (𝓝 (empiricalMeasureToWassersteinSpace p a)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  let x₀ : X := a ⟨0, NeZero.pos M⟩
  let e : ∀ n : ℕ, (Fin ((n + 1) / M) × Fin M) ⊕ Fin ((n + 1) % M) ≃ Fin (n + 1) := fun n ↦
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans <|
      finSumFinEquiv.trans (finCongr (Nat.div_add_mod' (n + 1) M))
  let b : ∀ n : ℕ, Fin (n + 1) → X := fun n i ↦
    ((e n).symm i).elim (fun z ↦ a z.2) (fun _ ↦ x₀)
  refine ⟨b, ?_⟩
  have hsum : ∀ {G : Type} [AddCommMonoid G] (g : X → G) (n : ℕ),
      ∑ i : Fin (n + 1), g (b n i) =
        ((n + 1) / M) • (∑ j : Fin M, g (a j)) + ((n + 1) % M) • g x₀ := by
    intro G _ g n
    rw [← (e n).sum_comp]
    simp only [Fintype.sum_sum_type, b, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, Finset.card_univ]
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (((n + 1) % M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity)
      (fun n ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Nat.mod_lt (n + 1) (NeZero.pos M)).le) (by positivity)) ?_
    have hinv : Tendsto (fun n : ℕ ↦ (M : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((M : ℝ) * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_one_div, mul_zero, Nat.cast_add, Nat.cast_one] using hinv
  have hq_eq : ∀ n : ℕ,
      ((((n + 1) / M * M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        1 - (((n + 1) % M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hdiv : (((n + 1) / M * M : ℕ) : ℝ) + (((n + 1) % M : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_add_mod' (n + 1) M
    field_simp [hpos]
    linarith
  have hq_tendsto : Tendsto (fun n : ℕ ↦ ((((n + 1) / M * M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    simp_rw [hq_eq]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral hp x₀]
  refine ⟨?_, ?_⟩
  · simp_rw [coe_empiricalMeasureToWassersteinSpace]
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hval : ∀ n,
        ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (b n) : Measure X) =
          ((((n + 1) / M * M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype a : Measure X)) +
          ((((n + 1) % M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * f x₀ := fun n ↦ by
      rw [TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable,
        TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable,
        Fintype.card_fin, Fintype.card_fin, hsum (G := ℝ) (fun x ↦ f x) n]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
      field_simp [hM0, hn0]
    simp_rw [hval]
    simpa only [one_mul, zero_mul, add_zero] using
      (hq_tendsto.mul_const _).add (hr_tendsto.mul_const _)
  · simp_rw [coe_empiricalMeasureToWassersteinSpace]
    have hg : Measurable (fun y : X ↦ edist x₀ y ^ p.toReal) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (continuous_const.edist continuous_id).measurable
    have hp_pos : 0 < p.toReal :=
      zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p))
    have hlint : ∀ n,
        ∫⁻ y, edist x₀ y ^ p.toReal
            ∂(TauCeti.Probability.empiricalMeasureOfFintype (b n) : Measure X) =
          ENNReal.ofReal ((((n + 1) / M * M : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            ∫⁻ y, edist x₀ y ^ p.toReal
              ∂(TauCeti.Probability.empiricalMeasureOfFintype a : Measure X) := fun n ↦ by
      rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hg,
        TauCeti.Probability.lintegral_empiricalMeasureOfFintype hg,
        Fintype.card_fin, Fintype.card_fin, hsum (G := ℝ≥0∞) (fun y ↦ edist x₀ y ^ p.toReal) n,
        edist_self, ENNReal.zero_rpow_of_pos hp_pos, smul_zero, add_zero, nsmul_eq_mul,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.succ_pos n)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, div_eq_mul_inv]
      have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      have hMtop : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
      calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              (((n + 1) / M : ℕ) * ∑ j : Fin M, edist x₀ (a j) ^ p.toReal)
          = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
              (((n + 1) / M : ℕ) * (((M : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹) *
                ∑ j : Fin M, edist x₀ (a j) ^ p.toReal)) := by
            rw [ENNReal.mul_inv_cancel hM0 hMtop, one_mul]
        _ = (((n + 1) / M : ℕ) * (M : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) *
              ((M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, edist x₀ (a j) ^ p.toReal) := by ring
    simp_rw [hlint]
    have hI_top :
        ∫⁻ y, edist x₀ y ^ p.toReal
            ∂(TauCeti.Probability.empiricalMeasureOfFintype a : Measure X) ≠ ∞ := by
      rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype hg, Fintype.card_fin]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (NeZero.ne M)))
        (ENNReal.sum_ne_top.2 fun _ _ ↦
          ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (edist_ne_top _ _))
    simpa only [ENNReal.ofReal_one, one_mul, Function.comp_def] using
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto 1).comp hq_tendsto)
        (Or.inr hI_top)

private theorem eventually_exists_empiricalSimplex_dist_lt {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ ν : ↥(empiricalSimplex (n + 1) p X),
      dist (ν : TauCeti.WassersteinSpace p X) μ < ε := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : Nonempty X := nonempty_of_isProbabilityMeasure ((μ : ProbabilityMeasure X) : Measure X)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨S, m, -, hM_pos, hW_le⟩ := TauCeti.exists_natWeights_wassersteinEDist_le hu
    (Fact.out : (1 : ℝ≥0∞) ≤ p) hp μ.hasFiniteMoment (δ := ε / 6) (by positivity)
  let M : ℕ := ∑ x ∈ S, m x
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hcard : Fintype.card (Σ x : S, Fin (m x)) = M := by
    simp [M, Fintype.card_sigma, Finset.sum_attach]
  let e : (Σ x : S, Fin (m x)) ≃ Fin M := Fintype.equivFinOfCardEq hcard
  let a : Fin M → X := fun j ↦ (e.symm j).1.val
  have ha_eq :
      (TauCeti.Probability.empiricalMeasureOfFintype a : Measure X) =
        (∑ x ∈ S, (m x : ℝ≥0∞))⁻¹ • ∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
      ← Finset.smul_sum, ← Nat.cast_sum]
    congr 1
    rw [← e.sum_comp (fun j ↦ Measure.dirac (a j))]
    simp only [a, Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    exact Finset.sum_coe_sort S fun x ↦ m x • Measure.dirac x
  have hdist_a : dist (empiricalMeasureToWassersteinSpace p a) μ ≤ ε / 2 := by
    rw [dist_comm, TauCeti.WassersteinSpace.dist_def, coe_empiricalMeasureToWassersteinSpace, ha_eq]
    have hle : TauCeti.wassersteinEDist p ((μ : ProbabilityMeasure X) : Measure X)
        ((∑ x ∈ S, (m x : ℝ≥0∞))⁻¹ • ∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x) ≤
        ENNReal.ofReal (ε / 2) := by
      simpa [show 3 * (ε / 6) = ε / 2 by ring] using hW_le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨b, hb⟩ := tendsto_pad_empiricalMeasureToWassersteinSpace hp a
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ⟨⟨empiricalMeasureToWassersteinSpace p (b n),
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex p _⟩, ?_⟩⟩
  calc dist (empiricalMeasureToWassersteinSpace p (b n)) μ
      ≤ dist (empiricalMeasureToWassersteinSpace p (b n))
          (empiricalMeasureToWassersteinSpace p a) +
        dist (empiricalMeasureToWassersteinSpace p a) μ := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hN n hn) hdist_a
    _ = ε := add_halves ε

/-- For `1 ≤ p < ∞` over a Polish metric Borel space `X`, every `μ : TauCeti.WassersteinSpace p X`
is the $W_p$-limit of a sequence of $(n + 1)$-point empirical measures
`μs n : ↥(empiricalSimplex (n + 1) p X)`. -/
theorem exists_tendsto_empiricalSimplex {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) :
    ∃ μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) p X),
      Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace p X)) atTop (𝓝 μ) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure ((μ : ProbabilityMeasure X) : Measure X)
  let x₀ : X := Classical.arbitrary X
  choose N₀ hN₀ using fun k : ℕ ↦
    eventually_exists_empiricalSimplex_dist_lt hp μ (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_step : ∀ k, N k < N (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_step
  have hN_ge : ∀ k, N₀ k ≤ N k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hN_exists : ∀ k n, N k ≤ n →
      ∃ ν : ↥(empiricalSimplex (n + 1) p X),
        dist (ν : TauCeti.WassersteinSpace p X) μ < ((k : ℝ) + 1)⁻¹ :=
    fun k n hn ↦ hN₀ k n ((hN_ge k).trans hn)
  let idx : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
  have hidx_zero_or : ∀ n, idx n = 0 ∨ N (idx n) ≤ n := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      change (if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) = 0 ∨
        N (if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) ≤ n + 1
      split_ifs with h
      · exact Or.inr h
      · exact ih.imp id fun hle ↦ hle.trans (Nat.le_succ n)
  have hidx_le : ∀ n, N 0 ≤ n → N (idx n) ≤ n := fun n h0 ↦
    (hidx_zero_or n).elim (fun hz ↦ hz ▸ h0) id
  have hidx_lt : ∀ n, n < N (idx n + 1) := by
    intro n
    induction n with
    | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hN_step 0)
    | succ n ih =>
      change n + 1 < N ((if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) + 1)
      split_ifs with h
      · exact Nat.lt_of_le_of_lt ih (hN_step (idx n + 1))
      · exact Nat.lt_of_not_ge h
  let μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) p X) := fun (n : ℕ) ↦
    @dite _ (N 0 ≤ n) (Nat.decLe (N 0) n)
      (fun h0 ↦ Classical.choose (hN_exists (idx n) n (hidx_le n h0)))
      (fun _ ↦ ⟨empiricalMeasureToWassersteinSpace p (fun _ ↦ x₀),
        empiricalMeasureToWassersteinSpace_mem_empiricalSimplex p _⟩)
  refine ⟨μs, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  refine ⟨N k, fun n hn ↦ ?_⟩
  have h0 : N 0 ≤ n := (hN_mono.monotone (Nat.zero_le k)).trans hn
  have hk_le : k ≤ idx n := by
    by_contra hlt
    have hle : N (idx n + 1) ≤ n :=
      (hN_mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))).trans hn
    exact (Nat.not_le_of_gt (hidx_lt n)) hle
  have hμn : dist ((μs n : ↥(empiricalSimplex (n + 1) p X)) : TauCeti.WassersteinSpace p X) μ <
      ((Nat.cast (idx n) : ℝ) + 1)⁻¹ := by
    simp only [μs, h0, ↓reduceDIte]
    exact Classical.choose_spec (hN_exists (idx n) n (hidx_le n h0))
  have hinv_le : ((Nat.cast (idx n) : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
    gcongr
  exact (hμn.trans_le hinv_le).trans (by simpa only [one_div] using hkε)

/-- Over a Polish metric Borel space `X`, every `μ : TauCeti.WassersteinSpace 1 X` is the
$W_1$-limit of a sequence of $(n + 1)$-point empirical measures
`μs n : ↥(empiricalSimplex (n + 1) 1 X)`. -/
theorem exists_tendsto_empiricalSimplex_one {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : TauCeti.WassersteinSpace 1 X) :
    ∃ μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X),
      Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  exists_tendsto_empiricalSimplex ENNReal.one_ne_top μ

end EmpiricalSimplex

/-! ### 3. Exact $W_1$ Birkhoff–von Neumann Empirical Matching -/

section BirkhoffW1

/-- **Finite Birkhoff–von Neumann $W_1$ empirical coupling formula**: for `N ≥ 1` and
`x, y : Fin N → X`, the `1`-Wasserstein extended distance between the empirical measures of `x` and
`y` equals the minimum over permutations `σ : Equiv.Perm (Fin N)` of the average mismatch
distance. -/
theorem wassersteinEDist_one_empiricalMeasureOfFintype {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [PseudoEMetricSpace X] (x y : Fin N → X) :
    TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) =
      ⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : IsWeightVec w := by simp [w, Fintype.card_fin]
  have hemp : ∀ z : Fin N → X,
      (TauCeti.Probability.empiricalMeasureOfFintype z : Measure X) = finiteProbMeasure z w := by
    intro z
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, finiteProbMeasure_def]
    simp [w, ENNReal.ofReal_inv_of_pos hNpos]
  rw [hemp x, hemp y]
  refine le_antisymm (le_iInf fun σ ↦ ?_) ?_
  · let W : Fin N → Fin N → ℝ := fun i j ↦ if σ i = j then (N : ℝ)⁻¹ else 0
    have hW : IsDiscreteCoupling w w W := by
      refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> positivity, fun i ↦ by simp [W, w], fun j ↦ ?_⟩
      simp only [W, w]
      rw [Finset.sum_eq_single (σ.symm j) (fun i _ hi ↦ by
        simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top x y hW
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    refine hle.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [W, hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [W, ENNReal.ofReal_inv_of_pos hNpos]
  · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
      one_ne_zero ENNReal.one_ne_top x y hw hw
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
    rw [hWeq]
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (N : ℝ) * W i j
    have hM : M ∈ doublyStochastic ℝ (Fin N) := by
      rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun i j ↦ mul_nonneg hNpos.le (hW.nonneg i j),
        fun i ↦ by simp [M, ← Finset.mul_sum, hW.sum_snd i, w, mul_inv_cancel₀ hNpos.ne'],
        fun j ↦ by simp [M, ← Finset.mul_sum, hW.sum_fst j, w, mul_inv_cancel₀ hNpos.ne']⟩
    obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
    have hW_eq : ∀ i j, W i j = ∑ σ : Equiv.Perm (Fin N),
        c σ * (if σ i = j then (N : ℝ)⁻¹ else 0) := fun i j ↦ by
      have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (N : ℝ)⁻¹ * A i j) hc_eq.symm
      simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hNpos.ne',
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.mul_sum] at hij
      rw [hij]; exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
    have hterm : ∀ i j, ENNReal.ofReal (W i j) * edist (x i) (y j) =
        ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
          ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) else 0)) := fun i j ↦ by
      rw [hW_eq i j, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
        mul_nonneg (hc_nonneg σ) (by split_ifs <;> positivity)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · rw [ENNReal.ofReal_mul (hc_nonneg σ), ENNReal.ofReal_inv_of_pos hNpos,
          ENNReal.ofReal_natCast, mul_assoc]
      · simp
    have hdecomp :
        (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (x i) (y j)) =
          ∑ σ : Equiv.Perm (Fin N),
            ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i))) := by
      simp_rw [hterm]
      trans ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
          ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (x i) (y j) else 0))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
    rw [hdecomp]
    calc
      ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i))
          = (∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ)) *
              ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hc_nonneg σ), hc_sum, ENNReal.ofReal_one,
              one_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
            ⨅ τ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (τ i)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin N),
            ENNReal.ofReal (c σ) * ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i))) :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (iInf_le _ σ) _

/-- Real-distance Birkhoff–von Neumann empirical matching formula in `TauCeti.WassersteinSpace 1 X`:
`dist (empiricalMeasureToWassersteinSpace 1 x) (empiricalMeasureToWassersteinSpace 1 y)` equals
the minimum over permutations `σ : Equiv.Perm (Fin N)` of the average mismatch distance. -/
theorem dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] (x y : Fin N → X) :
    dist (empiricalMeasureToWassersteinSpace 1 x) (empiricalMeasureToWassersteinSpace 1 y) =
      ⨅ σ : Equiv.Perm (Fin N), (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y (σ i)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let f : Equiv.Perm (Fin N) → ℝ := fun σ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y (σ i))
  have hf_nonneg : ∀ σ, 0 ≤ f σ := fun σ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hf_enn : ∀ σ, (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) = ENNReal.ofReal (f σ) :=
    fun σ ↦ by
      simp_rw [edist_dist]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
        ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos N)),
        ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hinf_real : (⨅ σ : Equiv.Perm (Fin N), f σ) = f σ₀ :=
    le_antisymm (ciInf_le (Finite.bddBelow_range _) σ₀) (le_ciInf fun τ ↦ hσ₀ τ (Finset.mem_univ _))
  have hinf_enn : (⨅ σ : Equiv.Perm (Fin N), ENNReal.ofReal (f σ)) = ENNReal.ofReal (f σ₀) :=
    le_antisymm (iInf_le _ σ₀)
      (le_iInf fun τ ↦ ENNReal.ofReal_le_ofReal (hσ₀ τ (Finset.mem_univ _)))
  rw [TauCeti.WassersteinSpace.dist_def, coe_empiricalMeasureToWassersteinSpace,
    coe_empiricalMeasureToWassersteinSpace, wassersteinEDist_one_empiricalMeasureOfFintype]
  simp_rw [hf_enn]
  rw [hinf_enn, ENNReal.toReal_ofReal (hf_nonneg σ₀), ← hinf_real]

/-- Canonical measurable selector of a permutation `σ : Equiv.Perm (Fin N)` minimizing the
average `W₁` mismatch cost `N⁻¹ ∑ᵢ edist (x i) (y (σ i))`. -/
@[expose] def optimalW1EmpiricalPerm {N : ℕ} {X : Type*} [EDist X]
    (x y : Fin N → X) : Equiv.Perm (Fin N) :=
  let cost : Equiv.Perm (Fin N) → ℝ≥0∞ :=
    fun σ ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i))
  let m : ℝ≥0∞ := ⨅ σ : Equiv.Perm (Fin N), cost σ
  (Finset.univ.toList).foldr (fun σ acc ↦ if cost σ = m then σ else acc) 1

/-- `PaperLib.MeasureTheory.optimalW1EmpiricalPerm` attains the minimum average mismatch cost over
all permutations in `Equiv.Perm (Fin N)`. -/
theorem optimalW1EmpiricalPerm_cost_eq {N : ℕ} {X : Type*} [EDist X] (x y : Fin N → X) :
    (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (optimalW1EmpiricalPerm x y i)) =
      ⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i)) := by
  classical
  let cost : Equiv.Perm (Fin N) → ℝ≥0∞ :=
    fun σ ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (x i) (y (σ i))
  let m : ℝ≥0∞ := ⨅ σ : Equiv.Perm (Fin N), cost σ
  obtain ⟨σ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  have hσ₀ : cost σ₀ = m := le_antisymm (le_iInf fun τ ↦ hmin τ (Finset.mem_univ _)) (iInf_le _ σ₀)
  have hfold : ∀ (l : List (Equiv.Perm (Fin N))) (acc : Equiv.Perm (Fin N)),
      (∃ σ ∈ l, cost σ = m) ∨ cost acc = m →
        cost (l.foldr (fun σ a ↦ if cost σ = m then σ else a) acc) = m := by
    intro l acc h; induction l with
    | nil => exact h.elim (fun ⟨_, hσ, _⟩ ↦ by simp at hσ) id
    | cons a t ih =>
        dsimp [List.foldr]; split_ifs with ha
        · exact ha
        · refine ih (h.elim (fun ⟨σ, hσ, hσm⟩ ↦ ?_) Or.inr)
          rcases List.mem_cons.1 hσ with rfl | ht
          · exact (ha hσm).elim
          · exact Or.inl ⟨σ, ht, hσm⟩
  exact hfold _ 1 (Or.inl ⟨σ₀, Finset.mem_toList.2 (Finset.mem_univ _), hσ₀⟩)

/-- Real-distance attainment of `PaperLib.MeasureTheory.optimalW1EmpiricalPerm` on a pseudometric
Borel space. -/
theorem optimalW1EmpiricalPerm_dist_eq {N : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (x y : Fin N → X) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y (optimalW1EmpiricalPerm x y i)) =
      dist (empiricalMeasureToWassersteinSpace 1 x) (empiricalMeasureToWassersteinSpace 1 y) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have heq := optimalW1EmpiricalPerm_cost_eq x y
  rw [← wassersteinEDist_one_empiricalMeasureOfFintype x y,
    ← coe_empiricalMeasureToWassersteinSpace 1 x,
    ← coe_empiricalMeasureToWassersteinSpace 1 y] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [← TauCeti.WassersteinSpace.edist_def, ← dist_edist] at hreal
  refine Eq.trans ?_ hreal
  simp_rw [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg),
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos N)),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))]

/-- Joint measurability of `PaperLib.MeasureTheory.optimalW1EmpiricalPerm` on
`(Fin N → X) × (Fin N → X)`. -/
theorem measurable_optimalW1EmpiricalPerm {N : ℕ} {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) [MeasurableSpace (Equiv.Perm (Fin N))] :
    Measurable (fun z : (Fin N → X) × (Fin N → X) ↦ optimalW1EmpiricalPerm z.1 z.2) := by
  classical
  let cost : Equiv.Perm (Fin N) → (Fin N → X) × (Fin N → X) → ℝ≥0∞ :=
    fun σ z ↦ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (z.1 i) (z.2 (σ i))
  have hcost : ∀ σ, Measurable (cost σ) := fun σ ↦ by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
    have hp : Measurable fun z : (Fin N → X) × (Fin N → X) ↦ (z.1 i, z.2 (σ i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply (σ i)).comp measurable_snd)
    exact hd.comp hp
  let m : (Fin N → X) × (Fin N → X) → ℝ≥0∞ := fun z ↦ ⨅ σ, cost σ z
  have hm : Measurable m := Measurable.iInf hcost
  have hfold : ∀ (l : List (Equiv.Perm (Fin N)))
      (acc : (Fin N → X) × (Fin N → X) → Equiv.Perm (Fin N)), Measurable acc →
      Measurable (fun z ↦ l.foldr (fun σ a ↦ if cost σ z = m z then σ else a) (acc z)) := by
    intro l acc hacc; induction l with
    | nil => exact hacc
    | cons a t ih =>
        dsimp [List.foldr]
        exact Measurable.ite (measurableSet_eq_fun (hcost a) hm) measurable_const ih
  exact hfold _ (fun _ ↦ 1) measurable_const

end BirkhoffW1

/-! ### 4. Empirical Product Coupling Approximation on Compact Spaces -/

section ProductApproximation

private theorem dist_empiricalMeasureToWassersteinSpace_one_le {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] (x y : Fin N → X) :
    dist (empiricalMeasureToWassersteinSpace 1 x) (empiricalMeasureToWassersteinSpace 1 y) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (y i) := by
  rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
  exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin N))).trans_eq rfl

/-- **Empirical coupling lift on compact spaces**: given empirical laws `μs n ∈ P_{n+1}(X)`
converging in `W₁` to `μ`, and a joint law `Θ ∈ P₁(U × X)` with second marginal `μ`, there exists
a sequence of joint empirical laws `Θs n ∈ P_{n+1}(U × X)` converging in `W₁` to `Θ` whose second
marginals coincide exactly with `μs n` for every `n`. -/
theorem exists_empiricalSimplex_prod_snd_tendsto
    {U X : Type*} [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X)}
    {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘ : (Θ : ProbabilityMeasure (U × X)).map Prod.snd = (μ : ProbabilityMeasure X)) :
    ∃ Θs : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 (U × X)),
      (∀ n, ((Θs n : TauCeti.WassersteinSpace 1 (U × X)) : ProbabilityMeasure (U × X)).map
          Prod.snd =
        ((μs n : TauCeti.WassersteinSpace 1 X) : ProbabilityMeasure X)) ∧
      Tendsto (fun n ↦ (Θs n : TauCeti.WassersteinSpace 1 (U × X))) atTop (𝓝 Θ) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : PolishSpace U := inferInstance
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  choose x hx using fun n ↦ mem_empiricalSimplex_iff.1 (μs n).property
  let F : ∀ n : ℕ, (Fin (n + 1) → U) → TauCeti.WassersteinSpace 1 (U × X) :=
    fun n u ↦ empiricalMeasureToWassersteinSpace 1 (fun i ↦ (u i, x n i))
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦
    (continuous_empiricalMeasureToWassersteinSpace_of_one_le 1).comp
      (continuous_pi fun i ↦ (continuous_apply i).prodMk continuous_const)
  have hF_snd : ∀ n u,
      ((F n u : TauCeti.WassersteinSpace 1 (U × X)) : ProbabilityMeasure (U × X)).map Prod.snd =
        ((μs n : TauCeti.WassersteinSpace 1 X) : ProbabilityMeasure X) := fun n u ↦ by
    dsimp only [F]
    rw [coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd,
      show (Prod.snd ∘ fun i ↦ (u i, x n i)) = x n from rfl,
      ← coe_empiricalMeasureToWassersteinSpace 1 (x n), hx n]
  have hu_min : ∀ n, ∃ u : Fin (n + 1) → U,
      IsMinOn (fun v ↦ dist (F n v) Θ) Set.univ u := fun n ↦ by
    obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((hF_cont n).dist continuous_const).continuousOn
    exact ⟨u, hu⟩
  choose u_min hu_min using hu_min
  refine ⟨fun n ↦ ⟨F n (u_min n), empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩,
    fun n ↦ hF_snd n (u_min n), ?_⟩
  obtain ⟨Θhat, hΘhat⟩ := exists_tendsto_empiricalSimplex_one Θ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hΘhat (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hμs (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hΘ_dist : dist (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) Θ < ε / 3 :=
    hN₁ n (le_trans (le_max_left _ _) hn)
  have hμ_dist : dist (μs n : TauCeti.WassersteinSpace 1 X) μ < ε / 3 :=
    hN₂ n (le_trans (le_max_right _ _) hn)
  obtain ⟨z, hz⟩ := mem_empiricalSimplex_iff.1 (Θhat n).property
  let uhat : Fin (n + 1) → U := fun i ↦ (z i).1
  let xhat : Fin (n + 1) → X := fun i ↦ (z i).2
  have hmargin_dist :
      dist (empiricalMeasureToWassersteinSpace 1 xhat) μ ≤
        dist (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) Θ := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
      coe_empiricalMeasureToWassersteinSpace]
    have hmap_xhat :
        (TauCeti.Probability.empiricalMeasureOfFintype xhat : Measure X) =
          (((Θhat n : TauCeti.WassersteinSpace 1 (U × X)) :
            ProbabilityMeasure (U × X)) : Measure (U × X)).map Prod.snd := by
      rw [← hz, coe_empiricalMeasureToWassersteinSpace, ← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd]
      rfl
    have hmap_Θ :
        ((μ : ProbabilityMeasure X) : Measure X) =
          (((Θ : TauCeti.WassersteinSpace 1 (U × X)) :
            ProbabilityMeasure (U × X)) : Measure (U × X)).map Prod.snd := by
      rw [← hΘ, ProbabilityMeasure.toMeasure_map]
    rw [hmap_xhat, hmap_Θ]
    refine ENNReal.toReal_mono
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist _ _) ?_
    simpa only [ENNReal.coe_one, one_mul] using
      TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist measurable_snd
        LipschitzWith.prod_snd
        (((Θhat n : TauCeti.WassersteinSpace 1 (U × X)) :
          ProbabilityMeasure (U × X)) : Measure (U × X))
        (((Θ : TauCeti.WassersteinSpace 1 (U × X)) :
          ProbabilityMeasure (U × X)) : Measure (U × X))
  have hxxhat : dist (empiricalMeasureToWassersteinSpace 1 (x n))
      (empiricalMeasureToWassersteinSpace 1 xhat) < 2 * ε / 3 := by
    calc dist (empiricalMeasureToWassersteinSpace 1 (x n))
          (empiricalMeasureToWassersteinSpace 1 xhat)
        ≤ dist (empiricalMeasureToWassersteinSpace 1 (x n)) μ +
            dist μ (empiricalMeasureToWassersteinSpace 1 xhat) := dist_triangle _ _ _
      _ = dist (μs n : TauCeti.WassersteinSpace 1 X) μ +
            dist (empiricalMeasureToWassersteinSpace 1 xhat) μ := by
          rw [hx n, dist_comm μ _]
      _ < ε / 3 + ε / 3 := add_lt_add hμ_dist (hmargin_dist.trans_lt hΘ_dist)
      _ = 2 * ε / 3 := by ring
  let σ : Equiv.Perm (Fin (n + 1)) := optimalW1EmpiricalPerm (x n) xhat
  have hσ_cost : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), dist (x n i) (xhat (σ i)) <
      2 * ε / 3 := by
    rw [optimalW1EmpiricalPerm_dist_eq]
    exact hxxhat
  let u : Fin (n + 1) → U := fun i ↦ uhat (σ i)
  have hF_perm : dist (F n u) (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) < 2 * ε / 3 := by
    have hΘhat_perm : (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) =
        empiricalMeasureToWassersteinSpace 1 (fun i ↦ (uhat (σ i), xhat (σ i))) := by
      apply TauCeti.WassersteinSpace.ext
      rw [← hz, coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace]
      exact (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ z).symm
    rw [hΘhat_perm]
    refine (dist_empiricalMeasureToWassersteinSpace_one_le _ _).trans_lt ?_
    refine lt_of_le_of_lt ?_ hσ_cost
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have hmin_le : dist (F n (u_min n)) Θ ≤ dist (F n u) Θ :=
    isMinOn_univ_iff.1 (hu_min n) u
  calc dist ((⟨F n (u_min n), empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩ :
        ↥(empiricalSimplex (n + 1) 1 (U × X))) : TauCeti.WassersteinSpace 1 (U × X)) Θ
      = dist (F n (u_min n)) Θ := rfl
    _ ≤ dist (F n u) Θ := hmin_le
    _ ≤ dist (F n u) (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) +
          dist (Θhat n : TauCeti.WassersteinSpace 1 (U × X)) Θ := dist_triangle _ _ _
    _ < 2 * ε / 3 + ε / 3 := add_lt_add hF_perm hΘ_dist
    _ = ε := by ring

end ProductApproximation

/-! ### 5. Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section Witnesses

private theorem perm_finTwo_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h01 (σ 0) with h0 | h0 <;> [left; right] <;> ext i <;> fin_cases i
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide))
      fun h1 ↦ by simp [h1]
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ by simp [h1])
      fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide)

-- Non-vacuity check for Birkhoff–von Neumann `W₁` empirical matching on `Fin 2 → ℝ`: swapping
-- `![1, 0]` to match `![0, 1]` yields zero `W₁` distance while unpermuted average distance is `1`,
-- and `![0, 2]` vs `![2, 1]` realizes exact `W₁` distance `1 / 2`.
example :
    (let x : Fin 2 → ℝ := ![0, 1]
     let y : Fin 2 → ℝ := ![1, 0]
     TauCeti.wassersteinEDist 1
         (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
         (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) = 0 ∧
       (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin 2, edist (x i) (y i) = 1) ∧
    dist (empiricalMeasureToWassersteinSpace 1 (![0, 2] : Fin 2 → ℝ))
      (empiricalMeasureToWassersteinSpace 1 (![2, 1] : Fin 2 → ℝ)) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_⟩
    · rw [wassersteinEDist_one_empiricalMeasureOfFintype]
      refine nonpos_iff_eq_zero.1 ((iInf_le _ (Equiv.swap 0 1)).trans_eq ?_)
      rw [Fin.sum_univ_two]
      simp [x, y]
    · rw [Fin.sum_univ_two]
      simp [x, y, edist_dist, ← two_mul, ENNReal.inv_mul_cancel]
  · rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
    refine le_antisymm ?_ ?_
    · refine (ciInf_le (Finite.bddBelow_range _) (Equiv.swap 0 1)).trans_eq ?_
      rw [Fin.sum_univ_two]
      norm_num [Real.dist_eq]
    · refine le_ciInf fun σ ↦ ?_
      rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl <;> rw [Fin.sum_univ_two] <;>
        norm_num [Real.dist_eq]

/-- Sharpness witness on `ℝ`: the convex mixture `(1 / 3) δ_0 + (2 / 3) δ_1` belongs to
`TauCeti.WassersteinSpace 1 ℝ` and to `empiricalSimplex 3 1 ℝ`, yet does not belong to
`empiricalSimplex 2 1 ℝ`. -/
theorem not_mem_empiricalSimplex_two_one_third_two_thirds :
    ∃ μ : TauCeti.WassersteinSpace 1 ℝ,
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        (3 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1 ∧
      μ ∈ empiricalSimplex 3 1 ℝ ∧
      μ ∉ empiricalSimplex 2 1 ℝ := by
  let m : Measure ℝ := (3 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1
  have hm_prob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← one_div, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hm_mom : TauCeti.HasFiniteMoment 1 m :=
    have : IsFiniteMeasure ((2 / 3 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      Measure.smul_finite _ (by finiteness)
    ((TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 (1 : ℝ)).smul_measure (by finiteness))
  let μ : TauCeti.WassersteinSpace 1 ℝ := TauCeti.WassersteinSpace.mk ⟨m, hm_prob⟩ hm_mom
  have hμ_coe : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = m :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  refine ⟨μ, hμ_coe, ?_, ?_⟩
  · refine ⟨![0, 1, 1], TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)⟩
    rw [coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
      Fin.sum_univ_three, hμ_coe]
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [add_assoc, ← add_smul, show ((3 : ℕ) : ℝ≥0∞)⁻¹ + ((3 : ℕ) : ℝ≥0∞)⁻¹ = 2 / 3 by
      rw [Nat.cast_ofNat, ← one_div, ← ENNReal.add_div, one_add_one_eq_two]]
    norm_num
  · rintro ⟨x, hx⟩
    have hval := congrArg (fun ν : TauCeti.WassersteinSpace 1 ℝ ↦
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) {0}) hx
    rw [coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton 0),
      Fintype.card_fin, Fin.sum_univ_two, hμ_coe] at hval
    have hm0 : m {0} = (3 : ℝ≥0∞)⁻¹ := by simp [m]
    rw [hm0] at hval
    have hr := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
    by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;>
      simp [h0, h1, ENNReal.toReal_add] at hr; norm_num at hr

end Witnesses

end PaperLib.MeasureTheory
