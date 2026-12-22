/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algorithmic Stability, Gradient-Step Expansivity, and Mini-Batch Sampling

Reusable foundations for algorithmic stability and generalization bounds in stochastic and
derivative-free optimization: leave-one-out symmetrization and uniform-stability bounds for
expected generalization error, smooth and convex gradient-step expansivity bounds, and exact
combinatorial hit-multiplicity identities for without-replacement and with-replacement mini-batch
sampling.

## Main definitions

- `PaperLib.Optimization.replaceCoord`: single-coordinate replacement `Function.update s i a` on
  a finite sample tuple `s : Fin n → α`.
- `PaperLib.Optimization.empiricalRisk`: empirical risk `(1 / n) * ∑ i, loss (s i) w`.
- `PaperLib.Optimization.populationRisk`: population risk `∫ z, loss z w ∂D`.
- `PaperLib.Optimization.gradStep`: Euclidean gradient descent step `w - α • g w`.
- `PaperLib.Optimization.batchHitCount`: multiplicity of a target sample index `iStar : Fin n` in
  a mini-batch selection map `σ : Fin m → Fin n`.

## Main results

- `PaperLib.Optimization.expected_populationRisk_eq_replaceCoord`,
  `PaperLib.Optimization.expected_populationRisk_eq_mean_replaceCoord`: Bousquet–Elisseeff /
  Hardt–Recht–Singer leave-one-out symmetrization identities.
- `PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability`,
  `PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability_pi`,
  `PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability_pi_succ`:
  uniform-stability bounds on expected generalization error and canonical product-measure
  specializations.
- `PaperLib.Optimization.abs_expected_generalizationError_le_of_lipschitz_paramStability`,
  `PaperLib.Optimization.abs_expected_generalizationError_le_of_event_split`,
  `PaperLib.Optimization.abs_expected_generalizationError_le_of_event_split_of_nonneg_le`:
  parameter-Lipschitz and conditional event-splitting generalization bounds.
- `PaperLib.Optimization.norm_gradStep_sub_le_of_hasLipschitzGrad`,
  `PaperLib.Optimization.norm_gradStep_sub_diff_le_of_hasLipschitzGrad`,
  `PaperLib.Optimization.norm_gradStep_sub_diff_le_add_norms_of_hasLipschitzGrad`:
  `(1 + α * β)`-expansivity and two-oracle perturbation bounds for `β`-smooth gradient steps.
- `PaperLib.Optimization.norm_gradStep_sub_le_of_convexOn_of_hasLipschitzGrad`,
  `PaperLib.Optimization.norm_gradStep_sub_diff_le_of_convexOn_of_hasLipschitzGrad`:
  `1`-Lipschitz nonexpansiveness of gradient steps on convex `β`-smooth objectives for
  `0 ≤ α` and `α * β ≤ 2` via Baillon–Haddad cocoercivity.
- `PaperLib.Optimization.batchHitCount_le_one_of_injective`,
  `PaperLib.Optimization.batchHitCount_embedding_le_one`,
  `PaperLib.Optimization.card_filter_mem_range_embedding`,
  `PaperLib.Optimization.unique_pos_of_mem_range_embedding`:
  without-replacement mini-batch hit bounds and exact inclusion counts.
- `PaperLib.Optimization.sum_batchHitCount_finFun`,
  `PaperLib.Optimization.mean_batchHitCount_finFun`,
  `PaperLib.Optimization.card_filter_hit_pos_finFun`,
  `PaperLib.Optimization.exists_finFun_multiplicity_two`,
  `PaperLib.Optimization.prob_hit_pos_finFun_lt_mean`:
  with-replacement hit sums, positive-hit cardinalities, multi-hit collisions, and the strict
  inclusion-probability vs. expected-hit gap.

## References

- O. Bousquet and A. Elisseeff, *Stability and generalization*, Journal of Machine Learning
  Research 2 (2002), 499–526.
- M. Hardt, B. Recht, and Y. Singer, *Train faster, generalize better: Stability of stochastic
  gradient descent*, Proceedings of the 33rd International Conference on Machine Learning (ICML
  2016), PMLR 48, 1225–1234.
- Y. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Applied
  Optimization 87, Springer, 2004, doi:10.1007/978-1-4419-8853-9.
* Konstantinos E. Nikolakakis, Farzin Haddadpour, Dionysios S. Kalogerias, Amin Karbasi,
  *Black-Box Generalization: Stability of Zeroth-Order Learning*, arXiv:2202.06880 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace PaperLib.Optimization

section RiskAndStability

/-! ### Empirical risk, population risk, and generalization error -/

/-- Replace coordinate `i` of a finite tuple `s : Fin n → α` with `a : α`. -/
@[expose] def replaceCoord {n : ℕ} {α : Type*} (s : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  Function.update s i a

/-- Defining equation for `PaperLib.Optimization.replaceCoord`. -/
theorem replaceCoord_def {n : ℕ} {α : Type*} (s : Fin n → α) (i : Fin n) (a : α) :
    replaceCoord s i a = Function.update s i a := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.replaceCoord`. -/
@[grind =]
theorem replaceCoord_apply {n : ℕ} {α : Type*} (s : Fin n → α) (i : Fin n) (a : α)
    (j : Fin n) :
    replaceCoord s i a j = Function.update s i a j := rfl

/-- Empirical risk `(1 / n) * ∑ i, loss (s i) w` of parameter `w` on sample `s : Fin n → Z`. -/
@[expose] noncomputable def empiricalRisk {n : ℕ} {W Z : Type*} (loss : Z → W → ℝ)
    (s : Fin n → Z) (w : W) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, loss (s i) w

/-- Defining equation for `PaperLib.Optimization.empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} {W Z : Type*} (loss : Z → W → ℝ) (s : Fin n → Z) (w : W) :
    empiricalRisk loss s w = (1 / (n : ℝ)) * ∑ i : Fin n, loss (s i) w := rfl

/-- Evaluation of `PaperLib.Optimization.empiricalRisk`. -/
@[grind =]
theorem empiricalRisk_apply {n : ℕ} {W Z : Type*} (loss : Z → W → ℝ) (s : Fin n → Z)
    (w : W) :
    empiricalRisk loss s w = (1 / (n : ℝ)) * ∑ i : Fin n, loss (s i) w := rfl

/-- Population risk `∫ z, loss z w ∂D` of parameter `w` under data distribution `D`. -/
@[expose] noncomputable def populationRisk {W Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (loss : Z → W → ℝ) (w : W) : ℝ :=
  ∫ z, loss z w ∂D

/-- Defining equation for `PaperLib.Optimization.populationRisk`. -/
theorem populationRisk_def {W Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (loss : Z → W → ℝ) (w : W) :
    populationRisk D loss w = ∫ z, loss z w ∂D := rfl

/-- Evaluation of `PaperLib.Optimization.populationRisk`. -/
@[grind =]
theorem populationRisk_apply {W Z : Type*} [MeasurableSpace Z] (D : Measure Z)
    (loss : Z → W → ℝ) (w : W) :
    populationRisk D loss w = ∫ z, loss z w ∂D := rfl

private lemma update_eq_insertNth_succAbove {k : ℕ} {Z : Type*} (s : Fin (k + 1) → Z)
    (i : Fin (k + 1)) (z : Z) :
    Function.update s i z = Fin.insertNth i z (fun j ↦ s (i.succAbove j)) := by
  refine Fin.eq_insertNth_iff.2 ⟨Function.update_self i z s, ?_⟩
  ext j
  exact Function.update_of_ne (i.succAbove_ne j) z s

private noncomputable def swapPiEquiv {k : ℕ} (Z : Type*) [MeasurableSpace Z]
    (i : Fin (k + 1)) :
    (Fin (k + 1) → Z) × Z ≃ᵐ (Fin (k + 1) → Z) × Z :=
  let e : (Fin (k + 1) → Z) × Z ≃ᵐ (Z × (Fin k → Z)) × Z :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) i).prodCongr
      (MeasurableEquiv.refl Z)
  let ψ : (Z × (Fin k → Z)) × Z ≃ᵐ (Z × (Fin k → Z)) × Z :=
    MeasurableEquiv.prodComm.trans
      (((MeasurableEquiv.refl Z).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  e.trans (ψ.trans e.symm)

private lemma swapPiEquiv_apply {k : ℕ} (Z : Type*) [MeasurableSpace Z] (i : Fin (k + 1))
    (p : (Fin (k + 1) → Z) × Z) :
    swapPiEquiv Z i p = (replaceCoord p.1 i p.2, p.1 i) := by
  dsimp only [swapPiEquiv]
  ext j
  · change Fin.insertNth (α := fun _ : Fin (k + 1) ↦ Z) i p.2 (fun m ↦ p.1 (i.succAbove m)) j =
      replaceCoord p.1 i p.2 j
    rw [replaceCoord_def, update_eq_insertNth_succAbove]
  · rfl

private lemma measurePreserving_swapPiEquiv {k : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [SigmaFinite D] (i : Fin (k + 1)) :
    MeasurePreserving (swapPiEquiv Z i)
      ((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod D)
      ((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod D) := by
  set M : Measure (Fin k → Z) := Measure.pi (fun _ : Fin k ↦ D)
  set e : (Fin (k + 1) → Z) × Z ≃ᵐ (Z × (Fin k → Z)) × Z :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Z) i).prodCongr
      (MeasurableEquiv.refl Z)
  have he : MeasurePreserving e
      ((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod D) ((D.prod M).prod D) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ D) i).prod
      (MeasurePreserving.id D)
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : (Z × (Fin k → Z)) × Z ≃ᵐ _)
      ((D.prod M).prod D) (D.prod (D.prod M)) :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl Z).prodCongr
        (MeasurableEquiv.prodComm : Z × (Fin k → Z) ≃ᵐ (Fin k → Z) × Z))
      (D.prod (D.prod M)) (D.prod (M.prod D)) :=
    (MeasurePreserving.id D).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : Z × ((Fin k → Z) × Z) ≃ᵐ (Z × (Fin k → Z)) × Z)
      (D.prod (M.prod D)) ((D.prod M).prod D) :=
    (measurePreserving_prodAssoc D M D).symm
  exact (he.symm _).comp ((h3.comp (h2.comp h1)).comp he)

private noncomputable def swapCoordEquiv {k : ℕ} (Z Ξ : Type*)
    [MeasurableSpace Z] [MeasurableSpace Ξ] (i : Fin (k + 1)) :
    ((Fin (k + 1) → Z) × Ξ) × Z ≃ᵐ ((Fin (k + 1) → Z) × Ξ) × Z :=
  let assocSwap : ((Fin (k + 1) → Z) × Ξ) × Z ≃ᵐ ((Fin (k + 1) → Z) × Z) × Ξ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (Fin (k + 1) → Z)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  assocSwap.trans
    (((swapPiEquiv Z i).prodCongr (MeasurableEquiv.refl Ξ)).trans assocSwap.symm)

private lemma swapCoordEquiv_apply {k : ℕ} (Z Ξ : Type*)
    [MeasurableSpace Z] [MeasurableSpace Ξ] (i : Fin (k + 1))
    (p : ((Fin (k + 1) → Z) × Ξ) × Z) :
    swapCoordEquiv Z Ξ i p = ((replaceCoord p.1.1 i p.2, p.1.2), p.1.1 i) := by
  change (((swapPiEquiv Z i (p.1.1, p.2)).1, p.1.2), (swapPiEquiv Z i (p.1.1, p.2)).2) =
    ((replaceCoord p.1.1 i p.2, p.1.2), p.1.1 i)
  rw [swapPiEquiv_apply]

private lemma measurePreserving_swapCoordEquiv {k : ℕ} {Z Ξ : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ξ] (D : Measure Z) (ν : Measure Ξ)
    [SigmaFinite D] [SigmaFinite ν] (i : Fin (k + 1)) :
    MeasurePreserving (swapCoordEquiv Z Ξ i)
      (((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod ν).prod D)
      (((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod ν).prod D) := by
  set M : Measure (Fin (k + 1) → Z) := Measure.pi (fun _ : Fin (k + 1) ↦ D)
  set assocSwap : ((Fin (k + 1) → Z) × Ξ) × Z ≃ᵐ ((Fin (k + 1) → Z) × Z) × Ξ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (Fin (k + 1) → Z)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hassoc : MeasurePreserving assocSwap ((M.prod ν).prod D) ((M.prod D).prod ν) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((Fin (k + 1) → Z) × Ξ) × Z ≃ᵐ _)
        ((M.prod ν).prod D) (M.prod (ν.prod D)) :=
      measurePreserving_prodAssoc M ν D
    have h2 : MeasurePreserving
        ((MeasurableEquiv.refl (Fin (k + 1) → Z)).prodCongr
          (MeasurableEquiv.prodComm : Ξ × Z ≃ᵐ Z × Ξ))
        (M.prod (ν.prod D)) (M.prod (D.prod ν)) :=
      (MeasurePreserving.id M).prod Measure.measurePreserving_swap
    have h3 : MeasurePreserving
        (MeasurableEquiv.prodAssoc.symm : (Fin (k + 1) → Z) × (Z × Ξ) ≃ᵐ _)
        (M.prod (D.prod ν)) ((M.prod D).prod ν) :=
      (measurePreserving_prodAssoc M D ν).symm
    exact h3.comp (h2.comp h1)
  have hmid : MeasurePreserving
      ((swapPiEquiv Z i).prodCongr (MeasurableEquiv.refl Ξ))
      ((M.prod D).prod ν) ((M.prod D).prod ν) :=
    (measurePreserving_swapPiEquiv D i).prod (MeasurePreserving.id ν)
  exact (hassoc.symm _).comp (hmid.comp hassoc)

private lemma map_sample_rand_eq {Ω Z Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} {S : Ω → Fin n → Z} {ξ : Ω → Ξ}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ)
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hSξ_indep : IndepFun S ξ μ) :
    μ.map (fun ω ↦ (S ω, ξ ω)) =
      (Measure.pi (fun _ : Fin n ↦ D)).prod (μ.map ξ) := by
  have hS_map : μ.map S = Measure.pi (fun _ : Fin n ↦ D) := by
    have hpi := hS_indep.map_fun_eq_pi_map
      (fun i ↦ (measurable_pi_apply i |>.comp hS_meas).aemeasurable)
    have h1 : (fun ω i ↦ ((fun f : Fin n → Z ↦ f i) ∘ S) ω) = S := rfl
    rw [h1] at hpi
    rw [hpi]
    congr 1
    funext i
    exact (hS_law i).map_eq
  rw [hSξ_indep.map_prod_eq_prod_map_map hS_meas.aemeasurable hξ_meas.aemeasurable, hS_map]

private lemma map_sample_rand_ghost_eq {Ω Z Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ) :
    μ.map (fun ω ↦ ((S ω, ξ ω), Z' ω)) =
      ((Measure.pi (fun _ : Fin n ↦ D)).prod (μ.map ξ)).prod D := by
  rw [hSZ'_indep.map_prod_eq_prod_map_map
    (hS_meas.prodMk hξ_meas).aemeasurable hZ'_meas.aemeasurable,
    map_sample_rand_eq hS_meas hξ_meas hS_indep hS_law hSξ_indep, hZ'_law.map_eq]

private lemma integrable_loss_prod {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {k : ℕ} {S : Ω → Fin (k + 1) → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin (k + 1), HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin (k + 1) → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin (k + 1) → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ) :
    Integrable (fun p : ((Fin (k + 1) → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2))
      (((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod (μ.map ξ)).prod D) := by
  rw [← map_sample_rand_ghost_eq hS_meas hξ_meas hZ'_meas hS_indep hS_law hZ'_law
    hSξ_indep hSZ'_indep]
  exact (integrable_map_measure h_meas.aestronglyMeasurable
    ((hS_meas.prodMk hξ_meas).prodMk hZ'_meas).aemeasurable).2 h_int

private lemma integrable_replaceCoord_loss {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ) :
    Integrable (fun ω ↦ populationRisk D loss (Alg (S ω) (ξ ω))) μ ∧
      ∀ i : Fin n,
        Integrable (fun ω ↦ loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω))) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : IsProbabilityMeasure D := (hS_law 0).isProbabilityMeasure_iff.1 inferInstance
  have : IsProbabilityMeasure (μ.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ_meas.aemeasurable).2 inferInstance
  set P : Measure (((Fin (k + 1) → Z) × Ξ) × Z) :=
    ((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod (μ.map ξ)).prod D
  have hmap : μ.map (fun ω ↦ ((S ω, ξ ω), Z' ω)) = P :=
    map_sample_rand_ghost_eq hS_meas hξ_meas hZ'_meas hS_indep hS_law hZ'_law
      hSξ_indep hSZ'_indep
  set Φ : ((Fin (k + 1) → Z) × Ξ) × Z → ℝ := fun p ↦ loss p.2 (Alg p.1.1 p.1.2)
  have hΦ_int : Integrable Φ P :=
    integrable_loss_prod hS_meas hξ_meas hZ'_meas hS_indep hS_law hZ'_law
      hSξ_indep hSZ'_indep h_meas h_int
  have hSξ_map := map_sample_rand_eq hS_meas hξ_meas hS_indep hS_law hSξ_indep
  refine ⟨?_, fun i ↦ ?_⟩
  · have hint_q : Integrable
        (fun q : (Fin (k + 1) → Z) × Ξ ↦ populationRisk D loss (Alg q.1 q.2))
        (μ.map (fun ω ↦ (S ω, ξ ω))) := by
      rw [hSξ_map]
      exact hΦ_int.integral_prod_left
    exact (integrable_map_measure hint_q.aestronglyMeasurable
      (hS_meas.prodMk hξ_meas).aemeasurable).1 hint_q
  · have hmp := measurePreserving_swapCoordEquiv D (μ.map ξ) i
    have hcomp_int : Integrable (fun p ↦ Φ (swapCoordEquiv Z Ξ i p)) P :=
      (hmp.integrable_comp_emb (swapCoordEquiv Z Ξ i).measurableEmbedding).2 hΦ_int
    rw [← hmap] at hcomp_int
    have hint_m := (integrable_map_measure hcomp_int.aestronglyMeasurable
      ((hS_meas.prodMk hξ_meas).prodMk hZ'_meas).aemeasurable).1 hcomp_int
    have hfn :
        (fun p ↦ Φ (swapCoordEquiv Z Ξ i p)) ∘ (fun ω ↦ ((S ω, ξ ω), Z' ω)) =
          fun ω ↦ loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) := by
      ext ω
      simp [Φ, swapCoordEquiv_apply]
    rwa [hfn] at hint_m

/-- Leave-one-out symmetrization for a single coordinate `i : Fin n`: under i.i.d. sampling
`S ~ D^n`, independent algorithm randomness `ξ`, and an independent ghost sample `Z' ~ D`,
the expected population risk of `Alg S ξ` equals the expected loss on `S i` when coordinate `i`
of `S` is replaced by `Z'`. -/
theorem expected_populationRisk_eq_replaceCoord {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ)
    (i : Fin n) :
    ∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) ∂μ =
      ∫ ω, loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) ∂μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : IsProbabilityMeasure D := (hS_law 0).isProbabilityMeasure_iff.1 inferInstance
  have : IsProbabilityMeasure (μ.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ_meas.aemeasurable).2 inferInstance
  set P : Measure (((Fin (k + 1) → Z) × Ξ) × Z) :=
    ((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod (μ.map ξ)).prod D
  have hmap : μ.map (fun ω ↦ ((S ω, ξ ω), Z' ω)) = P :=
    map_sample_rand_ghost_eq hS_meas hξ_meas hZ'_meas hS_indep hS_law hZ'_law
      hSξ_indep hSZ'_indep
  set Φ : ((Fin (k + 1) → Z) × Ξ) × Z → ℝ := fun p ↦ loss p.2 (Alg p.1.1 p.1.2)
  have hΦ_int : Integrable Φ P :=
    integrable_loss_prod hS_meas hξ_meas hZ'_meas hS_indep hS_law hZ'_law
      hSξ_indep hSZ'_indep h_meas h_int
  have hSξ_map := map_sample_rand_eq hS_meas hξ_meas hS_indep hS_law hSξ_indep
  have hpop : ∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) ∂μ = ∫ p, Φ p ∂P := by
    have hfub : ∫ p, Φ p ∂P =
        ∫ q, (∫ z, Φ (q, z) ∂D) ∂((Measure.pi (fun _ : Fin (k + 1) ↦ D)).prod (μ.map ξ)) :=
      integral_prod Φ hΦ_int
    have hint_q : AEStronglyMeasurable
        (fun q : (Fin (k + 1) → Z) × Ξ ↦ ∫ z, Φ (q, z) ∂D)
        (μ.map (fun ω ↦ (S ω, ξ ω))) := by
      rw [hSξ_map]
      exact hΦ_int.integral_prod_left.aestronglyMeasurable
    rw [hfub, ← hSξ_map, integral_map (hS_meas.prodMk hξ_meas).aemeasurable hint_q]
    rfl
  have hmp := measurePreserving_swapCoordEquiv D (μ.map ξ) i
  have hswap : ∫ p, Φ p ∂P =
      ∫ ω, loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) ∂μ := by
    have hcomp_int : Integrable (fun p ↦ Φ (swapCoordEquiv Z Ξ i p)) P :=
      (hmp.integrable_comp_emb (swapCoordEquiv Z Ξ i).measurableEmbedding).2 hΦ_int
    have hint_eq : ∫ p, Φ p ∂P = ∫ p, Φ (swapCoordEquiv Z Ξ i p) ∂P :=
      (hmp.integral_comp' Φ).symm
    rw [hint_eq, ← hmap, integral_map
      ((hS_meas.prodMk hξ_meas).prodMk hZ'_meas).aemeasurable
      (hmap ▸ hcomp_int.aestronglyMeasurable)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Φ, swapCoordEquiv_apply]
  exact hpop.trans hswap

/-- Average leave-one-out symmetrization identity (Bousquet–Elisseeff Lemma 7 / Hardt et al.
Theorem 2.2): the expected population risk equals the average over `i : Fin n` of the expected
loss on `S i` evaluated at the leave-one-out replaced sample `replaceCoord S i Z'`. -/
theorem expected_populationRisk_eq_mean_replaceCoord {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ) :
    ∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) ∂μ =
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∫ ω, loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) ∂μ := by
  have hterm : ∀ i : Fin n,
      ∫ ω, loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) ∂μ =
        ∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) ∂μ := fun i ↦
    (expected_populationRisk_eq_replaceCoord hn hS_meas hξ_meas hZ'_meas hS_indep hS_law
      hZ'_law hSξ_indep hSZ'_indep h_meas h_int i).symm
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **Uniform-stability generalization bound (Bousquet–Elisseeff / Hardt–Recht–Singer):**
on a probability space `μ` where `S : Ω → Fin n → Z` (`n ≥ 1`) has i.i.d. coordinates with law
`D`, `ξ` is independent of `S`, and `Z'` has law `D` independent of `(S, ξ)`, the expected
generalization error is bounded by the average leave-one-out loss stability. -/
theorem abs_expected_generalizationError_le_of_uniformStability {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ)
    (h_emp_int : ∀ i : Fin n, Integrable (fun ω ↦ loss (S ω i) (Alg (S ω) (ξ ω))) μ) :
    |∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) -
        empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ| ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ ω, |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
          loss (S ω i) (Alg (S ω) (ξ ω))| ∂μ := by
  obtain ⟨hpop_int, hrep_int⟩ := integrable_replaceCoord_loss hn hS_meas hξ_meas hZ'_meas
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int
  have hemp_int : Integrable (fun ω ↦ empiricalRisk loss (S ω) (Alg (S ω) (ξ ω))) μ := by
    simp only [empiricalRisk_apply]
    exact (integrable_finsetSum Finset.univ (fun i _ ↦ h_emp_int i)).const_mul (1 / (n : ℝ))
  have hemp_eq : ∫ ω, empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ =
      (1 / (n : ℝ)) * ∑ i : Fin n, ∫ ω, loss (S ω i) (Alg (S ω) (ξ ω)) ∂μ := by
    simp only [empiricalRisk_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ h_emp_int i)]
  have hpop_eq := expected_populationRisk_eq_mean_replaceCoord hn hS_meas hξ_meas hZ'_meas
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int
  have hdiff_eq :
      ∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) -
          empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          ∫ ω, (loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
            loss (S ω i) (Alg (S ω) (ξ ω))) ∂μ := by
    rw [integral_sub hpop_int hemp_int, hpop_eq, hemp_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (integral_sub (hrep_int i) (h_emp_int i)).symm
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact abs_integral_le_integral_abs

/-- Product-measure specialization of
`PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability` on
`((Fin n → Z) × Ξ) × Z` equipped with `((Measure.pi (fun _ ↦ D)).prod ν).prod D`. -/
theorem abs_expected_generalizationError_le_of_uniformStability_pi {Z Ξ W : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ξ]
    {D : Measure Z} {ν : Measure Ξ} [IsProbabilityMeasure D] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2))
      (((Measure.pi (fun _ : Fin n ↦ D)).prod ν).prod D))
    (h_emp_int : ∀ i : Fin n,
      Integrable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss (p.1.1 i) (Alg p.1.1 p.1.2))
        (((Measure.pi (fun _ : Fin n ↦ D)).prod ν).prod D)) :
    |∫ p : ((Fin n → Z) × Ξ) × Z,
        populationRisk D loss (Alg p.1.1 p.1.2) -
          empiricalRisk loss p.1.1 (Alg p.1.1 p.1.2)
        ∂(((Measure.pi (fun _ : Fin n ↦ D)).prod ν).prod D)| ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ p : ((Fin n → Z) × Ξ) × Z,
          |loss (p.1.1 i) (Alg (replaceCoord p.1.1 i p.2) p.1.2) -
            loss (p.1.1 i) (Alg p.1.1 p.1.2)|
          ∂(((Measure.pi (fun _ : Fin n ↦ D)).prod ν).prod D) := by
  set M : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
  have hM_prob : IsProbabilityMeasure M := by
    dsimp [M]
    infer_instance
  set P : Measure (((Fin n → Z) × Ξ) × Z) := (M.prod ν).prod D
  have hmp_S : MeasurePreserving (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1) P M :=
    measurePreserving_fst.comp measurePreserving_fst
  have hS_indep : iIndepFun (fun i (p : ((Fin n → Z) × Ξ) × Z) ↦ p.1.1 i) P := by
    have hpi : iIndepFun (fun i (s : Fin n → Z) ↦ s i) M :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    intro T sets hsets
    have hpre_inter :
        (⋂ i ∈ T, (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1 i) ⁻¹' sets i) =
          (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1) ⁻¹'
            (⋂ i ∈ T, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) := by
      ext p
      simp
    have hlhs :
        P ((fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1) ⁻¹'
          ⋂ i ∈ T, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) =
        M (⋂ i ∈ T, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) :=
      hmp_S.measure_preimage (.biInter T.countable_toSet fun i hi ↦
        ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet)
    have hpi_T :
        M (⋂ i ∈ T, (fun s : Fin n → Z ↦ s i) ⁻¹' sets i) =
          ∏ i ∈ T, M ((fun s : Fin n → Z ↦ s i) ⁻¹' sets i) :=
      hpi T hsets
    rw [hpre_inter, hlhs, hpi_T]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (hmp_S.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet).symm
  have hS_law : ∀ i : Fin n, HasLaw (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1 i) D P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ D) i).comp_hasLaw hmp_S.hasLaw
  have hZ'_law : HasLaw (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.2) D P :=
    measurePreserving_snd.hasLaw
  have hSξ_indep : IndepFun (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1)
      (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.2) P := by
    have hind : IndepFun (fun q : (Fin n → Z) × Ξ ↦ q.1) (fun q : (Fin n → Z) × Ξ ↦ q.2)
        (M.prod ν) :=
      indepFun_prod measurable_id measurable_id
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro s t hs ht
    have h1 : ((fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.1) ⁻¹' s ∩
        (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.1.2) ⁻¹' t) =
        Prod.fst ⁻¹' ((fun q : (Fin n → Z) × Ξ ↦ q.1) ⁻¹' s ∩
          (fun q : (Fin n → Z) × Ξ ↦ q.2) ⁻¹' t) := rfl
    rw [h1, (measurePreserving_fst (μ := M.prod ν) (ν := D)).measure_preimage
      ((measurable_fst hs).inter (measurable_snd ht)).nullMeasurableSet, hind s t hs ht,
      ← (measurePreserving_fst (μ := M.prod ν) (ν := D)).measure_preimage
        (measurable_fst hs).nullMeasurableSet,
      ← (measurePreserving_fst (μ := M.prod ν) (ν := D)).measure_preimage
        (measurable_snd ht).nullMeasurableSet]
    rfl
  have hSZ'_indep : IndepFun (fun p : ((Fin n → Z) × Ξ) × Z ↦ (p.1.1, p.1.2))
      (fun p : ((Fin n → Z) × Ξ) × Z ↦ p.2) P :=
    indepFun_prod measurable_id measurable_id
  exact abs_expected_generalizationError_le_of_uniformStability hn
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int h_emp_int

/-- Product-measure specialization of
`PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability` on
`(Fin (n + 1) → Z) × Ξ` with `(Measure.pi (fun _ ↦ D)).prod ν`, using the first `n` coordinates as
the training sample and coordinate `Fin.last n` as the independent ghost sample. -/
theorem abs_expected_generalizationError_le_of_uniformStability_pi_succ {Z Ξ W : Type*}
    [MeasurableSpace Z] [MeasurableSpace Ξ]
    {D : Measure Z} {ν : Measure Ξ} [IsProbabilityMeasure D] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun q : (Fin (n + 1) → Z) × Ξ ↦
      loss (q.1 (Fin.last n)) (Alg (fun i : Fin n ↦ q.1 i.castSucc) q.2))
      ((Measure.pi (fun _ : Fin (n + 1) ↦ D)).prod ν))
    (h_emp_int : ∀ i : Fin n,
      Integrable (fun q : (Fin (n + 1) → Z) × Ξ ↦
        loss (q.1 i.castSucc) (Alg (fun j : Fin n ↦ q.1 j.castSucc) q.2))
        ((Measure.pi (fun _ : Fin (n + 1) ↦ D)).prod ν)) :
    |∫ q : (Fin (n + 1) → Z) × Ξ,
        populationRisk D loss (Alg (fun i : Fin n ↦ q.1 i.castSucc) q.2) -
          empiricalRisk loss (fun i : Fin n ↦ q.1 i.castSucc)
            (Alg (fun i : Fin n ↦ q.1 i.castSucc) q.2)
        ∂((Measure.pi (fun _ : Fin (n + 1) ↦ D)).prod ν)| ≤
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ q : (Fin (n + 1) → Z) × Ξ,
          |loss (q.1 i.castSucc)
              (Alg (replaceCoord (fun j : Fin n ↦ q.1 j.castSucc) i (q.1 (Fin.last n))) q.2) -
            loss (q.1 i.castSucc) (Alg (fun j : Fin n ↦ q.1 j.castSucc) q.2)|
          ∂((Measure.pi (fun _ : Fin (n + 1) ↦ D)).prod ν) := by
  set M : Measure (Fin (n + 1) → Z) := Measure.pi (fun _ : Fin (n + 1) ↦ D)
  have hM_prob : IsProbabilityMeasure M := by
    dsimp [M]
    infer_instance
  set P : Measure ((Fin (n + 1) → Z) × Ξ) := M.prod ν
  let S₀ : (Fin (n + 1) → Z) → Fin n → Z := fun z i ↦ z i.castSucc
  let S : (Fin (n + 1) → Z) × Ξ → Fin n → Z := fun q i ↦ S₀ q.1 i
  let Z' : (Fin (n + 1) → Z) × Ξ → Z := fun q ↦ q.1 (Fin.last n)
  have hS₀_meas : Measurable S₀ :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc
  have hS_meas : Measurable S := hS₀_meas.comp measurable_fst
  have hZ'_meas : Measurable Z' := (measurable_pi_apply (Fin.last n)).comp measurable_fst
  have hcoord_indep : iIndepFun (fun k (q : (Fin (n + 1) → Z) × Ξ) ↦ q.1 k) P := by
    have hpi : iIndepFun (fun k (z : Fin (n + 1) → Z) ↦ z k) M :=
      iIndepFun_pi (fun _ ↦ aemeasurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    intro T sets hsets
    have hpre_inter :
        (⋂ k ∈ T, (fun q : (Fin (n + 1) → Z) × Ξ ↦ q.1 k) ⁻¹' sets k) =
          Prod.fst ⁻¹' (⋂ k ∈ T, (fun z : (Fin (n + 1) → Z) ↦ z k) ⁻¹' sets k) := by
      ext q
      simp
    have hlhs :
        P (Prod.fst ⁻¹' ⋂ k ∈ T, (fun z : Fin (n + 1) → Z ↦ z k) ⁻¹' sets k) =
        M (⋂ k ∈ T, (fun z : Fin (n + 1) → Z ↦ z k) ⁻¹' sets k) :=
      (measurePreserving_fst (μ := M) (ν := ν)).measure_preimage
        (.biInter T.countable_toSet fun k hk ↦
          ((measurable_pi_apply k) (hsets k hk)).nullMeasurableSet)
    have hpi_T :
        M (⋂ k ∈ T, (fun z : (Fin (n + 1) → Z) ↦ z k) ⁻¹' sets k) =
          ∏ k ∈ T, M ((fun z : (Fin (n + 1) → Z) ↦ z k) ⁻¹' sets k) :=
      hpi T hsets
    rw [hpre_inter, hlhs, hpi_T]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact ((measurePreserving_fst (μ := M) (ν := ν)).measure_preimage
      ((measurable_pi_apply k) (hsets k hk)).nullMeasurableSet).symm
  have hS_indep : iIndepFun (fun i q ↦ S q i) P :=
    hcoord_indep.precomp (Fin.castSucc_injective n)
  have hS_law : ∀ i : Fin n, HasLaw (fun q ↦ S q i) D P := fun i ↦
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ D) i.castSucc).comp_hasLaw
      (measurePreserving_fst (μ := M) (ν := ν)).hasLaw
  have hZ'_law : HasLaw Z' D P :=
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ D) (Fin.last n)).comp_hasLaw
      (measurePreserving_fst (μ := M) (ν := ν)).hasLaw
  have hSξ_indep : IndepFun S (fun q : (Fin (n + 1) → Z) × Ξ ↦ q.2) P :=
    (indepFun_prod measurable_id measurable_id).comp hS₀_meas measurable_id
  have hSZ'_indep : IndepFun (fun q : (Fin (n + 1) → Z) × Ξ ↦ (S q, q.2)) Z' P := by
    set eSucc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) (Fin.last n)
    have heSucc : MeasurePreserving eSucc M (D.prod (Measure.pi fun _ : Fin n ↦ D)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ D) (Fin.last n)
    set φ : (Fin (n + 1) → Z) × Ξ ≃ᵐ ((Fin n → Z) × Ξ) × Z :=
      (eSucc.prodCongr (MeasurableEquiv.refl Ξ)).trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Ξ)).trans
          (MeasurableEquiv.prodAssoc.trans
            ((MeasurableEquiv.refl (Fin n → Z)).prodCongr MeasurableEquiv.prodComm |>.trans
              MeasurableEquiv.prodAssoc.symm)))
    have hφ_eq : ∀ q : (Fin (n + 1) → Z) × Ξ, φ q = ((S q, q.2), Z' q) := by
      intro q
      change (((fun j ↦ (eSucc q.1).2 j), q.2), (eSucc q.1).1) = ((S q, q.2), Z' q)
      simp [eSucc, S, S₀, Z', Fin.init_def]
    set M' : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n ↦ D)
    have : IsProbabilityMeasure M' := by
      dsimp [M']
      infer_instance
    have hφ_mp : MeasurePreserving φ P ((M'.prod ν).prod D) := by
      have h1 : MeasurePreserving (eSucc.prodCongr (MeasurableEquiv.refl Ξ))
          (M.prod ν) ((D.prod M').prod ν) :=
        heSucc.prod (MeasurePreserving.id ν)
      have h2 : MeasurePreserving
          ((MeasurableEquiv.prodComm : Z × (Fin n → Z) ≃ᵐ _).prodCongr
            (MeasurableEquiv.refl Ξ))
          ((D.prod M').prod ν) ((M'.prod D).prod ν) :=
        Measure.measurePreserving_swap.prod (MeasurePreserving.id ν)
      have h3 : MeasurePreserving
          (MeasurableEquiv.prodAssoc : ((Fin n → Z) × Z) × Ξ ≃ᵐ _)
          ((M'.prod D).prod ν) (M'.prod (D.prod ν)) :=
        measurePreserving_prodAssoc M' D ν
      have h4 : MeasurePreserving
          ((MeasurableEquiv.refl (Fin n → Z)).prodCongr
            (MeasurableEquiv.prodComm : Z × Ξ ≃ᵐ Ξ × Z))
          (M'.prod (D.prod ν)) (M'.prod (ν.prod D)) :=
        (MeasurePreserving.id M').prod Measure.measurePreserving_swap
      have h5 : MeasurePreserving
          (MeasurableEquiv.prodAssoc.symm : (Fin n → Z) × (Ξ × Z) ≃ᵐ _)
          (M'.prod (ν.prod D)) ((M'.prod ν).prod D) :=
        (measurePreserving_prodAssoc M' ν D).symm
      exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hS_meas.prodMk measurable_snd).aemeasurable hZ'_meas.aemeasurable).2 ?_
    have hmap_tot : P.map (fun q ↦ ((S q, q.2), Z' q)) = (M'.prod ν).prod D := by
      simp_rw [← hφ_eq]
      exact hφ_mp.map_eq
    have hmap_fst : P.map (fun q ↦ (S q, q.2)) = M'.prod ν := by
      have hcomp_fst : (fun q : (Fin (n + 1) → Z) × Ξ ↦ (S q, q.2)) = Prod.fst ∘ φ := by
        ext q <;> simp [hφ_eq]
      rw [hcomp_fst, ← Measure.map_map measurable_fst φ.measurable, hφ_mp.map_eq,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [hmap_tot, hmap_fst, hZ'_law.map_eq]
  exact abs_expected_generalizationError_le_of_uniformStability hn hS_meas measurable_snd
    hZ'_meas hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int h_emp_int

/-- **Parameter-Lipschitz stability generalization bound:** if `w ↦ loss z w` is uniformly
`L`-Lipschitz for all `z : Z`, then the expected generalization error is bounded by `L` times the
average expected leave-one-out parameter sensitivity
`‖Alg S ξ - Alg (replaceCoord S i Z') ξ‖`. -/
theorem abs_expected_generalizationError_le_of_lipschitz_paramStability
    {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ] [NormedAddCommGroup W]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ)
    (h_emp_int : ∀ i : Fin n, Integrable (fun ω ↦ loss (S ω i) (Alg (S ω) (ξ ω))) μ)
    {L : ℝ} (hL : ∀ z w₁ w₂, |loss z w₁ - loss z w₂| ≤ L * ‖w₁ - w₂‖)
    (h_norm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖) μ) :
    |∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) -
        empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ| ≤
      L * ((1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂μ) := by
  have hunif := abs_expected_generalizationError_le_of_uniformStability hn hS_meas hξ_meas
    hZ'_meas hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int h_emp_int
  obtain ⟨_, hrep_int⟩ := integrable_replaceCoord_loss hn hS_meas hξ_meas hZ'_meas
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int
  have hbound :
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ ω, |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
          loss (S ω i) (Alg (S ω) (ξ ω))| ∂μ ≤
        L * ((1 / (n : ℝ)) * ∑ i : Fin n,
          ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂μ) := by
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ L]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hΔ_int : Integrable
        (fun ω ↦ |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
          loss (S ω i) (Alg (S ω) (ξ ω))|) μ :=
      ((hrep_int i).sub (h_emp_int i)).abs
    have hmono := integral_mono hΔ_int ((h_norm_int i).const_mul L) fun ω ↦
      (hL (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) (Alg (S ω) (ξ ω))).trans_eq
        (by rw [norm_sub_rev])
    simpa only [integral_const_mul] using hmono
  exact hunif.trans hbound

/-- **Conditional event-splitting generalization bound (Hardt et al. Lemma 3.11):** if `loss` is
both `L`-Lipschitz in parameters and has `B`-bounded differences (`|loss z w₁ - loss z w₂| ≤ B`),
then splitting each coordinate `i : Fin n` over a measurable good event `E i` and its complement
`(E i)ᶜ` bounds the expected generalization error by
`L * ((1 / n) * ∑ i, μ.real (E i) * ∫ ω, ‖Alg S ξ - Alg (replaceCoord S i Z') ξ‖ ∂(μ[|E i]))`
plus `B * ((1 / n) * ∑ i, μ.real (E i)ᶜ)`. -/
theorem abs_expected_generalizationError_le_of_event_split
    {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ] [NormedAddCommGroup W]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ)
    (h_emp_int : ∀ i : Fin n, Integrable (fun ω ↦ loss (S ω i) (Alg (S ω) (ξ ω))) μ)
    {L B : ℝ} (hL : ∀ z w₁ w₂, |loss z w₁ - loss z w₂| ≤ L * ‖w₁ - w₂‖)
    (hB : ∀ z w₁ w₂, |loss z w₁ - loss z w₂| ≤ B)
    (E : Fin n → Set Ω) (hE : ∀ i : Fin n, MeasurableSet (E i))
    (h_norm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖) μ) :
    |∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) -
        empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ| ≤
      L * ((1 / (n : ℝ)) * ∑ i : Fin n, (μ.real (E i)) *
        ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂(μ[|E i])) +
      B * ((1 / (n : ℝ)) * ∑ i : Fin n, μ.real (E i)ᶜ) := by
  have hunif := abs_expected_generalizationError_le_of_uniformStability hn hS_meas hξ_meas
    hZ'_meas hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int h_emp_int
  obtain ⟨_, hrep_int⟩ := integrable_replaceCoord_loss hn hS_meas hξ_meas hZ'_meas
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int
  have hcoord : ∀ i : Fin n,
      ∫ ω, |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
        loss (S ω i) (Alg (S ω) (ξ ω))| ∂μ ≤
        L * ((μ.real (E i)) *
          ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂(μ[|E i])) +
        B * μ.real (E i)ᶜ := by
    intro i
    set Δ : Ω → ℝ := fun ω ↦
      |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
        loss (S ω i) (Alg (S ω) (ξ ω))|
    set N : Ω → ℝ := fun ω ↦
      ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖
    have hΔ_int : Integrable Δ μ := ((hrep_int i).sub (h_emp_int i)).abs
    have hsplit : ∫ ω, Δ ω ∂μ = (∫ ω in E i, Δ ω ∂μ) + (∫ ω in (E i)ᶜ, Δ ω ∂μ) :=
      (integral_add_compl (hE i) hΔ_int).symm
    have hgood : ∫ ω in E i, Δ ω ∂μ ≤ L * ((μ.real (E i)) * ∫ ω, N ω ∂(μ[|E i])) := by
      have hmono : ∫ ω in E i, Δ ω ∂μ ≤ ∫ ω in E i, L * N ω ∂μ :=
        setIntegral_mono_on hΔ_int.integrableOn ((h_norm_int i).const_mul L).integrableOn
          (hE i) fun ω _ ↦
            (hL (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) (Alg (S ω) (ξ ω))).trans_eq
              (by rw [norm_sub_rev])
      have hcond : ∫ ω in E i, N ω ∂μ = (μ.real (E i)) * ∫ ω, N ω ∂(μ[|E i]) := by
        rw [ProbabilityTheory.cond, integral_smul_measure]
        by_cases h0 : μ (E i) = 0
        · simp [h0, Measure.restrict_eq_zero.2 h0]
        · have htop : μ (E i) ≠ ⊤ := measure_ne_top μ (E i)
          have hr0 : μ.real (E i) ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩
          rw [ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hr0, one_mul]
      rw [integral_const_mul] at hmono
      rwa [hcond] at hmono
    have hbad : ∫ ω in (E i)ᶜ, Δ ω ∂μ ≤ B * μ.real (E i)ᶜ := by
      have hmono : ∫ ω in (E i)ᶜ, Δ ω ∂μ ≤ ∫ _ in (E i)ᶜ, B ∂μ :=
        setIntegral_mono_on hΔ_int.integrableOn integrableOn_const (hE i).compl
          fun ω _ ↦ hB (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) (Alg (S ω) (ξ ω))
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    rw [hsplit]
    exact add_le_add hgood hbad
  have hsum :
      (1 / (n : ℝ)) * ∑ i : Fin n,
        ∫ ω, |loss (S ω i) (Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)) -
          loss (S ω i) (Alg (S ω) (ξ ω))| ∂μ ≤
        L * ((1 / (n : ℝ)) * ∑ i : Fin n, (μ.real (E i)) *
          ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂(μ[|E i])) +
        B * ((1 / (n : ℝ)) * ∑ i : Fin n, μ.real (E i)ᶜ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Finset.sum_add_distrib, mul_add] at h1
    refine h1.trans_eq ?_
    congr 1
    · rw [← Finset.mul_sum, mul_left_comm]
    · rw [← Finset.mul_sum, mul_left_comm]
  exact hunif.trans hsum

/-- Event-splitting generalization bound for `[0, B]`-bounded losses (`0 ≤ loss z w ≤ B`). -/
theorem abs_expected_generalizationError_le_of_event_split_of_nonneg_le
    {Ω Z Ξ W : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Ξ] [NormedAddCommGroup W]
    {μ : Measure Ω} {D : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {S : Ω → Fin n → Z} {ξ : Ω → Ξ} {Z' : Ω → Z}
    (hS_meas : Measurable S) (hξ_meas : Measurable ξ) (hZ'_meas : Measurable Z')
    (hS_indep : iIndepFun (fun i ω ↦ S ω i) μ)
    (hS_law : ∀ i : Fin n, HasLaw (fun ω ↦ S ω i) D μ)
    (hZ'_law : HasLaw Z' D μ)
    (hSξ_indep : IndepFun S ξ μ)
    (hSZ'_indep : IndepFun (fun ω ↦ (S ω, ξ ω)) Z' μ)
    {Alg : (Fin n → Z) → Ξ → W} {loss : Z → W → ℝ}
    (h_meas : Measurable (fun p : ((Fin n → Z) × Ξ) × Z ↦ loss p.2 (Alg p.1.1 p.1.2)))
    (h_int : Integrable (fun ω ↦ loss (Z' ω) (Alg (S ω) (ξ ω))) μ)
    (h_emp_int : ∀ i : Fin n, Integrable (fun ω ↦ loss (S ω i) (Alg (S ω) (ξ ω))) μ)
    {L B : ℝ} (hL : ∀ z w₁ w₂, |loss z w₁ - loss z w₂| ≤ L * ‖w₁ - w₂‖)
    (hB : ∀ z w, 0 ≤ loss z w ∧ loss z w ≤ B)
    (E : Fin n → Set Ω) (hE : ∀ i : Fin n, MeasurableSet (E i))
    (h_norm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖) μ) :
    |∫ ω, populationRisk D loss (Alg (S ω) (ξ ω)) -
        empiricalRisk loss (S ω) (Alg (S ω) (ξ ω)) ∂μ| ≤
      L * ((1 / (n : ℝ)) * ∑ i : Fin n, (μ.real (E i)) *
        ∫ ω, ‖Alg (S ω) (ξ ω) - Alg (replaceCoord (S ω) i (Z' ω)) (ξ ω)‖ ∂(μ[|E i])) +
      B * ((1 / (n : ℝ)) * ∑ i : Fin n, μ.real (E i)ᶜ) := by
  refine abs_expected_generalizationError_le_of_event_split hn hS_meas hξ_meas hZ'_meas
    hS_indep hS_law hZ'_law hSξ_indep hSZ'_indep h_meas h_int h_emp_int hL ?_ E hE h_norm_int
  intro z w₁ w₂
  exact abs_sub_le_of_nonneg_of_le (hB z w₁).1 (hB z w₁).2 (hB z w₂).1 (hB z w₂).2

end RiskAndStability

section GradientStepStability

/-! ### Gradient-step expansivity and convex nonexpansiveness -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Euclidean gradient descent step `w - α • g w` with step size `α` and direction `g w`. -/
@[expose] def gradStep (α : ℝ) (g : E → E) (w : E) : E :=
  w - α • g w

/-- Defining equation for `PaperLib.Optimization.gradStep`. -/
theorem gradStep_def (α : ℝ) (g : E → E) (w : E) :
    gradStep α g w = w - α • g w := rfl

/-- Pointwise evaluation of `PaperLib.Optimization.gradStep`. -/
@[grind =]
theorem gradStep_apply (α : ℝ) (g : E → E) (w : E) :
    gradStep α g w = w - α • g w := rfl

/-- **Smooth gradient-step expansivity (Hardt et al. Lemma 2.4):** for any `β`-smooth potential
`f` with gradient `g` (`TauCeti.HasLipschitzGrad β f g`) and step size `α ≥ 0`, the gradient step
is `(1 + α * β)`-expansive: `‖gradStep α g w - gradStep α g w'‖ ≤ (1 + α * β) * ‖w - w'‖`. -/
theorem norm_gradStep_sub_le_of_hasLipschitzGrad {β α : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad β f g) (hα : 0 ≤ α) (w w' : E) :
    ‖gradStep α g w - gradStep α g w'‖ ≤ (1 + α * β) * ‖w - w'‖ := by
  have hsub : gradStep α g w - gradStep α g w' = (w - w') - α • (g w - g w') := by
    simp only [gradStep_apply, smul_sub]
    abel
  rw [hsub]
  calc
    ‖(w - w') - α • (g w - g w')‖ ≤ ‖w - w'‖ + ‖α • (g w - g w')‖ := norm_sub_le _ _
    _ = ‖w - w'‖ + α * ‖g w - g w'‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
    _ ≤ ‖w - w'‖ + α * (β * ‖w - w'‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (hsmooth.lipschitz w w') hα) _
    _ = (1 + α * β) * ‖w - w'‖ := by ring

/-- **Two-oracle gradient-step expansivity:** for a `β`-smooth potential `f` with gradient `g`
and any perturbed direction field `g'`,
`‖gradStep α g w - gradStep α g' w'‖ ≤ (1 + α * β) * ‖w - w'‖ + α * ‖g w' - g' w'‖`
for all `α ≥ 0`. -/
theorem norm_gradStep_sub_diff_le_of_hasLipschitzGrad {β α : ℝ} {f : E → ℝ} {g g' : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad β f g) (hα : 0 ≤ α) (w w' : E) :
    ‖gradStep α g w - gradStep α g' w'‖ ≤
      (1 + α * β) * ‖w - w'‖ + α * ‖g w' - g' w'‖ := by
  have hsplit : gradStep α g w - gradStep α g' w' =
      (gradStep α g w - gradStep α g w') + (gradStep α g w' - gradStep α g' w') := by
    abel
  have hdiff : gradStep α g w' - gradStep α g' w' = (-α) • (g w' - g' w') := by
    simp only [gradStep_apply, neg_smul, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add (norm_gradStep_sub_le_of_hasLipschitzGrad hsmooth hα w w') ?_
  rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hα]

/-- **Bounded-gradient two-step bound (Hardt et al. Lemma 3.3):** under `β`-smoothness of `(f, g)`
and `α ≥ 0`,
`‖gradStep α g w - gradStep α g' w'‖ ≤ (1 + α * β) * ‖w - w'‖ + α * (‖g w'‖ + ‖g' w'‖)`. -/
theorem norm_gradStep_sub_diff_le_add_norms_of_hasLipschitzGrad {β α : ℝ} {f : E → ℝ}
    {g g' : E → E} (hsmooth : TauCeti.HasLipschitzGrad β f g) (hα : 0 ≤ α) (w w' : E) :
    ‖gradStep α g w - gradStep α g' w'‖ ≤
      (1 + α * β) * ‖w - w'‖ + α * (‖g w'‖ + ‖g' w'‖) := by
  refine (norm_gradStep_sub_diff_le_of_hasLipschitzGrad hsmooth hα w w').trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_sub_le (g w') (g' w')) hα) _

/-- **Convex gradient-step nonexpansiveness (Hardt et al. Lemma 3.6):** when `f` is convex on
`Set.univ` with `β`-Lipschitz gradient `g` (`TauCeti.HasLipschitzGrad β f g`), `0 ≤ α`, and
`α * β ≤ 2`, the gradient step is nonexpansive: `‖gradStep α g w - gradStep α g w'‖ ≤ ‖w - w'‖`. -/
theorem norm_gradStep_sub_le_of_convexOn_of_hasLipschitzGrad {β α : ℝ} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad β f g)
    (hα : 0 ≤ α) (hαβ : α * β ≤ 2) (w w' : E) :
    ‖gradStep α g w - gradStep α g w'‖ ≤ ‖w - w'‖ := by
  rcases hsmooth.nonneg.eq_or_lt with hβ0 | hβpos
  · have hg : g w = g w' := by
      have hlip := hsmooth.lipschitz w w'
      rw [← hβ0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
      exact hlip
    have hsub : gradStep α g w - gradStep α g w' = w - w' := by
      simp only [gradStep_apply, hg]
      abel
    rw [hsub]
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hβpos hf
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq w w'
    have hin_nn : 0 ≤ ⟪g w - g w', w - w'⟫_ℝ := by
      have hmul_nn : 0 ≤ β * ⟪g w - g w', w - w'⟫_ℝ := (sq_nonneg _).trans hbh
      exact nonneg_of_mul_nonneg_right hmul_nn hβpos
    have hstep_eq : gradStep α g w - gradStep α g w' = (w - w') - α • (g w - g w') := by
      simp only [gradStep_apply, smul_sub]
      abel
    have hexp : ‖gradStep α g w - gradStep α g w'‖ ^ 2 =
        ‖w - w'‖ ^ 2 - 2 * α * ⟪g w - g w', w - w'⟫_ℝ + α ^ 2 * ‖g w - g w'‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hquad : α ^ 2 * ‖g w - g w'‖ ^ 2 ≤ α ^ 2 * (β * ⟪g w - g w', w - w'⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hbh (sq_nonneg α)
    have hdiss : 0 ≤ α * (2 - α * β) * ⟪g w - g w', w - w'⟫_ℝ :=
      mul_nonneg (mul_nonneg hα (sub_nonneg.2 hαβ)) hin_nn
    have hsq : ‖gradStep α g w - gradStep α g w'‖ ^ 2 ≤ ‖w - w'‖ ^ 2 := by
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- **Convex two-oracle gradient-step bound:** when `f` is convex on `Set.univ` with `β`-Lipschitz
gradient `g`, `0 ≤ α`, and `α * β ≤ 2`, for any direction field `g'`,
`‖gradStep α g w - gradStep α g' w'‖ ≤ ‖w - w'‖ + α * ‖g w' - g' w'‖`. -/
theorem norm_gradStep_sub_diff_le_of_convexOn_of_hasLipschitzGrad {β α : ℝ} {f : E → ℝ}
    {g g' : E → E} (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad β f g)
    (hα : 0 ≤ α) (hαβ : α * β ≤ 2) (w w' : E) :
    ‖gradStep α g w - gradStep α g' w'‖ ≤ ‖w - w'‖ + α * ‖g w' - g' w'‖ := by
  have hsplit : gradStep α g w - gradStep α g' w' =
      (gradStep α g w - gradStep α g w') + (gradStep α g w' - gradStep α g' w') := by
    abel
  have hdiff : gradStep α g w' - gradStep α g' w' = (-α) • (g w' - g' w') := by
    simp only [gradStep_apply, neg_smul, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add
    (norm_gradStep_sub_le_of_convexOn_of_hasLipschitzGrad hf hsmooth hα hαβ w w') ?_
  rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hα]

end GradientStepStability

section MiniBatchSampling

/-! ### Uniform mini-batch sampling combinatorics and hit multiplicities -/

/-- Number of mini-batch slots `k : Fin m` in a selection map `σ : Fin m → Fin n` that query
sample index `iStar : Fin n`. -/
@[expose] def batchHitCount {m n : ℕ} (σ : Fin m → Fin n) (iStar : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ σ k = iStar).card

/-- Defining equation for `PaperLib.Optimization.batchHitCount`. -/
theorem batchHitCount_def {m n : ℕ} (σ : Fin m → Fin n) (iStar : Fin n) :
    batchHitCount σ iStar = (Finset.univ.filter fun k : Fin m ↦ σ k = iStar).card := rfl

/-- Evaluation of `PaperLib.Optimization.batchHitCount`. -/
@[grind =]
theorem batchHitCount_apply {m n : ℕ} (σ : Fin m → Fin n) (iStar : Fin n) :
    batchHitCount σ iStar = (Finset.univ.filter fun k : Fin m ↦ σ k = iStar).card := rfl

/-- Any injective selection `σ : Fin m → Fin n` hits a given sample `iStar : Fin n` at most
once. -/
theorem batchHitCount_le_one_of_injective {m n : ℕ} {σ : Fin m → Fin n}
    (hσ : Function.Injective σ) (iStar : Fin n) :
    batchHitCount σ iStar ≤ 1 := by
  rw [batchHitCount_apply, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hσ (ha.trans hb.symm)

/-- Without-replacement mini-batch embedding `σ : Fin m ↪ Fin n` hits `iStar` at most once. -/
theorem batchHitCount_embedding_le_one {m n : ℕ} (σ : Fin m ↪ Fin n) (iStar : Fin n) :
    batchHitCount σ iStar ≤ 1 :=
  batchHitCount_le_one_of_injective σ.injective iStar

/-- If `iStar ∈ Set.range σ` for an embedding `σ : Fin m ↪ Fin n`, there exists a unique batch
slot `kStar : Fin m` with `σ kStar = iStar`. -/
theorem unique_pos_of_mem_range_embedding {m n : ℕ} (σ : Fin m ↪ Fin n) {iStar : Fin n}
    (hi : iStar ∈ Set.range σ) :
    ∃! kStar : Fin m, σ kStar = iStar := by
  obtain ⟨kStar, hkStar⟩ := hi
  exact ⟨kStar, hkStar, fun k hk ↦ σ.injective (hk.trans hkStar.symm)⟩

/-- Exact inclusion count for without-replacement mini-batch embeddings `σ : Fin m ↪ Fin n`:
`#{σ : Fin m ↪ Fin n | ∃ k, σ k = iStar} * n = m * Fintype.card (Fin m ↪ Fin n)`. -/
theorem card_filter_mem_range_embedding (m n : ℕ) (iStar : Fin n) :
    (Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = iStar).card * n =
      m * Fintype.card (Fin m ↪ Fin n) := by
  classical
  have hsymm : ∀ j : Fin n,
      (Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = j).card =
        (Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = iStar).card := by
    intro j
    refine Finset.card_bij
      (fun σ _ ↦ σ.trans (Equiv.swap iStar j).toEmbedding) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      obtain ⟨k, hk⟩ := hσ
      exact ⟨k, by simp [hk]⟩
    · intro σ₁ _ σ₂ _ h
      exact DFunLike.ext σ₁ σ₂ fun k ↦ (Equiv.swap iStar j).injective (DFunLike.congr_fun h k)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      obtain ⟨k, hk⟩ := hτ
      refine ⟨τ.trans (Equiv.swap iStar j).toEmbedding, ⟨k, ?_⟩, ?_⟩
      · simp [hk]
      · exact DFunLike.ext _ _ fun x ↦ by simp
  have hsum_j :
      ∑ j : Fin n, (Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = j).card =
        (Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = iStar).card * n := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hsymm j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hsum_j]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Fin m ↪ Fin n,
      (∑ j : Fin n, if ∃ k : Fin m, σ k = j then 1 else 0) = m := by
    intro σ
    have hiff : ∀ j : Fin n, (∃ k : Fin m, σ k = j) ↔ j ∈ Finset.univ.image σ := by
      intro j
      simp [eq_comm]
    simp_rw [hiff, ← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ∈ Finset.univ.image σ) =
        Finset.univ.image σ := by
      ext j
      simp
    rw [hfilt, Finset.card_image_of_injective Finset.univ σ.injective, Finset.card_univ,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun σ _ ↦ hinner σ), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- Total hit multiplicity of sample `iStar : Fin n` summed over all with-replacement
mini-batch tuples `σ : Fin m → Fin n` equals `m * n ^ (m - 1)`. -/
theorem sum_batchHitCount_finFun (m n : ℕ) (iStar : Fin n) :
    ∑ σ : Fin m → Fin n, batchHitCount σ iStar = m * n ^ (m - 1) := by
  classical
  cases m with
  | zero =>
    simp [batchHitCount_apply]
  | succ k =>
    simp only [batchHitCount_apply, Finset.card_filter]
    rw [Finset.sum_comm]
    have hslot : ∀ pos : Fin (k + 1),
        (∑ σ : Fin (k + 1) → Fin n, if σ pos = iStar then 1 else 0) = n ^ k := by
      intro pos
      rw [← Finset.card_filter]
      have hcard : (Finset.univ.filter fun σ : Fin (k + 1) → Fin n ↦ σ pos = iStar).card =
          Fintype.card (Fin k → Fin n) := by
        refine Finset.card_bij (fun σ _ j ↦ σ (pos.succAbove j)) ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro σ₁ hσ₁ σ₂ hσ₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
          have h1 : σ₁ = Fin.insertNth pos iStar (fun j ↦ σ₁ (pos.succAbove j)) :=
            Fin.eq_insertNth_iff.2 ⟨hσ₁, rfl⟩
          have h2 : σ₂ = Fin.insertNth pos iStar (fun j ↦ σ₂ (pos.succAbove j)) :=
            Fin.eq_insertNth_iff.2 ⟨hσ₂, rfl⟩
          rw [h1, h2]
          congr 1
        · intro τ _
          refine ⟨Fin.insertNth pos iStar τ, ?_, ?_⟩
          · simp
          · ext j
            simp
      rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun pos _ ↦ hslot pos), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    simp

/-- Average hit multiplicity of sample `iStar : Fin n` over uniformly random with-replacement
tuples `σ : Fin m → Fin n` equals `(m : ℝ) / n` (for `1 ≤ n`). -/
theorem mean_batchHitCount_finFun (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (iStar : Fin n) :
    (∑ σ : Fin m → Fin n, (batchHitCount σ iStar : ℝ)) /
      (Fintype.card (Fin m → Fin n) : ℝ) = (m : ℝ) / (n : ℝ) := by
  have hsum : ∑ σ : Fin m → Fin n, (batchHitCount σ iStar : ℝ) =
      ((m * n ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_batchHitCount_finFun m n iStar
  rw [hsum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  cases m with
  | zero =>
    simp
  | succ k =>
    push_cast
    rw [pow_succ']
    field_simp

/-- Number of with-replacement mini-batch tuples `σ : Fin m → Fin n` that contain `iStar` at
least once equals `n ^ m - (n - 1) ^ m`. -/
theorem card_filter_hit_pos_finFun (m n : ℕ) (iStar : Fin n) :
    (Finset.univ.filter fun σ : Fin m → Fin n ↦ ∃ k, σ k = iStar).card =
      n ^ m - (n - 1) ^ m := by
  classical
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos iStar).ne'
  have hcompl :
      (Finset.univ.filter fun σ : Fin m → Fin (n' + 1) ↦ ∃ k, σ k = iStar).card +
        (Finset.univ.filter fun σ : Fin m → Fin (n' + 1) ↦ ¬ ∃ k, σ k = iStar).card =
        (n' + 1) ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hmiss :
      (Finset.univ.filter fun σ : Fin m → Fin (n' + 1) ↦ ¬ ∃ k, σ k = iStar).card =
        n' ^ m := by
    have hbij :
        (Finset.univ.filter fun σ : Fin m → Fin (n' + 1) ↦ ¬ ∃ k, σ k = iStar).card =
          Fintype.card (Fin m → Fin n') := by
      refine (Finset.card_bij (fun τ _ k ↦ iStar.succAbove (τ k)) ?_ ?_ ?_).symm
      · intro τ _
        simp only [Finset.mem_filter, Finset.mem_univ, not_exists, true_and]
        intro k
        exact Fin.succAbove_ne iStar (τ k)
      · intro τ₁ _ τ₂ _ h
        exact funext fun k ↦ Fin.succAbove_right_injective (congr_fun h k)
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, not_exists, true_and] at hσ
        have hmem : ∀ k : Fin m, σ k ∈ Set.range iStar.succAbove := by
          intro k
          rw [Fin.range_succAbove iStar, Set.mem_compl_singleton_iff]
          exact hσ k
        choose τ hτ using hmem
        exact ⟨τ, Finset.mem_univ τ, funext hτ⟩
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hmiss] at hcompl
  simpa only [Nat.succ_sub_one] using Nat.eq_sub_of_add_eq hcompl

/-- For `2 ≤ m` and `1 ≤ n`, there exists a concrete with-replacement tuple `σ : Fin m → Fin n`
hitting sample `0` with multiplicity `m ≥ 2`. -/
theorem exists_finFun_multiplicity_two {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ σ : Fin m → Fin n,
      batchHitCount σ ⟨0, hn⟩ = m ∧ 2 ≤ batchHitCount σ ⟨0, hn⟩ := by
  refine ⟨fun _ ↦ ⟨0, hn⟩, ?_, ?_⟩
  · simp [batchHitCount_apply]
  · simpa [batchHitCount_apply] using hm

/-- Strict inclusion-vs-expectation probability gap for with-replacement mini-batches of size
`m ≥ 2` from `n ≥ 2` samples:
`((n ^ m - (n - 1) ^ m : ℕ) : ℝ) / (n ^ m : ℝ) < (m : ℝ) / n`. -/
theorem prob_hit_pos_finFun_lt_mean {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((n ^ m - (n - 1) ^ m : ℕ) : ℝ) / (n ^ m : ℝ) < (m : ℝ) / (n : ℝ) := by
  have hle : (n - 1) ^ m ≤ n ^ m := Nat.pow_le_pow_left (Nat.sub_le n 1) m
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set p : ℝ := (1 : ℝ) / n
  have hp_pos : 0 < p := one_div_pos.2 hn_pos
  have hp_lt_one : p < 1 := by
    rw [div_lt_one hn_pos]
    exact_mod_cast (by omega : 1 < n)
  have hq_eq : ((n : ℝ) - 1) / n = 1 - p := by
    rw [sub_div, div_self hn_pos.ne']
  have hdiv : ((n : ℝ) ^ m - ((n : ℝ) - 1) ^ m) / (n : ℝ) ^ m = 1 - (1 - p) ^ m := by
    rw [← hq_eq, div_pow, sub_div, div_self hpow_pos.ne']
  have htel : 1 - (1 - p) ^ m = p * ∑ k ∈ Finset.range m, (1 - p) ^ k := by
    have hmul := mul_geom_sum (1 - p) m
    have h1p : (1 - p) - 1 = -p := by ring
    rw [h1p] at hmul
    linarith
  have hsum_lt : ∑ k ∈ Finset.range m, (1 - p) ^ k < m := by
    have hle_each : ∀ k ∈ Finset.range m, (1 - p) ^ k ≤ (1 : ℝ) := fun k _ ↦
      pow_le_one₀ (sub_nonneg.2 hp_lt_one.le) (sub_le_self 1 hp_pos.le)
    have h1_lt : (1 - p) ^ 1 < (1 : ℝ) := by
      simpa only [pow_one] using sub_lt_self (1 : ℝ) hp_pos
    have hmem : 1 ∈ Finset.range m := Finset.mem_range.2 (by omega)
    have hlt := Finset.sum_lt_sum hle_each ⟨1, hmem, h1_lt⟩
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hlt
  rw [hdiv, htel]
  calc
    p * ∑ k ∈ Finset.range m, (1 - p) ^ k < p * m := mul_lt_mul_of_pos_left hsum_lt hp_pos
    _ = (m : ℝ) / n := by simp [p, div_eq_mul_inv, mul_comm]

end MiniBatchSampling

section Witnesses

/-! ### Non-vacuity and sharpness witnesses -/

private lemma e2_e1_ne_e2 :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp at h0

private lemma e2_e1_ne_zero :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp at h0

/-- **Non-vacuity and step-size sharpness on `EuclideanSpace ℝ (Fin 2)` (convex case):**
for `f w = ‖w‖ ^ 2 / 2` (`β = 1`, gradient `g = id`), `f` is convex and `1`-smooth, every
step size `0 ≤ α ≤ 2` makes `gradStep α g` nonexpansive, `α = 2` attains exact equality at
distinct points, and `α = 3 > 2 / β` strictly expands distances. -/
private theorem exists_convex_gradStep_nonexpansive_and_sharp_e2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f : E₂ → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let g : E₂ → E₂ := id
    ConvexOn ℝ Set.univ f ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) f g ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 2 → ∀ w w' : E₂,
        ‖gradStep α g w - gradStep α g w'‖ ≤ ‖w - w'‖) ∧
      ∃ w w' : E₂, w ≠ w' ∧
        ‖gradStep 2 g w - gradStep 2 g w'‖ = ‖w - w'‖ ∧
        ‖w - w'‖ < ‖gradStep 3 g w - gradStep 3 g w'‖ := by
  intro E₂ f g
  have hf_eq : f = fun w : E₂ ↦ (1 : ℝ) / 2 * ‖w‖ ^ 2 := by
    ext w
    ring
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [hf_eq]
    exact strongConvexOn_zero.1
      ((TauCeti.strongConvexOn_half_mul_norm_sq (E := E₂) 1).mono zero_le_one)
  have hf_smooth : TauCeti.HasLipschitzGrad (1 : ℝ) f g :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  refine ⟨hf_conv, hf_smooth, fun α hα0 hα2 w w' ↦ ?_, ?_⟩
  · exact norm_gradStep_sub_le_of_convexOn_of_hasLipschitzGrad hf_conv hf_smooth hα0
      (by linarith) w w'
  · refine ⟨!₂[1, 0], !₂[0, 1], e2_e1_ne_e2, ?_, ?_⟩
    · have hstep : gradStep (2 : ℝ) g !₂[1, 0] - gradStep (2 : ℝ) g !₂[0, 1] =
          -(!₂[1, 0] - !₂[0, 1]) := by
        simp only [gradStep_apply, g, id_eq]
        module
      rw [hstep, norm_neg]
    · have hstep : gradStep (3 : ℝ) g !₂[1, 0] - gradStep (3 : ℝ) g !₂[0, 1] =
          (-2 : ℝ) • (!₂[1, 0] - !₂[0, 1]) := by
        simp only [gradStep_apply, g, id_eq]
        module
      rw [hstep, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
      have hpos : 0 < ‖(!₂[1, 0] : E₂) - !₂[0, 1]‖ :=
        norm_sub_pos_iff.2 e2_e1_ne_e2
      linarith

/-- **Nonconvex strict expansivity witness on `EuclideanSpace ℝ (Fin 2)`:**
for `f w = -(‖w‖ ^ 2 / 2)` (`β = 1`, gradient `g w = -w`), `f` is `1`-smooth, and for every
step size `α > 0` (including `0 < α ≤ 2 / β`), `gradStep α g` attains the exact upper bound
`(1 + α) * ‖w - w'‖ > ‖w - w'‖` at distinct points. -/
private theorem exists_nonconvex_gradStep_strict_expansive_e2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f : E₂ → ℝ := fun w ↦ -(‖w‖ ^ 2 / 2)
    let g : E₂ → E₂ := fun w ↦ -w
    TauCeti.HasLipschitzGrad (1 : ℝ) f g ∧
      ∃ w w' : E₂, w ≠ w' ∧
        ∀ α : ℝ, 0 < α →
          ‖gradStep α g w - gradStep α g w'‖ = (1 + α * 1) * ‖w - w'‖ ∧
          ‖w - w'‖ < ‖gradStep α g w - gradStep α g w'‖ := by
  intro E₂ f g
  have hf_smooth : TauCeti.HasLipschitzGrad (1 : ℝ) f g :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := E₂)).neg
  refine ⟨hf_smooth, !₂[1, 0], (0 : E₂), e2_e1_ne_zero, fun α hα ↦ ?_⟩
  have hpos : 0 < ‖(!₂[1, 0] : E₂) - (0 : E₂)‖ :=
    norm_sub_pos_iff.2 e2_e1_ne_zero
  have hstep : gradStep α g !₂[1, 0] - gradStep α g (0 : E₂) =
      (1 + α) • (!₂[1, 0] - (0 : E₂)) := by
    simp only [gradStep_apply, g, neg_zero, smul_zero, sub_zero, smul_neg, sub_neg_eq_add]
    rw [add_smul, one_smul]
  have hnorm : ‖gradStep α g !₂[1, 0] - gradStep α g (0 : E₂)‖ =
      (1 + α * 1) * ‖(!₂[1, 0] : E₂) - (0 : E₂)‖ := by
    rw [hstep, norm_smul, Real.norm_of_nonneg (by linarith), mul_one]
  exact ⟨hnorm, by nlinarith⟩

/-- **1D real witnesses:** on `ℝ`, `x ↦ x ^ 2 / 2` witnesses convex nonexpansiveness on
`[0, 2]` and strict expansion at `α = 3 > 2`, while `x ↦ -(x ^ 2 / 2)` witnesses strict
expansion for every `α > 0`. -/
private theorem gradStep_real_witnesses :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      ‖gradStep (1 : ℝ) id (2 : ℝ) - gradStep 1 id 0‖ ≤ ‖(2 : ℝ) - 0‖ ∧
      ‖(2 : ℝ) - 0‖ < ‖gradStep (3 : ℝ) id (2 : ℝ) - gradStep 3 id 0‖ ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ -(x ^ 2 / 2)) (fun x : ℝ ↦ -x) ∧
      ‖(2 : ℝ) - 0‖ < ‖gradStep (1 : ℝ) (fun x : ℝ ↦ -x) (2 : ℝ) -
        gradStep 1 (fun x : ℝ ↦ -x) 0‖ := by
  have heq : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 := by
    ext x
    simp [div_eq_inv_mul]
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    rw [heq]
    exact strongConvexOn_zero.1
      ((TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1).mono zero_le_one)
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) id := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hneg_smooth :
      TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ -(x ^ 2 / 2)) (fun x : ℝ ↦ -x) := by
    have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).neg
    have hf_neg : (-fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = fun x : ℝ ↦ -(x ^ 2 / 2) := by
      ext x
      simp
    have hg_neg : (-id : ℝ → ℝ) = fun x : ℝ ↦ -x := rfl
    rwa [hf_neg, hg_neg] at h0
  exact ⟨hconv, hsmooth, by simp only [gradStep_apply]; norm_num,
    by simp only [gradStep_apply]; norm_num, hneg_smooth,
    by simp only [gradStep_apply]; norm_num⟩

/-- **Non-vacuity witness for expected generalization bounds:** on the discrete uniform product
space `((Fin 2 → Fin 2) × Unit) × Fin 2` with uniform probability measure `D` on `Fin 2`,
`loss z w = if z = w then 0 else 1`, and first-coordinate rule `Alg s _ = s 0`, all hypotheses
of `PaperLib.Optimization.abs_expected_generalizationError_le_of_uniformStability_pi` and
`PaperLib.Optimization.abs_expected_generalizationError_le_of_event_split` are jointly
satisfied. -/
private theorem exists_uniformStability_generalization_witness :
    let D : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let ν : Measure Unit := Measure.dirac ()
    let loss : Fin 2 → Fin 2 → ℝ := fun z w ↦ if z = w then 0 else 1
    let Alg : (Fin 2 → Fin 2) → Unit → Fin 2 := fun s _ ↦ s 0
    IsProbabilityMeasure D ∧ IsProbabilityMeasure ν ∧
      |∫ p : ((Fin 2 → Fin 2) × Unit) × Fin 2,
          populationRisk D loss (Alg p.1.1 p.1.2) -
            empiricalRisk loss p.1.1 (Alg p.1.1 p.1.2)
          ∂(((Measure.pi (fun _ : Fin 2 ↦ D)).prod ν).prod D)| ≤
        (1 / (2 : ℝ)) * ∑ i : Fin 2,
          ∫ p : ((Fin 2 → Fin 2) × Unit) × Fin 2,
            |loss (p.1.1 i) (Alg (replaceCoord p.1.1 i p.2) p.1.2) -
              loss (p.1.1 i) (Alg p.1.1 p.1.2)|
            ∂(((Measure.pi (fun _ : Fin 2 ↦ D)).prod ν).prod D) := by
  intro D ν loss Alg
  have hD : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    have hcnt : (Measure.count : Measure (Fin 2)) Set.univ = 2 := by
      simp
    simp [D, hcnt, ENNReal.inv_mul_cancel]
  have hν : IsProbabilityMeasure ν := inferInstance
  have hmeas : Measurable (fun p : ((Fin 2 → Fin 2) × Unit) × Fin 2 ↦
      loss p.2 (Alg p.1.1 p.1.2)) :=
    Measurable.of_discrete
  have hint : Integrable (fun p : ((Fin 2 → Fin 2) × Unit) × Fin 2 ↦
      loss p.2 (Alg p.1.1 p.1.2)) (((Measure.pi (fun _ : Fin 2 ↦ D)).prod ν).prod D) :=
    Integrable.of_finite
  have hemp : ∀ i : Fin 2, Integrable (fun p : ((Fin 2 → Fin 2) × Unit) × Fin 2 ↦
      loss (p.1.1 i) (Alg p.1.1 p.1.2)) (((Measure.pi (fun _ : Fin 2 ↦ D)).prod ν).prod D) :=
    fun _ ↦ Integrable.of_finite
  exact ⟨hD, hν, abs_expected_generalizationError_le_of_uniformStability_pi (by omega : 1 ≤ 2)
    hmeas hint hemp⟩

end Witnesses

end PaperLib.Optimization
