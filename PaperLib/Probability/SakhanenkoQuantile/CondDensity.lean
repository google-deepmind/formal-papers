/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SakhanenkoQuantile.Quantile
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Conditional Quantile Couplings and Smooth Conditional Densities

This module develops two components for dyadic conditional quantile couplings of independent real
random variables:

1. **General conditional quantile transformation and linear reconstruction**: for any Markov kernel
   `κ : Kernel ℝ ℝ` disintegrating `(X₀, T₀)` (in particular `condDistrib T₀ X₀ P'` for arbitrary
   real distributions, discrete or continuous), `ProbabilityTheory.condQuantileMap` transports an
   independent centered Gaussian variable `V₀` given `Y₀` to `U₀` so that `(Y₀, U₀)` has the
   joint law of `(X₀, T₀)`. Combined with Gaussian orthogonality of `N₀ = N₁ + N₂` and
   `V₀ = α₂ * N₁ - α₁ * N₂` and the linear reconstruction maps
   `ProbabilityTheory.linearReconstructLeft` and `ProbabilityTheory.linearReconstructRight`, this
   recovers independent copies `(Y₁, Y₂)` of `(X₁, X₂)` as explicit Borel-measurable functions of
   `(Y₀, N₁, N₂)`.
2. **Explicit smooth conditional density and Markov kernel**: for finite measures `ν₁, ν₂` with
   integrable characteristic functions and `0 < α₁ + α₂`, `ProbabilityTheory.smoothJointDensity`,
   `ProbabilityTheory.smoothMargDensity`, `ProbabilityTheory.smoothCondDensity`, and
   `ProbabilityTheory.smoothCondKernel` give an everywhere-defined atomless Markov kernel whose
   2D composition-product equals the pushforward of `ν₁.prod ν₂` under
   `(x₁, x₂) ↦ (x₁ + x₂, α₂ * x₁ - α₁ * x₂)` and which agrees almost everywhere with
   `condDistrib`.

## Main declarations

* `ProbabilityTheory.condQuantileMap`, `ProbabilityTheory.measurable_condQuantileMap`,
  `ProbabilityTheory.hasLaw_pair_condQuantileMap`,
  `ProbabilityTheory.hasLaw_pair_condQuantileMap_condDistrib`: general conditional quantile
  transformation and joint-law disintegration pushforward.
* `ProbabilityTheory.indepFun_sum_weightedDiff_gaussian`,
  `ProbabilityTheory.indepFun_cond_aux_of_indepFun`: Gaussian orthogonality and independence of
  `N₁ + N₂` (paired with independent auxiliary variables `W`) from `α₂ * N₁ - α₁ * N₂`.
* `ProbabilityTheory.linearReconstructLeft`, `ProbabilityTheory.linearReconstructRight`,
  `ProbabilityTheory.hasLaw_linearReconstruct`,
  `ProbabilityTheory.condQuantile_linearReconstruct`: linear reconstruction of independent summands
  from `(Y₀, U₀)`.
* `ProbabilityTheory.smoothJointDensity`, `ProbabilityTheory.smoothMargDensity`,
  `ProbabilityTheory.smoothCondDensity`, `ProbabilityTheory.smoothCondKernel`: explicit Fourier
  inversion joint, marginal, and conditional densities and atomless Markov kernel.
* `ProbabilityTheory.map_linear_prod_eq_withDensity_smoothJointDensity`,
  `ProbabilityTheory.map_add_prod_eq_withDensity_smoothMargDensity`,
  `ProbabilityTheory.compProd_smoothCondKernel_eq`,
  `ProbabilityTheory.condDistrib_ae_eq_smoothCondKernel`: 2D Fubini change-of-variables, exact
  composition-product identity, and almost-everywhere identification with `condDistrib`.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Complex Filter MeasureTheory Real Set WithLp
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measurable_linearPair (α₁ α₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)) :=
  (measurable_fst.add measurable_snd).prodMk
    ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))

private lemma marginals_and_indepFun_of_hasLaw_prod
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} [IsProbabilityMeasure ν] {X : Ω → α} {Y : Ω → β}
    (h : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P) :
    HasLaw X μ P ∧ HasLaw Y ν P ∧ IndepFun X Y P := by
  have hX : HasLaw X μ P := by
    refine ⟨measurable_fst.comp_aemeasurable h.aemeasurable, ?_⟩
    have h1 : P.map X = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.aemeasurable]; rfl
    rw [h1, h.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
  have hY : HasLaw Y ν P := by
    refine ⟨measurable_snd.comp_aemeasurable h.aemeasurable, ?_⟩
    have h1 : P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.aemeasurable]; rfl
    rw [h1, h.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun X Y P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
    exact h.map_eq
  exact ⟨hX, hY, hind⟩

/-! ### General Conditional Quantile Transformation -/

section CondQuantileMap

/-- General conditional quantile transformation transporting a centered Gaussian variable of
variance `vV` through the fiberwise quantile of a kernel `κ : Kernel ℝ ℝ`:
`condQuantileMap κ vV x₀ v₀ = (κ x₀).quantile (cdf (gaussianReal 0 vV) v₀)`. -/
noncomputable def condQuantileMap (κ : Kernel ℝ ℝ) (vV : ℝ≥0) (x₀ v₀ : ℝ) : ℝ :=
  (κ x₀).quantile (cdf (gaussianReal 0 vV) v₀)

lemma condQuantileMap_def (κ : Kernel ℝ ℝ) (vV : ℝ≥0) (x₀ v₀ : ℝ) :
    condQuantileMap κ vV x₀ v₀ = (κ x₀).quantile (cdf (gaussianReal 0 vV) v₀) := by rfl

/-- Joint Borel measurability of `condQuantileMap κ vV` for any Markov kernel `κ` and nonzero
Gaussian variance `vV ≠ 0`. -/
@[fun_prop]
theorem measurable_condQuantileMap (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {vV : ℝ≥0} (_hvV : vV ≠ 0) :
    Measurable (fun p : ℝ × ℝ ↦ condQuantileMap κ vV p.1 p.2) := by
  have hfam := Measure.measurable_quantile_cdf_family κ κ.measurable
    fun x₀ ↦ IsMarkovKernel.isProbabilityMeasure x₀
  exact hfam.comp (measurable_fst.prodMk
    ((cdf (gaussianReal 0 vV)).mono.measurable.comp measurable_snd))

/-- On each fiber `x₀ : ℝ`, `condQuantileMap κ vV x₀` pushes `gaussianReal 0 vV` (`vV ≠ 0`)
forward to `κ x₀`. -/
theorem map_condQuantileMap_gaussianReal (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {vV : ℝ≥0} (hvV : vV ≠ 0) (x₀ : ℝ) :
    (gaussianReal 0 vV).map (condQuantileMap κ vV x₀) = κ x₀ := by
  have _ : IsProbabilityMeasure (κ x₀) := IsMarkovKernel.isProbabilityMeasure x₀
  exact map_quantile_cdf_gaussianReal (κ x₀) hvV

/-- Exact CDF inversion at `condQuantileMap κ vV x₀ v₀` whenever the fiber measure `κ x₀` is
atomless and `vV ≠ 0`. -/
theorem cdf_condQuantileMap_of_noAtoms (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    {vV : ℝ≥0} (hvV : vV ≠ 0) (x₀ v₀ : ℝ) [NullSingletonClass (κ x₀)] :
    cdf (κ x₀) (condQuantileMap κ vV x₀ v₀) = cdf (gaussianReal 0 vV) v₀ := by
  have _ : IsProbabilityMeasure (κ x₀) := IsMarkovKernel.isProbabilityMeasure x₀
  exact Measure.cdf_quantile_of_noAtoms (κ x₀)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 hvV v₀)
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 hvV v₀)

/-- Core conditional quantile disintegration theorem: if a Markov kernel `κ` satisfies
`(P'.map X₀) ⊗ₘ κ = P'.map (fun ω' ↦ (X₀ ω', T₀ ω'))`, `Y₀` has law `P'.map X₀`, `V₀` has law
`gaussianReal 0 vV` (`vV ≠ 0`), and `Y₀` is independent of `V₀`, then
`(Y₀, condQuantileMap κ vV Y₀ V₀)` has the joint law `P'.map (fun ω' ↦ (X₀ ω', T₀ ω'))`. -/
theorem hasLaw_pair_condQuantileMap
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {X₀ T₀ : Ω' → ℝ} {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : (P'.map X₀) ⊗ₘ κ = P'.map (fun ω' ↦ (X₀ ω', T₀ ω')))
    {Y₀ V₀ : Ω → ℝ} {vV : ℝ≥0} (hvV : vV ≠ 0)
    (hY₀ : HasLaw Y₀ (P'.map X₀) P)
    (hV₀ : HasLaw V₀ (gaussianReal 0 vV) P)
    (hind : IndepFun Y₀ V₀ P) :
    HasLaw (fun ω ↦ (Y₀ ω, condQuantileMap κ vV (Y₀ ω) (V₀ ω)))
      (P'.map (fun ω' ↦ (X₀ ω', T₀ ω'))) P := by
  have _ : IsProbabilityMeasure (P'.map X₀) :=
    hY₀.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hY₀.aemeasurable).mpr inferInstance
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, condQuantileMap κ vV p.1 p.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_condQuantileMap κ hvV)
  have hpair : P.map (fun ω ↦ (Y₀ ω, V₀ ω)) = (P'.map X₀).prod (gaussianReal 0 vV) := by
    rw [hind.map_prod_eq_prod_map_map hY₀.aemeasurable hV₀.aemeasurable, hY₀.map_eq, hV₀.map_eq]
  refine ⟨hF.comp_aemeasurable (hY₀.aemeasurable.prodMk hV₀.aemeasurable), ?_⟩
  have hmapF : P.map (fun ω ↦ (Y₀ ω, condQuantileMap κ vV (Y₀ ω) (V₀ ω))) =
      ((P'.map X₀).prod (gaussianReal 0 vV)).map F := by
    rw [← hpair, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
      (hY₀.aemeasurable.prodMk hV₀.aemeasurable)]; rfl
  rw [hmapF, ← hκ]
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x₀ ↦ ?_
  have hfib : Measurable (condQuantileMap κ vV x₀) :=
    (measurable_condQuantileMap κ hvV).comp (measurable_const.prodMk measurable_id)
  rw [← map_condQuantileMap_gaussianReal κ hvV x₀,
    Measure.map_apply hfib (measurable_prodMk_left hs)]; rfl

/-- Specialization of `hasLaw_pair_condQuantileMap` to the regular conditional distribution
`condDistrib T₀ X₀ P'`. -/
theorem hasLaw_pair_condQuantileMap_condDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₀ T₀ : Ω' → ℝ} (hX₀ : AEMeasurable X₀ P') (hT₀ : AEMeasurable T₀ P')
    {Y₀ V₀ : Ω → ℝ} {vV : ℝ≥0} (hvV : vV ≠ 0)
    (hY₀ : HasLaw Y₀ (P'.map X₀) P)
    (hV₀ : HasLaw V₀ (gaussianReal 0 vV) P)
    (hind : IndepFun Y₀ V₀ P) :
    HasLaw (fun ω ↦ (Y₀ ω, condQuantileMap (condDistrib T₀ X₀ P') vV (Y₀ ω) (V₀ ω)))
      (P'.map (fun ω' ↦ (X₀ ω', T₀ ω'))) P :=
  hasLaw_pair_condQuantileMap (compProd_map_condDistrib hX₀ hT₀) hvV hY₀ hV₀ hind

end CondQuantileMap

/-! ### Gaussian Sum / Weighted-Difference Orthogonality and Auxiliary Independence -/

section GaussianOrthogonality

private lemma indepFun_prodMk_swap_of_indepFun
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun (fun ω ↦ (X ω, Z ω)) Y P := by
  have _ : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, Z ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hZ)).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hXZ : IndepFun X Z P := hXYZ.comp measurable_fst measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hZ) hY]
  refine Measure.ext_prod₃' fun {s u t} hs hu ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hX.prodMk hZ).prodMk hY) ((hs.prod hu).prod ht),
    Measure.prod_prod (s ×ˢ u) t,
    Measure.map_apply_of_aemeasurable (hX.prodMk hZ) (hs.prod hu),
    Measure.map_apply_of_aemeasurable hY ht]
  have hpre1 : (fun ω ↦ ((X ω, Z ω), Y ω)) ⁻¹' ((s ×ˢ u) ×ˢ t) =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) ∩ Z ⁻¹' u := by
    ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff]; tauto
  have hpre2 : (fun ω ↦ (X ω, Z ω)) ⁻¹' (s ×ˢ u) = X ⁻¹' s ∩ Z ⁻¹' u := by
    ext ω; simp [mem_prod]
  have hpre3 : (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ t) = X ⁻¹' s ∩ Y ⁻¹' t := by
    ext ω; simp [mem_prod]
  rw [hpre1, hXYZ.measure_inter_preimage_eq_mul (s ×ˢ t) u (hs.prod ht) hu, hpre3,
    hXY.measure_inter_preimage_eq_mul s t hs ht, hpre2,
    hXZ.measure_inter_preimage_eq_mul s u hs hu, mul_right_comm]

/-- For independent centered Gaussians `N₁ ~ N(0, v₁)` and `N₂ ~ N(0, v₂)` and weights `α₁, α₂ : ℝ`
satisfying the zero-covariance relation `α₂ * v₁ = α₁ * v₂`, the pair
`(N₁ + N₂, α₂ * N₁ - α₁ * N₂)` has the product Gaussian law
`(gaussianReal 0 (v₁ + v₂)).prod (gaussianReal 0 (α₂ ^ 2 * v₁ + α₁ ^ 2 * v₂).toNNReal)`. -/
theorem hasLaw_prod_sum_weightedDiff_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : Ω → ℝ} {v₁ v₂ : ℝ≥0} {α₁ α₂ : ℝ}
    (hN₁ : HasLaw N₁ (gaussianReal 0 v₁) P) (hN₂ : HasLaw N₂ (gaussianReal 0 v₂) P)
    (hind : IndepFun N₁ N₂ P) (hcov : α₂ * (v₁ : ℝ) = α₁ * (v₂ : ℝ)) :
    let vV : ℝ≥0 := (α₂ ^ 2 * (v₁ : ℝ) + α₁ ^ 2 * (v₂ : ℝ)).toNNReal
    HasLaw (fun ω ↦ (N₁ ω + N₂ ω, α₂ * N₁ ω - α₁ * N₂ ω))
      ((gaussianReal 0 (v₁ + v₂)).prod (gaussianReal 0 vV)) P := by
  intro vV
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)
  have hL : Measurable L := measurable_linearPair α₁ α₂
  refine ⟨hL.comp_aemeasurable (hN₁.aemeasurable.prodMk hN₂.aemeasurable), ?_⟩
  have hpair : P.map (fun ω ↦ (N₁ ω, N₂ ω)) = (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
    rw [hind.map_prod_eq_prod_map_map hN₁.aemeasurable hN₂.aemeasurable, hN₁.map_eq, hN₂.map_eq]
  have hmapL : P.map (fun ω ↦ (N₁ ω + N₂ ω, α₂ * N₁ ω - α₁ * N₂ ω)) =
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map L := by
    rw [← hpair, AEMeasurable.map_map_of_aemeasurable hL.aemeasurable
      (hN₁.aemeasurable.prodMk hN₂.aemeasurable)]; rfl
  have _ : IsProbabilityMeasure (((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  rw [hmapL]
  refine charFun_eq_prod_iff.mp fun t ↦ ?_
  let s : ℝ := (ofLp t).1
  let u : ℝ := (ofLp t).2
  have hcomp : (((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map L).map (toLp 2) =
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (toLp 2 ∘ L) :=
    Measure.map_map (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable hL
  rw [hcomp, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hint_eq : (fun p : ℝ × ℝ ↦ cexp (((inner ℝ ((toLp 2 ∘ L) p) t : ℝ) : ℂ) * I)) =
      fun p : ℝ × ℝ ↦ cexp ((s + α₂ * u : ℂ) * (p.1 : ℂ) * I) *
        cexp ((s - α₁ * u : ℂ) * (p.2 : ℂ) * I) := by
    ext ⟨x₁, x₂⟩
    have hinner : inner ℝ ((toLp 2 ∘ L) (x₁, x₂)) t =
        (s + α₂ * u) * x₁ + (s - α₁ * u) * x₂ := by
      simp only [Function.comp_apply, prod_inner_apply, L, RCLike.inner_apply, conj_trivial]
      dsimp only [s, u]; ring
    rw [hinner]; push_cast; rw [add_mul, Complex.exp_add]
  rw [hint_eq, integral_prod_mul
    (f := fun x₁ : ℝ ↦ cexp ((s + α₂ * u : ℂ) * (x₁ : ℂ) * I))
    (g := fun x₂ : ℝ ↦ cexp ((s - α₁ * u : ℂ) * (x₂ : ℂ) * I))]
  have hcf1 : (∫ x₁ : ℝ, cexp ((s + α₂ * u : ℂ) * (x₁ : ℂ) * I) ∂gaussianReal 0 v₁) =
      charFun (gaussianReal 0 v₁) (s + α₂ * u) := by rw [charFun_apply_real]; push_cast; rfl
  have hcf2 : (∫ x₂ : ℝ, cexp ((s - α₁ * u : ℂ) * (x₂ : ℂ) * I) ∂gaussianReal 0 v₂) =
      charFun (gaussianReal 0 v₂) (s - α₁ * u) := by rw [charFun_apply_real]; push_cast; rfl
  rw [hcf1, hcf2]
  change charFun (gaussianReal 0 v₁) (s + α₂ * u) * charFun (gaussianReal 0 v₂) (s - α₁ * u) =
    charFun (gaussianReal 0 (v₁ + v₂)) s * charFun (gaussianReal 0 vV) u
  simp only [charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hvV_coe : (vV : ℝ) = α₂ ^ 2 * (v₁ : ℝ) + α₁ ^ 2 * (v₂ : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  have hquad : (v₁ : ℝ) * (s + α₂ * u) ^ 2 + (v₂ : ℝ) * (s - α₁ * u) ^ 2 =
      ((v₁ : ℝ) + (v₂ : ℝ)) * s ^ 2 + (vV : ℝ) * u ^ 2 := by
    rw [hvV_coe]; linear_combination 2 * s * u * hcov
  have hcast1 : -((v₁ : ℂ) * (((s + α₂ * u : ℝ) : ℂ)) ^ 2 / 2) +
      -((v₂ : ℂ) * (((s - α₁ * u : ℝ) : ℂ)) ^ 2 / 2) =
      (((-((v₁ : ℝ) * (s + α₂ * u) ^ 2 + (v₂ : ℝ) * (s - α₁ * u) ^ 2) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have hcast2 : -(((v₁ + v₂ : ℝ≥0) : ℂ) * ((s : ℂ)) ^ 2 / 2) +
      -((vV : ℂ) * ((u : ℂ)) ^ 2 / 2) =
      (((-(((v₁ : ℝ) + (v₂ : ℝ)) * s ^ 2 + (vV : ℝ) * u ^ 2) / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcast1, hcast2, hquad]

/-- Gaussian orthogonality and independence for the dyadic sum `N₀ = N₁ + N₂` and variance-balanced
difference `V₀ = α₂ * N₁ - α₁ * N₂` with `α₁ = √(v₁ / v₂)` and `α₂ = √(v₂ / v₁)` (`v₁, v₂ > 0`):
both `N₀` and `V₀` have law `gaussianReal 0 (v₁ + v₂).toNNReal` and are independent, and if
`(N₁, N₂)` is independent of `W`, then `(N₀, W)` is independent of `V₀`. -/
theorem indepFun_sum_weightedDiff_gaussian
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ : Ω → ℝ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hN₁ : HasLaw N₁ (gaussianReal 0 v₁.toNNReal) P)
    (hN₂ : HasLaw N₂ (gaussianReal 0 v₂.toNNReal) P)
    (hind : IndepFun N₁ N₂ P) :
    let α₁ : ℝ := Real.sqrt (v₁ / v₂)
    let α₂ : ℝ := Real.sqrt (v₂ / v₁)
    let N₀ : Ω → ℝ := fun ω ↦ N₁ ω + N₂ ω
    let V₀ : Ω → ℝ := fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω
    HasLaw N₀ (gaussianReal 0 (v₁ + v₂).toNNReal) P ∧
      HasLaw V₀ (gaussianReal 0 (v₁ + v₂).toNNReal) P ∧
      IndepFun N₀ V₀ P ∧
      ∀ {W : Ω → γ}, AEMeasurable W P → IndepFun (fun ω ↦ (N₁ ω, N₂ ω)) W P →
        IndepFun (fun ω ↦ (N₀ ω, W ω)) V₀ P := by
  intro α₁ α₂ N₀ V₀
  have hcov : α₂ * (v₁.toNNReal : ℝ) = α₁ * (v₂.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal v₁ hv₁.le, Real.coe_toNNReal v₂ hv₂.le]
    dsimp only [α₁, α₂]
    rw [Real.sqrt_div hv₂.le v₁, Real.sqrt_div hv₁.le v₂]
    have hs1 : Real.sqrt v₁ ≠ 0 := (Real.sqrt_pos.mpr hv₁).ne'
    have hs2 : Real.sqrt v₂ ≠ 0 := (Real.sqrt_pos.mpr hv₂).ne'
    field_simp [hs1, hs2]
    rw [sq, sq, Real.mul_self_sqrt hv₁.le, Real.mul_self_sqrt hv₂.le, mul_comm]
  have hv_add : v₁.toNNReal + v₂.toNNReal = (v₁ + v₂).toNNReal :=
    (Real.toNNReal_add hv₁.le hv₂.le).symm
  have hvV_eq : (α₂ ^ 2 * (v₁.toNNReal : ℝ) + α₁ ^ 2 * (v₂.toNNReal : ℝ)).toNNReal =
      (v₁ + v₂).toNNReal := by
    congr 1
    rw [Real.coe_toNNReal v₁ hv₁.le, Real.coe_toNNReal v₂ hv₂.le]
    dsimp only [α₁, α₂]
    rw [Real.sq_sqrt (div_nonneg hv₂.le hv₁.le), Real.sq_sqrt (div_nonneg hv₁.le hv₂.le)]
    field_simp [hv₁.ne', hv₂.ne']; ring
  have hjoint := hasLaw_prod_sum_weightedDiff_gaussian hN₁ hN₂ hind hcov
  dsimp only at hjoint
  rw [hv_add, hvV_eq] at hjoint
  obtain ⟨hN₀_law, hV₀_law, hind_NV⟩ := marginals_and_indepFun_of_hasLaw_prod hjoint
  refine ⟨hN₀_law, hV₀_law, hind_NV, fun {W} hW hindW ↦ ?_⟩
  exact indepFun_prodMk_swap_of_indepFun hN₀_law.aemeasurable hV₀_law.aemeasurable hW hind_NV
    (hindW.comp (measurable_linearPair α₁ α₂) measurable_id)

/-- Auxiliary independence helper for conditional quantile couplings: if `N₁ ~ N(0, v₁)` and
`N₂ ~ N(0, v₂)` are independent, `α₂ * v₁ = α₁ * v₂`, `(N₁, N₂)` is independent of `W`, and
`Y₀ =ᵐ[P] fun ω ↦ g (N₁ ω + N₂ ω, W ω)` for a measurable function `g`, then `Y₀` is independent
of `V₀ = α₂ * N₁ - α₁ * N₂`. -/
theorem indepFun_cond_aux_of_indepFun
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N₁ N₂ Y₀ : Ω → ℝ} {W : Ω → γ} {v₁ v₂ : ℝ≥0} {α₁ α₂ : ℝ}
    (hN₁ : HasLaw N₁ (gaussianReal 0 v₁) P) (hN₂ : HasLaw N₂ (gaussianReal 0 v₂) P)
    (hind : IndepFun N₁ N₂ P) (hcov : α₂ * (v₁ : ℝ) = α₁ * (v₂ : ℝ))
    (hW : AEMeasurable W P) (hindW : IndepFun (fun ω ↦ (N₁ ω, N₂ ω)) W P)
    {g : ℝ × γ → ℝ} (hg : Measurable g)
    (hY₀ : Y₀ =ᵐ[P] fun ω ↦ g (N₁ ω + N₂ ω, W ω)) :
    IndepFun Y₀ (fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω) P := by
  have hjoint := hasLaw_prod_sum_weightedDiff_gaussian hN₁ hN₂ hind hcov
  dsimp only at hjoint
  obtain ⟨hN₀_law, hV₀_law, hind_NV⟩ := marginals_and_indepFun_of_hasLaw_prod hjoint
  have hind_NW := indepFun_prodMk_swap_of_indepFun hN₀_law.aemeasurable hV₀_law.aemeasurable hW
    hind_NV (hindW.comp (measurable_linearPair α₁ α₂) measurable_id)
  exact (hind_NW.comp hg measurable_id).congr hY₀.symm EventuallyEq.rfl

end GaussianOrthogonality

/-! ### Linear Reconstruction -/

section LinearReconstruction

/-- Left linear reconstruction recovering `x₁` from `x₀ = x₁ + x₂` and `t₀ = α₂ * x₁ - α₁ * x₂`:
`linearReconstructLeft α₁ α₂ x₀ t₀ = (α₁ + α₂)⁻¹ * (t₀ + α₁ * x₀)`. -/
noncomputable def linearReconstructLeft (α₁ α₂ x₀ t₀ : ℝ) : ℝ :=
  (α₁ + α₂)⁻¹ * (t₀ + α₁ * x₀)

/-- Right linear reconstruction recovering `x₂` from `x₀ = x₁ + x₂` and `t₀ = α₂ * x₁ - α₁ * x₂`:
`linearReconstructRight α₁ α₂ x₀ t₀ = (α₁ + α₂)⁻¹ * (α₂ * x₀ - t₀)`. -/
noncomputable def linearReconstructRight (α₁ α₂ x₀ t₀ : ℝ) : ℝ :=
  (α₁ + α₂)⁻¹ * (α₂ * x₀ - t₀)

lemma linearReconstructLeft_def (α₁ α₂ x₀ t₀ : ℝ) :
    linearReconstructLeft α₁ α₂ x₀ t₀ = (α₁ + α₂)⁻¹ * (t₀ + α₁ * x₀) := by rfl

lemma linearReconstructRight_def (α₁ α₂ x₀ t₀ : ℝ) :
    linearReconstructRight α₁ α₂ x₀ t₀ = (α₁ + α₂)⁻¹ * (α₂ * x₀ - t₀) := by rfl

/-- Joint measurability of `linearReconstructLeft α₁ α₂`. -/
@[fun_prop]
lemma measurable_linearReconstructLeft (α₁ α₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ linearReconstructLeft α₁ α₂ p.1 p.2) :=
  measurable_const.mul (measurable_snd.add (measurable_const.mul measurable_fst))

/-- Joint measurability of `linearReconstructRight α₁ α₂`. -/
@[fun_prop]
lemma measurable_linearReconstructRight (α₁ α₂ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ linearReconstructRight α₁ α₂ p.1 p.2) :=
  measurable_const.mul ((measurable_const.mul measurable_fst).sub measurable_snd)

/-- Sum identity `linearReconstructLeft α₁ α₂ x₀ t₀ + linearReconstructRight α₁ α₂ x₀ t₀ = x₀`
whenever `α₁ + α₂ ≠ 0`. -/
lemma linearReconstructLeft_add_right {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≠ 0) (x₀ t₀ : ℝ) :
    linearReconstructLeft α₁ α₂ x₀ t₀ + linearReconstructRight α₁ α₂ x₀ t₀ = x₀ := by
  rw [linearReconstructLeft_def, linearReconstructRight_def]; field_simp [hα]; ring

/-- Weighted-difference identity
`α₂ * linearReconstructLeft α₁ α₂ x₀ t₀ - α₁ * linearReconstructRight α₁ α₂ x₀ t₀ = t₀`
whenever `α₁ + α₂ ≠ 0`. -/
lemma weightedDiff_linearReconstruct {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≠ 0) (x₀ t₀ : ℝ) :
    α₂ * linearReconstructLeft α₁ α₂ x₀ t₀ - α₁ * linearReconstructRight α₁ α₂ x₀ t₀ = t₀ := by
  rw [linearReconstructLeft_def, linearReconstructRight_def]; field_simp [hα]; ring

/-- Left inverse identity recovering `x₁` from `(x₁ + x₂, α₂ * x₁ - α₁ * x₂)`. -/
@[simp]
lemma linearReconstructLeft_sum_weightedDiff {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≠ 0) (x₁ x₂ : ℝ) :
    linearReconstructLeft α₁ α₂ (x₁ + x₂) (α₂ * x₁ - α₁ * x₂) = x₁ := by
  rw [linearReconstructLeft_def]; field_simp [hα]; ring

/-- Left inverse identity recovering `x₂` from `(x₁ + x₂, α₂ * x₁ - α₁ * x₂)`. -/
@[simp]
lemma linearReconstructRight_sum_weightedDiff {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≠ 0) (x₁ x₂ : ℝ) :
    linearReconstructRight α₁ α₂ (x₁ + x₂) (α₂ * x₁ - α₁ * x₂) = x₂ := by
  rw [linearReconstructRight_def]; field_simp [hα]; ring

/-- Quadratic orthogonality identity for variance-balanced weights `α₁ = √(v₁ / v₂)` and
`α₂ = √(v₂ / v₁)` (`v₁, v₂ > 0`):
`x₁ ^ 2 / v₁ + x₂ ^ 2 / v₂ = ((x₁ + x₂) ^ 2 + (α₂ * x₁ - α₁ * x₂) ^ 2) / (v₁ + v₂)`. -/
theorem sq_div_add_sq_div_eq_sum_weightedDiff {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (x₁ x₂ : ℝ) :
    let α₁ : ℝ := Real.sqrt (v₁ / v₂)
    let α₂ : ℝ := Real.sqrt (v₂ / v₁)
    x₁ ^ 2 / v₁ + x₂ ^ 2 / v₂ =
      ((x₁ + x₂) ^ 2 + (α₂ * x₁ - α₁ * x₂) ^ 2) / (v₁ + v₂) := by
  intro α₁ α₂
  have hmul_one : (v₁ / v₂) * (v₂ / v₁) = 1 := by field_simp [hv₁.ne', hv₂.ne']
  have hprod : α₁ * α₂ = 1 := by
    dsimp only [α₁, α₂]
    rw [← Real.sqrt_mul (div_nonneg hv₁.le hv₂.le), hmul_one, Real.sqrt_one]
  have hsq1 : α₁ ^ 2 = v₁ / v₂ := Real.sq_sqrt (div_nonneg hv₁.le hv₂.le)
  have hsq2 : α₂ ^ 2 = v₂ / v₁ := Real.sq_sqrt (div_nonneg hv₂.le hv₁.le)
  have hexpand : (x₁ + x₂) ^ 2 + (α₂ * x₁ - α₁ * x₂) ^ 2 =
      (1 + α₂ ^ 2) * x₁ ^ 2 + 2 * (1 - α₁ * α₂) * x₁ * x₂ + (1 + α₁ ^ 2) * x₂ ^ 2 := by ring
  rw [hexpand, hprod, sub_self, mul_zero, zero_mul, zero_mul, add_zero, hsq1, hsq2]
  have hv12 : v₁ + v₂ ≠ 0 := (add_pos hv₁ hv₂).ne'
  field_simp [hv₁.ne', hv₂.ne', hv12]; ring

/-- Linear reconstruction from any pair `(Y₀, U₀)` having the joint law of
`(X₁ + X₂, α₂ * X₁ - α₁ * X₂)` for independent `X₁, X₂`: the reconstructed pair `(Y₁, Y₂)`
solves the linear system `Y₁ + Y₂ = Y₀` and `α₂ * Y₁ - α₁ * Y₂ = U₀` and has the product law
`(P'.map X₁).prod (P'.map X₂)`, hence `Y₁` and `Y₂` are independent with marginal laws
`P'.map X₁` and `P'.map X₂`. -/
theorem hasLaw_linearReconstruct
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₁ X₂ : Ω' → ℝ} (hX₁ : AEMeasurable X₁ P') (hX₂ : AEMeasurable X₂ P')
    (hindX : IndepFun X₁ X₂ P') {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {Y₀ U₀ : Ω → ℝ}
    (hpair : HasLaw (fun ω ↦ (Y₀ ω, U₀ ω))
      (P'.map (fun ω' ↦ (X₁ ω' + X₂ ω', α₂ * X₁ ω' - α₁ * X₂ ω'))) P) :
    let Y₁ : Ω → ℝ := fun ω ↦ linearReconstructLeft α₁ α₂ (Y₀ ω) (U₀ ω)
    let Y₂ : Ω → ℝ := fun ω ↦ linearReconstructRight α₁ α₂ (Y₀ ω) (U₀ ω)
    (∀ ω, Y₁ ω + Y₂ ω = Y₀ ω) ∧
      (∀ ω, α₂ * Y₁ ω - α₁ * Y₂ ω = U₀ ω) ∧
      HasLaw (fun ω ↦ (Y₁ ω, Y₂ ω)) ((P'.map X₁).prod (P'.map X₂)) P ∧
      IndepFun Y₁ Y₂ P ∧ HasLaw Y₁ (P'.map X₁) P ∧ HasLaw Y₂ (P'.map X₂) P := by
  intro Y₁ Y₂
  have hα_ne : α₁ + α₂ ≠ 0 := (add_pos hα₁ hα₂).ne'
  have _ : IsProbabilityMeasure (P'.map X₁) :=
    (Measure.isProbabilityMeasure_map_iff hX₁).mpr inferInstance
  have _ : IsProbabilityMeasure (P'.map X₂) :=
    (Measure.isProbabilityMeasure_map_iff hX₂).mpr inferInstance
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (linearReconstructLeft α₁ α₂ q.1 q.2, linearReconstructRight α₁ α₂ q.1 q.2)
  have hΦ : Measurable Φ := measurable_linearPair α₁ α₂
  have hΨ : Measurable Ψ :=
    (measurable_linearReconstructLeft α₁ α₂).prodMk (measurable_linearReconstructRight α₁ α₂)
  have hΨΦ : Ψ ∘ Φ = id := by ext ⟨x₁, x₂⟩ <;> simp [Ψ, Φ, hα_ne]
  have hjoint : HasLaw (fun ω ↦ (Y₁ ω, Y₂ ω)) ((P'.map X₁).prod (P'.map X₂)) P := by
    refine ⟨hΨ.comp_aemeasurable hpair.aemeasurable, ?_⟩
    have h1 : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = (P.map (fun ω ↦ (Y₀ ω, U₀ ω))).map Ψ := by
      rw [AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable hpair.aemeasurable]; rfl
    have h2 : (P'.map (fun ω' ↦ (X₁ ω' + X₂ ω', α₂ * X₁ ω' - α₁ * X₂ ω'))).map Ψ =
        P'.map (fun ω' ↦ (X₁ ω', X₂ ω')) := by
      have hsrc : P'.map (fun ω' ↦ (X₁ ω' + X₂ ω', α₂ * X₁ ω' - α₁ * X₂ ω')) =
          (P'.map (fun ω' ↦ (X₁ ω', X₂ ω'))).map Φ := by
        rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hX₁.prodMk hX₂)]; rfl
      rw [hsrc, Measure.map_map hΨ hΦ, hΨΦ, Measure.map_id]
    rw [h1, hpair.map_eq, h2, hindX.map_prod_eq_prod_map_map hX₁ hX₂]
  obtain ⟨hY₁_law, hY₂_law, hind_rec⟩ := marginals_and_indepFun_of_hasLaw_prod hjoint
  exact ⟨fun ω ↦ linearReconstructLeft_add_right hα_ne (Y₀ ω) (U₀ ω),
    fun ω ↦ weightedDiff_linearReconstruct hα_ne (Y₀ ω) (U₀ ω),
    hjoint, hind_rec, hY₁_law, hY₂_law⟩

/-- Conditional quantile reconstruction theorem for any Markov kernel `κ` disintegrating
`(X₁ + X₂, α₂ * X₁ - α₁ * X₂)`: setting `V₀ = α₂ * N₁ - α₁ * N₂` (`V₀ ~ N(0, vV)`, `vV ≠ 0`
independent of `Y₀`) and `U₀ = condQuantileMap κ vV Y₀ V₀`, the reconstructed pair `(Y₁, Y₂)`
satisfies:
1. `Y₁ ω + Y₂ ω = Y₀ ω` and `α₂ * Y₁ ω - α₁ * Y₂ ω = U₀ ω` for all `ω`,
2. `HasLaw (Y₁, Y₂) ((P'.map X₁).prod (P'.map X₂)) P`, `IndepFun Y₁ Y₂ P`,
   `HasLaw Y₁ (P'.map X₁) P`, and `HasLaw Y₂ (P'.map X₂) P`,
3. `(Y₁, Y₂)` is a Borel-measurable function of `(Y₀, N₁, N₂)` alone. -/
theorem condQuantile_linearReconstruct
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₁ X₂ : Ω' → ℝ} (hX₁ : AEMeasurable X₁ P') (hX₂ : AEMeasurable X₂ P')
    (hindX : IndepFun X₁ X₂ P') {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hκ : (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) ⊗ₘ κ =
      P'.map (fun ω' ↦ (X₁ ω' + X₂ ω', α₂ * X₁ ω' - α₁ * X₂ ω')))
    {Y₀ N₁ N₂ : Ω → ℝ} {vV : ℝ≥0} (hvV : vV ≠ 0)
    (hY₀ : HasLaw Y₀ (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P)
    (hV₀ : HasLaw (fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω) (gaussianReal 0 vV) P)
    (hind : IndepFun Y₀ (fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω) P) :
    let V₀ : Ω → ℝ := fun ω ↦ α₂ * N₁ ω - α₁ * N₂ ω
    let U₀ : Ω → ℝ := fun ω ↦ condQuantileMap κ vV (Y₀ ω) (V₀ ω)
    let Y₁ : Ω → ℝ := fun ω ↦ linearReconstructLeft α₁ α₂ (Y₀ ω) (U₀ ω)
    let Y₂ : Ω → ℝ := fun ω ↦ linearReconstructRight α₁ α₂ (Y₀ ω) (U₀ ω)
    (∀ ω, Y₁ ω + Y₂ ω = Y₀ ω) ∧
      (∀ ω, α₂ * Y₁ ω - α₁ * Y₂ ω = U₀ ω) ∧
      HasLaw (fun ω ↦ (Y₁ ω, Y₂ ω)) ((P'.map X₁).prod (P'.map X₂)) P ∧
      IndepFun Y₁ Y₂ P ∧ HasLaw Y₁ (P'.map X₁) P ∧ HasLaw Y₂ (P'.map X₂) P ∧
      ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ, Measurable Φ ∧
        ∀ ω, (Y₁ ω, Y₂ ω) = Φ (Y₀ ω, N₁ ω, N₂ ω) := by
  intro V₀ U₀ Y₁ Y₂
  have hpair := hasLaw_pair_condQuantileMap hκ hvV hY₀ hV₀ hind
  obtain ⟨hsum, hdiff, hjoint, hind_rec, hlaw1, hlaw2⟩ :=
    hasLaw_linearReconstruct hX₁ hX₂ hindX hα₁ hα₂ hpair
  let τ : ℝ × ℝ × ℝ → ℝ := fun q ↦ condQuantileMap κ vV q.1 (α₂ * q.2.1 - α₁ * q.2.2)
  have hτ : Measurable τ :=
    (measurable_condQuantileMap κ hvV).comp
      (measurable_fst.prodMk
        ((measurable_const.mul (measurable_fst.comp measurable_snd)).sub
          (measurable_const.mul (measurable_snd.comp measurable_snd))))
  exact ⟨hsum, hdiff, hjoint, hind_rec, hlaw1, hlaw2,
    fun q ↦ (linearReconstructLeft α₁ α₂ q.1 (τ q), linearReconstructRight α₁ α₂ q.1 (τ q)),
    ((measurable_linearReconstructLeft α₁ α₂).comp (measurable_fst.prodMk hτ)).prodMk
      ((measurable_linearReconstructRight α₁ α₂).comp (measurable_fst.prodMk hτ)),
    fun _ ↦ rfl⟩

end LinearReconstruction

/-! ### Explicit Smooth Conditional Density and Markov Kernel -/

section SmoothCondKernel

/-- Every smooth Sakhanenko sum law `finsetSumLaw μ` has an integrable characteristic function on
`ℝ`. -/
theorem IsSmoothSakhanenkoSum.integrable_charFun_finsetSumLaw
    {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ} (hs : IsSmoothSakhanenkoSum μ lam mu) :
    Integrable (charFun (finsetSumLaw μ)) volume := by
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have h0 : |(0 : ℝ)| < lam := by simpa using hs.1.lam_pos
  have h := hs.integrable_charFun_tilted h0
  have hzero : ((fun x : ℝ ↦ (0 : ℝ) * x) : ℝ → ℝ) = 0 := by ext x; simp
  rwa [hzero, tilted_zero] at h

/-- Explicit joint Fourier-inversion density of `(X₁ + X₂, α₂ * X₁ - α₁ * X₂)` at `(s, t)`:
`smoothJointDensity ν₁ ν₂ α₁ α₂ s t = α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) *
ν₂.charFunDensity ((α₂ * s - t) / α₀)` where `α₀ = α₁ + α₂`. -/
noncomputable def smoothJointDensity (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s t : ℝ) : ℝ :=
  let α₀ : ℝ := α₁ + α₂
  α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) * ν₂.charFunDensity ((α₂ * s - t) / α₀)

/-- Marginal Fourier-inversion density of `X₁ + X₂` at `s`, obtained by integrating
`smoothJointDensity ν₁ ν₂ α₁ α₂ s` over `t : ℝ`. -/
noncomputable def smoothMargDensity (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s : ℝ) : ℝ :=
  ∫ t : ℝ, smoothJointDensity ν₁ ν₂ α₁ α₂ s t

/-- Explicit conditional density of `α₂ * X₁ - α₁ * X₂` given `X₁ + X₂ = s`: equals
`smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s` whenever `0 < α₁ + α₂` and
`0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s`, and falls back to the standard Gaussian density
`gaussianPDFReal 0 1 t` otherwise so that every fiber integrates to `1`. -/
noncomputable def smoothCondDensity (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s t : ℝ) : ℝ :=
  if 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s then
    smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s
  else
    gaussianPDFReal 0 1 t

/-- Explicit conditional Markov kernel on `ℝ` with Lebesgue density `smoothCondDensity`. -/
noncomputable def smoothCondKernel (ν₁ ν₂ : Measure ℝ) (α₁ α₂ : ℝ) : Kernel ℝ ℝ :=
  Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
    (fun s t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t))

lemma smoothJointDensity_def (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s t : ℝ) :
    smoothJointDensity ν₁ ν₂ α₁ α₂ s t =
      (α₁ + α₂)⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / (α₁ + α₂)) *
        ν₂.charFunDensity ((α₂ * s - t) / (α₁ + α₂)) := by rfl

lemma smoothMargDensity_def (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s : ℝ) :
    smoothMargDensity ν₁ ν₂ α₁ α₂ s = ∫ t : ℝ, smoothJointDensity ν₁ ν₂ α₁ α₂ s t := by rfl

lemma smoothCondDensity_def (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s t : ℝ) :
    smoothCondDensity ν₁ ν₂ α₁ α₂ s t =
      if 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s then
        smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s
      else
        gaussianPDFReal 0 1 t := by rfl

private lemma smoothCondKernel_eq_withDensity (ν₁ ν₂ : Measure ℝ) (α₁ α₂ : ℝ) :
    smoothCondKernel ν₁ ν₂ α₁ α₂ =
      Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
        (fun s t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t)) := rfl

/-- Nonnegativity of `smoothJointDensity` when `0 ≤ α₁ + α₂`. -/
theorem smoothJointDensity_nonneg (ν₁ ν₂ : Measure ℝ)
    {α₁ α₂ : ℝ} (hα : 0 ≤ α₁ + α₂) (s t : ℝ) :
    0 ≤ smoothJointDensity ν₁ ν₂ α₁ α₂ s t :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr hα) (Measure.charFunDensity_nonneg _))
    (Measure.charFunDensity_nonneg _)

/-- Joint continuity of `smoothJointDensity ν₁ ν₂ α₁ α₂` on `ℝ × ℝ`. -/
theorem continuous_smoothJointDensity (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ p.1 p.2) := by
  simp_rw [smoothJointDensity_def]
  have hc1 : Continuous ν₁.charFunDensity := Measure.continuous_charFunDensity
  have hc2 : Continuous ν₂.charFunDensity := Measure.continuous_charFunDensity
  exact ((continuous_const.mul
    (hc1.comp ((continuous_snd.add (continuous_const.mul continuous_fst)).div_const
      (α₁ + α₂)))).mul
    (hc2.comp (((continuous_const.mul continuous_fst).sub continuous_snd).div_const (α₁ + α₂))))

/-- Continuity of `t ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ s t` for each `s : ℝ`. -/
theorem continuous_smoothJointDensity_right (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s : ℝ) :
    Continuous (smoothJointDensity ν₁ ν₂ α₁ α₂ s) :=
  (continuous_smoothJointDensity ν₁ ν₂ α₁ α₂).comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `smoothJointDensity ν₁ ν₂ α₁ α₂` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_smoothJointDensity (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ p.1 p.2) :=
  (continuous_smoothJointDensity ν₁ ν₂ α₁ α₂).measurable

private lemma integrable_charFunDensity {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hcf : Integrable (charFun ν) volume) : Integrable ν.charFunDensity volume := by
  have heq := Measure.eq_withDensity_charFunDensity hcf
  have h1 : (volume.withDensity fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) univ = ν univ := by
    rw [← heq]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  refine ⟨Measure.continuous_charFunDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ Measure.charFunDensity_nonneg), h1]
  exact measure_lt_top ν univ

/-- Fiberwise integrability of `t ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ s t` for every `s : ℝ` when
`ν₁` is a finite measure, `Integrable (charFun ν₁)`, and `0 < α₁ + α₂`. -/
theorem integrable_smoothJointDensity_right {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] (hcf₁ : Integrable (charFun ν₁) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) (s : ℝ) :
    Integrable (smoothJointDensity ν₁ ν₂ α₁ α₂ s) volume := by
  set α₀ : ℝ := α₁ + α₂
  have hf1_int : Integrable (fun t : ℝ ↦ ν₁.charFunDensity ((t + α₁ * s) / α₀)) volume := by
    have h2 := ((integrable_charFunDensity hcf₁).comp_add_right (α₁ * s / α₀)).comp_mul_left'
      (inv_ne_zero hα.ne')
    refine h2.congr (ae_of_all _ fun t ↦ congrArg ν₁.charFunDensity ?_)
    change α₀⁻¹ * t + α₁ * s / α₀ = (t + α₁ * s) / α₀; field_simp [hα.ne']
  set M₂ : ℝ := max 0 ((2 * Real.pi)⁻¹ * ∫ u, ‖charFun ν₂ u‖)
  refine (hf1_int.const_mul (α₀⁻¹ * M₂)).mono'
    (continuous_smoothJointDensity_right ν₁ ν₂ α₁ α₂ s).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (smoothJointDensity_nonneg ν₁ ν₂ hα.le s t),
    smoothJointDensity_def]
  have hle2 : ν₂.charFunDensity ((α₂ * s - t) / α₀) ≤ M₂ :=
    (Measure.charFunDensity_le ν₂ _).trans (le_max_right _ _)
  have hnn1 : 0 ≤ α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) :=
    mul_nonneg (inv_nonneg.mpr hα.le) (Measure.charFunDensity_nonneg _)
  calc α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) * ν₂.charFunDensity ((α₂ * s - t) / α₀)
      ≤ α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) * M₂ := mul_le_mul_of_nonneg_left hle2 hnn1
    _ = (α₀⁻¹ * M₂) * ν₁.charFunDensity ((t + α₁ * s) / α₀) := by ring

/-- Nonnegativity of `smoothMargDensity` when `0 ≤ α₁ + α₂`. -/
theorem smoothMargDensity_nonneg (ν₁ ν₂ : Measure ℝ)
    {α₁ α₂ : ℝ} (hα : 0 ≤ α₁ + α₂) (s : ℝ) : 0 ≤ smoothMargDensity ν₁ ν₂ α₁ α₂ s :=
  integral_nonneg (smoothJointDensity_nonneg ν₁ ν₂ hα s)

/-- Borel measurability of `smoothMargDensity ν₁ ν₂ α₁ α₂`. -/
@[fun_prop]
theorem measurable_smoothMargDensity (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ : ℝ) : Measurable (smoothMargDensity ν₁ ν₂ α₁ α₂) :=
  (continuous_smoothJointDensity ν₁ ν₂ α₁ α₂).stronglyMeasurable.integral_prod_right.measurable

/-- Strict positivity of `smoothMargDensity ν₁ ν₂ α₁ α₂ s` whenever `smoothJointDensity` is
strictly positive at some point `(s, t₀)`. -/
theorem smoothMargDensity_pos_of_smoothJointDensity_pos {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] (hcf₁ : Integrable (charFun ν₁) volume)
    {α₁ α₂ s t₀ : ℝ} (hα : 0 < α₁ + α₂) (hpos : 0 < smoothJointDensity ν₁ ν₂ α₁ α₂ s t₀) :
    0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
  have hcont := continuous_smoothJointDensity_right ν₁ ν₂ α₁ α₂ s
  let c : ℝ := smoothJointDensity ν₁ ν₂ α₁ α₂ s t₀ / 2
  have hc_pos : 0 < c := half_pos hpos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t₀)) c hc_pos
  have hint := integrable_smoothJointDensity_right (ν₂ := ν₂) hcf₁ hα s
  have hle_on : ∀ t ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2),
      c ≤ smoothJointDensity ν₁ ν₂ α₁ α₂ s t := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have habs := hδ hdist
    rw [Real.dist_eq] at habs
    have hlo := (abs_lt.mp habs).1
    have hc2 : smoothJointDensity ν₁ ν₂ α₁ α₂ s t₀ = 2 * c := by dsimp only [c]; ring
    linarith
  have hlow := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    hint.integrableOn measurableSet_Icc hle_on
  have hsub : ∫ t in Icc (t₀ - δ / 2) (t₀ + δ / 2), smoothJointDensity ν₁ ν₂ α₁ α₂ s t ≤
      smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
    rw [smoothMargDensity_def]
    exact setIntegral_le_integral hint (ae_of_all _ (smoothJointDensity_nonneg ν₁ ν₂ hα.le s))
  have hconst : ∫ _ in Icc (t₀ - δ / 2) (t₀ + δ / 2), c = δ * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      show (t₀ + δ / 2) - (t₀ - δ / 2) = δ by ring, ENNReal.toReal_ofReal hδ_pos.le]
  linarith [mul_pos hδ_pos hc_pos]

/-- If `smoothMargDensity ν₁ ν₂ α₁ α₂ s = 0` under `Integrable (charFun ν₁)` and `0 < α₁ + α₂`,
then `smoothJointDensity ν₁ ν₂ α₁ α₂ s t = 0` for every `t : ℝ`. -/
theorem smoothJointDensity_eq_zero_of_smoothMargDensity_eq_zero {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] (hcf₁ : Integrable (charFun ν₁) volume)
    {α₁ α₂ s : ℝ} (hα : 0 < α₁ + α₂) (h0 : smoothMargDensity ν₁ ν₂ α₁ α₂ s = 0) (t : ℝ) :
    smoothJointDensity ν₁ ν₂ α₁ α₂ s t = 0 := by
  refine le_antisymm ?_ (smoothJointDensity_nonneg ν₁ ν₂ hα.le s t)
  by_contra hgt
  linarith [smoothMargDensity_pos_of_smoothJointDensity_pos (ν₂ := ν₂) hcf₁ hα (lt_of_not_ge hgt)]

/-- On fibers where `0 < α₁ + α₂` and `0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s`, `smoothCondDensity`
equals `smoothJointDensity / smoothMargDensity`. -/
lemma smoothCondDensity_of_pos {ν₁ ν₂ : Measure ℝ} {α₁ α₂ s : ℝ}
    (hα : 0 < α₁ + α₂) (hs : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s) (t : ℝ) :
    smoothCondDensity ν₁ ν₂ α₁ α₂ s t =
      smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
  rw [smoothCondDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hα, hs⟩)

lemma smoothCondDensity_of_not_pos {ν₁ ν₂ : Measure ℝ} {α₁ α₂ s : ℝ}
    (h : ¬ (0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s)) (t : ℝ) :
    smoothCondDensity ν₁ ν₂ α₁ α₂ s t = gaussianPDFReal 0 1 t := by
  rw [smoothCondDensity_def]; split_ifs; rfl

/-- Unconditional nonnegativity of `smoothCondDensity`. -/
theorem smoothCondDensity_nonneg (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ s t : ℝ) : 0 ≤ smoothCondDensity ν₁ ν₂ α₁ α₂ s t := by
  by_cases h : 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s
  · rw [smoothCondDensity_of_pos h.1 h.2]
    exact div_nonneg (smoothJointDensity_nonneg ν₁ ν₂ h.1.le s t) h.2.le
  · rw [smoothCondDensity_of_not_pos h]; exact gaussianPDFReal_nonneg 0 1 t

/-- Joint Borel measurability of `smoothCondDensity ν₁ ν₂ α₁ α₂` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_smoothCondDensity (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ : ℝ) : Measurable (fun p : ℝ × ℝ ↦ smoothCondDensity ν₁ ν₂ α₁ α₂ p.1 p.2) := by
  simp_rw [smoothCondDensity_def]
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ p.1} := by
    change MeasurableSet ({p : ℝ × ℝ | (0 : ℝ) < α₁ + α₂} ∩
      {p : ℝ × ℝ | (0 : ℝ) < smoothMargDensity ν₁ ν₂ α₁ α₂ p.1})
    exact (measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_lt measurable_const
        ((measurable_smoothMargDensity ν₁ ν₂ α₁ α₂).comp measurable_fst))
  exact Measurable.ite hset
    ((measurable_smoothJointDensity ν₁ ν₂ α₁ α₂).div
      ((measurable_smoothMargDensity ν₁ ν₂ α₁ α₂).comp measurable_fst))
    ((measurable_gaussianPDFReal 0 1).comp measurable_snd)

/-- Unconditional integrability of `smoothCondDensity ν₁ ν₂ α₁ α₂ s` on every fiber `s : ℝ`. -/
theorem integrable_smoothCondDensity (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ s : ℝ) : Integrable (smoothCondDensity ν₁ ν₂ α₁ α₂ s) volume := by
  by_cases h : 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s
  · have hint_j : Integrable (smoothJointDensity ν₁ ν₂ α₁ α₂ s) volume := by
      by_contra hni
      have h0 : smoothMargDensity ν₁ ν₂ α₁ α₂ s = 0 := by
        rw [smoothMargDensity_def]; exact integral_undef hni
      linarith [h.2]
    simpa only [funext (smoothCondDensity_of_pos h.1 h.2)] using hint_j.div_const _
  · simpa only [funext (smoothCondDensity_of_not_pos h)] using integrable_gaussianPDFReal 0 1

/-- Every fiber density `smoothCondDensity ν₁ ν₂ α₁ α₂ s` integrates to `1` over `ℝ`. -/
theorem integral_smoothCondDensity_eq_one (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ s : ℝ) :
    ∫ t : ℝ, smoothCondDensity ν₁ ν₂ α₁ α₂ s t = 1 := by
  by_cases h : 0 < α₁ + α₂ ∧ 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s
  · simp_rw [smoothCondDensity_of_pos h.1 h.2]
    rw [integral_div, ← smoothMargDensity_def]; exact div_self h.2.ne'
  · simp_rw [smoothCondDensity_of_not_pos h]; exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Fiber evaluation of `smoothCondKernel ν₁ ν₂ α₁ α₂`. -/
theorem smoothCondKernel_apply (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ s : ℝ) : smoothCondKernel ν₁ ν₂ α₁ α₂ s =
      volume.withDensity (fun t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t)) := by
  have hm : Measurable
      (Function.uncurry fun s t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t)) :=
    ENNReal.measurable_ofReal.comp (measurable_smoothCondDensity ν₁ ν₂ α₁ α₂)
  rw [smoothCondKernel_eq_withDensity, Kernel.withDensity_apply _ hm, Kernel.const_apply]

/-- When `0 < α₁ + α₂` and `0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s`, the fiber measure
`smoothCondKernel ν₁ ν₂ α₁ α₂ s` has Lebesgue density `smoothJointDensity / smoothMargDensity`. -/
theorem smoothCondKernel_of_pos (ν₁ ν₂ : Measure ℝ)
    {α₁ α₂ s : ℝ} (hα : 0 < α₁ + α₂) (hs : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s) :
    smoothCondKernel ν₁ ν₂ α₁ α₂ s =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s)) := by
  rw [smoothCondKernel_apply]; congr with t; rw [smoothCondDensity_of_pos hα hs]

/-- Unconditional Markov-kernel instance for `smoothCondKernel ν₁ ν₂ α₁ α₂`. -/
instance isMarkovKernel_smoothCondKernel (ν₁ ν₂ : Measure ℝ) (α₁ α₂ : ℝ) :
    IsMarkovKernel (smoothCondKernel ν₁ ν₂ α₁ α₂) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [smoothCondKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_smoothCondDensity ν₁ ν₂ α₁ α₂ s)
      (ae_of_all _ (smoothCondDensity_nonneg ν₁ ν₂ α₁ α₂ s)),
    integral_smoothCondDensity_eq_one ν₁ ν₂ α₁ α₂ s, ENNReal.ofReal_one]

/-- Every fiber measure `smoothCondKernel ν₁ ν₂ α₁ α₂ s` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_smoothCondKernel (ν₁ ν₂ : Measure ℝ) (α₁ α₂ s : ℝ) :
    NullSingletonClass (smoothCondKernel ν₁ ν₂ α₁ α₂ s) :=
  ⟨fun x ↦ by
    rw [smoothCondKernel_eq_withDensity]
    refine Kernel.withDensity_absolutelyContinuous _ s ?_
    rw [Kernel.const_apply]; exact measure_singleton x⟩

/-- Integral formula for `cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) d` on every fiber `s : ℝ`. -/
theorem cdf_smoothCondKernel_eq (ν₁ ν₂ : Measure ℝ)
    (α₁ α₂ s d : ℝ) : cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) d =
      ∫ t in Iic d, smoothCondDensity ν₁ ν₂ α₁ α₂ s t := by
  rw [cdf_eq_real, Measure.real, smoothCondKernel_apply, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_smoothCondDensity ν₁ ν₂ α₁ α₂ s).integrableOn
      (ae_of_all _ (smoothCondDensity_nonneg ν₁ ν₂ α₁ α₂ s)),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun t _ ↦ smoothCondDensity_nonneg ν₁ ν₂ α₁ α₂ s t)]

/-- Integral formula for `cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) d` when `0 < α₁ + α₂` and
`0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s`. -/
theorem cdf_smoothCondKernel_of_pos (ν₁ ν₂ : Measure ℝ)
    {α₁ α₂ s : ℝ} (hα : 0 < α₁ + α₂) (hs : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s) (d : ℝ) :
    cdf (smoothCondKernel ν₁ ν₂ α₁ α₂ s) d =
      ∫ t in Iic d, smoothJointDensity ν₁ ν₂ α₁ α₂ s t / smoothMargDensity ν₁ ν₂ α₁ α₂ s := by
  rw [cdf_smoothCondKernel_eq]
  exact setIntegral_congr_fun measurableSet_Iic fun t _ ↦ smoothCondDensity_of_pos hα hs t

/-- 2D Fubini change-of-variables identity: pushing `ν₁.prod ν₂` forward by
`p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)` yields `volume.withDensity` of `smoothJointDensity`
whenever `ν₁, ν₂` are finite measures with integrable characteristic functions and
`0 < α₁ + α₂`. -/
theorem map_linear_prod_eq_withDensity_smoothJointDensity
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)) =
      volume.withDensity (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2)) := by
  set α₀ : ℝ := α₁ + α₂
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)
  have hL : Measurable L := measurable_linearPair α₁ α₂
  have hd1 := Measure.eq_withDensity_charFunDensity hcf₁
  have hd2 := Measure.eq_withDensity_charFunDensity hcf₂
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (ν₁.charFunDensity x)) :=
    ENNReal.measurable_ofReal.comp Measure.continuous_charFunDensity.measurable
  have hm2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (ν₂.charFunDensity y)) :=
    ENNReal.measurable_ofReal.comp Measure.continuous_charFunDensity.measurable
  ext A hA
  let indA : ℝ × ℝ → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hindA : Measurable indA := measurable_const.indicator hA
  have hLHS0 : ((ν₁.prod ν₂).map L) A =
      ∫⁻ x₁ : ℝ, ENNReal.ofReal (ν₁.charFunDensity x₁) *
        (volume.withDensity fun x₂ ↦ ENNReal.ofReal (ν₂.charFunDensity x₂))
          (Prod.mk x₁ ⁻¹' (L ⁻¹' A)) := by
    conv_lhs =>
      rw [Measure.map_apply hL hA, hd1, hd2, Measure.prod_apply (hL hA),
        lintegral_withDensity_eq_lintegral_mul _ hm1 (measurable_measure_prodMk_left (hL hA))]
    rfl
  have hLHS : ∫⁻ x₁ : ℝ, ENNReal.ofReal (ν₁.charFunDensity x₁) *
      (volume.withDensity fun x₂ ↦ ENNReal.ofReal (ν₂.charFunDensity x₂))
        (Prod.mk x₁ ⁻¹' (L ⁻¹' A)) =
      ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, indA (L (x₁, x₂)) *
        (ENNReal.ofReal (ν₁.charFunDensity x₁) * ENNReal.ofReal (ν₂.charFunDensity x₂)) := by
    refine lintegral_congr fun x₁ ↦ ?_
    rw [withDensity_apply _ (measurable_prodMk_left (hL hA)),
      ← lintegral_indicator (measurable_prodMk_left (hL hA)),
      ← lintegral_const_mul _ (hm2.indicator (measurable_prodMk_left (hL hA)))]
    refine lintegral_congr fun x₂ ↦ ?_
    by_cases hmem : L (x₁, x₂) ∈ A
    · have hm' : x₂ ∈ Prod.mk x₁ ⁻¹' (L ⁻¹' A) := hmem
      simp [indA, Set.indicator_of_mem hmem, Set.indicator_of_mem hm']
    · have hm' : x₂ ∉ Prod.mk x₁ ⁻¹' (L ⁻¹' A) := hmem
      simp [indA, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hm']
  rw [hLHS0, hLHS]
  have hshift : ∀ x₁ : ℝ, (∫⁻ x₂ : ℝ, indA (L (x₁, x₂)) *
        (ENNReal.ofReal (ν₁.charFunDensity x₁) * ENNReal.ofReal (ν₂.charFunDensity x₂))) =
      ∫⁻ s : ℝ, indA (s, α₀ * x₁ - α₁ * s) *
        (ENNReal.ofReal (ν₁.charFunDensity x₁) * ENNReal.ofReal (ν₂.charFunDensity (s - x₁))) :=
    fun x₁ ↦ by
      rw [← lintegral_sub_right_eq_self _ x₁]
      refine lintegral_congr fun s ↦ ?_
      have h1 : x₁ + (s - x₁) = s := by ring
      have h2 : α₂ * x₁ - α₁ * (s - x₁) = α₀ * x₁ - α₁ * s := by dsimp only [α₀]; ring
      simp only [L, h1, h2]
  simp_rw [hshift]
  have hmeas_sx : Measurable (fun p : ℝ × ℝ ↦ indA (p.2, α₀ * p.1 - α₁ * p.2) *
      (ENNReal.ofReal (ν₁.charFunDensity p.1) * ENNReal.ofReal (ν₂.charFunDensity (p.2 - p.1)))) :=
    (hindA.comp (measurable_snd.prodMk
      ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)))).mul
      ((hm1.comp measurable_fst).mul (hm2.comp (measurable_snd.sub measurable_fst)))
  rw [lintegral_lintegral_swap hmeas_sx.aemeasurable]
  have hRHS : (volume : Measure (ℝ × ℝ)).withDensity
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2)) A =
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, indA (s, t) * ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ s t) := by
    let F : ℝ × ℝ → ℝ≥0∞ :=
      A.indicator fun q ↦ ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2)
    have hFm : Measurable F :=
      (ENNReal.measurable_ofReal.comp (measurable_smoothJointDensity ν₁ ν₂ α₁ α₂)).indicator hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    change ∫⁻ q : ℝ × ℝ, F q ∂(volume.prod volume) = _
    rw [lintegral_prod F hFm.aemeasurable]
    exact lintegral_congr fun s ↦ lintegral_congr fun t ↦ by by_cases hst : (s, t) ∈ A <;>
      simp [F, indA, hst]
  rw [hRHS]
  refine lintegral_congr fun s ↦ ?_
  let g : ℝ → ℝ≥0∞ := fun t ↦ indA (s, t) *
    (ENNReal.ofReal (ν₁.charFunDensity ((t + α₁ * s) / α₀)) *
      ENNReal.ofReal (ν₂.charFunDensity ((α₂ * s - t) / α₀)))
  have hg_meas : Measurable g :=
    (hindA.comp (measurable_const.prodMk measurable_id)).mul
      ((hm1.comp ((measurable_id.add measurable_const).div_const α₀)).mul
        (hm2.comp ((measurable_const.sub measurable_id).div_const α₀)))
  have hmul : ∫⁻ x₁ : ℝ, g (α₀ * x₁ - α₁ * s) = ENNReal.ofReal α₀⁻¹ * ∫⁻ t : ℝ, g t := by
    have hmap := Real.map_volume_mul_left hα.ne'
    have h1 : ∫⁻ u : ℝ, g (u - α₁ * s) ∂(Measure.map (fun x₁ : ℝ ↦ α₀ * x₁) volume) =
        ∫⁻ x₁ : ℝ, g (α₀ * x₁ - α₁ * s) :=
      lintegral_map (hg_meas.comp (measurable_id.sub measurable_const)) (measurable_const_mul α₀)
    rw [← h1, hmap, lintegral_smul_measure, smul_eq_mul, lintegral_sub_right_eq_self g (α₁ * s),
      abs_of_pos (inv_pos.mpr hα)]
  have hcongr_x₁ : (∫⁻ x₁ : ℝ, indA (s, α₀ * x₁ - α₁ * s) *
      (ENNReal.ofReal (ν₁.charFunDensity x₁) * ENNReal.ofReal (ν₂.charFunDensity (s - x₁)))) =
      ∫⁻ x₁ : ℝ, g (α₀ * x₁ - α₁ * s) := by
    refine lintegral_congr fun x₁ ↦ ?_
    have h1 : ((α₀ * x₁ - α₁ * s) + α₁ * s) / α₀ = x₁ := by rw [div_eq_iff hα.ne']; ring
    have h2 : (α₂ * s - (α₀ * x₁ - α₁ * s)) / α₀ = s - x₁ := by
      rw [div_eq_iff hα.ne']; dsimp only [α₀]; ring
    simp only [g, h1, h2]
  rw [hcongr_x₁, hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t ↦ ?_
  rw [smoothJointDensity_def]
  change ENNReal.ofReal α₀⁻¹ * g t = indA (s, t) * ENNReal.ofReal
    (α₀⁻¹ * ν₁.charFunDensity ((t + α₁ * s) / α₀) * ν₂.charFunDensity ((α₂ * s - t) / α₀))
  dsimp only [g]
  rw [← mul_assoc, mul_comm (ENNReal.ofReal α₀⁻¹) (indA (s, t)), mul_assoc,
    ← ENNReal.ofReal_mul (Measure.charFunDensity_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), mul_assoc]

/-- Joint integrability of `smoothJointDensity ν₁ ν₂ α₁ α₂` on `ℝ × ℝ` when `ν₁, ν₂` are finite
measures with integrable characteristic functions and `0 < α₁ + α₂`. -/
theorem integrable_smoothJointDensity {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    Integrable (fun q : ℝ × ℝ ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2) volume := by
  let J : ℝ × ℝ → ℝ := fun q ↦ smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2
  have hmap := map_linear_prod_eq_withDensity_smoothJointDensity hcf₁ hcf₂ hα
  have h1 : (volume.withDensity fun q : ℝ × ℝ ↦ ENNReal.ofReal (J q)) univ = (ν₁.prod ν₂) univ := by
    rw [← hmap, Measure.map_apply (measurable_linearPair α₁ α₂) MeasurableSet.univ, preimage_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  refine ⟨(continuous_smoothJointDensity ν₁ ν₂ α₁ α₂).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun q : ℝ × ℝ ↦ smoothJointDensity_nonneg ν₁ ν₂ hα.le q.1 q.2)).mpr
    (h1 ▸ measure_lt_top (ν₁.prod ν₂) univ)

/-- Integrability of `smoothMargDensity ν₁ ν₂ α₁ α₂` on `ℝ` when `ν₁, ν₂` are finite measures
with integrable characteristic functions and `0 < α₁ + α₂`. -/
theorem integrable_smoothMargDensity {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) : Integrable (smoothMargDensity ν₁ ν₂ α₁ α₂) volume :=
  (integrable_smoothJointDensity hcf₁ hcf₂ hα).integral_prod_left

/-- Pushing `ν₁.prod ν₂` forward by addition `p ↦ p.1 + p.2` yields `volume.withDensity` of
`smoothMargDensity ν₁ ν₂ α₁ α₂`. -/
theorem map_add_prod_eq_withDensity_smoothMargDensity {ν₁ ν₂ : Measure ℝ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (hcf₁ : Integrable (charFun ν₁) volume)
    (hcf₂ : Integrable (charFun ν₂) volume) {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun s : ℝ ↦ ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ s)) := by
  let L : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)
  have hcomp : (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = ((ν₁.prod ν₂).map L).map Prod.fst :=
    (Measure.map_map measurable_fst (measurable_linearPair α₁ α₂)).symm
  rw [hcomp, map_linear_prod_eq_withDensity_smoothJointDensity hcf₁ hcf₂ hα]
  ext B hB
  let F : ℝ × ℝ → ℝ≥0∞ :=
    (Prod.fst ⁻¹' B).indicator fun q ↦ ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2)
  have hFm : Measurable F := (ENNReal.measurable_ofReal.comp
    (measurable_smoothJointDensity ν₁ ν₂ α₁ α₂)).indicator (measurable_fst hB)
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB),
    withDensity_apply _ hB, ← lintegral_indicator (measurable_fst hB)]
  change ∫⁻ q : ℝ × ℝ, F q ∂(volume.prod volume) =
    ∫⁻ s in B, ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ s)
  rw [lintegral_prod F hFm.aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ B
  · have hmem : ∀ t : ℝ, (s, t) ∈ Prod.fst ⁻¹' B := fun _ ↦ hs
    simp only [F, Set.indicator_of_mem hs, Set.indicator_of_mem (hmem _), smoothMargDensity_def]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_smoothJointDensity_right hcf₁ hα s)
      (ae_of_all _ (smoothJointDensity_nonneg ν₁ ν₂ hα.le s))).symm
  · have hmem : ∀ t : ℝ, (s, t) ∉ Prod.fst ⁻¹' B := fun _ ↦ hs
    simp [F, Set.indicator_of_notMem hs, Set.indicator_of_notMem (hmem _)]

/-- Exact composition-product identity for `smoothCondKernel`: the marginal sum law composed with
`smoothCondKernel ν₁ ν₂ α₁ α₂` equals the joint pushforward of `ν₁.prod ν₂` under
`(x₁, x₂) ↦ (x₁ + x₂, α₂ * x₁ - α₁ * x₂)`. -/
theorem compProd_smoothCondKernel_eq {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    ((ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) ⊗ₘ smoothCondKernel ν₁ ν₂ α₁ α₂ =
      (ν₁.prod ν₂).map (fun p : ℝ × ℝ ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)) := by
  have hmf : Measurable (fun s : ℝ ↦ ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ s)) :=
    ENNReal.measurable_ofReal.comp (measurable_smoothMargDensity ν₁ ν₂ α₁ α₂)
  have hmg : Measurable
      (Function.uncurry fun s t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t)) :=
    ENNReal.measurable_ofReal.comp (measurable_smoothCondDensity ν₁ ν₂ α₁ α₂)
  have _ : IsSFiniteKernel (Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun s t ↦ ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ s t))) := by
    rw [← smoothCondKernel_eq_withDensity]; infer_instance
  rw [map_add_prod_eq_withDensity_smoothMargDensity hcf₁ hcf₂ hα,
    map_linear_prod_eq_withDensity_smoothJointDensity hcf₁ hcf₂ hα, smoothCondKernel_eq_withDensity,
    Measure.withDensity_compProd_withDensity hmf hmg, Measure.compProd_const]
  change (volume : Measure (ℝ × ℝ)).withDensity (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (smoothMargDensity ν₁ ν₂ α₁ α₂ q.1) *
        ENNReal.ofReal (smoothCondDensity ν₁ ν₂ α₁ α₂ q.1 q.2)) =
    (volume : Measure (ℝ × ℝ)).withDensity (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (smoothJointDensity ν₁ ν₂ α₁ α₂ q.1 q.2))
  congr with ⟨s, t⟩
  by_cases hs : 0 < smoothMargDensity ν₁ ν₂ α₁ α₂ s
  · rw [smoothCondDensity_of_pos hα hs, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
  · have hm0 : smoothMargDensity ν₁ ν₂ α₁ α₂ s = 0 :=
      le_antisymm (not_lt.mp hs) (smoothMargDensity_nonneg ν₁ ν₂ hα.le s)
    rw [hm0, smoothJointDensity_eq_zero_of_smoothMargDensity_eq_zero hcf₁ hα hm0 t,
      ENNReal.ofReal_zero, zero_mul]

/-- Almost-everywhere identification of Mathlib's `condDistrib` with `smoothCondKernel` for
independent `X₁ ~ ν₁` and `X₂ ~ ν₂` whose laws have integrable characteristic functions. -/
theorem condDistrib_ae_eq_smoothCondKernel
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₁ X₂ : Ω' → ℝ} {ν₁ ν₂ : Measure ℝ}
    (hX₁ : HasLaw X₁ ν₁ P') (hX₂ : HasLaw X₂ ν₂ P') (hind : IndepFun X₁ X₂ P')
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂) :
    condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P'
      =ᵐ[P'.map (fun ω' ↦ X₁ ω' + X₂ ω')] smoothCondKernel ν₁ ν₂ α₁ α₂ := by
  have _ : IsProbabilityMeasure ν₁ :=
    hX₁.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₂ :=
    hX₂.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
  let X₀ : Ω' → ℝ := fun ω' ↦ X₁ ω' + X₂ ω'
  let T₀ : Ω' → ℝ := fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω'
  have hprod : P'.map (fun ω' ↦ (X₁ ω', X₂ ω')) = ν₁.prod ν₂ := by
    rw [hind.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable, hX₁.map_eq, hX₂.map_eq]
  have hsum_eq : P'.map X₀ = (ν₁.prod ν₂).map (fun p ↦ p.1 + p.2) := by
    have h1 : (P'.map (fun ω' ↦ (X₁ ω', X₂ ω'))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = P'.map X₀ :=
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.add measurable_snd).aemeasurable
        (hX₁.aemeasurable.prodMk hX₂.aemeasurable)
    rw [← h1, hprod]
  have hpair_eq : P'.map (fun ω' ↦ (X₀ ω', T₀ ω')) =
      (ν₁.prod ν₂).map (fun p ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)) := by
    have h2 : (P'.map (fun ω' ↦ (X₁ ω', X₂ ω'))).map
        (fun p : ℝ × ℝ ↦ (p.1 + p.2, α₂ * p.1 - α₁ * p.2)) = P'.map (fun ω' ↦ (X₀ ω', T₀ ω')) :=
      AEMeasurable.map_map_of_aemeasurable (measurable_linearPair α₁ α₂).aemeasurable
        (hX₁.aemeasurable.prodMk hX₂.aemeasurable)
    rw [← h2, hprod]
  refine condDistrib_ae_eq_of_measure_eq_compProd (X := X₀) (Y := T₀)
    (hX₁.aemeasurable.add hX₂.aemeasurable)
    ((hX₁.aemeasurable.const_mul α₂).sub (hX₂.aemeasurable.const_mul α₁)) ?_
  rw [hpair_eq, hsum_eq, compProd_smoothCondKernel_eq hcf₁ hcf₂ hα]

/-- For independent `X₁ ~ ν₁`, `X₂ ~ ν₂` with integrable characteristic functions and `Y₀` having
law `P'.map (X₁ + X₂)` under `P`, `condQuantileMap` evaluated at `condDistrib` agrees `P`-almost
everywhere with `condQuantileMap` evaluated at `smoothCondKernel ν₁ ν₂ α₁ α₂`. -/
theorem condQuantileMap_condDistrib_ae_eq_smoothCondKernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X₁ X₂ : Ω' → ℝ} {ν₁ ν₂ : Measure ℝ}
    (hX₁ : HasLaw X₁ ν₁ P') (hX₂ : HasLaw X₂ ν₂ P') (hind : IndepFun X₁ X₂ P')
    (hcf₁ : Integrable (charFun ν₁) volume) (hcf₂ : Integrable (charFun ν₂) volume)
    {α₁ α₂ : ℝ} (hα : 0 < α₁ + α₂)
    {Y₀ : Ω → ℝ} (hY₀ : HasLaw Y₀ (P'.map (fun ω' ↦ X₁ ω' + X₂ ω')) P)
    (vV : ℝ≥0) (V₀ : Ω → ℝ) :
    (fun ω ↦ condQuantileMap
        (condDistrib (fun ω' ↦ α₂ * X₁ ω' - α₁ * X₂ ω') (fun ω' ↦ X₁ ω' + X₂ ω') P')
        vV (Y₀ ω) (V₀ ω)) =ᵐ[P]
      (fun ω ↦ condQuantileMap (smoothCondKernel ν₁ ν₂ α₁ α₂) vV (Y₀ ω) (V₀ ω)) := by
  have hae := condDistrib_ae_eq_smoothCondKernel hX₁ hX₂ hind hcf₁ hcf₂ hα
  rw [← hY₀.map_eq] at hae
  filter_upwards [ae_of_ae_map hY₀.aemeasurable hae] with ω hω
  simp only [condQuantileMap_def, hω]

end SmoothCondKernel

end ProbabilityTheory
