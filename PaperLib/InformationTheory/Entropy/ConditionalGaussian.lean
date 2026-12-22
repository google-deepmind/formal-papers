module

public import PaperLib.InformationTheory.Entropy.ConditionalDifferential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.InformationTheory.Entropy.CompactGroup
import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Conditional Gaussian Differential Entropy, Thomas's Lemma, and Conditional EPI

This module develops conditional differential entropy inequalities involving Gaussian laws on
finite-dimensional Euclidean spaces and on `ℝ`:

1. **Block-split conditional differential entropy and Thomas's lemma**:
   - The canonical coordinate-splitting measurable equivalence `InformationTheory.blockSplitEquiv`
     mapping `EuclideanSpace ℝ (ιS ⊕ ιSc)` to `EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS`
     (conditioning block first, target block second) and the genuine conditional differential
     entropy `InformationTheory.condMultivariateDiffEntropy`.
   - Translation invariance `InformationTheory.relDiffEntropy_volume_map_add_const` on
     `EuclideanSpace ℝ ι`.
   - Linear-shear upper bound `InformationTheory.condMultivariateDiffEntropy_le_map_sub_linear`:
     conditioning and subtracting any linear function of the conditioning block never exceeds the
     unconditional differential entropy of the linear residual.
   - Exact evaluation `InformationTheory.condMultivariateDiffEntropy_multivariateGaussian` for
     positive-definite multivariate Gaussians in terms of the Schur complement
     `Matrix.gaussianCondCov`.
   - Finite-entropy integrability extraction
     `InformationTheory.ae_relDiffEntropy_condKernel_ne_bot_and_integrable` via the relative-entropy
     chain rule against the standard Gaussian.
   - **Thomas's lemma (1987, Lemma 1)**:
     `InformationTheory.condMultivariateDiffEntropy_le_multivariateGaussian` and
     `InformationTheory.condMultivariateDiffEntropy_le_multivariateGaussian_of_ne_bot`, showing
     that among square-integrable joint laws with positive-definite covariance `K`, the centered
     jointly Gaussian law `N(0, K)` maximizes conditional differential entropy `h(X_S | X_{S^c})`.

2. **One-dimensional conditional differential entropy variance upper bound**:
   - `InformationTheory.condDiffEntropy_le_half_log_integral_variance`: Jensen's inequality for
     `Real.log` combined with the 1D Gaussian maximum-entropy bound yields
     `condDiffEntropy ρ ≤ 2⁻¹ * Real.log (2 * π * e * ∫ a, Var[id; ρ.condKernel a] ∂ρ.fst)`.
   - Kernel additive convolution `InformationTheory.kernelConv`, integrability of Gaussian-smoothed
     fiber entropies `InformationTheory.integrable_toReal_diffEntropy_conv_gaussianReal`, and the
     smoothed variance bound `InformationTheory.condDiffEntropyReal_kernelConv_gaussianReal_le`.

3. **One-dimensional conditional Shannon entropy power inequality for Gaussian-smoothed kernels**:
   - Convexity `InformationTheory.convexOn_half_log_sq_mul_exp_add` of
     `t ↦ 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * t) + c)` on `ℝ` for `0 < c`.
   - `InformationTheory.condDiffEntropyReal_gaussianSmoothed_epi`: for any Markov kernel `κ` with
     square-integrable second moments and `|b| < 1`, combining the unconditional 1D Shannon EPI
     for Gaussian-smoothed laws with Jensen's inequality yields the conditional EPI
     `2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂) + 2 * π * e * (1 - b ^ 2)) ≤ h₁`.

## Main declarations

- `InformationTheory.blockSplitEquiv`, `InformationTheory.blockSplitEquiv_def`,
  `InformationTheory.blockSplitEquiv_apply`, `InformationTheory.blockSplitEquiv_symm_apply`.
- `InformationTheory.condMultivariateDiffEntropy`,
  `InformationTheory.condMultivariateDiffEntropy_def`,
  `InformationTheory.condMultivariateDiffEntropy_zero`.
- `InformationTheory.relDiffEntropy_volume_map_add_const`,
  `InformationTheory.relDiffEntropy_volume_map_sub_const`.
- `InformationTheory.condMultivariateDiffEntropy_le_map_sub_linear`,
  `InformationTheory.condMultivariateDiffEntropy_multivariateGaussian`,
  `InformationTheory.ae_relDiffEntropy_condKernel_ne_bot_and_integrable`,
  `InformationTheory.condMultivariateDiffEntropy_le_multivariateGaussian`,
  `InformationTheory.condMultivariateDiffEntropy_le_multivariateGaussian_of_ne_bot`.
- `InformationTheory.condDiffEntropy_le_half_log_integral_variance`,
  `InformationTheory.kernelConv`, `InformationTheory.kernelConv_def`,
  `InformationTheory.kernelConv_apply`, `InformationTheory.instIsMarkovKernelKernelConv`,
  `InformationTheory.integrable_toReal_diffEntropy_conv_gaussianReal`,
  `InformationTheory.condDiffEntropyReal_kernelConv_gaussianReal_le`,
  `InformationTheory.condDiffEntropyReal_kernelConv_gaussianReal_one_le`.
- `InformationTheory.convexOn_half_log_sq_mul_exp_add`,
  `InformationTheory.condDiffEntropyReal_gaussianSmoothed_epi`.

## References

* G. Chung, S. Sridharan, S. Vishwanath, C. S. Hwang, *On the Capacity of Partially Cognitive
  Radios*, arXiv:0812.4985 (2008) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace InformationTheory

private lemma isProbMeasure_map_of_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-! ### 1. Block-Split Conditional Differential Entropy and Thomas's Lemma -/

section BlockSplitConditional

/-- Canonical measurable equivalence splitting `EuclideanSpace ℝ (ιS ⊕ ιSc)` into the conditioning
block `EuclideanSpace ℝ ιSc` (first coordinate) and the target block `EuclideanSpace ℝ ιS`
(second coordinate). -/
noncomputable def blockSplitEquiv (ιS ιSc : Type*) [Fintype ιS] [Fintype ιSc] :
    EuclideanSpace ℝ (ιS ⊕ ιSc) ≃ᵐ EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιS) (κ := ιSc)).toHomeomorph.toMeasurableEquiv.trans
    MeasurableEquiv.prodComm

/-- Definitional unfolding of `blockSplitEquiv`. -/
theorem blockSplitEquiv_def (ιS ιSc : Type*) [Fintype ιS] [Fintype ιSc] :
    blockSplitEquiv ιS ιSc =
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιS)
        (κ := ιSc)).toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.prodComm := by
  rfl

/-- Evaluation of `blockSplitEquiv` in terms of `EuclideanSpace.sumEquivProd`. -/
@[simp]
theorem blockSplitEquiv_apply {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc]
    (x : EuclideanSpace ℝ (ιS ⊕ ιSc)) :
    blockSplitEquiv ιS ιSc x =
      ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) := by
  rfl

/-- Evaluation of `(blockSplitEquiv ιS ιSc).symm` in terms of `EuclideanSpace.sumEquivProd.symm`. -/
@[simp]
theorem blockSplitEquiv_symm_apply {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc]
    (p : EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) :
    (blockSplitEquiv ιS ιSc).symm p = EuclideanSpace.sumEquivProd.symm (p.2, p.1) := by
  rfl

/-- Genuine conditional differential entropy `h(X_S | X_{S^c})` of a finite measure `μ` on
`EuclideanSpace ℝ (ιS ⊕ ιSc)`, defined via disintegration of `μ.map (blockSplitEquiv ιS ιSc)` as
`∫ y, (relDiffEntropy volume (ρ.condKernel y)).toReal ∂ρ.fst`. -/
noncomputable def condMultivariateDiffEntropy {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc]
    (μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))) [IsFiniteMeasure μ] : ℝ :=
  condRelDiffEntropy volume (μ.map (blockSplitEquiv ιS ιSc))

/-- Definitional unfolding of `condMultivariateDiffEntropy`. -/
theorem condMultivariateDiffEntropy_def {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc]
    (μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))) [IsFiniteMeasure μ] :
    condMultivariateDiffEntropy μ = condRelDiffEntropy volume (μ.map (blockSplitEquiv ιS ιSc)) := by
  rfl

/-- Conditional differential entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem condMultivariateDiffEntropy_zero {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc] :
    condMultivariateDiffEntropy (0 : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))) = 0 := by
  simp [condMultivariateDiffEntropy_def]

private lemma boltzmannEntropy_map_measurableEmbedding' {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have := hf.sigmaFinite_map (μ := m)
  have := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- **Translation invariance of multivariate Lebesgue differential entropy**: shifting a
sigma-finite measure on `EuclideanSpace ℝ ι` by a constant vector `c` leaves
`relDiffEntropy volume` unchanged. -/
@[simp]
theorem relDiffEntropy_volume_map_add_const {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [SigmaFinite μ] (c : EuclideanSpace ℝ ι) :
    relDiffEntropy volume (μ.map fun x ↦ x + c) = relDiffEntropy volume μ := by
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := MeasurableEquiv.addRight c
  have he : (e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = fun x ↦ x + c := funext fun _ ↦ rfl
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map e = volume := by
    rw [he]; exact map_add_right_eq_self volume c
  rw [relDiffEntropy_def, relDiffEntropy_def, ← he]
  nth_rw 1 [← hvol]
  rw [boltzmannEntropy_map_measurableEmbedding' e.measurableEmbedding]

/-- Subtracting a constant vector on `EuclideanSpace ℝ ι` leaves `relDiffEntropy volume`
unchanged. -/
@[simp]
theorem relDiffEntropy_volume_map_sub_const {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [SigmaFinite μ] (c : EuclideanSpace ℝ ι) :
    relDiffEntropy volume (μ.map fun x ↦ x - c) = relDiffEntropy volume μ := by
  simp [sub_eq_add_neg]

private lemma condMultivariateDiffEntropy_le_map_sub_linear_aux {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc] [DecidableEq ιSc]
    {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ιS ιSc ℝ)
    (hae : ∀ᵐ y ∂(μ.map (blockSplitEquiv ιS ιSc)).fst,
      relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y) ≠ ⊥)
    (hint : Integrable (fun y ↦
      (relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y)).toReal)
      (μ.map (blockSplitEquiv ιS ιSc)).fst) :
    multivariateDiffEntropy (μ.map fun x ↦
        (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1) ≠ ⊥ ∧
      condMultivariateDiffEntropy μ ≤
        (multivariateDiffEntropy (μ.map fun x ↦
          (blockSplitEquiv ιS ιSc x).2 -
            A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1)).toReal := by
  let ρ : Measure (EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) := μ.map (blockSplitEquiv ιS ιSc)
  let T : EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS →
      EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS :=
    fun p ↦ (p.1, p.2 - A.toEuclideanLin p.1)
  have hA_cont : Continuous A.toEuclideanLin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hT_meas : Measurable T := by fun_prop
  let κ : Kernel (EuclideanSpace ℝ ιSc) (EuclideanSpace ℝ ιS) :=
    Kernel.mk (fun y ↦ (ρ.condKernel y).map fun x ↦ x - A.toEuclideanLin y) (by
      have hmap : (fun y ↦ (ρ.condKernel y).map fun x ↦ x - A.toEuclideanLin y) =
          fun y ↦ (Kernel.id ×ₖ ρ.condKernel).map (fun p ↦ p.2 - A.toEuclideanLin p.1) y := by
        funext y
        rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [hmap]
      exact ((Kernel.id ×ₖ ρ.condKernel).map (fun p ↦ p.2 - A.toEuclideanLin p.1)).measurable)
  have : IsMarkovKernel κ := ⟨fun y ↦ isProbMeasure_map_of_meas (by fun_prop)⟩
  have hκ_apply (y : EuclideanSpace ℝ ιSc) :
      κ y = (ρ.condKernel y).map fun x ↦ x - A.toEuclideanLin y := rfl
  have hcomp_eq : κ ∘ₘ ρ.fst =
      μ.map fun x ↦
        (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1 := by
    have hTρ : ρ.map T = ρ.fst ⊗ₘ κ := by
      ext s hs
      rw [Measure.map_apply hT_meas hs, ← Measure.disintegrate ρ ρ.condKernel,
        Measure.compProd_apply (hT_meas hs), Measure.compProd_apply hs, Measure.fst_compProd]
      refine lintegral_congr fun y ↦ ?_
      rw [hκ_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl
    have hsnd : (ρ.fst ⊗ₘ κ).snd = κ ∘ₘ ρ.fst := Measure.snd_compProd ρ.fst κ
    rw [← hsnd, ← hTρ, Measure.snd, Measure.map_map measurable_snd hT_meas,
      Measure.map_map (measurable_snd.comp hT_meas) (blockSplitEquiv ιS ιSc).measurable]
    rfl
  have h2_res : MemLp id 2 (κ ∘ₘ ρ.fst) := by
    rw [hcomp_eq]
    have hL_meas : Measurable fun x : EuclideanSpace ℝ (ιS ⊕ ιSc) ↦
        (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1 := by
      fun_prop
    rw [memLp_map_measure_iff aestronglyMeasurable_id hL_meas.aemeasurable]
    have h1 : MemLp (fun x : EuclideanSpace ℝ (ιS ⊕ ιSc) ↦ (blockSplitEquiv ιS ιSc x).2) 2 μ := by
      have : (fun x : EuclideanSpace ℝ (ιS ⊕ ιSc) ↦ (blockSplitEquiv ιS ιSc x).2) =
          (ContinuousLinearMap.fst ℝ _ _).comp
            (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιS) (κ := ιSc)).toContinuousLinearMap :=
        rfl
      rw [this]; exact hμ.continuousLinearMap_comp _
    have h2 : MemLp (fun x : EuclideanSpace ℝ (ιS ⊕ ιSc) ↦
        A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1) 2 μ := by
      have : (fun x : EuclideanSpace ℝ (ιS ⊕ ιSc) ↦
          A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1) =
          (A.toEuclideanLin.toContinuousLinearMap.comp
            ((ContinuousLinearMap.snd ℝ _ _).comp
              (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιS)
                (κ := ιSc)).toContinuousLinearMap)) :=
        rfl
      rw [this]; exact hμ.continuousLinearMap_comp _
    exact h1.sub h2
  have hrel_eq (y : EuclideanSpace ℝ ιSc) :
      relDiffEntropy volume (κ y) = relDiffEntropy volume (ρ.condKernel y) := by
    rw [hκ_apply, relDiffEntropy_volume_map_sub_const]
  have hae' : ∀ᵐ y ∂ρ.fst, relDiffEntropy volume (κ y) ≠ ⊥ :=
    hae.mono fun y hy ↦ by rwa [hrel_eq]
  have hint' : Integrable (fun y ↦ (relDiffEntropy volume (κ y)).toReal) ρ.fst := by
    simpa only [hrel_eq] using hint
  obtain ⟨_, hne_bot, _⟩ := mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2_res hae' hint'
  have hmi := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2_res hae' hint'
  have hnn : 0 ≤ (mutualInfo (ρ.fst ⊗ₘ κ)).toReal := ENNReal.toReal_nonneg
  have hcond_eq : condDiffEntropyReal volume ρ.fst κ = condMultivariateDiffEntropy μ := by
    rw [condDiffEntropyReal_def, condMultivariateDiffEntropy_def, condRelDiffEntropy_def]
    simp_rw [hrel_eq]
    rfl
  rw [hcond_eq, hcomp_eq, ← multivariateDiffEntropy_def] at hmi
  rw [hcomp_eq, ← multivariateDiffEntropy_def] at hne_bot
  exact ⟨hne_bot, by linarith⟩

/-- **Linear-shear upper bound (conditioning reduces entropy)**: for any square-integrable
probability measure `μ` on `EuclideanSpace ℝ (ιS ⊕ ιSc)` and any matrix `A : Matrix ιS ιSc ℝ`,
the genuine conditional differential entropy `h(X_S | X_{S^c})` is bounded above by the
unconditional differential entropy of the linear residual `X_S - A X_{S^c}`. -/
theorem condMultivariateDiffEntropy_le_map_sub_linear {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc] [DecidableEq ιSc]
    {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix ιS ιSc ℝ)
    (hae : ∀ᵐ y ∂(μ.map (blockSplitEquiv ιS ιSc)).fst,
      relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y) ≠ ⊥)
    (hint : Integrable (fun y ↦
      (relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y)).toReal)
      (μ.map (blockSplitEquiv ιS ιSc)).fst) :
    condMultivariateDiffEntropy μ ≤
      (multivariateDiffEntropy (μ.map fun x ↦
        (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1)).toReal :=
  (condMultivariateDiffEntropy_le_map_sub_linear_aux hμ A hae hint).2

/-- **Closed-form conditional differential entropy of a multivariate Gaussian**: for any mean `m`
and any positive-definite covariance matrix `K` on `ιS ⊕ ιSc`, the genuine conditional differential
entropy `h(X_S | X_{S^c})` equals
`(Fintype.card ιS / 2) * log (2πe) + 2⁻¹ * log (det K.gaussianCondCov)`. -/
theorem condMultivariateDiffEntropy_multivariateGaussian {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc] [DecidableEq ιS] [DecidableEq ιSc]
    (m : EuclideanSpace ℝ (ιS ⊕ ιSc)) {K : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ} (hK : K.PosDef) :
    condMultivariateDiffEntropy (multivariateGaussian m K) =
      (Fintype.card ιS : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.log K.gaussianCondCov.det := by
  let ρ : Measure (EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) :=
    (multivariateGaussian m K).map (blockSplitEquiv ιS ιSc)
  have hsplit_fn : (blockSplitEquiv ιS ιSc : EuclideanSpace ℝ (ιS ⊕ ιSc) →
      EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) =
      fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) :=
    funext fun x ↦ blockSplitEquiv_apply x
  have hρ_eq : ρ =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (K.submatrix Sum.inr Sum.inr) ⊗ₘ
        m.gaussianCondKernel K := by
    dsimp only [ρ]
    rw [hsplit_fn]
    exact EuclideanSpace.map_snd_fst_multivariateGaussian m hK.posSemidef
  have hfst : ρ.fst =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (K.submatrix Sum.inr Sum.inr) := by
    rw [hρ_eq, Measure.fst_compProd]
  have hdis : ρ = ρ.fst ⊗ₘ m.gaussianCondKernel K := by rw [hfst, hρ_eq]
  have hkern : ∀ᵐ y ∂ρ.fst, m.gaussianCondKernel K y = ρ.condKernel y :=
    ProbabilityTheory.eq_condKernel_of_measure_eq_compProd (m.gaussianCondKernel K) hdis
  have hKcond : K.gaussianCondCov.PosDef := hK.gaussianCondCov
  have hae : (fun y ↦ (relDiffEntropy volume (ρ.condKernel y)).toReal) =ᵐ[ρ.fst]
      fun _ ↦ (Fintype.card ιS : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.log K.gaussianCondCov.det := by
    filter_upwards [hkern] with y hy
    rw [← hy, EuclideanSpace.gaussianCondKernel_apply,
      toReal_relDiffEntropy_multivariateGaussian _ hKcond]
    ring
  rw [condMultivariateDiffEntropy_def, condRelDiffEntropy_def]
  change ∫ y, (relDiffEntropy volume (ρ.condKernel y)).toReal ∂ρ.fst = _
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma covMatrix_map_toEuclideanLin {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {μ : Measure (EuclideanSpace ℝ ι₂)} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (M : Matrix ι₁ ι₂ ℝ) :
    TauCeti.covMatrix (μ.map M.toEuclideanLin) = M * TauCeti.covMatrix μ * M.transpose := by
  classical
  have := Fintype.ofFinite ι₁
  let L : EuclideanSpace ℝ ι₂ →L[ℝ] EuclideanSpace ℝ ι₁ := M.toEuclideanLin.toContinuousLinearMap
  have hmap_memLp : MemLp id 2 (μ.map M.toEuclideanLin) :=
    (memLp_map_measure_iff aestronglyMeasurable_id L.measurable.aemeasurable).mpr
      (hμ.continuousLinearMap_comp L)
  have hadj (x : EuclideanSpace ℝ ι₁) : L.adjoint x = M.transpose.toEuclideanLin x := by
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪M.toEuclideanLin y, x⟫ = ⟪y, M.transpose.toEuclideanLin x⟫
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  ext i j
  have hbilin := covarianceBilin_map (μ := μ) hμ L (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  have hLmap : μ.map L = μ.map M.toEuclideanLin := rfl
  rw [hLmap, TauCeti.covarianceBilin_eq_covMatrix _ hmap_memLp,
    TauCeti.covarianceBilin_eq_covMatrix _ hμ, hadj, hadj] at hbilin
  have hsingle (A : Matrix ι₁ ι₁ ℝ) :
      ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single j 1)⟫ = A i j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, EuclideanSpace.single]
    simp [PiLp.single_apply]
  have hmul : ⟪M.transpose.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)),
      (TauCeti.covMatrix μ).toEuclideanLin
        (M.transpose.toEuclideanLin (EuclideanSpace.single j 1))⟫ =
      (M * TauCeti.covMatrix μ * M.transpose) i j := by
    rw [← hadj, ContinuousLinearMap.adjoint_inner_left]
    have hcomp : L ((TauCeti.covMatrix μ).toEuclideanLin (M.transpose.toEuclideanLin
        (EuclideanSpace.single j 1))) =
        (M * TauCeti.covMatrix μ * M.transpose).toEuclideanLin (EuclideanSpace.single j 1) := by
      ext k
      change Matrix.mulVec M (Matrix.mulVec (TauCeti.covMatrix μ)
        (Matrix.mulVec M.transpose (EuclideanSpace.single j (1 : ℝ)).ofLp)) k =
        Matrix.mulVec (M * TauCeti.covMatrix μ * M.transpose)
          (EuclideanSpace.single j (1 : ℝ)).ofLp k
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcomp, hsingle]
  rw [← hsingle (TauCeti.covMatrix (μ.map M.toEuclideanLin)), ← hmul]
  exact hbilin

private lemma residualMatrix_mul_cov_mul_transpose {ιS ιSc : Type*} [Fintype ιS] [Fintype ιSc]
    [DecidableEq ιS] [DecidableEq ιSc] {K : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ} (hK : K.PosDef) :
    let A : Matrix ιS ιSc ℝ := K.submatrix Sum.inl Sum.inr * (K.submatrix Sum.inr Sum.inr)⁻¹
    let M : Matrix ιS (ιS ⊕ ιSc) ℝ := Matrix.fromCols 1 (-A)
    M * K * M.transpose = K.gaussianCondCov := by
  intro A M
  let K₁₁ := K.submatrix Sum.inl Sum.inl
  let K₁₂ := K.submatrix Sum.inl Sum.inr
  let K₂₁ := K.submatrix Sum.inr Sum.inl
  let K₂₂ := K.submatrix Sum.inr Sum.inr
  have hK₂₂ : K₂₂.PosDef := hK.submatrix Sum.inr_injective
  have hblocks : Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ = K := by ext (i | i) (j | j) <;> rfl
  have hAK₂₂ : A * K₂₂ = K₁₂ := by
    dsimp only [A, K₁₂, K₂₂]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK₂₂.det_pos.ne'),
      Matrix.mul_one]
  calc M * K * M.transpose
      = Matrix.fromCols 1 (-A) * Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂ *
          (Matrix.fromCols 1 (-A)).transpose := by rw [← hblocks]
    _ = (K₁₁ - A * K₂₁) * 1 + (K₁₂ - A * K₂₂) * (-A).transpose := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
    _ = K₁₁ - A * K₂₁ := by
          rw [hAK₂₂, sub_self]; simp only [Matrix.mul_one, Matrix.zero_mul, add_zero]
    _ = K.gaussianCondCov := by
          rw [Matrix.gaussianCondCov_of_posDef hK₂₂, Matrix.mul_assoc]

/-- **Thomas's lemma (1987, Lemma 1)**: among all square-integrable probability measures `μ` on
`EuclideanSpace ℝ (ιS ⊕ ιSc)` with positive-definite covariance matrix `K = TauCeti.covMatrix μ`,
finite fiber differential entropies, and integrable conditional entropy, the jointly Gaussian law
`multivariateGaussian 0 K` maximizes the genuine conditional differential entropy
`h(X_S | X_{S^c})`. -/
theorem condMultivariateDiffEntropy_le_multivariateGaussian {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc] [DecidableEq ιS] [DecidableEq ιSc]
    {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hK : (TauCeti.covMatrix μ).PosDef)
    (hae : ∀ᵐ y ∂(μ.map (blockSplitEquiv ιS ιSc)).fst,
      relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y) ≠ ⊥)
    (hint : Integrable (fun y ↦
      (relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y)).toReal)
      (μ.map (blockSplitEquiv ιS ιSc)).fst) :
    condMultivariateDiffEntropy μ ≤
      condMultivariateDiffEntropy (multivariateGaussian 0 (TauCeti.covMatrix μ)) := by
  set K := TauCeti.covMatrix μ
  let A : Matrix ιS ιSc ℝ := K.submatrix Sum.inl Sum.inr * (K.submatrix Sum.inr Sum.inr)⁻¹
  let M : Matrix ιS (ιS ⊕ ιSc) ℝ := Matrix.fromCols 1 (-A)
  have hM_apply (x : EuclideanSpace ℝ (ιS ⊕ ιSc)) :
      M.toEuclideanLin x =
        (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1 := by
    ext i
    have hleft : (M.toEuclideanLin x).ofLp = Matrix.mulVec M x.ofLp := by
      simpa only [Matrix.mulVecLin_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x
    have hright : (A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1).ofLp =
        Matrix.mulVec A ((blockSplitEquiv ιS ιSc x).1).ofLp := by
      simpa only [Matrix.mulVecLin_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) A (blockSplitEquiv ιS ιSc x).1
    change (M.toEuclideanLin x).ofLp i = _
    rw [hleft, WithLp.ofLp_sub, hright]
    simp only [M, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.sub_apply]
    rfl
  obtain ⟨hres_ne_bot, hshear⟩ :=
    condMultivariateDiffEntropy_le_map_sub_linear_aux hμ A hae hint
  have hfun : (fun x ↦
      (blockSplitEquiv ιS ιSc x).2 - A.toEuclideanLin (blockSplitEquiv ιS ιSc x).1) =
      M.toEuclideanLin := funext fun x ↦ (hM_apply x).symm
  rw [hfun] at hres_ne_bot hshear
  have hM_meas : Measurable M.toEuclideanLin :=
    M.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have : IsProbabilityMeasure (μ.map M.toEuclideanLin) := isProbMeasure_map_of_meas hM_meas
  have hres_memLp : MemLp id 2 (μ.map M.toEuclideanLin) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hM_meas.aemeasurable).mpr
      (hμ.continuousLinearMap_comp M.toEuclideanLin.toContinuousLinearMap)
  have hres_cov : TauCeti.covMatrix (μ.map M.toEuclideanLin) = K.gaussianCondCov := by
    rw [covMatrix_map_toEuclideanLin hμ M, residualMatrix_mul_cov_mul_transpose hK]
  have hKcond : K.gaussianCondCov.PosDef := hK.gaussianCondCov
  have hmax := multivariateDiffEntropy_le_multivariateGaussian_covMatrix hres_memLp
    (hres_cov ▸ hKcond)
  rw [hres_cov, multivariateDiffEntropy_multivariateGaussian _ hKcond] at hmax
  have htoReal : (multivariateDiffEntropy (μ.map M.toEuclideanLin)).toReal ≤
      (Fintype.card ιS : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.log K.gaussianCondCov.det :=
    (EReal.toReal_le_toReal hmax hres_ne_bot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  rw [condMultivariateDiffEntropy_multivariateGaussian 0 hK]
  exact hshear.trans htoReal

/-- From finite joint differential entropy `multivariateDiffEntropy μ ≠ ⊥` and `MemLp id 2 μ`,
the conditional differential entropy of almost every fiber `ρ.condKernel y` is finite and
`y ↦ (relDiffEntropy volume (ρ.condKernel y)).toReal` is integrable with respect to `ρ.fst`. -/
theorem ae_relDiffEntropy_condKernel_ne_bot_and_integrable {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc]
    {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hbot : multivariateDiffEntropy μ ≠ ⊥) :
    (∀ᵐ y ∂(μ.map (blockSplitEquiv ιS ιSc)).fst,
        relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y) ≠ ⊥) ∧
      Integrable (fun y ↦
        (relDiffEntropy volume ((μ.map (blockSplitEquiv ιS ιSc)).condKernel y)).toReal)
        (μ.map (blockSplitEquiv ιS ιSc)).fst := by
  classical
  let ρ : Measure (EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) := μ.map (blockSplitEquiv ιS ιSc)
  let N : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc)) := multivariateGaussian 0 1
  let N₁ : Measure (EuclideanSpace ℝ ιSc) := multivariateGaussian 0 1
  let N₂ : Measure (EuclideanSpace ℝ ιS) := multivariateGaussian 0 1
  have hkl_ne : klDiv μ N ≠ ∞ :=
    (toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hμ).1.mp hbot
  have hN_map : N.map (blockSplitEquiv ιS ιSc) = N₁ ⊗ₘ Kernel.const _ N₂ := by
    have hsplit_fn : (blockSplitEquiv ιS ιSc : EuclideanSpace ℝ (ιS ⊕ ιSc) →
        EuclideanSpace ℝ ιSc × EuclideanSpace ℝ ιS) =
        fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1) :=
      funext fun x ↦ blockSplitEquiv_apply x
    have hsplit := EuclideanSpace.map_snd_fst_multivariateGaussian
      (0 : EuclideanSpace ℝ (ιS ⊕ ιSc)) (Matrix.PosDef.one (n := ιS ⊕ ιSc)).posSemidef
    have hsub : ((1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ).submatrix Sum.inr Sum.inr) = 1 := by
      ext i j; simp [Matrix.one_apply]
    have hkern_const : (0 : EuclideanSpace ℝ (ιS ⊕ ιSc)).gaussianCondKernel
        (1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ) = Kernel.const _ N₂ := by
      ext y s hs
      rw [EuclideanSpace.gaussianCondKernel_apply, Kernel.const_apply]
      have h12 : (1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ).submatrix Sum.inl Sum.inr = 0 := by
        ext i j; simp
      have h11 : (1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ).submatrix Sum.inl Sum.inl = 1 := by
        ext i j; simp [Matrix.one_apply]
      have hmean : (0 : EuclideanSpace ℝ (ιS ⊕ ιSc)).gaussianCondMean
          (1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ) y = 0 := by
        rw [EuclideanSpace.gaussianCondMean_def]; simp [h12]
      have hcov : (1 : Matrix (ιS ⊕ ιSc) (ιS ⊕ ιSc) ℝ).gaussianCondCov = 1 := by
        rw [Matrix.gaussianCondCov_def]; simp [h11, h12]
      rw [hmean, hcov]
    dsimp only [N, N₁, N₂]
    rw [hsplit_fn, hsplit, map_zero, Prod.snd_zero, hsub, hkern_const]
  have hkl_ρ : klDiv ρ (N₁ ⊗ₘ Kernel.const _ N₂) ≠ ∞ := by
    rw [← hN_map, klDiv_map_measurableEquiv μ N (blockSplitEquiv ιS ιSc)]
    exact hkl_ne
  rw [← Measure.disintegrate ρ ρ.condKernel, TauCeti.klDiv_compProd_eq_add_lintegral] at hkl_ρ
  have hlint_ne : ∫⁻ y, klDiv (ρ.condKernel y) N₂ ∂ρ.fst ≠ ∞ := (ENNReal.add_ne_top.mp hkl_ρ).2
  have hae_kl_ne : ∀ᵐ y ∂ρ.fst, klDiv (ρ.condKernel y) N₂ ≠ ∞ :=
    (ae_lt_top (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel (Kernel.const _ N₂))
      hlint_ne).mono fun _ h ↦ h.ne
  have h2_snd : MemLp id 2 (ρ.condKernel ∘ₘ ρ.fst) := by
    rw [← Measure.snd_compProd, Measure.disintegrate ρ ρ.condKernel, Measure.snd,
      Measure.map_map measurable_snd (blockSplitEquiv ιS ιSc).measurable]
    have hfun : (Prod.snd ∘ blockSplitEquiv ιS ιSc) =
        (ContinuousLinearMap.fst ℝ _ _).comp
          (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιS) (κ := ιSc)).toContinuousLinearMap :=
      rfl
    rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop), Function.id_comp, hfun]
    exact hμ.continuousLinearMap_comp _
  have hnorm_comp : Integrable (fun x : EuclideanSpace ℝ ιS ↦ ‖x‖ ^ 2) (ρ.condKernel ∘ₘ ρ.fst) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp h2_snd
  have hae_memLp : ∀ᵐ y ∂ρ.fst, MemLp id 2 (ρ.condKernel y) :=
    (Measure.ae_integrable_of_integrable_comp hnorm_comp).mono fun _ hx ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hx
  have hint_norm : Integrable (fun y ↦ ∫ x, ‖x‖ ^ 2 ∂ρ.condKernel y) ρ.fst := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hnorm_comp
  have hae_bot : ∀ᵐ y ∂ρ.fst, relDiffEntropy volume (ρ.condKernel y) ≠ ⊥ := by
    filter_upwards [hae_memLp, hae_kl_ne] with y hy_mem hy_kl
    exact (toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hy_mem).1.mpr hy_kl
  have hint_kl : Integrable (fun y ↦ (klDiv (ρ.condKernel y) N₂).toReal) ρ.fst :=
    integrable_toReal_of_lintegral_ne_top
      (ProbabilityTheory.Kernel.measurable_klDiv ρ.condKernel (Kernel.const _ N₂)).aemeasurable
      hlint_ne
  have hint_ent : Integrable (fun y ↦ (relDiffEntropy volume (ρ.condKernel y)).toReal) ρ.fst := by
    have hcomb : Integrable (fun y ↦ 2⁻¹ * ((Fintype.card ιS : ℝ) * Real.log (2 * Real.pi) +
        ∫ x, ‖x‖ ^ 2 ∂ρ.condKernel y) - (klDiv (ρ.condKernel y) N₂).toReal) ρ.fst :=
      (((integrable_const ((Fintype.card ιS : ℝ) * Real.log (2 * Real.pi))).add hint_norm).const_mul
        2⁻¹).sub hint_kl
    refine hcomb.congr ?_
    filter_upwards [hae_memLp, hae_bot] with y hy_mem hy_bot
    have hbr := (toReal_klDiv_multivariateGaussian_one_eq_sub_relDiffEntropy hy_mem).2 hy_bot
    linarith
  exact ⟨hae_bot, hint_ent⟩

/-- **Thomas's lemma (1987, Lemma 1), finite-joint-entropy form**: for any square-integrable
probability measure `μ` on `EuclideanSpace ℝ (ιS ⊕ ιSc)` with positive-definite covariance matrix
`K = TauCeti.covMatrix μ` and `multivariateDiffEntropy μ ≠ ⊥`,
`condMultivariateDiffEntropy μ ≤ condMultivariateDiffEntropy (multivariateGaussian 0 K)`. -/
theorem condMultivariateDiffEntropy_le_multivariateGaussian_of_ne_bot {ιS ιSc : Type*}
    [Fintype ιS] [Fintype ιSc] [DecidableEq ιS] [DecidableEq ιSc]
    {μ : Measure (EuclideanSpace ℝ (ιS ⊕ ιSc))} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hK : (TauCeti.covMatrix μ).PosDef)
    (hbot : multivariateDiffEntropy μ ≠ ⊥) :
    condMultivariateDiffEntropy μ ≤
      condMultivariateDiffEntropy (multivariateGaussian 0 (TauCeti.covMatrix μ)) := by
  obtain ⟨hae, hint⟩ := ae_relDiffEntropy_condKernel_ne_bot_and_integrable hμ hbot
  exact condMultivariateDiffEntropy_le_multivariateGaussian hμ hK hae hint

end BlockSplitConditional

/-! ### 2. One-Dimensional Conditional Differential Entropy Variance Upper Bound -/

section ConditionalVarianceBound

private lemma measurable_variance_kernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α ℝ) [IsSFiniteKernel κ] :
    Measurable (fun a ↦ Var[id; κ a]) := by
  have hmean : Measurable (fun a ↦ ∫ y : ℝ, y ∂κ a) :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := κ) (f := fun _ (y : ℝ) ↦ y)
      measurable_snd.stronglyMeasurable).measurable
  have hsub : Measurable (Function.uncurry fun a (x : ℝ) ↦ (x - ∫ y : ℝ, y ∂κ a) ^ 2) :=
    (measurable_snd.sub (hmean.comp measurable_fst)).pow_const 2
  have hfun : (fun a ↦ Var[id; κ a]) = fun a ↦ ∫ x, (x - ∫ y, y ∂κ a) ^ 2 ∂κ a := funext fun a ↦ by
    rw [variance_eq_integral measurable_id.aemeasurable]; rfl
  rw [hfun]
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) hsub.stronglyMeasurable).measurable

/-- **1D conditional differential entropy variance upper bound**: for any probability measure `ρ`
on `α × ℝ` with `MemLp Prod.snd 2 ρ`, almost-everywhere finite fiber differential entropy, and
integrable fiber entropies,
`condDiffEntropy ρ ≤ 2⁻¹ * Real.log (2 * π * e * ∫ a, Var[id; ρ.condKernel a] ∂ρ.fst)`. -/
theorem condDiffEntropy_le_half_log_integral_variance {α : Type*} [MeasurableSpace α]
    {ρ : Measure (α × ℝ)} [IsProbabilityMeasure ρ]
    (h2 : MemLp Prod.snd 2 ρ)
    (hae : ∀ᵐ a ∂ρ.fst, diffEntropy (ρ.condKernel a) ≠ ⊥)
    (hint : Integrable (fun a ↦ (diffEntropy (ρ.condKernel a)).toReal) ρ.fst) :
    condDiffEntropy ρ ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ∫ a, Var[id; ρ.condKernel a] ∂ρ.fst) := by
  have hsq_comp : Integrable (fun x : ℝ ↦ x ^ 2) (ρ.condKernel ∘ₘ ρ.fst) := by
    rw [← Measure.snd_compProd, Measure.disintegrate ρ ρ.condKernel, Measure.snd]
    have hsq_ρ : Integrable (fun p : α × ℝ ↦ p.2 ^ 2) ρ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
    exact (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mpr hsq_ρ
  have hae_memLp : ∀ᵐ a ∂ρ.fst, MemLp id 2 (ρ.condKernel a) :=
    (Measure.ae_integrable_of_integrable_comp hsq_comp).mono fun _ hx ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
        (by simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hx)
  have hint_sq : Integrable (fun a ↦ ∫ x, x ^ 2 ∂ρ.condKernel a) ρ.fst := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hsq_comp
  have hmeas_var : Measurable (fun a ↦ Var[id; ρ.condKernel a]) :=
    measurable_variance_kernel ρ.condKernel
  have hint_var : Integrable (fun a ↦ Var[id; ρ.condKernel a]) ρ.fst := by
    refine hint_sq.mono' hmeas_var.aestronglyMeasurable ?_
    filter_upwards [hae_memLp] with a ha
    rw [Real.norm_of_nonneg (variance_nonneg id _)]
    have hid := integral_sub_sq_eq_variance_add_sq ha 0
    simp only [sub_zero] at hid
    nlinarith [sq_nonneg (∫ x, x ∂ρ.condKernel a)]
  have hae_var_pos : ∀ᵐ a ∂ρ.fst, 0 < Var[id; ρ.condKernel a] := by
    filter_upwards [hae_memLp, hae] with a ha_mem ha_bot
    exact (variance_nonneg id _).lt_of_ne' fun h0 ↦
      ha_bot (diffEntropy_of_variance_id_eq_zero ha_mem h0)
  have hae_ent_le : ∀ᵐ a ∂ρ.fst,
      (diffEntropy (ρ.condKernel a)).toReal ≤
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (Var[id; ρ.condKernel a]) := by
    filter_upwards [hae_memLp, hae, hae_var_pos] with a ha_mem ha_bot ha_pos
    have hle := diffEntropy_le_of_variance_le ha_mem ha_pos le_rfl
    have hto := EReal.toReal_le_toReal hle ha_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe, Real.log_mul (by positivity) ha_pos.ne'] at hto
    linarith
  have hint_log_var : Integrable (fun a ↦ Real.log (Var[id; ρ.condKernel a])) ρ.fst := by
    have hdom : Integrable (fun a ↦ 2 * |(diffEntropy (ρ.condKernel a)).toReal| +
        |Real.log (2 * Real.pi * Real.exp 1)| + Var[id; ρ.condKernel a]) ρ.fst :=
      ((hint.norm.const_mul 2).add (integrable_const _)).add hint_var
    refine hdom.mono' (Real.measurable_log.comp hmeas_var).aestronglyMeasurable ?_
    filter_upwards [hae_var_pos, hae_ent_le] with a ha_pos ha_ent
    rw [Real.norm_eq_abs, abs_le]
    have hup : Real.log (Var[id; ρ.condKernel a]) ≤ Var[id; ρ.condKernel a] :=
      (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith)
    constructor
    · linarith [neg_abs_le (diffEntropy (ρ.condKernel a)).toReal,
        le_abs_self (Real.log (2 * Real.pi * Real.exp 1)), ha_pos.le]
    · linarith [abs_nonneg (diffEntropy (ρ.condKernel a)).toReal,
        abs_nonneg (Real.log (2 * Real.pi * Real.exp 1))]
  have hjensen := integral_log_le_log_integral hae_var_pos hint_var hint_log_var
  have hint_var_pos : 0 < ∫ a, Var[id; ρ.condKernel a] ∂ρ.fst := by
    rw [integral_pos_iff_support_of_nonneg_ae (hae_var_pos.mono fun _ h ↦ h.le) hint_var,
      pos_iff_ne_zero]
    intro hsupp
    have h0 : ∀ᵐ a ∂ρ.fst, Var[id; ρ.condKernel a] = 0 :=
      ae_iff.mpr (by simpa [Function.support] using hsupp)
    obtain ⟨a, hpos, hz⟩ := (hae_var_pos.and h0).exists
    exact hpos.ne' hz
  have hint_rhs : Integrable (fun a ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (Var[id; ρ.condKernel a]))
      ρ.fst :=
    (integrable_const _).add (hint_log_var.const_mul 2⁻¹)
  have hint_le := integral_mono_ae hint hint_rhs hae_ent_le
  rw [integral_add (integrable_const _) (hint_log_var.const_mul 2⁻¹), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
  rw [condDiffEntropy_def, condRelDiffEntropy_def, Real.log_mul (by positivity) hint_var_pos.ne']
  change ∫ a, (diffEntropy (ρ.condKernel a)).toReal ∂ρ.fst ≤ _
  linarith

/-- Additive convolution of a kernel `κ : Kernel α ℝ` with a fixed measure `ν : Measure ℝ`,
defined pointwise by `kernelConv κ ν a = κ a ∗ ν`. -/
noncomputable def kernelConv {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) (ν : Measure ℝ) :
    Kernel α ℝ :=
  (κ ×ₖ Kernel.const α ν).map fun p : ℝ × ℝ ↦ p.1 + p.2

/-- Definitional unfolding of `kernelConv`. -/
theorem kernelConv_def {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) (ν : Measure ℝ) :
    kernelConv κ ν = (κ ×ₖ Kernel.const α ν).map fun p : ℝ × ℝ ↦ p.1 + p.2 := by
  rfl

/-- Pointwise evaluation of `kernelConv`: `kernelConv κ ν a = κ a ∗ ν`. -/
@[simp]
theorem kernelConv_apply {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ) (ν : Measure ℝ)
    [IsSFiniteKernel κ] [SFinite ν] (a : α) :
    kernelConv κ ν a = κ a ∗ ν := by
  rw [kernelConv_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.const_apply]
  rfl

/-- Convolving a Markov kernel with a probability measure yields a Markov kernel. -/
instance instIsMarkovKernelKernelConv {α : Type*} [MeasurableSpace α] (κ : Kernel α ℝ)
    (ν : Measure ℝ) [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    IsMarkovKernel (kernelConv κ ν) := by
  rw [kernelConv_def]
  exact Kernel.IsMarkovKernel.map _ measurable_add

/-- Integrability of Gaussian-smoothed fiber differential entropies: if `κ` is a Markov kernel
into `ℝ` with `∀ᵐ a ∂μ, MemLp id 2 (κ a)` and integrable second moments
`a ↦ ∫ x, x ^ 2 ∂κ a`, then for every `t > 0` the map
`a ↦ (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal` is `μ`-integrable. -/
theorem integrable_toReal_diffEntropy_conv_gaussianReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (h2 : ∀ᵐ a ∂μ, MemLp id 2 (κ a))
    (hint_sq : Integrable (fun a ↦ ∫ x, x ^ 2 ∂κ a) μ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun a ↦ (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal) μ := by
  have hpdf_meas : Measurable (fun p : α × ℝ ↦ gaussianSmoothedPDF (κ p.1) t p.2) := by
    let κ' : Kernel (α × ℝ) ℝ := κ.comap (Prod.fst : α × ℝ → α) measurable_fst
    have hfun : (fun p : α × ℝ ↦ gaussianSmoothedPDF (κ p.1) t p.2) =
        fun p ↦ ∫ x, gaussianPDFReal x t.toNNReal p.2 ∂κ' p := funext fun p ↦ by
      rw [gaussianSmoothedPDF_def]; rfl
    have hkern_meas : Measurable (fun q : (α × ℝ) × ℝ ↦ gaussianPDFReal q.2 t.toNNReal q.1.2) := by
      simp_rw [gaussianPDFReal_def]
      fun_prop
    rw [hfun]
    exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ')
      (f := fun (p : α × ℝ) (x : ℝ) ↦ gaussianPDFReal x t.toNNReal p.2)
      hkern_meas.stronglyMeasurable).measurable
  have hneg_meas : Measurable (fun a : α ↦ -gaussianSmoothedNegentropy (κ a) t) := by
    have hfun : (fun a : α ↦ -gaussianSmoothedNegentropy (κ a) t) =
        fun a ↦ -∫ y, gaussianSmoothedPDF (κ a) t y *
          Real.log (gaussianSmoothedPDF (κ a) t y) ∂volume :=
      funext fun a ↦ by rw [gaussianSmoothedNegentropy_def]
    rw [hfun]
    exact (StronglyMeasurable.integral_prod_right
      (hpdf_meas.mul (Real.measurable_log.comp hpdf_meas)).stronglyMeasurable).measurable.neg
  have hae_eq : (fun a ↦ (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal) =ᵐ[μ]
      fun a ↦ -gaussianSmoothedNegentropy (κ a) t := by
    filter_upwards [h2] with a ha
    rw [diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy ha ht, EReal.toReal_coe]
  have haesm : AEStronglyMeasurable
      (fun a ↦ (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal) μ :=
    hneg_meas.aestronglyMeasurable.congr hae_eq.symm
  have hdom : Integrable (fun a ↦
      (|2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t)| +
        |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)| + 2⁻¹ * t) +
      (2⁻¹ + (2 * t)⁻¹) * ∫ x, x ^ 2 ∂κ a) μ :=
    (integrable_const _).add (hint_sq.const_mul _)
  refine hdom.mono' haesm ?_
  filter_upwards [h2] with a ha
  have hdecomp := toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv ha ht
  have hkl_le := klDiv_conv_gaussianReal_add_le ha ht
  have hvar_nn : 0 ≤ Var[id; κ a] := variance_nonneg id _
  have hvar_le_sq : Var[id; κ a] ≤ ∫ x, x ^ 2 ∂κ a := by
    have hid := integral_sub_sq_eq_variance_add_sq ha 0
    simp only [sub_zero] at hid
    nlinarith [sq_nonneg (∫ x, x ∂κ a)]
  have hkl_toReal_le : (klDiv (κ a ∗ gaussianReal 0 t.toNNReal)
      (gaussianReal (∫ x, x ∂κ a) (Var[id; κ a] + t).toNNReal)).toReal ≤
      (2 * t)⁻¹ * Var[id; κ a] := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rw [ENNReal.toReal_ofReal (div_nonneg hvar_nn (by positivity)), div_eq_inv_mul] at hto
    exact hto
  have hup : (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * (Var[id; κ a] + t) := by
    have hlog_mul : Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ a] + t)) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log (Var[id; κ a] + t) :=
      Real.log_mul (by positivity) (by linarith)
    have hlog_le : Real.log (Var[id; κ a] + t) ≤ Var[id; κ a] + t :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hkl_nn : 0 ≤ (klDiv (κ a ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂κ a) (Var[id; κ a] + t).toNNReal)).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hlow : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t) - (2 * t)⁻¹ * Var[id; κ a] ≤
      (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal := by
    have hlog_mono : Real.log (2 * Real.pi * Real.exp 1 * t) ≤
        Real.log (2 * Real.pi * Real.exp 1 * (Var[id; κ a] + t)) :=
      Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    linarith
  have hinv_nn : 0 ≤ (2 * t)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [neg_abs_le (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t)),
      abs_nonneg (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1))]
  · nlinarith [le_abs_self (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)),
      abs_nonneg (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t))]

/-- **Gaussian-smoothed conditional differential entropy variance upper bound** (general variance
`t > 0`): for any Markov kernel `κ` with square-integrable second moments,
`condDiffEntropyReal volume μ (kernelConv κ (gaussianReal 0 t.toNNReal)) ≤
  2⁻¹ * Real.log (2 * π * e * (t + ∫ a, Var[id; κ a] ∂μ))`. -/
theorem condDiffEntropyReal_kernelConv_gaussianReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (h2 : ∀ᵐ a ∂μ, MemLp id 2 (κ a))
    (hint_sq : Integrable (fun a ↦ ∫ x, x ^ 2 ∂κ a) μ) {t : ℝ} (ht : 0 < t) :
    condDiffEntropyReal volume μ (kernelConv κ (gaussianReal 0 t.toNNReal)) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (t + ∫ a, Var[id; κ a] ∂μ)) := by
  have hmeas_var : Measurable (fun a ↦ Var[id; κ a]) := measurable_variance_kernel κ
  have hint_var : Integrable (fun a ↦ Var[id; κ a]) μ := by
    refine hint_sq.mono' hmeas_var.aestronglyMeasurable ?_
    filter_upwards [h2] with a ha
    rw [Real.norm_of_nonneg (variance_nonneg id _)]
    have hid := integral_sub_sq_eq_variance_add_sq ha 0
    simp only [sub_zero] at hid
    nlinarith [sq_nonneg (∫ x, x ∂κ a)]
  have hint_var_add : Integrable (fun a ↦ Var[id; κ a] + t) μ := hint_var.add (integrable_const t)
  have hae_pos : ∀ᵐ a ∂μ, 0 < Var[id; κ a] + t :=
    ae_of_all _ fun a ↦ by linarith [variance_nonneg id (κ a)]
  have hint_log : Integrable (fun a ↦ Real.log (Var[id; κ a] + t)) μ := by
    have hdom : Integrable (fun a ↦ |Real.log t| + (Var[id; κ a] + t)) μ :=
      (integrable_const _).add hint_var_add
    refine hdom.mono' (Real.measurable_log.comp (hmeas_var.add_const t)).aestronglyMeasurable ?_
    filter_upwards [hae_pos] with a ha_pos
    rw [Real.norm_eq_abs, abs_le]
    have hlow : Real.log t ≤ Real.log (Var[id; κ a] + t) :=
      Real.log_le_log ht (by linarith [variance_nonneg id (κ a)])
    have hup : Real.log (Var[id; κ a] + t) ≤ Var[id; κ a] + t :=
      (Real.log_le_sub_one_of_pos ha_pos).trans (by linarith)
    constructor
    · linarith [neg_abs_le (Real.log t), ha_pos.le]
    · linarith [abs_nonneg (Real.log t)]
  have hint_ent := integrable_toReal_diffEntropy_conv_gaussianReal h2 hint_sq ht
  have hae_pt : ∀ᵐ a ∂μ,
      (diffEntropy (κ a ∗ gaussianReal 0 t.toNNReal)).toReal ≤
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (Var[id; κ a] + t) := by
    filter_upwards [h2, hae_pos] with a ha ha_pos
    rw [toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv ha ht,
      Real.log_mul (by positivity) ha_pos.ne']
    have hkl_nn : 0 ≤ (klDiv (κ a ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂κ a) (Var[id; κ a] + t).toNNReal)).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hint_rhs : Integrable (fun a ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (Var[id; κ a] + t)) μ :=
    (integrable_const _).add (hint_log.const_mul 2⁻¹)
  have hint_le := integral_mono_ae hint_ent hint_rhs hae_pt
  rw [integral_add (integrable_const _) (hint_log.const_mul 2⁻¹), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint_le
  have hjensen := integral_log_le_log_integral hae_pos hint_var_add hint_log
  have hint_sum : ∫ a, (Var[id; κ a] + t) ∂μ = t + ∫ a, Var[id; κ a] ∂μ := by
    rw [integral_add hint_var (integrable_const t), integral_const, probReal_univ, smul_eq_mul,
      one_mul, add_comm]
  have hint_var_nn : 0 ≤ ∫ a, Var[id; κ a] ∂μ :=
    integral_nonneg (fun a ↦ variance_nonneg id (κ a))
  have hsum_pos : 0 < t + ∫ a, Var[id; κ a] ∂μ := by linarith
  rw [condDiffEntropyReal_def]
  simp_rw [kernelConv_apply, ← diffEntropy_def]
  rw [Real.log_mul (by positivity) hsum_pos.ne', ← hint_sum]
  linarith

/-- **Unit-variance Gaussian-smoothed conditional differential entropy variance upper bound**:
`condDiffEntropyReal volume μ (kernelConv κ (gaussianReal 0 1)) ≤
  2⁻¹ * Real.log (2 * π * e * (1 + ∫ a, Var[id; κ a] ∂μ))`. -/
theorem condDiffEntropyReal_kernelConv_gaussianReal_one_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (h2 : ∀ᵐ a ∂μ, MemLp id 2 (κ a))
    (hint_sq : Integrable (fun a ↦ ∫ x, x ^ 2 ∂κ a) μ) :
    condDiffEntropyReal volume μ (kernelConv κ (gaussianReal 0 1)) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + ∫ a, Var[id; κ a] ∂μ)) := by
  simpa using condDiffEntropyReal_kernelConv_gaussianReal_le h2 hint_sq zero_lt_one

end ConditionalVarianceBound

/-! ### 3. One-Dimensional Conditional Shannon Entropy Power Inequality -/

section ConditionalEPI

/-- **Convexity of the entropy-power log-sum-exp profile**: for any `b : ℝ` and `0 < c`, the
function `t ↦ 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * t) + c)` is convex on `ℝ`. -/
theorem convexOn_half_log_sq_mul_exp_add (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * t) + c)) := by
  let f : ℝ → ℝ := fun t ↦ 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * t) + c)
  let f' : ℝ → ℝ := fun t ↦ b ^ 2 * Real.exp (2 * t) / (b ^ 2 * Real.exp (2 * t) + c)
  have hpos (t : ℝ) : 0 < b ^ 2 * Real.exp (2 * t) + c := by positivity
  have hderiv (t : ℝ) : HasDerivAt f (f' t) t := by
    have h2t : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h2t
    have h1 : HasDerivAt (fun s : ℝ ↦ b ^ 2 * Real.exp (2 * s) + c)
        (b ^ 2 * (Real.exp (2 * t) * 2)) t := (he.const_mul (b ^ 2)).add_const c
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (b ^ 2 * Real.exp (2 * s) + c))
        ((b ^ 2 * (Real.exp (2 * t) * 2)) / (b ^ 2 * Real.exp (2 * t) + c)) t :=
      h1.log (hpos t).ne'
    convert h2.const_mul 2⁻¹ using 1
    dsimp only [f']
    ring
  have hmono : MonotoneOn (deriv f) (interior (Set.univ : Set ℝ)) := by
    intro x _ y _ hxy
    rw [(hderiv x).deriv, (hderiv y).deriv]
    dsimp only [f']
    have hx : 0 < b ^ 2 * Real.exp (2 * x) + c := hpos x
    have hy : 0 < b ^ 2 * Real.exp (2 * y) + c := hpos y
    have hexp : b ^ 2 * Real.exp (2 * x) ≤ b ^ 2 * Real.exp (2 * y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg b)
    rw [div_le_div_iff₀ hx hy]
    nlinarith
  exact hmono.convexOn_of_deriv convex_univ
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)

private lemma map_mul_conv_gaussianReal_one {P : Measure ℝ} (b : ℝ) :
    (P ∗ gaussianReal 0 1).map (b * ·) =
      P.map (b * ·) ∗ gaussianReal 0 (b ^ 2).toNNReal := by
  have hmul : (gaussianReal 0 1).map (b * ·) = gaussianReal 0 (b ^ 2).toNNReal := by
    have hlaw := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) b
    have hmap : (gaussianReal 0 1).map (b * ·) =
        gaussianReal (b * 0) (NNReal.mk (b ^ 2) (sq_nonneg b) * 1) := by
      simpa only [Function.id_def] using hlaw.map_eq
    rw [hmap]
    congr 1
    · simp
    · ext
      simp [Real.coe_toNNReal _ (sq_nonneg b)]
  rw [← hmul, Measure.conv, Measure.conv, Measure.map_map (measurable_const_mul b) measurable_add]
  have hprod_map : (P.map (b * ·)).prod ((gaussianReal 0 1).map (b * ·)) =
      (P.prod (gaussianReal 0 1)).map (Prod.map (b * ·) (b * ·)) :=
    Measure.map_prod_map P (gaussianReal 0 1) (measurable_const_mul b) (measurable_const_mul b)
  rw [hprod_map, Measure.map_map measurable_add
    ((measurable_const_mul b).prodMap (measurable_const_mul b))]
  congr 1
  funext p
  simp [mul_add]

private lemma conv_map_mul_gaussianReal_eq {P : Measure ℝ} {b : ℝ} (hb : |b| < 1) :
    P.map (b * ·) ∗ gaussianReal 0 1 =
      (P ∗ gaussianReal 0 1).map (b * ·) ∗ gaussianReal 0 (1 - b ^ 2).toNNReal := by
  have hb2_lt : b ^ 2 < 1 := by
    have : |b| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hb
    simpa [sq_abs] using this
  have h1b2_pos : 0 < 1 - b ^ 2 := by linarith
  have hv_sum : (b ^ 2).toNNReal + (1 - b ^ 2).toNNReal = 1 := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg b), Real.coe_toNNReal _ h1b2_pos.le]
  have hgauss_split : gaussianReal 0 1 =
      gaussianReal 0 (b ^ 2).toNNReal ∗ gaussianReal 0 (1 - b ^ 2).toNNReal := by
    rw [gaussianReal_conv_gaussianReal, add_zero, hv_sum]
  rw [map_mul_conv_gaussianReal_one, Measure.conv_assoc, ← hgauss_split]

private lemma pointwise_gaussianSmoothed_epi {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {b : ℝ} (hb0 : b ≠ 0) (hb : |b| < 1) :
    2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 1)).toReal) +
        2 * Real.pi * Real.exp 1 * (1 - b ^ 2)) ≤
      (diffEntropy (P.map (b * ·) ∗ gaussianReal 0 1)).toReal := by
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
  have hb2_lt : b ^ 2 < 1 := by
    have : |b| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hb
    simpa [sq_abs] using this
  have h1b2_pos : 0 < 1 - b ^ 2 := by linarith
  have hb2_ne : (b ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hb2_pos).ne'
  have h1b2_ne : (1 - b ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr h1b2_pos).ne'
  have : IsProbabilityMeasure (P.map (b * ·)) := isProbMeasure_map_of_meas (measurable_const_mul b)
  have h2_map : MemLp id 2 (P.map (b * ·)) := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul b).aemeasurable]
    exact h2.const_mul b
  have hscore1 := hasLocationScore_gaussianSmoothedScore (P.map (b * ·)) hb2_ne
  have hscore2 := hasLocationScore_gaussianReal 0 h1b2_ne
  have hmem1 := memLp_id_two_conv_gaussianReal h2_map (b ^ 2).toNNReal
  have hmem2 : MemLp id 2 (gaussianReal 0 (1 - b ^ 2).toNNReal) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hepi := hscore1.exp_two_mul_diffEntropy_add_le_conv hscore2 hmem1 hmem2
  rw [← map_mul_conv_gaussianReal_one, ← conv_map_mul_gaussianReal_eq hb] at hepi
  have hscoreP := hasLocationScore_gaussianSmoothedScore P (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hmemP := memLp_id_two_conv_gaussianReal h2 1
  have hbotP : diffEntropy (P ∗ gaussianReal 0 1) ≠ ⊥ := hscoreP.diffEntropy_ne_bot hmemP
  have htopP : diffEntropy (P ∗ gaussianReal 0 1) ≠ ⊤ := hscoreP.diffEntropy_ne_top hmemP
  have hscale : (diffEntropy ((P ∗ gaussianReal 0 1).map (b * ·))).toReal =
      (diffEntropy (P ∗ gaussianReal 0 1)).toReal + Real.log |b| := by
    rw [diffEntropy_map_const_mul hb0,
      EReal.toReal_add htopP hbotP (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  have hexp1 : Real.exp (2 * (diffEntropy ((P ∗ gaussianReal 0 1).map (b * ·))).toReal) =
      b ^ 2 * Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 1)).toReal) := by
    rw [hscale, mul_add, Real.exp_add,
      show (2 : ℝ) * Real.log |b| = ((2 : ℕ) : ℝ) * Real.log |b| by norm_num, ← Real.log_pow,
      Real.exp_log (pow_pos (abs_pos.mpr hb0) 2), sq_abs, mul_comm]
  have hexp2 : Real.exp (2 * (diffEntropy (gaussianReal 0 (1 - b ^ 2).toNNReal)).toReal) =
      2 * Real.pi * Real.exp 1 * (1 - b ^ 2) := by
    rw [diffEntropy_gaussianReal 0 h1b2_ne, EReal.toReal_coe, Real.coe_toNNReal _ h1b2_pos.le,
      ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul, Real.exp_log (by positivity)]
  rw [hexp1, hexp2] at hepi
  have hpos_lhs : 0 < b ^ 2 * Real.exp (2 * (diffEntropy (P ∗ gaussianReal 0 1)).toReal) +
      2 * Real.pi * Real.exp 1 * (1 - b ^ 2) := by positivity
  have hlog := Real.log_le_log hpos_lhs hepi
  rw [Real.log_exp] at hlog
  linarith

/-- **1D conditional Shannon entropy power inequality for Gaussian-smoothed kernels**: given a
probability measure `μ` on `α`, a Markov kernel `κ : Kernel α ℝ` with almost-everywhere finite
second moments and integrable `a ↦ ∫ x, x ^ 2 ∂κ a`, and `b : ℝ` with `|b| < 1`, setting
`h₂ := ∫ a, (diffEntropy (κ a ∗ gaussianReal 0 1)).toReal ∂μ` and
`h₁ := ∫ a, (diffEntropy ((κ a).map (b * ·) ∗ gaussianReal 0 1)).toReal ∂μ`, we have
`2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * h₂) + 2 * π * e * (1 - b ^ 2)) ≤ h₁`. -/
theorem condDiffEntropyReal_gaussianSmoothed_epi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α ℝ} [IsMarkovKernel κ]
    (h2 : ∀ᵐ a ∂μ, MemLp id 2 (κ a))
    (hint_sq : Integrable (fun a ↦ ∫ x, x ^ 2 ∂κ a) μ) {b : ℝ} (hb : |b| < 1) :
    2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * ∫ a, (diffEntropy (κ a ∗ gaussianReal 0 1)).toReal ∂μ) +
        2 * Real.pi * Real.exp 1 * (1 - b ^ 2)) ≤
      ∫ a, (diffEntropy ((κ a).map (b * ·) ∗ gaussianReal 0 1)).toReal ∂μ := by
  by_cases hb0 : b = 0
  · subst hb0
    have hmap0 (a : α) : (κ a).map ((0 : ℝ) * ·) ∗ gaussianReal 0 1 = gaussianReal 0 1 := by
      have h0 : (κ a).map ((0 : ℝ) * ·) = Measure.dirac 0 := by
        simpa only [zero_mul, measure_univ, one_smul] using Measure.map_const (κ a) (0 : ℝ)
      rw [h0, Measure.dirac_conv]
      simp
    simp_rw [hmap0, diffEntropy_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0), EReal.toReal_coe]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  · have hb2_lt : b ^ 2 < 1 := by
      have : |b| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg b]) hb
      simpa [sq_abs] using this
    set c : ℝ := 2 * Real.pi * Real.exp 1 * (1 - b ^ 2)
    have hc : 0 < c := by dsimp only [c]; positivity
    let ψ : ℝ → ℝ := fun t ↦ 2⁻¹ * Real.log (b ^ 2 * Real.exp (2 * t) + c)
    let h₂ : α → ℝ := fun a ↦ (diffEntropy (κ a ∗ gaussianReal 0 1)).toReal
    let h₁ : α → ℝ := fun a ↦ (diffEntropy ((κ a).map (b * ·) ∗ gaussianReal 0 1)).toReal
    have hint_h₂ : Integrable h₂ μ := by
      simpa only [h₂, Real.toNNReal_one] using
        integrable_toReal_diffEntropy_conv_gaussianReal h2 hint_sq zero_lt_one
    let κb : Kernel α ℝ := κ.map (b * ·)
    have : IsMarkovKernel κb := Kernel.IsMarkovKernel.map κ (measurable_const_mul b)
    have hκb_apply (a : α) : κb a = (κ a).map (b * ·) :=
      Kernel.map_apply κ (measurable_const_mul b) a
    have h2_b : ∀ᵐ a ∂μ, MemLp id 2 (κb a) := by
      filter_upwards [h2] with a ha
      rw [hκb_apply, memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_const_mul b).aemeasurable]
      exact ha.const_mul b
    have hint_sq_b : Integrable (fun a ↦ ∫ x, x ^ 2 ∂κb a) μ := by
      have heq : (fun a ↦ ∫ x, x ^ 2 ∂κb a) = fun a ↦ b ^ 2 * ∫ x, x ^ 2 ∂κ a := funext fun a ↦ by
        rw [hκb_apply, integral_map (measurable_const_mul b).aemeasurable (by fun_prop)]
        simp_rw [mul_pow, integral_const_mul]
      rw [heq]
      exact hint_sq.const_mul (b ^ 2)
    have hint_h₁ : Integrable h₁ μ := by
      have hraw := integrable_toReal_diffEntropy_conv_gaussianReal h2_b hint_sq_b zero_lt_one
      simpa only [h₁, hκb_apply, Real.toNNReal_one] using hraw
    have hae_le : ∀ᵐ a ∂μ, ψ (h₂ a) ≤ h₁ a := by
      filter_upwards [h2] with a ha
      exact pointwise_gaussianSmoothed_epi ha hb0 hb
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ]
      refine continuous_const.mul (Continuous.log (by fun_prop) fun t ↦ ?_)
      positivity
    have hint_ψh₂ : Integrable (ψ ∘ h₂) μ := by
      have hdom : Integrable (fun a ↦ |2⁻¹ * Real.log c| + |h₁ a|) μ :=
        (integrable_const _).add hint_h₁.norm
      refine hdom.mono' (hψ_cont.comp_aestronglyMeasurable hint_h₂.aestronglyMeasurable) ?_
      filter_upwards [hae_le] with a ha
      have hlow : 2⁻¹ * Real.log c ≤ ψ (h₂ a) := by
        dsimp only [ψ]
        have hle : c ≤ b ^ 2 * Real.exp (2 * h₂ a) + c := le_add_of_nonneg_left (by positivity)
        have := Real.log_le_log hc hle
        linarith
      rw [Function.comp_apply, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (2⁻¹ * Real.log c), abs_nonneg (h₁ a)]
      · linarith [abs_nonneg (2⁻¹ * Real.log c), le_abs_self (h₁ a)]
    have hconv : ConvexOn ℝ Set.univ ψ := convexOn_half_log_sq_mul_exp_add b hc
    have hjensen := hconv.map_integral_le hψ_cont.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hint_h₂ hint_ψh₂
    exact hjensen.trans (integral_mono_ae hint_ψh₂ hint_h₁ hae_le)

end ConditionalEPI

end InformationTheory
