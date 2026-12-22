/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# RKHS Kernel Mean Embeddings, Empirical Gram Matrices, and Finite-Subspace Projections

This file develops the Hilbert-space theory of kernel mean embeddings for measures and integrable
densities in the Moore--Aronszajn reproducing kernel Hilbert space `RKHS.OfKernel (toOpKernel k)`
associated to a positive-semidefinite scalar kernel `k : Z → Z → ℝ`.

## Main declarations

* Continuity and separability: `RKHS.norm_kerFun_toOpKernel_one_sq`,
  `RKHS.norm_kerFun_toOpKernel_one`, `RKHS.continuous_kerFun`, `RKHS.continuous_kerFun_one`,
  `RKHS.separableSpace_ofKernel`, and Bochner integrability criteria `RKHS.integrable_kerFun_one`,
  `RKHS.integrable_smul_kerFun_one`.
* Mean embedding of measures: `RKHS.kernelMeanEmbedMeasure`, `RKHS.kernelMeanEmbedMeasure_apply`,
  `RKHS.inner_kerFun_kernelMeanEmbedMeasure`, `RKHS.inner_kernelMeanEmbedMeasure`,
  `RKHS.norm_kernelMeanEmbedMeasure_le`, `RKHS.norm_kerFun_sub_kernelMeanEmbedMeasure_sq`, and
  `RKHS.norm_kernelMeanEmbedMeasure_sub_sq`.
* Mean embedding of `L¹` densities: `RKHS.kernelMeanEmbed`, `RKHS.kernelMeanEmbed_apply`,
  `RKHS.inner_kernelMeanEmbed`, `RKHS.kernelMeanEmbed_add`, `RKHS.kernelMeanEmbed_smul`,
  `RKHS.kernelMeanEmbed_sum`, `RKHS.norm_kernelMeanEmbed_sq_eq`, and
  `RKHS.kernelMeanEmbed_eq_kernelMeanEmbedMeasure`.
* Finite-basis Gram matrix: `RKHS.kernelEmbedGram`, `RKHS.kernelEmbedGram_apply`,
  `RKHS.kernelEmbedGram_eq_integral`, `RKHS.posSemidef_kernelEmbedGram`,
  `RKHS.dotProduct_mulVec_kernelEmbedGram`, `RKHS.posDef_kernelEmbedGram_iff_linearIndependent`.
* Finite-subspace RKHS projection: `RKHS.kernelProjWeights`, `RKHS.kernelProjDensity`,
  `RKHS.kernelProjOp`, `RKHS.integral_kernelProjOp_eq`, `RKHS.isMin_kernelProjDensity`,
  `RKHS.eq_kernelProjWeights_of_norm_sub_eq`, and
  `RKHS.kernelMeanEmbed_kernelProjDensity_eq_starProjection`.
* Positive and negative witnesses: `RKHS.isPsdKernel_const`,
  `RKHS.continuous_uncurry_gaussianKernel`, `RKHS.separableSpace_ofKernel_gaussianKernel`,
  `RKHS.posDef_kernelEmbedGram_gaussian_indicators`,
  `RKHS.kernelProjWeights_gaussian_indicators_Icc`, `RKHS.not_posDef_kernelEmbedGram_coincident`,
  `RKHS.not_injective_kernelMeanEmbedMeasure_const`, and
  `RKHS.not_posSemidef_toOpKernel_hardyForwardMultiquadric`.

## References

* Qi Cai, Zhuoran Yang, Zhaoran Wang, *Reinforcement Learning from Partial Observation: Linear
  Function Approximation with Provable Sample Efficiency*, arXiv:2204.09787 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Matrix MeasureTheory InnerProductSpace Filter
open scoped InnerProductSpace Topology ENNReal

namespace RKHS

/-! ### Continuity, separability, and Bochner integrability of kernel sections -/

section Separability

variable {Z : Type*}

/-- The squared norm of a scalar kernel section `kerFun (OfKernel (toOpKernel k)) z 1` equals the
diagonal value `k z z`. -/
theorem norm_kerFun_toOpKernel_one_sq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef] (z : Z) :
    ‖kerFun (OfKernel (toOpKernel k)) z 1‖ ^ 2 = k z z := by
  rw [← real_inner_self_eq_norm_sq, inner_kerFun_one_kerFun_one (k := k)]

/-- The norm of a scalar kernel section `kerFun (OfKernel (toOpKernel k)) z 1` equals
`√(k z z)`. -/
theorem norm_kerFun_toOpKernel_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef] (z : Z) :
    ‖kerFun (OfKernel (toOpKernel k)) z 1‖ = √(k z z) := by
  rw [← norm_kerFun_toOpKernel_one_sq (k := k), Real.sqrt_sq (norm_nonneg _)]

/-- Upper bound on the RKHS norm of a scalar kernel section from a diagonal kernel bound. -/
theorem norm_kerFun_one_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef] {C : ℝ}
    (z : Z) (hz : k z z ≤ C) :
    ‖kerFun (OfKernel (toOpKernel k)) z 1‖ ≤ √C := by
  rw [norm_kerFun_toOpKernel_one]
  exact Real.sqrt_le_sqrt hz

section ContinuousSection

variable [TopologicalSpace Z]

/-- If `k : Z → Z → ℝ` is jointly continuous with `(toOpKernel k).PosSemidef`, then the
operator-valued kernel section map `z ↦ kerFun (OfKernel (toOpKernel k)) z` is continuous. -/
theorem continuous_kerFun {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) :
    Continuous (kerFun (OfKernel (toOpKernel k))) := by
  rw [← RKHS.continuous_kernel_iff_continuous_kerFun]
  have hker : (fun p : Z × Z ↦ kernel (OfKernel (toOpKernel k)) p.1 p.2) =
      fun p : Z × Z ↦ k p.1 p.2 • ContinuousLinearMap.id ℝ ℝ := by
    funext p
    simp [RKHS.OfKernel.kernel_ofKernel, toOpKernel_apply]
  rw [hker]
  exact hk_cont.smul continuous_const

/-- If `k : Z → Z → ℝ` is jointly continuous with `(toOpKernel k).PosSemidef`, then the scalar
kernel feature map `z ↦ kerFun (OfKernel (toOpKernel k)) z 1` is continuous. -/
theorem continuous_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) :
    Continuous (fun z : Z ↦ kerFun (OfKernel (toOpKernel k)) z 1) :=
  (continuous_kerFun hk_cont).clm_apply continuous_const

/-- If `Z` is a separable topological space and `k : Z → Z → ℝ` is jointly continuous with
`(toOpKernel k).PosSemidef`, then the RKHS `OfKernel (toOpKernel k)` is separable. -/
theorem separableSpace_ofKernel [TopologicalSpace.SeparableSpace Z]
    {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) :
    TopologicalSpace.SeparableSpace (OfKernel (toOpKernel k)) := by
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense Z
  have : Countable S := hS_count.to_subtype
  let H := OfKernel (toOpKernel k)
  let g_hom (s : S) : ℚ →+ H :=
    { toFun := fun q ↦ (q : ℝ) • kerFun H s.val 1
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [Rat.cast_add, add_smul] }
  let φ : (S →₀ ℚ) →+ H := Finsupp.liftAddHom g_hom
  refine TopologicalSpace.SeparableSpace.of_denseRange φ ?_
  rw [denseRange_iff_closure_range]
  have h_mem_closure : ∀ (r : ℝ) (z : Z), r • kerFun H z 1 ∈ closure (Set.range φ) := by
    intro r z
    let ψ : ℚ × S → ℝ × Z := Prod.map ((↑) : ℚ → ℝ) Subtype.val
    have hψ_dense : DenseRange ψ :=
      Rat.denseRange_cast.prodMap hS_dense.denseRange_subtypeVal
    let f : ℝ × Z → H := fun p ↦ p.1 • kerFun H p.2 1
    have hf_cont : Continuous f :=
      continuous_fst.smul ((continuous_kerFun_one hk_cont).comp continuous_snd)
    have h_range_sub : Set.range (f ∘ ψ) ⊆ Set.range φ := by
      rintro _ ⟨⟨q, s⟩, rfl⟩
      refine ⟨Finsupp.single s q, ?_⟩
      simp [φ, g_hom, f, ψ]
    have h_cl : f (r, z) ∈ closure (Set.range (f ∘ ψ)) := by
      have hr : (r, z) ∈ closure (Set.range ψ) := hψ_dense (r, z)
      simpa [Set.range_comp] using image_closure_subset_closure_image hf_cont ⟨(r, z), hr, rfl⟩
    exact closure_mono h_range_sub h_cl
  have h_span : ∀ g ∈ Submodule.span ℝ {kerFun H z v | (z) (v)},
      ∀ c : ℝ, c • g ∈ φ.range.topologicalClosure := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨z, v, rfl⟩ c
      have hv : kerFun H z v = v • kerFun H z 1 := by
        simpa using (kerFun H z).map_smul v (1 : ℝ)
      rw [hv, smul_smul]
      exact h_mem_closure (c * v) z
    · intro c
      rw [smul_zero]
      exact φ.range.topologicalClosure.zero_mem
    · intro x y _ _ hx hy c
      rw [smul_add]
      exact φ.range.topologicalClosure.add_mem (hx c) (hy c)
    · intro a x _ hx c
      rw [smul_smul]
      exact hx (c * a)
  have h_sub_cl : (Submodule.span ℝ {kerFun H z v | (z) (v)} : Set H) ⊆
      closure (Set.range φ) := by
    intro g hg
    have hmem := h_span g hg 1
    rw [one_smul, ← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe,
      AddMonoidHom.coe_range] at hmem
    exact hmem
  have h_univ : (Submodule.span ℝ {kerFun H z v | (z) (v)}).topologicalClosure = ⊤ :=
    RKHS.kerFun_dense H
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  have hg : g ∈ closure (Submodule.span ℝ {kerFun H z v | (z) (v)} : Set H) := by
    change g ∈ (Submodule.span ℝ {kerFun H z v | (z) (v)}).topologicalClosure
    rw [h_univ]
    exact Submodule.mem_top
  exact closure_minimal h_sub_cl isClosed_closure hg

end ContinuousSection

section MeasurabilityAndIntegrability

variable [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [TopologicalSpace.SeparableSpace Z]

/-- On a separable space with `OpensMeasurableSpace Z`, the kernel feature map
`z ↦ kerFun (OfKernel (toOpKernel k)) z 1` of a jointly continuous PSD kernel is
`AEStronglyMeasurable` with respect to any measure `μ`. -/
theorem aestronglyMeasurable_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) (μ : Measure Z) :
    AEStronglyMeasurable (fun z : Z ↦ kerFun (OfKernel (toOpKernel k)) z 1) μ := by
  have := separableSpace_ofKernel hk_cont
  exact (continuous_kerFun_one hk_cont).aestronglyMeasurable

/-- Bochner integrability of `z ↦ kerFun (OfKernel (toOpKernel k)) z 1` from integrability of
`z ↦ √(k z z)`. -/
theorem integrable_kerFun_one_of_integrable_sqrt {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] (hk_cont : Continuous (Function.uncurry k))
    {P : Measure Z} (h_int : Integrable (fun z ↦ √(k z z)) P) :
    Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P := by
  refine h_int.mono' (aestronglyMeasurable_kerFun_one hk_cont P) ?_
  refine Eventually.of_forall fun z ↦ ?_
  rw [norm_kerFun_toOpKernel_one]

/-- On a finite measure space, `z ↦ kerFun (OfKernel (toOpKernel k)) z 1` is Bochner integrable
whenever `k` is jointly continuous and uniformly bounded along its diagonal (`k z z ≤ C`). -/
theorem integrable_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) {P : Measure Z} [IsFiniteMeasure P]
    {C : ℝ} (hk_bdd : ∀ z, k z z ≤ C) :
    Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P := by
  refine (integrable_const (√C)).mono' (aestronglyMeasurable_kerFun_one hk_cont P) ?_
  exact Eventually.of_forall fun z ↦ norm_kerFun_one_le z (hk_bdd z)

/-- On a finite measure space, `z ↦ kerFun (OfKernel (toOpKernel k)) z 1` is Bochner integrable
whenever `k` is jointly continuous and uniformly bounded (`|k x y| ≤ C`). -/
theorem integrable_kerFun_one_of_abs_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) {P : Measure Z} [IsFiniteMeasure P]
    {C : ℝ} (hk_bdd : ∀ x y, |k x y| ≤ C) :
    Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P :=
  integrable_kerFun_one hk_cont fun z ↦ (le_abs_self _).trans (hk_bdd z z)

/-- Bochner integrability of `z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1` from
`AEStronglyMeasurable p μ` and integrability of `z ↦ |p z| * √(k z z)`. -/
theorem integrable_smul_kerFun_one_of_integrable_mul_sqrt {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] (hk_cont : Continuous (Function.uncurry k))
    {μ : Measure Z} {p : Z → ℝ} (hp_meas : AEStronglyMeasurable p μ)
    (h_int : Integrable (fun z ↦ |p z| * √(k z z)) μ) :
    Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ := by
  refine h_int.mono' (hp_meas.smul (aestronglyMeasurable_kerFun_one hk_cont μ)) ?_
  refine Eventually.of_forall fun z ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, norm_kerFun_toOpKernel_one]

/-- For an `L¹(μ)` density `p`, `z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1` is Bochner
integrable whenever `k` is jointly continuous and bounded along its diagonal (`k z z ≤ C`). -/
theorem integrable_smul_kerFun_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable p μ) {C : ℝ} (hk_bdd : ∀ z, k z z ≤ C) :
    Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ := by
  refine (hp.norm.const_mul (√C)).mono'
    (hp.aestronglyMeasurable.smul (aestronglyMeasurable_kerFun_one hk_cont μ)) ?_
  refine Eventually.of_forall fun z ↦ ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_kerFun_one_le z (hk_bdd z)) (norm_nonneg _)

/-- For an `L¹(μ)` density `p`, `z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1` is Bochner
integrable whenever `k` is jointly continuous and uniformly bounded (`|k x y| ≤ C`). -/
theorem integrable_smul_kerFun_one_of_abs_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (hk_cont : Continuous (Function.uncurry k)) {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable p μ) {C : ℝ} (hk_bdd : ∀ x y, |k x y| ≤ C) :
    Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ :=
  integrable_smul_kerFun_one hk_cont hp fun z ↦ (le_abs_self _).trans (hk_bdd z z)

end MeasurabilityAndIntegrability

end Separability

/-! ### Bochner kernel mean embeddings of measures -/

section MeasureMeanEmbedding

variable {Z : Type*} [MeasurableSpace Z]

/-- The Bochner kernel mean embedding `μ_P = ∫ z, k(·, z) dP` of a measure `P` in the RKHS
`OfKernel (toOpKernel k)`. -/
noncomputable def kernelMeanEmbedMeasure (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (P : Measure Z) : OfKernel (toOpKernel k) :=
  ∫ z, kerFun (OfKernel (toOpKernel k)) z 1 ∂P

/-- Definitional equation for `RKHS.kernelMeanEmbedMeasure`. -/
theorem kernelMeanEmbedMeasure_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (P : Measure Z) :
    kernelMeanEmbedMeasure k P = ∫ z, kerFun (OfKernel (toOpKernel k)) z 1 ∂P := by
  rfl

/-- The kernel mean embedding of a Dirac measure at `x` is the kernel section at `x`. -/
@[simp, grind =]
theorem kernelMeanEmbedMeasure_dirac {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    (x : Z) [MeasurableSingletonClass Z] :
    kernelMeanEmbedMeasure k (Measure.dirac x) = kerFun (OfKernel (toOpKernel k)) x 1 := by
  rw [kernelMeanEmbedMeasure_def, integral_dirac]

/-- Pointwise evaluation of the kernel mean embedding of a measure `P` equals `∫ z, k x z ∂P`. -/
theorem kernelMeanEmbedMeasure_apply {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (x : Z) :
    (kernelMeanEmbedMeasure k P) x = ∫ z, k x z ∂P := by
  let H := OfKernel (toOpKernel k)
  rw [kernelMeanEmbedMeasure_def, ← RKHS.eval_apply (H := H) x,
    ← ContinuousLinearMap.integral_comp_comm (eval H x) hP]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [H]

/-- Inner product of `kernelMeanEmbedMeasure k P` with a kernel section `kerFun H x 1`. -/
theorem inner_kernelMeanEmbedMeasure_kerFun {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (x : Z) :
    ⟪kernelMeanEmbedMeasure k P, kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ = ∫ z, k x z ∂P := by
  rw [inner_kerFun_one, kernelMeanEmbedMeasure_apply hP x]

/-- Inner product of a kernel section `kerFun H x 1` with `kernelMeanEmbedMeasure k P`. -/
theorem inner_kerFun_kernelMeanEmbedMeasure {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (x : Z) :
    ⟪kerFun (OfKernel (toOpKernel k)) x 1, kernelMeanEmbedMeasure k P⟫_ℝ = ∫ z, k x z ∂P := by
  rw [real_inner_comm, inner_kernelMeanEmbedMeasure_kerFun hP x]

/-- Double-integral formula for the RKHS inner product of two measure kernel mean embeddings. -/
theorem inner_kernelMeanEmbedMeasure {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P Q : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P)
    (hQ : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) Q) :
    ⟪kernelMeanEmbedMeasure k P, kernelMeanEmbedMeasure k Q⟫_ℝ =
      ∫ x, ∫ y, k x y ∂Q ∂P := by
  let H := OfKernel (toOpKernel k)
  let L : H →L[ℝ] ℝ := (innerSL ℝ).flip (kernelMeanEmbedMeasure k Q)
  rw [kernelMeanEmbedMeasure_def]
  have hL : ⟪∫ x, kerFun H x 1 ∂P, kernelMeanEmbedMeasure k Q⟫_ℝ =
      L (∫ x, kerFun H x 1 ∂P) := rfl
  rw [hL, ← L.integral_comp_comm hP]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact inner_kerFun_kernelMeanEmbedMeasure hQ x

/-- Integral norm bound on the kernel mean embedding of a measure `P`. -/
theorem norm_kernelMeanEmbedMeasure_le_integral (k : Z → Z → ℝ)
    [Fact (toOpKernel k).PosSemidef] (P : Measure Z) :
    ‖kernelMeanEmbedMeasure k P‖ ≤ ∫ z, √(k z z) ∂P := by
  rw [kernelMeanEmbedMeasure_def]
  calc ‖∫ z, kerFun (OfKernel (toOpKernel k)) z 1 ∂P‖
      ≤ ∫ z, ‖kerFun (OfKernel (toOpKernel k)) z 1‖ ∂P :=
        norm_integral_le_integral_norm _
    _ = ∫ z, √(k z z) ∂P :=
        integral_congr_ae (Eventually.of_forall fun z ↦ norm_kerFun_toOpKernel_one z)

/-- Norm bound on `kernelMeanEmbedMeasure k P` for a finite measure `P` and kernel with
`k z z ≤ C`. -/
theorem norm_kernelMeanEmbedMeasure_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z} [IsFiniteMeasure P] {C : ℝ} (hk_bdd : ∀ z, k z z ≤ C) :
    ‖kernelMeanEmbedMeasure k P‖ ≤ √C * P.real Set.univ := by
  rw [kernelMeanEmbedMeasure_def]
  refine norm_integral_le_of_norm_le_const ?_
  exact Eventually.of_forall fun z ↦ norm_kerFun_one_le z (hk_bdd z)

/-- Norm bound on `kernelMeanEmbedMeasure k P` for a finite measure `P` and bounded kernel
`|k x y| ≤ C`. -/
theorem norm_kernelMeanEmbedMeasure_le_of_abs_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z} [IsFiniteMeasure P] {C : ℝ} (hk_bdd : ∀ x y, |k x y| ≤ C) :
    ‖kernelMeanEmbedMeasure k P‖ ≤ √C * P.real Set.univ :=
  norm_kernelMeanEmbedMeasure_le fun z ↦ (le_abs_self _).trans (hk_bdd z z)

/-- For any probability measure `P` and PSD kernel satisfying `k z z ≤ 1`,
`‖kernelMeanEmbedMeasure k P‖ ≤ 1`. -/
theorem norm_kernelMeanEmbedMeasure_le_one {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z} [IsProbabilityMeasure P] (hk_bdd : ∀ z, k z z ≤ 1) :
    ‖kernelMeanEmbedMeasure k P‖ ≤ 1 := by
  simpa using norm_kernelMeanEmbedMeasure_le (P := P) hk_bdd

/-- Squared RKHS norm of a measure kernel mean embedding. -/
theorem norm_kernelMeanEmbedMeasure_sq_eq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    ‖kernelMeanEmbedMeasure k P‖ ^ 2 = ∫ x, ∫ y, k x y ∂P ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelMeanEmbedMeasure hP hP]

/-- Squared RKHS distance between a point kernel section `kerFun H x 1` and a measure mean
embedding `kernelMeanEmbedMeasure k P`. -/
theorem norm_kerFun_sub_kernelMeanEmbedMeasure_sq {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {P : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (x : Z) :
    ‖kerFun (OfKernel (toOpKernel k)) x 1 - kernelMeanEmbedMeasure k P‖ ^ 2 =
      k x x - 2 * (∫ z, k x z ∂P) + ∫ y, ∫ z, k y z ∂P ∂P := by
  rw [norm_sub_sq_real, norm_kerFun_toOpKernel_one_sq, inner_kerFun_kernelMeanEmbedMeasure hP x,
    norm_kernelMeanEmbedMeasure_sq_eq hP]

/-- Squared Maximum Mean Discrepancy (MMD) formula for the RKHS distance between two measure
mean embeddings. -/
theorem norm_kernelMeanEmbedMeasure_sub_sq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {P Q : Measure Z}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P)
    (hQ : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) Q) :
    ‖kernelMeanEmbedMeasure k P - kernelMeanEmbedMeasure k Q‖ ^ 2 =
      (∫ x, ∫ y, k x y ∂P ∂P) - 2 * (∫ x, ∫ y, k x y ∂Q ∂P) +
        (∫ x, ∫ y, k x y ∂Q ∂Q) := by
  rw [norm_sub_sq_real, norm_kernelMeanEmbedMeasure_sq_eq hP,
    inner_kernelMeanEmbedMeasure hP hQ, norm_kernelMeanEmbedMeasure_sq_eq hQ]

end MeasureMeanEmbedding

/-! ### Bochner kernel mean embeddings of `L¹` densities -/

section DensityMeanEmbedding

variable {Z : Type*} [MeasurableSpace Z]

/-- The Bochner kernel mean embedding `∫ z, p z • kerFun (OfKernel (toOpKernel k)) z 1 ∂μ` of a
density `p : Z → ℝ` with respect to a reference measure `μ`. -/
noncomputable def kernelMeanEmbed (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) (p : Z → ℝ) : OfKernel (toOpKernel k) :=
  ∫ z, p z • kerFun (OfKernel (toOpKernel k)) z 1 ∂μ

/-- Definitional equation for `RKHS.kernelMeanEmbed`. -/
theorem kernelMeanEmbed_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) (p : Z → ℝ) :
    kernelMeanEmbed k μ p = ∫ z, p z • kerFun (OfKernel (toOpKernel k)) z 1 ∂μ := by
  rfl

/-- Pointwise evaluation of the kernel mean embedding of a density `p` equals
`∫ z, k x z * p z ∂μ`. -/
theorem kernelMeanEmbed_apply {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ) (x : Z) :
    (kernelMeanEmbed k μ p) x = ∫ z, k x z * p z ∂μ := by
  let H := OfKernel (toOpKernel k)
  rw [kernelMeanEmbed_def, ← RKHS.eval_apply (H := H) x,
    ← ContinuousLinearMap.integral_comp_comm (eval H x) hp]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [H, mul_comm]

/-- Inner product of `kernelMeanEmbed k μ p` with a kernel section `kerFun H x 1`. -/
theorem inner_kernelMeanEmbed_kerFun {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ) (x : Z) :
    ⟪kernelMeanEmbed k μ p, kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ = ∫ z, k x z * p z ∂μ := by
  rw [inner_kerFun_one, kernelMeanEmbed_apply hp x]

/-- Inner product of a kernel section `kerFun H x 1` with `kernelMeanEmbed k μ p`. -/
theorem inner_kerFun_kernelMeanEmbed {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ) (x : Z) :
    ⟪kerFun (OfKernel (toOpKernel k)) x 1, kernelMeanEmbed k μ p⟫_ℝ = ∫ z, k x z * p z ∂μ := by
  rw [real_inner_comm, inner_kernelMeanEmbed_kerFun hp x]

/-- Double-integral formula for the RKHS inner product of two density kernel mean embeddings. -/
theorem inner_kernelMeanEmbed {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p q : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hq : Integrable (fun z ↦ q z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    ⟪kernelMeanEmbed k μ p, kernelMeanEmbed k μ q⟫_ℝ =
      ∫ x, ∫ y, p x * q y * k x y ∂μ ∂μ := by
  let H := OfKernel (toOpKernel k)
  let L : H →L[ℝ] ℝ := (innerSL ℝ).flip (kernelMeanEmbed k μ q)
  rw [kernelMeanEmbed_def k μ p]
  have hL : ⟪∫ x, p x • kerFun H x 1 ∂μ, kernelMeanEmbed k μ q⟫_ℝ =
      L (∫ x, p x • kerFun H x 1 ∂μ) := rfl
  rw [hL, ← L.integral_comp_comm hp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  rw [real_inner_smul_left, inner_kerFun_kernelMeanEmbed hq x, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ring

/-- Inner product of a density kernel mean embedding and a measure kernel mean embedding. -/
theorem inner_kernelMeanEmbed_kernelMeanEmbedMeasure {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    ⟪kernelMeanEmbed k μ p, kernelMeanEmbedMeasure k P⟫_ℝ =
      ∫ x, ∫ y, p x * k x y ∂P ∂μ := by
  let H := OfKernel (toOpKernel k)
  let L : H →L[ℝ] ℝ := (innerSL ℝ).flip (kernelMeanEmbedMeasure k P)
  rw [kernelMeanEmbed_def]
  have hL : ⟪∫ x, p x • kerFun H x 1 ∂μ, kernelMeanEmbedMeasure k P⟫_ℝ =
      L (∫ x, p x • kerFun H x 1 ∂μ) := rfl
  rw [hL, ← L.integral_comp_comm hp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [L, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
  rw [real_inner_smul_left, inner_kerFun_kernelMeanEmbedMeasure hP x, ← integral_const_mul]

/-- Integrating the pointwise function `kernelMeanEmbed k μ p` against a measure `P` equals its
RKHS inner product with `kernelMeanEmbedMeasure k P`. -/
theorem integral_kernelMeanEmbed_apply {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {p : Z → ℝ}
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    ∫ x, (kernelMeanEmbed k μ p) x ∂P =
      ⟪kernelMeanEmbed k μ p, kernelMeanEmbedMeasure k P⟫_ℝ := by
  let H := OfKernel (toOpKernel k)
  let L : H →L[ℝ] ℝ := innerSL ℝ (kernelMeanEmbed k μ p)
  have h1 : (fun x ↦ (kernelMeanEmbed k μ p) x) = fun x ↦ L (kerFun H x 1) := by
    ext x
    simp [L, H]
  rw [h1, L.integral_comp_comm hP, kernelMeanEmbedMeasure_def]
  rfl

/-- Symmetry of the double integral `∫ x, ∫ y, p y * k x y ∂μ ∂P` via the RKHS inner
product `⟪kernelMeanEmbed k μ p, kernelMeanEmbedMeasure k P⟫_ℝ`. -/
private theorem integral_integral_mul_kernel_swap {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    ∫ x, (∫ y, p y * k x y ∂μ) ∂P = ∫ y, ∫ x, p y * k y x ∂P ∂μ := by
  calc ∫ x, (∫ y, p y * k x y ∂μ) ∂P
      = ∫ x, (kernelMeanEmbed k μ p) x ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        rw [kernelMeanEmbed_apply hp x]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
    _ = ⟪kernelMeanEmbed k μ p, kernelMeanEmbedMeasure k P⟫_ℝ :=
        integral_kernelMeanEmbed_apply hP
    _ = ∫ y, ∫ x, p y * k y x ∂P ∂μ :=
        inner_kernelMeanEmbed_kernelMeanEmbedMeasure hp hP

/-- The kernel mean embedding of the zero density is `0`. -/
@[simp]
theorem kernelMeanEmbed_zero (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) :
    kernelMeanEmbed k μ 0 = 0 := by
  simp [kernelMeanEmbed_def]

/-- Negation commutes with `kernelMeanEmbed`. -/
theorem kernelMeanEmbed_neg (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) (p : Z → ℝ) :
    kernelMeanEmbed k μ (-p) = -kernelMeanEmbed k μ p := by
  simp only [kernelMeanEmbed_def, Pi.neg_apply, neg_smul, integral_neg]

/-- Additivity of `kernelMeanEmbed` for integrable densities. -/
theorem kernelMeanEmbed_add {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p q : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hq : Integrable (fun z ↦ q z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelMeanEmbed k μ (p + q) = kernelMeanEmbed k μ p + kernelMeanEmbed k μ q := by
  simp only [kernelMeanEmbed_def, Pi.add_apply, add_smul]
  exact integral_add hp hq

/-- Subtraction commutes with `kernelMeanEmbed` for integrable densities. -/
theorem kernelMeanEmbed_sub {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p q : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hq : Integrable (fun z ↦ q z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelMeanEmbed k μ (p - q) = kernelMeanEmbed k μ p - kernelMeanEmbed k μ q := by
  simp only [kernelMeanEmbed_def, Pi.sub_apply, sub_smul]
  exact integral_sub hp hq

/-- Scalar multiplication commutes with `kernelMeanEmbed`. -/
@[simp]
theorem kernelMeanEmbed_smul (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) (c : ℝ) (p : Z → ℝ) :
    kernelMeanEmbed k μ (c • p) = c • kernelMeanEmbed k μ p := by
  simp only [kernelMeanEmbed_def, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact integral_smul c _

/-- Finite-sum linearity of `kernelMeanEmbed`. -/
theorem kernelMeanEmbed_sum {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} (s : Finset ι) (f : ι → Z → ℝ)
    (hf : ∀ i ∈ s, Integrable (fun z ↦ f i z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelMeanEmbed k μ (∑ i ∈ s, f i) = ∑ i ∈ s, kernelMeanEmbed k μ (f i) := by
  simp only [kernelMeanEmbed_def, Finset.sum_apply, Finset.sum_smul]
  exact integral_finsetSum s hf

/-- Finite linear combinations commute with `kernelMeanEmbed`. -/
theorem kernelMeanEmbed_sum_smul {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → Z → ℝ)
    (hf : ∀ i ∈ s, Integrable (fun z ↦ f i z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelMeanEmbed k μ (∑ i ∈ s, w i • f i) =
      ∑ i ∈ s, w i • kernelMeanEmbed k μ (f i) := by
  rw [kernelMeanEmbed_sum s (fun i ↦ w i • f i) fun i hi ↦ by
    have h_eq : (fun z ↦ (w i • f i) z • kerFun (OfKernel (toOpKernel k)) z 1) =
        w i • (fun z ↦ f i z • kerFun (OfKernel (toOpKernel k)) z 1) := by
      ext z
      simp [mul_smul]
    rw [h_eq]
    exact (hf i hi).smul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ kernelMeanEmbed_smul k μ (w i) (f i)

/-- Squared RKHS norm of a density kernel mean embedding. -/
theorem norm_kernelMeanEmbed_sq_eq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p : Z → ℝ}
    (hp : Integrable (fun z ↦ p z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    ‖kernelMeanEmbed k μ p‖ ^ 2 = ∫ x, ∫ y, p x * p y * k x y ∂μ ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelMeanEmbed hp hp]

/-- Norm bound on the kernel mean embedding of an integrable density `p` when `k z z ≤ C`. -/
theorem norm_kernelMeanEmbed_le {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {p : Z → ℝ} {C : ℝ} (hk_bdd : ∀ z, k z z ≤ C)
    (hp : Integrable p μ) :
    ‖kernelMeanEmbed k μ p‖ ≤ √C * ∫ z, |p z| ∂μ := by
  rw [kernelMeanEmbed_def]
  calc ‖∫ z, p z • kerFun (OfKernel (toOpKernel k)) z 1 ∂μ‖
      ≤ ∫ z, ‖p z • kerFun (OfKernel (toOpKernel k)) z 1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, √C * |p z| ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hp.norm.const_mul (√C)) (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_kerFun_one_le z (hk_bdd z)) (abs_nonneg _)
    _ = √C * ∫ z, |p z| ∂μ := integral_const_mul _ _

/-- Compatibility between density and measure kernel mean embeddings when `P = p · μ` with
nonnegative `μ`-a.e. density `p`. -/
theorem kernelMeanEmbed_eq_kernelMeanEmbedMeasure {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {p : Z → ℝ}
    (hP : P = μ.withDensity (fun z ↦ ENNReal.ofReal (p z)))
    (hp_meas : AEMeasurable p μ) (hp_nonneg : ∀ᵐ z ∂μ, 0 ≤ p z) :
    kernelMeanEmbed k μ p = kernelMeanEmbedMeasure k P := by
  subst hP
  rw [kernelMeanEmbed_def, kernelMeanEmbedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp_nonneg] with z hz
  rw [ENNReal.toReal_ofReal hz]

end DensityMeanEmbedding

/-! ### Empirical / finite-basis Gram matrix -/

section GramMatrix

variable {Z : Type*} [MeasurableSpace Z]

/-- The RKHS Gram matrix `G i j = ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbed k μ (φ j)⟫_ℝ`
associated to a family of `L¹(μ)` basis densities `φ : ι → Z → ℝ`. -/
noncomputable def kernelEmbedGram (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbed k μ (φ j)⟫_ℝ

/-- Definitional equation for `RKHS.kernelEmbedGram`. -/
theorem kernelEmbedGram_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) :
    kernelEmbedGram k μ φ =
      Matrix.of fun i j ↦ ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbed k μ (φ j)⟫_ℝ := by
  rfl

/-- Entrywise evaluation of `RKHS.kernelEmbedGram`. -/
@[simp, grind =]
theorem kernelEmbedGram_apply (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) (i j : ι) :
    kernelEmbedGram k μ φ i j = ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbed k μ (φ j)⟫_ℝ := by
  rfl

/-- Equivalence between `kernelEmbedGram` and Mathlib's `Matrix.gram ℝ`. -/
theorem kernelEmbedGram_eq_gram (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) :
    kernelEmbedGram k μ φ = Matrix.gram ℝ (fun i ↦ kernelMeanEmbed k μ (φ i)) := by
  rfl

/-- Double-integral representation of the entries of `kernelEmbedGram` when each `φ i` embeds
into `OfKernel (toOpKernel k)`. -/
theorem kernelEmbedGram_eq_integral {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} {φ : ι → Z → ℝ} {i j : ι}
    (hi : Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hj : Integrable (fun z ↦ φ j z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelEmbedGram k μ φ i j = ∫ x, ∫ y, φ i x * φ j y * k x y ∂μ ∂μ := by
  rw [kernelEmbedGram_apply, inner_kernelMeanEmbed hi hj]

/-- `kernelEmbedGram k μ φ` is Hermitian (symmetric). -/
theorem isHermitian_kernelEmbedGram (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) :
    (kernelEmbedGram k μ φ).IsHermitian :=
  Matrix.isHermitian_gram ℝ _

/-- For any index type `ι`, `kernelEmbedGram k μ φ` is positive semidefinite. -/
theorem posSemidef_kernelEmbedGram (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} (φ : ι → Z → ℝ) :
    (kernelEmbedGram k μ φ).PosSemidef :=
  Matrix.posSemidef_gram ℝ _

/-- Quadratic form of `kernelEmbedGram k μ φ` equals the squared RKHS norm of the corresponding
linear combination of embedded basis functions. -/
theorem dotProduct_mulVec_kernelEmbedGram (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] (φ : ι → Z → ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (kernelEmbedGram k μ φ) *ᵥ w = ‖∑ i, w i • kernelMeanEmbed k μ (φ i)‖ ^ 2 := by
  have hstar : star w = w := rfl
  rw [← hstar, kernelEmbedGram_eq_gram, Matrix.star_dotProduct_gram_mulVec]
  simp

/-- Positive definiteness of `kernelEmbedGram k μ φ` is equivalent to linear independence of the
embedded basis functions `i ↦ kernelMeanEmbed k μ (φ i)` in `OfKernel (toOpKernel k)`. -/
theorem posDef_kernelEmbedGram_iff_linearIndependent (k : Z → Z → ℝ)
    [Fact (toOpKernel k).PosSemidef] (μ : Measure Z) {ι : Type*}
    (φ : ι → Z → ℝ) :
    (kernelEmbedGram k μ φ).PosDef ↔ LinearIndependent ℝ (fun i ↦ kernelMeanEmbed k μ (φ i)) :=
  Matrix.posDef_gram_iff_linearIndependent

end GramMatrix

/-! ### Finite-subspace RKHS projection and optimality -/

section KernelProjection

variable {Z : Type*} [MeasurableSpace Z]

/-- The RKHS projection weight vector solving `G w = b` for
`b i = ∫ x, ∫ y, φ i x * k x y ∂P ∂μ`. -/
noncomputable def kernelProjWeights (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) : ι → ℝ :=
  (kernelEmbedGram k μ φ)⁻¹ *ᵥ (fun i ↦ ∫ x, ∫ y, φ i x * k x y ∂P ∂μ)

/-- Definitional equation for `RKHS.kernelProjWeights`. -/
theorem kernelProjWeights_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) :
    kernelProjWeights k μ φ P =
      (kernelEmbedGram k μ φ)⁻¹ *ᵥ (fun i ↦ ∫ x, ∫ y, φ i x * k x y ∂P ∂μ) := by
  rfl

/-- Coordinate evaluation of `RKHS.kernelProjWeights`. -/
@[simp, grind =]
theorem kernelProjWeights_apply (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) (j : ι) :
    kernelProjWeights k μ φ P j =
      ((kernelEmbedGram k μ φ)⁻¹ *ᵥ (fun i ↦ ∫ x, ∫ y, φ i x * k x y ∂P ∂μ)) j := by
  rfl

/-- The projected `L¹(μ)` density `∑ j, kernelProjWeights k μ φ P j * φ j z` approximating a
measure `P` in the RKHS span of `{kernelMeanEmbed k μ (φ j)}`. -/
noncomputable def kernelProjDensity (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) (z : Z) : ℝ :=
  ∑ j, kernelProjWeights k μ φ P j * φ j z

/-- Definitional equation for `RKHS.kernelProjDensity`. -/
theorem kernelProjDensity_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) :
    kernelProjDensity k μ φ P = fun z ↦ ∑ j, kernelProjWeights k μ φ P j * φ j z := by
  rfl

/-- Pointwise evaluation of `RKHS.kernelProjDensity`. -/
@[simp, grind =]
theorem kernelProjDensity_apply (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) (z : Z) :
    kernelProjDensity k μ φ P z = ∑ j, kernelProjWeights k μ φ P j * φ j z := by
  rfl

/-- Writing `kernelProjDensity k μ φ P` as a linear combination in `Z → ℝ`. -/
theorem kernelProjDensity_eq_sum_smul (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (P : Measure Z) :
    kernelProjDensity k μ φ P = ∑ j, kernelProjWeights k μ φ P j • φ j := by
  ext z
  simp [kernelProjDensity_apply]

/-- Mean embedding of the projected density `kernelProjDensity k μ φ P`. -/
theorem kernelMeanEmbed_kernelProjDensity {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (P : Measure Z)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ) :
    kernelMeanEmbed k μ (kernelProjDensity k μ φ P) =
      ∑ j, kernelProjWeights k μ φ P j • kernelMeanEmbed k μ (φ j) := by
  rw [kernelProjDensity_eq_sum_smul]
  exact kernelMeanEmbed_sum_smul Finset.univ (kernelProjWeights k μ φ P) φ fun i _ ↦ hφ i

/-- The finite-subspace RKHS projection operator on functions `f : Z → ℝ`, mapping `f` to a
linear combination of the basis kernel embeddings `x ↦ ∫ y, φ i y * k x y ∂μ`. -/
noncomputable def kernelProjOp (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (f : Z → ℝ) (x : Z) : ℝ :=
  ∑ i, ∑ j, (kernelEmbedGram k μ φ)⁻¹ i j * (∫ y, φ i y * k x y ∂μ) * (∫ y', φ j y' * f y' ∂μ)

/-- Definitional equation for `RKHS.kernelProjOp`. -/
theorem kernelProjOp_def (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (f : Z → ℝ) :
    kernelProjOp k μ φ f =
      fun x ↦ ∑ i, ∑ j, (kernelEmbedGram k μ φ)⁻¹ i j *
        (∫ y, φ i y * k x y ∂μ) * (∫ y', φ j y' * f y' ∂μ) := by
  rfl

/-- Pointwise evaluation of `RKHS.kernelProjOp`. -/
@[simp, grind =]
theorem kernelProjOp_apply (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef]
    (μ : Measure Z) {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Z → ℝ)
    (f : Z → ℝ) (x : Z) :
    kernelProjOp k μ φ f x =
      ∑ i, ∑ j, (kernelEmbedGram k μ φ)⁻¹ i j *
        (∫ y, φ i y * k x y ∂μ) * (∫ y', φ j y' * f y' ∂μ) := by
  rfl

/-- Expressing `kernelProjOp k μ φ f` as evaluation of an element of the RKHS span of
`{kernelMeanEmbed k μ (φ i)}`. -/
theorem kernelProjOp_eq_coe {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (f : Z → ℝ) (x : Z) :
    kernelProjOp k μ φ f x =
      (∑ i, (∑ j, (kernelEmbedGram k μ φ)⁻¹ i j * (∫ y', φ j y' * f y' ∂μ)) •
        kernelMeanEmbed k μ (φ i)) x := by
  have hcoe : (∑ i, (∑ j, (kernelEmbedGram k μ φ)⁻¹ i j * (∫ y', φ j y' * f y' ∂μ)) •
      kernelMeanEmbed k μ (φ i)) x =
      ∑ i, (∑ j, (kernelEmbedGram k μ φ)⁻¹ i j * (∫ y', φ j y' * f y' ∂μ)) *
        (kernelMeanEmbed k μ (φ i)) x := by
    simp only [← coeCLM_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcoe, kernelProjOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelMeanEmbed_apply (hφ i) x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : ∫ y, φ i y * k x y ∂μ = ∫ y, k x y * φ i y ∂μ :=
    integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
  rw [hmul]
  ring

/-- Integrability of `x ↦ kernelProjOp k μ φ f x` with respect to any measure `P` for which
`z ↦ kerFun (OfKernel (toOpKernel k)) z 1` is Bochner integrable. -/
theorem integrable_kernelProjOp {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P)
    (f : Z → ℝ) :
    Integrable (fun x ↦ kernelProjOp k μ φ f x) P := by
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hint_i : Integrable (fun x ↦ ∫ y, φ i y * k x y ∂μ) P := by
    have hL : Integrable (fun x ↦ ⟪kernelMeanEmbed k μ (φ i),
        kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ) P :=
      (innerSL ℝ (kernelMeanEmbed k μ (φ i))).integrable_comp hP
    refine hL.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_kernelMeanEmbed_kerFun (hφ i) x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
  exact (hint_i.const_mul _).mul_const _

/-- Adjoint / duality identity relating integration of `kernelProjOp k μ φ f` against `P` to
integration of `f` against `kernelProjDensity k μ φ P · μ`. -/
theorem integral_kernelProjOp_eq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P)
    {f : Z → ℝ} (hf : ∀ j, Integrable (fun x ↦ f x * φ j x) μ) :
    ∫ x, kernelProjOp k μ φ f x ∂P = ∫ x, f x * kernelProjDensity k μ φ P x ∂μ := by
  have hint_op : ∀ i j, Integrable
      (fun x ↦ (kernelEmbedGram k μ φ)⁻¹ i j * (∫ y, φ i y * k x y ∂μ) *
        (∫ y', φ j y' * f y' ∂μ)) P := by
    intro i j
    have hL : Integrable (fun x ↦ ∫ y, φ i y * k x y ∂μ) P := by
      have h1 : Integrable (fun x ↦ ⟪kernelMeanEmbed k μ (φ i),
          kerFun (OfKernel (toOpKernel k)) x 1⟫_ℝ) P :=
        (innerSL ℝ (kernelMeanEmbed k μ (φ i))).integrable_comp hP
      refine h1.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_kernelMeanEmbed_kerFun (hφ i) x]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
    exact (hL.const_mul _).mul_const _
  have hLHS : ∫ x, kernelProjOp k μ φ f x ∂P =
      ∑ i, ∑ j, (kernelEmbedGram k μ φ)⁻¹ i j *
        (∫ x, ∫ y, φ i x * k x y ∂P ∂μ) * (∫ y', φ j y' * f y' ∂μ) := by
    simp_rw [kernelProjOp_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_op i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_op i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, integral_integral_mul_kernel_swap (hφ i) hP]
  have hRHS : ∫ x, f x * kernelProjDensity k μ φ P x ∂μ =
      ∑ j, kernelProjWeights k μ φ P j * (∫ x, f x * φ j x ∂μ) := by
    have hfun : (fun x ↦ f x * kernelProjDensity k μ φ P x) =
        fun x ↦ ∑ j, kernelProjWeights k μ φ P j * (f x * φ j x) := by
      ext x
      rw [kernelProjDensity_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hinv_symm : ∀ i j, (kernelEmbedGram k μ φ)⁻¹ j i = (kernelEmbedGram k μ φ)⁻¹ i j := by
    intro i j
    have hHerm : (kernelEmbedGram k μ φ)ᵀ = kernelEmbedGram k μ φ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_kernelEmbedGram k μ φ).eq
    have hT : (kernelEmbedGram k μ φ)⁻¹ᵀ = (kernelEmbedGram k μ φ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hHerm]
    simpa using congrFun (congrFun hT i) j
  rw [hLHS, hRHS]
  simp only [kernelProjWeights_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : ∫ x, f x * φ i x ∂μ = ∫ y', φ i y' * f y' ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hinv_symm j i, hcomm]

/-- Normal equation satisfied by `kernelProjWeights k μ φ P` when `kernelEmbedGram k μ φ` is
positive definite. -/
theorem mulVec_kernelProjWeights_eq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (P : Measure Z) (hG : (kernelEmbedGram k μ φ).PosDef) :
    (kernelEmbedGram k μ φ) *ᵥ kernelProjWeights k μ φ P =
      fun i ↦ ∫ x, ∫ y, φ i x * k x y ∂P ∂μ := by
  rw [kernelProjWeights_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hG.isUnit), Matrix.one_mulVec]

/-- Orthogonality of the residual `kernelMeanEmbedMeasure k P - kernelMeanEmbed k μ
(kernelProjDensity k μ φ P)` against every embedded basis function `kernelMeanEmbed k μ (φ i)`. -/
theorem inner_kernelMeanEmbed_sub_kernelMeanEmbedMeasure_eq_zero {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → Z → ℝ} (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (i : ι) :
    ⟪kernelMeanEmbed k μ (φ i),
      kernelMeanEmbedMeasure k P - kernelMeanEmbed k μ (kernelProjDensity k μ φ P)⟫_ℝ = 0 := by
  rw [inner_sub_right, kernelMeanEmbed_kernelProjDensity P hφ, inner_sum]
  simp_rw [inner_smul_right]
  have h1 : ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbedMeasure k P⟫_ℝ =
      ∫ x, ∫ y, φ i x * k x y ∂P ∂μ :=
    inner_kernelMeanEmbed_kernelMeanEmbedMeasure (hφ i) hP
  have h2 : ∑ j, kernelProjWeights k μ φ P j *
      ⟪kernelMeanEmbed k μ (φ i), kernelMeanEmbed k μ (φ j)⟫_ℝ =
      ((kernelEmbedGram k μ φ) *ᵥ kernelProjWeights k μ φ P) i := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [h1, h2, mulVec_kernelProjWeights_eq P hG, sub_self]

/-- Pythagorean decomposition of the squared RKHS approximation error around the optimal
projection `kernelProjDensity k μ φ P`. -/
theorem norm_kernelMeanEmbed_sub_sq_add {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (w : ι → ℝ) :
    ‖kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P‖ ^ 2 =
      ‖kernelMeanEmbed k μ (∑ j, w j • φ j) -
          kernelMeanEmbed k μ (kernelProjDensity k μ φ P)‖ ^ 2 +
        ‖kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P‖ ^ 2 := by
  have hsplit : kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P =
      (kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbed k μ (kernelProjDensity k μ φ P)) +
        (kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P) := by
    abel
  have horth : ⟪kernelMeanEmbed k μ (∑ j, w j • φ j) -
        kernelMeanEmbed k μ (kernelProjDensity k μ φ P),
      kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P⟫_ℝ = 0 := by
    have hdiff : kernelMeanEmbed k μ (∑ j, w j • φ j) -
        kernelMeanEmbed k μ (kernelProjDensity k μ φ P) =
        ∑ j, (w j - kernelProjWeights k μ φ P j) • kernelMeanEmbed k μ (φ j) := by
      rw [kernelMeanEmbed_sum_smul Finset.univ w φ fun j _ ↦ hφ j,
        kernelMeanEmbed_kernelProjDensity P hφ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    rw [hdiff, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left]
    have hneg : kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P =
        -(kernelMeanEmbedMeasure k P - kernelMeanEmbed k μ (kernelProjDensity k μ φ P)) := by
      abel
    rw [hneg, inner_neg_right,
      inner_kernelMeanEmbed_sub_kernelMeanEmbedMeasure_eq_zero hG hφ hP j, neg_zero, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- `kernelProjDensity k μ φ P` achieves the minimum RKHS distance to `kernelMeanEmbedMeasure k P`
among all linear combinations `∑ j, w j • φ j`. -/
theorem norm_kernelMeanEmbed_kernelProjDensity_sub_le {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → Z → ℝ} (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) (w : ι → ℝ) :
    ‖kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P‖ ≤
      ‖kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_kernelMeanEmbed_sub_sq_add hG hφ hP w]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `kernelProjWeights k μ φ P` is a global minimizer of
`w ↦ ‖kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P‖` when
`kernelEmbedGram k μ φ` is positive definite. -/
theorem isMin_kernelProjDensity {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    IsMinOn
      (fun w : ι → ℝ ↦ ‖kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P‖)
      Set.univ (kernelProjWeights k μ φ P) := by
  intro w _
  dsimp only
  rw [← kernelProjDensity_eq_sum_smul]
  exact norm_kernelMeanEmbed_kernelProjDensity_sub_le hG hφ hP w

/-- Uniqueness of the optimal projection weights when `kernelEmbedGram k μ φ` is positive
definite. -/
theorem eq_kernelProjWeights_of_norm_sub_eq {k : Z → Z → ℝ} [Fact (toOpKernel k).PosSemidef]
    {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Z → ℝ}
    (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P)
    {w : ι → ℝ}
    (hw : ‖kernelMeanEmbed k μ (∑ j, w j • φ j) - kernelMeanEmbedMeasure k P‖ =
      ‖kernelMeanEmbed k μ (kernelProjDensity k μ φ P) - kernelMeanEmbedMeasure k P‖) :
    w = kernelProjWeights k μ φ P := by
  have hsq : ‖kernelMeanEmbed k μ (∑ j, w j • φ j) -
      kernelMeanEmbed k μ (kernelProjDensity k μ φ P)‖ ^ 2 = 0 := by
    have h0 := congrArg (· ^ 2) hw
    rw [norm_kernelMeanEmbed_sub_sq_add hG hφ hP w] at h0
    linarith
  have hdiff : kernelMeanEmbed k μ (∑ j, w j • φ j) -
      kernelMeanEmbed k μ (kernelProjDensity k μ φ P) =
      ∑ j, (w j - kernelProjWeights k μ φ P j) • kernelMeanEmbed k μ (φ j) := by
    rw [kernelMeanEmbed_sum_smul Finset.univ w φ fun j _ ↦ hφ j,
      kernelMeanEmbed_kernelProjDensity P hφ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  have hquad : (w - kernelProjWeights k μ φ P) ⬝ᵥ
      (kernelEmbedGram k μ φ) *ᵥ (w - kernelProjWeights k μ φ P) = 0 := by
    rw [dotProduct_mulVec_kernelEmbedGram]
    simpa only [Pi.sub_apply, ← hdiff] using hsq
  by_contra hne
  have hsub_ne : w - kernelProjWeights k μ φ P ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hG.dotProduct_mulVec_pos hsub_ne
  exact hpos.ne' (by simpa using hquad)

/-- Identification of `kernelMeanEmbed k μ (kernelProjDensity k μ φ P)` with the orthogonal
projection (`Submodule.starProjection`) of `kernelMeanEmbedMeasure k P` onto the
finite-dimensional subspace spanned by `{kernelMeanEmbed k μ (φ i)}`. -/
theorem kernelMeanEmbed_kernelProjDensity_eq_starProjection {k : Z → Z → ℝ}
    [Fact (toOpKernel k).PosSemidef] {μ P : Measure Z} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → Z → ℝ} (hG : (kernelEmbedGram k μ φ).PosDef)
    (hφ : ∀ i, Integrable (fun z ↦ φ i z • kerFun (OfKernel (toOpKernel k)) z 1) μ)
    (hP : Integrable (fun z ↦ kerFun (OfKernel (toOpKernel k)) z 1) P) :
    let S := Submodule.span ℝ (Set.range fun i ↦ kernelMeanEmbed k μ (φ i))
    have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    kernelMeanEmbed k μ (kernelProjDensity k μ φ P) =
      S.starProjection (kernelMeanEmbedMeasure k P) := by
  intro S hfin hcomp
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [kernelMeanEmbed_kernelProjDensity P hφ]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      rw [real_inner_comm]
      exact inner_kernelMeanEmbed_sub_kernelMeanEmbedMeasure_eq_zero hG hφ hP i
    · exact inner_zero_right _
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      rw [real_inner_smul_right, hx, mul_zero]

end KernelProjection

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Every constant kernel `k(x, y) = 1` on any type `Z` is positive semidefinite. -/
theorem isPsdKernel_const (Z : Type*) : IsPsdKernel (fun _ _ : Z ↦ (1 : ℝ)) := by
  rw [isPsdKernel_iff]
  refine ⟨fun _ _ ↦ rfl, fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ gramMatrix (fun _ _ : Z ↦ (1 : ℝ)) z *ᵥ x = (∑ i, x i) ^ 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, gramMatrix_apply, one_mul,
      Finset.mul_sum, sq, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum]
  exact sq_nonneg _

/-- For every `σ : ℝ`, the uncurried Gaussian kernel `(x, y) ↦ gaussianKernel σ x y` is
continuous on `E × E`. -/
theorem continuous_uncurry_gaussianKernel {E : Type*} [NormedAddCommGroup E] (σ : ℝ) :
    Continuous (Function.uncurry (gaussianKernel (E := E) σ)) := by
  have hfun : Function.uncurry (gaussianKernel (E := E) σ) =
      fun p : E × E ↦ Real.exp (-(1 / σ ^ 2) * ‖p.1 - p.2‖ ^ 2) := by
    funext p
    exact gaussianKernel_def σ p.1 p.2
  rw [hfun]
  refine Real.continuous_exp.comp ?_
  refine continuous_const.mul ?_
  exact ((continuous_fst.sub continuous_snd).norm).pow 2

/-- For every real inner product space `E` that is separable, the Gaussian RKHS
`OfKernel (toOpKernel (gaussianKernel σ))` is separable. -/
theorem separableSpace_ofKernel_gaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] (σ : ℝ) :
    have : Fact (toOpKernel (gaussianKernel (E := E) σ)).PosSemidef :=
      ⟨(isPsdKernel_gaussianKernel σ).posSemidef_toOpKernel⟩
    TopologicalSpace.SeparableSpace (OfKernel (toOpKernel (gaussianKernel (E := E) σ))) := by
  intro _
  exact separableSpace_ofKernel (continuous_uncurry_gaussianKernel (E := E) σ)

/-- Helper: integrability of the `gaussianKernel 1` embeddings of indicators of `[0, 1]` and
`[2, 3]` on `ℝ`. -/
private theorem integrable_gaussian_indicators :
    have : Fact (toOpKernel (gaussianKernel (E := ℝ) 1)).PosSemidef :=
      ⟨(isPsdKernel_gaussianKernel (E := ℝ) 1).posSemidef_toOpKernel⟩
    let φ : Fin 2 → ℝ → ℝ :=
      ![Set.indicator (Set.Icc 0 1) (fun _ ↦ 1), Set.indicator (Set.Icc 2 3) (fun _ ↦ 1)]
    ∀ i : Fin 2, Integrable (fun z ↦ φ i z •
      kerFun (OfKernel (toOpKernel (gaussianKernel (E := ℝ) 1))) z 1) volume := by
  intro _ φ i
  have hL1 : Integrable (φ i) volume := by
    fin_cases i <;> dsimp [φ]
    · exact (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (0 : ℝ) 1) (μ := volume)
        (hs := by simp) (hC := by simp)).integrable_indicator measurableSet_Icc
    · exact (integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (2 : ℝ) 3) (μ := volume)
        (hs := by simp) (hC := by simp)).integrable_indicator measurableSet_Icc
  exact integrable_smul_kerFun_one (continuous_uncurry_gaussianKernel 1) hL1
    fun z ↦ gaussianKernel_le_one 1 z z

/-- Positive witness: on `ℝ` with the Gaussian kernel (`σ = 1`) and Lebesgue measure, the
indicators of `[0, 1]` and `[2, 3]` produce a strictly positive definite `2 × 2` kernel
embedding Gram matrix. -/
theorem posDef_kernelEmbedGram_gaussian_indicators :
    have : Fact (toOpKernel (gaussianKernel (E := ℝ) 1)).PosSemidef :=
      ⟨(isPsdKernel_gaussianKernel (E := ℝ) 1).posSemidef_toOpKernel⟩
    let φ : Fin 2 → ℝ → ℝ :=
      ![Set.indicator (Set.Icc 0 1) (fun _ ↦ 1), Set.indicator (Set.Icc 2 3) (fun _ ↦ 1)]
    (kernelEmbedGram (gaussianKernel (E := ℝ) 1) volume φ).PosDef := by
  intro _ φ
  rw [posDef_kernelEmbedGram_iff_linearIndependent, Fintype.linearIndependent_iff]
  have hφ_int := integrable_gaussian_indicators
  let v₀ := kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume (φ 0)
  let v₁ := kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume (φ 1)
  have hv₀_int (x : ℝ) : v₀ x = ∫ y in Set.Icc (0 : ℝ) 1, gaussianKernel (E := ℝ) 1 x y := by
    change (kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume (φ 0)) x = _
    rw [kernelMeanEmbed_apply (hφ_int 0) x]
    have heq : (fun y ↦ gaussianKernel (E := ℝ) 1 x y * φ 0 y) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ gaussianKernel (E := ℝ) 1 x y) := by
      ext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [φ, hy]
    rw [heq, integral_indicator measurableSet_Icc]
  have hv₁_int (x : ℝ) : v₁ x = ∫ y in Set.Icc (2 : ℝ) 3, gaussianKernel (E := ℝ) 1 x y := by
    change (kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume (φ 1)) x = _
    rw [kernelMeanEmbed_apply (hφ_int 1) x]
    have heq : (fun y ↦ gaussianKernel (E := ℝ) 1 x y * φ 1 y) =
        Set.indicator (Set.Icc (2 : ℝ) 3) (fun y ↦ gaussianKernel (E := ℝ) 1 x y) := by
      ext y
      by_cases hy : y ∈ Set.Icc (2 : ℝ) 3 <;> simp [φ, hy]
    rw [heq, integral_indicator measurableSet_Icc]
  have hv₀_0 : Real.exp (-1) ≤ v₀ 0 := by
    rw [hv₀_int 0]
    have hconst : ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-1) = Real.exp (-1) := by
      simp [Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp)) ?_ measurableSet_Icc
      fun y hy ↦ ?_
    · exact ((continuous_uncurry_gaussianKernel 1).comp
        (Continuous.prodMk_right 0)).continuousOn.integrableOn_compact isCompact_Icc
    · rw [gaussianKernel_def]
      simp only [one_pow, div_one, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
      refine Real.exp_le_exp.mpr ?_
      have hy0 : 0 ≤ y := hy.1
      have hy1 : y ≤ 1 := hy.2
      nlinarith
  have hv₁_0 : v₁ 0 ≤ Real.exp (-4) := by
    rw [hv₁_int 0]
    have hconst : ∫ _ in Set.Icc (2 : ℝ) 3, Real.exp (-4) = Real.exp (-4) := by
      simp [Measure.real]
      norm_num
    rw [← hconst]
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp)) measurableSet_Icc
      fun y hy ↦ ?_
    · exact ((continuous_uncurry_gaussianKernel 1).comp
        (Continuous.prodMk_right 0)).continuousOn.integrableOn_compact isCompact_Icc
    · rw [gaussianKernel_def]
      simp only [one_pow, div_one, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
      refine Real.exp_le_exp.mpr ?_
      have hy2 : 2 ≤ y := hy.1
      nlinarith
  have hv₀_3 : v₀ 3 ≤ Real.exp (-4) := by
    rw [hv₀_int 3]
    have hconst : ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-4) = Real.exp (-4) := by
      simp [Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp)) measurableSet_Icc
      fun y hy ↦ ?_
    · exact ((continuous_uncurry_gaussianKernel 1).comp
        (Continuous.prodMk_right 3)).continuousOn.integrableOn_compact isCompact_Icc
    · rw [gaussianKernel_def]
      simp only [one_pow, div_one, Real.norm_eq_abs, sq_abs]
      refine Real.exp_le_exp.mpr ?_
      have hy1 : y ≤ 1 := hy.2
      nlinarith
  have hv₁_3 : Real.exp (-1) ≤ v₁ 3 := by
    rw [hv₁_int 3]
    have hconst : ∫ _ in Set.Icc (2 : ℝ) 3, Real.exp (-1) = Real.exp (-1) := by
      simp [Measure.real]
      norm_num
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp)) ?_ measurableSet_Icc
      fun y hy ↦ ?_
    · exact ((continuous_uncurry_gaussianKernel 1).comp
        (Continuous.prodMk_right 3)).continuousOn.integrableOn_compact isCompact_Icc
    · rw [gaussianKernel_def]
      simp only [one_pow, div_one, Real.norm_eq_abs, sq_abs]
      refine Real.exp_le_exp.mpr ?_
      have hy2 : 2 ≤ y := hy.1
      have hy3 : y ≤ 3 := hy.2
      nlinarith
  have hv₁_0_nonneg : 0 ≤ v₁ 0 := by
    rw [hv₁_int 0]
    exact setIntegral_nonneg measurableSet_Icc fun y _ ↦ (gaussianKernel_pos 1 0 y).le
  have hv₀_3_nonneg : 0 ≤ v₀ 3 := by
    rw [hv₀_int 3]
    exact setIntegral_nonneg measurableSet_Icc fun y _ ↦ (gaussianKernel_pos 1 3 y).le
  have hdet_pos : 0 < v₀ 0 * v₁ 3 - v₁ 0 * v₀ 3 := by
    have h1 : Real.exp (-2) ≤ v₀ 0 * v₁ 3 := by
      calc Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ v₀ 0 * v₁ 3 :=
          mul_le_mul hv₀_0 hv₁_3 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hv₀_0)
    have h2 : v₁ 0 * v₀ 3 ≤ Real.exp (-8) := by
      calc v₁ 0 * v₀ 3 ≤ Real.exp (-4) * Real.exp (-4) :=
            mul_le_mul hv₁_0 hv₀_3 hv₀_3_nonneg (Real.exp_pos _).le
        _ = Real.exp (-8) := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (-8) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have h0 : c 0 * v₀ 0 + c 1 * v₁ 0 = 0 := by
    have := congrFun (congrArg DFunLike.coe hc) 0
    simpa [v₀, v₁] using this
  have h3 : c 0 * v₀ 3 + c 1 * v₁ 3 = 0 := by
    have := congrFun (congrArg DFunLike.coe hc) 3
    simpa [v₀, v₁] using this
  have hc0 : c 0 = 0 := by
    have hmul : c 0 * (v₀ 0 * v₁ 3 - v₁ 0 * v₀ 3) = 0 := by
      calc c 0 * (v₀ 0 * v₁ 3 - v₁ 0 * v₀ 3)
          = (c 0 * v₀ 0 + c 1 * v₁ 0) * v₁ 3 - (c 0 * v₀ 3 + c 1 * v₁ 3) * v₁ 0 := by ring
        _ = 0 := by rw [h0, h3]; ring
    exact (mul_eq_zero.mp hmul).resolve_right hdet_pos.ne'
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at h3
    exact (mul_eq_zero.mp h3).resolve_right (lt_of_lt_of_le (Real.exp_pos _) hv₁_3).ne'
  fin_cases i <;> assumption

/-- Positive projection witness: for the Gaussian kernel on `ℝ`, Lebesgue reference measure,
disjoint interval indicators `φ = ![1_{[0, 1]}, 1_{[2, 3]}]`, and target measure
`P = volume.restrict [0, 1]`, the optimal projection weights are `![1, 0]` and the minimum RKHS
distance is `0`. -/
theorem kernelProjWeights_gaussian_indicators_Icc :
    have : Fact (toOpKernel (gaussianKernel (E := ℝ) 1)).PosSemidef :=
      ⟨(isPsdKernel_gaussianKernel (E := ℝ) 1).posSemidef_toOpKernel⟩
    let φ : Fin 2 → ℝ → ℝ :=
      ![Set.indicator (Set.Icc 0 1) (fun _ ↦ 1), Set.indicator (Set.Icc 2 3) (fun _ ↦ 1)]
    let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
    kernelProjWeights (gaussianKernel (E := ℝ) 1) volume φ P = ![1, 0] := by
  intro _ φ P
  have hG : (kernelEmbedGram (gaussianKernel (E := ℝ) 1) volume φ).PosDef :=
    posDef_kernelEmbedGram_gaussian_indicators
  have hφ_int := integrable_gaussian_indicators
  have hP_fin : IsFiniteMeasure P := ⟨by simp [P]⟩
  have hP_int : Integrable (fun z ↦
      kerFun (OfKernel (toOpKernel (gaussianKernel (E := ℝ) 1))) z 1) P :=
    integrable_kerFun_one (continuous_uncurry_gaussianKernel 1)
      fun z ↦ gaussianKernel_le_one 1 z z
  have hP_dens : P = volume.withDensity (fun z ↦ ENNReal.ofReal (φ 0 z)) := by
    ext s hs
    rw [withDensity_apply _ hs]
    have h_eq : (fun z ↦ ENNReal.ofReal (φ 0 z)) =
        Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) := by
      ext z
      by_cases hz : z ∈ Set.Icc (0 : ℝ) 1 <;> simp [φ, hz]
    rw [h_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, one_mul,
      Measure.restrict_apply hs]
    simp [Set.inter_comm]
  have hm_eq : kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume (φ 0) =
      kernelMeanEmbedMeasure (gaussianKernel (E := ℝ) 1) P := by
    refine kernelMeanEmbed_eq_kernelMeanEmbedMeasure hP_dens ?_ ?_
    · exact (measurable_const.indicator measurableSet_Icc).aemeasurable
    · exact Eventually.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hsum : (∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j • φ j) = φ 0 := by
    ext z
    simp [Fin.sum_univ_two]
  have hnorm_zero : ‖kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume
      (∑ j : Fin 2, (![1, 0] : Fin 2 → ℝ) j • φ j) -
      kernelMeanEmbedMeasure (gaussianKernel (E := ℝ) 1) P‖ = 0 := by
    rw [hsum, hm_eq, sub_self, norm_zero]
  have hmin_le : ‖kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume
      (kernelProjDensity (gaussianKernel (E := ℝ) 1) volume φ P) -
      kernelMeanEmbedMeasure (gaussianKernel (E := ℝ) 1) P‖ ≤ 0 := by
    rw [← hnorm_zero]
    exact norm_kernelMeanEmbed_kernelProjDensity_sub_le hG hφ_int hP_int ![1, 0]
  have hmin_zero : ‖kernelMeanEmbed (gaussianKernel (E := ℝ) 1) volume
      (kernelProjDensity (gaussianKernel (E := ℝ) 1) volume φ P) -
      kernelMeanEmbedMeasure (gaussianKernel (E := ℝ) 1) P‖ = 0 :=
    le_antisymm hmin_le (norm_nonneg _)
  exact (eq_kernelProjWeights_of_norm_sub_eq hG hφ_int hP_int
    (hnorm_zero.trans hmin_zero.symm)).symm

/-- Negative witness (linear dependence): repeating a basis density produces a singular,
non-positive-definite kernel embedding Gram matrix. -/
theorem not_posDef_kernelEmbedGram_coincident {Z : Type*} [MeasurableSpace Z]
    (k : Z → Z → ℝ) [Fact (toOpKernel k).PosSemidef] (μ : Measure Z) (f : Z → ℝ) :
    ¬ (kernelEmbedGram k μ ![f, f]).PosDef := by
  intro hpd
  have hquad : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
      (kernelEmbedGram k μ ![f, f]) *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
    rw [dotProduct_mulVec_kernelEmbedGram, Fin.sum_univ_two]
    simp
  have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num at this
  exact (hpd.dotProduct_mulVec_pos hne).ne' (by simpa using hquad)

/-- Negative witness (non-characteristic kernel): the constant kernel `k(x, y) = 1` on `ℝ` is
continuous, bounded, and positive semidefinite, yet `kernelMeanEmbedMeasure` fails to separate
distinct Dirac probability measures. -/
theorem not_injective_kernelMeanEmbedMeasure_const :
    let k : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    have : Fact (toOpKernel k).PosSemidef := ⟨(isPsdKernel_const ℝ).posSemidef_toOpKernel⟩
    kernelMeanEmbedMeasure k (Measure.dirac (0 : ℝ)) =
      kernelMeanEmbedMeasure k (Measure.dirac (1 : ℝ)) ∧
      Measure.dirac (0 : ℝ) ≠ Measure.dirac (1 : ℝ) := by
  intro k _
  refine ⟨?_, ?_⟩
  · ext x
    simp only [kernelMeanEmbedMeasure_dirac, kerFun_one_apply, k]
  · intro h
    have h0 : (Measure.dirac (0 : ℝ)) {0} = (Measure.dirac (1 : ℝ)) {0} := by rw [h]
    simp at h0

/-- Negative witness (non-PSD operator lift): for `σ > 0`, the Hardy forward multiquadric does
not lift to a positive-semidefinite operator-valued kernel `toOpKernel`. -/
theorem not_posSemidef_toOpKernel_hardyForwardMultiquadric {σ : ℝ} (hσ : 0 < σ) :
    ¬ (toOpKernel (hardyForwardMultiquadric (E := ℝ) σ)).PosSemidef := by
  intro hop
  rw [RKHS.posSemidef_iff_re_sum_kernel'] at hop
  let vv : ℝ →₀ ℝ := Finsupp.single (0 : ℝ) (1 : ℝ) + Finsupp.single σ (-1 : ℝ)
  have hnonneg := hop.2 vv
  let F : ℝ → ℝ → ℝ := fun a w ↦
    vv.sum fun b w' ↦ ⟪toOpKernel (hardyForwardMultiquadric (E := ℝ) σ) b a w, w'⟫_ℝ
  have hF_zero (a : ℝ) : F a 0 = 0 := by
    dsimp only [F]
    simp
  have hF_add (a c₁ c₂ : ℝ) : F a (c₁ + c₂) = F a c₁ + F a c₂ := by
    dsimp only [F]
    have hlin : ∀ b w',
        ⟪toOpKernel (hardyForwardMultiquadric (E := ℝ) σ) b a (c₁ + c₂), w'⟫_ℝ =
          ⟪toOpKernel (hardyForwardMultiquadric (E := ℝ) σ) b a c₁, w'⟫_ℝ +
            ⟪toOpKernel (hardyForwardMultiquadric (E := ℝ) σ) b a c₂, w'⟫_ℝ := by
      intro b w'
      rw [map_add, inner_add_left]
    simp_rw [hlin]
    exact Finsupp.sum_add
  have hF (a w : ℝ) :
      F a w = hardyForwardMultiquadric (E := ℝ) σ 0 a * w -
        hardyForwardMultiquadric (E := ℝ) σ σ a * w := by
    dsimp only [F, vv]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [toOpKernel_apply]
    ring
  have hsum : vv.sum F =
      hardyForwardMultiquadric (E := ℝ) σ 0 0 - hardyForwardMultiquadric (E := ℝ) σ σ 0 -
        (hardyForwardMultiquadric (E := ℝ) σ 0 σ - hardyForwardMultiquadric (E := ℝ) σ σ σ) := by
    dsimp only [vv]
    rw [Finsupp.sum_add_index' hF_zero hF_add,
      Finsupp.sum_single_index (hF_zero 0), Finsupp.sum_single_index (hF_zero σ), hF, hF]
    ring
  have hσ2 : (1 / σ ^ 2) * σ ^ 2 = 1 := by field_simp [hσ.ne']
  have h00 : hardyForwardMultiquadric (E := ℝ) σ 0 0 = 1 := by
    simp [hardyForwardMultiquadric_def]
  have h11 : hardyForwardMultiquadric (E := ℝ) σ σ σ = 1 := by
    simp [hardyForwardMultiquadric_def]
  have h01 : hardyForwardMultiquadric (E := ℝ) σ 0 σ = Real.sqrt 2 := by
    rw [hardyForwardMultiquadric_def, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, hσ2]
    norm_num
  have h10 : hardyForwardMultiquadric (E := ℝ) σ σ 0 = Real.sqrt 2 := by
    rw [hardyForwardMultiquadric_def, sub_zero, Real.norm_eq_abs, sq_abs, hσ2]
    norm_num
  have hval : vv.sum F = 2 - 2 * Real.sqrt 2 := by
    rw [hsum, h00, h11, h01, h10]
    ring
  change 0 ≤ RCLike.re (vv.sum F) at hnonneg
  rw [RCLike.re_to_real, hval] at hnonneg
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Witnesses

end RKHS
