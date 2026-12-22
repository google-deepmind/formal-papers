/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Multilinear

/-!
# Sum-Indexed Schwartz Tensor Products, Tempered Kernel Theorems, and Invariant Distributions

This module develops the sum-indexed tensor-product, density, tempered Schwartz kernel, and
invariance infrastructure on finite-dimensional real Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Sum-indexed tensor products on `𝓢` and `L²`**: measure preservation
   `Metaplectic.measurePreserving_sumEquivProd` for `EuclideanSpace.sumEquivProd`, the Schwartz
   tensor product `Metaplectic.sumTensor` with its algebraic, vanishing, and continuity API, and
   the Hilbert `L²` tensor product `Metaplectic.lpTensor` satisfying
   `‖lpTensor f g‖ = ‖f‖ * ‖g‖` and compatibility with `SchwartzMap.toLp`.
2. **Completed projective tensor isomorphism and multi-space density**: transporting
   `SchwartzMap.completedProjectiveTensorCLE` to arbitrary finite index types yields
   `Metaplectic.completedProjectiveTensorSumCLE`, giving density of elementary tensor spans in
   `𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`, `L²(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`, and weak* density in
   `𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)` via weak* density of `𝓢` in `𝓢'`
   (`Metaplectic.dense_range_toTemperedDistributionCLM`, proved from unconditional Hermite
   expansions).
3. **Sequential-topological weak* continuity and Tempered Schwartz Kernel Theorems**: equivalence
   between continuity and sequential weak* continuity for maps `𝓢(E, ℂ) → 𝓢'(F, ℂ)`, the linear
   tempered Schwartz kernel isomorphism `Metaplectic.schwartzKernelEquiv`, and the bilinear
   extension and kernel theorems `Metaplectic.existsUnique_linearExtension_of_bilinear` and
   `Metaplectic.existsUnique_kernel_of_bilinear`.
4. **Translation-invariant and modulation-invariant tempered distributions**: exact
   characterizations on any finite-dimensional real inner product space `E` showing that
   translation-invariant tempered distributions are scalar multiples of Lebesgue measure and
   modulation-invariant tempered distributions are scalar multiples of
   `TemperedDistribution.delta 0`.

## Main declarations

* `Metaplectic.measurePreserving_sumEquivProd`
* `Metaplectic.sumTensor`, `Metaplectic.sumTensor_def`, `Metaplectic.sumTensor_apply`,
  `Metaplectic.sumTensor_apply_sumEquivProd`, `Metaplectic.sumTensor_eq_zero_iff`,
  `Metaplectic.sumTensorBilin`, `Metaplectic.continuous_sumTensor`,
  `Metaplectic.continuous_sumTensor_left`, `Metaplectic.continuous_sumTensor_right`
* `Metaplectic.lpTensor`, `Metaplectic.coeFn_lpTensor`, `Metaplectic.norm_lpTensor`,
  `Metaplectic.lpTensor_toLp`
* `Metaplectic.completedProjectiveTensorSumCLE`,
  `Metaplectic.completedProjectiveTensorSumCLE_tmul`
* `Metaplectic.dense_span_sumTensor_schwartz`, `Metaplectic.continuousLinearMap_ext_sumTensor`,
  `Metaplectic.temperedDistribution_ext_sumTensor`,
  `Metaplectic.dense_span_sumTensor_lp2`, `Metaplectic.dense_range_toTemperedDistributionCLM`,
  `Metaplectic.dense_span_sumTensor_tempered`
* `Metaplectic.continuous_toTemperedDistribution_iff_seqContinuous`,
  `Metaplectic.continuous_toTemperedDistribution_iff_forall_seq_eval`,
  `Metaplectic.schwartzKernelEquiv`, `Metaplectic.schwartzKernelEquiv_apply`,
  `Metaplectic.schwartzKernelEquiv_symm_apply`,
  `Metaplectic.existsUnique_linearExtension_of_bilinear`,
  `Metaplectic.existsUnique_kernel_of_bilinear`
* `Metaplectic.existsUnique_eq_smul_volume_of_translate_invariant`,
  `Metaplectic.translate_invariant_iff_exists_smul_volume`,
  `Metaplectic.existsUnique_eq_smul_delta_of_modulate_invariant`,
  `Metaplectic.modulate_invariant_iff_exists_smul_delta`
* `Metaplectic.sumTensor_hermite_ne_zero`,
  `Metaplectic.delta_zero_modulate_invariant_and_not_translate_invariant`,
  `Metaplectic.volume_translate_invariant_and_not_modulate_invariant`

## References

* Karlheinz Gröchenig, Irina Shafkulovska, *A Characterization of Metaplectic Time-Frequency
  Representations*, arXiv:2505.03218 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter LocallyConvex MeasureTheory Set TopologicalSpace Topology
open scoped BigOperators Distributions ENNReal FourierTransform InnerProductSpace LineDeriv NNReal
  SchwartzMap TensorProduct

namespace Metaplectic

/-! ### Sum-indexed coordinate splitting and Schwartz tensor product -/

section SumCoord

/-- `EuclideanSpace.sumEquivProd` preserves Lebesgue measure between `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`
and the product space `EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂`. -/
theorem measurePreserving_sumEquivProd (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    MeasurePreserving (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂))
      volume (volume.prod volume) := by
  exact ((PiLp.volume_preserving_toLp ι₁).prod (PiLp.volume_preserving_toLp ι₂)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦ ℝ)).comp
      (PiLp.volume_preserving_ofLp (ι₁ ⊕ ι₂)))

end SumCoord

section SumTensor

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Sum-indexed tensor product of complex Schwartz functions on `EuclideanSpace ℝ ι₁` and
`EuclideanSpace ℝ ι₂`, sending `(f, g)` to `z ↦ f (z|_{ι₁}) * g (z|_{ι₂})`. -/
noncomputable def sumTensor
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)) (SchwartzMap.prodMul f g)

/-- Definitional unfolding of `Metaplectic.sumTensor`. -/
theorem sumTensor_def (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor f g =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂))
        (SchwartzMap.prodMul f g) := by
  rfl

@[simp, grind =]
theorem sumTensor_apply (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ))
    (z : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    sumTensor f g z =
      f (WithLp.toLp 2 fun i : ι₁ ↦ z (Sum.inl i)) *
        g (WithLp.toLp 2 fun j : ι₂ ↦ z (Sum.inr j)) := by
  rw [sumTensor_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.prodMul_apply]
  rfl

/-- Pointwise evaluation of `Metaplectic.sumTensor` in terms of `EuclideanSpace.sumEquivProd`. -/
theorem sumTensor_apply_sumEquivProd (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) (z : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    sumTensor f g z =
      f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2 := by
  rw [sumTensor_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.prodMul_apply]

@[simp]
theorem sumTensor_add_left (f₁ f₂ : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor (f₁ + f₂) g = sumTensor f₁ g + sumTensor f₂ g := by
  ext z; simp [add_mul]

@[simp]
theorem sumTensor_add_right (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor f (g₁ + g₂) = sumTensor f g₁ + sumTensor f g₂ := by
  ext z; simp [mul_add]

@[simp]
theorem sumTensor_smul_left (c : ℂ) (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor (c • f) g = c • sumTensor f g := by
  ext z; simp [mul_assoc]

@[simp]
theorem sumTensor_smul_right (c : ℂ) (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor f (c • g) = c • sumTensor f g := by
  ext z; simp [mul_left_comm]

@[simp]
theorem sumTensor_zero_left (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor (0 : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) g = 0 := by
  ext z; simp

@[simp]
theorem sumTensor_zero_right (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) :
    sumTensor f (0 : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) = 0 := by
  ext z; simp

/-- A Schwartz tensor product `sumTensor f g` vanishes if and only if `f = 0` or `g = 0`. -/
@[simp, grind =]
theorem sumTensor_eq_zero_iff (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensor f g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨hf, hg⟩
  have hfx : ∃ x : EuclideanSpace ℝ ι₁, f x ≠ 0 := by
    by_contra h0; push Not at h0; exact hf (SchwartzMap.ext h0)
  have hgy : ∃ y : EuclideanSpace ℝ ι₂, g y ≠ 0 := by
    by_contra h0; push Not at h0; exact hg (SchwartzMap.ext h0)
  obtain ⟨x, hx⟩ := hfx
  obtain ⟨y, hy⟩ := hgy
  have hz := DFunLike.congr_fun h
    ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)).symm (x, y))
  rw [sumTensor_apply_sumEquivProd, ContinuousLinearEquiv.apply_symm_apply, zero_apply] at hz
  exact mul_ne_zero hx hy hz

/-- `Metaplectic.sumTensor` bundled as a `ℂ`-bilinear map. -/
noncomputable def sumTensorBilin :
    𝓢(EuclideanSpace ℝ ι₁, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ]
      𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) where
  toFun f :=
    { toFun := fun g ↦ sumTensor f g
      map_add' := sumTensor_add_right f
      map_smul' := fun c g ↦ sumTensor_smul_right c f g }
  map_add' f₁ f₂ := by ext g z; simp
  map_smul' c f := by ext g z; simp

theorem sumTensorBilin_def (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensorBilin f g = sumTensor f g := by
  rfl

@[simp, grind =]
theorem sumTensorBilin_apply (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    sumTensorBilin f g = sumTensor f g := by
  rfl

end SumTensor

/-! ### Sum-indexed Hilbert `L²` tensor product -/

section LpTensor

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private lemma aestronglyMeasurable_prodMul
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ f p.1 * g p.2)
      (volume.prod volume) :=
  ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
    ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private lemma eLpNorm_prodMul_eq
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    eLpNorm (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ f p.1 * g p.2) 2
        (volume.prod volume) =
      eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (aestronglyMeasurable_prodMul f g),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable g)]
  have hprod :
      ∫⁻ p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂,
          ‖f p.1 * g p.2‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(volume.prod volume) =
        (∫⁻ x : EuclideanSpace ℝ ι₁, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) *
          (∫⁻ y : EuclideanSpace ℝ ι₂, ‖g y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume) := by
    have hfun : (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦
          ‖f p.1 * g p.2‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        fun p ↦ (‖f p.1‖ₑ ^ (2 : ℝ≥0∞).toReal) * (‖g p.2‖ₑ ^ (2 : ℝ≥0∞).toReal) := by
      ext p; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    rw [hfun]
    exact lintegral_prod_mul
      ((Lp.aestronglyMeasurable f).eNorm.pow_const _)
      ((Lp.aestronglyMeasurable g).eNorm.pow_const _)
  rw [hprod, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

/-- Square-integrability of `(f ∘ fst ∘ sumEquivProd) * (g ∘ snd ∘ sumEquivProd)` for
`f ∈ L²(E_{ι₁})` and `g ∈ L²(E_{ι₂})`. -/
theorem memLp_lpTensorFun
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    MemLp (fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2) 2 volume := by
  have hprod : MemLp (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ f p.1 * g p.2) 2
      (volume.prod volume) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), eLpNorm_prodMul_eq]
    exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top g)
  exact hprod.comp_measurePreserving (measurePreserving_sumEquivProd ι₁ ι₂)

private lemma quasiMeasurePreserving_fst_sumEquivProd :
    QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂) z).1)
      volume volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_sumEquivProd ι₁ ι₂).quasiMeasurePreserving

private lemma quasiMeasurePreserving_snd_sumEquivProd :
    QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂) z).2)
      volume volume :=
  Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_sumEquivProd ι₁ ι₂).quasiMeasurePreserving

/-- Sum-indexed Hilbert `L²` tensor product of square-integrable functions on
`EuclideanSpace ℝ ι₁` and `EuclideanSpace ℝ ι₂`. -/
noncomputable def lpTensor
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) :=
  (memLp_lpTensorFun f g).toLp
    (fun z ↦ f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2)

theorem lpTensor_def
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor f g =
      (memLp_lpTensorFun f g).toLp
        (fun z ↦ f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2) := by
  rfl

/-- Almost-everywhere pointwise formula for `Metaplectic.lpTensor`. -/
theorem coeFn_lpTensor
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    (lpTensor f g : EuclideanSpace ℝ (ι₁ ⊕ ι₂) → ℂ) =ᵐ[volume]
      fun z ↦ f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2 :=
  (memLp_lpTensorFun f g).coeFn_toLp

/-- Cross-norm identity `‖lpTensor f g‖ = ‖f‖ * ‖g‖`. -/
@[simp, grind =]
theorem norm_lpTensor
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    ‖lpTensor f g‖ = ‖f‖ * ‖g‖ := by
  have hcomp : eLpNorm (fun z ↦
        f (EuclideanSpace.sumEquivProd z).1 * g (EuclideanSpace.sumEquivProd z).2) 2 volume =
      eLpNorm (fun p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ ↦ f p.1 * g p.2) 2
        (volume.prod volume) :=
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_prodMul f g)
      (measurePreserving_sumEquivProd ι₁ ι₂)
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_lpTensor f g),
    hcomp, eLpNorm_prodMul_eq, ENNReal.toReal_mul]

@[simp]
theorem lpTensor_add_left
    (f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor (f₁ + f₂) g = lpTensor f₁ g + lpTensor f₂ g := by
  apply Lp.ext
  filter_upwards [coeFn_lpTensor (f₁ + f₂) g, Lp.coeFn_add (lpTensor f₁ g) (lpTensor f₂ g),
    coeFn_lpTensor f₁ g, coeFn_lpTensor f₂ g,
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_fst_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (Lp.coeFn_add f₁ f₂)] with z h1 h2 h3 h4 hf
  simp only [Pi.add_apply] at h2 hf; rw [h1, h2, h3, h4, hf, add_mul]

@[simp]
theorem lpTensor_add_right
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g₁ g₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor f (g₁ + g₂) = lpTensor f g₁ + lpTensor f g₂ := by
  apply Lp.ext
  filter_upwards [coeFn_lpTensor f (g₁ + g₂), Lp.coeFn_add (lpTensor f g₁) (lpTensor f g₂),
    coeFn_lpTensor f g₁, coeFn_lpTensor f g₂,
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_snd_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (Lp.coeFn_add g₁ g₂)] with z h1 h2 h3 h4 hg
  simp only [Pi.add_apply] at h2 hg; rw [h1, h2, h3, h4, hg, mul_add]

@[simp]
theorem lpTensor_smul_left (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor (c • f) g = c • lpTensor f g := by
  apply Lp.ext
  filter_upwards [coeFn_lpTensor (c • f) g, Lp.coeFn_smul c (lpTensor f g), coeFn_lpTensor f g,
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_fst_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (Lp.coeFn_smul c f)] with z h1 h2 h3 hf
  simp only [Pi.smul_apply, smul_eq_mul] at h2 hf; rw [h1, h2, h3, hf, mul_assoc]

@[simp]
theorem lpTensor_smul_right (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁)))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor f (c • g) = c • lpTensor f g := by
  apply Lp.ext
  filter_upwards [coeFn_lpTensor f (c • g), Lp.coeFn_smul c (lpTensor f g), coeFn_lpTensor f g,
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_snd_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (Lp.coeFn_smul c g)] with z h1 h2 h3 hg
  simp only [Pi.smul_apply, smul_eq_mul] at h2 hg; rw [h1, h2, h3, hg, mul_left_comm]

@[simp]
theorem lpTensor_zero_left
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) :
    lpTensor (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁))) g = 0 := by
  rw [← zero_smul ℂ (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁))),
    lpTensor_smul_left, zero_smul]

@[simp]
theorem lpTensor_zero_right
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₁))) :
    lpTensor f (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))) = 0 := by
  rw [← zero_smul ℂ (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι₂))),
    lpTensor_smul_right, zero_smul]

/-- Compatibility of `Metaplectic.lpTensor` with `Metaplectic.sumTensor` under
`SchwartzMap.toLp`. -/
@[simp, grind =]
theorem lpTensor_toLp
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    lpTensor (f.toLp 2) (g.toLp 2) = (sumTensor f g).toLp 2 := by
  apply Lp.ext
  filter_upwards [coeFn_lpTensor (f.toLp 2) (g.toLp 2),
    (sumTensor f g).coeFn_toLp (p := 2) (by norm_num) volume,
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_fst_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (f.coeFn_toLp (p := 2) (by norm_num) volume),
    QuasiMeasurePreserving.ae (quasiMeasurePreserving_snd_sumEquivProd (ι₁ := ι₁) (ι₂ := ι₂))
      (g.coeFn_toLp (p := 2) (by norm_num) volume)] with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, sumTensor_apply_sumEquivProd]

end LpTensor

/-! ### Completed projective tensor isomorphism and multi-space tensor density -/

section CompletedProjectiveTensorAndDensity

private noncomputable def schwartzCongrCLE {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    𝓢(EuclideanSpace ℝ α, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ β, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toContinuousLinearEquiv)
    (by
      ext g y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [LinearIsometryEquiv.apply_symm_apply])
    (by
      ext f x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [LinearIsometryEquiv.symm_apply_apply])

private lemma schwartzCongrCLE_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : 𝓢(EuclideanSpace ℝ α, ℂ)) (y : EuclideanSpace ℝ β) :
    schwartzCongrCLE e f y = f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm y) := by
  simp [schwartzCongrCLE, LinearIsometryEquiv.piLpCongrLeft_symm]

private lemma schwartzCongrCLE_symm_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : 𝓢(EuclideanSpace ℝ β, ℂ)) (x : EuclideanSpace ℝ α) :
    (schwartzCongrCLE e).symm g x = g (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) := by
  rfl

private noncomputable def completedTensorCongrCLE
    {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂) :
    CompletedProjectiveTensor ℂ E₁ F₁ ≃L[ℂ] CompletedProjectiveTensor ℂ E₂ F₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (CompletedProjectiveTensor.map e₁.toContinuousLinearMap e₂.toContinuousLinearMap)
    (CompletedProjectiveTensor.map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap)
    (by
      rw [← CompletedProjectiveTensor.map_comp,
        show e₁.toContinuousLinearMap.comp e₁.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ E₂ from by ext x; simp,
        show e₂.toContinuousLinearMap.comp e₂.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ F₂ from by ext y; simp,
        CompletedProjectiveTensor.map_id])
    (by
      rw [← CompletedProjectiveTensor.map_comp,
        show e₁.symm.toContinuousLinearMap.comp e₁.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ E₁ from by ext x; simp,
        show e₂.symm.toContinuousLinearMap.comp e₂.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ F₁ from by ext y; simp,
        CompletedProjectiveTensor.map_id])

/-- **Completed projective tensor isomorphism for sum-indexed Euclidean Schwartz spaces**:
`𝓢(EuclideanSpace ℝ ι₁, ℂ) ⊗̂_π 𝓢(EuclideanSpace ℝ ι₂, ℂ) ≃L[ℂ]`
`𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`, sending a pure tensor `tmul f g` to `sumTensor f g`. -/
noncomputable def completedProjectiveTensorSumCLE (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ) ≃L[ℂ]
      𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) :=
  let e₁ := Fintype.equivFin ι₁
  let e₂ := Fintype.equivFin ι₂
  let e₁₂ : ι₁ ⊕ ι₂ ≃ Fin (Fintype.card ι₁ + Fintype.card ι₂) :=
    (Equiv.sumCongr e₁ e₂).trans finSumFinEquiv
  (completedTensorCongrCLE (schwartzCongrCLE e₁) (schwartzCongrCLE e₂)).trans
    ((SchwartzMap.completedProjectiveTensorCLE (Fintype.card ι₁) (Fintype.card ι₂)).trans
      (schwartzCongrCLE e₁₂).symm)

theorem completedProjectiveTensorSumCLE_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂]
    (u : CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    completedProjectiveTensorSumCLE ι₁ ι₂ u =
      let e₁ := Fintype.equivFin ι₁
      let e₂ := Fintype.equivFin ι₂
      let e₁₂ : ι₁ ⊕ ι₂ ≃ Fin (Fintype.card ι₁ + Fintype.card ι₂) :=
        (Equiv.sumCongr e₁ e₂).trans finSumFinEquiv
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₁₂).toContinuousLinearEquiv
        (SchwartzMap.completedProjectiveTensorCLE (Fintype.card ι₁) (Fintype.card ι₂)
          (CompletedProjectiveTensor.map
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
              (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₁).symm.toContinuousLinearEquiv)
            (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
              (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₂).symm.toContinuousLinearEquiv) u)) := by
  rfl

/-- `completedProjectiveTensorSumCLE` sends a pure tensor `tmul f g` to `sumTensor f g`. -/
@[grind =]
theorem completedProjectiveTensorSumCLE_tmul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    completedProjectiveTensorSumCLE ι₁ ι₂ (CompletedProjectiveTensor.tmul ℂ _ _ f g) =
      sumTensor f g := by
  let e₁ := Fintype.equivFin ι₁
  let e₂ := Fintype.equivFin ι₂
  let e₁₂ : ι₁ ⊕ ι₂ ≃ Fin (Fintype.card ι₁ + Fintype.card ι₂) :=
    (Equiv.sumCongr e₁ e₂).trans finSumFinEquiv
  change (schwartzCongrCLE e₁₂).symm
      (SchwartzMap.completedProjectiveTensorCLE (Fintype.card ι₁) (Fintype.card ι₂)
        (CompletedProjectiveTensor.map (schwartzCongrCLE e₁).toContinuousLinearMap
          (schwartzCongrCLE e₂).toContinuousLinearMap
          (CompletedProjectiveTensor.tmul ℂ _ _ f g))) =
    sumTensor f g
  rw [CompletedProjectiveTensor.map_tmul, SchwartzMap.completedProjectiveTensorCLE_tmul]
  ext z
  rw [schwartzCongrCLE_symm_apply, SchwartzMap.tensorMul_apply, sumTensor_apply]
  simp only [ContinuousLinearEquiv.coe_coe, schwartzCongrCLE_apply]
  congr 1
  · congr 1; ext i
    simp [e₁₂, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  · congr 1; ext j
    simp [e₁₂, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

@[simp, grind =]
theorem completedProjectiveTensorSumCLE_coe_tmul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    completedProjectiveTensorSumCLE ι₁ ι₂
        ((⟨f ⊗ₜ[ℂ] g⟩ :
          ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
          CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ)) =
      sumTensor f g :=
  completedProjectiveTensorSumCLE_tmul f g

/-- Joint continuity of `(f, g) ↦ sumTensor f g`. -/
@[fun_prop]
theorem continuous_sumTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    Continuous fun p : 𝓢(EuclideanSpace ℝ ι₁, ℂ) × 𝓢(EuclideanSpace ℝ ι₂, ℂ) ↦
      sumTensor p.1 p.2 := by
  have h : (fun p : 𝓢(EuclideanSpace ℝ ι₁, ℂ) × 𝓢(EuclideanSpace ℝ ι₂, ℂ) ↦ sumTensor p.1 p.2) =
      fun p ↦ completedProjectiveTensorSumCLE ι₁ ι₂
        (CompletedProjectiveTensor.tmul ℂ _ _ p.1 p.2) :=
    funext fun p ↦ (completedProjectiveTensorSumCLE_tmul p.1 p.2).symm
  rw [h]
  exact (completedProjectiveTensorSumCLE ι₁ ι₂).continuous.comp
    CompletedProjectiveTensor.continuous_tmul

/-- Left continuity of `f ↦ sumTensor f g` for fixed `g`. -/
@[fun_prop]
theorem continuous_sumTensor_left {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    Continuous fun f : 𝓢(EuclideanSpace ℝ ι₁, ℂ) ↦ sumTensor f g :=
  continuous_sumTensor.comp (continuous_id.prodMk continuous_const)

/-- Right continuity of `g ↦ sumTensor f g` for fixed `f`. -/
@[fun_prop]
theorem continuous_sumTensor_right {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) :
    Continuous fun g : 𝓢(EuclideanSpace ℝ ι₂, ℂ) ↦ sumTensor f g :=
  continuous_sumTensor.comp (continuous_const.prodMk continuous_id)

/-- The algebraic span of elementary tensors `sumTensor f g` is dense in the Fréchet space
`𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`. -/
theorem dense_span_sumTensor_schwartz {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    Dense (Submodule.span ℂ { F : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)),
        F = sumTensor f g } : Set 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)) := by
  let e := completedProjectiveTensorSumCLE ι₁ ι₂
  have hdense : Dense (e '' Set.range ((↑) :
      ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ) →
      CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ))) :=
    e.surjective.denseRange.dense_image e.continuous UniformSpace.Completion.denseRange_coe
  refine hdense.mono ?_
  rintro _ ⟨_, ⟨⟨u⟩, rfl⟩, rfl⟩
  induction u with
  | tmul f g =>
    have htmul : e ((ProjectiveTensor.mk (f ⊗ₜ[ℂ] g) : ProjectiveTensor ℂ _ _) :
        CompletedProjectiveTensor ℂ _ _) = sumTensor f g :=
      completedProjectiveTensorSumCLE_tmul f g
    rw [htmul]
    exact Submodule.subset_span ⟨f, g, rfl⟩
  | add u₁ u₂ hu₁ hu₂ =>
    change e (((ProjectiveTensor.mk u₁ + ProjectiveTensor.mk u₂ : ProjectiveTensor ℂ _ _) :
      CompletedProjectiveTensor ℂ _ _)) ∈ _
    rw [UniformSpace.Completion.coe_add, map_add]
    exact Submodule.add_mem _ hu₁ hu₂

/-- Two continuous `ℂ`-linear maps out of `𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)` into a Hausdorff
space agree if they agree on all elementary tensors `sumTensor f g`. -/
theorem continuousLinearMap_ext_sumTensor {ι₁ ι₂ G : Type*} [Fintype ι₁] [Fintype ι₂]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T₁ T₂ : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) →L[ℂ] G}
    (h : ∀ f g, T₁ (sumTensor f g) = T₂ (sumTensor f g)) : T₁ = T₂ :=
  ContinuousLinearMap.ext_on dense_span_sumTensor_schwartz fun _ hH ↦ by
    rcases hH with ⟨f, g, rfl⟩
    exact h f g

/-- Two tempered distributions on `EuclideanSpace ℝ (ι₁ ⊕ ι₂)` agree if they agree on all
elementary tensors `sumTensor f g`. -/
theorem temperedDistribution_ext_sumTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {u₁ u₂ : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)}
    (h : ∀ f g, u₁ (sumTensor f g) = u₂ (sumTensor f g)) : u₁ = u₂ := by
  let T₁ : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ u₁, map_continuous u₁⟩
  let T₂ : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) →L[ℂ] ℂ :=
    ⟨PointwiseConvergenceCLM.coeLM ℂ _ ℂ u₂, map_continuous u₂⟩
  have hT : T₁ = T₂ := continuousLinearMap_ext_sumTensor h
  ext F
  exact DFunLike.congr_fun hT F

/-- The algebraic span of elementary Schwartz tensors `(sumTensor f g).toLp 2` is norm-dense in
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))`. -/
theorem dense_span_sumTensor_lp2 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    Dense (Submodule.span ℂ { F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)),
        F = (sumTensor f g).toLp 2 } :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂))))) := by
  let ιLp := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ (ι₁ ⊕ ι₂)))
  have hdenseRange : DenseRange ιLp :=
    SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (ι₁ ⊕ ι₂)) (F := ℂ)
      (μ := volume) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have himage : Dense (ιLp '' (Submodule.span ℂ { H : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)),
        H = sumTensor f g } : Set 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ))) :=
    hdenseRange.dense_image ιLp.continuous dense_span_sumTensor_schwartz
  refine himage.mono ?_
  rintro _ ⟨H, hH, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hH
  rintro _ ⟨f, g, rfl⟩
  exact Submodule.subset_span ⟨f, g, rfl⟩

private theorem dense_range_toTemperedDistributionCLM_fin (d : ℕ) :
    DenseRange (SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume) := by
  intro u
  let approx : Finset (Fin d → ℕ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun s ↦
    ∑ α ∈ s, u (SchwartzMap.hermitePiSchwartz d α) • SchwartzMap.hermitePiSchwartz d α
  have htend : Tendsto (fun s ↦ SchwartzMap.toTemperedDistributionCLM
      (EuclideanSpace ℝ (Fin d)) ℂ volume (approx s)) atTop (𝓝 u) := by
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    have hval : ∀ s : Finset (Fin d → ℕ),
        SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (Fin d)) ℂ volume (approx s) φ =
          u (∑ α ∈ s, SchwartzMap.hermiteCoeffCLM d α φ • SchwartzMap.hermitePiSchwartz d α) := by
      intro s
      rw [map_sum, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume),
        SchwartzMap.hermiteCoeffCLM_apply]
      simp_rw [smul_eq_mul, mul_comm (φ _)]
      rw [mul_comm]
    simp_rw [hval]
    exact ((map_continuous u).tendsto φ).comp (SchwartzMap.hasSum_hermite_expansion φ)
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun s ↦ ⟨approx s, rfl⟩)

/-- **Weak* density of Schwartz functions in tempered distributions**: the canonical embedding
`𝓢(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)` has dense range on any finite-dimensional real inner product space `E`. -/
theorem dense_range_toTemperedDistributionCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    DenseRange (SchwartzMap.toTemperedDistributionCLM E ℂ volume) := by
  let b := stdOrthonormalBasis ℝ E
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := b.repr
  let S : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.toContinuousLinearEquiv)
      (by ext g y; simp) (by ext f x; simp)
  let D : 𝓢'(EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ℂ) ≃L[ℂ] 𝓢'(E, ℂ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (PointwiseConvergenceCLM.precomp ℂ S.toContinuousLinearMap)
      (PointwiseConvergenceCLM.precomp ℂ S.symm.toContinuousLinearMap)
      (by ext u f; exact congrArg u (S.symm_apply_apply f))
      (by ext v g; exact congrArg v (S.apply_symm_apply g))
  have hfactor : ⇑(SchwartzMap.toTemperedDistributionCLM E ℂ volume) =
      ⇑D ∘ ⇑(SchwartzMap.toTemperedDistributionCLM
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℂ volume) ∘ ⇑S := by
    funext f
    ext φ
    change (∫ x : E, φ x • f x) = ∫ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      φ (L.symm y) • f (L.symm y)
    exact (L.symm.measurePreserving.integral_comp L.symm.toHomeomorph.measurableEmbedding
      (fun x : E ↦ φ x • f x)).symm
  rw [DenseRange, hfactor]
  have h1 : DenseRange (⇑(SchwartzMap.toTemperedDistributionCLM
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℂ volume) ∘ ⇑S) :=
    (dense_range_toTemperedDistributionCLM_fin (Module.finrank ℝ E)).comp
      S.surjective.denseRange
      (SchwartzMap.toTemperedDistributionCLM _ ℂ volume).continuous
  exact D.surjective.denseRange.comp h1 D.continuous

/-- The canonical embedding `SchwartzMap.toTemperedDistributionCLM E ℂ volume` is injective on any
finite-dimensional real inner product space `E`. -/
theorem toTemperedDistributionCLM_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Function.Injective (SchwartzMap.toTemperedDistributionCLM E ℂ volume) := by
  intro f₁ f₂ h
  apply SchwartzMap.injective_toLp (p := 2) (by norm_num) (μ := volume)
  refine LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot ?_
  change Lp.toTemperedDistribution (f₁.toLp 2 volume) =
    Lp.toTemperedDistribution (f₂.toLp 2 volume)
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact h

/-- The standard Gaussian Schwartz function `exp(-‖x‖²)` on any real inner product space `E` is
nonzero. -/
theorem gaussian_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)) ≠ 0 := by
  intro h0
  have hval := congrArg (fun φ : 𝓢(E, ℂ) ↦ φ 0) h0
  simp at hval

/-- The algebraic span of elementary Schwartz tensors `(sumTensor f g : 𝓢'(..., ℂ))` is
weak*-dense in `𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`. -/
theorem dense_span_sumTensor_tempered {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    Dense (Submodule.span ℂ { u : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)),
        u = (sumTensor f g : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)) } :
      Set 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)) := by
  let ιS' := SchwartzMap.toTemperedDistributionCLM (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) ℂ volume
  have himage : Dense (ιS' '' (Submodule.span ℂ { H : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)),
        H = sumTensor f g } : Set 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ))) :=
    dense_range_toTemperedDistributionCLM.dense_image ιS'.continuous dense_span_sumTensor_schwartz
  refine himage.mono ?_
  rintro _ ⟨H, hH, rfl⟩
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hH
  rintro _ ⟨f, g, rfl⟩
  exact Submodule.subset_span ⟨f, g, rfl⟩

end CompletedProjectiveTensorAndDensity

/-! ### Sequential-topological equivalence and Tempered Schwartz Kernel Theorems -/

section SchwartzKernel

/-- Continuity into the weak* topology on `𝓢'(F, ℂ)` is equivalent to sequential continuity
because `𝓢(E, ℂ)` is first-countable. -/
theorem continuous_toTemperedDistribution_iff_seqContinuous
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : 𝓢(E, ℂ) → 𝓢'(F, ℂ)) :
    Continuous Ψ ↔ SeqContinuous Ψ :=
  continuous_iff_seqContinuous

/-- Continuity of `Ψ : 𝓢(E, ℂ) → 𝓢'(F, ℂ)` into the weak* topology is equivalent to sequential
continuity of every evaluation `f ↦ Ψ f h`. -/
theorem continuous_toTemperedDistribution_iff_forall_seq_eval
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : 𝓢(E, ℂ) → 𝓢'(F, ℂ)) :
    Continuous Ψ ↔
      ∀ (h : 𝓢(F, ℂ)) (fn : ℕ → 𝓢(E, ℂ)) (f : 𝓢(E, ℂ)),
        Tendsto fn atTop (𝓝 f) → Tendsto (fun n ↦ Ψ (fn n) h) atTop (𝓝 (Ψ f h)) := by
  rw [continuous_toTemperedDistribution_iff_seqContinuous]
  refine ⟨fun hΨ h fn f hfn ↦ (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 (hΨ hfn)) h,
    fun hΨ fn f hfn ↦ PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun h ↦ hΨ h fn f hfn⟩

private noncomputable def liftSepContBilin {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ] ℂ)
    (h₁ : ∀ g, Continuous fun f ↦ B f g) (h₂ : ∀ f, Continuous (B f)) :
    𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) := by
  have : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) := SchwartzMap.isFrechetSpace
  have : BarrelledSpace ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) := IsFrechetSpace.barrelledSpace
  have hjoint : Continuous fun p : 𝓢(EuclideanSpace ℝ ι₁, ℂ) × 𝓢(EuclideanSpace ℝ ι₂, ℂ) ↦
      B p.1 p.2 :=
    LinearMap.continuous_uncurry_of_barrelledSpace B h₁ h₂
  have hbound : ∃ (s₁ s₂ : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ f g,
      ‖B f g‖ ≤ (C : ℝ) * (s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₁) ℂ)) f *
        (s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₂) ℂ)) g :=
    TauCeti.exists_bilinearMap_seminorm_bound
      (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₁) ℂ)
      (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₂) ℂ)
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι₁) ℂ)
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι₂) ℂ)
      (normSeminorm ℂ ℂ) continuous_norm B hjoint
  let f₀ : ProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ ι₁, ℂ) 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ] ℂ :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ _ _).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ)
        (E := 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (F := 𝓢(EuclideanSpace ℝ ι₂, ℂ)))
      (norm_withSeminorms ℂ ℂ) f₀ fun _ ↦ ?_
    obtain ⟨s₁, s₂, C, hC⟩ := hbound
    let p := s₁.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₁) ℂ)
    let q := s₂.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ ι₂) ℂ)
    have hp : Continuous p :=
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι₁) ℂ).continuous_finsetSup_seminorm s₁
    have hq : Continuous q :=
      (schwartz_withSeminorms ℂ (EuclideanSpace ℝ ι₂) ℂ).continuous_finsetSup_seminorm s₂
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, C, ?_⟩
    rw [Finset.sup_singleton]
    refine Seminorm.le_def.2 fun u ↦ ?_
    change ‖TensorProduct.lift B u.toTensorProduct‖ ≤
      (C : ℝ) * (p.projectiveTensor q) u.toTensorProduct
    exact Seminorm.apply_lift_le_mul_projectiveTensor p q (normSeminorm ℂ ℂ) B hC u.toTensorProduct
  exact ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    ((ContinuousLinearMap.mk f₀ hcont₀).fromCompletion.comp
      (completedProjectiveTensorSumCLE ι₁ ι₂).symm.toContinuousLinearMap)

private theorem liftSepContBilin_sumTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ] ℂ)
    (h₁ : ∀ g, Continuous fun f ↦ B f g) (h₂ : ∀ f, Continuous (B f))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    liftSepContBilin B h₁ h₂ (sumTensor f g) = B f g := by
  rw [← completedProjectiveTensorSumCLE_tmul f g]
  change ((ContinuousLinearMap.mk _ _).fromCompletion
      ((completedProjectiveTensorSumCLE ι₁ ι₂).symm
        (completedProjectiveTensorSumCLE ι₁ ι₂
          (CompletedProjectiveTensor.tmul ℂ _ _ f g)))) = B f g
  rw [ContinuousLinearEquiv.symm_apply_apply, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]
  simp

private noncomputable def kernelToOp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (K : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)) :
    𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ) where
  toFun f := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    ⟨(PointwiseConvergenceCLM.coeLM ℂ _ ℂ K).comp (sumTensorBilin f),
      (map_continuous K).comp (continuous_sumTensor_right f)⟩
  map_add' f₁ f₂ := by
    ext h
    change K (sumTensor (f₁ + f₂) h) = K (sumTensor f₁ h) + K (sumTensor f₂ h)
    rw [sumTensor_add_left, map_add]
  map_smul' c f := by
    ext h
    change K (sumTensor (c • f) h) = c • K (sumTensor f h)
    rw [sumTensor_smul_left, map_smul]
  cont := PointwiseConvergenceCLM.continuous_of_continuous_eval fun h ↦
    (map_continuous K).comp (continuous_sumTensor_left h)

private noncomputable def opToKernel {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (T : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ)) :
    𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) :=
  liftSepContBilin
    ((PointwiseConvergenceCLM.coeLM ℂ _ ℂ).comp T.toLinearMap)
    (fun h ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ h).continuous.comp T.continuous)
    (fun f ↦ map_continuous (T f))

private theorem opToKernel_sumTensor {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (T : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (h : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    opToKernel T (sumTensor f h) = T f h :=
  liftSepContBilin_sumTensor _ _ _ f h

/-- **Linear Tempered Schwartz Kernel Theorem**: canonical `ℂ`-linear isomorphism identifying
weak*-continuous linear operators `𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ)`
with tempered distribution kernels `𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)`. -/
noncomputable def schwartzKernelEquiv (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    (𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ)) ≃ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) where
  toFun := opToKernel
  invFun := kernelToOp
  map_add' T₁ T₂ := by
    apply temperedDistribution_ext_sumTensor
    intro f h
    change opToKernel (T₁ + T₂) (sumTensor f h) =
      opToKernel T₁ (sumTensor f h) + opToKernel T₂ (sumTensor f h)
    rw [opToKernel_sumTensor, opToKernel_sumTensor, opToKernel_sumTensor]
    rfl
  map_smul' c T := by
    apply temperedDistribution_ext_sumTensor
    intro f h
    change opToKernel (c • T) (sumTensor f h) = c • opToKernel T (sumTensor f h)
    rw [opToKernel_sumTensor, opToKernel_sumTensor]
    rfl
  left_inv T := by
    ext f h
    change opToKernel T (sumTensor f h) = T f h
    exact opToKernel_sumTensor T f h
  right_inv K := by
    apply temperedDistribution_ext_sumTensor
    intro f h
    exact opToKernel_sumTensor (kernelToOp K) f h

theorem schwartzKernelEquiv_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (K : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (h : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    (schwartzKernelEquiv ι₁ ι₂).symm K f h = K (sumTensor f h) := by
  rfl

@[simp, grind =]
theorem schwartzKernelEquiv_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (T : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₂, ℂ))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (h : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    schwartzKernelEquiv ι₁ ι₂ T (sumTensor f h) = T f h :=
  opToKernel_sumTensor T f h

@[simp, grind =]
theorem schwartzKernelEquiv_symm_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (K : 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ))
    (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (h : 𝓢(EuclideanSpace ℝ ι₂, ℂ)) :
    (schwartzKernelEquiv ι₁ ι₂).symm K f h = K (sumTensor f h) := by
  rfl

/-- **Bilinear Tempered Schwartz Kernel Theorem (linear extension)**: every separately
weak*-continuous `ℂ`-bilinear map `𝓢(E_{ι₁}, ℂ) × 𝓢(E_{ι₂}, ℂ) → 𝓢'(E_{ι₃}, ℂ)` extends uniquely
to a weak*-continuous `ℂ`-linear operator `𝓢(E_{ι₁ ⊕ ι₂}, ℂ) →L[ℂ] 𝓢'(E_{ι₃}, ℂ)`. -/
theorem existsUnique_linearExtension_of_bilinear {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (R : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ ι₃, ℂ))
    (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g) :
    ∃! T : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₃, ℂ),
      ∀ f g, T (sumTensor f g) = R f g := by
  let ℓ : 𝓢(EuclideanSpace ℝ ι₃, ℂ) → 𝓢'(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) := fun H ↦
    liftSepContBilin
      { toFun := fun f ↦
          { toFun := fun g ↦ R f g H
            map_add' := fun g₁ g₂ ↦ by simp
            map_smul' := fun c g ↦ by simp }
        map_add' := fun f₁ f₂ ↦ by ext g; simp
        map_smul' := fun c f ↦ by ext g; simp }
      (fun g ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ H).continuous.comp (hR₁ g))
      (fun f ↦ (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ H).continuous.comp (hR₂ f))
  have hℓ_tmul : ∀ (H : 𝓢(EuclideanSpace ℝ ι₃, ℂ)) (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ))
      (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)), ℓ H (sumTensor f g) = R f g H := fun H f g ↦
    liftSepContBilin_sumTensor _ _ _ f g
  have hℓ_add : ∀ H₁ H₂ : 𝓢(EuclideanSpace ℝ ι₃, ℂ), ℓ (H₁ + H₂) = ℓ H₁ + ℓ H₂ := fun H₁ H₂ ↦
    temperedDistribution_ext_sumTensor fun f g ↦ by
      change ℓ (H₁ + H₂) (sumTensor f g) = ℓ H₁ (sumTensor f g) + ℓ H₂ (sumTensor f g)
      rw [hℓ_tmul, hℓ_tmul, hℓ_tmul, map_add]
  have hℓ_smul : ∀ (c : ℂ) (H : 𝓢(EuclideanSpace ℝ ι₃, ℂ)), ℓ (c • H) = c • ℓ H := fun c H ↦
    temperedDistribution_ext_sumTensor fun f g ↦ by
      change ℓ (c • H) (sumTensor f g) = c • ℓ H (sumTensor f g)
      rw [hℓ_tmul, hℓ_tmul, map_smul]
  have hcont_span : ∀ F ∈ Submodule.span ℂ { G : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
      ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)), G = sumTensor f g },
      Continuous fun H : 𝓢(EuclideanSpace ℝ ι₃, ℂ) ↦ ℓ H F := by
    intro F hF
    refine Submodule.span_induction ?_ (by simpa using continuous_const)
      (fun x y _ _ hx hy ↦ by
        have hadd : (fun H : 𝓢(EuclideanSpace ℝ ι₃, ℂ) ↦ ℓ H (x + y)) =
            fun H ↦ ℓ H x + ℓ H y := funext fun H ↦ map_add (ℓ H) x y
        rw [hadd]
        exact hx.add hy)
      (fun c x _ hx ↦ by
        have hsmul : (fun H : 𝓢(EuclideanSpace ℝ ι₃, ℂ) ↦ ℓ H (c • x)) =
            fun H ↦ c * ℓ H x := funext fun H ↦ by rw [map_smul, smul_eq_mul]
        rw [hsmul]
        exact continuous_const.mul hx) hF
    rintro _ ⟨f, g, rfl⟩
    have hfg : (fun H : 𝓢(EuclideanSpace ℝ ι₃, ℂ) ↦ ℓ H (sumTensor f g)) = fun H ↦ R f g H :=
      funext fun H ↦ hℓ_tmul H f g
    rw [hfg]
    exact map_continuous (R f g)
  have : IsFrechetSpace ℂ 𝓢(EuclideanSpace ℝ ι₃, ℂ) := SchwartzMap.isFrechetSpace
  have : BarrelledSpace ℂ 𝓢(EuclideanSpace ℝ ι₃, ℂ) := IsFrechetSpace.barrelledSpace
  have hcont_eval : ∀ F : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ),
      Continuous fun H : 𝓢(EuclideanSpace ℝ ι₃, ℂ) ↦ ℓ H F := by
    intro F
    have hmem : F ∈ closure (Submodule.span ℂ { G : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) |
        ∃ (f : 𝓢(EuclideanSpace ℝ ι₁, ℂ)) (g : 𝓢(EuclideanSpace ℝ ι₂, ℂ)), G = sumTensor f g } :
        Set 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ)) :=
      dense_span_sumTensor_schwartz F
    obtain ⟨Fn, hFn_mem, hFn_lim⟩ := mem_closure_iff_seq_limit.1 hmem
    let u : ℕ → 𝓢(EuclideanSpace ℝ ι₃, ℂ) →L[ℂ] ℂ := fun n ↦
      { toFun := fun H ↦ ℓ H (Fn n)
        map_add' := fun H₁ H₂ ↦ by rw [hℓ_add]; rfl
        map_smul' := fun c H ↦ by rw [hℓ_smul]; rfl
        cont := hcont_span (Fn n) (hFn_mem n) }
    have hlim : Tendsto (fun n H ↦ u n H) atTop (𝓝 fun H ↦ ℓ H F) :=
      tendsto_pi_nhds.2 fun H ↦ ((map_continuous (ℓ H)).tendsto F).comp hFn_lim
    exact (continuousLinearMapOfTendsto u hlim).continuous
  let T : 𝓢(EuclideanSpace ℝ (ι₁ ⊕ ι₂), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ ι₃, ℂ) :=
    { toFun := fun F ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
        { toFun := fun H ↦ ℓ H F
          map_add' := fun H₁ H₂ ↦ by rw [hℓ_add]; rfl
          map_smul' := fun c H ↦ by rw [hℓ_smul]; rfl
          cont := hcont_eval F }
      map_add' := fun F₁ F₂ ↦ by
        ext H
        change ℓ H (F₁ + F₂) = ℓ H F₁ + ℓ H F₂
        exact map_add (ℓ H) F₁ F₂
      map_smul' := fun c F ↦ by
        ext H
        change ℓ H (c • F) = c • ℓ H F
        exact map_smul (ℓ H) c F
      cont := PointwiseConvergenceCLM.continuous_of_continuous_eval fun H ↦ map_continuous (ℓ H) }
  refine ⟨T, fun f g ↦ by ext H; exact hℓ_tmul H f g, fun T' hT' ↦ ?_⟩
  exact continuousLinearMap_ext_sumTensor fun f g ↦
    (hT' f g).trans (by ext H; exact (hℓ_tmul H f g).symm)

/-- **Bilinear Tempered Schwartz Kernel Theorem**: every separately weak*-continuous `ℂ`-bilinear
map `R : 𝓢(E_{ι₁}, ℂ) × 𝓢(E_{ι₂}, ℂ) → 𝓢'(E_{ι₃}, ℂ)` is represented by a unique tempered
distribution kernel `K ∈ 𝓢'(E_{(ι₁ ⊕ ι₂) ⊕ ι₃}, ℂ)` satisfying
`R f g H = K (sumTensor (sumTensor f g) H)`. -/
theorem existsUnique_kernel_of_bilinear {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (R : 𝓢(EuclideanSpace ℝ ι₁, ℂ) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ ι₂, ℂ) →ₗ[ℂ]
      𝓢'(EuclideanSpace ℝ ι₃, ℂ))
    (hR₁ : ∀ g, Continuous fun f ↦ R f g) (hR₂ : ∀ f, Continuous fun g ↦ R f g) :
    ∃! K : 𝓢'(EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃), ℂ),
      ∀ f g H, R f g H = K (sumTensor (sumTensor f g) H) := by
  obtain ⟨T, hT, hTuniq⟩ := existsUnique_linearExtension_of_bilinear R hR₁ hR₂
  refine ⟨schwartzKernelEquiv (ι₁ ⊕ ι₂) ι₃ T,
    fun f g H ↦ by rw [schwartzKernelEquiv_apply, hT f g], fun K' hK' ↦ ?_⟩
  have hT' : (schwartzKernelEquiv (ι₁ ⊕ ι₂) ι₃).symm K' = T :=
    hTuniq _ fun f g ↦ by ext H; exact (hK' f g H).symm
  rw [← hT', LinearEquiv.apply_symm_apply]

end SchwartzKernel

/-! ### Translation-invariant and modulation-invariant tempered distributions -/

section ModulateTemperate

private theorem hasTemperateGrowth_modulate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ω : E) :
    (fun t : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))).HasTemperateGrowth := by
  have hlin : (fun t : E ↦ 2 * Real.pi * ⟪ω, t⟫_ℝ).HasTemperateGrowth :=
    (((2 * Real.pi : ℝ) • innerSL ℝ ω : E →L[ℝ] ℝ)).hasTemperateGrowth
  convert Complex.hasTemperateGrowth_exp_mul_I.comp hlin using 1
  ext t
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf

end ModulateTemperate

section InvariantDistributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toDistribution_smul_volume (c : ℂ) :
    TemperedDistribution.toDistribution (⊤ : Opens E)
        (c • (volume : Measure E).toTemperedDistribution) =
      Distribution.ofFun (⊤ : Opens E) (fun _ ↦ c) (volume : Measure E) ⊤ := by
  ext φ
  rw [TemperedDistribution.toDistribution_apply, smul_apply,
    Measure.toTemperedDistribution_apply (μ := volume),
    Distribution.ofFun_apply (locallyIntegrableOn_const c)]
  simp only [TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
  rw [integral_mul_const, mul_comm]

private theorem fourier_compSubConstCLM_neg (ω : E) (φ : 𝓢(E, ℂ)) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ (-ω) φ) =
      SchwartzMap.smulLeftCLM ℂ
        (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) (𝓕 φ) := by
  ext t
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate ω), smul_eq_mul,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul]
  rw [← integral_add_right_eq_self (fun v : E ↦
      Complex.exp (((-2 * Real.pi * ⟪v, t⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ (v + ω)) (-ω)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [add_assoc, neg_add_cancel, add_zero, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, inner_neg_left]
  push_cast
  ring

/-- **Translation-invariant tempered distributions**: every translation-invariant tempered
distribution on a finite-dimensional real inner product space `E` is a unique scalar multiple of
Lebesgue measure. -/
theorem existsUnique_eq_smul_volume_of_translate_invariant (u : 𝓢'(E, ℂ))
    (hu : ∀ (x : E) (φ : 𝓢(E, ℂ)), u (SchwartzMap.compSubConstCLM ℂ (-x) φ) = u φ) :
    ∃! c : ℂ, u = c • (volume : Measure E).toTemperedDistribution := by
  let T : 𝓓'((⊤ : Opens E), ℂ) := TemperedDistribution.toDistribution (⊤ : Opens E) u
  have hderiv : ∀ v : E, ∂_{v} T = 0 := by
    intro v
    ext ρ
    have hconst : T.translatePairing ρ = fun _ ↦ T ρ := by
      funext x
      let ρx : 𝓓((⊤ : Opens E), ℝ) :=
        TauCeti.translateTestFunction (V := (⊤ : Opens E)) (Omega := (⊤ : Opens E))
          (h := x) (mapsTo_univ _ _) ρ
      rw [Distribution.translatePairing_eq T (φ := ρx) (TauCeti.translateTestFunction_apply _ ρ)]
      have hsch : TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM ρx) =
          SchwartzMap.compSubConstCLM ℂ (-(-x))
            (TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM ρ)) := by
        ext y
        simp [ρx, TestFunction.toSchwartzMapCLM_apply]
      dsimp only [T]
      rw [TemperedDistribution.toDistribution_apply, TemperedDistribution.toDistribution_apply,
        hsch, hu (-x)]
    have hfd := Distribution.fderiv_translatePairing_apply T ρ (x := (0 : E)) (mapsTo_univ _ _) v
    rw [hconst, (hasFDerivAt_const (T ρ) (0 : E)).fderiv, zero_apply] at hfd
    rw [← Distribution.translatePairing_eq (∂_{v} T) (ρ := ρ) (φ := ρ) (x := (0 : E))
      (fun y ↦ by simp), ← hfd]
    rfl
  obtain ⟨c, hc, huniq⟩ :=
    Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero T (volume : Measure E)
      isConnected_univ hderiv
  refine ⟨c, ?_, fun c' hc' ↦ huniq c' ?_⟩
  · apply TemperedDistribution.toDistribution_injective
    exact hc.trans (toDistribution_smul_volume c).symm
  · dsimp only at hc' ⊢
    rw [← toDistribution_smul_volume c', ← hc']

/-- Characterization of translation-invariant tempered distributions on a finite-dimensional real
inner product space `E`. -/
theorem translate_invariant_iff_exists_smul_volume (u : 𝓢'(E, ℂ)) :
    (∀ (x : E) (φ : 𝓢(E, ℂ)), u (SchwartzMap.compSubConstCLM ℂ (-x) φ) = u φ) ↔
      ∃ c : ℂ, u = c • (volume : Measure E).toTemperedDistribution := by
  refine ⟨fun hu ↦ let ⟨c, hc, _⟩ := existsUnique_eq_smul_volume_of_translate_invariant u hu
    ⟨c, hc⟩, ?_⟩
  rintro ⟨c, rfl⟩ x φ
  simp only [smul_apply, Measure.toTemperedDistribution_apply,
    SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, integral_add_right_eq_self]

/-- **Modulation-invariant tempered distributions**: every modulation-invariant tempered
distribution on a finite-dimensional real inner product space `E` is a unique scalar multiple of
the Dirac delta at `0`. -/
theorem existsUnique_eq_smul_delta_of_modulate_invariant (u : 𝓢'(E, ℂ))
    (hu : ∀ (ω : E) (φ : 𝓢(E, ℂ)),
      u (SchwartzMap.smulLeftCLM ℂ
        (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) φ) = u φ) :
    ∃! c : ℂ, u = c • TemperedDistribution.delta (0 : E) := by
  have htrans : ∀ (ω : E) (φ : 𝓢(E, ℂ)),
      (𝓕 u) (SchwartzMap.compSubConstCLM ℂ (-ω) φ) = (𝓕 u) φ := fun ω φ ↦ by
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      fourier_compSubConstCLM_neg, hu ω (𝓕 φ)]
  obtain ⟨c, hc, huniq⟩ := existsUnique_eq_smul_volume_of_translate_invariant (𝓕 u) htrans
  refine ⟨c, ?_, fun c' hc' ↦ huniq c' ?_⟩
  · have hF : 𝓕 u = 𝓕 (c • TemperedDistribution.delta (0 : E)) := by
      rw [hc, FourierTransform.fourier_smul, TemperedDistribution.fourier_delta_zero]
    have hinv := congrArg (𝓕⁻ : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) hF
    simpa only [FourierTransform.fourierInv_fourier_eq] using hinv
  · rw [hc', FourierTransform.fourier_smul, TemperedDistribution.fourier_delta_zero]

/-- Characterization of modulation-invariant tempered distributions on a finite-dimensional real
inner product space `E`. -/
theorem modulate_invariant_iff_exists_smul_delta (u : 𝓢'(E, ℂ)) :
    (∀ (ω : E) (φ : 𝓢(E, ℂ)),
      u (SchwartzMap.smulLeftCLM ℂ
        (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) φ) = u φ) ↔
      ∃ c : ℂ, u = c • TemperedDistribution.delta (0 : E) := by
  refine ⟨fun hu ↦ let ⟨c, hc, _⟩ := existsUnique_eq_smul_delta_of_modulate_invariant u hu
    ⟨c, hc⟩, ?_⟩
  rintro ⟨c, rfl⟩ ω φ
  simp only [smul_apply, TemperedDistribution.delta_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate ω),
    inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

end InvariantDistributions

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: the tensor product of zeroth Hermite Schwartz functions on
`EuclideanSpace ℝ (Fin 1)` is nonzero. -/
theorem sumTensor_hermite_ne_zero :
    sumTensor (SchwartzMap.hermitePiSchwartz 1 0) (SchwartzMap.hermitePiSchwartz 1 0) ≠ 0 := by
  rw [ne_eq, sumTensor_eq_zero_iff]
  rintro (h | h) <;> exact SchwartzMap.hermitePiSchwartz_zero_ne_zero 1 h

/-- Separation witness on `EuclideanSpace ℝ (Fin 1)`: `TemperedDistribution.delta 0` is
modulation-invariant and not translation-invariant. -/
theorem delta_zero_modulate_invariant_and_not_translate_invariant :
    (∀ (ω : EuclideanSpace ℝ (Fin 1)) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))
        (SchwartzMap.smulLeftCLM ℂ
          (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) φ) =
        TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1)) φ) ∧
    ¬ (∀ (x : EuclideanSpace ℝ (Fin 1)) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))
        (SchwartzMap.compSubConstCLM ℂ (-x) φ) =
        TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1)) φ) := by
  refine ⟨(modulate_invariant_iff_exists_smul_delta _).2 ⟨1, by simp⟩, fun h ↦ ?_⟩
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have heq := congrArg norm (h e g)
  have henorm : ‖e‖ = 1 := by simp [e]
  simp [g, henorm, Complex.norm_exp] at heq

/-- Separation witness on `EuclideanSpace ℝ (Fin 1)`: Lebesgue measure
`(volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution` is translation-invariant and
not modulation-invariant. -/
theorem volume_translate_invariant_and_not_modulate_invariant :
    (∀ (x : EuclideanSpace ℝ (Fin 1)) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution
        (SchwartzMap.compSubConstCLM ℂ (-x) φ) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution φ) ∧
    ¬ (∀ (ω : EuclideanSpace ℝ (Fin 1)) (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)),
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution
        (SchwartzMap.smulLeftCLM ℂ
          (fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ))) φ) =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution φ) := by
  have htr := (translate_invariant_iff_exists_smul_volume
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).toTemperedDistribution).2 ⟨1, by simp⟩
  refine ⟨htr, fun hmod ↦ ?_⟩
  obtain ⟨c, hc⟩ := (modulate_invariant_iff_exists_smul_delta _).1 hmod
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    have hδ : TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      have hF : 𝓕 (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
        rw [TemperedDistribution.fourier_delta_zero, hc]
      simpa only [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] using
        congrArg (𝓕⁻ : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) hF
    let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian (b := (1 : ℂ)) (by norm_num)
    have h0 := DFunLike.congr_fun hδ g
    simp [g] at h0
  · refine delta_zero_modulate_invariant_and_not_translate_invariant.2 fun x φ ↦ ?_
    have hx := htr x φ
    rw [hc] at hx
    exact mul_left_cancel₀ hc0 hx

end Witnesses

end Metaplectic
