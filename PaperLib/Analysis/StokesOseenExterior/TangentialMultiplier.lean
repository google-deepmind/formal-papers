/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.HalfSpaceOps

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Product $L^p$ Tensor Products and Slicewise Fourier Multiplier Extensions

This module develops $L^p$ tensor products on Euclidean product spaces `WithLp 2 (E × F)` for
arbitrary finite-dimensional real inner product spaces `E` and `F`, proves the $L^2$ Fourier
factorization `fourier_tensorLp2`, lifts an arbitrary $L^\infty(F; \mathbb{C})$ Fourier multiplier
`m` to `tangentialMultL2 E m` on `WithLp 2 (E × F)`, and extends an $L^p(F; \mathbb{C})$-bounded
multiplier on `WithLp 2 (ℝ × F)` ($1 \le p < \infty$) to a bounded operator
`tangentialMultLp` via slicewise Riemann-step approximation and simultaneous $L^2 \cap L^p$
density of compactly supported continuous functions. It concludes with the specialization to
tangential two-dimensional Hessian multipliers on `Half3`.

## Main definitions

* `PaperLib.Analysis.tensorLp`, `PaperLib.Analysis.tensorLp2`: $L^p$ ($0 < p < \infty$) and $L^2$
  product tensors on `WithLp 2 (E × F)`.
* `PaperLib.Analysis.liftSndSymbol`, `PaperLib.Analysis.liftSndSymbolLp`: lifting a symbol
  `m : F → ℂ` (or `Lp ℂ ∞ (volume : Measure F)`) to `WithLp 2 (E × F)`.
* `PaperLib.Analysis.tangentialMultL2`, `PaperLib.Analysis.tangentialMultLp`: the lifted $L^2$
  Fourier multiplier on `WithLp 2 (E × F)` and its $L^p$ extension on `WithLp 2 (ℝ × F)`.
* `PaperLib.Analysis.hessianSymbol2D`, `PaperLib.Analysis.hessianSymbol2DLp`,
  `PaperLib.Analysis.hessianMult2DL2`, `PaperLib.Analysis.hessianMult2DLp`: specialization to
  tangential 2D Hessian multipliers on `Half3`.

## Main results

* `PaperLib.Analysis.memLp_tensorProd`, `PaperLib.Analysis.norm_tensorLp`,
  `PaperLib.Analysis.fourier_tensorLp2`: exact $L^p$ norm factorization and $L^2$ Fourier
  factorization of tensor products on `WithLp 2 (E × F)`.
* `PaperLib.Analysis.tangentialMultL2_tensorLp2`: tensor-product action of lifted $L^2$
  multipliers.
* `PaperLib.Analysis.eLpNorm_tangentialMultL2_le_of_continuous`,
  `PaperLib.Analysis.eLpNorm_tangentialMultL2_le`: slicewise $L^p$ bounds ($1 \le p < \infty$)
  for lifted multipliers on `WithLp 2 (ℝ × F)`.
* `PaperLib.Analysis.exists_eLpNorm_hessianMult2DL2_le`: $L^p$ boundedness ($1 < p < \infty$) for
  tangential 2D Hessian multipliers on `Half3`.

## References

* L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics 250, Springer, 2014.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972.
* H. Amann, *Operator-Valued Fourier Multipliers, Vector-Valued Besov Spaces, and Applications*,
  Math. Nachr. 186 (1997), 5–56.
-/

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

namespace PaperLib.Analysis

open TauCeti.PDE
  (Euclid2 Half3 extendL2ToLp extendL2ToLp_coeFn_of_memLp_two extendL2ToLp_consistent
    hessianMultL2 hessianMultL2_eq exists_eLpNorm_hessianMultL2_le memLp_truncBall
    tendsto_eLpNorm_truncBall truncBall truncBall_apply)

/-! ### Section 1: Product $L^p$ Tensor Products and $L^2$ Fourier Factorization -/

section TensorProductLp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma volume_preserving_prodL2 :
    MeasurePreserving (@WithLp.ofLp 2 (E × F)) volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp E F

omit [FiniteDimensional ℝ E] in
private lemma measurableEmbedding_prodL2 :
    MeasurableEmbedding (@WithLp.ofLp 2 (E × F)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toHomeomorph.measurableEmbedding

private lemma qmp_fst_prodL2 :
    QuasiMeasurePreserving (fun y : WithLp 2 (E × F) ↦ y.fst) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp volume_preserving_prodL2.quasiMeasurePreserving

private lemma qmp_snd_prodL2 :
    QuasiMeasurePreserving (fun y : WithLp 2 (E × F) ↦ y.snd) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp volume_preserving_prodL2.quasiMeasurePreserving

/-- $L^p$ membership and exact $L^p$ quasinorm factorization for the tensor product
$(x, y) \mapsto f_1(x) f_2(y)$ on `WithLp 2 (E × F)` ($0 < p < \infty$). -/
public theorem memLp_tensorProd {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    {f₁ : E → ℂ} {f₂ : F → ℂ}
    (hf₁ : MemLp f₁ p volume) (hf₂ : MemLp f₂ p volume) :
    MemLp (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) p volume ∧
      eLpNorm (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) p volume =
        eLpNorm f₁ p volume * eLpNorm f₂ p volume := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hmeas_prod : AEStronglyMeasurable (fun z : E × F ↦ f₁ z.1 * f₂ z.2)
      (volume.prod volume) :=
    (hf₁.aestronglyMeasurable.comp_fst).mul (hf₂.aestronglyMeasurable.comp_snd)
  have hmp := volume_preserving_prodL2 (E := E) (F := F)
  have hmeas : AEStronglyMeasurable (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) volume :=
    hmeas_prod.comp_measurePreserving hmp
  have hlint : ∫⁻ y : WithLp 2 (E × F), ‖f₁ y.fst * f₂ y.snd‖ₑ ^ p.toReal =
      (∫⁻ x : E, ‖f₁ x‖ₑ ^ p.toReal) * (∫⁻ y' : F, ‖f₂ y'‖ₑ ^ p.toReal) := by
    have hcomp := hmp.lintegral_comp_emb (measurableEmbedding_prodL2 (E := E) (F := F))
      (fun z : E × F ↦ ‖f₁ z.1 * f₂ z.2‖ₑ ^ p.toReal)
    change ∫⁻ y : WithLp 2 (E × F),
      (fun z : E × F ↦ ‖f₁ z.1 * f₂ z.2‖ₑ ^ p.toReal) (WithLp.ofLp y) = _
    rw [hcomp]
    have hprod : (fun z : E × F ↦ ‖f₁ z.1 * f₂ z.2‖ₑ ^ p.toReal) =
        fun z ↦ (‖f₁ z.1‖ₑ ^ p.toReal) * (‖f₂ z.2‖ₑ ^ p.toReal) := by
      ext z; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    rw [hprod]
    exact lintegral_prod_mul (hf₁.aestronglyMeasurable.eNorm.pow_const _)
      (hf₂.aestronglyMeasurable.eNorm.pow_const _)
  have heLp : eLpNorm (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) p volume =
      eLpNorm f₁ p volume * eLpNorm f₂ p volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf₁.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf₂.aestronglyMeasurable,
      hlint, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr_pos.le)]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).2 <| by
    rw [heLp]
    exact ENNReal.mul_lt_top hf₁.eLpNorm_lt_top hf₂.eLpNorm_lt_top, heLp⟩

/-- Tensor product $f_1 \otimes f_2 \in L^p(\mathrm{WithLp}\,2\,(E \times F); \mathbb{C})$ of
$f_1 \in L^p(E; \mathbb{C})$ and $f_2 \in L^p(F; \mathbb{C})$ ($0 < p < \infty$). -/
public def tensorLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (f₁ : Lp ℂ p (volume : Measure E)) (f₂ : Lp ℂ p (volume : Measure F)) :
    Lp ℂ p (volume : Measure (WithLp 2 (E × F))) :=
  (memLp_tensorProd hp0 hpt (Lp.memLp f₁) (Lp.memLp f₂)).1.toLp
    (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd)

/-- Definitional unfolding of `tensorLp`. -/
public theorem tensorLp_def {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (f₁ : Lp ℂ p (volume : Measure E)) (f₂ : Lp ℂ p (volume : Measure F)) :
    tensorLp hp0 hpt f₁ f₂ =
      (memLp_tensorProd hp0 hpt (Lp.memLp f₁) (Lp.memLp f₂)).1.toLp
        (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) := by rfl

/-- Almost-everywhere evaluation formula for `tensorLp`. -/
public theorem coeFn_tensorLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (f₁ : Lp ℂ p (volume : Measure E)) (f₂ : Lp ℂ p (volume : Measure F)) :
    (tensorLp hp0 hpt f₁ f₂ : WithLp 2 (E × F) → ℂ) =ᵐ[volume]
      fun y ↦ f₁ y.fst * f₂ y.snd :=
  (memLp_tensorProd hp0 hpt (Lp.memLp f₁) (Lp.memLp f₂)).1.coeFn_toLp

/-- Exact `eLpNorm` product identity for `tensorLp`. -/
public theorem eLpNorm_tensorLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (f₁ : Lp ℂ p (volume : Measure E)) (f₂ : Lp ℂ p (volume : Measure F)) :
    eLpNorm (tensorLp hp0 hpt f₁ f₂) p volume = eLpNorm f₁ p volume * eLpNorm f₂ p volume := by
  rw [eLpNorm_congr_ae (coeFn_tensorLp hp0 hpt f₁ f₂)]
  exact (memLp_tensorProd hp0 hpt (Lp.memLp f₁) (Lp.memLp f₂)).2

/-- Multiplicativity of the $L^p$ norm on `tensorLp` ($1 \le p < \infty$). -/
public theorem norm_tensorLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (f₁ : Lp ℂ p (volume : Measure E)) (f₂ : Lp ℂ p (volume : Measure F)) :
    ‖tensorLp (zero_lt_one.trans_le Fact.out).ne' hpt f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_tensorLp, ENNReal.toReal_mul]

/-- $L^2$ tensor product $f_1 \otimes_2 f_2 \in L^2(\mathrm{WithLp}\,2\,(E \times F); \mathbb{C})$
of $f_1 \in L^2(E; \mathbb{C})$ and $f_2 \in L^2(F; \mathbb{C})$. -/
public def tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure E)) (f₂ : Lp ℂ 2 (volume : Measure F)) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (E × F))) :=
  tensorLp (by norm_num) ENNReal.ofNat_ne_top f₁ f₂

/-- Definitional characterization of `tensorLp2` via `tensorLp`. -/
public theorem tensorLp2_def (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2 f₁ f₂ = tensorLp (by norm_num) ENNReal.ofNat_ne_top f₁ f₂ := by rfl

/-- Almost-everywhere evaluation formula for `tensorLp2`. -/
public theorem coeFn_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    (tensorLp2 f₁ f₂ : WithLp 2 (E × F) → ℂ) =ᵐ[volume] fun y ↦ f₁ y.fst * f₂ y.snd :=
  coeFn_tensorLp (by norm_num) ENNReal.ofNat_ne_top f₁ f₂

/-- Multiplicativity of the $L^2$ norm on `tensorLp2`. -/
public theorem norm_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    ‖tensorLp2 f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ :=
  norm_tensorLp ENNReal.ofNat_ne_top f₁ f₂

private theorem tensorLp2_add_right (f₁ : Lp ℂ 2 (volume : Measure E))
    (g₁ g₂ : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2 f₁ (g₁ + g₂) = tensorLp2 f₁ g₁ + tensorLp2 f₁ g₂ := by
  apply Lp.ext
  have hqmp := qmp_snd_prodL2 (E := E) (F := F)
  filter_upwards [coeFn_tensorLp2 f₁ (g₁ + g₂),
    Lp.coeFn_add (tensorLp2 f₁ g₁) (tensorLp2 f₁ g₂),
    coeFn_tensorLp2 f₁ g₁, coeFn_tensorLp2 f₁ g₂, hqmp.ae_eq_comp (Lp.coeFn_add g₁ g₂)]
    with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp only [Function.comp_apply, Pi.add_apply] at h5
  rw [h5, mul_add]

private theorem tensorLp2_smul_right (f₁ : Lp ℂ 2 (volume : Measure E)) (c : ℂ)
    (g : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2 f₁ (c • g) = c • tensorLp2 f₁ g := by
  apply Lp.ext
  have hqmp := qmp_snd_prodL2 (E := E) (F := F)
  filter_upwards [coeFn_tensorLp2 f₁ (c • g), Lp.coeFn_smul c (tensorLp2 f₁ g),
    coeFn_tensorLp2 f₁ g, hqmp.ae_eq_comp (Lp.coeFn_smul c g)] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
  rw [h4]; ring

private theorem tensorLp2_add_left (f₁ f₂ : Lp ℂ 2 (volume : Measure E))
    (g : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2 (f₁ + f₂) g = tensorLp2 f₁ g + tensorLp2 f₂ g := by
  apply Lp.ext
  have hqmp := qmp_fst_prodL2 (E := E) (F := F)
  filter_upwards [coeFn_tensorLp2 (f₁ + f₂) g,
    Lp.coeFn_add (tensorLp2 f₁ g) (tensorLp2 f₂ g),
    coeFn_tensorLp2 f₁ g, coeFn_tensorLp2 f₂ g, hqmp.ae_eq_comp (Lp.coeFn_add f₁ f₂)]
    with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp only [Function.comp_apply, Pi.add_apply] at h5
  rw [h5, add_mul]

private theorem tensorLp2_smul_left (c : ℂ) (f₁ : Lp ℂ 2 (volume : Measure E))
    (g : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2 (c • f₁) g = c • tensorLp2 f₁ g := by
  apply Lp.ext
  have hqmp := qmp_fst_prodL2 (E := E) (F := F)
  filter_upwards [coeFn_tensorLp2 (c • f₁) g, Lp.coeFn_smul c (tensorLp2 f₁ g),
    coeFn_tensorLp2 f₁ g, hqmp.ae_eq_comp (Lp.coeFn_smul c f₁)] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢
  rw [h4]; ring

private def tensorLp2RightCLM (f₁ : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure F) →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (E × F))) :=
  LinearMap.mkContinuous
    { toFun := tensorLp2 f₁
      map_add' := tensorLp2_add_right f₁
      map_smul' := tensorLp2_smul_right f₁ }
    ‖f₁‖
    (fun g ↦ by change ‖tensorLp2 f₁ g‖ ≤ ‖f₁‖ * ‖g‖; rw [norm_tensorLp2])

private def tensorLp2LeftCLM (f₂ : Lp ℂ 2 (volume : Measure F)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (WithLp 2 (E × F))) :=
  LinearMap.mkContinuous
    { toFun := fun f₁ ↦ tensorLp2 f₁ f₂
      map_add' := fun f₁ g₁ ↦ tensorLp2_add_left f₁ g₁ f₂
      map_smul' := fun c f₁ ↦ tensorLp2_smul_left c f₁ f₂ }
    ‖f₂‖
    (fun f₁ ↦ by
      change ‖tensorLp2 f₁ f₂‖ ≤ ‖f₂‖ * ‖f₁‖
      rw [norm_tensorLp2, mul_comm])

private lemma tensorLp2RightCLM_apply (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2RightCLM f₁ f₂ = tensorLp2 f₁ f₂ := rfl

private lemma tensorLp2LeftCLM_apply (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    tensorLp2LeftCLM f₂ f₁ = tensorLp2 f₁ f₂ := rfl

private theorem fourier_tensor_integrable {f₁ : E → ℂ} {f₂ : F → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (ξ : WithLp 2 (E × F)) :
    𝓕 (fun y : WithLp 2 (E × F) ↦ f₁ y.fst * f₂ y.snd) ξ = 𝓕 f₁ ξ.fst * 𝓕 f₂ ξ.snd := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hrewrite : ∀ y : WithLp 2 (E × F),
      Real.fourierChar (-(⟪y, ξ⟫_ℝ : ℝ)) • (f₁ y.fst * f₂ y.snd) =
        (Real.fourierChar (-(⟪(WithLp.ofLp y).1, ξ.fst⟫_ℝ : ℝ)) •
            f₁ (WithLp.ofLp y).1) *
          (Real.fourierChar (-(⟪(WithLp.ofLp y).2, ξ.snd⟫_ℝ : ℝ)) •
            f₂ (WithLp.ofLp y).2) := by
    intro y
    rw [WithLp.prod_inner_apply, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
      Circle.smul_def, Circle.smul_def, Circle.coe_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change (Real.fourierChar (-(⟪(WithLp.ofLp y).1, ξ.fst⟫_ℝ : ℝ)) : ℂ) *
        (Real.fourierChar (-(⟪(WithLp.ofLp y).2, ξ.snd⟫_ℝ : ℝ)) : ℂ) *
        (f₁ (WithLp.ofLp y).1 * f₂ (WithLp.ofLp y).2) = _
    ring
  simp_rw [hrewrite]
  rw [(volume_preserving_prodL2 (E := E) (F := F)).integral_comp
    (measurableEmbedding_prodL2 (E := E) (F := F))
    (fun z : E × F ↦
      (Real.fourierChar (-(⟪z.1, ξ.fst⟫_ℝ : ℝ)) • f₁ z.1) *
        (Real.fourierChar (-(⟪z.2, ξ.snd⟫_ℝ : ℝ)) • f₂ z.2))]
  have h1 : Integrable
      (fun x : E ↦ Real.fourierChar (-(⟪x, ξ.fst⟫_ℝ : ℝ)) • f₁ x) volume := by
    refine hf₁.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ by
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
    have hc : Continuous
        (fun x : E ↦ (Real.fourierChar (-(⟪x, ξ.fst⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
    exact hc.aestronglyMeasurable.mul hf₁.aestronglyMeasurable
  have h2 : Integrable
      (fun y' : F ↦
        Real.fourierChar (-(⟪y', ξ.snd⟫_ℝ : ℝ)) • f₂ y') volume := by
    refine hf₂.norm.mono' ?_ (Filter.Eventually.of_forall fun y' ↦ by
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
    have hc : Continuous
        (fun y' : F ↦ (Real.fourierChar (-(⟪y', ξ.snd⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
    exact hc.aestronglyMeasurable.mul hf₂.aestronglyMeasurable
  rw [integral_prod _ (h1.mul_prod h2)]
  simp_rw [integral_const_mul, integral_mul_const]

/-- **Fourier factorization of tensor products** on `WithLp 2 (E × F)`:
$\mathcal{F}(f_1 \otimes f_2) = (\mathcal{F} f_1) \otimes (\mathcal{F} f_2)$ in
$L^2(\mathrm{WithLp}\,2\,(E \times F))$. -/
public theorem fourier_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure E))
    (f₂ : Lp ℂ 2 (volume : Measure F)) :
    𝓕 (tensorLp2 f₁ f₂) = tensorLp2 (𝓕 f₁) (𝓕 f₂) := by
  have hschwartz : ∀ (φ₁ : 𝓢(E, ℂ)) (φ₂ : 𝓢(F, ℂ)),
      𝓕 (tensorLp2 (φ₁.toLp 2) (φ₂.toLp 2)) =
        tensorLp2 (𝓕 (φ₁.toLp 2)) (𝓕 (φ₂.toLp 2)) := by
    intro φ₁ φ₂
    have hmp := volume_preserving_prodL2 (E := E) (F := F)
    have hqmp1 := qmp_fst_prodL2 (E := E) (F := F)
    have hqmp2 := qmp_snd_prodL2 (E := E) (F := F)
    have hprod_int : Integrable (fun y : WithLp 2 (E × F) ↦ φ₁ y.fst * φ₂ y.snd) volume := by
      have h1 : Integrable (fun z : E × F ↦ φ₁ z.1 * φ₂ z.2) (volume.prod volume) :=
        φ₁.integrable.mul_prod φ₂.integrable
      exact (hmp.integrable_comp_emb (measurableEmbedding_prodL2 (E := E) (F := F))).2 h1
    have hprod_l2 : MemLp (fun y : WithLp 2 (E × F) ↦ φ₁ y.fst * φ₂ y.snd) 2 volume :=
      (memLp_tensorProd (by norm_num) ENNReal.ofNat_ne_top
        (φ₁.memLp 2 (by norm_num)) (φ₂.memLp 2 (by norm_num))).1
    have htensor_eq : tensorLp2 (φ₁.toLp 2) (φ₂.toLp 2) =
        hprod_l2.toLp (fun y : WithLp 2 (E × F) ↦ φ₁ y.fst * φ₂ y.snd) := by
      apply Lp.ext
      filter_upwards [coeFn_tensorLp2 (φ₁.toLp 2) (φ₂.toLp 2), hprod_l2.coeFn_toLp,
        hqmp1.ae_eq_comp (φ₁.coeFn_toLp (p := 2) (by norm_num)),
        hqmp2.ae_eq_comp (φ₂.coeFn_toLp (p := 2) (by norm_num))]
        with y h1 h2 h3 h4
      rw [h1, h2]
      simp only [Function.comp_apply] at h3 h4
      rw [h3, h4]
    rw [htensor_eq]
    apply Lp.ext
    have hF1_eq : ⇑(𝓕 (φ₁.toLp 2) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        𝓕 (φ₁ : E → ℂ) := by
      rw [φ₁.toLp_of_ne_zero (by norm_num)]
      exact φ₁.integrable.coeFn_fourier_toLp (φ₁.memLp 2 (by norm_num))
    have hF2_eq : ⇑(𝓕 (φ₂.toLp 2) : Lp ℂ 2 (volume : Measure F)) =ᵐ[volume]
        𝓕 (φ₂ : F → ℂ) := by
      rw [φ₂.toLp_of_ne_zero (by norm_num)]
      exact φ₂.integrable.coeFn_fourier_toLp (φ₂.memLp 2 (by norm_num))
    filter_upwards [hprod_int.coeFn_fourier_toLp hprod_l2,
      coeFn_tensorLp2 (𝓕 (φ₁.toLp 2)) (𝓕 (φ₂.toLp 2)),
      hqmp1.ae_eq_comp hF1_eq, hqmp2.ae_eq_comp hF2_eq] with ξ h1 h2 h3 h4
    rw [h1, h2, fourier_tensor_integrable φ₁.integrable φ₂.integrable ξ]
    simp only [Function.comp_apply] at h3 h4
    rw [h3, h4]
  -- Extend from Schwartz functions in `f₂` first, then in `f₁`.
  have hstep1 : ∀ (φ₁ : 𝓢(E, ℂ)) (g₂ : Lp ℂ 2 (volume : Measure F)),
      𝓕 (tensorLp2 (φ₁.toLp 2) g₂) = tensorLp2 (𝓕 (φ₁.toLp 2)) (𝓕 g₂) := by
    intro φ₁ g₂
    set a₁ : Lp ℂ 2 (volume : Measure E) := φ₁.toLp 2
    set b₁ : Lp ℂ 2 (volume : Measure E) := 𝓕 a₁
    have hgoal : 𝓕 (tensorLp2RightCLM a₁ g₂) = tensorLp2RightCLM b₁ (𝓕 g₂) := by
      refine DenseRange.induction_on
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g₂ ?_
        (fun φ₂ ↦ hschwartz φ₁ φ₂)
      exact isClosed_eq
        (FourierTransform.continuous_fourier.comp (tensorLp2RightCLM a₁).continuous)
        ((tensorLp2RightCLM b₁).continuous.comp FourierTransform.continuous_fourier)
    simpa only [tensorLp2RightCLM_apply] using hgoal
  set b₂ : Lp ℂ 2 (volume : Measure F) := 𝓕 f₂
  have hgoal : 𝓕 (tensorLp2LeftCLM f₂ f₁) = tensorLp2LeftCLM b₂ (𝓕 f₁) := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f₁ ?_
      (fun φ₁ ↦ hstep1 φ₁ f₂)
    exact isClosed_eq
      (FourierTransform.continuous_fourier.comp (tensorLp2LeftCLM f₂).continuous)
      ((tensorLp2LeftCLM b₂).continuous.comp FourierTransform.continuous_fourier)
  simpa only [tensorLp2LeftCLM_apply] using hgoal

end TensorProductLp

/-! ### Section 2: Lifted Tangential Multipliers and Slicewise $L^p$ Extension -/

section LiftedTangentialMultiplier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Lift a symbol $m : F \to \mathbb{C}$ to the product space `WithLp 2 (E × F)` by
evaluating in the second coordinate: $\widetilde{m}(\xi_1, \xi_2) = m(\xi_2)$. -/
public def liftSndSymbol (E : Type*) {F : Type*} (m : F → ℂ) (ξ : WithLp 2 (E × F)) : ℂ :=
  m ξ.snd

/-- Pointwise evaluation formula for `liftSndSymbol`. -/
public theorem liftSndSymbol_apply (E : Type*) {F : Type*} (m : F → ℂ)
    (ξ : WithLp 2 (E × F)) :
    liftSndSymbol E m ξ = m ξ.snd := by rfl

/-- Lifting an $L^\infty(F; \mathbb{C})$ symbol along the second coordinate preserves $L^\infty$
membership. -/
public theorem memLp_liftSndSymbol {m : F → ℂ} (hm : MemLp m ∞ (volume : Measure F)) :
    MemLp (liftSndSymbol E m) ∞ (volume : Measure (WithLp 2 (E × F))) := by
  have hqmp := qmp_snd_prodL2 (E := E) (F := F)
  have hmeas : AEStronglyMeasurable (liftSndSymbol E m) volume :=
    hm.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have h1 : ∀ᵐ x : F ∂volume, ‖m x‖ ≤ (eLpNorm m ∞ volume).toReal := by
    refine (ae_le_eLpNormEssSup (f := m) (μ := volume)).mono fun x hx ↦ ?_
    have hle : ‖m x‖ₑ ≤ eLpNorm m ∞ volume := by
      rw [eLpNorm_exponent_top hm.aestronglyMeasurable]; exact hx
    have hto : (‖m x‖ₑ).toReal = ‖m x‖ := by simp only [toReal_eNorm]
    rw [← hto]
    exact ENNReal.toReal_mono hm.eLpNorm_lt_top.ne hle
  exact memLp_top_of_bound hmeas (eLpNorm m ∞ volume).toReal (hqmp.ae h1)

variable (E) in
/-- Lift an $L^\infty(F; \mathbb{C})$ symbol class to $L^\infty(\mathrm{WithLp}\,2\,(E \times F);
\mathbb{C})$. -/
public def liftSndSymbolLp (m : Lp ℂ ∞ (volume : Measure F)) :
    Lp ℂ ∞ (volume : Measure (WithLp 2 (E × F))) :=
  (memLp_liftSndSymbol (E := E) (Lp.memLp m)).toLp (liftSndSymbol E (m : F → ℂ))

/-- Definitional unfolding of `liftSndSymbolLp`. -/
public theorem liftSndSymbolLp_def (m : Lp ℂ ∞ (volume : Measure F)) :
    liftSndSymbolLp E m =
      (memLp_liftSndSymbol (E := E) (Lp.memLp m)).toLp (liftSndSymbol E (m : F → ℂ)) := by rfl

/-- Almost-everywhere evaluation formula for `liftSndSymbolLp`. -/
public theorem coeFn_liftSndSymbolLp (m : Lp ℂ ∞ (volume : Measure F)) :
    (liftSndSymbolLp E m : WithLp 2 (E × F) → ℂ) =ᵐ[volume]
      fun ξ ↦ (m : F → ℂ) ξ.snd :=
  (memLp_liftSndSymbol (E := E) (Lp.memLp m)).coeFn_toLp

/-- Almost-everywhere agreement of `liftSndSymbolLp E (hm.toLp m)` with `liftSndSymbol E m`. -/
public theorem coeFn_liftSndSymbolLp_toLp {m : F → ℂ}
    (hm : MemLp m ∞ (volume : Measure F)) :
    (liftSndSymbolLp E (hm.toLp m) : WithLp 2 (E × F) → ℂ) =ᵐ[volume] liftSndSymbol E m := by
  have hqmp := qmp_snd_prodL2 (E := E) (F := F)
  exact (coeFn_liftSndSymbolLp (E := E) (hm.toLp m)).trans (hqmp.ae_eq_comp hm.coeFn_toLp)

variable (E) in
/-- The $L^2(\mathrm{WithLp}\,2\,(E \times F); \mathbb{C})$ Fourier multiplier obtained by lifting
an $L^\infty(F; \mathbb{C})$ symbol $m$ to the second coordinate. -/
public def tangentialMultL2 (m : Lp ℂ ∞ (volume : Measure F)) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (E × F))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E × F))) :=
  Lp.fourierMultiplierCLM ℂ (liftSndSymbolLp E m)

/-- Definitional unfolding of `tangentialMultL2`. -/
public theorem tangentialMultL2_def (m : Lp ℂ ∞ (volume : Measure F)) :
    tangentialMultL2 E m = Lp.fourierMultiplierCLM ℂ (liftSndSymbolLp E m) := by rfl

/-- Action of a lifted $L^2$ multiplier on an elementary tensor $f_1 \otimes_2 f_2$. -/
public theorem tangentialMultL2_tensorLp2 (m : Lp ℂ ∞ (volume : Measure F))
    (f₁ : Lp ℂ 2 (volume : Measure E)) (f₂ : Lp ℂ 2 (volume : Measure F)) :
    tangentialMultL2 E m (tensorLp2 f₁ f₂) =
      tensorLp2 f₁ (Lp.fourierMultiplierCLM ℂ m f₂) := by
  apply (Lp.fourierTransformₗᵢ (WithLp 2 (E × F)) ℂ).injective
  change 𝓕 (tangentialMultL2 E m (tensorLp2 f₁ f₂)) =
    𝓕 (tensorLp2 f₁ (Lp.fourierMultiplierCLM ℂ m f₂))
  rw [tangentialMultL2, Lp.fourier_fourierMultiplierCLM, fourier_tensorLp2, fourier_tensorLp2,
    Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  have hqmp2 := qmp_snd_prodL2 (E := E) (F := F)
  filter_upwards [
    Lp.coeFn_lpSMul (r := 2) (liftSndSymbolLp E m) (tensorLp2 (𝓕 f₁) (𝓕 f₂)),
    coeFn_liftSndSymbolLp (E := E) m, coeFn_tensorLp2 (𝓕 f₁) (𝓕 f₂),
    coeFn_tensorLp2 (𝓕 f₁) (m • 𝓕 f₂ : Lp ℂ 2 (volume : Measure F)),
    hqmp2.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) m (𝓕 f₂))] with ξ h1 h2 h3 h4 h5
  rw [h1, Pi.smul_apply', h2, h3, h4]
  simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul] at h5 ⊢
  rw [h5]
  ring

/-- Pointwise disjointness identity for a finite sum of indicator-weighted terms in `ℝ≥0∞`. -/
private lemma enorm_sum_indicator_rpow {ι : Type*} [Fintype ι] {s : ι → Set ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j)) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (g : ι → ℂ) :
    ‖∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℂ)) t * g i‖ₑ ^ r =
      ∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ‖g i‖ₑ ^ r := by
  by_cases h : ∃ i₀ : ι, t ∈ s i₀
  · obtain ⟨i₀, hi₀⟩ := h
    have hnot : ∀ i : ι, i ≠ i₀ → t ∉ s i := fun i hne hmem ↦
      Set.disjoint_left.1 (hdisj hne) hmem hi₀
    have hL : ∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℂ)) t * g i = g i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne; simp [hnot i hne]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    have hR : ∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ‖g i‖ₑ ^ r =
        ‖g i₀‖ₑ ^ r := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne; simp [hnot i hne]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hL, hR]
  · push Not at h
    have hL : ∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℂ)) t * g i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h i]
    have hR : ∑ i : ι, (s i).indicator (fun _ ↦ (1 : ℝ≥0∞)) t * ‖g i‖ₑ ^ r = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h i]
    rw [hL, hR, eNorm_zero, ENNReal.zero_rpow_of_pos hr]

/-- Slicewise $L^p$ estimate ($1 \le p < \infty$) for `tangentialMultL2 ℝ m` on compactly
supported continuous functions via Riemann-step approximation in the normal variable. -/
public theorem eLpNorm_tangentialMultL2_le_of_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume)
    {φ : WithLp 2 (ℝ × F) → ℂ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    eLpNorm (tangentialMultL2 ℝ m ((hφ_cont.memLp_of_hasCompactSupport hφ_supp).toLp φ)) p
        volume ≤
      C * eLpNorm φ p volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hmp := volume_preserving_prodL2 (E := ℝ) (F := F)
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × F))
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by
    have : (1 : ℝ) ≤ max R₀ 1 := le_max_right R₀ 1
    linarith
  have hsupp_box : ∀ y : WithLp 2 (ℝ × F), φ y ≠ 0 →
      y.fst ∈ Ico (-R) R ∧ y.snd ∈ closedBall (0 : F) R := by
    intro y hy
    have hny : ‖y‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport φ hy))
    have hR0_lt : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 1) (by linarith)
    have hfst : |y.fst| ≤ R₀ := by
      have hsq : |y.fst| ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
        nlinarith [sq_nonneg ‖y.snd‖]
      exact (by nlinarith [abs_nonneg y.fst, norm_nonneg y] : |y.fst| ≤ ‖y‖).trans hny
    have hsnd : ‖y.snd‖ ≤ R₀ := by
      have hsq : ‖y.snd‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖y.fst‖]
      exact (by nlinarith [norm_nonneg y.snd, norm_nonneg y] : ‖y.snd‖ ≤ ‖y‖).trans hny
    exact ⟨⟨by linarith [(abs_le.1 hfst).1], by linarith [(abs_le.1 hfst).2]⟩,
      mem_closedBall_zero_iff.2 (hsnd.trans hR0_lt.le)⟩
  let box : Set (WithLp 2 (ℝ × F)) :=
    (@WithLp.ofLp 2 (ℝ × F)) ⁻¹' (Ico (-R) R ×ˢ closedBall (0 : F) R)
  have hbox_meas : MeasurableSet box :=
    (measurableSet_Ico.prod isClosed_closedBall.measurableSet).preimage
      (measurableEmbedding_prodL2 (E := ℝ) (F := F)).measurable
  have hbox_fin : volume box < ∞ := by
    rw [hmp.measure_preimage
      (measurableSet_Ico.prod isClosed_closedBall.measurableSet).nullMeasurableSet,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ico_lt_top measure_closedBall_lt_top
  -- For each `n : ℕ`, partition `[-R, R)` into `M = n + 1` equal half-open intervals.
  let step : ℕ → ℝ := fun n ↦ (2 * R) / ((n + 1 : ℕ) : ℝ)
  have hstep_pos : ∀ n, 0 < step n := fun n ↦ div_pos (by linarith) (by positivity)
  let I : ∀ n : ℕ, Fin (n + 1) → Set ℝ := fun n k ↦
    Ico (-R + (k : ℝ) * step n) (-R + ((k : ℝ) + 1) * step n)
  have hI_meas : ∀ n k, MeasurableSet (I n k) := fun _ _ ↦ measurableSet_Ico
  have hI_fin : ∀ n k, volume (I n k) ≠ ∞ := fun _ _ ↦ measure_Ico_lt_top.ne
  have hI_disj : ∀ n, Pairwise fun j k : Fin (n + 1) ↦ Disjoint (I n j) (I n k) := by
    intro n j k hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have : -R + ((j : ℝ) + 1) * step n ≤ -R + (k : ℝ) * step n := by
        nlinarith [hstep_pos n]
      linarith [ht1.2, ht2.1]
    · have hle : ((k : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have : -R + ((k : ℝ) + 1) * step n ≤ -R + (j : ℝ) * step n := by
        nlinarith [hstep_pos n]
      linarith [ht2.2, ht1.1]
  have hI_cover : ∀ n, ∀ t ∈ Ico (-R) R, ∃ k : Fin (n + 1), t ∈ I n k := by
    intro n t ht
    let idx : ℕ := Nat.floor ((t + R) / step n)
    have hdiv_nonneg : 0 ≤ (t + R) / step n :=
      div_nonneg (by linarith [ht.1]) (hstep_pos n).le
    have hdiv_lt : (t + R) / step n < ((n + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (hstep_pos n)]
      have hmul : ((n + 1 : ℕ) : ℝ) * step n = 2 * R := by
        dsimp only [step]
        field_simp
      linarith [ht.2]
    have hidx_lt : idx < n + 1 := (Nat.floor_lt hdiv_nonneg).2 hdiv_lt
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · have hle : (idx : ℝ) ≤ (t + R) / step n := Nat.floor_le hdiv_nonneg
      have := (le_div_iff₀ (hstep_pos n)).1 hle
      linarith
    · have hlt : (t + R) / step n < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ (hstep_pos n)).1 hlt
      linarith
  have hI_sub : ∀ n (k : Fin (n + 1)), I n k ⊆ Ico (-R) R := by
    intro n k t ht
    have hk_le : ((k : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    have hmul : ((n + 1 : ℕ) : ℝ) * step n = 2 * R := by dsimp only [step]; field_simp
    have hk0 : 0 ≤ (k : ℝ) * step n := mul_nonneg (Nat.cast_nonneg k.val) (hstep_pos n).le
    refine ⟨by linarith [ht.1, hk0], ?_⟩
    have : ((k : ℝ) + 1) * step n ≤ 2 * R := by
      calc ((k : ℝ) + 1) * step n ≤ ((n + 1 : ℕ) : ℝ) * step n :=
            mul_le_mul_of_nonneg_right hk_le (hstep_pos n).le
        _ = 2 * R := hmul
    linarith [ht.2]
  -- Define the slice functions and Riemann-step approximations `φN n`.
  let indLp : ∀ n, Fin (n + 1) → Lp ℂ 2 (volume : Measure ℝ) := fun n k ↦
    (memLp_indicator_const 2 (hI_meas n k).nullMeasurableSet (1 : ℂ)
      (Or.inr (hI_fin n k))).toLp ((I n k).indicator fun _ ↦ (1 : ℂ))
  have hslice_mem2 : ∀ n (k : Fin (n + 1)),
      MemLp (fun y' : F ↦ φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))) 2 volume := by
    intro n k
    have hc : Continuous
        (fun y' : F ↦ φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))) :=
      hφ_cont.comp ((WithLp.prod_continuous_toLp 2 ℝ F).comp
        (continuous_const.prodMk continuous_id))
    have hs : HasCompactSupport
        (fun y' : F ↦ φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F) R)
        fun y' hy' ↦ (hsupp_box (WithLp.toLp 2 (-R + (k : ℝ) * step n, y')) hy').2
    exact hc.memLp_of_hasCompactSupport hs
  let sliceLp : ∀ n, Fin (n + 1) → Lp ℂ 2 (volume : Measure F) := fun n k ↦
    (hslice_mem2 n k).toLp (fun y' : F ↦ φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y')))
  let φN : ℕ → Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F))) := fun n ↦
    ∑ k : Fin (n + 1), tensorLp2 (indLp n k) (sliceLp n k)
  let φN_raw : ℕ → WithLp 2 (ℝ × F) → ℂ := fun n y ↦
    ∑ k : Fin (n + 1), (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst *
      φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd))
  have hqmp1 := qmp_fst_prodL2 (E := ℝ) (F := F)
  have hqmp2 := qmp_snd_prodL2 (E := ℝ) (F := F)
  have hφN_ae : ∀ n, (φN n : WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume] φN_raw n := fun n ↦ by
    have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (n + 1)))
      (fun k ↦ tensorLp2 (indLp n k) (sliceLp n k))
    have hterm : ∀ k : Fin (n + 1),
        (tensorLp2 (indLp n k) (sliceLp n k) : WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume]
          fun y ↦ (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst *
            φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd)) := fun k ↦ by
      have hind : (indLp n k : ℝ → ℂ) =ᵐ[volume] (I n k).indicator (fun _ ↦ (1 : ℂ)) :=
        (memLp_indicator_const 2 (hI_meas n k).nullMeasurableSet (1 : ℂ)
          (Or.inr (hI_fin n k))).coeFn_toLp
      have hsl := (hslice_mem2 n k).coeFn_toLp
      filter_upwards [coeFn_tensorLp2 (indLp n k) (sliceLp n k),
        hqmp1.ae_eq_comp hind, hqmp2.ae_eq_comp hsl] with y h1 h2 h3
      rw [h1]
      simp only [Function.comp_apply] at h2 h3
      rw [h2, h3]
    filter_upwards [hsum, ae_all_iff.2 hterm] with y h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ h2 k
  -- Uniform convergence `φN_raw n → φ` supported in `box`.
  have hφN_supp : ∀ n y, y ∉ box → φN_raw n y = 0 ∧ φ y = 0 := fun n y hy ↦ by
    constructor
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : y.fst ∈ I n k
      · have hyfst : y.fst ∈ Ico (-R) R := hI_sub n k h1
        have hysnd : y.snd ∉ closedBall (0 : F) R := fun hs ↦ hy ⟨hyfst, hs⟩
        have h0 : φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd)) = 0 := by
          by_contra hne
          exact hysnd (hsupp_box (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd)) hne).2
        simp [h0]
      · simp [h1]
    · by_contra hne
      exact hy (hsupp_box y hne)
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  have hunif : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ y : WithLp 2 (ℝ × F), ‖φN_raw n y - φ y‖ ≤ ε := by
    intro ε hε
    rw [Metric.uniformContinuous_iff] at hφ_uc
    obtain ⟨δ, hδ, huc⟩ := hφ_uc ε hε
    have hstep_lim : Tendsto step atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [step, div_eq_mul_inv] using h1.const_mul (2 * R)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn y ↦ ?_⟩
    by_cases hy : y ∈ box
    · obtain ⟨k, hk⟩ := hI_cover n y.fst hy.1
      have hval : φN_raw n y = φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd)) := by
        dsimp only [φN_raw]
        rw [Finset.sum_eq_single k]
        · simp [hk]
        · intro j _ hne
          have hnot : y.fst ∉ I n j := fun hj ↦ Set.disjoint_left.1 (hI_disj n hne) hj hk
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [hval]
      have hdist : dist (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd)) y < δ := by
        rw [dist_eq_norm]
        have hsq : ‖WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd) - y‖ ^ 2 =
            |(-R + (k : ℝ) * step n) - y.fst| ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          have hsnd0 : (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd) - y).snd = 0 := by
            change y.snd - y.snd = 0; exact sub_self _
          have hfst0 : (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd) - y).fst =
              (-R + (k : ℝ) * step n) - y.fst := rfl
          rw [hsnd0, hfst0, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs]
        have hnorm : ‖WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd) - y‖ =
            |(-R + (k : ℝ) * step n) - y.fst| := by
          nlinarith [norm_nonneg (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd) - y),
            abs_nonneg ((-R + (k : ℝ) * step n) - y.fst)]
        rw [hnorm]
        have hab : |(-R + (k : ℝ) * step n) - y.fst| ≤ step n := by
          rw [abs_le]
          constructor <;> linarith [hk.1, hk.2]
        have hst : step n < δ := by
          have := hN n hn
          rwa [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos n)] at this
        exact hab.trans_lt hst
      simpa only [dist_eq_norm] using (huc hdist).le
    · obtain ⟨h1, h2⟩ := hφN_supp n y hy
      rw [h1, h2, sub_self, norm_zero]; exact hε.le
  -- Uniform convergence on `box` implies convergence in both `L²` and `L^p`.
  have hconv_Lr : ∀ r : ℝ≥0∞, r ≠ 0 → r ≠ ∞ →
      Tendsto (fun n ↦ eLpNorm (φN_raw n - φ) r volume) atTop (𝓝 0) := by
    intro r hr0 hrt
    have hvol_pos : (volume box) ^ (1 / r.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hbox_fin.ne
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    let Mvol : ℝ := ((volume box) ^ (1 / r.toReal)).toReal + 1
    have hMvol : 0 < Mvol := by positivity
    let ε₀ : ℝ := min 1 ((min η 1).toReal / (2 * Mvol))
    have hε₀_pos : 0 < ε₀ := by
      refine lt_min zero_lt_one (div_pos ?_ (by positivity))
      exact ENNReal.toReal_pos (lt_min hη zero_lt_one).ne'
        ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne
    filter_upwards [hunif ε₀ hε₀_pos] with n hn
    have hle : eLpNorm (φN_raw n - φ) r volume ≤
        eLpNorm (box.indicator fun _ ↦ ε₀) r volume := by
      refine eLpNorm_mono
        (((Lp.aestronglyMeasurable (φN n)).congr (hφN_ae n)).sub hφ_cont.aestronglyMeasurable)
        fun y ↦ ?_
      by_cases hy : y ∈ box
      · simpa [hy, Real.norm_of_nonneg hε₀_pos.le] using hn y
      · obtain ⟨h1, h2⟩ := hφN_supp n y hy
        simp [hy, h1, h2]
    have hmin_nn : 0 ≤ (min η 1).toReal := ENNReal.toReal_nonneg
    calc eLpNorm (φN_raw n - φ) r volume
        ≤ eLpNorm (box.indicator fun _ ↦ ε₀) r volume := hle
      _ = ENNReal.ofReal ε₀ * (volume box) ^ (1 / r.toReal) := by
          rw [eLpNorm_indicator_const hbox_meas.nullMeasurableSet hr0 hrt,
            Real.eNorm_eq_ofReal hε₀_pos.le]
      _ ≤ ENNReal.ofReal ((min η 1).toReal / (2 * Mvol)) *
            ENNReal.ofReal Mvol := by
          gcongr
          · exact min_le_right _ _
          · rw [← ENNReal.ofReal_toReal hvol_pos]
            exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal ((min η 1).toReal / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ ≤ min η 1 := by
          conv_rhs =>
            rw [← ENNReal.ofReal_toReal ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ η := min_le_left _ _
  -- Step 1: `φN → φ` in `L²`, so `T(φN) → T(φ)` in `L²`, hence in measure.
  let φLp2 : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F))) :=
    (hφ_cont.memLp_of_hasCompactSupport hφ_supp).toLp φ
  have hφN_L2 : Tendsto φN atTop (𝓝 φLp2) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (hconv_Lr 2 (by norm_num) ENNReal.ofNat_ne_top).congr fun n ↦ ?_
    exact eLpNorm_congr_ae
      ((hφN_ae n).symm.sub (hφ_cont.memLp_of_hasCompactSupport hφ_supp).coeFn_toLp.symm)
  have hT_lim_L2 : Tendsto (fun n ↦ tangentialMultL2 ℝ m (φN n)) atTop
      (𝓝 (tangentialMultL2 ℝ m φLp2)) :=
    (tangentialMultL2 ℝ m).continuous.continuousAt.tendsto.comp hφN_L2
  have hT_inMeas : TendstoInMeasure volume
      (fun n ↦ (tangentialMultL2 ℝ m (φN n) : WithLp 2 (ℝ × F) → ℂ))
      atTop (tangentialMultL2 ℝ m φLp2 : WithLp 2 (ℝ × F) → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hT_lim_L2
  -- Step 2: Slicewise `L^p` bound on each Riemann-step function `φN n`.
  have hstep_bd : ∀ n, eLpNorm (tangentialMultL2 ℝ m (φN n)) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (φN_raw n) p volume := by
    intro n
    have hT_eq : tangentialMultL2 ℝ m (φN n) =
        ∑ k : Fin (n + 1), tensorLp2 (indLp n k) (Lp.fourierMultiplierCLM ℂ m (sliceLp n k)) := by
      dsimp only [φN]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ tangentialMultL2_tensorLp2 m _ _
    let Tsl : Fin (n + 1) → F → ℂ := fun k ↦
      (Lp.fourierMultiplierCLM ℂ m (sliceLp n k) : F → ℂ)
    have hT_ae : (tangentialMultL2 ℝ m (φN n) : WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume]
        fun y ↦ ∑ k : Fin (n + 1),
          (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd := by
      rw [hT_eq]
      have hsum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (n + 1)))
        (fun k ↦ tensorLp2 (indLp n k) (Lp.fourierMultiplierCLM ℂ m (sliceLp n k)))
      have hterm : ∀ k : Fin (n + 1),
          (tensorLp2 (indLp n k) (Lp.fourierMultiplierCLM ℂ m (sliceLp n k)) :
              WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume]
            fun y ↦ (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd := fun k ↦ by
        have hind : (indLp n k : ℝ → ℂ) =ᵐ[volume]
            (I n k).indicator (fun _ ↦ (1 : ℂ)) :=
          (memLp_indicator_const 2 (hI_meas n k).nullMeasurableSet (1 : ℂ)
            (Or.inr (hI_fin n k))).coeFn_toLp
        filter_upwards
          [coeFn_tensorLp2 (indLp n k) (Lp.fourierMultiplierCLM ℂ m (sliceLp n k)),
            hqmp1.ae_eq_comp hind] with y h1 h2
        rw [h1]
        simp only [Function.comp_apply] at h2
        rw [h2]
      filter_upwards [hsum, ae_all_iff.2 hterm] with y h1 h2
      rw [h1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ h2 k
    have hT_meas : AEStronglyMeasurable
        (fun y : WithLp 2 (ℝ × F) ↦ ∑ k : Fin (n + 1),
          (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd) volume :=
      (Lp.aestronglyMeasurable _).congr hT_ae
    have hφN_meas : AEStronglyMeasurable (φN_raw n) volume :=
      (Lp.aestronglyMeasurable (φN n)).congr (hφN_ae n)
    rw [eLpNorm_congr_ae hT_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hT_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hφN_meas]
    have hlint_T : ∫⁻ y : WithLp 2 (ℝ × F),
        ‖∑ k : Fin (n + 1), (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd‖ₑ ^
          p.toReal =
        ∑ k : Fin (n + 1),
          volume (I n k) * ∫⁻ y' : F, ‖Tsl k y'‖ₑ ^ p.toReal := by
      simp_rw [enorm_sum_indicator_rpow (hI_disj n) hr_pos]
      rw [lintegral_finsetSum'
        (f := fun k (y : WithLp 2 (ℝ × F)) ↦
          (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y.fst * ‖Tsl k y.snd‖ₑ ^ p.toReal)
        _ fun k _ ↦
        (((aemeasurable_const.indicator (hI_meas n k)).comp_quasiMeasurePreserving hqmp1).mul
          ((Lp.aestronglyMeasurable _).eNorm.pow_const _ |>.comp_quasiMeasurePreserving hqmp2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcomp := hmp.lintegral_comp_emb (measurableEmbedding_prodL2 (E := ℝ) (F := F))
        (fun z : ℝ × F ↦
          (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * ‖Tsl k z.2‖ₑ ^ p.toReal)
      change ∫⁻ y : WithLp 2 (ℝ × F), (fun z : ℝ × F ↦
        (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 * ‖Tsl k z.2‖ₑ ^ p.toReal)
        (WithLp.ofLp y) = _
      rw [hcomp, lintegral_prod_mul (aemeasurable_const.indicator (hI_meas n k))
        ((Lp.aestronglyMeasurable _).eNorm.pow_const _),
        lintegral_indicator_const (hI_meas n k) 1, one_mul]
    have hlint_φ : ∫⁻ y : WithLp 2 (ℝ × F), ‖φN_raw n y‖ₑ ^ p.toReal =
        ∑ k : Fin (n + 1), volume (I n k) *
          ∫⁻ y' : F,
            ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))‖ₑ ^ p.toReal := by
      dsimp only [φN_raw]
      simp_rw [enorm_sum_indicator_rpow (hI_disj n) hr_pos]
      rw [lintegral_finsetSum'
        (f := fun k (y : WithLp 2 (ℝ × F)) ↦
          (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) y.fst *
            ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y.snd))‖ₑ ^ p.toReal)
        _ fun k _ ↦
        (((aemeasurable_const.indicator (hI_meas n k)).comp_quasiMeasurePreserving hqmp1).mul
          (((hslice_mem2 n k).aestronglyMeasurable.eNorm.pow_const _).comp_quasiMeasurePreserving
            hqmp2))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcomp := hmp.lintegral_comp_emb (measurableEmbedding_prodL2 (E := ℝ) (F := F))
        (fun z : ℝ × F ↦ (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 *
          ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, z.2))‖ₑ ^ p.toReal)
      change ∫⁻ y : WithLp 2 (ℝ × F), (fun z : ℝ × F ↦
        (I n k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 *
          ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, z.2))‖ₑ ^ p.toReal)
        (WithLp.ofLp y) = _
      rw [hcomp, lintegral_prod_mul (aemeasurable_const.indicator (hI_meas n k))
        ((hslice_mem2 n k).aestronglyMeasurable.eNorm.pow_const _),
        lintegral_indicator_const (hI_meas n k) 1, one_mul]
    have hslice_le : ∀ k : Fin (n + 1),
        ∫⁻ y' : F, ‖Tsl k y'‖ₑ ^ p.toReal ≤
          (C : ℝ≥0∞) ^ p.toReal *
            ∫⁻ y' : F,
              ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))‖ₑ ^ p.toReal := by
      intro k
      have hCk := hC (sliceLp n k)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable _),
        eLpNorm_congr_ae (hslice_mem2 n k).coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hslice_mem2 n k).aestronglyMeasurable] at hCk
      have hrpow := ENNReal.rpow_le_rpow hCk hr_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow
      exact hrpow
    have hsum_le : ∫⁻ y : WithLp 2 (ℝ × F),
        ‖∑ k : Fin (n + 1), (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd‖ₑ ^
          p.toReal ≤
        (C : ℝ≥0∞) ^ p.toReal * ∫⁻ y : WithLp 2 (ℝ × F), ‖φN_raw n y‖ₑ ^ p.toReal := by
      rw [hlint_T, hlint_φ, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc volume (I n k) * ∫⁻ y' : F, ‖Tsl k y'‖ₑ ^ p.toReal
          ≤ volume (I n k) * ((C : ℝ≥0∞) ^ p.toReal *
              ∫⁻ y' : F,
                ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))‖ₑ ^ p.toReal) :=
            mul_le_mul_of_nonneg_left (hslice_le k) zero_le
        _ = (C : ℝ≥0∞) ^ p.toReal * (volume (I n k) *
              ∫⁻ y' : F,
                ‖φ (WithLp.toLp 2 (-R + (k : ℝ) * step n, y'))‖ₑ ^ p.toReal) := by
            ring
    calc (∫⁻ y : WithLp 2 (ℝ × F),
            ‖∑ k : Fin (n + 1),
              (I n k).indicator (fun _ ↦ (1 : ℂ)) y.fst * Tsl k y.snd‖ₑ ^ p.toReal) ^
            (1 / p.toReal)
        ≤ ((C : ℝ≥0∞) ^ p.toReal * ∫⁻ y : WithLp 2 (ℝ × F), ‖φN_raw n y‖ₑ ^ p.toReal) ^
            (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.2 hr_pos.le)
      _ = (C : ℝ≥0∞) *
            (∫⁻ y : WithLp 2 (ℝ × F), ‖φN_raw n y‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr_pos.le), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
  -- Step 3: Pass to the limit via `eLpNorm_le_of_tendstoInMeasure`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlim_p : Tendsto (fun n ↦ eLpNorm (φN_raw n - φ) p volume) atTop (𝓝 0) :=
    hconv_Lr p hp0 hpt
  have hmul_lim : Tendsto (fun n ↦ (C : ℝ≥0∞) * eLpNorm (φN_raw n - φ) p volume)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim_p (Or.inr ENNReal.coe_ne_top)
  have hev : ∀ᶠ n in atTop,
      eLpNorm (tangentialMultL2 ℝ m (φN n)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm φ p volume + ε := by
    filter_upwards
      [(ENNReal.tendsto_nhds_zero.1 hmul_lim) (ε : ℝ≥0∞) (ENNReal.coe_pos.2 hε)] with n hn
    have htri : eLpNorm (φN_raw n) p volume ≤
        eLpNorm φ p volume + eLpNorm (φN_raw n - φ) p volume := by
      have hdecomp : φN_raw n = φ + (φN_raw n - φ) := by ext y; simp
      conv_lhs => rw [hdecomp]
      exact eLpNorm_add_le hp1
    calc eLpNorm (tangentialMultL2 ℝ m (φN n)) p volume
        ≤ (C : ℝ≥0∞) * eLpNorm (φN_raw n) p volume := hstep_bd n
      _ ≤ (C : ℝ≥0∞) * (eLpNorm φ p volume + eLpNorm (φN_raw n - φ) p volume) := by
          gcongr
      _ = (C : ℝ≥0∞) * eLpNorm φ p volume +
            (C : ℝ≥0∞) * eLpNorm (φN_raw n - φ) p volume :=
          mul_add _ _ _
      _ ≤ (C : ℝ≥0∞) * eLpNorm φ p volume + ε := add_le_add le_rfl hn
  exact eLpNorm_le_of_tendstoInMeasure hev hT_inMeas (fun n ↦ Lp.aestronglyMeasurable _)

/-- Simultaneous density of $C_c(X; \mathbb{C})$ in $L^2 \cap L^p$: for any $f \in L^2 \cap L^p$
($1 \le p < \infty$), there is a sequence of compactly supported continuous functions converging to
$f$ in both $L^2$ and $L^p$. -/
private theorem exists_seq_continuous_compactSupport_tendsto_L2_Lp {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) (f : Lp ℂ 2 (volume : Measure X))
    (hfp : MemLp (f : X → ℂ) p volume) :
    ∃ φ : ℕ → X → ℂ,
      (∀ n, Continuous (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n ↦ eLpNorm (φ n - (f : X → ℂ)) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (φ n - (f : X → ℂ)) p volume) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let r : ℝ≥0∞ := max 2 p
  have hr2 : (2 : ℝ≥0∞) ≤ r := le_max_left 2 p
  have hrp : p ≤ r := le_max_right 2 p
  have hrt : r ≠ ∞ := max_ne_top ENNReal.ofNat_ne_top hpt
  have happrox : ∀ n : ℕ, ∃ ψ : X → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - (f : X → ℂ)) 2 volume ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ∧
      eLpNorm (ψ - (f : X → ℂ)) p volume ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
    intro n
    let ε : ℝ≥0∞ := ENNReal.ofReal ((2 * ((n : ℝ) + 1))⁻¹)
    have hε_pos : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
    have hlim2 := tendsto_eLpNorm_truncBall ENNReal.ofNat_ne_top (Lp.memLp f)
    have hlimp := tendsto_eLpNorm_truncBall hpt hfp
    obtain ⟨K₁, hK₁⟩ :=
      Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hlim2) ε hε_pos)
    obtain ⟨K₂, hK₂⟩ :=
      Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hlimp) ε hε_pos)
    let K : ℕ := max K₁ K₂ + 1
    have hK2 : eLpNorm (truncBall K f - (f : X → ℂ)) 2 volume ≤ ε := hK₁ K (by omega)
    have hKp : eLpNorm (truncBall K f - (f : X → ℂ)) p volume ≤ ε := hK₂ K (by omega)
    let g : X → ℂ := truncBall K f
    have hg_r : MemLp g r volume := memLp_truncBall (Lp.aestronglyMeasurable f) K r
    -- Continuous cutoff `χ` equal to `1` on `closedBall 0 K` and `0` outside `closedBall 0 (K+1)`.
    let χ : X → ℝ := fun y ↦ max 0 (min 1 ((K : ℝ) + 1 - ‖y‖))
    have hχ_cont : Continuous χ :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
    have hχ_01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hχ_one : ∀ y ∈ closedBall (0 : X) (K : ℝ), χ y = 1 := fun y hy ↦ by
      have hny : ‖y‖ ≤ (K : ℝ) := mem_closedBall_zero_iff.1 hy
      have h1 : 1 ≤ (K : ℝ) + 1 - ‖y‖ := by linarith
      simp [χ, min_eq_left h1]
    have hχ_zero : ∀ y, y ∉ closedBall (0 : X) ((K : ℝ) + 1) → χ y = 0 :=
      fun y hy ↦ by
        have hny : (K : ℝ) + 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
        have h0 : (K : ℝ) + 1 - ‖y‖ ≤ 0 := by linarith
        have hm : min 1 ((K : ℝ) + 1 - ‖y‖) ≤ 0 := (min_le_right _ _).trans h0
        simp [χ, max_eq_left hm]
    let B : Set X := closedBall (0 : X) ((K : ℝ) + 1)
    have hB_fin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
    let c2 : ℝ≥0∞ := (volume B) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal)
    let cp : ℝ≥0∞ := (volume B) ^ (1 / p.toReal - 1 / r.toReal)
    have hc2_fin : c2 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) (ENNReal.toReal_mono hrt hr2))) hB_fin
    have hcp_fin : cp ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 hpt)
        (ENNReal.toReal_mono hrt hrp))) hB_fin
    let M : ℝ≥0∞ := max c2 cp + 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one le_add_self
    have hM_fin : M ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨max_ne_top hc2_fin hcp_fin, ENNReal.one_ne_top⟩
    let δ : ℝ≥0∞ := ε / M
    have hδ_pos : 0 < δ := ENNReal.div_pos hε_pos.ne' hM_fin
    obtain ⟨φ₀, _, hφ₀_le, hφ₀_cont, _⟩ :=
      hg_r.exists_hasCompactSupport_eLpNorm_sub_le hrt hδ_pos.ne'
    let ψ : X → ℂ := fun y ↦ (χ y : ℂ) * φ₀ y
    have hψ_cont : Continuous ψ := (Complex.continuous_ofReal.comp hχ_cont).mul hφ₀_cont
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : X) ((K : ℝ) + 1)) fun y hy ↦ by
          by_contra hnot
          exact hy (by simp [ψ, hχ_zero y hnot])
    have hpoint : ∀ y, ‖ψ y - g y‖ ≤ ‖g y - φ₀ y‖ := fun y ↦ by
      by_cases hy : y ∈ closedBall (0 : X) (K : ℝ)
      · rw [show ψ y = φ₀ y by simp [ψ, hχ_one y hy], norm_sub_rev]
      · have hg0 : g y = 0 := by
          have hnot : y ∉ closedBall (0 : X) (K : ℝ) ∩ {z | ‖f z‖ ≤ (K : ℝ)} :=
            fun h ↦ hy h.1
          rw [show g y = truncBall K f y from rfl, truncBall_apply, Set.indicator_of_notMem hnot]
        rw [hg0, sub_zero, zero_sub, norm_neg, show ‖ψ y‖ = χ y * ‖φ₀ y‖ by
          simp [ψ, Real.norm_of_nonneg (hχ_01 y).1]]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 y).2
    have hdiff_zero : ∀ y ∉ B, ψ y - g y = 0 := fun y hy ↦ by
      have hyK : y ∉ closedBall (0 : X) (K : ℝ) := fun h ↦
        hy (closedBall_subset_closedBall (by linarith) h)
      have hnot : y ∉ closedBall (0 : X) (K : ℝ) ∩ {z | ‖f z‖ ≤ (K : ℝ)} :=
        fun h ↦ hyK h.1
      rw [show g y = truncBall K f y from rfl, truncBall_apply, Set.indicator_of_notMem hnot]
      simp [ψ, hχ_zero y hy]
    have hdiff_r : eLpNorm (ψ - g) r volume ≤ δ :=
      (eLpNorm_mono (hψ_cont.aestronglyMeasurable.sub hg_r.aestronglyMeasurable) hpoint).trans
        hφ₀_le
    have hholder : ∀ s : ℝ≥0∞, s ≤ r →
        eLpNorm (ψ - g) s volume ≤
          eLpNorm (ψ - g) r volume * (volume B) ^ (1 / s.toReal - 1 / r.toReal) := by
      intro s hsr
      have hind : ψ - g = B.indicator (ψ - g) := by
        ext y
        by_cases hy : y ∈ B
        · simp [hy]
        · simp [hy, hdiff_zero y hy]
      rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict
        isClosed_closedBall.measurableSet.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict
        isClosed_closedBall.measurableSet.nullMeasurableSet]
      simpa [Measure.restrict_apply_univ] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsr
          (hψ_cont.aestronglyMeasurable.sub hg_r.aestronglyMeasurable).restrict
    have hψg_2 : eLpNorm (ψ - g) 2 volume ≤ ε := by
      calc eLpNorm (ψ - g) 2 volume
          ≤ eLpNorm (ψ - g) r volume * c2 := hholder 2 hr2
        _ ≤ δ * M := mul_le_mul' hdiff_r ((le_max_left c2 cp).trans le_self_add)
        _ = ε := ENNReal.div_mul_cancel hM_pos.ne' hM_fin
    have hψg_p : eLpNorm (ψ - g) p volume ≤ ε := by
      calc eLpNorm (ψ - g) p volume
          ≤ eLpNorm (ψ - g) r volume * cp := hholder p hrp
        _ ≤ δ * M := mul_le_mul' hdiff_r ((le_max_right c2 cp).trans le_self_add)
        _ = ε := ENNReal.div_mul_cancel hM_pos.ne' hM_fin
    have h2ε : ε + ε = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      dsimp only [ε]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring
    refine ⟨ψ, hψ_cont, hψ_supp, ?_, ?_⟩
    · have hdecomp : ψ - (f : X → ℂ) = (ψ - g) + (g - (f : X → ℂ)) := by
        ext y; simp
      rw [hdecomp]
      exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hψg_2 hK2).trans_eq h2ε)
    · have hdecomp : ψ - (f : X → ℂ) = (ψ - g) + (g - (f : X → ℂ)) := by
        ext y; simp
      rw [hdecomp]
      exact (eLpNorm_add_le hp1).trans ((add_le_add hψg_p hKp).trans_eq h2ε)
  choose φ hφ_cont hφ_supp hφ2 hφp using happrox
  have hinv_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  exact ⟨φ, fun n ↦ ⟨hφ_cont n, hφ_supp n⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ zero_le) hφ2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ zero_le) hφp⟩

/-- Global $L^p$ bound ($1 \le p < \infty$) on $L^2(\mathrm{WithLp}\,2\,(\mathbb{R} \times F))$
for the lifted tangential multiplier `tangentialMultL2 ℝ m`, assuming $m$ is $L^p(F)$-bounded on
$L^2(F)$. -/
public theorem eLpNorm_tangentialMultL2_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume)
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F)))) :
    eLpNorm (tangentialMultL2 ℝ m f) p volume ≤ C * eLpNorm f p volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  by_cases hfp : MemLp (f : WithLp 2 (ℝ × F) → ℂ) p volume
  · obtain ⟨φ, hφ, hφ2, hφp⟩ :=
      exists_seq_continuous_compactSupport_tendsto_L2_Lp hpt f hfp
    let φLp : ℕ → Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F))) := fun n ↦
      ((hφ n).1.memLp_of_hasCompactSupport (hφ n).2).toLp (φ n)
    have hφLp_L2 : Tendsto φLp atTop (𝓝 f) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hφ2.congr fun n ↦ eLpNorm_congr_ae
        ((((hφ n).1.memLp_of_hasCompactSupport (hφ n).2).coeFn_toLp.symm).sub EventuallyEq.rfl)
    have hT_inMeas : TendstoInMeasure volume
        (fun n ↦ (tangentialMultL2 ℝ m (φLp n) : WithLp 2 (ℝ × F) → ℂ))
        atTop (tangentialMultL2 ℝ m f : WithLp 2 (ℝ × F) → ℂ) :=
      tendstoInMeasure_of_tendsto_Lp
        ((tangentialMultL2 ℝ m).continuous.continuousAt.tendsto.comp hφLp_L2)
    have hstep : ∀ n, eLpNorm (tangentialMultL2 ℝ m (φLp n)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (φ n) p volume := fun n ↦
      eLpNorm_tangentialMultL2_le_of_continuous hpt m hC (hφ n).1 (hφ n).2
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hmul_lim : Tendsto
        (fun n ↦ (C : ℝ≥0∞) * eLpNorm (φ n - (f : WithLp 2 (ℝ × F) → ℂ)) p volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hφp (Or.inr ENNReal.coe_ne_top)
    have hev : ∀ᶠ n in atTop,
        eLpNorm (tangentialMultL2 ℝ m (φLp n)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm f p volume + ε := by
      filter_upwards
        [(ENNReal.tendsto_nhds_zero.1 hmul_lim) (ε : ℝ≥0∞) (ENNReal.coe_pos.2 hε)] with n hn
      have htri : eLpNorm (φ n) p volume ≤
          eLpNorm f p volume + eLpNorm (φ n - (f : WithLp 2 (ℝ × F) → ℂ)) p volume := by
        have hdecomp : φ n =
            (f : WithLp 2 (ℝ × F) → ℂ) + (φ n - (f : WithLp 2 (ℝ × F) → ℂ)) := by
          ext y; simp
        conv_lhs => rw [hdecomp]
        exact eLpNorm_add_le hp1
      calc eLpNorm (tangentialMultL2 ℝ m (φLp n)) p volume
          ≤ (C : ℝ≥0∞) * eLpNorm (φ n) p volume := hstep n
        _ ≤ (C : ℝ≥0∞) *
              (eLpNorm f p volume + eLpNorm (φ n - (f : WithLp 2 (ℝ × F) → ℂ)) p volume) := by
            gcongr
        _ = (C : ℝ≥0∞) * eLpNorm f p volume +
              (C : ℝ≥0∞) * eLpNorm (φ n - (f : WithLp 2 (ℝ × F) → ℂ)) p volume :=
            mul_add _ _ _
        _ ≤ (C : ℝ≥0∞) * eLpNorm f p volume + ε := add_le_add le_rfl hn
    exact eLpNorm_le_of_tendstoInMeasure hev hT_inMeas (fun n ↦ Lp.aestronglyMeasurable _)
  · have hinf : eLpNorm f p volume = ∞ := by
      by_contra hne
      exact hfp ((memLp_iff_eLpNorm_of_ne_zero hp0).2 (lt_top_iff_ne_top.2 hne))
    rw [hinf]
    by_cases hC0 : (C : ℝ≥0∞) = 0
    · obtain ⟨φ, hφ, hφ2, _⟩ :=
        exists_seq_continuous_compactSupport_tendsto_L2_Lp ENNReal.ofNat_ne_top f (Lp.memLp f)
      let φLp : ℕ → Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F))) := fun n ↦
        ((hφ n).1.memLp_of_hasCompactSupport (hφ n).2).toLp (φ n)
      have hφLp_L2 : Tendsto φLp atTop (𝓝 f) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        refine hφ2.congr fun n ↦ eLpNorm_congr_ae
          ((((hφ n).1.memLp_of_hasCompactSupport (hφ n).2).coeFn_toLp.symm).sub
            EventuallyEq.rfl)
      have hT_zero : ∀ n, tangentialMultL2 ℝ m (φLp n) = 0 := fun n ↦ by
        have hle := eLpNorm_tangentialMultL2_le_of_continuous hpt m hC (hφ n).1 (hφ n).2
        rw [hC0, zero_mul, nonpos_iff_eq_zero] at hle
        rw [eLpNorm_eq_zero_iff hp0] at hle
        exact Lp.ext (hle.trans (Lp.coeFn_zero ℂ 2 _).symm)
      have hT_lim : Tendsto (fun n ↦ tangentialMultL2 ℝ m (φLp n)) atTop
          (𝓝 (tangentialMultL2 ℝ m f)) :=
        (tangentialMultL2 ℝ m).continuous.continuousAt.tendsto.comp hφLp_L2
      have hTf0 : tangentialMultL2 ℝ m f = 0 :=
        tendsto_nhds_unique hT_lim (by simp_rw [hT_zero]; exact tendsto_const_nhds)
      rw [hTf0, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume), eLpNorm_zero]
      exact zero_le
    · rw [ENNReal.mul_top hC0]; exact le_top

/-- The $L^p$-extended tangential Fourier multiplier on `WithLp 2 (ℝ × F)` ($1 \le p < \infty$)
for any $L^\infty(F; \mathbb{C})$ symbol $m$ whose 2D multiplier is bounded on $L^p(F)$. -/
public def tangentialMultLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume) :
    Lp ℂ p (volume : Measure (WithLp 2 (ℝ × F))) →L[ℂ]
      Lp ℂ p (volume : Measure (WithLp 2 (ℝ × F))) :=
  extendL2ToLp (tangentialMultL2 ℝ m) hpt (eLpNorm_tangentialMultL2_le hpt m hC)

/-- Definitional unfolding of `tangentialMultLp`. -/
public theorem tangentialMultLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume) :
    tangentialMultLp hpt m hC =
      extendL2ToLp (tangentialMultL2 ℝ m) hpt (eLpNorm_tangentialMultL2_le hpt m hC) := by rfl

/-- Operator norm bound for `tangentialMultLp`. -/
public theorem norm_tangentialMultLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume) :
    ‖tangentialMultLp hpt m hC‖ ≤ C :=
  TauCeti.PDE.norm_extendL2ToLp_le (tangentialMultL2 ℝ m) hpt _

/-- Agreement of `tangentialMultLp` with `tangentialMultL2` on $L^2 \cap L^p$. -/
public theorem tangentialMultLp_coeFn_of_memLp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure F)) {C : ℝ≥0}
    (hC : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p volume ≤ C * eLpNorm f₂ p volume)
    (g : Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × F))))
    (hgp : MemLp (g : WithLp 2 (ℝ × F) → ℂ) p volume) :
    (tangentialMultLp hpt m hC (hgp.toLp g) : WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume]
      (tangentialMultL2 ℝ m g : WithLp 2 (ℝ × F) → ℂ) :=
  extendL2ToLp_coeFn_of_memLp_two _ _ _ g hgp

/-- Cross-exponent consistency of `tangentialMultLp` on $L^{p_1} \cap L^{p_2}$. -/
public theorem tangentialMultLp_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁t : p₁ ≠ ∞) (hp₂t : p₂ ≠ ∞) (m : Lp ℂ ∞ (volume : Measure F)) {C₁ C₂ : ℝ≥0}
    (hC₁ : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p₁ volume ≤ C₁ * eLpNorm f₂ p₁ volume)
    (hC₂ : ∀ f₂ : Lp ℂ 2 (volume : Measure F),
      eLpNorm (Lp.fourierMultiplierCLM ℂ m f₂) p₂ volume ≤ C₂ * eLpNorm f₂ p₂ volume)
    {f : WithLp 2 (ℝ × F) → ℂ} (hf₁ : MemLp f p₁ volume) (hf₂ : MemLp f p₂ volume) :
    (tangentialMultLp hp₁t m hC₁ (hf₁.toLp f) : WithLp 2 (ℝ × F) → ℂ) =ᵐ[volume]
      (tangentialMultLp hp₂t m hC₂ (hf₂.toLp f) : WithLp 2 (ℝ × F) → ℂ) :=
  extendL2ToLp_consistent (tangentialMultL2 ℝ m) hp₁t hp₂t _ _ hf₁ hf₂

end LiftedTangentialMultiplier

/-! ### Section 3: Specialization to Tangential 2D Hessian Multipliers on `Half3` -/

section HessianSpecialization

/-- Tangential 2D Hessian multiplier symbol $\xi = (\xi_0, \xi') \mapsto m_{v,w}(\xi')$ on
`Half3`. -/
public def hessianSymbol2D (v w : Euclid2) (ξ : Half3) : ℂ :=
  liftSndSymbol ℝ (TauCeti.hessianSymbol v w) ξ

/-- Pointwise evaluation formula for `hessianSymbol2D`. -/
public theorem hessianSymbol2D_apply (v w : Euclid2) (ξ : Half3) :
    hessianSymbol2D v w ξ = TauCeti.hessianSymbol v w ξ.snd := by rfl

/-- $L^\infty$ membership of `hessianSymbol2D v w` on `Half3`. -/
public theorem memLp_hessianSymbol2D (v w : Euclid2) :
    MemLp (hessianSymbol2D v w) ∞ (volume : Measure Half3) :=
  memLp_liftSndSymbol (E := ℝ) (TauCeti.memLp_hessianSymbol v w volume)

/-- The tangential 2D Hessian multiplier symbol as an element of $L^\infty(\mathrm{Half3})$. -/
public def hessianSymbol2DLp (v w : Euclid2) : Lp ℂ ∞ (volume : Measure Half3) :=
  liftSndSymbolLp ℝ (TauCeti.hessianSymbolLp v w)

/-- Definitional characterization of `hessianSymbol2DLp` via `liftSndSymbolLp`. -/
public theorem hessianSymbol2DLp_def (v w : Euclid2) :
    hessianSymbol2DLp v w = liftSndSymbolLp ℝ (TauCeti.hessianSymbolLp v w) := by rfl

/-- Almost-everywhere evaluation formula for `hessianSymbol2DLp`. -/
public theorem coeFn_hessianSymbol2DLp (v w : Euclid2) :
    (hessianSymbol2DLp v w : Half3 → ℂ) =ᵐ[volume] hessianSymbol2D v w :=
  (coeFn_liftSndSymbolLp (E := ℝ) (TauCeti.hessianSymbolLp v w)).trans
    ((qmp_snd_prodL2 (E := ℝ) (F := Euclid2)).ae_eq_comp
      (TauCeti.coeFn_hessianSymbolLp v w))

/-- The $L^2(\mathrm{Half3})$ Fourier multiplier with tangential 2D Hessian symbol
$\xi \mapsto m_{v,w}(\xi')$. -/
public def hessianMult2DL2 (v w : Euclid2) :
    Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
  tangentialMultL2 ℝ (TauCeti.hessianSymbolLp v w)

/-- Characterization of `hessianMult2DL2` as `Lp.fourierMultiplierCLM`. -/
public theorem hessianMult2DL2_eq (v w : Euclid2) :
    hessianMult2DL2 v w = Lp.fourierMultiplierCLM ℂ (hessianSymbol2DLp v w) := by rfl

/-- Action of `hessianMult2DL2 v w` on an elementary $L^2$ tensor $f_1 \otimes_2 f_2$. -/
public theorem hessianMult2DL2_tensorLp2 (v w : Euclid2)
    (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    hessianMult2DL2 v w (tensorLp2 f₁ f₂) = tensorLp2 f₁ (hessianMultL2 v w f₂) := by
  rw [hessianMult2DL2, tangentialMultL2_tensorLp2, ← hessianMultL2_eq]

/-- $L^p$ bound ($1 < p < \infty$) for the tangential 2D Hessian multiplier `hessianMult2DL2`
on `Half3`. -/
public theorem exists_eLpNorm_hessianMult2DL2_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (v w : Euclid2) (f : Lp ℂ 2 (volume : Measure Half3)),
      eLpNorm (hessianMult2DL2 v w f) p volume ≤
        C * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC⟩ := exists_eLpNorm_hessianMultL2_le (E := Euclid2) hp hpt
  refine ⟨C, fun v w f ↦ ?_⟩
  have hCvw : ∀ f₂ : Lp ℂ 2 (volume : Measure Euclid2),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (TauCeti.hessianSymbolLp v w) f₂) p volume ≤
        ((C * ‖v‖₊ * ‖w‖₊ : ℝ≥0) : ℝ≥0∞) * eLpNorm f₂ p volume := fun f₂ ↦ by
    simpa only [hessianMultL2_eq, ENNReal.coe_mul] using hC v w f₂
  simpa only [hessianMult2DL2, ENNReal.coe_mul] using
    eLpNorm_tangentialMultL2_le hpt (TauCeti.hessianSymbolLp v w) hCvw f

/-- The $L^p$-extended tangential 2D Hessian multiplier on `Half3` ($1 < p < \infty$). -/
public def hessianMult2DLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (v w : Euclid2) :
    Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
  tangentialMultLp hpt (TauCeti.hessianSymbolLp v w)
    (C := (exists_eLpNorm_hessianMultL2_le (E := Euclid2) hp hpt).choose * ‖v‖₊ * ‖w‖₊)
    (fun f₂ ↦ by
      simpa only [hessianMultL2_eq, ENNReal.coe_mul] using
        (exists_eLpNorm_hessianMultL2_le (E := Euclid2) hp hpt).choose_spec v w f₂)

/-- Agreement of `hessianMult2DLp` with `hessianMult2DL2` on $L^2 \cap L^p$. -/
public theorem hessianMult2DLp_coeFn_of_memLp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ∞) (v w : Euclid2) (g : Lp ℂ 2 (volume : Measure Half3))
    (hgp : MemLp (g : Half3 → ℂ) p volume) :
    (hessianMult2DLp hp hpt v w (hgp.toLp g) : Half3 → ℂ) =ᵐ[volume]
      (hessianMult2DL2 v w g : Half3 → ℂ) :=
  tangentialMultLp_coeFn_of_memLp_two hpt (TauCeti.hessianSymbolLp v w) _ g hgp

/-- Cross-exponent consistency of `hessianMult2DLp` on $L^{p_1} \cap L^{p_2}$. -/
public theorem hessianMult2DLp_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    (v w : Euclid2) {f : Half3 → ℂ} (hf₁ : MemLp f p₁ volume)
    (hf₂ : MemLp f p₂ volume) :
    (hessianMult2DLp hp₁ hp₁t v w (hf₁.toLp f) : Half3 → ℂ) =ᵐ[volume]
      (hessianMult2DLp hp₂ hp₂t v w (hf₂.toLp f) : Half3 → ℂ) :=
  tangentialMultLp_consistent hp₁t hp₂t (TauCeti.hessianSymbolLp v w) _ _ hf₁ hf₂

end HessianSpecialization

end PaperLib.Analysis
