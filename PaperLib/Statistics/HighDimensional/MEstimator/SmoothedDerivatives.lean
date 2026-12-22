/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.MEstimator.Differentiability
public import PaperLib.Statistics.HighDimensional.MEstimator.ScalarProx

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Bellec–Shen Smoothed M-Estimator Derivatives and Huber Loss Regularity

Almost-everywhere Fréchet differentiability, residual inverse bi-Lipschitz null-set preservation,
exact Jacobian formulas for ridge-regularized robust M-estimators (Bellec–Shen 2022),
chain-rule residual-score derivatives, and unit Huber loss regularity properties.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.smoothedResidualInv`: left inverse of the ridge residual map
  `ε ↦ ε - G h_μ(ε, G)` for fixed design matrix `G`.

## Main results

* `PaperLib.ProbabilityTheory.smoothedResidualInv_residual`,
  `PaperLib.ProbabilityTheory.lipschitzWith_smoothedResidualInv`,
  `PaperLib.ProbabilityTheory.ae_differentiableAt_residual_coords`: residual inversion and
  almost-everywhere coordinatewise differentiability of the score at the residual.
* `PaperLib.ProbabilityTheory.ae_differentiableAt_ridgeMEstimator`,
  `PaperLib.ProbabilityTheory.ae_differentiableAt_ridgeMEstimator_and_residual`: joint
  almost-everywhere Fréchet differentiability of `(ε, G) ↦ ridgeMEstimator ρ μ G ε`.
* `PaperLib.ProbabilityTheory.hasFDerivAt_vecMap`,
  `PaperLib.ProbabilityTheory.fderiv_ridgeMEstimator_eps`,
  `PaperLib.ProbabilityTheory.fderiv_ridgeMEstimator_eps_single`,
  `PaperLib.ProbabilityTheory.fderiv_ridgeMEstimator_design`,
  `PaperLib.ProbabilityTheory.fderiv_ridgeMEstimator_design_single`,
  `PaperLib.ProbabilityTheory.fderiv_vecMap_ridge_eps`,
  `PaperLib.ProbabilityTheory.fderiv_vecMap_ridge_design`,
  `PaperLib.ProbabilityTheory.fderiv_vecMap_ridge_design_single`: closed-form directional and
  entrywise derivative formulas for the smoothed M-estimator and its residual score.
* `PaperLib.ProbabilityTheory.lipschitzWith_deriv_scalarHuberLoss_one`,
  `PaperLib.ProbabilityTheory.abs_deriv_scalarHuberLoss_one_le_one`,
  `PaperLib.ProbabilityTheory.sq_deriv_add_deriv_deriv_scalarHuberLoss_one_ge_one`: Lipschitz,
  uniform score, and curvature non-degeneracy bounds for the unit Huber loss.

## References

* P. C. Bellec and Y. Shen, *Derivatives and residual distribution of regularized M-estimators
  with application to adaptive tuning*, Proc. Mach. Learn. Res. (COLT), vol. 178, 2022,
  doi:10.48550/arxiv.2107.05143.
* P. J. Huber, *Robust Estimation of a Location Parameter*, Ann. Math. Statist. 35 (1964),
  no. 1, 73–101, doi:10.1214/aoms/1177703732.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019,
  doi:10.1017/9781108627771.
* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).

## Tags

M-estimator, Huber loss, Fréchet differentiability, Rademacher theorem, Stein identity
-/

public section

open Filter Finset MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Residual Inverse Map, Null-Set Preservation, and Joint A.E. Differentiability -/

section ResidualAndRademacher

/-- Inverse map of the ridge residual `ε ↦ ε - G h_μ(ε, G)` for fixed `G`:
`smoothedResidualInv ψ μ G r = r + (n * μ)⁻¹ • (G * Gᵀ).toEuclideanLin (vecMap ψ r)`. -/
@[expose] noncomputable def smoothedResidualInv {n p : ℕ} (ψ : ℝ → ℝ) (μ : ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  r + ((n : ℝ) * μ)⁻¹ • (G * Gᵀ).toEuclideanLin (vecMap ψ r)

/-- Definitional unfolding of `smoothedResidualInv`. -/
theorem smoothedResidualInv_def {n p : ℕ} (ψ : ℝ → ℝ) (μ : ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    smoothedResidualInv ψ μ G r =
      r + ((n : ℝ) * μ)⁻¹ • (G * Gᵀ).toEuclideanLin (vecMap ψ r) := rfl

/-- `smoothedResidualInv (deriv ρ) μ G` is a left inverse to the residual map
`ε ↦ ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε)` whenever `0 < n` and `0 < μ`. -/
theorem smoothedResidualInv_residual {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    smoothedResidualInv (deriv ρ) μ G
        (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) = ε := by
  have hnμ : ((n : ℝ) * μ) ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) hμ).ne'
  set h_μ := ridgeMEstimator ρ μ G ε
  set r := ε - G.toEuclideanLin h_μ
  have hkkt := kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G ε)
  have hGGt : (G * Gᵀ).toEuclideanLin (vecMap (deriv ρ) r) =
      G.toEuclideanLin (Gᵀ.toEuclideanLin (vecMap (deriv ρ) r)) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [smoothedResidualInv_def, hGGt, hkkt, LinearMap.map_smul, smul_smul, inv_mul_cancel₀ hnμ,
    one_smul]
  dsimp [r]
  abel

/-- Global Lipschitz continuity of `smoothedResidualInv ψ μ G` when `ψ` is `L`-Lipschitz and
`0 ≤ μ`. -/
theorem lipschitzWith_smoothedResidualInv {n p : ℕ} {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hlip : LipschitzWith L ψ) {μ : ℝ} (hμ : 0 ≤ μ) (G : Matrix (Fin n) (Fin p) ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (smoothedResidualInv ψ μ G) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (G * Gᵀ).toEuclideanLin.toContinuousLinearMap
  let K_real : ℝ := 1 + ((n : ℝ) * μ)⁻¹ * ‖T‖ * (L : ℝ)
  have hK0 : 0 ≤ K_real := by positivity
  refine ⟨Real.toNNReal K_real, lipschitzWith_iff_norm_sub_le.mpr fun r₁ r₂ ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK0, smoothedResidualInv_def, smoothedResidualInv_def]
  have hsub : (r₁ + ((n : ℝ) * μ)⁻¹ • (G * Gᵀ).toEuclideanLin (vecMap ψ r₁)) -
      (r₂ + ((n : ℝ) * μ)⁻¹ • (G * Gᵀ).toEuclideanLin (vecMap ψ r₂)) =
      (r₁ - r₂) + ((n : ℝ) * μ)⁻¹ • T (vecMap ψ r₁ - vecMap ψ r₂) := by
    simp only [T, LinearMap.coe_toContinuousLinearMap', map_sub, smul_sub]
    abel
  rw [hsub]
  have hvec := (lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_vecMap hlip)) r₁ r₂
  have hc : 0 ≤ ((n : ℝ) * μ)⁻¹ := by positivity
  calc ‖(r₁ - r₂) + ((n : ℝ) * μ)⁻¹ • T (vecMap ψ r₁ - vecMap ψ r₂)‖
      ≤ ‖r₁ - r₂‖ + ‖((n : ℝ) * μ)⁻¹ • T (vecMap ψ r₁ - vecMap ψ r₂)‖ := norm_add_le _ _
    _ = ‖r₁ - r₂‖ + ((n : ℝ) * μ)⁻¹ * ‖T (vecMap ψ r₁ - vecMap ψ r₂)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    _ ≤ ‖r₁ - r₂‖ + ((n : ℝ) * μ)⁻¹ * (‖T‖ * ((L : ℝ) * ‖r₁ - r₂‖)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvec (norm_nonneg T))) hc) _
    _ = K_real * ‖r₁ - r₂‖ := by dsimp [K_real]; ring

/-- For every design matrix `G`, if `0 < n`, `0 < μ`, and `deriv ρ` is `1`-Lipschitz, then for
`volume`-almost every `ε`, `deriv ρ` is differentiable at every residual coordinate
`ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i`. -/
theorem ae_differentiableAt_residual_coords {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ) :
    ∀ᵐ ε : EuclideanSpace ℝ (Fin n) ∂volume, ∀ i : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i) := by
  rw [ae_all_iff]
  intro i
  set N : Set ℝ := {t : ℝ | ¬DifferentiableAt ℝ (deriv ρ) t}
  have hN_null : volume N = 0 := by
    simpa [ae_iff, N] using hlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  let proj_i : EuclideanSpace ℝ (Fin n) → ℝ := fun r ↦ r i
  have hproj_qmp : QuasiMeasurePreserving proj_i volume volume := by
    have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin n)
    have h2 : QuasiMeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin n ↦ volume) volume :=
      MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ (volume : Measure ℝ)) i
    rw [← volume_pi] at h2
    exact h2.comp h1.quasiMeasurePreserving
  have hpre_null : volume (proj_i ⁻¹' N) = 0 := hproj_qmp.preimage_null hN_null
  obtain ⟨K, hK⟩ := lipschitzWith_smoothedResidualInv hlip hμ.le G
  have himg_null : volume (smoothedResidualInv (deriv ρ) μ G '' (proj_i ⁻¹' N)) = 0 :=
    hK.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl hpre_null
  rw [ae_iff]
  refine measure_mono_null (fun ε hε ↦ ?_) himg_null
  exact ⟨ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε), hε,
    smoothedResidualInv_residual hn hμ hconv hdiff G ε⟩

private lemma locallyLipschitz_isAddHaarMeasure_ae_differentiableAt {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p × Fin n) →
      EuclideanSpace ℝ (Fin p)}
    (hf : LocallyLipschitz f) :
    ∀ᵐ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p × Fin n) ∂volume,
      DifferentiableAt ℝ f w := by
  have := Measure.prod.instIsAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (volume : Measure (EuclideanSpace ℝ (Fin p × Fin n)))
  simpa using (hf.locallyLipschitzOn (s := Set.univ)).ae_differentiableAt_of_mem
    isOpen_univ (μ := volume)

private lemma ae_differentiableAt_comp_matrixVec {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin p)}
    (hf : open scoped Matrix.Norms.Frobenius in LocallyLipschitz f) :
    open scoped Matrix.Norms.Frobenius in
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ∂volume,
      DifferentiableAt ℝ f z := by
  open scoped Matrix.Norms.Frobenius in
  let eM : Matrix (Fin n) (Fin p) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin p × Fin n) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun A ↦ WithLp.toLp 2 A.vec
        invFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let eProd := ContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) eM
  let g := f ∘ eProd.symm
  have hloc_g : LocallyLipschitz g :=
    hf.comp eProd.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have hae_g := locallyLipschitz_isAddHaarMeasure_ae_differentiableAt (n := n) (p := p) hloc_g
  let mVec := TauCeti.matrixVecMeasurableEquiv (m := Fin n) (n := Fin p) (α := ℝ) 2
  have hmp_M : MeasurePreserving mVec volume volume :=
    TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin n) (n := Fin p)
  have hmp_prod : MeasurePreserving (Prod.map id mVec)
      (volume : Measure (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p × Fin n))) :=
    (MeasurePreserving.id volume).prod hmp_M
  have hmap_eq : ∀ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ,
      Prod.map id mVec z = eProd z := fun z ↦ by
    refine Prod.ext rfl ?_
    change mVec z.2 = eM z.2
    rw [show mVec z.2 = TauCeti.matrixVecMeasurableEquiv 2 z.2 from rfl,
      TauCeti.matrixVecMeasurableEquiv_apply]
    rfl
  have hae_eProd : ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ∂volume,
      DifferentiableAt ℝ g (eProd z) := by
    filter_upwards [hmp_prod.quasiMeasurePreserving.ae hae_g] with z hz
    simpa only [hmap_eq z] using hz
  filter_upwards [hae_eProd] with z hz
  have hfg : f = g ∘ eProd := by ext z'; simp [g]
  rw [hfg]
  exact hz.comp z eProd.differentiableAt

/-- **Bellec–Shen (2022), Theorem 1 (Rademacher differentiability)**: for `0 < n`, `0 < μ`,
and convex differentiable `ρ` with bounded `1`-Lipschitz `deriv ρ`, `(ε, G) ↦
ridgeMEstimator ρ μ G ε` is Fréchet differentiable at `volume`-almost every `(ε, G)`. -/
theorem ae_differentiableAt_ridgeMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ M : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (hM : ∀ x, |deriv ρ x| ≤ M) :
    open scoped Matrix.Norms.Frobenius in
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ∂volume,
      DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z'.2 z'.1) z :=
  ae_differentiableAt_comp_matrixVec
    (locallyLipschitz_ridgeMEstimator hn hμ hconv hdiff hlip hM)

/-- Joint full-measure differentiability event (Bellec–Shen 2022, Theorem 1): for `volume`-almost
every `(ε, G)`, `(ε, G) ↦ ridgeMEstimator ρ μ G ε` is differentiable at `(ε, G)` and `deriv ρ` is
differentiable at every residual coordinate `r_i = ε_i - (G h_μ)_i`. -/
theorem ae_differentiableAt_ridgeMEstimator_and_residual {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {μ M : ℝ} (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (hM : ∀ x, |deriv ρ x| ≤ M) :
    open scoped Matrix.Norms.Frobenius in
    ∀ᵐ z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ∂volume,
      DifferentiableAt ℝ (fun z' : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z'.2 z'.1) z ∧
      ∀ i : Fin n, DifferentiableAt ℝ (deriv ρ)
        (z.1 i - (z.2.toEuclideanLin (ridgeMEstimator ρ μ z.2 z.1)) i) := by
  open scoped Matrix.Norms.Frobenius in
  refine (ae_differentiableAt_ridgeMEstimator hn hμ hconv hdiff hlip hM).and ?_
  rw [ae_all_iff]
  intro i
  let P : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin p) ℝ → Prop :=
    fun ε G ↦ DifferentiableAt ℝ (deriv ρ)
      (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)
  have hmeas_r : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
      z.1 i - (z.2.toEuclideanLin (ridgeMEstimator ρ μ z.2 z.1)) i) := by
    have hcont_h : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ridgeMEstimator ρ μ z.2 z.1) :=
      (locallyLipschitz_ridgeMEstimator hn hμ hconv hdiff hlip hM).continuous
    have hm_fst : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        z.1 i) := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).measurable
    have hm_Gh : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        ∑ j : Fin p, z.2 i j * (ridgeMEstimator ρ μ z.2 z.1) j) :=
      Finset.measurable_sum _ fun j _ ↦
        (measurable_snd.eval_matrix (i := i) (j := j)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hcont_h).measurable
    have hfun_eq : (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
        z.1 i - (z.2.toEuclideanLin (ridgeMEstimator ρ μ z.2 z.1)) i) =
        (fun z ↦ z.1 i) - (fun z ↦ ∑ j : Fin p, z.2 i j * (ridgeMEstimator ρ μ z.2 z.1) j) := by
      ext z; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfun_eq]
    exact hm_fst.sub hm_Gh
  have hmeas_S : MeasurableSet {z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ |
      P z.1 z.2} :=
    (measurableSet_of_differentiableAt (𝕜 := ℝ) (f := deriv ρ)).preimage hmeas_r
  rw [Measure.volume_eq_prod,
    Measure.ae_prod_iff_ae_ae (p := fun z ↦ P z.1 z.2) hmeas_S,
    Measure.ae_ae_comm hmeas_S]
  refine ae_of_all _ fun G ↦ ?_
  filter_upwards [ae_differentiableAt_residual_coords hn hμ hconv hdiff hlip G] with ε hε
  exact hε i

end ResidualAndRademacher

/-! ### 2. Exact Smoothed Derivative Formulas (Bellec–Shen 2022, Theorem 1 & Chain Rule) -/

section SmoothedDerivativeFormulas

/-- Coordinatewise Fréchet derivative of `vecMap ψ` at `r` when `ψ` is differentiable at every
coordinate `r i`: `HasFDerivAt (vecMap ψ) (diagonal (fun i ↦ deriv ψ (r i))).toEuclideanCLM r`. -/
theorem hasFDerivAt_vecMap {n : ℕ} {ψ : ℝ → ℝ} {r : EuclideanSpace ℝ (Fin n)}
    (hψ : ∀ i : Fin n, DifferentiableAt ℝ ψ (r i)) :
    HasFDerivAt (vecMap ψ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ deriv ψ (r i))) r := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hcoord : HasFDerivAt (fun r' : EuclideanSpace ℝ (Fin n) ↦ ψ (r' i))
      ((deriv ψ (r i)) • EuclideanSpace.proj (𝕜 := ℝ) i) r :=
    (hψ i).hasDerivAt.comp_hasFDerivAt r (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine hcoord.congr_fderiv ?_
  ext u
  simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    EuclideanSpace.proj]

private noncomputable def toEuclideanLinFDerivCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} (M : E → Matrix (Fin m) (Fin k) ℝ)
    (M' : Fin m → Fin k → E →L[ℝ] ℝ) (v : E → EuclideanSpace ℝ (Fin k))
    (v' : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (x : E) :
    E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin k,
      (v x j • M' i j + M x i j • (EuclideanSpace.proj (𝕜 := ℝ) j).comp v'))

/-- Coordinatewise product rule for `x ↦ (M x).toEuclideanLin (v x)` on Euclidean space. -/
private lemma hasFDerivAt_toEuclideanLin_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m k : ℕ} {M : E → Matrix (Fin m) (Fin k) ℝ}
    {M' : Fin m → Fin k → E →L[ℝ] ℝ} {v : E → EuclideanSpace ℝ (Fin k)}
    {v' : E →L[ℝ] EuclideanSpace ℝ (Fin k)} {x : E}
    (hM : ∀ i j, HasFDerivAt (fun y ↦ M y i j) (M' i j) x)
    (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ (M y).toEuclideanLin (v y))
      (toEuclideanLinFDerivCLM M M' v v' x) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin k, M y i j * v y j)
      (∑ j : Fin k, (M x i j • ((EuclideanSpace.proj (𝕜 := ℝ) j).comp v') +
        v x j • M' i j)) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hvj : HasFDerivAt (fun y ↦ v y j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp v') x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hv
    exact (hM i j).mul hvj
  have hcongr : (fun y ↦ ((M y).toEuclideanLin (v y)) i) =
      (fun y ↦ ∑ j : Fin k, M y i j * v y j) := by
    ext y; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcongr]
  refine hsum.congr_fderiv ?_
  ext dx
  simp [toEuclideanLinFDerivCLM, sum_apply, add_comm]

private lemma hasFDerivAt_toEuclideanLin_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m k : ℕ}
    (L : E →ₗ[ℝ] Matrix (Fin m) (Fin k) ℝ)
    {v : E → EuclideanSpace ℝ (Fin k)} {v' : E →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {x : E} (hv : HasFDerivAt v v' x) :
    ∃ T : E →L[ℝ] EuclideanSpace ℝ (Fin m),
      HasFDerivAt (fun y ↦ (L y).toEuclideanLin (v y)) T x ∧
      ∀ dx, T dx = (L dx).toEuclideanLin (v x) + (L x).toEuclideanLin (v' dx) := by
  let L' : Fin m → Fin k → E →L[ℝ] ℝ := fun i j ↦
    ({ toFun := fun a ↦ L a i j
       map_add' := fun a b ↦ by simp
       map_smul' := fun c a ↦ by simp } : E →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hL' : ∀ i j, HasFDerivAt (fun y ↦ L y i j) (L' i j) x := fun i j ↦
    (L' i j).hasFDerivAt
  refine ⟨_, hasFDerivAt_toEuclideanLin_apply hL' hv, fun dx ↦ ?_⟩
  ext i
  simp [toEuclideanLinFDerivCLM, L', ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, sum_apply, EuclideanSpace.proj, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_comm]

private lemma eq_smoothedInvHessian_toEuclideanLin_of_posDef {n p : ℕ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} (hc : 0 < c)
    (G : Matrix (Fin n) (Fin p) ℝ) {x y : EuclideanSpace ℝ (Fin p)}
    (hxy : (Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x = y) :
    x = (smoothedInvHessian G d c).toEuclideanLin y := by
  have hM := posDef_gram_add_smul hd hc G
  set M := Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hdet : M.det ≠ 0 := hM.2.1.det_pos.ne'
  calc x = (M.toEuclideanCLE hdet).symm (M.toEuclideanCLE hdet x) :=
        ((M.toEuclideanCLE hdet).symm_apply_apply _).symm
    _ = M⁻¹.toEuclideanLin y := by
        rw [Matrix.toEuclideanCLE_apply, hxy, Matrix.toEuclideanCLE_symm_apply]
    _ = (smoothedInvHessian G d c).toEuclideanLin y := by
        rw [smoothedInvHessian_def]

/-- **Bellec–Shen (2022), Theorem 1 (`ε`-derivative formula)**:
at any `(ε, G)` where `ε' ↦ ridgeMEstimator ρ μ G ε'` is differentiable at `ε` and `ψ = deriv ρ`
is differentiable at every residual coordinate `r i = ε i - (G h_μ) i`,
`fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε u = (A_μ * Gᵀ * D).toEuclideanLin u`
with `d i = deriv ψ (r i)`, `D = Matrix.diagonal d`, and
`A_μ = smoothedInvHessian G d (n * μ) = (Gᵀ * D * G + (n * μ) • 1)⁻¹`. -/
theorem fderiv_ridgeMEstimator_eps {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε)
    (hdiff_ψ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i))
    (u : EuclideanSpace ℝ (Fin n)) :
    let r := ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε)
    let d := fun i : Fin n ↦ deriv (deriv ρ) (r i)
    fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε u =
      (smoothedInvHessian G d ((n : ℝ) * μ) * Gᵀ * Matrix.diagonal d).toEuclideanLin u := by
  intro r d
  let D := Matrix.diagonal d
  let c := (n : ℝ) * μ
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hμ
  have hd0 : ∀ i : Fin n, 0 ≤ d i := fun i ↦
    (monotone_deriv_of_convexOn_differentiable hconv hdiff).deriv_nonneg
  let L_G : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    G.toEuclideanLin.toContinuousLinearMap
  let L_Gt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Gᵀ.toEuclideanLin.toContinuousLinearMap
  let J_h := fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε
  -- Step 1: differentiate the KKT identity `Gᵀ (vecMap (deriv ρ) (ε' - G h_μ)) = c • h_μ` in `ε'`.
  have hr_fderiv : HasFDerivAt (fun ε' ↦ ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))
      (ContinuousLinearMap.id ℝ _ - L_G.comp J_h) ε :=
    (hasFDerivAt_id ε).sub (L_G.hasFDerivAt.comp ε hdiff_h.hasFDerivAt)
  have hψ_fderiv : HasFDerivAt
      (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε')))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).comp (ContinuousLinearMap.id ℝ _ - L_G.comp J_h)) ε :=
    (hasFDerivAt_vecMap hdiff_ψ).comp ε hr_fderiv
  have hlhs : HasFDerivAt
      (fun ε' ↦ Gᵀ.toEuclideanLin
        (vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))))
      (L_Gt.comp ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).comp
        (ContinuousLinearMap.id ℝ _ - L_G.comp J_h))) ε :=
    L_Gt.hasFDerivAt.comp ε hψ_fderiv
  have hrhs : HasFDerivAt (fun ε' ↦ c • ridgeMEstimator ρ μ G ε') (c • J_h) ε :=
    hdiff_h.hasFDerivAt.const_smul c
  have hkkt_eq : (fun ε' ↦ Gᵀ.toEuclideanLin
      (vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε')))) =
      (fun ε' ↦ c • ridgeMEstimator ρ μ G ε') :=
    funext fun ε' ↦ kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G ε')
  rw [hkkt_eq] at hlhs
  have heq_u := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) ↦ T u)
    (hlhs.unique hrhs)
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, Matrix.toEuclideanCLM_apply, L_G, L_Gt,
    LinearMap.coe_toContinuousLinearMap', map_sub] at heq_u
  -- Step 2: solve `(Gᵀ D G + c I) (J_h u) = Gᵀ D u` by inverting the positive definite Hessian.
  have hM_Jh : (Gᵀ * D * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (J_h u) =
      Gᵀ.toEuclideanLin (D.toEuclideanLin u) := by
    have h1 : (Gᵀ * D * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (J_h u) =
        Gᵀ.toEuclideanLin (D.toEuclideanLin (G.toEuclideanLin (J_h u))) + c • J_h u := by
      ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [h1, ← heq_u]
    abel
  rw [eq_smoothedInvHessian_toEuclideanLin_of_posDef hd0 hc G hM_Jh]
  ext j
  simp [D, c, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Coordinatewise `∂_{ε_i} h_μ` specialization of `fderiv_ridgeMEstimator_eps`
(Bellec–Shen 2022, Theorem 1):
`fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε (EuclideanSpace.single i 1) =
deriv ψ (r i) • (A_μ * Gᵀ).toEuclideanLin (EuclideanSpace.single i 1)`. -/
theorem fderiv_ridgeMEstimator_eps_single {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε)
    (hdiff_ψ : ∀ k : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε k - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) k))
    (i : Fin n) :
    let r := ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε)
    let d := fun k : Fin n ↦ deriv (deriv ρ) (r k)
    fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε (EuclideanSpace.single i 1) =
      d i • (smoothedInvHessian G d ((n : ℝ) * μ) * Gᵀ).toEuclideanLin
        (EuclideanSpace.single i 1) := by
  intro r d
  rw [fderiv_ridgeMEstimator_eps hn hμ hconv hdiff hdiff_h hdiff_ψ]
  have hdiag : (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
      d i • EuclideanSpace.single i 1 := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [Matrix.toLpLin_apply, EuclideanSpace.single]
    · simp [Matrix.toLpLin_apply, EuclideanSpace.single, hk]
  have hmul : (smoothedInvHessian G d ((n : ℝ) * μ) * Gᵀ * Matrix.diagonal d).toEuclideanLin
      (EuclideanSpace.single i 1) =
      (smoothedInvHessian G d ((n : ℝ) * μ) * Gᵀ).toEuclideanLin
        ((Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i 1)) := by
    ext j; simp [Matrix.toLpLin_apply]
  rw [hmul, hdiag, LinearMap.map_smul]

private lemma toEuclideanLin_single_apply {m k : ℕ} (i : Fin m) (j : Fin k)
    (v : EuclideanSpace ℝ (Fin k)) :
    (Matrix.single i j (1 : ℝ)).toEuclideanLin v = v j • EuclideanSpace.single i 1 := by
  ext a
  by_cases ha : a = i
  · subst ha
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, Matrix.single]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, Matrix.single,
      ha, Ne.symm ha]

private lemma transpose_single_toEuclideanLin {m k : ℕ} (i : Fin m) (j : Fin k)
    (v : EuclideanSpace ℝ (Fin m)) :
    (Matrix.single i j (1 : ℝ))ᵀ.toEuclideanLin v = v i • EuclideanSpace.single j 1 := by
  ext b
  by_cases hb : b = j
  · subst hb
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, Matrix.single]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, Matrix.single,
      hb, Ne.symm hb]

/-- **Bellec–Shen (2022), Theorem 1 (`G`-derivative formula)**:
at any `(ε, G)` where `G' ↦ ridgeMEstimator ρ μ G' ε` is differentiable at `G` and `ψ = deriv ρ`
is differentiable at every residual coordinate `r i = ε i - (G h_μ) i`, the directional derivative
along `dG` equals
`A_μ.toEuclideanLin (dGᵀ.toEuclideanLin (vecMap ψ r) - Gᵀ.toEuclideanLin (D (dG h_μ)))`. -/
theorem fderiv_ridgeMEstimator_design {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_ψ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i))
    (dG : Matrix (Fin n) (Fin p) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    let h_μ := ridgeMEstimator ρ μ G ε
    let r := ε - G.toEuclideanLin h_μ
    let d := fun i : Fin n ↦ deriv (deriv ρ) (r i)
    fderiv ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G dG =
      (smoothedInvHessian G d ((n : ℝ) * μ)).toEuclideanLin
        (dGᵀ.toEuclideanLin (vecMap (deriv ρ) r) -
          Gᵀ.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin (dG.toEuclideanLin h_μ))) := by
  open scoped Matrix.Norms.Frobenius in
  intro h_μ r d
  let D := Matrix.diagonal d
  let c := (n : ℝ) * μ
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr hn) hμ
  have hd0 : ∀ i : Fin n, 0 ≤ d i := fun i ↦
    (monotone_deriv_of_convexOn_differentiable hconv hdiff).deriv_nonneg
  let J_G := fderiv ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G
  -- Step 1: differentiate the KKT identity `G'ᵀ (vecMap (deriv ρ) (ε - G' h_μ)) = c • h_μ` in `G'`.
  obtain ⟨T_Gh, hGh, hT_Gh⟩ := hasFDerivAt_toEuclideanLin_linear
    (LinearMap.id : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] _) hdiff_h.hasFDerivAt
  have hψ_fd : HasFDerivAt
      (fun G' : Matrix (Fin n) (Fin p) ℝ ↦
        vecMap (deriv ρ) (ε - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε))) _ G :=
    (hasFDerivAt_vecMap hdiff_ψ).comp G (hGh.const_sub ε)
  let L_trans : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin n) ℝ :=
    { toFun := fun A ↦ Aᵀ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨T_lhs, hlhs, hT_lhs⟩ := hasFDerivAt_toEuclideanLin_linear L_trans hψ_fd
  have hrhs : HasFDerivAt (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ c • ridgeMEstimator ρ μ G' ε)
      (c • J_G) G :=
    hdiff_h.hasFDerivAt.const_smul c
  have hkkt_eq : (fun G' : Matrix (Fin n) (Fin p) ℝ ↦
      (L_trans G').toEuclideanLin
        (vecMap (deriv ρ) (ε - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε)))) =
      (fun G' ↦ c • ridgeMEstimator ρ μ G' ε) :=
    funext fun G' ↦ kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G' ε)
  rw [hkkt_eq] at hlhs
  have heq_dG := congrArg (fun T ↦ T dG) (hlhs.unique hrhs)
  rw [hT_lhs dG] at heq_dG
  change dGᵀ.toEuclideanLin (vecMap (deriv ρ) r) +
      Gᵀ.toEuclideanLin (D.toEuclideanLin (-(T_Gh dG))) = c • J_G dG at heq_dG
  rw [hT_Gh dG] at heq_dG
  simp only [LinearMap.id_coe, id_eq, map_neg, map_add] at heq_dG
  change dGᵀ.toEuclideanLin (vecMap (deriv ρ) r) +
      -(Gᵀ.toEuclideanLin (D.toEuclideanLin (dG.toEuclideanLin h_μ)) +
        Gᵀ.toEuclideanLin (D.toEuclideanLin (G.toEuclideanLin (J_G dG)))) =
      c • J_G dG at heq_dG
  -- Step 2: rearrange `dGᵀ ψ(r) - Gᵀ D (dG h_μ + G J_G dG) = c • J_G dG`.
  have hM_JG : (Gᵀ * D * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (J_G dG) =
      dGᵀ.toEuclideanLin (vecMap (deriv ρ) r) -
        Gᵀ.toEuclideanLin (D.toEuclideanLin (dG.toEuclideanLin h_μ)) := by
    have hM_mul : (Gᵀ * D * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (J_G dG) =
        Gᵀ.toEuclideanLin (D.toEuclideanLin (G.toEuclideanLin (J_G dG))) + c • (J_G dG) := by
      ext j'; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hM_mul]
    exact eq_sub_of_add_eq (by rw [← heq_dG]; abel)
  -- Step 3: invert `Gᵀ D G + c I`.
  exact eq_smoothedInvHessian_toEuclideanLin_of_posDef hd0 hc G hM_JG

/-- Entrywise `∂_{g_{ij}} h_μ` specialization of `fderiv_ridgeMEstimator_design`
(Bellec–Shen 2022, Theorem 1, with `dG = Matrix.single i j 1`):
`∂_{g_{ij}} h_μ = ψ(r_i) • A_μ e_j - (ψ'(r_i) * (h_μ)_j) • A_μ Gᵀ e_i`. -/
theorem fderiv_ridgeMEstimator_design_single {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_ψ : ∀ k : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε k - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) k))
    (i : Fin n) (j : Fin p) :
    open scoped Matrix.Norms.Frobenius in
    let h_μ := ridgeMEstimator ρ μ G ε
    let r := ε - G.toEuclideanLin h_μ
    let d := fun k : Fin n ↦ deriv (deriv ρ) (r k)
    let A_μ := smoothedInvHessian G d ((n : ℝ) * μ)
    fderiv ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G
        (Matrix.single i j 1) =
      deriv ρ (r i) • A_μ.toEuclideanLin (EuclideanSpace.single j 1) -
        (d i * h_μ j) • (A_μ * Gᵀ).toEuclideanLin (EuclideanSpace.single i 1) := by
  open scoped Matrix.Norms.Frobenius in
  intro h_μ r d A_μ
  rw [fderiv_ridgeMEstimator_design hn hμ hconv hdiff hdiff_h hdiff_ψ]
  have ht2 : (Matrix.diagonal d).toEuclideanLin ((Matrix.single i j (1 : ℝ)).toEuclideanLin h_μ) =
      (d i * h_μ j) • EuclideanSpace.single i 1 := by
    rw [toEuclideanLin_single_apply, LinearMap.map_smul]
    ext k
    by_cases hk : k = i
    · subst hk; simp [Matrix.toLpLin_apply, EuclideanSpace.single, mul_comm]
    · simp [Matrix.toLpLin_apply, EuclideanSpace.single, hk]
  have hAG : A_μ.toEuclideanLin (Gᵀ.toEuclideanLin ((d i * h_μ j) • EuclideanSpace.single i 1)) =
      (d i * h_μ j) • (A_μ * Gᵀ).toEuclideanLin (EuclideanSpace.single i 1) := by
    rw [LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    ext l; simp [Matrix.toLpLin_apply]
  rw [transpose_single_toEuclideanLin, vecMap_apply, ht2, map_sub, LinearMap.map_smul, hAG]

/-- Chain-rule Jacobian formula for `V_μ = fderiv ℝ (fun ε' ↦ vecMap ψ (ε' - G h_μ(ε', G))) ε`
(Bellec–Shen 2022, Theorem 1):
`fderiv ℝ (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε =
Matrix.toEuclideanCLM (smoothedJacobianMatrix G d (n * μ))`. -/
theorem fderiv_vecMap_ridge_eps {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : DifferentiableAt ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε)
    (hdiff_ψ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i)) :
    let r := ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε)
    let d := fun i : Fin n ↦ deriv (deriv ρ) (r i)
    fderiv ℝ (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (smoothedJacobianMatrix G d ((n : ℝ) * μ)) := by
  intro r d
  let L_G : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    G.toEuclideanLin.toContinuousLinearMap
  have hr_fd : HasFDerivAt (fun ε' ↦ ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))
      (ContinuousLinearMap.id ℝ _ -
        L_G.comp (fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε)) ε :=
    (hasFDerivAt_id ε).sub (L_G.hasFDerivAt.comp ε hdiff_h.hasFDerivAt)
  have hcomp : HasFDerivAt
      (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε')))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)).comp
        (ContinuousLinearMap.id ℝ _ -
          L_G.comp (fderiv ℝ (fun ε' ↦ ridgeMEstimator ρ μ G ε') ε))) ε :=
    (hasFDerivAt_vecMap hdiff_ψ).comp ε hr_fd
  rw [hcomp.fderiv]
  ext u k
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, Matrix.toEuclideanCLM_apply, L_G,
    LinearMap.coe_toContinuousLinearMap',
    fderiv_ridgeMEstimator_eps hn hμ hconv hdiff hdiff_h hdiff_ψ u]
  simp [smoothedJacobianMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  rfl

/-- Chain-rule directional derivative of `G' ↦ vecMap (deriv ρ) (ε - G' h_μ(ε, G'))` along `dG`:
`fderiv ... G dG = -(D * G * A_μ).toEuclideanLin (dGᵀ.toEuclideanLin (vecMap ψ r)) -
V_μ.toEuclideanLin (dG.toEuclideanLin h_μ)`. -/
theorem fderiv_vecMap_ridge_design {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_ψ : ∀ i : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε i - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) i))
    (dG : Matrix (Fin n) (Fin p) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    let h_μ := ridgeMEstimator ρ μ G ε
    let r := ε - G.toEuclideanLin h_μ
    let d := fun i : Fin n ↦ deriv (deriv ρ) (r i)
    let A_μ := smoothedInvHessian G d ((n : ℝ) * μ)
    let V_μ := smoothedJacobianMatrix G d ((n : ℝ) * μ)
    fderiv ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦
        vecMap (deriv ρ) (ε - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε))) G dG =
      -(Matrix.diagonal d * G * A_μ).toEuclideanLin (dGᵀ.toEuclideanLin (vecMap (deriv ρ) r)) -
        V_μ.toEuclideanLin (dG.toEuclideanLin h_μ) := by
  open scoped Matrix.Norms.Frobenius in
  intro h_μ r d A_μ V_μ
  obtain ⟨T_Gh, hGh, hT_Gh⟩ := hasFDerivAt_toEuclideanLin_linear
    (LinearMap.id : Matrix (Fin n) (Fin p) ℝ →ₗ[ℝ] _) hdiff_h.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun G' : Matrix (Fin n) (Fin p) ℝ ↦
        vecMap (deriv ρ) (ε - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε))) _ G :=
    (hasFDerivAt_vecMap hdiff_ψ).comp G (hGh.const_sub ε)
  have hf := congrArg (fun T ↦ T dG) hcomp.fderiv
  change _ = (Matrix.diagonal d).toEuclideanLin (-(T_Gh dG)) at hf
  rw [hT_Gh dG] at hf
  simp only [LinearMap.id_coe, id_eq] at hf
  have h_rhs := congrArg (fun v ↦ (Matrix.diagonal d).toEuclideanLin
    (-(dG.toEuclideanLin h_μ + G.toEuclideanLin v)))
    (fderiv_ridgeMEstimator_design hn hμ hconv hdiff hdiff_h hdiff_ψ dG)
  rw [hf.trans h_rhs]
  have hm1 : (Matrix.diagonal d * G * A_μ).toEuclideanLin
      (dGᵀ.toEuclideanLin (vecMap (deriv ρ) r)) =
      (Matrix.diagonal d).toEuclideanLin (G.toEuclideanLin
        (A_μ.toEuclideanLin (dGᵀ.toEuclideanLin (vecMap (deriv ρ) r)))) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hm2 : V_μ.toEuclideanLin (dG.toEuclideanLin h_μ) =
      (Matrix.diagonal d).toEuclideanLin (dG.toEuclideanLin h_μ) -
        (Matrix.diagonal d).toEuclideanLin (G.toEuclideanLin
          (A_μ.toEuclideanLin (Gᵀ.toEuclideanLin
            ((Matrix.diagonal d).toEuclideanLin (dG.toEuclideanLin h_μ))))) := by
    ext k
    simp [V_μ, A_μ, smoothedJacobianMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hm1, hm2]
  simp only [A_μ, h_μ, r, d, map_neg, map_add, map_sub]
  abel

/-- Entrywise `∂_{g_{ij}} ψ(ε - G h_μ)` formula (Bellec–Shen 2022, Theorem 1):
`∂_{g_{ij}} (vecMap ψ (ε - G h_μ)) =
-ψ(r_i) • (D * G * A_μ).toEuclideanLin e_j - (h_μ)_j • V_μ.toEuclideanLin e_i`. -/
theorem fderiv_vecMap_ridge_design_single {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    (hdiff_h : open scoped Matrix.Norms.Frobenius in
      DifferentiableAt ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦ ridgeMEstimator ρ μ G' ε) G)
    (hdiff_ψ : ∀ k : Fin n,
      DifferentiableAt ℝ (deriv ρ) (ε k - (G.toEuclideanLin (ridgeMEstimator ρ μ G ε)) k))
    (i : Fin n) (j : Fin p) :
    open scoped Matrix.Norms.Frobenius in
    let h_μ := ridgeMEstimator ρ μ G ε
    let r := ε - G.toEuclideanLin h_μ
    let d := fun k : Fin n ↦ deriv (deriv ρ) (r k)
    let A_μ := smoothedInvHessian G d ((n : ℝ) * μ)
    let V_μ := smoothedJacobianMatrix G d ((n : ℝ) * μ)
    fderiv ℝ (fun G' : Matrix (Fin n) (Fin p) ℝ ↦
        vecMap (deriv ρ) (ε - G'.toEuclideanLin (ridgeMEstimator ρ μ G' ε))) G
        (Matrix.single i j 1) =
      -(deriv ρ (r i) • (Matrix.diagonal d * G * A_μ).toEuclideanLin (EuclideanSpace.single j 1)) -
        h_μ j • V_μ.toEuclideanLin (EuclideanSpace.single i 1) := by
  open scoped Matrix.Norms.Frobenius in
  intro h_μ r d A_μ V_μ
  rw [fderiv_vecMap_ridge_design hn hμ hconv hdiff hdiff_h hdiff_ψ,
    transpose_single_toEuclideanLin, vecMap_apply, toEuclideanLin_single_apply,
    LinearMap.map_smul, LinearMap.map_smul]

end SmoothedDerivativeFormulas

/-! ### 3. Unit Huber Loss Regularity and Curvature Non-Degeneracy -/

section HuberLossWitness

/-- `deriv (scalarHuberLoss 1)` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_scalarHuberLoss_one :
    LipschitzWith 1 (deriv (scalarHuberLoss 1)) := by
  have h_eq : deriv (scalarHuberLoss 1) = fun x : ℝ ↦ min 1 (max (-1) x) := by
    ext x
    rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_def]
  rw [h_eq]
  exact ((LipschitzWith.id).const_max (-1)).const_min 1

/-- Uniform score bound `|deriv (scalarHuberLoss 1) x| ≤ 1` for all `x : ℝ`. -/
theorem abs_deriv_scalarHuberLoss_one_le_one (x : ℝ) :
    |deriv (scalarHuberLoss 1) x| ≤ 1 := by
  rw [deriv_scalarHuberLoss zero_le_one]
  exact abs_scalarHuberDeriv_le zero_le_one x

/-- Strict curvature/score non-degeneracy for the unit Huber loss `scalarHuberLoss 1`:
for every `x : ℝ` with `|x| ≠ 1`,
`(deriv (scalarHuberLoss 1) x) ^ 2 + deriv (deriv (scalarHuberLoss 1)) x ≥ 1`
(and `deriv (scalarHuberLoss 1)` is differentiable at `x`). -/
theorem sq_deriv_add_deriv_deriv_scalarHuberLoss_one_ge_one {x : ℝ} (hx : |x| ≠ 1) :
    DifferentiableAt ℝ (deriv (scalarHuberLoss 1)) x ∧
      1 ≤ (deriv (scalarHuberLoss 1) x) ^ 2 + deriv (deriv (scalarHuberLoss 1)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hx1 : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hlt
    have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hx1] with y hy
      rw [deriv_scalarHuberLoss zero_le_one,
        scalarHuberDeriv_of_abs_le (abs_le.mpr ⟨hy.1.le, hy.2.le⟩), id]
    have hd : HasDerivAt (deriv (scalarHuberLoss 1)) 1 x :=
      (hasDerivAt_id x).congr_of_eventuallyEq hev
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    linarith [sq_nonneg (deriv (scalarHuberLoss 1) x)]
  · rcases lt_or_gt_of_ne (show x ≠ 0 by intro rfl; norm_num at hgt) with hxneg | hxpos
    · have hxlt : x < -1 := by rw [abs_of_neg hxneg] at hgt; linarith
      have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hxlt] with y hy
        rw [Set.mem_Iio] at hy
        rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_le_neg zero_le_one hy.le]
      have hd : HasDerivAt (deriv (scalarHuberLoss 1)) 0 x :=
        (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv, deriv_scalarHuberLoss zero_le_one,
        scalarHuberDeriv_of_le_neg zero_le_one hxlt.le]
      norm_num
    · have hxgt : 1 < x := by rwa [abs_of_pos hxpos] at hgt
      have hev : deriv (scalarHuberLoss 1) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxgt] with y hy
        rw [Set.mem_Ioi] at hy
        rw [deriv_scalarHuberLoss zero_le_one, scalarHuberDeriv_of_le zero_le_one hy.le]
      have hd : HasDerivAt (deriv (scalarHuberLoss 1)) 0 x :=
        (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv, deriv_scalarHuberLoss zero_le_one,
        scalarHuberDeriv_of_le zero_le_one hxgt.le]
      norm_num

end HuberLossWitness

end PaperLib.ProbabilityTheory
