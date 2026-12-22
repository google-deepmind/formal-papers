/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.GaussianProcess.Posterior
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Process Conditioning, Sequential Schur Updates, and Integrated Kernels

This module extends the Gaussian process (GP) posterior definitions from
`PaperLib.Statistics.GaussianProcess.Posterior` (`ProbabilityTheory.gpGramMatrix`,
`ProbabilityTheory.gpCrossCov`, `ProbabilityTheory.gpPosteriorMean`, and
`ProbabilityTheory.gpPosteriorCov`) in the noiseless (`σ = 0`) regime over an arbitrary index type,
developing sequential block and rank-one Schur updates, the Kriging Believer invariance identity,
and integrated mean and covariance kernels for marginalization over an auxiliary random variable.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.integratedMean`: integrated posterior mean `x ↦ ∫ u, m (x, u) ∂μ` obtained by
  marginalizing `m : X × U → ℝ` over a measure `μ` on `U`.
* `ProbabilityTheory.integratedCov`: integrated posterior covariance kernel
  `(x, x') ↦ ∫ u, ∫ u', k (x, u) (x', u') ∂μ ∂μ`.

## Main results

* `ProbabilityTheory.gpGramMatrix_isHermitian`, `ProbabilityTheory.gpGramMatrix_posSemidef`,
  `ProbabilityTheory.gpPosteriorMean_zero_apply`, `ProbabilityTheory.gpPosteriorCov_zero_apply`,
  `ProbabilityTheory.gpPosteriorMean_apply_design`,
  `ProbabilityTheory.gpPosteriorCov_design_left`, `ProbabilityTheory.gpPosteriorCov_design_right`,
  `ProbabilityTheory.isCovarianceKernel_gpPosteriorCov_zero`,
  `ProbabilityTheory.gpPosteriorCov_diag_nonneg`, `ProbabilityTheory.gpPosteriorCov_diag_le`:
  noiseless (`σ = 0`) GP posterior interpolation, design-point variance vanishing, Schur-complement
  positive semidefiniteness, and variance contraction.
* `ProbabilityTheory.gpPosteriorCov_eq_gaussianCondCov`,
  `ProbabilityTheory.gpPosteriorMean_eq_gaussianCondMean`,
  `ProbabilityTheory.gaussianCondKernel_gpGramMatrix_apply`,
  `ProbabilityTheory.condDistrib_gp_query_given_design`: exact bridge between noiseless GP
  conditioning, multivariate Gaussian conditional kernels, and `condDistrib`.
* `ProbabilityTheory.posDef_gpGramMatrix_sumElim_iff`,
  `ProbabilityTheory.posDef_gpGramMatrix_add_single`, `ProbabilityTheory.gpPosteriorCov_sumElim`,
  `ProbabilityTheory.gpPosteriorCov_add_single`, `ProbabilityTheory.gpPosteriorMean_sumElim`,
  `ProbabilityTheory.gpPosteriorMean_add_single`,
  `ProbabilityTheory.gpPosteriorMean_krigingBeliever`: sequential block and rank-one Schur updates
  together with Kriging Believer mean invariance.
* `ProbabilityTheory.integratedMean_def`, `ProbabilityTheory.integratedMean_apply`,
  `ProbabilityTheory.integratedCov_def`, `ProbabilityTheory.integratedCov_apply`,
  `ProbabilityTheory.integratedCov_symm`, `ProbabilityTheory.isCovarianceKernel_integratedCov`,
  `ProbabilityTheory.integratedCov_add_single`, `ProbabilityTheory.integratedMean_add_single`,
  `ProbabilityTheory.map_integratedMean_add_single_gaussianReal`,
  `ProbabilityTheory.integratedCov_add_single_variance_conservation`: symmetry and positive
  semidefiniteness of the integrated covariance kernel, one-step-ahead integrated GP updates,
  predictive Gaussian marginal law, and variance conservation.

## References

* C. E. Rasmussen and C. K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press,
  2006, ISBN `978-0-262-18253-9`.
* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999,
  ISBN `978-0-387-98629-6`.
* N. A. C. Cressie, *Statistics for Spatial Data*, John Wiley & Sons, 1993,
  `doi:10.1002/9781119115151`.
* Julien Pelamatti, Rodolphe Le Riche, Céline Helbert, Christophette Blanchet-Scalliet,
  *Coupling and selecting constraints in Bayesian optimization under uncertainties*,
  arXiv:2204.00527 (2022) (source licensed under CC BY 4.0).

## Tags

Gaussian process, kriging, Schur complement, sequential conditioning, Kriging Believer,
integrated kernel
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix

namespace ProbabilityTheory

/-! ### Noiseless GP posterior mean and covariance kernel -/

section GPPosteriorBasic

variable {T ι : Type*}

/-- If `k` is symmetric, then `gpGramMatrix k D` is Hermitian (symmetric). -/
theorem gpGramMatrix_isHermitian {k : T → T → ℝ} (hsymm : ∀ s t, k s t = k t s) (D : ι → T) :
    (gpGramMatrix k D).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_gpGramMatrix hsymm D)

/-- If `k` is a covariance kernel, then `gpGramMatrix k D` is positive semidefinite for any
indexed design `D : ι → T`. -/
theorem gpGramMatrix_posSemidef {k : T → T → ℝ} (hk : IsCovarianceKernel k) (D : ι → T) :
    (gpGramMatrix k D).PosSemidef :=
  posSemidef_gpGramMatrix hk D

end GPPosteriorBasic

section GPPosteriorConditioning

variable {T ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise evaluation of the noiseless (`σ = 0`) GP posterior mean. -/
theorem gpPosteriorMean_zero_apply (m : T → ℝ) (k : T → T → ℝ) (D : ι → T) (y : ι → ℝ) (t : T) :
    gpPosteriorMean m k D 0 y t =
      m t + (gpCrossCov k D t) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ (y - fun i ↦ m (D i))) := by
  simp [gpPosteriorMean_apply, nuggetMatrix_zero]

/-- Pointwise evaluation of the noiseless (`σ = 0`) GP posterior covariance. -/
theorem gpPosteriorCov_zero_apply (k : T → T → ℝ) (D : ι → T) (t t' : T) :
    gpPosteriorCov k D 0 t t' =
      k t t' - (gpCrossCov k D t) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ (gpCrossCov k D t')) := by
  simp [gpPosteriorCov_apply, nuggetMatrix_zero]

private theorem gpCrossCov_design_dotProduct_inv_mulVec {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {D : ι → T} (hD : IsUnit (gpGramMatrix k D)) (i : ι)
    (v : ι → ℝ) :
    (gpCrossCov k D (D i)) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v) = v i := by
  rw [show gpCrossCov k D (D i) = gpGramMatrix k D i by
    ext j; simp [gpCrossCov_apply, gpGramMatrix_apply, hsymm]]
  change (gpGramMatrix k D *ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v)) i = v i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.one_mulVec]

/-- Exact interpolation: when `k` is symmetric and `gpGramMatrix k D` is invertible, the noiseless
GP posterior mean reproduces each observation `y i` at its design point `D i`. -/
theorem gpPosteriorMean_apply_design (m : T → ℝ) {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {D : ι → T} (hD : IsUnit (gpGramMatrix k D)) (y : ι → ℝ)
    (i : ι) :
    gpPosteriorMean m k D 0 y (D i) = y i := by
  rw [gpPosteriorMean_zero_apply, gpCrossCov_design_dotProduct_inv_mulVec hsymm hD]
  simp

/-- When `gpGramMatrix k D` is invertible and `k` is symmetric, the noiseless GP posterior
covariance vanishes whenever its left argument is a design point `D i`. -/
theorem gpPosteriorCov_design_left {k : T → T → ℝ} (hsymm : ∀ s t, k s t = k t s) {D : ι → T}
    (hD : IsUnit (gpGramMatrix k D)) (i : ι) (t' : T) :
    gpPosteriorCov k D 0 (D i) t' = 0 := by
  rw [gpPosteriorCov_zero_apply, gpCrossCov_design_dotProduct_inv_mulVec hsymm hD,
    gpCrossCov_apply, sub_self]

/-- When `gpGramMatrix k D` is invertible and `k` is symmetric, the noiseless GP posterior
covariance vanishes whenever its right argument is a design point `D i`. -/
theorem gpPosteriorCov_design_right {k : T → T → ℝ} (hsymm : ∀ s t, k s t = k t s) {D : ι → T}
    (hD : IsUnit (gpGramMatrix k D)) (t : T) (i : ι) :
    gpPosteriorCov k D 0 t (D i) = 0 := by
  rw [gpPosteriorCov_symm hsymm, gpPosteriorCov_design_left hsymm hD]

/-- If `k` is a covariance kernel and `gpGramMatrix k D` is positive definite, then the noiseless
posterior covariance `gpPosteriorCov k D 0` is again a covariance kernel. -/
theorem isCovarianceKernel_gpPosteriorCov_zero {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) :
    IsCovarianceKernel (gpPosteriorCov k D 0) := by
  intro I
  let A : Matrix I I ℝ := Matrix.of fun a b ↦ k a.val b.val
  let B : Matrix I ι ℝ := Matrix.of fun a j ↦ k a.val (D j)
  let G : Matrix ι ι ℝ := gpGramMatrix k D
  have hblk : Matrix.fromBlocks A B Bᴴ G = gpGramMatrix k (Sum.elim (Subtype.val : I → T) D) := by
    ext (a | i) (b | j) <;> simp [A, B, G, hk.symm]
  have hPGP : G⁻¹ * G * G⁻¹ = G⁻¹ := by
    rw [Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hD.isUnit), Matrix.one_mul]
  have hschur := (hblk.symm ▸ gpGramMatrix_posSemidef hk _).schur_complement₂₂ hD.inv.isHermitian
    hPGP
  have hmat : (Matrix.of fun a b : I ↦ gpPosteriorCov k D 0 a.val b.val) = A - B * G⁻¹ * Bᴴ := by
    ext a b
    simp [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, Matrix.mulVec, A, B, G, hk.symm]
  rwa [hmat]

/-- Noiseless posterior variance is nonnegative when `k` is a covariance kernel and
`gpGramMatrix k D` is positive definite. -/
theorem gpPosteriorCov_diag_nonneg {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (t : T) :
    0 ≤ gpPosteriorCov k D 0 t t :=
  (isCovarianceKernel_gpPosteriorCov_zero hk hD).diag_nonneg t

/-- Conditioning does not increase variance: when `gpGramMatrix k D` is positive definite,
`gpPosteriorCov k D 0 t t ≤ k t t`. -/
theorem gpPosteriorCov_diag_le {k : T → T → ℝ} {D : ι → T} (hD : (gpGramMatrix k D).PosDef)
    (t : T) : gpPosteriorCov k D 0 t t ≤ k t t := by
  rw [gpPosteriorCov_zero_apply]
  have hq : 0 ≤ gpCrossCov k D t ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ gpCrossCov k D t) := by
    simpa using hD.inv.posSemidef.dotProduct_mulVec_nonneg (gpCrossCov k D t)
  linarith

/-! #### Bridge to multivariate Gaussian conditioning -/

section GaussianCondBridge

/-- For any query `q : κ → T`, when `k` is symmetric and `gpGramMatrix k D` is positive
definite, the noiseless GP posterior covariance matrix coincides with `Matrix.gaussianCondCov` of
the joint Gram matrix `gpGramMatrix k (Sum.elim q D)`. -/
theorem gpPosteriorCov_eq_gaussianCondCov {κ : Type*} {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (q : κ → T) :
    Matrix.of (fun a b : κ ↦ gpPosteriorCov k D 0 (q a) (q b)) =
      Matrix.gaussianCondCov (gpGramMatrix k (Sum.elim q D)) := by
  have hsub₂₂ : (gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr = gpGramMatrix k D := by
    ext i j; simp [gpGramMatrix_apply]
  have hS₂₂ : ((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr).PosDef :=
    hsub₂₂ ▸ hD
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, hsub₂₂]
  ext a b
  rw [Matrix.of_apply, gpPosteriorCov_zero_apply, Matrix.sub_apply, Matrix.submatrix_apply,
    gpGramMatrix_apply, Sum.elim_inl, Matrix.mul_assoc]
  congr 1
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
    gpGramMatrix_apply, Sum.elim_inl, Sum.elim_inr, gpCrossCov_apply, hsymm]

variable {κ : Type*} [Fintype κ]

/-- For any finite query `q : κ → T`, when `k` is symmetric and `gpGramMatrix k D` is positive
definite, the noiseless GP posterior mean vector coincides with `EuclideanSpace.gaussianCondMean`
of the joint `(κ ⊕ ι)` Gaussian vector `(m ∘ Sum.elim q D, gpGramMatrix k (Sum.elim q D))`. -/
theorem gpPosteriorMean_eq_gaussianCondMean (m : T → ℝ) {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (y : ι → ℝ)
    (q : κ → T) :
    toLp 2 (fun a : κ ↦ gpPosteriorMean m k D 0 y (q a)) =
      EuclideanSpace.gaussianCondMean (toLp 2 (m ∘ Sum.elim q D))
        (gpGramMatrix k (Sum.elim q D)) (toLp 2 y) := by
  have hsub₂₂ : (gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr = gpGramMatrix k D := by
    ext i j; simp [gpGramMatrix_apply]
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ (hsub₂₂ ▸ hD)]
  ext a
  have hlin : (((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inl Sum.inr *
      ((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
      (toLp 2 y - (EuclideanSpace.sumEquivProd (toLp 2 (m ∘ Sum.elim q D))).2)).ofLp =
      ((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inl Sum.inr *
        ((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr)⁻¹) *ᵥ
        (toLp 2 y - (EuclideanSpace.sumEquivProd (toLp 2 (m ∘ Sum.elim q D))).2).ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) _ _
  change gpPosteriorMean m k D 0 y (q a) =
    (EuclideanSpace.sumEquivProd (toLp 2 (m ∘ Sum.elim q D))).1.ofLp a +
      (((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inl Sum.inr *
          ((gpGramMatrix k (Sum.elim q D)).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
        (toLp 2 y - (EuclideanSpace.sumEquivProd (toLp 2 (m ∘ Sum.elim q D))).2)).ofLp a
  rw [hlin, gpPosteriorMean_zero_apply, ← Matrix.mulVec_mulVec, hsub₂₂,
    show (toLp 2 y - (EuclideanSpace.sumEquivProd (toLp 2 (m ∘ Sum.elim q D))).2).ofLp =
      (y - fun i ↦ m (D i)) by ext i; rfl]
  simp only [EuclideanSpace.sumEquivProd, Sum.elim_inl, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, gpGramMatrix_apply, Sum.elim_inr, gpCrossCov_apply, hsymm]
  rfl

/-- Evaluating the conditional Gaussian kernel on the joint `(κ ⊕ ι)` GP parameters at an
observed vector `toLp 2 y` yields the multivariate Gaussian law with mean `gpPosteriorMean` and
covariance `gpPosteriorCov` at `σ = 0`. -/
theorem gaussianCondKernel_gpGramMatrix_apply [DecidableEq κ] (m : T → ℝ) {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (q : κ → T)
    (y : ι → ℝ) :
    EuclideanSpace.gaussianCondKernel (toLp 2 (m ∘ Sum.elim q D))
        (gpGramMatrix k (Sum.elim q D)) (toLp 2 y) =
      multivariateGaussian (toLp 2 (fun a : κ ↦ gpPosteriorMean m k D 0 y (q a)))
        (Matrix.of fun a b : κ ↦ gpPosteriorCov k D 0 (q a) (q b)) := by
  rw [EuclideanSpace.gaussianCondKernel_apply, gpPosteriorMean_eq_gaussianCondMean m hsymm hD y q,
    gpPosteriorCov_eq_gaussianCondCov hsymm hD q]

/-- For a jointly Gaussian query-and-design vector `X` with mean `m ∘ Sum.elim q D` and covariance
`gpGramMatrix k (Sum.elim q D)`, the regular conditional distribution of the query block given the
design block agrees almost everywhere with `EuclideanSpace.gaussianCondKernel` (which coincides
with `gpPosteriorMean` and `gpPosteriorCov` when `gpGramMatrix k D` is positive definite, via
`gaussianCondKernel_gpGramMatrix_apply`). -/
theorem condDistrib_gp_query_given_design [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (X : Ω → EuclideanSpace ℝ (κ ⊕ ι)) (m : T → ℝ)
    {k : T → T → ℝ} (hk : IsCovarianceKernel k) {D : ι → T} (q : κ → T)
    (hX : HasLaw X (multivariateGaussian (toLp 2 (m ∘ Sum.elim q D))
      (gpGramMatrix k (Sum.elim q D))) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      EuclideanSpace.gaussianCondKernel (toLp 2 (m ∘ Sum.elim q D))
        (gpGramMatrix k (Sum.elim q D)) :=
  TauCeti.Probability.condDistrib_multivariateGaussian X _ hX (gpGramMatrix_posSemidef hk _)

end GaussianCondBridge

end GPPosteriorConditioning

/-! ### Sequential conditioning and Kriging Believer identity -/

section SequentialConditioning

private theorem gpGramMatrix_sumElim_eq_fromBlocks {T ι κ : Type*} {k : T → T → ℝ}
    (hsymm : ∀ s t, k s t = k t s) (D : ι → T) (D' : κ → T) :
    gpGramMatrix k (Sum.elim D D') =
      Matrix.fromBlocks (gpGramMatrix k D) (Matrix.of fun i j ↦ k (D i) (D' j))
        (Matrix.of fun i j ↦ k (D i) (D' j))ᵀ (gpGramMatrix k D') := by
  ext (i | j) (i' | j') <;> simp [hsymm]

private theorem gpGramMatrix_gpPosteriorCov_eq_schur {T ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (k : T → T → ℝ) (D : ι → T) (D' : κ → T) :
    gpGramMatrix (gpPosteriorCov k D 0) D' = gpGramMatrix k D' -
      (Matrix.of fun i j ↦ k (D i) (D' j))ᵀ * (gpGramMatrix k D)⁻¹ *
        (Matrix.of fun i j ↦ k (D i) (D' j)) := by
  ext j₁ j₂
  rw [gpGramMatrix_apply, gpPosteriorCov_zero_apply, Matrix.sub_apply, gpGramMatrix_apply,
    Matrix.mul_assoc]
  congr 1; simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]

/-- When `k` is a covariance kernel and `gpGramMatrix k D` is positive definite, the augmented
Gram matrix on `Sum.elim D D'` is positive definite if and only if the noiseless posterior Gram
matrix of `D'` under `gpPosteriorCov k D 0` is positive definite. -/
theorem posDef_gpGramMatrix_sumElim_iff {T ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (D' : κ → T) :
    (gpGramMatrix k (Sum.elim D D')).PosDef ↔
      (gpGramMatrix (gpPosteriorCov k D 0) D').PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  constructor
  · intro hDD'
    have hswap : (gpGramMatrix k (Sum.elim D' D)).PosDef := by
      have heq : gpGramMatrix k (Sum.elim D' D) =
          (gpGramMatrix k (Sum.elim D D')).submatrix (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) := by
        ext (a | i) (b | j) <;> simp [gpGramMatrix_apply]
      exact heq ▸ hDD'.submatrix (Equiv.sumComm κ ι).injective
    have hcond : (Matrix.gaussianCondCov (gpGramMatrix k (Sum.elim D' D))).PosDef :=
      Matrix.PosDef.gaussianCondCov hswap
    rw [gpGramMatrix_def]
    rwa [← gpPosteriorCov_eq_gaussianCondCov hk.symm hD D'] at hcond
  · intro hS
    have hpsd : (gpGramMatrix k (Sum.elim D D')).PosSemidef := gpGramMatrix_posSemidef hk _
    have hGdet : IsUnit (gpGramMatrix k D).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
    let _ : Invertible (gpGramMatrix k D) := Matrix.invertibleOfIsUnitDet _ hGdet
    have hdet : (gpGramMatrix k (Sum.elim D D')).det =
        (gpGramMatrix k D).det * (gpGramMatrix (gpPosteriorCov k D 0) D').det := by
      rw [gpGramMatrix_sumElim_eq_fromBlocks hk.symm D D', Matrix.det_fromBlocks₁₁,
        Matrix.invOf_eq_nonsing_inv, ← gpGramMatrix_gpPosteriorCov_eq_schur k D D']
    have hdet_pos : 0 < (gpGramMatrix k (Sum.elim D D')).det :=
      hdet ▸ mul_pos hD.det_pos hS.det_pos
    exact hpsd.posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne'))

variable {T ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem dotProduct_inv_mulVec_fromBlocks {G : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {H : Matrix κ κ ℝ} (hGsymm : Gᵀ = G) (hG : IsUnit G)
    (hS : IsUnit (H - Bᵀ * G⁻¹ * B)) (hM : IsUnit (Matrix.fromBlocks G B Bᵀ H))
    (u₁ v₁ : ι → ℝ) (u₂ v₂ : κ → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ ((Matrix.fromBlocks G B Bᵀ H)⁻¹ *ᵥ Sum.elim v₁ v₂) =
      u₁ ⬝ᵥ (G⁻¹ *ᵥ v₁) +
        (u₂ - Bᵀ *ᵥ (G⁻¹ *ᵥ u₁)) ⬝ᵥ ((H - Bᵀ * G⁻¹ * B)⁻¹ *ᵥ (v₂ - Bᵀ *ᵥ (G⁻¹ *ᵥ v₁))) := by
  set M := Matrix.fromBlocks G B Bᵀ H
  set S := H - Bᵀ * G⁻¹ * B
  set w₂ : κ → ℝ := S⁻¹ *ᵥ (v₂ - Bᵀ *ᵥ (G⁻¹ *ᵥ v₁))
  set w₁ : ι → ℝ := G⁻¹ *ᵥ (v₁ - B *ᵥ w₂)
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  -- Step 1: Verify the block inverse action `M *ᵥ Sum.elim w₁ w₂ = Sum.elim v₁ v₂`.
  have hMw : M *ᵥ Sum.elim w₁ w₂ = Sum.elim v₁ v₂ := by
    rw [Matrix.fromBlocks_mulVec, show Sum.elim w₁ w₂ ∘ Sum.inl = w₁ from rfl,
      show Sum.elim w₁ w₂ ∘ Sum.inr = w₂ from rfl]
    congr 1
    · rw [show w₁ = G⁻¹ *ᵥ (v₁ - B *ᵥ w₂) from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv G hGdet, Matrix.one_mulVec, sub_add_cancel]
    · rw [show w₁ = G⁻¹ *ᵥ (v₁ - B *ᵥ w₂) from rfl, Matrix.mulVec_sub, Matrix.mulVec_sub]
      have hsub : Bᵀ *ᵥ (G⁻¹ *ᵥ v₁) - Bᵀ *ᵥ (G⁻¹ *ᵥ (B *ᵥ w₂)) + H *ᵥ w₂ =
          Bᵀ *ᵥ (G⁻¹ *ᵥ v₁) + S *ᵥ w₂ := by
        rw [Matrix.mulVec_mulVec (B *ᵥ w₂) Bᵀ G⁻¹, Matrix.mulVec_mulVec w₂ (Bᵀ * G⁻¹) B]
        dsimp only [S]; rw [Matrix.sub_mulVec]; abel
      rw [hsub, show w₂ = S⁻¹ *ᵥ (v₂ - Bᵀ *ᵥ (G⁻¹ *ᵥ v₁)) from rfl,
        Matrix.mulVec_mulVec _ S S⁻¹, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec,
        add_sub_cancel]
  -- Step 2: Expand `Sum.elim u₁ u₂ ⬝ᵥ M⁻¹ *ᵥ Sum.elim v₁ v₂` via symmetry of `G⁻¹`.
  have hinv_w : M⁻¹ *ᵥ Sum.elim v₁ v₂ = Sum.elim w₁ w₂ := by
    rw [← hMw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec]
  have hGinvSymm : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGsymm]
  have hcross : u₁ ⬝ᵥ (G⁻¹ *ᵥ (B *ᵥ w₂)) = (Bᵀ *ᵥ (G⁻¹ *ᵥ u₁)) ⬝ᵥ w₂ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGinvSymm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hsum_dot : Sum.elim u₁ u₂ ⬝ᵥ Sum.elim w₁ w₂ = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by simp [dotProduct]
  rw [hinv_w, hsum_dot, show w₁ = G⁻¹ *ᵥ (v₁ - B *ᵥ w₂) from rfl, Matrix.mulVec_sub,
    dotProduct_sub, hcross, sub_dotProduct]
  ring

private theorem gpCrossCov_sumElim_dotProduct_inv_mulVec {k : T → T → ℝ}
    (hk : IsCovarianceKernel k) {D : ι → T} {D' : κ → T}
    (hDD' : (gpGramMatrix k (Sum.elim D D')).PosDef) (t : T) (v₁ : ι → ℝ) (v₂ : κ → ℝ) :
    gpCrossCov k (Sum.elim D D') t ⬝ᵥ ((gpGramMatrix k (Sum.elim D D'))⁻¹ *ᵥ Sum.elim v₁ v₂) =
      gpCrossCov k D t ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v₁) +
        gpCrossCov (gpPosteriorCov k D 0) D' t ⬝ᵥ
          ((gpGramMatrix (gpPosteriorCov k D 0) D')⁻¹ *ᵥ
            (v₂ - fun j ↦ gpCrossCov k D (D' j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v₁))) := by
  have hD : (gpGramMatrix k D).PosDef := by
    have heq : gpGramMatrix k D = (gpGramMatrix k (Sum.elim D D')).submatrix Sum.inl Sum.inl := by
      ext i j; simp [gpGramMatrix_apply]
    exact heq ▸ hDD'.submatrix Sum.inl_injective
  have hS : (gpGramMatrix (gpPosteriorCov k D 0) D').PosDef :=
    (posDef_gpGramMatrix_sumElim_iff hk hD D').mp hDD'
  let B : Matrix ι κ ℝ := Matrix.of fun i j ↦ k (D i) (D' j)
  have hMblk := gpGramMatrix_sumElim_eq_fromBlocks hk.symm D D'
  have hSchur := gpGramMatrix_gpPosteriorCov_eq_schur k D D'
  have hGsymm : (gpGramMatrix k D)ᵀ = gpGramMatrix k D := by
    ext i j; simp [gpGramMatrix_apply, hk.symm]
  have hcross_elim :
      gpCrossCov k (Sum.elim D D') t = Sum.elim (gpCrossCov k D t) (gpCrossCov k D' t) := by
    ext (i | j) <;> simp [gpCrossCov_apply]
  have hrow (j : κ) : Bᵀ j = gpCrossCov k D (D' j) := by
    ext i; simp [B, gpCrossCov_apply]
  have hres_u : gpCrossCov k D' t - Bᵀ *ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ gpCrossCov k D t) =
      gpCrossCov (gpPosteriorCov k D 0) D' t := funext fun j ↦ by
    simp only [Pi.sub_apply, gpCrossCov_apply, gpPosteriorCov_zero_apply]; congr 1
    change (Bᵀ j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ gpCrossCov k D t) = _
    rw [hrow j]
  have hres_v : v₂ - Bᵀ *ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v₁) =
      v₂ - fun j ↦ gpCrossCov k D (D' j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v₁) := funext fun j ↦ by
    change v₂ j - (Bᵀ j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ v₁) = _; rw [hrow j]; rfl
  rw [hcross_elim, hMblk, dotProduct_inv_mulVec_fromBlocks hGsymm hD.isUnit
    (hSchur ▸ hS.isUnit) (hMblk ▸ hDD'.isUnit), hres_u, hres_v, ← hSchur]

private lemma gpGramMatrix_unit_inv (k : T → T → ℝ) (s : T) :
    (gpGramMatrix k (fun _ : Unit ↦ s))⁻¹ () () = (k s s)⁻¹ := by
  rw [Matrix.inv_subsingleton]
  simp [Ring.inverse_eq_inv']

/-- Adding a single point `s : T` with strictly positive noiseless posterior variance
`gpPosteriorCov k D 0 s s` preserves positive definiteness of the Gram matrix. -/
theorem posDef_gpGramMatrix_add_single {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) {s : T} (hs : 0 < gpPosteriorCov k D 0 s s) :
    (gpGramMatrix k (Sum.elim D (fun _ : Unit ↦ s))).PosDef := by
  rw [posDef_gpGramMatrix_sumElim_iff hk hD]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (gpGramMatrix_isHermitian (gpPosteriorCov_symm hk.symm D 0) _) fun v hv ↦ ?_
  have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun u ↦ by cases u; exact h)
  have heval : star v ⬝ᵥ (gpGramMatrix (gpPosteriorCov k D 0) (fun _ : Unit ↦ s) *ᵥ v) =
      (v () * v ()) * gpPosteriorCov k D 0 s s := by simp [dotProduct, Matrix.mulVec]; ring
  exact heval ▸ mul_pos (mul_self_pos.mpr hv0) hs

/-- **Sequential GP posterior covariance update**: conditioning on `Sum.elim D D'` in one batch
yields the exact same noiseless posterior covariance as conditioning first on `D` and then updating
the resulting posterior covariance kernel on `D'`. -/
theorem gpPosteriorCov_sumElim {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} {D' : κ → T} (hDD' : (gpGramMatrix k (Sum.elim D D')).PosDef) (t t' : T) :
    gpPosteriorCov k (Sum.elim D D') 0 t t' =
      gpPosteriorCov (gpPosteriorCov k D 0) D' 0 t t' := by
  have hcross : gpCrossCov k (Sum.elim D D') t' =
      Sum.elim (gpCrossCov k D t') (gpCrossCov k D' t') := by
    ext (i | j) <;> simp [gpCrossCov_apply]
  have hres : (gpCrossCov k D' t' -
      fun j ↦ gpCrossCov k D (D' j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ gpCrossCov k D t')) =
        gpCrossCov (gpPosteriorCov k D 0) D' t' := by
    ext j
    simp only [Pi.sub_apply, gpCrossCov_apply, gpPosteriorCov_zero_apply]
  rw [gpPosteriorCov_zero_apply, gpPosteriorCov_zero_apply, gpPosteriorCov_zero_apply, hcross,
    gpCrossCov_sumElim_dotProduct_inv_mulVec hk hDD', hres]
  ring

/-- **One-step-ahead rank-one GP posterior covariance update**: augmenting design `D` with a
single point `s` having positive noiseless posterior variance subtracts the rank-one term
`gpPosteriorCov k D 0 t s * gpPosteriorCov k D 0 t' s / gpPosteriorCov k D 0 s s`. -/
theorem gpPosteriorCov_add_single {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) {s : T} (hs : 0 < gpPosteriorCov k D 0 s s)
    (t t' : T) :
    gpPosteriorCov k (Sum.elim D (fun _ : Unit ↦ s)) 0 t t' = gpPosteriorCov k D 0 t t' -
      gpPosteriorCov k D 0 t s * gpPosteriorCov k D 0 t' s / gpPosteriorCov k D 0 s s := by
  rw [gpPosteriorCov_sumElim hk (posDef_gpGramMatrix_add_single hk hD hs),
    gpPosteriorCov_zero_apply]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, gpCrossCov_apply, gpGramMatrix_unit_inv,
    gpPosteriorCov_symm hk.symm D 0 s t, gpPosteriorCov_symm hk.symm D 0 s t']
  ring

/-- **Sequential GP posterior mean update**: conditioning on `Sum.elim D D'` with values
`Sum.elim y y'` yields the exact same noiseless posterior mean as conditioning first on `(D, y)`
and then conditioning the resulting posterior GP on `(D', y')`. -/
theorem gpPosteriorMean_sumElim (m : T → ℝ) {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} {D' : κ → T} (hDD' : (gpGramMatrix k (Sum.elim D D')).PosDef)
    (y : ι → ℝ) (y' : κ → ℝ) (t : T) :
    gpPosteriorMean m k (Sum.elim D D') 0 (Sum.elim y y') t =
      gpPosteriorMean (gpPosteriorMean m k D 0 y) (gpPosteriorCov k D 0) D' 0 y' t := by
  have hdiff_elim : Sum.elim y y' - (fun p ↦ m (Sum.elim D D' p)) =
      Sum.elim (y - fun i ↦ m (D i)) (y' - fun j ↦ m (D' j)) := by ext (i | j) <;> rfl
  have hres : ((y' - fun j ↦ m (D' j)) -
      fun j ↦ gpCrossCov k D (D' j) ⬝ᵥ ((gpGramMatrix k D)⁻¹ *ᵥ (y - fun i ↦ m (D i)))) =
        y' - fun j ↦ gpPosteriorMean m k D 0 y (D' j) := by
    ext j; simp only [Pi.sub_apply, gpPosteriorMean_zero_apply]; ring
  rw [gpPosteriorMean_zero_apply, gpPosteriorMean_zero_apply, gpPosteriorMean_zero_apply,
    hdiff_elim, gpCrossCov_sumElim_dotProduct_inv_mulVec hk hDD', hres]; ring

/-- **One-step-ahead GP posterior mean update**: augmenting `(D, y)` with a single observation
`(s, y_new)` where `gpPosteriorCov k D 0 s s > 0` adds
`(gpPosteriorCov k D 0 t s / gpPosteriorCov k D 0 s s) * (y_new - gpPosteriorMean m k D 0 y s)`. -/
theorem gpPosteriorMean_add_single (m : T → ℝ) {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} (hD : (gpGramMatrix k D).PosDef) (y : ι → ℝ) {s : T}
    (hs : 0 < gpPosteriorCov k D 0 s s) (y_new : ℝ) (t : T) :
    gpPosteriorMean m k (Sum.elim D (fun _ : Unit ↦ s)) 0 (Sum.elim y (fun _ ↦ y_new)) t =
      gpPosteriorMean m k D 0 y t + (gpPosteriorCov k D 0 t s / gpPosteriorCov k D 0 s s) *
        (y_new - gpPosteriorMean m k D 0 y s) := by
  rw [gpPosteriorMean_sumElim m hk (posDef_gpGramMatrix_add_single hk hD hs),
    gpPosteriorMean_zero_apply]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, gpCrossCov_apply, Pi.sub_apply, gpGramMatrix_unit_inv,
    gpPosteriorCov_symm hk.symm D 0 s t]
  ring

/-- **Kriging Believer invariance**: hallucinating new observations at `D'` equal to the current
noiseless GP posterior mean leaves the posterior mean identically unchanged everywhere. -/
theorem gpPosteriorMean_krigingBeliever (m : T → ℝ) {k : T → T → ℝ} (hk : IsCovarianceKernel k)
    {D : ι → T} {D' : κ → T} (hDD' : (gpGramMatrix k (Sum.elim D D')).PosDef)
    (y : ι → ℝ) {y' : κ → ℝ} (hy' : y' = fun j ↦ gpPosteriorMean m k D 0 y (D' j)) (t : T) :
    gpPosteriorMean m k (Sum.elim D D') 0 (Sum.elim y y') t = gpPosteriorMean m k D 0 y t := by
  rw [gpPosteriorMean_sumElim m hk hDD', gpPosteriorMean_zero_apply, hy', sub_self,
    Matrix.mulVec_zero, dotProduct_zero, add_zero]

end SequentialConditioning

/-! ### Integrated mean and covariance kernels -/

section IntegratedGP

variable {X U : Type*} [MeasurableSpace U]

/-- The integrated mean function `x ↦ ∫ u, m (x, u) ∂μ` obtained by marginalizing a function
`m : X × U → ℝ` against a measure `μ` on `U`. -/
@[expose] noncomputable def integratedMean (μ : Measure U) (m : X × U → ℝ) (x : X) : ℝ :=
  ∫ u, m (x, u) ∂μ

/-- Definitional expansion of `integratedMean`. -/
theorem integratedMean_def (μ : Measure U) (m : X × U → ℝ) (x : X) :
    integratedMean μ m x = ∫ u, m (x, u) ∂μ := rfl

/-- Pointwise evaluation of `integratedMean`. -/
@[simp, grind =]
theorem integratedMean_apply (μ : Measure U) (m : X × U → ℝ) (x : X) :
    integratedMean μ m x = ∫ u, m (x, u) ∂μ := rfl

/-- The integrated covariance kernel `(x, x') ↦ ∫ u, ∫ u', k (x, u) (x', u') ∂μ ∂μ` obtained by
marginalizing a kernel `k : (X × U) → (X × U) → ℝ` against `μ` in both arguments. -/
@[expose] noncomputable def integratedCov (μ : Measure U) (k : (X × U) → (X × U) → ℝ)
    (x x' : X) : ℝ :=
  ∫ u, ∫ u', k (x, u) (x', u') ∂μ ∂μ

/-- Definitional expansion of `integratedCov`. -/
theorem integratedCov_def (μ : Measure U) (k : (X × U) → (X × U) → ℝ) (x x' : X) :
    integratedCov μ k x x' = ∫ u, ∫ u', k (x, u) (x', u') ∂μ ∂μ := rfl

/-- Pointwise evaluation of `integratedCov`. -/
@[simp, grind =]
theorem integratedCov_apply (μ : Measure U) (k : (X × U) → (X × U) → ℝ) (x x' : X) :
    integratedCov μ k x x' = ∫ u, ∫ u', k (x, u) (x', u') ∂μ ∂μ := rfl

/-- Symmetry of `integratedCov μ k` when `k` is symmetric and `μ`-product-integrable. -/
theorem integratedCov_symm (μ : Measure U) [SFinite μ] {k : (X × U) → (X × U) → ℝ}
    (hsymm : ∀ s t, k s t = k t s) {x x' : X}
    (hprod : Integrable (fun p : U × U ↦ k (x, p.1) (x', p.2)) (μ.prod μ)) :
    integratedCov μ k x x' = integratedCov μ k x' x := by
  rw [integratedCov_def, integratedCov_def, integral_integral_swap hprod]
  exact integral_congr_ae (ae_of_all _ fun u' ↦
    integral_congr_ae (ae_of_all _ fun u ↦ hsymm (x, u) (x', u')))

private theorem kernel_update_step {α : Type*} {Kc : α → α → ℝ} {B : α → ℝ}
    (hSymm : ∀ u v, Kc u v = Kc v u) (m : ℕ) (u : ℕ → α) (v : α) :
    ((∑ a ∈ Finset.range (m + 1), B (Function.update u m v a)) +
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ (Finset.range (m + 1)).erase a,
          Kc (Function.update u m v a) (Function.update u m v b)) =
      ((∑ a ∈ Finset.range m, B (u a)) +
          ∑ a ∈ Finset.range m, ∑ b ∈ (Finset.range m).erase a, Kc (u a) (u b)) +
        B v + 2 * ∑ a ∈ Finset.range m, Kc v (u a) := by
  have hB : ∑ a ∈ Finset.range (m + 1), B (Function.update u m v a) =
      (∑ a ∈ Finset.range m, B (u a)) + B v := by
    rw [Finset.sum_range_succ, Function.update_self]
    exact congrArg (· + B v) (Finset.sum_congr rfl fun a ha ↦ by
      rw [Function.update_of_ne (Finset.mem_range.mp ha).ne])
  have herase_last : (Finset.range (m + 1)).erase m = Finset.range m := by
    ext b; simp only [Finset.mem_erase, Finset.mem_range]; omega
  have hlast : ∑ b ∈ (Finset.range (m + 1)).erase m,
      Kc (Function.update u m v m) (Function.update u m v b) =
        ∑ b ∈ Finset.range m, Kc v (u b) := by
    rw [herase_last, Function.update_self]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hb).ne]
  have hinit : (∑ a ∈ Finset.range m, ∑ b ∈ (Finset.range (m + 1)).erase a,
        Kc (Function.update u m v a) (Function.update u m v b)) =
      (∑ a ∈ Finset.range m, ∑ b ∈ (Finset.range m).erase a, Kc (u a) (u b)) +
        ∑ a ∈ Finset.range m, Kc v (u a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ham : a ≠ m := (Finset.mem_range.mp ha).ne
    have herase_a : (Finset.range (m + 1)).erase a = insert m ((Finset.range m).erase a) := by
      ext b; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
    rw [herase_a, Finset.sum_insert (by simp), Function.update_of_ne ham, Function.update_self,
      hSymm (u a) v, add_comm]
    exact congrArg (· + Kc v (u a)) (Finset.sum_congr rfl fun b hb ↦ by
      rw [Function.update_of_ne (Finset.mem_range.mp (Finset.mem_of_mem_erase hb)).ne])
  rw [hB, Finset.sum_range_succ, hinit, hlast]; ring

private theorem nonneg_linear_quad_of_kernel (μ : Measure U) [IsProbabilityMeasure μ]
    {Kc : U → U → ℝ} {B : U → ℝ} (hSymm : ∀ u v, Kc u v = Kc v u)
    (hB_int : Integrable B μ) (hKc_int : Integrable (Function.uncurry Kc) (μ.prod μ))
    (hpoint : ∀ (n : ℕ) (u : ℕ → U), 0 ≤ (∑ a ∈ Finset.range n, B (u a)) +
      ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, Kc (u a) (u b)) :
    ∀ n : ℕ, ∀ u : ℕ → U, (∀ a ∈ Finset.range n, Integrable (fun v ↦ Kc v (u a)) μ) → ∀ m : ℕ,
      0 ≤ ((∑ a ∈ Finset.range n, B (u a)) +
            ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, Kc (u a) (u b)) +
          (m : ℝ) * (∫ v, B v ∂μ) + 2 * (m : ℝ) * (∑ a ∈ Finset.range n, ∫ v, Kc v (u a) ∂μ) +
          (m : ℝ) * ((m : ℝ) - 1) * (∫ p, Function.uncurry Kc p ∂(μ.prod μ)) := by
  intro n u hu_int m
  induction m generalizing n u with
  | zero => simpa using hpoint n u
  | succ m ih =>
    -- Step 1: Isolate the slice `v ↦ Kc · v` integrability and integrate the linear part `G`.
    have hae_slice : ∀ᵐ v ∂μ, Integrable (fun w ↦ Kc w v) μ :=
      (hKc_int.congr (ae_of_all _ fun p ↦ hSymm p.1 p.2)).prod_right_ae
    let c₀ : ℝ := (∑ a ∈ Finset.range n, B (u a)) +
      ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, Kc (u a) (u b)
    let s₀ : ℝ := ∑ a ∈ Finset.range n, ∫ w, Kc w (u a) ∂μ
    let G : U → ℝ := fun v ↦ (c₀ + B v) + 2 * ∑ a ∈ Finset.range n, Kc v (u a)
    have h1B : Integrable (fun v : U ↦ c₀ + B v) μ := (integrable_const c₀).add hB_int
    have h2K : Integrable (fun v : U ↦ 2 * ∑ a ∈ Finset.range n, Kc v (u a)) μ :=
      (MeasureTheory.integrable_finsetSum _ hu_int).const_mul 2
    have hG_int : Integrable G μ := h1B.add h2K
    have hG_eq : ∫ v, G v ∂μ = c₀ + (∫ v, B v ∂μ) + 2 * s₀ := by
      change (∫ v, (c₀ + B v) + 2 * ∑ a ∈ Finset.range n, Kc v (u a) ∂μ) = _
      rw [integral_add h1B h2K, integral_add (integrable_const c₀) hB_int, integral_const,
        probReal_univ, one_smul, integral_const_mul, MeasureTheory.integral_finsetSum _ hu_int]
    -- Step 2: Apply the induction hypothesis pointwise a.e. after appending `v` at index `n`.
    let c₁ : ℝ := (m : ℝ) * ∫ w, B w ∂μ
    let c₃ : ℝ := (m : ℝ) * ((m : ℝ) - 1) * ∫ p, Function.uncurry Kc p ∂(μ.prod μ)
    let H : U → ℝ := fun v ↦ ((G v + c₁) + 2 * (m : ℝ) * (s₀ + ∫ w, Kc w v ∂μ)) + c₃
    have hH_ae_nonneg : ∀ᵐ v ∂μ, 0 ≤ H v := by
      filter_upwards [hae_slice] with v hv
      have hu'_int : ∀ b ∈ Finset.range (n + 1),
          Integrable (fun w ↦ Kc w (Function.update u n v b)) μ := fun b hb ↦ by
        rcases eq_or_ne b n with rfl | hbn
        · simpa using hv
        · simpa [Function.update_of_ne hbn] using hu_int b
            (Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
              hbn))
      have hstep := ih (n + 1) (Function.update u n v) hu'_int
      have hsum_int : (∑ b ∈ Finset.range (n + 1), ∫ w, Kc w (Function.update u n v b) ∂μ) =
          s₀ + ∫ w, Kc w v ∂μ := by
        rw [Finset.sum_range_succ, Function.update_self]
        exact congrArg (· + ∫ w, Kc w v ∂μ) (Finset.sum_congr rfl fun a ha ↦ by
          rw [Function.update_of_ne (Finset.mem_range.mp ha).ne])
      rw [kernel_update_step hSymm n u v, hsum_int] at hstep
      dsimp only [H, G, c₀, c₁, c₃]; linarith
    -- Step 3: Integrate `H ≥ 0` over `μ` to recover the quadratic polynomial at `m + 1`.
    have hKv_int : Integrable (fun v ↦ ∫ w, Kc w v ∂μ) μ := hKc_int.integral_prod_right
    have hKv_eq : ∫ v, (∫ w, Kc w v ∂μ) ∂μ = ∫ p, Function.uncurry Kc p ∂(μ.prod μ) := by
      rw [integral_prod _ hKc_int]
      exact integral_congr_ae (ae_of_all _ fun v ↦
        integral_congr_ae (ae_of_all _ fun w ↦ hSymm w v))
    have h0 : 0 ≤ ∫ v, H v ∂μ := integral_nonneg_of_ae hH_ae_nonneg
    have hG1 : Integrable (fun v ↦ G v + c₁) μ := hG_int.add (integrable_const c₁)
    have hsKv : Integrable (fun v ↦ s₀ + ∫ w, Kc w v ∂μ) μ := (integrable_const s₀).add hKv_int
    have hc2 : Integrable (fun v ↦ 2 * (m : ℝ) * (s₀ + ∫ w, Kc w v ∂μ)) μ := hsKv.const_mul _
    have hG12 : Integrable (fun v ↦ (G v + c₁) + 2 * (m : ℝ) * (s₀ + ∫ w, Kc w v ∂μ)) μ :=
      hG1.add hc2
    have hH_val : ∫ v, H v ∂μ = c₀ + ((m + 1 : ℕ) : ℝ) * (∫ v, B v ∂μ) +
        2 * ((m + 1 : ℕ) : ℝ) * s₀ +
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * (∫ p, Function.uncurry Kc p ∂(μ.prod μ)) := by
      change (∫ v, ((G v + c₁) + 2 * (m : ℝ) * (s₀ + ∫ w, Kc w v ∂μ)) + c₃ ∂μ) = _
      rw [integral_add hG12 (integrable_const c₃), integral_add hG1 hc2,
        integral_add hG_int (integrable_const c₁), hG_eq, integral_const, integral_const,
        integral_const_mul, integral_add (integrable_const s₀) hKv_int, integral_const, hKv_eq,
        probReal_univ, one_smul, Nat.cast_add, Nat.cast_one]
      dsimp only [c₁, c₃]; ring
    linarith

/-- **Positive semidefiniteness of the integrated covariance kernel**: marginalizing a covariance
kernel `k` on `X × U` against a probability measure `μ` on `U` yields a covariance kernel on `X`,
provided the diagonal sections `u ↦ k (x, u) (x, u)` are `μ`-integrable and the pair sections
`(u, u') ↦ k (x, u) (x', u')` are `(μ.prod μ)`-integrable. -/
theorem isCovarianceKernel_integratedCov (μ : Measure U) [IsProbabilityMeasure μ]
    {k : (X × U) → (X × U) → ℝ} (hk : IsCovarianceKernel k)
    (hdiag : ∀ x, Integrable (fun u ↦ k (x, u) (x, u)) μ)
    (hprod : ∀ x x', Integrable (fun p : U × U ↦ k (x, p.1) (x', p.2)) (μ.prod μ)) :
    IsCovarianceKernel (integratedCov μ k) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using integratedCov_symm μ hk.symm (hprod j.val i.val)) fun c ↦ ?_
  -- Step 1: Express the quadratic form `Q` as `∫ Kc ∂(μ × μ)` and bound `Kc u u` by `B u`.
  let Q : ℝ := star c ⬝ᵥ ((Matrix.of fun i j : I ↦ integratedCov μ k i.val j.val) *ᵥ c)
  change 0 ≤ Q
  let Kc : U → U → ℝ := fun u u' ↦ ∑ i : I, ∑ j : I, c i * (k (i.val, u) (j.val, u') * c j)
  let B : U → ℝ := fun u ↦
    ∑ i : I, ∑ j : I, |c i * c j| * ((k (i.val, u) (i.val, u) + k (j.val, u) (j.val, u)) / 2)
  have hSymm : ∀ u v, Kc u v = Kc v u := fun u v ↦ by
    dsimp only [Kc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hk.symm (i.val, u) (j.val, v)]; ring
  have hB_int : Integrable B μ :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      (((hdiag i.val).add (hdiag j.val)).div_const 2).const_mul _
  have hKc_int : Integrable (Function.uncurry Kc) (μ.prod μ) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦
        ((hprod i.val j.val).mul_const (c j)).const_mul (c i)
  have hKc_integral : ∫ p, Function.uncurry Kc p ∂(μ.prod μ) = Q := by
    simp only [Function.uncurry, Kc]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦
        ((hprod i.val j.val).mul_const (c j)).const_mul (c i)]
    have hterm (i : I) : ∫ p, (∑ j : I, c i * (k (i.val, p.1) (j.val, p.2) * c j)) ∂(μ.prod μ) =
        c i * ∑ j : I, integratedCov μ k i.val j.val * c j := by
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
        ((hprod i.val j.val).mul_const (c j)).const_mul (c i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, integral_mul_const, integral_prod _ (hprod i.val j.val),
          integratedCov_def]
    simp only [hterm, Q, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      integratedCov_apply]
  have hdiag_le : ∀ u : U, Kc u u ≤ B u := fun u ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have hcs := hk.abs_le_sqrt_mul_sqrt (i.val, u) (j.val, u)
      have ham := two_mul_le_add_sq (√(k (i.val, u) (i.val, u))) (√(k (j.val, u) (j.val, u)))
      rw [Real.sq_sqrt (hk.diag_nonneg _), Real.sq_sqrt (hk.diag_nonneg _)] at ham
      have hk_le : |k (i.val, u) (j.val, u)| ≤
          (k (i.val, u) (i.val, u) + k (j.val, u) (j.val, u)) / 2 := by
        linarith
      exact ((show c i * (k (i.val, u) (j.val, u) * c j) ≤ |c i * c j| * |k (i.val, u)
          (j.val, u)| by
        rw [show c i * (k (i.val, u) (j.val, u) * c j) =
            (c i * c j) * k (i.val, u) (j.val, u) by ring,
          ← abs_mul]
        exact le_abs_self _).trans (mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)))
  -- Step 2: Obtain the finite-point lower bound on `B` plus off-diagonal `Kc` sums.
  have hpoint : ∀ (n : ℕ) (u : ℕ → U),
      0 ≤ (∑ a ∈ Finset.range n, B (u a)) +
        ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, Kc (u a) (u b) := fun n u ↦ by
    have hpsd_u : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, Kc (u a) (u b) := by
      let f : Fin n × I → X × U := fun p ↦ (p.2.val, u p.1)
      let w : Fin n × I → ℝ := fun p ↦ c p.2
      have hq := (gpGramMatrix_posSemidef hk f).dotProduct_mulVec_nonneg w
      have heq : star w ⬝ᵥ (gpGramMatrix k f *ᵥ w) = ∑ a : Fin n, ∑ b : Fin n, Kc (u a) (u b) := by
        simp only [dotProduct, Matrix.mulVec, gpGramMatrix_apply, Pi.star_apply, star_trivial,
          w, f, Kc, Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_).trans
          (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm)
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
      exact heq ▸ hq
    have hinner_eq (a : Fin n) := Fin.sum_univ_eq_sum_range (fun b ↦ Kc (u a) (u b)) n
    simp_rw [hinner_eq, Fin.sum_univ_eq_sum_range (fun a ↦ ∑ b ∈ Finset.range n, Kc (u a) (u b)) n]
      at hpsd_u
    have hsplit : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, Kc (u a) (u b) =
        (∑ a ∈ Finset.range n, Kc (u a) (u a)) +
          ∑ a ∈ Finset.range n, ∑ b ∈ (Finset.range n).erase a, Kc (u a) (u b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha ↦
        (Finset.add_sum_erase (Finset.range n) (fun b ↦ Kc (u a) (u b)) ha).symm
    have hle : ∑ a ∈ Finset.range n, Kc (u a) (u a) ≤ ∑ a ∈ Finset.range n, B (u a) :=
      Finset.sum_le_sum fun a _ ↦ hdiag_le (u a)
    linarith
  -- Step 3: Rule out `Q < 0` by evaluating `nonneg_linear_quad_of_kernel` for large `m`.
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure μ
  by_contra hneg
  push Not at hneg
  set D : ℝ := ∫ v, B v ∂μ
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (D / (-Q) + 2))
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hstep : D < ((m : ℝ) - 1) * (-Q) :=
    (div_lt_iff₀ (neg_pos.mpr hneg)).mp (by linarith [lt_of_le_of_lt (le_max_right _ _) hm])
  have hcontr : 0 ≤ (m : ℝ) * D + (m : ℝ) * ((m : ℝ) - 1) * Q := by
    simpa [hKc_integral, D] using nonneg_linear_quad_of_kernel μ hSymm hB_int hKc_int hpoint 0
      (fun _ ↦ u₀) (by simp) m
  have hmpos_r : (0 : ℝ) < m := lt_trans zero_lt_one hm1
  nlinarith [hmpos_r]

section IntegratedOneStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-step-ahead integrated covariance update**: adding a single observation at `s : X × U`
with `gpPosteriorCov k D 0 s s > 0` subtracts
`(∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ) * (∫ u', gpPosteriorCov k D 0 (x', u') s ∂μ) /
  gpPosteriorCov k D 0 s s` from the integrated posterior covariance. -/
theorem integratedCov_add_single (μ : Measure U) [SFinite μ] {k : (X × U) → (X × U) → ℝ}
    (hk : IsCovarianceKernel k) {D : ι → X × U} (hD : (gpGramMatrix k D).PosDef)
    {s : X × U} (hs : 0 < gpPosteriorCov k D 0 s s) (x x' : X)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov k D 0 (x, p.1) (x', p.2)) (μ.prod μ))
    (hc1 : Integrable (fun u ↦ gpPosteriorCov k D 0 (x, u) s) μ)
    (hc2 : Integrable (fun u' ↦ gpPosteriorCov k D 0 (x', u') s) μ) :
    integratedCov μ (gpPosteriorCov k (Sum.elim D (fun _ : Unit ↦ s)) 0) x x' =
      integratedCov μ (gpPosteriorCov k D 0) x x' -
        (∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ) * (∫ u', gpPosteriorCov k D 0 (x', u') s ∂μ) /
          gpPosteriorCov k D 0 s s := by
  rw [integratedCov_def, integratedCov_def]
  have hinner_ae : ∀ᵐ u ∂μ,
      (∫ u', gpPosteriorCov k (Sum.elim D (fun _ : Unit ↦ s)) 0 (x, u) (x', u') ∂μ) =
        (∫ u', gpPosteriorCov k D 0 (x, u) (x', u') ∂μ) -
          (gpPosteriorCov k D 0 (x, u) s / gpPosteriorCov k D 0 s s) *
            (∫ u', gpPosteriorCov k D 0 (x', u') s ∂μ) := by
    filter_upwards [hprod.prod_right_ae] with u hu
    have hpt : (fun u' ↦ gpPosteriorCov k (Sum.elim D (fun _ : Unit ↦ s)) 0 (x, u) (x', u')) =
        fun u' ↦ gpPosteriorCov k D 0 (x, u) (x', u') -
          (gpPosteriorCov k D 0 (x, u) s / gpPosteriorCov k D 0 s s) *
            gpPosteriorCov k D 0 (x', u') s :=
      funext fun u' ↦ by rw [gpPosteriorCov_add_single hk hD hs]; ring
    rw [hpt, integral_sub hu (hc2.const_mul _), integral_const_mul]
  rw [integral_congr_ae hinner_ae,
    integral_sub hprod.integral_prod_left ((hc1.div_const _).mul_const _),
    integral_mul_const, integral_div]
  ring

/-- **One-step-ahead integrated mean update**: adding a single observation `(s, y_new)` with
`gpPosteriorCov k D 0 s s > 0` updates the integrated posterior mean linearly in the innovation
`y_new - gpPosteriorMean m k D 0 y s`. -/
theorem integratedMean_add_single (μ : Measure U) (m : X × U → ℝ) {k : (X × U) → (X × U) → ℝ}
    (hk : IsCovarianceKernel k) {D : ι → X × U} (hD : (gpGramMatrix k D).PosDef)
    (y : ι → ℝ) {s : X × U} (hs : 0 < gpPosteriorCov k D 0 s s) (y_new : ℝ) (x : X)
    (hm_int : Integrable (fun u ↦ gpPosteriorMean m k D 0 y (x, u)) μ)
    (hc_int : Integrable (fun u ↦ gpPosteriorCov k D 0 (x, u) s) μ) :
    integratedMean μ
        (gpPosteriorMean m k (Sum.elim D (fun _ : Unit ↦ s)) 0 (Sum.elim y (fun _ ↦ y_new))) x =
      integratedMean μ (gpPosteriorMean m k D 0 y) x +
        ((∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ) / gpPosteriorCov k D 0 s s) *
          (y_new - gpPosteriorMean m k D 0 y s) := by
  rw [integratedMean_def, integratedMean_def, show
    (fun u ↦ gpPosteriorMean m k (Sum.elim D (fun _ : Unit ↦ s)) 0 (Sum.elim y (fun _ ↦ y_new))
      (x, u)) = fun u ↦ gpPosteriorMean m k D 0 y (x, u) +
        (gpPosteriorCov k D 0 (x, u) s / gpPosteriorCov k D 0 s s) *
          (y_new - gpPosteriorMean m k D 0 y s) from
    funext fun u ↦ gpPosteriorMean_add_single m hk hD y hs y_new (x, u),
    integral_add hm_int ((hc_int.div_const _).mul_const _), integral_mul_const, integral_div]

/-- **Predictive Gaussian law of the updated integrated mean**: when the new observation `y_new`
is drawn from its GP predictive marginal `gaussianReal (m_t s) (k_t s s).toNNReal` with
`k_t s s > 0`, the updated integrated posterior mean at `x` has law
`gaussianReal (integratedMean μ m_t x) ((c_Z x / √(k_t s s)) ^ 2).toNNReal`. -/
theorem map_integratedMean_add_single_gaussianReal (μ : Measure U) (m : X × U → ℝ)
    {k : (X × U) → (X × U) → ℝ} (hk : IsCovarianceKernel k) {D : ι → X × U}
    (hD : (gpGramMatrix k D).PosDef) (y : ι → ℝ) {s : X × U}
    (hs : 0 < gpPosteriorCov k D 0 s s) (x : X)
    (hm_int : Integrable (fun u ↦ gpPosteriorMean m k D 0 y (x, u)) μ)
    (hc_int : Integrable (fun u ↦ gpPosteriorCov k D 0 (x, u) s) μ) :
    (gaussianReal (gpPosteriorMean m k D 0 y s) (Real.toNNReal (gpPosteriorCov k D 0 s s))).map
        (fun y_new ↦ integratedMean μ
          (gpPosteriorMean m k (Sum.elim D (fun _ : Unit ↦ s)) 0
            (Sum.elim y (fun _ ↦ y_new))) x) =
      gaussianReal (integratedMean μ (gpPosteriorMean m k D 0 y) x)
        (Real.toNNReal
          (((∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ) /
            Real.sqrt (gpPosteriorCov k D 0 s s)) ^ 2)) := by
  set μZ : ℝ := integratedMean μ (gpPosteriorMean m k D 0 y) x
  set ms : ℝ := gpPosteriorMean m k D 0 y s
  set vs : ℝ := gpPosteriorCov k D 0 s s
  set cZ : ℝ := ∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ
  set a : ℝ := cZ / vs
  have hfun : (fun y_new ↦ integratedMean μ
      (gpPosteriorMean m k (Sum.elim D (fun _ : Unit ↦ s)) 0 (Sum.elim y (fun _ ↦ y_new))) x) =
      (fun z ↦ μZ + z) ∘ (fun z ↦ a * z) ∘ (fun y_new ↦ y_new - ms) :=
    funext fun y_new ↦ integratedMean_add_single μ m hk hD y hs y_new x hm_int hc_int
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_sub_const, sub_self, gaussianReal_map_const_mul, mul_zero,
    gaussianReal_map_const_add, zero_add]
  congr 1; ext
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal vs hs.le, Real.coe_toNNReal _ (sq_nonneg _)]
  dsimp only [a]; rw [div_pow, div_pow, Real.sq_sqrt hs.le]; field_simp [hs.ne']

/-- **Variance conservation for the one-step-ahead integrated GP**: the variance of the one-step
integrated mean update plus the updated integrated posterior variance equals the current
integrated posterior variance. -/
theorem integratedCov_add_single_variance_conservation (μ : Measure U) [SFinite μ]
    {k : (X × U) → (X × U) → ℝ} (hk : IsCovarianceKernel k) {D : ι → X × U}
    (hD : (gpGramMatrix k D).PosDef) {s : X × U} (hs : 0 < gpPosteriorCov k D 0 s s) (x : X)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov k D 0 (x, p.1) (x, p.2)) (μ.prod μ))
    (hc : Integrable (fun u ↦ gpPosteriorCov k D 0 (x, u) s) μ) :
    ((∫ u, gpPosteriorCov k D 0 (x, u) s ∂μ) / Real.sqrt (gpPosteriorCov k D 0 s s)) ^ 2 +
        integratedCov μ (gpPosteriorCov k (Sum.elim D (fun _ : Unit ↦ s)) 0) x x =
      integratedCov μ (gpPosteriorCov k D 0) x x := by
  rw [integratedCov_add_single μ hk hD hs x x hprod hc hc, div_pow, Real.sq_sqrt hs.le, sq]
  ring

end IntegratedOneStep

end IntegratedGP

end ProbabilityTheory
