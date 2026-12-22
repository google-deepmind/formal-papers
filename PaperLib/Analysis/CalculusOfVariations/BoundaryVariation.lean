/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.IdentityPerturbation
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Tangential Divergence and Hypersurface Boundary-Integral Shape Variations

This module develops arbitrary-dimensional tangential divergence and hypersurface patch boundary
shape differentiation on `EuclideanSpace ℝ (Fin d)`:

1. **Tangential divergence in arbitrary dimension**: `PaperLib.Calculus.tangentialDivergence`,
   linearity and scaling rules, evaluation on the identity field
   ($\mathrm{div}_\Gamma(\mathrm{id}) = d - 1$),
   trace representation over any orthonormal basis of the tangent hyperplane
   $(\mathbb{R}\nu)^\perp$, and the planar unit-tangent inner-product formula
   $\mathrm{div}_\Gamma V_0(x) = \langle DV_0(x)\tau, \tau \rangle$.
2. **Hypersurface patch boundary-integral variation**: first-order derivative of the tangential
   $(d - 1)$-dimensional Jacobian `normDet` along `Calculus.identityPerturb`, and the general
   $d$-dimensional boundary-integral shape derivative
   `PaperLib.Calculus.hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero`.

## Main declarations

* `PaperLib.Calculus.tangentialDivergence`, `PaperLib.Calculus.tangentialDivergence_def`,
  `PaperLib.Calculus.tangentialDivergence_apply`, `PaperLib.Calculus.tangentialDivergence_zero`,
  `PaperLib.Calculus.tangentialDivergence_add`,
  `PaperLib.Calculus.tangentialDivergence_smul_const`,
  `PaperLib.Calculus.tangentialDivergence_id`,
  `PaperLib.Calculus.tangentialDivergence_eq_sum_orthonormalBasis`,
  `PaperLib.Calculus.tangentialDivergence_fin_two_eq_inner`.
* `PaperLib.Calculus.hasDerivAt_normDet_id_add_smul_comp_zero`,
  `PaperLib.Calculus.hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero`.

## References

* Shafeequdheen P, Jyotiranjan Nayak, Vijayakrishna Rowthu, *Shape Gradient Based Non-Parametric
  Mumford-Shah Segmentation Without Level Sets*, arXiv:2505.01791 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bornology Calculus Filter Function MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.Calculus

/-! ### Section 1: Tangential divergence in arbitrary dimension -/

section TangentialDivergence

variable {d : ℕ}

/-- Tangential divergence $\mathrm{div}_\Gamma V_0(x) = \mathrm{div}\,V_0(x) -
\langle DV_0(x)\,n(x), n(x) \rangle$ on $\mathbb{R}^d$. -/
def tangentialDivergence (nField V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MeasureTheory.fderivDivergence V₀ x - ⟪fderiv ℝ V₀ x (nField x), nField x⟫_ℝ

/-- Function-level formula for `PaperLib.Calculus.tangentialDivergence`. -/
theorem tangentialDivergence_def (nField V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tangentialDivergence nField V₀ = fun x ↦
      MeasureTheory.fderivDivergence V₀ x - ⟪fderiv ℝ V₀ x (nField x), nField x⟫_ℝ := by rfl

/-- Pointwise evaluation of `PaperLib.Calculus.tangentialDivergence`. -/
@[simp, grind =] theorem tangentialDivergence_apply
    (nField V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tangentialDivergence nField V₀ x =
      MeasureTheory.fderivDivergence V₀ x - ⟪fderiv ℝ V₀ x (nField x), nField x⟫_ℝ := by rfl

/-- The tangential divergence of the zero vector field vanishes identically. -/
@[simp] theorem tangentialDivergence_zero
    (nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    tangentialDivergence nField 0 = 0 := by ext x; simp [MeasureTheory.fderivDivergence_apply]

/-- Additivity of `PaperLib.Calculus.tangentialDivergence` for differentiable vector fields. -/
theorem tangentialDivergence_add (nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x) :
    tangentialDivergence nField (V₁ + V₂) x =
      tangentialDivergence nField V₁ x + tangentialDivergence nField V₂ x := by
  have hdiv : MeasureTheory.fderivDivergence (V₁ + V₂) x =
      MeasureTheory.fderivDivergence V₁ x + MeasureTheory.fderivDivergence V₂ x := by
    simp only [MeasureTheory.fderivDivergence_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd := fderiv_add (pj.differentiableAt.comp x hV₁) (pj.differentiableAt.comp x hV₂)
    exact congrArg (· (EuclideanSpace.single j 1)) hd
  rw [tangentialDivergence_apply, tangentialDivergence_apply, tangentialDivergence_apply,
    hdiv, fderiv_add hV₁ hV₂]
  have happ : (fderiv ℝ V₁ x + fderiv ℝ V₂ x) (nField x) =
      fderiv ℝ V₁ x (nField x) + fderiv ℝ V₂ x (nField x) := rfl
  rw [happ, inner_add_left]; ring

/-- Constant scalar multiplication rule for `PaperLib.Calculus.tangentialDivergence`. -/
theorem tangentialDivergence_smul_const
    (nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    tangentialDivergence nField (c • V₀) x = c * tangentialDivergence nField V₀ x := by
  have hdiv : MeasureTheory.fderivDivergence (c • V₀) x =
      c * MeasureTheory.fderivDivergence V₀ x := by
    simp only [MeasureTheory.fderivDivergence_apply, Pi.smul_apply, PiLp.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change fderiv ℝ (c • fun y ↦ V₀ y j) x (EuclideanSpace.single j 1) = _
    rw [fderiv_const_smul_field]; rfl
  rw [tangentialDivergence_apply, tangentialDivergence_apply, hdiv, fderiv_const_smul_field]
  have happ : ((c • fderiv ℝ V₀) x) (nField x) = c • fderiv ℝ V₀ x (nField x) := rfl
  rw [happ, real_inner_smul_left]; ring

/-- At any point where $\|n(x)\| = 1$, $\mathrm{div}_\Gamma(\mathrm{id})(x) = d - 1$. -/
theorem tangentialDivergence_id (nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hn : ‖nField x‖ = 1) :
    tangentialDivergence nField id x = (d : ℝ) - 1 := by
  have hid : MeasureTheory.fderivDivergence (id : EuclideanSpace ℝ (Fin d) → _) x = (d : ℝ) :=
    MeasureTheory.fderivDivergence_id x
  rw [tangentialDivergence_apply, hid, fderiv_id, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, hn, one_pow]

private def extendTangentOrthonormalBasis {ι : Type*} [Fintype ι]
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (b : OrthonormalBasis ι ℝ ↥(Submodule.span ℝ {ν})ᗮ) :
    OrthonormalBasis (Option ι) ℝ (EuclideanSpace ℝ (Fin d)) := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ {ν}
  let v : Option ι → EuclideanSpace ℝ (Fin d) := fun o ↦
    match o with | none => ν | some i => (b i : EuclideanSpace ℝ (Fin d))
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro o₁ o₂; cases o₁ <;> cases o₂
    · simp [v, hν]
    · simp only [v, reduceCtorEq, ↓reduceIte]; rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b _).property
    · simp only [v, reduceCtorEq, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b _).property
    · simp only [v, Option.some.injEq]
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal _ _
  refine OrthonormalBasis.mk hon (top_le_iff.mpr ?_)
  ext y; simp only [Submodule.mem_top, iff_true]
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Kᗮ
  have hy_decomp : y = K.starProjection y + K'.starProjection y := by
    rw [show K'.starProjection y = Kᗮ.starProjection y from rfl,
      Submodule.starProjection_orthogonal_val, add_sub_cancel]
  rw [hy_decomp]; refine Submodule.add_mem _ ?_ ?_
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem K y)
    rw [← hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨none, rfl⟩)
  · let w : ↥K' := ⟨K'.starProjection y, Submodule.starProjection_apply_mem K' y⟩
    have hcoe : K'.starProjection y = ∑ i : ι, b.repr w i • (b i : EuclideanSpace ℝ (Fin d)) := by
      simpa [w] using congrArg (Subtype.val : ↥K' → EuclideanSpace ℝ (Fin d)) (b.sum_repr w).symm
    rw [hcoe]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)

private lemma trace_sub_inner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (b : OrthonormalBasis ι ℝ ↥(Submodule.span ℝ {ν})ᗮ) :
    L.trace ℝ (EuclideanSpace ℝ (Fin d)) - ⟪L ν, ν⟫_ℝ =
      ∑ i : ι, ⟪L (b i), (b i : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  let bExt := extendTangentOrthonormalBasis hν b
  have htr := LinearMap.trace_eq_sum_inner L bExt
  rw [Fintype.sum_option] at htr
  have hnone : bExt none = ν := by simp [bExt, extendTangentOrthonormalBasis]
  have hsome : ∀ i : ι, bExt (some i) = (b i : EuclideanSpace ℝ (Fin d)) := fun i ↦ by
    simp [bExt, extendTangentOrthonormalBasis]
  simp only [hnone, hsome] at htr; rw [htr, real_inner_comm ν (L ν)]
  linarith [show (∑ i : ι, ⟪(b i : EuclideanSpace ℝ (Fin d)), L (b i)⟫_ℝ) =
    ∑ i : ι, ⟪L (b i), (b i : EuclideanSpace ℝ (Fin d))⟫_ℝ from
      Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _]

private lemma fderivDivergence_eq_linearMap_trace
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hV₀ : DifferentiableAt ℝ V₀ x) :
    MeasureTheory.fderivDivergence V₀ x =
      (fderiv ℝ V₀ x).toLinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [← trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hV₀]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (fderiv ℝ V₀ x).toLinearMap]
  refine congrArg Matrix.trace (Matrix.ext fun i j ↦ ?_)
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ V₀ x)
  have hA : (fderiv ℝ V₀ x : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
    congrArg DFunLike.coe ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ V₀ x)).symm
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, hA, b,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hsingle : EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Pi.single_apply, PiLp.single_apply]
  rw [hsingle, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single]; simp [A]

/-- **Orthonormal tangent-subspace trace formula** for `PaperLib.Calculus.tangentialDivergence`. -/
theorem tangentialDivergence_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hV₀ : DifferentiableAt ℝ V₀ x) (hn : ‖nField x‖ = 1)
    (b : OrthonormalBasis ι ℝ ↥(Submodule.span ℝ {nField x})ᗮ) :
    tangentialDivergence nField V₀ x =
      ∑ i : ι, ⟪fderiv ℝ V₀ x (b i), (b i : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  rw [tangentialDivergence_apply, fderivDivergence_eq_linearMap_trace hV₀]
  exact trace_sub_inner_eq_sum_orthonormalBasis (fderiv ℝ V₀ x).toLinearMap hn b

/-- **Planar unit-tangent formula**:
$\mathrm{div}_\Gamma V_0(x) = \langle DV_0(x)\,\tau,\tau\rangle$ for orthogonal unit vectors
$\tau, n(x) \in \mathbb{R}^2$. -/
theorem tangentialDivergence_fin_two_eq_inner
    (nField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {V₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x τ : EuclideanSpace ℝ (Fin 2)}
    (hV₀ : DifferentiableAt ℝ V₀ x) (hτ : ‖τ‖ = 1) (hn : ‖nField x‖ = 1)
    (horth : ⟪τ, nField x⟫_ℝ = 0) :
    tangentialDivergence nField V₀ x = ⟪fderiv ℝ V₀ x τ, τ⟫_ℝ := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {nField x}
  have hn_ne : nField x ≠ 0 := by intro h0; simp [h0] at hn
  have hfin_orth : finrank ℝ ↥Kᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hn_ne] at hsum; omega
  let τSub : ↥Kᗮ := ⟨τ, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth⟩
  have hon : Orthonormal ℝ (fun _ : Unit ↦ τSub) := by
    rw [orthonormal_iff_ite]; intro _ _; simp [τSub, hτ]
  let b : OrthonormalBasis Unit ℝ ↥Kᗮ := OrthonormalBasis.mk hon
    (top_le_iff.mpr (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hfin_orth])))
  rw [tangentialDivergence_eq_sum_orthonormalBasis nField hV₀ hn b, Fintype.sum_unique]
  simp [b, τSub]

end TangentialDivergence

/-! ### Section 2: General $d$-dimensional hypersurface patch boundary-integral variation -/

section HypersurfacePatchVariation

open scoped Matrix.Norms.Operator

variable {d : ℕ}

private lemma hasDerivAt_det_quadratic {n : Type*} [Fintype n] [DecidableEq n]
    (G₀ G₁ G₂ : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (G₀ + τ • G₁ + (τ ^ 2) • G₂).det)
      (Matrix.trace ((G₀ + t • G₁ + (t ^ 2) • G₂).adjugate * (G₁ + (2 * t) • G₂))) t := by
  let Gm : ℝ → Matrix n n ℝ := fun τ ↦ G₀ + τ • G₁ + (τ ^ 2) • G₂
  have hGm : HasDerivAt Gm (G₁ + (2 * t) • G₂) t := by
    have hsum := (((hasDerivAt_id t).smul_const G₁).const_add G₀).add
      ((hasDerivAt_pow 2 t).smul_const G₂)
    have hfn : ((fun x ↦ G₀ + id x • G₁) + fun y ↦ y ^ 2 • G₂) = Gm := rfl
    exact (hsum.congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (congrFun hfn τ).symm)
  have hc := ((Matrix.differentiable_det (Gm t)).hasFDerivAt).comp_hasDerivAt t hGm
  exact (hc.congr_deriv (Matrix.fderiv_det_apply_adjugate (Gm t)
    (G₁ + (2 * t) • G₂))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- **Tangential `normDet` derivative at $t = 0$**:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \mathrm{normDet}((I + t L) \circ B) =
(\mathrm{tr}(L) - \langle L\nu, \nu \rangle)\,\mathrm{normDet}(B)$. -/
theorem hasDerivAt_normDet_id_add_smul_comp_zero (hd : 1 ≤ d)
    {B : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (horth : ∀ w : EuclideanSpace ℝ (Fin (d - 1)), ⟪B w, ν⟫_ℝ = 0)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun t : ℝ ↦ (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + t • L).comp
        B).toLinearMap).normDet)
      ((L.toLinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) - ⟪L ν, ν⟫_ℝ) *
        B.toLinearMap.normDet) 0 := by
  let U_sp := EuclideanSpace ℝ (Fin (d - 1)); let E_sp := EuclideanSpace ℝ (Fin d)
  let K : Submodule ℝ E_sp := Submodule.span ℝ {ν}
  have hmem : ∀ w : U_sp, B w ∈ Kᗮ := fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (horth w)
  let B₀ : U_sp →ₗ[ℝ] ↥Kᗮ := B.toLinearMap.codRestrict Kᗮ hmem
  have hν_ne : ν ≠ 0 := by intro h0; simp [h0] at hν
  have hfin_W : finrank ℝ ↥Kᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hν_ne] at hsum; omega
  let b : OrthonormalBasis (Fin (d - 1)) ℝ ↥Kᗮ :=
    (stdOrthonormalBasis ℝ ↥Kᗮ).reindex (finCongr hfin_W)
  let ι_t : ℝ → ↥Kᗮ →ₗ[ℝ] E_sp := fun t ↦ (LinearMap.id + t • L.toLinearMap) ∘ₗ Kᗮ.subtype
  have hfactor : ∀ t : ℝ,
      (((ContinuousLinearMap.id ℝ E_sp + t • L).comp B).toLinearMap).normDet =
        (ι_t t).normDet * B.toLinearMap.normDet := fun t ↦ by
    have hcomp : ((ContinuousLinearMap.id ℝ E_sp + t • L).comp B).toLinearMap =
        (ι_t t) ∘ₗ B₀ := by ext w; rfl
    rw [hcomp, LinearMap.normDet_comp_of_finrank_eq B₀ (ι_t t)
      (by rw [finrank_euclideanSpace_fin, hfin_W]), LinearMap.normDet_codRestrict hmem]
  let M₁ : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
    Matrix.of fun i j ↦ ⟪L (b i), (b j : E_sp)⟫_ℝ + ⟪(b i : E_sp), L (b j)⟫_ℝ
  let M₂ : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Matrix.of fun i j ↦ ⟪L (b i), L (b j)⟫_ℝ
  let G : ℝ → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun t ↦ 1 + t • M₁ + (t ^ 2) • M₂
  have hgram : ∀ t : ℝ, ((ι_t t).normDet) ^ 2 = (G t).det := fun t ↦ by
    have h1 := (ι_t t).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1; rw [h1]; congr 1; ext i j
    have hij : ⟪(b i : E_sp), (b j : E_sp)⟫_ℝ = (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) i j := by
      simpa [Submodule.coe_inner, Matrix.one_apply] using orthonormal_iff_ite.mp b.orthonormal i j
    simp only [Matrix.gram_apply, ι_t, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      G, M₁, M₂, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hij]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  have hG_zero : G 0 = 1 := by simp [G]
  have hdet_deriv : HasDerivAt (fun t : ℝ ↦ (G t).det) M₁.trace 0 := by
    simpa [G] using hasDerivAt_det_quadratic (1 : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ) M₁ M₂ 0
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ √((G t).det)) (M₁.trace / 2) 0 := by
    have h := hdet_deriv.sqrt (by rw [hG_zero, Matrix.det_one]; exact one_ne_zero)
    rwa [hG_zero, Matrix.det_one, Real.sqrt_one, mul_one] at h
  have htrace_M₁ : M₁.trace / 2 = L.toLinearMap.trace ℝ E_sp - ⟪L ν, ν⟫_ℝ := by
    rw [Matrix.trace]
    have hdiag : (∑ i : Fin (d - 1), M₁.diag i) =
        2 * ∑ i : Fin (d - 1), ⟪L (b i), (b i : E_sp)⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, M₁, Matrix.of_apply]
      rw [real_inner_comm (b i : E_sp) (L (b i))]; ring
    rw [hdiag, mul_div_cancel_left₀ _ two_ne_zero]
    exact (trace_sub_inner_eq_sum_orthonormalBasis L.toLinearMap hν b).symm
  have hι_deriv : HasDerivAt (fun t : ℝ ↦ (ι_t t).normDet)
      (L.toLinearMap.trace ℝ E_sp - ⟪L ν, ν⟫_ℝ) 0 := by
    rw [← htrace_M₁]
    exact hsqrt_deriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only; rw [← hgram t, Real.sqrt_sq (ι_t t).normDet_nonneg])
  exact (hι_deriv.mul_const B.toLinearMap.normDet).congr_of_eventuallyEq
    (Eventually.of_forall hfactor)

/-- **General $d$-dimensional hypersurface patch boundary-integral variation**:
differentiating $\int_{F_t(\Phi(s))}\varphi\,d\mathcal{H}^{d-1}_{\mathrm{E}}$ at $t=0$ yields
$\int_{\Phi(s)} (\langle \nabla\varphi, V_0 \rangle + \varphi\,\mathrm{div}_\Gamma V_0)
\,d\mathcal{H}^{d-1}_{\mathrm{E}}$. -/
theorem hasDerivAt_hypersurfacePatchIntegral_identityPerturb_zero (hd : 1 ≤ d)
    {s U : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hs_meas : MeasurableSet s) (hs_bdd : IsBounded s)
    (hU_open : IsOpen U) (hsU : closure s ⊆ U)
    {Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)}
    (hΦ_cd : ContDiffOn ℝ 1 Φ U) (hΦ_inj : InjOn Φ (closure s))
    (hΦ_fderiv_inj : ∀ u ∈ closure s, Injective (fderiv ℝ Φ u))
    {nField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hn : ∀ u ∈ s, ‖nField (Φ u)‖ = 1 ∧
      ∀ w : EuclideanSpace ℝ (Fin (d - 1)), ⟪fderiv ℝ Φ u w, nField (Φ u)⟫_ℝ = 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y in identityPerturb V₀ t '' (Φ '' s), φ y ∂μHE[d - 1])
      (∫ x in Φ '' s,
        (⟪∇ φ x, V₀ x⟫_ℝ + φ x * tangentialDivergence nField V₀ x) ∂μHE[d - 1]) 0 := by
  let U_sp := EuclideanSpace ℝ (Fin (d - 1)); let E_sp := EuclideanSpace ℝ (Fin d)
  let K := closure s
  have hK_compact : IsCompact K := hs_bdd.isCompact_closure
  have hΦ_diff_K : ∀ u ∈ K, DifferentiableAt ℝ Φ u := fun u hu ↦
    (hΦ_cd.contDiffAt (hU_open.mem_nhds (hsU hu))).differentiableAt one_ne_zero
  have hΦ_cont_K : ContinuousOn Φ K := hΦ_cd.continuousOn.mono hsU
  obtain ⟨W₀, hW₀_cd, hW₀_cs, -, O, hO_open, hKO, -, hW₀_eq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 1)
      (hK_compact.image_of_continuousOn hΦ_cont_K) isOpen_univ (subset_univ _) hV₀.contDiffOn
  have hW₀_diff : Differentiable ℝ W₀ := hW₀_cd.differentiable one_ne_zero
  obtain ⟨M, hM_bound⟩ :=
    (hW₀_cs.fderiv ℝ).exists_bound_of_continuous (hW₀_cd.continuous_fderiv one_ne_zero)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (fderiv ℝ W₀ 0)).trans (hM_bound 0)
  let r₀ : ℝ := (2 * (M + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  have ht_small : ∀ t ∈ closedBall (0 : ℝ) r₀, |t| * M < 1 := by
    intro t ht; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
    have hr : r₀ * (M + 1) = 1 / 2 := by dsimp [r₀]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M + 1)]
  have hV₀_diff : Differentiable ℝ V₀ := hV₀.differentiable one_ne_zero
  have hfderiv_WV : ∀ u ∈ K, fderiv ℝ W₀ (Φ u) = fderiv ℝ V₀ (Φ u) := fun u hu ↦
    Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (hO_open.mem_nhds (hKO (mem_image_of_mem Φ hu))) hW₀_eq)
  let L_op : ℝ → U_sp → U_sp →L[ℝ] E_sp := fun t u ↦
    (ContinuousLinearMap.id ℝ E_sp + t • fderiv ℝ V₀ (Φ u)).comp (fderiv ℝ Φ u)
  let F : ℝ → U_sp → ℝ := fun t u ↦ (L_op t u).toLinearMap.normDet * φ (identityPerturb V₀ t (Φ u))
  have hL_inj : ∀ t ∈ closedBall (0 : ℝ) r₀, ∀ u ∈ K, Injective (L_op t u) := by
    intro t ht u hu
    have hbound_u : |t| * ‖fderiv ℝ V₀ (Φ u)‖ < 1 := by
      rw [← hfderiv_WV u hu]
      exact (mul_le_mul_of_nonneg_left (hM_bound (Φ u)) (abs_nonneg t)).trans_lt (ht_small t ht)
    obtain ⟨eL, heL⟩ := isInvertible_fderiv_identityPerturb (hV₀_diff (Φ u)) hbound_u
    rw [fderiv_identityPerturb (hV₀_diff (Φ u)) t] at heL
    change Injective (((ContinuousLinearMap.id ℝ E_sp + t • fderiv ℝ V₀ (Φ u))).comp (fderiv ℝ Φ u))
    rw [← heL]; exact eL.injective.comp (hΦ_fderiv_inj u hu)
  have harea_eq : ∀ t ∈ closedBall (0 : ℝ) r₀,
      (∫ y in identityPerturb V₀ t '' (Φ '' s), φ y ∂μHE[d - 1]) = ∫ u in s, F t u := by
    intro t ht
    let Ψ_t : U_sp → E_sp := fun u ↦ identityPerturb V₀ t (Φ u)
    have himg : identityPerturb V₀ t '' (Φ '' s) = Ψ_t '' s := by
      ext y; simp only [mem_image, exists_exists_and_eq_and]; rfl
    have hΨ_diff : ∀ u ∈ s, DifferentiableAt ℝ Ψ_t u := fun u hu ↦
      ((contDiff_identityPerturb hV₀ t).differentiable one_ne_zero (Φ u)).comp u
        (hΦ_diff_K u (subset_closure hu))
    have hΨ_fderiv : ∀ u ∈ K, fderiv ℝ Ψ_t u = L_op t u := fun u hu ↦ by
      change fderiv ℝ ((identityPerturb V₀ t) ∘ Φ) u = _
      rw [fderiv_comp u ((contDiff_identityPerturb hV₀ t).differentiable one_ne_zero (Φ u))
        (hΦ_diff_K u hu), fderiv_identityPerturb (hV₀_diff (Φ u)) t]
    have hΨ_inj : InjOn Ψ_t s := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hinjW := injective_identityPerturb hM_nonneg
        (norm_sub_le_of_norm_fderiv_le hM_nonneg hW₀_diff hM_bound) (ht_small t ht)
      have h₁ : identityPerturb W₀ t (Φ u₁) = Ψ_t u₁ := by
        simp [Ψ_t, identityPerturb_def, hW₀_eq (hKO (mem_image_of_mem Φ (subset_closure hu₁)))]
      have h₂ : identityPerturb W₀ t (Φ u₂) = Ψ_t u₂ := by
        simp [Ψ_t, identityPerturb_def, hW₀_eq (hKO (mem_image_of_mem Φ (subset_closure hu₂)))]
      exact hΦ_inj (subset_closure hu₁) (subset_closure hu₂) (hinjW (h₁.trans (heq.trans h₂.symm)))
    have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hs_meas hΨ_diff
      (fun u hu ↦ (hΨ_fderiv u (subset_closure hu)).symm ▸ hL_inj t ht u (subset_closure hu))
      hΨ_inj φ
    rw [finrank_euclideanSpace_fin] at harea; rw [himg, harea]
    exact setIntegral_congr_fun hs_meas fun u hu ↦ by
      simp [F, Ψ_t, hΨ_fderiv u (subset_closure hu), smul_eq_mul]
  let eU := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  let G₀ : U_sp → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun u ↦
    Matrix.of fun i j ↦ ⟪fderiv ℝ Φ u (eU i), fderiv ℝ Φ u (eU j)⟫_ℝ
  let G₁ : U_sp → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun u ↦
    Matrix.of fun i j ↦
      ⟪fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU i)), fderiv ℝ Φ u (eU j)⟫_ℝ +
        ⟪fderiv ℝ Φ u (eU i), fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU j))⟫_ℝ
  let G₂ : U_sp → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun u ↦
    Matrix.of fun i j ↦
      ⟪fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU i)), fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU j))⟫_ℝ
  let Gm : ℝ → U_sp → Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := fun t u ↦
    G₀ u + t • G₁ u + (t ^ 2) • G₂ u
  have hGm_det : ∀ (t : ℝ) (u : U_sp), ((L_op t u).toLinearMap.normDet) ^ 2 = (Gm t u).det :=
    fun t u ↦ by
      have h1 := (L_op t u).toLinearMap.normDet_sq_eq_det_gram eU
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h1; rw [h1]; congr 1; ext i j
      have happ : ∀ k : Fin (d - 1), L_op t u (eU k) =
          fderiv ℝ Φ u (eU k) + t • fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU k)) := fun k ↦ by
        simp [L_op]
      simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe, happ, Gm, G₀, G₁, G₂,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]; ring
  have hL_pos : ∀ t ∈ closedBall (0 : ℝ) r₀, ∀ u ∈ K, 0 < (L_op t u).toLinearMap.normDet := by
    intro t ht u hu
    refine lt_of_le_of_ne (L_op t u).toLinearMap.normDet_nonneg (Ne.symm fun h0 ↦ ?_)
    exact (L_op t u).toLinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0
      (LinearMap.ker_eq_bot.mpr (hL_inj t ht u hu))
  let J' : ℝ → U_sp → ℝ := fun t u ↦
    Matrix.trace ((Gm t u).adjugate * (G₁ u + (2 * t) • G₂ u)) /
      (2 * (L_op t u).toLinearMap.normDet)
  let F' : ℝ → U_sp → ℝ := fun t u ↦
    J' t u * φ (identityPerturb V₀ t (Φ u)) +
      (L_op t u).toLinearMap.normDet * ⟪∇ φ (identityPerturb V₀ t (Φ u)), V₀ (Φ u)⟫_ℝ
  have hF_hasDeriv : ∀ u ∈ K, ∀ t ∈ closedBall (0 : ℝ) r₀,
      HasDerivAt (fun τ : ℝ ↦ F τ u) (F' t u) t := by
    intro u hu t ht
    have hpos := hL_pos t ht u hu
    have hdet_d := hasDerivAt_det_quadratic (G₀ u) (G₁ u) (G₂ u) t
    have hJ_d : HasDerivAt (fun τ : ℝ ↦ (L_op τ u).toLinearMap.normDet) (J' t u) t := by
      have hsq := hdet_d.sqrt (by rw [← hGm_det t u]; positivity)
      rw [← hGm_det t u, Real.sqrt_sq (L_op t u).toLinearMap.normDet_nonneg] at hsq
      exact hsq.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        dsimp only; rw [← hGm_det τ u, Real.sqrt_sq (L_op τ u).toLinearMap.normDet_nonneg])
    have hφ_d : HasDerivAt (fun τ : ℝ ↦ φ (identityPerturb V₀ τ (Φ u)))
        ⟪∇ φ (identityPerturb V₀ t (Φ u)), V₀ (Φ u)⟫_ℝ t := by
      have hcurve : HasDerivAt (fun τ : ℝ ↦ identityPerturb V₀ τ (Φ u)) (V₀ (Φ u)) t := by
        have hc := ((hasDerivAt_id t).smul_const (V₀ (Φ u))).const_add (Φ u); rwa [one_smul] at hc
      have hgrad :=
        ((hφ.differentiable one_ne_zero (identityPerturb V₀ t (Φ u))).hasGradientAt).hasFDerivAt
      exact ((hgrad.comp_hasDerivAt t hcurve).congr_deriv rfl).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact hJ_d.mul hφ_d
  have hΦ_fderiv_cont : ContinuousOn (fderiv ℝ Φ) K :=
    (hΦ_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl).mono hsU
  let S_prod : Set (ℝ × U_sp) := closedBall (0 : ℝ) r₀ ×ˢ K
  have hLop_cont : ContinuousOn (fun p : ℝ × U_sp ↦ L_op p.1 p.2) S_prod := by
    have hc1 : ContinuousOn (fun p : ℝ × U_sp ↦
        ContinuousLinearMap.id ℝ E_sp + p.1 • fderiv ℝ V₀ (Φ p.2)) S_prod :=
      continuousOn_const.add <| continuousOn_fst.smul <|
        ((hV₀.continuous_fderiv one_ne_zero).comp_continuousOn
          (hΦ_cont_K.comp continuousOn_snd fun p (hp : p ∈ S_prod) ↦ hp.2))
    exact ((ContinuousLinearMap.compL ℝ U_sp E_sp E_sp).continuous.comp_continuousOn hc1).clm_apply
      (hΦ_fderiv_cont.comp continuousOn_snd fun p (hp : p ∈ S_prod) ↦ hp.2)
  have hnormDet_cont : ContinuousOn (fun p : ℝ × U_sp ↦ (L_op p.1 p.2).toLinearMap.normDet)
      S_prod := ContinuousLinearMap.continuous_normDet.comp_continuousOn hLop_cont
  have hΨ_cont : ContinuousOn (fun p : ℝ × U_sp ↦ identityPerturb V₀ p.1 (Φ p.2)) S_prod := by
    have hΦp : ContinuousOn (fun p : ℝ × U_sp ↦ Φ p.2) S_prod :=
      hΦ_cont_K.comp continuousOn_snd fun p (hp : p ∈ S_prod) ↦ hp.2
    exact hΦp.add (continuousOn_fst.smul (hV₀.continuous.comp_continuousOn hΦp))
  have hF_cont : ContinuousOn (fun p : ℝ × U_sp ↦ F p.1 p.2) S_prod :=
    hnormDet_cont.mul (hφ.continuous.comp_continuousOn hΨ_cont)
  have hVΦ_cont : ContinuousOn (fun u ↦ fderiv ℝ V₀ (Φ u)) K :=
    (hV₀.continuous_fderiv one_ne_zero).comp_continuousOn hΦ_cont_K
  have hΦe_cont : ∀ i : Fin (d - 1), ContinuousOn (fun u ↦ fderiv ℝ Φ u (eU i)) K := fun i ↦
    (ContinuousLinearMap.apply ℝ E_sp (eU i)).continuous.comp_continuousOn hΦ_fderiv_cont
  have hVΦe_cont : ∀ i : Fin (d - 1),
      ContinuousOn (fun u ↦ fderiv ℝ V₀ (Φ u) (fderiv ℝ Φ u (eU i))) K := fun i ↦
    hVΦ_cont.clm_apply (hΦe_cont i)
  have hG₁_elem : ∀ i j : Fin (d - 1), ContinuousOn (fun p : ℝ × U_sp ↦ G₁ p.2 i j) S_prod :=
    fun i j ↦ (((hVΦe_cont i).inner (hΦe_cont j)).add ((hΦe_cont i).inner (hVΦe_cont j))).comp
      continuousOn_snd fun p (hp : p ∈ S_prod) ↦ hp.2
  have hG₂_elem : ∀ i j : Fin (d - 1), ContinuousOn (fun p : ℝ × U_sp ↦ G₂ p.2 i j) S_prod :=
    fun i j ↦ ((hVΦe_cont i).inner (hVΦe_cont j)).comp continuousOn_snd
      fun p (hp : p ∈ S_prod) ↦ hp.2
  have hGm_elem : ∀ i j : Fin (d - 1), ContinuousOn (fun p : ℝ × U_sp ↦ Gm p.1 p.2 i j) S_prod :=
    fun i j ↦ ((((hΦe_cont i).inner (hΦe_cont j)).comp continuousOn_snd
      fun p (hp : p ∈ S_prod) ↦ hp.2).add (continuousOn_fst.mul (hG₁_elem i j))).add
      ((continuousOn_fst.pow 2).mul (hG₂_elem i j))
  have hadj_elem : ∀ i j : Fin (d - 1),
      ContinuousOn (fun p : ℝ × U_sp ↦ (Gm p.1 p.2).adjugate i j) S_prod := fun i j ↦ by
    have hfn : (fun p : ℝ × U_sp ↦ (Gm p.1 p.2).adjugate i j) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin (d - 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin (d - 1), ((Gm p.1 p.2).updateRow j (Pi.single i 1)) (σ k) k := by
      ext p; rw [Matrix.adjugate_apply, Matrix.det_apply']
    rw [hfn]
    refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul
      (continuousOn_finsetProd _ fun k _ ↦ ?_)
    by_cases hkj : σ k = j
    · simp only [Matrix.updateRow_apply, hkj, ↓reduceIte]; exact continuousOn_const
    · simp only [Matrix.updateRow_apply, hkj, ↓reduceIte]; exact hGm_elem (σ k) k
  have hF'_cont : ContinuousOn (fun p : ℝ × U_sp ↦ F' p.1 p.2) S_prod := by
    have hnum_c : ContinuousOn (fun p : ℝ × U_sp ↦
        Matrix.trace ((Gm p.1 p.2).adjugate * (G₁ p.2 + (2 * p.1) • G₂ p.2))) S_prod := by
      have hfn : (fun p : ℝ × U_sp ↦
          Matrix.trace ((Gm p.1 p.2).adjugate * (G₁ p.2 + (2 * p.1) • G₂ p.2))) =
          fun p ↦ ∑ i : Fin (d - 1), ∑ k : Fin (d - 1),
            (Gm p.1 p.2).adjugate i k * (G₁ p.2 + (2 * p.1) • G₂ p.2) k i := by
        ext p; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [hfn]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun k _ ↦
        (hadj_elem i k).mul ((hG₁_elem k i).add
          ((continuousOn_const.mul continuousOn_fst).mul (hG₂_elem k i)))
    have hJ'_c : ContinuousOn (fun p : ℝ × U_sp ↦ J' p.1 p.2) S_prod :=
      hnum_c.div (continuousOn_const.mul hnormDet_cont) fun p (hp : p ∈ S_prod) ↦
        mul_ne_zero two_ne_zero (hL_pos p.1 hp.1 p.2 hp.2).ne'
    have hgrad_φ_cont : Continuous (∇ φ) :=
      (InnerProductSpace.toDual ℝ E_sp).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
    exact (hJ'_c.mul (hφ.continuous.comp_continuousOn hΨ_cont)).add <|
      hnormDet_cont.mul ((hgrad_φ_cont.comp_continuousOn hΨ_cont).inner
        (hV₀.continuous.comp_continuousOn
          (hΦ_cont_K.comp continuousOn_snd fun p (hp : p ∈ S_prod) ↦ hp.2)))
  obtain ⟨Bnd, hBnd⟩ :=
    ((isCompact_closedBall (0 : ℝ) r₀).prod hK_compact).exists_bound_of_continuousOn hF'_cont
  have hs_vol_lt : volume s < ⊤ := hs_bdd.measure_lt_top
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict s) (F := F) (F' := F') (bound := fun _ ↦ max Bnd 0)
    (s := ball (0 : ℝ) r₀) (x₀ := 0) (ball_mem_nhds 0 hr₀_pos)
    (eventually_of_mem (ball_mem_nhds 0 hr₀_pos) fun t ht ↦
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨ball_subset_closedBall ht, hu⟩).aestronglyMeasurable_of_subset_isCompact
        hK_compact hs_meas subset_closure)
    ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu ↦ ⟨mem_closedBall_self hr₀_pos.le, hu⟩).integrableOn_of_subset_isCompact
      hK_compact hs_meas subset_closure hs_vol_lt.ne)
    ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu ↦ ⟨mem_closedBall_self hr₀_pos.le, hu⟩).aestronglyMeasurable_of_subset_isCompact
      hK_compact hs_meas subset_closure)
    (by filter_upwards [ae_restrict_mem hs_meas] with u hu t ht
        exact (hBnd (t, u) ⟨ball_subset_closedBall ht, subset_closure hu⟩).trans (le_max_left _ _))
    (integrableOn_const hs_vol_lt.ne)
    (by filter_upwards [ae_restrict_mem hs_meas] with u hu t ht
        exact hF_hasDeriv u (subset_closure hu) t (ball_subset_closedBall ht))).2
  have hF'0_eq : ∀ u ∈ s, F' 0 u =
      (fderiv ℝ Φ u).toLinearMap.normDet *
        (⟪∇ φ (Φ u), V₀ (Φ u)⟫_ℝ + φ (Φ u) * tangentialDivergence nField V₀ (Φ u)) := by
    intro u hu; obtain ⟨hn_u, horth_u⟩ := hn u hu
    have hd1 := hF_hasDeriv u (subset_closure hu) 0 (mem_closedBall_self hr₀_pos.le)
    have hJ0 := hasDerivAt_normDet_id_add_smul_comp_zero hd hn_u horth_u (fderiv ℝ V₀ (Φ u))
    have htr_div : (fderiv ℝ V₀ (Φ u)).toLinearMap.trace ℝ E_sp -
        ⟪fderiv ℝ V₀ (Φ u) (nField (Φ u)), nField (Φ u)⟫_ℝ =
        tangentialDivergence nField V₀ (Φ u) := by
      rw [tangentialDivergence_apply, fderivDivergence_eq_linearMap_trace (hV₀_diff (Φ u))]
    rw [htr_div] at hJ0
    have hφ0 : HasDerivAt (fun τ : ℝ ↦ φ (identityPerturb V₀ τ (Φ u)))
        ⟪∇ φ (Φ u), V₀ (Φ u)⟫_ℝ 0 := by
      have hgrad : HasFDerivAt φ (InnerProductSpace.toDual ℝ E_sp (∇ φ (Φ u)))
          (identityPerturb V₀ 0 (Φ u)) := by
        rw [identityPerturb_zero]
        exact ((hφ.differentiable one_ne_zero (Φ u)).hasGradientAt).hasFDerivAt
      exact ((hgrad.comp_hasDerivAt 0
        (hasDerivAt_identityPerturb_zero V₀ (Φ u))).congr_deriv rfl).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hL0 : ((ContinuousLinearMap.id ℝ E_sp + (0 : ℝ) • fderiv ℝ V₀ (Φ u)).comp
        (fderiv ℝ Φ u)).toLinearMap = (fderiv ℝ Φ u).toLinearMap := by ext w; simp
    rw [hd1.unique (hJ0.mul hφ0)]; change _ = _; rw [hL0, identityPerturb_zero]; ring
  have hint_eq : (∫ u in s, F' 0 u) =
      ∫ x in Φ '' s,
        (⟪∇ φ x, V₀ x⟫_ℝ + φ x * tangentialDivergence nField V₀ x) ∂μHE[d - 1] := by
    have harea0 := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hs_meas
      (fun u hu ↦ hΦ_diff_K u (subset_closure hu))
      (fun u hu ↦ hΦ_fderiv_inj u (subset_closure hu)) (hΦ_inj.mono subset_closure)
      (fun x ↦ ⟪∇ φ x, V₀ x⟫_ℝ + φ x * tangentialDivergence nField V₀ x)
    rw [finrank_euclideanSpace_fin] at harea0; rw [harea0]
    exact setIntegral_congr_fun hs_meas fun u hu ↦ by rw [hF'0_eq u hu, smul_eq_mul]
  rw [hint_eq] at hparam
  exact hparam.congr_of_eventuallyEq (eventually_of_mem (closedBall_mem_nhds 0 hr₀_pos) harea_eq)

end HypersurfacePatchVariation

end PaperLib.Calculus
