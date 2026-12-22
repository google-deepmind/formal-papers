/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.ParametricKKT
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Fiacco's Parametric Sensitivity Theorem and Primal Inverse-KKT Structure

Sensitivity analysis and implicit differentiation for smooth finite-dimensional parametric nonlinear
programs `Optimization.ParametricNLP` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Fiacco (1976), Bonnans–Shapiro (2000), and Dontchev–Rockafellar (2009):

1. **Fiacco's parametric sensitivity theorem**: `isUnit_kktJacobianMatrix` and
   `exists_contDiffOn_kkt_sensitivity`, establishing KKT Jacobian nonsingularity, existence and
   local uniqueness of a $C^1$ primal-dual KKT trajectory preserving strict complementarity and the
   active set, and the closed-form sensitivity Jacobian `-K⁻¹ B`.
2. **Primal inverse-KKT block structure**: `primalInvKKTBlock`, proving symmetry, positive
   semidefiniteness under `HasSOSC` alone (without global Hessian positive definiteness), and the
   exact characterization of its kernel as the span of binding constraint gradients.
3. **Concrete positive & sharpness witnesses**: a constrained planar strongly convex QP and
   unconstrained strictly convex quartic counterexamples showing `HasSOSC` is essential both for KKT
   Jacobian invertibility and for differentiability of the KKT trajectory.

## Main definitions

* `Optimization.ParametricNLP.primalInvKKTBlock`: top-left primal (`ιX × ιX`) block of the inverse
  KKT Jacobian matrix `(Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹`.

## Main results

* `Optimization.ParametricNLP.isUnit_kktJacobianMatrix`: nonsingularity of `Q.kktJacobianMatrix`
  under `IsKKT`, `HasLICQ`, `HasStrictComplementarity`, and `HasSOSC`.
* `Optimization.ParametricNLP.exists_contDiffOn_kkt_sensitivity`: existence, local uniqueness,
  active-set persistence, and sensitivity derivative `-K⁻¹ * B` of the $C^1$ primal-dual KKT
  trajectory.
* `Optimization.ParametricNLP.primalInvKKTBlock_def`,
  `Optimization.ParametricNLP.primalInvKKTBlock_apply`: block-extraction and entrywise formulas for
  `primalInvKKTBlock`.
* `Optimization.ParametricNLP.isSymm_primalInvKKTBlock`,
  `Optimization.ParametricNLP.posSemidef_primalInvKKTBlock`,
  `Optimization.ParametricNLP.posSemidef_primalInvKKTBlock_of_posDef`: symmetry and positive
  semidefiniteness of `primalInvKKTBlock` under `HasSOSC` (and under `PosDef` Hessian).
* `Optimization.ParametricNLP.primalInvKKTBlock_mulVec_eq_zero_iff`,
  `Optimization.ParametricNLP.dotProduct_primalInvKKTBlock_mulVec_eq_zero_iff`,
  `Optimization.ParametricNLP.primalInvKKTBlock_mulVec_eq_zero_iff_of_posDef`: exact null-space
  and quadratic-form vanishing characterizations as the span of equality and active inequality
  constraint gradients.
* `Optimization.exists_constrained_qp_fiacco_witness_fin2`,
  `Optimization.exists_strictConvex_quartic_not_hasSOSC_not_isUnit_fin1`,
  `Optimization.exists_strictConvex_quartic_no_differentiable_kkt_trajectory_fin1`: concrete planar
  QP witness and strictly convex quartic counterexamples demonstrating the necessity of `HasSOSC`.

## References

* A. V. Fiacco, *Sensitivity analysis for nonlinear programming using penalty methods*,
  Math. Program. **10** (1976), 287–311, `doi:10.1007/BF01580677`.
* J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000,
  `doi:10.1007/978-1-4612-1394-9`.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, Springer, 2009,
  `doi:10.1007/978-0-387-87821-8`.
* Lucas Fuentes Valenzuela, Robin Brown, Marco Pavone, *Decentralized Implicit Differentiation*,
  arXiv:2403.01260 (2024) (source licensed under CC BY 4.0).

## Tags

nonlinear programming, Fiacco sensitivity theorem, implicit function theorem, KKT matrix,
second-order sufficient condition
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization

namespace ParametricNLP

/-! ### 4. Fiacco's Parametric Sensitivity Theorem -/

section FiaccoSensitivityHelpers
variable {ιX P ιEq ιIneq : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιEq] [Fintype ιIneq]

private lemma kktJacobianMatrix_mulVec_elim_right_zero
    [DecidableEq ιIneq]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    {u : ιX → ℝ} {v : ιEq → ℝ} {w : ιIneq → ℝ} {r : ιX → ℝ}
    (hKz : Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀ *ᵥ Sum.elim u (Sum.elim v w) = Sum.elim r 0) :
    (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u +
        (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w = r) ∧
      Q.eqJacX x₀ θ₀ *ᵥ u = 0 ∧
      (∀ i, Q.ineqCon i x₀ θ₀ = 0 → (Q.ineqJacX x₀ θ₀ *ᵥ u) i = 0) ∧
      (∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0) ∧
      WithLp.toLp 2 u ∈ Q.criticalCone x₀ θ₀ lam₀ := by
  classical
  rw [Q.kktJacobianMatrix_mulVec x₀ θ₀ ν₀ lam₀ u v w] at hKz
  have hrow1 : hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u +
      (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w = r :=
    funext fun k ↦ congr_fun hKz (Sum.inl k)
  have hrow2 : Q.eqJacX x₀ θ₀ *ᵥ u = 0 := funext fun j ↦ congr_fun hKz (Sum.inr (Sum.inl j))
  have hrow3 : ∀ i, lam₀ i * (Q.ineqJacX x₀ θ₀ *ᵥ u) i + Q.ineqCon i x₀ θ₀ * w i = 0 :=
    fun i ↦ congr_fun hKz (Sum.inr (Sum.inr i))
  have hw_inact : ∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0 := fun i hi ↦ by
    have h3 := hrow3 i; rw [hkkt.lam_eq_zero_of_ineqCon_ne_zero hi, zero_mul, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_left hi
  have hu_act : ∀ i, Q.ineqCon i x₀ θ₀ = 0 → (Q.ineqJacX x₀ θ₀ *ᵥ u) i = 0 := fun i hi ↦ by
    have h3 := hrow3 i; rw [hi, zero_mul, add_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hsc i hi).ne'
  refine ⟨hrow1, hrow2, hu_act, hw_inact,
    (Q.mem_criticalCone_iff_of_isKKT_of_hasStrictComplementarity hkkt hsc).2
      ⟨fun j ↦ by rw [← Q.eqJacX_mulVec x₀ (WithLp.toLp 2 u) θ₀ j]; exact congr_fun hrow2 j,
        fun i hi ↦ by rw [← Q.ineqJacX_mulVec x₀ (WithLp.toLp 2 u) θ₀ i]; exact hu_act i hi⟩⟩

private lemma dotProduct_constraintJac_transpose_eq_zero
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P}
    {u : ιX → ℝ} {v : ιEq → ℝ} {w : ιIneq → ℝ}
    (hrow2 : Q.eqJacX x₀ θ₀ *ᵥ u = 0)
    (hu_act : ∀ i, Q.ineqCon i x₀ θ₀ = 0 → (Q.ineqJacX x₀ θ₀ *ᵥ u) i = 0)
    (hw_inact : ∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0) :
    u ⬝ᵥ ((Q.eqJacX x₀ θ₀)ᵀ *ᵥ v) = 0 ∧ u ⬝ᵥ ((Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w) = 0 := by
  classical
  refine ⟨by rw [dotProduct_mulVec, vecMul_transpose, hrow2, zero_dotProduct], ?_⟩
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : Q.ineqCon i x₀ θ₀ = 0
  · rw [hu_act i hi, zero_mul]
  · rw [hw_inact i hi, mul_zero]

end FiaccoSensitivityHelpers

section FiaccoSensitivity
variable {ιX ιΘ P ιEq ιIneq : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιEq] [DecidableEq ιEq]
  [Fintype ιIneq] [DecidableEq ιIneq]

/-- **Fiacco's Theorem, Part (a) — Nonsingularity of the KKT Jacobian**: under `IsKKT`, `HasLICQ`,
`HasStrictComplementarity`, and `HasSOSC`, `Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀` is invertible. -/
theorem isUnit_kktJacobianMatrix {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    IsUnit (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀) := by
  rw [← Matrix.isUnit_mulVecLin_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
  let u : ιX → ℝ := z ∘ Sum.inl
  let v : ιEq → ℝ := z ∘ Sum.inr ∘ Sum.inl
  let w : ιIneq → ℝ := z ∘ Sum.inr ∘ Sum.inr
  have hz_eq : z = Sum.elim u (Sum.elim v w) := by ext (k | j | i) <;> rfl
  have hKz : Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀ *ᵥ Sum.elim u (Sum.elim v w) =
      Sum.elim (0 : ιX → ℝ) 0 := by
    rw [← hz_eq, hz]; ext (k | j | i) <;> rfl
  -- Step 1: Decompose `K * z = 0` into Lagrangian Hessian, equality, and complementarity rows.
  obtain ⟨hrow1, hrow2, hu_act, hw_inact, hu_cone⟩ :=
    kktJacobianMatrix_mulVec_elim_right_zero hkkt hsc hKz
  -- Step 2: Contract the first block row with `u` and apply SOSC on the critical cone to get
  -- `u = 0`.
  have hu_zero : u = 0 := by
    by_contra hne
    have hpos := (Q.hasSOSC_iff_hessianMatrix x₀ θ₀ ν₀ lam₀).1 hsosc (WithLp.toLp 2 u) hu_cone
      (fun h0 ↦ hne (congr_arg WithLp.ofLp h0))
    have hdot := congr_arg (u ⬝ᵥ ·) hrow1
    simp only [dotProduct_add, dotProduct_zero] at hdot
    obtain ⟨hd_eq, hd_ineq⟩ := dotProduct_constraintJac_transpose_eq_zero hrow2 hu_act hw_inact
    rw [hd_eq, hd_ineq, add_zero, add_zero] at hdot
    exact (ne_of_gt hpos) hdot
  -- Step 3: Deduce `v = 0` and `w = 0` by LICQ.
  rw [hu_zero, mulVec_zero, zero_add] at hrow1
  obtain ⟨hv_zero, hw_zero⟩ :=
    (Q.hasLICQ_iff_transpose_mulVec_eq_zero x₀ θ₀).1 hlicq v w hw_inact hrow1
  rw [hz_eq, hu_zero, hv_zero, hw_zero]; ext (k | j | i) <;> rfl

/-- **Fiacco's Theorem, Part (b) — Implicit $C^1$ Primal-Dual Trajectory and Sensitivity Formula**:
under `HasC2Regularity`, `IsKKT`, `HasLICQ`, `HasStrictComplementarity`, and `HasSOSC` at
`(x₀, θ₀, ν₀, lam₀)`, there exist open neighborhoods `U_θ` of `θ₀` and `U_z` of `(x₀, ν₀, lam₀)`
and maps `xSol`, `νSol`, `lamSol` that pass through `(x₀, ν₀, lam₀)` at `θ₀`, are $C^1$ on `U_θ`,
solve the KKT system with strict complementarity, unchanged active set, and local uniqueness in
`U_z` across `U_θ`, and satisfy the total derivative formula
`-(Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ * Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀` at `θ₀`. -/
theorem exists_contDiffOn_kkt_sensitivity [Fintype ιΘ] [DecidableEq ιΘ]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) (EuclideanSpace ℝ ιΘ) ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : EuclideanSpace ℝ ιΘ} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    ∃ (U_θ : Set (EuclideanSpace ℝ ιΘ))
      (U_z : Set (EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)))
      (xSol : EuclideanSpace ℝ ιΘ → EuclideanSpace ℝ ιX)
      (νSol : EuclideanSpace ℝ ιΘ → ιEq → ℝ)
      (lamSol : EuclideanSpace ℝ ιΘ → ιIneq → ℝ),
      IsOpen U_θ ∧ θ₀ ∈ U_θ ∧ IsOpen U_z ∧ (x₀, ν₀, lam₀) ∈ U_z ∧
      (xSol θ₀, νSol θ₀, lamSol θ₀) = (x₀, ν₀, lam₀) ∧
      ContDiffOn ℝ 1 (fun θ ↦ (xSol θ, νSol θ, lamSol θ)) U_θ ∧
      ContDiffAt ℝ 1 (fun θ ↦ (xSol θ, νSol θ, lamSol θ)) θ₀ ∧
      (∀ θ ∈ U_θ, Q.IsKKT (xSol θ) θ (νSol θ) (lamSol θ) ∧
        Q.HasStrictComplementarity (xSol θ) θ (lamSol θ) ∧
        Q.activeSet (xSol θ) θ = Q.activeSet x₀ θ₀ ∧
        ∀ x ν lam, (x, ν, lam) ∈ U_z →
          (Q.kktResidualMap (x, ν, lam) θ = 0 ↔
            (x, ν, lam) = (xSol θ, νSol θ, lamSol θ))) ∧
      (Matrix.of fun r s ↦
        primalDualVecEquiv ιX ιEq ιIneq
          (fderiv ℝ (fun θ ↦ (xSol θ, νSol θ, lamSol θ)) θ₀ (EuclideanSpace.single s (1 : ℝ))) r) =
        -(Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ * Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀ ∧
      (Matrix.of fun k s ↦ (fderiv ℝ xSol θ₀ (EuclideanSpace.single s (1 : ℝ))).ofLp k) =
        (-(Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *
          Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀).submatrix Sum.inl id := by
  let P := EuclideanSpace ℝ ιΘ; let Z := EuclideanSpace ℝ ιX × (ιEq → ℝ) × (ιIneq → ℝ)
  let z₀ : Z := (x₀, ν₀, lam₀); let e := primalDualVecEquiv ιX ιEq ιIneq
  let K := Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀; let B := Q.kktParamJacobianMatrix x₀ θ₀ ν₀ lam₀
  -- Step 1: Invert `K` via Part (a) and build the swapped residual `F(θ, z) = kktResidualMap z θ`.
  have hdetK : IsUnit K.det :=
    (Matrix.isUnit_iff_isUnit_det K).1 (Q.isUnit_kktJacobianMatrix hkkt hlicq hsc hsosc)
  let Kcle : ((ιX ⊕ ιEq ⊕ ιIneq) → ℝ) ≃L[ℝ] ((ιX ⊕ ιEq ⊕ ιIneq) → ℝ) :=
    (LinearEquiv.ofLinearMap K.mulVecLin K⁻¹.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv K hdetK, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul K hdetK, Matrix.mulVecLin_one]))
      |>.toContinuousLinearEquiv
  let DFz_equiv : Z ≃L[ℝ] Z := e.trans (Kcle.trans e.symm)
  obtain ⟨S, hS_open, hS_mem, hS_cd⟩ := Q.exists_isOpen_contDiffOn_kktResidualMap hC2 ν₀ lam₀
  let F : P × Z → Z := fun p ↦ Q.kktResidualMap p.2 p.1
  let S' : Set (P × Z) := Prod.swap ⁻¹' S
  have hS'_open : IsOpen S' := hS_open.preimage continuous_swap
  have hswap_cd : ContDiff ℝ 1 (Prod.swap : P × Z → Z × P) := contDiff_snd.prodMk contDiff_fst
  have hF_cdOn : ContDiffOn ℝ 1 F S' := hS_cd.comp hswap_cd.contDiffOn fun _ h ↦ h
  have hF_cdAt : ContDiffAt ℝ 1 F (θ₀, z₀) := hF_cdOn.contDiffAt (hS'_open.mem_nhds hS_mem)
  have hF_diffAt : DifferentiableAt ℝ F (θ₀, z₀) := hF_cdAt.differentiableAt one_ne_zero
  have hFz₀ : F (θ₀, z₀) = 0 := ((Q.isKKT_iff_kktResidualMap_eq_zero x₀ θ₀ ν₀ lam₀).1 hkkt).1
  have hpart_z : fderiv ℝ F (θ₀, z₀) ∘L ContinuousLinearMap.inr ℝ P Z =
      (DFz_equiv : Z →L[ℝ] Z) := by
    have hc : fderiv ℝ F (θ₀, z₀) ∘L ContinuousLinearMap.inr ℝ P Z =
        fderiv ℝ (fun z ↦ Q.kktResidualMap z θ₀) (x₀, ν₀, lam₀) :=
      (hF_diffAt.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right θ₀ z₀)).fderiv.symm
    rw [hc, Q.fderiv_kktResidualMap_z hC2 ν₀ lam₀]
    apply ContinuousLinearMap.ext; intro z; rfl
  have hpart_θ : fderiv ℝ F (θ₀, z₀) ∘L ContinuousLinearMap.inl ℝ P Z =
      e.symm.toContinuousLinearMap ∘L B.mulVecLin.toContinuousLinearMap ∘L
        (EuclideanSpace.equiv ιΘ ℝ).toContinuousLinearMap := by
    have hc : fderiv ℝ F (θ₀, z₀) ∘L ContinuousLinearMap.inl ℝ P Z =
        fderiv ℝ (fun θ ↦ Q.kktResidualMap (x₀, ν₀, lam₀) θ) θ₀ :=
      (hF_diffAt.hasFDerivAt.comp θ₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ₀ z₀)).fderiv.symm
    rw [hc, Q.fderiv_kktResidualMap_param hC2 ν₀ lam₀]
  -- Step 2: Apply the $C^1$ implicit function theorem to extract `ψ = (xSol, νSol, lamSol)`.
  have hInv : (fderiv ℝ F (θ₀, z₀) ∘L ContinuousLinearMap.inr ℝ P Z).IsInvertible :=
    ⟨DFz_equiv, hpart_z.symm⟩
  obtain ⟨U₁, hU₁_open, hθ₀_U₁, hψ_cdOn⟩ :=
    hF_cdOn.exists_isOpen_contDiffOn_implicitFunction hS'_open hS_mem one_ne_zero hInv
  set ψ : P → Z := hF_cdAt.implicitFunction one_ne_zero hInv
  have hψ_self : ψ θ₀ = z₀ := hF_cdAt.implicitFunction_apply_self one_ne_zero hInv
  have hψ_cdAt : ContDiffAt ℝ 1 ψ θ₀ := hF_cdAt.contDiffAt_implicitFunction one_ne_zero hInv
  have hψ_ev_iff : ∀ᶠ p : P × Z in 𝓝 (θ₀, z₀), F p = 0 ↔ ψ p.1 = p.2 := by
    simpa only [hFz₀] using hF_cdAt.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hψ_ev_iff
  obtain ⟨pθ, hpθ, pz, hpz, hiff_prod⟩ := hψ_ev_iff
  obtain ⟨V_θ, hVθ_sub, hVθ_open, hθ₀_Vθ⟩ := eventually_nhds_iff.1 hpθ
  obtain ⟨U_z, hUz_sub, hUz_open, hz₀_Uz⟩ := eventually_nhds_iff.1 hpz
  let xSol : P → EuclideanSpace ℝ ιX := fun θ ↦ (ψ θ).1
  let νSol : P → ιEq → ℝ := fun θ ↦ (ψ θ).2.1
  let lamSol : P → ιIneq → ℝ := fun θ ↦ (ψ θ).2.2
  have hx0 : xSol θ₀ = x₀ := congr_arg Prod.fst hψ_self
  have hlam0 : lamSol θ₀ = lam₀ := congr_arg (fun z : Z ↦ z.2.2) hψ_self
  have hψ_contAt : ContinuousAt ψ θ₀ := hψ_cdAt.continuousAt
  -- Step 3: Shrink `U_θ` so active multipliers stay positive and inactive constraints stay `< 0`.
  have hsign_ev : ∀ᶠ θ in 𝓝 θ₀, (ψ θ ∈ U_z) ∧ ∀ i : ιIneq,
      (Q.ineqCon i x₀ θ₀ = 0 → 0 < lamSol θ i) ∧
      (Q.ineqCon i x₀ θ₀ ≠ 0 → Q.ineqCon i (xSol θ) θ < 0) := by
    refine (hψ_contAt.eventually (hψ_self.symm ▸ hUz_open.mem_nhds hz₀_Uz)).and <|
      Filter.eventually_all.2 fun i ↦ ?_
    by_cases hi : Q.ineqCon i x₀ θ₀ = 0
    · have hpos : 0 < lamSol θ₀ i := hlam0.symm ▸ hsc i hi
      have hcont_lam : ContinuousAt (fun θ ↦ lamSol θ i) θ₀ :=
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.comp
          hψ_contAt
      filter_upwards [hcont_lam.eventually (Ioi_mem_nhds hpos)] with θ hθ
      exact ⟨fun _ ↦ hθ, fun hne ↦ absurd hi hne⟩
    · have hneg : Q.ineqCon i x₀ θ₀ < 0 := lt_of_le_of_ne (hkkt.ineqCon_nonpos i) hi
      have hcont_g : ContinuousAt (fun θ ↦ Q.ineqCon i (xSol θ) θ) θ₀ := by
        have hg_at : ContinuousAt (Function.uncurry (Q.ineqCon i)) (x₀, θ₀) :=
          (hC2.contDiffAt_ineqCon i).continuousAt
        have hcomp_cont : ContinuousAt (fun θ ↦ (xSol θ, θ)) θ₀ :=
          (continuous_fst.continuousAt.comp hψ_contAt).prodMk continuousAt_id
        rw [show (x₀, θ₀) = (xSol θ₀, θ₀) from Prod.ext hx0.symm rfl] at hg_at
        exact ContinuousAt.comp (g := Function.uncurry (Q.ineqCon i))
          (f := fun θ ↦ (xSol θ, θ)) hg_at hcomp_cont
      have hneg' : Q.ineqCon i (xSol θ₀) θ₀ < 0 := hx0.symm ▸ hneg
      filter_upwards [hcont_g.eventually (Iio_mem_nhds hneg')] with θ hθ
      exact ⟨fun heq ↦ absurd heq hi, fun _ ↦ hθ⟩
  obtain ⟨V_sign, hVsign_sub, hVsign_open, hθ₀_Vsign⟩ := eventually_nhds_iff.1 hsign_ev
  let U_θ : Set P := (U₁ ∩ V_θ) ∩ V_sign
  -- Step 4: Compute the total Jacobian `-K⁻¹ * B` and its primal row block at `θ₀`.
  have hStrictDeriv := hF_cdAt.hasStrictFDerivAt_implicitFunction one_ne_zero hInv
  have hmat_full : (Matrix.of fun r s ↦ e (fderiv ℝ ψ θ₀ (EuclideanSpace.single s (1 : ℝ))) r) =
      -K⁻¹ * B := by
    ext r s
    rw [hStrictDeriv.hasFDerivAt.fderiv, hpart_z, ContinuousLinearMap.inverse_equiv, hpart_θ]
    have hinv_apply : ∀ w : (ιX ⊕ ιEq ⊕ ιIneq) → ℝ, e (DFz_equiv.symm (e.symm w)) = K⁻¹ *ᵥ w :=
      fun w ↦ by simp [DFz_equiv, Kcle]
    simp only [Matrix.of_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      neg_apply, map_neg, ContinuousLinearEquiv.coe_coe]
    rw [hinv_apply]
    have hsingle : (EuclideanSpace.equiv ιΘ ℝ (EuclideanSpace.single s (1 : ℝ)) : ιΘ → ℝ) =
        Pi.single s (1 : ℝ) := by ext t; simp [Pi.single_apply]
    change -(K⁻¹ *ᵥ (B *ᵥ EuclideanSpace.equiv ιΘ ℝ (EuclideanSpace.single s (1 : ℝ)))) r =
      (-K⁻¹ * B) r s
    rw [hsingle, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    simp [Matrix.neg_mul]
  have hmat_primal :
      (Matrix.of fun k s ↦ (fderiv ℝ xSol θ₀ (EuclideanSpace.single s (1 : ℝ))).ofLp k) =
        (-K⁻¹ * B).submatrix Sum.inl id := by
    let fstZ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ιX) ((ιEq → ℝ) × (ιIneq → ℝ))
    have hx_fderiv : fderiv ℝ xSol θ₀ = fstZ.comp (fderiv ℝ ψ θ₀) :=
      (fstZ.hasFDerivAt.comp θ₀ hStrictDeriv.hasFDerivAt).fderiv.trans
        (by rw [hStrictDeriv.hasFDerivAt.fderiv])
    ext k s; rw [hx_fderiv]
    simpa [e, primalDualVecEquiv_apply_inl, fstZ] using
      congr_fun (congr_fun hmat_full (Sum.inl k)) s
  -- Step 5: Verify KKT, strict complementarity, active-set persistence, and local uniqueness on
  -- `U_θ`.
  refine ⟨U_θ, U_z, xSol, νSol, lamSol, (hU₁_open.inter hVθ_open).inter hVsign_open,
    ⟨⟨hθ₀_U₁, hθ₀_Vθ⟩, hθ₀_Vsign⟩, hUz_open, hz₀_Uz, hψ_self,
    hψ_cdOn.mono fun θ hθ ↦ hθ.1.1, hψ_cdAt, ?_, hmat_full, hmat_primal⟩
  intro θ hθ
  obtain ⟨hψ_in_Uz, hsigns⟩ := hVsign_sub θ hθ.2
  have hθ_p : pθ θ := hVθ_sub θ hθ.1.2
  have hres_zero : Q.kktResidualMap (ψ θ) θ = 0 := (hiff_prod hθ_p (hUz_sub (ψ θ) hψ_in_Uz)).2 rfl
  have hcs := ((Q.kktResidualMap_eq_zero_iff (xSol θ) (νSol θ) (lamSol θ) θ).1 hres_zero).2.2
  have hact_eq : Q.activeSet (xSol θ) θ = Q.activeSet x₀ θ₀ := by
    ext i; simp only [mem_activeSet_iff]
    exact ⟨fun hgi ↦ by by_contra hne0; exact absurd hgi ((hsigns i).2 hne0).ne,
      fun hgi0 ↦ (mul_eq_zero.1 (hcs i)).resolve_left ((hsigns i).1 hgi0).ne'⟩
  have hkkt_θ : Q.IsKKT (xSol θ) θ (νSol θ) (lamSol θ) := by
    rw [Q.isKKT_iff_kktResidualMap_eq_zero]
    refine ⟨hres_zero, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : Q.ineqCon i x₀ θ₀ = 0
      · exact ((Set.ext_iff.1 hact_eq i).2 hi).le
      · exact ((hsigns i).2 hi).le
    · by_cases hi : Q.ineqCon i x₀ θ₀ = 0
      · exact ((hsigns i).1 hi).le
      · exact ((mul_eq_zero.1 (hcs i)).resolve_right ((hsigns i).2 hi).ne).ge
  refine ⟨hkkt_θ, fun i hi ↦ (hsigns i).1 ((Set.ext_iff.1 hact_eq i).1 hi), hact_eq,
    fun x ν lam hz_mem ↦ ?_⟩
  have hiff := hiff_prod hθ_p (hUz_sub (x, ν, lam) hz_mem)
  exact ⟨fun h0 ↦ (hiff.1 h0).symm, fun heq ↦ hiff.2 heq.symm⟩

end FiaccoSensitivity

/-! ### 5. Positive Semidefiniteness and Exact Kernel of the Primal Inverse-KKT Block -/

section PrimalInverseKKTBlockDefs
variable {ιX P ιEq ιIneq : Type*} [DecidableEq ιX] [Fintype ιEq] [DecidableEq ιEq]
  [Fintype ιIneq] [DecidableEq ιIneq]

/-- Top-left primal (`ιX × ιX`) block of `(Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹`. -/
@[expose] noncomputable def primalInvKKTBlock [Fintype ιX]
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x₀ : EuclideanSpace ℝ ιX) (θ₀ : P) (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) : Matrix ιX ιX ℝ :=
  (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹.submatrix Sum.inl Sum.inl

theorem primalInvKKTBlock_def [Fintype ιX] (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq)
    (x₀ : EuclideanSpace ℝ ιX) (θ₀ : P) (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) :
    Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ =
      (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹.submatrix Sum.inl Sum.inl := rfl

@[simp, grind =] theorem primalInvKKTBlock_apply [Fintype ιX]
    (Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq) (x₀ : EuclideanSpace ℝ ιX) (θ₀ : P)
    (ν₀ : ιEq → ℝ) (lam₀ : ιIneq → ℝ) (k₁ k₂ : ιX) :
    Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ k₁ k₂ =
      (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ (Sum.inl k₁) (Sum.inl k₂) := rfl

end PrimalInverseKKTBlockDefs

section PrimalInverseKKTBlock
variable {ιX P ιEq ιIneq : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιEq] [DecidableEq ιEq]
  [Fintype ιIneq] [DecidableEq ιIneq]

private lemma primalInvKKTBlock_system {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀)
    (r : ιX → ℝ) :
    let z := (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *ᵥ Sum.elim r 0
    let u : ιX → ℝ := z ∘ Sum.inl
    let v : ιEq → ℝ := z ∘ Sum.inr ∘ Sum.inl
    let w : ιIneq → ℝ := z ∘ Sum.inr ∘ Sum.inr
    u = Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r ∧
      hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u +
        (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w = r ∧
      Q.eqJacX x₀ θ₀ *ᵥ u = 0 ∧
      (∀ i, Q.ineqCon i x₀ θ₀ = 0 → (Q.ineqJacX x₀ θ₀ *ᵥ u) i = 0) ∧
      (∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0) ∧
      WithLp.toLp 2 u ∈ Q.criticalCone x₀ θ₀ lam₀ := by
  intro z u v w
  let K := Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀
  have hKKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K
    ((Matrix.isUnit_iff_isUnit_det K).1 (Q.isUnit_kktJacobianMatrix hkkt hlicq hsc hsosc))
  have hu_eq : u = Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r := by
    ext k; simp [u, z, primalInvKKTBlock, mulVec, dotProduct, Fintype.sum_sum_type]
  have hz_eta : z = Sum.elim u (Sum.elim v w) := by ext (k | j | i) <;> rfl
  have hKz : K *ᵥ Sum.elim u (Sum.elim v w) = Sum.elim r 0 := by
    rw [← hz_eta]
    change K *ᵥ (K⁻¹ *ᵥ Sum.elim r 0) = Sum.elim r 0
    rw [Matrix.mulVec_mulVec, hKKinv, Matrix.one_mulVec]
  exact ⟨hu_eq, kktJacobianMatrix_mulVec_elim_right_zero hkkt hsc hKz⟩

private lemma dotProduct_primalInvKKTBlock_mulVec_eq
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀)
    (r₁ r₂ : ιX → ℝ) :
    r₂ ⬝ᵥ (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r₁) =
      (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r₁) ⬝ᵥ
        (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ
          (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r₂)) := by
  obtain ⟨hu₁, _, heq₁, hact₁, _, _⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r₁
  obtain ⟨hu₂, hrow1₂, _, _, hinact₂, _⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r₂
  let u₁ := ((Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *ᵥ Sum.elim r₁ 0) ∘ Sum.inl
  let u₂ := ((Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *ᵥ Sum.elim r₂ 0) ∘ Sum.inl
  let v₂ := ((Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *ᵥ Sum.elim r₂ 0) ∘ Sum.inr ∘ Sum.inl
  let w₂ := ((Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀)⁻¹ *ᵥ Sum.elim r₂ 0) ∘ Sum.inr ∘ Sum.inr
  change r₂ ⬝ᵥ (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r₁) = _
  rw [← hu₁, ← hu₂]
  change r₂ ⬝ᵥ u₁ = u₁ ⬝ᵥ (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u₂)
  have hr₂ : r₂ = hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀ *ᵥ u₂ +
      (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v₂ + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w₂ := hrow1₂.symm
  conv_lhs => rw [dotProduct_comm, hr₂]
  rw [dotProduct_add, dotProduct_add]
  obtain ⟨hd_eq, hd_ineq⟩ := dotProduct_constraintJac_transpose_eq_zero heq₁ hact₁ hinact₂
  rw [hd_eq, hd_ineq, add_zero, add_zero]

/-- Symmetry of `Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀` under `HasC2Regularity`, `IsKKT`, `HasLICQ`,
`HasStrictComplementarity`, and `HasSOSC`. -/
theorem isSymm_primalInvKKTBlock [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).IsSymm := by
  let X := Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀
  let H := hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀
  have hHsymm : H.IsSymm := hessianMatrix_isSymm (hC2.contDiffAt_lagrangian_x ν₀ lam₀)
  ext k₁ k₂; change X k₂ k₁ = X k₁ k₂
  have h1 := dotProduct_primalInvKKTBlock_mulVec_eq hkkt hlicq hsc hsosc
    (Pi.single k₁ 1) (Pi.single k₂ 1)
  have h2 := dotProduct_primalInvKKTBlock_mulVec_eq hkkt hlicq hsc hsosc
    (Pi.single k₂ 1) (Pi.single k₁ 1)
  have hq : (X *ᵥ Pi.single k₁ 1) ⬝ᵥ (H *ᵥ (X *ᵥ Pi.single k₂ 1)) =
      (X *ᵥ Pi.single k₂ 1) ⬝ᵥ (H *ᵥ (X *ᵥ Pi.single k₁ 1)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hHsymm.eq, dotProduct_comm]
  have hev : ∀ a b : ιX, Pi.single a (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single b (1 : ℝ)) = X a b :=
    fun a b ↦ by simp
  calc X k₂ k₁ = Pi.single k₂ (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single k₁ (1 : ℝ)) := (hev k₂ k₁).symm
    _ = Pi.single k₁ (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single k₂ (1 : ℝ)) := by
          dsimp only [X, H] at hq ⊢; rw [h1, hq, ← h2]
    _ = X k₁ k₂ := hev k₁ k₂

/-- Positive semidefiniteness of `Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀` under `HasC2Regularity`,
`IsKKT`, `HasLICQ`, `HasStrictComplementarity`, and `HasSOSC`. -/
theorem posSemidef_primalInvKKTBlock [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀) :
    (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).PosSemidef := by
  have hsymm : (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).IsHermitian :=
    Q.isSymm_primalInvKKTBlock hC2 hkkt hlicq hsc hsosc
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun r ↦ ?_
  change 0 ≤ r ⬝ᵥ (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r)
  rw [dotProduct_primalInvKKTBlock_mulVec_eq hkkt hlicq hsc hsosc r r]
  obtain ⟨hu, _, _, _, _, hu_cone⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r
  set u := Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r; rw [hu] at hu_cone
  by_cases h0 : u = 0
  · simp [h0]
  · exact ((Q.hasSOSC_iff_hessianMatrix x₀ θ₀ ν₀ lam₀).1 hsosc _ hu_cone
      (fun h ↦ h0 (congr_arg WithLp.ofLp h))).le

/-- Exact kernel characterization of `Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀`: `X *ᵥ r = 0` iff
`r` lies in the span of equality constraint gradients and active inequality constraint gradients. -/
theorem primalInvKKTBlock_mulVec_eq_zero_iff
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀)
    (r : ιX → ℝ) :
    Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r = 0 ↔
      ∃ (v : ιEq → ℝ) (w : ιIneq → ℝ),
        (∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0) ∧
        r = (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w := by
  refine ⟨fun hXr ↦ ?_, fun ⟨v, w, hw_inact, hr⟩ ↦ ?_⟩
  · -- Forward: read `r` from the first row of `K * K⁻¹ (r, 0, 0) = (r, 0, 0)` when `X *ᵥ r = 0`.
    obtain ⟨hu, hrow1, _, _, hw_inact, _⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r
    rw [hu, hXr, mulVec_zero, zero_add] at hrow1
    exact ⟨_, _, hw_inact, hrow1.symm⟩
  · -- Backward: verify `K *ᵥ (0, v, w) = (r, 0, 0)` and left-multiply by `K⁻¹`.
    let K := Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀
    have hKinvK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K
      ((Matrix.isUnit_iff_isUnit_det K).1 (Q.isUnit_kktJacobianMatrix hkkt hlicq hsc hsosc))
    have hKvec : K *ᵥ Sum.elim (0 : ιX → ℝ) (Sum.elim v w) = Sum.elim r 0 := by
      rw [Q.kktJacobianMatrix_mulVec x₀ θ₀ ν₀ lam₀ 0 v w]
      ext (k | j | i)
      · simp [hr]
      · simp
      · simp only [Sum.elim_inr, mulVec_zero, Pi.zero_apply, mul_zero, zero_add]
        by_cases hi : Q.ineqCon i x₀ θ₀ = 0 <;> [simp [hi]; simp [hw_inact i hi]]
    have hsol : K⁻¹ *ᵥ Sum.elim r 0 = Sum.elim (0 : ιX → ℝ) (Sum.elim v w) := by
      rw [← hKvec, Matrix.mulVec_mulVec, hKinvK, Matrix.one_mulVec]
    obtain ⟨hu, _, _, _, _, _⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r
    rw [← hu]; ext k; exact congr_fun hsol (Sum.inl k)

/-- Quadratic-form vanishing equivalence `r ⬝ᵥ (X *ᵥ r) = 0 ↔ X *ᵥ r = 0`. -/
theorem dotProduct_primalInvKKTBlock_mulVec_eq_zero_iff
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀) (hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀)
    (r : ιX → ℝ) :
    r ⬝ᵥ (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r) = 0 ↔
      Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r = 0 := by
  refine ⟨fun hquad ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rw [dotProduct_primalInvKKTBlock_mulVec_eq hkkt hlicq hsc hsosc r r] at hquad
  obtain ⟨hu, _, _, _, _, hu_cone⟩ := primalInvKKTBlock_system hkkt hlicq hsc hsosc r
  set u := Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r; rw [hu] at hu_cone
  by_contra hne
  exact (((Q.hasSOSC_iff_hessianMatrix x₀ θ₀ ν₀ lam₀).1 hsosc _ hu_cone
    (fun h ↦ hne (congr_arg WithLp.ofLp h))).ne') hquad

/-- Convenience specialization: positive semidefiniteness of `primalInvKKTBlock` when the primal
Lagrangian Hessian matrix is globally `Matrix.PosDef`. -/
theorem posSemidef_primalInvKKTBlock_of_posDef [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hC2 : Q.HasC2Regularity x₀ θ₀) (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀)
    (hlicq : Q.HasLICQ x₀ θ₀) (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hpos : (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀).PosDef) :
    (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).PosSemidef :=
  Q.posSemidef_primalInvKKTBlock hC2 hkkt hlicq hsc (Q.hasSOSC_of_posDef_hessianMatrix hpos)

/-- Convenience specialization: exact kernel characterization of `primalInvKKTBlock` when the primal
Lagrangian Hessian matrix is globally `Matrix.PosDef`. -/
theorem primalInvKKTBlock_mulVec_eq_zero_iff_of_posDef
    {Q : ParametricNLP (EuclideanSpace ℝ ιX) P ιEq ιIneq}
    {x₀ : EuclideanSpace ℝ ιX} {θ₀ : P} {ν₀ : ιEq → ℝ} {lam₀ : ιIneq → ℝ}
    (hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀) (hlicq : Q.HasLICQ x₀ θ₀)
    (hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀)
    (hpos : (hessianMatrix (fun y ↦ Q.lagrangian y θ₀ ν₀ lam₀) x₀).PosDef) (r : ιX → ℝ) :
    Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ r = 0 ↔
      ∃ (v : ιEq → ℝ) (w : ιIneq → ℝ),
        (∀ i, Q.ineqCon i x₀ θ₀ ≠ 0 → w i = 0) ∧
        r = (Q.eqJacX x₀ θ₀)ᵀ *ᵥ v + (Q.ineqJacX x₀ θ₀)ᵀ *ᵥ w :=
  Q.primalInvKKTBlock_mulVec_eq_zero_iff hkkt hlicq hsc (Q.hasSOSC_of_posDef_hessianMatrix hpos) r

end PrimalInverseKKTBlock

end ParametricNLP

/-! ### 6. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma strictConvexOn_pow_four_real : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
  refine ⟨convex_univ, fun a _ b _ hab u v hu hv huv ↦ ?_⟩
  have hsub : u * a ^ 4 + v * b ^ 4 - (u * a + v * b) ^ 4 =
      u * v * (a ^ 2 - b ^ 2) ^ 2 + 2 * u * v * (u * a + v * b) ^ 2 * (a - b) ^ 2 +
        u ^ 2 * v ^ 2 * (a - b) ^ 4 := by
    rw [show u = 1 - v by linarith]; ring
  have hterm3 : 0 < u ^ 2 * v ^ 2 * (a - b) ^ 4 :=
    mul_pos (mul_pos (pow_pos hu 2) (pow_pos hv 2)) (Even.pow_pos (by decide) (sub_ne_zero.2 hab))
  have hterm1 : 0 ≤ u * v * (a ^ 2 - b ^ 2) ^ 2 := by positivity
  have hterm2 : 0 ≤ 2 * u * v * (u * a + v * b) ^ 2 * (a - b) ^ 2 := by positivity
  dsimp only [smul_eq_mul]; linarith

/-- **Positive planar witness**: a strongly convex parametric quadratic program on
`EuclideanSpace ℝ (Fin 2)` with an active inequality constraint `-x_0 ≤ 0` satisfying all
hypotheses of Fiacco's sensitivity theorem (`HasC2Regularity`, `IsKKT`, `HasLICQ`,
`HasStrictComplementarity`, `HasSOSC`), with invertible KKT Jacobian and nonzero positive
semidefinite `primalInvKKTBlock` whose kernel is nontrivial and spanned by the active constraint
gradient. -/
theorem exists_constrained_qp_fiacco_witness_fin2 :
    ∃ (Q : ParametricNLP (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 2))
      (ν₀ : Fin 0 → ℝ) (lam₀ : Fin 1 → ℝ),
      Q.HasC2Regularity x₀ θ₀ ∧ Q.IsKKT x₀ θ₀ ν₀ lam₀ ∧ Q.HasLICQ x₀ θ₀ ∧
      Q.HasStrictComplementarity x₀ θ₀ lam₀ ∧ Q.HasSOSC x₀ θ₀ ν₀ lam₀ ∧
      IsUnit (Q.kktJacobianMatrix x₀ θ₀ ν₀ lam₀) ∧
      (Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀).PosSemidef ∧
      Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ ≠ 0 ∧
      Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ ![1, 0] = 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let Q : ParametricNLP (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 1) :=
    { obj := fun x θ ↦ (1 / 2 : ℝ) * ((p0 x - p0 θ) ^ 2 + (p1 x - p1 θ) ^ 2)
      eqCon := Fin.elim0
      ineqCon := fun _ x _ ↦ -p0 x }
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 2]
  let ν₀ : Fin 0 → ℝ := Fin.elim0
  let lam₀ : Fin 1 → ℝ := fun _ ↦ 1
  -- Step 1: Verify $C^2$ regularity and compute the first derivative of the Lagrangian.
  have hC2 : Q.HasC2Regularity x₀ θ₀ := by
    refine ⟨?_, fun j ↦ Fin.elim0 j, fun _ ↦ (p0.contDiff.comp contDiff_fst).neg.contDiffAt⟩
    have hc0 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p0 u.1 - p0 u.2) := (p0.contDiff.comp contDiff_fst).sub (p0.contDiff.comp contDiff_snd)
    have hc1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p1 u.1 - p1 u.2) := (p1.contDiff.comp contDiff_fst).sub (p1.contDiff.comp contDiff_snd)
    exact (contDiff_const.mul ((hc0.pow 2).add (hc1.pow 2))).contDiffAt
  have hfderiv_g : ∀ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun y ↦ -p0 y) x = -p0 :=
    fun _ ↦ p0.hasFDerivAt.neg.fderiv
  have hfderiv_L : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀)
        ((p0 y + 1) • p0 + (p1 y - 2) • p1 - p0) y := fun y ↦ by
    have h0 := (((p0.hasFDerivAt (x := y)).sub_const (p0 θ₀)).pow 2)
    have h1 := (((p1.hasFDerivAt (x := y)).sub_const (p1 θ₀)).pow 2)
    have hobj := ((h0.fun_add h1).const_mul (1 / 2 : ℝ))
    have hlag : (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀) =
        fun z ↦ (1 / 2 : ℝ) * ((p0 z - p0 θ₀) ^ 2 + (p1 z - p1 θ₀) ^ 2) + -p0 z := by
      ext z; simp [Q, ParametricNLP.lagrangian_apply, ν₀, lam₀]
    rw [hlag]
    refine (hobj.fun_add p0.hasFDerivAt.neg).congr_fderiv ?_
    ext v; simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, neg_apply, θ₀,
      p0, p1]; simp; ring
  -- Step 2: Check KKT, LICQ, strict complementarity, and positive-definite Hessian (giving SOSC).
  have hkkt : Q.IsKKT x₀ θ₀ ν₀ lam₀ := by
    refine ⟨fun j ↦ Fin.elim0 j, fun _ ↦ by simp [Q, x₀, p0], fun _ ↦ by simp [lam₀],
      fun _ ↦ by simp [Q, x₀, lam₀, p0], ?_⟩
    rw [(hfderiv_L x₀).fderiv]; ext v; simp [x₀, p0, p1]
  have hlicq : Q.HasLICQ x₀ θ₀ := by
    rw [Q.hasLICQ_iff_forall_sum_eq_zero]; intro v w _ hsum
    have hw0 : w 0 = 0 := by
      have hev := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦
        L (EuclideanSpace.single 0 1)) hsum
      have hfg : fderiv ℝ (fun y ↦ Q.ineqCon 0 y θ₀) x₀ = -p0 := hfderiv_g x₀
      simpa [hfg, p0] using hev
    exact ⟨funext fun j ↦ Fin.elim0 j, funext fun i ↦ by fin_cases i; exact hw0⟩
  have hsc : Q.HasStrictComplementarity x₀ θ₀ lam₀ := fun _ _ ↦ by simp [lam₀]
  have hhess_eq : hessianMatrix (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀) x₀ = 1 := by
    have hf1 : fderiv ℝ (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀) =
        fun y ↦ (p0 y + 1) • p0 + (p1 y - 2) • p1 - p0 := funext fun y ↦ (hfderiv_L y).fderiv
    have hf2 : HasFDerivAt (fderiv ℝ (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀))
        (p0.smulRight p0 + p1.smulRight p1) x₀ := by
      rw [hf1]
      exact ((((p0.hasFDerivAt (x := x₀)).add_const 1).smul_const p0).fun_add
        (((p1.hasFDerivAt (x := x₀)).sub_const 2).smul_const p1)).sub_const p0 |>.congr_fderiv rfl
    ext j k; rw [hessianMatrix_apply, hf2.fderiv]; fin_cases j <;> fin_cases k <;> simp [p0, p1]
  have hpos : (hessianMatrix (fun z ↦ Q.lagrangian z θ₀ ν₀ lam₀) x₀).PosDef := by
    rw [hhess_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    simp only [star_trivial, one_mulVec, dotProduct]
    refine Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩
  have hsosc : Q.HasSOSC x₀ θ₀ ν₀ lam₀ := Q.hasSOSC_of_posDef_hessianMatrix hpos
  -- Step 3: Verify `primalInvKKTBlock ≠ 0` and `[1, 0] ∈ ker(primalInvKKTBlock)`.
  have hfg0 : fderiv ℝ (fun y ↦ Q.ineqCon 0 y θ₀) x₀ = -p0 := hfderiv_g x₀
  have hker_e0 : Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ ![1, 0] = 0 := by
    rw [Q.primalInvKKTBlock_mulVec_eq_zero_iff hkkt hlicq hsc hsosc]
    refine ⟨Fin.elim0, fun _ ↦ -1, fun _ hne ↦ absurd (by simp [Q, x₀, p0]) hne, ?_⟩
    ext k; fin_cases k <;>
      simp [ParametricNLP.ineqJacX_apply, hfg0, p0, mulVec, dotProduct]
  have hne_zero : Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ ≠ 0 := fun hzero ↦ by
    have h0 : Q.primalInvKKTBlock x₀ θ₀ ν₀ lam₀ *ᵥ ![0, 1] = 0 := by simp [hzero]
    obtain ⟨v, w, _, hr⟩ :=
      (Q.primalInvKKTBlock_mulVec_eq_zero_iff hkkt hlicq hsc hsosc ![0, 1]).1 h0
    have hr1 := congr_fun hr 1
    simp [ParametricNLP.ineqJacX_apply, hfg0, p0, mulVec, dotProduct] at hr1
  exact ⟨Q, x₀, θ₀, ν₀, lam₀, hC2, hkkt, hlicq, hsc, hsosc,
    Q.isUnit_kktJacobianMatrix hkkt hlicq hsc hsosc,
    Q.posSemidef_primalInvKKTBlock hC2 hkkt hlicq hsc hsosc, hne_zero, hker_e0⟩

/-- **Sharpness witness (strict convexity without SOSC fails KKT nonsingularity)**: the
unconstrained $C^\infty$ parametric quartic program `obj x θ = (x_0 - θ_0) ^ 4` on
`EuclideanSpace ℝ (Fin 1)` at `(x₀, θ₀) = (0, 0)` has strictly convex objective slice
`x ↦ Q.obj x 0` on `Set.univ` and satisfies `HasC2Regularity`, `IsKKT`, `HasLICQ`, and
`HasStrictComplementarity`, yet `HasSOSC` fails and `Q.kktJacobianMatrix 0 0 ν₀ lam₀ = 0` is not a
unit. -/
theorem exists_strictConvex_quartic_not_hasSOSC_not_isUnit_fin1 :
    ∃ (Q : ParametricNLP (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (Fin 0) (Fin 0)),
      let ν₀ : Fin 0 → ℝ := Fin.elim0
      let lam₀ : Fin 0 → ℝ := Fin.elim0
      ContDiff ℝ ⊤ (Function.uncurry Q.obj) ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ Q.obj x 0) ∧
      Q.HasC2Regularity 0 0 ∧ Q.IsKKT 0 0 ν₀ lam₀ ∧ Q.HasLICQ 0 0 ∧
      Q.HasStrictComplementarity 0 0 lam₀ ∧ ¬ Q.HasSOSC 0 0 ν₀ lam₀ ∧
      Q.kktJacobianMatrix 0 0 ν₀ lam₀ = 0 ∧ ¬ IsUnit (Q.kktJacobianMatrix 0 0 ν₀ lam₀) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Q : ParametricNLP (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (Fin 0) (Fin 0) :=
    { obj := fun x θ ↦ (p0 x - p0 θ) ^ 4, eqCon := Fin.elim0, ineqCon := Fin.elim0 }
  refine ⟨Q, ?_⟩; dsimp only
  have hsmooth : ContDiff ℝ ⊤ (Function.uncurry Q.obj) :=
    ((p0.contDiff.comp contDiff_fst).sub (p0.contDiff.comp contDiff_snd)).pow 4
  have hstrict : StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Q.obj x 0) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have h0 : p0 x ≠ p0 y := fun h ↦ hxy (by ext i; fin_cases i; exact h)
    simpa [Q, p0] using strictConvexOn_pow_four_real.2 trivial trivial h0 ha hb hab
  have hC2 : Q.HasC2Regularity 0 0 :=
    ⟨(hsmooth.of_le le_top).contDiffAt, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  have hfderiv1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z ↦ Q.lagrangian z 0 Fin.elim0 Fin.elim0)
        ((4 * (p0 y) ^ 3) • p0) y := fun y ↦ by
    have hlag : (fun z ↦ Q.lagrangian z 0 Fin.elim0 Fin.elim0) = fun z ↦ (p0 z) ^ 4 := by
      ext z; simp [Q, ParametricNLP.lagrangian_apply]
    rw [hlag]; exact ((p0.hasFDerivAt (x := y)).pow 4).congr_fderiv (by ext v; simp)
  have hfderiv2 :
      HasFDerivAt (𝕜 := ℝ) (fderiv ℝ (fun z ↦ Q.lagrangian z 0 Fin.elim0 Fin.elim0)) 0 0 := by
    rw [show fderiv ℝ (fun z ↦ Q.lagrangian z 0 Fin.elim0 Fin.elim0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (4 * (p0 y) ^ 3) • p0 from
      funext fun y ↦ (hfderiv1 y).fderiv]
    exact ((((p0.hasFDerivAt (x := 0)).pow 3).const_mul 4).smul_const p0).congr_fderiv
      (by ext u v; simp)
  have hkkt : Q.IsKKT 0 0 Fin.elim0 Fin.elim0 :=
    ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      by rw [(hfderiv1 0).fderiv]; simp⟩
  have hlicq : Q.HasLICQ 0 0 := by rw [Q.hasLICQ_iff]; exact linearIndependent_empty_type
  have hsc : Q.HasStrictComplementarity 0 0 Fin.elim0 := fun i ↦ Fin.elim0 i
  have hnot_sosc : ¬ Q.HasSOSC 0 0 Fin.elim0 Fin.elim0 := fun hsosc ↦ by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he0_ne : e0 ≠ 0 := fun h0 ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0; simp [e0] at this
    have hpos := hsosc e0 ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩ he0_ne
    rw [hfderiv2.fderiv] at hpos; simp at hpos
  have hkkt_mat_zero : Q.kktJacobianMatrix 0 0 Fin.elim0 Fin.elim0 = 0 := by
    ext (k | j | i) (k' | j' | i')
    · rw [ParametricNLP.kktJacobianMatrix_inl_inl, hessianMatrix_apply, hfderiv2.fderiv]; simp
    all_goals first
      | exact Fin.elim0 j' | exact Fin.elim0 i' | exact Fin.elim0 j | exact Fin.elim0 i
  have hnot_unit : ¬ IsUnit (Q.kktJacobianMatrix 0 0 Fin.elim0 Fin.elim0) := by
    rw [hkkt_mat_zero]
    have : Nontrivial (Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 0) (Fin 1 ⊕ Fin 0 ⊕ Fin 0) ℝ) :=
      ⟨1, 0, fun h10 ↦ by
        have h := congr_fun (congr_fun h10 (Sum.inl 0)) (Sum.inl 0); norm_num at h⟩
    exact not_isUnit_zero
  exact ⟨hsmooth, hstrict, hC2, hkkt, hlicq, hsc, hnot_sosc, hkkt_mat_zero, hnot_unit⟩

/-- **Sharpness witness (non-differentiability of the KKT trajectory without SOSC)**: for the
unconstrained $C^\infty$ tilted quartic program `obj x θ = x_0 ^ 4 - θ_0 * x_0` on
`EuclideanSpace ℝ (Fin 1)` at `(x₀, θ₀) = (0, 0)`, every objective slice `x ↦ Q.obj x θ` is
strictly convex on `Set.univ` and `HasC2Regularity`, `IsKKT`, `HasLICQ`, and
`HasStrictComplementarity` all hold at `(0, 0)`, yet no primal trajectory `xSol` with `xSol 0 = 0`
satisfying `Q.IsKKT (xSol θ) θ ν₀ lam₀` near `0` is differentiable at `0`. -/
theorem exists_strictConvex_quartic_no_differentiable_kkt_trajectory_fin1 :
    ∃ (Q : ParametricNLP (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (Fin 0) (Fin 0)),
      let ν₀ : Fin 0 → ℝ := Fin.elim0
      let lam₀ : Fin 0 → ℝ := Fin.elim0
      ContDiff ℝ ⊤ (Function.uncurry Q.obj) ∧
      (∀ θ, StrictConvexOn ℝ Set.univ (fun x ↦ Q.obj x θ)) ∧
      Q.HasC2Regularity 0 0 ∧ Q.IsKKT 0 0 ν₀ lam₀ ∧ Q.HasLICQ 0 0 ∧
      Q.HasStrictComplementarity 0 0 lam₀ ∧
      ¬ ∃ xSol : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        xSol 0 = 0 ∧ DifferentiableAt ℝ xSol 0 ∧ ∀ᶠ θ in 𝓝 0, Q.IsKKT (xSol θ) θ ν₀ lam₀ := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Q : ParametricNLP (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (Fin 0) (Fin 0) :=
    { obj := fun x θ ↦ (p0 x) ^ 4 - p0 θ * p0 x, eqCon := Fin.elim0, ineqCon := Fin.elim0 }
  refine ⟨Q, ?_⟩; dsimp only
  have hsmooth : ContDiff ℝ ⊤ (Function.uncurry Q.obj) :=
    ((p0.contDiff.comp contDiff_fst).pow 4).sub
      ((p0.contDiff.comp contDiff_snd).mul (p0.contDiff.comp contDiff_fst))
  have hstrict : ∀ θ, StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ Q.obj x θ) :=
    fun θ ↦ ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
      have h0 : p0 x ≠ p0 y := fun h ↦ hxy (by ext i; fin_cases i; exact h)
      have hpow := strictConvexOn_pow_four_real.2 trivial trivial h0 ha hb hab
      dsimp only [Q, smul_eq_mul] at hpow ⊢
      have hmap : p0 (a • x + b • y) = a * p0 x + b * p0 y := by simp
      rw [hmap]; nlinarith⟩
  have hC2 : Q.HasC2Regularity 0 0 :=
    ⟨(hsmooth.of_le le_top).contDiffAt, fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩
  have hfderiv_L : ∀ (y θ : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun z ↦ Q.lagrangian z θ Fin.elim0 Fin.elim0)
        ((4 * (p0 y) ^ 3 - p0 θ) • p0) y :=
    fun y θ ↦ by
      have hlag : (fun z ↦ Q.lagrangian z θ Fin.elim0 Fin.elim0) =
          fun z ↦ (p0 z) ^ 4 - p0 θ * p0 z := by
        ext z; simp [Q, ParametricNLP.lagrangian_apply]
      rw [hlag]
      exact (((p0.hasFDerivAt (x := y)).pow 4).fun_sub
        ((p0.hasFDerivAt (x := y)).const_mul (p0 θ))).congr_fderiv (by ext v; simp; ring)
  have hkkt : Q.IsKKT 0 0 Fin.elim0 Fin.elim0 :=
    ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      by rw [(hfderiv_L 0 0).fderiv]; simp⟩
  have hlicq : Q.HasLICQ 0 0 := by rw [Q.hasLICQ_iff]; exact linearIndependent_empty_type
  have hsc : Q.HasStrictComplementarity 0 0 Fin.elim0 := fun i ↦ Fin.elim0 i
  refine ⟨hsmooth, hstrict, hC2, hkkt, hlicq, hsc, ?_⟩
  rintro ⟨xSol, hx0, hdiff, hev_kkt⟩
  have hev_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ p0 θ) =ᶠ[𝓝 0]
      fun θ ↦ 4 * (p0 (xSol θ)) ^ 3 := by
    filter_upwards [hev_kkt] with θ hθ
    have hstat := hθ.stationarity; rw [(hfderiv_L (xSol θ) θ).fderiv] at hstat
    have hev0 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) ↦
      L (EuclideanSpace.single 0 1)) hstat
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply, p0,
      EuclideanSpace.coe_proj, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same,
      mul_one] at hev0 ⊢
    linarith
  have hd_rhs : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ 4 * (p0 (xSol θ)) ^ 3) 0 0 :=
    ((((p0.hasFDerivAt.comp 0 hdiff.hasFDerivAt).pow 3).const_mul 4).congr_fderiv
      (by ext v; simp [hx0]))
  have hp0_zero : p0 = 0 :=
    (p0.hasFDerivAt (x := 0)).unique (hd_rhs.congr_of_eventuallyEq hev_eq)
  have h10 := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) ↦
    L (EuclideanSpace.single 0 1)) hp0_zero
  simp [p0] at h10

end Witnesses

end Optimization
