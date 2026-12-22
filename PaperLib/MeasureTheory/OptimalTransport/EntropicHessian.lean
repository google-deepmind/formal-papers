/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import PaperLib.MeasureTheory.OptimalTransport.EntropicRegularity
import PaperLib.Probability.LogSobolev.BakryEmery
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convex.Hessian

/-!
# Conditional Covariance Identity and Entropic Hessian Contraction

This module proves the Chewi–Pooladian entropic contraction theorem under standard Lean axioms by
combining Schrödinger strong duality under a subgaussian target measure with the conditional
covariance formula for the entropic Hessian, completion-of-the-square Hölder strong convexity of
the dual potential, and the Bakry–Émery logarithmic Sobolev / Poincaré variance inequality.

## Main declarations

* `MeasureTheory.norm_iteratedFDeriv_two_le_of_quad`: bounds `‖iteratedFDeriv ℝ 2 φ x‖ ≤ C` for a
  `C²` scalar function `φ` on a real inner product space from `0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫ ≤
  C * ‖v‖ ^ 2`.
* `MeasureTheory.hessian_quad_eq_conditional_variance`: proves the second-order Schrödinger
  cumulant identity `⟪fderiv ℝ (∇ φ) x v, v⟫ = ε⁻¹ * variance (fun y ↦ ⟪y, v⟫) π_ε^x` by
  two-point exponential domination along lines.
* `MeasureTheory.strongConvexOn_dual_of_hessian_le`: deduces `(ε * α + M)⁻¹`-strong convexity of
  the dual Schrödinger potential `ψ` from `∇² V ≼ α I` and `‖D² φ‖ ≤ M` via Gaussian completion of
  the square and Hölder's inequality.
* `MeasureTheory.chewi_pooladian_hessian_le`: establishes the sharp Chewi–Pooladian Hessian bound
  `‖iteratedFDeriv ℝ 2 φ x‖ ≤ (1 / 2) * (√(4 * α / β + ε ^ 2 * α ^ 2) - ε * α)` for any smooth
  Schrödinger potential pair solving the marginal system under `∇² V ≼ α I` and `∇² W ≽ β I`.
* `MeasureTheory.chewi_pooladian_entropic_contraction_proof`: constructs smooth/measurable
  `L¹`-integrable Schrödinger potentials `(φ, ψ)` and proves the uniform Hessian contraction bound
  for `μ = e^{-V} dx` (`HasFiniteMoment 2 μ`, `∇² V ≼ α I`) and `ν = e^{-W} dy` (`∇² W ≽ β I`).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Symmetric Hessian Operator Norm and Second-Order Strong Convexity Bridges -/

section CalculusHelpers

private lemma inner_fderiv_grad_eq_fderiv2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ) (x v w : E) :
    ⟪fderiv ℝ (∇ φ) x v, w⟫ = fderiv ℝ (fderiv ℝ φ) x v w := by
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
    ext z; simp [gradient]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (∇ φ) x v =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) x v) := by
    rw [heq, fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hdiff,
      LinearIsometryEquiv.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [hcomp, InnerProductSpace.toDual_symm_apply]

private lemma inner_fderiv_grad_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ) (x v w : E) :
    ⟪fderiv ℝ (∇ φ) x v, w⟫ = ⟪v, fderiv ℝ (∇ φ) x w⟫ := by
  rw [inner_fderiv_grad_eq_fderiv2 hφ2 x v w, ← real_inner_comm v _,
    inner_fderiv_grad_eq_fderiv2 hφ2 x w v]
  exact ((hφ2.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w

/-- **Quadratic form bound for the second Fréchet derivative**: if `φ : E → ℝ` is `C²` on a
complete real inner product space and `0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫ ≤ C * ‖v‖ ^ 2` for all `v : E`
(`0 ≤ C`), then `‖iteratedFDeriv ℝ 2 φ x‖ ≤ C`. -/
theorem norm_iteratedFDeriv_two_le_of_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    {x : E} {C : ℝ} (hC : 0 ≤ C)
    (hnn : ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫)
    (hle : ∀ v : E, ⟪fderiv ℝ (∇ φ) x v, v⟫ ≤ C * ‖v‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 φ x‖ ≤ C := by
  let H : E →L[ℝ] E := fderiv ℝ (∇ φ) x
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
    ext z; simp [gradient]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : H =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) x) := by
    dsimp only [H]
    rw [heq, fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hdiff,
      LinearIsometryEquiv.fderiv]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
  rw [← hnorm2]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hv_norm : ‖fderiv ℝ (fderiv ℝ φ) x v‖ = ‖H v‖ := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact (LinearIsometryEquiv.norm_map _ _).symm
  rw [hv_norm]
  let S : E →L[ℝ] E := H - (C / 2) • ContinuousLinearMap.id ℝ E
  have hS_symm : ∀ u w : E, ⟪S u, w⟫ = ⟪u, S w⟫ := fun u w ↦ by
    dsimp only [S]
    rw [sub_apply, sub_apply, inner_sub_left,
      inner_sub_right, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    linarith [inner_fderiv_grad_symm hφ2 x u w]
  have hS_quad : ∀ z : E, |⟪S z, z⟫| ≤ (C / 2) * ‖z‖ ^ 2 := fun z ↦ by
    have hz_eq : ⟪S z, z⟫ = ⟪H z, z⟫ - (C / 2) * ‖z‖ ^ 2 := by
      dsimp only [S]
      rw [sub_apply, inner_sub_left, smul_apply,
        ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
    rw [hz_eq, abs_le]
    exact ⟨by linarith [hnn z], by linarith [hle z]⟩
  have hSv_le : ‖S v‖ ≤ (C / 2) * ‖v‖ := by
    by_cases hv0 : v = 0
    · subst hv0; simp
    by_cases hSv0 : S v = 0
    · rw [hSv0, norm_zero]; positivity
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hSv_pos : 0 < ‖S v‖ := norm_pos_iff.mpr hSv0
    let u : E := (‖v‖ / ‖S v‖) • S v
    have hu_norm : ‖u‖ = ‖v‖ := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hSv_pos.ne']
    have hvu_inner : ⟪S v, u⟫ = ‖v‖ * ‖S v‖ := by
      dsimp only [u]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hSv_pos.ne']
    have hpol : 4 * ⟪S v, u⟫ = ⟪S (v + u), v + u⟫ - ⟪S (v - u), v - u⟫ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, hS_symm u v, real_inner_comm u (S v)]
      ring
    have hpar : ‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ v u
      nlinarith [hu_norm]
    have h4 : 4 * (‖v‖ * ‖S v‖) ≤ 2 * C * ‖v‖ ^ 2 := by
      calc 4 * (‖v‖ * ‖S v‖)
          = ⟪S (v + u), v + u⟫ - ⟪S (v - u), v - u⟫ := by rw [← hvu_inner, hpol]
        _ ≤ |⟪S (v + u), v + u⟫| + |⟪S (v - u), v - u⟫| := by
            linarith [le_abs_self ⟪S (v + u), v + u⟫, neg_le_abs ⟪S (v - u), v - u⟫]
        _ ≤ (C / 2) * ‖v + u‖ ^ 2 + (C / 2) * ‖v - u‖ ^ 2 :=
            add_le_add (hS_quad (v + u)) (hS_quad (v - u))
        _ = (C / 2) * (‖v + u‖ ^ 2 + ‖v - u‖ ^ 2) := by ring
        _ = 2 * C * ‖v‖ ^ 2 := by rw [hpar]; ring
    nlinarith
  have hH_split : H v = S v + (C / 2) • v := by simp [S]
  calc ‖H v‖
      = ‖S v + (C / 2) • v‖ := by rw [hH_split]
    _ ≤ ‖S v‖ + ‖(C / 2) • v‖ := norm_add_le _ _
    _ = ‖S v‖ + (C / 2) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ (C / 2) * ‖v‖ + (C / 2) * ‖v‖ := by linarith [hSv_le]
    _ = C * ‖v‖ := by ring

private lemma strongConvexOn_of_grad_hessian_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {W : E → ℝ} {β : ℝ} (hW : ContDiff ℝ 2 W)
    (hhess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) :
    StrongConvexOn Set.univ β W := by
  refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hW fun y v ↦ ?_
  rw [← inner_fderiv_grad_eq_fderiv2 hW y v v]
  exact hhess y v

private lemma convexOn_quad_sub_of_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V φ : E → ℝ} {α M ε : ℝ}
    (hV2 : ContDiff ℝ 2 V) (hφ2 : ContDiff ℝ 2 φ) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hφ_hess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ((α + M / ε) / 2) * ‖x‖ ^ 2 - V x - ε⁻¹ * φ x) := by
  let Λ : ℝ := α + M / ε
  let B : E → ℝ := fun x ↦ (Λ / 2) * ‖x‖ ^ 2 - V x - ε⁻¹ * φ x
  have hB2 : ContDiff ℝ 2 B :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub hV2).sub (contDiff_const.mul hφ2)
  have hsc : StrongConvexOn Set.univ 0 B := by
    refine MeasureTheory.Measure.strongConvexOn_univ_of_fderiv2_ge hB2 fun x v ↦ ?_
    rw [zero_mul]
    let q : E → ℝ := fun z ↦ (Λ / 2) * ‖z‖ ^ 2
    have hq2 : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
    have hq_fd : fderiv ℝ q = fun z : E ↦ Λ • innerSL ℝ z := by
      ext z w
      have hd : HasFDerivAt q ((Λ / 2) • (2 • innerSL ℝ z)) z :=
        (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (Λ / 2)
      rw [hd.fderiv]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hq_fd2 : fderiv ℝ (fderiv ℝ q) x v v = Λ * ‖v‖ ^ 2 := by
      rw [hq_fd]
      have hd : HasFDerivAt (fun z : E ↦ Λ • innerSL ℝ z) (Λ • innerSL ℝ (E := E)) x :=
        (innerSL ℝ (E := E)).hasFDerivAt.const_smul Λ
      rw [hd.fderiv, smul_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
    have hV_diff1 : Differentiable ℝ V := hV2.differentiable two_ne_zero
    have hφ_diff1 : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
    have hq_diff1 : Differentiable ℝ q := hq2.differentiable two_ne_zero
    have hV_diff2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
      (hV2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hφ_diff2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hq_diff2 : DifferentiableAt ℝ (fderiv ℝ q) x :=
      (hq2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
    have hB_fd1 : fderiv ℝ B = fderiv ℝ q - fderiv ℝ V - ε⁻¹ • fderiv ℝ φ := by
      ext z w
      have hB_eq : B = q - V - ε⁻¹ • φ := by ext y; simp [B, q]
      have hd := (((hq_diff1 z).hasFDerivAt.sub (hV_diff1 z).hasFDerivAt).sub
        ((hφ_diff1 z).hasFDerivAt.const_smul ε⁻¹)).fderiv
      rw [hB_eq, hd]; simp
    have hB_fd2 : fderiv ℝ (fderiv ℝ B) x v v =
        fderiv ℝ (fderiv ℝ q) x v v - fderiv ℝ (fderiv ℝ V) x v v -
          ε⁻¹ * fderiv ℝ (fderiv ℝ φ) x v v := by
      have hd := ((hq_diff2.hasFDerivAt.sub hV_diff2.hasFDerivAt).sub
        (hφ_diff2.hasFDerivAt.const_smul ε⁻¹)).fderiv
      rw [hB_fd1, hd]; simp
    have hV_ub : fderiv ℝ (fderiv ℝ V) x v v ≤ α * ‖v‖ ^ 2 := by
      rw [← inner_fderiv_grad_eq_fderiv2 hV2 x v v]; exact hV_hess x v
    have hφ_ub : fderiv ℝ (fderiv ℝ φ) x v v ≤ M * ‖v‖ ^ 2 := by
      have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
        rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
      calc fderiv ℝ (fderiv ℝ φ) x v v
          ≤ ‖fderiv ℝ (fderiv ℝ φ) x v v‖ := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) x v‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ φ) x v).le_opNorm v
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ φ) x).le_opNorm v) (norm_nonneg v)
        _ = ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ ^ 2 := by rw [hnorm2]; ring
        _ ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hφ_hess x) (sq_nonneg ‖v‖)
    rw [hB_fd2, hq_fd2]
    have hε_inv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    have hmul_φ : ε⁻¹ * fderiv ℝ (fderiv ℝ φ) x v v ≤ (M / ε) * ‖v‖ ^ 2 := by
      calc ε⁻¹ * fderiv ℝ (fderiv ℝ φ) x v v
          ≤ ε⁻¹ * (M * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hφ_ub hε_inv
        _ = (M / ε) * ‖v‖ ^ 2 := by ring
    dsimp only [Λ]
    linarith
  simpa [strongConvexOn_iff_convex] using hsc

end CalculusHelpers

/-! ### 2. Conditional Covariance Identity and Hölder Dual Strong Convexity -/

section HessianAndDualConvexity

private lemma memLp_rpow_of_integrable_eh {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (hf_nonneg x), ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nonneg x) p)]
  exact ENNReal.ofReal_lt_top

private lemma schroedinger_rep_and_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {φ ψ : E → ℝ} (hψ : Measurable ψ)
    (hmarg : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) :
    (∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν) ∧
      (∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν)) ∧
      ConvexOn ℝ Set.univ φ ∧
      (ContDiff ℝ 2 φ → ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫) := by
  have hint : ∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν := fun x ↦ by
    have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    have hx := hmarg x
    rw [hsplit, integral_const_mul] at hx
    by_contra hnot
    rw [integral_undef hnot, mul_zero] at hx
    norm_num at hx
  have hrep : ∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) :=
    fun x ↦ by
      have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
          fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have hx := hmarg x
      rw [hsplit, integral_const_mul] at hx
      have hI : ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν = Real.exp (φ x / ε) := by
        have hpos : 0 < Real.exp (-φ x / ε) := Real.exp_pos _
        calc ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν
            = (Real.exp (-φ x / ε))⁻¹ * (Real.exp (-φ x / ε) *
                ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ = (Real.exp (-φ x / ε))⁻¹ * 1 := by rw [hx]
          _ = Real.exp (φ x / ε) := by rw [mul_one, ← Real.exp_neg]; congr 1; ring
      rw [hI, Real.log_exp]; field_simp
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hpq : a⁻¹.HolderConjugate b⁻¹ := by
      rw [Real.holderConjugate_iff]; exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
    let f : E → ℝ := fun y ↦ Real.exp (a * ((⟪x₁, y⟫ - ψ y) / ε))
    let g : E → ℝ := fun y ↦ Real.exp (b * ((⟪x₂, y⟫ - ψ y) / ε))
    have hf_meas : Measurable f := by
      have : Measurable fun y : E ↦ ⟪x₁, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [f]; fun_prop
    have hg_meas : Measurable g := by
      have : Measurable fun y : E ↦ ⟪x₂, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [g]; fun_prop
    have hfp : (fun y ↦ f y ^ a⁻¹) = fun y ↦ Real.exp ((⟪x₁, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f]
      have hexp : a * ((⟪x₁, y⟫ - ψ y) / ε) * a⁻¹ = (⟪x₁, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hgq : (fun y ↦ g y ^ b⁻¹) = fun y ↦ Real.exp ((⟪x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [g]
      have hexp : b * ((⟪x₂, y⟫ - ψ y) / ε) * b⁻¹ = (⟪x₂, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hf_lp := memLp_rpow_of_integrable_eh (inv_pos.mpr ha_pos) hf_meas
      (fun _ ↦ (Real.exp_pos _).le) (hfp ▸ hint x₁)
    have hg_lq := memLp_rpow_of_integrable_eh (inv_pos.mpr hb_pos) hg_meas
      (fun _ ↦ (Real.exp_pos _).le) (hgq ▸ hint x₂)
    have hfg : (fun y ↦ f y * g y) =
        fun y ↦ Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f, g]; rw [← Real.exp_add]; congr 1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have hψ_split : ψ y = (a + b) * ψ y := by rw [hab, one_mul]
      calc a * ((⟪x₁, y⟫ - ψ y) / ε) + b * ((⟪x₂, y⟫ - ψ y) / ε)
          = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - (a + b) * ψ y) / ε := by ring
        _ = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - ψ y) / ε := by rw [← hψ_split]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_lp hg_lq
    rw [hfg, hfp, hgq] at hholder; simp only [one_div, inv_inv] at hholder
    set I₁ := ∫ y : E, Real.exp ((⟪x₁, y⟫ - ψ y) / ε) ∂ν
    set I₂ := ∫ y : E, Real.exp ((⟪x₂, y⟫ - ψ y) / ε) ∂ν
    set Iab := ∫ y : E, Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) ∂ν
    have hI₁_pos : 0 < I₁ := MeasureTheory.integral_exp_pos (hint x₁)
    have hI₂_pos : 0 < I₂ := MeasureTheory.integral_exp_pos (hint x₂)
    have hIab_pos : 0 < Iab := MeasureTheory.integral_exp_pos (hint (a • x₁ + b • x₂))
    have hlog : Real.log Iab ≤ a * Real.log I₁ + b * Real.log I₂ := by
      calc Real.log Iab ≤ Real.log (I₁ ^ a * I₂ ^ b) := Real.log_le_log hIab_pos hholder
        _ = Real.log (I₁ ^ a) + Real.log (I₂ ^ b) :=
            Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne'
        _ = a * Real.log I₁ + b * Real.log I₂ := by
            rw [Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos]
    rw [hrep (a • x₁ + b • x₂), hrep x₁, hrep x₂]
    simp only [smul_eq_mul]
    calc ε * Real.log Iab ≤ ε * (a * Real.log I₁ + b * Real.log I₂) :=
          mul_le_mul_of_nonneg_left hlog hε.le
      _ = a * (ε * Real.log I₁) + b * (ε * Real.log I₂) := by ring
  refine ⟨hint, hrep, hconv, fun hcd2 x v ↦ ?_⟩
  have hgrad_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hcd2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (mem_univ x |> IsOpen.mem_nhds isOpen_univ)
    (Eventually.of_forall fun y ↦ hcd2.differentiable two_ne_zero y) (hgrad_diff x).hasFDerivAt
  rw [real_inner_comm]
  exact hpos.inner_nonneg_right v

/-- **Second-order Schrödinger cumulant identity**: for any `C²` potential `φ` solving the
`ν`-marginal equation `∫ exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1` (`ε > 0`), the quadratic form of
the Hessian equals `ε⁻¹` times the directional conditional variance under the tilted conditional
law `π_ε^x`. -/
theorem hessian_quad_eq_conditional_variance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {φ ψ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ) (hψ : Measurable ψ)
    (hmarg : ∀ z : E, ∫ y : E, Real.exp ((⟪z, y⟫ - φ z - ψ y) / ε) ∂ν = 1) (x v : E) :
    ⟪fderiv ℝ (∇ φ) x v, v⟫ =
      ε⁻¹ * variance (fun y : E ↦ ⟪y, v⟫)
        (ν.withDensity fun y ↦ ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε))) := by
  obtain ⟨hint, hrep, _, _⟩ := schroedinger_rep_and_convex hε hψ hmarg
  let K : ℝ → E → ℝ := fun t y ↦ Real.exp ((⟪x, y⟫ + t * ⟪v, y⟫ - ψ y) / ε)
  let Z : ℝ → ℝ := fun t ↦ ∫ y : E, K t y ∂ν
  let Z₁ : ℝ → ℝ := fun t ↦ ∫ y : E, (⟪v, y⟫ / ε) * K t y ∂ν
  let Z₂₀ : ℝ := ∫ y : E, (⟪v, y⟫ / ε) ^ 2 * K 0 y ∂ν
  let B : E → ℝ := fun y ↦
    Real.exp ((⟪x + (2 : ℝ) • v, y⟫ - ψ y) / ε) + Real.exp ((⟪x - (2 : ℝ) • v, y⟫ - ψ y) / ε)
  have hB_int : Integrable B ν := (hint (x + (2 : ℝ) • v)).add (hint (x - (2 : ℝ) • v))
  have hB_dom : ∀ y : E, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      |(⟪v, y⟫ / ε) * K t y| ≤ B y ∧ (⟪v, y⟫ / ε) ^ 2 * K t y ≤ 2 * B y := by
    intro y t ht
    have ht_abs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    let u : ℝ := ⟪v, y⟫ / ε
    have hexp_2u : Real.exp (2 * |u|) ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-2 * u)]
      · rw [abs_of_nonpos hu, show 2 * -u = -2 * u by ring]; linarith [Real.exp_pos (2 * u)]
    have htu : t * u + |u| ≤ 2 * |u| := by
      have h1 : t * u ≤ |t| * |u| := (le_abs_self _).trans_eq (abs_mul t u)
      have h2 : |t| * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right ht_abs.le (abs_nonneg u)
      linarith
    have hu1 : |u| * Real.exp (t * u) ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
      have hle1 : |u| ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
      calc |u| * Real.exp (t * u)
          ≤ Real.exp |u| * Real.exp (t * u) :=
            mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
        _ = Real.exp (t * u + |u|) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * |u|) := Real.exp_le_exp.mpr htu
        _ ≤ Real.exp (2 * u) + Real.exp (-2 * u) := hexp_2u
    have hu2 : u ^ 2 * Real.exp (t * u) ≤ 2 * (Real.exp (2 * u) + Real.exp (-2 * u)) := by
      have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, sq_abs, Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hle2 : u ^ 2 ≤ 2 * Real.exp |u| := by linarith [abs_nonneg u]
      calc u ^ 2 * Real.exp (t * u)
          ≤ (2 * Real.exp |u|) * Real.exp (t * u) :=
            mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)
        _ = 2 * Real.exp (t * u + |u|) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 2 * Real.exp (2 * |u|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htu) zero_le_two
        _ ≤ 2 * (Real.exp (2 * u) + Real.exp (-2 * u)) :=
            mul_le_mul_of_nonneg_left hexp_2u zero_le_two
    have hK_split : K t y = Real.exp ((⟪x, y⟫ - ψ y) / ε) * Real.exp (t * u) := by
      dsimp only [K, u]; rw [← Real.exp_add]; congr 1; field_simp; ring
    have hB_split : B y =
        Real.exp ((⟪x, y⟫ - ψ y) / ε) * (Real.exp (2 * u) + Real.exp (-2 * u)) := by
      dsimp only [B, u]
      rw [mul_add, ← Real.exp_add, ← Real.exp_add, inner_add_left, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real]
      congr 2 <;> field_simp <;> ring
    rw [hK_split, hB_split]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      calc |u| * (Real.exp ((⟪x, y⟫ - ψ y) / ε) * Real.exp (t * u))
          = Real.exp ((⟪x, y⟫ - ψ y) / ε) * (|u| * Real.exp (t * u)) := by ring
        _ ≤ Real.exp ((⟪x, y⟫ - ψ y) / ε) * (Real.exp (2 * u) + Real.exp (-2 * u)) :=
            mul_le_mul_of_nonneg_left hu1 (Real.exp_nonneg _)
    · calc u ^ 2 * (Real.exp ((⟪x, y⟫ - ψ y) / ε) * Real.exp (t * u))
          = Real.exp ((⟪x, y⟫ - ψ y) / ε) * (u ^ 2 * Real.exp (t * u)) := by ring
        _ ≤ Real.exp ((⟪x, y⟫ - ψ y) / ε) * (2 * (Real.exp (2 * u) + Real.exp (-2 * u))) :=
            mul_le_mul_of_nonneg_left hu2 (Real.exp_nonneg _)
        _ = 2 * (Real.exp ((⟪x, y⟫ - ψ y) / ε) * (Real.exp (2 * u) + Real.exp (-2 * u))) := by
            ring
  have hK_eq_pt : ∀ t : ℝ, K t = fun y ↦ Real.exp ((⟪x + t • v, y⟫ - ψ y) / ε) := fun t ↦ by
    ext y; dsimp only [K]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hK_meas : ∀ t : ℝ, Measurable (K t) := fun t ↦ by
    have hx_m : Measurable fun y : E ↦ ⟪x, y⟫ := (continuous_const.inner continuous_id).measurable
    have hv_m : Measurable fun y : E ↦ ⟪v, y⟫ := (continuous_const.inner continuous_id).measurable
    dsimp only [K]; fun_prop
  have hv_meas : Measurable fun y : E ↦ ⟪v, y⟫ := (continuous_const.inner continuous_id).measurable
  have hZ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt Z (Z₁ t) t := by
    intro t ht
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds ht)
      (Eventually.of_forall fun s ↦ (hK_meas s).aestronglyMeasurable)
      (by rw [hK_eq_pt t]; exact hint (x + t • v))
      ((hv_meas.div_const ε).mul (hK_meas t)).aestronglyMeasurable
      (ae_of_all _ fun y s hs ↦ by
        rw [Real.norm_eq_abs]; exact (hB_dom y s hs).1)
      hB_int
      (ae_of_all _ fun y s _ ↦ ?_)).2
    have hd : HasDerivAt (fun r : ℝ ↦ (⟪x, y⟫ + r * ⟪v, y⟫ - ψ y) / ε) (⟪v, y⟫ / ε) s := by
      simpa using
        ((((hasDerivAt_id s).mul_const ⟪v, y⟫).const_add ⟪x, y⟫).sub_const (ψ y)).div_const ε
    simpa [K, mul_comm] using hd.exp
  have hZ₁_int : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      Integrable (fun y : E ↦ (⟪v, y⟫ / ε) * K t y) ν := fun t ht ↦
    hB_int.mono' (((hv_meas.div_const ε).mul (hK_meas t)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact (hB_dom y t ht).1)
  have hZ₁_deriv : HasDerivAt Z₁ Z₂₀ 0 := by
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self zero_lt_one
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds h0)
      (Eventually.of_forall fun s ↦ ((hv_meas.div_const ε).mul (hK_meas s)).aestronglyMeasurable)
      (hZ₁_int 0 h0)
      (((hv_meas.div_const ε).pow_const 2).mul (hK_meas 0)).aestronglyMeasurable
      (ae_of_all _ fun y s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        exact (hB_dom y s hs).2)
      (hB_int.const_mul 2)
      (ae_of_all _ fun y s _ ↦ ?_)).2
    have hd : HasDerivAt (fun r : ℝ ↦ (⟪x, y⟫ + r * ⟪v, y⟫ - ψ y) / ε) (⟪v, y⟫ / ε) s := by
      simpa using
        ((((hasDerivAt_id s).mul_const ⟪v, y⟫).const_add ⟪x, y⟫).sub_const (ψ y)).div_const ε
    convert (hd.exp.const_mul (⟪v, y⟫ / ε)) using 1
    ring
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ by
    dsimp only [Z]; rw [hK_eq_pt t]; exact MeasureTheory.integral_exp_pos (hint (x + t • v))
  have hg_eq : ∀ t : ℝ, φ (x + t • v) = ε * Real.log (Z t) := fun t ↦ by
    dsimp only [Z]; rw [hK_eq_pt t]; exact hrep (x + t • v)
  have hφ_d1 : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hφ_d2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦
    (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hfd_eq : ∀ t ∈ Metric.ball (0 : ℝ) 1,
      fderiv ℝ φ (x + t • v) v = ε * (Z₁ t / Z t) := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (fderiv ℝ φ (x + t • v) v) t :=
      (hφ_d1 (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hd2 : HasDerivAt (fun s : ℝ ↦ ε * Real.log (Z s)) (ε * (Z₁ t / Z t)) t :=
      ((hZ_deriv t ht).log (hZ_pos t).ne').const_mul ε
    rw [show (fun s : ℝ ↦ φ (x + s • v)) = fun s : ℝ ↦ ε * Real.log (Z s) from funext hg_eq] at hd1
    exact hd1.unique hd2
  have hd_second1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v)
      (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x + t • v)) (fderiv ℝ (fderiv ℝ φ) x v) 0 := by
      have hc := (hφ_d2 (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
      rwa [zero_smul, add_zero] at hc
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self zero_lt_one
  have hd_second2 : HasDerivAt (fun t : ℝ ↦ ε * (Z₁ t / Z t))
      (ε * ((Z₂₀ * Z 0 - Z₁ 0 * Z₁ 0) / (Z 0) ^ 2)) 0 :=
    (hZ₁_deriv.div (hZ_deriv 0 h0_ball) (hZ_pos 0).ne').const_mul ε
  have hev : (fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v) =ᶠ[𝓝 0] fun t : ℝ ↦ ε * (Z₁ t / Z t) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0_ball) hfd_eq
  have hval2 : fderiv ℝ (fderiv ℝ φ) x v v = ε * ((Z₂₀ * Z 0 - Z₁ 0 * Z₁ 0) / (Z 0) ^ 2) :=
    hd_second1.unique (hd_second2.congr_of_eventuallyEq hev)
  have hZ0_val : Z 0 = Real.exp (φ x / ε) := by
    have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (-φ x / ε) * K 0 y := by
      ext y; dsimp only [K]; rw [← Real.exp_add]; congr 1; ring
    have hx := hmarg x
    rw [hsplit, integral_const_mul] at hx
    calc Z 0
        = (Real.exp (-φ x / ε))⁻¹ * (Real.exp (-φ x / ε) * Z 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      _ = (Real.exp (-φ x / ε))⁻¹ * 1 := by rw [show Z 0 = ∫ y, K 0 y ∂ν from rfl, hx]
      _ = Real.exp (φ x / ε) := by rw [mul_one, ← Real.exp_neg]; congr 1; ring
  let w : E → ℝ := fun y ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)
  let π_x : Measure E := ν.withDensity fun y ↦ ENNReal.ofReal (w y)
  have hw_meas : Measurable w := by
    have hm1 : Measurable fun y : E ↦ ⟪x, y⟫ := (continuous_const.inner continuous_id).measurable
    dsimp only [w]; fun_prop
  have hw_eq : ∀ y : E, w y = (Z 0)⁻¹ * K 0 y := fun y ↦ by
    dsimp only [w, K]
    rw [hZ0_val, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hπ_prob : IsProbabilityMeasure π_x := by
    constructor
    have hint_w : Integrable w ν := by
      rw [show w = fun y ↦ (Z 0)⁻¹ * K 0 y from funext hw_eq]
      exact (by simpa [hK_eq_pt 0] using hint x : Integrable (K 0) ν).const_mul _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      hmarg x, ENNReal.ofReal_one]
  have hf_meas : Measurable fun y : E ↦ ⟪y, v⟫ := (continuous_id.inner continuous_const).measurable
  have hf_sq_int : Integrable (fun y : E ↦ ⟪y, v⟫ ^ 2) π_x := by
    rw [integrable_withDensity_iff hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hZ₂_int : Integrable (fun y : E ↦ (⟪v, y⟫ / ε) ^ 2 * K 0 y) ν :=
      (hB_int.const_mul 2).mono'
        (((hv_meas.div_const ε).pow_const 2).mul (hK_meas 0)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
          exact (hB_dom y 0 h0_ball).2)
    have hcongr : (fun y : E ↦ ⟪y, v⟫ ^ 2 * (ENNReal.ofReal (w y)).toReal) =
        fun y : E ↦ (ε ^ 2 * (Z 0)⁻¹) * ((⟪v, y⟫ / ε) ^ 2 * K 0 y) := by
      ext y
      have hw_y : Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) = (Z 0)⁻¹ * K 0 y := hw_eq y
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), hw_y,
        real_inner_comm y v]
      field_simp [hε.ne']
    rw [hcongr]
    exact hZ₂_int.const_mul _
  have hf_memLp2 : MemLp (fun y : E ↦ ⟪y, v⟫) 2 π_x :=
    memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable |>.mpr hf_sq_int
  have hmean_eq : ∫ y : E, ⟪y, v⟫ ∂π_x = ε * (Z₁ 0 / Z 0) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : E ↦ (ENNReal.ofReal (w y)).toReal • ⟪y, v⟫) =
        fun y : E ↦ (ε * (Z 0)⁻¹) * ((⟪v, y⟫ / ε) * K 0 y) := by
      ext y
      have hw_y : Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) = (Z 0)⁻¹ * K 0 y := hw_eq y
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
        hw_y, real_inner_comm y v]
      field_simp [hε.ne']
    rw [hcongr, integral_const_mul]; dsimp only [Z₁]; ring
  have hsq_eq : ∫ y : E, ⟪y, v⟫ ^ 2 ∂π_x = ε ^ 2 * (Z₂₀ / Z 0) := by
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : E ↦ (ENNReal.ofReal (w y)).toReal • ⟪y, v⟫ ^ 2) =
        fun y : E ↦ (ε ^ 2 * (Z 0)⁻¹) * ((⟪v, y⟫ / ε) ^ 2 * K 0 y) := by
      ext y
      have hw_y : Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) = (Z 0)⁻¹ * K 0 y := hw_eq y
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
        hw_y, real_inner_comm y v]
      field_simp [hε.ne']
    rw [hcongr, integral_const_mul]; dsimp only [Z₂₀]; ring
  rw [inner_fderiv_grad_eq_fderiv2 hφ2 x v v, hval2, variance_eq_sub hf_memLp2]
  change _ = ε⁻¹ * ((∫ y : E, ⟪y, v⟫ ^ 2 ∂π_x) - (∫ y : E, ⟪y, v⟫ ∂π_x) ^ 2)
  rw [hsq_eq, hmean_eq]
  have hZ0_ne : Z 0 ≠ 0 := (hZ_pos 0).ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hZ0_ne, hε_ne]

/-- **Hölder completion-of-the-square strong convexity of the dual Schrödinger potential**: if
`μ = e^{-V} dx` with `∇² V ≼ α I` (`α > 0`), `φ` is `C²` with `‖iteratedFDeriv ℝ 2 φ x‖ ≤ M`
(`M ≥ 0`), and `(φ, ψ)` solves the `μ`-marginal Schrödinger equation everywhere (`ε > 0`), then
`StrongConvexOn Set.univ ((ε * α + M)⁻¹) ψ`. -/
theorem strongConvexOn_dual_of_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V φ ψ : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ] {α M ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hV2 : ContDiff ℝ 2 V) (hφ2 : ContDiff ℝ 2 φ)
    (hα : 0 < α) (hM : 0 ≤ M) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hφ_hess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M)
    (hcol : ∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) :
    StrongConvexOn Set.univ ((ε * α + M)⁻¹) ψ := by
  have hcol_symm : ∀ y : E, ∫ x : E, Real.exp ((⟪y, x⟫ - ψ y - φ x) / ε) ∂μ = 1 := fun y ↦ by
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (hcol y)
    rw [real_inner_comm y, sub_right_comm]
  obtain ⟨hint_μ, hψ_rep, _, _⟩ :=
    schroedinger_rep_and_convex hε hφ2.continuous.measurable hcol_symm
  let Λ : ℝ := α + M / ε
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; positivity
  have hεΛ_eq : ε * Λ = ε * α + M := by dsimp only [Λ]; field_simp [hε.ne']
  have hεΛ_pos : 0 < ε * Λ := by rw [hεΛ_eq]; positivity
  let B : E → ℝ := fun x ↦ (Λ / 2) * ‖x‖ ^ 2 - V x - ε⁻¹ * φ x
  have hB_conv : ConvexOn ℝ Set.univ B :=
    convexOn_quad_sub_of_hessian_le hV2 hφ2 hε hV_hess hφ_hess
  have hB_meas : Measurable B :=
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub hV2).sub
      (contDiff_const.mul hφ2)).continuous.measurable
  let c : ℝ := (ε * Λ)⁻¹
  let G : E → E → ℝ := fun y z ↦ Real.exp (B (z + c • y) - (Λ / 2) * ‖z‖ ^ 2)
  have hV_meas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-V x)) :=
    (Real.continuous_exp.comp hV2.continuous.neg).measurable.ennreal_ofReal
  have h_ident : ∀ y z : E,
      ((⟪y, z + c • y⟫ - φ (z + c • y)) / ε) - V (z + c • y) =
        ((ε * α + M)⁻¹ / 2 / ε) * ‖y‖ ^ 2 + (B (z + c • y) - (Λ / 2) * ‖z‖ ^ 2) := by
    intro y z
    set p : E := z + c • y
    have hb : B p = (Λ / 2) * ‖z + c • y‖ ^ 2 - V p - ε⁻¹ * φ p := rfl
    have hip : ⟪y, p⟫ = ⟪y, z⟫ + c * ‖y‖ ^ 2 := by
      dsimp only [p]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnp : ‖z + c • y‖ ^ 2 = ‖z‖ ^ 2 + 2 * c * ⟪z, y⟫ + c ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by dsimp only [c]; positivity)]
      ring
    rw [hb, hip, hnp, real_inner_comm y z, ← hεΛ_eq]
    dsimp only [c]
    have h1 : ε ≠ 0 := hε.ne'
    have h2 : Λ ≠ 0 := hΛ_pos.ne'
    field_simp [h1, h2]
    ring
  have hG_int_and_rep : ∀ y : E,
      Integrable (G y) volume ∧
        ψ y - ((ε * α + M)⁻¹ / 2) * ‖y‖ ^ 2 = ε * Real.log (∫ z : E, G y z ∂volume) := by
    intro y
    have hi_μ := hint_μ y
    rw [hμ, integrable_withDensity_iff hV_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi_μ
    have hK_eq : (fun x : E ↦ Real.exp ((⟪y, x⟫ - φ x) / ε) *
        (ENNReal.ofReal (Real.exp (-V x))).toReal) =
        fun x : E ↦ Real.exp (((⟪y, x⟫ - φ x) / ε) - V x) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add, ← sub_eq_add_neg]
    have hK_smul : (fun x : E ↦ (ENNReal.ofReal (Real.exp (-V x))).toReal •
        Real.exp ((⟪y, x⟫ - φ x) / ε)) =
        fun x : E ↦ Real.exp (((⟪y, x⟫ - φ x) / ε) - V x) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm, ← Real.exp_add,
        ← sub_eq_add_neg]
    rw [hK_eq] at hi_μ
    have hi_shift : Integrable (fun z : E ↦
        Real.exp (((⟪y, z + c • y⟫ - φ (z + c • y)) / ε) - V (z + c • y))) volume :=
      hi_μ.comp_add_right (c • y)
    have hshift_eq : (fun z : E ↦
        Real.exp (((⟪y, z + c • y⟫ - φ (z + c • y)) / ε) - V (z + c • y))) =
        fun z : E ↦ Real.exp (((ε * α + M)⁻¹ / 2 / ε) * ‖y‖ ^ 2) * G y z := by
      ext z; rw [h_ident y z, Real.exp_add]
    rw [hshift_eq] at hi_shift
    have hG_int : Integrable (G y) volume := by
      have h := hi_shift.const_mul (Real.exp (((ε * α + M)⁻¹ / 2 / ε) * ‖y‖ ^ 2))⁻¹
      refine h.congr (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    refine ⟨hG_int, ?_⟩
    have hvol_eq : ∫ x : E, Real.exp ((⟪y, x⟫ - φ x) / ε) ∂μ =
        Real.exp (((ε * α + M)⁻¹ / 2 / ε) * ‖y‖ ^ 2) * ∫ z : E, G y z ∂volume := by
      rw [hμ, integral_withDensity_eq_integral_toReal_smul hV_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hK_smul,
        ← integral_add_right_eq_self _ (c • y), hshift_eq, integral_const_mul]
    have hIG_pos : 0 < ∫ z : E, G y z ∂volume := MeasureTheory.integral_exp_pos hG_int
    rw [hψ_rep y, hvol_eq, Real.log_mul (Real.exp_pos _).ne' hIG_pos.ne', Real.log_exp]
    field_simp [hε.ne']
    ring
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hpq : a⁻¹.HolderConjugate b⁻¹ := by
    rw [Real.holderConjugate_iff]; exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
  let f : E → ℝ := fun z ↦ G y₁ z ^ a
  let g : E → ℝ := fun z ↦ G y₂ z ^ b
  have hG_meas : ∀ y : E, Measurable (G y) := fun y ↦
    ((hB_meas.comp (measurable_id.add_const (c • y))).sub
      ((measurable_norm.pow_const 2).const_mul (Λ / 2))).exp
  have hf_meas : Measurable f := (hG_meas y₁).pow_const a
  have hg_meas : Measurable g := (hG_meas y₂).pow_const b
  have hfp : (fun z ↦ f z ^ a⁻¹) = G y₁ := by
    ext z; dsimp only [f, G]
    rw [← Real.rpow_mul (Real.exp_nonneg _), mul_inv_cancel₀ ha_pos.ne', Real.rpow_one]
  have hgq : (fun z ↦ g z ^ b⁻¹) = G y₂ := by
    ext z; dsimp only [g, G]
    rw [← Real.rpow_mul (Real.exp_nonneg _), mul_inv_cancel₀ hb_pos.ne', Real.rpow_one]
  have hf_lp := memLp_rpow_of_integrable_eh (inv_pos.mpr ha_pos) hf_meas
    (fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) a) (hfp ▸ (hG_int_and_rep y₁).1)
  have hg_lq := memLp_rpow_of_integrable_eh (inv_pos.mpr hb_pos) hg_meas
    (fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) b) (hgq ▸ (hG_int_and_rep y₂).1)
  have hpt_le : ∀ z : E, G (a • y₁ + b • y₂) z ≤ f z * g z := fun z ↦ by
    dsimp only [f, g, G]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hz_comb : z + c • (a • y₁ + b • y₂) = a • (z + c • y₁) + b • (z + c • y₂) := by
      have hz1 : z = a • z + b • z := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hz1]
      module
    have hconv_B :=
      hB_conv.2 (mem_univ (z + c • y₁)) (mem_univ (z + c • y₂)) ha_pos.le hb_pos.le hab
    rw [← hz_comb] at hconv_B
    simp only [smul_eq_mul] at hconv_B
    have hsq_split : (Λ / 2) * ‖z‖ ^ 2 =
        a * ((Λ / 2) * ‖z‖ ^ 2) + b * ((Λ / 2) * ‖z‖ ^ 2) := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hfg_int : Integrable (fun z : E ↦ f z * g z) volume := by
    refine (((hG_int_and_rep y₁).1.const_mul a).add ((hG_int_and_rep y₂).1.const_mul b)).mono'
      (hf_meas.mul hg_meas).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [f, g]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_nonneg _) a)
      (Real.rpow_nonneg (Real.exp_nonneg _) b))]
    exact Real.geom_mean_le_arith_mean2_weighted ha_pos.le hb_pos.le
      (Real.exp_nonneg _) (Real.exp_nonneg _) hab
  have hmono := integral_mono (hG_int_and_rep (a • y₁ + b • y₂)).1 hfg_int hpt_le
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) a)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) b) hf_lp hg_lq
  rw [hfp, hgq] at hholder; simp only [one_div, inv_inv] at hholder
  set I₁ := ∫ z : E, G y₁ z ∂volume
  set I₂ := ∫ z : E, G y₂ z ∂volume
  set Iab := ∫ z : E, G (a • y₁ + b • y₂) z ∂volume
  have hI₁_pos : 0 < I₁ := MeasureTheory.integral_exp_pos (hG_int_and_rep y₁).1
  have hI₂_pos : 0 < I₂ := MeasureTheory.integral_exp_pos (hG_int_and_rep y₂).1
  have hIab_pos : 0 < Iab := MeasureTheory.integral_exp_pos (hG_int_and_rep (a • y₁ + b • y₂)).1
  have hlog : Real.log Iab ≤ a * Real.log I₁ + b * Real.log I₂ := by
    calc Real.log Iab ≤ Real.log (I₁ ^ a * I₂ ^ b) := Real.log_le_log hIab_pos (hmono.trans hholder)
      _ = Real.log (I₁ ^ a) + Real.log (I₂ ^ b) :=
          Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne'
      _ = a * Real.log I₁ + b * Real.log I₂ := by
          rw [Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos]
  dsimp only
  rw [(hG_int_and_rep (a • y₁ + b • y₂)).2, (hG_int_and_rep y₁).2, (hG_int_and_rep y₂).2]
  simp only [smul_eq_mul]
  calc ε * Real.log Iab ≤ ε * (a * Real.log I₁ + b * Real.log I₂) :=
        mul_le_mul_of_nonneg_left hlog hε.le
    _ = a * (ε * Real.log I₁) + b * (ε * Real.log I₂) := by ring

private lemma hessian_le_of_dual_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {W φ ψ : E → ℝ} {ν : Measure E} [IsProbabilityMeasure ν] {β γ ε : ℝ}
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hW2 : ContDiff ℝ 2 W) (hφ2 : ContDiff ℝ 2 φ) (hψ : Measurable ψ)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hψ_sc : StrongConvexOn Set.univ γ ψ)
    (hrow : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) (x : E) :
    ‖iteratedFDeriv ℝ 2 φ x‖ ≤ (ε * (β + ε⁻¹ * γ))⁻¹ := by
  obtain ⟨_, _, _, hpos_φ⟩ := schroedinger_rep_and_convex hε hψ hrow
  have hW_sc : StrongConvexOn Set.univ β W := strongConvexOn_of_grad_hessian_ge hW2 hW_hess
  let κ : ℝ := β + ε⁻¹ * γ
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  let U : E → ℝ := fun y ↦ W y + ε⁻¹ * ψ y - ε⁻¹ * ⟪x, y⟫ + ε⁻¹ * φ x
  have hU_sc : StrongConvexOn Set.univ κ U := by
    rw [strongConvexOn_iff_convex] at hW_sc hψ_sc ⊢
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    have h1 := hW_sc.2 (mem_univ y₁) (mem_univ y₂) ha hb hab
    have h2 := mul_le_mul_of_nonneg_left
      (hψ_sc.2 (mem_univ y₁) (mem_univ y₂) ha hb hab) (inv_nonneg.mpr hε.le)
    simp only [smul_eq_mul] at h1 h2 ⊢
    dsimp only [U, κ]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hconst : ε⁻¹ * φ x = a * (ε⁻¹ * φ x) + b * (ε⁻¹ * φ x) := by
      rw [← add_mul, hab, one_mul]
    linarith
  let π_x : Measure E := ν.withDensity fun y ↦
    ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε))
  have hπ_eq_vol : π_x = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-U y)) := by
    have hmW : Measurable fun y : E ↦ ENNReal.ofReal (Real.exp (-W y)) :=
      (Real.continuous_exp.comp hW2.continuous.neg).measurable.ennreal_ofReal
    have hmE : Measurable fun y : E ↦ ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) := by
      have hm1 : Measurable fun y : E ↦ ⟪x, y⟫ := (continuous_const.inner continuous_id).measurable
      fun_prop
    dsimp only [π_x]
    rw [hν, ← withDensity_mul₀ hmW.aemeasurable hmE.aemeasurable]
    congr 1; funext y
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; dsimp only [U]; ring
  have hU_int := hU_sc.integrable_exp_neg hκ_pos
  have hπ_one : π_x univ = 1 := by
    have hint_row : Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) ν := by
      by_contra hnot; have h0 := integral_undef hnot; rw [hrow x] at h0; norm_num at h0
    dsimp only [π_x]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_row (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      hrow x, ENNReal.ofReal_one]
  have hZ_one : ∫ y : E, Real.exp (-U y) ∂volume = 1 := by
    have h2 : π_x univ = ENNReal.ofReal (∫ y : E, Real.exp (-U y) ∂volume) := by
      rw [hπ_eq_vol, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hU_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    rw [hπ_one, ← ENNReal.ofReal_one] at h2
    exact ((ENNReal.ofReal_eq_ofReal_iff zero_le_one
      (integral_nonneg fun _ ↦ Real.exp_nonneg _)).mp h2).symm
  have htilted_eq : (volume : Measure E).tilted (fun y ↦ -U y) = π_x := by
    rw [Measure.tilted, hZ_one, hπ_eq_vol]
    congr 1; funext y; rw [div_one]
  have : IsProbabilityMeasure ((volume : Measure E).tilted (fun y ↦ -U y)) :=
    ⟨by rw [htilted_eq, hπ_one]⟩
  have hLSI := MeasureTheory.Measure.logSobolevInequality_tilted_of_strongConvexOn hU_sc hκ_pos
  refine norm_iteratedFDeriv_two_le_of_quad hφ2 (by positivity) (hpos_φ hφ2 x) fun v ↦ ?_
  rw [hessian_quad_eq_conditional_variance hε hφ2 hψ hrow x v]
  change ε⁻¹ * variance (fun y : E ↦ ⟪y, v⟫) π_x ≤ (ε * κ)⁻¹ * ‖v‖ ^ 2
  rw [← htilted_eq]
  have hlip : LipschitzWith ‖v‖₊ (fun y : E ↦ ⟪y, v⟫) := by
    have heq : (fun y : E ↦ ⟪y, v⟫) = InnerProductSpace.toDual ℝ E v := by
      ext y; simp [real_inner_comm]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E v).lipschitzWith.weaken (by simp)
  have hvar : variance (fun y : E ↦ ⟪y, v⟫) ((volume : Measure E).tilted (fun y ↦ -U y)) ≤
      (1 / κ) * ‖v‖ ^ 2 := by
    simpa using hLSI.variance_le_of_lipschitzWith (by positivity : 0 ≤ 1 / κ) hlip
  calc ε⁻¹ * variance (fun y : E ↦ ⟪y, v⟫) ((volume : Measure E).tilted (fun y ↦ -U y))
      ≤ ε⁻¹ * ((1 / κ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hvar (inv_nonneg.mpr hε.le)
    _ = (ε * κ)⁻¹ * ‖v‖ ^ 2 := by field_simp [hε.ne', hκ_pos.ne']

/-- **Chewi–Pooladian Hessian contraction bound** (standard Lean axioms): for any `C²` potential
`φ` and measurable `ψ` solving both Schrödinger marginal equations for `μ = e^{-V} dx`
(`∇² V ≼ α I`) and `ν = e^{-W} dy` (`∇² W ≽ β I`), `‖iteratedFDeriv ℝ 2 φ x‖` is bounded uniformly
by `(1 / 2) * (√(4 * α / β + ε ^ 2 * α ^ 2) - ε * α)`. -/
theorem chewi_pooladian_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W φ ψ : E → ℝ} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β ε : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV2 : ContDiff ℝ 2 V) (hW2 : ContDiff ℝ 2 W) (hφ2 : ContDiff ℝ 2 φ) (hψ : Measurable ψ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hrow : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1)
    (hcol : ∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) (x : E) :
    ‖iteratedFDeriv ℝ 2 φ x‖ ≤
      (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α) := by
  have hcol_symm : ∀ y : E, ∫ z : E, Real.exp ((⟪y, z⟫ - ψ y - φ z) / ε) ∂μ = 1 := fun y ↦ by
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans (hcol y)
    rw [real_inner_comm y, sub_right_comm]
  obtain ⟨_, _, hψ_conv, _⟩ :=
    schroedinger_rep_and_convex hε hφ2.continuous.measurable hcol_symm
  have hψ_sc0 : StrongConvexOn Set.univ 0 ψ := by simpa [strongConvexOn_iff_convex] using hψ_conv
  have hapriori : ∀ z : E, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ (ε * β)⁻¹ := fun z ↦ by
    simpa using hessian_le_of_dual_strongConvexOn hν hW2 hφ2 hψ hβ le_rfl hε hW_hess hψ_sc0 hrow z
  let S : Set ℝ := range fun z : E ↦ ‖iteratedFDeriv ℝ 2 φ z‖
  have hS_ne : S.Nonempty := ⟨‖iteratedFDeriv ℝ 2 φ x‖, x, rfl⟩
  have hS_bdd : BddAbove S := ⟨(ε * β)⁻¹, by rintro _ ⟨z, rfl⟩; exact hapriori z⟩
  let M : ℝ := sSup S
  have hM_ge : ∀ z : E, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M := fun z ↦ le_csSup hS_bdd ⟨z, rfl⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 2 φ x)).trans (hM_ge x)
  have hψ_sc1 : StrongConvexOn Set.univ ((ε * α + M)⁻¹) ψ :=
    strongConvexOn_dual_of_hessian_le hμ hV2 hφ2 hα hM_nn hε hV_hess hM_ge hcol
  have hstep : ∀ z : E,
      ‖iteratedFDeriv ℝ 2 φ z‖ ≤ (ε * (β + ε⁻¹ * (ε * α + M)⁻¹))⁻¹ := fun z ↦
    hessian_le_of_dual_strongConvexOn hν hW2 hφ2 hψ hβ (by positivity) hε hW_hess hψ_sc1 hrow z
  have hM_le : M ≤ (ε * (β + ε⁻¹ * (ε * α + M)⁻¹))⁻¹ := csSup_le hS_ne <| by
    rintro _ ⟨z, rfl⟩; exact hstep z
  have hden_pos : 0 < ε * β * (ε * α + M) + 1 := by positivity
  have hrhs_eq : (ε * (β + ε⁻¹ * (ε * α + M)⁻¹))⁻¹ =
      (ε * α + M) / (ε * β * (ε * α + M) + 1) := by
    have h1 : ε ≠ 0 := hε.ne'
    have h2 : ε * α + M ≠ 0 := (by positivity : 0 < ε * α + M).ne'
    have h3 : ε * β * (ε * α + M) + 1 ≠ 0 := hden_pos.ne'
    field_simp [h1, h2, h3]
  rw [hrhs_eq, le_div_iff₀ hden_pos] at hM_le
  have hquad : M ^ 2 + ε * α * M ≤ α / β := by
    have hmul : (ε * β) * (M ^ 2 + ε * α * M) ≤ (ε * β) * (α / β) := by
      have hr : (ε * β) * (α / β) = ε * α := by field_simp [hβ.ne']
      rw [hr]; nlinarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hsq_le : (M + ε * α / 2) ^ 2 ≤ (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) / 2) ^ 2 := by
    have hrad_nn : 0 ≤ 4 * α / β + ε ^ 2 * α ^ 2 := by positivity
    rw [div_pow, Real.sq_sqrt hrad_nn]
    have hlhs : (M + ε * α / 2) ^ 2 = (M ^ 2 + ε * α * M) + ε ^ 2 * α ^ 2 / 4 := by ring
    have hrhs : (4 * α / β + ε ^ 2 * α ^ 2) / 2 ^ 2 = α / β + ε ^ 2 * α ^ 2 / 4 := by ring
    linarith [hquad]
  have hlin : M + ε * α / 2 ≤ Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) / 2 := by
    have h1 : |M + ε * α / 2| ≤ |Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) / 2| :=
      sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h1
  exact (hM_ge x).trans (by linarith)

end HessianAndDualConvexity

/-! ### 3. Synthesis: Complete Proof of Chewi–Pooladian Entropic Contraction -/

section Synthesis

/-- **Proof of the Chewi–Pooladian entropic contraction theorem** under standard Lean axioms. -/
theorem chewi_pooladian_entropic_contraction_proof {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ ψ : E → ℝ, ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α)) := by
  have hV2 : ContDiff ℝ 2 V := hV_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hW2 : ContDiff ℝ 2 W := hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hW_sc : StrongConvexOn Set.univ β W := strongConvexOn_of_grad_hessian_ge hW2 hW_hess
  obtain ⟨φ, ψ, hφ_cd, hψ_m, hψ_int, hrow, hcol⟩ :=
    exists_schroedinger_of_strongConvex_target hν hW_sc hβ hε hμ2
  have hφ2 : ContDiff ℝ 2 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨φ, ψ, hφ_cd, hψ_m, hψ_int, hrow, hcol, fun x ↦
    chewi_pooladian_hessian_le hμ hν hV2 hW2 hφ2 hψ_m hα hβ hε hV_hess hW_hess hrow hcol x⟩

end Synthesis

end MeasureTheory
