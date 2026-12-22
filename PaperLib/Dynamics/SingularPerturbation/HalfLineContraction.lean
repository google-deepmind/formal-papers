module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Dynamics.SingularPerturbation.HalfLineGreen
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.LyapunovPerron.Basic
import TauCeti.Analysis.ODE.LyapunovPerron.Linear

/-!
# Forward Half-Line Weighted Contraction and $C^m$ Invariant Trajectory Families

Weighted forward half-line Banach-space contraction and two-scale $C^m$ regularity for
semilinear differential equations $\dot z = A_0 z + N(z)$ on a finite-dimensional real normed
space $Z$ whose linear part $A_0$ admits a commuting projection $P_Z$ with bounded forward
semigroup on $\mathrm{ran}(P_Z)$ and backward exponential decay on $\mathrm{ran}(I - P_Z)$.

## Main declarations

* `Dynamics.exists_halfLine_invariant_trajectory_family`: given $(A_0, P_Z, K_0, \alpha_0)$
  with $K_0 \ge 1$, $\alpha_0 > 0$, $m \ge 1$, and $\theta \in (0, 1/4]$, there exists a
  derivative threshold $L_{\max} > 0$ such that every compactly supported $C^m$ nonlinearity
  $N \colon Z \to Z$ with $\sup_z \|DN(z)\| \le L_{\max}$ admits a forward half-line trajectory
  family $\gamma \colon Z \to \mathbb{R} \to Z$ whose initial-value map $\xi \mapsto \gamma_\xi(0)$
  is globally $C^m$, projects via $P_Z(\gamma_\xi(0)) = P_Z\xi$, satisfies the Lipschitz graph
  estimate $\|(\gamma_{\xi_1}(0) - P_Z\xi_1) - (\gamma_{\xi_2}(0) - P_Z\xi_2)\| \le 2 K_0 \theta
  \|\xi_1 - \xi_2\|$, preserves kernels of commuting endomorphisms, solves $\dot\gamma_\xi =
  A_0 \gamma_\xi + N(\gamma_\xi)$ on $[0, \infty)$, and satisfies $\gamma_\xi(\tau) =
  \gamma_{\gamma_\xi(\tau)}(0)$ for all $\tau \ge 0$.
* `Dynamics.exists_nontrivial_halfLine_invariant_family`,
  `Dynamics.not_exists_bounded_halfLine_expanding_family`: positive and negative `[Nontrivial]`
  witnesses on finite-dimensional real normed spaces.
-/

@[expose] public section

namespace Dynamics

open Asymptotics Filter MeasureTheory Metric NormedSpace Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### Section 1: Half-line Lyapunov--Perron fixed point and two-scale $C^m$ ladder -/

section HalfLineSmoothness

private lemma norm_oneSub_inv_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1 / 4) :
    ‖((Units.oneSub T (by linarith))⁻¹ : (E →L[ℝ] E)ˣ).val‖ ≤ 2 := by
  set u : E →L[ℝ] E := ((Units.oneSub T (by linarith))⁻¹ : (E →L[ℝ] E)ˣ).val
  have hu : (1 - T) * u = 1 := (Units.oneSub T (by linarith)).val_inv
  have hu_eq : u = 1 + T * u := eq_add_of_sub_eq (by simpa [sub_mul] using hu)
  have hnorm : ‖u‖ ≤ 1 + (1 / 4) * ‖u‖ :=
    (congrArg norm hu_eq).trans_le ((norm_add_le _ _).trans
      (add_le_add ContinuousLinearMap.norm_id_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))))
  linarith

private structure HalfLPParams (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  A₀ : Z →L[ℝ] Z
  P_Z : Z →L[ℝ] Z
  K₀ : ℝ≥0
  α₀ : ℝ≥0
  N : Z → Z
  L_N : ℝ
  η_0 : ℝ
  hPZ : IsIdempotentElem P_Z
  hcomm : Commute A₀ P_Z
  hK₀ : 1 ≤ (K₀ : ℝ)
  hα₀ : 0 < α₀
  hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖
  huZ : ∀ t : ℝ, t ≤ 0 → ∀ z : Z,
    ‖NormedSpace.exp (t • A₀) (z - P_Z z)‖ ≤ K₀ * Real.exp (α₀ * t) * ‖z‖
  hN_c1 : ContDiff ℝ 1 N
  hN_cpt : HasCompactSupport N
  hLN_nn : 0 ≤ L_N
  hDN : ∀ z : Z, ‖fderiv ℝ N z‖ ≤ L_N
  hη0 : 0 < η_0
  hη0_α : η_0 ≤ (α₀ : ℝ) / 2
  hsmall : (2 * (K₀ : ℝ) / η_0) * L_N ≤ 1 / 4

namespace HalfLPParams

private noncomputable def hom {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη : 0 < η) : Z →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  halfHomCLM p.A₀ p.P_Z p.hsZ hη

private noncomputable def green {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη : 0 < η) (hηα : η ≤ (p.α₀ : ℝ) / 2) :
    (ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  ContinuousLinearMap.lyapunovPerronIntegralCLM (shiftLinearGen p.A₀ η) p.P_Z
    (norm_exp_shiftLinearGen_proj_le p.hsZ hη)
    (norm_exp_shiftLinearGen_sub_proj_le p.huZ hη hηα) (Real.toNNReal_pos.mpr hη)

private lemma norm_green_le_eta0 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) :
    ‖p.green (p.hη0.trans_le hη_lo) hηα‖ ≤ 2 * (p.K₀ : ℝ) / p.η_0 :=
  (ContinuousLinearMap.norm_lyapunovPerronIntegralCLM_le
    (norm_exp_shiftLinearGen_proj_le p.hsZ (p.hη0.trans_le hη_lo))
    (norm_exp_shiftLinearGen_sub_proj_le p.huZ (p.hη0.trans_le hη_lo) hηα)
    (Real.toNNReal_pos.mpr (p.hη0.trans_le hη_lo))).trans
    (by
      rw [Real.coe_toNNReal η (p.hη0.trans_le hη_lo).le]
      exact div_le_div_of_nonneg_left (by positivity) p.hη0 hη_lo)

private lemma decayShiftCLM_green {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₂α : η₂ ≤ (p.α₀ : ℝ) / 2) (F : ℝ≥0 →ᵇ Z) :
    decayShiftCLM (sub_nonneg.mpr hη₁₂) (p.green hη₁ (hη₁₂.trans hη₂α) F) =
      p.green (hη₁.trans_le hη₁₂) hη₂α (decayShiftCLM (sub_nonneg.mpr hη₁₂) F) :=
  decayShiftCLM_lyapunovPerronIntegralCLM p.A₀ p.P_Z hη₁₂ _ _ _ _ _ _ F

private lemma norm_compWeighted_sub_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : HalfLPParams Z) {η : ℝ} (hη : 0 ≤ η) (u₁ u₂ : ℝ≥0 →ᵇ Z) :
    ‖compWeighted η hη p.hN_c1.continuous p.hN_cpt u₁ -
      compWeighted η hη p.hN_c1.continuous p.hN_cpt u₂‖ ≤ p.L_N * ‖u₁ - u₂‖ := by
  refine (BoundedContinuousFunction.norm_le (mul_nonneg p.hLN_nn (norm_nonneg _))).mpr fun t ↦ ?_
  change ‖Real.exp (-η * (t : ℝ)) • p.N (Real.exp (η * (t : ℝ)) • u₁ t) -
    Real.exp (-η * (t : ℝ)) • p.N (Real.exp (η * (t : ℝ)) • u₂ t)‖ ≤ p.L_N * ‖u₁ - u₂‖
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
    (x := Real.exp (η * (t : ℝ)) • u₂ t) (y := Real.exp (η * (t : ℝ)) • u₁ t)
    (fun w _ ↦ p.hN_c1.differentiable one_ne_zero w) (fun w _ ↦ p.hDN w)
    convex_univ (mem_univ _) (mem_univ _)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hmvt
  have hexp1 : Real.exp (-η * (t : ℝ)) * Real.exp (η * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-η * (t : ℝ)) *
          ‖p.N (Real.exp (η * (t : ℝ)) • u₁ t) - p.N (Real.exp (η * (t : ℝ)) • u₂ t)‖
      ≤ Real.exp (-η * (t : ℝ)) * (p.L_N * (Real.exp (η * (t : ℝ)) * ‖u₁ t - u₂ t‖)) :=
        mul_le_mul_of_nonneg_left hmvt (Real.exp_nonneg _)
    _ = p.L_N * ‖(u₁ - u₂) t‖ := by
        change _ = p.L_N * ‖u₁ t - u₂ t‖
        linear_combination (p.L_N * ‖u₁ t - u₂ t‖) * hexp1
    _ ≤ p.L_N * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_left ((u₁ - u₂).norm_coe_le_norm t) p.hLN_nn

private noncomputable def lpMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (u : ℝ≥0 →ᵇ Z) : ℝ≥0 →ᵇ Z :=
  p.hom (p.hη0.trans_le hη_lo) ξ +
    p.green (p.hη0.trans_le hη_lo) hηα
      (compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u)

private lemma norm_lpMap_sub_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (u₁ u₂ : ℝ≥0 →ᵇ Z) :
    ‖p.lpMap hη_lo hηα ξ u₁ - p.lpMap hη_lo hηα ξ u₂‖ ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ := by
  have hsub : p.lpMap hη_lo hηα ξ u₁ - p.lpMap hη_lo hηα ξ u₂ =
      p.green (p.hη0.trans_le hη_lo) hηα
        (compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u₁ -
          compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u₂) := by
    rw [lpMap, lpMap, add_sub_add_left_eq_sub, ← map_sub]
  rw [hsub]
  calc ‖p.green (p.hη0.trans_le hη_lo) hηα _‖
      ≤ (2 * (p.K₀ : ℝ) / p.η_0) * (p.L_N * ‖u₁ - u₂‖) :=
        ((p.green _ hηα).le_opNorm _).trans (mul_le_mul (p.norm_green_le_eta0 hη_lo hηα)
          (p.norm_compWeighted_sub_le (p.hη0.trans_le hη_lo).le u₁ u₂)
          (norm_nonneg _) (div_nonneg (by positivity) p.hη0.le))
    _ = ((2 * (p.K₀ : ℝ) / p.η_0) * p.L_N) * ‖u₁ - u₂‖ := by ring
    _ ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right p.hsmall (norm_nonneg _)

private lemma contractingWith_lpMap {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) :
    ContractingWith (1 / 4 : ℝ≥0) (p.lpMap hη_lo hηα ξ) :=
  ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      p.norm_lpMap_sub_le hη_lo hηα ξ u₁ u₂⟩

private noncomputable def trajBCF {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) : ℝ≥0 →ᵇ Z :=
  (p.contractingWith_lpMap hη_lo hηα ξ).fixedPoint _

private lemma trajBCF_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) :
    p.trajBCF hη_lo hηα ξ = p.lpMap hη_lo hηα ξ (p.trajBCF hη_lo hηα ξ) :=
  ((p.contractingWith_lpMap hη_lo hηα ξ).fixedPoint_isFixedPt).symm

private lemma norm_trajBCF_sub_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ₁ ξ₂ : Z) :
    ‖p.trajBCF hη_lo hηα ξ₁ - p.trajBCF hη_lo hηα ξ₂‖ ≤ 2 * (p.K₀ : ℝ) * ‖ξ₁ - ξ₂‖ := by
  let u₁ := p.trajBCF hη_lo hηα ξ₁
  let u₂ := p.trajBCF hη_lo hηα ξ₂
  have h1 : u₁ - u₂ = (p.hom (p.hη0.trans_le hη_lo) (ξ₁ - ξ₂)) +
      (p.lpMap hη_lo hηα ξ₂ u₁ - p.lpMap hη_lo hηα ξ₂ u₂) := by
    calc u₁ - u₂ = p.lpMap hη_lo hηα ξ₁ u₁ - p.lpMap hη_lo hηα ξ₂ u₂ :=
          congrArg₂ Sub.sub (p.trajBCF_eq hη_lo hηα ξ₁) (p.trajBCF_eq hη_lo hηα ξ₂)
      _ = _ := by
          simp only [lpMap, map_sub]
          abel
  have hhom : ‖p.hom (p.hη0.trans_le hη_lo) (ξ₁ - ξ₂)‖ ≤ p.K₀ * ‖ξ₁ - ξ₂‖ :=
    ((p.hom _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_halfHomCLM_le p.A₀ p.P_Z p.hsZ _) (norm_nonneg _))
  have hbd : ‖u₁ - u₂‖ ≤ p.K₀ * ‖ξ₁ - ξ₂‖ + (1 / 4 : ℝ) * ‖u₁ - u₂‖ :=
    (congrArg norm h1).trans_le
      ((norm_add_le _ _).trans (add_le_add hhom (p.norm_lpMap_sub_le hη_lo hηα ξ₂ u₁ u₂)))
  have hpos : 0 ≤ (p.K₀ : ℝ) * ‖ξ₁ - ξ₂‖ := mul_nonneg p.K₀.coe_nonneg (norm_nonneg _)
  linarith

private lemma norm_trajBCF_zero_sub_proj_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ₁ ξ₂ : Z) :
    ‖(p.trajBCF hη_lo hηα ξ₁ 0 - p.P_Z ξ₁) - (p.trajBCF hη_lo hηα ξ₂ 0 - p.P_Z ξ₂)‖ ≤
      ((2 * (p.K₀ : ℝ) / p.η_0) * p.L_N) * (2 * (p.K₀ : ℝ) * ‖ξ₁ - ξ₂‖) := by
  let u₁ := p.trajBCF hη_lo hηα ξ₁
  let u₂ := p.trajBCF hη_lo hηα ξ₂
  have h0 (ξ : Z) : p.trajBCF hη_lo hηα ξ 0 - p.P_Z ξ =
      p.green (p.hη0.trans_le hη_lo) hηα
        (compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt
          (p.trajBCF hη_lo hηα ξ)) 0 := by
    conv_lhs => rw [p.trajBCF_eq hη_lo hηα ξ]
    change (p.hom (p.hη0.trans_le hη_lo) ξ 0 + _) - p.P_Z ξ = _
    have hhom0 : p.hom (p.hη0.trans_le hη_lo) ξ 0 = p.P_Z ξ := by simp [hom]
    rw [hhom0, add_sub_cancel_left]
  rw [h0 ξ₁, h0 ξ₂, ← sub_apply, ← map_sub]
  calc ‖(p.green (p.hη0.trans_le hη_lo) hηα _) 0‖
      ≤ (2 * (p.K₀ : ℝ) / p.η_0) * (p.L_N * ‖u₁ - u₂‖) :=
        (BoundedContinuousFunction.norm_coe_le_norm _ 0).trans
          (((p.green _ hηα).le_opNorm _).trans (mul_le_mul (p.norm_green_le_eta0 hη_lo hηα)
            (p.norm_compWeighted_sub_le (p.hη0.trans_le hη_lo).le u₁ u₂)
            (norm_nonneg _) (div_nonneg (by positivity) p.hη0.le)))
    _ ≤ ((2 * (p.K₀ : ℝ) / p.η_0) * p.L_N) * (2 * (p.K₀ : ℝ) * ‖ξ₁ - ξ₂‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (p.norm_trajBCF_sub_le hη_lo hηα ξ₁ ξ₂) p.hLN_nn)
          (div_nonneg (by positivity) p.hη0.le)

private lemma decayShiftCLM_trajBCF {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η₁ η₂ : ℝ} (hη₁_lo : p.η_0 ≤ η₁)
    (hη₁₂ : η₁ ≤ η₂) (hη₂α : η₂ ≤ (p.α₀ : ℝ) / 2) (ξ : Z) :
    decayShiftCLM (sub_nonneg.mpr hη₁₂) (p.trajBCF hη₁_lo (hη₁₂.trans hη₂α) ξ) =
      p.trajBCF (hη₁_lo.trans hη₁₂) hη₂α ξ := by
  let u₁ := p.trajBCF hη₁_lo (hη₁₂.trans hη₂α) ξ
  refine (p.contractingWith_lpMap (hη₁_lo.trans hη₁₂) hη₂α ξ).fixedPoint_unique ?_
  have hcomp : decayShiftCLM (sub_nonneg.mpr hη₁₂)
      (compWeighted η₁ (p.hη0.trans_le hη₁_lo).le p.hN_c1.continuous p.hN_cpt u₁) =
      compWeighted η₂ (p.hη0.trans_le (hη₁_lo.trans hη₁₂)).le p.hN_c1.continuous p.hN_cpt
        (decayShiftCLM (sub_nonneg.mpr hη₁₂) u₁) :=
    BoundedContinuousFunction.ext fun t ↦ by
      simp only [decayShiftCLM_apply, compWeighted_apply, smul_smul, ← Real.exp_add]
      have h1 : -(η₂ - η₁) * (t : ℝ) + -η₁ * (t : ℝ) = -η₂ * (t : ℝ) := by ring
      have h2 : η₂ * (t : ℝ) + -(η₂ - η₁) * (t : ℝ) = η₁ * (t : ℝ) := by ring
      rw [h1, h2]
  calc p.lpMap (hη₁_lo.trans hη₁₂) hη₂α ξ (decayShiftCLM (sub_nonneg.mpr hη₁₂) u₁)
      = decayShiftCLM (sub_nonneg.mpr hη₁₂) (p.lpMap hη₁_lo (hη₁₂.trans hη₂α) ξ u₁) := by
        rw [lpMap, lpMap, map_add, hom, hom,
          decayShiftCLM_halfHomCLM p.A₀ p.P_Z p.hsZ (p.hη0.trans_le hη₁_lo) hη₁₂,
          p.decayShiftCLM_green (p.hη0.trans_le hη₁_lo) hη₁₂ hη₂α, hcomp]
    _ = decayShiftCLM (sub_nonneg.mpr hη₁₂) u₁ :=
        congrArg _ (p.trajBCF_eq hη₁_lo (hη₁₂.trans hη₂α) ξ).symm

private lemma proj_trajBCF_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) :
    p.P_Z (p.trajBCF hη_lo hηα ξ 0) = p.P_Z ξ := by
  rw [p.trajBCF_eq hη_lo hηα ξ]
  change p.P_Z (p.hom (p.hη0.trans_le hη_lo) ξ 0 + _) = p.P_Z ξ
  rw [map_add, hom, halfHomCLM_apply, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self, ← mul_apply_eq_comp p.P_Z p.P_Z, p.hPZ.eq, green,
    ContinuousLinearMap.lyapunovPerronIntegralCLM_apply, NNReal.coe_zero,
    ContinuousLinearMap.apply_lyapunovPerronIntegral_zero p.hPZ
      (commute_shiftLinearGen p.hcomm η), add_zero]

private lemma trajBCF_proj_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) :
    p.trajBCF hη_lo hηα (p.P_Z ξ) = p.trajBCF hη_lo hηα ξ := by
  refine (p.contractingWith_lpMap hη_lo hηα ξ).fixedPoint_unique ?_
  have hhom : p.hom (p.hη0.trans_le hη_lo) (p.P_Z ξ) = p.hom (p.hη0.trans_le hη_lo) ξ :=
    BoundedContinuousFunction.ext fun t ↦ by
      simp only [hom, halfHomCLM_apply, ← mul_apply_eq_comp p.P_Z p.P_Z, p.hPZ.eq]
  calc p.lpMap hη_lo hηα ξ (p.trajBCF hη_lo hηα (p.P_Z ξ))
      = p.lpMap hη_lo hηα (p.P_Z ξ) (p.trajBCF hη_lo hηα (p.P_Z ξ)) := by simp only [lpMap, hhom]
    _ = p.trajBCF hη_lo hηα (p.P_Z ξ) := (p.trajBCF_eq hη_lo hηα (p.P_Z ξ)).symm

private lemma commute_trajBCF_zero_eq_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (Q : Z →L[ℝ] Z)
    (hQA : Commute p.A₀ Q) (hQP : Commute p.P_Z Q)
    (hQN : ∀ z : Z, Q z = 0 → Q (p.N z) = 0) {ξ : Z} (hξ : Q ξ = 0) :
    Q (p.trajBCF hη_lo hηα ξ 0) = 0 := by
  have hQ_exp (r : ℝ) {z : Z} (hz : Q z = 0) :
      Q (NormedSpace.exp (r • shiftLinearGen p.A₀ η) z) = 0 := by
    have hcomm_s : Commute (shiftLinearGen p.A₀ η) Q := commute_shiftLinearGen hQA η
    rw [← mul_apply_eq_comp, ((hcomm_s.symm.smul_right r).exp_right).eq, mul_apply_eq_comp, hz,
      map_zero]
  have hQPZ {z : Z} (hz : Q z = 0) : Q (p.P_Z z) = 0 := by
    rw [← mul_apply_eq_comp, hQP.symm.eq, mul_apply_eq_comp, hz, map_zero]
  let Φ := p.lpMap hη_lo hηα ξ
  have hstep (u : ℝ≥0 →ᵇ Z) (hu : ∀ t : ℝ≥0, Q (u t) = 0) (t : ℝ≥0) : Q (Φ u t) = 0 := by
    let F := compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u
    change Q (p.hom (p.hη0.trans_le hη_lo) ξ t + p.green (p.hη0.trans_le hη_lo) hηα F t) = 0
    rw [map_add, hom, halfHomCLM_apply, hQ_exp t (hQPZ hξ), zero_add, green,
      ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      ContinuousLinearMap.lyapunovPerronIntegral_def, map_sub]
    have hF (s : ℝ) : Q (F s.toNNReal) = 0 := by
      change Q (Real.exp _ • p.N (Real.exp _ • u s.toNNReal)) = 0
      rw [map_smul, hQN _ (by rw [map_smul, hu s.toNNReal, smul_zero]), smul_zero]
    have hgF : Continuous fun s : ℝ ↦ F s.toNNReal := F.continuous.comp continuous_real_toNNReal
    have hint1 : Continuous fun s : ℝ ↦
        NormedSpace.exp (((t : ℝ) - s) • shiftLinearGen p.A₀ η) (p.P_Z (F s.toNNReal)) :=
      (((differentiable_exp_smul_const ℝ (shiftLinearGen p.A₀ η)).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply (p.P_Z.continuous.comp hgF))
    have hη_pos : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.mpr (p.hη0.trans_le hη_lo)
    have hint2 := ContinuousLinearMap.integrableOn_lyapunovPerron_unstable
      (norm_exp_shiftLinearGen_sub_proj_le p.huZ (p.hη0.trans_le hη_lo) hηα) hη_pos (t : ℝ)
      hgF.continuousOn (fun s _ ↦ F.norm_coe_le_norm s.toNNReal)
    rw [← Q.intervalIntegral_comp_comm (hint1.intervalIntegrable 0 t),
      ← Q.integral_comp_comm hint2]
    have hz1 (s : ℝ) : Q (NormedSpace.exp (((t : ℝ) - s) • shiftLinearGen p.A₀ η)
        (p.P_Z (F s.toNNReal))) = 0 := hQ_exp _ (hQPZ (hF s))
    have hz2 (s : ℝ) : Q (NormedSpace.exp (((t : ℝ) - s) • shiftLinearGen p.A₀ η)
        (F s.toNNReal - p.P_Z (F s.toNNReal))) = 0 :=
      hQ_exp _ (by rw [map_sub, hF s, hQPZ (hF s), sub_self])
    simp only [hz1, hz2, intervalIntegral.integral_zero, MeasureTheory.integral_zero, sub_self]
  have hiter (n : ℕ) : ∀ t : ℝ≥0, Q ((Φ^[n] 0) t) = 0 := by
    induction n with
    | zero =>
        intro t
        simp
    | succ n ih =>
        intro t
        rw [Function.iterate_succ_apply']
        exact hstep (Φ^[n] 0) ih t
  have htend := (p.contractingWith_lpMap hη_lo hηα ξ).tendsto_iterate_fixedPoint 0
  have heval : Continuous (fun u : ℝ≥0 →ᵇ Z ↦ Q (u 0)) :=
    Q.continuous.comp (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0)).continuous
  exact tendsto_nhds_unique (heval.continuousAt.tendsto.comp htend)
    ((tendsto_const_nhds (x := (0 : Z))).congr fun n ↦ (hiter n 0).symm)

private noncomputable def unweightTraj {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (t : ℝ) : Z :=
  Real.exp (η * t) • p.trajBCF hη_lo hηα ξ t.toNNReal

private lemma hasDerivWithinAt_lpMap_curve {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (u : ℝ≥0 →ᵇ Z) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun r : ℝ ↦ p.lpMap hη_lo hηα ξ u r.toNNReal)
      (shiftLinearGen p.A₀ η (p.lpMap hη_lo hηα ξ u t.toNNReal) +
        compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u t.toNNReal)
      (Ici 0) t := by
  have hη : 0 < η := p.hη0.trans_le hη_lo
  have hη_pos : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.mpr hη
  let F := compWeighted η hη.le p.hN_c1.continuous p.hN_cpt u
  have hg_cont : Continuous fun s : ℝ ↦ F s.toNNReal := F.continuous.comp continuous_real_toNNReal
  have hfull : HasDerivAt
      (fun r : ℝ ↦ NormedSpace.exp (r • shiftLinearGen p.A₀ η) (p.P_Z ξ) +
        ContinuousLinearMap.lyapunovPerronIntegral (shiftLinearGen p.A₀ η) p.P_Z
          (fun s ↦ F s.toNNReal) r)
      (shiftLinearGen p.A₀ η (p.lpMap hη_lo hηα ξ u t.toNNReal) + F t.toNNReal) t := by
    have hd1 : HasDerivAt (fun r ↦ NormedSpace.exp (r • shiftLinearGen p.A₀ η) (p.P_Z ξ))
        (shiftLinearGen p.A₀ η (NormedSpace.exp (t • shiftLinearGen p.A₀ η) (p.P_Z ξ))) t :=
      ((hasDerivAt_exp_smul_const' (shiftLinearGen p.A₀ η) t).clm_apply
        (hasDerivAt_const t (p.P_Z ξ))).congr_deriv
        (by rw [map_zero, add_zero, mul_apply_eq_comp])
    have hd2 := ContinuousLinearMap.hasDerivAt_lyapunovPerronIntegral
      (norm_exp_shiftLinearGen_sub_proj_le p.huZ hη hηα) hη_pos hg_cont
      (fun s ↦ F.norm_coe_le_norm s.toNNReal) t
    refine (hd1.add hd2).congr_deriv ?_
    have heq_t : p.lpMap hη_lo hηα ξ u t.toNNReal =
        NormedSpace.exp (t • shiftLinearGen p.A₀ η) (p.P_Z ξ) +
          ContinuousLinearMap.lyapunovPerronIntegral (shiftLinearGen p.A₀ η) p.P_Z
            (fun s ↦ F s.toNNReal) t := by
      change p.hom hη ξ t.toNNReal + p.green hη hηα F t.toNNReal = _
      rw [hom, halfHomCLM_apply, green, ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
        Real.coe_toNNReal t ht]
    rw [heq_t, map_add]
    abel
  refine hfull.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
  · change p.hom hη ξ r.toNNReal + p.green hη hηα F r.toNNReal = _
    rw [hom, halfHomCLM_apply, green, ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      Real.coe_toNNReal r hr]
  · change p.hom hη ξ t.toNNReal + p.green hη hηα F t.toNNReal = _
    rw [hom, halfHomCLM_apply, green, ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      Real.coe_toNNReal t ht]

private lemma hasDerivWithinAt_unweightTraj {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (p.unweightTraj hη_lo hηα ξ)
      (p.A₀ (p.unweightTraj hη_lo hηα ξ t) + p.N (p.unweightTraj hη_lo hηα ξ t)) (Ici 0) t := by
  let u := p.trajBCF hη_lo hηα ξ
  have hdu : HasDerivWithinAt (fun r : ℝ ↦ u r.toNNReal)
      (shiftLinearGen p.A₀ η (u t.toNNReal) +
        compWeighted η (p.hη0.trans_le hη_lo).le p.hN_c1.continuous p.hN_cpt u t.toNNReal)
      (Ici 0) t := by
    have h1 := p.hasDerivWithinAt_lpMap_curve hη_lo hηα ξ u ht
    rwa [← p.trajBCF_eq hη_lo hηα ξ] at h1
  have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (η * r)) (Real.exp (η * t) * η) (Ici 0) t :=
    (((Real.hasDerivAt_exp (η * t)).comp t
      ((hasDerivAt_id t).const_mul η)).congr_deriv (by ring)).hasDerivWithinAt
  refine (hexp.smul hdu).congr_deriv ?_
  simp only [compWeighted_apply, Real.coe_toNNReal t ht, shiftLinearGen_apply,
    smul_add, smul_sub, smul_smul]
  have hexp1 : Real.exp (η * t) * Real.exp (-η * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  rw [hexp1, one_smul, ← map_smul p.A₀]
  dsimp only [unweightTraj]
  abel

private lemma unweightTraj_eq_trajBCF_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (ξ : Z) {τ : ℝ} (hτ : 0 ≤ τ) :
    p.unweightTraj hη_lo hηα ξ τ = p.trajBCF hη_lo hηα (p.unweightTraj hη_lo hηα ξ τ) 0 := by
  have hη : 0 < η := p.hη0.trans_le hη_lo
  let u := p.trajBCF hη_lo hηα ξ
  let τnn : ℝ≥0 := ⟨τ, hτ⟩
  let v : ℝ≥0 →ᵇ Z := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ≥0 ↦ Real.exp (η * τ) • u (t + τnn))
    (continuous_const.smul (u.continuous.comp (continuous_id.add continuous_const)))
    (Real.exp (η * τ) * ‖u‖) fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (Real.exp_nonneg _)
  have hv0 : v 0 = p.unweightTraj hη_lo hηα ξ τ := by
    change Real.exp (η * τ) • u (0 + τnn) = Real.exp (η * τ) • u τ.toNNReal
    have hτ_eq : τnn = τ.toNNReal := NNReal.coe_injective (Real.coe_toNNReal τ hτ).symm
    rw [zero_add, hτ_eq]
  have hnn (s : ℝ) (hs : 0 ≤ s) : s.toNNReal + τnn = (s + τ).toNNReal :=
    NNReal.coe_injective (by
      rw [NNReal.coe_add, Real.coe_toNNReal s hs, Real.coe_toNNReal (s + τ) (add_nonneg hs hτ)]
      rfl)
  have hdv (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal)
      (shiftLinearGen p.A₀ η (v r.toNNReal) +
        compWeighted η hη.le p.hN_c1.continuous p.hN_cpt v r.toNNReal) (Ici 0) r := by
    have hshift : MapsTo (fun s : ℝ ↦ s + τ) (Ici 0) (Ici 0) :=
      fun s hs ↦ add_nonneg (mem_Ici.mp hs) hτ
    have hdu_rt : HasDerivWithinAt (fun s' : ℝ ↦ u s'.toNNReal)
        (shiftLinearGen p.A₀ η (u (r + τ).toNNReal) +
          compWeighted η hη.le p.hN_c1.continuous p.hN_cpt u (r + τ).toNNReal) (Ici 0) (r + τ) := by
      have h1 := p.hasDerivWithinAt_lpMap_curve hη_lo hηα ξ u (hshift hr)
      rwa [← p.trajBCF_eq hη_lo hηα ξ] at h1
    have hd_comp := ((hdu_rt.scomp r (((hasDerivAt_id r).add_const τ).hasDerivWithinAt)
      hshift).congr_deriv (one_smul ℝ _)).const_smul (Real.exp (η * τ))
    have hd_v : HasDerivWithinAt (fun s : ℝ ↦ v s.toNNReal) _ (Ici 0) r :=
      hd_comp.congr (fun s hs ↦ by
        change Real.exp (η * τ) • u (s.toNNReal + τnn) = Real.exp (η * τ) • u (s + τ).toNNReal
        rw [hnn s hs]) (by
        change Real.exp (η * τ) • u (r.toNNReal + τnn) = Real.exp (η * τ) • u (r + τ).toNNReal
        rw [hnn r hr])
    refine hd_v.congr_deriv ?_
    have hvr : v r.toNNReal = Real.exp (η * τ) • u (r + τ).toNNReal := by
      change Real.exp (η * τ) • u (r.toNNReal + τnn) = _
      rw [hnn r hr]
    rw [smul_add, ← map_smul (shiftLinearGen p.A₀ η), ← hvr, compWeighted_apply, compWeighted_apply,
      Real.coe_toNNReal r hr, Real.coe_toNNReal (r + τ) (hshift hr), hvr, smul_smul, smul_smul,
      ← Real.exp_add, ← Real.exp_add]
    have he1 : η * τ + -η * (r + τ) = -η * r := by ring
    have he2 : η * r + η * τ = η * (r + τ) := by ring
    rw [he1, he2]
  let w_lp := p.lpMap hη_lo hηα (v 0) v
  let d : ℝ → Z := fun r ↦ v r.toNNReal - w_lp r.toNNReal
  let ψ : ℝ → Z := fun r ↦ NormedSpace.exp (r • (-shiftLinearGen p.A₀ η)) (d r)
  have hd_ψ (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : HasDerivWithinAt ψ 0 (Ici 0) r := by
    have hdd : HasDerivWithinAt d (shiftLinearGen p.A₀ η (d r)) (Ici 0) r :=
      ((hdv r hr).sub (p.hasDerivWithinAt_lpMap_curve hη_lo hηα (v 0) v hr)).congr_deriv
        (by
          simp only [d, map_sub]
          abel)
    exact (((hasDerivAt_exp_smul_const (-shiftLinearGen p.A₀ η) r).hasDerivWithinAt).clm_apply
      hdd).congr_deriv (by simp)
  have hψ_const (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : ψ r = d 0 := by
    have hc := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd_ψ s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_ψ s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        simp)
      hr (le_rfl : (0 : ℝ) ∈ Ici 0)
    simpa [ψ] using hc
  have hd_exp (r : ℝ) (hr : 0 ≤ r) : d r = NormedSpace.exp (r • shiftLinearGen p.A₀ η) (d 0) := by
    have hinv : NormedSpace.exp (r • shiftLinearGen p.A₀ η) (ψ r) = d r := by
      simp only [ψ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
        add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    rw [← hinv, hψ_const r hr]
  have hP_d0 : p.P_Z (d 0) = 0 := by
    dsimp only [d, w_lp, lpMap]
    rw [Real.toNNReal_zero, add_apply, map_sub, map_add, hom, halfHomCLM_apply, NNReal.coe_zero,
      zero_smul, NormedSpace.exp_zero, one_apply_eq_self, ← mul_apply_eq_comp p.P_Z p.P_Z,
      p.hPZ.eq, green, ContinuousLinearMap.lyapunovPerronIntegralCLM_apply, NNReal.coe_zero,
      ContinuousLinearMap.apply_lyapunovPerronIntegral_zero p.hPZ
        (commute_shiftLinearGen p.hcomm η), add_zero, sub_self]
  have hd0_zero : d 0 = 0 :=
    ContinuousLinearMap.eq_zero_of_norm_exp_smul_apply_le
      (norm_exp_shiftLinearGen_sub_proj_le p.huZ hη hηα)
      (Real.toNNReal_pos.mpr hη) (commute_shiftLinearGen p.hcomm η) hP_d0 (C := ‖v‖ + ‖w_lp‖)
      fun r hr ↦ by
        rw [← hd_exp r hr]
        exact (norm_sub_le _ _).trans (add_le_add (v.norm_coe_le_norm _) (w_lp.norm_coe_le_norm _))
  have hv_eq_w : v = w_lp := BoundedContinuousFunction.ext fun t ↦ by
    have ht0 : d (t : ℝ) = 0 := by rw [hd_exp t t.coe_nonneg, hd0_zero, map_zero]
    have ht_eq : (t : ℝ).toNNReal = t := NNReal.coe_injective (Real.coe_toNNReal t t.coe_nonneg)
    dsimp only [d] at ht0
    rw [ht_eq] at ht0
    exact sub_eq_zero.mp ht0
  rw [← hv0]
  exact congrArg (fun f : ℝ≥0 →ᵇ Z ↦ f 0)
    ((p.contractingWith_lpMap hη_lo hηα (v 0)).fixedPoint_unique hv_eq_w.symm)

private noncomputable def multDF.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : HalfLPParams Z) (η : ℝ) (u : ℝ≥0 →ᵇ Z) : (ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  bcfApplyCLM (compWeighted η le_rfl (p.hN_c1.continuous_fderiv one_ne_zero)
    (p.hN_cpt.fderiv ℝ) u)

private lemma norm_multDF_le.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : HalfLPParams Z) (η : ℝ) (u : ℝ≥0 →ᵇ Z) : ‖p.multDF η u‖ ≤ p.L_N := by
  refine ContinuousLinearMap.opNorm_le_bound _ p.hLN_nn fun w ↦ ?_
  refine (norm_bcfApplyCLM_apply_le _ w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  refine (BoundedContinuousFunction.norm_le p.hLN_nn).mpr fun t ↦ ?_
  rw [compWeighted_apply, neg_zero, zero_mul, Real.exp_zero, one_smul]
  exact p.hDN _

private noncomputable def varOp.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u : ℝ≥0 →ᵇ Z) : (ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  (p.green (p.hη0.trans_le hη_lo) hηα).comp (p.multDF η u)

private lemma norm_varOp_le.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u : ℝ≥0 →ᵇ Z) : ‖p.varOp hη_lo hηα u‖ ≤ 1 / 4 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (p.norm_green_le_eta0 hη_lo hηα) (p.norm_multDF_le η u)
      (norm_nonneg _) (div_nonneg (by positivity) p.hη0.le)).trans p.hsmall)

private noncomputable def resolvent.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u : ℝ≥0 →ᵇ Z) : (ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  ((Units.oneSub (p.varOp hη_lo hηα u)
    ((p.norm_varOp_le hη_lo hηα u).trans_lt (by norm_num)))⁻¹ :
    ((ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Z))ˣ).val

private lemma norm_resolvent_le.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u : ℝ≥0 →ᵇ Z) : ‖p.resolvent hη_lo hηα u‖ ≤ 2 :=
  norm_oneSub_inv_le_two (p.varOp hη_lo hηα u) (p.norm_varOp_le hη_lo hηα u)

private lemma resolvent_sub_varOp.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u F : ℝ≥0 →ᵇ Z) :
    p.resolvent hη_lo hηα u F - p.varOp hη_lo hηα u (p.resolvent hη_lo hηα u F) = F := by
  simpa [resolvent, mul_apply_eq_comp, sub_apply] using
    DFunLike.congr_fun (Units.oneSub (p.varOp hη_lo hηα u)
      ((p.norm_varOp_le hη_lo hηα u).trans_lt (by norm_num))).val_inv F

private lemma resolvent_apply_sub_varOp.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η : ℝ} (hη_lo : p.η_0 ≤ η)
    (hηα : η ≤ (p.α₀ : ℝ) / 2) (u W : ℝ≥0 →ᵇ Z) :
    p.resolvent hη_lo hηα u (W - p.varOp hη_lo hηα u W) = W := by
  simpa [resolvent, mul_apply_eq_comp, sub_apply] using
    DFunLike.congr_fun (Units.oneSub (p.varOp hη_lo hηα u)
      ((p.norm_varOp_le hη_lo hηα u).trans_lt (by norm_num))).inv_val W

private lemma varOp_trajBCF_decayShift.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η_s η_b η_c : ℝ}
    (hs_lo : p.η_0 ≤ η_s) (hsc : η_s ≤ η_c) (hbc : η_b ≤ η_c)
    (hc_lo : p.η_0 ≤ η_c) (hcα : η_c ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (w : ℝ≥0 →ᵇ Z) :
    p.varOp hc_lo hcα (p.trajBCF hc_lo hcα ξ) (decayShiftCLM (sub_nonneg.mpr hbc) w) =
      p.green (p.hη0.trans_le hc_lo) hcα
        (bcfApplyCLM
          (compWeighted η_s (sub_nonneg.mpr hbc) (p.hN_c1.continuous_fderiv one_ne_zero)
            (p.hN_cpt.fderiv ℝ) (p.trajBCF hs_lo (hsc.trans hcα) ξ)) w) := by
  dsimp only [varOp, ContinuousLinearMap.comp_apply, multDF]
  congr 1
  ext t
  rw [← p.decayShiftCLM_trajBCF hs_lo hsc hcα ξ]
  simp only [bcfApplyCLM_apply, compWeighted_apply, decayShiftCLM_apply, neg_zero, zero_mul,
    Real.exp_zero, one_smul, map_smul, smul_apply, smul_smul, ← Real.exp_add]
  have h1 : η_c * (t : ℝ) + -(η_c - η_s) * (t : ℝ) = η_s * (t : ℝ) := by ring
  rw [h1]

private lemma decayShiftCLM_resolvent_trajBCF.{u} {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (p : HalfLPParams Z) {η₁ η₂ : ℝ} (h₁_lo : p.η_0 ≤ η₁)
    (h₁₂ : η₁ ≤ η₂) (h₂α : η₂ ≤ (p.α₀ : ℝ) / 2) (ξ : Z) (F : ℝ≥0 →ᵇ Z) :
    decayShiftCLM (sub_nonneg.mpr h₁₂)
        (p.resolvent h₁_lo (h₁₂.trans h₂α) (p.trajBCF h₁_lo (h₁₂.trans h₂α) ξ) F) =
      p.resolvent (h₁_lo.trans h₁₂) h₂α (p.trajBCF (h₁_lo.trans h₁₂) h₂α ξ)
        (decayShiftCLM (sub_nonneg.mpr h₁₂) F) := by
  let w₁ := p.resolvent h₁_lo (h₁₂.trans h₂α) (p.trajBCF h₁_lo (h₁₂.trans h₂α) ξ) F
  have hvar : decayShiftCLM (sub_nonneg.mpr h₁₂)
      (p.varOp h₁_lo (h₁₂.trans h₂α) (p.trajBCF h₁_lo (h₁₂.trans h₂α) ξ) w₁) =
      p.varOp (h₁_lo.trans h₁₂) h₂α (p.trajBCF (h₁_lo.trans h₁₂) h₂α ξ)
        (decayShiftCLM (sub_nonneg.mpr h₁₂) w₁) := by
    dsimp only [varOp, ContinuousLinearMap.comp_apply]
    rw [p.decayShiftCLM_green (p.hη0.trans_le h₁_lo) h₁₂ h₂α]
    congr 1
    ext t
    rw [← p.decayShiftCLM_trajBCF h₁_lo h₁₂ h₂α ξ]
    simp only [decayShiftCLM_apply, multDF, bcfApplyCLM_apply, compWeighted_apply, neg_zero,
      zero_mul, Real.exp_zero, one_smul, map_smul, smul_smul, ← Real.exp_add]
    have h1 : η₂ * (t : ℝ) + -(η₂ - η₁) * (t : ℝ) = η₁ * (t : ℝ) := by ring
    rw [h1]
  have hsub := congrArg (decayShiftCLM (sub_nonneg.mpr h₁₂))
    (p.resolvent_sub_varOp h₁_lo (h₁₂.trans h₂α) (p.trajBCF h₁_lo (h₁₂.trans h₂α) ξ) F)
  rw [map_sub, hvar] at hsub
  rw [← hsub]
  exact (p.resolvent_apply_sub_varOp (h₁_lo.trans h₁₂) h₂α
    (p.trajBCF (h₁_lo.trans h₁₂) h₂α ξ) (decayShiftCLM (sub_nonneg.mpr h₁₂) w₁)).symm

private lemma hasFDerivAt_trajBCF.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η₁ η₂ : ℝ} (h₁_lo : p.η_0 ≤ η₁)
    (h₁₂ : η₁ < η₂) (h₂α : η₂ ≤ (p.α₀ : ℝ) / 2) (ξ₀ : Z) :
    HasFDerivAt (p.trajBCF (h₁_lo.trans h₁₂.le) h₂α)
      ((p.resolvent (h₁_lo.trans h₁₂.le) h₂α
        (p.trajBCF (h₁_lo.trans h₁₂.le) h₂α ξ₀)).comp
        (p.hom (p.hη0.trans_le (h₁_lo.trans h₁₂.le)))) ξ₀ := by
  have h₁ : 0 < η₁ := p.hη0.trans_le h₁_lo
  have h₂_lo : p.η_0 ≤ η₂ := h₁_lo.trans h₁₂.le
  have h₂ : 0 < η₂ := p.hη0.trans_le h₂_lo
  let u₁ := p.trajBCF h₁_lo (h₁₂.le.trans h₂α)
  let u₂ := p.trajBCF h₂_lo h₂α
  let R₂ := p.resolvent h₂_lo h₂α (u₂ ξ₀)
  let Φ := compWeighted η₁ (h₁.trans h₁₂).le p.hN_c1.continuous p.hN_cpt
  let DΦ := bcfApplyCLM (compWeighted η₁ (sub_pos.mpr h₁₂).le
    (p.hN_c1.continuous_fderiv one_ne_zero) (p.hN_cpt.fderiv ℝ) (u₁ ξ₀))
  have hcomp_eq (ξ : Z) :
      compWeighted η₂ h₂.le p.hN_c1.continuous p.hN_cpt (u₂ ξ) = Φ (u₁ ξ) :=
    BoundedContinuousFunction.ext fun t ↦ by
      change _ = compWeighted η₁ h₂.le p.hN_c1.continuous p.hN_cpt (u₁ ξ) t
      dsimp only [u₁, u₂]
      rw [compWeighted_apply, compWeighted_apply, ← p.decayShiftCLM_trajBCF h₁_lo h₁₂.le h₂α ξ,
        decayShiftCLM_apply, smul_smul, ← Real.exp_add]
      have h_exp : η₂ * (t : ℝ) + -(η₂ - η₁) * (t : ℝ) = η₁ * (t : ℝ) := by ring
      rw [h_exp]
  have hident (ζ : Z) :
      u₂ (ξ₀ + ζ) - u₂ ξ₀ - R₂ (p.hom h₂ ζ) =
        R₂ (p.green h₂ h₂α (Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀) - DΦ (u₁ (ξ₀ + ζ) - u₁ ξ₀))) := by
    let δ₁ := u₁ (ξ₀ + ζ) - u₁ ξ₀
    let δ₂ := u₂ (ξ₀ + ζ) - u₂ ξ₀
    have hδ_shift : decayShiftCLM (sub_nonneg.mpr h₁₂.le) δ₁ = δ₂ := by
      dsimp only [δ₁, δ₂, u₁, u₂]
      rw [map_sub, p.decayShiftCLM_trajBCF h₁_lo h₁₂.le h₂α,
        p.decayShiftCLM_trajBCF h₁_lo h₁₂.le h₂α]
    have hvar_eq : p.varOp h₂_lo h₂α (u₂ ξ₀) δ₂ = p.green h₂ h₂α (DΦ δ₁) := by
      rw [← hδ_shift]
      exact p.varOp_trajBCF_decayShift h₁_lo h₁₂.le h₁₂.le h₂_lo h₂α ξ₀ δ₁
    have hfp : δ₂ = p.hom h₂ ζ + p.green h₂ h₂α (Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀)) := by
      calc δ₂ = p.lpMap h₂_lo h₂α (ξ₀ + ζ) (u₂ (ξ₀ + ζ)) - p.lpMap h₂_lo h₂α ξ₀ (u₂ ξ₀) :=
            congrArg₂ Sub.sub (p.trajBCF_eq h₂_lo h₂α (ξ₀ + ζ)) (p.trajBCF_eq h₂_lo h₂α ξ₀)
        _ = _ := by
            simp only [lpMap, hcomp_eq, map_add, map_sub]
            abel
    have hlin : (δ₂ - R₂ (p.hom h₂ ζ)) - p.varOp h₂_lo h₂α (u₂ ξ₀) (δ₂ - R₂ (p.hom h₂ ζ)) =
        p.green h₂ h₂α (Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀) - DΦ δ₁) := by
      have hR := p.resolvent_sub_varOp h₂_lo h₂α (u₂ ξ₀) (p.hom h₂ ζ)
      rw [map_sub, hvar_eq]
      calc δ₂ - R₂ (p.hom h₂ ζ) - (p.green h₂ h₂α (DΦ δ₁) -
              p.varOp h₂_lo h₂α (u₂ ξ₀) (R₂ (p.hom h₂ ζ)))
          = δ₂ - (R₂ (p.hom h₂ ζ) - p.varOp h₂_lo h₂α (u₂ ξ₀) (R₂ (p.hom h₂ ζ))) -
              p.green h₂ h₂α (DΦ δ₁) := by abel
        _ = δ₂ - p.hom h₂ ζ - p.green h₂ h₂α (DΦ δ₁) := by rw [hR]
        _ = p.green h₂ h₂α (Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀) - DΦ δ₁) := by
            rw [hfp, add_sub_cancel_left, ← map_sub]
    rw [← hlin]
    exact (p.resolvent_apply_sub_varOp h₂_lo h₂α (u₂ ξ₀) _).symm
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hK_pos : 0 < (p.K₀ : ℝ) := zero_lt_one.trans_le p.hK₀
  let Cop : ℝ := 8 * (p.K₀ : ℝ) ^ 2 / p.η_0
  have hCop_pos : 0 < Cop := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hK_pos)) p.hη0
  have hfd_Φ := hasFDerivAt_compWeighted h₁ h₁₂ p.hN_c1 p.hN_cpt (u₁ ξ₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd_Φ
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfd_Φ (div_pos hε hCop_pos))
  refine Metric.eventually_nhds_iff.mpr ⟨δu / (2 * (p.K₀ : ℝ)), by positivity, fun ζ hζ ↦ ?_⟩
  rw [dist_zero_right] at hζ
  let δ₁ := u₁ (ξ₀ + ζ) - u₁ ξ₀
  have hδ₁_le : ‖δ₁‖ ≤ 2 * (p.K₀ : ℝ) * ‖ζ‖ := by
    simpa only [δ₁, u₁, add_sub_cancel_left] using p.norm_trajBCF_sub_le h₁_lo (h₁₂.le.trans h₂α)
      (ξ₀ + ζ) ξ₀
  have hδ₁_lt : dist δ₁ 0 < δu := by
    rw [dist_zero_right]
    calc ‖δ₁‖ ≤ 2 * (p.K₀ : ℝ) * ‖ζ‖ := hδ₁_le
      _ < 2 * (p.K₀ : ℝ) * (δu / (2 * (p.K₀ : ℝ))) := mul_lt_mul_of_pos_left hζ (by positivity)
      _ = δu := by field_simp [hK_pos.ne']
  have hrem := hδu hδ₁_lt
  rw [show u₁ ξ₀ + δ₁ = u₁ (ξ₀ + ζ) from add_sub_cancel _ _] at hrem
  change ‖u₂ (ξ₀ + ζ) - u₂ ξ₀ - R₂ (p.hom h₂ ζ)‖ ≤ ε * ‖ζ‖
  rw [hident ζ]
  calc ‖R₂ (p.green h₂ h₂α (Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀) - DΦ δ₁))‖
      ≤ ‖R₂‖ * (‖p.green h₂ h₂α‖ * ‖Φ (u₁ (ξ₀ + ζ)) - Φ (u₁ ξ₀) - DΦ δ₁‖) :=
        (R₂.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((p.green h₂ h₂α).le_opNorm _) (norm_nonneg _))
    _ ≤ 2 * ((2 * (p.K₀ : ℝ) / p.η_0) * ((ε / Cop) * (2 * (p.K₀ : ℝ) * ‖ζ‖))) :=
        mul_le_mul (p.norm_resolvent_le h₂_lo h₂α (u₂ ξ₀))
          (mul_le_mul (p.norm_green_le_eta0 h₂_lo h₂α)
            (hrem.trans (mul_le_mul_of_nonneg_left hδ₁_le (by positivity)))
            (norm_nonneg _) (div_nonneg (by positivity) p.hη0.le))
          (by positivity) zero_le_two
    _ = ε * ‖ζ‖ := by
        dsimp only [Cop]
        field_simp [hK_pos.ne', p.hη0.ne']
        ring

private noncomputable def resCurve.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η_a η_c : ℝ} (ha_lo : p.η_0 ≤ η_a)
    (hac : η_a ≤ η_c) (hcα : η_c ≤ (p.α₀ : ℝ) / 2) (G : Z → (ℝ≥0 →ᵇ Z)) (ξ : Z) :
    ℝ≥0 →ᵇ Z :=
  p.resolvent (ha_lo.trans hac) hcα (p.trajBCF (ha_lo.trans hac) hcα ξ)
    (decayShiftCLM (sub_nonneg.mpr hac) (G ξ))

private lemma decayShiftCLM_resCurve.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η_a η_b η_c : ℝ} (ha_lo : p.η_0 ≤ η_a)
    (hab : η_a ≤ η_b) (hbc : η_b ≤ η_c) (hcα : η_c ≤ (p.α₀ : ℝ) / 2)
    (G : Z → (ℝ≥0 →ᵇ Z)) (ξ : Z) :
    decayShiftCLM (sub_nonneg.mpr hbc) (p.resCurve ha_lo hab (hbc.trans hcα) G ξ) =
      p.resCurve ha_lo (hab.trans hbc) hcα G ξ := by
  dsimp only [resCurve]
  rw [p.decayShiftCLM_resolvent_trajBCF (ha_lo.trans hab) hbc hcα ξ,
    decayShiftCLM_sub_trans hab hbc]

private lemma resCurve_sub_eq.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (p : HalfLPParams Z) {η_s η_a η_b η_c : ℝ}
    (hs_lo : p.η_0 ≤ η_s) (hsc : η_s ≤ η_c) (ha_lo : p.η_0 ≤ η_a)
    (hab : η_a ≤ η_b) (hbc : η_b ≤ η_c) (hcα : η_c ≤ (p.α₀ : ℝ) / 2)
    (G : Z → (ℝ≥0 →ᵇ Z)) (ξ₁ ξ₂ : Z) :
    let hc_lo : p.η_0 ≤ η_c := ha_lo.trans (hab.trans hbc)
    let Φ_s : Z → ℝ≥0 →ᵇ (Z →L[ℝ] Z) := fun ξ ↦
      compWeighted η_s (sub_nonneg.mpr hbc) (p.hN_c1.continuous_fderiv one_ne_zero)
        (p.hN_cpt.fderiv ℝ) (p.trajBCF hs_lo (hsc.trans hcα) ξ)
    p.resCurve ha_lo (hab.trans hbc) hcα G ξ₁ - p.resCurve ha_lo (hab.trans hbc) hcα G ξ₂ =
      p.resolvent hc_lo hcα (p.trajBCF hc_lo hcα ξ₂)
        (decayShiftCLM (sub_nonneg.mpr (hab.trans hbc)) (G ξ₁ - G ξ₂) +
          p.green (p.hη0.trans_le hc_lo) hcα
            (bcfApplyCLM (Φ_s ξ₁ - Φ_s ξ₂)
              (p.resCurve ha_lo hab (hbc.trans hcα) G ξ₁))) := by
  intro hc_lo Φ_s
  let u_c := p.trajBCF hc_lo hcα
  let w_b := p.resCurve ha_lo hab (hbc.trans hcα) G
  let w_c := p.resCurve ha_lo (hab.trans hbc) hcα G
  have hw_shift : decayShiftCLM (sub_nonneg.mpr hbc) (w_b ξ₁) = w_c ξ₁ :=
    p.decayShiftCLM_resCurve ha_lo hab hbc hcα G ξ₁
  have heq1 := p.resolvent_sub_varOp hc_lo hcα (u_c ξ₁)
    (decayShiftCLM (sub_nonneg.mpr (hab.trans hbc)) (G ξ₁))
  have heq2 := p.resolvent_sub_varOp hc_lo hcα (u_c ξ₂)
    (decayShiftCLM (sub_nonneg.mpr (hab.trans hbc)) (G ξ₂))
  change w_c ξ₁ - p.varOp hc_lo hcα (u_c ξ₁) (w_c ξ₁) = _ at heq1
  change w_c ξ₂ - p.varOp hc_lo hcα (u_c ξ₂) (w_c ξ₂) = _ at heq2
  have hvar1 : p.varOp hc_lo hcα (u_c ξ₁) (w_c ξ₁) =
      p.green (p.hη0.trans_le hc_lo) hcα (bcfApplyCLM (Φ_s ξ₁) (w_b ξ₁)) := by
    rw [← hw_shift]
    exact p.varOp_trajBCF_decayShift hs_lo hsc hbc hc_lo hcα ξ₁ (w_b ξ₁)
  have hvar2 : p.varOp hc_lo hcα (u_c ξ₂) (w_c ξ₁) =
      p.green (p.hη0.trans_le hc_lo) hcα (bcfApplyCLM (Φ_s ξ₂) (w_b ξ₁)) := by
    rw [← hw_shift]
    exact p.varOp_trajBCF_decayShift hs_lo hsc hbc hc_lo hcα ξ₂ (w_b ξ₁)
  have hdiff : (w_c ξ₁ - w_c ξ₂) - p.varOp hc_lo hcα (u_c ξ₂) (w_c ξ₁ - w_c ξ₂) =
      decayShiftCLM (sub_nonneg.mpr (hab.trans hbc)) (G ξ₁ - G ξ₂) +
        p.green (p.hη0.trans_le hc_lo) hcα (bcfApplyCLM (Φ_s ξ₁ - Φ_s ξ₂) (w_b ξ₁)) := by
    rw [map_sub (p.varOp hc_lo hcα (u_c ξ₂)), map_sub (decayShiftCLM _), map_sub bcfApplyCLM,
      sub_apply, map_sub (p.green _ _), ← hvar1, ← hvar2, ← heq1, ← heq2]
    abel
  rw [← hdiff]
  exact (p.resolvent_apply_sub_varOp hc_lo hcα (u_c ξ₂) (w_c ξ₁ - w_c ξ₂)).symm

private def resGap : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * resGap k + k + 3

private lemma one_le_resGap : ∀ j : ℕ, 1 ≤ resGap j
  | 0 => le_rfl
  | k + 1 => by
      dsimp only [resGap]
      omega

private theorem contDiff_resCurve.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (p : HalfLPParams Z) :
    ∀ (j : ℕ) {η_s η_a η_c : ℝ} (hs_lo : p.η_0 ≤ η_s) (hsα : η_s ≤ (p.α₀ : ℝ) / 2)
      (ha_lo : p.η_0 ≤ η_a) (hac : η_a ≤ η_c) (hcα : η_c ≤ (p.α₀ : ℝ) / 2)
      (_hgap : η_a + (resGap j : ℝ) * η_s ≤ η_c)
      (_hN_j : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) p.N)
      (_hu_s : ContDiff ℝ (j : WithTop ℕ∞) (p.trajBCF hs_lo hsα))
      {G : Z → (ℝ≥0 →ᵇ Z)} (_hG : ContDiff ℝ (j : WithTop ℕ∞) G),
      ContDiff ℝ (j : WithTop ℕ∞) (p.resCurve ha_lo hac hcα G)
  | 0, η_s, η_a, η_c, hs_lo, hsα, ha_lo, hac, hcα, hgap, _, hu_s, G, hG => by
      have hηs_pos : 0 < η_s := p.hη0.trans_le hs_lo
      have hηa_pos : 0 < η_a := p.hη0.trans_le ha_lo
      have hac_lt : η_a < η_c := by
        dsimp only [resGap] at hgap
        push_cast at hgap
        linarith
      have hsc : η_s ≤ η_c := by
        dsimp only [resGap] at hgap
        push_cast at hgap
        linarith
      have hc_lo : p.η_0 ≤ η_c := ha_lo.trans hac
      let Φ_s : Z → ℝ≥0 →ᵇ (Z →L[ℝ] Z) := fun ξ ↦
        compWeighted η_s (sub_nonneg.mpr hac) (p.hN_c1.continuous_fderiv one_ne_zero)
          (p.hN_cpt.fderiv ℝ) (p.trajBCF hs_lo hsα ξ)
      have hΦ_cont : Continuous Φ_s :=
        (continuous_compWeighted hηs_pos.le (sub_pos.mpr hac_lt)
          (p.hN_c1.continuous_fderiv one_ne_zero) (p.hN_cpt.fderiv ℝ)).comp
          (contDiff_zero.mp hu_s)
      have hG_cont : Continuous G := contDiff_zero.mp hG
      refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_)
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      let w_a0 := p.resCurve ha_lo le_rfl (hac.trans hcα) G ξ₀
      let Cg : ℝ := 2 * (p.K₀ : ℝ) / p.η_0
      have hCg_nn : 0 ≤ Cg := div_nonneg (by positivity) p.hη0.le
      have hbd (ξ : Z) : ‖p.resCurve ha_lo hac hcα G ξ - p.resCurve ha_lo hac hcα G ξ₀‖ ≤
          2 * (‖G ξ₀ - G ξ‖ + Cg * (‖Φ_s ξ₀ - Φ_s ξ‖ * ‖w_a0‖)) := by
        rw [norm_sub_rev, p.resCurve_sub_eq hs_lo hsc ha_lo le_rfl hac hcα G ξ₀ ξ]
        refine ((p.resolvent hc_lo hcα _).le_opNorm _).trans ?_
        refine mul_le_mul (p.norm_resolvent_le hc_lo hcα _) ?_ (norm_nonneg _) zero_le_two
        refine (norm_add_le _ _).trans (add_le_add (norm_decayShiftCLM_apply_le _ _) ?_)
        refine ((p.green _ hcα).le_opNorm _).trans ?_
        exact mul_le_mul (p.norm_green_le_eta0 hc_lo hcα)
          (norm_bcfApplyCLM_apply_le _ _) (norm_nonneg _) hCg_nn
      have htG : Tendsto (fun ξ ↦ ‖G ξ₀ - G ξ‖) (𝓝 ξ₀) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hG_cont.continuousAt).congr
          fun ξ ↦ norm_sub_rev (G ξ) (G ξ₀)
      have htΦ : Tendsto (fun ξ ↦ ‖Φ_s ξ₀ - Φ_s ξ‖) (𝓝 ξ₀) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hΦ_cont.continuousAt).congr
          fun ξ ↦ norm_sub_rev (Φ_s ξ) (Φ_s ξ₀)
      have htrhs : Tendsto (fun ξ ↦ 2 * (‖G ξ₀ - G ξ‖ + Cg * (‖Φ_s ξ₀ - Φ_s ξ‖ * ‖w_a0‖)))
          (𝓝 ξ₀) (𝓝 0) := by
        simpa using (htG.add ((htΦ.mul_const ‖w_a0‖).const_mul Cg)).const_mul 2
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd htrhs
  | k + 1, η_s, η_a, η_c, hs_lo, hsα, ha_lo, hac, hcα, hgap, hN_j, hu_s, G, hG => by
      have hηs_pos : 0 < η_s := p.hη0.trans_le hs_lo
      have hηa_pos : 0 < η_a := p.hη0.trans_le ha_lo
      have hrg_pos : (1 : ℝ) ≤ (resGap k : ℝ) := Nat.one_le_cast.mpr (one_le_resGap k)
      let η₁ : ℝ := η_a + (resGap k : ℝ) * η_s
      let η₂ : ℝ := η₁ + ((k + 3 : ℕ) : ℝ) * η_s
      have hgap' : η₂ + (resGap k : ℝ) * η_s ≤ η_c := by
        dsimp only [η₂, η₁]
        dsimp only [resGap] at hgap
        push_cast at hgap ⊢
        linarith
      have ha1 : η_a ≤ η₁ := by
        dsimp only [η₁]
        nlinarith
      have h12_lt : η₁ < η₂ := by
        dsimp only [η₂]
        have : 0 < ((k + 3 : ℕ) : ℝ) * η_s := by positivity
        linarith
      have h2c : η₂ ≤ η_c := by nlinarith
      have ha2 : η_a ≤ η₂ := ha1.trans h12_lt.le
      have h2_lo : p.η_0 ≤ η₂ := ha_lo.trans ha2
      have h2α : η₂ ≤ (p.α₀ : ℝ) / 2 := h2c.trans hcα
      have h1α : η₁ ≤ (p.α₀ : ℝ) / 2 := h12_lt.le.trans h2α
      have hs2 : η_s ≤ η₂ := by
        dsimp only [η₂, η₁]
        push_cast
        nlinarith
      have hN_k : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) p.N :=
        hN_j.of_le (by exact_mod_cast Nat.le_succ (k + 1))
      have hu_k : ContDiff ℝ (k : WithTop ℕ∞) (p.trajBCF hs_lo hsα) :=
        hu_s.of_le (by exact_mod_cast Nat.le_succ k)
      have hG_k : ContDiff ℝ (k : WithTop ℕ∞) G :=
        hG.of_le (by exact_mod_cast Nat.le_succ k)
      let w₁ := p.resCurve ha_lo ha1 h1α G
      have hw₁_ck : ContDiff ℝ (k : WithTop ℕ∞) w₁ :=
        contDiff_resCurve p k hs_lo hsα ha_lo ha1 h1α le_rfl hN_k hu_k hG_k
      have hw₁_cont : Continuous w₁ := hw₁_ck.continuous
      have hDN_ck1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ p.N) := by
        have hN_eq : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) p.N := by exact_mod_cast hN_j
        exact (contDiff_succ_iff_fderiv.mp hN_eq).2.2
      have hδ12 : ((k + 1 + 1 : ℕ) : ℝ) * η_s < η₂ - η₁ := by
        have hsub : η₂ - η₁ = ((k + 3 : ℕ) : ℝ) * η_s := by
          dsimp only [η₂]
          ring
        rw [hsub]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : k + 1 + 1 < k + 3)) hηs_pos
      let Φ₂ : Z → ℝ≥0 →ᵇ (Z →L[ℝ] Z) := fun ξ ↦
        compWeighted η_s (sub_nonneg.mpr h12_lt.le) (p.hN_c1.continuous_fderiv one_ne_zero)
          (p.hN_cpt.fderiv ℝ) (p.trajBCF hs_lo hsα ξ)
      have hΦ₂_ck1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Φ₂ :=
        (contDiff_compWeighted (k + 1) hηs_pos (sub_nonneg.mpr h12_lt.le) hδ12
          hDN_ck1 (p.hN_cpt.fderiv ℝ)).comp hu_s
      have hΦ₂_diff : Differentiable ℝ Φ₂ :=
        hΦ₂_ck1.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
      have hG_diff : Differentiable ℝ G :=
        hG.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
      let u₂ := p.trajBCF h2_lo h2α
      let w₂ := p.resCurve ha_lo ha2 h2α G
      let H_clm (ξ : Z) : Z →L[ℝ] (ℝ≥0 →ᵇ Z) :=
        (decayShiftCLM (sub_nonneg.mpr ha2)).comp (fderiv ℝ G ξ) +
          (p.green (p.hη0.trans_le h2_lo) h2α).comp
            ((bcfApplyCLM.flip (w₁ ξ)).comp (fderiv ℝ Φ₂ ξ))
      let Lw₂ (ξ : Z) : Z →L[ℝ] (ℝ≥0 →ᵇ Z) :=
        (p.resolvent h2_lo h2α (u₂ ξ)).comp (H_clm ξ)
      have hfd_w₂ (ξ₀ : Z) : HasFDerivAt w₂ (Lw₂ ξ₀) ξ₀ := by
        have hclm_o {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
            [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {fn : Z → X}
            (hfn : fn =o[𝓝 0] (id : Z → Z)) : (fun ζ ↦ L (fn ζ)) =o[𝓝 0] (id : Z → Z) := by
          refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
          have hL1 : 0 < ‖L‖ + 1 := by positivity
          filter_upwards [Asymptotics.isLittleO_iff.mp hfn (div_pos hε hL1)] with ζ hζ
          calc ‖L (fn ζ)‖ ≤ (‖L‖ + 1) * ‖fn ζ‖ :=
                (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
            _ ≤ (‖L‖ + 1) * ((ε / (‖L‖ + 1)) * ‖id ζ‖) :=
                mul_le_mul_of_nonneg_left hζ hL1.le
            _ = ε * ‖id ζ‖ := by field_simp [hL1.ne']
        have hrem_G : (fun ζ ↦ G (ξ₀ + ζ) - G ξ₀ - fderiv ℝ G ξ₀ ζ) =o[𝓝 0] id :=
          hasFDerivAt_iff_isLittleO_nhds_zero.mp (hG_diff ξ₀).hasFDerivAt
        have hrem_bcf := isLittleO_bcfApplyCLM_sub (hΦ₂_diff ξ₀).hasFDerivAt hw₁_cont.continuousAt
        have hcomb := hclm_o (p.resolvent h2_lo h2α (u₂ ξ₀))
          ((hclm_o (decayShiftCLM (sub_nonneg.mpr ha2)) hrem_G).add
            (hclm_o (p.green (p.hη0.trans_le h2_lo) h2α) hrem_bcf))
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        refine hcomb.congr' (Eventually.of_forall fun ζ ↦ ?_) EventuallyEq.rfl
        have hsub := p.resCurve_sub_eq hs_lo hs2 ha_lo ha1 h12_lt.le h2α G (ξ₀ + ζ) ξ₀
        change w₂ (ξ₀ + ζ) - w₂ ξ₀ = p.resolvent h2_lo h2α (u₂ ξ₀)
          (decayShiftCLM (sub_nonneg.mpr ha2) (G (ξ₀ + ζ) - G ξ₀) +
            p.green (p.hη0.trans_le h2_lo) h2α
              (bcfApplyCLM (Φ₂ (ξ₀ + ζ) - Φ₂ ξ₀) (w₁ (ξ₀ + ζ)))) at hsub
        have hLw : Lw₂ ξ₀ ζ = p.resolvent h2_lo h2α (u₂ ξ₀)
            (decayShiftCLM (sub_nonneg.mpr ha2) (fderiv ℝ G ξ₀ ζ) +
              p.green (p.hη0.trans_le h2_lo) h2α
                (bcfApplyCLM (fderiv ℝ Φ₂ ξ₀ ζ) (w₁ ξ₀))) := rfl
        dsimp only
        rw [hsub, hLw, ← map_sub (p.resolvent h2_lo h2α (u₂ ξ₀))]
        congr 1
        rw [map_sub (decayShiftCLM _), map_sub (p.green _ _)]
        abel
      have hwc_eq : p.resCurve ha_lo hac hcα G =
          fun ξ ↦ decayShiftCLM (sub_nonneg.mpr h2c) (w₂ ξ) :=
        funext fun ξ ↦ (p.decayShiftCLM_resCurve ha_lo ha2 h2c hcα G ξ).symm
      have hfd_wc (ξ₀ : Z) : HasFDerivAt (p.resCurve ha_lo hac hcα G)
          ((decayShiftCLM (sub_nonneg.mpr h2c)).comp (Lw₂ ξ₀)) ξ₀ := by
        rw [hwc_eq]
        exact (decayShiftCLM (sub_nonneg.mpr h2c)).hasFDerivAt.comp ξ₀ (hfd_w₂ ξ₀)
      change ContDiff ℝ ((k : WithTop ℕ∞) + 1) (p.resCurve ha_lo hac hcα G)
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨fun ξ₀ ↦ (hfd_wc ξ₀).differentiableAt, fun hω ↦ by simp at hω, fun v ↦ ?_⟩
      have hfderiv_v : (fun ξ ↦ fderiv ℝ (p.resCurve ha_lo hac hcα G) ξ v) =
          p.resCurve h2_lo h2c hcα (fun ξ ↦ H_clm ξ v) := by
        funext ξ
        rw [(hfd_wc ξ).fderiv]
        dsimp only [ContinuousLinearMap.comp_apply, Lw₂, resCurve]
        exact p.decayShiftCLM_resolvent_trajBCF h2_lo h2c hcα ξ (H_clm ξ v)
      rw [hfderiv_v]
      have hHv_ck : ContDiff ℝ (k : WithTop ℕ∞) (fun ξ ↦ H_clm ξ v) := by
        have hdG : ContDiff ℝ (k : WithTop ℕ∞) (fun ξ ↦ fderiv ℝ G ξ v) := by
          have hG_eq : ContDiff ℝ ((k : WithTop ℕ∞) + 1) G := by exact_mod_cast hG
          exact ((contDiff_succ_iff_fderiv.mp hG_eq).2.2).clm_apply contDiff_const
        have hdΦ : ContDiff ℝ (k : WithTop ℕ∞) (fun ξ ↦ fderiv ℝ Φ₂ ξ v) := by
          have hΦ_eq : ContDiff ℝ ((k : WithTop ℕ∞) + 1) Φ₂ := by exact_mod_cast hΦ₂_ck1
          exact ((contDiff_succ_iff_fderiv.mp hΦ_eq).2.2).clm_apply contDiff_const
        have hbcf : ContDiff ℝ (k : WithTop ℕ∞)
            (fun ξ ↦ bcfApplyCLM (fderiv ℝ Φ₂ ξ v) (w₁ ξ)) :=
          ((bcfApplyCLM (Z := Z) (Y := Z)).contDiff.comp hdΦ).clm_apply hw₁_ck
        exact ((decayShiftCLM (sub_nonneg.mpr ha2)).contDiff.comp hdG).add
          ((p.green (p.hη0.trans_le h2_lo) h2α).contDiff.comp hbcf)
      exact contDiff_resCurve p k hs_lo hsα h2_lo h2c hcα hgap' hN_k hu_k hHv_ck

private def trajWeightMul : ℕ → ℕ
  | 0 => 1
  | j + 1 => 1 + resGap j * trajWeightMul j

private lemma one_le_trajWeightMul : ∀ n : ℕ, 1 ≤ trajWeightMul n
  | 0 => le_rfl
  | j + 1 => by
      dsimp only [trajWeightMul]
      omega

private theorem contDiff_trajBCF.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (p : HalfLPParams Z) :
    ∀ (n : ℕ) (hn_lo : p.η_0 ≤ (trajWeightMul n : ℝ) * p.η_0)
      (hn_α : (trajWeightMul n : ℝ) * p.η_0 ≤ (p.α₀ : ℝ) / 2)
      (_hN_n : ContDiff ℝ (n : WithTop ℕ∞) p.N),
      ContDiff ℝ (n : WithTop ℕ∞) (p.trajBCF hn_lo hn_α)
  | 0, hn_lo, hn_α, _ => by
      refine contDiff_zero.mpr (LipschitzWith.continuous (K := ⟨2 * (p.K₀ : ℝ), by positivity⟩) ?_)
      refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact p.norm_trajBCF_sub_le hn_lo hn_α ξ₁ ξ₂
  | j + 1, _, hn_α, hN_n => by
      have hrg : (1 : ℝ) ≤ (resGap j : ℝ) := Nat.one_le_cast.mpr (one_le_resGap j)
      have htw : (1 : ℝ) ≤ (trajWeightMul j : ℝ) := Nat.one_le_cast.mpr (one_le_trajWeightMul j)
      let η_s : ℝ := (trajWeightMul j : ℝ) * p.η_0
      let η_c : ℝ := (trajWeightMul (j + 1) : ℝ) * p.η_0
      have hs_lo : p.η_0 ≤ η_s := by
        dsimp only [η_s]
        nlinarith [p.hη0]
      have hηs_pos : 0 < η_s := p.hη0.trans_le hs_lo
      have hgap : p.η_0 + (resGap j : ℝ) * η_s ≤ η_c := by
        dsimp only [η_s, η_c, trajWeightMul]
        push_cast
        linarith
      have hac_lt : p.η_0 < η_c := by nlinarith
      have hs_c : η_s ≤ η_c := by nlinarith [p.hη0]
      have hsα : η_s ≤ (p.α₀ : ℝ) / 2 := hs_c.trans hn_α
      have hN_j : ContDiff ℝ (j : WithTop ℕ∞) p.N :=
        hN_n.of_le (by exact_mod_cast Nat.le_succ j)
      have hu_s : ContDiff ℝ (j : WithTop ℕ∞) (p.trajBCF hs_lo hsα) :=
        contDiff_trajBCF p j hs_lo hsα hN_j
      have hfd (ξ₀ : Z) := p.hasFDerivAt_trajBCF le_rfl hac_lt hn_α ξ₀
      change ContDiff ℝ ((j : WithTop ℕ∞) + 1) (p.trajBCF hac_lt.le hn_α)
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨fun ξ₀ ↦ (hfd ξ₀).differentiableAt, fun hω ↦ by simp at hω, fun ζ ↦ ?_⟩
      have hfderiv_ζ : (fun ξ ↦ fderiv ℝ (p.trajBCF hac_lt.le hn_α) ξ ζ) =
          p.resCurve le_rfl hac_lt.le hn_α (fun _ ↦ p.hom p.hη0 ζ) := by
        funext ξ
        rw [(hfd ξ).fderiv]
        dsimp only [ContinuousLinearMap.comp_apply, resCurve, hom]
        rw [decayShiftCLM_halfHomCLM p.A₀ p.P_Z p.hsZ p.hη0 hac_lt.le ζ]
      rw [hfderiv_ζ]
      exact contDiff_resCurve p j hs_lo hsα le_rfl hac_lt.le hn_α hgap hN_n hu_s contDiff_const

end HalfLPParams

end HalfLineSmoothness

/-! ### Section 2: Main $C^m$ half-line invariant trajectory theorem and `[Nontrivial]` witnesses -/

/-- **Existence of a $C^m$ forward half-line invariant trajectory family**:
given a finite-dimensional real normed space $Z$, continuous linear operators $A_0, P_Z \in
\mathcal{L}(Z, Z)$ with $P_Z^2 = P_Z$ and $A_0 P_Z = P_Z A_0$, uniform bounds
$\|e^{t A_0} P_Z z\| \le K_0 \|z\|$ for $t \ge 0$ and
$\|e^{t A_0}(z - P_Z z)\| \le K_0 e^{\alpha_0 t} \|z\|$ for $t \le 0$ ($K_0 \ge 1$,
$\alpha_0 > 0$), regularity order $m \ge 1$, and Lipschitz factor $\theta \in (0, 1/4]$,
there exists $L_{\max} > 0$ such that every compactly supported $C^m$ nonlinearity $N \colon
Z \to Z$ with $\sup_z \|DN(z)\| \le L_{\max}$ admits a trajectory family $\gamma \colon Z \to
\mathbb{R} \to Z$ satisfying $C^m$ initial-value regularity, projection invariance, Lipschitz
complement control, commuting kernel invariance, forward ODE satisfaction on $[0, \infty)$, and
semiflow consistency $\gamma_\xi(\tau) = \gamma_{\gamma_\xi(\tau)}(0)$ for $\tau \ge 0$. -/
theorem exists_halfLine_invariant_trajectory_family
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A₀ P_Z : Z →L[ℝ] Z) {K₀ α₀ : ℝ}
    (hPZ : IsIdempotentElem P_Z) (hcomm : Commute A₀ P_Z)
    (hK₀ : 1 ≤ K₀) (hα₀ : 0 < α₀)
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    (huZ : ∀ t : ℝ, t ≤ 0 → ∀ z : Z,
      ‖NormedSpace.exp (t • A₀) (z - P_Z z)‖ ≤ K₀ * Real.exp (α₀ * t) * ‖z‖)
    (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 4) :
    ∃ L_max : ℝ, 0 < L_max ∧
      ∀ {N : Z → Z}, ContDiff ℝ (m : WithTop ℕ∞) N → HasCompactSupport N →
        (∀ z : Z, ‖fderiv ℝ N z‖ ≤ L_max) →
        ∃ γ : Z → ℝ → Z,
          ContDiff ℝ (m : WithTop ℕ∞) (fun ξ : Z ↦ γ ξ 0) ∧
          (∀ ξ : Z, P_Z (γ ξ 0) = P_Z ξ) ∧
          (∀ ξ : Z, γ (P_Z ξ) = γ ξ) ∧
          (∀ ξ₁ ξ₂ : Z,
            ‖(γ ξ₁ 0 - P_Z ξ₁) - (γ ξ₂ 0 - P_Z ξ₂)‖ ≤ θ * (2 * K₀) * ‖ξ₁ - ξ₂‖) ∧
          (∀ (Q : Z →L[ℝ] Z), Commute A₀ Q → Commute P_Z Q →
            (∀ z : Z, Q z = 0 → Q (N z) = 0) →
            ∀ ξ : Z, Q ξ = 0 → Q (γ ξ 0) = 0) ∧
          (∀ ξ : Z, ∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt (γ ξ) (A₀ (γ ξ t) + N (γ ξ t)) (Ici 0) t) ∧
          (∀ ξ : Z, ∀ τ : ℝ, 0 ≤ τ → γ ξ τ = γ (γ ξ τ) 0) := by
  let M : ℝ := (HalfLPParams.trajWeightMul m : ℝ)
  have hM_ge1 : 1 ≤ M := Nat.one_le_cast.mpr (HalfLPParams.one_le_trajWeightMul m)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀
  let η_0 : ℝ := α₀ / (2 * M)
  have hη0_pos : 0 < η_0 := by positivity
  let L_max : ℝ := θ * η_0 / (2 * K₀)
  refine ⟨L_max, by positivity, fun {N} hN_cm hN_cpt hDN ↦ ?_⟩
  have hN_c1 : ContDiff ℝ 1 N := hN_cm.of_le (by exact_mod_cast hm)
  have hsmall_θ : (2 * K₀ / η_0) * L_max = θ := by
    dsimp only [L_max]
    field_simp [hK₀_pos.ne', hη0_pos.ne']
  have hη0_α : η_0 ≤ α₀ / 2 := by
    dsimp only [η_0]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  let p : HalfLPParams Z :=
    { A₀ := A₀, P_Z := P_Z, K₀ := ⟨K₀, hK₀_pos.le⟩, α₀ := ⟨α₀, hα₀.le⟩,
      N := N, L_N := L_max, η_0 := η_0, hPZ := hPZ, hcomm := hcomm, hK₀ := hK₀,
      hα₀ := by exact_mod_cast hα₀, hsZ := hsZ, huZ := huZ, hN_c1 := hN_c1, hN_cpt := hN_cpt,
      hLN_nn := by positivity, hDN := hDN, hη0 := hη0_pos, hη0_α := hη0_α,
      hsmall := hsmall_θ.le.trans hθ_le }
  have hm_α : (HalfLPParams.trajWeightMul m : ℝ) * p.η_0 ≤ (p.α₀ : ℝ) / 2 := by
    change M * (α₀ / (2 * M)) ≤ α₀ / 2
    field_simp [hM_pos.ne']
    exact le_rfl
  have hm_lo : p.η_0 ≤ (HalfLPParams.trajWeightMul m : ℝ) * p.η_0 := by
    change p.η_0 ≤ M * p.η_0
    nlinarith
  let γ : Z → ℝ → Z := p.unweightTraj hm_lo hm_α
  have hγ0 (ξ : Z) : γ ξ 0 = p.trajBCF hm_lo hm_α ξ 0 := by
    change Real.exp (_ * 0) • p.trajBCF hm_lo hm_α ξ (0 : ℝ).toNNReal = _
    rw [mul_zero, Real.exp_zero, one_smul, Real.toNNReal_zero]
  refine ⟨γ, ?_, fun ξ ↦ hγ0 ξ ▸ p.proj_trajBCF_zero hm_lo hm_α ξ, ?_, ?_, ?_,
    fun ξ t ht ↦ p.hasDerivWithinAt_unweightTraj hm_lo hm_α ξ ht,
    fun ξ τ hτ ↦ hγ0 (γ ξ τ) ▸ p.unweightTraj_eq_trajBCF_zero hm_lo hm_α ξ hτ⟩
  · have hfn_eq : (fun ξ : Z ↦ γ ξ 0) =
        ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0) : (ℝ≥0 →ᵇ Z) →L[ℝ] Z) ∘
          p.trajBCF hm_lo hm_α) :=
      funext hγ0
    rw [hfn_eq]
    exact (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0) :
      (ℝ≥0 →ᵇ Z) →L[ℝ] Z).contDiff.comp (p.contDiff_trajBCF m hm_lo hm_α hN_cm)
  · intro ξ
    funext t
    dsimp only [γ, HalfLPParams.unweightTraj]
    rw [p.trajBCF_proj_eq hm_lo hm_α ξ]
  · intro ξ₁ ξ₂
    rw [hγ0 ξ₁, hγ0 ξ₂]
    refine (p.norm_trajBCF_zero_sub_proj_le hm_lo hm_α ξ₁ ξ₂).trans ?_
    change ((2 * K₀ / η_0) * L_max) * (2 * K₀ * ‖ξ₁ - ξ₂‖) ≤ θ * (2 * K₀) * ‖ξ₁ - ξ₂‖
    rw [hsmall_θ]
    exact le_of_eq (by ring)
  · intro Q hQA hQP hQN ξ hξ
    rw [hγ0 ξ]
    exact p.commute_trajBCF_zero_eq_zero hm_lo hm_α Q hQA hQP hQN hξ

/-- **Positive `[Nontrivial]` witness**: on any nontrivial finite-dimensional real normed space
$Z$, the contracting linear semiflow $\dot z = -z$ ($A_0 = -I$, $P_Z = I$, $N = 0$) admits a
nontrivial $C^2$ forward half-line trajectory family $\gamma \colon Z \to \mathbb{R} \to Z$. -/
theorem exists_nontrivial_halfLine_invariant_family
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Nontrivial Z] :
    ∃ γ : Z → ℝ → Z,
      ContDiff ℝ (2 : WithTop ℕ∞) (fun ξ : Z ↦ γ ξ 0) ∧
      (∃ z₁ z₂ : Z, γ z₁ 0 ≠ γ z₂ 0) ∧
      (∀ ξ : Z, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (γ ξ) (-γ ξ t) (Ici 0) t) := by
  have hsZ (t : ℝ) (ht : 0 ≤ t) (z : Z) :
      ‖NormedSpace.exp (t • (-1 : Z →L[ℝ] Z)) ((1 : Z →L[ℝ] Z) z)‖ ≤ 1 * ‖z‖ := by
    have hsh := exp_shiftLinearGen_apply (0 : Z →L[ℝ] Z) 1 t z
    simp only [shiftLinearGen_def, zero_sub, one_smul, smul_zero, NormedSpace.exp_zero,
      one_apply_eq_self] at hsh
    rw [one_apply_eq_self, hsh, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (norm_nonneg z)
  have huZ (t : ℝ) (_ : t ≤ 0) (z : Z) :
      ‖NormedSpace.exp (t • (-1 : Z →L[ℝ] Z)) (z - (1 : Z →L[ℝ] Z) z)‖ ≤
        1 * Real.exp (1 * t) * ‖z‖ := by
    rw [one_apply_eq_self, sub_self, map_zero, norm_zero]
    positivity
  obtain ⟨L_max, hL_pos, hfam⟩ := exists_halfLine_invariant_trajectory_family
    (-1 : Z →L[ℝ] Z) (1 : Z →L[ℝ] Z) IsIdempotentElem.one (Commute.one_right (-1))
    le_rfl one_pos hsZ huZ 2 (by omega) (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  obtain ⟨γ, hγ_c2, hγ_proj, _, _, _, hγ_ode, _⟩ := hfam (N := fun _ : Z ↦ (0 : Z))
    contDiff_const HasCompactSupport.zero (fun z ↦ by
      rw [fderiv_const_apply, norm_zero]
      exact hL_pos.le)
  obtain ⟨z₁, z₂, hz_ne⟩ := exists_pair_ne Z
  refine ⟨γ, hγ_c2, ⟨z₁, z₂, fun heq ↦ hz_ne ?_⟩, fun ξ t ht ↦ ?_⟩
  · have h1 := hγ_proj z₁
    have h2 := hγ_proj z₂
    simp only [one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, heq]
  · simpa using hγ_ode ξ t ht

/-- **Negative `[Nontrivial]` witness**: on any nontrivial real normed space $Z$, no forward
half-line trajectory family $\gamma \colon Z \to \mathbb{R} \to Z$ solving $\dot\gamma_\xi =
\gamma_\xi$ on $[0, \infty)$ with $\gamma_\xi(0) = \xi$ can remain bounded along every initial
condition $\xi \in Z$. -/
theorem not_exists_bounded_halfLine_expanding_family
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z] :
    ¬∃ γ : Z → ℝ → Z,
      (∀ ξ : Z, γ ξ 0 = ξ) ∧
      (∀ ξ : Z, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (γ ξ) (γ ξ t) (Ici 0) t) ∧
      (∀ ξ : Z, ∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖γ ξ t‖ ≤ C) := by
  rintro ⟨γ, hγ0, hγ_ode, hγ_bdd⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : Z)
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨C, hC⟩ := hγ_bdd ξ
  let ψ : ℝ → Z := fun t ↦ Real.exp (-t) • γ ξ t
  have hd_ψ (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt ψ 0 (Ici 0) t := by
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Ici 0) t :=
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv
        (by ring)).hasDerivWithinAt
    refine (hexp.smul (hγ_ode ξ t ht)).congr_deriv ?_
    rw [neg_smul, add_neg_cancel]
  have hconst (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ψ t = ξ := by
    have hc := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hd_ψ s hs).differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hd_ψ s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        simp)
      ht (le_rfl : (0 : ℝ) ∈ Ici 0)
    simpa [ψ, hγ0 ξ] using hc
  let T : ℝ := max 0 (C / ‖ξ‖)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hγT : γ ξ T = Real.exp T • ξ := by
    conv_rhs => rw [← hconst T hT_nn]
    dsimp only [ψ]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hbdT := hC T hT_nn
  rw [hγT, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hbdT
  have hT_gt : C / ‖ξ‖ < Real.exp T := by
    have h1 : C / ‖ξ‖ ≤ T := le_max_right _ _
    linarith [Real.add_one_le_exp T]
  have hgt : C < Real.exp T * ‖ξ‖ := (div_lt_iff₀ hξ_pos).mp hT_gt
  linarith

end Dynamics
