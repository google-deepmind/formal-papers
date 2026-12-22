/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SobolevAlgebra
public import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
public import PaperLib.Analysis.ODE.ConstantGronwall

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-Component Degasperis–Procesi System: Unconditional Uniqueness

Unconditional uniqueness of nonlocal hyperbolic-form solutions `IsHamiltonianSolutionOn` for the
two-component Degasperis–Procesi system on compact intervals `[0, T]` and half-open intervals
`[0, T)`, proved via an elementary `H¹(ℝ) × L²(ℝ)` energy estimate, skew-symmetry integration by
parts, second-derivative Helmholtz resolvent bounds, and Grönwall's inequality under standard Lean
axioms.

## Main declarations

* `PDE.TwoComponentDP.eqOn_of_isHamiltonianSolutionOn_Icc`: uniqueness of
  `IsHamiltonianSolutionOn` on `[0, T]` (`0 ≤ T`).
* `PDE.TwoComponentDP.eqOn_of_isHamiltonianSolutionOn_Ico`: uniqueness of
  `IsHamiltonianSolutionOn` on `[0, T)`.

## Source notes

None.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real Topology

private abbrev EnergySpace : Type :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume : Measure ℝ))

private def energyEquiv : EnergySpace ≃L[ℝ] (Fin 3 → Lp ℝ 2 (volume : Measure ℝ)) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private def mkEnergy (v₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) : EnergySpace :=
  energyEquiv.symm ![v₀, v₁, v₂]

private lemma mkEnergy_ofLp (v₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    (mkEnergy v₀ v₁ v₂).ofLp = ![v₀, v₁, v₂] := rfl

private lemma inner_mkEnergy (a₀ a₁ a₂ b₀ b₁ b₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪mkEnergy a₀ a₁ a₂, mkEnergy b₀ b₁ b₂⟫_ℝ =
      ⟪a₀, b₀⟫_ℝ + ⟪a₁, b₁⟫_ℝ + ⟪a₂, b₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, mkEnergy_ofLp, mkEnergy_ofLp]
  rfl

private lemma l2_inner_eq_integral (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_sq_l2 (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, f x ^ 2 = ‖f‖ ^ 2 := by
  have h : ⟪f, f⟫_ℝ = ∫ x : ℝ, f x ^ 2 := by
    rw [l2_inner_eq_integral]
    exact integral_congr_ae (.of_forall fun x ↦ (sq (f x)).symm)
  rw [← h, real_inner_self_eq_norm_sq]

private lemma norm_wkpValue1D_zero (u : RealHk 0) :
    ‖TauCeti.wkpValue1D 0 u‖ = ‖u‖ := by
  rw [← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]

private lemma norm_wkpValue1D_le (k : ℕ) (u : RealHk k) :
    ‖TauCeti.wkpValue1D k u‖ ≤ ‖u‖ := by
  rw [TauCeti.norm_wkpValue1D]
  exact TauCeti.Wkp.norm_value_le k u

private lemma norm_wkpValue1D_wkpMulH1_le (u v : RealHk 1) :
    ‖TauCeti.wkpValue1D 1 (wkpMulH1 u v)‖ ≤
      lInftyNormHk le_rfl u * ‖TauCeti.wkpValue1D 1 v‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 0 (wkpMulH1 u v), ← wkpMulH1H0_lowerOrder,
    norm_wkpValue1D_zero, ← TauCeti.wkpValue1D_lowerOrder 0 v, norm_wkpValue1D_zero]
  exact norm_wkpMulH1H0_le u (TauCeti.Wkp.lowerOrder 0 v)

private lemma norm_wkpValue1D_wkpMulH2_le (u v : RealHk 2) :
    ‖TauCeti.wkpValue1D 2 (wkpMulH2 u v)‖ ≤
      lInftyNormHk (Nat.le_succ 1) u * ‖TauCeti.wkpValue1D 2 v‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 1 (wkpMulH2 u v), lowerOrder_wkpMulH2,
    ← TauCeti.wkpValue1D_lowerOrder 1 v, ← lInftyNormHk_lowerOrder le_rfl u]
  exact norm_wkpValue1D_wkpMulH1_le _ _

private lemma integral_wkpValue1D_mul_wkpEval1D_mul_deriv (f a : RealHk 1) :
    ∫ x : ℝ, TauCeti.wkpValue1D 1 f x *
        (TauCeti.wkpEval1D 1 le_rfl a x * TauCeti.wkpIterDeriv1D 1 1 le_rfl f x) =
      -(1 / 2 : ℝ) *
        ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl a x := by
  have hibp := TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg (wkpSqH1 f) a
  have hL : ∫ x : ℝ, TauCeti.wkpValue1D 1 (wkpSqH1 f) x *
      TauCeti.wkpIterDeriv1D 1 1 le_rfl a x =
      ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl a x := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f] with x hsq hf
    rw [hsq, wkpEval1D_wkpSqH1, hf]
  have hR : ∫ x : ℝ, TauCeti.wkpIterDeriv1D 1 1 le_rfl (wkpSqH1 f) x *
      TauCeti.wkpValue1D 1 a x =
      2 * ∫ x : ℝ, TauCeti.wkpValue1D 1 f x *
        (TauCeti.wkpEval1D 1 le_rfl a x * TauCeti.wkpIterDeriv1D 1 1 le_rfl f x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hd : TauCeti.wkpIterDeriv1D 1 1 le_rfl (wkpSqH1 f) =
        TauCeti.wkpValue1D 0 ((2 : ℝ) • wkpMulH1H0 f (TauCeti.wkpDeriv1D 0 f)) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH1]
    rw [hd, map_smul]
    filter_upwards
      [Lp.coeFn_smul (2 : ℝ) (TauCeti.wkpValue1D 0 (wkpMulH1H0 f (TauCeti.wkpDeriv1D 0 f))),
      wkpValue1D_wkpMulH1H0_ae f (TauCeti.wkpDeriv1D 0 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl a,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f] with x hsm hmul ha hf
    rw [hsm, Pi.smul_apply, smul_eq_mul, hmul, ha, hf,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    ring
  rw [hL, hR] at hibp
  linarith

private lemma abs_inner_advection_le (a₂ g : RealHk 2) :
    |⟪TauCeti.wkpValue1D 2 g,
        TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 a₂)
          (TauCeti.wkpDeriv1D 1 g))⟫_ℝ| ≤
      (1 / 2 : ℝ) * ‖a₂‖ * ‖TauCeti.wkpValue1D 2 g‖ ^ 2 := by
  set a : RealHk 1 := TauCeti.Wkp.lowerOrder 1 a₂
  set da : RealHk 1 := TauCeti.wkpDeriv1D 1 a₂
  set f : RealHk 1 := TauCeti.Wkp.lowerOrder 1 g
  have hfg : TauCeti.wkpValue1D 1 f = TauCeti.wkpValue1D 2 g :=
    TauCeti.wkpValue1D_lowerOrder 1 g
  have hmul : TauCeti.wkpValue1D 1 (wkpMulH1 a (TauCeti.wkpDeriv1D 1 g)) =
      TauCeti.wkpValue1D 0 (wkpMulH1H0 a (TauCeti.wkpDeriv1D 0 f)) := by
    rw [← TauCeti.wkpValue1D_lowerOrder 0 (wkpMulH1 a (TauCeti.wkpDeriv1D 1 g)),
      ← wkpMulH1H0_lowerOrder, TauCeti.lowerOrder_wkpDeriv1D 0 g]
  have hinner : ⟪TauCeti.wkpValue1D 2 g,
      TauCeti.wkpValue1D 1 (wkpMulH1 a (TauCeti.wkpDeriv1D 1 g))⟫_ℝ =
      -(1 / 2 : ℝ) *
        ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl a x := by
    rw [← hfg, hmul, l2_inner_eq_integral, ← integral_wkpValue1D_mul_wkpEval1D_mul_deriv f a]
    refine integral_congr_ae ?_
    filter_upwards [wkpValue1D_wkpMulH1H0_ae a (TauCeti.wkpDeriv1D 0 f)] with x hx
    rw [hx, TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
  have hda_eq : TauCeti.wkpIterDeriv1D 1 1 le_rfl a = TauCeti.wkpValue1D 1 da := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero,
      ← TauCeti.lowerOrder_wkpDeriv1D 0 a₂, TauCeti.wkpValue1D_lowerOrder]
  have hint_eq : ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl a x =
      ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpEval1D 1 le_rfl da x := by
    rw [hda_eq]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl da] with x hx
    rw [hx]
  have hf_sq_int : Integrable (fun x : ℝ ↦ TauCeti.wkpValue1D 1 f x ^ 2) volume := by
    have hL2 := (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (TauCeti.wkpValue1D 1 f))).mp (Lp.memLp _)
    refine hL2.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hint_le :
      ‖∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpEval1D 1 le_rfl da x‖ ≤
        lInftyNormHk le_rfl da * ‖TauCeti.wkpValue1D 1 f‖ ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_sq_l2 (TauCeti.wkpValue1D 1 f), ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hf_sq_int.const_mul (lInftyNormHk le_rfl da)) (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    calc TauCeti.wkpValue1D 1 f x ^ 2 * |TauCeti.wkpEval1D 1 le_rfl da x|
        ≤ TauCeti.wkpValue1D 1 f x ^ 2 * lInftyNormHk le_rfl da :=
          mul_le_mul_of_nonneg_left (abs_wkpEval1D_le_lInftyNormHk le_rfl da x) (sq_nonneg _)
      _ = lInftyNormHk le_rfl da * TauCeti.wkpValue1D 1 f x ^ 2 := mul_comm _ _
  have hda_le : lInftyNormHk le_rfl da ≤ ‖a₂‖ :=
    (lInftyNormHk_le_norm le_rfl da).trans (TauCeti.norm_wkpDeriv1D_le 1 a₂)
  rw [hinner, hint_eq, hfg, abs_mul, abs_neg, abs_of_pos (by norm_num)]
  rw [Real.norm_eq_abs, hfg] at hint_le
  have h1 : (1 / 2 : ℝ) *
      |∫ x : ℝ, TauCeti.wkpValue1D 2 g x ^ 2 * TauCeti.wkpEval1D 1 le_rfl da x| ≤
      (1 / 2 : ℝ) * (lInftyNormHk le_rfl da * ‖TauCeti.wkpValue1D 2 g‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hint_le (by norm_num)
  have h2 : lInftyNormHk le_rfl da * ‖TauCeti.wkpValue1D 2 g‖ ^ 2 ≤
      ‖a₂‖ * ‖TauCeti.wkpValue1D 2 g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hda_le (sq_nonneg _)
  linarith

private lemma norm_wkpValue1D_wkpSqH2_sub_le (a b : RealHk 2) :
    ‖TauCeti.wkpValue1D 2 (wkpSqH2 a - wkpSqH2 b)‖ ≤
      (‖a‖ + ‖b‖) * ‖TauCeti.wkpValue1D 2 (a - b)‖ := by
  have heq : wkpSqH2 a - wkpSqH2 b = wkpMulH2 (a + b) (a - b) := by
    refine TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
    rw [map_sub, _root_.sub_apply, wkpEval1D_wkpSqH2, wkpEval1D_wkpSqH2, wkpEval1D_wkpMulH2,
      map_add, map_sub, _root_.add_apply, _root_.sub_apply]
    ring
  rw [heq]
  have hlinf : lInftyNormHk (Nat.le_succ 1) (a + b) ≤ ‖a‖ + ‖b‖ :=
    (lInftyNormHk_le_norm (Nat.le_succ 1) (a + b)).trans (norm_add_le a b)
  exact (norm_wkpValue1D_wkpMulH2_le (a + b) (a - b)).trans
    (mul_le_mul_of_nonneg_right hlinf (norm_nonneg _))

private lemma norm_wkpValue1D_lowerOrder_helmholtzDerivResolvent1D_le (g : RealHk 2) :
    ‖TauCeti.wkpValue1D 2
        (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g))‖ ≤
      ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖ * ‖TauCeti.wkpValue1D 2 g‖ := by
  set h : RealHk 0 := TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 g)
  have heq : TauCeti.wkpValue1D 2
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g)) =
      TauCeti.wkpValue1D 1 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0 h) := by
    rw [← TauCeti.wkpValue1D_lowerOrder 1,
      TauCeti.lowerOrder_helmholtzDerivResolvent1D 1 zero_lt_one 1 g,
      TauCeti.lowerOrder_helmholtzDerivResolvent1D 1 zero_lt_one 0 _]
  have hnorm_h : ‖h‖ = ‖TauCeti.wkpValue1D 2 g‖ := by
    rw [← TauCeti.wkpValue1D_lowerOrder 1 g, ← TauCeti.wkpValue1D_lowerOrder 0 _,
      norm_wkpValue1D_zero]
  rw [heq, ← hnorm_h]
  exact (norm_wkpValue1D_le 1 _).trans
    ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0).le_opNorm h)

private lemma norm_wkpValue1D_deriv_helmholtzDerivResolvent1D_le (g : RealHk 2) :
    ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
        (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g)))‖ ≤
      2 * ‖TauCeti.wkpValue1D 2 g‖ := by
  have heq : TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g))) =
      -(TauCeti.wkpValue1D 2 g - TauCeti.wkpValue1D 0
        (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 0
          (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 g)))) := by
    rw [← TauCeti.lowerOrder_wkpDeriv1D 1,
      show TauCeti.wkpDeriv1D 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g) =
        -(g - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 g) from
        neg_eq_iff_eq_neg.mp (neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 g)]
    rw [← TauCeti.Wkp.lowerOrderL_apply 1, map_neg, map_sub,
      TauCeti.Wkp.lowerOrderL_apply 1, TauCeti.Wkp.lowerOrderL_apply 1,
      map_neg, map_sub, TauCeti.wkpValue1D_lowerOrder 1 g,
      ← TauCeti.wkpValue1D_lowerOrder 0 _,
      TauCeti.lowerOrder_helmholtzResolvent1DMap 1 zero_lt_one 1 _,
      TauCeti.lowerOrder_helmholtzResolvent1DMap 1 zero_lt_one 0 _]
  rw [heq, norm_neg]
  have hres : ‖TauCeti.wkpValue1D 0 (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 0
      (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 g)))‖ ≤ ‖TauCeti.wkpValue1D 2 g‖ := by
    rw [norm_wkpValue1D_zero, ← TauCeti.wkpValue1D_lowerOrder 1 g,
      ← TauCeti.wkpValue1D_lowerOrder 0 _, norm_wkpValue1D_zero]
    exact TauCeti.norm_helmholtzResolvent1DMap_le 1 zero_lt_one 0 _
  linarith [norm_sub_le (TauCeti.wkpValue1D 2 g)
    (TauCeti.wkpValue1D 0 (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 0
      (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 g))))]

private def dpRhsU (u : RealHk 3) (ρ : RealHk 2) : RealHk 2 :=
  -wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.wkpDeriv1D 2 u) +
    TauCeti.Wkp.lowerOrder 2 (dpNonlinF u) +
    TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)

private def dpRhsRho (u : RealHk 3) (ρ : RealHk 2) : RealHk 1 :=
  -wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u)) (TauCeti.wkpDeriv1D 1 ρ) -
    (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
      (TauCeti.Wkp.lowerOrder 1 ρ)

private def stateVec (w : RealHk 3) (η : RealHk 2) : EnergySpace :=
  mkEnergy
    (TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w))
    (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)))
    (TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η))

private def stateDerivVec (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) : EnergySpace :=
  mkEnergy
    (TauCeti.wkpValue1D 2 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂))
    (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂)))
    (TauCeti.wkpValue1D 1 (dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂))

private lemma wkpMulH2_sub_wkpMulH2 (a₁ a₂ b₁ b₂ : RealHk 2) :
    wkpMulH2 a₁ b₁ - wkpMulH2 a₂ b₂ =
      wkpMulH2 a₁ (b₁ - b₂) + wkpMulH2 (a₁ - a₂) b₂ := by
  refine TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
  rw [map_sub, map_add, _root_.sub_apply, _root_.add_apply, wkpEval1D_wkpMulH2,
    wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH2, map_sub, map_sub,
    _root_.sub_apply, _root_.sub_apply]
  ring

private lemma dpNonlinF_sub (u₁ u₂ : RealHk 3) :
    dpNonlinF u₁ - dpNonlinF u₂ =
      -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
        (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂)) := by
  rw [dpNonlinF_def, dpNonlinF_def, map_sub, smul_sub]

private lemma dpNonlinE_sub (ρ₁ ρ₂ : RealHk 2) :
    dpNonlinE ρ₁ - dpNonlinE ρ₂ =
      -(1 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
        (wkpSqH2 ρ₁ - wkpSqH2 ρ₂) := by
  rw [dpNonlinE_def, dpNonlinE_def, map_sub, smul_sub]

private lemma inner_stateDeriv_le (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    ⟪stateVec (u₁ - u₂) (ρ₁ - ρ₂), stateDerivVec u₁ u₂ ρ₁ ρ₂⟫_ℝ ≤
      (19 + 4 * ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖) * M *
        ‖stateVec (u₁ - u₂) (ρ₁ - ρ₂)‖ ^ 2 := by
  set w : RealHk 3 := u₁ - u₂
  set η : RealHk 2 := ρ₁ - ρ₂
  set Z : EnergySpace := stateVec w η
  set R₀ : ℝ := ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖
  have hM : 0 ≤ M := (norm_nonneg u₁).trans hu₁
  have hR₀ : 0 ≤ R₀ := norm_nonneg _
  have hz0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 0
  have hz1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w))‖ ≤
      ‖Z‖ := PiLp.norm_apply_le Z 1
  have hz1' : ‖TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 w)‖ ≤ ‖Z‖ := by
    rwa [← TauCeti.wkpValue1D_lowerOrder 1, TauCeti.lowerOrder_wkpDeriv1D 1 w]
  have hz2 : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 2
  have hz2' : ‖TauCeti.wkpValue1D 2 η‖ ≤ ‖Z‖ := by
    rwa [← TauCeti.wkpValue1D_lowerOrder 1 η]
  have hu1_2 : ‖TauCeti.Wkp.lowerOrder 2 u₁‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₁).trans hu₁
  have hu2_2 : ‖TauCeti.Wkp.lowerOrder 2 u₂‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₂).trans hu₂
  have hu1_x : ‖TauCeti.wkpDeriv1D 2 u₁‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 2 u₁).trans hu₁
  have hu2_x : ‖TauCeti.wkpDeriv1D 2 u₂‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 2 u₂).trans hu₂
  have hu1_1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁)‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans hu1_2
  have hu1_x1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁)‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans hu1_x
  have hu2_x1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂)‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans hu2_x
  have hu2_xx1 : ‖TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u₂)‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 1 _).trans hu2_x
  have hρ2_1 : ‖TauCeti.Wkp.lowerOrder 1 ρ₂‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 ρ₂).trans hρ₂
  have hρ2_x1 : ‖TauCeti.wkpDeriv1D 1 ρ₂‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 1 ρ₂).trans hρ₂
  have hw2_eq : TauCeti.Wkp.lowerOrder 2 u₁ - TauCeti.Wkp.lowerOrder 2 u₂ =
      TauCeti.Wkp.lowerOrder 2 w := by
    simp only [← TauCeti.Wkp.lowerOrderL_apply 2, map_sub, w]
  have hwx_eq : TauCeti.wkpDeriv1D 2 u₁ - TauCeti.wkpDeriv1D 2 u₂ =
      TauCeti.wkpDeriv1D 2 w := by
    rw [← map_sub]
  have hF0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))‖ ≤
      3 * R₀ * M * ‖Z‖ := by
    rw [dpNonlinF_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_lowerOrder_helmholtzDerivResolvent1D_le
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le
      (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.Wkp.lowerOrder 2 u₂)
    rw [hw2_eq] at hsq
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq hR₀)
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (3 / 2 : ℝ) * ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))))‖
        ≤ (3 / 2 : ℝ) * (R₀ * ((‖TauCeti.Wkp.lowerOrder 2 u₁‖ +
            ‖TauCeti.Wkp.lowerOrder 2 u₂‖) *
            ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖)) := by
          gcongr
      _ ≤ (3 / 2 : ℝ) * (R₀ * ((M + M) * ‖Z‖)) := by gcongr
      _ = 3 * R₀ * M * ‖Z‖ := by ring
  have hE0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂))‖ ≤
      R₀ * M * ‖Z‖ := by
    rw [dpNonlinE_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_lowerOrder_helmholtzDerivResolvent1D_le (wkpSqH2 ρ₁ - wkpSqH2 ρ₂)
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le ρ₁ ρ₂
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq hR₀)
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (1 / 2 : ℝ) * ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ₁ - wkpSqH2 ρ₂)))‖
        ≤ (1 / 2 : ℝ) * (R₀ * ((‖ρ₁‖ + ‖ρ₂‖) * ‖TauCeti.wkpValue1D 2 η‖)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (R₀ * ((M + M) * ‖Z‖)) := by gcongr
      _ = R₀ * M * ‖Z‖ := by ring
  have hF1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
      (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)))‖ ≤ 6 * M * ‖Z‖ := by
    rw [dpNonlinF_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_deriv_helmholtzDerivResolvent1D_le
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le
      (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.Wkp.lowerOrder 2 u₂)
    rw [hw2_eq] at hsq
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (3 / 2 : ℝ) * ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂)))))‖
        ≤ (3 / 2 : ℝ) * (2 * ((‖TauCeti.Wkp.lowerOrder 2 u₁‖ +
            ‖TauCeti.Wkp.lowerOrder 2 u₂‖) *
            ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖)) := by
          gcongr
      _ ≤ (3 / 2 : ℝ) * (2 * ((M + M) * ‖Z‖)) := by gcongr
      _ = 6 * M * ‖Z‖ := by ring
  have hE1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
      (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂)))‖ ≤ 2 * M * ‖Z‖ := by
    rw [dpNonlinE_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_deriv_helmholtzDerivResolvent1D_le (wkpSqH2 ρ₁ - wkpSqH2 ρ₂)
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le ρ₁ ρ₂
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (1 / 2 : ℝ) * ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ₁ - wkpSqH2 ρ₂))))‖
        ≤ (1 / 2 : ℝ) * (2 * ((‖ρ₁‖ + ‖ρ₂‖) * ‖TauCeti.wkpValue1D 2 η‖)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (2 * ((M + M) * ‖Z‖)) := by gcongr
      _ = 2 * M * ‖Z‖ := by ring
  have hdU_eq : dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂ =
      -wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w) -
        wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂) := by
    have hmul := wkpMulH2_sub_wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁)
      (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 u₁) (TauCeti.wkpDeriv1D 2 u₂)
    rw [hw2_eq, hwx_eq] at hmul
    dsimp only [dpRhsU]
    have hF : TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁) - TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₂) =
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂) := by
      simp only [← TauCeti.Wkp.lowerOrderL_apply 2, map_sub]
    have hE : TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁) - TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₂) =
        TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂) := by
      simp only [← TauCeti.Wkp.lowerOrderL_apply 2, map_sub]
    rw [show (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 u₁) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁) + TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁)) -
        (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 u₂) +
          TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₂) + TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₂)) =
        -(wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 u₁) -
          wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 u₂)) +
          (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁) - TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₂)) +
          (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁) - TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₂))
        by abel, hmul, hF, hE]
    abel
  have hcomp0 : ⟪Z.ofLp 0, (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ ≤
      (2 + 4 * R₀) * M * ‖Z‖ ^ 2 := by
    have ht1 : ‖TauCeti.wkpValue1D 2
        (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w))‖ ≤ M * ‖Z‖ :=
      (norm_wkpValue1D_wkpMulH2_le _ _).trans (mul_le_mul
        ((lInftyNormHk_le_norm (Nat.le_succ 1) _).trans hu1_2) hz1' (norm_nonneg _) hM)
    have ht2 : ‖TauCeti.wkpValue1D 2
        (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂))‖ ≤ M * ‖Z‖ := by
      rw [wkpMulH2_comm]
      exact (norm_wkpValue1D_wkpMulH2_le _ _).trans (mul_le_mul
        ((lInftyNormHk_le_norm (Nat.le_succ 1) _).trans hu2_x) hz0 (norm_nonneg _) hM)
    have hnorm0 : ‖(stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0‖ ≤ (2 + 4 * R₀) * M * ‖Z‖ := by
      change ‖TauCeti.wkpValue1D 2 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂)‖ ≤ _
      rw [hdU_eq, map_add, map_add, map_sub, map_neg]
      have htri1 := norm_add_le
        (-TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w)) -
          TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂)) +
          TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)))
        (TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂)))
      have htri2 := norm_add_le
        (-TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w)) -
          TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂)))
        (TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)))
      have htri3 := norm_sub_le
        (-TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w)))
        (TauCeti.wkpValue1D 2 (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂)))
      rw [norm_neg] at htri3
      linarith
    calc ⟪Z.ofLp 0, (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ
        ≤ ‖Z.ofLp 0‖ * ‖(stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0‖ := real_inner_le_norm _ _
      _ ≤ ‖Z‖ * ((2 + 4 * R₀) * M * ‖Z‖) :=
          mul_le_mul hz0 hnorm0 (norm_nonneg _) (norm_nonneg Z)
      _ = (2 + 4 * R₀) * M * ‖Z‖ ^ 2 := by ring
  have hcomp1 : ⟪Z.ofLp 1, (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1⟫_ℝ ≤
      (1 / 2 + 11 : ℝ) * M * ‖Z‖ ^ 2 := by
    set u1_2 := TauCeti.Wkp.lowerOrder 2 u₁
    set w_x := TauCeti.wkpDeriv1D 2 w
    set u2_x := TauCeti.wkpDeriv1D 2 u₂
    set w_2 := TauCeti.Wkp.lowerOrder 2 w
    let adv1 : Lp ℝ 2 (volume : Measure ℝ) :=
      TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u1_2) (TauCeti.wkpDeriv1D 1 w_x))
    let rem1 : Lp ℝ 2 (volume : Measure ℝ) :=
      -TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2) (TauCeti.Wkp.lowerOrder 1 w_x)) -
      TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2) (TauCeti.Wkp.lowerOrder 1 u2_x)) -
      TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 w_2) (TauCeti.wkpDeriv1D 1 u2_x)) +
      TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
        (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))) +
      TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
        (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂)))
    have hsplit1 : (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1 = -adv1 + rem1 := by
      change TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂)) = _
      rw [hdU_eq]
      simp only [map_add, map_sub, map_neg]
      rw [wkpDeriv1D_wkpMulH2, wkpDeriv1D_wkpMulH2]
      simp only [map_add]
      dsimp only [adv1, rem1, u1_2, w_x, u2_x, w_2]
      module
    have hadv1 : ⟪Z.ofLp 1, -adv1⟫_ℝ ≤ (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
      have hz1_eq : Z.ofLp 1 = TauCeti.wkpValue1D 2 w_x := by
        dsimp only [Z, stateVec]
        rw [mkEnergy_ofLp]
        change TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)) =
          TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 w)
        rw [← TauCeti.wkpValue1D_lowerOrder 1, TauCeti.lowerOrder_wkpDeriv1D 1 w]
      rw [inner_neg_right, hz1_eq]
      have habs := abs_inner_advection_le u1_2 w_x
      have h1 : -⟪TauCeti.wkpValue1D 2 w_x, adv1⟫_ℝ ≤ |⟪TauCeti.wkpValue1D 2 w_x, adv1⟫_ℝ| :=
        neg_le_abs _
      have h2 : (1 / 2 : ℝ) * ‖u1_2‖ * ‖TauCeti.wkpValue1D 2 w_x‖ ^ 2 ≤
          (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
        gcongr
      linarith
    have ha1 : ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2) (TauCeti.Wkp.lowerOrder 1 w_x))‖ ≤ M * ‖Z‖ := by
      have hwx1 : TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 w_x) =
          TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 w_2) := by
        dsimp only [w_x, w_2]
        rw [TauCeti.lowerOrder_wkpDeriv1D 1 w]
      refine (norm_wkpValue1D_wkpMulH1_le _ _).trans
        (mul_le_mul ?_ (hwx1 ▸ hz1) (norm_nonneg _) hM)
      exact (lInftyNormHk_le_norm le_rfl _).trans ((TauCeti.norm_wkpDeriv1D_le 1 u1_2).trans hu1_2)
    have ha2 : ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2) (TauCeti.Wkp.lowerOrder 1 u2_x))‖ ≤ M * ‖Z‖ := by
      rw [wkpMulH1_comm]
      exact (norm_wkpValue1D_wkpMulH1_le _ _).trans
        (mul_le_mul ((lInftyNormHk_le_norm le_rfl _).trans hu2_x1) hz1 (norm_nonneg _) hM)
    have ha3 : ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 w_2) (TauCeti.wkpDeriv1D 1 u2_x))‖ ≤ M * ‖Z‖ := by
      rw [wkpMulH1_comm]
      refine (norm_wkpValue1D_wkpMulH1_le _ _).trans ?_
      rw [TauCeti.wkpValue1D_lowerOrder 1 w_2]
      exact mul_le_mul ((lInftyNormHk_le_norm le_rfl _).trans hu2_xx1) hz0 (norm_nonneg _) hM
    have hrem1 : ‖rem1‖ ≤ 11 * M * ‖Z‖ := by
      dsimp only [rem1]
      have t1 := norm_add_le
        (-TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2)
            (TauCeti.Wkp.lowerOrder 1 w_x)) -
          TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2)
            (TauCeti.Wkp.lowerOrder 1 u2_x)) -
          TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 w_2)
            (TauCeti.wkpDeriv1D 1 u2_x)) +
          TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
            (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))))
        (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
          (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂))))
      have t2 := norm_add_le
        (-TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2)
            (TauCeti.Wkp.lowerOrder 1 w_x)) -
          TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2)
            (TauCeti.Wkp.lowerOrder 1 u2_x)) -
          TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 w_2)
            (TauCeti.wkpDeriv1D 1 u2_x)))
        (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
          (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))))
      have t3 := norm_sub_le
        (-TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2)
            (TauCeti.Wkp.lowerOrder 1 w_x)) -
          TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2)
            (TauCeti.Wkp.lowerOrder 1 u2_x)))
        (TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 w_2)
            (TauCeti.wkpDeriv1D 1 u2_x)))
      have t4 := norm_sub_le
        (-TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u1_2)
            (TauCeti.Wkp.lowerOrder 1 w_x)))
        (TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 w_2)
            (TauCeti.Wkp.lowerOrder 1 u2_x)))
      rw [norm_neg] at t4
      linarith
    have hrem1_in : ⟪Z.ofLp 1, rem1⟫_ℝ ≤ 11 * M * ‖Z‖ ^ 2 :=
      calc ⟪Z.ofLp 1, rem1⟫_ℝ
          ≤ ‖Z.ofLp 1‖ * ‖rem1‖ := real_inner_le_norm _ _
        _ ≤ ‖Z‖ * (11 * M * ‖Z‖) := mul_le_mul hz1 hrem1 (norm_nonneg _) (norm_nonneg Z)
        _ = 11 * M * ‖Z‖ ^ 2 := by ring
    rw [hsplit1, inner_add_right]
    linarith
  have hcomp2 : ⟪Z.ofLp 2, (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2⟫_ℝ ≤
      (1 / 2 + 5 : ℝ) * M * ‖Z‖ ^ 2 := by
    set u1_2 := TauCeti.Wkp.lowerOrder 2 u₁
    set u1_1 := TauCeti.Wkp.lowerOrder 1 u1_2
    set w_1 := TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)
    set u1_x1 := TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁)
    set w_x1 := TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 w)
    set η_1 := TauCeti.Wkp.lowerOrder 1 η
    set ρ2_1 := TauCeti.Wkp.lowerOrder 1 ρ₂
    set ρ2_x1 := TauCeti.wkpDeriv1D 1 ρ₂
    let adv2 : Lp ℝ 2 (volume : Measure ℝ) :=
      TauCeti.wkpValue1D 1 (wkpMulH1 u1_1 (TauCeti.wkpDeriv1D 1 η))
    let rem2 : Lp ℝ 2 (volume : Measure ℝ) :=
      -TauCeti.wkpValue1D 1 (wkpMulH1 w_1 ρ2_x1) -
      (2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 u1_x1 η_1) -
      (2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 w_x1 ρ2_1)
    have hsplit2 : (stateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2 = -adv2 + rem2 := by
      change TauCeti.wkpValue1D 1 (dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂) = _
      have hu1_diff : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂) = w_1 := by
        simp only [← TauCeti.Wkp.lowerOrderL_apply 1, ← TauCeti.Wkp.lowerOrderL_apply 2, ← map_sub,
          w, w_1]
      have hux_diff : TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂) = w_x1 := by
        simp only [← TauCeti.Wkp.lowerOrderL_apply 1, ← map_sub, w, w_x1]
      have hη1_diff : TauCeti.Wkp.lowerOrder 1 ρ₁ - TauCeti.Wkp.lowerOrder 1 ρ₂ = η_1 := by
        simp only [← TauCeti.Wkp.lowerOrderL_apply 1, ← map_sub, η, η_1]
      have hηx_diff : TauCeti.wkpDeriv1D 1 ρ₁ - TauCeti.wkpDeriv1D 1 ρ₂ =
          TauCeti.wkpDeriv1D 1 η := by
        rw [← map_sub]
      have hsub : dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂ =
          -wkpMulH1 u1_1 (TauCeti.wkpDeriv1D 1 η) - wkpMulH1 w_1 ρ2_x1 -
            (2 : ℝ) • wkpMulH1 u1_x1 η_1 - (2 : ℝ) • wkpMulH1 w_x1 ρ2_1 := by
        dsimp only [dpRhsRho]
        have hm1 : wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁))
            (TauCeti.wkpDeriv1D 1 ρ₁) -
            wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
              (TauCeti.wkpDeriv1D 1 ρ₂) =
            wkpMulH1 u1_1 (TauCeti.wkpDeriv1D 1 η) + wkpMulH1 w_1 ρ2_x1 := by
          rw [← hηx_diff, ← hu1_diff, wkpMulH1_sub_right, wkpMulH1_sub_left]
          abel
        have hm2 : wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁))
            (TauCeti.Wkp.lowerOrder 1 ρ₁) -
            wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
              (TauCeti.Wkp.lowerOrder 1 ρ₂) =
            wkpMulH1 u1_x1 η_1 + wkpMulH1 w_x1 ρ2_1 := by
          rw [← hη1_diff, ← hux_diff, wkpMulH1_sub_right, wkpMulH1_sub_left]
          abel
        have hstep : (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁))
              (TauCeti.wkpDeriv1D 1 ρ₁) -
            (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁))
              (TauCeti.Wkp.lowerOrder 1 ρ₁)) -
            (-wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
              (TauCeti.wkpDeriv1D 1 ρ₂) -
            (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
              (TauCeti.Wkp.lowerOrder 1 ρ₂)) =
            -(wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁))
              (TauCeti.wkpDeriv1D 1 ρ₁) -
            wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
              (TauCeti.wkpDeriv1D 1 ρ₂)) -
            (2 : ℝ) • (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁))
              (TauCeti.Wkp.lowerOrder 1 ρ₁) -
            wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
              (TauCeti.Wkp.lowerOrder 1 ρ₂)) := by module
        rw [hstep, hm1, hm2]
        module
      rw [hsub]
      simp only [map_sub, map_neg, map_smul]
      dsimp only [adv2, rem2]
      module
    have hadv2 : ⟪Z.ofLp 2, -adv2⟫_ℝ ≤ (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
      have hz2_eq : Z.ofLp 2 = TauCeti.wkpValue1D 2 η := by
        dsimp only [Z, stateVec]
        rw [mkEnergy_ofLp]
        exact TauCeti.wkpValue1D_lowerOrder 1 η
      rw [inner_neg_right, hz2_eq]
      have habs := abs_inner_advection_le u1_2 η
      have h1 : -⟪TauCeti.wkpValue1D 2 η, adv2⟫_ℝ ≤ |⟪TauCeti.wkpValue1D 2 η, adv2⟫_ℝ| :=
        neg_le_abs _
      have h2 : (1 / 2 : ℝ) * ‖u1_2‖ * ‖TauCeti.wkpValue1D 2 η‖ ^ 2 ≤
          (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
        gcongr
      linarith
    have hb1 : ‖TauCeti.wkpValue1D 1 (wkpMulH1 w_1 ρ2_x1)‖ ≤ M * ‖Z‖ := by
      rw [wkpMulH1_comm]
      refine (norm_wkpValue1D_wkpMulH1_le _ _).trans ?_
      dsimp only [w_1]
      rw [TauCeti.wkpValue1D_lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)]
      exact mul_le_mul ((lInftyNormHk_le_norm le_rfl _).trans hρ2_x1) hz0 (norm_nonneg _) hM
    have hb2 : ‖(2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 u1_x1 η_1)‖ ≤ 2 * M * ‖Z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hmul := (norm_wkpValue1D_wkpMulH1_le u1_x1 η_1).trans
        (mul_le_mul ((lInftyNormHk_le_norm le_rfl _).trans hu1_x1) hz2 (norm_nonneg _) hM)
      linarith
    have hb3 : ‖(2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 w_x1 ρ2_1)‖ ≤ 2 * M * ‖Z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), wkpMulH1_comm]
      have hwx1_eq : TauCeti.wkpValue1D 1 w_x1 =
          TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)) := by
        dsimp only [w_x1]
        rw [TauCeti.lowerOrder_wkpDeriv1D 1 w]
      have hmul := (norm_wkpValue1D_wkpMulH1_le ρ2_1 w_x1).trans (mul_le_mul
        ((lInftyNormHk_le_norm le_rfl _).trans hρ2_1) (hwx1_eq ▸ hz1) (norm_nonneg _) hM)
      linarith
    have hrem2 : ‖rem2‖ ≤ 5 * M * ‖Z‖ := by
      dsimp only [rem2]
      have t1 := norm_sub_le
        (-TauCeti.wkpValue1D 1 (wkpMulH1 w_1 ρ2_x1) -
          (2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 u1_x1 η_1))
        ((2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 w_x1 ρ2_1))
      have t2 := norm_sub_le (-TauCeti.wkpValue1D 1 (wkpMulH1 w_1 ρ2_x1))
        ((2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 u1_x1 η_1))
      rw [norm_neg] at t2
      linarith
    have hrem2_in : ⟪Z.ofLp 2, rem2⟫_ℝ ≤ 5 * M * ‖Z‖ ^ 2 :=
      calc ⟪Z.ofLp 2, rem2⟫_ℝ
          ≤ ‖Z.ofLp 2‖ * ‖rem2‖ := real_inner_le_norm _ _
        _ ≤ ‖Z‖ * (5 * M * ‖Z‖) := mul_le_mul hz2 hrem2 (norm_nonneg _) (norm_nonneg Z)
        _ = 5 * M * ‖Z‖ ^ 2 := by ring
    rw [hsplit2, inner_add_right]
    linarith
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  linarith

/-- Unconditional uniqueness of nonlocal hyperbolic-form solutions `IsHamiltonianSolutionOn` for
the two-component Degasperis–Procesi system on compact intervals `[0, T]` (`0 ≤ T`). -/
theorem eqOn_of_isHamiltonianSolutionOn_Icc {T : ℝ} (hT : 0 ≤ T)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u₁ u₂ : ℝ → RealHk 3} {ρ₁ ρ₂ : ℝ → RealHk 2}
    (h₁ : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u₁ ρ₁)
    (h₂ : IsHamiltonianSolutionOn (Icc 0 T) u₀ ρ₀ u₂ ρ₂) :
    Set.EqOn u₁ u₂ (Icc 0 T) ∧ Set.EqOn ρ₁ ρ₂ (Icc 0 T) := by
  obtain rfl | _ := hT.eq_or_lt
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact h₁.2.2.1.trans h₂.2.2.1.symm
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      exact h₁.2.2.2.1.trans h₂.2.2.2.1.symm
  let Z : ℝ → EnergySpace := fun t ↦ stateVec (u₁ t - u₂ t) (ρ₁ t - ρ₂ t)
  let Z' : ℝ → EnergySpace := fun t ↦ stateDerivVec (u₁ t) (u₂ t) (ρ₁ t) (ρ₂ t)
  let L₀ : RealHk 3 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TauCeti.wkpValue1D 2).comp (TauCeti.Wkp.lowerOrderL 2)
  let L₁ : RealHk 3 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TauCeti.wkpValue1D 1).comp ((TauCeti.wkpDeriv1D 1).comp (TauCeti.Wkp.lowerOrderL 2))
  let L₂ : RealHk 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TauCeti.wkpValue1D 1).comp (TauCeti.Wkp.lowerOrderL 1)
  have hZ_eq : ∀ t, Z t =
      energyEquiv.symm ![L₀ (u₁ t - u₂ t), L₁ (u₁ t - u₂ t), L₂ (ρ₁ t - ρ₂ t)] := fun t ↦ by
    dsimp only [Z, stateVec, mkEnergy]
    congr 1
    simp only [L₀, L₁, L₂, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]
  have hZ_cont : ContinuousOn Z (Icc 0 T) := by
    have hpi : ContinuousOn
        (fun t ↦ ![L₀ (u₁ t - u₂ t), L₁ (u₁ t - u₂ t), L₂ (ρ₁ t - ρ₂ t)]) (Icc 0 T) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact L₀.continuous.comp_continuousOn (h₁.1.sub h₂.1)
      · exact L₁.continuous.comp_continuousOn (h₁.1.sub h₂.1)
      · exact L₂.continuous.comp_continuousOn (h₁.2.1.sub h₂.2.1)
    exact (energyEquiv.symm.continuous.comp_continuousOn hpi).congr fun t _ ↦ hZ_eq t
  have hZ0 : ‖Z 0‖ ^ 2 ≤ 0 := by
    have hz : Z 0 = 0 := by
      apply energyEquiv.injective
      funext i
      have h0u : TauCeti.Wkp.lowerOrder 2 (0 : RealHk 3) = 0 := by
        rw [← TauCeti.Wkp.lowerOrderL_apply 2, map_zero]
      have h0ρ : TauCeti.Wkp.lowerOrder 1 (0 : RealHk 2) = 0 := by
        rw [← TauCeti.Wkp.lowerOrderL_apply 1, map_zero]
      fin_cases i <;>
        simp [Z, stateVec, mkEnergy, h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.1, h₂.2.2.2.1, h0u, h0ρ]
    rw [hz, norm_zero, sq, mul_zero]
  have hZ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt Z (Z' s) (Ici s) s := fun s hs ↦ by
    have hs_cc : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    have hnhds : Icc s T ∈ 𝓝[Ici s] s := Icc_mem_nhdsGE hs.2
    have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs.1 le_rfl
    have hdu : HasDerivWithinAt
        (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u₁ τ) - TauCeti.Wkp.lowerOrder 2 (u₂ τ))
        (dpRhsU (u₁ s) (ρ₁ s) - dpRhsU (u₂ s) (ρ₂ s)) (Ici s) s :=
      (((h₁.2.2.2.2.1 s hs_cc).sub (h₂.2.2.2.2.1 s hs_cc)).mono hsub).mono_of_mem_nhdsWithin hnhds
    have hdρ : HasDerivWithinAt
        (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (ρ₁ τ) - TauCeti.Wkp.lowerOrder 1 (ρ₂ τ))
        (dpRhsRho (u₁ s) (ρ₁ s) - dpRhsRho (u₂ s) (ρ₂ s)) (Ici s) s :=
      (((h₁.2.2.2.2.2 s hs_cc).sub (h₂.2.2.2.2.2 s hs_cc)).mono hsub).mono_of_mem_nhdsWithin hnhds
    have hd0 : HasDerivWithinAt (fun τ ↦ L₀ (u₁ τ - u₂ τ))
        ((stateDerivVec (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)).ofLp 0) (Ici s) s := by
      have heq : (fun τ ↦ L₀ (u₁ τ - u₂ τ)) =
          TauCeti.wkpValue1D 2 ∘
            (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u₁ τ) - TauCeti.Wkp.lowerOrder 2 (u₂ τ)) := by
        funext τ; simp only [L₀, ContinuousLinearMap.comp_apply, Function.comp_apply,
          ← TauCeti.Wkp.lowerOrderL_apply 2, map_sub]
      rw [heq]
      exact (TauCeti.wkpValue1D 2).hasFDerivAt.comp_hasDerivWithinAt s hdu
    have hd1 : HasDerivWithinAt (fun τ ↦ L₁ (u₁ τ - u₂ τ))
        ((stateDerivVec (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)).ofLp 1) (Ici s) s := by
      have heq : (fun τ ↦ L₁ (u₁ τ - u₂ τ)) =
          ((TauCeti.wkpValue1D 1).comp (TauCeti.wkpDeriv1D 1)) ∘
            (fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u₁ τ) - TauCeti.Wkp.lowerOrder 2 (u₂ τ)) := by
        funext τ; simp only [L₁, ContinuousLinearMap.comp_apply, Function.comp_apply,
          ← TauCeti.Wkp.lowerOrderL_apply 2, map_sub]
      rw [heq]
      exact ((TauCeti.wkpValue1D 1).comp (TauCeti.wkpDeriv1D 1)).hasFDerivAt.comp_hasDerivWithinAt
        s hdu
    have hd2 : HasDerivWithinAt (fun τ ↦ L₂ (ρ₁ τ - ρ₂ τ))
        ((stateDerivVec (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)).ofLp 2) (Ici s) s := by
      have heq : (fun τ ↦ L₂ (ρ₁ τ - ρ₂ τ)) =
          TauCeti.wkpValue1D 1 ∘
            (fun τ ↦ TauCeti.Wkp.lowerOrder 1 (ρ₁ τ) - TauCeti.Wkp.lowerOrder 1 (ρ₂ τ)) := by
        funext τ; simp only [L₂, ContinuousLinearMap.comp_apply, Function.comp_apply,
          ← TauCeti.Wkp.lowerOrderL_apply 1, map_sub]
      rw [heq]
      exact (TauCeti.wkpValue1D 1).hasFDerivAt.comp_hasDerivWithinAt s hdρ
    have hpi : HasDerivWithinAt
        (fun τ ↦ ![L₀ (u₁ τ - u₂ τ), L₁ (u₁ τ - u₂ τ), L₂ (ρ₁ τ - ρ₂ τ)])
        (fun i : Fin 3 ↦ (stateDerivVec (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)).ofLp i) (Ici s) s := by
      have hf : HasFDerivWithinAt
          (fun τ ↦ ![L₀ (u₁ τ - u₂ τ), L₁ (u₁ τ - u₂ τ), L₂ (ρ₁ τ - ρ₂ τ)])
          (ContinuousLinearMap.pi fun i : Fin 3 ↦ ContinuousLinearMap.toSpanSingleton ℝ
            ((stateDerivVec (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)).ofLp i)) (Ici s) s := by
        rw [hasFDerivWithinAt_pi]
        intro i
        fin_cases i
        · exact hd0.hasFDerivWithinAt
        · exact hd1.hasFDerivWithinAt
        · exact hd2.hasFDerivWithinAt
      simpa using hf.hasDerivWithinAt
    have hcomp := energyEquiv.symm.hasFDerivAt.comp_hasDerivWithinAt s hpi
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall hZ_eq) (hZ_eq s)).congr_deriv ?_
    apply energyEquiv.injective
    funext i
    fin_cases i <;> rfl
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.1
  obtain ⟨N₁, hN₁⟩ := isCompact_Icc.exists_bound_of_continuousOn h₁.2.1
  obtain ⟨N₂, hN₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h₂.2.1
  set M : ℝ := max (max M₁ M₂) (max N₁ N₂)
  set α : ℝ := (19 + 4 * ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖) * M
  have hle : ∀ s ∈ Ico 0 T, ⟪Z s, Z' s⟫_ℝ ≤ α * ‖Z s‖ ^ 2 + 0 := fun s hs ↦ by
    have hs_cc : s ∈ Icc 0 T := Ico_subset_Icc_self hs
    rw [add_zero]
    exact inner_stateDeriv_le (u₁ s) (u₂ s) (ρ₁ s) (ρ₂ s)
      ((hM₁ s hs_cc).trans ((le_max_left M₁ M₂).trans (le_max_left _ _)))
      ((hM₂ s hs_cc).trans ((le_max_right M₁ M₂).trans (le_max_left _ _)))
      ((hN₁ s hs_cc).trans ((le_max_left N₁ N₂).trans (le_max_right _ _)))
      ((hN₂ s hs_cc).trans ((le_max_right N₁ N₂).trans (le_max_right _ _)))
  have hgron := ODE.norm_sq_le_gronwallBound_of_inner_deriv_right_le_zero
    hZ_cont hZ_deriv hZ0 hle
  have hZ_zero : ∀ t ∈ Icc 0 T, Z t = 0 := fun t ht ↦ by
    have hbound := hgron t ht
    rw [mul_zero, _root_.gronwallBound_ε0_δ0] at hbound
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbound (sq_nonneg _)))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hz0_eq : TauCeti.wkpValue1D 3 (u₁ t - u₂ t) = 0 := by
      have h0 : (Z t).ofLp 0 = 0 := by rw [hZ_zero t ht]; rfl
      simp only [Z, stateVec, mkEnergy_ofLp, Matrix.cons_val_zero,
        TauCeti.wkpValue1D_lowerOrder 2] at h0
      exact h0
    exact sub_eq_zero.mp (TauCeti.wkpValue1D_injective 3 (hz0_eq.trans (map_zero _).symm))
  · have hz2_eq : TauCeti.wkpValue1D 2 (ρ₁ t - ρ₂ t) = 0 := by
      have h2 : (Z t).ofLp 2 = 0 := by rw [hZ_zero t ht]; rfl
      simp only [Z, stateVec, mkEnergy_ofLp, TauCeti.wkpValue1D_lowerOrder 1] at h2
      exact h2
    exact sub_eq_zero.mp (TauCeti.wkpValue1D_injective 2 (hz2_eq.trans (map_zero _).symm))

/-- Unconditional uniqueness of nonlocal hyperbolic-form solutions `IsHamiltonianSolutionOn` for
the two-component Degasperis–Procesi system on half-open intervals `[0, T)`. -/
theorem eqOn_of_isHamiltonianSolutionOn_Ico
    {T : ℝ} {u₀ : RealHk 3} {ρ₀ : RealHk 2} {u₁ u₂ : ℝ → RealHk 3} {ρ₁ ρ₂ : ℝ → RealHk 2}
    (h₁ : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u₁ ρ₁)
    (h₂ : IsHamiltonianSolutionOn (Ico 0 T) u₀ ρ₀ u₂ ρ₂) :
    Set.EqOn u₁ u₂ (Ico 0 T) ∧ Set.EqOn ρ₁ ρ₂ (Ico 0 T) :=
  ⟨fun _ ht ↦ (eqOn_of_isHamiltonianSolutionOn_Icc ht.1
    (h₁.mono (Icc_subset_Ico_right ht.2)) (h₂.mono (Icc_subset_Ico_right ht.2))).1
    (right_mem_Icc.mpr ht.1),
   fun _ ht ↦ (eqOn_of_isHamiltonianSolutionOn_Icc ht.1
    (h₁.mono (Icc_subset_Ico_right ht.2)) (h₂.mono (Icc_subset_Ico_right ht.2))).2
    (right_mem_Icc.mpr ht.1)⟩

end PDE.TwoComponentDP
