/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SobolevAlgebra

/-!
# Two-Component Degasperis–Procesi System: Equivalence of Solution Formulations

Equivalence between the momentum formulation `IsSolutionOn` (`m = u - u_{xx}`) and the nonlocal
hyperbolic formulation `IsHamiltonianSolutionOn` on any time set `I ⊆ ℝ`, together with zero
non-vacuity witnesses and a non-stationary sharpness witness for nonzero initial density, proved
under standard Lean axioms.

## Main declarations

* `PDE.TwoComponentDP.isSolutionOn_iff`: equivalence between `IsSolutionOn` and
  `IsHamiltonianSolutionOn`.
* `PDE.TwoComponentDP.isHamiltonianSolutionOn_zero`, `PDE.TwoComponentDP.isSolutionOn_zero`:
  unconditional zero non-vacuity witnesses on any time set `I`.
* `PDE.TwoComponentDP.not_isHamiltonianSolutionOn_const_of_ne_zero_rho`: non-stationary
  sharpness witness for nonzero initial density.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter MeasureTheory Set

private lemma realHk2_ext_eval {u v : RealHk 2}
    (h : ∀ x : ℝ, TauCeti.wkpEval1D 2 (by omega) u x = TauCeti.wkpEval1D 2 (by omega) v x) :
    u = v :=
  TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext h)

private lemma coe_add_h0 (a b : RealHk 0) :
    (TauCeti.wkpValue1D 0 (a + b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpValue1D 0 a x + TauCeti.wkpValue1D 0 b x := by
  rw [map_add]; exact Lp.coeFn_add _ _

private lemma coe_sub_h0 (a b : RealHk 0) :
    (TauCeti.wkpValue1D 0 (a - b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpValue1D 0 a x - TauCeti.wkpValue1D 0 b x := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

private lemma coe_smul_h0 (c : ℝ) (a : RealHk 0) :
    (TauCeti.wkpValue1D 0 (c • a) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * TauCeti.wkpValue1D 0 a x := by
  rw [map_smul]; filter_upwards [Lp.coeFn_smul c (TauCeti.wkpValue1D 0 a)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma lowerOrder_helmholtzOp1D_one (u : RealHk 3) :
    TauCeti.Wkp.lowerOrder 0 (TauCeti.helmholtzOp1D 1 1 u) =
      TauCeti.helmholtzOp1D 1 0 (TauCeti.Wkp.lowerOrder 2 u) := by
  rw [TauCeti.helmholtzOp1D_apply, TauCeti.helmholtzOp1D_apply, ← TauCeti.Wkp.lowerOrderL_apply,
    map_sub, map_smul, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, one_smul,
    one_smul, TauCeti.lowerOrder_wkpDeriv1D, TauCeti.lowerOrder_wkpDeriv1D]

private lemma helmholtzOp1D_lowerOrder_helmholtzDerivResolvent1D (g : RealHk 2) :
    TauCeti.helmholtzOp1D 1 0
        (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g)) =
      TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 g) := by
  have heq : TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 g) =
      TauCeti.helmholtzResolvent1D 1 zero_lt_one 0
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 g)) := by
    rw [TauCeti.helmholtzDerivResolvent1D_apply, TauCeti.lowerOrder_wkpDeriv1D,
      TauCeti.lowerOrder_helmholtzResolvent1D, TauCeti.wkpDeriv1D_helmholtzResolvent1D]
  rw [heq, TauCeti.helmholtzOp1D_helmholtzResolvent1D]

private lemma helmholtzOp1D_dp_rhs (u : RealHk 3) (ρ : RealHk 2) :
    let m : RealHk 1 := TauCeti.helmholtzOp1D 1 1 u
    TauCeti.helmholtzOp1D 1 0
        (-wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.wkpDeriv1D 2 u) +
          TauCeti.Wkp.lowerOrder 2 (dpNonlinF u) +
          TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)) =
      -(3 : ℝ) • wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
          (TauCeti.Wkp.lowerOrder 0 m) -
        wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u))
          (TauCeti.wkpDeriv1D 0 m) -
        wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ)
          (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ)) := by
  dsimp only
  set u₂ : RealHk 2 := TauCeti.Wkp.lowerOrder 2 u
  set u₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 u₂
  set ux₂ : RealHk 2 := TauCeti.wkpDeriv1D 2 u
  set ux₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 ux₂
  set uxx₁ : RealHk 1 := TauCeti.wkpDeriv1D 1 ux₂
  set uxxx₀ : RealHk 0 := TauCeti.wkpDeriv1D 0 uxx₁
  set m : RealHk 1 := TauCeti.helmholtzOp1D 1 1 u
  have hm_eq : m = u₁ - uxx₁ := by
    dsimp only [m, u₁, u₂, uxx₁, ux₂]; rw [TauCeti.helmholtzOp1D_apply, one_smul]
  have hdu₂ : TauCeti.wkpDeriv1D 1 u₂ = ux₁ := by
    dsimp only [u₂, ux₁, ux₂]; rw [← TauCeti.lowerOrder_wkpDeriv1D]
  have hdu₁ : TauCeti.wkpDeriv1D 0 u₁ = TauCeti.Wkp.lowerOrder 0 ux₁ := by
    dsimp only [u₁]; rw [← TauCeti.lowerOrder_wkpDeriv1D, hdu₂]
  have hF : TauCeti.helmholtzOp1D 1 0 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u)) =
      -(3 : ℝ) • wkpMulH1H0 u₁ (TauCeti.Wkp.lowerOrder 0 ux₁) := by
    rw [dpNonlinF_def, ← TauCeti.Wkp.lowerOrderL_apply, map_smul, map_smul,
      TauCeti.Wkp.lowerOrderL_apply, helmholtzOp1D_lowerOrder_helmholtzDerivResolvent1D,
      lowerOrder_wkpSqH2, wkpDeriv1D_wkpSqH1, smul_smul, hdu₁]
    dsimp only [u₁, u₂]; norm_num
  have hE : TauCeti.helmholtzOp1D 1 0 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)) =
      -wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ)
        (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ)) := by
    rw [dpNonlinE_def, ← TauCeti.Wkp.lowerOrderL_apply, map_smul, map_smul,
      TauCeti.Wkp.lowerOrderL_apply, helmholtzOp1D_lowerOrder_helmholtzDerivResolvent1D,
      lowerOrder_wkpSqH2, wkpDeriv1D_wkpSqH1, smul_smul, ← TauCeti.lowerOrder_wkpDeriv1D]
    norm_num
  have hconv : TauCeti.helmholtzOp1D 1 0 (wkpMulH2 u₂ ux₂) =
      wkpMulH1H0 u₁ (TauCeti.Wkp.lowerOrder 0 ux₁) -
        (wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁) +
          wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁) +
          wkpMulH1H0 u₁ uxxx₀ + wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁)) := by
    rw [TauCeti.helmholtzOp1D_apply, one_smul, lowerOrder_wkpMulH2, wkpMulH1H0_lowerOrder,
      wkpDeriv1D_wkpMulH2, hdu₂, map_add, wkpDeriv1D_wkpMulH1, wkpDeriv1D_wkpMulH1]
    have hdux₁ : TauCeti.wkpDeriv1D 0 ux₁ = TauCeti.Wkp.lowerOrder 0 uxx₁ := by
      dsimp only [ux₁, uxx₁]; rw [← TauCeti.lowerOrder_wkpDeriv1D]
    have hcomm : wkpMulH1H0 uxx₁ (TauCeti.Wkp.lowerOrder 0 ux₁) =
        wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁) := by
      rw [wkpMulH1H0_lowerOrder, wkpMulH1H0_lowerOrder, wkpMulH1_comm]
    rw [hdux₁, hdu₁, hcomm]; abel
  rw [map_add, map_add, map_neg, hF, hE, hconv]
  refine TauCeti.wkpValue1D_injective 0 (Lp.ext ?_)
  have hval_m : (TauCeti.wkpValue1D 0 (TauCeti.Wkp.lowerOrder 0 m) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpEval1D 1 le_rfl u₁ x - TauCeti.wkpEval1D 1 le_rfl uxx₁ x := by
    rw [hm_eq, ← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply]
    filter_upwards [coe_sub_h0 (TauCeti.Wkp.lowerOrder 0 u₁) (TauCeti.Wkp.lowerOrder 0 uxx₁),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl u₁,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl uxx₁] with x hs he1 he2
    rw [hs, TauCeti.wkpValue1D_lowerOrder 0 u₁, TauCeti.wkpValue1D_lowerOrder 0 uxx₁, he1, he2]
  have hval_dm : (TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 m) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpEval1D 1 le_rfl ux₁ x - TauCeti.wkpValue1D 0 uxxx₀ x := by
    rw [hm_eq, map_sub, hdu₁]
    filter_upwards [coe_sub_h0 (TauCeti.Wkp.lowerOrder 0 ux₁) uxxx₀,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ux₁] with x hs he
    rw [hs, TauCeti.wkpValue1D_lowerOrder 0 ux₁, he]
  set A1 := wkpMulH1H0 u₁ (TauCeti.Wkp.lowerOrder 0 ux₁)
  set A2 := wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁)
  set A3 := wkpMulH1H0 u₁ uxxx₀
  set A4 := wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ)
    (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ))
  set B1 := wkpMulH1H0 ux₁ (TauCeti.Wkp.lowerOrder 0 m)
  set B2 := wkpMulH1H0 u₁ (TauCeti.wkpDeriv1D 0 m)
  have hlhs_simp : -(A1 - (A2 + A2 + A3 + A2)) + -(3 : ℝ) • A1 + -A4 =
      -(4 : ℝ) • A1 + (3 : ℝ) • A2 + A3 - A4 := by module
  have hlhs_ae : (TauCeti.wkpValue1D 0
      (-(A1 - (A2 + A2 + A3 + A2)) + -(3 : ℝ) • A1 + -A4) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ -4 * TauCeti.wkpEval1D 1 le_rfl u₁ x * TauCeti.wkpEval1D 1 le_rfl ux₁ x +
        3 * TauCeti.wkpEval1D 1 le_rfl ux₁ x * TauCeti.wkpEval1D 1 le_rfl uxx₁ x +
        TauCeti.wkpEval1D 1 le_rfl u₁ x * TauCeti.wkpValue1D 0 uxxx₀ x -
        TauCeti.wkpValue1D 0 A4 x := by
    rw [hlhs_simp]
    filter_upwards [coe_sub_h0 (-(4 : ℝ) • A1 + (3 : ℝ) • A2 + A3) A4,
      coe_add_h0 (-(4 : ℝ) • A1 + (3 : ℝ) • A2) A3, coe_add_h0 (-(4 : ℝ) • A1) ((3 : ℝ) • A2),
      coe_smul_h0 (-(4 : ℝ)) A1, coe_smul_h0 (3 : ℝ) A2,
      wkpValue1D_wkpMulH1H0_ae u₁ (TauCeti.Wkp.lowerOrder 0 ux₁),
      wkpValue1D_wkpMulH1H0_ae ux₁ (TauCeti.Wkp.lowerOrder 0 uxx₁),
      wkpValue1D_wkpMulH1H0_ae u₁ uxxx₀, TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ux₁,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl uxx₁] with x h1 h2 h3 h4 h5 ha1 ha2 ha3 hux huxx
    rw [h1, h2, h3, h4, h5, ha1, ha2, ha3, TauCeti.wkpValue1D_lowerOrder 0 ux₁,
      TauCeti.wkpValue1D_lowerOrder 0 uxx₁, hux, huxx]; ring
  have hrhs_ae : (TauCeti.wkpValue1D 0 (-(3 : ℝ) • B1 - B2 - A4) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ -4 * TauCeti.wkpEval1D 1 le_rfl u₁ x * TauCeti.wkpEval1D 1 le_rfl ux₁ x +
        3 * TauCeti.wkpEval1D 1 le_rfl ux₁ x * TauCeti.wkpEval1D 1 le_rfl uxx₁ x +
        TauCeti.wkpEval1D 1 le_rfl u₁ x * TauCeti.wkpValue1D 0 uxxx₀ x -
        TauCeti.wkpValue1D 0 A4 x := by
    filter_upwards [coe_sub_h0 (-(3 : ℝ) • B1 - B2) A4, coe_sub_h0 (-(3 : ℝ) • B1) B2,
      coe_smul_h0 (-(3 : ℝ)) B1, wkpValue1D_wkpMulH1H0_ae ux₁ (TauCeti.Wkp.lowerOrder 0 m),
      wkpValue1D_wkpMulH1H0_ae u₁ (TauCeti.wkpDeriv1D 0 m), hval_m, hval_dm]
      with x h1 h2 h3 hb1 hb2 hm hdm
    rw [h1, h2, h3, hb1, hb2, hm, hdm]; ring
  exact hlhs_ae.trans hrhs_ae.symm

/-- Exact equivalence between the momentum formulation `IsSolutionOn` and the nonlocal
hyperbolic formulation `IsHamiltonianSolutionOn` on any time set `I ⊆ ℝ`. -/
theorem isSolutionOn_iff (I : Set ℝ) (u₀ : RealHk 3) (ρ₀ : RealHk 2)
    (u : ℝ → RealHk 3) (ρ : ℝ → RealHk 2) :
    IsSolutionOn I u₀ ρ₀ u ρ ↔ IsHamiltonianSolutionOn I u₀ ρ₀ u ρ := by
  constructor
  · rintro ⟨hu_c, hρ_c, hu0, hρ0, hm_d, hρ_d⟩
    refine ⟨hu_c, hρ_c, hu0, hρ0, fun t ht ↦ ?_, hρ_d⟩
    have hcomp := (TauCeti.helmholtzResolvent1D 1 zero_lt_one 0).hasFDerivAt.comp_hasDerivWithinAt
      t (hm_d t ht)
    have heq : (fun τ ↦ TauCeti.helmholtzResolvent1D 1 zero_lt_one 0
        (TauCeti.Wkp.lowerOrder 0 (TauCeti.helmholtzOp1D 1 1 (u τ)))) =
        fun τ ↦ TauCeti.Wkp.lowerOrder 2 (u τ) := by
      ext τ; rw [lowerOrder_helmholtzOp1D_one, TauCeti.helmholtzResolvent1D_helmholtzOp1D]
    rwa [Function.comp_def, heq, ← helmholtzOp1D_dp_rhs (u t) (ρ t),
      TauCeti.helmholtzResolvent1D_helmholtzOp1D] at hcomp
  · rintro ⟨hu_c, hρ_c, hu0, hρ0, hu_d, hρ_d⟩
    refine ⟨hu_c, hρ_c, hu0, hρ0, fun t ht ↦ ?_, hρ_d⟩
    have hcomp := (TauCeti.helmholtzOp1D 1 0).hasFDerivAt.comp_hasDerivWithinAt t (hu_d t ht)
    have heq : (fun τ ↦ TauCeti.helmholtzOp1D 1 0 (TauCeti.Wkp.lowerOrder 2 (u τ))) =
        fun τ ↦ TauCeti.Wkp.lowerOrder 0 (TauCeti.helmholtzOp1D 1 1 (u τ)) :=
      funext fun τ ↦ (lowerOrder_helmholtzOp1D_one (u τ)).symm
    rwa [Function.comp_def, heq, helmholtzOp1D_dp_rhs (u t) (ρ t)] at hcomp

/-- Non-vacuity witness: `(u, ρ) = (0, 0)` solves the nonlocal hyperbolic system on any `I ⊆ ℝ`. -/
theorem isHamiltonianSolutionOn_zero (I : Set ℝ) :
    IsHamiltonianSolutionOn I 0 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨continuousOn_const, continuousOn_const, rfl, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · convert hasDerivWithinAt_const t I (0 : RealHk 2) using 1
    · funext _; simp [← TauCeti.Wkp.lowerOrderL_apply]
    · simp [← TauCeti.Wkp.lowerOrderL_apply, dpNonlinF_zero, dpNonlinE_zero]
  · convert hasDerivWithinAt_const t I (0 : RealHk 1) using 1
    · funext _; simp [← TauCeti.Wkp.lowerOrderL_apply]
    · simp [← TauCeti.Wkp.lowerOrderL_apply]

/-- Non-vacuity witness: `(u, ρ) = (0, 0)` solves the momentum-form system on any `I ⊆ ℝ`. -/
theorem isSolutionOn_zero (I : Set ℝ) : IsSolutionOn I 0 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  (isSolutionOn_iff I 0 0 _ _).2 (isHamiltonianSolutionOn_zero I)

/-- Non-stationary sharpness witness: any nonzero density `ρ₀ ≠ 0` drives nontrivial velocity
evolution, so `(0, ρ₀)` cannot be a constant-in-time solution on `[0, 1]`. -/
theorem not_isHamiltonianSolutionOn_const_of_ne_zero_rho {ρ₀ : RealHk 2} (hρ : ρ₀ ≠ 0) :
    ¬ IsHamiltonianSolutionOn (Icc 0 1) 0 ρ₀ (fun _ ↦ 0) (fun _ ↦ ρ₀) := by
  intro hsol
  have hd := hsol.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  have h0 : TauCeti.Wkp.lowerOrder 2 (0 : RealHk 3) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]
  have hlo : TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₀) = 0 := by
    have huniq := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv (Icc 0 1) hd
      (hasDerivWithinAt_const 0 (Icc 0 1) (TauCeti.Wkp.lowerOrder 2 (0 : RealHk 3)))
    rwa [h0, wkpMulH2_zero_left, neg_zero, dpNonlinF_zero, h0, zero_add, zero_add] at huniq
  have hE : dpNonlinE ρ₀ = 0 := TauCeti.wkpEval1D_injective 3 (by omega) <|
    ZeroAtInftyContinuousMap.ext fun x ↦ by
      rw [← TauCeti.wkpEval1D_lowerOrder 2 (by omega), hlo, map_zero, map_zero]
  rw [dpNonlinE_def] at hE
  have hres : TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 ρ₀) = 0 := by
    simpa [smul_smul] using congrArg (fun z : RealHk 3 ↦ -(2 : ℝ) • z) hE
  rw [TauCeti.helmholtzDerivResolvent1D_succ_eq 1 zero_lt_one 1 (wkpSqH2 ρ₀)] at hres
  have hderiv_sq : TauCeti.wkpDeriv1D 1 (wkpSqH2 ρ₀) = 0 := by
    have h2 := congrArg (TauCeti.helmholtzOp1D 1 1) hres
    rwa [TauCeti.helmholtzOp1D_helmholtzResolvent1D, map_zero] at h2
  have hd_sq : ∀ x : ℝ, HasDerivAt (fun y ↦ TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 ρ₀) y) 0 x :=
    fun x ↦ by simpa [hderiv_sq, map_zero, _root_.zero_apply] using
      TauCeti.hasDerivAt_wkpEval1D 1 le_rfl (wkpSqH2 ρ₀) x
  have hconst := is_const_of_deriv_eq_zero
    (fun x ↦ (hd_sq x).differentiableAt) (fun x ↦ (hd_sq x).deriv)
  apply hρ; refine realHk2_ext_eval fun x ↦ ?_
  rw [map_zero, _root_.zero_apply, ← sq_eq_zero_iff, ← wkpEval1D_wkpSqH2]
  exact tendsto_const_nhds_iff.mp (((ZeroAtInftyContinuousMapClass.zero_at_infty
    (TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 ρ₀))).mono_left atTop_le_cocompact).congr
    fun y ↦ (hconst x y).symm)

end PDE.TwoComponentDP
