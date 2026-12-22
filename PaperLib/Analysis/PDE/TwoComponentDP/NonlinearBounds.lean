/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SobolevAlgebra

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Component Degasperis–Procesi System: Tame Nonlinear Bounds and Auxiliary ODE Estimates

Bilinearity, Banach-algebra, and local Lipschitz estimates for `wkpMulH2` and `wkpSqH2`; elementary
one-dimensional Sobolev integration-by-parts and Gagliardo–Nirenberg `L⁴` estimates; tame `H³(ℝ)`
bounds for `dpNonlinF` and `dpNonlinE`; local Lipschitz and low-regularity continuity properties of
the nonlocal two-component Degasperis–Procesi vector fields `dpRhsU` and `dpRhsRho`; and two
elementary ODE tools (the 2-Lipschitz radial ball projection `radialCutoff` and the two-sided
integrating-factor Grönwall inequality `tame_gronwall_of_abs_deriv_le`), all proved under standard
Lean axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.wkpMulH2_add_left`, `PaperLib.PDE.TwoComponentDP.wkpMulH2_add_right`,
  `PaperLib.PDE.TwoComponentDP.wkpMulH2_smul_left`,
  `PaperLib.PDE.TwoComponentDP.wkpMulH2_smul_right`,
  `PaperLib.PDE.TwoComponentDP.wkpMulH2_sub_left`, `PaperLib.PDE.TwoComponentDP.wkpMulH2_sub_right`,
  `PaperLib.PDE.TwoComponentDP.wkpSqH2_sub`, `PaperLib.PDE.TwoComponentDP.norm_wkpMulH2_le`,
  `PaperLib.PDE.TwoComponentDP.norm_wkpSqH2_sub_le`: `H²(ℝ)` algebra and local Lipschitz bounds.
* `PaperLib.PDE.TwoComponentDP.integral_wkpValue1D_sq_mul_deriv_eq_zero`,
  `PaperLib.PDE.TwoComponentDP.norm_wkpValue1D_wkpSqH1_deriv_le`,
  `PaperLib.PDE.TwoComponentDP.norm_wkpSqH2_le_tame_w1Infty`,
  `PaperLib.PDE.TwoComponentDP.norm_wkpSqH2_le_tame_lInfty`,
  `PaperLib.PDE.TwoComponentDP.norm_dpNonlinF_le_tame`,
  `PaperLib.PDE.TwoComponentDP.norm_dpNonlinE_le_tame`: 1D IBP, Gagliardo–Nirenberg `L⁴`, and tame
  bounds.
* `PaperLib.PDE.TwoComponentDP.dpRhsU`, `PaperLib.PDE.TwoComponentDP.dpRhsRho`,
  `PaperLib.PDE.TwoComponentDP.norm_dpRhsU_sub_le`,
  `PaperLib.PDE.TwoComponentDP.norm_dpRhsRho_sub_le`, `PaperLib.PDE.TwoComponentDP.norm_dpRhsU_le`,
  `PaperLib.PDE.TwoComponentDP.norm_dpRhsRho_le`, `PaperLib.PDE.TwoComponentDP.dpRhsULow`,
  `PaperLib.PDE.TwoComponentDP.lowerOrder_dpRhsU_eq_dpRhsULow`,
  `PaperLib.PDE.TwoComponentDP.continuous_dpRhsULow`, `PaperLib.PDE.TwoComponentDP.dpRhsRhoLow`,
  `PaperLib.PDE.TwoComponentDP.lowerOrder_dpRhsRho_eq_dpRhsRhoLow`,
  `PaperLib.PDE.TwoComponentDP.continuous_dpRhsRhoLow`: nonlocal vector fields and low-regularity
  continuity.
* `PaperLib.PDE.TwoComponentDP.radialCutoff`, `PaperLib.PDE.TwoComponentDP.radialCutoff_eq_self`,
  `PaperLib.PDE.TwoComponentDP.norm_radialCutoff_le`,
  `PaperLib.PDE.TwoComponentDP.norm_radialCutoff_sub_le`,
  `PaperLib.PDE.TwoComponentDP.tame_gronwall_of_abs_deriv_le`: radial cutoff and two-sided tame
  Grönwall.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PDE.TwoComponentDP

namespace PaperLib.PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real Topology

private lemma realHk2_ext_eval {u v : RealHk 2}
    (h : ∀ x : ℝ, TauCeti.wkpEval1D 2 (by omega) u x = TauCeti.wkpEval1D 2 (by omega) v x) :
    u = v :=
  TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext h)

private lemma norm_wkpValue1D_zero (u : RealHk 0) : ‖TauCeti.wkpValue1D 0 u‖ = ‖u‖ := by
  rw [← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]

private lemma norm_wkpValue1D_wkpMulH1_le (u v : RealHk 1) :
    ‖TauCeti.wkpValue1D 1 (wkpMulH1 u v)‖ ≤ lInftyNormHk le_rfl u * ‖TauCeti.wkpValue1D 1 v‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 0 (wkpMulH1 u v), ← wkpMulH1H0_lowerOrder,
    norm_wkpValue1D_zero, ← TauCeti.wkpValue1D_lowerOrder 0 v, norm_wkpValue1D_zero]
  exact norm_wkpMulH1H0_le u (TauCeti.Wkp.lowerOrder 0 v)

private lemma norm_wkpValue1D_wkpMulH2_le (u v : RealHk 2) :
    ‖TauCeti.wkpValue1D 2 (wkpMulH2 u v)‖ ≤
      lInftyNormHk (Nat.le_succ 1) u * ‖TauCeti.wkpValue1D 2 v‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 1 (wkpMulH2 u v), lowerOrder_wkpMulH2,
    ← TauCeti.wkpValue1D_lowerOrder 1 v, ← lInftyNormHk_lowerOrder le_rfl u]
  exact norm_wkpValue1D_wkpMulH1_le _ _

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

private lemma coe_add_h0 (a b : RealHk 0) :
    (TauCeti.wkpValue1D 0 (a + b) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ TauCeti.wkpValue1D 0 a x + TauCeti.wkpValue1D 0 b x := by
  rw [map_add]; exact Lp.coeFn_add _ _

private lemma coe_smul_h0 (c : ℝ) (a : RealHk 0) :
    (TauCeti.wkpValue1D 0 (c • a) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * TauCeti.wkpValue1D 0 a x := by
  rw [map_smul]; filter_upwards [Lp.coeFn_smul c (TauCeti.wkpValue1D 0 a)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma opNorm_helmholtzDerivResolvent1D_two_le :
    ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2‖ ≤ 5 := by
  have h := TauCeti.opNorm_helmholtzDerivResolvent1D_le (α := 1) zero_lt_one 2
  have hsqrt : Real.sqrt ((2 + 3 : ℝ) * 2 ^ 2) ≤ 5 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num
  simpa using h.trans (by simpa using hsqrt)

private lemma lowerOrder_zero (k : ℕ) : TauCeti.Wkp.lowerOrder k (0 : RealHk (k + 1)) = 0 := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]

private lemma lowerOrder_neg (k : ℕ) (u : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (-u) = -TauCeti.Wkp.lowerOrder k u := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_neg, TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_add (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u + v) = TauCeti.Wkp.lowerOrder k u + TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_add, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_sub (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u - v) = TauCeti.Wkp.lowerOrder k u - TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_smul (k : ℕ) (c : ℝ) (u : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (c • u) = c • TauCeti.Wkp.lowerOrder k u := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_smul, TauCeti.Wkp.lowerOrderL_apply]

/-! ### 1. `H²(ℝ)` Algebra, Norm Bound, and Local Lipschitz Estimates -/

/-- Left additivity of `wkpMulH2`. -/
theorem wkpMulH2_add_left (u₁ u₂ v : RealHk 2) :
    wkpMulH2 (u₁ + u₂) v = wkpMulH2 u₁ v + wkpMulH2 u₂ v :=
  realHk2_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH2, map_add, map_add, _root_.add_apply, _root_.add_apply,
      wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH2]; ring

/-- Right additivity of `wkpMulH2`. -/
theorem wkpMulH2_add_right (u v₁ v₂ : RealHk 2) :
    wkpMulH2 u (v₁ + v₂) = wkpMulH2 u v₁ + wkpMulH2 u v₂ :=
  realHk2_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH2, map_add, map_add, _root_.add_apply, _root_.add_apply,
      wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH2]; ring

/-- Left scalar linearity of `wkpMulH2`. -/
theorem wkpMulH2_smul_left (c : ℝ) (u v : RealHk 2) : wkpMulH2 (c • u) v = c • wkpMulH2 u v :=
  realHk2_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH2, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
      wkpEval1D_wkpMulH2, smul_eq_mul, smul_eq_mul]; ring

/-- Right scalar linearity of `wkpMulH2`. -/
theorem wkpMulH2_smul_right (c : ℝ) (u v : RealHk 2) : wkpMulH2 u (c • v) = c • wkpMulH2 u v :=
  realHk2_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH2, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
      wkpEval1D_wkpMulH2, smul_eq_mul, smul_eq_mul]; ring

/-- Left subtractivity of `wkpMulH2`. -/
theorem wkpMulH2_sub_left (u₁ u₂ v : RealHk 2) :
    wkpMulH2 (u₁ - u₂) v = wkpMulH2 u₁ v - wkpMulH2 u₂ v := by
  rw [sub_eq_add_neg, wkpMulH2_add_left, ← neg_one_smul ℝ u₂, wkpMulH2_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Right subtractivity of `wkpMulH2`. -/
theorem wkpMulH2_sub_right (u v₁ v₂ : RealHk 2) :
    wkpMulH2 u (v₁ - v₂) = wkpMulH2 u v₁ - wkpMulH2 u v₂ := by
  rw [sub_eq_add_neg, wkpMulH2_add_right, ← neg_one_smul ℝ v₂, wkpMulH2_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Difference of squares identity `u² - v² = (u + v) · (u - v)` in `H²(ℝ)`. -/
theorem wkpSqH2_sub (u v : RealHk 2) : wkpSqH2 u - wkpSqH2 v = wkpMulH2 (u + v) (u - v) :=
  realHk2_ext_eval fun x ↦ by
    rw [map_sub, _root_.sub_apply, wkpEval1D_wkpSqH2, wkpEval1D_wkpSqH2, wkpEval1D_wkpMulH2,
      map_add, map_sub, _root_.add_apply, _root_.sub_apply]; ring

/-- Explicit Banach-algebra norm bound `‖u · v‖_{H²} ≤ 5 ‖u‖_{H²} ‖v‖_{H²}`. -/
theorem norm_wkpMulH2_le (u v : RealHk 2) : ‖wkpMulH2 u v‖ ≤ 5 * ‖u‖ * ‖v‖ := by
  have h0 : ‖TauCeti.wkpValue1D 2 (wkpMulH2 u v)‖ ≤ ‖u‖ * ‖v‖ := by
    refine (norm_wkpValue1D_wkpMulH2_le u v).trans ?_
    exact mul_le_mul (lInftyNormHk_le_norm (Nat.le_succ 1) u)
      (by simpa [TauCeti.wkpIterDeriv1D_zero] using TauCeti.norm_wkpIterDeriv1D_le 0 2 (by omega) v)
      (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpMulH2 u v)‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpMulH2,
      map_add]
    have ha : ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.wkpDeriv1D 1 u) (TauCeti.Wkp.lowerOrder 1 v))‖ ≤ ‖u‖ * ‖v‖ := by
      refine (norm_wkpValue1D_wkpMulH1_le _ _).trans ?_
      have hlu : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 u) ≤ ‖u‖ :=
        (lInftyNormHk_le_norm le_rfl _).trans (TauCeti.norm_wkpDeriv1D_le 1 u)
      have hlv : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 v)‖ ≤ ‖v‖ := by
        rw [TauCeti.wkpValue1D_lowerOrder]
        simpa [TauCeti.wkpIterDeriv1D_zero] using TauCeti.norm_wkpIterDeriv1D_le 0 2 (by omega) v
      exact mul_le_mul hlu hlv (norm_nonneg _) (norm_nonneg _)
    have hb : ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 1 v))‖ ≤ ‖u‖ * ‖v‖ := by
      refine (norm_wkpValue1D_wkpMulH1_le _ _).trans ?_
      have hlu : lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 u) ≤ ‖u‖ := by
        rw [lInftyNormHk_lowerOrder]; exact lInftyNormHk_le_norm (Nat.le_succ 1) u
      have hlv : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 v)‖ ≤ ‖v‖ := by
        have hv0 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 v)‖ ≤ ‖TauCeti.wkpDeriv1D 1 v‖ := by
          simpa [TauCeti.wkpIterDeriv1D_zero] using
            TauCeti.norm_wkpIterDeriv1D_le 0 1 (by omega) (TauCeti.wkpDeriv1D 1 v)
        exact hv0.trans (TauCeti.norm_wkpDeriv1D_le 1 v)
      exact mul_le_mul hlu hlv (norm_nonneg _) (norm_nonneg _)
    linarith [norm_add_le
      (TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.wkpDeriv1D 1 u) (TauCeti.Wkp.lowerOrder 1 v)))
      (TauCeti.wkpValue1D 1 (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 1 v)))]
  have h2 : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpMulH2 u v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpMulH2, map_add, wkpDeriv1D_wkpMulH1,
      wkpDeriv1D_wkpMulH1, norm_wkpValue1D_zero]
    have hmul0 : ∀ (a : RealHk 1) (b : RealHk 0), ‖wkpMulH1H0 a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦
      (norm_wkpMulH1H0_le a b).trans
        (mul_le_mul_of_nonneg_right (TauCeti.norm_wkpEval1D_le_norm a) (norm_nonneg b))
    have ht1 : ‖wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u)
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 v))‖ ≤ ‖u‖ * ‖v‖ :=
      (hmul0 _ _).trans (mul_le_mul (TauCeti.norm_wkpDeriv1D_le 1 u)
        ((TauCeti.norm_wkpDeriv1D_le 0 _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 v))
        (norm_nonneg _) (norm_nonneg _))
    have ht2 : ‖wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 v)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u))‖ ≤ ‖u‖ * ‖v‖ :=
      (hmul0 _ _).trans ((mul_le_mul (TauCeti.Wkp.norm_lowerOrder_le 1 v)
        ((TauCeti.norm_wkpDeriv1D_le 0 _).trans (TauCeti.norm_wkpDeriv1D_le 1 u))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have ht3 : ‖wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 v))‖ ≤ ‖u‖ * ‖v‖ :=
      (hmul0 _ _).trans (mul_le_mul (TauCeti.Wkp.norm_lowerOrder_le 1 u)
        ((TauCeti.norm_wkpDeriv1D_le 0 _).trans (TauCeti.norm_wkpDeriv1D_le 1 v))
        (norm_nonneg _) (norm_nonneg _))
    have ht4 : ‖wkpMulH1H0 (TauCeti.wkpDeriv1D 1 v)
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u))‖ ≤ ‖u‖ * ‖v‖ :=
      (hmul0 _ _).trans ((mul_le_mul (TauCeti.norm_wkpDeriv1D_le 1 v)
        ((TauCeti.norm_wkpDeriv1D_le 0 _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 u))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hadd1 := norm_add_le
      (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 v)) +
        wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u)))
      (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 v)) +
        wkpMulH1H0 (TauCeti.wkpDeriv1D 1 v) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u)))
    have hadd2 := norm_add_le
      (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 v)))
      (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u)))
    have hadd3 := norm_add_le
      (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 v)))
      (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 v) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u)))
    linarith
  have hsq := TauCeti.norm_sq_wkp2_eq (wkpMulH2 u v)
  nlinarith [norm_nonneg (wkpMulH2 u v), norm_nonneg u, norm_nonneg v,
    norm_nonneg (TauCeti.wkpValue1D 2 (wkpMulH2 u v)),
    norm_nonneg (TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpMulH2 u v)),
    norm_nonneg (TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpMulH2 u v))]

/-- Local Lipschitz bound `‖u² - v²‖_{H²} ≤ 5 (‖u‖_{H²} + ‖v‖_{H²}) ‖u - v‖_{H²}`. -/
theorem norm_wkpSqH2_sub_le (u v : RealHk 2) :
    ‖wkpSqH2 u - wkpSqH2 v‖ ≤ 5 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [wkpSqH2_sub]
  exact (norm_wkpMulH2_le (u + v) (u - v)).trans (by
    nlinarith [norm_add_le u v, norm_nonneg (u - v)])

/-! ### 2. 1D Integration by Parts, Gagliardo–Nirenberg `L⁴`, and Tame Nonlinear Bounds -/

/-- Exact cubic flux cancellation `∫ f² f' = 0` on `H¹(ℝ)`. -/
theorem integral_wkpValue1D_sq_mul_deriv_eq_zero (f : RealHk 1) :
    ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl f x = 0 := by
  have hibp := TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg (wkpSqH1 f) f
  have hL : ∫ x : ℝ, TauCeti.wkpValue1D 1 (wkpSqH1 f) x *
      TauCeti.wkpIterDeriv1D 1 1 le_rfl f x =
      ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl f x := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f] with x hsq hf
    rw [hsq, wkpEval1D_wkpSqH1, hf]
  have hR : ∫ x : ℝ, TauCeti.wkpIterDeriv1D 1 1 le_rfl (wkpSqH1 f) x *
      TauCeti.wkpValue1D 1 f x =
      2 * ∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpIterDeriv1D 1 1 le_rfl f x := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH1]
    filter_upwards [coe_smul_h0 2 (wkpMulH1H0 f (TauCeti.wkpDeriv1D 0 f)),
      wkpValue1D_wkpMulH1H0_ae f (TauCeti.wkpDeriv1D 0 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f] with x hsm hm hf
    rw [hsm, hm, ← hf, ← TauCeti.wkpIterDeriv1D_zero 0 le_rfl,
      ← TauCeti.wkpIterDeriv1D_succ_apply 0 0 le_rfl]; ring
  linarith

/-- One-dimensional Gagliardo–Nirenberg `L⁴` estimate
`‖(∂_x ρ)²‖_{L²} ≤ 3 ‖ρ‖_{L^∞} ‖∂_x² ρ‖_{L²}` for `ρ ∈ H²(ℝ)`. -/
theorem norm_wkpValue1D_wkpSqH1_deriv_le (ρ : RealHk 2) :
    ‖TauCeti.wkpValue1D 1 (wkpSqH1 (TauCeti.wkpDeriv1D 1 ρ))‖ ≤
      3 * lInftyNormHk (Nat.le_succ 1) ρ * ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ‖ := by
  set g : RealHk 1 := TauCeti.wkpDeriv1D 1 ρ
  set g2 : RealHk 1 := wkpSqH1 g
  set g3 : RealHk 1 := wkpMulH1 g g2
  have hibp := TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg (TauCeti.Wkp.lowerOrder 1 ρ) g3
  have hRHS : ∫ x : ℝ, TauCeti.wkpIterDeriv1D 1 1 le_rfl (TauCeti.Wkp.lowerOrder 1 ρ) x *
      TauCeti.wkpValue1D 1 g3 x = ‖TauCeti.wkpValue1D 1 g2‖ ^ 2 := by
    rw [← integral_sq_l2 (TauCeti.wkpValue1D 1 g2)]
    refine integral_congr_ae ?_
    rw [TauCeti.wkpIterDeriv1D_lowerOrder, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero]
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl g,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl g2,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl g3] with x hg hg2 hg3
    rw [hg, hg2, hg3]; dsimp only [g3, g2]
    rw [wkpEval1D_wkpMulH1, wkpEval1D_wkpSqH1]; ring
  set a : RealHk 0 := wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 g2)
  have hLHS : ∫ x : ℝ, TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 ρ) x *
      TauCeti.wkpIterDeriv1D 1 1 le_rfl g3 x =
      3 * ⟪TauCeti.wkpValue1D 0 a, TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ⟫_ℝ := by
    rw [l2_inner_eq_integral, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    have hdg3 : TauCeti.wkpIterDeriv1D 1 1 le_rfl g3 =
        TauCeti.wkpValue1D 0 (wkpMulH1H0 g ((2 : ℝ) • wkpMulH1H0 g (TauCeti.wkpDeriv1D 0 g)) +
          wkpMulH1H0 g2 (TauCeti.wkpDeriv1D 0 g)) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
      dsimp only [g3, g2]
      rw [wkpDeriv1D_wkpMulH1, wkpDeriv1D_wkpSqH1]
    have hdd : TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ =
      TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 g) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
        TauCeti.wkpIterDeriv1D_zero]
    rw [hdg3, hdd]
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (TauCeti.Wkp.lowerOrder 1 ρ),
      coe_add_h0 (wkpMulH1H0 g ((2 : ℝ) • wkpMulH1H0 g (TauCeti.wkpDeriv1D 0 g)))
        (wkpMulH1H0 g2 (TauCeti.wkpDeriv1D 0 g)),
      wkpValue1D_wkpMulH1H0_ae g ((2 : ℝ) • wkpMulH1H0 g (TauCeti.wkpDeriv1D 0 g)),
      coe_smul_h0 2 (wkpMulH1H0 g (TauCeti.wkpDeriv1D 0 g)),
      wkpValue1D_wkpMulH1H0_ae g (TauCeti.wkpDeriv1D 0 g),
      wkpValue1D_wkpMulH1H0_ae g2 (TauCeti.wkpDeriv1D 0 g),
      wkpValue1D_wkpMulH1H0_ae (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 g2),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl g2] with x hρ hadd hm1 hsm hm2 hm3 ha hg2
    rw [hρ, hadd, hm1, hsm, hm2, hm3, ha, TauCeti.wkpValue1D_lowerOrder, hg2]
    dsimp only [g2]; rw [wkpEval1D_wkpSqH1]; ring
  have hnorm_a : ‖TauCeti.wkpValue1D 0 a‖ ≤
      lInftyNormHk (Nat.le_succ 1) ρ * ‖TauCeti.wkpValue1D 1 g2‖ := by
    rw [norm_wkpValue1D_zero]
    have h := norm_wkpMulH1H0_le (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 g2)
    rw [← lInftyNormHk_def, lInftyNormHk_lowerOrder,
      ← norm_wkpValue1D_zero (TauCeti.Wkp.lowerOrder 0 g2), TauCeti.wkpValue1D_lowerOrder] at h
    exact h
  have hcs : |⟪TauCeti.wkpValue1D 0 a, TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ⟫_ℝ| ≤
      lInftyNormHk (Nat.le_succ 1) ρ * ‖TauCeti.wkpValue1D 1 g2‖ *
        ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right hnorm_a (norm_nonneg _)
  have hsq_le : ‖TauCeti.wkpValue1D 1 g2‖ ^ 2 ≤
      3 * lInftyNormHk (Nat.le_succ 1) ρ * ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ‖ *
        ‖TauCeti.wkpValue1D 1 g2‖ := by
    have hneg := neg_le_abs ⟪TauCeti.wkpValue1D 0 a, TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ⟫_ℝ
    nlinarith [hibp, hLHS, hRHS, hcs]
  by_cases h0 : ‖TauCeti.wkpValue1D 1 g2‖ = 0
  · rw [h0]; exact mul_nonneg (mul_nonneg zero_le_three (lInftyNormHk_nonneg _ _)) (norm_nonneg _)
  · have hpos : 0 < ‖TauCeti.wkpValue1D 1 g2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Tame `H²(ℝ)` quadratic estimate `‖u²‖_{H²} ≤ 3 ‖u‖_{W^{1,∞}} ‖u‖_{H³}` for `u ∈ H³(ℝ)`. -/
theorem norm_wkpSqH2_le_tame_w1Infty (u : RealHk 3) :
    ‖wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)‖ ≤ 3 * w1InftyNormH3 u * ‖u‖ := by
  set u₂ : RealHk 2 := TauCeti.Wkp.lowerOrder 2 u
  set p : ℝ := lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u
  set q : ℝ := lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u)
  have hp : 0 ≤ p := lInftyNormHk_nonneg _ _
  have hq : 0 ≤ q := lInftyNormHk_nonneg _ _
  have hM : w1InftyNormH3 u = p + q := w1InftyNormH3_def u
  set a0 : ℝ := ‖TauCeti.wkpValue1D 2 u₂‖
  set a1 : ℝ := ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) u₂‖
  set a2 : ℝ := ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl u₂‖
  have hv0 : ‖TauCeti.wkpValue1D 2 (wkpSqH2 u₂)‖ ≤ p * a0 := by
    rw [← wkpMulH2_self]
    have h := norm_wkpValue1D_wkpMulH2_le u₂ u₂
    rwa [lInftyNormHk_lowerOrder] at h
  have hv1 : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpSqH2 u₂)‖ ≤ 2 * p * a1 := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH2,
      map_smul, norm_smul, Real.norm_of_nonneg zero_le_two]
    have h := norm_wkpValue1D_wkpMulH1_le (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 1 u₂)
    rw [lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder] at h
    have ha1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 u₂)‖ = a1 := by
      dsimp only [a1]; rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [ha1] at h; nlinarith
  have hv2 : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpSqH2 u₂)‖ ≤ 2 * p * a2 + 2 * q * a1 := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH2, map_smul, wkpDeriv1D_wkpMulH1,
      norm_wkpValue1D_zero, norm_smul, Real.norm_of_nonneg zero_le_two]
    have ht1 : ‖wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u₂)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u₂))‖ ≤ p * a2 := by
      have h := norm_wkpMulH1H0_le (TauCeti.Wkp.lowerOrder 1 u₂)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u₂))
      rw [← lInftyNormHk_def, lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder] at h
      have ha2 : ‖TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u₂)‖ = a2 := by
        rw [← norm_wkpValue1D_zero]
        dsimp only [a2]
        rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
          TauCeti.wkpIterDeriv1D_zero]
      rwa [ha2] at h
    have ht2 : ‖wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u₂)
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u₂))‖ ≤ q * a1 := by
      have h := norm_wkpMulH1H0_le (TauCeti.wkpDeriv1D 1 u₂)
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u₂))
      rw [← lInftyNormHk_def] at h
      have hq_eq : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 u₂) = q := by
        dsimp only [u₂, q]
        rw [← TauCeti.lowerOrder_wkpDeriv1D 1 u, lInftyNormHk_lowerOrder]
      have ha1 : ‖TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u₂)‖ = a1 := by
        rw [← norm_wkpValue1D_zero]
        dsimp only [a1]
        rw [← TauCeti.wkpIterDeriv1D_zero 0 le_rfl, ← TauCeti.wkpIterDeriv1D_succ_apply 0 0 le_rfl,
          TauCeti.wkpIterDeriv1D_lowerOrder]
      rwa [hq_eq, ha1] at h
    linarith [norm_add_le
      (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 u₂)))
      (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u₂) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 u₂)))]
  have hsq_u2 : ‖u₂‖ ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := TauCeti.norm_sq_wkp2_eq u₂
  have hsq_w : ‖wkpSqH2 u₂‖ ^ 2 ≤ (3 * (p + q) * ‖u₂‖) ^ 2 := by
    rw [TauCeti.norm_sq_wkp2_eq (wkpSqH2 u₂)]
    have h0' : ‖TauCeti.wkpValue1D 2 (wkpSqH2 u₂)‖ ^ 2 ≤ (p * a0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv0 2
    have h1' : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpSqH2 u₂)‖ ^ 2 ≤ (2 * p * a1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv1 2
    have h2' : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpSqH2 u₂)‖ ^ 2 ≤
        (2 * p * a2 + 2 * q * a1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv2 2
    have hquad : (p * a0) ^ 2 + (2 * p * a1) ^ 2 + (2 * p * a2 + 2 * q * a1) ^ 2 ≤
        9 * (p + q) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) := by
      have hdiff : 9 * (p + q) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) -
          ((p * a0) ^ 2 + (2 * p * a1) ^ 2 + (2 * p * a2 + 2 * q * a1) ^ 2) =
          (8 * p ^ 2 + 18 * p * q + 9 * q ^ 2) * a0 ^ 2 +
            (5 * p ^ 2 + 5 * q ^ 2) * a1 ^ 2 + (5 * p ^ 2 + 9 * q ^ 2) * a2 ^ 2 +
            14 * p * q * (a1 ^ 2 + a2 ^ 2) + 4 * p * q * (a1 - a2) ^ 2 := by ring
      have hnn : 0 ≤ (8 * p ^ 2 + 18 * p * q + 9 * q ^ 2) * a0 ^ 2 +
          (5 * p ^ 2 + 5 * q ^ 2) * a1 ^ 2 + (5 * p ^ 2 + 9 * q ^ 2) * a2 ^ 2 +
          14 * p * q * (a1 ^ 2 + a2 ^ 2) + 4 * p * q * (a1 - a2) ^ 2 := by positivity
      linarith
    have hmul_sq : (3 * (p + q) * ‖u₂‖) ^ 2 = 9 * (p + q) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) := by
      rw [← hsq_u2]; ring
    linarith
  have hle_u2 : ‖wkpSqH2 u₂‖ ≤ 3 * (p + q) * ‖u₂‖ := by
    have hnn : 0 ≤ 3 * (p + q) * ‖u₂‖ := by positivity
    nlinarith [norm_nonneg (wkpSqH2 u₂), hnn, hsq_w]
  rw [hM]
  exact hle_u2.trans
    (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le 2 u) (by positivity))

/-- Tame `H²(ℝ)` quadratic estimate `‖ρ²‖_{H²} ≤ 11 ‖ρ‖_{L^∞} ‖ρ‖_{H²}` for `ρ ∈ H²(ℝ)`. -/
theorem norm_wkpSqH2_le_tame_lInfty (ρ : RealHk 2) :
    ‖wkpSqH2 ρ‖ ≤ 11 * lInftyNormHk (Nat.le_succ 1) ρ * ‖ρ‖ := by
  set M : ℝ := lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := lInftyNormHk_nonneg _ _
  set a0 : ℝ := ‖TauCeti.wkpValue1D 2 ρ‖
  set a1 : ℝ := ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ‖
  set a2 : ℝ := ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ‖
  have hv0 : ‖TauCeti.wkpValue1D 2 (wkpSqH2 ρ)‖ ≤ M * a0 := by
    rw [← wkpMulH2_self]; exact norm_wkpValue1D_wkpMulH2_le ρ ρ
  have hv1 : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpSqH2 ρ)‖ ≤ 2 * M * a1 := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH2,
      map_smul, norm_smul, Real.norm_of_nonneg zero_le_two]
    have h := norm_wkpValue1D_wkpMulH1_le (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 1 ρ)
    rw [lInftyNormHk_lowerOrder] at h
    have ha1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 ρ)‖ = a1 := by
      dsimp only [a1]; rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [ha1] at h; nlinarith
  have hv2 : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpSqH2 ρ)‖ ≤ 8 * M * a2 := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH2, map_smul, wkpDeriv1D_wkpMulH1,
      norm_wkpValue1D_zero, norm_smul, Real.norm_of_nonneg zero_le_two]
    have ht1 : ‖wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))‖ ≤ M * a2 := by
      have h := norm_wkpMulH1H0_le (TauCeti.Wkp.lowerOrder 1 ρ)
        (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))
      rw [← lInftyNormHk_def, lInftyNormHk_lowerOrder] at h
      have ha2 : ‖TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)‖ = a2 := by
        rw [← norm_wkpValue1D_zero]
        dsimp only [a2]
        rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
          TauCeti.wkpIterDeriv1D_zero]
      rwa [ha2] at h
    have ht2 : ‖wkpMulH1H0 (TauCeti.wkpDeriv1D 1 ρ)
        (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ))‖ ≤ 3 * M * a2 := by
      have heq : wkpMulH1H0 (TauCeti.wkpDeriv1D 1 ρ)
          (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ)) =
          TauCeti.Wkp.lowerOrder 0 (wkpSqH1 (TauCeti.wkpDeriv1D 1 ρ)) := by
        rw [← TauCeti.lowerOrder_wkpDeriv1D 0 ρ, wkpMulH1H0_lowerOrder, wkpMulH1_self]
      rw [heq, ← norm_wkpValue1D_zero, TauCeti.wkpValue1D_lowerOrder]
      exact norm_wkpValue1D_wkpSqH1_deriv_le ρ
    linarith [norm_add_le
      (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)))
      (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 ρ) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ)))]
  have hsq_ρ : ‖ρ‖ ^ 2 = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 := TauCeti.norm_sq_wkp2_eq ρ
  have hsq_w : ‖wkpSqH2 ρ‖ ^ 2 ≤ (11 * M * ‖ρ‖) ^ 2 := by
    rw [TauCeti.norm_sq_wkp2_eq (wkpSqH2 ρ)]
    have h0' : ‖TauCeti.wkpValue1D 2 (wkpSqH2 ρ)‖ ^ 2 ≤ (M * a0) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv0 2
    have h1' : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) (wkpSqH2 ρ)‖ ^ 2 ≤ (2 * M * a1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv1 2
    have h2' : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpSqH2 ρ)‖ ^ 2 ≤ (8 * M * a2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv2 2
    have hmul_sq : (11 * M * ‖ρ‖) ^ 2 = 121 * M ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) := by
      rw [← hsq_ρ]; ring
    nlinarith [sq_nonneg (M * a0), sq_nonneg (M * a1), sq_nonneg (M * a2)]
  have hnn : 0 ≤ 11 * M * ‖ρ‖ := by positivity
  nlinarith [norm_nonneg (wkpSqH2 ρ), hnn, hsq_w]

/-- Tame `H³(ℝ)` estimate `‖F(u)‖_{H³} ≤ 60 ‖u‖_{W^{1,∞}} ‖u‖_{H³}` for `u ∈ H³(ℝ)`. -/
theorem norm_dpNonlinF_le_tame (u : RealHk 3) :
    ‖dpNonlinF u‖ ≤ 60 * w1InftyNormH3 u * ‖u‖ := by
  rw [dpNonlinF_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have h1 := (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).le_opNorm
    (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
  have h2 := opNorm_helmholtzDerivResolvent1D_two_le
  have h3 := norm_wkpSqH2_le_tame_w1Infty u
  have hnn : 0 ≤ w1InftyNormH3 u * ‖u‖ := mul_nonneg (w1InftyNormH3_nonneg u) (norm_nonneg u)
  nlinarith [norm_nonneg (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))]

/-- Tame `H³(ℝ)` estimate `‖E(ρ)‖_{H³} ≤ 30 ‖ρ‖_{L^∞} ‖ρ‖_{H²}` for `ρ ∈ H²(ℝ)`. -/
theorem norm_dpNonlinE_le_tame (ρ : RealHk 2) :
    ‖dpNonlinE ρ‖ ≤ 30 * lInftyNormHk (Nat.le_succ 1) ρ * ‖ρ‖ := by
  rw [dpNonlinE_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have h1 := (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).le_opNorm (wkpSqH2 ρ)
  have h2 := opNorm_helmholtzDerivResolvent1D_two_le
  have h3 := norm_wkpSqH2_le_tame_lInfty ρ
  have hnn : 0 ≤ lInftyNormHk (Nat.le_succ 1) ρ * ‖ρ‖ :=
    mul_nonneg (lInftyNormHk_nonneg _ _) (norm_nonneg ρ)
  nlinarith [norm_nonneg (wkpSqH2 ρ)]

/-! ### 3. Nonlocal Right-Hand Sides `dpRhsU` and `dpRhsRho` -/

/-- Nonlocal hyperbolic-form velocity right-hand side
`dpRhsU u ρ = -u u_x + F(u) + E(ρ) ∈ H²(ℝ)`. -/
def dpRhsU (u : RealHk 3) (ρ : RealHk 2) : RealHk 2 :=
  -wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.wkpDeriv1D 2 u) +
    TauCeti.Wkp.lowerOrder 2 (dpNonlinF u) + TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)

/-- Defining formula for `dpRhsU`. -/
theorem dpRhsU_def (u : RealHk 3) (ρ : RealHk 2) :
    dpRhsU u ρ = -wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.wkpDeriv1D 2 u) +
      TauCeti.Wkp.lowerOrder 2 (dpNonlinF u) + TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ) := by
  rfl

/-- Vanishing of `dpRhsU` at `(0, 0)`. -/
@[simp]
theorem dpRhsU_zero : dpRhsU 0 0 = 0 := by
  rw [dpRhsU_def, lowerOrder_zero, map_zero, wkpMulH2_zero_left, neg_zero, dpNonlinF_zero,
    dpNonlinE_zero, lowerOrder_zero, zero_add, add_zero]

/-- Density transport right-hand side `dpRhsRho u ρ = -u ρ_x - 2 u_x ρ ∈ H¹(ℝ)`. -/
def dpRhsRho (u : RealHk 3) (ρ : RealHk 2) : RealHk 1 :=
  -wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u)) (TauCeti.wkpDeriv1D 1 ρ) -
    (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
      (TauCeti.Wkp.lowerOrder 1 ρ)

/-- Defining formula for `dpRhsRho`. -/
theorem dpRhsRho_def (u : RealHk 3) (ρ : RealHk 2) :
    dpRhsRho u ρ =
      -wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u)) (TauCeti.wkpDeriv1D 1 ρ) -
        (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u))
          (TauCeti.Wkp.lowerOrder 1 ρ) := by
  rfl

/-- Vanishing of `dpRhsRho` at `(0, 0)`. -/
@[simp]
theorem dpRhsRho_zero : dpRhsRho 0 0 = 0 := by
  rw [dpRhsRho_def, map_zero, wkpMulH1_zero_right, neg_zero, lowerOrder_zero, wkpMulH1_zero_right,
    smul_zero, sub_zero]

/-- Local Lipschitz estimate for `dpRhsU : H³(ℝ) × H²(ℝ) → H²(ℝ)`. -/
theorem norm_dpRhsU_sub_le (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    ‖dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂‖ ≤
      100 * (‖u₁‖ + ‖u₂‖ + ‖ρ₁‖ + ‖ρ₂‖) * (‖u₁ - u₂‖ + ‖ρ₁ - ρ₂‖) := by
  have hsplit : dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂ =
      -(wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₁) +
          wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 (u₁ - u₂))) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂) := by
    rw [dpRhsU_def, dpRhsU_def, lowerOrder_sub, lowerOrder_sub, lowerOrder_sub, map_sub,
      wkpMulH2_sub_left, wkpMulH2_sub_right]
    abel
  have ht1 : ‖wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₁)‖ ≤
      5 * ‖u₁ - u₂‖ * ‖u₁‖ :=
    (norm_wkpMulH2_le _ _).trans (by
      have h1 := TauCeti.Wkp.norm_lowerOrder_le 2 (u₁ - u₂)
      have h2 := TauCeti.norm_wkpDeriv1D_le 2 u₁
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg u₁,
        norm_nonneg (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)), norm_nonneg (TauCeti.wkpDeriv1D 2 u₁)])
  have ht2 : ‖wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 (u₁ - u₂))‖ ≤
      5 * ‖u₂‖ * ‖u₁ - u₂‖ :=
    (norm_wkpMulH2_le _ _).trans (by
      have h1 := TauCeti.Wkp.norm_lowerOrder_le 2 u₂
      have h2 := TauCeti.norm_wkpDeriv1D_le 2 (u₁ - u₂)
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg u₂,
        norm_nonneg (TauCeti.Wkp.lowerOrder 2 u₂), norm_nonneg (TauCeti.wkpDeriv1D 2 (u₁ - u₂))])
  have htF : ‖TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)‖ ≤
      (75 / 2 : ℝ) * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
    refine (TauCeti.Wkp.norm_lowerOrder_le 2 _).trans ?_
    rw [dpNonlinF_def, dpNonlinF_def, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    have h1 := (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).le_opNorm
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))
    have h2 := opNorm_helmholtzDerivResolvent1D_two_le
    have h3 := norm_wkpSqH2_sub_le (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.Wkp.lowerOrder 2 u₂)
    rw [← lowerOrder_sub] at h3
    have ha := TauCeti.Wkp.norm_lowerOrder_le 2 u₁
    have hb := TauCeti.Wkp.norm_lowerOrder_le 2 u₂
    have hc := TauCeti.Wkp.norm_lowerOrder_le 2 (u₁ - u₂)
    have hsq_le : ‖wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) -
        wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂)‖ ≤ 5 * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ :=
      h3.trans (by nlinarith [norm_nonneg u₁, norm_nonneg u₂, norm_nonneg (u₁ - u₂),
        norm_nonneg (TauCeti.Wkp.lowerOrder 2 u₁), norm_nonneg (TauCeti.Wkp.lowerOrder 2 u₂),
        norm_nonneg (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂))])
    nlinarith [norm_nonneg (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) -
      wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))]
  have htE : ‖TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂)‖ ≤
      (25 / 2 : ℝ) * (‖ρ₁‖ + ‖ρ₂‖) * ‖ρ₁ - ρ₂‖ := by
    refine (TauCeti.Wkp.norm_lowerOrder_le 2 _).trans ?_
    rw [dpNonlinE_def, dpNonlinE_def, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    have h1 := (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).le_opNorm
      (wkpSqH2 ρ₁ - wkpSqH2 ρ₂)
    have h2 := opNorm_helmholtzDerivResolvent1D_two_le
    have h3 := norm_wkpSqH2_sub_le ρ₁ ρ₂
    nlinarith [norm_nonneg (wkpSqH2 ρ₁ - wkpSqH2 ρ₂)]
  rw [hsplit]
  have htri1 := norm_add_le
    (-(wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₁) +
        wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 (u₁ - u₂))) +
      TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))
    (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂))
  have htri2 := norm_add_le
    (-(wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₁) +
        wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 (u₁ - u₂))))
    (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))
  rw [norm_neg] at htri2
  have htri3 := norm_add_le
    (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₁))
    (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₂) (TauCeti.wkpDeriv1D 2 (u₁ - u₂)))
  nlinarith [norm_nonneg u₁, norm_nonneg u₂, norm_nonneg ρ₁, norm_nonneg ρ₂,
    norm_nonneg (u₁ - u₂), norm_nonneg (ρ₁ - ρ₂)]

/-- Local Lipschitz estimate for `dpRhsRho : H³(ℝ) × H²(ℝ) → H¹(ℝ)`. -/
theorem norm_dpRhsRho_sub_le (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    ‖dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂‖ ≤
      100 * (‖u₁‖ + ‖u₂‖ + ‖ρ₁‖ + ‖ρ₂‖) * (‖u₁ - u₂‖ + ‖ρ₁ - ρ₂‖) := by
  have hsplit : dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂ =
      -(wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)))
          (TauCeti.wkpDeriv1D 1 ρ₁) +
        wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
          (TauCeti.wkpDeriv1D 1 (ρ₁ - ρ₂))) -
      (2 : ℝ) • (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u₁ - u₂)))
          (TauCeti.Wkp.lowerOrder 1 ρ₁) +
        wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
          (TauCeti.Wkp.lowerOrder 1 (ρ₁ - ρ₂))) := by
    rw [dpRhsRho_def, dpRhsRho_def, lowerOrder_sub, lowerOrder_sub, map_sub, map_sub,
      lowerOrder_sub, lowerOrder_sub, wkpMulH1_sub_left, wkpMulH1_sub_right,
      wkpMulH1_sub_left, wkpMulH1_sub_right]
    module
  have ha1 : ‖wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)))
      (TauCeti.wkpDeriv1D 1 ρ₁)‖ ≤ 18 * ‖u₁ - u₂‖ * ‖ρ₁‖ :=
    (norm_wkpMulH1_le _ _).trans (by
      have h1 :=
        (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans (TauCeti.Wkp.norm_lowerOrder_le 2 (u₁ - u₂))
      have h2 := TauCeti.norm_wkpDeriv1D_le 1 ρ₁
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg ρ₁,
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂))),
        norm_nonneg (TauCeti.wkpDeriv1D 1 ρ₁)])
  have ha2 : ‖wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
      (TauCeti.wkpDeriv1D 1 (ρ₁ - ρ₂))‖ ≤ 18 * ‖u₂‖ * ‖ρ₁ - ρ₂‖ :=
    (norm_wkpMulH1_le _ _).trans (by
      have h1 := (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans (TauCeti.Wkp.norm_lowerOrder_le 2 u₂)
      have h2 := TauCeti.norm_wkpDeriv1D_le 1 (ρ₁ - ρ₂)
      nlinarith [norm_nonneg u₂, norm_nonneg (ρ₁ - ρ₂),
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂)),
        norm_nonneg (TauCeti.wkpDeriv1D 1 (ρ₁ - ρ₂))])
  have hb1 : ‖wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u₁ - u₂)))
      (TauCeti.Wkp.lowerOrder 1 ρ₁)‖ ≤ 18 * ‖u₁ - u₂‖ * ‖ρ₁‖ :=
    (norm_wkpMulH1_le _ _).trans (by
      have h1 :=
        (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans (TauCeti.norm_wkpDeriv1D_le 2 (u₁ - u₂))
      have h2 := TauCeti.Wkp.norm_lowerOrder_le 1 ρ₁
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg ρ₁,
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u₁ - u₂))),
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 ρ₁)])
  have hb2 : ‖wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
      (TauCeti.Wkp.lowerOrder 1 (ρ₁ - ρ₂))‖ ≤ 18 * ‖u₂‖ * ‖ρ₁ - ρ₂‖ :=
    (norm_wkpMulH1_le _ _).trans (by
      have h1 := (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans (TauCeti.norm_wkpDeriv1D_le 2 u₂)
      have h2 := TauCeti.Wkp.norm_lowerOrder_le 1 (ρ₁ - ρ₂)
      nlinarith [norm_nonneg u₂, norm_nonneg (ρ₁ - ρ₂),
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂)),
        norm_nonneg (TauCeti.Wkp.lowerOrder 1 (ρ₁ - ρ₂))])
  rw [hsplit]
  have htri1 := norm_sub_le
    (-(wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)))
        (TauCeti.wkpDeriv1D 1 ρ₁) +
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
        (TauCeti.wkpDeriv1D 1 (ρ₁ - ρ₂))))
    ((2 : ℝ) • (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u₁ - u₂)))
        (TauCeti.Wkp.lowerOrder 1 ρ₁) +
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
        (TauCeti.Wkp.lowerOrder 1 (ρ₁ - ρ₂))))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two] at htri1
  have htri2 := norm_add_le
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)))
      (TauCeti.wkpDeriv1D 1 ρ₁))
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂))
      (TauCeti.wkpDeriv1D 1 (ρ₁ - ρ₂)))
  have htri3 := norm_add_le
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 (u₁ - u₂)))
      (TauCeti.Wkp.lowerOrder 1 ρ₁))
    (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂))
      (TauCeti.Wkp.lowerOrder 1 (ρ₁ - ρ₂)))
  nlinarith [norm_nonneg u₁, norm_nonneg u₂, norm_nonneg ρ₁, norm_nonneg ρ₂,
    norm_nonneg (u₁ - u₂), norm_nonneg (ρ₁ - ρ₂)]

/-- Quadratic growth bound for `dpRhsU`. -/
theorem norm_dpRhsU_le (u : RealHk 3) (ρ : RealHk 2) :
    ‖dpRhsU u ρ‖ ≤ 100 * (‖u‖ + ‖ρ‖) ^ 2 := by
  have h := norm_dpRhsU_sub_le u 0 ρ 0
  rw [dpRhsU_zero, sub_zero, sub_zero, sub_zero, norm_zero, norm_zero] at h
  exact h.trans_eq (by ring)

/-- Quadratic growth bound for `dpRhsRho`. -/
theorem norm_dpRhsRho_le (u : RealHk 3) (ρ : RealHk 2) :
    ‖dpRhsRho u ρ‖ ≤ 100 * (‖u‖ + ‖ρ‖) ^ 2 := by
  have h := norm_dpRhsRho_sub_le u 0 ρ 0
  rw [dpRhsRho_zero, sub_zero, sub_zero, sub_zero, norm_zero, norm_zero] at h
  exact h.trans_eq (by ring)

/-- Low-regularity factorization of `dpRhsU` from `H²(ℝ) × H¹(ℝ)` into `H¹(ℝ)`. -/
def dpRhsULow (u₂ : RealHk 2) (ρ₁ : RealHk 1) : RealHk 1 :=
  -wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 1 u₂) -
    (3 / 2 : ℝ) • TauCeti.Wkp.lowerOrder 1
      (TauCeti.Wkp.lowerOrder 2 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 u₂))) -
    (1 / 2 : ℝ) • TauCeti.Wkp.lowerOrder 1
      (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpSqH1 ρ₁))

/-- Defining formula for `dpRhsULow`. -/
theorem dpRhsULow_def (u₂ : RealHk 2) (ρ₁ : RealHk 1) :
    dpRhsULow u₂ ρ₁ =
      -wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 1 u₂) -
        (3 / 2 : ℝ) • TauCeti.Wkp.lowerOrder 1
          (TauCeti.Wkp.lowerOrder 2
            (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 u₂))) -
        (1 / 2 : ℝ) • TauCeti.Wkp.lowerOrder 1
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpSqH1 ρ₁)) := by
  rfl

/-- Compatibility of `dpRhsU` with its low-regularity factorization `dpRhsULow` on `H¹(ℝ)`. -/
theorem lowerOrder_dpRhsU_eq_dpRhsULow (u : RealHk 3) (ρ : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (dpRhsU u ρ) =
      dpRhsULow (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.Wkp.lowerOrder 1 ρ) := by
  rw [dpRhsU_def, dpRhsULow_def, dpNonlinF_def, dpNonlinE_def,
    lowerOrder_add, lowerOrder_add, lowerOrder_neg, lowerOrder_smul, lowerOrder_smul,
    lowerOrder_smul, lowerOrder_smul, lowerOrder_wkpMulH2, TauCeti.lowerOrder_wkpDeriv1D,
    TauCeti.lowerOrder_helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpSqH2 ρ),
    lowerOrder_wkpSqH2, neg_smul, neg_smul]
  abel

/-- Continuity of `dpRhsULow : H²(ℝ) × H¹(ℝ) → H¹(ℝ)`. -/
theorem continuous_dpRhsULow : Continuous fun p : RealHk 2 × RealHk 1 ↦ dpRhsULow p.1 p.2 := by
  have h1 : Continuous fun p : RealHk 2 × RealHk 1 ↦
      -wkpMulH1 (TauCeti.Wkp.lowerOrderL 1 p.1) (TauCeti.wkpDeriv1D 1 p.1) :=
    (continuous_wkpMulH1.comp
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp continuous_fst).prodMk
        ((TauCeti.wkpDeriv1D 1).continuous.comp continuous_fst))).neg
  have h2 : Continuous fun p : RealHk 2 × RealHk 1 ↦
      (3 / 2 : ℝ) • TauCeti.Wkp.lowerOrderL 1
        (TauCeti.Wkp.lowerOrderL 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 p.1))) :=
    ((TauCeti.Wkp.lowerOrderL 1).continuous.comp
      ((TauCeti.Wkp.lowerOrderL 2).continuous.comp
        ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).continuous.comp
          (continuous_wkpSqH2.comp continuous_fst)))).const_smul (3 / 2 : ℝ)
  have h3 : Continuous fun p : RealHk 2 × RealHk 1 ↦
      (1 / 2 : ℝ) • TauCeti.Wkp.lowerOrderL 1
        (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1 (wkpSqH1 p.2)) :=
    ((TauCeti.Wkp.lowerOrderL 1).continuous.comp
      ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1).continuous.comp
        (continuous_wkpSqH1.comp continuous_snd))).const_smul (1 / 2 : ℝ)
  exact ((h1.sub h2).sub h3).congr fun p ↦ by
    dsimp only [Pi.sub_apply]
    rw [dpRhsULow_def, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]

/-- Low-regularity factorization of `dpRhsRho` from `H²(ℝ) × H¹(ℝ)` into `L²(ℝ)` (`RealHk 0`). -/
def dpRhsRhoLow (u₂ : RealHk 2) (ρ₁ : RealHk 1) : RealHk 0 :=
  -wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 0 ρ₁) -
    (2 : ℝ) • wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u₂) (TauCeti.Wkp.lowerOrder 0 ρ₁)

/-- Defining formula for `dpRhsRhoLow`. -/
theorem dpRhsRhoLow_def (u₂ : RealHk 2) (ρ₁ : RealHk 1) :
    dpRhsRhoLow u₂ ρ₁ =
      -wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 u₂) (TauCeti.wkpDeriv1D 0 ρ₁) -
        (2 : ℝ) • wkpMulH1H0 (TauCeti.wkpDeriv1D 1 u₂) (TauCeti.Wkp.lowerOrder 0 ρ₁) := by
  rfl

/-- Compatibility of `dpRhsRho` with its low-regularity factorization `dpRhsRhoLow` on `H⁰(ℝ)`. -/
theorem lowerOrder_dpRhsRho_eq_dpRhsRhoLow (u : RealHk 3) (ρ : RealHk 2) :
    TauCeti.Wkp.lowerOrder 0 (dpRhsRho u ρ) =
      dpRhsRhoLow (TauCeti.Wkp.lowerOrder 2 u) (TauCeti.Wkp.lowerOrder 1 ρ) := by
  rw [dpRhsRho_def, dpRhsRhoLow_def, lowerOrder_sub, lowerOrder_neg, lowerOrder_smul,
    ← wkpMulH1H0_lowerOrder, ← wkpMulH1H0_lowerOrder, TauCeti.lowerOrder_wkpDeriv1D,
    TauCeti.lowerOrder_wkpDeriv1D]

/-- Continuity of `dpRhsRhoLow : H²(ℝ) × H¹(ℝ) → H⁰(ℝ)`. -/
theorem continuous_dpRhsRhoLow : Continuous fun p : RealHk 2 × RealHk 1 ↦ dpRhsRhoLow p.1 p.2 := by
  have h1 : Continuous fun p : RealHk 2 × RealHk 1 ↦
      -wkpMulH1H0 (TauCeti.Wkp.lowerOrderL 1 p.1) (TauCeti.wkpDeriv1D 0 p.2) :=
    (continuous_wkpMulH1H0.comp
      (((TauCeti.Wkp.lowerOrderL 1).continuous.comp continuous_fst).prodMk
        ((TauCeti.wkpDeriv1D 0).continuous.comp continuous_snd))).neg
  have h2 : Continuous fun p : RealHk 2 × RealHk 1 ↦
      (2 : ℝ) • wkpMulH1H0 (TauCeti.wkpDeriv1D 1 p.1) (TauCeti.Wkp.lowerOrderL 0 p.2) :=
    (continuous_wkpMulH1H0.comp
      (((TauCeti.wkpDeriv1D 1).continuous.comp continuous_fst).prodMk
        ((TauCeti.Wkp.lowerOrderL 0).continuous.comp continuous_snd))).const_smul (2 : ℝ)
  exact (h1.sub h2).congr fun p ↦ by
    dsimp only [Pi.sub_apply]
    rw [dpRhsRhoLow_def, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]

/-! ### 4. Radial Cutoff and Two-Sided Tame Grönwall Inequality -/

/-- Radial projection onto the closed ball of radius `B` in a real normed space. -/
def radialCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ) (x : E) : E :=
  if ‖x‖ ≤ B then x else (B / ‖x‖) • x

/-- Defining formula for `radialCutoff`. -/
theorem radialCutoff_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : ℝ) (x : E) :
    radialCutoff B x = if ‖x‖ ≤ B then x else (B / ‖x‖) • x := by
  simp only [radialCutoff]

/-- `radialCutoff B` fixes every vector of norm at most `B`. -/
theorem radialCutoff_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} {x : E} (hx : ‖x‖ ≤ B) : radialCutoff B x = x := by
  rw [radialCutoff_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Uniform norm bound `‖radialCutoff B x‖ ≤ B` for `0 ≤ B`. -/
theorem norm_radialCutoff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (hB : 0 ≤ B) (x : E) : ‖radialCutoff B x‖ ≤ B := by
  rw [radialCutoff_def]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hB (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hB hpos.le), div_mul_cancel₀ B hpos.ne']

/-- Global `2`-Lipschitz estimate for `radialCutoff B` on any real normed space (`0 ≤ B`). -/
theorem norm_radialCutoff_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (hB : 0 ≤ B) (x y : E) :
    ‖radialCutoff B x - radialCutoff B y‖ ≤ 2 * ‖x - y‖ := by
  have hmixed : ∀ a b : E, ‖a‖ ≤ B → ¬‖b‖ ≤ B → ‖a - (B / ‖b‖) • b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    have hbp : 0 < ‖b‖ := lt_of_le_of_lt hB (lt_of_not_ge hb)
    have hde : a - (B / ‖b‖) • b = (a - b) + (1 - B / ‖b‖) • b := by
      rw [sub_smul, one_smul]; abel
    have hcoeff : 0 ≤ 1 - B / ‖b‖ := by
      rw [sub_nonneg, div_le_one hbp]; exact le_of_lt (lt_of_not_ge hb)
    rw [hde]
    calc ‖(a - b) + (1 - B / ‖b‖) • b‖
        ≤ ‖a - b‖ + ‖(1 - B / ‖b‖) • b‖ := norm_add_le _ _
      _ = ‖a - b‖ + (‖b‖ - B) := by
          rw [norm_smul, Real.norm_of_nonneg hcoeff, sub_mul, one_mul, div_mul_cancel₀ B hbp.ne']
      _ ≤ ‖a - b‖ + (‖b‖ - ‖a‖) := by linarith
      _ ≤ ‖a - b‖ + ‖b - a‖ := by linarith [norm_sub_norm_le b a]
      _ = 2 * ‖a - b‖ := by rw [norm_sub_rev]; ring
  rw [radialCutoff_def, radialCutoff_def]
  by_cases hx : ‖x‖ ≤ B <;> by_cases hy : ‖y‖ ≤ B <;> simp only [hx, hy, ↓reduceIte]
  · linarith [norm_nonneg (x - y)]
  · exact hmixed x y hx hy
  · rw [norm_sub_rev]
    simpa [norm_sub_rev] using hmixed y x hy hx
  · have hxp : 0 < ‖x‖ := lt_of_le_of_lt hB (lt_of_not_ge hx)
    have hyp : 0 < ‖y‖ := lt_of_le_of_lt hB (lt_of_not_ge hy)
    have hBx : B / ‖x‖ ≤ 1 := (div_le_one hxp).mpr (le_of_lt (lt_of_not_ge hx))
    have hde : (B / ‖x‖) • x - (B / ‖y‖) • y =
        (B / ‖x‖) • (x - y) + (B / ‖x‖ - B / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    rw [hde]
    have h1 : ‖(B / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hB hxp.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) hBx
    have h2 : ‖(B / ‖x‖ - B / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hfrac : (B / ‖x‖ - B / ‖y‖) = (B / ‖x‖) * ((‖y‖ - ‖x‖) / ‖y‖) := by
        field_simp [hxp.ne', hyp.ne']
      rw [hfrac, abs_mul, abs_of_nonneg (div_nonneg hB hxp.le), abs_div,
        abs_of_pos hyp, mul_assoc, div_mul_cancel₀ _ hyp.ne']
      exact (mul_le_of_le_one_left (abs_nonneg _) hBx).trans
        (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x)
    linarith [norm_add_le ((B / ‖x‖) • (x - y)) ((B / ‖x‖ - B / ‖y‖) • y)]

/-- Two-sided integrating-factor Grönwall inequality on `[a, b]` around any basepoint
`t₀ ∈ [a, b]`: if `0 ≤ g` and `|E'(t)| ≤ C g(t) E(t)` on `[a, b]`, then
`E(t) ≤ E(t₀) exp(C |∫_{t₀}^{t} g(s) ds|)` for all `t ∈ [a, b]`. -/
theorem tame_gronwall_of_abs_deriv_le {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {E E' g : ℝ → ℝ} {C : ℝ}
    (hE_cont : ContinuousOn E (Set.Icc a b))
    (hE_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt E (E' t) (Set.Icc a b) t)
    (hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) (hg_cont : ContinuousOn g (Set.Icc a b))
    (hle : ∀ t ∈ Set.Icc a b, |E' t| ≤ C * g t * E t) :
    ∀ t ∈ Set.Icc a b, E t ≤ E t₀ * Real.exp (C * |∫ s in t₀..t, g s|) := by
  let G : ℝ → ℝ := fun s ↦ ∫ r in t₀..s, g r
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
    have ht₀_u : t₀ ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ht₀
    have hcont_u := intervalIntegral.continuousOn_primitive_interval' hg_int ht₀_u
    rwa [Set.uIcc_of_le hab] at hcont_u
  have hG_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt G (g s) s := by
    intro s hs
    have hint : IntervalIntegrable g volume t₀ s :=
      (hg_cont.mono (Set.uIcc_subset_Icc ht₀ ⟨hs.1.le, hs.2.le⟩)).intervalIntegrable
    have hnhds : Set.Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    exact intervalIntegral.integral_hasDerivAt_right hint
      ((hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hg_cont.continuousAt hnhds)
  intro t ht
  rcases le_total t₀ t with hle_t | hge_t
  · let F : ℝ → ℝ := fun s ↦ E s * Real.exp (-C * G s)
    have hsub : Set.Icc t₀ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht₀.1
    have hF_cont : ContinuousOn F (Set.Icc t₀ b) :=
      (hE_cont.mono hsub).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hG_cont.mono hsub)))
    have hF_deriv : ∀ s ∈ interior (Set.Icc t₀ b),
        HasDerivWithinAt F ((E' s - C * g s * E s) * Real.exp (-C * G s))
          (interior (Set.Icc t₀ b)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_ab : s ∈ Set.Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
      have hG_at : HasDerivAt G (g s) s := hG_deriv s ⟨lt_of_le_of_lt ht₀.1 hs.1, hs.2⟩
      have hE_s : HasDerivWithinAt E (E' s) (interior (Set.Icc t₀ b)) s :=
        (hE_deriv s hs_ab).mono (by rw [interior_Icc]; exact fun x hx ↦ hsub ⟨hx.1.le, hx.2.le⟩)
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-C * G r))
          (Real.exp (-C * G s) * (-C * g s)) (interior (Set.Icc t₀ b)) s :=
        ((hG_at.const_mul (-C)).exp).hasDerivWithinAt
      exact (hE_s.mul hexp).congr_deriv (by ring)
    have hanti : AntitoneOn F (Set.Icc t₀ b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ b) hF_cont hF_deriv
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_ab : s ∈ Set.Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
          have h1 : E' s ≤ C * g s * E s := (le_abs_self _).trans (hle s hs_ab)
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (Real.exp_nonneg _))
    have hFt : F t ≤ F t₀ := hanti ⟨le_rfl, ht₀.2⟩ ⟨hle_t, ht.2⟩ hle_t
    have hGt_nn : 0 ≤ G t :=
      intervalIntegral.integral_nonneg hle_t fun s hs ↦ hg_nn s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩
    have hFt0 : F t₀ = E t₀ := by simp [F, G]
    rw [hFt0] at hFt
    dsimp only [F] at hFt
    have hmul := mul_le_mul_of_nonneg_right hFt (Real.exp_nonneg (C * G t))
    rw [mul_assoc, ← Real.exp_add, show -C * G t + C * G t = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    rwa [abs_of_nonneg hGt_nn]
  · let H : ℝ → ℝ := fun s ↦ E s * Real.exp (C * G s)
    have hsub : Set.Icc a t₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht₀.2
    have hH_cont : ContinuousOn H (Set.Icc a t₀) :=
      (hE_cont.mono hsub).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hG_cont.mono hsub)))
    have hH_deriv : ∀ s ∈ interior (Set.Icc a t₀),
        HasDerivWithinAt H ((E' s + C * g s * E s) * Real.exp (C * G s))
          (interior (Set.Icc a t₀)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hs_ab : s ∈ Set.Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
      have hG_at : HasDerivAt G (g s) s := hG_deriv s ⟨hs.1, lt_of_lt_of_le hs.2 ht₀.2⟩
      have hE_s : HasDerivWithinAt E (E' s) (interior (Set.Icc a t₀)) s :=
        (hE_deriv s hs_ab).mono (by rw [interior_Icc]; exact fun x hx ↦ hsub ⟨hx.1.le, hx.2.le⟩)
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (C * G r))
          (Real.exp (C * G s) * (C * g s)) (interior (Set.Icc a t₀)) s :=
        ((hG_at.const_mul C).exp).hasDerivWithinAt
      exact (hE_s.mul hexp).congr_deriv (by ring)
    have hmono : MonotoneOn H (Set.Icc a t₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t₀) hH_cont hH_deriv
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_ab : s ∈ Set.Icc a b := hsub ⟨hs.1.le, hs.2.le⟩
          have h1 : -E' s ≤ C * g s * E s := (neg_le_abs _).trans (hle s hs_ab)
          exact mul_nonneg (by linarith) (Real.exp_nonneg _))
    have hHt : H t ≤ H t₀ := hmono ⟨ht.1, hge_t⟩ ⟨ht₀.1, le_rfl⟩ hge_t
    have hGt_np : G t ≤ 0 := by
      dsimp only [G]
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hge_t fun s hs ↦
        hg_nn s ⟨ht.1.trans hs.1, hs.2.trans ht₀.2⟩)
    have hHt0 : H t₀ = E t₀ := by simp [H, G]
    rw [hHt0] at hHt
    dsimp only [H] at hHt
    have hmul := mul_le_mul_of_nonneg_right hHt (Real.exp_nonneg (-C * G t))
    rw [mul_assoc, ← Real.exp_add, show C * G t + -C * G t = 0 by ring, Real.exp_zero,
      mul_one] at hmul
    rw [abs_of_nonpos hGt_np]
    simpa [mul_neg, neg_mul] using hmul

end PaperLib.PDE.TwoComponentDP
