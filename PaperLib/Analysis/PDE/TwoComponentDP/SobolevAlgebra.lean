/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Two-Component Degasperis–Procesi System: Sobolev Algebra and Uniform Norms

Algebraic, evaluation, norm, continuity, and weak-derivative API for pointwise squaring and
multiplication on `H¹(ℝ)`, `H²(ℝ)`, and `H¹(ℝ) × L²(ℝ)`, together with `L^∞` / `W^{1,∞}`
properties and second-derivative Helmholtz resolvent identities, proved under standard Lean axioms.

## Main declarations

* `PDE.TwoComponentDP.wkpEval1D_wkpSqH1`, `PDE.TwoComponentDP.wkpEval1D_wkpSqH2`,
  `PDE.TwoComponentDP.wkpEval1D_wkpMulH1`, `PDE.TwoComponentDP.wkpEval1D_wkpMulH2`: pointwise
  evaluation and Banach-algebra properties of `wkpSqH*` and `wkpMulH*`.
* `PDE.TwoComponentDP.norm_wkpSqH1_sub_le`, `PDE.TwoComponentDP.norm_wkpMulH1_le`,
  `PDE.TwoComponentDP.wkpDeriv1D_wkpMulH2`, `PDE.TwoComponentDP.wkpDeriv1D_wkpMulH1`: norm bounds
  and Leibniz product rules on `H¹(ℝ)` and `H²(ℝ)`.
* `PDE.TwoComponentDP.lInftyNormHk_le_norm`, `PDE.TwoComponentDP.lInftyNormHk_wkpMulH1_le`,
  `PDE.TwoComponentDP.lInftyNormHk_wkpMulH2_le`: Sobolev `L^∞` embedding and submultiplicativity.
* `PDE.TwoComponentDP.neg_wkpDeriv1D_helmholtzDerivResolvent1D`,
  `PDE.TwoComponentDP.helmholtzDerivResolvent1D_wkpSqH2`,
  `PDE.TwoComponentDP.wkpSqH2_sub_helmholtzResolvent1DMap`: second-derivative Helmholtz identities.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Real Topology ZeroAtInfty

private lemma abs_c0_le_norm (g : C₀(ℝ, ℝ)) (x : ℝ) : |g x| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    g.toBCF.norm_coe_le_norm x

private lemma norm_c0_le_iff {g : C₀(ℝ, ℝ)} {M : ℝ} (hM : 0 ≤ M) :
    ‖g‖ ≤ M ↔ ∀ x : ℝ, |g x| ≤ M := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hM]
  exact forall_congr' fun x ↦ by simp [Real.norm_eq_abs]

private lemma contDiff_sq_real : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ 2) := contDiff_id.pow 2

private lemma deriv_sq_real : deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
  ext s; exact ((hasDerivAt_id s).pow 2).deriv.trans (by dsimp only [id]; ring)

private lemma deriv2_sq_real : deriv (deriv (fun s : ℝ ↦ s ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  rw [deriv_sq_real]; ext s; exact ((hasDerivAt_id s).const_mul (2 : ℝ)).deriv.trans (by ring)

private lemma realHk1_ext_eval {u v : RealHk 1}
    (h : ∀ x : ℝ, TauCeti.wkpEval1D 1 le_rfl u x = TauCeti.wkpEval1D 1 le_rfl v x) : u = v :=
  TauCeti.wkpEval1D_injective 1 le_rfl (ZeroAtInftyContinuousMap.ext h)

private lemma realHk2_ext_eval {u v : RealHk 2}
    (h : ∀ x : ℝ, TauCeti.wkpEval1D 2 (by omega) u x = TauCeti.wkpEval1D 2 (by omega) v x) :
    u = v :=
  TauCeti.wkpEval1D_injective 2 (by omega) (ZeroAtInftyContinuousMap.ext h)

private lemma h0_ext {a b : RealHk 0}
    (h : (TauCeti.wkpValue1D 0 a : ℝ → ℝ) =ᵐ[volume] TauCeti.wkpValue1D 0 b) : a = b :=
  TauCeti.wkpValue1D_injective 0 (Lp.ext h)

private lemma coe_add_h0 (a b : RealHk 0) : (TauCeti.wkpValue1D 0 (a + b) : ℝ → ℝ) =ᵐ[volume]
    fun x ↦ TauCeti.wkpValue1D 0 a x + TauCeti.wkpValue1D 0 b x := by
  rw [map_add]; exact Lp.coeFn_add _ _

private lemma coe_sub_h0 (a b : RealHk 0) : (TauCeti.wkpValue1D 0 (a - b) : ℝ → ℝ) =ᵐ[volume]
    fun x ↦ TauCeti.wkpValue1D 0 a x - TauCeti.wkpValue1D 0 b x := by
  rw [map_sub]; exact Lp.coeFn_sub _ _

private lemma coe_smul_h0 (c : ℝ) (a : RealHk 0) :
    (TauCeti.wkpValue1D 0 (c • a) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * TauCeti.wkpValue1D 0 a x := by
  rw [map_smul]; filter_upwards [Lp.coeFn_smul c (TauCeti.wkpValue1D 0 a)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

/-! ### 1. Squaring and Multiplication on `H¹(ℝ)`, `H²(ℝ)`, and `H¹(ℝ) × L²(ℝ)` -/

/-- Restriction compatibility `lowerOrder 1 (wkpSqH2 u) = wkpSqH1 (lowerOrder 1 u)`. -/
theorem lowerOrder_wkpSqH2 (u : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpSqH2 u) = wkpSqH1 (TauCeti.Wkp.lowerOrder 1 u) := by
  rw [wkpSqH2_def, wkpSqH1_def, TauCeti.lowerOrder_nemytskiiH2Const]

/-- Pointwise evaluation formula `(wkpSqH1 u)(x) = u(x)²` on `H¹(ℝ)`. -/
theorem wkpEval1D_wkpSqH1 (u : RealHk 1) (x : ℝ) :
    TauCeti.wkpEval1D 1 le_rfl (wkpSqH1 u) x = (TauCeti.wkpEval1D 1 le_rfl u x) ^ 2 := by
  rw [wkpSqH1_def, TauCeti.nemytskiiH1Const_def, TauCeti.wkpEval1D_nemytskiiH1]; ring

/-- Pointwise evaluation formula `(wkpSqH2 u)(x) = u(x)²` on `H²(ℝ)`. -/
theorem wkpEval1D_wkpSqH2 (u : RealHk 2) (x : ℝ) :
    TauCeti.wkpEval1D 2 (by omega) (wkpSqH2 u) x = (TauCeti.wkpEval1D 2 (by omega) u x) ^ 2 := by
  rw [← TauCeti.wkpEval1D_lowerOrder 1 le_rfl (wkpSqH2 u), lowerOrder_wkpSqH2, wkpEval1D_wkpSqH1,
    TauCeti.wkpEval1D_lowerOrder]

/-- Local Lipschitz bound for `wkpSqH1` on `H¹(ℝ)`. -/
theorem norm_wkpSqH1_sub_le (u v : RealHk 1) :
    ‖wkpSqH1 u - wkpSqH1 v‖ ≤ 6 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  set M : ℝ := max ‖u‖ ‖v‖
  rw [wkpSqH1_def, wkpSqH1_def, TauCeti.nemytskiiH1Const_def, TauCeti.nemytskiiH1Const_def]
  have h := TauCeti.norm_nemytskiiH1_sub_le contDiff_sq_real contDiff_const
    (M_U := |(0 : ℝ)|) (M_U' := 0) (M := M) (K1 := 2 * M) (K2 := 2)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp)
    (fun s hs ↦ by
      rw [abs_zero, add_zero] at hs; rw [deriv_sq_real, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) zero_le_two)
    (fun _ _ ↦ by rw [deriv2_sq_real]; norm_num) (le_max_left _ _) (le_max_right _ _)
  exact h.trans_eq (by ring)

/-- Quadratic norm bound `‖wkpSqH1 u‖ ≤ 6 * ‖u‖ ^ 2` on `H¹(ℝ)`. -/
theorem norm_wkpSqH1_le (u : RealHk 1) : ‖wkpSqH1 u‖ ≤ 6 * ‖u‖ ^ 2 := by
  have h := norm_wkpSqH1_sub_le u 0
  rw [wkpSqH1_zero, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg u)] at h
  exact h.trans_eq (by ring)

/-- Continuity of `wkpSqH1` on `H¹(ℝ)`. -/
theorem continuous_wkpSqH1 : Continuous wkpSqH1 := by
  rw [continuous_iff_continuousAt]; intro u₀; rw [Metric.continuousAt_iff]; intro ε hε
  set L : ℝ := 6 * (‖u₀‖ + 1) + 1; have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hmax : max ‖u‖ ‖u₀‖ ≤ ‖u₀‖ + 1 :=
    max_le (by linarith [norm_sub_norm_le u u₀]) (by linarith)
  calc ‖wkpSqH1 u - wkpSqH1 u₀‖
      ≤ 6 * max ‖u‖ ‖u₀‖ * ‖u - u₀‖ := norm_wkpSqH1_sub_le u u₀
    _ ≤ L * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hu (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Continuity of `wkpSqH2` on `H²(ℝ)`. -/
theorem continuous_wkpSqH2 : Continuous wkpSqH2 :=
  (TauCeti.continuous_nemytskiiH2Const contDiff_sq_real 0).congr fun u ↦ (wkpSqH2_def u).symm

/-- Pointwise evaluation formula `(wkpMulH1 u v)(x) = u(x) v(x)` on `H¹(ℝ)`. -/
theorem wkpEval1D_wkpMulH1 (u v : RealHk 1) (x : ℝ) :
    TauCeti.wkpEval1D 1 le_rfl (wkpMulH1 u v) x =
      TauCeti.wkpEval1D 1 le_rfl u x * TauCeti.wkpEval1D 1 le_rfl v x := by
  rw [wkpMulH1_def, map_smul, map_sub, map_sub, _root_.smul_apply, _root_.sub_apply,
    _root_.sub_apply, wkpEval1D_wkpSqH1, wkpEval1D_wkpSqH1, wkpEval1D_wkpSqH1, map_add,
    _root_.add_apply, smul_eq_mul]; ring

/-- Pointwise evaluation formula `(wkpMulH2 u v)(x) = u(x) v(x)` on `H²(ℝ)`. -/
theorem wkpEval1D_wkpMulH2 (u v : RealHk 2) (x : ℝ) :
    TauCeti.wkpEval1D 2 (by omega) (wkpMulH2 u v) x =
      TauCeti.wkpEval1D 2 (by omega) u x * TauCeti.wkpEval1D 2 (by omega) v x := by
  rw [wkpMulH2_def, map_smul, map_sub, map_sub, _root_.smul_apply, _root_.sub_apply,
    _root_.sub_apply, wkpEval1D_wkpSqH2, wkpEval1D_wkpSqH2, wkpEval1D_wkpSqH2, map_add,
    _root_.add_apply, smul_eq_mul]; ring

/-- Restriction compatibility
`lowerOrder 1 (wkpMulH2 u v) = wkpMulH1 (lowerOrder 1 u) (lowerOrder 1 v)`. -/
theorem lowerOrder_wkpMulH2 (u v : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpMulH2 u v) =
      wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.Wkp.lowerOrder 1 v) :=
  realHk1_ext_eval fun x ↦ by
    rw [TauCeti.wkpEval1D_lowerOrder, wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH1,
      TauCeti.wkpEval1D_lowerOrder, TauCeti.wkpEval1D_lowerOrder]

/-- Diagonal specialization `wkpMulH1 u u = wkpSqH1 u`. -/
theorem wkpMulH1_self (u : RealHk 1) : wkpMulH1 u u = wkpSqH1 u :=
  realHk1_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH1, wkpEval1D_wkpSqH1, sq]

/-- Diagonal specialization `wkpMulH2 u u = wkpSqH2 u`. -/
theorem wkpMulH2_self (u : RealHk 2) : wkpMulH2 u u = wkpSqH2 u :=
  realHk2_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH2, wkpEval1D_wkpSqH2, sq]

/-- Commutativity of `wkpMulH1` on `H¹(ℝ)`. -/
theorem wkpMulH1_comm (u v : RealHk 1) : wkpMulH1 u v = wkpMulH1 v u :=
  realHk1_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH1, wkpEval1D_wkpMulH1, mul_comm]

/-- Commutativity of `wkpMulH2` on `H²(ℝ)`. -/
theorem wkpMulH2_comm (u v : RealHk 2) : wkpMulH2 u v = wkpMulH2 v u :=
  realHk2_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH2, wkpEval1D_wkpMulH2, mul_comm]

/-- Left zero absorption `wkpMulH1 0 v = 0`. -/
@[simp] theorem wkpMulH1_zero_left (v : RealHk 1) : wkpMulH1 0 v = 0 :=
  realHk1_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH1, map_zero, _root_.zero_apply, zero_mul]

/-- Right zero absorption `wkpMulH1 u 0 = 0`. -/
@[simp] theorem wkpMulH1_zero_right (u : RealHk 1) : wkpMulH1 u 0 = 0 :=
  realHk1_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH1, map_zero, _root_.zero_apply, mul_zero]

/-- Left zero absorption `wkpMulH2 0 v = 0`. -/
@[simp] theorem wkpMulH2_zero_left (v : RealHk 2) : wkpMulH2 0 v = 0 :=
  realHk2_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH2, map_zero, _root_.zero_apply, zero_mul]

/-- Right zero absorption `wkpMulH2 u 0 = 0`. -/
@[simp] theorem wkpMulH2_zero_right (u : RealHk 2) : wkpMulH2 u 0 = 0 :=
  realHk2_ext_eval fun x ↦ by rw [wkpEval1D_wkpMulH2, map_zero, _root_.zero_apply, mul_zero]

/-- Left additivity of `wkpMulH1`. -/
theorem wkpMulH1_add_left (u₁ u₂ v : RealHk 1) :
    wkpMulH1 (u₁ + u₂) v = wkpMulH1 u₁ v + wkpMulH1 u₂ v :=
  realHk1_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH1, map_add, map_add, _root_.add_apply, _root_.add_apply,
      wkpEval1D_wkpMulH1, wkpEval1D_wkpMulH1]; ring

/-- Right additivity of `wkpMulH1`. -/
theorem wkpMulH1_add_right (u v₁ v₂ : RealHk 1) :
    wkpMulH1 u (v₁ + v₂) = wkpMulH1 u v₁ + wkpMulH1 u v₂ :=
  realHk1_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH1, map_add, map_add, _root_.add_apply, _root_.add_apply,
      wkpEval1D_wkpMulH1, wkpEval1D_wkpMulH1]; ring

/-- Left scalar linearity of `wkpMulH1`. -/
theorem wkpMulH1_smul_left (c : ℝ) (u v : RealHk 1) : wkpMulH1 (c • u) v = c • wkpMulH1 u v :=
  realHk1_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH1, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
      wkpEval1D_wkpMulH1, smul_eq_mul, smul_eq_mul]; ring

/-- Right scalar linearity of `wkpMulH1`. -/
theorem wkpMulH1_smul_right (c : ℝ) (u v : RealHk 1) : wkpMulH1 u (c • v) = c • wkpMulH1 u v :=
  realHk1_ext_eval fun x ↦ by
    rw [wkpEval1D_wkpMulH1, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
      wkpEval1D_wkpMulH1, smul_eq_mul, smul_eq_mul]; ring

/-- Left subtractivity of `wkpMulH1`. -/
theorem wkpMulH1_sub_left (u₁ u₂ v : RealHk 1) :
    wkpMulH1 (u₁ - u₂) v = wkpMulH1 u₁ v - wkpMulH1 u₂ v := by
  rw [sub_eq_add_neg, wkpMulH1_add_left, ← neg_one_smul ℝ u₂, wkpMulH1_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Right subtractivity of `wkpMulH1`. -/
theorem wkpMulH1_sub_right (u v₁ v₂ : RealHk 1) :
    wkpMulH1 u (v₁ - v₂) = wkpMulH1 u v₁ - wkpMulH1 u v₂ := by
  rw [sub_eq_add_neg, wkpMulH1_add_right, ← neg_one_smul ℝ v₂, wkpMulH1_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Banach-algebra norm bound `‖wkpMulH1 u v‖ ≤ 18 * ‖u‖ * ‖v‖` on `H¹(ℝ)`. -/
theorem norm_wkpMulH1_le (u v : RealHk 1) : ‖wkpMulH1 u v‖ ≤ 18 * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u₀ : RealHk 1 := ‖u‖⁻¹ • u; set v₀ : RealHk 1 := ‖v‖⁻¹ • v
  have hnu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
  have hnv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
  have hsum : ‖u₀ + v₀‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hunit : ‖wkpMulH1 u₀ v₀‖ ≤ 18 := by
    rw [wkpMulH1_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖wkpSqH1 (u₀ + v₀)‖ ≤ 24 :=
      (norm_wkpSqH1_le _).trans (by nlinarith [norm_nonneg (u₀ + v₀)])
    have h2 : ‖wkpSqH1 u₀‖ ≤ 6 := (norm_wkpSqH1_le _).trans (by rw [hnu₀]; norm_num)
    have h3 : ‖wkpSqH1 v₀‖ ≤ 6 := (norm_wkpSqH1_le _).trans (by rw [hnv₀]; norm_num)
    have := norm_sub_le (wkpSqH1 (u₀ + v₀) - wkpSqH1 u₀) (wkpSqH1 v₀)
    have := norm_sub_le (wkpSqH1 (u₀ + v₀)) (wkpSqH1 u₀)
    linarith
  have heq : (‖u‖ * ‖v‖) • wkpMulH1 u₀ v₀ = wkpMulH1 u v := by
    rw [wkpMulH1_smul_left, wkpMulH1_smul_right, smul_smul, smul_smul]
    have hc : ‖u‖ * ‖v‖ * ‖u‖⁻¹ * ‖v‖⁻¹ = 1 := by field_simp [hnu.ne', hnv.ne']
    rw [hc, one_smul]
  rw [← heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hunit (mul_nonneg hnu.le hnv.le)]

/-- Continuity of `wkpMulH1` on `H¹(ℝ) × H¹(ℝ)`. -/
theorem continuous_wkpMulH1 : Continuous fun p : RealHk 1 × RealHk 1 ↦ wkpMulH1 p.1 p.2 :=
  ((continuous_const (y := (2 : ℝ)⁻¹)).smul
    (((continuous_wkpSqH1.comp (continuous_fst.add continuous_snd)).sub
      (continuous_wkpSqH1.comp continuous_fst)).sub (continuous_wkpSqH1.comp continuous_snd))).congr
    fun p ↦ (wkpMulH1_def p.1 p.2).symm

/-- Continuity of `wkpMulH2` on `H²(ℝ) × H²(ℝ)`. -/
theorem continuous_wkpMulH2 : Continuous fun p : RealHk 2 × RealHk 2 ↦ wkpMulH2 p.1 p.2 :=
  ((continuous_const (y := (2 : ℝ)⁻¹)).smul
    (((continuous_wkpSqH2.comp (continuous_fst.add continuous_snd)).sub
      (continuous_wkpSqH2.comp continuous_fst)).sub (continuous_wkpSqH2.comp continuous_snd))).congr
    fun p ↦ (wkpMulH2_def p.1 p.2).symm

/-- Leibniz product rule `∂_x (u · v) = (∂_x u) · v + u · (∂_x v)` in `H¹(ℝ)`. -/
theorem wkpDeriv1D_wkpMulH2 (u v : RealHk 2) :
    TauCeti.wkpDeriv1D 1 (wkpMulH2 u v) =
      wkpMulH1 (TauCeti.wkpDeriv1D 1 u) (TauCeti.Wkp.lowerOrder 1 v) +
        wkpMulH1 (TauCeti.Wkp.lowerOrder 1 u) (TauCeti.wkpDeriv1D 1 v) := by
  refine realHk1_ext_eval fun x ↦ ?_
  have hd_lhs := TauCeti.hasDerivAt_wkpEval1D 1 le_rfl (wkpMulH2 u v) x
  rw [show (fun y ↦ TauCeti.wkpEval1D 2 (by omega) (wkpMulH2 u v) y) =
      fun y ↦ TauCeti.wkpEval1D 2 (by omega) u y * TauCeti.wkpEval1D 2 (by omega) v y from
    funext (wkpEval1D_wkpMulH2 u v)] at hd_lhs
  have hd_rhs := (TauCeti.hasDerivAt_wkpEval1D 1 le_rfl u x).mul
    (TauCeti.hasDerivAt_wkpEval1D 1 le_rfl v x)
  rw [hd_lhs.unique hd_rhs, map_add, _root_.add_apply, wkpEval1D_wkpMulH1, wkpEval1D_wkpMulH1,
    TauCeti.wkpEval1D_lowerOrder, TauCeti.wkpEval1D_lowerOrder]

/-- Chain-rule specialization `∂_x (v²) = 2 v ∂_x v` for `v ∈ H²(ℝ)`. -/
theorem wkpDeriv1D_wkpSqH2 (v : RealHk 2) :
    TauCeti.wkpDeriv1D 1 (wkpSqH2 v) =
      (2 : ℝ) • wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v) := by
  rw [← wkpMulH2_self, wkpDeriv1D_wkpMulH2, wkpMulH1_comm, two_smul]

/-- Norm domination `‖wkpMulH1H0 u v‖_{L²} ≤ ‖u‖_{L^∞} ‖v‖_{L²}`. -/
theorem norm_wkpMulH1H0_le (u : RealHk 1) (v : RealHk 0) :
    ‖wkpMulH1H0 u v‖ ≤ ‖TauCeti.wkpEval1D 1 le_rfl u‖ * ‖v‖ := by
  rw [← TauCeti.wkpZeroEquivLp1D.norm_map (wkpMulH1H0 u v), TauCeti.wkpZeroEquivLp1D_apply]
  have h1 : ‖TauCeti.wkpValue1D 0 v‖ = ‖v‖ := by
    rw [← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]
  rw [← h1]
  have hb := MeasureTheory.Lp.norm_le_add_of_ae_norm_le
    (norm_nonneg (TauCeti.wkpEval1D 1 le_rfl u)) le_rfl
    (f := TauCeti.wkpValue1D 0 (wkpMulH1H0 u v))
    (g := TauCeti.wkpValue1D 0 v) (h := TauCeti.wkpValue1D 0 v)
    ((wkpValue1D_wkpMulH1H0_ae u v).mono fun x hx ↦ by
      rw [hx, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_c0_le_norm _ x) (abs_nonneg _))
  linarith

/-- Continuity of `wkpMulH1H0` on `H¹(ℝ) × H⁰(ℝ)`. -/
theorem continuous_wkpMulH1H0 : Continuous fun p : RealHk 1 × RealHk 0 ↦ wkpMulH1H0 p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨u₀, v₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  set L : ℝ := ‖u₀‖ + ‖v₀‖ + 2; have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun ⟨u, v⟩ huv ↦ ?_⟩
  have hdu : ‖u - u₀‖ < min 1 (ε / L) := lt_of_le_of_lt (by simp [dist_eq_norm]) huv
  have hdv : ‖v - v₀‖ < min 1 (ε / L) := lt_of_le_of_lt (by simp [dist_eq_norm]) huv
  have hdecomp : wkpMulH1H0 u v - wkpMulH1H0 u₀ v₀ =
      wkpMulH1H0 (u - u₀) v + wkpMulH1H0 u₀ (v - v₀) := by
    refine h0_ext ?_
    filter_upwards [coe_sub_h0 (wkpMulH1H0 u v) (wkpMulH1H0 u₀ v₀),
      coe_add_h0 (wkpMulH1H0 (u - u₀) v) (wkpMulH1H0 u₀ (v - v₀)),
      wkpValue1D_wkpMulH1H0_ae u v, wkpValue1D_wkpMulH1H0_ae u₀ v₀,
      wkpValue1D_wkpMulH1H0_ae (u - u₀) v, wkpValue1D_wkpMulH1H0_ae u₀ (v - v₀),
      coe_sub_h0 v v₀] with x hs ha h1 h2 h3 h4 hvsub
    rw [hs, ha, h1, h2, h3, h4, hvsub, map_sub, _root_.sub_apply]; ring
  rw [dist_eq_norm, hdecomp]
  have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 :=
    by linarith [norm_sub_norm_le v v₀, lt_of_lt_of_le hdv (min_le_left _ _)]
  have h1 : ‖wkpMulH1H0 (u - u₀) v‖ ≤ ‖u - u₀‖ * (‖v₀‖ + 1) :=
    (norm_wkpMulH1H0_le _ _).trans (mul_le_mul (TauCeti.norm_wkpEval1D_le_norm _) hv_le
      (norm_nonneg _) (norm_nonneg _))
  have h2 : ‖wkpMulH1H0 u₀ (v - v₀)‖ ≤ ‖u₀‖ * ‖v - v₀‖ := (norm_wkpMulH1H0_le _ _).trans
    (mul_le_mul_of_nonneg_right (TauCeti.norm_wkpEval1D_le_norm _) (norm_nonneg _))
  calc ‖wkpMulH1H0 (u - u₀) v + wkpMulH1H0 u₀ (v - v₀)‖
      ≤ ‖wkpMulH1H0 (u - u₀) v‖ + ‖wkpMulH1H0 u₀ (v - v₀)‖ := norm_add_le _ _
    _ ≤ ‖u - u₀‖ * (‖v₀‖ + 1) + ‖u₀‖ * ‖v - v₀‖ := add_le_add h1 h2
    _ < (ε / L) * (‖v₀‖ + 1) + (‖u₀‖ + 1) * (ε / L) := by
        have ha := mul_lt_mul_of_pos_right (lt_of_lt_of_le hdu (min_le_right _ _))
          (by positivity : 0 < ‖v₀‖ + 1)
        have hb : ‖u₀‖ * ‖v - v₀‖ ≤ (‖u₀‖ + 1) * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have hc := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdv (min_le_right _ _))
          (by positivity : 0 < ‖u₀‖ + 1)
        linarith
    _ = (ε / L) * L := by dsimp only [L]; ring
    _ = ε := div_mul_cancel₀ ε hL.ne'

/-- Compatibility of `wkpMulH1H0` with `TauCeti.Wkp.lowerOrder 0`. -/
theorem wkpMulH1H0_lowerOrder (u v : RealHk 1) :
    wkpMulH1H0 u (TauCeti.Wkp.lowerOrder 0 v) = TauCeti.Wkp.lowerOrder 0 (wkpMulH1 u v) := by
  refine h0_ext ?_; rw [TauCeti.wkpValue1D_lowerOrder]
  filter_upwards [wkpValue1D_wkpMulH1H0_ae u (TauCeti.Wkp.lowerOrder 0 v),
    TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl v,
    TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpMulH1 u v)] with x h1 h2 h3
  rw [h1, TauCeti.wkpValue1D_lowerOrder, h2, h3, wkpEval1D_wkpMulH1]

/-- Left zero absorption `wkpMulH1H0 0 v = 0`. -/
@[simp] theorem wkpMulH1H0_zero_left (v : RealHk 0) : wkpMulH1H0 0 v = 0 := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae 0 v, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2
  rw [h1, map_zero, _root_.zero_apply, zero_mul, map_zero, h2, Pi.zero_apply]

/-- Right zero absorption `wkpMulH1H0 u 0 = 0`. -/
@[simp] theorem wkpMulH1H0_zero_right (u : RealHk 1) : wkpMulH1H0 u 0 = 0 := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae u 0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2
  rw [h1, map_zero, h2, Pi.zero_apply, mul_zero]

/-- Left additivity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_add_left (u₁ u₂ : RealHk 1) (v : RealHk 0) :
    wkpMulH1H0 (u₁ + u₂) v = wkpMulH1H0 u₁ v + wkpMulH1H0 u₂ v := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae (u₁ + u₂) v, coe_add_h0 (wkpMulH1H0 u₁ v)
    (wkpMulH1H0 u₂ v), wkpValue1D_wkpMulH1H0_ae u₁ v, wkpValue1D_wkpMulH1H0_ae u₂ v] with
    x h hadd h1 h2
  rw [h, hadd, h1, h2, map_add, _root_.add_apply]; ring

/-- Right additivity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_add_right (u : RealHk 1) (v₁ v₂ : RealHk 0) :
    wkpMulH1H0 u (v₁ + v₂) = wkpMulH1H0 u v₁ + wkpMulH1H0 u v₂ := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae u (v₁ + v₂), coe_add_h0 (wkpMulH1H0 u v₁)
    (wkpMulH1H0 u v₂), wkpValue1D_wkpMulH1H0_ae u v₁, wkpValue1D_wkpMulH1H0_ae u v₂,
    coe_add_h0 v₁ v₂] with x h hadd h1 h2 hv
  rw [h, hadd, h1, h2, hv]; ring

/-- Left scalar linearity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_smul_left (c : ℝ) (u : RealHk 1) (v : RealHk 0) :
    wkpMulH1H0 (c • u) v = c • wkpMulH1H0 u v := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae (c • u) v, coe_smul_h0 c (wkpMulH1H0 u v),
    wkpValue1D_wkpMulH1H0_ae u v] with x h hsm h1
  rw [h, hsm, h1, map_smul, _root_.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_smul_right (c : ℝ) (u : RealHk 1) (v : RealHk 0) :
    wkpMulH1H0 u (c • v) = c • wkpMulH1H0 u v := by
  refine h0_ext ?_
  filter_upwards [wkpValue1D_wkpMulH1H0_ae u (c • v), coe_smul_h0 c (wkpMulH1H0 u v),
    wkpValue1D_wkpMulH1H0_ae u v, coe_smul_h0 c v] with x h hsm h1 hv
  rw [h, hsm, h1, hv]; ring

/-- Left subtractivity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_sub_left (u₁ u₂ : RealHk 1) (v : RealHk 0) :
    wkpMulH1H0 (u₁ - u₂) v = wkpMulH1H0 u₁ v - wkpMulH1H0 u₂ v := by
  rw [sub_eq_add_neg, wkpMulH1H0_add_left, ← neg_one_smul ℝ u₂, wkpMulH1H0_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Right subtractivity of `wkpMulH1H0`. -/
theorem wkpMulH1H0_sub_right (u : RealHk 1) (v₁ v₂ : RealHk 0) :
    wkpMulH1H0 u (v₁ - v₂) = wkpMulH1H0 u v₁ - wkpMulH1H0 u v₂ := by
  rw [sub_eq_add_neg, wkpMulH1H0_add_right, ← neg_one_smul ℝ v₂, wkpMulH1H0_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Chain-rule formula `∂_x (v²) = 2 v ∂_x v` in `L²(ℝ)` (`RealHk 0`) for `v ∈ H¹(ℝ)`. -/
theorem wkpDeriv1D_wkpSqH1 (v : RealHk 1) :
    TauCeti.wkpDeriv1D 0 (wkpSqH1 v) = (2 : ℝ) • wkpMulH1H0 v (TauCeti.wkpDeriv1D 0 v) := by
  refine h0_ext ?_
  have h1 := TauCeti.wkpIterDeriv1D_one_nemytskiiH1Const_ae contDiff_sq_real 0 v
  rw [show TauCeti.nemytskiiH1Const contDiff_sq_real 0 v = wkpSqH1 v from (wkpSqH1_def v).symm,
    TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero,
    TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero] at h1
  filter_upwards [h1, coe_smul_h0 2 (wkpMulH1H0 v (TauCeti.wkpDeriv1D 0 v)),
    wkpValue1D_wkpMulH1H0_ae v (TauCeti.wkpDeriv1D 0 v)] with x hx hsm hm
  rw [hx, deriv_sq_real, add_zero, hsm, hm]; ring

/-- Leibniz product rule `∂_x (u · v) = u · (∂_x v) + v · (∂_x u)` in `L²(ℝ)`. -/
theorem wkpDeriv1D_wkpMulH1 (u v : RealHk 1) :
    TauCeti.wkpDeriv1D 0 (wkpMulH1 u v) =
      wkpMulH1H0 u (TauCeti.wkpDeriv1D 0 v) + wkpMulH1H0 v (TauCeti.wkpDeriv1D 0 u) := by
  rw [wkpMulH1_def, map_smul, map_sub, map_sub, wkpDeriv1D_wkpSqH1, wkpDeriv1D_wkpSqH1,
    wkpDeriv1D_wkpSqH1, map_add, wkpMulH1H0_add_left, wkpMulH1H0_add_right, wkpMulH1H0_add_right]
  module

/-- Fréchet derivative of `wkpSqH1` on `H¹(ℝ)` and induced `HasDerivWithinAt` chain rule. -/
theorem hasDerivWithinAt_wkpSqH1 {g : ℝ → RealHk 1} {g' : RealHk 1} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ ↦ wkpSqH1 (g τ)) ((2 : ℝ) • wkpMulH1 (g t) g') s t := by
  let L : RealHk 1 →L[ℝ] RealHk 1 := LinearMap.mkContinuous
    { toFun := fun h ↦ (2 : ℝ) • wkpMulH1 (g t) h
      map_add' := fun h₁ h₂ ↦ by rw [wkpMulH1_add_right, smul_add]
      map_smul' := fun c h ↦ by rw [wkpMulH1_smul_right, RingHom.id_apply, smul_comm] }
    (36 * ‖g t‖) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [norm_wkpMulH1_le (g t) h]
  have hfderiv : HasFDerivAt wkpSqH1 L (g t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : RealHk 1 ↦ ‖h‖ ^ 2) ?_ ?_
    · rw [Asymptotics.isBigO_iff]; refine ⟨6, Filter.Eventually.of_forall fun h ↦ ?_⟩
      have hid : wkpSqH1 (g t + h) - wkpSqH1 (g t) - L h = wkpSqH1 h := by
        change wkpSqH1 (g t + h) - wkpSqH1 (g t) - (2 : ℝ) • wkpMulH1 (g t) h = wkpSqH1 h
        refine realHk1_ext_eval fun x ↦ ?_
        rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, map_smul, _root_.smul_apply,
          wkpEval1D_wkpSqH1, wkpEval1D_wkpSqH1, wkpEval1D_wkpSqH1, wkpEval1D_wkpMulH1, map_add,
          _root_.add_apply, smul_eq_mul]; ring
      rw [hid, Real.norm_of_nonneg (sq_nonneg _)]; exact norm_wkpSqH1_le h
    · rw [Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : RealHk 1) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hfderiv.comp_hasDerivWithinAt t hg

/-! ### 2. `L^∞(ℝ)` and `W^{1,∞}(ℝ)` Norm Properties -/

/-- Negation invariance of `lInftyNormHk`: `‖-u‖_{L^∞} = ‖u‖_{L^∞}`. -/
@[simp] theorem lInftyNormHk_neg {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) :
    lInftyNormHk hk (-u) = lInftyNormHk hk u := by simp [lInftyNormHk_def]

/-- Restriction compatibility of `lInftyNormHk`: `‖lowerOrder k u‖_{L^∞} = ‖u‖_{L^∞}`. -/
@[simp] theorem lInftyNormHk_lowerOrder {k : ℕ} (hk : 1 ≤ k) (u : RealHk (k + 1)) :
    lInftyNormHk hk (TauCeti.Wkp.lowerOrder k u) = lInftyNormHk (by omega) u := by
  rw [lInftyNormHk_def, lInftyNormHk_def, TauCeti.wkpEval1D_lowerOrder]

/-- Nonnegativity of `lInftyNormHk`: `0 ≤ ‖u‖_{L^∞}`. -/
theorem lInftyNormHk_nonneg {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) : 0 ≤ lInftyNormHk hk u :=
  norm_nonneg _

/-- Nonnegativity of `w1InftyNormH3`: `0 ≤ ‖u‖_{W^{1,∞}}`. -/
theorem w1InftyNormH3_nonneg (u : RealHk 3) : 0 ≤ w1InftyNormH3 u :=
  add_nonneg (lInftyNormHk_nonneg _ _) (lInftyNormHk_nonneg _ _)

/-- Domination of the `L^∞` norm by the `W^{1,∞}` norm on `H³(ℝ)`. -/
theorem lInftyNormHk_le_w1InftyNormH3 (u : RealHk 3) :
    lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) u ≤ w1InftyNormH3 u :=
  le_add_of_nonneg_right (lInftyNormHk_nonneg _ _)

/-- Domination of the derivative `L^∞` norm by the `W^{1,∞}` norm on `H³(ℝ)`. -/
theorem lInftyNormHk_deriv_le_w1InftyNormH3 (u : RealHk 3) :
    lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u) ≤ w1InftyNormH3 u :=
  le_add_of_nonneg_left (lInftyNormHk_nonneg _ _)

/-- Triangle inequality for `lInftyNormHk` under addition. -/
theorem lInftyNormHk_add_le {k : ℕ} (hk : 1 ≤ k) (u v : RealHk k) :
    lInftyNormHk hk (u + v) ≤ lInftyNormHk hk u + lInftyNormHk hk v := by
  simp only [lInftyNormHk_def, map_add]; exact norm_add_le _ _

/-- Triangle inequality for `lInftyNormHk` under subtraction. -/
theorem lInftyNormHk_sub_le {k : ℕ} (hk : 1 ≤ k) (u v : RealHk k) :
    lInftyNormHk hk (u - v) ≤ lInftyNormHk hk u + lInftyNormHk hk v := by
  simp only [lInftyNormHk_def, map_sub]; exact norm_sub_le _ _

/-- Absolute homogeneity `‖c • u‖_{L^∞} = |c| ‖u‖_{L^∞}` for `lInftyNormHk`. -/
theorem lInftyNormHk_smul {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (u : RealHk k) :
    lInftyNormHk hk (c • u) = |c| * lInftyNormHk hk u := by
  rw [lInftyNormHk_def, map_smul, norm_smul, Real.norm_eq_abs, lInftyNormHk_def]

/-- Pointwise evaluation bound `|u(x)| ≤ lInftyNormHk hk u`. -/
theorem abs_wkpEval1D_le_lInftyNormHk {k : ℕ} (hk : 1 ≤ k) (u : RealHk k) (x : ℝ) :
    |TauCeti.wkpEval1D k hk u x| ≤ lInftyNormHk hk u :=
  abs_c0_le_norm (TauCeti.wkpEval1D k hk u) x

/-- Characterization of `lInftyNormHk hk u ≤ M` (`M ≥ 0`) via pointwise bounds on `ℝ`. -/
theorem lInftyNormHk_le_iff {k : ℕ} (hk : 1 ≤ k) {u : RealHk k} {M : ℝ} (hM : 0 ≤ M) :
    lInftyNormHk hk u ≤ M ↔ ∀ x : ℝ, |TauCeti.wkpEval1D k hk u x| ≤ M := norm_c0_le_iff hM

/-- Sobolev embedding `‖u‖_{L^∞} ≤ ‖u‖_{H^k}` for all `1 ≤ k`. -/
theorem lInftyNormHk_le_norm : ∀ {k : ℕ} (hk : 1 ≤ k) (u : RealHk k), lInftyNormHk hk u ≤ ‖u‖
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, u => TauCeti.norm_wkpEval1D_le_norm u
  | k + 2, _, u => by
      rw [← lInftyNormHk_lowerOrder (k := k + 1) (by omega) u]
      exact (lInftyNormHk_le_norm (by omega) _).trans (TauCeti.Wkp.norm_lowerOrder_le (k + 1) u)

/-- Continuity of `lInftyNormHk hk : RealHk k → ℝ`. -/
theorem continuous_lInftyNormHk {k : ℕ} (hk : 1 ≤ k) : Continuous (lInftyNormHk hk) :=
  (continuous_norm.comp (TauCeti.wkpEval1D k hk).continuous).congr
    fun u ↦ (lInftyNormHk_def hk u).symm

/-- Continuity of `w1InftyNormH3 : RealHk 3 → ℝ`. -/
theorem continuous_w1InftyNormH3 : Continuous w1InftyNormH3 :=
  ((continuous_lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2))).add
    ((continuous_lInftyNormHk (Nat.le_succ 1)).comp (TauCeti.wkpDeriv1D 2).continuous)).congr
    fun u ↦ (w1InftyNormH3_def u).symm

/-- Submultiplicativity of `lInftyNormHk` for `wkpMulH1`. -/
theorem lInftyNormHk_wkpMulH1_le (u v : RealHk 1) :
    lInftyNormHk le_rfl (wkpMulH1 u v) ≤ lInftyNormHk le_rfl u * lInftyNormHk le_rfl v := by
  rw [lInftyNormHk_le_iff le_rfl (mul_nonneg (lInftyNormHk_nonneg _ _) (lInftyNormHk_nonneg _ _))]
  intro x; rw [wkpEval1D_wkpMulH1, abs_mul]
  exact mul_le_mul (abs_wkpEval1D_le_lInftyNormHk le_rfl u x)
    (abs_wkpEval1D_le_lInftyNormHk le_rfl v x) (abs_nonneg _) (lInftyNormHk_nonneg _ _)

/-- Submultiplicativity of `lInftyNormHk` for `wkpMulH2`. -/
theorem lInftyNormHk_wkpMulH2_le (u v : RealHk 2) :
    lInftyNormHk (Nat.le_succ 1) (wkpMulH2 u v) ≤
      lInftyNormHk (Nat.le_succ 1) u * lInftyNormHk (Nat.le_succ 1) v := by
  rw [← lInftyNormHk_lowerOrder le_rfl (wkpMulH2 u v), lowerOrder_wkpMulH2,
    ← lInftyNormHk_lowerOrder le_rfl u, ← lInftyNormHk_lowerOrder le_rfl v]
  exact lInftyNormHk_wkpMulH1_le _ _

/-- Exact identity `‖u²‖_{L^∞} = ‖u‖_{L^∞}²` in `H¹(ℝ)`. -/
@[simp] theorem lInftyNormHk_wkpSqH1 (u : RealHk 1) :
    lInftyNormHk le_rfl (wkpSqH1 u) = lInftyNormHk le_rfl u ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [← wkpMulH1_self, sq]; exact lInftyNormHk_wkpMulH1_le u u
  · have hle : lInftyNormHk le_rfl u ≤ Real.sqrt (lInftyNormHk le_rfl (wkpSqH1 u)) := by
      rw [lInftyNormHk_le_iff le_rfl (Real.sqrt_nonneg _)]
      intro x; refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs, ← wkpEval1D_wkpSqH1]
      exact (le_abs_self _).trans (abs_wkpEval1D_le_lInftyNormHk le_rfl (wkpSqH1 u) x)
    calc lInftyNormHk le_rfl u ^ 2
        ≤ Real.sqrt (lInftyNormHk le_rfl (wkpSqH1 u)) ^ 2 :=
          pow_le_pow_left₀ (lInftyNormHk_nonneg _ _) hle 2
      _ = lInftyNormHk le_rfl (wkpSqH1 u) := Real.sq_sqrt (lInftyNormHk_nonneg _ _)

/-- Exact identity `‖u²‖_{L^∞} = ‖u‖_{L^∞}²` in `H²(ℝ)`. -/
@[simp] theorem lInftyNormHk_wkpSqH2 (u : RealHk 2) :
    lInftyNormHk (Nat.le_succ 1) (wkpSqH2 u) = lInftyNormHk (Nat.le_succ 1) u ^ 2 := by
  rw [← lInftyNormHk_lowerOrder le_rfl (wkpSqH2 u), lowerOrder_wkpSqH2, lInftyNormHk_wkpSqH1,
    lInftyNormHk_lowerOrder]

/-! ### 3. Second-Derivative Helmholtz Resolvent Identities -/

/-- Second-derivative Helmholtz identity `-∂_x (∂_x (1 - ∂_x²)⁻¹ g) = g - (1 - ∂_x²)⁻¹ g`. -/
theorem neg_wkpDeriv1D_helmholtzDerivResolvent1D (k : ℕ) (g : RealHk k) :
    -(TauCeti.wkpDeriv1D k (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g)) =
      g - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g := by
  have hop := TauCeti.helmholtzOp1D_helmholtzResolvent1D 1 zero_lt_one k g
  rw [TauCeti.helmholtzOp1D_apply, one_smul, ← TauCeti.helmholtzResolvent1DMap_apply,
    ← TauCeti.helmholtzDerivResolvent1D_apply] at hop
  calc -(TauCeti.wkpDeriv1D k (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g))
      = (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g -
          TauCeti.wkpDeriv1D k (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g)) -
          TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g := by abel
    _ = g - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g := by rw [hop]

/-- Quadratic derivative-resolvent factorization
`∂_x (1 - ∂_x²)⁻¹ (v²) = 2 (1 - ∂_x²)⁻¹ (v ∂_x v)`. -/
theorem helmholtzDerivResolvent1D_wkpSqH2 (v : RealHk 2) :
    TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2 (wkpSqH2 v) =
      (2 : ℝ) • TauCeti.helmholtzResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v)) := by
  rw [TauCeti.helmholtzDerivResolvent1D_succ_eq, wkpDeriv1D_wkpSqH2, map_smul]

/-- Quadratic Helmholtz difference identity in `H²(ℝ)`. -/
theorem wkpSqH2_sub_helmholtzResolvent1DMap (v : RealHk 2) :
    wkpSqH2 v - TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 v) =
      -(2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v)) := by
  rw [← neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 v), helmholtzDerivResolvent1D_wkpSqH2,
    map_smul, ← TauCeti.helmholtzDerivResolvent1D_apply, neg_smul]

/-- Quadratic Helmholtz difference identity projected to `H¹(ℝ)`. -/
theorem lowerOrder_wkpSqH2_sub_helmholtzResolvent1DMap (v : RealHk 2) :
    TauCeti.Wkp.lowerOrder 1 (wkpSqH2 v) -
        TauCeti.Wkp.lowerOrder 1 (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 v)) =
      -(2 : ℝ) • TauCeti.Wkp.lowerOrder 1 (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 1
        (wkpMulH1 (TauCeti.Wkp.lowerOrder 1 v) (TauCeti.wkpDeriv1D 1 v))) := by
  have h := congrArg (TauCeti.Wkp.lowerOrderL 1) (wkpSqH2_sub_helmholtzResolvent1DMap v)
  rw [map_sub, map_smul, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply] at h; exact h

end PDE.TwoComponentDP
