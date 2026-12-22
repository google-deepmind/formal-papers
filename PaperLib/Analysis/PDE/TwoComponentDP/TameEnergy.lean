/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SpectralProjection
public import PaperLib.Analysis.PDE.TwoComponentDP.NonlinearBounds

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D

/-!
# Two-Component Degasperis–Procesi System: Tame `H³ × H²` Galerkin Energy Estimate

Tame `H³(ℝ) × H²(ℝ)` energy inner-product estimates for the band-limited Galerkin right-hand side
of the two-component Degasperis–Procesi system — linear in `‖u‖_{W^{1,∞}} + ‖ρ‖_{L^∞}` and
quadratic in `(‖u‖_{H³}, ‖ρ‖_{H²})` — proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.tameEnergyConst`, `PaperLib.PDE.TwoComponentDP.tameEnergyConst_def`:
  explicit tame energy constant (`120`).
* `PaperLib.PDE.TwoComponentDP.abs_inner_galerkinRhsU_le_tame`: tame `H³(ℝ)` energy bound for the
  projected velocity vector field `freqProj R 2 3 (dpRhsU u ρ)`.
* `PaperLib.PDE.TwoComponentDP.abs_inner_galerkinRhsRho_le_tame`: tame `H²(ℝ)` energy bound for the
  projected density vector field `freqProj R 1 2 (dpRhsRho u ρ)`.
* `PaperLib.PDE.TwoComponentDP.abs_inner_galerkinRhs_le_tame`: combined tame `H³(ℝ) × H²(ℝ)`
  Galerkin energy inner-product bound.

## Formalization notes

None.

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

/-! ### 1. Basic `L²` Inner-Product, Restriction, and Norm Helpers -/

private lemma norm_wkpValue1D_zero (u : RealHk 0) : ‖TauCeti.wkpValue1D 0 u‖ = ‖u‖ := by
  rw [← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]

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

private lemma coe_smul_h0 (c : ℝ) (a : RealHk 0) :
    (TauCeti.wkpValue1D 0 (c • a) : ℝ → ℝ) =ᵐ[volume] fun x ↦ c * TauCeti.wkpValue1D 0 a x := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.wkpValue1D 0 a)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma lowerOrder_add (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u + v) =
      TauCeti.Wkp.lowerOrder k u + TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_add, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_sub (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u - v) =
      TauCeti.Wkp.lowerOrder k u - TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_smul (k : ℕ) (c : ℝ) (u : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (c • u) = c • TauCeti.Wkp.lowerOrder k u := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_smul, TauCeti.Wkp.lowerOrderL_apply]

private lemma norm_wkpValue1D_wkpMulH1H0_le (a : RealHk 1) (b : RealHk 0) :
    ‖TauCeti.wkpValue1D 0 (wkpMulH1H0 a b)‖ ≤
      lInftyNormHk le_rfl a * ‖TauCeti.wkpValue1D 0 b‖ := by
  rw [norm_wkpValue1D_zero, norm_wkpValue1D_zero, lInftyNormHk_def]
  exact norm_wkpMulH1H0_le a b

private lemma norm_wkpValue1D_wkpMulH1_le (a b : RealHk 1) :
    ‖TauCeti.wkpValue1D 1 (wkpMulH1 a b)‖ ≤
      lInftyNormHk le_rfl a * ‖TauCeti.wkpValue1D 1 b‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 0 (wkpMulH1 a b), ← wkpMulH1H0_lowerOrder,
    ← TauCeti.wkpValue1D_lowerOrder 0 b]
  exact norm_wkpValue1D_wkpMulH1H0_le a (TauCeti.Wkp.lowerOrder 0 b)

private lemma norm_wkpValue1D_wkpMulH2_le (a b : RealHk 2) :
    ‖TauCeti.wkpValue1D 2 (wkpMulH2 a b)‖ ≤
      lInftyNormHk (Nat.le_succ 1) a * ‖TauCeti.wkpValue1D 2 b‖ := by
  rw [← TauCeti.wkpValue1D_lowerOrder 1 (wkpMulH2 a b), lowerOrder_wkpMulH2,
    ← TauCeti.wkpValue1D_lowerOrder 1 b, ← lInftyNormHk_lowerOrder le_rfl a]
  exact norm_wkpValue1D_wkpMulH1_le _ _

private lemma abs_inner_wkpMulH1H0_le (f : Lp ℝ 2 (volume : Measure ℝ))
    (a : RealHk 1) (b : RealHk 0) :
    |⟪f, TauCeti.wkpValue1D 0 (wkpMulH1H0 a b)⟫_ℝ| ≤
      lInftyNormHk le_rfl a * ‖f‖ * ‖TauCeti.wkpValue1D 0 b‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (norm_wkpValue1D_wkpMulH1H0_le a b) (norm_nonneg f)
  linarith

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add_four_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_three_le a b c]

/-! ### 2. Skew-Symmetry Advection IBP and `L⁴ × L⁴` Cross-Term Estimate -/

/-- Skew-symmetry advection bound via integration by parts in `L²(ℝ)`:
`|⟪f, a f'⟫| ≤ (1/2) ‖a'‖_{L^∞} ‖f‖_{L²}²` for `a ∈ H²(ℝ)` and `f ∈ H¹(ℝ)`. -/
private lemma abs_inner_advection_ibp_le (a : RealHk 2) (f : RealHk 1) :
    |⟪TauCeti.wkpValue1D 1 f,
      TauCeti.wkpValue1D 0
        (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 a) (TauCeti.wkpDeriv1D 0 f))⟫_ℝ| ≤
      (1 / 2 : ℝ) * lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 a) *
        ‖TauCeti.wkpValue1D 1 f‖ ^ 2 := by
  set a₁ : RealHk 1 := TauCeti.Wkp.lowerOrder 1 a
  have hibp := TauCeti.integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg (wkpSqH1 f) a₁
  have hLHS :
      ∫ x : ℝ, TauCeti.wkpValue1D 1 (wkpSqH1 f) x * TauCeti.wkpIterDeriv1D 1 1 le_rfl a₁ x =
        ⟪TauCeti.wkpValue1D 1 f,
          TauCeti.wkpValue1D 0
            (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 a) (TauCeti.Wkp.lowerOrder 0 f))⟫_ℝ := by
    rw [l2_inner_eq_integral]
    have ha' : TauCeti.wkpIterDeriv1D 1 1 le_rfl a₁ =
        TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 a) := by
      dsimp only [a₁]
      rw [TauCeti.wkpIterDeriv1D_lowerOrder, TauCeti.wkpIterDeriv1D_succ_apply,
        TauCeti.wkpIterDeriv1D_zero]
    rw [ha']
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 1 a),
      wkpValue1D_wkpMulH1H0_ae (TauCeti.wkpDeriv1D 1 a) (TauCeti.Wkp.lowerOrder 0 f)] with
      x hsq hf ha'e hm
    rw [hsq, wkpEval1D_wkpSqH1, ← hf, ha'e, hm, TauCeti.wkpValue1D_lowerOrder]
    ring
  have hRHS :
      ∫ x : ℝ, TauCeti.wkpIterDeriv1D 1 1 le_rfl (wkpSqH1 f) x * TauCeti.wkpValue1D 1 a₁ x =
        2 * ⟪TauCeti.wkpValue1D 1 f,
          TauCeti.wkpValue1D 0 (wkpMulH1H0 a₁ (TauCeti.wkpDeriv1D 0 f))⟫_ℝ := by
    rw [l2_inner_eq_integral, ← MeasureTheory.integral_const_mul]
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_wkpSqH1]
    refine integral_congr_ae ?_
    filter_upwards [coe_smul_h0 2 (wkpMulH1H0 f (TauCeti.wkpDeriv1D 0 f)),
      wkpValue1D_wkpMulH1H0_ae f (TauCeti.wkpDeriv1D 0 f),
      wkpValue1D_wkpMulH1H0_ae a₁ (TauCeti.wkpDeriv1D 0 f),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl f,
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl a₁] with x hsm hmf hma hf ha₁
    rw [hsm, hmf, hma, ← hf, ha₁]
    ring
  have hid :
      ⟪TauCeti.wkpValue1D 1 f,
        TauCeti.wkpValue1D 0 (wkpMulH1H0 a₁ (TauCeti.wkpDeriv1D 0 f))⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪TauCeti.wkpValue1D 1 f,
          TauCeti.wkpValue1D 0
            (wkpMulH1H0 (TauCeti.wkpDeriv1D 1 a) (TauCeti.Wkp.lowerOrder 0 f))⟫_ℝ := by
    linarith
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hbd := abs_inner_wkpMulH1H0_le (TauCeti.wkpValue1D 1 f)
    (TauCeti.wkpDeriv1D 1 a) (TauCeti.Wkp.lowerOrder 0 f)
  rw [TauCeti.wkpValue1D_lowerOrder] at hbd
  nlinarith

/-- Cross-term `L⁴ × L⁴` estimate
`‖u_{xx} ρ_x‖_{L²} ≤ (3/2) (‖u‖_{W^{1,∞}} + ‖ρ‖_{L^∞}) (‖u‖_{H³} + ‖ρ‖_{H²})`. -/
private lemma norm_wkpValue1D_wkpMulH1_uxx_rhox_le (u : RealHk 3) (ρ : RealHk 2) :
    ‖TauCeti.wkpValue1D 1
        (wkpMulH1 (TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u)) (TauCeti.wkpDeriv1D 1 ρ))‖ ≤
      (3 / 2 : ℝ) * (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) * (‖u‖ + ‖ρ‖) := by
  set a : RealHk 1 := TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u)
  set b : RealHk 1 := TauCeti.wkpDeriv1D 1 ρ
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hsq_eq : ‖TauCeti.wkpValue1D 1 (wkpMulH1 a b)‖ ^ 2 =
      ⟪TauCeti.wkpValue1D 1 (wkpSqH1 a), TauCeti.wkpValue1D 1 (wkpSqH1 b)⟫_ℝ := by
    rw [← integral_sq_l2, l2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpMulH1 a b),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 a),
      TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 b)] with x hab ha hb
    rw [hab, ha, hb, wkpEval1D_wkpMulH1, wkpEval1D_wkpSqH1, wkpEval1D_wkpSqH1]
    ring
  have ha_le : ‖TauCeti.wkpValue1D 1 (wkpSqH1 a)‖ ≤ 3 * M * ‖u‖ := by
    refine (norm_wkpValue1D_wkpSqH1_deriv_le (TauCeti.wkpDeriv1D 2 u)).trans ?_
    have h1 : lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 u) ≤ M :=
      (lInftyNormHk_deriv_le_w1InftyNormH3 u).trans
        (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))
    have h2 : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl (TauCeti.wkpDeriv1D 2 u)‖ ≤ ‖u‖ := by
      rw [← TauCeti.wkpIterDeriv1D_succ_apply 2 2 le_rfl u]
      exact TauCeti.norm_wkpIterDeriv1D_le 3 3 le_rfl u
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_three) h2 (norm_nonneg _) (by positivity)
  have hb_le : ‖TauCeti.wkpValue1D 1 (wkpSqH1 b)‖ ≤ 3 * M * ‖ρ‖ := by
    refine (norm_wkpValue1D_wkpSqH1_deriv_le ρ).trans ?_
    have h1 : lInftyNormHk (Nat.le_succ 1) ρ ≤ M :=
      le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
    have h2 : ‖TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ‖ ≤ ‖ρ‖ :=
      TauCeti.norm_wkpIterDeriv1D_le 2 2 le_rfl ρ
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_three) h2 (norm_nonneg _) (by positivity)
  have hsq_le : ‖TauCeti.wkpValue1D 1 (wkpMulH1 a b)‖ ^ 2 ≤
    ((3 / 2 : ℝ) * M * (‖u‖ + ‖ρ‖)) ^ 2 := by
    have hcs := real_inner_le_norm (TauCeti.wkpValue1D 1 (wkpSqH1 a))
      (TauCeti.wkpValue1D 1 (wkpSqH1 b))
    have hprod : ‖TauCeti.wkpValue1D 1 (wkpSqH1 a)‖ * ‖TauCeti.wkpValue1D 1 (wkpSqH1 b)‖ ≤
        (3 * M * ‖u‖) * (3 * M * ‖ρ‖) :=
      mul_le_mul ha_le hb_le (norm_nonneg _) (by positivity)
    have ham : (3 * M * ‖u‖) * (3 * M * ‖ρ‖) ≤ ((3 / 2 : ℝ) * M * (‖u‖ + ‖ρ‖)) ^ 2 := by
      have hdiff : ((3 / 2 : ℝ) * M * (‖u‖ + ‖ρ‖)) ^ 2 - (3 * M * ‖u‖) * (3 * M * ‖ρ‖) =
          (9 / 4 : ℝ) * M ^ 2 * (‖u‖ - ‖ρ‖) ^ 2 := by ring
      have hnn : 0 ≤ (9 / 4 : ℝ) * M ^ 2 * (‖u‖ - ‖ρ‖) ^ 2 := by positivity
      linarith
    linarith
  have hrhs_nn : 0 ≤ (3 / 2 : ℝ) * M * (‖u‖ + ‖ρ‖) := by positivity
  nlinarith [norm_nonneg (TauCeti.wkpValue1D 1 (wkpMulH1 a b))]

private abbrev h3Low2 (u : RealHk 3) : RealHk 2 := TauCeti.Wkp.lowerOrder 2 u

private abbrev h3Low1 (u : RealHk 3) : RealHk 1 := TauCeti.Wkp.lowerOrder 1 (h3Low2 u)

private abbrev h3Dx1 (u : RealHk 3) : RealHk 1 :=
  TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u)

private abbrev h3Dxx1 (u : RealHk 3) : RealHk 1 :=
  TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u)

private lemma wkpDeriv1D_h3Low1 (u : RealHk 3) :
    TauCeti.wkpDeriv1D 0 (h3Low1 u) = TauCeti.Wkp.lowerOrder 0 (h3Dx1 u) := by
  rw [← TauCeti.lowerOrder_wkpDeriv1D 0 (h3Low2 u), ← TauCeti.lowerOrder_wkpDeriv1D 1 u]

private lemma wkpDeriv1D_h3Dx1 (u : RealHk 3) :
    TauCeti.wkpDeriv1D 0 (h3Dx1 u) = TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u) :=
  (TauCeti.lowerOrder_wkpDeriv1D 0 (TauCeti.wkpDeriv1D 2 u)).symm

private lemma lInftyNormHk_h3Low1_le (u : RealHk 3) :
    lInftyNormHk le_rfl (h3Low1 u) ≤ w1InftyNormH3 u := by
  rw [lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
  exact lInftyNormHk_le_w1InftyNormH3 u

private lemma lInftyNormHk_h3Dx1_le (u : RealHk 3) :
    lInftyNormHk le_rfl (h3Dx1 u) ≤ w1InftyNormH3 u := by
  rw [lInftyNormHk_lowerOrder]
  exact lInftyNormHk_deriv_le_w1InftyNormH3 u

private lemma norm_wkpValue1D_h3Dxx1_le (u : RealHk 3) :
    ‖TauCeti.wkpValue1D 1 (h3Dxx1 u)‖ ≤ ‖u‖ := by
  have h : TauCeti.wkpValue1D 1 (h3Dxx1 u) = TauCeti.wkpIterDeriv1D 2 3 (by omega) u := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero]
  rw [h]
  exact TauCeti.norm_wkpIterDeriv1D_le 2 3 (by omega) u

private lemma norm_wkpValue1D_h3Dxxx_le (u : RealHk 3) :
    ‖TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 (h3Dxx1 u))‖ ≤ ‖u‖ := by
  have h : TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)) =
      TauCeti.wkpIterDeriv1D 3 3 le_rfl u := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
  rw [h]
  exact TauCeti.norm_wkpIterDeriv1D_le 3 3 le_rfl u

/-! ### 3. Tame Velocity Energy Bound (`dpRhsU`) -/

private lemma wkpDeriv1D_wkpMulH2_self_deriv (u : RealHk 3) :
    TauCeti.wkpDeriv1D 1 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) =
      wkpSqH1 (h3Dx1 u) + wkpMulH1 (h3Low1 u) (h3Dxx1 u) := by
  rw [wkpDeriv1D_wkpMulH2, ← TauCeti.lowerOrder_wkpDeriv1D 1 u, wkpMulH1_self]

private lemma wkpDeriv1D_second_wkpMulH2_self_deriv (u : RealHk 3) :
    TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u))) =
      (3 : ℝ) • wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)) +
        wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)) := by
  have hswap : wkpMulH1H0 (h3Dxx1 u) (TauCeti.wkpDeriv1D 0 (h3Low1 u)) =
      wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)) := by
    rw [wkpDeriv1D_h3Low1, wkpMulH1H0_lowerOrder, wkpMulH1_comm, ← wkpMulH1H0_lowerOrder]
  rw [wkpDeriv1D_wkpMulH2_self_deriv, map_add, wkpDeriv1D_wkpSqH1, wkpDeriv1D_wkpMulH1,
    wkpDeriv1D_h3Dx1, hswap]
  module

private lemma abs_inner_advectionU_low_le {R : ℝ} {u : RealHk 3} (hu : freqProj R 3 3 u = u) :
    |⟪TauCeti.wkpIterDeriv1D 0 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 0 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| +
      |⟪TauCeti.wkpIterDeriv1D 1 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 1 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| +
      |⟪TauCeti.wkpIterDeriv1D 2 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 2 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
      7 * w1InftyNormH3 u * ‖u‖ ^ 2 := by
  set W : ℝ := w1InftyNormH3 u
  have hW : 0 ≤ W := w1InftyNormH3_nonneg u
  have hlu₂ : lInftyNormHk (Nat.le_succ 1) (h3Low2 u) ≤ W := by
    rw [lInftyNormHk_lowerOrder]; exact lInftyNormHk_le_w1InftyNormH3 u
  have hn0 : ‖TauCeti.wkpIterDeriv1D 0 3 (by omega) u‖ ≤ ‖u‖ :=
    TauCeti.norm_wkpIterDeriv1D_le 0 3 (by omega) u
  have hn1 : ‖TauCeti.wkpIterDeriv1D 1 3 (by omega) u‖ ≤ ‖u‖ :=
    TauCeti.norm_wkpIterDeriv1D_le 1 3 (by omega) u
  have hn2 : ‖TauCeti.wkpIterDeriv1D 2 3 (by omega) u‖ ≤ ‖u‖ :=
    TauCeti.norm_wkpIterDeriv1D_le 2 3 (by omega) u
  have hux₂_n : ‖TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 u)‖ ≤ ‖u‖ := by
    have : TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 u) =
        TauCeti.wkpIterDeriv1D 1 3 (by omega) u := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [this]; exact hn1
  have hux₁_n : ‖TauCeti.wkpValue1D 1 (h3Dx1 u)‖ ≤ ‖u‖ := by
    rw [TauCeti.wkpValue1D_lowerOrder]; exact hux₂_n
  have hj0 :
      |⟪TauCeti.wkpIterDeriv1D 0 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 0 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
        W * ‖u‖ ^ 2 := by
    rw [inner_wkpIterDeriv1D_freqProj (by omega) (by omega) (by omega) hu]
    have hrhs : TauCeti.wkpIterDeriv1D 0 2 (by omega)
          (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) =
        TauCeti.wkpValue1D 2 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) := by
      rw [TauCeti.wkpIterDeriv1D_zero]
    rw [hrhs]
    have hm : ‖TauCeti.wkpValue1D 2 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u))‖ ≤ W * ‖u‖ :=
      (norm_wkpValue1D_wkpMulH2_le _ _).trans (mul_le_mul hlu₂ hux₂_n (norm_nonneg _) hW)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hn0 hm (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hj1 :
      |⟪TauCeti.wkpIterDeriv1D 1 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 1 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
        2 * W * ‖u‖ ^ 2 := by
    rw [inner_wkpIterDeriv1D_freqProj (by omega) (by omega) (by omega) hu]
    have hrhs : TauCeti.wkpIterDeriv1D 1 2 (by omega)
          (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) =
        TauCeti.wkpValue1D 1 (wkpSqH1 (h3Dx1 u)) +
          TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (h3Dxx1 u)) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero,
        wkpDeriv1D_wkpMulH2_self_deriv, map_add]
    rw [hrhs]
    have ha : ‖TauCeti.wkpValue1D 1 (wkpSqH1 (h3Dx1 u))‖ ≤ W * ‖u‖ := by
      rw [← wkpMulH1_self]
      exact (norm_wkpValue1D_wkpMulH1_le _ _).trans
        (mul_le_mul (lInftyNormHk_h3Dx1_le u) hux₁_n (norm_nonneg _) hW)
    have hb : ‖TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (h3Dxx1 u))‖ ≤ W * ‖u‖ :=
      (norm_wkpValue1D_wkpMulH1_le _ _).trans
        (mul_le_mul (lInftyNormHk_h3Low1_le u) (norm_wkpValue1D_h3Dxx1_le u) (norm_nonneg _) hW)
    have hsum : ‖TauCeti.wkpValue1D 1 (wkpSqH1 (h3Dx1 u)) +
        TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (h3Dxx1 u))‖ ≤ 2 * W * ‖u‖ :=
      (norm_add_le _ _).trans (by linarith)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hn1 hsum (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hj2 :
      |⟪TauCeti.wkpIterDeriv1D 2 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 2 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
        4 * W * ‖u‖ ^ 2 := by
    rw [inner_wkpIterDeriv1D_freqProj (by omega) le_rfl (by omega) hu]
    have hrhs : TauCeti.wkpIterDeriv1D 2 2 le_rfl
          (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) =
        (3 : ℝ) • TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)))
          + TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u))) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
        TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_second_wkpMulH2_self_deriv, map_add, map_smul]
    rw [hrhs]
    have ha : ‖TauCeti.wkpValue1D 0
        (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)))‖ ≤ W * ‖u‖ := by
      refine (norm_wkpValue1D_wkpMulH1H0_le _ _).trans ?_
      rw [TauCeti.wkpValue1D_lowerOrder]
      exact mul_le_mul (lInftyNormHk_h3Dx1_le u) (norm_wkpValue1D_h3Dxx1_le u) (norm_nonneg _) hW
    have hb : ‖TauCeti.wkpValue1D 0
        (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)))‖ ≤ W * ‖u‖ :=
      (norm_wkpValue1D_wkpMulH1H0_le _ _).trans
        (mul_le_mul (lInftyNormHk_h3Low1_le u) (norm_wkpValue1D_h3Dxxx_le u) (norm_nonneg _) hW)
    have hsum : ‖(3 : ℝ) • TauCeti.wkpValue1D 0
          (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u))) +
        TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)))‖ ≤
        4 * W * ‖u‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_three]
      linarith
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hn2 hsum (norm_nonneg _) (norm_nonneg _)
    nlinarith
  linarith

private lemma abs_inner_advectionU_top_le {R : ℝ} {u : RealHk 3} (hu : freqProj R 3 3 u = u) :
    |⟪TauCeti.wkpIterDeriv1D 3 3 le_rfl u,
      TauCeti.wkpIterDeriv1D 3 3 le_rfl
        (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
      (9 / 2 : ℝ) * w1InftyNormH3 u * ‖u‖ ^ 2 := by
  set u₄ : RealHk 4 := freqProj R 3 4 u
  have hu₄_lo : TauCeti.Wkp.lowerOrder 3 u₄ = u := by
    dsimp only [u₄]; rw [lowerOrder_freqProj, hu]
  set uxxx₁ : RealHk 1 := TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 (TauCeti.wkpDeriv1D 3 u₄))
  have hval_uxxx₁ : TauCeti.wkpValue1D 1 uxxx₁ = TauCeti.wkpIterDeriv1D 3 3 le_rfl u := by
    rw [← hu₄_lo, TauCeti.wkpIterDeriv1D_lowerOrder, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero]
  have hlo_uxxx₁ : TauCeti.Wkp.lowerOrder 0 uxxx₁ = TauCeti.wkpDeriv1D 0 (h3Dxx1 u) := by
    apply TauCeti.wkpValue1D_injective 0
    rw [TauCeti.wkpValue1D_lowerOrder, hval_uxxx₁, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero]
  set g : RealHk 1 := (3 : ℝ) • wkpMulH1 (h3Dx1 u) (h3Dxx1 u) + wkpMulH1 (h3Low1 u) uxxx₁
  have hg : TauCeti.wkpValue1D 1 g =
      TauCeti.wkpIterDeriv1D 2 2 le_rfl (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)) := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_second_wkpMulH2_self_deriv, ← hlo_uxxx₁,
      wkpMulH1H0_lowerOrder, wkpMulH1H0_lowerOrder, ← lowerOrder_smul, ← lowerOrder_add,
      TauCeti.wkpValue1D_lowerOrder]
  rw [inner_wkpIterDeriv1D_freqProj_top (k := 2) (m := 2) hu le_rfl hg]
  have hdg : TauCeti.wkpDeriv1D 0 g =
      (3 : ℝ) • TauCeti.Wkp.lowerOrder 0 (wkpSqH1 (h3Dxx1 u)) +
        (4 : ℝ) • wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 uxxx₁) +
        wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 uxxx₁) := by
    have hswap : wkpMulH1H0 uxxx₁ (TauCeti.wkpDeriv1D 0 (h3Low1 u)) =
        wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 uxxx₁) := by
      rw [wkpDeriv1D_h3Low1, wkpMulH1H0_lowerOrder, wkpMulH1_comm, ← wkpMulH1H0_lowerOrder]
    have hsq : wkpMulH1H0 (h3Dxx1 u) (TauCeti.wkpDeriv1D 0 (h3Dx1 u)) =
        TauCeti.Wkp.lowerOrder 0 (wkpSqH1 (h3Dxx1 u)) := by
      rw [wkpDeriv1D_h3Dx1, wkpMulH1H0_lowerOrder, wkpMulH1_self]
    dsimp only [g]
    rw [map_add, map_smul, wkpDeriv1D_wkpMulH1, wkpDeriv1D_wkpMulH1, ← hlo_uxxx₁, hsq, hswap]
    module
  rw [← hval_uxxx₁, hdg, map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  have hcubic :
      ⟪TauCeti.wkpValue1D 1 uxxx₁,
        TauCeti.wkpValue1D 0 (TauCeti.Wkp.lowerOrder 0 (wkpSqH1 (h3Dxx1 u)))⟫_ℝ = 0 := by
    rw [TauCeti.wkpValue1D_lowerOrder, l2_inner_eq_integral]
    have hduxx : TauCeti.wkpValue1D 1 uxxx₁ = TauCeti.wkpIterDeriv1D 1 1 le_rfl (h3Dxx1 u) := by
      rw [hval_uxxx₁, TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
        TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [hduxx]
    have heq :
        ∫ x : ℝ, TauCeti.wkpIterDeriv1D 1 1 le_rfl (h3Dxx1 u) x *
            TauCeti.wkpValue1D 1 (wkpSqH1 (h3Dxx1 u)) x =
          ∫ x : ℝ, TauCeti.wkpValue1D 1 (h3Dxx1 u) x ^ 2 *
            TauCeti.wkpIterDeriv1D 1 1 le_rfl (h3Dxx1 u) x := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpSqH1 (h3Dxx1 u)),
        TauCeti.wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (h3Dxx1 u)] with x hsq hx
      rw [hsq, wkpEval1D_wkpSqH1, ← hx]
      ring
    rw [heq]
    exact integral_wkpValue1D_sq_mul_deriv_eq_zero (h3Dxx1 u)
  have hn_uxxx₁ : ‖TauCeti.wkpValue1D 1 uxxx₁‖ ≤ ‖u‖ := by
    rw [hval_uxxx₁]; exact TauCeti.norm_wkpIterDeriv1D_le 3 3 le_rfl u
  have hdu₂_inf : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 (h3Low2 u)) ≤ w1InftyNormH3 u := by
    rw [← TauCeti.lowerOrder_wkpDeriv1D 1 u]; exact lInftyNormHk_h3Dx1_le u
  have ht2 :
      |⟪TauCeti.wkpValue1D 1 uxxx₁,
        TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 uxxx₁))⟫_ℝ| ≤
        w1InftyNormH3 u * ‖u‖ ^ 2 := by
    have h1 := abs_inner_wkpMulH1H0_le (TauCeti.wkpValue1D 1 uxxx₁) (h3Dx1 u)
      (TauCeti.Wkp.lowerOrder 0 uxxx₁)
    rw [TauCeti.wkpValue1D_lowerOrder] at h1
    have hsq : ‖TauCeti.wkpValue1D 1 uxxx₁‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn_uxxx₁ 2
    have hprod := mul_le_mul (lInftyNormHk_h3Dx1_le u) hsq (sq_nonneg _) (w1InftyNormH3_nonneg u)
    nlinarith
  have ht3 :
      |⟪TauCeti.wkpValue1D 1 uxxx₁,
        TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 uxxx₁))⟫_ℝ| ≤
        (1 / 2 : ℝ) * w1InftyNormH3 u * ‖u‖ ^ 2 := by
    have h1 := abs_inner_advection_ibp_le (h3Low2 u) uxxx₁
    have hsq : ‖TauCeti.wkpValue1D 1 uxxx₁‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn_uxxx₁ 2
    have hprod := mul_le_mul hdu₂_inf hsq (sq_nonneg _) (w1InftyNormH3_nonneg u)
    nlinarith
  rw [hcubic, mul_zero, zero_add]
  have htri := abs_add_le
    ((4 : ℝ) * ⟪TauCeti.wkpValue1D 1 uxxx₁,
      TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 uxxx₁))⟫_ℝ)
    ⟪TauCeti.wkpValue1D 1 uxxx₁,
      TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 uxxx₁))⟫_ℝ
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)] at htri
  linarith

/-- Tame `H³(ℝ)` Galerkin energy inner-product bound for the projected velocity field
`freqProj R 2 3 (dpRhsU u ρ)`. -/
theorem abs_inner_galerkinRhsU_le_tame
    {R : ℝ} {u : RealHk 3} {ρ : RealHk 2}
    (hu : freqProj R 3 3 u = u) :
    |⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (dpRhsU u ρ))⟫_ℝ| ≤
      90 * (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) * (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hW_le : w1InftyNormH3 u ≤ M := le_add_of_nonneg_right (lInftyNormHk_nonneg _ ρ)
  have hR_le : lInftyNormHk (Nat.le_succ 1) ρ ≤ M := le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
  have hsplit : freqProj R 2 3 (dpRhsU u ρ) =
      -(freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u))) +
        freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u)) +
        freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)) := by
    rw [dpRhsU_def, map_add, map_add, map_neg]
  rw [hsplit, map_add, map_add, map_neg, inner_add_right, inner_add_right, inner_neg_right]
  have hadv :
      |⟪hkEmbed 3 u,
        hkEmbed 3 (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ| ≤
        (23 / 2 : ℝ) * M * ‖u‖ ^ 2 := by
    rw [inner_hkEmbed, Fin.sum_univ_four]
    have hlow := abs_inner_advectionU_low_le hu
    have htop := abs_inner_advectionU_top_le hu
    have htri := abs_add_four_le
      ⟪TauCeti.wkpIterDeriv1D 0 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 0 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ
      ⟪TauCeti.wkpIterDeriv1D 1 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 1 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ
      ⟪TauCeti.wkpIterDeriv1D 2 3 (by omega) u,
        TauCeti.wkpIterDeriv1D 2 3 (by omega)
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ
      ⟪TauCeti.wkpIterDeriv1D 3 3 le_rfl u,
        TauCeti.wkpIterDeriv1D 3 3 le_rfl
          (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ
    have hle_M : (23 / 2 : ℝ) * w1InftyNormH3 u * ‖u‖ ^ 2 ≤ (23 / 2 : ℝ) * M * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le (by positivity)) (sq_nonneg _)
    exact htri.trans (by linarith)
  have hF :
      |⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u)))⟫_ℝ| ≤
        60 * M * ‖u‖ ^ 2 := by
    rw [freqProj_lowerOrder]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(hkEmbed 3).norm_map, (hkEmbed 3).norm_map]
    have h1 : ‖freqProj R 3 3 (dpNonlinF u)‖ ≤ 60 * M * ‖u‖ :=
      (norm_freqProj_le R 3 (dpNonlinF u)).trans
        ((norm_dpNonlinF_le_tame u).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le (by positivity))
            (norm_nonneg u)))
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
    nlinarith
  have hE :
      |⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)))⟫_ℝ| ≤
        15 * M * (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
    rw [freqProj_lowerOrder]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [(hkEmbed 3).norm_map, (hkEmbed 3).norm_map]
    have h1 : ‖freqProj R 3 3 (dpNonlinE ρ)‖ ≤ 30 * M * ‖ρ‖ :=
      (norm_freqProj_le R 3 (dpNonlinE ρ)).trans
        ((norm_dpNonlinE_le_tame ρ).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le (by positivity))
            (norm_nonneg ρ)))
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
    nlinarith [sq_nonneg (‖u‖ - ‖ρ‖)]
  have htri := abs_add_three_le
    (-⟪hkEmbed 3 u,
      hkEmbed 3 (freqProj R 2 3 (wkpMulH2 (h3Low2 u) (TauCeti.wkpDeriv1D 2 u)))⟫_ℝ)
    ⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u)))⟫_ℝ
    ⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ)))⟫_ℝ
  rw [abs_neg] at htri
  have hMu : 0 ≤ M * ‖u‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  have hMρ : 0 ≤ M * ‖ρ‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  linarith

/-! ### 4. Tame Density Energy Bound (`dpRhsRho`) -/

private lemma wkpDeriv1D_dpRhsRho (u : RealHk 3) (ρ : RealHk 2) :
    TauCeti.wkpDeriv1D 0 (dpRhsRho u ρ) =
      -(3 : ℝ) • wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ)) -
        wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)) -
        (2 : ℝ) • wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ)
          (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)) := by
  have hdρ₁ : TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ) =
      TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ) :=
    (TauCeti.lowerOrder_wkpDeriv1D 0 ρ).symm
  have hswap : wkpMulH1H0 (TauCeti.wkpDeriv1D 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Low1 u)) =
      wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ)) := by
    rw [wkpDeriv1D_h3Low1, wkpMulH1H0_lowerOrder, wkpMulH1_comm, ← wkpMulH1H0_lowerOrder]
  rw [dpRhsRho_def, map_sub, map_neg, map_smul, wkpDeriv1D_wkpMulH1, wkpDeriv1D_wkpMulH1,
    hswap, hdρ₁, wkpDeriv1D_h3Dx1]
  module

private lemma abs_inner_galerkinRhsRho_low_le {R : ℝ} {u : RealHk 3} {ρ : RealHk 2}
    (hρ : freqProj R 2 2 ρ = ρ) :
    |⟪TauCeti.wkpIterDeriv1D 0 2 (by omega) ρ,
        TauCeti.wkpIterDeriv1D 0 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| +
      |⟪TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ,
        TauCeti.wkpIterDeriv1D 1 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
      (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) * (‖u‖ ^ 2 + 8 * ‖ρ‖ ^ 2) := by
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hlu₁ : lInftyNormHk le_rfl (h3Low1 u) ≤ M :=
    (lInftyNormHk_h3Low1_le u).trans (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))
  have hlux₁ : lInftyNormHk le_rfl (h3Dx1 u) ≤ M :=
    (lInftyNormHk_h3Dx1_le u).trans (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))
  have hlρ₁ : lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 ρ) ≤ M := by
    rw [lInftyNormHk_lowerOrder]; exact le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
  have hnρ0 : ‖TauCeti.wkpIterDeriv1D 0 2 (by omega) ρ‖ ≤ ‖ρ‖ :=
    TauCeti.norm_wkpIterDeriv1D_le 0 2 (by omega) ρ
  have hnρ1 : ‖TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ‖ ≤ ‖ρ‖ :=
    TauCeti.norm_wkpIterDeriv1D_le 1 2 (by omega) ρ
  have hρ₁_n : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 ρ)‖ ≤ ‖ρ‖ := by
    rw [TauCeti.wkpValue1D_lowerOrder, ← TauCeti.wkpIterDeriv1D_zero 2 (by omega)]; exact hnρ0
  have hρx₁_n : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 ρ)‖ ≤ ‖ρ‖ := by
    have : TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 ρ) =
        TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [this]; exact hnρ1
  have hρxx_n : ‖TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))‖ ≤ ‖ρ‖ := by
    have : TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)) =
        TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_succ_apply,
        TauCeti.wkpIterDeriv1D_zero]
    rw [this]; exact TauCeti.norm_wkpIterDeriv1D_le 2 2 le_rfl ρ
  have hj0 :
      |⟪TauCeti.wkpIterDeriv1D 0 2 (by omega) ρ,
        TauCeti.wkpIterDeriv1D 0 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
        3 * M * ‖ρ‖ ^ 2 := by
    rw [inner_wkpIterDeriv1D_freqProj (by omega) (by omega) (by omega) hρ]
    have hrhs : TauCeti.wkpIterDeriv1D 0 1 (by omega) (dpRhsRho u ρ) =
        -TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (TauCeti.wkpDeriv1D 1 ρ)) -
          (2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 1 ρ)) := by
      rw [TauCeti.wkpIterDeriv1D_zero, dpRhsRho_def, map_sub, map_neg, map_smul]
    rw [hrhs]
    have ha : ‖TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (TauCeti.wkpDeriv1D 1 ρ))‖ ≤ M * ‖ρ‖ :=
      (norm_wkpValue1D_wkpMulH1_le _ _).trans (mul_le_mul hlu₁ hρx₁_n (norm_nonneg _) hM)
    have hb : ‖TauCeti.wkpValue1D 1 (wkpMulH1 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 1 ρ))‖ ≤ M * ‖ρ‖ :=
      (norm_wkpValue1D_wkpMulH1_le _ _).trans (mul_le_mul hlux₁ hρ₁_n (norm_nonneg _) hM)
    have hnorm : ‖-TauCeti.wkpValue1D 1 (wkpMulH1 (h3Low1 u) (TauCeti.wkpDeriv1D 1 ρ)) -
        (2 : ℝ) • TauCeti.wkpValue1D 1 (wkpMulH1 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 1 ρ))‖ ≤
        3 * M * ‖ρ‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hnρ0 hnorm (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have hj1 :
      |⟪TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ,
        TauCeti.wkpIterDeriv1D 1 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
        M * (‖u‖ ^ 2 + 5 * ‖ρ‖ ^ 2) := by
    rw [inner_wkpIterDeriv1D_freqProj (by omega) le_rfl (by omega) hρ]
    have hrhs : TauCeti.wkpIterDeriv1D 1 1 le_rfl (dpRhsRho u ρ) =
        (-(3 : ℝ)) • TauCeti.wkpValue1D 0
            (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ))) -
          TauCeti.wkpValue1D 0
            (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))) -
          (2 : ℝ) • TauCeti.wkpValue1D 0
            (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u))) := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero,
        wkpDeriv1D_dpRhsRho, map_sub, map_sub, map_smul, map_smul]
    rw [hrhs]
    have ha : ‖TauCeti.wkpValue1D 0
        (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ)))‖ ≤ M * ‖ρ‖ := by
      refine (norm_wkpValue1D_wkpMulH1H0_le _ _).trans ?_
      rw [TauCeti.wkpValue1D_lowerOrder]
      exact mul_le_mul hlux₁ hρx₁_n (norm_nonneg _) hM
    have hb : ‖TauCeti.wkpValue1D 0
        (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)))‖ ≤ M * ‖ρ‖ :=
      (norm_wkpValue1D_wkpMulH1H0_le _ _).trans (mul_le_mul hlu₁ hρxx_n (norm_nonneg _) hM)
    have hc : ‖TauCeti.wkpValue1D 0
        (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)))‖ ≤
        M * ‖u‖ := by
      refine (norm_wkpValue1D_wkpMulH1H0_le _ _).trans ?_
      rw [TauCeti.wkpValue1D_lowerOrder]
      exact mul_le_mul hlρ₁ (norm_wkpValue1D_h3Dxx1_le u) (norm_nonneg _) hM
    have hnorm :
        ‖(-(3 : ℝ)) • TauCeti.wkpValue1D 0
              (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ))) -
            TauCeti.wkpValue1D 0
              (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))) -
            (2 : ℝ) • TauCeti.wkpValue1D 0
              (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u)))‖ ≤
          4 * M * ‖ρ‖ + 2 * M * ‖u‖ := by
      have h1 := norm_sub_le
        ((-(3 : ℝ)) • TauCeti.wkpValue1D 0
            (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ))) -
          TauCeti.wkpValue1D 0
            (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))))
        ((2 : ℝ) • TauCeti.wkpValue1D 0
          (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.Wkp.lowerOrder 0 (h3Dxx1 u))))
      have h2 := norm_sub_le
        ((-(3 : ℝ)) • TauCeti.wkpValue1D 0
          (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ))))
        (TauCeti.wkpValue1D 0
          (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ))))
      rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h1
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3)] at h2
      linarith
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hmul := mul_le_mul hnρ1 hnorm (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖u‖ - ‖ρ‖)]
  linarith

private lemma wkpDeriv1D_galerkinRhsRho_top_g (u : RealHk 3) (ρ : RealHk 2) (ρxx₁ : RealHk 1)
    (hlo : TauCeti.Wkp.lowerOrder 0 ρxx₁ = TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ)) :
    TauCeti.wkpDeriv1D 0
        (-(3 : ℝ) • wkpMulH1 (h3Dx1 u) (TauCeti.wkpDeriv1D 1 ρ) -
          wkpMulH1 (h3Low1 u) ρxx₁ -
          (2 : ℝ) • wkpMulH1 (h3Dxx1 u) (TauCeti.Wkp.lowerOrder 1 ρ)) =
      -wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 ρxx₁) -
        (4 : ℝ) • wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 ρxx₁) -
        (5 : ℝ) • TauCeti.Wkp.lowerOrder 0 (wkpMulH1 (h3Dxx1 u) (TauCeti.wkpDeriv1D 1 ρ)) -
        (2 : ℝ) • wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)) := by
  have hdρ₁ : TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ) =
      TauCeti.Wkp.lowerOrder 0 (TauCeti.wkpDeriv1D 1 ρ) :=
    (TauCeti.lowerOrder_wkpDeriv1D 0 ρ).symm
  have hs1 : wkpMulH1H0 (TauCeti.wkpDeriv1D 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Dx1 u)) =
      TauCeti.Wkp.lowerOrder 0 (wkpMulH1 (h3Dxx1 u) (TauCeti.wkpDeriv1D 1 ρ)) := by
    rw [wkpDeriv1D_h3Dx1, wkpMulH1H0_lowerOrder, wkpMulH1_comm]
  have hs2 : wkpMulH1H0 ρxx₁ (TauCeti.wkpDeriv1D 0 (h3Low1 u)) =
      wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 ρxx₁) := by
    rw [wkpDeriv1D_h3Low1, wkpMulH1H0_lowerOrder, wkpMulH1_comm, ← wkpMulH1H0_lowerOrder]
  have hs3 : wkpMulH1H0 (h3Dxx1 u) (TauCeti.wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 1 ρ)) =
      TauCeti.Wkp.lowerOrder 0 (wkpMulH1 (h3Dxx1 u) (TauCeti.wkpDeriv1D 1 ρ)) := by
    rw [hdρ₁, wkpMulH1H0_lowerOrder]
  rw [map_sub, map_sub, map_smul, map_smul, wkpDeriv1D_wkpMulH1, wkpDeriv1D_wkpMulH1,
    wkpDeriv1D_wkpMulH1, ← hlo, hs1, hs2, hs3]
  module

private lemma abs_sub_four_le (a b c d : ℝ) :
    |-a - 4 * b - 5 * c - 2 * d| ≤ |a| + 4 * |b| + 5 * |c| + 2 * |d| := by
  have h1 := abs_sub (-a - 4 * b - 5 * c) (2 * d)
  have h2 := abs_sub (-a - 4 * b) (5 * c)
  have h3 := abs_sub (-a) (4 * b)
  rw [abs_neg] at h3
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at h1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5)] at h2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4)] at h3
  linarith

private lemma abs_inner_galerkinRhsRho_top_le {R : ℝ} {u : RealHk 3} {ρ : RealHk 2}
    (hρ : freqProj R 2 2 ρ = ρ) :
    |⟪TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ,
      TauCeti.wkpIterDeriv1D 2 2 le_rfl (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
      (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) *
        (5 * ‖u‖ ^ 2 + 17 * ‖ρ‖ ^ 2) := by
  set ρ₃ : RealHk 3 := freqProj R 2 3 ρ
  have hρ₃_lo : TauCeti.Wkp.lowerOrder 2 ρ₃ = ρ := by
    dsimp only [ρ₃]; rw [lowerOrder_freqProj, hρ]
  set ρxx₁ : RealHk 1 := TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 ρ₃)
  have hval_ρxx₁ : TauCeti.wkpValue1D 1 ρxx₁ = TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ := by
    rw [← hρ₃_lo, TauCeti.wkpIterDeriv1D_lowerOrder, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
  have hlo_ρxx₁ : TauCeti.Wkp.lowerOrder 0 ρxx₁ =
    TauCeti.wkpDeriv1D 0 (TauCeti.wkpDeriv1D 1 ρ) := by
    apply TauCeti.wkpValue1D_injective 0
    rw [TauCeti.wkpValue1D_lowerOrder, hval_ρxx₁, TauCeti.wkpIterDeriv1D_succ_apply,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
  set g : RealHk 1 :=
    -(3 : ℝ) • wkpMulH1 (h3Dx1 u) (TauCeti.wkpDeriv1D 1 ρ) - wkpMulH1 (h3Low1 u) ρxx₁ -
      (2 : ℝ) • wkpMulH1 (h3Dxx1 u) (TauCeti.Wkp.lowerOrder 1 ρ)
  have hg : TauCeti.wkpValue1D 1 g = TauCeti.wkpIterDeriv1D 1 1 le_rfl (dpRhsRho u ρ) := by
    rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero, wkpDeriv1D_dpRhsRho,
      ← hlo_ρxx₁, wkpMulH1H0_lowerOrder, wkpMulH1H0_lowerOrder, wkpMulH1H0_lowerOrder,
      wkpMulH1_comm (TauCeti.Wkp.lowerOrder 1 ρ) (h3Dxx1 u), ← lowerOrder_smul, ← lowerOrder_smul,
      ← lowerOrder_sub, ← lowerOrder_sub, TauCeti.wkpValue1D_lowerOrder]
  rw [inner_wkpIterDeriv1D_freqProj_top (k := 1) (m := 1) hρ le_rfl hg]
  rw [← hval_ρxx₁, wkpDeriv1D_galerkinRhsRho_top_g u ρ ρxx₁ hlo_ρxx₁,
    map_sub, map_sub, map_sub, map_neg, map_smul, map_smul, map_smul,
    inner_sub_right, inner_sub_right, inner_sub_right, inner_neg_right,
    inner_smul_right, inner_smul_right, inner_smul_right]
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  have hn_ρxx₁ : ‖TauCeti.wkpValue1D 1 ρxx₁‖ ≤ ‖ρ‖ := by
    rw [hval_ρxx₁]; exact TauCeti.norm_wkpIterDeriv1D_le 2 2 le_rfl ρ
  have hlux₁ : lInftyNormHk le_rfl (h3Dx1 u) ≤ M :=
    (lInftyNormHk_h3Dx1_le u).trans (le_add_of_nonneg_right (lInftyNormHk_nonneg _ _))
  have hdu₂_inf : lInftyNormHk le_rfl (TauCeti.wkpDeriv1D 1 (h3Low2 u)) ≤ M := by
    rw [← TauCeti.lowerOrder_wkpDeriv1D 1 u]; exact hlux₁
  have hlρ₁ : lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 ρ) ≤ M := by
    rw [lInftyNormHk_lowerOrder]; exact le_add_of_nonneg_left (w1InftyNormH3_nonneg u)
  have ht1 :
      |⟪TauCeti.wkpValue1D 1 ρxx₁,
        TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 ρxx₁))⟫_ℝ| ≤
        (1 / 2 : ℝ) * M * ‖ρ‖ ^ 2 := by
    have h1 := abs_inner_advection_ibp_le (h3Low2 u) ρxx₁
    have hsq : ‖TauCeti.wkpValue1D 1 ρxx₁‖ ^ 2 ≤ ‖ρ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn_ρxx₁ 2
    have hprod := mul_le_mul hdu₂_inf hsq (sq_nonneg _) hM
    linarith
  have ht2 :
      |⟪TauCeti.wkpValue1D 1 ρxx₁,
        TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 ρxx₁))⟫_ℝ| ≤
        M * ‖ρ‖ ^ 2 := by
    have h1 := abs_inner_wkpMulH1H0_le (TauCeti.wkpValue1D 1 ρxx₁) (h3Dx1 u)
      (TauCeti.Wkp.lowerOrder 0 ρxx₁)
    rw [TauCeti.wkpValue1D_lowerOrder] at h1
    have hsq : ‖TauCeti.wkpValue1D 1 ρxx₁‖ ^ 2 ≤ ‖ρ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn_ρxx₁ 2
    have hprod := mul_le_mul hlux₁ hsq (sq_nonneg _) hM
    nlinarith
  have ht3 :
      |⟪TauCeti.wkpValue1D 1 ρxx₁,
        TauCeti.wkpValue1D 0
          (TauCeti.Wkp.lowerOrder 0 (wkpMulH1 (h3Dxx1 u) (TauCeti.wkpDeriv1D 1 ρ)))⟫_ℝ| ≤
        (3 / 4 : ℝ) * M * ‖u‖ ^ 2 + (9 / 4 : ℝ) * M * ‖ρ‖ ^ 2 := by
    rw [TauCeti.wkpValue1D_lowerOrder]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hgn := norm_wkpValue1D_wkpMulH1_uxx_rhox_le u ρ
    have hmul := mul_le_mul hn_ρxx₁ hgn (norm_nonneg _) (norm_nonneg _)
    have ham : M * (‖ρ‖ * ‖u‖) ≤ M * ((‖u‖ ^ 2 + ‖ρ‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖ - ‖ρ‖)]) hM
    linarith
  have ht4 :
      |⟪TauCeti.wkpValue1D 1 ρxx₁,
        TauCeti.wkpValue1D 0
          (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)))⟫_ℝ| ≤
        (1 / 2 : ℝ) * M * (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
    have h1 := abs_inner_wkpMulH1H0_le (TauCeti.wkpValue1D 1 ρxx₁)
      (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u))
    have h2 : lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 ρ) * ‖TauCeti.wkpValue1D 1 ρxx₁‖ *
        ‖TauCeti.wkpValue1D 0 (TauCeti.wkpDeriv1D 0 (h3Dxx1 u))‖ ≤ M * ‖ρ‖ * ‖u‖ := by
      have ha : lInftyNormHk le_rfl (TauCeti.Wkp.lowerOrder 1 ρ) * ‖TauCeti.wkpValue1D 1 ρxx₁‖ ≤
          M * ‖ρ‖ :=
        mul_le_mul hlρ₁ hn_ρxx₁ (norm_nonneg _) hM
      exact mul_le_mul ha (norm_wkpValue1D_h3Dxxx_le u) (norm_nonneg _)
        (mul_nonneg hM (norm_nonneg ρ))
    have ham : M * ‖ρ‖ * ‖u‖ ≤ (1 / 2 : ℝ) * M * (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
      have hsq : 2 * (‖ρ‖ * ‖u‖) ≤ ‖u‖ ^ 2 + ‖ρ‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖ρ‖)]
      have hm := mul_le_mul_of_nonneg_left hsq hM
      linarith
    linarith
  have htri := abs_sub_four_le
    ⟪TauCeti.wkpValue1D 1 ρxx₁,
      TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Low1 u) (TauCeti.wkpDeriv1D 0 ρxx₁))⟫_ℝ
    ⟪TauCeti.wkpValue1D 1 ρxx₁,
      TauCeti.wkpValue1D 0 (wkpMulH1H0 (h3Dx1 u) (TauCeti.Wkp.lowerOrder 0 ρxx₁))⟫_ℝ
    ⟪TauCeti.wkpValue1D 1 ρxx₁,
      TauCeti.wkpValue1D 0
        (TauCeti.Wkp.lowerOrder 0 (wkpMulH1 (h3Dxx1 u) (TauCeti.wkpDeriv1D 1 ρ)))⟫_ℝ
    ⟪TauCeti.wkpValue1D 1 ρxx₁,
      TauCeti.wkpValue1D 0
        (wkpMulH1H0 (TauCeti.Wkp.lowerOrder 1 ρ) (TauCeti.wkpDeriv1D 0 (h3Dxx1 u)))⟫_ℝ
  have hMu : 0 ≤ M * ‖u‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  have hMρ : 0 ≤ M * ‖ρ‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  linarith

/-- Tame `H²(ℝ)` Galerkin energy inner-product bound for the projected density field
`freqProj R 1 2 (dpRhsRho u ρ)`. -/
theorem abs_inner_galerkinRhsRho_le_tame
    {R : ℝ} {u : RealHk 3} {ρ : RealHk 2}
    (hρ : freqProj R 2 2 ρ = ρ) :
    |⟪hkEmbed 2 ρ, hkEmbed 2 (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
      30 * (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) * (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
  set M : ℝ := w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ
  have hM : 0 ≤ M := add_nonneg (w1InftyNormH3_nonneg u) (lInftyNormHk_nonneg _ ρ)
  rw [inner_hkEmbed, Fin.sum_univ_three]
  have hlow := abs_inner_galerkinRhsRho_low_le (u := u) hρ
  have htop := abs_inner_galerkinRhsRho_top_le (u := u) hρ
  have htri := abs_add_three_le
    ⟪TauCeti.wkpIterDeriv1D 0 2 (by omega) ρ,
      TauCeti.wkpIterDeriv1D 0 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ
    ⟪TauCeti.wkpIterDeriv1D 1 2 (by omega) ρ,
      TauCeti.wkpIterDeriv1D 1 2 (by omega) (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ
    ⟪TauCeti.wkpIterDeriv1D 2 2 le_rfl ρ,
      TauCeti.wkpIterDeriv1D 2 2 le_rfl (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ
  have hMu : 0 ≤ M * ‖u‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  have hMρ : 0 ≤ M * ‖ρ‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  exact htri.trans (by linarith)

/-! ### 5. Combined Tame `H³ × H²` Galerkin Energy Estimate -/

/-- Explicit tame `H³(ℝ) × H²(ℝ)` Galerkin energy constant (`120`). -/
def tameEnergyConst : ℝ := 120

/-- Defining formula for `tameEnergyConst`. -/
theorem tameEnergyConst_def : tameEnergyConst = 120 := by
  simp only [tameEnergyConst]

/-- Combined tame `H³(ℝ) × H²(ℝ)` Galerkin energy inner-product estimate for the band-limited
two-component Degasperis–Procesi vector field. -/
theorem abs_inner_galerkinRhs_le_tame
    {R : ℝ} {u : RealHk 3} {ρ : RealHk 2}
    (hu : freqProj R 3 3 u = u) (hρ : freqProj R 2 2 ρ = ρ) :
    |⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (dpRhsU u ρ))⟫_ℝ +
      ⟪hkEmbed 2 ρ, hkEmbed 2 (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ| ≤
      tameEnergyConst * (w1InftyNormH3 u + lInftyNormHk (Nat.le_succ 1) ρ) *
        (‖u‖ ^ 2 + ‖ρ‖ ^ 2) := by
  rw [tameEnergyConst_def]
  have hU := abs_inner_galerkinRhsU_le_tame (ρ := ρ) hu
  have hR := abs_inner_galerkinRhsRho_le_tame (u := u) hρ
  have htri := abs_add_le
    ⟪hkEmbed 3 u, hkEmbed 3 (freqProj R 2 3 (dpRhsU u ρ))⟫_ℝ
    ⟪hkEmbed 2 ρ, hkEmbed 2 (freqProj R 1 2 (dpRhsRho u ρ))⟫_ℝ
  linarith

end PaperLib.PDE.TwoComponentDP
