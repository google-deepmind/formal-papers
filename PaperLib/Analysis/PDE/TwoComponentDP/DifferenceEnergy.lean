/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SpectralProjection
public import PaperLib.Analysis.PDE.TwoComponentDP.NonlinearBounds

import PaperLib.Analysis.ODE.ConstantGronwall
import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Component Degasperis–Procesi System: Two-Sided Difference Energy and Integral Uniqueness

Two-sided `H¹(ℝ) × L²(ℝ)` difference-energy estimates, band-limited Galerkin difference bounds,
a two-sided vector-valued Grönwall inequality, and two-sided uniqueness for bounded `H¹(ℝ) × L²(ℝ)`
integral solutions of the two-component Degasperis–Procesi system, all proved under standard Lean
axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.DiffEnergySpace`, `PaperLib.PDE.TwoComponentDP.diffStateVec`,
  `PaperLib.PDE.TwoComponentDP.diffStateDerivVec`: the `H¹(ℝ) × L²(ℝ)` difference-energy Hilbert
  space `ℓ²(Fin 3, L²(ℝ))` and its state/derivative embeddings with algebraic and norm APIs.
* `PaperLib.PDE.TwoComponentDP.diffEnergyConst`,
  `PaperLib.PDE.TwoComponentDP.abs_inner_diffStateDeriv_le`: two-sided `H¹(ℝ) × L²(ℝ)`
  difference-energy inner-product bound `|⟪Z, Z'⟫_ℝ| ≤ diffEnergyConst * M * ‖Z‖ ^ 2`.
* `PaperLib.PDE.TwoComponentDP.galerkinStateDerivVec`,
  `PaperLib.PDE.TwoComponentDP.galerkinRemConst`,
  `PaperLib.PDE.TwoComponentDP.abs_inner_galerkinStateDeriv_le`: two-sided Galerkin difference
  inner-product bound for band-limited states at cutoffs `0 < R₁ ≤ R₂`.
* `PaperLib.PDE.TwoComponentDP.norm_le_exp_mul_add_twoSided`: two-sided inner-product Grönwall
  inequality on `[a, b]` centered at any `t₀ ∈ [a, b]`.
* `PaperLib.PDE.TwoComponentDP.eqOn_of_integral_solution_Icc`: two-sided uniqueness of bounded
  `H³(ℝ) × H²(ℝ)` curves continuous in `H²(ℝ) × H¹(ℝ)` satisfying the `H¹(ℝ) × L²(ℝ)` integral
  equations on `[a, b]` with matching values at `t₀ ∈ [a, b]`.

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

/-! ### 1. Difference-Energy Space and Basic API -/

/-- The `H¹(ℝ) × L²(ℝ)` difference-energy Hilbert space `ℓ²(Fin 3, L²(ℝ))`, encoding the triple
`(w, ∂_x w, η)`. -/
abbrev DiffEnergySpace : Type :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume : Measure ℝ))

private def diffEnergyEquiv : DiffEnergySpace ≃L[ℝ] (Fin 3 → Lp ℝ 2 (volume : Measure ℝ)) :=
  PiLp.continuousLinearEquiv 2 ℝ _

private def mkDiffEnergy (v₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) : DiffEnergySpace :=
  diffEnergyEquiv.symm ![v₀, v₁, v₂]

private lemma mkDiffEnergy_ofLp (v₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    (mkDiffEnergy v₀ v₁ v₂).ofLp = ![v₀, v₁, v₂] := rfl

private lemma lowerOrder_zero (k : ℕ) : TauCeti.Wkp.lowerOrder k (0 : RealHk (k + 1)) = 0 := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]

private lemma lowerOrder_sub (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u - v) =
      TauCeti.Wkp.lowerOrder k u - TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_add (k : ℕ) (u v : RealHk (k + 1)) :
    TauCeti.Wkp.lowerOrder k (u + v) =
      TauCeti.Wkp.lowerOrder k u + TauCeti.Wkp.lowerOrder k v := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_add, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

/-- Embedding of a difference state `(w, η) ∈ H³(ℝ) × H²(ℝ)` into `DiffEnergySpace` as the triple
`(w, ∂_x w, η) ∈ (L²(ℝ))³`. -/
def diffStateVec (w : RealHk 3) (η : RealHk 2) : DiffEnergySpace :=
  mkDiffEnergy
    (TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w))
    (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)))
    (TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η))

/-- Coordinate `0` of `diffStateVec w η` is the `L²(ℝ)` value of `w`. -/
@[simp]
theorem diffStateVec_ofLp_zero (w : RealHk 3) (η : RealHk 2) :
    (diffStateVec w η).ofLp 0 = TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w) := by
  simp only [diffStateVec, mkDiffEnergy_ofLp, Matrix.cons_val_zero]

/-- Coordinate `1` of `diffStateVec w η` is the `L²(ℝ)` value of `∂_x w`. -/
@[simp]
theorem diffStateVec_ofLp_one (w : RealHk 3) (η : RealHk 2) :
    (diffStateVec w η).ofLp 1 =
      TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)) := by
  simp only [diffStateVec, mkDiffEnergy_ofLp, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Coordinate `2` of `diffStateVec w η` is the `L²(ℝ)` value of `η`. -/
@[simp]
theorem diffStateVec_ofLp_two (w : RealHk 3) (η : RealHk 2) :
    (diffStateVec w η).ofLp 2 = TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η) := by
  simp only [diffStateVec, mkDiffEnergy_ofLp]
  rfl

/-- `diffStateVec` vanishes at `(0, 0)`. -/
@[simp]
theorem diffStateVec_zero : diffStateVec 0 0 = 0 := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp [lowerOrder_zero]
  · simp [lowerOrder_zero]
  · simp [lowerOrder_zero]

/-- Additivity of `diffStateVec` in `(w, η)`. -/
theorem diffStateVec_add (w₁ w₂ : RealHk 3) (η₁ η₂ : RealHk 2) :
    diffStateVec (w₁ + w₂) (η₁ + η₂) = diffStateVec w₁ η₁ + diffStateVec w₂ η₂ := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (diffStateVec (w₁ + w₂) (η₁ + η₂)).ofLp 0 =
      (diffStateVec w₁ η₁).ofLp 0 + (diffStateVec w₂ η₂).ofLp 0
    rw [diffStateVec_ofLp_zero, diffStateVec_ofLp_zero, diffStateVec_ofLp_zero, lowerOrder_add,
      map_add]
  · change (diffStateVec (w₁ + w₂) (η₁ + η₂)).ofLp 1 =
      (diffStateVec w₁ η₁).ofLp 1 + (diffStateVec w₂ η₂).ofLp 1
    rw [diffStateVec_ofLp_one, diffStateVec_ofLp_one, diffStateVec_ofLp_one, lowerOrder_add,
      map_add, map_add]
  · change (diffStateVec (w₁ + w₂) (η₁ + η₂)).ofLp 2 =
      (diffStateVec w₁ η₁).ofLp 2 + (diffStateVec w₂ η₂).ofLp 2
    rw [diffStateVec_ofLp_two, diffStateVec_ofLp_two, diffStateVec_ofLp_two, lowerOrder_add,
      map_add]

/-- Subtractivity of `diffStateVec` in `(w, η)`. -/
theorem diffStateVec_sub (w₁ w₂ : RealHk 3) (η₁ η₂ : RealHk 2) :
    diffStateVec (w₁ - w₂) (η₁ - η₂) = diffStateVec w₁ η₁ - diffStateVec w₂ η₂ := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (diffStateVec (w₁ - w₂) (η₁ - η₂)).ofLp 0 =
      (diffStateVec w₁ η₁).ofLp 0 - (diffStateVec w₂ η₂).ofLp 0
    rw [diffStateVec_ofLp_zero, diffStateVec_ofLp_zero, diffStateVec_ofLp_zero, lowerOrder_sub,
      map_sub]
  · change (diffStateVec (w₁ - w₂) (η₁ - η₂)).ofLp 1 =
      (diffStateVec w₁ η₁).ofLp 1 - (diffStateVec w₂ η₂).ofLp 1
    rw [diffStateVec_ofLp_one, diffStateVec_ofLp_one, diffStateVec_ofLp_one, lowerOrder_sub,
      map_sub, map_sub]
  · change (diffStateVec (w₁ - w₂) (η₁ - η₂)).ofLp 2 =
      (diffStateVec w₁ η₁).ofLp 2 - (diffStateVec w₂ η₂).ofLp 2
    rw [diffStateVec_ofLp_two, diffStateVec_ofLp_two, diffStateVec_ofLp_two, lowerOrder_sub,
      map_sub]

/-- Exact squared-norm identity identifying `‖diffStateVec w η‖²` with
`‖w‖_{H¹}² + ‖η‖_{L²}²`. -/
theorem norm_sq_diffStateVec (w : RealHk 3) (η : RealHk 2) :
    ‖diffStateVec w η‖ ^ 2 =
      ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ^ 2 +
        ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, diffStateVec_ofLp_zero, diffStateVec_ofLp_one,
    diffStateVec_ofLp_two]
  have hw : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ^ 2 =
      ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖ ^ 2 +
        ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w))‖ ^ 2 := by
    rw [TauCeti.norm_sq_wkp_eq_sum_iterDeriv1D 1, Fin.sum_univ_two]
    dsimp only [Fin.val_zero, Fin.val_one]
    rw [TauCeti.wkpIterDeriv1D_zero, TauCeti.wkpValue1D_lowerOrder 1,
      TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero,
      ← TauCeti.lowerOrder_wkpDeriv1D 0 (TauCeti.Wkp.lowerOrder 2 w),
      TauCeti.wkpValue1D_lowerOrder 0]
  have hη : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ^ 2 =
      ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η)‖ ^ 2 := by
    rw [← TauCeti.wkpValue1D_lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η),
      ← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]
  rw [hw, hη]

/-- Control of the `H¹(ℝ)` norm of `w` by `‖diffStateVec w η‖`. -/
theorem norm_lowerOrder_w_le_diffStateVec (w : RealHk 3) (η : RealHk 2) :
    ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖diffStateVec w η‖ := by
  have hsq : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ^ 2 ≤
      ‖diffStateVec w η‖ ^ 2 := by
    rw [norm_sq_diffStateVec]
    linarith [sq_nonneg ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖]
  nlinarith [norm_nonneg (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)),
    norm_nonneg (diffStateVec w η)]

/-- Control of the `L²(ℝ)` norm of `η` by `‖diffStateVec w η‖`. -/
theorem norm_lowerOrder_eta_le_diffStateVec (w : RealHk 3) (η : RealHk 2) :
    ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖diffStateVec w η‖ := by
  have hsq : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ^ 2 ≤
      ‖diffStateVec w η‖ ^ 2 := by
    rw [norm_sq_diffStateVec]
    linarith [sq_nonneg ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖]
  nlinarith [norm_nonneg (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)),
    norm_nonneg (diffStateVec w η)]

/-- Upper bound `‖diffStateVec w η‖ ≤ ‖w‖_{H³} + ‖η‖_{H²}`. -/
theorem norm_diffStateVec_le (w : RealHk 3) (η : RealHk 2) :
    ‖diffStateVec w η‖ ≤ ‖w‖ + ‖η‖ := by
  have hw : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖w‖ :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans (TauCeti.Wkp.norm_lowerOrder_le 2 w)
  have hη : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖η‖ :=
    (TauCeti.Wkp.norm_lowerOrder_le 0 _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 η)
  have hsq : ‖diffStateVec w η‖ ^ 2 ≤ (‖w‖ + ‖η‖) ^ 2 := by
    rw [norm_sq_diffStateVec]
    have hw2 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 w)‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw 2
    have hη2 : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 η)‖ ^ 2 ≤ ‖η‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hη 2
    nlinarith [norm_nonneg w, norm_nonneg η]
  nlinarith [norm_nonneg (diffStateVec w η), norm_nonneg w, norm_nonneg η]

/-- Time-derivative difference vector `(dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂, ∂_x (...),
dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂)` in `DiffEnergySpace`. -/
def diffStateDerivVec (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) : DiffEnergySpace :=
  mkDiffEnergy
    (TauCeti.wkpValue1D 2 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂))
    (TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂)))
    (TauCeti.wkpValue1D 1 (dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂))

/-- Coordinate `0` of `diffStateDerivVec`. -/
@[simp]
theorem diffStateDerivVec_ofLp_zero (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0 =
      TauCeti.wkpValue1D 2 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂) := by
  simp only [diffStateDerivVec, mkDiffEnergy_ofLp, Matrix.cons_val_zero]

/-- Coordinate `1` of `diffStateDerivVec`. -/
@[simp]
theorem diffStateDerivVec_ofLp_one (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1 =
      TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂)) := by
  simp only [diffStateDerivVec, mkDiffEnergy_ofLp, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Coordinate `2` of `diffStateDerivVec`. -/
@[simp]
theorem diffStateDerivVec_ofLp_two (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2 =
      TauCeti.wkpValue1D 1 (dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂) := by
  simp only [diffStateDerivVec, mkDiffEnergy_ofLp]
  rfl

/-- Explicit constant in the two-sided `H¹(ℝ) × L²(ℝ)` difference-energy estimate. -/
def diffEnergyConst : ℝ :=
  19 + 4 * ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖

/-- Defining formula for `diffEnergyConst`. -/
theorem diffEnergyConst_def :
    diffEnergyConst = 19 + 4 * ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖ := by
  simp only [diffEnergyConst]

/-- Nonnegativity of `diffEnergyConst`. -/
theorem diffEnergyConst_nonneg : 0 ≤ diffEnergyConst := by
  rw [diffEnergyConst_def]
  positivity

/-! ### 2. Two-Sided Difference-Energy Inner-Product Estimate -/

private lemma l2_inner_eq_integral (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪f, g⟫_ℝ = ∫ x : ℝ, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_sq_l2 (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, f x ^ 2 = ‖f‖ ^ 2 := by
  have h : ⟪f, f⟫_ℝ = ∫ x : ℝ, f x ^ 2 := by
    rw [l2_inner_eq_integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (sq (f x)).symm)
  rw [← h, real_inner_self_eq_norm_sq]

private lemma norm_wkpValue1D_zero (u : RealHk 0) : ‖TauCeti.wkpValue1D 0 u‖ = ‖u‖ := by
  rw [← TauCeti.wkpZeroEquivLp1D_apply, LinearIsometryEquiv.norm_map]

private lemma norm_wkpValue1D_le (k : ℕ) (u : RealHk k) : ‖TauCeti.wkpValue1D k u‖ ≤ ‖u‖ := by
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
    refine hL2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hint_le :
      ‖∫ x : ℝ, TauCeti.wkpValue1D 1 f x ^ 2 * TauCeti.wkpEval1D 1 le_rfl da x‖ ≤
        lInftyNormHk le_rfl da * ‖TauCeti.wkpValue1D 1 f‖ ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_sq_l2 (TauCeti.wkpValue1D 1 f), ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf_sq_int.const_mul (lInftyNormHk le_rfl da)) (Filter.Eventually.of_forall fun x ↦ ?_)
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
  rw [wkpSqH2_sub]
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

private lemma dpRhsU_sub_decomp (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂ =
      -wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 (u₁ - u₂)) -
        wkpMulH2 (TauCeti.Wkp.lowerOrder 2 (u₁ - u₂)) (TauCeti.wkpDeriv1D 2 u₂) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂) +
        TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂) := by
  rw [dpRhsU_def, dpRhsU_def, lowerOrder_sub, lowerOrder_sub, lowerOrder_sub, map_sub,
    wkpMulH2_sub_right, wkpMulH2_sub_left]
  abel

private lemma abs_inner_diffStateDeriv_comp0 (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    |⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 0,
        (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ| ≤
      (2 + 4 * ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖) * M *
        ‖diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)‖ ^ 2 := by
  set w : RealHk 3 := u₁ - u₂
  set η : RealHk 2 := ρ₁ - ρ₂
  set Z : DiffEnergySpace := diffStateVec w η
  set R₀ : ℝ := ‖TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 0‖
  have hM : 0 ≤ M := (norm_nonneg u₁).trans hu₁
  have hR₀ : 0 ≤ R₀ := norm_nonneg _
  have hz0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 0
  have hz1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w))‖ ≤
      ‖Z‖ := PiLp.norm_apply_le Z 1
  have hz1' : ‖TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 w)‖ ≤ ‖Z‖ := by
    rwa [← TauCeti.wkpValue1D_lowerOrder 1, TauCeti.lowerOrder_wkpDeriv1D 1 w]
  have hz2' : ‖TauCeti.wkpValue1D 2 η‖ ≤ ‖Z‖ := by
    have hz2 : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖Z‖ :=
      PiLp.norm_apply_le Z 2
    rwa [← TauCeti.wkpValue1D_lowerOrder 1 η]
  have hu1_2 : ‖TauCeti.Wkp.lowerOrder 2 u₁‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₁).trans hu₁
  have hu2_2 : ‖TauCeti.Wkp.lowerOrder 2 u₂‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₂).trans hu₂
  have hu2_x : ‖TauCeti.wkpDeriv1D 2 u₂‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 2 u₂).trans hu₂
  have hF0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂))‖ ≤
      3 * R₀ * M * ‖Z‖ := by
    rw [dpNonlinF_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_lowerOrder_helmholtzDerivResolvent1D_le
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le
      (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.Wkp.lowerOrder 2 u₂)
    rw [← lowerOrder_sub] at hsq
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq hR₀)
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (3 / 2 : ℝ) * ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))))‖
        ≤ (3 / 2 : ℝ) * (R₀ * ((‖TauCeti.Wkp.lowerOrder 2 u₁‖ +
            ‖TauCeti.Wkp.lowerOrder 2 u₂‖) *
            ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖)) := by gcongr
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
  have ht1 : ‖TauCeti.wkpValue1D 2
      (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.wkpDeriv1D 2 w))‖ ≤ M * ‖Z‖ :=
    (norm_wkpValue1D_wkpMulH2_le _ _).trans (mul_le_mul
      ((lInftyNormHk_le_norm (Nat.le_succ 1) _).trans hu1_2) hz1' (norm_nonneg _) hM)
  have ht2 : ‖TauCeti.wkpValue1D 2
      (wkpMulH2 (TauCeti.Wkp.lowerOrder 2 w) (TauCeti.wkpDeriv1D 2 u₂))‖ ≤ M * ‖Z‖ := by
    rw [wkpMulH2_comm]
    exact (norm_wkpValue1D_wkpMulH2_le _ _).trans (mul_le_mul
      ((lInftyNormHk_le_norm (Nat.le_succ 1) _).trans hu2_x) hz0 (norm_nonneg _) hM)
  have hnorm0 : ‖(diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0‖ ≤ (2 + 4 * R₀) * M * ‖Z‖ := by
    rw [diffStateDerivVec_ofLp_zero, dpRhsU_sub_decomp, map_add, map_add, map_sub, map_neg]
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
  calc |⟪Z.ofLp 0, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ|
      ≤ ‖Z.ofLp 0‖ * ‖(diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Z‖ * ((2 + 4 * R₀) * M * ‖Z‖) :=
        mul_le_mul (PiLp.norm_apply_le Z 0) hnorm0 (norm_nonneg _) (norm_nonneg Z)
    _ = (2 + 4 * R₀) * M * ‖Z‖ ^ 2 := by ring

private lemma abs_inner_diffStateDeriv_comp1 (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    |⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 1,
        (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1⟫_ℝ| ≤
      (1 / 2 + 11 : ℝ) * M * ‖diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)‖ ^ 2 := by
  set w : RealHk 3 := u₁ - u₂
  set η : RealHk 2 := ρ₁ - ρ₂
  set Z : DiffEnergySpace := diffStateVec w η
  have hM : 0 ≤ M := (norm_nonneg u₁).trans hu₁
  have hz0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 0
  have hz1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w))‖ ≤
      ‖Z‖ := PiLp.norm_apply_le Z 1
  have hz1' : ‖TauCeti.wkpValue1D 2 (TauCeti.wkpDeriv1D 2 w)‖ ≤ ‖Z‖ := by
    rwa [← TauCeti.wkpValue1D_lowerOrder 1, TauCeti.lowerOrder_wkpDeriv1D 1 w]
  have hz2' : ‖TauCeti.wkpValue1D 2 η‖ ≤ ‖Z‖ := by
    have hz2 : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖Z‖ :=
      PiLp.norm_apply_le Z 2
    rwa [← TauCeti.wkpValue1D_lowerOrder 1 η]
  have hu1_2 : ‖TauCeti.Wkp.lowerOrder 2 u₁‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₁).trans hu₁
  have hu2_2 : ‖TauCeti.Wkp.lowerOrder 2 u₂‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₂).trans hu₂
  have hu2_x : ‖TauCeti.wkpDeriv1D 2 u₂‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 2 u₂).trans hu₂
  have hu2_x1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂)‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans hu2_x
  have hu2_xx1 : ‖TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u₂)‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 1 _).trans hu2_x
  have hF1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1
      (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)))‖ ≤ 6 * M * ‖Z‖ := by
    rw [dpNonlinF_sub, ← TauCeti.Wkp.lowerOrderL_apply 2, map_smul, map_smul, map_smul, norm_smul,
      norm_neg, Real.norm_of_nonneg (by norm_num)]
    have hb := norm_wkpValue1D_deriv_helmholtzDerivResolvent1D_le
      (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂))
    have hsq := norm_wkpValue1D_wkpSqH2_sub_le
      (TauCeti.Wkp.lowerOrder 2 u₁) (TauCeti.Wkp.lowerOrder 2 u₂)
    rw [← lowerOrder_sub] at hsq
    have hcomb := hb.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
    rw [TauCeti.Wkp.lowerOrderL_apply 2]
    calc (3 / 2 : ℝ) * ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2
          (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
            (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₁) - wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u₂)))))‖
        ≤ (3 / 2 : ℝ) * (2 * ((‖TauCeti.Wkp.lowerOrder 2 u₁‖ +
            ‖TauCeti.Wkp.lowerOrder 2 u₂‖) *
            ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖)) := by gcongr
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
  have hsplit1 : (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1 = -adv1 + rem1 := by
    rw [diffStateDerivVec_ofLp_one, dpRhsU_sub_decomp]
    have h1 : TauCeti.wkpDeriv1D 1 (dpRhsU u₁ ρ₁ - dpRhsU u₂ ρ₂) =
        -(TauCeti.wkpDeriv1D 1 (wkpMulH2 u1_2 w_x)) -
          TauCeti.wkpDeriv1D 1 (wkpMulH2 w_2 u2_x) +
          TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinF u₁ - dpNonlinF u₂)) +
          TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (dpNonlinE ρ₁ - dpNonlinE ρ₂)) := by
      rw [dpRhsU_sub_decomp, map_add, map_add, map_sub, map_neg]
    rw [← dpRhsU_sub_decomp, h1, wkpDeriv1D_wkpMulH2, wkpDeriv1D_wkpMulH2,
      map_add, map_add, map_sub, map_neg, map_add, map_add]
    dsimp only [adv1, rem1]
    module
  have hadv1 : |⟪Z.ofLp 1, -adv1⟫_ℝ| ≤ (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
    have hz1_eq : Z.ofLp 1 = TauCeti.wkpValue1D 2 w_x := by
      rw [diffStateVec_ofLp_one, ← TauCeti.wkpValue1D_lowerOrder 1,
        TauCeti.lowerOrder_wkpDeriv1D 1 w]
    rw [inner_neg_right, abs_neg, hz1_eq]
    have habs := abs_inner_advection_le u1_2 w_x
    have h2 : (1 / 2 : ℝ) * ‖u1_2‖ * ‖TauCeti.wkpValue1D 2 w_x‖ ^ 2 ≤
        (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by gcongr
    exact habs.trans h2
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
  have hrem1_in : |⟪Z.ofLp 1, rem1⟫_ℝ| ≤ 11 * M * ‖Z‖ ^ 2 :=
    calc |⟪Z.ofLp 1, rem1⟫_ℝ|
        ≤ ‖Z.ofLp 1‖ * ‖rem1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Z‖ * (11 * M * ‖Z‖) :=
          mul_le_mul (PiLp.norm_apply_le Z 1) hrem1 (norm_nonneg _) (norm_nonneg Z)
      _ = 11 * M * ‖Z‖ ^ 2 := by ring
  rw [hsplit1, inner_add_right]
  linarith [abs_add_le ⟪Z.ofLp 1, -adv1⟫_ℝ ⟪Z.ofLp 1, rem1⟫_ℝ]

private lemma abs_inner_diffStateDeriv_comp2 (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    |⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 2,
        (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2⟫_ℝ| ≤
      (1 / 2 + 5 : ℝ) * M * ‖diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)‖ ^ 2 := by
  set w : RealHk 3 := u₁ - u₂
  set η : RealHk 2 := ρ₁ - ρ₂
  set Z : DiffEnergySpace := diffStateVec w η
  have hM : 0 ≤ M := (norm_nonneg u₁).trans hu₁
  have hz0 : ‖TauCeti.wkpValue1D 2 (TauCeti.Wkp.lowerOrder 2 w)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 0
  have hz1 : ‖TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w))‖ ≤
      ‖Z‖ := PiLp.norm_apply_le Z 1
  have hz2 : ‖TauCeti.wkpValue1D 1 (TauCeti.Wkp.lowerOrder 1 η)‖ ≤ ‖Z‖ :=
    PiLp.norm_apply_le Z 2
  have hz2' : ‖TauCeti.wkpValue1D 2 η‖ ≤ ‖Z‖ := by
    rwa [← TauCeti.wkpValue1D_lowerOrder 1 η]
  have hu1_2 : ‖TauCeti.Wkp.lowerOrder 2 u₁‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 2 u₁).trans hu₁
  have hu1_x1 : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁)‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 _).trans ((TauCeti.norm_wkpDeriv1D_le 2 u₁).trans hu₁)
  have hρ2_1 : ‖TauCeti.Wkp.lowerOrder 1 ρ₂‖ ≤ M :=
    (TauCeti.Wkp.norm_lowerOrder_le 1 ρ₂).trans hρ₂
  have hρ2_x1 : ‖TauCeti.wkpDeriv1D 1 ρ₂‖ ≤ M :=
    (TauCeti.norm_wkpDeriv1D_le 1 ρ₂).trans hρ₂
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
  have hsplit2 : (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2 = -adv2 + rem2 := by
    rw [diffStateDerivVec_ofLp_two]
    have hsub : dpRhsRho u₁ ρ₁ - dpRhsRho u₂ ρ₂ =
        -wkpMulH1 u1_1 (TauCeti.wkpDeriv1D 1 η) - wkpMulH1 w_1 ρ2_x1 -
          (2 : ℝ) • wkpMulH1 u1_x1 η_1 - (2 : ℝ) • wkpMulH1 w_x1 ρ2_1 := by
      have hu1_diff : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₁) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 u₂) = w_1 := by
        rw [← lowerOrder_sub, ← lowerOrder_sub]
      have hux_diff : TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₁) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.wkpDeriv1D 2 u₂) = w_x1 := by
        rw [← lowerOrder_sub, ← map_sub]
      have hη1_diff : TauCeti.Wkp.lowerOrder 1 ρ₁ - TauCeti.Wkp.lowerOrder 1 ρ₂ = η_1 := by
        rw [← lowerOrder_sub]
      have hηx_diff : TauCeti.wkpDeriv1D 1 ρ₁ - TauCeti.wkpDeriv1D 1 ρ₂ =
          TauCeti.wkpDeriv1D 1 η := by
        rw [← map_sub]
      rw [dpRhsRho_def, dpRhsRho_def]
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
  have hadv2 : |⟪Z.ofLp 2, -adv2⟫_ℝ| ≤ (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by
    have hz2_eq : Z.ofLp 2 = TauCeti.wkpValue1D 2 η := by
      rw [diffStateVec_ofLp_two, TauCeti.wkpValue1D_lowerOrder 1 η]
    rw [inner_neg_right, abs_neg, hz2_eq]
    have habs := abs_inner_advection_le u1_2 η
    have h2 : (1 / 2 : ℝ) * ‖u1_2‖ * ‖TauCeti.wkpValue1D 2 η‖ ^ 2 ≤
        (1 / 2 : ℝ) * M * ‖Z‖ ^ 2 := by gcongr
    exact habs.trans h2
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
  have hrem2_in : |⟪Z.ofLp 2, rem2⟫_ℝ| ≤ 5 * M * ‖Z‖ ^ 2 :=
    calc |⟪Z.ofLp 2, rem2⟫_ℝ|
        ≤ ‖Z.ofLp 2‖ * ‖rem2‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Z‖ * (5 * M * ‖Z‖) :=
          mul_le_mul (PiLp.norm_apply_le Z 2) hrem2 (norm_nonneg _) (norm_nonneg Z)
      _ = 5 * M * ‖Z‖ ^ 2 := by ring
  rw [hsplit2, inner_add_right]
  linarith [abs_add_le ⟪Z.ofLp 2, -adv2⟫_ℝ ⟪Z.ofLp 2, rem2⟫_ℝ]

/-- Two-sided `H¹(ℝ) × L²(ℝ)` difference-energy inner-product bound for the two-component
Degasperis–Procesi vector field. -/
theorem abs_inner_diffStateDeriv_le (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    |⟪diffStateVec (u₁ - u₂) (ρ₁ - ρ₂), diffStateDerivVec u₁ u₂ ρ₁ ρ₂⟫_ℝ| ≤
      diffEnergyConst * M * ‖diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)‖ ^ 2 := by
  have h0 := abs_inner_diffStateDeriv_comp0 u₁ u₂ ρ₁ ρ₂ hu₁ hu₂ hρ₁ hρ₂
  have h1 := abs_inner_diffStateDeriv_comp1 u₁ u₂ ρ₁ ρ₂ hu₁ hu₂ hρ₁ hρ₂
  have h2 := abs_inner_diffStateDeriv_comp2 u₁ u₂ ρ₁ ρ₂ hu₁ hρ₂
  rw [PiLp.inner_apply, Fin.sum_univ_three, diffEnergyConst_def]
  have habs1 := abs_add_le
    (⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 0, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ +
      ⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 1, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1⟫_ℝ)
    ⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 2, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 2⟫_ℝ
  have habs2 := abs_add_le
    ⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 0, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 0⟫_ℝ
    ⟪(diffStateVec (u₁ - u₂) (ρ₁ - ρ₂)).ofLp 1, (diffStateDerivVec u₁ u₂ ρ₁ ρ₂).ofLp 1⟫_ℝ
  linarith

/-! ### 3. Band-Limited Galerkin Difference Inner-Product Estimate -/

/-- Galerkin difference derivative vector in `DiffEnergySpace` for two cutoffs `R₁, R₂`,
ordered consistently with `u₂ - u₁` and `ρ₂ - ρ₁`. -/
def galerkinStateDerivVec (R₁ R₂ : ℝ) (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    DiffEnergySpace :=
  diffStateVec
    (freqProj R₂ 2 3 (dpRhsU u₂ ρ₂) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))
    (freqProj R₂ 1 2 (dpRhsRho u₂ ρ₂) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁))

/-- Defining formula for `galerkinStateDerivVec`. -/
theorem galerkinStateDerivVec_def (R₁ R₂ : ℝ) (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    galerkinStateDerivVec R₁ R₂ u₁ u₂ ρ₁ ρ₂ =
      diffStateVec
        (freqProj R₂ 2 3 (dpRhsU u₂ ρ₂) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))
        (freqProj R₂ 1 2 (dpRhsRho u₂ ρ₂) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁)) := by
  simp only [galerkinStateDerivVec]

/-- Explicit constant in the Galerkin frequency-annulus remainder bound. -/
def galerkinRemConst : ℝ := 800

/-- Defining formula for `galerkinRemConst`. -/
theorem galerkinRemConst_def : galerkinRemConst = 800 := by
  simp only [galerkinRemConst]

private lemma inner_diffStateVec_freqProj_eq {R : ℝ} {w : RealHk 3} {η : RealHk 2}
    (hw : freqProj R 3 3 w = w) (hη : freqProj R 2 2 η = η)
    (u₁ u₂ : RealHk 3) (ρ₁ ρ₂ : RealHk 2) :
    ⟪diffStateVec w η,
        diffStateVec (freqProj R 2 3 (dpRhsU u₂ ρ₂ - dpRhsU u₁ ρ₁))
          (freqProj R 1 2 (dpRhsRho u₂ ρ₂ - dpRhsRho u₁ ρ₁))⟫_ℝ =
      ⟪diffStateVec w η, diffStateDerivVec u₂ u₁ ρ₂ ρ₁⟫_ℝ := by
  set du : RealHk 2 := dpRhsU u₂ ρ₂ - dpRhsU u₁ ρ₁
  set dρ : RealHk 1 := dpRhsRho u₂ ρ₂ - dpRhsRho u₁ ρ₁
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  have hc0 : ⟪(diffStateVec w η).ofLp 0,
      (diffStateVec (freqProj R 2 3 du) (freqProj R 1 2 dρ)).ofLp 0⟫_ℝ =
      ⟪(diffStateVec w η).ofLp 0, (diffStateDerivVec u₂ u₁ ρ₂ ρ₁).ofLp 0⟫_ℝ := by
    rw [diffStateVec_ofLp_zero, diffStateVec_ofLp_zero, diffStateDerivVec_ofLp_zero,
      TauCeti.wkpValue1D_lowerOrder 2 w, TauCeti.wkpValue1D_lowerOrder 2 (freqProj R 2 3 du)]
    have h := inner_wkpIterDeriv1D_freqProj (R := R) (j := 0) (k := 3) (m := 2) (k' := 3)
      (by omega) (by omega) (by omega) hw du
    rw [TauCeti.wkpIterDeriv1D_zero, TauCeti.wkpIterDeriv1D_zero] at h
    exact h
  have hc1 : ⟪(diffStateVec w η).ofLp 1,
      (diffStateVec (freqProj R 2 3 du) (freqProj R 1 2 dρ)).ofLp 1⟫_ℝ =
      ⟪(diffStateVec w η).ofLp 1, (diffStateDerivVec u₂ u₁ ρ₂ ρ₁).ofLp 1⟫_ℝ := by
    rw [diffStateVec_ofLp_one, diffStateVec_ofLp_one, diffStateDerivVec_ofLp_one]
    have hL : TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 w)) =
        TauCeti.wkpIterDeriv1D 1 3 (by omega) w := by
      rw [← TauCeti.lowerOrder_wkpDeriv1D 1 w, TauCeti.wkpValue1D_lowerOrder 1,
        TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    have hR1 : TauCeti.wkpValue1D 1
        (TauCeti.wkpDeriv1D 1 (TauCeti.Wkp.lowerOrder 2 (freqProj R 2 3 du))) =
        TauCeti.wkpIterDeriv1D 1 3 (by omega) (freqProj R 2 3 du) := by
      rw [← TauCeti.lowerOrder_wkpDeriv1D 1 (freqProj R 2 3 du), TauCeti.wkpValue1D_lowerOrder 1,
        TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    have hR2 : TauCeti.wkpValue1D 1 (TauCeti.wkpDeriv1D 1 du) =
        TauCeti.wkpIterDeriv1D 1 2 (by omega) du := by
      rw [TauCeti.wkpIterDeriv1D_succ_apply, TauCeti.wkpIterDeriv1D_zero]
    rw [hL, hR1, hR2]
    exact inner_wkpIterDeriv1D_freqProj (R := R) (j := 1) (k := 3) (m := 2) (k' := 3)
      (by omega) (by omega) (by omega) hw du
  have hc2 : ⟪(diffStateVec w η).ofLp 2,
      (diffStateVec (freqProj R 2 3 du) (freqProj R 1 2 dρ)).ofLp 2⟫_ℝ =
      ⟪(diffStateVec w η).ofLp 2, (diffStateDerivVec u₂ u₁ ρ₂ ρ₁).ofLp 2⟫_ℝ := by
    rw [diffStateVec_ofLp_two, diffStateVec_ofLp_two, diffStateDerivVec_ofLp_two,
      TauCeti.wkpValue1D_lowerOrder 1 η, TauCeti.wkpValue1D_lowerOrder 1 (freqProj R 1 2 dρ)]
    have h := inner_wkpIterDeriv1D_freqProj (R := R) (j := 0) (k := 2) (m := 1) (k' := 2)
      (by omega) (by omega) (by omega) hη dρ
    rw [TauCeti.wkpIterDeriv1D_zero, TauCeti.wkpIterDeriv1D_zero] at h
    exact h
  rw [hc0, hc1, hc2]

private lemma norm_diffStateVec_galerkinRem_le {R₁ R₂ M : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {u₁ : RealHk 3} {ρ₁ : RealHk 2} (hu₁ : ‖u₁‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) :
    ‖diffStateVec
        (freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))
        (freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁))‖ ≤
      galerkinRemConst * M ^ 2 / R₁ := by
  have hM : 0 ≤ M := (norm_nonneg u₁).trans hu₁
  have hpi : (2 * Real.pi * R₁)⁻¹ ≤ R₁⁻¹ := by
    have h1 : R₁ ≤ 2 * Real.pi * R₁ := by
      have hpi2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    exact inv_anti₀ hR₁ h1
  have hsum_sq : (‖u₁‖ + ‖ρ₁‖) ^ 2 ≤ 4 * M ^ 2 := by
    have hsum : ‖u₁‖ + ‖ρ₁‖ ≤ 2 * M := by linarith
    have hsq := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsum 2
    linarith [show (2 * M) ^ 2 = 4 * M ^ 2 by ring]
  have hU_rhs : ‖dpRhsU u₁ ρ₁‖ ≤ 400 * M ^ 2 :=
    (norm_dpRhsU_le u₁ ρ₁).trans (by linarith)
  have hρ_rhs : ‖dpRhsRho u₁ ρ₁‖ ≤ 400 * M ^ 2 :=
    (norm_dpRhsRho_le u₁ ρ₁).trans (by linarith)
  have hremU_le : ‖TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2
      (freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁)))‖ ≤
      400 * M ^ 2 / R₁ := by
    have heq : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2
        (freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))) =
        freqProj R₂ 1 1 (TauCeti.Wkp.lowerOrder 1 (dpRhsU u₁ ρ₁)) -
          freqProj R₁ 1 1 (TauCeti.Wkp.lowerOrder 1 (dpRhsU u₁ ρ₁)) := by
      rw [lowerOrder_sub, lowerOrder_sub, lowerOrder_freqProj, lowerOrder_freqProj,
        lowerOrder_freqProj, lowerOrder_freqProj, freqProj_lowerOrder, freqProj_lowerOrder]
    rw [heq]
    calc ‖freqProj R₂ 1 1 (TauCeti.Wkp.lowerOrder 1 (dpRhsU u₁ ρ₁)) -
            freqProj R₁ 1 1 (TauCeti.Wkp.lowerOrder 1 (dpRhsU u₁ ρ₁))‖
        ≤ (2 * Real.pi * R₁)⁻¹ * ‖dpRhsU u₁ ρ₁‖ := norm_freqProj_sub_le hR₁ hR 1 (dpRhsU u₁ ρ₁)
      _ ≤ R₁⁻¹ * (400 * M ^ 2) := mul_le_mul hpi hU_rhs (norm_nonneg _) (inv_nonneg.mpr hR₁.le)
      _ = 400 * M ^ 2 / R₁ := by ring
  have hremρ_le : ‖TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1
      (freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁)))‖ ≤
      400 * M ^ 2 / R₁ := by
    have heq : TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1
        (freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁))) =
        freqProj R₂ 0 0 (TauCeti.Wkp.lowerOrder 0 (dpRhsRho u₁ ρ₁)) -
          freqProj R₁ 0 0 (TauCeti.Wkp.lowerOrder 0 (dpRhsRho u₁ ρ₁)) := by
      rw [lowerOrder_sub, lowerOrder_sub, lowerOrder_freqProj, lowerOrder_freqProj,
        lowerOrder_freqProj, lowerOrder_freqProj, freqProj_lowerOrder, freqProj_lowerOrder]
    rw [heq]
    calc ‖freqProj R₂ 0 0 (TauCeti.Wkp.lowerOrder 0 (dpRhsRho u₁ ρ₁)) -
            freqProj R₁ 0 0 (TauCeti.Wkp.lowerOrder 0 (dpRhsRho u₁ ρ₁))‖
        ≤ (2 * Real.pi * R₁)⁻¹ * ‖dpRhsRho u₁ ρ₁‖ :=
            norm_freqProj_sub_le hR₁ hR 0 (dpRhsRho u₁ ρ₁)
      _ ≤ R₁⁻¹ * (400 * M ^ 2) := mul_le_mul hpi hρ_rhs (norm_nonneg _) (inv_nonneg.mpr hR₁.le)
      _ = 400 * M ^ 2 / R₁ := by ring
  have hsq : ‖diffStateVec
        (freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))
        (freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁))‖ ^ 2 ≤
      (galerkinRemConst * M ^ 2 / R₁) ^ 2 := by
    rw [norm_sq_diffStateVec, galerkinRemConst_def]
    have hU2 := pow_le_pow_left₀ (norm_nonneg _) hremU_le 2
    have hρ2 := pow_le_pow_left₀ (norm_nonneg _) hremρ_le 2
    have hnn : 0 ≤ (400 * M ^ 2 / R₁) ^ 2 := sq_nonneg _
    have h800 : (800 * M ^ 2 / R₁) ^ 2 = 4 * (400 * M ^ 2 / R₁) ^ 2 := by ring
    linarith
  have hnn : 0 ≤ galerkinRemConst * M ^ 2 / R₁ := by rw [galerkinRemConst_def]; positivity
  nlinarith [norm_nonneg (diffStateVec
    (freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁))
    (freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁)))]

/-- Two-sided Galerkin difference inner-product estimate for two band-limited states at cutoffs
`0 < R₁ ≤ R₂`. -/
theorem abs_inner_galerkinStateDeriv_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {u₁ u₂ : RealHk 3} {ρ₁ ρ₂ : RealHk 2}
    (hu₁_proj : freqProj R₁ 3 3 u₁ = u₁) (hρ₁_proj : freqProj R₁ 2 2 ρ₁ = ρ₁)
    (hu₂_proj : freqProj R₂ 3 3 u₂ = u₂) (hρ₂_proj : freqProj R₂ 2 2 ρ₂ = ρ₂)
    {M : ℝ} (hu₁ : ‖u₁‖ ≤ M) (hu₂ : ‖u₂‖ ≤ M) (hρ₁ : ‖ρ₁‖ ≤ M) (hρ₂ : ‖ρ₂‖ ≤ M) :
    |⟪diffStateVec (u₂ - u₁) (ρ₂ - ρ₁), galerkinStateDerivVec R₁ R₂ u₁ u₂ ρ₁ ρ₂⟫_ℝ| ≤
      diffEnergyConst * M * ‖diffStateVec (u₂ - u₁) (ρ₂ - ρ₁)‖ ^ 2 +
        (galerkinRemConst * M ^ 2 / R₁) * ‖diffStateVec (u₂ - u₁) (ρ₂ - ρ₁)‖ := by
  set w : RealHk 3 := u₂ - u₁
  set η : RealHk 2 := ρ₂ - ρ₁
  set Z : DiffEnergySpace := diffStateVec w η
  set du : RealHk 2 := dpRhsU u₂ ρ₂ - dpRhsU u₁ ρ₁
  set dρ : RealHk 1 := dpRhsRho u₂ ρ₂ - dpRhsRho u₁ ρ₁
  set remU : RealHk 3 := freqProj R₂ 2 3 (dpRhsU u₁ ρ₁) - freqProj R₁ 2 3 (dpRhsU u₁ ρ₁)
  set remρ : RealHk 2 := freqProj R₂ 1 2 (dpRhsRho u₁ ρ₁) - freqProj R₁ 1 2 (dpRhsRho u₁ ρ₁)
  have hw_proj : freqProj R₂ 3 3 w = w := by
    have hu1_R2 : freqProj R₂ 3 3 u₁ = u₁ := by
      calc freqProj R₂ 3 3 u₁
          = freqProj R₂ 3 3 (freqProj R₁ 3 3 u₁) := by rw [hu₁_proj]
        _ = freqProj (min R₁ R₂) 3 3 u₁ := freqProj_freqProj R₁ R₂ 3 3 3 u₁
        _ = freqProj R₁ 3 3 u₁ := by rw [min_eq_left hR]
        _ = u₁ := hu₁_proj
    rw [map_sub, hu₂_proj, hu1_R2]
  have hη_proj : freqProj R₂ 2 2 η = η := by
    have hρ1_R2 : freqProj R₂ 2 2 ρ₁ = ρ₁ := by
      calc freqProj R₂ 2 2 ρ₁
          = freqProj R₂ 2 2 (freqProj R₁ 2 2 ρ₁) := by rw [hρ₁_proj]
        _ = freqProj (min R₁ R₂) 2 2 ρ₁ := freqProj_freqProj R₁ R₂ 2 2 2 ρ₁
        _ = freqProj R₁ 2 2 ρ₁ := by rw [min_eq_left hR]
        _ = ρ₁ := hρ₁_proj
    rw [map_sub, hρ₂_proj, hρ1_R2]
  have hgal_split : galerkinStateDerivVec R₁ R₂ u₁ u₂ ρ₁ ρ₂ =
      diffStateVec (freqProj R₂ 2 3 du) (freqProj R₂ 1 2 dρ) + diffStateVec remU remρ := by
    rw [galerkinStateDerivVec_def, ← diffStateVec_add]
    congr 1
    · dsimp only [du, remU]
      rw [map_sub]
      abel
    · dsimp only [dρ, remρ]
      rw [map_sub]
      abel
  have hmain_le : |⟪Z, diffStateVec (freqProj R₂ 2 3 du) (freqProj R₂ 1 2 dρ)⟫_ℝ| ≤
      diffEnergyConst * M * ‖Z‖ ^ 2 := by
    rw [inner_diffStateVec_freqProj_eq hw_proj hη_proj u₁ u₂ ρ₁ ρ₂]
    exact abs_inner_diffStateDeriv_le u₂ u₁ ρ₂ ρ₁ hu₂ hu₁ hρ₂ hρ₁
  have hrem_norm := norm_diffStateVec_galerkinRem_le hR₁ hR hu₁ hρ₁
  have hrem_le : |⟪Z, diffStateVec remU remρ⟫_ℝ| ≤
      (galerkinRemConst * M ^ 2 / R₁) * ‖Z‖ :=
    calc |⟪Z, diffStateVec remU remρ⟫_ℝ|
        ≤ ‖Z‖ * ‖diffStateVec remU remρ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Z‖ * (galerkinRemConst * M ^ 2 / R₁) :=
          mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg Z)
      _ = (galerkinRemConst * M ^ 2 / R₁) * ‖Z‖ := mul_comm _ _
  rw [hgal_split, inner_add_right]
  exact (abs_add_le _ _).trans (add_le_add hmain_le hrem_le)

/-! ### 4. Two-Sided Vector-Valued Grönwall Inequality on `[a, b]` -/

/-- Two-sided inner-product Grönwall inequality on `[a, b]` around any basepoint `t₀ ∈ [a, b]`:
if `|⟪Z t, Z' t⟫_ℝ| ≤ α ‖Z t‖² + ε ‖Z t‖` on `[a, b]` with `0 ≤ α, ε`, then
`‖Z t‖ ≤ exp(α |t - t₀|) (δ + ε |t - t₀|)` for every `t ∈ [a, b]`. -/
theorem norm_le_exp_mul_add_twoSided {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b t₀ α ε δ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hα : 0 ≤ α) (hε : 0 ≤ ε)
    {Z Z' : ℝ → E} (hZ_cont : ContinuousOn Z (Set.Icc a b))
    (hZ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Z (Z' t) (Set.Icc a b) t)
    (hZ0 : ‖Z t₀‖ ≤ δ)
    (hle : ∀ t ∈ Set.Icc a b, |⟪Z t, Z' t⟫_ℝ| ≤ α * ‖Z t‖ ^ 2 + ε * ‖Z t‖) :
    ∀ t ∈ Set.Icc a b, ‖Z t‖ ≤ Real.exp (α * |t - t₀|) * (δ + ε * |t - t₀|) := by
  intro t ht
  rcases le_total t₀ t with hle_t | hge_t
  · have hsub : Set.Icc t₀ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left ht₀.1
    have hderiv_right : ∀ s ∈ Set.Ico t₀ b, HasDerivWithinAt Z (Z' s) (Set.Ici s) s := by
      intro s hs
      have hnhds : Set.Icc s b ∈ 𝓝[Set.Ici s] s := Icc_mem_nhdsGE hs.2
      exact ((hZ_deriv s (hsub (Ico_subset_Icc_self hs))).mono
        (Set.Icc_subset_Icc (ht₀.1.trans hs.1) le_rfl)).mono_of_mem_nhdsWithin hnhds
    have hinner : ∀ s ∈ Set.Ico t₀ b, ⟪Z s, Z' s⟫_ℝ ≤ α * ‖Z s‖ ^ 2 + ε * ‖Z s‖ :=
      fun s hs ↦ (le_abs_self _).trans (hle s (hsub (Ico_subset_Icc_self hs)))
    have hbound := ODE.norm_le_exp_mul_add_of_inner_deriv_right_le_of_nonneg
      hα (hZ_cont.mono hsub) hderiv_right hZ0 hε hinner t ⟨hle_t, ht.2⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_t)]
  · let W : ℝ → E := fun r ↦ Z (t₀ - r)
    let W' : ℝ → E := fun r ↦ -Z' (t₀ - r)
    have hmap : Set.MapsTo (fun r : ℝ ↦ t₀ - r) (Set.Icc 0 (t₀ - a)) (Set.Icc a b) :=
      fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1, ht₀.2]⟩
    have hW_cont : ContinuousOn W (Set.Icc 0 (t₀ - a)) :=
      hZ_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
    have hW_deriv : ∀ r ∈ Set.Ico 0 (t₀ - a), HasDerivWithinAt W (W' r) (Set.Ici r) r := by
      intro r hr
      have hr_ab : t₀ - r ∈ Set.Icc a b := hmap (Ico_subset_Icc_self hr)
      have hsub_r : Set.MapsTo (fun s : ℝ ↦ t₀ - s) (Set.Icc r (t₀ - a)) (Set.Icc a b) :=
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hr.1, hs.1, ht₀.2]⟩
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ t₀ - s) (-1 : ℝ) (Set.Icc r (t₀ - a)) r := by
        simpa using ((hasDerivAt_id r).const_sub t₀).hasDerivWithinAt
      have hcomp : HasDerivWithinAt W ((-1 : ℝ) • Z' (t₀ - r)) (Set.Icc r (t₀ - a)) r :=
        (hZ_deriv (t₀ - r) hr_ab).scomp r hlin hsub_r
      have hnhds : Set.Icc r (t₀ - a) ∈ 𝓝[Set.Ici r] r := Icc_mem_nhdsGE hr.2
      exact (hcomp.congr_deriv (by simp [W'])).mono_of_mem_nhdsWithin hnhds
    have hW0 : ‖W 0‖ ≤ δ := by simpa [W] using hZ0
    have hW_inner : ∀ r ∈ Set.Ico 0 (t₀ - a), ⟪W r, W' r⟫_ℝ ≤ α * ‖W r‖ ^ 2 + ε * ‖W r‖ := by
      intro r hr
      have hr_ab : t₀ - r ∈ Set.Icc a b := hmap (Ico_subset_Icc_self hr)
      dsimp only [W, W']
      rw [inner_neg_right]
      exact (neg_le_abs _).trans (hle (t₀ - r) hr_ab)
    have hr_mem : t₀ - t ∈ Set.Icc 0 (t₀ - a) := ⟨sub_nonneg.mpr hge_t, sub_le_sub_left ht.1 t₀⟩
    have hbound := ODE.norm_le_exp_mul_add_of_inner_deriv_right_le_of_nonneg
      hα hW_cont hW_deriv hW0 hε hW_inner (t₀ - t) hr_mem
    have hWt : W (t₀ - t) = Z t := by simp [W]
    have habs : |t - t₀| = t₀ - t := by
      rw [abs_of_nonpos (sub_nonpos.mpr hge_t)]
      ring
    simpa [hWt, habs] using hbound

/-! ### 5. Two-Sided Uniqueness for Bounded `H¹ × L²` Integral Solutions on `[a, b]` -/

private lemma hasDerivWithinAt_Icc_of_integral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) {g f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ∀ t ∈ Set.Icc a b, g t = g t₀ + ∫ s in t₀..t, f s) :
    ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (f t) (Set.Icc a b) t := by
  intro t ht
  have hint : IntervalIntegrable f volume t₀ t :=
    (hf.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
  have hderiv_int : HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, f s) (f t) (Set.Icc a b) t := by
    by_cases hta : t = a
    · subst hta
      have hnhds' : Set.Ioo t b ∈ 𝓝[Set.Ioi t] t := Ioo_mem_nhdsGT hab
      have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Ioi t] t) volume :=
        ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo t).filter_mono
            (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds'))
      have hcont_r : ContinuousWithinAt f (Set.Ioi t) t :=
        ((hf t ht).mono Set.Ioo_subset_Icc_self).mono_of_mem_nhdsWithin hnhds'
      have hdr := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici t)
        hint hmeas hcont_r
      exact hdr.mono fun x hx ↦ hx.1
    · by_cases htb : t = b
      · subst htb
        have hnhds : Set.Icc a t ∈ 𝓝[Set.Iic t] t := Icc_mem_nhdsLE hab
        have hmeas : StronglyMeasurableAtFilter f (𝓝[Set.Iic t] t) volume :=
          (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
            (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hnhds))
        have hcont_l : ContinuousWithinAt f (Set.Iic t) t :=
          (hf t ht).mono_of_mem_nhdsWithin hnhds
        have hdl := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Iic t)
          hint hmeas hcont_l
        exact hdl.mono fun x hx ↦ hx.2
      · have ht_oo : t ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
        have hnhds : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
        have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
          (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_oo
        exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
          (hf.continuousAt hnhds)).hasDerivWithinAt
  have hadd := (hasDerivWithinAt_const t (Set.Icc a b) (g t₀)).add hderiv_int
  rw [zero_add] at hadd
  exact hadd.congr hg (hg t ht)

/-- Two-sided uniqueness for bounded `H³(ℝ) × H²(ℝ)` curves that are continuous in
`H²(ℝ) × H¹(ℝ)` and satisfy the `H¹(ℝ) × L²(ℝ)` integral equations of the two-component
Degasperis–Procesi system on `[a, b]` with matching values at `t₀ ∈ [a, b]`. -/
theorem eqOn_of_integral_solution_Icc {a b t₀ B : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₁ u₂ : ℝ → RealHk 3} {ρ₁ ρ₂ : ℝ → RealHk 2}
    (hu₁_bdd : ∀ t ∈ Set.Icc a b, ‖u₁ t‖ ≤ B)
    (hu₂_bdd : ∀ t ∈ Set.Icc a b, ‖u₂ t‖ ≤ B)
    (hρ₁_bdd : ∀ t ∈ Set.Icc a b, ‖ρ₁ t‖ ≤ B)
    (hρ₂_bdd : ∀ t ∈ Set.Icc a b, ‖ρ₂ t‖ ≤ B)
    (hu₁_c : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 2 (u₁ t)) (Set.Icc a b))
    (hu₂_c : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 2 (u₂ t)) (Set.Icc a b))
    (hρ₁_c : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 1 (ρ₁ t)) (Set.Icc a b))
    (hρ₂_c : ContinuousOn (fun t ↦ TauCeti.Wkp.lowerOrder 1 (ρ₂ t)) (Set.Icc a b))
    (hu0 : u₁ t₀ = u₂ t₀) (hρ0 : ρ₁ t₀ = ρ₂ t₀)
    (hu₁_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t)) =
        TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 1 (dpRhsU (u₁ s) (ρ₁ s)))
    (hu₂_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t)) =
        TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 1 (dpRhsU (u₂ s) (ρ₂ s)))
    (hρ₁_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ t)) =
        TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u₁ s) (ρ₁ s)))
    (hρ₂_int : ∀ t ∈ Set.Icc a b,
      TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ t)) =
        TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ t₀)) +
          ∫ s in t₀..t, TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u₂ s) (ρ₂ s))) :
    Set.EqOn u₁ u₂ (Set.Icc a b) ∧ Set.EqOn ρ₁ ρ₂ (Set.Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  rcases hab.eq_or_lt with rfl | hab_lt
  · have ht_eq : ∀ t ∈ Set.Icc a a, t = t₀ := fun t ht ↦ by
      have h1 : t = a := le_antisymm ht.2 ht.1
      have h2 : t₀ = a := le_antisymm ht₀.2 ht₀.1
      exact h1.trans h2.symm
    exact ⟨fun t ht ↦ by rw [ht_eq t ht, hu0], fun t ht ↦ by rw [ht_eq t ht, hρ0]⟩
  let fU₁ : ℝ → RealHk 1 := fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u₁ s) (ρ₁ s))
  let fU₂ : ℝ → RealHk 1 := fun s ↦ TauCeti.Wkp.lowerOrder 1 (dpRhsU (u₂ s) (ρ₂ s))
  let fρ₁ : ℝ → RealHk 0 := fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u₁ s) (ρ₁ s))
  let fρ₂ : ℝ → RealHk 0 := fun s ↦ TauCeti.Wkp.lowerOrder 0 (dpRhsRho (u₂ s) (ρ₂ s))
  have hfU₁_c : ContinuousOn fU₁ (Set.Icc a b) :=
    (continuous_dpRhsULow.comp_continuousOn (hu₁_c.prodMk hρ₁_c)).congr fun s _ ↦
      lowerOrder_dpRhsU_eq_dpRhsULow (u₁ s) (ρ₁ s)
  have hfU₂_c : ContinuousOn fU₂ (Set.Icc a b) :=
    (continuous_dpRhsULow.comp_continuousOn (hu₂_c.prodMk hρ₂_c)).congr fun s _ ↦
      lowerOrder_dpRhsU_eq_dpRhsULow (u₂ s) (ρ₂ s)
  have hfρ₁_c : ContinuousOn fρ₁ (Set.Icc a b) :=
    (continuous_dpRhsRhoLow.comp_continuousOn (hu₁_c.prodMk hρ₁_c)).congr fun s _ ↦
      lowerOrder_dpRhsRho_eq_dpRhsRhoLow (u₁ s) (ρ₁ s)
  have hfρ₂_c : ContinuousOn fρ₂ (Set.Icc a b) :=
    (continuous_dpRhsRhoLow.comp_continuousOn (hu₂_c.prodMk hρ₂_c)).congr fun s _ ↦
      lowerOrder_dpRhsRho_eq_dpRhsRhoLow (u₂ s) (ρ₂ s)
  have hdu₁ := hasDerivWithinAt_Icc_of_integral_eq hab_lt ht₀ hfU₁_c hu₁_int
  have hdu₂ := hasDerivWithinAt_Icc_of_integral_eq hab_lt ht₀ hfU₂_c hu₂_int
  have hdρ₁ := hasDerivWithinAt_Icc_of_integral_eq hab_lt ht₀ hfρ₁_c hρ₁_int
  have hdρ₂ := hasDerivWithinAt_Icc_of_integral_eq hab_lt ht₀ hfρ₂_c hρ₂_int
  let Z : ℝ → DiffEnergySpace := fun t ↦ diffStateVec (u₁ t - u₂ t) (ρ₁ t - ρ₂ t)
  let Z' : ℝ → DiffEnergySpace := fun t ↦ diffStateDerivVec (u₁ t) (u₂ t) (ρ₁ t) (ρ₂ t)
  let K₀ : RealHk 1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := TauCeti.wkpValue1D 1
  let K₁ : RealHk 1 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TauCeti.wkpValue1D 0).comp (TauCeti.wkpDeriv1D 0)
  let K₂ : RealHk 0 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) := TauCeti.wkpValue1D 0
  have hZ_eq : ∀ t, Z t = diffEnergyEquiv.symm
      ![K₀ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t)) -
            TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t))),
        K₁ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t)) -
            TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t))),
        K₂ (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ t)) -
            TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ t)))] := fun t ↦ by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change (diffStateVec (u₁ t - u₂ t) (ρ₁ t - ρ₂ t)).ofLp 0 =
        K₀ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t)) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t)))
      rw [diffStateVec_ofLp_zero, ← lowerOrder_sub, ← lowerOrder_sub]
      exact (TauCeti.wkpValue1D_lowerOrder 1 _).symm
    · change (diffStateVec (u₁ t - u₂ t) (ρ₁ t - ρ₂ t)).ofLp 1 =
        K₁ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ t)) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ t)))
      dsimp only [K₁, ContinuousLinearMap.comp_apply]
      rw [diffStateVec_ofLp_one, ← lowerOrder_sub, ← lowerOrder_sub,
        ← TauCeti.lowerOrder_wkpDeriv1D 0, TauCeti.wkpValue1D_lowerOrder 0]
    · change (diffStateVec (u₁ t - u₂ t) (ρ₁ t - ρ₂ t)).ofLp 2 =
        K₂ (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ t)) -
          TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ t)))
      rw [diffStateVec_ofLp_two, ← lowerOrder_sub, ← lowerOrder_sub]
      exact (TauCeti.wkpValue1D_lowerOrder 0 _).symm
  have hZ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Z (Z' t) (Set.Icc a b) t := fun t ht ↦ by
    have hdu := (hdu₁ t ht).sub (hdu₂ t ht)
    have hdρ := (hdρ₁ t ht).sub (hdρ₂ t ht)
    have hd0 : HasDerivWithinAt
        (fun s ↦ K₀ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))))
        ((Z' t).ofLp 0) (Set.Icc a b) t := by
      refine (K₀.hasFDerivAt.comp_hasDerivWithinAt t hdu).congr_deriv ?_
      dsimp only [Z', K₀, fU₁, fU₂]
      rw [diffStateDerivVec_ofLp_zero, ← lowerOrder_sub, TauCeti.wkpValue1D_lowerOrder 1]
    have hd1 : HasDerivWithinAt
        (fun s ↦ K₁ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
          TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))))
        ((Z' t).ofLp 1) (Set.Icc a b) t := by
      refine (K₁.hasFDerivAt.comp_hasDerivWithinAt t hdu).congr_deriv ?_
      dsimp only [Z', K₁, fU₁, fU₂, ContinuousLinearMap.comp_apply]
      rw [diffStateDerivVec_ofLp_one, ← lowerOrder_sub, ← TauCeti.lowerOrder_wkpDeriv1D 0,
        TauCeti.wkpValue1D_lowerOrder 0]
    have hd2 : HasDerivWithinAt
        (fun s ↦ K₂ (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ s)) -
          TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ s))))
        ((Z' t).ofLp 2) (Set.Icc a b) t := by
      refine (K₂.hasFDerivAt.comp_hasDerivWithinAt t hdρ).congr_deriv ?_
      dsimp only [Z', K₂, fρ₁, fρ₂]
      rw [diffStateDerivVec_ofLp_two, ← lowerOrder_sub, TauCeti.wkpValue1D_lowerOrder 0]
    have hpi : HasDerivWithinAt
        (fun s ↦
          ![K₀ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
              TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))),
            K₁ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
              TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))),
            K₂ (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ s)) -
              TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ s)))])
        (fun i : Fin 3 ↦ (Z' t).ofLp i) (Set.Icc a b) t := by
      have hf : HasFDerivWithinAt
          (fun s ↦
            ![K₀ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
                TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))),
              K₁ (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₁ s)) -
                TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrder 2 (u₂ s))),
              K₂ (TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₁ s)) -
                TauCeti.Wkp.lowerOrder 0 (TauCeti.Wkp.lowerOrder 1 (ρ₂ s)))])
          (ContinuousLinearMap.pi fun i : Fin 3 ↦
            ContinuousLinearMap.toSpanSingleton ℝ ((Z' t).ofLp i)) (Set.Icc a b) t := by
        rw [hasFDerivWithinAt_pi]
        intro i
        fin_cases i
        · exact hd0.hasFDerivWithinAt
        · exact hd1.hasFDerivWithinAt
        · exact hd2.hasFDerivWithinAt
      simpa using hf.hasDerivWithinAt
    have hcomp := diffEnergyEquiv.symm.hasFDerivAt.comp_hasDerivWithinAt t hpi
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hZ_eq)
      (hZ_eq t)).congr_deriv ?_
    apply diffEnergyEquiv.injective
    funext i
    fin_cases i <;> rfl
  have hZ_cont : ContinuousOn Z (Set.Icc a b) :=
    fun t ht ↦ (hZ_deriv t ht).continuousWithinAt
  have hZ0 : ‖Z t₀‖ ≤ 0 := by
    simp [Z, hu0, hρ0]
  set M : ℝ := max B 0
  have hα : 0 ≤ diffEnergyConst * M := mul_nonneg diffEnergyConst_nonneg (le_max_right B 0)
  have hle : ∀ t ∈ Set.Icc a b, |⟪Z t, Z' t⟫_ℝ| ≤ (diffEnergyConst * M) * ‖Z t‖ ^ 2 + 0 * ‖Z t‖ :=
    fun t ht ↦ by
      rw [zero_mul, add_zero]
      exact abs_inner_diffStateDeriv_le (u₁ t) (u₂ t) (ρ₁ t) (ρ₂ t)
        ((hu₁_bdd t ht).trans (le_max_left B 0)) ((hu₂_bdd t ht).trans (le_max_left B 0))
        ((hρ₁_bdd t ht).trans (le_max_left B 0)) ((hρ₂_bdd t ht).trans (le_max_left B 0))
  have hgron := norm_le_exp_mul_add_twoSided ht₀ hα le_rfl hZ_cont hZ_deriv hZ0 hle
  have hZ_zero : ∀ t ∈ Set.Icc a b, Z t = 0 := fun t ht ↦ by
    have hbound := hgron t ht
    rw [zero_mul, add_zero, mul_zero] at hbound
    exact norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hz0 : TauCeti.wkpValue1D 3 (u₁ t - u₂ t) = 0 := by
      have h0 : (Z t).ofLp 0 = 0 := by rw [hZ_zero t ht]; rfl
      rw [diffStateVec_ofLp_zero, TauCeti.wkpValue1D_lowerOrder 2] at h0
      exact h0
    exact sub_eq_zero.mp (TauCeti.wkpValue1D_injective 3 (hz0.trans (map_zero _).symm))
  · have hz2 : TauCeti.wkpValue1D 2 (ρ₁ t - ρ₂ t) = 0 := by
      have h2 : (Z t).ofLp 2 = 0 := by rw [hZ_zero t ht]; rfl
      rw [diffStateVec_ofLp_two, TauCeti.wkpValue1D_lowerOrder 1] at h2
      exact h2
    exact sub_eq_zero.mp (TauCeti.wkpValue1D_injective 2 (hz2.trans (map_zero _).symm))

end PaperLib.PDE.TwoComponentDP
