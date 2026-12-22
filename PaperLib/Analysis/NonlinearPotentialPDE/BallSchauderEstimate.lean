/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHolderSpace
public import PaperLib.Analysis.NonlinearPotentialPDE.HalfSpaceSchauder
public import TauCeti.Analysis.Holder.Algebra
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Interior

import PaperLib.Analysis.NonlinearPotentialPDE.BallBoundaryPatch
/-!
# Global Schauder A Priori Estimates on the Unit Ball

This module establishes the global `C^{2,α}(\overline{B₁})` Schauder a priori estimates for
uniformly elliptic second-order linear operators
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ u + ∑ᵢ bᵢ ∂ᵢ u + c u`
on the closed unit ball `closedBall (0 : ℝ^{n+1}) 1` with zero Dirichlet boundary data.

## Main declarations

* `TauCeti.PDE.BallC2HolderSpace.toHolderCLM`, `TauCeti.PDE.BallC2HolderSpace.fderivHolderCLM`:
  continuous inclusions of `u` and `Du` into `HolderSpace α (closedBall 0 1)`.
* `TauCeti.PDE.ballEllipticOpCLM`, `TauCeti.PDE.ballEllipticZeroOpCLM`,
  `TauCeti.PDE.ballLaplacianZeroOpCLM`: elliptic differential operators as continuous linear maps.
* `TauCeti.PDE.norm_toBCF_le_of_ballEllipticZero`: `C^0` maximum-principle bound for `c ≤ 0`.
* `TauCeti.PDE.exists_ballSchauder_apriori`: global Schauder estimate
  `‖u‖ ≤ C (‖L u‖ + ‖u‖_∞)`.
* `TauCeti.PDE.exists_ballSchauder_zeroOrder_apriori` and
  `TauCeti.PDE.exists_ballSchauder_lineMap_apriori`: full a priori estimate `‖u‖ ≤ C ‖L u‖`
  for `c ≤ 0`, uniform along the continuity path `(1 - t) Δ + t L`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE


/-! ### Section 1: Elliptic Operator CLMs and `C^0` Maximum Principle -/

section EllipticOperators

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem le_two_mul_rpow_of_le_two {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hα1 : α ≤ 1) :
    d ≤ 2 * d ^ (α : ℝ) := by
  rcases eq_or_lt_of_le hd0 with rfl | hdpos
  · positivity
  · have hhalf : (d / 2) ≤ (d / 2) ^ (α : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (d / 2)]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by exact_mod_cast hα1)
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (α : ℝ) := Real.one_le_rpow (by norm_num) α.coe_nonneg
    have hdiv : (d / 2) ^ (α : ℝ) ≤ d ^ (α : ℝ) := by
      rw [Real.div_rpow hd0 (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_self (by positivity) h2pow
    linarith

private theorem holderOnWith_of_norm_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {s : Set E} {f : E → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α f s := fun x hx y hy => by
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

private theorem norm_sub_le_of_holderOnWith {Y : Type*} [NormedAddCommGroup Y]
    {s : Set E} {f : E → Y} {K : ℝ≥0} (h : HolderOnWith K α f s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using h.dist_le hx hy

private theorem holderWith_of_lipschitz_closedBall {Y : Type*} [NormedAddCommGroup Y]
    {K : ℝ≥0} {f : closedBall (0 : E) 1 → Y} (hf : LipschitzWith K f) (hα1 : α ≤ 1) :
    HolderWith (2 * K) α f := fun x y => by
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (2 * K).coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd2 : dist x y ≤ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    have hy : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.property
    calc ‖(x : E) - (y : E)‖ ≤ ‖(x : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have h1 := hf.dist_le_mul x y
  have h2 := le_two_mul_rpow_of_le_two dist_nonneg hd2 hα1
  push_cast
  nlinarith [K.coe_nonneg]

/-- Continuous inclusion `u ↦ u` from `BallC2HolderSpace α n` into
`HolderSpace α (closedBall 0 1) ℝ` (for `α ≤ 1`). -/
def BallC2HolderSpace.toHolderCLM (hα1 : α ≤ 1) :
    BallC2HolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        HolderSpace.ofBoundedContinuousFunction u.toBCF
          (holderWith_of_lipschitz_closedBall u.lipschitzWith_toBCF hα1).memHolder
      map_add' := fun u v => HolderSpace.ext fun x => by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.add_apply]
        rfl
      map_smul' := fun c u => HolderSpace.ext fun x => by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, RingHom.id_apply,
          HolderSpace.smul_apply]
        rfl }
    3 fun u => by
      change ‖HolderSpace.ofBoundedContinuousFunction u.toBCF _‖ ≤ 3 * ‖u‖
      have hhol : HolderWith (2 * ‖u.fderivBCF‖₊) α
          (HolderSpace.ofBoundedContinuousFunction u.toBCF
            (holderWith_of_lipschitz_closedBall u.lipschitzWith_toBCF hα1).memHolder :
              closedBall (0 : E) 1 → ℝ) := fun x y => by
        simpa only [HolderSpace.ofBoundedContinuousFunction_apply] using
          holderWith_of_lipschitz_closedBall u.lipschitzWith_toBCF hα1 x y
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖u.toBCF‖) (norm_nonneg _)
        (fun x => by
          rw [HolderSpace.ofBoundedContinuousFunction_apply]
          exact u.toBCF.norm_coe_le_norm x) hhol).trans ?_
      push_cast
      linarith [u.norm_toBCF_le, u.norm_fderivBCF_le]

@[simp] theorem BallC2HolderSpace.toHolderCLM_apply (hα1 : α ≤ 1) (u : BallC2HolderSpace α n)
    (x : closedBall (0 : E) 1) :
    BallC2HolderSpace.toHolderCLM hα1 u x = u x := by
  exact HolderSpace.ofBoundedContinuousFunction_apply u.toBCF _ x

/-- Continuous inclusion `u ↦ Du` from `BallC2HolderSpace α n` into
`HolderSpace α (closedBall 0 1) (E →L[ℝ] ℝ)` (for `α ≤ 1`). -/
def BallC2HolderSpace.fderivHolderCLM (hα1 : α ≤ 1) :
    BallC2HolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        HolderSpace.ofBoundedContinuousFunction u.fderivBCF
          (holderWith_of_lipschitz_closedBall u.lipschitzWith_fderivBCF hα1).memHolder
      map_add' := fun u v => HolderSpace.ext fun x => by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.add_apply]
        rfl
      map_smul' := fun c u => HolderSpace.ext fun x => by
        simp only [HolderSpace.ofBoundedContinuousFunction_apply, RingHom.id_apply,
          HolderSpace.smul_apply]
        rfl }
    3 fun u => by
      change ‖HolderSpace.ofBoundedContinuousFunction u.fderivBCF _‖ ≤ 3 * ‖u‖
      have hhol : HolderWith (2 * ‖u.secondFDeriv.toBoundedContinuousFunction‖₊) α
          (HolderSpace.ofBoundedContinuousFunction u.fderivBCF
            (holderWith_of_lipschitz_closedBall u.lipschitzWith_fderivBCF hα1).memHolder :
              closedBall (0 : E) 1 → E →L[ℝ] ℝ) := fun x y => by
        simpa only [HolderSpace.ofBoundedContinuousFunction_apply] using
          holderWith_of_lipschitz_closedBall u.lipschitzWith_fderivBCF hα1 x y
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖u.fderivBCF‖) (norm_nonneg _)
        (fun x => by
          rw [HolderSpace.ofBoundedContinuousFunction_apply]
          exact u.fderivBCF.norm_coe_le_norm x) hhol).trans ?_
      have h2 : ‖u.secondFDeriv.toBoundedContinuousFunction‖ ≤ ‖u‖ :=
        (HolderSpace.norm_toBoundedContinuousFunction_le _).trans u.norm_secondFDeriv_le
      push_cast
      linarith [u.norm_fderivBCF_le, h2]

@[simp] theorem BallC2HolderSpace.fderivHolderCLM_apply (hα1 : α ≤ 1) (u : BallC2HolderSpace α n)
    (x : closedBall (0 : E) 1) :
    BallC2HolderSpace.fderivHolderCLM hα1 u x = u.fderivBCF x := by
  exact HolderSpace.ofBoundedContinuousFunction_apply u.fderivBCF _ x

private def evalD1 (i : Fin (n + 1)) : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)

private def evalD2 (i j : Fin (n + 1)) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1))

/-- Second-order linear differential operator
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ u + ∑ᵢ bᵢ ∂ᵢ u + c u` as a continuous linear map
`BallC2HolderSpace α n →L[ℝ] HolderSpace α (closedBall 0 1) ℝ`. -/
def ballEllipticOpCLM (hα1 : α ≤ 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ) :
    BallC2HolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ :=
  (∑ i, ∑ j,
    (ContinuousLinearMap.mul ℝ (HolderSpace α (closedBall (0 : E) 1) ℝ) (a i j)).comp
      ((HolderSpace.compLeftL (evalD2 i j)).comp BallC2HolderSpace.secondFDerivCLM)) +
  (∑ i,
    (ContinuousLinearMap.mul ℝ (HolderSpace α (closedBall (0 : E) 1) ℝ) (b i)).comp
      ((HolderSpace.compLeftL (evalD1 i)).comp (BallC2HolderSpace.fderivHolderCLM hα1))) +
  (ContinuousLinearMap.mul ℝ (HolderSpace α (closedBall (0 : E) 1) ℝ) c).comp
    (BallC2HolderSpace.toHolderCLM hα1)

theorem ballEllipticOpCLM_apply (hα1 : α ≤ 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ)
    (u : BallC2HolderSpace α n) (x : closedBall (0 : E) 1) :
    ballEllipticOpCLM hα1 a b c u x =
      (∑ i, ∑ j, a i j x *
        u.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, b i x * u.fderivBCF x (EuclideanSpace.single i 1)) +
      c x * u x := by
  have hsum : ∀ (s : Finset (Fin (n + 1)))
      (f : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ),
      (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih => simp [Finset.sum_insert hks, ih]
  unfold ballEllipticOpCLM
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    HolderSpace.add_apply, hsum, HolderSpace.mul_apply, HolderSpace.compLeftL_apply,
    BallC2HolderSpace.secondFDerivCLM_apply, BallC2HolderSpace.fderivHolderCLM_apply,
    BallC2HolderSpace.toHolderCLM_apply, evalD2, evalD1, ContinuousLinearMap.apply_apply]

/-- Restriction of `ballEllipticOpCLM` to the zero-boundary subspace `BallC2ZeroHolderSpace α n`. -/
def ballEllipticZeroOpCLM (hα1 : α ≤ 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ) :
    BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ :=
  (ballEllipticOpCLM hα1 a b c).comp BallC2ZeroHolderSpace.toBallC2CLM

theorem ballEllipticZeroOpCLM_apply (hα1 : α ≤ 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ)
    (u : BallC2ZeroHolderSpace α n) (x : closedBall (0 : E) 1) :
    ballEllipticZeroOpCLM hα1 a b c u x =
      (∑ i, ∑ j, a i j x *
        u.toBallC2.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      (∑ i, b i x * u.toBallC2.fderivBCF x (EuclideanSpace.single i 1)) +
      c x * u x := by
  unfold ballEllipticZeroOpCLM
  rw [ContinuousLinearMap.comp_apply, BallC2ZeroHolderSpace.toBallC2CLM_apply]
  exact ballEllipticOpCLM_apply hα1 a b c u.toBallC2 x

/-- The Laplacian `Δ u = ∑ᵢ ∂ᵢ∂ᵢ u` on `BallC2ZeroHolderSpace α n`. -/
def ballLaplacianZeroOpCLM (hα1 : α ≤ 1) :
    BallC2ZeroHolderSpace α n →L[ℝ] HolderSpace α (closedBall (0 : E) 1) ℝ :=
  ballEllipticZeroOpCLM hα1 (fun i j => if i = j then 1 else 0) 0 0

theorem ballLaplacianZeroOpCLM_apply (hα1 : α ≤ 1) (u : BallC2ZeroHolderSpace α n)
    (x : closedBall (0 : E) 1) :
    ballLaplacianZeroOpCLM hα1 u x =
      ∑ i, u.toBallC2.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [ballLaplacianZeroOpCLM, ballEllipticZeroOpCLM_apply]
  have h1 : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1),
        (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0) x *
          u.toBallC2.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      u.toBallC2.secondFDeriv x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := fun i => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [h1]

theorem lineMap_ballLaplacianZeroOpCLM_eq (hα1 : α ≤ 1)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ)
    (c : HolderSpace α (closedBall (0 : E) 1) ℝ) (t : ℝ) :
    AffineMap.lineMap (ballLaplacianZeroOpCLM hα1) (ballEllipticZeroOpCLM hα1 a b c) t =
      ballEllipticZeroOpCLM hα1
        (fun i j => (1 - t) • (if i = j then 1 else 0) + t • a i j)
        (fun i => t • b i) (t • c) := by
  ext u x
  rw [AffineMap.lineMap_apply_module, add_apply, smul_apply, smul_apply,
    HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.smul_apply,
    ballLaplacianZeroOpCLM, ballEllipticZeroOpCLM_apply, ballEllipticZeroOpCLM_apply,
    ballEllipticZeroOpCLM_apply]
  simp only [HolderSpace.add_apply, HolderSpace.smul_apply, Pi.zero_apply, HolderSpace.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_add, add_mul, sub_mul, one_mul,
    mul_assoc, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **`C^0` maximum-principle a priori bound on the unit ball.** For `c ≤ 0`,
`‖u‖_∞ ≤ ((exp (( (n+1) M / λ + 1 ) * 2) - 1) / λ) * ‖L u‖_∞`. -/
theorem norm_toBCF_le_of_ballEllipticZero (hα1 : α ≤ 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c : HolderSpace α (closedBall (0 : E) 1) ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (hb_bd : ∀ i, ‖(b i).toBoundedContinuousFunction‖ ≤ M)
    (hc_nonpos : ∀ x, c x ≤ 0)
    (u : BallC2ZeroHolderSpace α n) :
    ‖u.toBallC2.toBCF‖ ≤
      ((Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) - 1) / lam) *
        ‖(ballEllipticZeroOpCLM hα1 a b c u).toBoundedContinuousFunction‖ := by
  let aExt : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x => Matrix.of fun i j => a i j (projClosedBall x)
  let bExt : E → E := fun x => ∑ i, b i (projClosedBall x) • EuclideanSpace.single i 1
  let cExt : E → ℝ := fun x => -c (projClosedBall x)
  set F : ℝ := ‖(ballEllipticZeroOpCLM hα1 a b c u).toBoundedContinuousFunction‖
  have hF : 0 ≤ F := norm_nonneg _
  have hβ : 0 ≤ (n + 1 : ℝ) * M := by positivity
  have hInt : interior (closedBall (0 : E) 1) = ball (0 : E) 1 :=
    interior_closedBall (0 : E) one_ne_zero
  have hFr : frontier (closedBall (0 : E) 1) = sphere (0 : E) 1 :=
    frontier_closedBall (0 : E) one_ne_zero
  have hbd : ∀ x ∈ closedBall (0 : E) 1,
      |u.toBallC2.extend x| ≤
        0 + (Real.exp (((n + 1 : ℝ) * M / lam + 1) * Metric.diam (closedBall (0 : E) 1)) - 1) *
          F / lam := fun x hx =>
    abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
      (K := closedBall (0 : E) 1) (isCompact_closedBall 0 1) (a := aExt) (b := bExt) (c := cExt)
      (f := u.toBallC2.extend) (M := 0) (F := F) hlam
      (fun y _ ξ => ha_ell (projClosedBall y) ξ)
      (fun y _ => by
        calc ‖bExt y‖ ≤ ∑ i : Fin (n + 1),
            ‖b i (projClosedBall y) • EuclideanSpace.single i (1 : ℝ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : Fin (n + 1), M := Finset.sum_le_sum fun i _ => by
              have hsn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
              rw [norm_smul, Real.norm_eq_abs, hsn, mul_one,
                ← HolderSpace.toBoundedContinuousFunction_apply, ← Real.norm_eq_abs]
              exact ((b i).toBoundedContinuousFunction.norm_coe_le_norm _).trans (hb_bd i)
          _ = (n + 1 : ℝ) * M := by simp)
      (fun y _ => neg_nonneg.2 (hc_nonpos (projClosedBall y)))
      hβ hF u.toBallC2.continuous_extend.continuousOn
      (fun y hy => by
        rw [hInt] at hy
        exact u.toBallC2.contDiffOn_extend.contDiffAt (isOpen_ball.mem_nhds hy))
      (fun y hy => by
        rw [hInt] at hy
        have hpy : projClosedBall y = ⟨y, ball_subset_closedBall hy⟩ :=
          Subtype.ext (projClosedBallVal_of_mem (ball_subset_closedBall hy))
        have hEq :
            ∑ i, ∑ j, aExt y i j *
              _root_.fderiv ℝ (_root_.fderiv ℝ u.toBallC2.extend) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            _root_.fderiv ℝ u.toBallC2.extend y (bExt y) - cExt y * u.toBallC2.extend y =
            ballEllipticZeroOpCLM hα1 a b c u ⟨y, ball_subset_closedBall hy⟩ := by
          rw [ballEllipticZeroOpCLM_apply, u.toBallC2.fderiv_fderiv_extend_eq hy,
            u.toBallC2.fderiv_extend_eq hy, u.toBallC2.extend_of_mem (ball_subset_closedBall hy)]
          simp only [aExt, bExt, cExt, Matrix.of_apply, hpy, map_sum, map_smul, smul_eq_mul,
            neg_mul, sub_neg_eq_add]
        rw [hEq, ← HolderSpace.toBoundedContinuousFunction_apply]
        exact (ballEllipticZeroOpCLM hα1 a b c u).toBoundedContinuousFunction.norm_coe_le_norm _)
      (fun y hy => by
        rw [hFr, mem_sphere_zero_iff_norm] at hy
        have hycl : y ∈ closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hy]
        rw [u.toBallC2.extend_of_mem hycl]
        change |u ⟨y, hycl⟩| ≤ 0
        rw [u.eq_zero_of_norm_eq_one ⟨y, hycl⟩ hy, abs_zero])
      hx
  have hdiam : Metric.diam (closedBall (0 : E) 1) ≤ 2 := by
    simpa using Metric.diam_closedBall (x := (0 : E)) zero_le_one
  have hexp_le :
      Real.exp (((n + 1 : ℝ) * M / lam + 1) * Metric.diam (closedBall (0 : E) 1)) ≤
        Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdiam (by positivity))
  have hcoeff_nn : 0 ≤ (Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) - 1) / lam := by
    have h1 : (1 : ℝ) ≤ Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) :=
      Real.one_le_exp (by positivity)
    exact div_nonneg (by linarith) hlam.le
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hcoeff_nn hF)).2 fun x => ?_
  have hx := hbd x.val x.property
  rw [u.toBallC2.extend_of_mem x.property, zero_add] at hx
  have h1 : (Real.exp (((n + 1 : ℝ) * M / lam + 1) * Metric.diam (closedBall (0 : E) 1)) - 1) *
      F / lam ≤
      ((Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) - 1) / lam) * F := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hF) hlam.le
  simpa only [Real.norm_eq_abs] using hx.trans h1

end EllipticOperators


/-! ### Section 4: Global Schauder A Priori Estimates and Continuity Path Bound -/

section GlobalSchauder

variable {n : ℕ} {α : ℝ≥0}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

private theorem abs_sub_mul_le_real {a1 b1 a2 b2 Ma Mb Ka Kb d : ℝ}
    (hMa : |a1| ≤ Ma) (hMb : |b2| ≤ Mb) (hKa : |a1 - a2| ≤ Ka * d) (hKb : |b1 - b2| ≤ Kb * d) :
    |a1 * b1 - a2 * b2| ≤ (Ma * Kb + Ka * Mb) * d := by
  have hsplit : a1 * b1 - a2 * b2 = a1 * (b1 - b2) + (a1 - a2) * b2 := by ring
  rw [hsplit]
  have h1 : |a1 * (b1 - b2)| ≤ Ma * (Kb * d) := by
    rw [abs_mul]; exact mul_le_mul hMa hKb (abs_nonneg _) ((abs_nonneg _).trans hMa)
  have h2 : |(a1 - a2) * b2| ≤ (Ka * d) * Mb := by
    rw [abs_mul]; exact mul_le_mul hKa hMb (abs_nonneg _) ((abs_nonneg _).trans hKa)
  exact (abs_add_le _ _).trans (by linarith)

private theorem exists_ballSchauder_constants (hα : 0 < α) {lam M C₀ r C_bdy : ℝ}
    (hlam : 0 < lam) (hM : 0 < M) (hC₀ : 0 < C₀) (hr_pos : 0 < r) (hCbdy_nn : 0 ≤ C_bdy) :
    ∃ Lam R_int ρ_int : ℝ,
      ((n : ℝ) + 1) ^ 2 * M ≤ Lam ∧ 0 < R_int ∧ R_int ≤ r / 4 ∧ 0 < ρ_int ∧ ρ_int < R_int ∧
      2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2)) * ((n : ℝ) + 1) ^ 2 *
        ((1 + 2 ^ (α : ℝ)) * (M.toNNReal : ℝ≥0) * R_int ^ (α : ℝ)) ≤ lam := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let Lam := max lam (((n : ℝ) + 1) ^ 2 * M)
  have hLam_pos : 0 < Lam := hlam.trans_le (le_max_left _ _)
  let κ_int := 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
    ((n : ℝ) + 1) ^ 2 * ((1 + 2 ^ (α : ℝ)) * M)
  have hκ_pos : 0 < κ_int := by
    have h1 : 0 < (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2) :=
      Real.rpow_pos_of_pos (div_pos hLam_pos hlam) _
    have h2 : 0 < 1 + (2 : ℝ) ^ (α : ℝ) := by linarith [Real.rpow_pos_of_pos two_pos (α : ℝ)]
    have h3 : 0 < ((n : ℝ) + 1) ^ 2 := sq_pos_of_pos hN
    exact mul_pos (mul_pos (mul_pos two_pos (mul_pos hC₀ h1)) h3) (mul_pos h2 hM)
  let R_int := min (r / 4) ((lam / κ_int) ^ (α : ℝ)⁻¹)
  have hRint_pos : 0 < R_int :=
    lt_min (div_pos hr_pos (by norm_num)) (Real.rpow_pos_of_pos (div_pos hlam hκ_pos) _)
  have hsmall :
      2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2)) * ((n : ℝ) + 1) ^ 2 *
        ((1 + 2 ^ (α : ℝ)) * (M.toNNReal : ℝ≥0) * R_int ^ (α : ℝ)) ≤ lam := by
    have hpow : R_int ^ (α : ℝ) ≤ lam / κ_int :=
      (Real.rpow_le_rpow hRint_pos.le (min_le_right _ _) α.coe_nonneg).trans_eq <| by
        rw [← Real.rpow_mul (div_pos hlam hκ_pos).le, inv_mul_cancel₀ (by exact_mod_cast hα.ne'),
          Real.rpow_one]
    rw [Real.coe_toNNReal M hM.le]
    calc 2 * (C₀ * (Lam / lam) ^ (1 + ((n : ℝ) + 1) / 4 + (α : ℝ) / 2)) * ((n : ℝ) + 1) ^ 2 *
          ((1 + 2 ^ (α : ℝ)) * M * R_int ^ (α : ℝ))
        = κ_int * R_int ^ (α : ℝ) := by simp only [κ_int]; ring
      _ ≤ κ_int * (lam / κ_int) := mul_le_mul_of_nonneg_left hpow hκ_pos.le
      _ = lam := mul_div_cancel₀ lam hκ_pos.ne'
  have _ := hCbdy_nn
  exact ⟨Lam, R_int, R_int / 2, le_max_right _ _, hRint_pos, min_le_left _ _,
    half_pos hRint_pos, half_lt_self hRint_pos, hsmall⟩

private theorem exists_ballSchauder_absorb_constants (hα : 0 < α)
    {M r ρ_int C_bdy C_int : ℝ} (hM : 0 < M) (hr_pos : 0 < r) (hρ_pos : 0 < ρ_int)
    (hCbdy_nn : 0 ≤ C_bdy) (hCint_nn : 0 ≤ C_int) :
    ∃ δ C_lo C_all C_1 ε C_H2 C_glob : ℝ,
      0 < δ ∧ δ ≤ r / 4 ∧ δ ≤ ρ_int / 2 ∧
      C_lo = 1 + 4 * ((n : ℝ) + 1) * M + 4 * M ∧
      0 ≤ C_all ∧ 2 / δ ^ (α : ℝ) ≤ C_all ∧ C_int * C_lo ≤ C_all ∧ C_bdy ≤ C_all ∧
      0 ≤ C_1 ∧ C_1 = (4 / 3 : ℝ) * C_all ∧
      0 < ε ∧ ε ≤ 1 / 4 ∧ 25 * C_1 * ε ^ (α : ℝ) ≤ 1 / 2 ∧
      C_H2 = 2 * C_1 * (1 + 7 / ε + 2 / ε ^ 2) ∧
      0 ≤ C_glob ∧ 1 ≤ C_glob ∧ 28 + 19 * C_H2 ≤ C_glob ∧ 32 + 7 * C_H2 ≤ C_glob := by
  let δ := min (r / 4) (ρ_int / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hr_pos (by norm_num)) (half_pos hρ_pos)
  let C_lo := 1 + 4 * ((n : ℝ) + 1) * M + 4 * M
  let C_all := max (2 / δ ^ (α : ℝ)) (max (C_int * C_lo) C_bdy)
  have hCall_nn : 0 ≤ C_all :=
    le_trans (div_nonneg zero_le_two (Real.rpow_nonneg hδ_pos.le _)) (le_max_left _ _)
  let C_1 := (4 / 3 : ℝ) * C_all
  have hC1_nn : 0 ≤ C_1 := mul_nonneg (by norm_num) hCall_nn
  let D_eps := max (1 : ℝ) (50 * C_1)
  have hDeps_pos : 0 < D_eps := zero_lt_one.trans_le (le_max_left _ _)
  let ε := min (1 / 4 : ℝ) (D_eps ^ (-(α : ℝ)⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hDeps_pos _)
  have hε_pow : ε ^ (α : ℝ) ≤ D_eps⁻¹ :=
    (Real.rpow_le_rpow hε_pos.le (min_le_right _ _) α.coe_nonneg).trans_eq <| by
      rw [← Real.rpow_mul hDeps_pos.le, neg_mul, inv_mul_cancel₀ (by exact_mod_cast hα.ne'),
        Real.rpow_neg_one]
  have hε_abs : 25 * C_1 * ε ^ (α : ℝ) ≤ 1 / 2 := by
    have hq : 25 * C_1 ≤ D_eps / 2 := by
      have h2 : 25 * C_1 = (50 * C_1) / 2 := by ring
      rw [h2]; exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    calc 25 * C_1 * ε ^ (α : ℝ) ≤ (25 * C_1) * D_eps⁻¹ :=
          mul_le_mul_of_nonneg_left hε_pow (mul_nonneg (by norm_num) hC1_nn)
      _ ≤ (D_eps / 2) * D_eps⁻¹ := mul_le_mul_of_nonneg_right hq (inv_nonneg.2 hDeps_pos.le)
      _ = 1 / 2 := by rw [div_mul_eq_mul_div, mul_inv_cancel₀ hDeps_pos.ne']
  let C_H2 := 2 * C_1 * (1 + 7 / ε + 2 / ε ^ 2)
  let C_glob := max (1 : ℝ) (max (28 + 19 * C_H2) (32 + 7 * C_H2))
  have _ := hM; have _ := hCbdy_nn; have _ := hCint_nn
  exact ⟨δ, C_lo, C_all, C_1, ε, C_H2, C_glob, hδ_pos, min_le_left _ _, min_le_right _ _, rfl,
    hCall_nn, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), hC1_nn, rfl, hε_pos, min_le_left _ _, hε_abs,
    rfl, zero_le_one.trans (le_max_left _ _), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

private theorem interior_top_pde_holder (hα1 : α < 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c : HolderSpace α (closedBall (0 : E) 1) ℝ} {M R_int : ℝ} (hM : 0 < M)
    (hb_bd : ∀ i, ‖b i‖ ≤ M) (hc_bd : ‖c‖ ≤ M) (u : BallC2ZeroHolderSpace α n)
    {x : E} (hball_in : closedBall x R_int ⊆ ball (0 : E) 1) :
    HolderOnWith
      (‖ballEllipticZeroOpCLM hα1.le a b c u‖ + (4 * ((n : ℝ) + 1) * M + 4 * M) *
        (‖u.toBallC2.toBCF‖ + ‖u.toBallC2.fderivBCF‖ +
          ‖u.toBallC2.secondFDeriv.toBoundedContinuousFunction‖)).toNNReal α
      (fun z => ∑ i, ∑ j, a i j (projClosedBall z) •
        _root_.fderiv ℝ (_root_.fderiv ℝ u.toBallC2.extend) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (ball x R_int) := by
  set u0 := u.toBallC2
  set f := ballEllipticZeroOpCLM hα1.le a b c u
  have hF0 : 0 ≤ ‖f‖ := norm_nonneg _
  have hM0 : 0 ≤ ‖u0.toBCF‖ := norm_nonneg _
  have hM1 : 0 ≤ ‖u0.fderivBCF‖ := norm_nonneg _
  have hM2 : 0 ≤ ‖u0.secondFDeriv.toBoundedContinuousFunction‖ := norm_nonneg _
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hKnn : 0 ≤ ‖f‖ + (4 * ((n : ℝ) + 1) * M + 4 * M) *
      (‖u0.toBCF‖ + ‖u0.fderivBCF‖ + ‖u0.secondFDeriv.toBoundedContinuousFunction‖) :=
    add_nonneg hF0 (mul_nonneg
      (add_nonneg (mul_nonneg (by linarith only [hN1]) hM.le) (by linarith only [hM]))
      (by linarith only [hM0, hM1, hM2]))
  refine holderOnWith_of_norm_sub_le hKnn fun z₁ hz₁ z₂ hz₂ => ?_
  rw [Real.norm_eq_abs]
  have hz1b : z₁ ∈ ball (0 : E) 1 := hball_in (ball_subset_closedBall hz₁)
  have hz2b : z₂ ∈ ball (0 : E) 1 := hball_in (ball_subset_closedBall hz₂)
  set p₁ : closedBall (0 : E) 1 := ⟨z₁, ball_subset_closedBall hz1b⟩
  set p₂ : closedBall (0 : E) 1 := ⟨z₂, ball_subset_closedBall hz2b⟩
  have htop : ∀ (z : E) (hz : z ∈ ball (0 : E) 1),
      ∑ i, ∑ j, a i j (projClosedBall z) • _root_.fderiv ℝ (_root_.fderiv ℝ u0.extend) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      f ⟨z, ball_subset_closedBall hz⟩ -
        (∑ i, b i ⟨z, ball_subset_closedBall hz⟩ *
          u0.fderivBCF ⟨z, ball_subset_closedBall hz⟩ (EuclideanSpace.single i 1)) -
        c ⟨z, ball_subset_closedBall hz⟩ * u0 ⟨z, ball_subset_closedBall hz⟩ := fun z hz => by
    have hpz : projClosedBall z = ⟨z, ball_subset_closedBall hz⟩ :=
      Subtype.ext (projClosedBallVal_of_mem (ball_subset_closedBall hz))
    have hf_eq := ballEllipticZeroOpCLM_apply hα1.le a b c u ⟨z, ball_subset_closedBall hz⟩
    simp only [hpz, u0.fderiv_fderiv_extend_eq hz, smul_eq_mul]
    linarith
  rw [htop z₁ hz1b, htop z₂ hz2b]
  set dz : ℝ := ‖z₁ - z₂‖ ^ (α : ℝ)
  have hdz_nn : 0 ≤ dz := Real.rpow_nonneg (norm_nonneg _) _
  have hz12_le2 : ‖z₁ - z₂‖ ≤ 2 :=
    (norm_sub_le z₁ z₂).trans
      (by linarith [(mem_ball_zero_iff.1 hz1b).le, (mem_ball_zero_iff.1 hz2b).le])
  have hz12_2d : ‖z₁ - z₂‖ ≤ 2 * dz :=
    le_two_mul_rpow_of_le_two (norm_nonneg _) hz12_le2 hα1.le
  have hf12 : |f p₁ - f p₂| ≤ ‖f‖ * dz := by
    have h1 := f.holderWith_nnnorm.dist_le p₁ p₂
    rw [Real.dist_eq, coe_nnNorm, Subtype.dist_eq, dist_eq_norm] at h1
    exact h1
  have hc12 : |c p₁ * u0 p₁ - c p₂ * u0 p₂| ≤ (M * ‖u0.toBCF‖ + 2 * M * ‖u0.fderivBCF‖) * dz := by
    have hcb : |c p₁| ≤ M := by
      have h1 := c.toBoundedContinuousFunction.norm_coe_le_norm p₁
      rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
      exact h1.trans ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans hc_bd)
    have hcd : |c p₁ - c p₂| ≤ M * dz := by
      have h1 := c.holderWith_nnnorm.dist_le p₁ p₂
      rw [Real.dist_eq, coe_nnNorm, Subtype.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hc_bd hdz_nn)
    have hub : |u0 p₂| ≤ ‖u0.toBCF‖ := by
      simpa [Real.norm_eq_abs] using u0.toBCF.norm_coe_le_norm p₂
    have hud : |u0 p₁ - u0 p₂| ≤ 2 * ‖u0.fderivBCF‖ * dz := by
      have h1 := u0.lipschitzWith_toBCF.dist_le_mul p₁ p₂
      rw [coe_nnNorm, Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hz12_2d hM1).trans_eq (by ring))
    exact (abs_sub_mul_le_real hcb hub hcd hud).trans_eq (by ring)
  have hb12 : |(∑ i, b i p₁ * u0.fderivBCF p₁ (EuclideanSpace.single i 1)) -
      (∑ i, b i p₂ * u0.fderivBCF p₂ (EuclideanSpace.single i 1))| ≤
      ((n : ℝ) + 1) * (2 * M * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ +
        M * ‖u0.fderivBCF‖) * dz := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (n + 1), |b i p₁ * u0.fderivBCF p₁ (EuclideanSpace.single i 1) -
          b i p₂ * u0.fderivBCF p₂ (EuclideanSpace.single i 1)|
        ≤ ∑ _i : Fin (n + 1), (2 * M * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ +
            M * ‖u0.fderivBCF‖) * dz := Finset.sum_le_sum fun i _ => by
          have hbb : |b i p₁| ≤ M := by
            have h1 := (b i).toBoundedContinuousFunction.norm_coe_le_norm p₁
            rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hb_bd i))
          have hbd : |b i p₁ - b i p₂| ≤ M * dz := by
            have h1 := (b i).holderWith_nnnorm.dist_le p₁ p₂
            rw [Real.dist_eq, coe_nnNorm, Subtype.dist_eq, dist_eq_norm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (hb_bd i) hdz_nn)
          have hDub : |u0.fderivBCF p₂ (EuclideanSpace.single i 1)| ≤ ‖u0.fderivBCF‖ := by
            simpa using ((u0.fderivBCF p₂).le_opNorm (EuclideanSpace.single i 1)).trans
              (by simp [u0.fderivBCF.norm_coe_le_norm])
          have hDud : |u0.fderivBCF p₁ (EuclideanSpace.single i 1) -
              u0.fderivBCF p₂ (EuclideanSpace.single i 1)| ≤
              2 * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ * dz := by
            have h1 : |u0.fderivBCF p₁ (EuclideanSpace.single i 1) -
                u0.fderivBCF p₂ (EuclideanSpace.single i 1)| ≤
                ‖u0.fderivBCF p₁ - u0.fderivBCF p₂‖ := by
              simpa using (u0.fderivBCF p₁ - u0.fderivBCF p₂).le_opNorm (EuclideanSpace.single i 1)
            have h2 := u0.lipschitzWith_fderivBCF.dist_le_mul p₁ p₂
            rw [coe_nnNorm, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at h2
            exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hz12_2d hM2).trans_eq (by ring))
          exact (abs_sub_mul_le_real hbb hDub hbd hDud).trans_eq (by ring)
      _ = ((n : ℝ) + 1) * (2 * M * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ +
          M * ‖u0.fderivBCF‖) * dz := by simp; ring
  have htri3 : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      |(a1 - a2 - a3) - (b1 - b2 - b3)| ≤ |a1 - b1| + |a2 - b2| + |a3 - b3| := by
    intro a1 a2 a3 b1 b2 b3
    rw [show (a1 - a2 - a3) - (b1 - b2 - b3) = ((a1 - b1) + -(a2 - b2)) + -(a3 - b3) by ring]
    have h1 := abs_add_le ((a1 - b1) + -(a2 - b2)) (-(a3 - b3))
    have h2 := abs_add_le (a1 - b1) (-(a2 - b2))
    rw [abs_neg] at h1 h2; linarith only [h1, h2]
  have hsum_le := htri3 (f p₁)
    (∑ i, b i p₁ * u0.fderivBCF p₁ (EuclideanSpace.single i 1)) (c p₁ * u0 p₁)
    (f p₂) (∑ i, b i p₂ * u0.fderivBCF p₂ (EuclideanSpace.single i 1)) (c p₂ * u0 p₂)
  have hbound : (‖f‖ + ((n : ℝ) + 1) * (2 * M * ‖u0.secondFDeriv.toBoundedContinuousFunction‖ +
      M * ‖u0.fderivBCF‖) + (M * ‖u0.toBCF‖ + 2 * M * ‖u0.fderivBCF‖)) * dz ≤
      (‖f‖ + (4 * ((n : ℝ) + 1) * M + 4 * M) *
        (‖u0.toBCF‖ + ‖u0.fderivBCF‖ + ‖u0.secondFDeriv.toBoundedContinuousFunction‖)) * dz := by
    refine mul_le_mul_of_nonneg_right ?_ hdz_nn
    nlinarith [mul_nonneg hM.le hM0, mul_nonneg hM.le hM1, mul_nonneg hM.le hM2, hN1]
  linarith only [hsum_le, hf12, hb12, hc12, hbound]

private theorem ballSchauder_norm_le_of_pair (hα1 : α < 1)
    {C_all C_1 ε C_H2 C_glob F : ℝ} (hCall_nn : 0 ≤ C_all) (hC1_nn : 0 ≤ C_1)
    (hC1_eq : C_1 = (4 / 3 : ℝ) * C_all) (hε_pos : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hε_abs : 25 * C_1 * ε ^ (α : ℝ) ≤ 1 / 2)
    (hCH2_eq : C_H2 = 2 * C_1 * (1 + 7 / ε + 2 / ε ^ 2))
    (hCglob_1 : 1 ≤ C_glob) (hCglob_2 : 28 + 19 * C_H2 ≤ C_glob)
    (hCglob_3 : 32 + 7 * C_H2 ≤ C_glob) (hF0 : 0 ≤ F)
    (u0 : BallC2HolderSpace α n)
    (hpair : ∀ x y : closedBall (0 : E) 1,
      dist (u0.secondFDeriv x) (u0.secondFDeriv y) ≤
        ((1 / 4 : ℝ) * (nnHolderNorm α (u0.secondFDeriv :
            closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ) +
          C_all * (F + ‖u0.toBCF‖ + ‖u0.fderivBCF‖ +
            ‖u0.secondFDeriv.toBoundedContinuousFunction‖)) *
          dist x y ^ (α : ℝ)) :
    ‖u0‖ ≤ C_glob * (F + ‖u0.toBCF‖) := by
  set M₀ : ℝ := ‖u0.toBCF‖
  set M₁ : ℝ := ‖u0.fderivBCF‖
  set M₂ : ℝ := ‖u0.secondFDeriv.toBoundedContinuousFunction‖
  set H₂ : ℝ := (nnHolderNorm α (u0.secondFDeriv :
    closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ)
  have hM0 : 0 ≤ M₀ := norm_nonneg _
  have hM1 : 0 ≤ M₁ := norm_nonneg _
  have hM2 : 0 ≤ M₂ := norm_nonneg _
  have hH2 : 0 ≤ H₂ := NNReal.coe_nonneg _
  have hH2_le1 : H₂ ≤ C_1 * (F + M₀ + M₁ + M₂) := by
    set R_rhs : ℝ := (1 / 4 : ℝ) * H₂ + C_all * (F + M₀ + M₁ + M₂)
    have hRnn : 0 ≤ R_rhs := add_nonneg (by linarith only [hH2])
      (mul_nonneg hCall_nn (by linarith only [hF0, hM0, hM1, hM2]))
    have hholW : HolderWith R_rhs.toNNReal α
        (u0.secondFDeriv : closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) := by
      intro x y
      rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hRnn, ← ENNReal.ofReal_mul hRnn]
      exact ENNReal.ofReal_le_ofReal (hpair x y)
    have hle : H₂ ≤ R_rhs := by
      have hnn := hholW.nnholderNorm_le
      calc H₂ ≤ (R_rhs.toNNReal : ℝ) := by exact_mod_cast hnn
        _ = R_rhs := Real.coe_toNNReal _ hRnn
    rw [hC1_eq]; simp only [R_rhs] at hle
    linarith only [hle]
  have hM2_int : M₂ ≤ 2 * M₀ / ε ^ 2 + 6 * H₂ * ε ^ (α : ℝ) :=
    u0.norm_secondFDeriv_le_interp hα1.le hε_pos hε4
  have hM1_int : M₁ ≤ 7 * M₀ / ε + 19 * H₂ * ε ^ (1 + (α : ℝ)) :=
    u0.norm_fderiv_le_interp hα1.le hε_pos hε4
  have hpow_le : ε ^ (1 + (α : ℝ)) ≤ ε ^ (α : ℝ) := by
    rw [Real.rpow_add hε_pos, Real.rpow_one]
    have h1 : ε ≤ 1 := hε4.trans (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hε_pos.le (α : ℝ))).trans_eq
      (one_mul _)
  have hH2_final : H₂ ≤ C_H2 * (F + M₀) := by
    have h19 : 19 * H₂ * ε ^ (1 + (α : ℝ)) ≤ 19 * H₂ * ε ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_le (by linarith only [hH2])
    have hstep : H₂ ≤ C_1 * (F + M₀ + (7 * M₀ / ε + 19 * H₂ * ε ^ (α : ℝ)) +
        (2 * M₀ / ε ^ 2 + 6 * H₂ * ε ^ (α : ℝ))) :=
      hH2_le1.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hM1_int, hM2_int, h19]) hC1_nn)
    have hrearr : H₂ ≤ C_1 * (F + (1 + 7 / ε + 2 / ε ^ 2) * M₀) +
        (25 * C_1 * ε ^ (α : ℝ)) * H₂ := by
      have hEq : C_1 * (F + M₀ + (7 * M₀ / ε + 19 * H₂ * ε ^ (α : ℝ)) +
          (2 * M₀ / ε ^ 2 + 6 * H₂ * ε ^ (α : ℝ))) =
          C_1 * (F + (1 + 7 / ε + 2 / ε ^ 2) * M₀) + (25 * C_1 * ε ^ (α : ℝ)) * H₂ := by ring
      linarith only [hstep, hEq]
    have hhalf : H₂ ≤ 2 * C_1 * (F + (1 + 7 / ε + 2 / ε ^ 2) * M₀) := by
      have h2 := mul_le_mul_of_nonneg_right hε_abs hH2
      linarith only [hrearr, h2]
    have hpos_eps : 0 ≤ 7 / ε + 2 / ε ^ 2 :=
      add_nonneg (div_nonneg (by norm_num) hε_pos.le) (div_nonneg zero_le_two (sq_nonneg ε))
    rw [hCH2_eq]
    have hFextra : 0 ≤ 2 * C_1 * (7 / ε + 2 / ε ^ 2) * F :=
      mul_nonneg (mul_nonneg (by linarith only [hC1_nn]) hpos_eps) hF0
    have hEq2 : 2 * C_1 * (1 + 7 / ε + 2 / ε ^ 2) * (F + M₀) =
        2 * C_1 * (F + (1 + 7 / ε + 2 / ε ^ 2) * M₀) + 2 * C_1 * (7 / ε + 2 / ε ^ 2) * F := by
      ring
    linarith only [hhalf, hFextra, hEq2]
  have hM2_q : M₂ ≤ 2 * M₀ / (1 / 4 : ℝ) ^ 2 + 6 * H₂ * (1 / 4 : ℝ) ^ (α : ℝ) :=
    u0.norm_secondFDeriv_le_interp hα1.le (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hM1_q : M₁ ≤ 7 * M₀ / (1 / 4 : ℝ) + 19 * H₂ * (1 / 4 : ℝ) ^ (1 + (α : ℝ)) :=
    u0.norm_fderiv_le_interp hα1.le (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
  have hq_pow : (1 / 4 : ℝ) ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) α.coe_nonneg
  have hq_pow1 : (1 / 4 : ℝ) ^ (1 + (α : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hM2_le : M₂ ≤ 32 * M₀ + 6 * H₂ := by
    have h32 : 2 * M₀ / (1 / 4 : ℝ) ^ 2 = 32 * M₀ := by ring
    have h6 : 6 * H₂ * (1 / 4 : ℝ) ^ (α : ℝ) ≤ 6 * H₂ :=
      (mul_le_mul_of_nonneg_left hq_pow (by linarith only [hH2])).trans_eq (mul_one _)
    linarith only [hM2_q, h32, h6]
  have hM1_le : M₁ ≤ 28 * M₀ + 19 * H₂ := by
    have h28 : 7 * M₀ / (1 / 4 : ℝ) = 28 * M₀ := by ring
    have h19 : 19 * H₂ * (1 / 4 : ℝ) ^ (1 + (α : ℝ)) ≤ 19 * H₂ :=
      (mul_le_mul_of_nonneg_left hq_pow1 (by linarith only [hH2])).trans_eq (mul_one _)
    linarith only [hM1_q, h28, h19]
  rw [BallC2HolderSpace.norm_eq_max]
  have hD2_norm : ‖u0.secondFDeriv‖ = M₂ + H₂ := by
    rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
  rw [hD2_norm]
  have hFM0 : 0 ≤ F + M₀ := add_nonneg hF0 hM0
  refine max_le ?_ (max_le ?_ ?_)
  · have hA := mul_le_mul_of_nonneg_right hCglob_1 hFM0
    linarith only [hA, hF0]
  · have hA := mul_le_mul_of_nonneg_right hCglob_2 hFM0
    linarith only [hA, hM1_le, hH2_final, hF0]
  · have hA := mul_le_mul_of_nonneg_right hCglob_3 hFM0
    linarith only [hA, hM2_le, hH2_final, hF0]

/-- **Global `C^{2,α}` Schauder a priori estimate on the unit ball.**
There is a constant `C ≥ 0` depending ONLY on `(n, α, lam, M)` such that for every elliptic
operator `(a, b, c)` with ellipticity `lam` and `C^{0,α}` coefficient bound `M`, and every
`u ∈ BallC2ZeroHolderSpace α n`,
`‖u‖ ≤ C * (‖ballEllipticZeroOpCLM hα1.le a b c u‖ + ‖u.toBallC2.toBCF‖)`. -/
theorem exists_ballSchauder_apriori (hα : 0 < α) (hα1 : α < 1)
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {c : HolderSpace α (closedBall (0 : E) 1) ℝ},
        (∀ (x : closedBall (0 : E) 1) (ξ : E),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ) →
        (∀ i j, ‖a i j‖ ≤ M) → (∀ i, ‖b i‖ ≤ M) → ‖c‖ ≤ M →
        ∀ u : BallC2ZeroHolderSpace α n,
          ‖u‖ ≤ C * (‖ballEllipticZeroOpCLM hα1.le a b c u‖ + ‖u.toBallC2.toBCF‖) := by
  obtain ⟨r, C_bdy, hr_pos, hr_le, hCbdy_nn, hbdy⟩ :=
    exists_boundary_patch_schauder (n := n) hα hα1 hlam hM
  obtain ⟨C₀, hC₀, hint⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv (n := n) hα hα1
  obtain ⟨Lam, R_int, ρ_int, hLam_ge_M, hRint_pos, hRint_le_r, hρ_pos, hρ_lt, hsmall⟩ :=
    exists_ballSchauder_constants (n := n) hα hlam hM hC₀ hr_pos hCbdy_nn
  obtain ⟨C_int, hCint⟩ := hint (lam := lam) (Lam := Lam) (L := M.toNNReal) (M := M.toNNReal)
    (R := R_int) hlam hsmall hρ_lt
  obtain ⟨δ, C_lo, C_all, C_1, ε, C_H2, C_glob, hδ_pos, hδ_r, hδ_ρ, hClo_eq, hCall_nn,
    hCall_δ, hCall_int, hCall_bdy, hC1_nn, hC1_eq, hε_pos, hε4, hε_abs, hCH2_eq,
    hCglob_nn, hCglob_1, hCglob_2, hCglob_3⟩ :=
    exists_ballSchauder_absorb_constants (n := n) hα hM hr_pos hρ_pos hCbdy_nn C_int.coe_nonneg
  refine ⟨C_glob, hCglob_nn, ?_⟩
  intro a b c ha_ell ha_bd hb_bd hc_bd u
  set u0 : BallC2HolderSpace α n := u.toBallC2
  set f := ballEllipticZeroOpCLM hα1.le a b c u
  set F : ℝ := ‖f‖
  set M₀ : ℝ := ‖u0.toBCF‖
  set M₁ : ℝ := ‖u0.fderivBCF‖
  set M₂ : ℝ := ‖u0.secondFDeriv.toBoundedContinuousFunction‖
  set H₂ : ℝ := (nnHolderNorm α (u0.secondFDeriv :
    closedBall (0 : E) 1 → E →L[ℝ] E →L[ℝ] ℝ) : ℝ)
  have hF0 : 0 ≤ F := norm_nonneg _
  have hM0 : 0 ≤ M₀ := norm_nonneg _
  have hM1 : 0 ≤ M₁ := norm_nonneg _
  have hM2 : 0 ≤ M₂ := norm_nonneg _
  have hH2 : 0 ≤ H₂ := NNReal.coe_nonneg _
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  -- Step 1: Patch Cases 1 (far), 2 (interior), 3 (near boundary) to bound `H₂`.
  have hpair : ∀ x y : closedBall (0 : E) 1,
      dist (u0.secondFDeriv x) (u0.secondFDeriv y) ≤
        ((1 / 4 : ℝ) * H₂ + C_all * (F + M₀ + M₁ + M₂)) * dist x y ^ (α : ℝ) := by
    intro x y
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    by_cases hfar : δ ≤ ‖(x : E) - (y : E)‖
    · -- Case 1: `‖x - y‖ ≥ δ`.
      have h1 : ‖u0.secondFDeriv x - u0.secondFDeriv y‖ ≤ 2 * M₂ := by
        calc ‖u0.secondFDeriv x - u0.secondFDeriv y‖
            ≤ ‖u0.secondFDeriv x‖ + ‖u0.secondFDeriv y‖ := norm_sub_le _ _
          _ ≤ M₂ + M₂ := add_le_add
              (by rw [← HolderSpace.toBoundedContinuousFunction_apply]
                  exact u0.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm x)
              (by rw [← HolderSpace.toBoundedContinuousFunction_apply]
                  exact u0.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm y)
          _ = 2 * M₂ := by ring
      have hδp : δ ^ (α : ℝ) ≤ ‖(x : E) - (y : E)‖ ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ_pos.le hfar α.coe_nonneg
      have hδp_pos : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ_pos _
      have h2δM : 0 ≤ (2 / δ ^ (α : ℝ)) * M₂ :=
        mul_nonneg (div_nonneg zero_le_two hδp_pos.le) hM2
      have hcoef : (2 / δ ^ (α : ℝ)) * M₂ ≤ (1 / 4 : ℝ) * H₂ + C_all * (F + M₀ + M₁ + M₂) := by
        have hA : (2 / δ ^ (α : ℝ)) * M₂ ≤ C_all * M₂ := mul_le_mul_of_nonneg_right hCall_δ hM2
        have hB : C_all * M₂ ≤ C_all * (F + M₀ + M₁ + M₂) :=
          mul_le_mul_of_nonneg_left (by linarith only [hF0, hM0, hM1]) hCall_nn
        linarith only [hA, hB, hH2]
      calc ‖u0.secondFDeriv x - u0.secondFDeriv y‖ ≤ 2 * M₂ := h1
        _ = (2 / δ ^ (α : ℝ)) * M₂ * δ ^ (α : ℝ) := by
            rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hδp_pos.ne']
        _ ≤ (2 / δ ^ (α : ℝ)) * M₂ * ‖(x : E) - (y : E)‖ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left hδp h2δM
        _ ≤ ((1 / 4 : ℝ) * H₂ + C_all * (F + M₀ + M₁ + M₂)) * ‖(x : E) - (y : E)‖ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg _) _)
    · have hnear : ‖(x : E) - (y : E)‖ < δ := not_le.1 hfar
      by_cases hint_case : ‖(x : E)‖ ≤ 1 - r / 2
      · -- Case 2: Interior ball `closedBall x R_int ⊆ ball 0 1`.
        have hball_in : closedBall (x : E) R_int ⊆ ball (0 : E) 1 := fun z hz => by
          rw [mem_closedBall, dist_eq_norm] at hz
          rw [mem_ball, dist_zero_right]
          have htri : ‖z‖ ≤ ‖z - (x : E)‖ + ‖(x : E)‖ := by simpa using norm_add_le (z - x) x
          linarith only [htri, hz, hint_case, hRint_le_r, hr_pos]
        let aExt : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          fun z => Matrix.of fun i j => a i j (projClosedBall z)
        have ha_hol : ∀ i j, HolderOnWith M.toNNReal α (fun z => aExt z i j)
            (closedBall (x : E) R_int) := fun i j =>
          holderOnWith_of_norm_sub_le hM.le fun z₁ _ z₂ _ => by
            rw [Real.norm_eq_abs]
            have h1 := (a i j).holderWith_nnnorm.dist_le (projClosedBall z₁) (projClosedBall z₂)
            rw [Real.dist_eq, coe_nnNorm] at h1
            have hp := projClosedBall_lipschitz.dist_le_mul z₁ z₂
            rw [NNReal.coe_one, one_mul, dist_eq_norm] at hp
            exact h1.trans (mul_le_mul (ha_bd i j)
              (Real.rpow_le_rpow dist_nonneg hp α.coe_nonneg)
              (Real.rpow_nonneg dist_nonneg _) hM.le)
        have ha_ent : ∀ z ∈ closedBall (x : E) R_int, ∀ i j, |aExt z i j| ≤ M.toNNReal :=
          fun z _ i j => by
            rw [Real.coe_toNNReal M hM.le]
            have h1 := (a i j).toBoundedContinuousFunction.norm_coe_le_norm (projClosedBall z)
            rw [HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((HolderSpace.norm_toBoundedContinuousFunction_le _).trans (ha_bd i j))
        have hN_nn : 0 ≤ M₀ + M₁ + M₂ := by linarith only [hM0, hM1, hM2]
        set N_nn : ℝ≥0 := (M₀ + M₁ + M₂).toNNReal
        have hV_hol : HolderOnWith H₂.toNNReal α (iteratedFDeriv ℝ 2 u0.extend)
            (ball (x : E) R_int) := by
          rw [← holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
          refine holderOnWith_of_norm_sub_le hH2 fun z₁ hz₁ z₂ hz₂ => ?_
          have hz1b : z₁ ∈ ball (0 : E) 1 := hball_in (ball_subset_closedBall hz₁)
          have hz2b : z₂ ∈ ball (0 : E) 1 := hball_in (ball_subset_closedBall hz₂)
          rw [u0.fderiv_fderiv_extend_eq hz1b, u0.fderiv_fderiv_extend_eq hz2b, ← dist_eq_norm]
          simpa only [Subtype.dist_eq, dist_eq_norm] using
            u0.secondFDeriv.holderWith.dist_le ⟨z₁, ball_subset_closedBall hz1b⟩
              ⟨z₂, ball_subset_closedBall hz2b⟩
        set K_top : ℝ := F + (4 * ((n : ℝ) + 1) * M + 4 * M) * (M₀ + M₁ + M₂)
        have hKtop_nn : 0 ≤ K_top :=
          add_nonneg hF0 (mul_nonneg
            (add_nonneg (mul_nonneg (by linarith only [hN1]) hM.le) (by linarith only [hM])) hN_nn)
        have hKtop_hol : HolderOnWith K_top.toNNReal α
            (fun z => ∑ i, ∑ j, aExt z i j • _root_.fderiv ℝ (_root_.fderiv ℝ u0.extend) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            (ball (x : E) R_int) :=
          interior_top_pde_holder hα1 hM hb_bd hc_bd u hball_in
        have hloc := hCint (a := aExt) (x₀ := (x : E))
          (fun ξ => ha_ell (projClosedBall x) ξ)
          (fun ξ => (quadForm_le_nd_sq_mul hM.le ha_bd (projClosedBall x) ξ).trans
            (mul_le_mul_of_nonneg_right hLam_ge_M (sq_nonneg _)))
          ha_hol ha_ent (u := u0.extend) (N := N_nn) (K := K_top.toNNReal) (V := H₂.toNNReal)
          (u0.contDiffOn_extend.mono (ball_subset_closedBall.trans hball_in))
          (fun z hz => by
            rw [Real.coe_toNNReal _ hN_nn,
              u0.extend_of_mem (ball_subset_closedBall (hball_in (ball_subset_closedBall hz)))]
            have h1 := u0.toBCF.norm_coe_le_norm
              ⟨z, ball_subset_closedBall (hball_in (ball_subset_closedBall hz))⟩
            rw [Real.norm_eq_abs] at h1; linarith)
          (fun z hz => by
            rw [Real.coe_toNNReal _ hN_nn,
              u0.fderiv_extend_eq (hball_in (ball_subset_closedBall hz))]
            linarith [u0.fderivBCF.norm_coe_le_norm
              ⟨z, ball_subset_closedBall (hball_in (ball_subset_closedBall hz))⟩])
          (fun z hz => by
            rw [Real.coe_toNNReal _ hN_nn]
            have hnorm : ‖iteratedFDeriv ℝ 2 u0.extend z‖ =
                ‖_root_.fderiv ℝ (_root_.fderiv ℝ u0.extend) z‖ := by
              rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
            rw [hnorm, u0.fderiv_fderiv_extend_eq (hball_in (ball_subset_closedBall hz)),
              ← HolderSpace.toBoundedContinuousFunction_apply]
            linarith [u0.secondFDeriv.toBoundedContinuousFunction.norm_coe_le_norm
              ⟨z, ball_subset_closedBall (hball_in (ball_subset_closedBall hz))⟩])
          hV_hol hKtop_hol
        rw [← holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two] at hloc
        have hx_in : (x : E) ∈ closedBall (x : E) ρ_int := mem_closedBall_self hρ_pos.le
        have hy_in : (y : E) ∈ closedBall (x : E) ρ_int := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
          linarith only [hnear, hδ_ρ, hρ_pos]
        have hxy := norm_sub_le_of_holderOnWith hloc hx_in hy_in
        have hx_b : (x : E) ∈ ball (0 : E) 1 := hball_in (mem_closedBall_self hRint_pos.le)
        have hy_b : (y : E) ∈ ball (0 : E) 1 :=
          hball_in (closedBall_subset_closedBall hρ_lt.le hy_in)
        rw [u0.fderiv_fderiv_extend_eq hx_b, u0.fderiv_fderiv_extend_eq hy_b] at hxy
        push_cast at hxy
        rw [Real.coe_toNNReal _ hKtop_nn, Real.coe_toNNReal _ hN_nn] at hxy
        have hK_le : K_top + (M₀ + M₁ + M₂) ≤ C_lo * (F + M₀ + M₁ + M₂) := by
          rw [hClo_eq]
          have h1 : 0 ≤ (4 * ((n : ℝ) + 1) * M + 4 * M) * F :=
            mul_nonneg (add_nonneg (mul_nonneg (by linarith only [hN1]) hM.le)
              (by linarith only [hM])) hF0
          simp only [K_top]
          linarith only [h1]
        refine hxy.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
        calc (C_int : ℝ) * (K_top + (M₀ + M₁ + M₂))
            ≤ (C_int : ℝ) * (C_lo * (F + M₀ + M₁ + M₂)) :=
              mul_le_mul_of_nonneg_left hK_le C_int.coe_nonneg
          _ = ((C_int : ℝ) * C_lo) * (F + M₀ + M₁ + M₂) := by ring
          _ ≤ (1 / 4 : ℝ) * H₂ + C_all * (F + M₀ + M₁ + M₂) := by
              have hA := mul_le_mul_of_nonneg_right hCall_int
                (by linarith only [hF0, hM0, hM1, hM2] : 0 ≤ F + M₀ + M₁ + M₂)
              linarith only [hA, hH2]
      · -- Case 3: Near boundary `1 - r / 2 < ‖x‖`.
        have hx_gt : 1 - r / 2 < ‖(x : E)‖ := not_le.1 hint_case
        have hx_pos : 0 < ‖(x : E)‖ := by linarith only [hx_gt, hr_le]
        set p : E := ‖(x : E)‖⁻¹ • (x : E)
        have hp_norm : ‖p‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        have hx_p : ‖(x : E) - p‖ ≤ r / 2 := by
          have hEq : (x : E) - p = (1 - ‖(x : E)‖⁻¹) • (x : E) := by simp only [p]; module
          have hx1 : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
          have hinv_ge : 1 ≤ ‖(x : E)‖⁻¹ := one_le_inv₀ hx_pos |>.2 hx1
          rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hinv_ge]),
            neg_sub, sub_mul, inv_mul_cancel₀ hx_pos.ne', one_mul]
          linarith only [hx_gt]
        have hx_mem : (x : E) ∈ closedBall p r ∩ closedBall (0 : E) 1 :=
          ⟨mem_closedBall_iff_norm.2 (by linarith only [hx_p, hr_pos]), x.property⟩
        have hy_mem : (y : E) ∈ closedBall p r ∩ closedBall (0 : E) 1 := by
          refine ⟨mem_closedBall_iff_norm.2 ?_, y.property⟩
          have htri : ‖(y : E) - p‖ ≤ ‖(y : E) - (x : E)‖ + ‖(x : E) - p‖ := by
            simpa using norm_add_le ((y : E) - (x : E)) ((x : E) - p)
          rw [norm_sub_rev (y : E) (x : E)] at htri
          linarith only [htri, hnear, hδ_r, hx_p, hr_pos]
        have hbp := hbdy ha_ell ha_bd hb_bd hc_bd u
          (fun w => (ballEllipticZeroOpCLM_apply hα1.le a b c u w).symm) hp_norm x hx_mem y hy_mem
        rw [u0.extendSecondFDeriv_of_mem x.property, u0.extendSecondFDeriv_of_mem y.property] at hbp
        have hA := mul_le_mul_of_nonneg_right hCall_bdy
          (by linarith only [hF0, hM0, hM1, hM2] : 0 ≤ F + M₀ + M₁ + M₂)
        exact hbp.trans (mul_le_mul_of_nonneg_right (by linarith only [hA])
          (Real.rpow_nonneg (norm_nonneg _) _))
  rw [← BallC2ZeroHolderSpace.norm_toBallC2]
  exact ballSchauder_norm_le_of_pair hα1 hCall_nn hC1_nn hC1_eq hε_pos hε4 hε_abs hCH2_eq
    hCglob_1 hCglob_2 hCglob_3 hF0 u0 hpair

/-- **Full `C^{2,α}` a priori estimate for zero-order term `c ≤ 0`.** -/
theorem exists_ballSchauder_zeroOrder_apriori (hα : 0 < α) (hα1 : α < 1)
    {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
        {c : HolderSpace α (closedBall (0 : E) 1) ℝ},
        (∀ (x : closedBall (0 : E) 1) (ξ : E),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ) →
        (∀ i j, ‖a i j‖ ≤ M) → (∀ i, ‖b i‖ ≤ M) → ‖c‖ ≤ M →
        (∀ x, c x ≤ 0) →
        ∀ u : BallC2ZeroHolderSpace α n,
          ‖u‖ ≤ C * ‖ballEllipticZeroOpCLM hα1.le a b c u‖ := by
  obtain ⟨C₁, hC₁, hsch⟩ := exists_ballSchauder_apriori (n := n) hα hα1 hlam hM
  set C₀ : ℝ := (Real.exp (((n + 1 : ℝ) * M / lam + 1) * 2) - 1) / lam
  have hC₀ : 0 ≤ C₀ := div_nonneg (by linarith [Real.one_le_exp (by positivity :
    0 ≤ (((n + 1 : ℝ) * M / lam + 1) * 2))]) hlam.le
  refine ⟨C₁ * (1 + C₀), by positivity, fun {a b c} ha_ell ha_bd hb_bd hc_bd hc_np u => ?_⟩
  have hmax := norm_toBCF_le_of_ballEllipticZero hα1.le hlam hM.le ha_ell
    (fun i => (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hb_bd i)) hc_np u
  have hL_le : ‖(ballEllipticZeroOpCLM hα1.le a b c u).toBoundedContinuousFunction‖ ≤
      ‖ballEllipticZeroOpCLM hα1.le a b c u‖ :=
    HolderSpace.norm_toBoundedContinuousFunction_le _
  have hM0_le : ‖u.toBallC2.toBCF‖ ≤ C₀ * ‖ballEllipticZeroOpCLM hα1.le a b c u‖ :=
    hmax.trans (mul_le_mul_of_nonneg_left hL_le hC₀)
  calc ‖u‖ ≤ C₁ * (‖ballEllipticZeroOpCLM hα1.le a b c u‖ + ‖u.toBallC2.toBCF‖) :=
        hsch ha_ell ha_bd hb_bd hc_bd u
    _ ≤ C₁ * (‖ballEllipticZeroOpCLM hα1.le a b c u‖ +
          C₀ * ‖ballEllipticZeroOpCLM hα1.le a b c u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hM0_le) hC₁
    _ = C₁ * (1 + C₀) * ‖ballEllipticZeroOpCLM hα1.le a b c u‖ := by ring

/-- **Uniform a priori estimate along the continuity segment `t ↦ (1 - t) Δ + t L`.**
Ready to feed directly into `ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`. -/
theorem exists_ballSchauder_lineMap_apriori (hα : 0 < α) (hα1 : α < 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {b : Fin (n + 1) → HolderSpace α (closedBall (0 : E) 1) ℝ}
    {c : HolderSpace α (closedBall (0 : E) 1) ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 < M)
    (ha_ell : ∀ (x : closedBall (0 : E) 1) (ξ : E),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ)
    (ha_bd : ∀ i j, ‖a i j‖ ≤ M) (hb_bd : ∀ i, ‖b i‖ ≤ M) (hc_bd : ‖c‖ ≤ M)
    (hc_nonpos : ∀ x, c x ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : BallC2ZeroHolderSpace α n,
        ‖u‖ ≤ C * ‖AffineMap.lineMap (ballLaplacianZeroOpCLM hα1.le)
          (ballEllipticZeroOpCLM hα1.le a b c) t u‖ := by
  set lam' : ℝ := min 1 lam
  have hlam' : 0 < lam' := lt_min zero_lt_one hlam
  set M' : ℝ := 1 + M
  have hM' : 0 < M' := by linarith
  obtain ⟨C, hC, hap⟩ := exists_ballSchauder_zeroOrder_apriori (n := n) hα hα1 hlam' hM'
  refine ⟨C, hC, fun t ht u => ?_⟩
  rw [lineMap_ballLaplacianZeroOpCLM_eq]
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h1_norm : ‖(1 : HolderSpace α (closedBall (0 : E) 1) ℝ)‖ ≤ 1 := by
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1) (K := 0) zero_le_one
      (fun x => by simp) (fun x y => by simp)).trans (by simp)
  refine hap (fun x ξ => ?_) (fun i j => ?_) (fun i => ?_) ?_ (fun x => ?_) u
  · -- Ellipticity of `(1 - t) I + t a(x)`.
    have hId :
        (Matrix.of fun i j : Fin (n + 1) => if i = j then (1 : ℝ) else 0).toQuadraticForm' ξ =
        ‖ξ‖ ^ 2 := by
      rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsplit : (Matrix.of fun i j =>
        ((1 - t) • (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0) +
          t • a i j) x).toQuadraticForm' ξ =
        (1 - t) *
          (Matrix.of fun i j : Fin (n + 1) => if i = j then (1 : ℝ) else 0).toQuadraticForm' ξ +
        t * (Matrix.of fun i j => a i j x).toQuadraticForm' ξ := by
      simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
        HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul, add_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;>
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      · by_cases hij : i = j <;> simp [hij]; ring
      · ring
    rw [hsplit, hId]
    have ha := ha_ell x ξ
    have h1 : lam' ≤ 1 := min_le_left _ _
    have h2 : lam' ≤ lam := min_le_right _ _
    have hA : (1 - t) * (lam' * ‖ξ‖ ^ 2) ≤ (1 - t) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖ξ‖, h1]) h1t
    have hB : t * (lam' * ‖ξ‖ ^ 2) ≤
        t * (Matrix.of fun i j => a i j x).toQuadraticForm' ξ :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖ξ‖, h2, ha]) ht0
    linarith only [hA, hB]
  · calc ‖(1 - t) • (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0) +
          t • a i j‖
        ≤ ‖(1 - t) • (if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0)‖ +
            ‖t • a i j‖ := norm_add_le _ _
      _ = (1 - t) * ‖if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0‖ +
            t * ‖a i j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ ≤ 1 * 1 + 1 * M := by
          have hδ : ‖if i = j then (1 : HolderSpace α (closedBall (0 : E) 1) ℝ) else 0‖ ≤ 1 := by
            split_ifs
            · exact h1_norm
            · simp
          exact add_le_add (mul_le_mul (by linarith) hδ (norm_nonneg _) zero_le_one)
            (mul_le_mul ht1 (ha_bd i j) (norm_nonneg _) zero_le_one)
      _ = M' := by simp only [M']; ring
  · rw [norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_le_mul ht1 (hb_bd i) (norm_nonneg _) zero_le_one).trans (by simp only [M']; linarith)
  · rw [norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_le_mul ht1 hc_bd (norm_nonneg _) zero_le_one).trans (by simp only [M']; linarith)
  · rw [HolderSpace.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht0 (hc_nonpos x)

end GlobalSchauder

end TauCeti.PDE
