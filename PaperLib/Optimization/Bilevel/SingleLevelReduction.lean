/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Single-Level Reductions for Bilevel Optimization

Reusable single-level reduction equivalences for optimistic bilevel optimization programs
$P = (F, f, G, g)$ under standard Lean axioms:

1. **Value-function single-level reduction**: unconditional `EReal` inducible-region
   characterization (`mem_inducibleRegion_iff_lowerValueEReal`), bounded-below real
   characterization (`mem_inducibleRegion_iff_lowerValue`), and global optimistic equivalence
   (`isOptimisticOptimum_iff_lowerValue`).
2. **Karush–Kuhn–Tucker (KKT) single-level reduction**: parametric `NonlinearProgram` bridge
   (`toLowerNLP`), `lowerLagrangian`, `IsLowerKKT`, Slater-to-MFCQ criterion
   (`hasLowerMFCQ_of_slater`), convex KKT sufficiency (`mem_reactionSet_of_isLowerKKT_of_convex`),
   KKT necessity under lower-level MFCQ (`exists_isLowerKKT_of_mem_reactionSet_of_hasLowerMFCQ`),
   and global optimistic equivalence (`isOptimisticOptimum_iff_kkt`).
3. **Free-variable LP strong duality reduction**: `LinearBilevelProgram`, variable-splitting
   strong duality (`exists_dual_eq_of_isLowerOptimal`), inducible-region equivalence
   (`mem_inducibleRegion_iff_exists_dual`), and global optimistic equivalence
   (`isOptimisticOptimum_iff_exists_dual`).

## Main declarations

- `Optimization.Bilevel.BilevelProgram.mem_inducibleRegion_iff_lowerValueEReal`,
  `BilevelProgram.mem_inducibleRegion_iff_lowerValue`,
  `BilevelProgram.isOptimisticOptimum_iff_lowerValue`.
- `Optimization.Bilevel.BilevelProgram.toLowerNLP`, `BilevelProgram.lowerLagrangian`,
  `BilevelProgram.IsLowerKKT`, `BilevelProgram.hasLowerMFCQ_of_slater`,
  `BilevelProgram.mem_reactionSet_of_isLowerKKT_of_convex`,
  `BilevelProgram.exists_isLowerKKT_of_mem_reactionSet_of_hasLowerMFCQ`,
  `BilevelProgram.isOptimisticOptimum_iff_kkt`.
- `Optimization.Bilevel.LinearBilevelProgram`, `LinearBilevelProgram.toBilevelProgram`,
  `LinearBilevelProgram.IsSingleLevelDualFeasible`,
  `LinearBilevelProgram.exists_dual_eq_of_isLowerOptimal`,
  `LinearBilevelProgram.mem_inducibleRegion_iff_exists_dual`,
  `LinearBilevelProgram.isOptimisticOptimum_iff_exists_dual`.

## References

* Dhaval Pujara, Ankur Sinha, *A Review of Bilevel Optimization: Methods, Emerging Applications,
  and Recent Advancements*, arXiv:2511.03448 (2025) (source licensed under CC BY 4.0).
-/

open Filter Set
open scoped Topology BigOperators Matrix

namespace Optimization.Bilevel

public section

namespace BilevelProgram

section ValueFunctionReduction

variable {U L ιU ιL : Type*} (P : BilevelProgram U L ιU ιL)

/-- Value-function membership equivalence in `EReal`: `(x, y) ∈ I` iff `(x, y) ∈ Φ` and
`(f(x, y) : EReal) ≤ φ_EReal(x)` unconditionally. -/
theorem mem_inducibleRegion_iff_lowerValueEReal (z : U × L) :
    z ∈ P.inducibleRegion ↔
      z ∈ P.constraintSet ∧ (P.lowerObj z.1 z.2 : EReal) ≤ P.lowerValueEReal z.1 := by
  simp only [mem_inducibleRegion_iff, mem_reactionSet_iff, lowerValueEReal_apply, le_iInf_iff]
  refine and_congr_right fun hzΦ ↦
    ⟨fun h w hw ↦ EReal.coe_le_coe_iff.mpr (h.2 w hw),
      fun h ↦ ⟨P.mem_lowerFeasibleSet_of_mem_constraintSet hzΦ,
        fun w hw ↦ EReal.coe_le_coe_iff.mp (h w hw)⟩⟩

/-- Real-valued value-function membership equivalence when `f(x, ·)` is bounded below on `Ω(x)`
for every `x ∈ pr₁(Φ)`. -/
theorem mem_inducibleRegion_iff_lowerValue
    (hbdd : ∀ x ∈ Prod.fst '' P.constraintSet, BddBelow (P.lowerObj x '' P.lowerFeasibleSet x))
    (z : U × L) :
    z ∈ P.inducibleRegion ↔ z ∈ P.constraintSet ∧ P.lowerObj z.1 z.2 ≤ P.lowerValue z.1 := by
  simp only [mem_inducibleRegion_iff, mem_reactionSet_iff, lowerValue_apply]
  refine and_congr_right fun hzΦ ↦ ⟨fun h ↦ ?_,
    fun h ↦ ⟨P.mem_lowerFeasibleSet_of_mem_constraintSet hzΦ, fun w hw ↦ ?_⟩⟩
  · have hne : (P.lowerObj z.1 '' P.lowerFeasibleSet z.1).Nonempty :=
      ⟨_, ⟨z.2, P.mem_lowerFeasibleSet_of_mem_constraintSet hzΦ, rfl⟩⟩
    exact le_csInf hne (by rintro _ ⟨w, hw, rfl⟩; exact h.2 w hw)
  · have hBdd : BddBelow (P.lowerObj z.1 '' P.lowerFeasibleSet z.1) := hbdd z.1 ⟨z, hzΦ, rfl⟩
    exact h.trans (csInf_le hBdd ⟨w, hw, rfl⟩)

/-- **Value-function single-level reduction**: when `f(x, ·)` is bounded below on `Ω(x)` for
`x ∈ pr₁(Φ)`, `(x⋆, y⋆)` is an optimistic bilevel optimum iff it minimizes `F(x, y)` subject to
`(x, y) ∈ Φ` and `f(x, y) ≤ φ(x)`. -/
theorem isOptimisticOptimum_iff_lowerValue
    (hbdd : ∀ x ∈ Prod.fst '' P.constraintSet, BddBelow (P.lowerObj x '' P.lowerFeasibleSet x))
    (z : U × L) :
    P.IsOptimisticOptimum z ↔
      (z ∈ P.constraintSet ∧ P.lowerObj z.1 z.2 ≤ P.lowerValue z.1) ∧
        ∀ w, w ∈ P.constraintSet → P.lowerObj w.1 w.2 ≤ P.lowerValue w.1 →
          P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  simp only [isOptimisticOptimum_iff, P.mem_inducibleRegion_iff_lowerValue hbdd]
  refine and_congr_right fun _ ↦
    ⟨fun h w hwΦ hwf ↦ h w ⟨hwΦ, hwf⟩, fun h w ⟨hwΦ, hwf⟩ ↦ h w hwΦ hwf⟩

end ValueFunctionReduction

section KKTReduction

variable {U L ιU ιL : Type*}

/-- Parametric lower-level nonlinear program at fixed `x : U` with negated inequality constraints
`-g_q(x, ·) ≥ 0` matching `Optimization.NonlinearProgram`. -/
def toLowerNLP (P : BilevelProgram U L ιU ιL) (x : U) : NonlinearProgram L Empty ιL where
  obj := fun y ↦ P.lowerObj x y
  eqCon := Empty.elim
  ineqCon := fun q y ↦ -P.lowerCon q x y

@[simp, grind =]
lemma toLowerNLP_obj (P : BilevelProgram U L ιU ιL) (x : U) (y : L) :
    (P.toLowerNLP x).obj y = P.lowerObj x y := by rfl

@[simp, grind =]
lemma toLowerNLP_ineqCon (P : BilevelProgram U L ιU ιL) (x : U) (q : ιL) (y : L) :
    (P.toLowerNLP x).ineqCon q y = -P.lowerCon q x y := by rfl

/-- Feasibility of `y` in `P.toLowerNLP x` coincides with `y ∈ P.lowerFeasibleSet x`. -/
theorem toLowerNLP_isFeasible_iff (P : BilevelProgram U L ιU ιL) (x : U) (y : L) :
    (P.toLowerNLP x).IsFeasible y ↔ y ∈ P.lowerFeasibleSet x := by
  simp [NonlinearProgram.isFeasible_iff, mem_lowerFeasibleSet_iff, toLowerNLP]

section Lagrangian

variable [Fintype ιL]

/-- Lower-level Lagrangian `L(x, y, λ) = f(x, y) + ∑ q, λ_q g_q(x, y)`. -/
def lowerLagrangian (P : BilevelProgram U L ιU ιL) (x : U) (y : L) (lam : ιL → ℝ) : ℝ :=
  P.lowerObj x y + ∑ q : ιL, lam q * P.lowerCon q x y

theorem lowerLagrangian_def (P : BilevelProgram U L ιU ιL) (x : U) (y : L) (lam : ιL → ℝ) :
    P.lowerLagrangian x y lam = P.lowerObj x y + ∑ q : ιL, lam q * P.lowerCon q x y := by rfl

@[simp, grind =]
lemma lowerLagrangian_apply (P : BilevelProgram U L ιU ιL) (x : U) (y : L) (lam : ιL → ℝ) :
    P.lowerLagrangian x y lam = P.lowerObj x y + ∑ q : ιL, lam q * P.lowerCon q x y := by rfl

/-- `lowerLagrangian` coincides with `(P.toLowerNLP x).lagrangian y Empty.elim lam`. -/
theorem lowerLagrangian_eq_toLowerNLP_lagrangian (P : BilevelProgram U L ιU ιL) (x : U) (y : L)
    (lam : ιL → ℝ) :
    P.lowerLagrangian x y lam = (P.toLowerNLP x).lagrangian y Empty.elim lam := by
  simp [lowerLagrangian_apply, NonlinearProgram.lagrangian_apply, sub_eq_add_neg, mul_neg]

end Lagrangian

section NormedLower

variable [NormedAddCommGroup L] [NormedSpace ℝ L]

private theorem convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hconv : ConvexOn ℝ Set.univ g) {y z : E}
    (hdiff : DifferentiableAt ℝ g y) : g y + fderiv ℝ g y (z - y) ≤ g z := by
  let φ : ℝ → ℝ := fun t ↦ g (y + t • (z - y))
  have hray : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (z - y)).const_add y
  have hdiff0 : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • (z - y)) := by
    simpa using hdiff.hasFDerivAt
  have hφ : HasDerivAt φ (fderiv ℝ g y (z - y)) 0 :=
    hdiff0.comp_hasDerivAt 0 hray
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, slope φ 0 t ≤ g z - g y := fun t ht ↦ by
    rw [slope_def_field, sub_zero]
    have hc := @hconv.2 y trivial z trivial (1 - t) t (by linarith [ht.2]) ht.1.le (by ring)
    have hpt : (1 - t) • y + t • z = y + t • (z - y) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    have hφ0 : φ 0 = g y := by simp [φ]
    rw [hφ0]
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope φ 0 t ≤ g z - g y :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound
  have hlim : fderiv ℝ g y (z - y) ≤ g z - g y := le_of_tendsto hslope hev
  linarith

private lemma hasFDerivAt_slice_right [NormedAddCommGroup U] [NormedSpace ℝ U]
    {g : U → L → ℝ} {x : U} {y : L}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (x, y)) :
    HasFDerivAt (fun w ↦ g x w)
      ((fderiv ℝ (Function.uncurry g) (x, y)).comp (ContinuousLinearMap.inr ℝ U L)) y := by
  have hin : HasFDerivAt (fun w : L ↦ (x, w)) (ContinuousLinearMap.inr ℝ U L) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hg.hasFDerivAt.comp y hin

/-- **Slater implies lower-level MFCQ**: if each `g_q(x, ·)` is convex on `L`,
`(x, y) ↦ g_q(x, y)` is differentiable at `(x, y)` with `y ∈ Ω(x)`, and there exists `ŷ` with
`g_q(x, ŷ) < 0` for all `q`, then `P.HasLowerMFCQ x y` holds along `v = ŷ - y`. -/
theorem hasLowerMFCQ_of_slater [NormedAddCommGroup U] [NormedSpace ℝ U]
    (P : BilevelProgram U L ιU ιL) {x : U} {y : L} (hy : y ∈ P.lowerFeasibleSet x)
    (hconv : ∀ q, ConvexOn ℝ Set.univ (fun w ↦ P.lowerCon q x w))
    (hdiff : ∀ q, DifferentiableAt ℝ (Function.uncurry (P.lowerCon q)) (x, y))
    (hslater : ∃ yHat : L, ∀ q, P.lowerCon q x yHat < 0) :
    P.HasLowerMFCQ x y := by
  rw [hasLowerMFCQ_iff]
  refine ⟨hy, ?_⟩
  rcases hslater with ⟨yHat, hyHat⟩
  refine ⟨yHat - y, fun q hq ↦ ?_⟩
  have hcomp := hasFDerivAt_slice_right (hdiff q)
  have hineq := convexOn_add_fderiv_le (hconv q) hcomp.differentiableAt (z := yHat)
  rw [hcomp.fderiv] at hineq
  have hval : ((fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y)).comp
      (ContinuousLinearMap.inr ℝ U L)) (yHat - y) =
      fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y) (0, yHat - y) := rfl
  rw [hval, hq, zero_add] at hineq
  exact hineq.trans_lt (hyHat q)

section FiniteLower

variable [Fintype ιL]

/-- Lower-level KKT conditions at `(x, y, λ)`: lower feasibility, `λ ≥ 0`, complementarity
`λ_q g_q(x, y) = 0`, and lower Lagrangian stationarity `D_y L(x, y, λ) = 0`. -/
def IsLowerKKT (P : BilevelProgram U L ιU ιL) (x : U) (y : L) (lam : ιL → ℝ) : Prop :=
  y ∈ P.lowerFeasibleSet x ∧ (∀ q, 0 ≤ lam q) ∧ (∀ q, lam q * P.lowerCon q x y = 0) ∧
    fderiv ℝ (fun w ↦ P.lowerLagrangian x w lam) y = 0

theorem isLowerKKT_def (P : BilevelProgram U L ιU ιL) (x : U) (y : L) (lam : ιL → ℝ) :
    P.IsLowerKKT x y lam =
      (y ∈ P.lowerFeasibleSet x ∧ (∀ q, 0 ≤ lam q) ∧ (∀ q, lam q * P.lowerCon q x y = 0) ∧
        fderiv ℝ (fun w ↦ P.lowerLagrangian x w lam) y = 0) := by rfl

@[simp, grind =]
lemma isLowerKKT_iff {P : BilevelProgram U L ιU ιL} {x : U} {y : L} {lam : ιL → ℝ} :
    P.IsLowerKKT x y lam ↔
      y ∈ P.lowerFeasibleSet x ∧ (∀ q, 0 ≤ lam q) ∧ (∀ q, lam q * P.lowerCon q x y = 0) ∧
        fderiv ℝ (fun w ↦ P.lowerLagrangian x w lam) y = 0 := by rfl

/-- Bridge from `IsLowerKKT` to `(P.toLowerNLP x).IsKKTPoint y Empty.elim lam` under lower
differentiability. -/
theorem isLowerKKT_iff_toLowerNLP_isKKTPoint (P : BilevelProgram U L ιU ιL) {x : U} {y : L}
    {lam : ιL → ℝ} (hf : DifferentiableAt ℝ (P.lowerObj x) y)
    (hg : ∀ q, DifferentiableAt ℝ (fun w ↦ P.lowerCon q x w) y) :
    P.IsLowerKKT x y lam ↔ (P.toLowerNLP x).IsKKTPoint y Empty.elim lam := by
  let μ0 : Empty → ℝ := Empty.elim
  have hobj : (P.toLowerNLP x).obj = P.lowerObj x := rfl
  have hlag : fderiv ℝ (fun w ↦ P.lowerLagrangian x w lam) y =
      fderiv ℝ (P.lowerObj x) y -
        (∑ i : Empty, μ0 i • fderiv ℝ ((P.toLowerNLP x).eqCon i) y) -
        (∑ q : ιL, lam q • fderiv ℝ ((P.toLowerNLP x).ineqCon q) y) := by
    have hfun : (fun w ↦ P.lowerLagrangian x w lam) =
        fun w ↦ (P.toLowerNLP x).lagrangian w μ0 lam :=
      funext fun w ↦ P.lowerLagrangian_eq_toLowerNLP_lagrangian x w lam
    rw [hfun]
    exact (P.toLowerNLP x).fderiv_lagrangian μ0 lam hf
      (fun i ↦ Empty.elim i) (fun q ↦ (hg q).neg)
  simp only [isLowerKKT_iff, NonlinearProgram.isKKTPoint_iff, toLowerNLP_isFeasible_iff,
    toLowerNLP_ineqCon, hobj, mul_neg, neg_eq_zero, hlag, μ0]

/-- **Convex lower-level KKT sufficiency**: if `f(x, ·)` and every `g_q(x, ·)` are convex and
differentiable at `y`, then any lower KKT pair `(y, λ)` satisfies `y ∈ Ψ(x)`. -/
theorem mem_reactionSet_of_isLowerKKT_of_convex (P : BilevelProgram U L ιU ιL) {x : U} {y : L}
    {lam : ιL → ℝ} (hkkt : P.IsLowerKKT x y lam)
    (hf_conv : ConvexOn ℝ Set.univ (P.lowerObj x))
    (hg_conv : ∀ q, ConvexOn ℝ Set.univ (fun w ↦ P.lowerCon q x w))
    (hf_diff : DifferentiableAt ℝ (P.lowerObj x) y)
    (hg_diff : ∀ q, DifferentiableAt ℝ (fun w ↦ P.lowerCon q x w) y) :
    y ∈ P.reactionSet x := by
  rcases isLowerKKT_iff.mp hkkt with ⟨hyΩ, hlam_nn, hcomp, hstat⟩
  refine P.mem_reactionSet_iff.mpr ⟨hyΩ, fun z hzΩ ↦ ?_⟩
  let Lx : L → ℝ := fun w ↦ P.lowerLagrangian x w lam
  have hLx_conv : ConvexOn ℝ Set.univ Lx := by
    have hsum : ConvexOn ℝ Set.univ (fun w ↦ ∑ q : ιL, lam q * P.lowerCon q x w) := by
      classical
      have hind : ∀ s : Finset ιL,
          ConvexOn ℝ Set.univ (fun w ↦ ∑ q ∈ s, lam q * P.lowerCon q x w) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using convexOn_const (0 : ℝ) convex_univ
        | @insert q s hq ih =>
          have hq_conv : ConvexOn ℝ Set.univ (fun w ↦ lam q * P.lowerCon q x w) := by
            simpa only [smul_eq_mul] using (hg_conv q).smul (hlam_nn q)
          simpa only [Finset.sum_insert hq, Pi.add_def] using hq_conv.add ih
      exact hind Finset.univ
    exact hf_conv.add hsum
  have hLx_diff : DifferentiableAt ℝ Lx y := by
    refine hf_diff.add ?_
    exact DifferentiableAt.fun_sum fun q _ ↦ (differentiableAt_const _).mul (hg_diff q)
  have hLx_le : Lx y ≤ Lx z := by
    have hineq := convexOn_add_fderiv_le hLx_conv hLx_diff (z := z)
    rw [show fderiv ℝ Lx y = 0 from hstat] at hineq
    simpa using hineq
  have hsum_y : ∑ q : ιL, lam q * P.lowerCon q x y = 0 :=
    Finset.sum_eq_zero fun q _ ↦ hcomp q
  have hsum_z : ∑ q : ιL, lam q * P.lowerCon q x z ≤ 0 :=
    Finset.sum_nonpos fun q _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam_nn q) (P.mem_lowerFeasibleSet_iff.mp hzΩ q)
  dsimp [Lx] at hLx_le
  rw [lowerLagrangian_apply, lowerLagrangian_apply] at hLx_le
  linarith

/-- **Lower-level KKT necessity under lower-level MFCQ**: in a Banach space `L`, if `f(x, ·)` is
differentiable at `y`, each `g_q` is differentiable at `(x, y)` with `y ∈ Ψ(x)`, and lower-level
MFCQ holds at `(x, y)`, then there exists `λ ≥ 0` making `(x, y, λ)` a lower KKT triple. -/
theorem exists_isLowerKKT_of_mem_reactionSet_of_hasLowerMFCQ
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace L]
    (P : BilevelProgram U L ιU ιL) {x : U} {y : L} (hyΨ : y ∈ P.reactionSet x)
    (hf_diff : DifferentiableAt ℝ (P.lowerObj x) y)
    (hg_diff : ∀ q, DifferentiableAt ℝ (Function.uncurry (P.lowerCon q)) (x, y))
    (hmfcq : P.HasLowerMFCQ x y) :
    ∃ lam : ιL → ℝ, P.IsLowerKKT x y lam := by
  have hg_slice : ∀ q, DifferentiableAt ℝ (fun w ↦ P.lowerCon q x w) y :=
    fun q ↦ (hasFDerivAt_slice_right (hg_diff q)).differentiableAt
  have hnlp_mfcq : (P.toLowerNLP x).HasMFCQ y := by
    rw [NonlinearProgram.hasMFCQ_iff]
    refine ⟨linearIndependent_empty_type, ?_⟩
    rcases (hasLowerMFCQ_iff.mp hmfcq).2 with ⟨v, hv⟩
    refine ⟨v, fun i ↦ Empty.elim i, fun q hq ↦ ?_⟩
    have hfd : fderiv ℝ ((P.toLowerNLP x).ineqCon q) y =
        -((fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y)).comp
          (ContinuousLinearMap.inr ℝ U L)) :=
      (hasFDerivAt_slice_right (hg_diff q)).neg.fderiv
    rw [hfd]
    simp only [NonlinearProgram.mem_activeSet_iff, toLowerNLP_ineqCon, neg_eq_zero] at hq
    simpa [neg_pos] using hv q hq
  have hyΨ' := P.mem_reactionSet_iff.mp hyΨ
  have hfeas_y : (P.toLowerNLP x).IsFeasible y := (P.toLowerNLP_isFeasible_iff x y).mpr hyΨ'.1
  have hmin_y : IsLocalMinOn (P.toLowerNLP x).obj (P.toLowerNLP x).feasibleSet y := by
    have hmin_on : IsMinOn (P.toLowerNLP x).obj (P.toLowerNLP x).feasibleSet y := fun z hz ↦ by
      rw [NonlinearProgram.mem_feasibleSet_iff, toLowerNLP_isFeasible_iff] at hz
      exact hyΨ'.2 z hz
    exact hmin_on.isLocalMinOn
  obtain ⟨μ, lam, hkkt⟩ :=
    (P.toLowerNLP x).exists_isKKTPoint_of_isLocalMinOn_hasMFCQ hfeas_y hmin_y hf_diff
      (fun i ↦ Empty.elim i) (fun q ↦ (hg_slice q).neg) hnlp_mfcq
  have hμ_eq : μ = Empty.elim := funext fun i ↦ Empty.elim i
  rw [hμ_eq] at hkkt
  exact ⟨lam, (P.isLowerKKT_iff_toLowerNLP_isKKTPoint hf_diff hg_slice).mpr hkkt⟩

/-- **Global KKT single-level reduction equivalence**: under lower-level convexity,
differentiability, and MFCQ over `Φ`, `(x⋆, y⋆)` is an optimistic bilevel optimum iff there exists
`λ⋆` such that `(x⋆, y⋆, λ⋆)` minimizes `F(x, y)` over the KKT-feasible set. -/
theorem isOptimisticOptimum_iff_kkt [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace L]
    (P : BilevelProgram U L ιU ιL)
    (hf_conv : ∀ x, ConvexOn ℝ Set.univ (P.lowerObj x))
    (hg_conv : ∀ x q, ConvexOn ℝ Set.univ (fun w ↦ P.lowerCon q x w))
    (hf_diff : ∀ x y, DifferentiableAt ℝ (P.lowerObj x) y)
    (hg_diff : ∀ q x y, DifferentiableAt ℝ (Function.uncurry (P.lowerCon q)) (x, y))
    (hmfcq : ∀ x y, (x, y) ∈ P.constraintSet → y ∈ P.reactionSet x → P.HasLowerMFCQ x y)
    (z : U × L) :
    P.IsOptimisticOptimum z ↔
      ∃ lamStar : ιL → ℝ, z ∈ P.constraintSet ∧ P.IsLowerKKT z.1 z.2 lamStar ∧
        ∀ w lam, w ∈ P.constraintSet → P.IsLowerKKT w.1 w.2 lam →
          P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  have hg_slice : ∀ q x y, DifferentiableAt ℝ (fun w ↦ P.lowerCon q x w) y :=
    fun q x y ↦ (hasFDerivAt_slice_right (hg_diff q x y)).differentiableAt
  have hiff : ∀ w : U × L, w ∈ P.inducibleRegion ↔
      w ∈ P.constraintSet ∧ ∃ lam, P.IsLowerKKT w.1 w.2 lam := fun w ↦ by
    rw [mem_inducibleRegion_iff]
    refine ⟨fun ⟨hwΦ, hwΨ⟩ ↦ ⟨hwΦ, P.exists_isLowerKKT_of_mem_reactionSet_of_hasLowerMFCQ hwΨ
      (hf_diff w.1 w.2) (fun q ↦ hg_diff q w.1 w.2) (hmfcq w.1 w.2 hwΦ hwΨ)⟩,
      fun ⟨hwΦ, lam, hkkt⟩ ↦ ⟨hwΦ, P.mem_reactionSet_of_isLowerKKT_of_convex hkkt (hf_conv w.1)
        (hg_conv w.1) (hf_diff w.1 w.2) (fun q ↦ hg_slice q w.1 w.2)⟩⟩
  rw [isOptimisticOptimum_iff]
  constructor
  · rintro ⟨hzI, hz_min⟩
    obtain ⟨hzΦ, lamStar, hkkt⟩ := (hiff z).mp hzI
    exact ⟨lamStar, hzΦ, hkkt, fun w lam hwΦ hw_kkt ↦
      hz_min w ((hiff w).mpr ⟨hwΦ, lam, hw_kkt⟩)⟩
  · rintro ⟨lamStar, hzΦ, hkkt, hz_min⟩
    refine ⟨(hiff z).mpr ⟨hzΦ, lamStar, hkkt⟩, fun w hwI ↦ ?_⟩
    obtain ⟨hwΦ, lam, hw_kkt⟩ := (hiff w).mp hwI
    exact hz_min w lam hwΦ hw_kkt

end FiniteLower

end NormedLower

end KKTReduction

end BilevelProgram

/-! ### Free-Variable LP Duality Reduction -/

section LinearBilevel

/-- A continuous linear bilevel program minimizing `c_x ⬝ᵥ x + c_y ⬝ᵥ y` subject to upper
constraints `A_x *ᵥ x + A_y *ᵥ y ≥ a` and lower problem
`y ∈ argmin {d ⬝ᵥ y | B_x *ᵥ x + B_y *ᵥ y ≥ b}` over free variables `(x, y)`. -/
@[ext]
structure LinearBilevelProgram (ιX ιY ιU ιL : Type*) where
  /-- Upper objective vector for `x`. -/
  upperCostX : ιX → ℝ
  /-- Upper objective vector for `y`. -/
  upperCostY : ιY → ℝ
  /-- Upper constraint matrix for `x`. -/
  upperMatX : Matrix ιU ιX ℝ
  /-- Upper constraint matrix for `y`. -/
  upperMatY : Matrix ιU ιY ℝ
  /-- Upper constraint right-hand side `a`. -/
  upperRhs : ιU → ℝ
  /-- Lower objective vector `d`. -/
  lowerCost : ιY → ℝ
  /-- Lower constraint matrix for `x`. -/
  lowerMatX : Matrix ιL ιX ℝ
  /-- Lower constraint matrix for `y`. -/
  lowerMatY : Matrix ιL ιY ℝ
  /-- Lower constraint right-hand side `b`. -/
  lowerRhs : ιL → ℝ

namespace LinearBilevelProgram

variable {ιX ιY ιU ιL : Type*}

section ToBilevel

variable [Fintype ιX] [Fintype ιY]

/-- Convert a `LinearBilevelProgram` to a `BilevelProgram`. -/
def toBilevelProgram (P : LinearBilevelProgram ιX ιY ιU ιL) :
    BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL where
  upperObj := fun x y ↦ P.upperCostX ⬝ᵥ x + P.upperCostY ⬝ᵥ y
  lowerObj := fun _ y ↦ P.lowerCost ⬝ᵥ y
  upperCon := fun p x y ↦ P.upperRhs p - (P.upperMatX *ᵥ x + P.upperMatY *ᵥ y) p
  lowerCon := fun q x y ↦ P.lowerRhs q - (P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y) q

@[simp, grind =]
lemma toBilevelProgram_upperObj (P : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    P.toBilevelProgram.upperObj x y = P.upperCostX ⬝ᵥ x + P.upperCostY ⬝ᵥ y := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerObj (P : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    P.toBilevelProgram.lowerObj x y = P.lowerCost ⬝ᵥ y := by rfl

@[simp, grind =]
lemma toBilevelProgram_upperCon (P : LinearBilevelProgram ιX ιY ιU ιL) (p : ιU) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    P.toBilevelProgram.upperCon p x y =
      P.upperRhs p - (P.upperMatX *ᵥ x + P.upperMatY *ᵥ y) p := by rfl

@[simp, grind =]
lemma toBilevelProgram_lowerCon (P : LinearBilevelProgram ιX ιY ιU ιL) (q : ιL) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    P.toBilevelProgram.lowerCon q x y =
      P.lowerRhs q - (P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y) q := by rfl

/-- Upper-level feasibility of `(x, y)` in `P.toBilevelProgram` as `A_x *ᵥ x + A_y *ᵥ y ≥ a`. -/
theorem toBilevelProgram_upperFeas_iff (P : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    (∀ p, P.toBilevelProgram.upperCon p x y ≤ 0) ↔
      P.upperRhs ≤ P.upperMatX *ᵥ x + P.upperMatY *ᵥ y := by
  simp [Pi.le_def]

/-- Lower-level feasibility of `y` at `x` in `P.toBilevelProgram` as `B_x *ᵥ x + B_y *ᵥ y ≥ b`. -/
theorem toBilevelProgram_lowerFeas_iff (P : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (y : ιY → ℝ) :
    y ∈ P.toBilevelProgram.lowerFeasibleSet x ↔
      P.lowerRhs ≤ P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y := by
  simp [BilevelProgram.mem_lowerFeasibleSet_iff, Pi.le_def]

end ToBilevel

/-- **Free-variable LP strong duality via variable splitting `y = y⁺ - y⁻`**: if `y` minimizes
`d ⬝ᵥ y` subject to `B *ᵥ y ≥ b̃`, there exists `λ ≥ 0` with `Bᵀ *ᵥ λ = d` and
`b̃ ⬝ᵥ λ = d ⬝ᵥ y`. -/
theorem exists_dual_eq_of_isLowerOptimal [Fintype ιY] [Fintype ιL]
    (B : Matrix ιL ιY ℝ) (bTilde : ιL → ℝ) (d y : ιY → ℝ)
    (hy_feas : bTilde ≤ B *ᵥ y)
    (hy_min : ∀ y', bTilde ≤ B *ᵥ y' → d ⬝ᵥ y ≤ d ⬝ᵥ y') :
    ∃ lam : ιL → ℝ, (∀ q, 0 ≤ lam q) ∧ Bᵀ *ᵥ lam = d ∧ bTilde ⬝ᵥ lam = d ⬝ᵥ y := by
  let BSplit : Matrix ιL (ιY ⊕ ιY) ℝ := Matrix.of fun q k ↦ match k with
    | .inl j => B q j
    | .inr j => -B q j
  let dSplit : ιY ⊕ ιY → ℝ := Sum.elim d (-d)
  let yPlus : ιY → ℝ := fun j ↦ max (y j) 0
  let yMinus : ιY → ℝ := fun j ↦ max (-y j) 0
  let ySplit : ιY ⊕ ιY → ℝ := Sum.elim yPlus yMinus
  have hy_decomp : ∀ j, yPlus j - yMinus j = y j := fun j ↦ by
    dsimp [yPlus, yMinus]
    rcases le_total (y j) 0 with hj | hj
    · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj)]; ring
    · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]; ring
  have hmul_split : ∀ z : ιY ⊕ ιY → ℝ,
      BSplit *ᵥ z = B *ᵥ (fun j ↦ z (.inl j) - z (.inr j)) := fun z ↦ by
    ext q
    simp only [BSplit, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have hdot_split : ∀ z : ιY ⊕ ιY → ℝ,
      dSplit ⬝ᵥ z = d ⬝ᵥ (fun j ↦ z (.inl j) - z (.inr j)) := fun z ↦ by
    simp only [dSplit, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have hySplit_opt : LinearProgramming.IsIneqPrimalOptimal BSplit bTilde dSplit ySplit := by
    rw [LinearProgramming.isIneqPrimalOptimal_iff]
    refine ⟨LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun q ↦ ?_, fun k ↦ ?_⟩,
      fun z hz ↦ ?_⟩
    · rw [hmul_split]
      have hvec : (fun j ↦ ySplit (.inl j) - ySplit (.inr j)) = y := funext hy_decomp
      rw [hvec]; exact hy_feas q
    · cases k with
      | inl j => exact le_max_right _ _
      | inr j => exact le_max_right _ _
    · rw [hdot_split, hdot_split]
      have hvec : (fun j ↦ ySplit (.inl j) - ySplit (.inr j)) = y := funext hy_decomp
      rw [hvec]
      exact hy_min (fun j ↦ z (.inl j) - z (.inr j)) fun q ↦ by
        have hq := (LinearProgramming.isIneqPrimalFeasible_iff.mp hz).1 q
        rw [hmul_split] at hq; exact hq
  obtain ⟨lam, hlam_dual, hgap⟩ :=
    LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hySplit_opt
  have hlam_dual' := LinearProgramming.isIneqDualFeasible_iff.mp hlam_dual
  refine ⟨lam, hlam_dual'.2, funext fun j ↦ ?_, ?_⟩
  · have h1 := hlam_dual'.1 (.inl j)
    have h2 := hlam_dual'.1 (.inr j)
    have h1' : (Bᵀ *ᵥ lam) j ≤ d j := by
      simpa [BSplit, dSplit, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h1
    have h2' : -(Bᵀ *ᵥ lam) j ≤ -d j := by
      simpa [BSplit, dSplit, Matrix.mulVec, dotProduct, Matrix.transpose_apply, neg_mul,
        Finset.sum_neg_distrib] using h2
    linarith
  · rw [hgap, hdot_split]
    have hvec : (fun j ↦ ySplit (.inl j) - ySplit (.inr j)) = y := funext hy_decomp
    rw [hvec]

section SingleLevelDual

variable [Fintype ιX] [Fintype ιY] [Fintype ιL]

/-- Single-level dual feasibility and zero-gap predicate for `LinearBilevelProgram`. -/
def IsSingleLevelDualFeasible (P : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (y : ιY → ℝ) (lam : ιL → ℝ) : Prop :=
  P.upperRhs ≤ P.upperMatX *ᵥ x + P.upperMatY *ᵥ y ∧
    P.lowerRhs ≤ P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y ∧
    P.lowerMatYᵀ *ᵥ lam = P.lowerCost ∧ (∀ q, 0 ≤ lam q) ∧
    P.lowerCost ⬝ᵥ y ≤ (P.lowerRhs - P.lowerMatX *ᵥ x) ⬝ᵥ lam

theorem isSingleLevelDualFeasible_def (P : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (y : ιY → ℝ) (lam : ιL → ℝ) :
    P.IsSingleLevelDualFeasible x y lam =
      (P.upperRhs ≤ P.upperMatX *ᵥ x + P.upperMatY *ᵥ y ∧
        P.lowerRhs ≤ P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y ∧
        P.lowerMatYᵀ *ᵥ lam = P.lowerCost ∧ (∀ q, 0 ≤ lam q) ∧
        P.lowerCost ⬝ᵥ y ≤ (P.lowerRhs - P.lowerMatX *ᵥ x) ⬝ᵥ lam) := by rfl

@[simp, grind =]
lemma isSingleLevelDualFeasible_iff {P : LinearBilevelProgram ιX ιY ιU ιL}
    {x : ιX → ℝ} {y : ιY → ℝ} {lam : ιL → ℝ} :
    P.IsSingleLevelDualFeasible x y lam ↔
      P.upperRhs ≤ P.upperMatX *ᵥ x + P.upperMatY *ᵥ y ∧
        P.lowerRhs ≤ P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y ∧
        P.lowerMatYᵀ *ᵥ lam = P.lowerCost ∧ (∀ q, 0 ≤ lam q) ∧
        P.lowerCost ⬝ᵥ y ≤ (P.lowerRhs - P.lowerMatX *ᵥ x) ⬝ᵥ lam := by rfl

/-- **Inducible-region equivalence for linear bilevel programs**: `(x, y)` lies in the inducible
region iff there exists `λ ≥ 0` satisfying upper/lower feasibility, `B_yᵀ *ᵥ λ = d`, and zero
duality-gap inequality `d ⬝ᵥ y ≤ (b - B_x *ᵥ x) ⬝ᵥ λ`. -/
theorem mem_inducibleRegion_iff_exists_dual (P : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (y : ιY → ℝ) :
    (x, y) ∈ P.toBilevelProgram.inducibleRegion ↔
      ∃ lam : ιL → ℝ, P.IsSingleLevelDualFeasible x y lam := by
  rw [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
    BilevelProgram.mem_reactionSet_iff]
  constructor
  · rintro ⟨⟨hxU, _⟩, hyΩ, hymin⟩
    have hxU' : P.upperRhs ≤ P.upperMatX *ᵥ x + P.upperMatY *ᵥ y :=
      (P.toBilevelProgram_upperFeas_iff x y).mp hxU
    have hxL' : P.lowerRhs ≤ P.lowerMatX *ᵥ x + P.lowerMatY *ᵥ y :=
      (P.toBilevelProgram_lowerFeas_iff x y).mp hyΩ
    have hb_le : P.lowerRhs - P.lowerMatX *ᵥ x ≤ P.lowerMatY *ᵥ y := fun q ↦ by
      have := hxL' q; dsimp at this ⊢; linarith
    have hy_opt : ∀ y', P.lowerRhs - P.lowerMatX *ᵥ x ≤ P.lowerMatY *ᵥ y' →
        P.lowerCost ⬝ᵥ y ≤ P.lowerCost ⬝ᵥ y' := fun y' hy' ↦
      hymin y' ((P.toBilevelProgram_lowerFeas_iff x y').mpr fun q ↦ by
        have := hy' q; dsimp at this ⊢; linarith)
    obtain ⟨lam, hlam_nn, hdual_eq, hgap⟩ :=
      exists_dual_eq_of_isLowerOptimal P.lowerMatY (P.lowerRhs - P.lowerMatX *ᵥ x)
        P.lowerCost y hb_le hy_opt
    exact ⟨lam, isSingleLevelDualFeasible_iff.mpr ⟨hxU', hxL', hdual_eq, hlam_nn, hgap.ge⟩⟩
  · rintro ⟨lam, hdual⟩
    rcases isSingleLevelDualFeasible_iff.mp hdual with ⟨hxU', hxL', hdual_eq, hlam_nn, hgap_le⟩
    have hxU := (P.toBilevelProgram_upperFeas_iff x y).mpr hxU'
    have hyΩ := (P.toBilevelProgram_lowerFeas_iff x y).mpr hxL'
    refine ⟨⟨hxU, P.toBilevelProgram.mem_lowerFeasibleSet_iff.mp hyΩ⟩, hyΩ, fun y' hy' ↦ ?_⟩
    have hy'_le := (P.toBilevelProgram_lowerFeas_iff x y').mp hy'
    have hweak : (P.lowerRhs - P.lowerMatX *ᵥ x) ⬝ᵥ lam ≤ P.lowerCost ⬝ᵥ y' := by
      calc (P.lowerRhs - P.lowerMatX *ᵥ x) ⬝ᵥ lam
          ≤ (P.lowerMatY *ᵥ y') ⬝ᵥ lam :=
            Finset.sum_le_sum fun q _ ↦
              mul_le_mul_of_nonneg_right
                (by have := hy'_le q; dsimp at this ⊢; linarith) (hlam_nn q)
        _ = (P.lowerMatYᵀ *ᵥ lam) ⬝ᵥ y' := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = P.lowerCost ⬝ᵥ y' := by rw [hdual_eq]
    exact hgap_le.trans hweak

/-- **Linear bilevel single-level duality reduction**: `(x⋆, y⋆)` is an optimistic optimum of `P`
iff there exists `λ⋆` making `(x⋆, y⋆, λ⋆)` a global minimizer over the single-level dual
system. -/
theorem isOptimisticOptimum_iff_exists_dual (P : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (y : ιY → ℝ) :
    P.toBilevelProgram.IsOptimisticOptimum (x, y) ↔
      ∃ lamStar : ιL → ℝ, P.IsSingleLevelDualFeasible x y lamStar ∧
        ∀ x' y' lam', P.IsSingleLevelDualFeasible x' y' lam' →
          P.upperCostX ⬝ᵥ x + P.upperCostY ⬝ᵥ y ≤ P.upperCostX ⬝ᵥ x' + P.upperCostY ⬝ᵥ y' := by
  simp only [BilevelProgram.isOptimisticOptimum_iff, P.mem_inducibleRegion_iff_exists_dual,
    toBilevelProgram_upperObj]
  constructor
  · rintro ⟨⟨lam, hfeas⟩, hmin⟩
    exact ⟨lam, hfeas, fun x' y' lam' hfeas' ↦ hmin (x', y') ⟨lam', hfeas'⟩⟩
  · rintro ⟨lam, hfeas, hmin⟩
    refine ⟨⟨lam, hfeas⟩, fun w ⟨lam', hfeas'⟩ ↦ hmin w.1 w.2 lam' hfeas'⟩

end SingleLevelDual

end LinearBilevelProgram

end LinearBilevel

end

end Optimization.Bilevel
