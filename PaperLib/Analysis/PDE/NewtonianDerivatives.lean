/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PiBall
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Higher Partial Derivatives and Multivariate Taylor Expansion of the Newtonian Kernel

This module develops multi-index Euclidean coordinate partial derivatives on
`EuclideanSpace ℝ (Fin d)`, constructs the holomorphic extension `holoNewtonian` of the radial
power `‖x‖ ^ (2 - d)` to the complex half-space domain `{z : Fin d → ℂ | 0 < (∑ i, z i ^ 2).re}`,
proves factorial-order Cauchy derivative estimates for `‖x‖ ^ (2 - d)` and
`TauCeti.newtonianKernel d` for `d ≥ 3` away from the origin, and establishes unconditional,
norm-summable, and uniform multivariate Taylor expansions of `‖t - y‖ ^ (2 - d)` and
`TauCeti.newtonianKernel d (t - y)` around `t - c` together with quadratic remainder bounds.

## Main declarations

* `PotentialTheory.euclideanPartialDeriv`: multi-index coordinate partial derivative `∂^α f` on
  `EuclideanSpace ℝ (Fin d)` via `partialDerivVec ℝ α (f ∘ WithLp.toLp 2) (WithLp.ofLp x)`.
* `PotentialTheory.euclideanPartialDeriv_zero`, `PotentialTheory.euclideanPartialDeriv_add`,
  `PotentialTheory.euclideanPartialDeriv_smul`, `PotentialTheory.euclideanPartialDeriv_single_add`,
  `PotentialTheory.euclideanPartialDeriv_neg_arg`,
  `PotentialTheory.euclideanPartialDeriv_comp_sub_const`,
  `PotentialTheory.euclideanPartialDeriv_sub_left_eval`: linearity, recursive differentiation, and
  reflection/translation chain rules.
* `PotentialTheory.euclideanSqSumC`, `PotentialTheory.holoNewtonian`,
  `PotentialTheory.differentiableOn_holoNewtonian`,
  `PotentialTheory.closedBall_ofRealPi_subset_euclideanSqSumC_re_gt`,
  `PotentialTheory.norm_holoNewtonian_le_of_re_gt`: holomorphic extension of `‖x‖ ^ (2 - d)` and
  polydisc lower/upper bounds around real points `t ≠ 0`.
* `PotentialTheory.norm_euclideanPartialDeriv_rpow_two_sub_le`,
  `PotentialTheory.norm_euclideanPartialDeriv_newtonianKernel_le`,
  `PotentialTheory.norm_euclideanPartialDeriv_rpow_two_sub_le_of_ne_zero`,
  `PotentialTheory.not_norm_euclideanPartialDeriv_rpow_two_sub_le_at_zero`: Cauchy derivative
  estimates for all multi-indices `α`, the `α ≠ 0` degree-weighted corollary, and failure at `α = 0`
  when `|α| ^ ((d - 1) / 2)` is included.
* `PotentialTheory.hasSum_rpow_two_sub_taylor`, `PotentialTheory.hasSum_newtonianKernel_sub_taylor`,
  `PotentialTheory.summable_norm_rpow_two_sub_taylor`,
  `PotentialTheory.summable_norm_newtonianKernel_sub_taylor`,
  `PotentialTheory.tendstoUniformlyOn_rpow_two_sub_taylor`,
  `PotentialTheory.tendstoUniformlyOn_newtonianKernel_sub_taylor`,
  `PotentialTheory.norm_rpow_two_sub_taylor_remainder_le`,
  `PotentialTheory.norm_newtonianKernel_sub_taylor_remainder_le`: unconditional, absolute, and
  uniform multivariate Taylor series and linear-approximation remainder bounds.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace PotentialTheory

open Complex Filter Finset Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Real

/-! ### 1. Multi-Index Euclidean Partial Derivatives -/

section EuclideanPartialDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

/-- Multi-index coordinate partial derivative `∂^α f` of `f : EuclideanSpace ℝ (Fin d) → F`
at `x`, defined by transporting `partialDerivVec ℝ α` along `WithLp.toLp 2` and
`WithLp.ofLp`. -/
def euclideanPartialDeriv (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F) :
    EuclideanSpace ℝ (Fin d) → F :=
  fun x ↦ partialDerivVec ℝ α (f ∘ WithLp.toLp 2) (WithLp.ofLp x)

/-- Definitional unfolding of `euclideanPartialDeriv`. -/
theorem euclideanPartialDeriv_def (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α f x =
      partialDerivVec ℝ α (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
  rfl

/-- The zeroth Euclidean multi-index partial derivative is the function itself. -/
@[simp, grind =]
theorem euclideanPartialDeriv_zero (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv (0 : MultiIndex d) f x = f x := by
  rw [euclideanPartialDeriv_def, partialDerivVec_zero]
  rfl

/-- Any Euclidean multi-index partial derivative of the zero function vanishes. -/
@[simp, grind =]
theorem euclideanPartialDeriv_zero_fun (α : MultiIndex d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  rw [euclideanPartialDeriv_def]
  change partialDerivVec ℝ α (0 : (Fin d → ℝ) → F) (WithLp.ofLp x) = 0
  simp

/-- Negation commutes with `euclideanPartialDeriv`. -/
@[simp, grind =]
theorem euclideanPartialDeriv_neg (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (-f) x = -euclideanPartialDeriv α f x := by
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def]
  exact partialDerivVec_neg α (f ∘ WithLp.toLp 2) (WithLp.ofLp x)

/-- `euclideanPartialDeriv` depends only on the germ of `f` at `x`. -/
theorem euclideanPartialDeriv_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) (α : MultiIndex d) :
    euclideanPartialDeriv α f x = euclideanPartialDeriv α g x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hcomp : (f ∘ WithLp.toLp 2) =ᶠ[𝓝 (WithLp.ofLp x)] (g ∘ WithLp.toLp 2) :=
    h.comp_tendsto e.symm.continuous.continuousAt
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def]
  exact partialDerivVec_congr_of_eventuallyEq hcomp α

/-- Additivity of `euclideanPartialDeriv` at a point of `ContDiffAt ℝ α.degree`. -/
theorem euclideanPartialDeriv_add {f g : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    euclideanPartialDeriv α (f + g) x =
      euclideanPartialDeriv α f x + euclideanPartialDeriv α g x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hf' : ContDiffAt ℝ α.degree (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    hf.comp (WithLp.ofLp x) e.symm.contDiff.contDiffAt
  have hg' : ContDiffAt ℝ α.degree (g ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    hg.comp (WithLp.ofLp x) e.symm.contDiff.contDiffAt
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def, euclideanPartialDeriv_def]
  exact partialDerivVec_add hf' hg'

/-- Constant scalar multiplication commutes with `euclideanPartialDeriv` at
`ContDiffAt ℝ α.degree`. -/
theorem euclideanPartialDeriv_smul {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (c : ℝ) (hf : ContDiffAt ℝ α.degree f x) :
    euclideanPartialDeriv α (c • f) x = c • euclideanPartialDeriv α f x := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hf' : ContDiffAt ℝ α.degree (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    hf.comp (WithLp.ofLp x) e.symm.contDiff.contDiffAt
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def]
  exact partialDerivVec_smul c hf'

/-- Constant multiplication commutes with `euclideanPartialDeriv` for real-valued maps at
`ContDiffAt ℝ α.degree`. -/
theorem euclideanPartialDeriv_const_mul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {α : MultiIndex d}
    (c : ℝ) (hf : ContDiffAt ℝ α.degree f x) :
    euclideanPartialDeriv α (fun y ↦ c * f y) x = c * euclideanPartialDeriv α f x :=
  euclideanPartialDeriv_smul c hf

/-- Incrementing coordinate `i` of `α` differentiates `euclideanPartialDeriv α f` in the `i`-th
Euclidean standard basis direction at any point where `f` is `C^{|α| + 1}`. -/
theorem euclideanPartialDeriv_single_add {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (α : MultiIndex d)
    (hf : ContDiffAt ℝ (α.degree + 1 : ℕ) f x) :
    euclideanPartialDeriv (Pi.single i 1 + α) f x =
      fderiv ℝ (euclideanPartialDeriv α f) x (EuclideanSpace.single i 1) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hf' : ContDiffAt ℝ (α.degree + 1 : ℕ) (f ∘ WithLp.toLp 2) (WithLp.ofLp x) :=
    hf.comp (WithLp.ofLp x) e.symm.contDiff.contDiffAt
  rw [euclideanPartialDeriv_def, partialDerivVec_single_add i α hf']
  let G : (Fin d → ℝ) → F := partialDerivVec ℝ α (f ∘ WithLp.toLp 2)
  have hiter : DifferentiableAt ℝ (iteratedFDeriv ℝ α.degree (f ∘ WithLp.toLp 2))
      (WithLp.ofLp x) :=
    (hf'.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
  let ev : ((Fin d → ℝ) [×α.degree]→L[ℝ] F) →L[ℝ] F :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) F
      (fun k ↦ Pi.single (α.coordFun k) 1)
  have hG : DifferentiableAt ℝ G (WithLp.ofLp x) := by
    have hGe : G = fun y ↦ ev (iteratedFDeriv ℝ α.degree (f ∘ WithLp.toLp 2) y) := by
      funext y
      exact partialDerivVec_def ℝ α (f ∘ WithLp.toLp 2) y
    rw [hGe]
    exact ev.differentiableAt.comp (WithLp.ofLp x) hiter
  have hcomp : euclideanPartialDeriv α f = G ∘ e := by
    funext y
    exact euclideanPartialDeriv_def α f y
  have hfd : fderiv ℝ (euclideanPartialDeriv α f) x = (fderiv ℝ G (WithLp.ofLp x)).comp
      e.toContinuousLinearMap := by
    rw [hcomp]
    exact (hG.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply]
  rfl

private lemma iteratedFDeriv_comp_add_right_uncond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → F) (c : E) :
    ∀ (n : ℕ) (x : E),
      iteratedFDeriv ℝ n (fun y ↦ f (y + c)) x = iteratedFDeriv ℝ n f (x + c)
  | 0, x => by
    ext v
    simp
  | n + 1, x => by
    ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have heq : iteratedFDeriv ℝ n (fun y ↦ f (y + c)) = fun y ↦ iteratedFDeriv ℝ n f (y + c) :=
      funext fun y ↦ iteratedFDeriv_comp_add_right_uncond f c n y
    rw [heq, fderiv_comp_add_right]

private lemma fderiv_comp_neg_uncond {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (h : E → G) (x : E) :
    fderiv ℝ (fun y ↦ h (-y)) x = -(fderiv ℝ h (-x)) := by
  by_cases hd : DifferentiableAt ℝ h (-x)
  · have hfd := (hd.hasFDerivAt.comp x (hasFDerivAt_id x).neg).fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using hfd
  · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ h (-y)) x := fun h' ↦ hd <| by
      have hneg : DifferentiableAt ℝ (fun z : E ↦ -z) (-x) := differentiableAt_id.neg
      have h'neg : DifferentiableAt ℝ (fun y ↦ h (-y)) (-(-x)) := by simpa using h'
      exact (h'neg.comp (-x) hneg).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hd, neg_zero]

private def negSignEquiv (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :
    G ≃L[ℝ] G where
  toFun g := (-1 : ℝ) ^ n • g
  invFun g := (-1 : ℝ) ^ n • g
  map_add' _ _ := smul_add _ _ _
  map_smul' r g := (smul_comm r ((-1 : ℝ) ^ n) g).symm
  left_inv g := by
    change (-1 : ℝ) ^ n • ((-1 : ℝ) ^ n • g) = g
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  right_inv g := by
    change (-1 : ℝ) ^ n • ((-1 : ℝ) ^ n • g) = g
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  continuous_toFun := continuous_const_smul _
  continuous_invFun := continuous_const_smul _

private lemma negSignEquiv_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (n : ℕ) (g : G) :
    negSignEquiv G n g = (-1 : ℝ) ^ n • g :=
  rfl

private lemma iteratedFDeriv_comp_neg_uncond {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → F) :
    ∀ (n : ℕ) (x : E) (v : Fin n → E),
      iteratedFDeriv ℝ n (fun y ↦ f (-y)) x v = (-1 : ℝ) ^ n • iteratedFDeriv ℝ n f (-x) v
  | 0, x, v => by simp
  | n + 1, x, v => by
    let e := negSignEquiv (E [×n]→L[ℝ] F) n
    have hfun : iteratedFDeriv ℝ n (fun y ↦ f (-y)) =
        fun y ↦ e (iteratedFDeriv ℝ n f (-y)) := by
      ext y w
      rw [iteratedFDeriv_comp_neg_uncond f n y w, negSignEquiv_apply]
      rfl
    rw [iteratedFDeriv_succ_apply_left, hfun]
    have hfd : fderiv ℝ (fun y ↦ e (iteratedFDeriv ℝ n f (-y))) x =
        e.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f (-y)) x) :=
      e.comp_fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, fderiv_comp_neg_uncond]
    change ((-1 : ℝ) ^ n • (-(fderiv ℝ (iteratedFDeriv ℝ n f) (-x))) (v 0)) (Fin.tail v) = _
    simp only [neg_apply, smul_apply]
    rw [← iteratedFDeriv_succ_apply_left, smul_neg,
      ← neg_one_smul ℝ ((-1 : ℝ) ^ n • iteratedFDeriv ℝ (n + 1) f (-x) v), smul_smul, ← pow_succ']

/-- Negating the input scales `euclideanPartialDeriv α` by `(-1) ^ |α|`. -/
theorem euclideanPartialDeriv_neg_arg (α : MultiIndex d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (fun y ↦ f (-y)) x =
      (-1 : ℝ) ^ α.degree • euclideanPartialDeriv α f (-x) := by
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def, partialDerivVec_def,
    partialDerivVec_def]
  exact iteratedFDeriv_comp_neg_uncond (f ∘ WithLp.toLp 2) α.degree (WithLp.ofLp x) _

/-- Translation invariance of `euclideanPartialDeriv` under adding a constant vector. -/
theorem euclideanPartialDeriv_comp_add_const (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (c x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (fun y ↦ f (y + c)) x = euclideanPartialDeriv α f (x + c) := by
  rw [euclideanPartialDeriv_def, euclideanPartialDeriv_def, partialDerivVec_def,
    partialDerivVec_def]
  have heq : ((fun y : EuclideanSpace ℝ (Fin d) ↦ f (y + c)) ∘ WithLp.toLp 2) =
      fun y ↦ (f ∘ WithLp.toLp 2) (y + WithLp.ofLp c) :=
    rfl
  rw [heq, iteratedFDeriv_comp_add_right_uncond]
  rfl

/-- Translation invariance of `euclideanPartialDeriv` under subtracting a constant vector. -/
theorem euclideanPartialDeriv_comp_sub_const (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (c x : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (fun y ↦ f (y - c)) x = euclideanPartialDeriv α f (x - c) := by
  simpa only [sub_eq_add_neg] using euclideanPartialDeriv_comp_add_const α f (-c) x

/-- Chain rule for `y ↦ f (t - y)` under `euclideanPartialDeriv`. -/
theorem euclideanPartialDeriv_comp_const_sub (α : MultiIndex d)
    (f : EuclideanSpace ℝ (Fin d) → F) (t c : EuclideanSpace ℝ (Fin d)) :
    euclideanPartialDeriv α (fun y ↦ f (t - y)) c =
      (-1 : ℝ) ^ α.degree • euclideanPartialDeriv α f (t - c) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ f (t - y)) =
      fun y ↦ (fun z ↦ f (z + t)) (-y) := by
    funext y
    rw [sub_eq_neg_add]
  rw [heq, euclideanPartialDeriv_neg_arg α (fun z ↦ f (z + t)) c,
    euclideanPartialDeriv_comp_add_const, ← sub_eq_neg_add]

/-- Bridge between coordinate partial derivatives of `y ↦ g (t - WithLp.toLp 2 y)` at `c` and
`euclideanPartialDeriv α g (t - c)`. -/
theorem euclideanPartialDeriv_sub_left_eval (α : MultiIndex d)
    (g : EuclideanSpace ℝ (Fin d) → F) (t c : EuclideanSpace ℝ (Fin d)) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ g (t - WithLp.toLp 2 y)) (WithLp.ofLp c) =
      (-1 : ℝ) ^ α.degree • euclideanPartialDeriv α g (t - c) := by
  change euclideanPartialDeriv α (fun y ↦ g (t - y)) c = _
  exact euclideanPartialDeriv_comp_const_sub α g t c

end EuclideanPartialDeriv

/-! ### 2. Holomorphic Extension of `‖x‖ ^ (2 - d)` -/

section HoloNewtonian

/-- Sum of squares `∑ i, z i ^ 2` on `Fin d → ℂ`. -/
def euclideanSqSumC {d : ℕ} (z : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, z i ^ 2

/-- Definitional unfolding of `euclideanSqSumC`. -/
theorem euclideanSqSumC_def {d : ℕ} (z : Fin d → ℂ) :
    euclideanSqSumC z = ∑ i : Fin d, z i ^ 2 :=
  rfl

@[simp, grind =]
theorem euclideanSqSumC_zero (d : ℕ) : euclideanSqSumC (0 : Fin d → ℂ) = 0 := by
  simp [euclideanSqSumC]

@[simp, grind =]
theorem euclideanSqSumC_neg {d : ℕ} (z : Fin d → ℂ) :
    euclideanSqSumC (-z) = euclideanSqSumC z := by
  simp [euclideanSqSumC]

/-- On a real Euclidean point `x`, `euclideanSqSumC (ofRealPi x)` equals `(‖x‖ ^ 2 : ℂ)`. -/
@[simp, grind =]
theorem euclideanSqSumC_ofRealPi {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanSqSumC (ofRealPi (WithLp.ofLp x)) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [euclideanSqSumC_def, EuclideanSpace.norm_sq_eq]
  simp only [ofRealPi_apply, Real.norm_eq_abs, sq_abs]
  push_cast
  rfl

/-- Holomorphic extension `(∑ i, z i ^ 2) ^ ((2 - d) / 2)` of the radial Newtonian profile
`‖x‖ ^ (2 - d)` to `Fin d → ℂ`. -/
def holoNewtonian (d : ℕ) (z : Fin d → ℂ) : ℂ :=
  euclideanSqSumC z ^ ((2 - (d : ℂ)) / 2)

/-- Definitional unfolding of `holoNewtonian`. -/
theorem holoNewtonian_def (d : ℕ) (z : Fin d → ℂ) :
    holoNewtonian d z = euclideanSqSumC z ^ ((2 - (d : ℂ)) / 2) :=
  rfl

@[simp, grind =]
theorem holoNewtonian_neg (d : ℕ) (z : Fin d → ℂ) :
    holoNewtonian d (-z) = holoNewtonian d z := by
  simp [holoNewtonian]

/-- On the real slice `ofRealPi x`, `holoNewtonian d` agrees with `‖x‖ ^ (2 - d)`. -/
@[simp, grind =]
theorem holoNewtonian_ofRealPi (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    holoNewtonian d (ofRealPi (WithLp.ofLp x)) = ((‖x‖ ^ (2 - (d : ℝ)) : ℝ) : ℂ) := by
  rw [holoNewtonian_def, euclideanSqSumC_ofRealPi]
  have hexp : (2 - (d : ℂ)) / 2 = (((2 - (d : ℝ)) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp, ← Complex.ofReal_cpow (sq_nonneg ‖x‖), Real.sq_rpow_div_two (norm_nonneg x)]

/-- The superlevel set `{z : Fin d → ℂ | c < (euclideanSqSumC z).re}` is open. -/
theorem isOpen_euclideanSqSumC_re_gt (d : ℕ) (c : ℝ) :
    IsOpen {z : Fin d → ℂ | c < (euclideanSqSumC z).re} := by
  have hcont : Continuous (fun z : Fin d → ℂ ↦ (euclideanSqSumC z).re) := by
    simp_rw [euclideanSqSumC_def]
    fun_prop
  exact isOpen_lt continuous_const hcont

/-- Complex differentiability of `holoNewtonian d` on the half-space domain
`{z : Fin d → ℂ | 0 < (euclideanSqSumC z).re}`. -/
theorem differentiableOn_holoNewtonian (d : ℕ) :
    DifferentiableOn ℂ (holoNewtonian d) {z : Fin d → ℂ | 0 < (euclideanSqSumC z).re} := by
  intro z hz
  have hsum : DifferentiableAt ℂ (euclideanSqSumC (d := d)) z := by
    change DifferentiableAt ℂ (fun w : Fin d → ℂ ↦ ∑ i : Fin d, w i ^ 2) z
    exact DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i z).pow 2
  have hslit : euclideanSqSumC z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((2 - (d : ℂ)) / 2)) (euclideanSqSumC z) :=
    differentiableAt_id.cpow (differentiableAt_const _) hslit
  exact (hcpow.comp z hsum).differentiableWithinAt

/-- Lower bound on `(euclideanSqSumC z).re` on any closed polydisc around a real point `t`. -/
theorem re_euclideanSqSumC_ge_of_mem_closedBall {d : ℕ} (t : EuclideanSpace ℝ (Fin d))
    {r : ℝ} {z : Fin d → ℂ} (hz : z ∈ closedBall (ofRealPi (WithLp.ofLp t)) r) :
    ‖t‖ ^ 2 / 2 - (d : ℝ) * r ^ 2 ≤ (euclideanSqSumC z).re := by
  have hcoord (i : Fin d) :
      (t i) ^ 2 / 2 - r ^ 2 ≤ (z i ^ 2).re := by
    have hdist : ‖z i - (t i : ℂ)‖ ≤ r := by
      have h1 : dist (z i) ((ofRealPi (WithLp.ofLp t)) i) ≤
          dist z (ofRealPi (WithLp.ofLp t)) := dist_le_pi_dist _ _ i
      simpa [dist_eq_norm] using h1.trans (mem_closedBall.mp hz)
    let w : ℂ := z i - (t i : ℂ)
    have hzw : z i = (t i : ℂ) + w := (add_sub_cancel _ _).symm
    have hwsq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg w) hdist 2
    have hre : (z i ^ 2).re = (t i + w.re) ^ 2 - w.im ^ 2 := by
      rw [hzw, sq]
      simp [Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [hre]
    nlinarith [sq_nonneg (t i + 2 * w.re)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div] at hsum
  have hnorm : ∑ i : Fin d, t i ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hsum
  rw [euclideanSqSumC_def, Complex.re_sum]
  exact hsum

/-- For `2 ≤ d` and `t ≠ 0`, the closed polydisc of radius `‖t‖ / (2 d)` around `ofRealPi t`
lies inside `{z | ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re}`. -/
theorem closedBall_ofRealPi_subset_euclideanSqSumC_re_gt {d : ℕ} (hd : 2 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) :
    closedBall (ofRealPi (WithLp.ofLp t)) (‖t‖ / (2 * (d : ℝ))) ⊆
      {z : Fin d → ℂ | ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re} := by
  intro z hz
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hge := re_euclideanSqSumC_ge_of_mem_closedBall t hz
  have hcalc : (d : ℝ) * (‖t‖ / (2 * (d : ℝ))) ^ 2 = ‖t‖ ^ 2 / (4 * (d : ℝ)) := by
    field_simp
    ring
  rw [hcalc] at hge
  have hlt : ‖t‖ ^ 2 / (4 * (d : ℝ)) < ‖t‖ ^ 2 / 4 := by
    have h4 : (4 : ℝ) < 4 * (d : ℝ) := by linarith
    exact div_lt_div_of_pos_left (sq_pos_of_pos htpos) (by norm_num) h4
  change ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re
  linarith

/-- Uniform upper bound `‖holoNewtonian d z‖ ≤ 2 ^ (d - 2) * ‖t‖ ^ (2 - d)` on the half-space
`{z | ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re}` for `2 ≤ d` and `t ≠ 0`. -/
theorem norm_holoNewtonian_le_of_re_gt {d : ℕ} (hd : 2 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) {z : Fin d → ℂ}
    (hz : ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re) :
    ‖holoNewtonian d z‖ ≤ (2 : ℝ) ^ (d - 2) * ‖t‖ ^ (2 - (d : ℝ)) := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hre_pos : 0 < (euclideanSqSumC z).re :=
    lt_trans (div_pos (sq_pos_of_pos htpos) (by norm_num)) hz
  have hw_ne : euclideanSqSumC z ≠ 0 := fun h ↦ by simp [h] at hre_pos
  have hnorm_ge : ‖t‖ ^ 2 / 4 < ‖euclideanSqSumC z‖ :=
    hz.trans_le (Complex.re_le_norm _)
  have hexp : ((2 - (d : ℂ)) / 2) = (((2 - (d : ℝ)) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [holoNewtonian_def, hexp, Complex.norm_cpow_of_ne_zero hw_ne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  have hnonpos : (2 - (d : ℝ)) / 2 ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hle := Real.rpow_le_rpow_of_nonpos (div_pos (sq_pos_of_pos htpos) (by norm_num))
    hnorm_ge.le hnonpos
  have hpow : (‖t‖ ^ 2 / 4) ^ ((2 - (d : ℝ)) / 2) =
      (2 : ℝ) ^ (d - 2) * ‖t‖ ^ (2 - (d : ℝ)) := by
    rw [show ‖t‖ ^ 2 / 4 = (‖t‖ / 2) ^ 2 by ring,
      Real.sq_rpow_div_two (by positivity), div_eq_mul_inv,
      Real.mul_rpow (norm_nonneg t) (by positivity)]
    have hinv : ((2 : ℝ)⁻¹) ^ (2 - (d : ℝ)) = (2 : ℝ) ^ (d - 2) := by
      have hsub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [Nat.cast_sub hd]
        norm_num
      rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub, ← hsub,
        Real.rpow_natCast]
    rw [hinv, mul_comm]
  exact hle.trans_eq hpow

end HoloNewtonian

/-! ### 3. Factorial Derivative Bounds for `‖x‖ ^ (2 - d)` and `newtonianKernel d` -/

section DerivativeBounds

/-- Sharp Cauchy derivative bound for `x ↦ ‖x‖ ^ (2 - d)` away from zero for `2 ≤ d`:
`‖∂^α (‖·‖ ^ (2 - d))(t)‖ ≤ 2 ^ (d - 2) * ‖t‖ ^ (2 - d) * α! * (2 d / ‖t‖) ^ |α|`. -/
theorem norm_euclideanPartialDeriv_rpow_two_sub_le_mul_norm {d : ℕ} (hd : 2 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) (α : MultiIndex d) :
    ‖euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖ ≤
      (2 : ℝ) ^ (d - 2) * ‖t‖ ^ (2 - (d : ℝ)) * (α.factorial : ℝ) *
        (2 * (d : ℝ) / ‖t‖) ^ α.degree := by
  let U : Set (Fin d → ℂ) := {z : Fin d → ℂ | ‖t‖ ^ 2 / 4 < (euclideanSqSumC z).re}
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let r : ℝ := ‖t‖ / (2 * (d : ℝ))
  have hr : 0 < r := by positivity
  have hU_open : IsOpen U := isOpen_euclideanSqSumC_re_gt d (‖t‖ ^ 2 / 4)
  have hU_sub : U ⊆ {z : Fin d → ℂ | 0 < (euclideanSqSumC z).re} := fun z hz ↦
    lt_trans (div_pos (sq_pos_of_pos htpos) (by norm_num)) hz
  have hF_diff : DifferentiableOn ℂ (holoNewtonian d) U :=
    (differentiableOn_holoNewtonian d).mono hU_sub
  have hsub : closedBall (ofRealPi (WithLp.ofLp t)) r ⊆ U :=
    closedBall_ofRealPi_subset_euclideanSqSumC_re_gt hd ht
  have hb : ∀ z ∈ U, ‖holoNewtonian d z‖ ≤ (2 : ℝ) ^ (d - 2) * ‖t‖ ^ (2 - (d : ℝ)) :=
    fun z hz ↦ norm_holoNewtonian_le_of_re_gt hd ht hz
  have hFf : ∀ᶠ y in 𝓝 (WithLp.ofLp t),
      holoNewtonian d (ofRealPi y) =
        cplxEmbed ℝ (‖WithLp.toLp 2 y‖ ^ (2 - (d : ℝ))) :=
    Eventually.of_forall fun y ↦ by
      rw [holoNewtonian_ofRealPi d (WithLp.toLp 2 y), ← cplxEmbed_ofReal ℝ]
      rfl
  rw [euclideanPartialDeriv_def]
  have hbound := norm_partialDerivVec_real_le_of_bound hU_open hF_diff hr hsub hb hFf α
  change ‖partialDerivVec ℝ α (fun y ↦ ‖WithLp.toLp 2 y‖ ^ (2 - (d : ℝ))) (WithLp.ofLp t)‖ ≤ _
  simpa only [r, inv_div] using hbound

/-- **Cauchy derivative estimate for `‖x‖ ^ (2 - d)`**: for `3 ≤ d`, `t ≠ 0`, and every
multi-index `α : MultiIndex d`,
`‖∂^α (‖·‖ ^ (2 - d))(t)‖ ≤ 2 ^ (d - 2) * α! * (2 d / ‖t‖) ^ (|α| + d - 2)`. -/
theorem norm_euclideanPartialDeriv_rpow_two_sub_le {d : ℕ} (hd : 3 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) (α : MultiIndex d) :
    ‖euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖ ≤
      (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) * (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hd2 : 2 ≤ d := by omega
  have hsharp := norm_euclideanPartialDeriv_rpow_two_sub_le_mul_norm hd2 ht α
  have hpow_norm : ‖t‖ ^ (2 - (d : ℝ)) = (‖t‖⁻¹) ^ (d - 2) := by
    rw [show (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hd2]; ring,
      Real.rpow_neg htpos.le, Real.rpow_natCast, inv_pow]
  have hinv_le : (‖t‖⁻¹) ^ (d - 2) ≤ (2 * (d : ℝ) / ‖t‖) ^ (d - 2) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ htpos.le
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hexp : α.degree + d - 2 = α.degree + (d - 2) := Nat.add_sub_assoc hd2 α.degree
  calc
    ‖euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖
        ≤ (2 : ℝ) ^ (d - 2) * ‖t‖ ^ (2 - (d : ℝ)) * (α.factorial : ℝ) *
            (2 * (d : ℝ) / ‖t‖) ^ α.degree := hsharp
    _ ≤ (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t‖) ^ (d - 2) * (α.factorial : ℝ) *
            (2 * (d : ℝ) / ‖t‖) ^ α.degree := by
          rw [hpow_norm]
          gcongr
    _ = (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
            ((2 * (d : ℝ) / ‖t‖) ^ α.degree * (2 * (d : ℝ) / ‖t‖) ^ (d - 2)) := by ring
    _ = (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
            (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := by rw [← pow_add, ← hexp]

/-- Away from the origin, `euclideanPartialDeriv α (TauCeti.newtonianKernel d) t` scales
`euclideanPartialDeriv α (‖·‖ ^ (2 - d)) t` by the Newtonian normalization constant. -/
theorem euclideanPartialDeriv_newtonianKernel_eq {d : ℕ} {t : EuclideanSpace ℝ (Fin d)}
    (ht : t ≠ 0) (α : MultiIndex d) :
    euclideanPartialDeriv α (TauCeti.newtonianKernel d) t =
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t := by
  have hfun : TauCeti.newtonianKernel d =
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ •
        fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ)) := by
    funext x
    exact TauCeti.newtonianKernel_def d x
  have hcd : ContDiffAt ℝ α.degree (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t :=
    (contDiffAt_norm ℝ ht).rpow_const_of_ne (norm_ne_zero_iff.mpr ht)
  rw [hfun]
  exact euclideanPartialDeriv_smul _ hcd

/-- **Cauchy derivative estimate for `TauCeti.newtonianKernel d`**: for `3 ≤ d`, `t ≠ 0`, and
every multi-index `α : MultiIndex d`,
`‖∂^α G_d(t)‖ ≤ (d (d - 2) ω_d)⁻¹ * (2 ^ (d - 2) * α! * (2 d / ‖t‖) ^ (|α| + d - 2))`. -/
theorem norm_euclideanPartialDeriv_newtonianKernel_le {d : ℕ} (hd : 3 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) (α : MultiIndex d) :
    ‖euclideanPartialDeriv α (TauCeti.newtonianKernel d) t‖ ≤
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ((2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) * (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_nonneg : 0 ≤ ((d : ℝ) * ((d : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ := by
    have hvol := (TauCeti.volume_real_unitBall_pos d).le
    have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
    positivity
  rw [euclideanPartialDeriv_newtonianKernel_eq ht α, norm_mul, Real.norm_of_nonneg hc_nonneg]
  exact mul_le_mul_of_nonneg_left (norm_euclideanPartialDeriv_rpow_two_sub_le hd ht α) hc_nonneg

/-- Corollary for nonzero multi-indices `α ≠ 0` (`|α| ≥ 1`): multiplying the universal estimate by
`|α| ^ ((d - 1) / 2) ≥ 1` yields the degree-weighted bound. -/
theorem norm_euclideanPartialDeriv_rpow_two_sub_le_of_ne_zero {d : ℕ} (hd : 3 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) {α : MultiIndex d} (hα : α ≠ 0) :
    ‖euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖ ≤
      (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) * (α.degree : ℝ) ^ ((d - 1 : ℝ) / 2) *
        (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := by
  have hdeg_pos : 0 < α.degree :=
    Nat.pos_of_ne_zero (fun h ↦ hα (MultiIndex.degree_eq_zero_iff.mp h))
  have hdeg_ge : (1 : ℝ) ≤ α.degree := by exact_mod_cast hdeg_pos
  have hexp_nonneg : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow_ge : (1 : ℝ) ≤ (α.degree : ℝ) ^ (((d : ℝ) - 1) / 2) :=
    Real.one_le_rpow hdeg_ge hexp_nonneg
  have hbase := norm_euclideanPartialDeriv_rpow_two_sub_le hd ht α
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
      (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := by positivity
  calc
    ‖euclideanPartialDeriv α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖
        ≤ (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
            (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := hbase
    _ ≤ ((α.degree : ℝ) ^ (((d : ℝ) - 1) / 2)) * ((2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
            (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2)) :=
          le_mul_of_one_le_left hrhs_nonneg hpow_ge
    _ = (2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) * (α.degree : ℝ) ^ ((d - 1 : ℝ) / 2) *
            (2 * (d : ℝ) / ‖t‖) ^ (α.degree + d - 2) := by ring

/-- Counterexample showing that at `α = 0`, the bound weighted by `|α| ^ ((d - 1) / 2)` fails for
every constant `C : ℝ` when `3 ≤ d` and `t ≠ 0`. -/
theorem not_norm_euclideanPartialDeriv_rpow_two_sub_le_at_zero {d : ℕ} (hd : 3 ≤ d)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ≠ 0) (C : ℝ) :
    ¬ ‖euclideanPartialDeriv (0 : MultiIndex d)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) t‖ ≤
      C * ((0 : MultiIndex d).factorial : ℝ) *
        ((0 : MultiIndex d).degree : ℝ) ^ ((d - 1 : ℝ) / 2) *
        (2 * (d : ℝ) / ‖t‖) ^ ((0 : MultiIndex d).degree + d - 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_ne : ((d : ℝ) - 1) / 2 ≠ 0 := by linarith
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  simp only [euclideanPartialDeriv_zero, MultiIndex.degree_zero, Nat.cast_zero,
    Real.zero_rpow hexp_ne, mul_zero, zero_mul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
  exact not_le_of_gt (Real.rpow_pos_of_pos htpos _)

end DerivativeBounds

/-! ### 4. Multivariate Taylor Expansion, Uniform Convergence, and Quadratic Remainder -/

section TaylorExpansion

/-- Geometric series over all `d`-dimensional multi-indices weighted by `q ^ |α|`:
`HasSum (fun α : MultiIndex d ↦ q ^ α.degree) ((1 - q)⁻¹ ^ d)` for `0 ≤ q < 1`. -/
theorem hasSum_multiIndex_geom_degree {d : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    HasSum (fun α : MultiIndex d ↦ q ^ α.degree) ((1 - q)⁻¹ ^ d) := by
  have hprod :
      (fun α : MultiIndex d ↦ q ^ α.degree) = fun α : Fin d → ℕ ↦ ∏ i : Fin d, q ^ α i := by
    funext α
    rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
  rw [hprod, show ((1 - q)⁻¹ ^ d : ℝ) = ∏ _ : Fin d, (1 - q)⁻¹ by simp]
  exact TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin d ↦ q) fun _ ↦ by
    rwa [Real.norm_of_nonneg hq₀]

/-- Summability of `q ^ α.degree` over `MultiIndex d` for `0 ≤ q < 1`. -/
theorem summable_multiIndex_geom_degree {d : ℕ} {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (fun α : MultiIndex d ↦ q ^ α.degree) :=
  (hasSum_multiIndex_geom_degree hq₀ hq₁).summable

private lemma norm_monomial_ofLp_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) :
    ‖MultiIndex.monomial (WithLp.ofLp v) α‖ ≤ ‖v‖ ^ α.degree := by
  rw [MultiIndex.monomial_def, Real.norm_eq_abs, Finset.abs_prod]
  calc
    ∏ i : Fin d, |v.ofLp i ^ α i| = ∏ i : Fin d, |v.ofLp i| ^ α i := by
          refine Finset.prod_congr rfl fun i _ ↦ abs_pow (v.ofLp i) (α i)
    _ ≤ ∏ i : Fin d, ‖v‖ ^ α i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _)
              (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (α i)
    _ = ‖v‖ ^ α.degree := by rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]

/-- **Multivariate Taylor expansion of `y ↦ ‖t - y‖ ^ (2 - d)` around `c`**: for `3 ≤ d` and
`2 d ‖y - c‖ < ‖t - c‖`, the Taylor series converges unconditionally to `‖t - y‖ ^ (2 - d)`. -/
theorem hasSum_rpow_two_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (hyc : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖) :
    HasSum
      (fun α : MultiIndex d ↦
        (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c))
      (‖t - y‖ ^ (2 - (d : ℝ))) := by
  have hd2 : 2 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have htc_pos : 0 < ‖t - c‖ := lt_of_le_of_lt (by positivity) hyc
  have htc_ne : t - c ≠ 0 := norm_ne_zero_iff.mp htc_pos.ne'
  let x₀ : EuclideanSpace ℝ (Fin d) := t - c
  let r : ℝ := ‖x₀‖ / (2 * (d : ℝ))
  let U : Set (Fin d → ℂ) := {z : Fin d → ℂ | ‖x₀‖ ^ 2 / 4 < (euclideanSqSumC z).re}
  have hr : 0 < r := by positivity
  have hU_open : IsOpen U := isOpen_euclideanSqSumC_re_gt d (‖x₀‖ ^ 2 / 4)
  have hF_diff : DifferentiableOn ℂ (holoNewtonian d) U :=
    (differentiableOn_holoNewtonian d).mono fun z hz ↦
      lt_trans (div_pos (sq_pos_of_pos htc_pos) (by norm_num)) hz
  have hsub : (univ.pi fun j : Fin d ↦ closedBall (ofRealPi (WithLp.ofLp x₀) j) r) ⊆ U := by
    rw [← closedBall_pi (ofRealPi (WithLp.ofLp x₀)) hr.le]
    exact closedBall_ofRealPi_subset_euclideanSqSumC_re_gt hd2 htc_ne
  let z : Fin d → ℂ := ofRealPi (WithLp.ofLp (t - y))
  have hz_pi : z ∈ univ.pi fun j : Fin d ↦ ball (ofRealPi (WithLp.ofLp x₀) j) r := by
    intro j _
    dsimp only [z]
    rw [mem_ball, dist_eq_norm, ofRealPi_apply, ofRealPi_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hsub_coord : (t - y) j - (t - c) j = c j - y j := by
      simp [PiLp.sub_apply]
    have hcoord_le : |(t - y) j - x₀ j| ≤ ‖y - c‖ := by
      change |(t - y) j - (t - c) j| ≤ ‖y - c‖
      rw [hsub_coord, ← neg_sub (y j) (c j), abs_neg]
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - c) j
    have hyc_lt_r : ‖y - c‖ < r := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    exact hcoord_le.trans_lt hyc_lt_r
  have hsumC := Complex.hasSum_holomorphicTaylorCoeff hU_open hF_diff
    (R := fun _ : Fin d ↦ r) (fun _ ↦ hr) hsub hz_pi
  have hF_an : AnalyticAt ℂ (holoNewtonian d) (ofRealPi (WithLp.ofLp x₀)) :=
    hF_diff.analyticAt_of_finiteDimensional
      (hU_open.mem_nhds (hsub fun _ _ ↦ mem_closedBall_self hr.le))
  have hFf : ∀ᶠ w in 𝓝 (WithLp.ofLp x₀),
      holoNewtonian d (ofRealPi w) =
        cplxEmbed ℝ (‖WithLp.toLp 2 w‖ ^ (2 - (d : ℝ))) :=
    Eventually.of_forall fun w ↦ by
      rw [holoNewtonian_ofRealPi d (WithLp.toLp 2 w), ← cplxEmbed_ofReal ℝ]
      rfl
  have hcoeff (α : MultiIndex d) :
      Complex.holomorphicTaylorCoeff (holoNewtonian d) (ofRealPi (WithLp.ofLp x₀)) α =
        ((euclideanPartialDeriv α
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c) /
            (α.factorial : ℝ) : ℝ) : ℂ) := by
    have h1 := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hF_an α
    have h2 := partialDerivVec_eq_ofReal hF_an hFf α
    have hfac_ne : (α.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr α.factorial_ne_zero
    have h3 : (α.factorial : ℂ) •
        Complex.holomorphicTaylorCoeff (holoNewtonian d) (ofRealPi (WithLp.ofLp x₀)) α =
        ((euclideanPartialDeriv α
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c) : ℝ) : ℂ) := by
      rw [← h1, h2, ← cplxEmbed_ofReal ℝ]
      congr 1
    have h4 := congrArg (fun u : ℂ ↦ (α.factorial : ℂ)⁻¹ * u) h3
    simp only [smul_eq_mul] at h4
    rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul] at h4
    rw [h4, div_eq_inv_mul]
    push_cast
    ring
  have hprod (α : MultiIndex d) :
      (∏ j : Fin d, (z j - ofRealPi (WithLp.ofLp x₀) j) ^ α j) =
        ((-1 : ℝ) ^ α.degree * MultiIndex.monomial (WithLp.ofLp (y - c)) α : ℝ) := by
    have hcoord (j : Fin d) :
        z j - ofRealPi (WithLp.ofLp x₀) j = ((-1 : ℂ) * ((y - c) j : ℂ)) := by
      simp only [z, x₀, ofRealPi_apply, PiLp.sub_apply]
      push_cast
      ring
    simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← MultiIndex.degree_def]
    push_cast
    rw [MultiIndex.monomial_def]
    push_cast
    rfl
  have hsumR := Complex.reCLM.hasSum hsumC
  simp only [Complex.reCLM_apply, z, holoNewtonian_ofRealPi, Complex.ofReal_re] at hsumR
  refine hsumR.congr_fun fun α ↦ ?_
  rw [smul_eq_mul, hprod, hcoeff, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **Multivariate Taylor expansion of `y ↦ TauCeti.newtonianKernel d (t - y)` around `c`**:
for `3 ≤ d` and `2 d ‖y - c‖ < ‖t - c‖`, the Taylor series converges unconditionally to
`TauCeti.newtonianKernel d (t - y)`. -/
theorem hasSum_newtonianKernel_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (hyc : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖) :
    HasSum
      (fun α : MultiIndex d ↦
        (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c))
      (TauCeti.newtonianKernel d (t - y)) := by
  have htc_pos : 0 < ‖t - c‖ := lt_of_le_of_lt (by positivity) hyc
  have htc_ne : t - c ≠ 0 := norm_ne_zero_iff.mp htc_pos.ne'
  let C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hsum := (hasSum_rpow_two_sub_taylor hd hyc).mul_left C
  have heq_lim : C * ‖t - y‖ ^ (2 - (d : ℝ)) = TauCeti.newtonianKernel d (t - y) :=
    (TauCeti.newtonianKernel_def d (t - y)).symm
  rw [heq_lim] at hsum
  refine hsum.congr_fun fun α ↦ ?_
  rw [euclideanPartialDeriv_newtonianKernel_eq htc_ne α]
  dsimp only [C]
  ring

/-- Pointwise norm bound on the `α`-th Taylor term of `‖t - y‖ ^ (2 - d)` around `t - c`. -/
theorem norm_rpow_two_sub_taylor_term_le {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (htc : t ≠ c) (α : MultiIndex d) :
    ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
          MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
        euclideanPartialDeriv α
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)‖ ≤
      (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
        (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree := by
  have hd2 : 2 ≤ d := by omega
  have htc_ne : t - c ≠ 0 := sub_ne_zero.mpr htc
  have hderiv := norm_euclideanPartialDeriv_rpow_two_sub_le hd htc_ne α
  have hmon := norm_monomial_ofLp_le (y - c) α
  have hfac_ne : (α.factorial : ℝ) ≠ 0 := α.cast_factorial_ne_zero
  have hexp : α.degree + d - 2 = α.degree + (d - 2) := Nat.add_sub_assoc hd2 α.degree
  rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_natCast]
  calc
    (1 / (α.factorial : ℝ)) * ‖MultiIndex.monomial (WithLp.ofLp (y - c)) α‖ *
        ‖euclideanPartialDeriv α
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)‖
        ≤ (1 / (α.factorial : ℝ)) * (‖y - c‖ ^ α.degree) *
            ((2 : ℝ) ^ (d - 2) * (α.factorial : ℝ) *
              (2 * (d : ℝ) / ‖t - c‖) ^ (α.degree + d - 2)) := by
          gcongr
    _ = (2 : ℝ) ^ (d - 2) * ((α.factorial : ℝ)⁻¹ * (α.factorial : ℝ)) *
            ((2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
              ((2 * (d : ℝ) / ‖t - c‖) ^ α.degree * ‖y - c‖ ^ α.degree)) := by
          rw [hexp, pow_add, one_div]
          ring
    _ = (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
            (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree := by
          rw [inv_mul_cancel₀ hfac_ne, mul_one, ← mul_pow, div_mul_eq_mul_div]
          ring

/-- Absolute summability of the Taylor series of `y ↦ ‖t - y‖ ^ (2 - d)` around `t - c` when
`2 d ‖y - c‖ < ‖t - c‖`. -/
theorem summable_norm_rpow_two_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (hyc : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖) :
    Summable fun α : MultiIndex d ↦
      ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)‖ := by
  have htc_pos : 0 < ‖t - c‖ := lt_of_le_of_lt (by positivity) hyc
  have htc : t ≠ c := sub_ne_zero.mp (norm_ne_zero_iff.mp htc_pos.ne')
  let q : ℝ := 2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := (div_lt_one htc_pos).mpr hyc
  have hm : Summable fun α : MultiIndex d ↦
      (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) * q ^ α.degree :=
    (summable_multiIndex_geom_degree hq₀ hq₁).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun α ↦ norm_rpow_two_sub_taylor_term_le hd htc α) hm

/-- Absolute summability of the Taylor series of `y ↦ TauCeti.newtonianKernel d (t - y)` around
`t - c` when `2 d ‖y - c‖ < ‖t - c‖`. -/
theorem summable_norm_newtonianKernel_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (hyc : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖) :
    Summable fun α : MultiIndex d ↦
      ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c)‖ := by
  have htc_pos : 0 < ‖t - c‖ := lt_of_le_of_lt (by positivity) hyc
  have htc_ne : t - c ≠ 0 := norm_ne_zero_iff.mp htc_pos.ne'
  let C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have heq : (fun α : MultiIndex d ↦
      ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c)‖) =
      fun α : MultiIndex d ↦ ‖C‖ *
        ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
          euclideanPartialDeriv α
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)‖ := by
    funext α
    rw [euclideanPartialDeriv_newtonianKernel_eq htc_ne α, ← norm_mul]
    congr 1
    dsimp only [C]
    ring
  rw [heq]
  exact (summable_norm_rpow_two_sub_taylor hd hyc).mul_left ‖C‖

/-- Uniform convergence of the Taylor partial sums of `(t, y) ↦ ‖t - y‖ ^ (2 - d)` around `c`
on `{ (t, y) | δ ≤ ‖t - c‖ ∧ ‖y - c‖ ≤ R }` whenever `0 ≤ R`, `0 < δ`, and `2 d R < δ`. -/
theorem tendstoUniformlyOn_rpow_two_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hRδ : 2 * (d : ℝ) * R < δ) :
    TendstoUniformlyOn
      (fun A : Finset (MultiIndex d) ↦ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ α ∈ A, (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (p.2 - c)) α) *
          euclideanPartialDeriv α
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (p.1 - c))
      (fun p ↦ ‖p.1 - p.2‖ ^ (2 - (d : ℝ))) atTop
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        δ ≤ ‖p.1 - c‖ ∧ ‖p.2 - c‖ ≤ R} := by
  let q : ℝ := 2 * (d : ℝ) * R / δ
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := (div_lt_one hδ).mpr hRδ
  let M : ℝ := (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / δ) ^ (d - 2)
  have hu : Summable fun α : MultiIndex d ↦ M * q ^ α.degree :=
    (summable_multiIndex_geom_degree hq₀ hq₁).mul_left M
  refine (tendstoUniformlyOn_tsum hu fun α p hp ↦ ?_).congr_right fun p hp ↦ ?_
  · have htc : p.1 ≠ c := sub_ne_zero.mp (norm_ne_zero_iff.mp (hδ.trans_le hp.1).ne')
    have hbase := norm_rpow_two_sub_taylor_term_le hd htc α (y := p.2)
    have h1 : 2 * (d : ℝ) / ‖p.1 - c‖ ≤ 2 * (d : ℝ) / δ :=
      div_le_div_of_nonneg_left (by positivity) hδ hp.1
    have h2 : 2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖ ≤ q :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hp.2 (by positivity)) hδ hp.1
    have hpow1 : (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) ≤ (2 * (d : ℝ) / δ) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have hpow2 : (2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖) ^ α.degree ≤ q ^ α.degree :=
      pow_le_pow_left₀ (by positivity) h2 _
    have hmul : (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) *
          (2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖) ^ α.degree ≤ M * q ^ α.degree :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (by norm_num) (d - 2))) hpow2
        (pow_nonneg (by positivity) _) (mul_nonneg (pow_nonneg (by norm_num) _)
          (pow_nonneg (by positivity) _))
    exact hbase.trans hmul
  · have hyc : 2 * (d : ℝ) * ‖p.2 - c‖ < ‖p.1 - c‖ :=
      (mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans_lt (hRδ.trans_le hp.1)
    exact (hasSum_rpow_two_sub_taylor hd hyc).tsum_eq

/-- Uniform convergence of the Taylor partial sums of `(t, y) ↦ TauCeti.newtonianKernel d (t - y)`
around `c` on `{ (t, y) | δ ≤ ‖t - c‖ ∧ ‖y - c‖ ≤ R }` whenever `0 ≤ R`, `0 < δ`, and
`2 d R < δ`. -/
theorem tendstoUniformlyOn_newtonianKernel_sub_taylor {d : ℕ} (hd : 3 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hRδ : 2 * (d : ℝ) * R < δ) :
    TendstoUniformlyOn
      (fun A : Finset (MultiIndex d) ↦ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ α ∈ A, (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (p.2 - c)) α) *
          euclideanPartialDeriv α (TauCeti.newtonianKernel d) (p.1 - c))
      (fun p ↦ TauCeti.newtonianKernel d (p.1 - p.2)) atTop
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        δ ≤ ‖p.1 - c‖ ∧ ‖p.2 - c‖ ≤ R} := by
  let C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  let q : ℝ := 2 * (d : ℝ) * R / δ
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := (div_lt_one hδ).mpr hRδ
  let M : ℝ := ‖C‖ * ((2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / δ) ^ (d - 2))
  have hu : Summable fun α : MultiIndex d ↦ M * q ^ α.degree :=
    (summable_multiIndex_geom_degree hq₀ hq₁).mul_left M
  refine (tendstoUniformlyOn_tsum hu fun α p hp ↦ ?_).congr_right fun p hp ↦ ?_
  · have htc_ne : p.1 - c ≠ 0 := norm_ne_zero_iff.mp (hδ.trans_le hp.1).ne'
    have htc : p.1 ≠ c := sub_ne_zero.mp htc_ne
    have hbase := norm_rpow_two_sub_taylor_term_le hd htc α (y := p.2)
    have h1 : 2 * (d : ℝ) / ‖p.1 - c‖ ≤ 2 * (d : ℝ) / δ :=
      div_le_div_of_nonneg_left (by positivity) hδ hp.1
    have h2 : 2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖ ≤ q :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hp.2 (by positivity)) hδ hp.1
    have hpow1 : (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) ≤ (2 * (d : ℝ) / δ) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have hpow2 : (2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖) ^ α.degree ≤ q ^ α.degree :=
      pow_le_pow_left₀ (by positivity) h2 _
    rw [euclideanPartialDeriv_newtonianKernel_eq htc_ne α]
    have hterm :
        ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
              MultiIndex.monomial (WithLp.ofLp (p.2 - c)) α) *
            (C * euclideanPartialDeriv α
              (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (p.1 - c))‖ =
          ‖C‖ * ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
              MultiIndex.monomial (WithLp.ofLp (p.2 - c)) α) *
            euclideanPartialDeriv α
              (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (p.1 - c)‖ := by
      rw [← norm_mul]
      congr 1
      dsimp only [C]
      ring
    rw [hterm]
    calc
      ‖C‖ * ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
            MultiIndex.monomial (WithLp.ofLp (p.2 - c)) α) *
          euclideanPartialDeriv α
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (p.1 - c)‖
          ≤ ‖C‖ * ((2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) *
              (2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖) ^ α.degree) :=
            mul_le_mul_of_nonneg_left hbase (norm_nonneg C)
      _ ≤ M * q ^ α.degree := by
            have hstep1 : (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) ≤
                (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / δ) ^ (d - 2) :=
              mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (by norm_num) (d - 2))
            have hstep2 : (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖p.1 - c‖) ^ (d - 2) *
                  (2 * (d : ℝ) * ‖p.2 - c‖ / ‖p.1 - c‖) ^ α.degree ≤
                (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / δ) ^ (d - 2) * q ^ α.degree :=
              mul_le_mul hstep1 hpow2 (pow_nonneg (by positivity) _)
                (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by positivity) _))
            dsimp only [M]
            rw [mul_assoc ‖C‖]
            exact mul_le_mul_of_nonneg_left hstep2 (norm_nonneg C)
  · have hyc : 2 * (d : ℝ) * ‖p.2 - c‖ < ‖p.1 - c‖ :=
      (mul_le_mul_of_nonneg_left hp.2 (by positivity)).trans_lt (hRδ.trans_le hp.1)
    exact (hasSum_newtonianKernel_sub_taylor hd hyc).tsum_eq

private lemma degree_le_one_iff_eq_zero_or_single {d : ℕ} (α : MultiIndex d) :
    α.degree ≤ 1 ↔ α = 0 ∨ ∃ i : Fin d, α = Pi.single i 1 := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · exact Or.inl (MultiIndex.degree_eq_zero_iff.mp h0)
    · refine Or.inr ?_
      have hex : ∃ i : Fin d, α i ≠ 0 := by
        by_contra! hall
        have hzero : α = 0 := funext hall
        simp [hzero] at h1
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      ext j
      by_cases hij : j = i
      · subst hij
        have hle := MultiIndex.apply_le_degree α j
        rw [h1] at hle
        simp only [Pi.single_eq_same]
        omega
      · have hpair : α i + α j ≤ α.degree := by
          rw [MultiIndex.degree_def]
          have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          calc
            α i + α j = ∑ k ∈ ({i, j} : Finset (Fin d)), α k := by
                  rw [Finset.sum_pair (Ne.symm hij)]
            _ ≤ ∑ k : Fin d, α k := Finset.sum_le_sum_of_subset hsub
        rw [h1] at hpair
        simp only [Pi.single_eq_of_ne hij]
        omega
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · simp

private lemma single_injective_fin {d : ℕ} :
    Function.Injective (fun i : Fin d ↦ (Pi.single i 1 : MultiIndex d)) := by
  intro i j h
  by_contra hne
  have hval := congr_fun h i
  simp [hne] at hval

private lemma zero_notMem_image_single {d : ℕ} :
    (0 : MultiIndex d) ∉ Finset.univ.image (fun i : Fin d ↦ (Pi.single i 1 : MultiIndex d)) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  have hdeg := congrArg MultiIndex.degree h
  simp at hdeg

/-- **Quadratic remainder bound for the linear Taylor approximation of `y ↦ ‖t - y‖ ^ (2 - d)`**:
for `3 ≤ d`, `t ≠ c`, and `4 d ‖y - c‖ ≤ ‖t - c‖`,
`‖‖t - y‖ ^ (2 - d) - (‖t - c‖ ^ (2 - d) - ∑ i, (y - c) i * ∂_i (‖·‖ ^ (2 - d))(t - c))‖ ≤`
`(8 d / ‖t - c‖) ^ d * ‖y - c‖ ^ 2`. -/
theorem norm_rpow_two_sub_taylor_remainder_le {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (htc : t ≠ c)
    (hyc : 4 * (d : ℝ) * ‖y - c‖ ≤ ‖t - c‖) :
    ‖‖t - y‖ ^ (2 - (d : ℝ)) -
        (‖t - c‖ ^ (2 - (d : ℝ)) +
          ∑ i : Fin d, (-((y - c) i)) *
            euclideanPartialDeriv (Pi.single i 1)
              (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c))‖ ≤
      (8 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 := by
  have hd2 : 2 ≤ d := by omega
  have htc_ne : t - c ≠ 0 := sub_ne_zero.mpr htc
  have htc_pos : 0 < ‖t - c‖ := norm_pos_iff.mpr htc_ne
  have hyc_strict : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖ := by
    have hnonneg : 0 ≤ 2 * (d : ℝ) * ‖y - c‖ := by positivity
    linarith
  have hsum := hasSum_rpow_two_sub_taylor hd hyc_strict
  have hnorm_sum := summable_norm_rpow_two_sub_taylor hd hyc_strict
  let term : MultiIndex d → ℝ := fun α ↦
    (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
      euclideanPartialDeriv α
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)
  let s : Finset (MultiIndex d) :=
    insert (0 : MultiIndex d) (Finset.univ.image fun i : Fin d ↦ (Pi.single i 1 : MultiIndex d))
  have hs_iff (α : MultiIndex d) : α ∈ s ↔ α.degree ≤ 1 := by
    simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      degree_le_one_iff_eq_zero_or_single, eq_comm]
  have hs_sum : ∑ α ∈ s, term α =
      ‖t - c‖ ^ (2 - (d : ℝ)) +
        ∑ i : Fin d, (-((y - c) i)) *
          euclideanPartialDeriv (Pi.single i 1)
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c) := by
    rw [Finset.sum_insert zero_notMem_image_single,
      Finset.sum_image (fun i _ j _ hij ↦ single_injective_fin hij)]
    congr 1
    · simp [term]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [term]
  have hsplit := hsum.summable.sum_add_tsum_compl (s := s)
  rw [hsum.tsum_eq] at hsplit
  have hdiff : ‖t - y‖ ^ (2 - (d : ℝ)) - ∑ α ∈ s, term α =
      ∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), term α.val :=
    sub_eq_of_eq_add' hsplit.symm
  rw [← hs_sum, hdiff]
  have hsub_summable :
      Summable fun α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)) ↦ ‖term α.val‖ :=
    hnorm_sum.comp_injective Subtype.coe_injective
  have hgeom : Summable fun α : MultiIndex d ↦ (1 / 2 : ℝ) ^ α.degree :=
    summable_multiIndex_geom_degree (by norm_num) (by norm_num)
  have hgeom_sum : (∑' α : MultiIndex d, (1 / 2 : ℝ) ^ α.degree) = (2 : ℝ) ^ d := by
    have hg :=
      (hasSum_multiIndex_geom_degree (d := d) (q := 1 / 2) (by norm_num) (by norm_num)).tsum_eq
    norm_num at hg
    exact hg
  let K : ℝ := (2 : ℝ) ^ d * (2 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2
  have hK_nonneg : 0 ≤ K := by positivity
  have hterm_le (α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d))) :
      ‖term α.val‖ ≤ K * (1 / 2 : ℝ) ^ α.val.degree := by
    have hdeg2 : 2 ≤ α.val.degree := by
      have hnot : ¬ α.val.degree ≤ 1 := fun h ↦ α.property ((hs_iff α.val).mpr h)
      omega
    have hq_le : 2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖ ≤ 1 / 2 := by
      rw [div_le_iff₀ htc_pos]
      linarith
    have hbase := norm_rpow_two_sub_taylor_term_le hd htc α.val (y := y)
    have hsplit_pow : (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.val.degree =
        (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ 2 *
          (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ (α.val.degree - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hdeg2]
    have hhalf : (1 / 2 : ℝ) ^ (α.val.degree - 2) = 4 * (1 / 2 : ℝ) ^ α.val.degree := by
      have hpow4 : (1 / 2 : ℝ) ^ α.val.degree =
          (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (α.val.degree - 2) := by
        rw [← pow_add, Nat.add_sub_of_le hdeg2]
      linarith
    have hdeg_pow : (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) * (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ 2 =
        (2 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 := by
      have hd_split : (2 * (d : ℝ) / ‖t - c‖) ^ d =
          (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hd2]
      rw [hd_split]
      ring
    have hpow2 : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 2) * 4 := by
      have : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 2) * (2 : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hd2]
      linarith
    calc
      ‖term α.val‖ ≤ (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
          (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.val.degree := hbase
      _ = (2 : ℝ) ^ (d - 2) * ((2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
            (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ 2) *
            (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ (α.val.degree - 2) := by
          rw [hsplit_pow]; ring
      _ = (2 : ℝ) ^ (d - 2) * ((2 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2) *
            (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ (α.val.degree - 2) := by rw [hdeg_pow]
      _ ≤ (2 : ℝ) ^ (d - 2) * ((2 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2) *
            (1 / 2 : ℝ) ^ (α.val.degree - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq_le _) (by positivity)
      _ = K * (1 / 2 : ℝ) ^ α.val.degree := by
          rw [hhalf]
          dsimp only [K]
          rw [hpow2]
          ring
  have hnorm_le_tsum : ‖∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), term α.val‖ ≤
      ∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), ‖term α.val‖ :=
    norm_tsum_le_tsum_norm hsub_summable
  have htsum_sub_le :
      (∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), ‖term α.val‖) ≤
        ∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), K * (1 / 2 : ℝ) ^ α.val.degree :=
    hsub_summable.tsum_le_tsum hterm_le ((hgeom.mul_left K).comp_injective Subtype.coe_injective)
  have htsum_le_all :
      (∑' α : ((s : Set (MultiIndex d))ᶜ : Set (MultiIndex d)), K * (1 / 2 : ℝ) ^ α.val.degree) ≤
        ∑' α : MultiIndex d, K * (1 / 2 : ℝ) ^ α.degree :=
    Summable.tsum_subtype_le (fun α : MultiIndex d ↦ K * (1 / 2 : ℝ) ^ α.degree) _
      (fun α ↦ mul_nonneg hK_nonneg (pow_nonneg (by norm_num) _)) (hgeom.mul_left K)
  have hfinal : ∑' α : MultiIndex d, K * (1 / 2 : ℝ) ^ α.degree =
      (8 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 := by
    rw [tsum_mul_left, hgeom_sum]
    dsimp only [K]
    have hpow8 : (2 : ℝ) ^ d * (2 : ℝ) ^ d * (2 * (d : ℝ) / ‖t - c‖) ^ d =
        (8 * (d : ℝ) / ‖t - c‖) ^ d := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    calc
      (2 : ℝ) ^ d * (2 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 * (2 : ℝ) ^ d
          = ((2 : ℝ) ^ d * (2 : ℝ) ^ d * (2 * (d : ℝ) / ‖t - c‖) ^ d) * ‖y - c‖ ^ 2 := by ring
      _ = (8 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 := by rw [hpow8]
  exact hnorm_le_tsum.trans (htsum_sub_le.trans (htsum_le_all.trans_eq hfinal))

/-- **Quadratic remainder bound for the linear Taylor approximation of
`y ↦ TauCeti.newtonianKernel d (t - y)`**: for `3 ≤ d`, `t ≠ c`, and
`4 d ‖y - c‖ ≤ ‖t - c‖`, the remainder is at most
`(d (d - 2) ω_d)⁻¹ * (8 d / ‖t - c‖) ^ d * ‖y - c‖ ^ 2`. -/
theorem norm_newtonianKernel_sub_taylor_remainder_le {d : ℕ} (hd : 3 ≤ d)
    {t c y : EuclideanSpace ℝ (Fin d)} (htc : t ≠ c)
    (hyc : 4 * (d : ℝ) * ‖y - c‖ ≤ ‖t - c‖) :
    ‖TauCeti.newtonianKernel d (t - y) -
        (TauCeti.newtonianKernel d (t - c) +
          ∑ i : Fin d, (-((y - c) i)) *
            euclideanPartialDeriv (Pi.single i 1) (TauCeti.newtonianKernel d) (t - c))‖ ≤
      ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (8 * (d : ℝ) / ‖t - c‖) ^ d * ‖y - c‖ ^ 2 := by
  have htc_ne : t - c ≠ 0 := sub_ne_zero.mpr htc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let C : ℝ := ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hC_nonneg : 0 ≤ C := by
    have hvol := (TauCeti.volume_real_unitBall_pos d).le
    have hd2 : 0 ≤ (d : ℝ) - 2 := by linarith
    positivity
  have hdiff : TauCeti.newtonianKernel d (t - y) -
      (TauCeti.newtonianKernel d (t - c) +
        ∑ i : Fin d, (-((y - c) i)) *
          euclideanPartialDeriv (Pi.single i 1) (TauCeti.newtonianKernel d) (t - c)) =
      C * (‖t - y‖ ^ (2 - (d : ℝ)) -
        (‖t - c‖ ^ (2 - (d : ℝ)) +
          ∑ i : Fin d, (-((y - c) i)) *
            euclideanPartialDeriv (Pi.single i 1)
              (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c))) := by
    rw [TauCeti.newtonianKernel_def d (t - y), TauCeti.newtonianKernel_def d (t - c)]
    simp_rw [euclideanPartialDeriv_newtonianKernel_eq htc_ne]
    have hsum_eq :
        ∑ i : Fin d, (-((y - c) i)) * (C * euclideanPartialDeriv (Pi.single i 1)
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)) =
          C * ∑ i : Fin d, (-((y - c) i)) * euclideanPartialDeriv (Pi.single i 1)
            (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [C] at hsum_eq ⊢
    rw [hsum_eq]
    ring
  rw [hdiff, norm_mul, Real.norm_of_nonneg hC_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_rpow_two_sub_taylor_remainder_le hd htc hyc) hC_nonneg

end TaylorExpansion

end PotentialTheory

end
