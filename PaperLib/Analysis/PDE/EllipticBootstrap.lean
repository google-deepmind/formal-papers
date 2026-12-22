/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.HessianLimit
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Interior `C^{k,α}` Elliptic Bootstrap via Difference Quotients

This file establishes the Euclidean interior elliptic regularity bootstrap on open balls in
`ℝ^{n + 1}`, built directly on the scaled interior Schauder estimate
(`exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul`)
and the `C²` Hessian limit theorem
(`TauCeti.contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn`), proved
solely under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.PDE.coordPartial`: coordinate partial derivative `∂_p u`.
- `PaperLib.Analysis.PDE.diffQuot`: coordinate difference quotient operator `D_p^h u`.
- `PaperLib.Analysis.PDE.HasCkHolderOn`: inductive interior `C^{k,α}` regularity on a ball.

## Main results

- `PaperLib.Analysis.PDE.hasCkHolderOn_contDiffOn`: `C^{k,α}` implies `C^k` on the open ball.
- `PaperLib.Analysis.PDE.hasCkHolderOn_two_of_holderOnWith_iteratedFDeriv_two` and
  `PaperLib.Analysis.PDE.holderOnWith_iteratedFDeriv_two_of_hasCkHolderOn_two`: equivalence between
  `HasCkHolderOn α c R 2 u` and `ContDiffOn ℝ 2 u` with `α`-Hölder second Fréchet derivative.
- `PaperLib.Analysis.PDE.contDiffOn_two_and_holder_partial_of_diffQuot_pde` and
  `PaperLib.Analysis.PDE.hasCkHolderOn_three_of_diffQuot_pde`: one-step `C^{2,α} → C^{3,α}`
  upgrade from uniform Schauder bounds on coordinate difference quotients.
- `PaperLib.Analysis.PDE.linear_elliptic_bootstrap`: inductive `C^{k+2,α} → C^{k+3,α}` interior
  regularity for linear uniformly elliptic PDEs with `C^{k+1,α}` coefficients and RHS.

## References

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 2001, Chapter 6. DOI: 10.1007/978-3-642-61798-0.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Springer-Verlag, Berlin, 2003. DOI: 10.1007/978-3-642-61497-2.
- L. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*,
  American Mathematical Society, Providence, RI, 1995. DOI: 10.1090/coll/043.
-/

noncomputable section

open ContinuousLinearMap Filter Metric Set TauCeti TauCeti.PDE Topology
open scoped ContDiff NNReal

namespace PaperLib.Analysis.PDE

/-! ### Part 1: Coordinate partial derivatives and inductive `HasCkHolderOn` -/

section HasCkHolder

variable {n : ℕ}

private lemma norm_single_one (p : Fin (n + 1)) :
    ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (ι := Fin (n + 1)) (𝕜 := ℝ)).1 p

private lemma euclidVec_eq_sum (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v = ∑ p : Fin (n + 1), v.ofLp p • EuclideanSpace.single p (1 : ℝ) := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v).symm

/-- Coordinate partial derivative `∂_p u(ξ) = (Du(ξ))(e_p)`. -/
@[expose] public def coordPartial (p : Fin (n + 1)) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  fderiv ℝ u ξ (EuclideanSpace.single p (1 : ℝ))

/-- Evaluation of the coordinate partial derivative `coordPartial`. -/
@[simp] public theorem coordPartial_apply (p : Fin (n + 1))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    coordPartial p u ξ = fderiv ℝ u ξ (EuclideanSpace.single p (1 : ℝ)) :=
  rfl

/-- Coordinate difference quotient `D_p^h u(ξ) = h⁻¹ (u(ξ + h e_p) - u(ξ))`. -/
@[expose] public def diffQuot (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (p : Fin (n + 1)) (h : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  h⁻¹ * (u (ξ + h • EuclideanSpace.single p (1 : ℝ)) - u ξ)

/-- Evaluation of the coordinate difference quotient `diffQuot`. -/
@[simp] public theorem diffQuot_apply (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (p : Fin (n + 1))
    (h : ℝ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    diffQuot u p h ξ = h⁻¹ * (u (ξ + h • EuclideanSpace.single p (1 : ℝ)) - u ξ) :=
  rfl

/-- At step `h = 0`, the coordinate difference quotient `diffQuot` vanishes identically. -/
@[simp high] public theorem diffQuot_zero (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (p : Fin (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) : diffQuot u p 0 ξ = 0 := by
  simp [diffQuot]

/-- Inductive interior `C^{k,α}` regularity on `ball c R`:
- `k = 0`: `u` is `α`-Hölder on every strictly smaller closed ball `closedBall c r` (`0 < r < R`).
- `k + 1`: `u` is `C¹` on `ball c R` and every coordinate partial `∂_p u` is `C^{k,α}` on
  `ball c R`. -/
@[expose] public def HasCkHolderOn (α : ℝ≥0) (c : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin (n + 1)) → ℝ) → Prop
  | 0, u => ∀ r : ℝ, 0 < r → r < R → ∃ K : ℝ≥0, HolderOnWith K α u (closedBall c r)
  | k + 1, u =>
      ContDiffOn ℝ 1 u (ball c R) ∧
      ∀ p : Fin (n + 1), HasCkHolderOn α c R k (coordPartial p u)

/-- Characterization of `HasCkHolderOn` at order `k = 0`. -/
public theorem hasCkHolderOn_zero_iff {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    HasCkHolderOn α c R 0 u ↔
      ∀ r : ℝ, 0 < r → r < R → ∃ K : ℝ≥0, HolderOnWith K α u (closedBall c r) := by
  rfl

/-- Characterization of `HasCkHolderOn` at successor order `k + 1`. -/
public theorem hasCkHolderOn_succ_iff {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    HasCkHolderOn α c R (k + 1) u ↔
      ContDiffOn ℝ 1 u (ball c R) ∧
      ∀ p : Fin (n + 1), HasCkHolderOn α c R k (coordPartial p u) := by
  rfl

private lemma exists_holderOnWith_of_contDiffOn_euclidBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : EuclideanSpace ℝ (Fin (n + 1))} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {α : ℝ≥0} (hα1 : α ≤ 1) {g : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hg : ContDiffOn ℝ 1 g (ball c R)) :
    ∃ K : ℝ≥0, HolderOnWith K α g (closedBall c r) := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hcont_fd : ContinuousOn (fun ξ ↦ ‖fderiv ℝ g ξ‖) (closedBall c r) := by
    refine ((hg.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).mono
      hsub).norm.congr fun ξ hξ ↦ ?_
    dsimp only; rw [fderivWithin_of_isOpen isOpen_ball (hsub hξ)]
  obtain ⟨Mfd, hMfd⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont_fd
  let M : ℝ≥0 := max Mfd.toNNReal 1
  let D : ℝ≥0 := ⟨2 * R, by linarith⟩
  refine ⟨M * D ^ (1 - (α : ℝ)), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hlip : dist (g x) (g y) ≤ (M : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall c r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hg.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hsub hz)))
      (fun z hz ↦ ?_) hy hx
    have h1 := hMfd z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((Real.le_coe_toNNReal Mfd).trans (by exact_mod_cast le_max_left _ _))
  have hdD : dist x y ≤ D := by
    have d1 : dist x c ≤ r := mem_closedBall.1 hx
    have d2 : dist y c ≤ r := mem_closedBall.1 hy
    have htri := dist_triangle_right x y c
    change dist x y ≤ 2 * R; linarith
  by_cases h0 : dist x y = 0
  · rw [h0] at hlip ⊢; rw [mul_zero] at hlip
    exact hlip.trans (by positivity)
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1)
    calc dist (g x) (g y)
        ≤ (M : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rwa [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ (M : ℝ) * ((D : ℝ) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
      _ = ((M * D ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

private lemma clm_eq_sum_proj (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) :
    L = ∑ p : Fin (n + 1), (L (EuclideanSpace.single p (1 : ℝ))) • EuclideanSpace.proj p := by
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul]
  conv_lhs => rw [euclidVec_eq_sum v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma fderiv_eq_sum_coordPartial (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ u ξ = ∑ p : Fin (n + 1), (coordPartial p u ξ) • EuclideanSpace.proj p :=
  clm_eq_sum_proj (fderiv ℝ u ξ)

private lemma fderiv_coordPartial_apply {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiffAt ℝ 2 u ξ) (p q : Fin (n + 1)) :
    coordPartial q (coordPartial p u) ξ =
      fderiv ℝ (fderiv ℝ u) ξ (EuclideanSpace.single q (1 : ℝ))
        (EuclideanSpace.single p (1 : ℝ)) := by
  have hcp : coordPartial p u = fun y ↦ fderiv ℝ u y (EuclideanSpace.single p (1 : ℝ)) := rfl
  rw [coordPartial_apply, hcp,
    (hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single p (1 : ℝ))).fderiv, flip_apply]

/-- Congruence of `HasCkHolderOn` under equality on `ball c R`. -/
public theorem hasCkHolderOn_congr {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (huv : EqOn u v (ball c R)) (hu : HasCkHolderOn α c R k u) :
    HasCkHolderOn α c R k v := by
  induction k generalizing u v with
  | zero =>
    intro r hr hrR
    obtain ⟨K, hK⟩ := hu r hr hrR
    refine ⟨K, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hx' : x ∈ ball c R := closedBall_subset_ball hrR hx
    have hy' : y ∈ ball c R := closedBall_subset_ball hrR hy
    rw [← huv hx', ← huv hy']
    exact hK.dist_le hx hy
  | succ k ih =>
    refine ⟨hu.1.congr huv.symm, fun p ↦ ih (fun ξ hξ ↦ ?_) (hu.2 p)⟩
    have hev : u =ᶠ[𝓝 ξ] v := eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) huv
    simp only [coordPartial, hev.fderiv_eq]

/-- `HasCkHolderOn α c R k u` with `α > 0` implies `ContDiffOn ℝ k u (ball c R)`. -/
public theorem hasCkHolderOn_contDiffOn {α : ℝ≥0} (hα0 : 0 < α)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : HasCkHolderOn α c R k u) :
    ContDiffOn ℝ k u (ball c R) := by
  induction k generalizing u with
  | zero =>
    push_cast
    rw [contDiffOn_zero]
    intro ξ hξ
    have hd : dist ξ c < R := mem_ball.1 hξ
    let r : ℝ := (dist ξ c + R) / 2
    have hr_pos : 0 < r := by
      have : 0 ≤ dist ξ c := dist_nonneg
      dsimp only [r]; linarith
    have hrR : r < R := by dsimp only [r]; linarith
    have hξr : ξ ∈ ball c r := mem_ball.2 (by dsimp only [r]; linarith)
    obtain ⟨K, hK⟩ := hu r hr_pos hrR
    have hcont := (hK.continuousOn hα0).mono ball_subset_closedBall
    exact (hcont.continuousAt (isOpen_ball.mem_nhds hξr)).continuousWithinAt
  | succ k ih =>
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨hu.1.differentiableOn one_ne_zero, by simp, ?_⟩
    have hfd_eq : fderiv ℝ u =
        fun ξ ↦ ∑ p : Fin (n + 1), (coordPartial p u ξ) • EuclideanSpace.proj p :=
      funext (fderiv_eq_sum_coordPartial u)
    rw [hfd_eq]
    exact ContDiffOn.sum fun p _ ↦ (ih (hu.2 p)).smul contDiffOn_const

/-- Step-down monotonicity of `HasCkHolderOn` from order `k + 1` to `k` when `α ≤ 1`. -/
public theorem hasCkHolderOn_mono {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : HasCkHolderOn α c R (k + 1) u) :
    HasCkHolderOn α c R k u := by
  induction k generalizing u with
  | zero =>
    intro r hr hrR
    exact exists_holderOnWith_of_contDiffOn_euclidBall hr.le hrR hα1 hu.1
  | succ k ih =>
    exact ⟨hu.1, fun p ↦ ih (hu.2 p)⟩

/-- Order monotonicity of `HasCkHolderOn` for `j ≤ k` when `α ≤ 1`. -/
public theorem hasCkHolderOn_of_le {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {j k : ℕ} (hjk : j ≤ k)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : HasCkHolderOn α c R k u) :
    HasCkHolderOn α c R j u := by
  induction hjk with
  | refl => exact hu
  | step _ ih => exact ih (hasCkHolderOn_mono hα1 hu)

/-- Smooth functions on `ball c R` belong to `HasCkHolderOn α c R k` for all `k` and `α ≤ 1`. -/
public theorem hasCkHolderOn_of_contDiffOn_infty {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ ∞ u (ball c R)) :
    ∀ k : ℕ, HasCkHolderOn α c R k u := by
  intro k
  induction k generalizing u with
  | zero =>
    intro r hr hrR
    exact exists_holderOnWith_of_contDiffOn_euclidBall hr.le hrR hα1 (hu.of_le (by simp))
  | succ k ih =>
    refine ⟨hu.of_le (by simp), fun p ↦ ih ?_⟩
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ u) (ball c R) :=
      hu.fderiv_of_isOpen isOpen_ball (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
      hfd

/-- Constant functions satisfy `HasCkHolderOn α c R k` for every `k` and `α ≤ 1`. -/
public theorem hasCkHolderOn_const {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (k : ℕ) (a : ℝ) :
    HasCkHolderOn α c R k (fun _ ↦ a) :=
  hasCkHolderOn_of_contDiffOn_infty hα1 contDiffOn_const k

/-- Closure of `HasCkHolderOn` under pointwise addition. -/
public theorem hasCkHolderOn_add {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) (hv : HasCkHolderOn α c R k v) :
    HasCkHolderOn α c R k (fun ξ ↦ u ξ + v ξ) := by
  induction k generalizing u v with
  | zero =>
    intro r hr hrR
    obtain ⟨Ku, hKu⟩ := hu r hr hrR
    obtain ⟨Kv, hKv⟩ := hv r hr hrR
    exact ⟨Ku + Kv, hKu.add hKv⟩
  | succ k ih =>
    refine ⟨hu.1.add hv.1, fun p ↦ ?_⟩
    refine hasCkHolderOn_congr (u := fun ξ ↦ coordPartial p u ξ + coordPartial p v ξ)
      (fun ξ hξ ↦ ?_) (ih (hu.2 p) (hv.2 p))
    have hdu := (hu.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    have hdv := (hv.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    simp only [coordPartial, fderiv_fun_add hdu hdv, add_apply]

/-- Closure of `HasCkHolderOn` under pointwise negation. -/
public theorem hasCkHolderOn_neg {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) :
    HasCkHolderOn α c R k (fun ξ ↦ -u ξ) := by
  induction k generalizing u with
  | zero =>
    intro r hr hrR
    obtain ⟨Ku, hKu⟩ := hu r hr hrR
    refine ⟨Ku, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hKu.dist_le hx hy
  | succ k ih =>
    refine ⟨hu.1.neg, fun p ↦ ?_⟩
    refine hasCkHolderOn_congr (u := fun ξ ↦ -coordPartial p u ξ) (fun ξ _ ↦ ?_) (ih (hu.2 p))
    simp only [coordPartial, fderiv_fun_neg, neg_apply]

/-- Closure of `HasCkHolderOn` under pointwise subtraction. -/
public theorem hasCkHolderOn_sub {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) (hv : HasCkHolderOn α c R k v) :
    HasCkHolderOn α c R k (fun ξ ↦ u ξ - v ξ) := by
  simpa only [sub_eq_add_neg] using hasCkHolderOn_add hu (hasCkHolderOn_neg hv)

/-- Closure of `HasCkHolderOn` under scalar multiplication. -/
public theorem hasCkHolderOn_smul {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} (a : ℝ) {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) :
    HasCkHolderOn α c R k (fun ξ ↦ a * u ξ) := by
  induction k generalizing u with
  | zero =>
    intro r hr hrR
    obtain ⟨Ku, hKu⟩ := hu r hr hrR
    refine ⟨‖a‖₊ * Ku, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    have h := hKu.dist_le hx hy
    rw [Real.dist_eq] at h
    calc |a| * |u x - u y| ≤ |a| * ((Ku : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg a)
      _ = ((‖a‖₊ * Ku : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; simp [Real.norm_eq_abs, mul_assoc]
  | succ k ih =>
    refine ⟨contDiffOn_const.mul hu.1, fun p ↦ ?_⟩
    refine hasCkHolderOn_congr (u := fun ξ ↦ a * coordPartial p u ξ) (fun ξ hξ ↦ ?_) (ih (hu.2 p))
    have hdu := (hu.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    simp only [coordPartial, fderiv_const_mul hdu, smul_apply, smul_eq_mul]

/-- Closure of `HasCkHolderOn` under finite sums. -/
public theorem hasCkHolderOn_sum {ι : Type*} {α : ℝ≥0} (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {k : ℕ}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i ∈ s, HasCkHolderOn α c R k (f i)) :
    HasCkHolderOn α c R k (fun ξ ↦ ∑ i ∈ s, f i ξ) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasCkHolderOn_const hα1 k 0
  | cons a t ha ih =>
    have hstep : (fun ξ ↦ ∑ i ∈ Finset.cons a t ha, f i ξ) =
        fun ξ ↦ f a ξ + ∑ i ∈ t, f i ξ := funext fun ξ ↦ Finset.sum_cons ha
    rw [hstep]
    exact hasCkHolderOn_add (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Closure of `HasCkHolderOn` under pointwise multiplication when `0 < α ≤ 1`. -/
public theorem hasCkHolderOn_mul {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) (hv : HasCkHolderOn α c R k v) :
    HasCkHolderOn α c R k (fun ξ ↦ u ξ * v ξ) := by
  induction k generalizing u v with
  | zero =>
    intro r hr hrR
    obtain ⟨Ku, hKu⟩ := hu r hr hrR
    obtain ⟨Kv, hKv⟩ := hv r hr hrR
    obtain ⟨Mu, hMu⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
      (hKu.continuousOn hα0)
    obtain ⟨Mv, hMv⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
      (hKv.continuousOn hα0)
    let Mu' : ℝ≥0 := max Mu.toNNReal 0
    let Mv' : ℝ≥0 := max Mv.toNNReal 0
    refine ⟨Mu' * Kv + Ku * Mv', HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hsplit : u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y := by ring
    rw [hsplit]
    have hux : |u x| ≤ Mu' := by
      have h1 := hMu x hx; rw [Real.norm_eq_abs] at h1
      exact h1.trans ((Real.le_coe_toNNReal Mu).trans (by exact_mod_cast le_max_left _ _))
    have hvy : |v y| ≤ Mv' := by
      have h1 := hMv y hy; rw [Real.norm_eq_abs] at h1
      exact h1.trans ((Real.le_coe_toNNReal Mv).trans (by exact_mod_cast le_max_left _ _))
    have hdx : |u x - u y| ≤ (Ku : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hKu.dist_le hx hy
    have hdy : |v x - v y| ≤ (Kv : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hKv.dist_le hx hy
    calc |u x * (v x - v y) + (u x - u y) * v y|
        ≤ |u x| * |v x - v y| + |u x - u y| * |v y| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ (Mu' : ℝ) * ((Kv : ℝ) * dist x y ^ (α : ℝ)) +
            ((Ku : ℝ) * dist x y ^ (α : ℝ)) * (Mv' : ℝ) :=
          add_le_add (mul_le_mul hux hdy (abs_nonneg _) Mu'.coe_nonneg)
            (mul_le_mul hdx hvy (abs_nonneg _) (by positivity))
      _ = ((Mu' * Kv + Ku * Mv' : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  | succ k ih =>
    refine ⟨hu.1.mul hv.1, fun p ↦ ?_⟩
    have hu0 := hasCkHolderOn_mono hα1 hu
    have hv0 := hasCkHolderOn_mono hα1 hv
    refine hasCkHolderOn_congr
      (u := fun ξ ↦ u ξ * coordPartial p v ξ + coordPartial p u ξ * v ξ) (fun ξ hξ ↦ ?_)
      (hasCkHolderOn_add (ih hu0 (hv.2 p)) (ih (hu.2 p) hv0))
    have hdu := (hu.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    have hdv := (hv.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    simp only [coordPartial, fderiv_fun_mul hdu hdv, add_apply, smul_apply, smul_eq_mul]
    ring

/-- Closure of `HasCkHolderOn` under pointwise reciprocal for nowhere-vanishing functions. -/
public theorem hasCkHolderOn_inv {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R k u) (hne : ∀ ξ ∈ ball c R, u ξ ≠ 0) :
    HasCkHolderOn α c R k (fun ξ ↦ (u ξ)⁻¹) := by
  induction k generalizing u with
  | zero =>
    intro r hr hrR
    obtain ⟨Ku, hKu⟩ := hu r hr hrR
    have hne_cl : ∀ ξ ∈ closedBall c r, 0 < |u ξ| :=
      fun ξ hξ ↦ abs_pos.2 (hne ξ (closedBall_subset_ball hrR hξ))
    have hne_s : (closedBall c r).Nonempty := ⟨c, mem_closedBall_self hr.le⟩
    obtain ⟨ξ₀, hξ₀, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn hne_s
      (hKu.continuousOn hα0).abs
    let δ : ℝ := |u ξ₀|
    have hδ_pos : 0 < δ := hne_cl ξ₀ hξ₀
    refine ⟨(Ku * (δ⁻¹ ^ 2).toNNReal), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hx_ge : δ ≤ |u x| := hmin hx
    have hy_ge : δ ≤ |u y| := hmin hy
    have hux_ne : u x ≠ 0 := hne x (closedBall_subset_ball hrR hx)
    have huy_ne : u y ≠ 0 := hne y (closedBall_subset_ball hrR hy)
    rw [Real.dist_eq]
    have hsub : (u x)⁻¹ - (u y)⁻¹ = (u y - u x) / (u x * u y) := by
      field_simp [hux_ne, huy_ne]
    rw [hsub, abs_div, abs_mul, abs_sub_comm]
    have hprod : δ ^ 2 ≤ |u x| * |u y| := by
      rw [sq]; exact mul_le_mul hx_ge hy_ge hδ_pos.le (abs_nonneg _)
    have hdx : |u x - u y| ≤ (Ku : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hKu.dist_le hx hy
    have hcoe : ((Ku * (δ⁻¹ ^ 2).toNNReal : ℝ≥0) : ℝ) = (Ku : ℝ) * δ⁻¹ ^ 2 := by
      push_cast; rw [Real.coe_toNNReal _ (by positivity)]
    rw [hcoe, div_eq_mul_inv]
    calc |u x - u y| * (|u x| * |u y|)⁻¹
        ≤ ((Ku : ℝ) * dist x y ^ (α : ℝ)) * (δ ^ 2)⁻¹ :=
          mul_le_mul hdx (inv_anti₀ (by positivity) hprod) (by positivity) (by positivity)
      _ = (Ku : ℝ) * δ⁻¹ ^ 2 * dist x y ^ (α : ℝ) := by rw [inv_pow]; ring
  | succ k ih =>
    refine ⟨hu.1.inv hne, fun p ↦ ?_⟩
    have hu0 := hasCkHolderOn_mono hα1 hu
    have hinv0 := ih hu0 hne
    refine hasCkHolderOn_congr
      (u := fun ξ ↦ -(((u ξ)⁻¹ * (u ξ)⁻¹) * coordPartial p u ξ)) (fun ξ hξ ↦ ?_)
      (hasCkHolderOn_neg (hasCkHolderOn_mul hα0 hα1 (hasCkHolderOn_mul hα0 hα1 hinv0 hinv0)
        (hu.2 p)))
    have hdu := (hu.1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ)
    have hfd := (hasDerivAt_inv (hne ξ hξ)).comp_hasFDerivAt ξ hdu.hasFDerivAt
    have hrew : (fun z ↦ (u z)⁻¹) = Inv.inv ∘ u := rfl
    simp only [coordPartial, hrew, hfd.fderiv, smul_apply, smul_eq_mul]
    rw [sq, mul_inv]; ring

/-- Equivalence (forward direction): `ContDiffOn ℝ 2 u (ball c R)` with `α`-Hölder second
derivative on every strictly smaller closed ball implies `HasCkHolderOn α c R 2 u`. -/
public theorem hasCkHolderOn_two_of_holderOnWith_iteratedFDeriv_two
    {α : ℝ≥0} {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball c R))
    (hhol : ∀ r : ℝ, 0 < r → r < R →
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (closedBall c r)) :
    HasCkHolderOn α c R 2 u := by
  refine ⟨hu.of_le (by simp), fun p ↦ ⟨?_, fun q r hr hrR ↦ ?_⟩⟩
  · have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) (ball c R) :=
      hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
      hfd
  · obtain ⟨K, hK⟩ := hhol r hr hrR
    refine ⟨K, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hval (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c R) :
        coordPartial q (coordPartial p u) ξ =
          iteratedFDeriv ℝ 2 u ξ
            ![EuclideanSpace.single q (1 : ℝ), EuclideanSpace.single p (1 : ℝ)] := by
      rw [fderiv_coordPartial_apply (hu.contDiffAt (isOpen_ball.mem_nhds hξ)) p q]
      have hcur := continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) u ξ
      have h1 := congrArg (fun T : _ →L[ℝ] _ →L[ℝ] ℝ ↦
        T (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single p (1 : ℝ))) hcur
      simpa using h1.symm
    rw [hval x (closedBall_subset_ball hrR hx), hval y (closedBall_subset_ball hrR hy),
      Real.dist_eq]
    have he1 : ‖EuclideanSpace.single q (1 : ℝ)‖ = 1 := norm_single_one q
    have he2 : ‖EuclideanSpace.single p (1 : ℝ)‖ = 1 := norm_single_one p
    calc |iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single q (1 : ℝ), EuclideanSpace.single p (1 : ℝ)] -
            iteratedFDeriv ℝ 2 u y
            ![EuclideanSpace.single q (1 : ℝ), EuclideanSpace.single p (1 : ℝ)]|
        = ‖(iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y)
            ![EuclideanSpace.single q (1 : ℝ), EuclideanSpace.single p (1 : ℝ)]‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ *
            ∏ i : Fin 2, ‖(![EuclideanSpace.single q (1 : ℝ),
              EuclideanSpace.single p (1 : ℝ)] : Fin 2 → _) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) := by
          rw [Fin.prod_univ_two, dist_eq_norm]; simp [he1, he2]
      _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := hK.dist_le hx hy

/-- Equivalence (converse direction): `HasCkHolderOn α c R 2 u` (`α > 0`) implies
`iteratedFDeriv ℝ 2 u` is `α`-Hölder on every strictly smaller closed ball. -/
public theorem holderOnWith_iteratedFDeriv_two_of_hasCkHolderOn_two
    {α : ℝ≥0} (hα0 : 0 < α) {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : HasCkHolderOn α c R 2 u) :
    ∀ r : ℝ, 0 < r → r < R →
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (closedBall c r) := by
  have hu2 : ContDiffOn ℝ 2 u (ball c R) := hasCkHolderOn_contDiffOn hα0 hu
  intro r hr hrR
  have hex (p q : Fin (n + 1)) :
      ∃ K : ℝ≥0, HolderOnWith K α (coordPartial q (coordPartial p u)) (closedBall c r) :=
    hu.2 p |>.2 q r hr hrR
  choose Kpq hKpq using hex
  refine ⟨∑ p : Fin (n + 1), ∑ q : Fin (n + 1), Kpq p q,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hdist : dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) =
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
      ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact (((continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).isometry.dist_eq
      _ _).symm).trans (dist_eq_norm _ _)
  rw [hdist]
  refine opNorm_le_bound _ (by positivity) fun v ↦
    opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have heval (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c R) (p q : Fin (n + 1)) :
      fderiv ℝ (fderiv ℝ u) ξ (EuclideanSpace.single q (1 : ℝ)) (EuclideanSpace.single p (1 : ℝ)) =
        coordPartial q (coordPartial p u) ξ :=
    (fderiv_coordPartial_apply (hu2.contDiffAt (isOpen_ball.mem_nhds hξ)) p q).symm
  have hexp : (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v w =
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        v.ofLp q * w.ofLp p *
          (coordPartial q (coordPartial p u) x - coordPartial q (coordPartial p u) y) := by
    conv_lhs => rw [euclidVec_eq_sum v, euclidVec_eq_sum w]
    simp only [sub_apply, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [heval x (closedBall_subset_ball hrR hx) p q, heval y (closedBall_subset_ball hrR hy) p q]
    ring
  rw [hexp, Real.norm_eq_abs]
  calc |∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          v.ofLp q * w.ofLp p *
            (coordPartial q (coordPartial p u) x - coordPartial q (coordPartial p u) y)|
      ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          |v.ofLp q * w.ofLp p *
            (coordPartial q (coordPartial p u) x - coordPartial q (coordPartial p u) y)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          ‖v‖ * ‖w‖ * ((Kpq p q : ℝ) * dist x y ^ (α : ℝ)) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hvp : |v.ofLp q| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v q
        have hwp : |w.ofLp p| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w p
        have hkd : |coordPartial q (coordPartial p u) x - coordPartial q (coordPartial p u) y| ≤
            (Kpq p q : ℝ) * dist x y ^ (α : ℝ) := by
          simpa [Real.dist_eq] using (hKpq p q).dist_le hx hy
        exact mul_le_mul (mul_le_mul hvp hwp (abs_nonneg _) (norm_nonneg _)) hkd
          (abs_nonneg _) (by positivity)
    _ = ((∑ p : Fin (n + 1), ∑ q : Fin (n + 1), Kpq p q : ℝ≥0) : ℝ) *
          dist x y ^ (α : ℝ) * ‖v‖ * ‖w‖ := by
        push_cast; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma exists_holderOnWith_closedBall_of_local
    {F : Type*} [NormedAddCommGroup F]
    {α : ℝ≥0} (hα0 : 0 < α) {c : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hloc : ∀ y ∈ closedBall c r, ∃ ρ > 0, ∃ K : ℝ≥0, HolderOnWith K α g (ball y ρ)) :
    ∃ K : ℝ≥0, HolderOnWith K α g (closedBall c r) := by
  have hall (y : EuclideanSpace ℝ (Fin (n + 1))) :
      ∃ ρ > 0, y ∈ closedBall c r → ∃ K : ℝ≥0, HolderOnWith K α g (ball y ρ) := by
    by_cases hy : y ∈ closedBall c r
    · obtain ⟨ρ, hρ, K, hK⟩ := hloc y hy; exact ⟨ρ, hρ, fun _ ↦ ⟨K, hK⟩⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hy⟩
  choose ρ hρ_pos hρ_hol using hall
  have hcov : closedBall c r ⊆ ⋃ y ∈ closedBall c r, ball y (ρ y / 2) :=
    fun y hy ↦ mem_biUnion hy (mem_ball_self (half_pos (hρ_pos y)))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (fun y _ ↦ isOpen_ball) hcov
  let s : Finset (EuclideanSpace ℝ (Fin (n + 1))) := ht_fin.toFinset
  have hs_sub : ∀ y ∈ s, y ∈ closedBall c r := fun y hy ↦ ht_sub (ht_fin.mem_toFinset.1 hy)
  have hs_cov : ∀ x ∈ closedBall c r, ∃ y ∈ s, x ∈ ball y (ρ y / 2) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht_cov hx)
    exact ⟨y, ht_fin.mem_toFinset.2 hy, hxy⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨y, hy, -⟩ := hs_cov c (mem_closedBall_self hr.le); exact ⟨y, hy⟩
  let δ : ℝ := s.inf' hs_ne fun y ↦ ρ y / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun y _ ↦ half_pos (hρ_pos y)
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn_pos : (0 : ℝ≥0) < δnn := by exact_mod_cast hδ_pos
  have hKs_ex (y : EuclideanSpace ℝ (Fin (n + 1))) :
      ∃ K : ℝ≥0, y ∈ closedBall c r → HolderOnWith K α g (ball y (ρ y)) := by
    by_cases hy : y ∈ closedBall c r
    · obtain ⟨K, hK⟩ := hρ_hol y hy; exact ⟨K, fun _ ↦ hK⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose Ky hKy using hKs_ex
  let Kloc : ℝ≥0 := ∑ y ∈ s, Ky y
  have hcont : ContinuousOn g (closedBall c r) := by
    intro x hx
    obtain ⟨y, hy_s, hxy⟩ := hs_cov x hx
    have hcont_y := ((hKy y (hs_sub y hy_s)).continuousOn hα0).continuousAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith [hρ_pos y]) hxy))
    exact hcont_y.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hcont
  let M' : ℝ≥0 := max M.toNNReal 0
  have hnear : ∀ x ∈ closedBall c r, ∀ z ∈ closedBall c r, dist x z < (δnn : ℝ) →
      dist (g x) (g z) ≤ (Kloc : ℝ) * dist x z ^ (α : ℝ) := by
    intro x hx z _ hxz
    obtain ⟨y, hy_s, hxy⟩ := hs_cov x hx
    have hδ_le : (δnn : ℝ) ≤ ρ y / 2 := Finset.inf'_le (fun w ↦ ρ w / 2) hy_s
    have hxy' : x ∈ ball y (ρ y) := ball_subset_ball (by linarith [hρ_pos y]) hxy
    have hzy' : z ∈ ball y (ρ y) := by
      rw [mem_ball] at hxy ⊢
      calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ < (δnn : ℝ) + ρ y / 2 := by rw [dist_comm z x]; linarith
        _ ≤ ρ y := by linarith
    have h1 := (hKy y (hs_sub y hy_s)).dist_le hxy' hzy'
    have hKy_le : Ky y ≤ Kloc := Finset.single_le_sum (fun _ _ ↦ zero_le) hy_s
    exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKy_le) (by positivity))
  have hosc : ∀ x ∈ closedBall c r, ∀ z ∈ closedBall c r,
      dist (g x) (g z) ≤ ((2 * M' : ℝ≥0) : ℝ) := by
    intro x hx z hz
    have h1 : ‖g x‖ ≤ M' := (hM x hx).trans
      ((Real.le_coe_toNNReal M).trans (by exact_mod_cast le_max_left _ _))
    have h2 : ‖g z‖ ≤ M' := (hM z hz).trans
      ((Real.le_coe_toNNReal M).trans (by exact_mod_cast le_max_left _ _))
    refine (dist_le_norm_add_norm _ _).trans ?_
    push_cast; linarith
  exact ⟨_, HolderOnWith.of_dist_lt_of_dist_le hδnn_pos hnear hosc⟩

end HasCkHolder

/-! ### Part 2: Difference-quotient calculus and one-step `C^{2,α} → C^{3,α}` upgrade -/

section DiffQuotStep

variable {n : ℕ}

/-- First derivative of a translated function `ξ ↦ v (ξ + w)`. -/
private lemma fderiv_comp_add_right_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin (n + 1)) → F} {ξ w : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : DifferentiableAt ℝ v (ξ + w)) :
    fderiv ℝ (fun η ↦ v (η + w)) ξ = fderiv ℝ v (ξ + w) := by
  have hadd : HasFDerivAt (fun η : EuclideanSpace ℝ (Fin (n + 1)) ↦ η + w)
      (ContinuousLinearMap.id ℝ _) ξ := (hasFDerivAt_id ξ).add_const w
  have hcomp := (hv.hasFDerivAt.comp ξ hadd).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp

/-- `diffQuot v p h` is `C²` on `ball x₀ R₀` when `v` is `C²` on `ball x₀ (R₀ + δ)` and
`|h| < δ`, with `fderiv` and `iteratedFDeriv 2` commuting with `diffQuot`. -/
private lemma diffQuot_contDiffOn_and_derivs
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {R₀ δ : ℝ} (hδ : 0 < δ) (hv : ContDiffOn ℝ 2 v (ball x₀ (R₀ + δ)))
    (p : Fin (n + 1)) {h : ℝ} (hh : |h| < δ) :
    ContDiffOn ℝ 2 (diffQuot v p h) (ball x₀ R₀) ∧
    (∀ ξ ∈ ball x₀ R₀,
      fderiv ℝ (diffQuot v p h) ξ =
        h⁻¹ • (fderiv ℝ v (ξ + h • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ v ξ)) ∧
    (∀ ξ ∈ ball x₀ R₀,
      fderiv ℝ (fderiv ℝ (diffQuot v p h)) ξ =
        h⁻¹ • (fderiv ℝ (fderiv ℝ v) (ξ + h • EuclideanSpace.single p (1 : ℝ)) -
          fderiv ℝ (fderiv ℝ v) ξ)) ∧
    (∀ ξ ∈ ball x₀ R₀,
      iteratedFDeriv ℝ 2 (diffQuot v p h) ξ =
        h⁻¹ • (iteratedFDeriv ℝ 2 v (ξ + h • EuclideanSpace.single p (1 : ℝ)) -
          iteratedFDeriv ℝ 2 v ξ)) := by
  let w : EuclideanSpace ℝ (Fin (n + 1)) := h • EuclideanSpace.single p (1 : ℝ)
  have hw_norm : ‖w‖ = |h| := by
    simp [w, norm_smul, Real.norm_eq_abs]
  have hshift_mem : ∀ ξ ∈ ball x₀ R₀, ξ + w ∈ ball x₀ (R₀ + δ) := by
    intro ξ hξ
    rw [mem_ball] at hξ ⊢
    calc dist (ξ + w) x₀ ≤ dist (ξ + w) ξ + dist ξ x₀ := dist_triangle _ _ _
      _ = ‖w‖ + dist ξ x₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < δ + R₀ := by rw [hw_norm]; linarith
      _ = R₀ + δ := add_comm _ _
  have hsub_ball : ball x₀ R₀ ⊆ ball x₀ (R₀ + δ) := ball_subset_ball (by linarith)
  have hshift_cd : ContDiffOn ℝ 2 (fun η ↦ v (η + w)) (ball x₀ R₀) :=
    hv.comp (contDiff_id.add contDiff_const).contDiffOn hshift_mem
  have hv_cd : ContDiffOn ℝ 2 v (ball x₀ R₀) := hv.mono hsub_ball
  have hdq_cd : ContDiffOn ℝ 2 (diffQuot v p h) (ball x₀ R₀) :=
    contDiffOn_const.mul (hshift_cd.sub hv_cd)
  have hfd1 (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball x₀ R₀) :
      fderiv ℝ (diffQuot v p h) ξ = h⁻¹ • (fderiv ℝ v (ξ + w) - fderiv ℝ v ξ) := by
    have hd1 : DifferentiableAt ℝ v (ξ + w) :=
      (hv.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hshift_mem ξ hξ))
    have hd2 : DifferentiableAt ℝ v ξ :=
      (hv.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds (hsub_ball hξ))
    have hds : DifferentiableAt ℝ (fun η ↦ v (η + w)) ξ :=
      (hshift_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hξ)
    change fderiv ℝ (fun η ↦ h⁻¹ * (v (η + w) - v η)) ξ = _
    rw [fderiv_const_mul (hds.fun_sub hd2), fderiv_fun_sub hds hd2, fderiv_comp_add_right_at hd1]
  have hfd2 (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball x₀ R₀) :
      fderiv ℝ (fderiv ℝ (diffQuot v p h)) ξ =
        h⁻¹ • (fderiv ℝ (fderiv ℝ v) (ξ + w) - fderiv ℝ (fderiv ℝ v) ξ) := by
    have hev : fderiv ℝ (diffQuot v p h) =ᶠ[𝓝 ξ]
        fun η ↦ h⁻¹ • (fderiv ℝ v (η + w) - fderiv ℝ v η) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hξ) hfd1
    rw [hev.fderiv_eq]
    have hD1_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (ball x₀ (R₀ + δ)) :=
      hv.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
    have hd1 : DifferentiableAt ℝ (fderiv ℝ v) (ξ + w) :=
      (hD1_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hshift_mem ξ hξ))
    have hd2 : DifferentiableAt ℝ (fderiv ℝ v) ξ :=
      (hD1_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hsub_ball hξ))
    have hds : DifferentiableAt ℝ (fun η ↦ fderiv ℝ v (η + w)) ξ :=
      hd1.comp ξ ((differentiableAt_id).add_const w)
    change fderiv ℝ (h⁻¹ • fun η ↦ fderiv ℝ v (η + w) - fderiv ℝ v η) ξ = _
    rw [fderiv_const_smul (hds.fun_sub hd2), fderiv_fun_sub hds hd2, fderiv_comp_add_right_at hd1]
  refine ⟨hdq_cd, hfd1, hfd2, fun ξ hξ ↦ ?_⟩
  apply (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).injective
  rw [continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_sub, continuousMultilinearCurryFin2_iteratedFDeriv_two,
    continuousMultilinearCurryFin2_iteratedFDeriv_two]
  exact hfd2 ξ hξ

/-- **Core one-step difference-quotient regularity on a ball**: if `v ∈ C^{2,α}(B_{2r+δ})` and for
every small `0 < |h| < δ` the difference quotient `diffQuot v p h` solves a uniformly elliptic PDE
with uniformly `α`-Hölder coefficients and RHS on `B_{2r}`, then `∂_p v` is `C^{2,α}` on `B_r`. -/
public theorem contDiffOn_two_and_holder_partial_of_diffQuot_pde
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} {Ka K : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v (ball x₀ (2 * r + δ)))
    (_hv_hol : ∀ ρ < 2 * r + δ,
      ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 v) (closedBall x₀ ρ))
    (p : Fin (n + 1))
    (hpde : ∀ h : ℝ, 0 < |h| → |h| < δ →
      ∃ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam ∧
        (∀ i j, HolderOnWith Ka α (fun ξ ↦ a ξ i j) (ball x₀ (2 * r))) ∧
        HolderOnWith K α (fun ξ ↦ ∑ i, ∑ j, a ξ i j •
          fderiv ℝ (fderiv ℝ (diffQuot v p h)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
          (ball x₀ (2 * r))) :
    ContDiffOn ℝ 2 (coordPartial p v) (ball x₀ r) ∧
      ∃ K' : ℝ≥0, HolderOnWith K' α (iteratedFDeriv ℝ 2 (coordPartial p v)) (ball x₀ r) := by
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ
  have hδ'_lt : δ' < δ := half_lt_self hδ
  -- Uniform C⁰ bound `M₁` on `diffQuot v p h` for `|h| < δ'` on `ball x₀ (2 * r)`.
  have hsub_cl : closedBall x₀ (2 * r + δ') ⊆ ball x₀ (2 * r + δ) :=
    closedBall_subset_ball (by linarith)
  have hcont_D1 : ContinuousOn (fun ξ ↦ ‖fderiv ℝ v ξ‖) (closedBall x₀ (2 * r + δ')) := by
    refine ((hv_cd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).mono
      hsub_cl).norm.congr fun ξ hξ ↦ ?_
    dsimp only; rw [fderivWithin_of_isOpen isOpen_ball (hsub_cl hξ)]
  obtain ⟨M1_raw, hM1_raw⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont_D1
  let M₁ : ℝ≥0 := max M1_raw.toNNReal 1
  have hD1_le (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ closedBall x₀ (2 * r + δ')) :
      ‖fderiv ℝ v ξ‖ ≤ M₁ := by
    have h1 := hM1_raw ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans ((Real.le_coe_toNNReal M1_raw).trans (by exact_mod_cast le_max_left _ _))
  have hdq_c0 (h : ℝ) (hh0 : 0 < |h|) (hh : |h| < δ')
      (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball x₀ (2 * r)) :
      |diffQuot v p h ξ| ≤ M₁ := by
    have hξ1 : ξ ∈ closedBall x₀ (2 * r + δ') :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hξ)
    have hξ2 : ξ + h • EuclideanSpace.single p (1 : ℝ) ∈ closedBall x₀ (2 * r + δ') := by
      rw [mem_closedBall]
      have h1 := mem_ball.1 hξ
      have h2 : ‖h • EuclideanSpace.single p (1 : ℝ)‖ = |h| := by
        simp [norm_smul, Real.norm_eq_abs]
      calc dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) x₀
          ≤ dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) ξ + dist ξ x₀ := dist_triangle _ _ _
        _ = ‖h • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ x₀ := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ 2 * r + δ' := by rw [h2]; linarith
    have hmvt := (convex_closedBall x₀ (2 * r + δ')).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hv_cd.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hsub_cl hz)))
      hD1_le hξ1 hξ2
    rw [Real.norm_eq_abs] at hmvt
    have hsub_norm : ‖ξ + h • EuclideanSpace.single p (1 : ℝ) - ξ‖ = |h| := by
      rw [add_sub_cancel_left]; simp [norm_smul, Real.norm_eq_abs]
    rw [hsub_norm] at hmvt
    rw [diffQuot, abs_mul, abs_inv]
    calc |h|⁻¹ * |v (ξ + h • EuclideanSpace.single p (1 : ℝ)) - v ξ|
        ≤ |h|⁻¹ * ((M₁ : ℝ) * |h|) := mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = M₁ := by field_simp [hh0.ne']
  -- Apply `Scaled.lean` with a single `M` independent of `h`.
  let M_a : ℝ≥0 := Ka * ⟨r, hr.le⟩ ^ (α : ℝ)
  obtain ⟨C_sc, -, hsc⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := n) hα0 hα1 lam Lam M_a
  let K_unif : ℝ≥0 := (C_sc * (r ^ (-(2 + (α : ℝ))) * (M₁ : ℝ) + (K : ℝ))).toNNReal
  have hdq_unif (h : ℝ) (hh0 : 0 < |h|) (hh : |h| < δ') :
      HolderOnWith K_unif α (fderiv ℝ (fderiv ℝ (diffQuot v p h))) (ball x₀ r) := by
    obtain ⟨a, ha_ell, ha_hol, ha_rhs⟩ := hpde h hh0 (hh.trans hδ'_lt)
    obtain ⟨hdq_cd, -, -, -⟩ := diffQuot_contDiffOn_and_derivs hδ hv_cd p (hh.trans hδ'_lt)
    have hM_le : (Ka : ℝ) * r ^ (α : ℝ) ≤ (M_a : ℝ) := by
      simp only [M_a]; push_cast; rfl
    have hsc_res := hsc (b := 0) (c := 0) (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0)
      hr ha_ell ha_hol hM_le (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (by simp) (by simp) (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (by simp) (by simp) hdq_cd (hdq_c0 h hh0 hh) (by simpa using ha_rhs)
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hdist : dist (fderiv ℝ (fderiv ℝ (diffQuot v p h)) x)
          (fderiv ℝ (fderiv ℝ (diffQuot v p h)) y) =
        dist (iteratedFDeriv ℝ 2 (diffQuot v p h) x)
          (iteratedFDeriv ℝ 2 (diffQuot v p h) y) := by
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
      exact (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).isometry.dist_eq
        _ _
    rw [hdist]
    exact hsc_res.dist_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)
  -- Take limit along `h_k = δ' / (2 * (k + 1))` using `HessianLimit`.
  let hk : ℕ → ℝ := fun k ↦ δ' / (2 * ((k : ℝ) + 1))
  have hhk_pos (k : ℕ) : 0 < hk k := by dsimp only [hk]; positivity
  have hhk_lt (k : ℕ) : |hk k| < δ' := by
    rw [abs_of_pos (hhk_pos k)]
    dsimp only [hk]
    have hge : (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc δ' / (2 * ((k : ℝ) + 1)) ≤ δ' / 2 :=
          div_le_div_of_nonneg_left hδ'_pos.le two_pos hge
      _ < δ' := half_lt_self hδ'_pos
  let g : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    fun k ↦ fderiv ℝ (diffQuot v p (hk k))
  have hg_diff (k : ℕ) : DifferentiableOn ℝ (g k) (ball x₀ r) := by
    have hcd := (diffQuot_contDiffOn_and_derivs hδ hv_cd p ((hhk_lt k).trans hδ'_lt)).1
    exact ((hcd.mono (ball_subset_ball (by linarith))).fderiv_of_isOpen isOpen_ball (m := 1)
      (by norm_num)).differentiableOn one_ne_zero
  have hdv_diff : DifferentiableOn ℝ (coordPartial p v) (ball x₀ r) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ v) (ball x₀ r) :=
      (hv_cd.mono (ball_subset_ball (by linarith))).fderiv_of_isOpen isOpen_ball (m := 1)
        (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn hfd).differentiableOn one_ne_zero
  -- Uniform convergence `g k → fderiv ℝ (coordPartial p v)` on `ball x₀ r`.
  have hg_unif : TendstoUniformlyOn g (fderiv ℝ (coordPartial p v)) atTop (ball x₀ r) := by
    have hD2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (closedBall x₀ (r + δ')) := by
      have hsub : closedBall x₀ (r + δ') ⊆ ball x₀ (2 * r + δ) :=
        closedBall_subset_ball (by linarith)
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball x₀ (2 * r + δ)) :=
        hv_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
      refine ((hfd1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).mono
        hsub).congr fun ξ hξ ↦ ?_
      rw [fderivWithin_of_isOpen isOpen_ball (hsub hξ)]
    have hD2_uc : @UniformContinuousOn (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
        PseudoMetricSpace.toUniformSpace PseudoMetricSpace.toUniformSpace
        (fderiv ℝ (fderiv ℝ v)) (closedBall x₀ (r + δ')) :=
      (isCompact_closedBall x₀ (r + δ')).uniformContinuousOn_of_continuous hD2_cont
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 hD2_uc (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ' / (2 * η))
    filter_upwards [Filter.eventually_ge_atTop N₀] with k hkN ξ hξ
    have hhk_lt_η : hk k < η := by
      dsimp only [hk]
      have h1 : δ' / (2 * η) < (k : ℝ) + 1 := by
        have hle : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
        linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * η)).1 h1
      linarith
    have hξ_2r : ξ ∈ ball x₀ (2 * r) := ball_subset_ball (by linarith) hξ
    have hfd_dq := (diffQuot_contDiffOn_and_derivs hδ hv_cd p ((hhk_lt k).trans hδ'_lt)).2.1 ξ hξ_2r
    have hfd_dv : fderiv ℝ (coordPartial p v) ξ =
        fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single p (1 : ℝ)) := by
      have h2 := hv_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hξ))
      have hcp : coordPartial p v = fun y ↦ fderiv ℝ v y (EuclideanSpace.single p (1 : ℝ)) := rfl
      have h1 := (h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single p (1 : ℝ))).fderiv
      ext w
      rw [hcp, h1, flip_apply]
      exact (h2.isSymmSndFDerivAt (by norm_num)).eq w (EuclideanSpace.single p (1 : ℝ))
    let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
      fun z ↦ fderiv ℝ v z - (fderiv ℝ (fderiv ℝ v) ξ) z
    have hseg_sub : closedBall ξ (hk k) ⊆ closedBall x₀ (r + δ') := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      have h1 := mem_ball.1 hξ
      have h2 := hhk_lt k
      rw [abs_of_pos (hhk_pos k)] at h2
      calc dist z x₀ ≤ dist z ξ + dist ξ x₀ := dist_triangle _ _ _
        _ ≤ r + δ' := by linarith
    have hfd1_ball : ContDiffOn ℝ 1 (fderiv ℝ v) (ball x₀ (2 * r + δ)) :=
      hv_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
    have hF_diff (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ closedBall ξ (hk k)) :
        DifferentiableAt ℝ F z :=
      ((hfd1_ball.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) (hseg_sub hz)))).sub
        (fderiv ℝ (fderiv ℝ v) ξ).differentiableAt
    have hF_fderiv (z : EuclideanSpace ℝ (Fin (n + 1))) (hz : z ∈ closedBall ξ (hk k)) :
        ‖fderiv ℝ F z‖ ≤ ε / 2 := by
      have hd1 : DifferentiableAt ℝ (fderiv ℝ v) z :=
        (hfd1_ball.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) (hseg_sub hz)))
      have hfdF : fderiv ℝ F z = fderiv ℝ (fderiv ℝ v) z - fderiv ℝ (fderiv ℝ v) ξ := by
        change fderiv ℝ (fun y ↦ fderiv ℝ v y - (fderiv ℝ (fderiv ℝ v) ξ) y) z = _
        rw [fderiv_fun_sub hd1 (fderiv ℝ (fderiv ℝ v) ξ).differentiableAt,
          ContinuousLinearMap.fderiv]
      have hdz : dist z ξ < η := (mem_closedBall.1 hz).trans_lt hhk_lt_η
      have hξ_cl : ξ ∈ closedBall x₀ (r + δ') :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hξ)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w' ↦ ?_
      rw [hfdF, sub_apply, sub_apply, Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (fderiv ℝ (fderiv ℝ v) z u w') (fderiv ℝ (fderiv ℝ v) ξ u w')
          ≤ (‖w'‖₊ : ℝ) * dist (fderiv ℝ (fderiv ℝ v) z u) (fderiv ℝ (fderiv ℝ v) ξ u) :=
              (ContinuousLinearMap.lipschitzWith_apply w').dist_le_mul _ _
        _ ≤ ‖w'‖ * ((‖u‖₊ : ℝ) * dist (fderiv ℝ (fderiv ℝ v) z) (fderiv ℝ (fderiv ℝ v) ξ)) :=
              mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.lipschitzWith_apply u).dist_le_mul _ _) (norm_nonneg _)
        _ ≤ ‖w'‖ * (‖u‖ * (ε / 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hη z (hseg_sub hz) ξ hξ_cl hdz).le (norm_nonneg _))
                (norm_nonneg _)
        _ = (ε / 2) * ‖u‖ * ‖w'‖ := by ring
    have hnorm_sh : ‖ξ + hk k • EuclideanSpace.single p (1 : ℝ) - ξ‖ = hk k := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hhk_pos k),
        norm_single_one, mul_one]
    have hsh_mem : ξ + hk k • EuclideanSpace.single p (1 : ℝ) ∈ closedBall ξ (hk k) := by
      rw [mem_closedBall, dist_eq_norm, hnorm_sh]
    have hmvt := (convex_closedBall ξ (hk k)).norm_image_sub_le_of_norm_fderiv_le
      hF_diff hF_fderiv (mem_closedBall_self (hhk_pos k).le) hsh_mem
    have hF_sub : F (ξ + hk k • EuclideanSpace.single p (1 : ℝ)) - F ξ =
        fderiv ℝ v (ξ + hk k • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ v ξ -
          hk k • fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single p (1 : ℝ)) := by
      simp only [F, map_add, map_smul]; abel
    rw [hF_sub, hnorm_sh] at hmvt
    rw [dist_comm, dist_eq_norm]
    change ‖g k ξ - fderiv ℝ (coordPartial p v) ξ‖ < ε
    have hrew : g k ξ - fderiv ℝ (coordPartial p v) ξ =
        (hk k)⁻¹ • (fderiv ℝ v (ξ + hk k • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ v ξ -
          hk k • fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single p (1 : ℝ))) := by
      change fderiv ℝ (diffQuot v p (hk k)) ξ - _ = _
      rw [hfd_dq, hfd_dv]; conv_rhs => rw [smul_sub, inv_smul_smul₀ (hhk_pos k).ne']
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hhk_pos k)]
    calc (hk k)⁻¹ * ‖fderiv ℝ v (ξ + hk k • EuclideanSpace.single p (1 : ℝ)) - fderiv ℝ v ξ -
            hk k • fderiv ℝ (fderiv ℝ v) ξ (EuclideanSpace.single p (1 : ℝ))‖
        ≤ (hk k)⁻¹ * (ε / 2 * hk k) := mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = ε / 2 := by field_simp [(hhk_pos k).ne']
      _ < ε := half_lt_self hε
  obtain ⟨hcd2, hhol2⟩ :=
    contDiffOn_two_and_holderOnWith_fderiv_fderiv_of_tendstoLocallyUniformlyOn
      hα0 isOpen_ball (Filter.Eventually.of_forall hg_diff) hdv_diff
      hg_unif.tendstoLocallyUniformlyOn
      (Filter.Eventually.of_forall fun k ↦
        hdq_unif (hk k) (by rw [abs_of_pos (hhk_pos k)]; exact hhk_pos k) (hhk_lt k))
  refine ⟨hcd2, K_unif, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hdist : dist (iteratedFDeriv ℝ 2 (coordPartial p v) x)
        (iteratedFDeriv ℝ 2 (coordPartial p v) y) =
      dist (fderiv ℝ (fderiv ℝ (coordPartial p v)) x)
        (fderiv ℝ (fderiv ℝ (coordPartial p v)) y) := by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
      ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
    exact ((continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ).isometry.dist_eq
      _ _).symm
  rw [hdist]
  exact hhol2.dist_le hx hy

/-- **Interior `C^{2,α} → C^{3,α}` upgrade on `ball c R`** from uniform Schauder bounds on
difference quotients on every strictly smaller concentric ball. -/
public theorem hasCkHolderOn_three_of_diffQuot_pde
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hv : HasCkHolderOn α c R 2 v)
    (hpde : ∀ r : ℝ, 0 < r → r < R →
      ∃ r₁ : ℝ, r < r₁ ∧ r₁ < R ∧
        ∃ δ > 0, r₁ + δ < R ∧
          ∃ (lam Lam : ℝ) (Ka K : ℝ≥0),
            ∀ (p : Fin (n + 1)) (h : ℝ), 0 < |h| → |h| < δ →
              ∃ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
                UniformlyEllipticOn (ball c r₁) a lam Lam ∧
                (∀ i j, HolderOnWith Ka α (fun ξ ↦ a ξ i j) (ball c r₁)) ∧
                HolderOnWith K α (fun ξ ↦ ∑ i, ∑ j, a ξ i j •
                  fderiv ℝ (fderiv ℝ (diffQuot v p h)) ξ
                    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
                  (ball c r₁)) :
    HasCkHolderOn α c R 3 v := by
  have hv2 : ContDiffOn ℝ 2 v (ball c R) := hasCkHolderOn_contDiffOn hα0 hv
  have hv_hol := holderOnWith_iteratedFDeriv_two_of_hasCkHolderOn_two hα0 hv
  refine ⟨hv.1, fun p ↦ ?_⟩
  have hlocal {r : ℝ} (hr : 0 < r) (hrR : r < R) :
      ∃ ρ > 0, ∀ y ∈ closedBall c r,
        ContDiffOn ℝ 2 (coordPartial p v) (ball y ρ) ∧
        ∃ K' : ℝ≥0, HolderOnWith K' α (iteratedFDeriv ℝ 2 (coordPartial p v)) (ball y ρ) := by
    obtain ⟨r₁, hrr₁, hr₁R, δ, hδ_pos, hr₁δ, lam, Lam, Ka, K, ha_all⟩ := hpde r hr hrR
    let ρ : ℝ := (r₁ - r) / 3
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    refine ⟨ρ, hρ_pos, fun y hy ↦ ?_⟩
    have hy_r : dist y c ≤ r := mem_closedBall.1 hy
    have hsub_r1 : ball y (2 * ρ) ⊆ ball c r₁ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      calc dist z c ≤ dist z y + dist y c := dist_triangle _ _ _
        _ < r₁ := by dsimp only [ρ] at hz ⊢; linarith
    have hsub_R : ball y (2 * ρ + δ) ⊆ ball c R := fun z hz ↦ by
      rw [mem_ball] at hz ⊢
      calc dist z c ≤ dist z y + dist y c := dist_triangle _ _ _
        _ < R := by dsimp only [ρ] at hz ⊢; linarith
    have hhol_y : ∀ s < 2 * ρ + δ,
        ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 v) (closedBall y s) := by
      intro s hs
      let s' : ℝ := max (r + max s 0) (r / 2)
      have hs'_pos : 0 < s' := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
      have hs'_lt : s' < R := by
        have h1 : r + max s 0 < R := by
          have := max_lt hs (by positivity); dsimp only [ρ] at *; linarith
        exact max_lt h1 (by linarith)
      obtain ⟨V, hV⟩ := hv_hol s' hs'_pos hs'_lt
      refine ⟨V, hV.mono fun z hz ↦ ?_⟩
      rw [mem_closedBall] at hz ⊢
      calc dist z c ≤ dist z y + dist y c := dist_triangle _ _ _
        _ ≤ r + max s 0 := by linarith [le_max_left s 0]
        _ ≤ s' := le_max_left _ _
    exact contDiffOn_two_and_holder_partial_of_diffQuot_pde
      hα0 hα1 hρ_pos hδ_pos (hv2.mono hsub_R) hhol_y p fun h hh0 hh ↦ by
        obtain ⟨a, ha_ell, ha_hol, ha_rhs⟩ := ha_all p h hh0 hh
        exact ⟨a, ha_ell.mono_set hsub_r1, fun i j ↦ (ha_hol i j).mono hsub_r1, ha_rhs.mono hsub_r1⟩
  have hdv_cd : ContDiffOn ℝ 2 (coordPartial p v) (ball c R) := by
    intro y hy
    have hdy : dist y c < R := mem_ball.1 hy
    let r : ℝ := max (dist y c) (R / 2)
    have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hR) (le_max_right _ _)
    have hrR : r < R := max_lt hdy (half_lt_self hR)
    obtain ⟨ρ, hρ_pos, hloc⟩ := hlocal hr_pos hrR
    obtain ⟨hcd_y, -⟩ := hloc y (mem_closedBall.2 (le_max_left _ _))
    exact (hcd_y.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ_pos))).contDiffWithinAt
  refine hasCkHolderOn_two_of_holderOnWith_iteratedFDeriv_two hdv_cd fun r hr hrR ↦ ?_
  obtain ⟨ρ, hρ_pos, hloc⟩ := hlocal hr hrR
  refine exists_holderOnWith_closedBall_of_local hα0 hr fun y hy ↦ ?_
  obtain ⟨-, K', hK'⟩ := hloc y hy
  exact ⟨ρ, hρ_pos, K', hK'⟩

end DiffQuotStep

/-! ### Part 3: Uniform Hölder bounds on difference quotients of `C^{1,α}` functions and linear
elliptic bootstrap -/

section LinearBootstrap

variable {n : ℕ}

/-- Integral representation of `diffQuot g p h ξ` for `C¹` functions on a ball. -/
private lemma diffQuot_eq_integral_coordPartial
    {c : EuclideanSpace ℝ (Fin (n + 1))} {r₁ δ R : ℝ} (hr₁δ : r₁ + δ < R)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : ContDiffOn ℝ 1 g (ball c R))
    (p : Fin (n + 1)) {h : ℝ} (hh0 : h ≠ 0) (hh : |h| < δ)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ ball c r₁) :
    diffQuot g p h ξ =
      ∫ s in (0 : ℝ)..1, coordPartial p g (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun s ↦ ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)
  have hγ_mem (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) : γ s ∈ ball c R := by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_ball] at hξ ⊢
    have hnorm : ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ ≤ |h| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, norm_single_one, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg h) hs.2
    calc dist (γ s) c ≤ dist (γ s) ξ + dist ξ c := dist_triangle _ _ _
      _ = ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ c := by
          simp only [γ]; rw [dist_eq_norm, add_sub_cancel_left]
      _ < R := by linarith
  have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ g (γ t)) (h * coordPartial p g (γ s)) s := by
    have hγ_d : HasDerivAt γ (h • EuclideanSpace.single p (1 : ℝ)) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
        simpa using (hasDerivAt_id s).mul_const h
      simpa [γ] using (h1.smul_const (EuclideanSpace.single p (1 : ℝ))).const_add ξ
    have hgd : HasFDerivAt g (fderiv ℝ g (γ s)) (γ s) :=
      ((hg.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hγ_mem s hs))).hasFDerivAt
    have hcomp := hgd.comp_hasDerivAt s hγ_d
    simpa only [Function.comp_def, coordPartial, map_smul, smul_eq_mul] using hcomp
  have hcont : ContinuousOn
      (fun s : ℝ ↦ h * coordPartial p g (γ s)) (uIcc 0 1) := by
    have hγ_cont : Continuous γ :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hfd_cont : ContinuousOn (coordPartial p g) (ball c R) := by
      have h1 := hg.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl
      have h2 : ContinuousOn (fderiv ℝ g) (ball c R) :=
        h1.congr fun z hz ↦ (fderivWithin_of_isOpen isOpen_ball hz).symm
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single p (1 : ℝ))).continuous.comp_continuousOn h2
    exact continuousOn_const.mul (hfd_cont.comp hγ_cont.continuousOn hγ_mem)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have h0 : γ 0 = ξ := by simp [γ]
  have h1 : γ 1 = ξ + h • EuclideanSpace.single p (1 : ℝ) := by simp [γ]
  rw [h0, h1] at hftc
  rw [diffQuot, ← hftc, inv_mul_cancel_left₀ hh0]

/-- Uniform `C⁰` and `α`-Hölder bounds for `diffQuot g p h` on `ball c r₁` when `g ∈ C^{1,α}`. -/
private lemma diffQuot_uniform_c0_and_holder
    {α : ℝ≥0} (hα0 : 0 < α) {c : EuclideanSpace ℝ (Fin (n + 1))} {r₁ δ R : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hr₁δ : r₁ + δ < R)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : HasCkHolderOn α c R 1 g) :
    ∃ (Mg : ℝ) (Kg : ℝ≥0), 0 ≤ Mg ∧
      ∀ (p : Fin (n + 1)) (h : ℝ), 0 < |h| → |h| < δ →
        (∀ ξ ∈ ball c r₁, |diffQuot g p h ξ| ≤ Mg) ∧
        HolderOnWith Kg α (diffQuot g p h) (ball c r₁) := by
  let r₂ : ℝ := r₁ + δ
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  have hex (p : Fin (n + 1)) :
      ∃ (Mp : ℝ) (Kp : ℝ≥0), 0 ≤ Mp ∧
        (∀ z ∈ closedBall c r₂, |coordPartial p g z| ≤ Mp) ∧
        HolderOnWith Kp α (coordPartial p g) (closedBall c r₂) := by
    obtain ⟨Kp, hKp⟩ := hg.2 p r₂ hr₂_pos hr₁δ
    obtain ⟨Mp_raw, hMp_raw⟩ := (isCompact_closedBall c r₂).exists_bound_of_continuousOn
      (hKp.continuousOn hα0)
    refine ⟨max Mp_raw 0, Kp, le_max_right _ _, fun z hz ↦ ?_, hKp⟩
    have h1 := hMp_raw z hz
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  choose Mp Kp hMp_nn hMp hKp using hex
  let Mg : ℝ := ∑ p : Fin (n + 1), Mp p
  let Kg : ℝ≥0 := ∑ p : Fin (n + 1), Kp p
  refine ⟨Mg, Kg, Finset.sum_nonneg fun p _ ↦ hMp_nn p, fun p h hh0 hh ↦ ?_⟩
  have hMp_le : Mp p ≤ Mg := Finset.single_le_sum (fun q _ ↦ hMp_nn q) (Finset.mem_univ p)
  have hKp_le : Kp p ≤ Kg := Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ p)
  have hmem (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ξ + (s * h) • EuclideanSpace.single p (1 : ℝ) ∈ closedBall c r₂ := by
    rw [mem_ball] at hξ
    rw [mem_closedBall]
    have hnorm : ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ ≤ |h| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, norm_single_one, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg h) hs.2
    calc dist (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) c
        ≤ dist (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) ξ + dist ξ c :=
          dist_triangle _ _ _
      _ = ‖(s * h) • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ c := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ r₂ := by dsimp only [r₂]; linarith
  have hcont_shift (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁) :
      ContinuousOn (fun s : ℝ ↦
        coordPartial p g (ξ + (s * h) • EuclideanSpace.single p (1 : ℝ))) (uIcc 0 1) := by
    have hγ : Continuous (fun s : ℝ ↦ ξ + (s * h) • EuclideanSpace.single p (1 : ℝ)) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact ((hKp p).continuousOn hα0).comp hγ.continuousOn fun s hs ↦
      hmem ξ hξ s (by rwa [uIcc_of_le zero_le_one] at hs)
  have hh_ne : h ≠ 0 := abs_pos.1 hh0
  constructor
  · intro ξ hξ
    rw [diffQuot_eq_integral_coordPartial hr₁δ hg.1 p hh_ne hh hξ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := Mg) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        exact (hMp p _ (hmem ξ hξ s ⟨hs.1.le, hs.2⟩)).trans hMp_le
    simpa [Real.norm_eq_abs] using hbd
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, diffQuot_eq_integral_coordPartial hr₁δ hg.1 p hh_ne hh hx,
      diffQuot_eq_integral_coordPartial hr₁δ hg.1 p hh_ne hh hy,
      ← intervalIntegral.integral_sub (hcont_shift x hx).intervalIntegrable
        (hcont_shift y hy).intervalIntegrable]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (Kg : ℝ) * dist x y ^ (α : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have h1 := (hKp p).dist_le (hmem x hx s ⟨hs.1.le, hs.2⟩) (hmem y hy s ⟨hs.1.le, hs.2⟩)
        rw [Real.dist_eq, dist_add_right] at h1
        rw [Real.norm_eq_abs]
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKp_le) (by positivity))
    simpa [Real.norm_eq_abs] using hbd

/-- **Inductive linear elliptic bootstrap**: on `ball c R`, if a linear non-divergence-form
uniformly elliptic operator `∑ i j, a ξ i j * ∂_i ∂_j w ξ = F ξ` has `C^{k+1,α}` coefficients and
RHS and a `C^{k+2,α}` solution `w`, then `w` is `C^{k+3,α}` on `ball c R`. -/
public theorem linear_elliptic_bootstrap
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) :
    ∀ k : ℕ,
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {F w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        (∀ r : ℝ, 0 < r → r < R → ∃ lam Lam : ℝ, UniformlyEllipticOn (ball c r) a lam Lam) →
        (∀ i j, HasCkHolderOn α c R (k + 1) (fun ξ ↦ a ξ i j)) →
        HasCkHolderOn α c R (k + 1) F →
        HasCkHolderOn α c R (k + 2) w →
        (∀ ξ ∈ ball c R,
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a ξ i j * fderiv ℝ (fderiv ℝ w) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = F ξ) →
        HasCkHolderOn α c R (k + 3) w := by
  intro k
  induction k with
  | zero =>
    intro a F w ha_ell ha_reg hF_reg hw_reg hpde
    have hw2 : ContDiffOn ℝ 2 w (ball c R) := hasCkHolderOn_contDiffOn hα0 hw_reg
    refine hasCkHolderOn_three_of_diffQuot_pde hα0 hα1 hR hw_reg fun r hr hrR ↦ ?_
    let r₁ : ℝ := (2 * r + R) / 3
    let δ : ℝ := (R - r) / 6
    let r₂ : ℝ := r₁ + δ
    have hrr₁ : r < r₁ := by dsimp only [r₁]; linarith
    have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hr₁δ : r₁ + δ < R := by dsimp only [r₁, δ]; linarith
    have hr₂_pos : 0 < r₂ := by dsimp only [r₂, r₁, δ]; linarith
    obtain ⟨lam, Lam, ha_ell2⟩ := ha_ell r₂ hr₂_pos hr₁δ
    -- Uniform `α`-Hölder constant `Ka` for `a · i j` on `closedBall c r₂`.
    have ha_hol_ex (i j : Fin (n + 1)) :
        ∃ Ka_ij : ℝ≥0, HolderOnWith Ka_ij α (fun ξ ↦ a ξ i j) (closedBall c r₂) :=
      (hasCkHolderOn_mono hα1.le (ha_reg i j)) r₂ hr₂_pos hr₁δ
    choose Ka_ij hKa_ij using ha_hol_ex
    let Ka : ℝ≥0 := ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Ka_ij i j
    -- Uniform `C⁰` and `α`-Hölder bounds on `diffQuot (a · i j) p h` and `diffQuot F p h`.
    have ha_dq_ex (i j : Fin (n + 1)) :=
      diffQuot_uniform_c0_and_holder hα0 (hr.trans hrr₁) hδ_pos hr₁δ (ha_reg i j)
    choose Ma_dq Ka_dq hMa_dq_nn ha_dq using ha_dq_ex
    obtain ⟨MF_dq, KF_dq, -, hF_dq⟩ :=
      diffQuot_uniform_c0_and_holder hα0 (hr.trans hrr₁) hδ_pos hr₁δ hF_reg
    let D2w (i j : Fin (n + 1)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
      fderiv ℝ (fderiv ℝ w) ξ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    -- Uniform `C⁰` and `α`-Hölder bounds on `∂_i ∂_j w` on `closedBall c r₂`.
    have hw_D2_ex (i j : Fin (n + 1)) :
        ∃ (Mw_ij : ℝ) (Kw_ij : ℝ≥0), 0 ≤ Mw_ij ∧
          (∀ ξ ∈ closedBall c r₂, |D2w i j ξ| ≤ Mw_ij) ∧
          HolderOnWith Kw_ij α (D2w i j) (closedBall c r₂) := by
      obtain ⟨Kw, hKw⟩ := (hw_reg.2 j).2 i r₂ hr₂_pos hr₁δ
      have heq_ij : EqOn (D2w i j) (coordPartial i (coordPartial j w)) (closedBall c r₂) :=
        fun ξ hξ ↦ (fderiv_coordPartial_apply
          (hw2.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr₁δ hξ))) j i).symm
      have hKw' : HolderOnWith Kw α (D2w i j) (closedBall c r₂) :=
        HolderOnWith.of_dist_le fun x hx y hy ↦ by
          change dist (D2w i j x) (D2w i j y) ≤ _
          rw [heq_ij hx, heq_ij hy]; exact hKw.dist_le hx hy
      obtain ⟨Mw_raw, hMw_raw⟩ := (isCompact_closedBall c r₂).exists_bound_of_continuousOn
        (hKw'.continuousOn hα0)
      refine ⟨max Mw_raw 0, Kw, le_max_right _ _, fun ξ hξ ↦ ?_, hKw'⟩
      have h1 := hMw_raw ξ hξ; rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    choose Mw_ij Kw_ij hMw_nn hMw_ij hKw_ij using hw_D2_ex
    let K_rhs : ℝ≥0 := KF_dq + ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      ((Ma_dq i j).toNNReal * Kw_ij i j + Ka_dq i j * (Mw_ij i j).toNNReal)
    refine ⟨r₁, hrr₁, hr₁R, δ, hδ_pos, hr₁δ, lam, Lam, Ka, K_rhs, fun p h hh0 hh ↦ ?_⟩
    let ash : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun ξ ↦ a (ξ + h • EuclideanSpace.single p (1 : ℝ))
    have hsh_sub (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁) :
        ξ + h • EuclideanSpace.single p (1 : ℝ) ∈ ball c r₂ := by
      rw [mem_ball] at hξ ⊢
      have h2 : ‖h • EuclideanSpace.single p (1 : ℝ)‖ = |h| := by
        simp [norm_smul, Real.norm_eq_abs]
      calc dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) c
          ≤ dist (ξ + h • EuclideanSpace.single p (1 : ℝ)) ξ + dist ξ c := dist_triangle _ _ _
        _ = ‖h • EuclideanSpace.single p (1 : ℝ)‖ + dist ξ c := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ < r₂ := by rw [h2]; dsimp only [r₂]; linarith
    refine ⟨ash, ?_, fun i j ↦ ?_, ?_⟩
    · rw [uniformlyEllipticOn_iff] at ha_ell2 ⊢
      exact ⟨ha_ell2.1, ha_ell2.2.1, fun ξ hξ ↦ ha_ell2.2.2 (hsh_sub ξ hξ)⟩
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h1 := (hKa_ij i j).dist_le (ball_subset_closedBall (hsh_sub x hx))
        (ball_subset_closedBall (hsh_sub y hy))
      rw [dist_add_right] at h1
      have hle : Ka_ij i j ≤ Ka :=
        (Finset.single_le_sum (f := Ka_ij i) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a' ↦ ∑ b', Ka_ij a' b') (fun _ _ ↦ zero_le)
            (Finset.mem_univ i))
      exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
    · -- Algebraically express `L_{ash}(D_p^h w) = D_p^h F - ∑ i j (D_p^h a_{ij}) ∂_i ∂_j w`.
      have heq_rhs (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c r₁) :
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            ash ξ i j • fderiv ℝ (fderiv ℝ (diffQuot w p h)) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
          diffQuot F p h ξ -
            ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              diffQuot (fun η ↦ a η i j) p h ξ * D2w i j ξ := by
        have hD2_dq := (diffQuot_contDiffOn_and_derivs hδ_pos
          (hw2.mono (ball_subset_ball hr₁δ.le)) p hh).2.2.1 ξ hξ
        have hp1 := hpde (ξ + h • EuclideanSpace.single p (1 : ℝ))
          (ball_subset_ball hr₁δ.le (hsh_sub ξ hξ))
        have hp0 := hpde ξ (ball_subset_ball (by linarith) hξ)
        simp_rw [smul_eq_mul, hD2_dq, smul_apply, sub_apply, smul_eq_mul]
        rw [diffQuot, ← hp1, ← hp0]
        simp_rw [diffQuot, D2w]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change a (ξ + h • EuclideanSpace.single p (1 : ℝ)) i j * _ = _
        ring
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [heq_rhs x hx, heq_rhs y hy, Real.dist_eq]
      have hF_d : |diffQuot F p h x - diffQuot F p h y| ≤ (KF_dq : ℝ) * dist x y ^ (α : ℝ) := by
        simpa [Real.dist_eq] using (hF_dq p h hh0 hh).2.dist_le hx hy
      have hterm_d (i j : Fin (n + 1)) :
          |diffQuot (fun η ↦ a η i j) p h x * D2w i j x -
            diffQuot (fun η ↦ a η i j) p h y * D2w i j y| ≤
          (((Ma_dq i j).toNNReal * Kw_ij i j + Ka_dq i j * (Mw_ij i j).toNNReal : ℝ≥0) : ℝ) *
            dist x y ^ (α : ℝ) := by
        have hsplit : diffQuot (fun η ↦ a η i j) p h x * D2w i j x -
            diffQuot (fun η ↦ a η i j) p h y * D2w i j y =
            diffQuot (fun η ↦ a η i j) p h x * (D2w i j x - D2w i j y) +
            (diffQuot (fun η ↦ a η i j) p h x - diffQuot (fun η ↦ a η i j) p h y) *
              D2w i j y := by ring
        rw [hsplit]
        have hx_r2 : x ∈ closedBall c r₂ :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hx)
        have hy_r2 : y ∈ closedBall c r₂ :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hy)
        have h1 : |diffQuot (fun η ↦ a η i j) p h x| ≤ Ma_dq i j := (ha_dq i j p h hh0 hh).1 x hx
        have h2 : |D2w i j x - D2w i j y| ≤ (Kw_ij i j : ℝ) * dist x y ^ (α : ℝ) := by
          simpa [Real.dist_eq] using (hKw_ij i j).dist_le hx_r2 hy_r2
        have h3 : |diffQuot (fun η ↦ a η i j) p h x - diffQuot (fun η ↦ a η i j) p h y| ≤
            (Ka_dq i j : ℝ) * dist x y ^ (α : ℝ) := by
          simpa [Real.dist_eq] using (ha_dq i j p h hh0 hh).2.dist_le hx hy
        have h4 : |D2w i j y| ≤ Mw_ij i j := hMw_ij i j y hy_r2
        calc |diffQuot (fun η ↦ a η i j) p h x * (D2w i j x - D2w i j y) +
              (diffQuot (fun η ↦ a η i j) p h x - diffQuot (fun η ↦ a η i j) p h y) *
                D2w i j y|
            ≤ |diffQuot (fun η ↦ a η i j) p h x| * |D2w i j x - D2w i j y| +
              |diffQuot (fun η ↦ a η i j) p h x - diffQuot (fun η ↦ a η i j) p h y| *
                |D2w i j y| := by
              refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
          _ ≤ Ma_dq i j * ((Kw_ij i j : ℝ) * dist x y ^ (α : ℝ)) +
              ((Ka_dq i j : ℝ) * dist x y ^ (α : ℝ)) * Mw_ij i j :=
              add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (hMa_dq_nn i j))
                (mul_le_mul h3 h4 (abs_nonneg _) (by positivity))
          _ = (((Ma_dq i j).toNNReal * Kw_ij i j + Ka_dq i j * (Mw_ij i j).toNNReal : ℝ≥0) : ℝ) *
                dist x y ^ (α : ℝ) := by
              push_cast
              rw [Real.coe_toNNReal _ (hMa_dq_nn i j), Real.coe_toNNReal _ (hMw_nn i j)]; ring
      have hrew : (diffQuot F p h x - ∑ i, ∑ j, diffQuot (fun η ↦ a η i j) p h x * D2w i j x) -
          (diffQuot F p h y - ∑ i, ∑ j, diffQuot (fun η ↦ a η i j) p h y * D2w i j y) =
          (diffQuot F p h x - diffQuot F p h y) -
            ∑ i, ∑ j, (diffQuot (fun η ↦ a η i j) p h x * D2w i j x -
              diffQuot (fun η ↦ a η i j) p h y * D2w i j y) := by
        simp_rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      calc |(diffQuot F p h x - diffQuot F p h y) -
              ∑ i, ∑ j, (diffQuot (fun η ↦ a η i j) p h x * D2w i j x -
                diffQuot (fun η ↦ a η i j) p h y * D2w i j y)|
          ≤ |diffQuot F p h x - diffQuot F p h y| +
              ∑ i, ∑ j, |diffQuot (fun η ↦ a η i j) p h x * D2w i j x -
                diffQuot (fun η ↦ a η i j) p h y * D2w i j y| :=
            (abs_sub _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)))
        _ ≤ (KF_dq : ℝ) * dist x y ^ (α : ℝ) +
              ∑ i, ∑ j, (((Ma_dq i j).toNNReal * Kw_ij i j +
                Ka_dq i j * (Mw_ij i j).toNNReal : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
            add_le_add hF_d (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_d i j)
        _ = (K_rhs : ℝ) * dist x y ^ (α : ℝ) := by
            simp only [K_rhs]; push_cast; simp_rw [← Finset.sum_mul]; ring
  | succ k ih =>
    intro a F w ha_ell ha_reg hF_reg hw_reg hpde
    have hw3 : ContDiffOn ℝ 3 w (ball c R) :=
      (hasCkHolderOn_contDiffOn hα0 hw_reg).of_le (by norm_cast; omega)
    have hw2 : ContDiffOn ℝ 2 w (ball c R) := hw3.of_le (by norm_num)
    refine ⟨hw_reg.1, fun p ↦ ?_⟩
    -- Differentiate the PDE once in direction `e_p`:
    -- `∑ i j a_{ij} ∂_i ∂_j (∂_p w) = ∂_p F - ∑ i j (∂_p a_{ij}) ∂_i ∂_j w`.
    let Gp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun ξ ↦
      coordPartial p F ξ -
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          coordPartial p (fun η ↦ a η i j) ξ * coordPartial i (coordPartial j w) ξ
    have hGp_reg : HasCkHolderOn α c R (k + 1) Gp := by
      refine hasCkHolderOn_sub (hF_reg.2 p) ?_
      refine hasCkHolderOn_sum hα1.le Finset.univ fun i _ ↦
        hasCkHolderOn_sum hα1.le Finset.univ fun j _ ↦ ?_
      exact hasCkHolderOn_mul hα0 hα1.le ((ha_reg i j).2 p)
        (hasCkHolderOn_of_le hα1.le (by omega) ((hw_reg.2 j).2 i))
    have hGp_pde (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c R) :
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          a ξ i j * fderiv ℝ (fderiv ℝ (coordPartial p w)) ξ
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = Gp ξ := by
      have hball_nhds := isOpen_ball.mem_nhds hξ
      have hev : (fun η ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a η i j * coordPartial i (coordPartial j w) η) =ᶠ[𝓝 ξ] F := by
        filter_upwards [hball_nhds] with η hη
        rw [← hpde η hη]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(fderiv_coordPartial_apply (hw2.contDiffAt (isOpen_ball.mem_nhds hη)) j i).symm]
      have hF_eq : coordPartial p F ξ =
          coordPartial p (fun η ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a η i j * coordPartial i (coordPartial j w) η) ξ := by
        rw [coordPartial_apply, coordPartial_apply, hev.fderiv_eq]
      have hda (i j : Fin (n + 1)) : DifferentiableAt ℝ (fun η ↦ a η i j) ξ :=
        ((ha_reg i j).1.differentiableOn one_ne_zero).differentiableAt hball_nhds
      have hdw_ij (i j : Fin (n + 1)) :
          DifferentiableAt ℝ (coordPartial i (coordPartial j w)) ξ :=
        (((hw_reg.2 j).2 i).1.differentiableOn one_ne_zero).differentiableAt hball_nhds
      have hterm_diff (i j : Fin (n + 1)) :
          DifferentiableAt ℝ (fun η ↦ a η i j * coordPartial i (coordPartial j w) η) ξ :=
        (hda i j).mul (hdw_ij i j)
      have hsum_fd : coordPartial p (fun η ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            a η i j * coordPartial i (coordPartial j w) η) ξ =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (a ξ i j * coordPartial p (coordPartial i (coordPartial j w)) ξ +
              coordPartial p (fun η ↦ a η i j) ξ * coordPartial i (coordPartial j w) ξ) := by
        rw [coordPartial_apply]
        rw [fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hterm_diff i j,
          sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fderiv_fun_sum fun j _ ↦ hterm_diff i j, sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fderiv_fun_mul (hda i j) (hdw_ij i j), add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, coordPartial_apply, coordPartial_apply, coordPartial_apply]
        ring
      -- Symmetry of third partial derivatives: `∂_p ∂_i ∂_j w = ∂_i ∂_j ∂_p w`.
      have hcomm (i j : Fin (n + 1)) :
          fderiv ℝ (fderiv ℝ (coordPartial p w)) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
            coordPartial p (coordPartial i (coordPartial j w)) ξ := by
        have hjp_eq : coordPartial j (coordPartial p w) =ᶠ[𝓝 ξ]
            coordPartial p (coordPartial j w) := by
          filter_upwards [hball_nhds] with η hη
          have h2 := hw2.contDiffAt (isOpen_ball.mem_nhds hη)
          rw [fderiv_coordPartial_apply h2 p j, fderiv_coordPartial_apply h2 j p]
          exact (h2.isSymmSndFDerivAt (by norm_num)).eq
            (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single p (1 : ℝ))
        have hcd_dj : ContDiffAt ℝ 2 (coordPartial j w) ξ :=
          (hasCkHolderOn_contDiffOn hα0 (hasCkHolderOn_of_le hα1.le (j := 2) (by omega)
            (hw_reg.2 j))).contDiffAt hball_nhds
        have hcd_dp : ContDiffAt ℝ 2 (coordPartial p w) ξ :=
          (hasCkHolderOn_contDiffOn hα0 (hasCkHolderOn_of_le hα1.le (j := 2) (by omega)
            (hw_reg.2 p))).contDiffAt hball_nhds
        have h1 : fderiv ℝ (fderiv ℝ (coordPartial p w)) ξ
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
            coordPartial i (coordPartial j (coordPartial p w)) ξ :=
          (fderiv_coordPartial_apply hcd_dp j i).symm
        have h2 : coordPartial i (coordPartial j (coordPartial p w)) ξ =
            coordPartial i (coordPartial p (coordPartial j w)) ξ := by
          rw [coordPartial_apply, coordPartial_apply, hjp_eq.fderiv_eq]
        have h3 : coordPartial i (coordPartial p (coordPartial j w)) ξ =
            coordPartial p (coordPartial i (coordPartial j w)) ξ := by
          rw [fderiv_coordPartial_apply hcd_dj p i, fderiv_coordPartial_apply hcd_dj i p]
          exact (hcd_dj.isSymmSndFDerivAt (by norm_num)).eq
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single p (1 : ℝ))
        exact h1.trans (h2.trans h3)
      simp only [Gp, hF_eq, hsum_fd]
      simp_rw [Finset.sum_add_distrib, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcomm i j]
    exact ih ha_ell (fun i j ↦ hasCkHolderOn_mono hα1.le (ha_reg i j)) hGp_reg (hw_reg.2 p) hGp_pde

end LinearBootstrap

end PaperLib.Analysis.PDE
