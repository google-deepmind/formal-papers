/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LogConvex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.Tendsto

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Posynomials, Multivariate Log-Convexity, and First-Order Surrogates

Building on `Convex.LogConvexOn` from `PaperLib.Analysis.Convex.LogConvex`, this module develops
base-`b` log-convexity of finite sums, multivariate power-monomial and posynomial log-convexity
with nonpositive exponents on the positive orthant `(0, ∞)^ι`, rational-linear fractional
log-convexity and log-concavity, first-order tangent minorant and majorant bounds for convex and
concave functions on `ℝ` and real normed spaces, and abstract monotone convergence for successive
minorization-maximization sequences.

## Main declarations

* `PaperLib.Convex.convexOn_logb_of_logConvexOn`, `PaperLib.Convex.convexOn_log_finset_sum`,
  `PaperLib.Convex.convexOn_logb_finset_sum`.
* `PaperLib.Convex.logConvexOn_rpow_Ioi`, `PaperLib.Convex.logConvexOn_prod_rpow_Ioi`,
  `PaperLib.Convex.logConvexOn_finset_prod_rpow_Ioi`, `PaperLib.Convex.logConvexOn_pi_rpow_Ioi`,
  `PaperLib.Convex.posynomial_sum_pos`, `PaperLib.Convex.logConvexOn_posynomial_sum`,
  `PaperLib.Convex.convexOn_logb_posynomial_sum`.
* `PaperLib.Convex.convexOn_tangent_le_of_hasDerivAt`,
  `PaperLib.Convex.concaveOn_le_tangent_of_hasDerivAt`,
  `PaperLib.Convex.convexOn_tangent_le_of_hasFDerivAt`,
  `PaperLib.Convex.concaveOn_le_tangent_of_hasFDerivAt`,
  `PaperLib.Convex.logb_posynomial_sum_tangent_le`,
  `PaperLib.Convex.convexOn_logb_add_div`, `PaperLib.Convex.logb_add_div_tangent_le`,
  `PaperLib.Convex.concaveOn_logb_add_div_inv`, `PaperLib.Convex.logb_add_div_inv_le_tangent`,
  `PaperLib.Convex.concaveOn_logb_add_mul`, `PaperLib.Convex.logb_add_mul_le_tangent`.
* `PaperLib.Convex.monotone_of_sca_surrogate`,
  `PaperLib.Convex.tendsto_of_bounded_sca_surrogate`.
* `PaperLib.Convex.not_logConvexOn_rpow_Ioi_of_pos`,
  `PaperLib.Convex.not_convexOn_logb_neg_coeff`.

## References

* Qian Dan, Hongjiang Lei, Ki-Hong Park, Weijia Lei, Gaofeng Pan, *Proactive Eavesdropping in
  Relay Systems via Trajectory and Power Optimization*, arXiv:2407.07314 (2024) (source licensed
  under CC BY 4.0).
-/

open Filter Finset Set
open PaperLib.Optimization.FirstOrder
open scoped Topology
open _root_.Convex (LogConvexOn)

namespace PaperLib.Convex

section LogConvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A positive log-convex function on `s` has a convex base-`b` logarithm on `s` when `1 < b`. -/
public theorem convexOn_logb_of_logConvexOn {s : Set E} {f : E → ℝ} {b : ℝ} (hb : 1 < b)
    (hf : LogConvexOn s f) (hpos : ∀ x ∈ s, 0 < f x) :
    ConvexOn ℝ s (fun x ↦ Real.logb b (f x)) := by
  have hlog : ConvexOn ℝ s (fun x ↦ (Real.log b)⁻¹ * Real.log (f x)) :=
    (hf.convexOn_log hpos).smul (inv_nonneg.mpr (Real.log_pos hb).le)
  refine hlog.congr fun x _ ↦ ?_
  rw [Real.logb, div_eq_inv_mul]

/-- The natural logarithm of a positive finite sum of log-convex functions on `s` is convex. -/
public theorem convexOn_log_finset_sum {ι : Type*} (I : Finset ι) {s : Set E} {f : ι → E → ℝ}
    (hs : Convex ℝ s) (hf : ∀ i ∈ I, LogConvexOn s (f i))
    (hpos : ∀ x ∈ s, 0 < ∑ i ∈ I, f i x) :
    ConvexOn ℝ s (fun x ↦ Real.log (∑ i ∈ I, f i x)) :=
  (LogConvexOn.sum I hs hf).convexOn_log hpos

/-- The base-`b` logarithm (`1 < b`) of a positive finite sum of log-convex functions on `s` is
convex on `s`. -/
public theorem convexOn_logb_finset_sum {ι : Type*} (I : Finset ι) {s : Set E} {f : ι → E → ℝ}
    {b : ℝ} (hb : 1 < b) (hs : Convex ℝ s) (hf : ∀ i ∈ I, LogConvexOn s (f i))
    (hpos : ∀ x ∈ s, 0 < ∑ i ∈ I, f i x) :
    ConvexOn ℝ s (fun x ↦ Real.logb b (∑ i ∈ I, f i x)) :=
  convexOn_logb_of_logConvexOn hb (LogConvexOn.sum I hs hf) hpos

end LogConvex

section Posynomial

/-- On `(0, ∞)`, `x ↦ x ^ p` is log-convex for every nonpositive exponent `p ≤ 0`. -/
public theorem logConvexOn_rpow_Ioi {p : ℝ} (hp : p ≤ 0) :
    LogConvexOn (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  refine ⟨convex_Ioi 0, fun x hx ↦ Real.rpow_nonneg hx.le p, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hgm : x ^ a * y ^ b ≤ a * x + b * y :=
    Real.geom_mean_le_arith_mean2_weighted ha hb hx0.le hy0.le hab
  have hgm_pos : 0 < x ^ a * y ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx0 a) (Real.rpow_pos_of_pos hy0 b)
  calc
    (a • x + b • y) ^ p
      = (a * x + b * y) ^ p := by simp [smul_eq_mul]
    _ ≤ (x ^ a * y ^ b) ^ p := Real.rpow_le_rpow_of_nonpos hgm_pos hgm hp
    _ = (x ^ a) ^ p * (y ^ b) ^ p := Real.mul_rpow (Real.rpow_nonneg hx0.le a)
          (Real.rpow_nonneg hy0.le b)
    _ = (x ^ p) ^ a * (y ^ p) ^ b := by
        rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hy0.le, mul_comm a p, mul_comm b p,
          Real.rpow_mul hx0.le, Real.rpow_mul hy0.le]

/-- On `(0, ∞) × (0, ∞)`, `(x, y) ↦ x ^ p * y ^ q` is log-convex whenever `p ≤ 0` and `q ≤ 0`. -/
public theorem logConvexOn_prod_rpow_Ioi {p q : ℝ} (hp : p ≤ 0) (hq : q ≤ 0) :
    LogConvexOn (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun z : ℝ × ℝ ↦ z.1 ^ p * z.2 ^ q) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0),
    fun z hz ↦ mul_nonneg (Real.rpow_nonneg hz.1.le p) (Real.rpow_nonneg hz.2.le q),
    fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hx := (logConvexOn_rpow_Ioi hp).apply_le hu.1 hv.1 ha hb hab
  have hy := (logConvexOn_rpow_Ioi hq).apply_le hu.2 hv.2 ha hb hab
  have hmul := mul_le_mul hx hy (Real.rpow_nonneg (convex_Ioi 0 hu.2 hv.2 ha hb hab).le q)
    (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hu.1.le p) a)
      (Real.rpow_nonneg (Real.rpow_nonneg hv.1.le p) b))
  calc
    (a • u + b • v).1 ^ p * (a • u + b • v).2 ^ q
      = (a • u.1 + b • v.1) ^ p * (a • u.2 + b • v.2) ^ q := rfl
    _ ≤ ((u.1 ^ p) ^ a * (v.1 ^ p) ^ b) * ((u.2 ^ q) ^ a * (v.2 ^ q) ^ b) := hmul
    _ = (u.1 ^ p * u.2 ^ q) ^ a * (v.1 ^ p * v.2 ^ q) ^ b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hu.1.le p) (Real.rpow_nonneg hu.2.le q),
          Real.mul_rpow (Real.rpow_nonneg hv.1.le p) (Real.rpow_nonneg hv.2.le q)]
        ring

/-- On the positive orthant `Set.pi (↑J) (fun _ ↦ Set.Ioi 0)`, the multivariate power monomial
`x ↦ ∏ i ∈ J, x i ^ p i` is log-convex whenever `p i ≤ 0` for all `i ∈ J`. -/
public theorem logConvexOn_finset_prod_rpow_Ioi {ι : Type*} (J : Finset ι)
    {p : ι → ℝ} (hp : ∀ i ∈ J, p i ≤ 0) :
    LogConvexOn (Set.pi (↑J) fun _ : ι ↦ Set.Ioi (0 : ℝ))
      (fun x : ι → ℝ ↦ ∏ i ∈ J, x i ^ p i) := by
  set S : Set (ι → ℝ) := Set.pi (↑J) fun _ : ι ↦ Set.Ioi (0 : ℝ)
  have hS : Convex ℝ S := convex_pi fun _ _ ↦ convex_Ioi 0
  refine LogConvexOn.prod J hS fun i hi ↦ ?_
  have hcomp := (logConvexOn_rpow_Ioi (hp i hi)).comp_linearMap
    (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  exact hcomp.subset (fun x hx ↦ hx i (Finset.mem_coe.mpr hi)) hS

/-- On `(0, ∞)^ι` with `[Fintype ι]`, `x ↦ ∏ i : ι, x i ^ p i` is log-convex whenever
`p i ≤ 0` for all `i`. -/
public theorem logConvexOn_pi_rpow_Ioi {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i : ι, p i ≤ 0) :
    LogConvexOn (Set.pi Set.univ fun _ : ι ↦ Set.Ioi (0 : ℝ))
      (fun x : ι → ℝ ↦ ∏ i : ι, x i ^ p i) := by
  simpa using logConvexOn_finset_prod_rpow_Ioi Finset.univ fun i _ ↦ hp i

/-- Positivity of a finite multivariate posynomial `∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i` on
the positive orthant when `c k ≥ 0` and `0 < ∑ k ∈ I, c k`. -/
public theorem posynomial_sum_pos {ι κ : Type*} (I : Finset κ) (J : Finset ι)
    {c : κ → ℝ} (hc : ∀ k ∈ I, 0 ≤ c k) (hsum : 0 < ∑ k ∈ I, c k)
    (p : κ → ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ Set.pi (↑J) fun _ : ι ↦ Set.Ioi (0 : ℝ)) :
    0 < ∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i := by
  obtain ⟨k₀, hk₀, hc₀⟩ : ∃ k ∈ I, 0 < c k := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ k ∈ I, c k ≤ 0 := Finset.sum_nonpos hnone
    linarith
  refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (hc k hk)
    (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi).le _)) ?_
  refine ⟨k₀, hk₀, mul_pos hc₀ (Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hx i hi) _)⟩

/-- On the positive orthant `Set.pi (↑J) (fun _ ↦ Set.Ioi 0)`, any nonnegative finite sum of
nonpositive-exponent power monomials `∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i` is log-convex. -/
public theorem logConvexOn_posynomial_sum {ι κ : Type*} (I : Finset κ) (J : Finset ι)
    {c : κ → ℝ} (hc : ∀ k ∈ I, 0 ≤ c k) {p : κ → ι → ℝ} (hp : ∀ k ∈ I, ∀ i ∈ J, p k i ≤ 0) :
    LogConvexOn (Set.pi (↑J) fun _ : ι ↦ Set.Ioi (0 : ℝ))
      (fun x : ι → ℝ ↦ ∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i) :=
  LogConvexOn.sum I (convex_pi fun _ _ ↦ convex_Ioi 0) fun k hk ↦
    (logConvexOn_finset_prod_rpow_Ioi J fun i hi ↦ hp k hk i hi).const_mul (hc k hk)

/-- For `1 < b`, `c k ≥ 0`, `0 < ∑ k ∈ I, c k`, and `p k i ≤ 0`, the base-`b` logarithm
`x ↦ log_b (∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i)` is convex on the positive orthant. -/
public theorem convexOn_logb_posynomial_sum {ι κ : Type*} (I : Finset κ) (J : Finset ι)
    {b : ℝ} (hb : 1 < b) {c : κ → ℝ} (hc : ∀ k ∈ I, 0 ≤ c k) (hsum : 0 < ∑ k ∈ I, c k)
    {p : κ → ι → ℝ} (hp : ∀ k ∈ I, ∀ i ∈ J, p k i ≤ 0) :
    ConvexOn ℝ (Set.pi (↑J) fun _ : ι ↦ Set.Ioi (0 : ℝ))
      (fun x : ι → ℝ ↦ Real.logb b (∑ k ∈ I, c k * ∏ i ∈ J, x i ^ p k i)) :=
  convexOn_logb_finset_sum I hb (convex_pi fun _ _ ↦ convex_Ioi 0)
    (fun k hk ↦ (logConvexOn_finset_prod_rpow_Ioi J fun i hi ↦ hp k hk i hi).const_mul (hc k hk))
    (fun _ hx ↦ posynomial_sum_pos I J hc hsum p hx)

end Posynomial

section TangentAndFractional

/-- First-order tangent minorant inequality for a convex function on `ℝ` differentiable at `x₀`. -/
public theorem convexOn_tangent_le_of_hasDerivAt {s : Set ℝ} {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf : ConvexOn ℝ s f) (hx₀ : x₀ ∈ s) (hd : HasDerivAt f f' x₀) :
    ∀ x ∈ s, f x₀ + f' * (x - x₀) ≤ f x := by
  intro x hx
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hslope := hf.slope_le_of_hasDerivAt hx hx₀ hlt hd
    rw [slope_def_field] at hslope
    have hpos : 0 < x₀ - x := sub_pos.mpr hlt
    have hmul : ((f x₀ - f x) / (x₀ - x)) * (x₀ - x) ≤ f' * (x₀ - x) :=
      mul_le_mul_of_nonneg_right hslope hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith
  · simp
  · have hslope := hf.le_slope_of_hasDerivAt hx₀ hx hgt hd
    rw [slope_def_field] at hslope
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have hmul : f' * (x - x₀) ≤ ((f x - f x₀) / (x - x₀)) * (x - x₀) :=
      mul_le_mul_of_nonneg_right hslope hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

/-- First-order tangent majorant inequality for a concave function on `ℝ` differentiable at `x₀`. -/
public theorem concaveOn_le_tangent_of_hasDerivAt {s : Set ℝ} {f : ℝ → ℝ} {f' x₀ : ℝ}
    (hf : ConcaveOn ℝ s f) (hx₀ : x₀ ∈ s) (hd : HasDerivAt f f' x₀) :
    ∀ x ∈ s, f x ≤ f x₀ + f' * (x - x₀) := by
  have h := convexOn_tangent_le_of_hasDerivAt hf.neg hx₀ hd.neg
  intro x hx
  have hx' := h x hx
  simp only [Pi.neg_apply] at hx'
  linarith

/-- First-order tangent minorant inequality on any real normed space `E` for a convex function
Fréchet-differentiable at `x₀ ∈ s`. -/
public theorem convexOn_tangent_le_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {df : E →L[ℝ] ℝ} {x₀ : E}
    (hf : ConvexOn ℝ s f) (hx₀ : x₀ ∈ s) (hd : HasFDerivAt f df x₀) :
    ∀ x ∈ s, f x₀ + df (x - x₀) ≤ f x := by
  intro x hx
  let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦
    hf.1 hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hconv_γ : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ γ) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hsub : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
      linear_combination -hab
    have hγ_comb : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      simp only [γ, smul_eq_mul, hsub]
      module
    rw [Function.comp_apply, hγ_comb]
    exact hf.2 (hγ_mem t₁ ht₁) (hγ_mem t₂ ht₂) ha hb hab
  have hγ_eq : γ = fun t ↦ x₀ + t • (x - x₀) := by
    ext t
    simp only [γ]
    module
  have hd_γ : HasDerivAt γ (x - x₀) 0 := by
    rw [hγ_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x₀)).const_add x₀
  have hd' : HasFDerivAt f df (γ 0) := by
    simpa [γ] using hd
  have hd_comp : HasDerivAt (f ∘ γ) (df (x - x₀)) 0 := hd'.comp_hasDerivAt 0 hd_γ
  have htan := convexOn_tangent_le_of_hasDerivAt hconv_γ
    (left_mem_Icc.mpr zero_le_one) hd_comp 1 (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ]
  simpa [hγ0, hγ1] using htan

/-- First-order tangent majorant inequality on any real normed space `E` for a concave function
Fréchet-differentiable at `x₀ ∈ s`. -/
public theorem concaveOn_le_tangent_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {df : E →L[ℝ] ℝ} {x₀ : E}
    (hf : ConcaveOn ℝ s f) (hx₀ : x₀ ∈ s) (hd : HasFDerivAt f df x₀) :
    ∀ x ∈ s, f x ≤ f x₀ + df (x - x₀) := by
  have h := convexOn_tangent_le_of_hasFDerivAt hf.neg hx₀ hd.neg
  intro x hx
  have hx' := h x hx
  simp only [Pi.neg_apply, neg_apply] at hx'
  linarith

/-- Explicit first-order tangent lower bound on `(0, ∞)^ι` for `Real.logb b` composed with a
multivariate posynomial `∑ k ∈ I, c k * ∏ i : ι, x i ^ p k i` having `c k ≥ 0`,
`0 < ∑ k ∈ I, c k`, and `p k i ≤ 0`. -/
public theorem logb_posynomial_sum_tangent_le {ι κ : Type*} [Fintype ι]
    (I : Finset κ) {b : ℝ} (hb : 1 < b)
    {c : κ → ℝ} (hc : ∀ k ∈ I, 0 ≤ c k) (hsum : 0 < ∑ k ∈ I, c k)
    {p : κ → ι → ℝ} (hp : ∀ k ∈ I, ∀ i : ι, p k i ≤ 0)
    {x₀ x : ι → ℝ}
    (hx₀ : x₀ ∈ Set.pi Set.univ fun _ : ι ↦ Set.Ioi (0 : ℝ))
    (hx : x ∈ Set.pi Set.univ fun _ : ι ↦ Set.Ioi (0 : ℝ)) :
    let A := ∑ k ∈ I, c k * ∏ i : ι, x₀ i ^ p k i
    let d : ι → ℝ := fun i ↦ ∑ k ∈ I, c k * (p k i / x₀ i) * ∏ j : ι, x₀ j ^ p k j
    Real.logb b A + ∑ i : ι, (d i / (Real.log b * A)) * (x i - x₀ i) ≤
      Real.logb b (∑ k ∈ I, c k * ∏ i : ι, x i ^ p k i) := by
  intro A d
  classical
  have hx₀_pos : ∀ i : ι, 0 < x₀ i := fun i ↦ hx₀ i (Set.mem_univ i)
  let S : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioi (0 : ℝ)
  have hconv :
      ConvexOn ℝ S (fun z : ι → ℝ ↦ Real.logb b (∑ k ∈ I, c k * ∏ i : ι, z i ^ p k i)) := by
    simpa [S] using convexOn_logb_posynomial_sum I Finset.univ hb hc hsum fun k hk i _ ↦ hp k hk i
  have hA_pos : 0 < A := by
    simpa using posynomial_sum_pos I Finset.univ hc hsum p (by simpa using hx₀)
  let γ : ℝ → ι → ℝ := fun t ↦ (1 - t) • x₀ + t • x
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hconv.1 hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let f : (ι → ℝ) → ℝ := fun z ↦ Real.logb b (∑ k ∈ I, c k * ∏ i : ι, z i ^ p k i)
  have hconv_γ : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ γ) := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hsub : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
      linear_combination -hab
    have hγ_comb : γ (a • t₁ + b • t₂) = a • γ t₁ + b • γ t₂ := by
      simp only [γ, smul_eq_mul, hsub]
      module
    rw [Function.comp_apply, hγ_comb]
    exact hconv.2 (hγ_mem t₁ ht₁) (hγ_mem t₂ ht₂) ha hb hab
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ]
  have hprod_deriv : ∀ (q : ι → ℝ) (J : Finset ι),
      HasDerivAt (fun t : ℝ ↦ ∏ i ∈ J, γ t i ^ q i)
        (∑ i ∈ J, (q i / x₀ i) * (x i - x₀ i) * ∏ j ∈ J, x₀ j ^ q j) 0 := by
    intro q J
    induction J using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | @insert a s ha ih =>
      have ha_pos : 0 < x₀ a := hx₀_pos a
      have hcoord : HasDerivAt (fun t : ℝ ↦ γ t a) (x a - x₀ a) 0 := by
        have hlin : (fun t : ℝ ↦ γ t a) = fun t ↦ x₀ a + t * (x a - x₀ a) := by
          ext t
          simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x a - x₀ a)).const_add (x₀ a)
      have hpow0 : γ 0 a = x₀ a := by simp [hγ0]
      have hr : HasDerivAt (fun u : ℝ ↦ u ^ q a) (q a * x₀ a ^ (q a - 1)) (γ 0 a) := by
        rw [hpow0]
        exact Real.hasDerivAt_rpow_const (Or.inl ha_pos.ne')
      have hf_a := hr.comp 0 hcoord
      have hmul : HasDerivAt (fun t : ℝ ↦ ∏ i ∈ insert a s, γ t i ^ q i)
          ((q a * x₀ a ^ (q a - 1) * (x a - x₀ a)) * (∏ i ∈ s, γ 0 i ^ q i) +
            γ 0 a ^ q a * (∑ i ∈ s, (q i / x₀ i) * (x i - x₀ i) * ∏ j ∈ s, x₀ j ^ q j)) 0 :=
        (hf_a.mul ih).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp [Finset.prod_insert ha])
      rw [hγ0] at hmul
      refine hmul.congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.mul_sum]
      have hrsub : x₀ a ^ (q a - 1) = x₀ a ^ q a / x₀ a := by
        rw [Real.rpow_sub ha_pos, Real.rpow_one]
      congr 1
      · rw [hrsub]
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  have hsum_deriv :
      HasDerivAt (fun t : ℝ ↦ ∑ k ∈ I, c k * ∏ i : ι, γ t i ^ p k i)
        (∑ i : ι, d i * (x i - x₀ i)) 0 := by
    have hterm : ∀ k ∈ I,
        HasDerivAt (fun t : ℝ ↦ c k * ∏ i : ι, γ t i ^ p k i)
          (c k * ∑ i : ι, (p k i / x₀ i) * (x i - x₀ i) * ∏ j : ι, x₀ j ^ p k j) 0 :=
      fun k _ ↦ (hprod_deriv (p k) Finset.univ).const_mul (c k)
    have hs := HasDerivAt.fun_sum hterm
    refine hs.congr_deriv ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hval0 : (∑ k ∈ I, c k * ∏ i : ι, γ 0 i ^ p k i) = A := by
    simp [hγ0, A]
  have hd_log :
      HasDerivAt (f ∘ γ) (∑ i : ι, (d i / (Real.log b * A)) * (x i - x₀ i)) 0 := by
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.logb b t) (Real.log b * A)⁻¹
        (∑ k ∈ I, c k * ∏ i : ι, γ 0 i ^ p k i) := by
      rw [hval0]
      have hln := Real.hasDerivAt_log hA_pos.ne'
      have hdiv := hln.div_const (Real.log b)
      refine hdiv.congr_deriv ?_
      ring
    have hcomp : HasDerivAt (f ∘ γ)
        ((Real.log b * A)⁻¹ * ∑ i : ι, d i * (x i - x₀ i)) 0 :=
      hlog1.comp 0 hsum_deriv
    refine hcomp.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_inv_mul]
    ring
  have htan := convexOn_tangent_le_of_hasDerivAt hconv_γ
    (left_mem_Icc.mpr zero_le_one) hd_log 1 (right_mem_Icc.mpr zero_le_one)
  simpa [f, hγ0, hγ1, A] using htan

/-- On `[0, ∞)`, `x ↦ log_b (c + α / (a + β * x))` is convex whenever `1 < b`, `0 < c`,
`0 ≤ α`, `0 < a`, and `0 ≤ β`. -/
public theorem convexOn_logb_add_div {b c α a β : ℝ} (hb : 1 < b) (hc : 0 < c) (hα : 0 ≤ α)
    (ha : 0 < a) (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb b (c + α / (a + β * x))) := by
  have hpos_den : ∀ x ∈ Set.Ici (0 : ℝ), 0 < a + β * x := fun x hx ↦
    add_pos_of_pos_of_nonneg ha (mul_nonneg hβ hx)
  have hpos_num : ∀ x ∈ Set.Ici (0 : ℝ), 0 < (c * a + α) + c * β * x := fun x hx ↦
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hc ha) hα)
      (mul_nonneg (mul_nonneg hc.le hβ) hx)
  let g : ℝ → ℝ := fun x ↦
    (Real.log b)⁻¹ * (-(α * β) / (((c * a + α) + c * β * x) * (a + β * x)))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.logb b (c + α / (a + β * t))) (g x) x := by
    intro x hx
    have hd_den : HasDerivAt (fun t : ℝ ↦ a + β * t) β x := by
      simpa using ((hasDerivAt_id x).const_mul β).const_add a
    have hd_quot : HasDerivAt (fun t : ℝ ↦ c + α / (a + β * t))
        (-(α * β) / (a + β * x) ^ 2) x := by
      have hinv := hd_den.inv (hpos_den x hx).ne'
      have hmul := hinv.const_mul α
      have hadd := hmul.const_add c
      refine hadd.congr_deriv ?_
      ring
    have harg_pos : 0 < c + α / (a + β * x) :=
      add_pos_of_pos_of_nonneg hc (div_nonneg hα (hpos_den x hx).le)
    have hd_log := (Real.hasDerivAt_log harg_pos.ne').comp x hd_quot
    have hd_logb := hd_log.div_const (Real.log b)
    refine hd_logb.congr_deriv ?_
    have hden_ne : a + β * x ≠ 0 := (hpos_den x hx).ne'
    have hnum_ne : (c * a + α) + c * β * x ≠ 0 := (hpos_num x hx).ne'
    have harg_eq : c + α / (a + β * x) = ((c * a + α) + c * β * x) / (a + β * x) := by
      field_simp
      ring
    rw [harg_eq]
    simp only [g]
    field_simp
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    simp only [g]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos hb).le)
    rw [neg_div, neg_div, neg_le_neg_iff]
    have hDx : 0 < ((c * a + α) + c * β * x) * (a + β * x) :=
      mul_pos (hpos_num x hx) (hpos_den x hx)
    have hDle :
        ((c * a + α) + c * β * x) * (a + β * x) ≤
          ((c * a + α) + c * β * y) * (a + β * y) := by
      refine mul_le_mul ?_ ?_ (hpos_den x hx).le (hpos_num y hy).le
      · gcongr
      · gcongr
    exact div_le_div_of_nonneg_left (mul_nonneg hα hβ) hDx hDle
  rw [← strongConvexOn_zero]
  refine (strongConvexOn_iff_monotoneOn_deriv_sub (convex_Ici 0) hderiv).mpr ?_
  simpa using hmono

/-- On `(0, ∞)`, `x ↦ log_b (c + α / (a + β / x))` is concave whenever `1 < b`, `0 < c`,
`0 ≤ α`, `0 < a`, and `0 ≤ β`. -/
public theorem concaveOn_logb_add_div_inv {b c α a β : ℝ} (hb : 1 < b) (hc : 0 < c) (hα : 0 ≤ α)
    (ha : 0 < a) (hβ : 0 ≤ β) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.logb b (c + α / (a + β / x))) := by
  have hpos_den : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < a * x + β := fun x hx ↦
    add_pos_of_pos_of_nonneg (mul_pos ha hx) hβ
  have hpos_num : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < (c * a + α) * x + c * β := fun x hx ↦
    add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_pos_of_nonneg (mul_pos hc ha) hα) hx)
      (mul_nonneg hc.le hβ)
  let g : ℝ → ℝ := fun x ↦
    (Real.log b)⁻¹ * ((α * β) / (((c * a + α) * x + c * β) * (a * x + β)))
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.logb b (c + α / (a + β / t))) (-g x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have hden_pos : 0 < a + β / x := add_pos_of_pos_of_nonneg ha (div_nonneg hβ hx.le)
    have hd_inv : HasDerivAt (fun t : ℝ ↦ a + β / t) (-β / x ^ 2) x := by
      have h := ((hasDerivAt_inv hx_ne).const_mul β).const_add a
      refine h.congr_deriv ?_
      ring
    have hd_quot : HasDerivAt (fun t : ℝ ↦ c + α / (a + β / t))
        ((α * β) / ((a + β / x) ^ 2 * x ^ 2)) x := by
      have h := (hd_inv.inv hden_pos.ne').const_mul α |>.const_add c
      refine h.congr_deriv ?_
      field_simp
    have harg_pos : 0 < c + α / (a + β / x) :=
      add_pos_of_pos_of_nonneg hc (div_nonneg hα hden_pos.le)
    have hd_log := ((Real.hasDerivAt_log harg_pos.ne').comp x hd_quot).div_const (Real.log b)
    have hd_neg := hd_log.neg
    refine hd_neg.congr_deriv ?_
    have hden1 : a * x + β ≠ 0 := (hpos_den x hx).ne'
    have hnum1 : (c * a + α) * x + c * β ≠ 0 := (hpos_num x hx).ne'
    have hden2 : a + β / x ≠ 0 := hden_pos.ne'
    have harg_eq : c + α / (a + β / x) = ((c * a + α) * x + c * β) / (a * x + β) := by
      field_simp
      ring
    rw [harg_eq]
    simp only [g]
    field_simp
  have hmono : MonotoneOn (fun x ↦ -g x) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    simp only [g, neg_mul_eq_mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos hb).le)
    rw [neg_le_neg_iff]
    have hEx : 0 < ((c * a + α) * x + c * β) * (a * x + β) :=
      mul_pos (hpos_num x hx) (hpos_den x hx)
    have hEle :
        ((c * a + α) * x + c * β) * (a * x + β) ≤
          ((c * a + α) * y + c * β) * (a * y + β) := by
      refine mul_le_mul ?_ ?_ (hpos_den x hx).le (hpos_num y hy).le
      · gcongr
      · gcongr
    exact div_le_div_of_nonneg_left (mul_nonneg hα hβ) hEx hEle
  have hconv_neg :
      ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -Real.logb b (c + α / (a + β / x))) := by
    rw [← strongConvexOn_zero]
    refine (strongConvexOn_iff_monotoneOn_deriv_sub (convex_Ioi 0) hderiv).mpr ?_
    simpa using hmono
  exact neg_convexOn_iff.mp hconv_neg

/-- First-order tangent lower bound for `x ↦ log_b (c + α / (a + β * x))` on `[0, ∞)`. -/
public theorem logb_add_div_tangent_le {b c α a β x₀ x : ℝ} (hb : 1 < b) (hc : 0 < c)
    (hα : 0 ≤ α) (ha : 0 < a) (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) :
    let A := c + α / (a + β * x₀)
    let B := -(α * β) / (a + β * x₀) ^ 2
    Real.logb b A + (B / (Real.log b * A)) * (x - x₀) ≤
      Real.logb b (c + α / (a + β * x)) := by
  intro A B
  have hconv := convexOn_logb_add_div hb hc hα ha hβ
  have hden0 : 0 < a + β * x₀ := add_pos_of_pos_of_nonneg ha (mul_nonneg hβ hx₀)
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg hc (div_nonneg hα hden0.le)
  have hd_den : HasDerivAt (fun t : ℝ ↦ a + β * t) β x₀ := by
    simpa using ((hasDerivAt_id x₀).const_mul β).const_add a
  have hd_quot : HasDerivAt (fun t : ℝ ↦ c + α / (a + β * t)) B x₀ := by
    have h := (hd_den.inv hden0.ne').const_mul α |>.const_add c
    refine h.congr_deriv ?_
    simp only [B]
    ring
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.logb b (c + α / (a + β * t)))
      (B / (Real.log b * A)) x₀ := by
    have h := ((Real.hasDerivAt_log hA_pos.ne').comp x₀ hd_quot).div_const (Real.log b)
    refine h.congr_deriv ?_
    simp only [div_eq_inv_mul, mul_inv]
    ring
  exact convexOn_tangent_le_of_hasDerivAt hconv hx₀ hd_log x hx

/-- First-order tangent upper bound for `x ↦ log_b (c + α / (a + β / x))` on `(0, ∞)`. -/
public theorem logb_add_div_inv_le_tangent {b c α a β x₀ x : ℝ} (hb : 1 < b) (hc : 0 < c)
    (hα : 0 ≤ α) (ha : 0 < a) (hβ : 0 ≤ β) (hx₀ : 0 < x₀) (hx : 0 < x) :
    let A := c + α / (a + β / x₀)
    let B := (α * β) / ((a + β / x₀) ^ 2 * x₀ ^ 2)
    Real.logb b (c + α / (a + β / x)) ≤
      Real.logb b A + (B / (Real.log b * A)) * (x - x₀) := by
  intro A B
  have hconc := concaveOn_logb_add_div_inv hb hc hα ha hβ
  have hden0 : 0 < a + β / x₀ := add_pos_of_pos_of_nonneg ha (div_nonneg hβ hx₀.le)
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg hc (div_nonneg hα hden0.le)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ a + β / t) (-β / x₀ ^ 2) x₀ := by
    have h := ((hasDerivAt_inv hx₀.ne').const_mul β).const_add a
    refine h.congr_deriv ?_
    ring
  have hd_quot : HasDerivAt (fun t : ℝ ↦ c + α / (a + β / t)) B x₀ := by
    have h := (hd_inv.inv hden0.ne').const_mul α |>.const_add c
    refine h.congr_deriv ?_
    simp only [B]
    field_simp
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.logb b (c + α / (a + β / t)))
      (B / (Real.log b * A)) x₀ := by
    have h := ((Real.hasDerivAt_log hA_pos.ne').comp x₀ hd_quot).div_const (Real.log b)
    refine h.congr_deriv ?_
    simp only [div_eq_inv_mul, mul_inv]
    ring
  exact concaveOn_le_tangent_of_hasDerivAt hconc hx₀ hd_log x hx

/-- On `[0, ∞)`, `x ↦ log_b (a + c * x)` is concave whenever `1 < b`, `0 < a`, and `0 ≤ c`. -/
public theorem concaveOn_logb_add_mul {b a c : ℝ} (hb : 1 < b) (ha : 0 < a) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb b (a + c * x)) := by
  have hpos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < a + c * x := fun x hx ↦
    add_pos_of_pos_of_nonneg ha (mul_nonneg hc hx)
  let g : ℝ → ℝ := fun x ↦ (Real.log b)⁻¹ * (c / (a + c * x))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.logb b (a + c * t)) (-g x) x := by
    intro x hx
    have hd_lin : HasDerivAt (fun t : ℝ ↦ a + c * t) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_add a
    have hd_log := (((Real.hasDerivAt_log (hpos x hx).ne').comp x hd_lin).div_const
      (Real.log b)).neg
    refine hd_log.congr_deriv ?_
    simp only [g]
    ring
  have hmono : MonotoneOn (fun x ↦ -g x) (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    simp only [g, neg_mul_eq_mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos hb).le)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hc (hpos x hx) (by gcongr)
  have hconv_neg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ -Real.logb b (a + c * x)) := by
    rw [← strongConvexOn_zero]
    refine (strongConvexOn_iff_monotoneOn_deriv_sub (convex_Ici 0) hderiv).mpr ?_
    simpa using hmono
  exact neg_convexOn_iff.mp hconv_neg

/-- First-order tangent upper bound for `x ↦ log_b (a + c * x)` on `[0, ∞)`. -/
public theorem logb_add_mul_le_tangent {b a c x₀ x : ℝ} (hb : 1 < b) (ha : 0 < a) (hc : 0 ≤ c)
    (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) :
    let A := a + c * x₀
    Real.logb b (a + c * x) ≤ Real.logb b A + (c / (Real.log b * A)) * (x - x₀) := by
  intro A
  have hconc := concaveOn_logb_add_mul hb ha hc
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg ha (mul_nonneg hc hx₀)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ a + c * t) c x₀ := by
    simpa using ((hasDerivAt_id x₀).const_mul c).const_add a
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.logb b (a + c * t)) (c / (Real.log b * A)) x₀ := by
    have h := ((Real.hasDerivAt_log hA_pos.ne').comp x₀ hd_lin).div_const (Real.log b)
    refine h.congr_deriv ?_
    simp only [div_eq_inv_mul, mul_inv]
    ring
  exact concaveOn_le_tangent_of_hasDerivAt hconc hx₀ hd_log x hx

end TangentAndFractional

section SCA

/-- Monotone ascent of the true objective along a successive minorization-maximization (SCA)
sequence: if each surrogate `G k` minorizes `F` on `S`, agrees with `F` at `x k`, and satisfies
`G k (x k) ≤ G k (x (k + 1))` with `x (k + 1) ∈ S`, then `k ↦ F (x k)` is monotone. -/
public theorem monotone_of_sca_surrogate {X : Type*} {S : Set X} {F : X → ℝ}
    {G : ℕ → X → ℝ} {x : ℕ → X}
    (hx0 : x 0 ∈ S)
    (hstep : ∀ k, x (k + 1) ∈ S ∧ G k (x k) = F (x k) ∧
      (∀ y ∈ S, G k y ≤ F y) ∧ G k (x k) ≤ G k (x (k + 1))) :
    Monotone (fun k ↦ F (x k)) := by
  have hx_mem : ∀ k, x k ∈ S := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ => exact (hstep k).1
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨hxk1, htight, hminor, himprove⟩ := hstep k
  calc
    F (x k) = G k (x k) := htight.symm
    _ ≤ G k (x (k + 1)) := himprove
    _ ≤ F (x (k + 1)) := hminor (x (k + 1)) hxk1

/-- Convergence of the objective sequence along a bounded successive minorization-maximization
(SCA) sequence. -/
public theorem tendsto_of_bounded_sca_surrogate {X : Type*} {S : Set X} {F : X → ℝ}
    {G : ℕ → X → ℝ} {x : ℕ → X}
    (hx0 : x 0 ∈ S)
    (hstep : ∀ k, x (k + 1) ∈ S ∧ G k (x k) = F (x k) ∧
      (∀ y ∈ S, G k y ≤ F y) ∧ G k (x k) ≤ G k (x (k + 1)))
    (hbdd : BddAbove (F '' S)) :
    ∃ L : ℝ, Tendsto (fun k ↦ F (x k)) atTop (𝓝 L) := by
  have hmono : Monotone (fun k ↦ F (x k)) := monotone_of_sca_surrogate hx0 hstep
  have hx_mem : ∀ k, x k ∈ S := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ => exact (hstep k).1
  have hbdd_seq : BddAbove (Set.range (fun k ↦ F (x k))) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM (mem_image_of_mem F (hx_mem k))
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd_seq⟩

end SCA

section Sharpness

/-- Sharpness of the nonpositive-exponent hypothesis in `logConvexOn_rpow_Ioi`: on `(0, ∞)`,
`x ↦ x ^ p` fails to be log-convex whenever `0 < p`. -/
public theorem not_logConvexOn_rpow_Ioi_of_pos {p : ℝ} (hp : 0 < p) :
    ¬ LogConvexOn (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  intro hlog
  have h := hlog.apply_le (x := (1 : ℝ)) (y := (4 : ℝ)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmid : ((1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ)) = 5 / 2 := by
    simp [smul_eq_mul]
    norm_num
  rw [hmid, Real.one_rpow, Real.one_rpow, one_mul] at h
  have hrhs : ((4 : ℝ) ^ p) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ p := by
    rw [← Real.rpow_mul (by norm_num), mul_comm p (1 / 2), Real.rpow_mul (by norm_num)]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
  rw [hrhs] at h
  have hlt : (2 : ℝ) ^ p < (5 / 2 : ℝ) ^ p := Real.rpow_lt_rpow (by norm_num) (by norm_num) hp
  linarith

/-- Sharpness of nonnegative coefficients in `convexOn_logb_posynomial_sum`: with a negative
coefficient, `x ↦ Real.logb 2 (4 - 3 * x⁻¹)` fails to be convex on `(0, ∞)`. -/
public theorem not_convexOn_logb_neg_coeff :
    ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ Real.logb 2 (4 - 3 * x⁻¹)) := by
  intro hconv
  have hineq := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (9 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (9 : ℝ) = 5 := by
    simp [smul_eq_mul]
    norm_num
  rw [hmid] at hineq
  norm_num at hineq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hlog2_pos] at hineq
  have hlog_eq : (1 / 2 : ℝ) * Real.log (11 / 3) = Real.log ((11 / 3 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [Real.log_rpow (by norm_num)]
  rw [hlog_eq, Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)] at hineq
  have hsq : ((17 / 5 : ℝ)) ^ 2 ≤ ((11 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 11 / 3) (1 / 2 : ℝ)])
      hineq
  rw [← Real.rpow_natCast ((11 / 3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

-- Non-vacuity sanity check for `convexOn_logb_posynomial_sum`
example :
    ConvexOn ℝ (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ))
      (fun x : Fin 2 → ℝ ↦
        Real.logb 2 (∑ k : Fin 2,
          (![1, 2] k : ℝ) *
            ∏ i : Fin 2, x i ^ (![fun _ ↦ (0 : ℝ), fun _ ↦ (-1 / 2 : ℝ)] k i))) := by
  simpa using convexOn_logb_posynomial_sum (I := (Finset.univ : Finset (Fin 2)))
    (J := (Finset.univ : Finset (Fin 2))) (b := 2) (by norm_num)
    (c := fun k ↦ ![1, 2] k)
    (fun k _ ↦ by fin_cases k <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (p := fun k i ↦ ![fun _ : Fin 2 ↦ (0 : ℝ), fun _ : Fin 2 ↦ (-1 / 2 : ℝ)] k i)
    (fun k _ i _ ↦ by fin_cases k <;> norm_num)

end Sharpness

end PaperLib.Convex
