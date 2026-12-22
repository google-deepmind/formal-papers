/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LpStrongConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bregman Iterative Refinement and $\ell_p$ Divergence Sandwiches

This module formalizes the general Bregman iterative refinement framework of
Adil–Kyng–Peng–Sachdeva (2019/2024) together with the coordinatewise and summed $\ell_p$ Bregman
divergence sandwich and residual bounds of Adil–Peng–Sachdeva (2019, Lemma B.1) for $p \ge 2$:

1. **General Bregman iterative refinement**: defines `Optimization.bregmanLinearGap` and proves
   the single-step contraction `Optimization.iterRefinementStep_le`, the inductive trajectory
   bound `Optimization.iterRefinement_seq_le`, and the logarithmic iteration-count guarantee
   `Optimization.iterRefinement_iter_count_le`.
2. **$\ell_p$ Bregman divergence sandwich**: defines `Optimization.lpPowerSum` (bridged to
   `Convex.lpNorm` via `Optimization.lpPowerSum_eq_lpNorm_rpow`), `Optimization.lpPowerGrad`, and
   `Optimization.lpWeightedQuad`, and proves the scalar two-sided sandwich
   `Optimization.lpBregmanSandwich_scalar` and its finite-sum counterpart
   `Optimization.lpBregmanSandwich`.
3. **Residual function and model sandwich**: defines `Optimization.lpResidual`, proves the
   lower and upper decrement bounds `Optimization.lpResidual_le_sub` and
   `Optimization.sub_le_mul_lpResidual`, verifies the iterative-refinement model sandwich
   `Optimization.lpBregman_model_sandwich` with $\eta = 1 / (16 p)$, and instantiates the step
   contraction on `EuclideanSpace ℝ ι` (`Optimization.lpPowerSum_iterRefinementStep_le`).
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` quadratic iterative refinement and
   $\ell_p$ scalar/residual witnesses.

## Main declarations

* `Optimization.bregmanLinearGap`, `Optimization.bregmanLinearGap_def`,
  `Optimization.bregmanLinearGap_self`, `Optimization.bregmanLinearGap_add_right`.
* `Optimization.iterRefinementStep_le`, `Optimization.iterRefinementStep_gap_le`,
  `Optimization.iterRefinement_seq_le`, `Optimization.iterRefinement_iter_count_le`,
  `Optimization.iterRefinement_seq_eps_le`.
* `Optimization.lpPowerSum`, `Optimization.lpPowerSum_def`, `Optimization.lpPowerSum_nonneg`,
  `Optimization.lpPowerSum_zero`, `Optimization.lpPowerSum_neg`, `Optimization.lpPowerSum_smul`,
  `Optimization.lpPowerSum_eq_lpNorm_rpow`.
* `Optimization.lpPowerGrad`, `Optimization.lpPowerGrad_def`, `Optimization.lpPowerGrad_apply`,
  `Optimization.lpPowerGrad_zero`, `Optimization.lpPowerGrad_neg`.
* `Optimization.lpWeightedQuad`, `Optimization.lpWeightedQuad_def`,
  `Optimization.lpWeightedQuad_nonneg`, `Optimization.lpWeightedQuad_zero_right`,
  `Optimization.lpWeightedQuad_neg_right`, `Optimization.lpWeightedQuad_smul_right`.
* `Optimization.lpBregmanSandwich_scalar`, `Optimization.lpBregmanSandwich`.
* `Optimization.lpResidual`, `Optimization.lpResidual_def`, `Optimization.lpResidual_zero_right`,
  `Optimization.lpResidual_le_sub`, `Optimization.sub_le_mul_lpResidual`,
  `Optimization.lpBregman_model_sandwich`, `Optimization.lpPowerSum_iterRefinementStep_le`.
* `Optimization.iterRefinementStep_quadratic_fin2_witness`,
  `Optimization.lpBregmanSandwich_scalar_witnesses`, `Optimization.lpResidual_fin2_witness`.

## References

* Alina Ene, Ta Duy Nguyen, Adrian Vladu, *Improved $\ell_{p}$ Regression via Iteratively
  Reweighted Least Squares*, arXiv:2510.01729 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Real Set
open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### 1. General Bregman iterative refinement -/

section BregmanIterativeRefinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order Bregman linear gap `f y - f x - ⟪grad x, y - x⟫_ℝ` between `y` and `x` with
respect to an objective `f` and gradient map `grad`. -/
def bregmanLinearGap (f : E → ℝ) (grad : E → E) (y x : E) : ℝ :=
  f y - f x - ⟪grad x, y - x⟫_ℝ

/-- Definitional unfolding of `Optimization.bregmanLinearGap`. -/
theorem bregmanLinearGap_def (f : E → ℝ) (grad : E → E) (y x : E) :
    bregmanLinearGap f grad y x = f y - f x - ⟪grad x, y - x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem bregmanLinearGap_self (f : E → ℝ) (grad : E → E) (x : E) :
    bregmanLinearGap f grad x x = 0 := by
  simp [bregmanLinearGap_def]

@[simp, grind =]
theorem bregmanLinearGap_add_right (f : E → ℝ) (grad : E → E) (x δ : E) :
    bregmanLinearGap f grad (x + δ) x = f (x + δ) - f x - ⟪grad x, δ⟫_ℝ := by
  simp [bregmanLinearGap_def]

/-- **One-step Bregman iterative refinement contraction**: if `D` is convex, the Bregman linear
gap `f (x + δ) - f x - ⟪grad x, δ⟫_ℝ` is sandwiched between `η⁻¹ * h x (η • δ)` and `h x δ`
for feasible steps, and `δSharp` is a `κ`-approximate minimizer of `δ ↦ ⟪grad x, δ⟫_ℝ + h x δ`,
then `f (x + δSharp) - f xStar ≤ (1 - η / κ) * (f x - f xStar)`. -/
theorem iterRefinementStep_le {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} {grad : E → E}
    {h : E → E → ℝ} {x xStar δSharp : E} (hx : x ∈ D) (hxStar : xStar ∈ D)
    {η κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 < κ)
    (hsand : ∀ δ, x + δ ∈ D →
      η⁻¹ * h x (η • δ) ≤ f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ∧
      f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ≤ h x δ)
    (hmem : x + δSharp ∈ D)
    (hsolve : ∀ δ, x + δ ∈ D →
      ⟪grad x, δSharp⟫_ℝ + h x δSharp ≤ κ⁻¹ * (⟪grad x, δ⟫_ℝ + h x δ)) :
    f (x + δSharp) - f xStar ≤ (1 - η / κ) * (f x - f xStar) := by
  have hmem_star : x + (xStar - x) ∈ D := by
    simpa [add_sub_cancel] using hxStar
  have hmem_scaled : x + η • (xStar - x) ∈ D :=
    hD.add_smul_sub_mem hx hxStar ⟨hη.le, hη1⟩
  have hlow := (hsand (xStar - x) hmem_star).1
  rw [add_sub_cancel] at hlow
  have hmul : h x (η • (xStar - x)) ≤
      η * (f xStar - f x - ⟪grad x, xStar - x⟫_ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow hη.le
    rwa [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this
  have hmodel_star :
      ⟪grad x, η • (xStar - x)⟫_ℝ + h x (η • (xStar - x)) ≤ η * (f xStar - f x) := by
    rw [inner_smul_right]
    linarith
  have hup := (hsand δSharp hmem).2
  have hstep := hsolve (η • (xStar - x)) hmem_scaled
  have hκ_step :
      ⟪grad x, δSharp⟫_ℝ + h x δSharp ≤ κ⁻¹ * (η * (f xStar - f x)) :=
    hstep.trans (mul_le_mul_of_nonneg_left hmodel_star (inv_nonneg.mpr hκ.le))
  have hdiff : f (x + δSharp) - f x ≤ (η / κ) * (f xStar - f x) := by
    have : κ⁻¹ * (η * (f xStar - f x)) = (η / κ) * (f xStar - f x) := by ring
    linarith
  linarith

/-- **One-step nonnegative optimality-gap contraction** when `xStar` minimizes `f` over `D`. -/
theorem iterRefinementStep_gap_le {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} {grad : E → E}
    {h : E → E → ℝ} {x xStar δSharp : E} (hx : x ∈ D) (hxStar : xStar ∈ D)
    (hmin : IsMinOn f D xStar) {η κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 < κ)
    (hsand : ∀ δ, x + δ ∈ D →
      η⁻¹ * h x (η • δ) ≤ bregmanLinearGap f grad (x + δ) x ∧
      bregmanLinearGap f grad (x + δ) x ≤ h x δ)
    (hmem : x + δSharp ∈ D)
    (hsolve : ∀ δ, x + δ ∈ D →
      ⟪grad x, δSharp⟫_ℝ + h x δSharp ≤ κ⁻¹ * (⟪grad x, δ⟫_ℝ + h x δ)) :
    0 ≤ f (x + δSharp) - f xStar ∧
      f (x + δSharp) - f xStar ≤ (1 - η / κ) * (f x - f xStar) := by
  refine ⟨sub_nonneg.mpr (hmin hmem), ?_⟩
  refine iterRefinementStep_le hD hx hxStar hη hη1 hκ ?_ hmem hsolve
  intro δ hδ
  simpa only [bregmanLinearGap_add_right] using hsand δ hδ

/-- **Inductive iterative refinement rate** over `t : ℕ` steps when `0 < η ≤ 1` and `η ≤ κ`. -/
theorem iterRefinement_seq_le {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} {grad : E → E}
    {h : E → E → ℝ} {xStar : E} (hxStar : xStar ∈ D) {η κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hηκ : η ≤ κ)
    (hsand : ∀ x ∈ D, ∀ δ, x + δ ∈ D →
      η⁻¹ * h x (η • δ) ≤ f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ∧
      f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ≤ h x δ)
    {xSeq : ℕ → E} (hxSeq : ∀ t : ℕ, xSeq t ∈ D)
    (hsolve : ∀ t : ℕ, ∀ δ, xSeq t + δ ∈ D →
      ⟪grad (xSeq t), xSeq (t + 1) - xSeq t⟫_ℝ + h (xSeq t) (xSeq (t + 1) - xSeq t) ≤
        κ⁻¹ * (⟪grad (xSeq t), δ⟫_ℝ + h (xSeq t) δ))
    (t : ℕ) :
    f (xSeq t) - f xStar ≤ (1 - η / κ) ^ t * (f (xSeq 0) - f xStar) := by
  have hκ : 0 < κ := lt_of_lt_of_le hη hηκ
  have hrate_nn : 0 ≤ 1 - η / κ := sub_nonneg.mpr ((div_le_one hκ).mpr hηκ)
  induction t with
  | zero => simp
  | succ k ih =>
      have hstep := iterRefinementStep_le hD (hxSeq k) hxStar hη hη1 hκ
        (hsand (xSeq k) (hxSeq k)) (by simpa [add_sub_cancel] using hxSeq (k + 1)) (hsolve k)
      rw [add_sub_cancel] at hstep
      calc
        f (xSeq (k + 1)) - f xStar
            ≤ (1 - η / κ) * (f (xSeq k) - f xStar) := hstep
        _ ≤ (1 - η / κ) * ((1 - η / κ) ^ k * (f (xSeq 0) - f xStar)) :=
            mul_le_mul_of_nonneg_left ih hrate_nn
        _ = (1 - η / κ) ^ (k + 1) * (f (xSeq 0) - f xStar) := by
            rw [pow_succ', mul_assoc]

/-- **Logarithmic iteration complexity bound**: for `0 < η ≤ κ`, `0 < ε`, and
`T ≥ ⌈(κ / η) * log (max 1 (Δ₀ / ε))⌉`, we have `(1 - η / κ) ^ T * Δ₀ ≤ ε`. -/
theorem iterRefinement_iter_count_le {η κ ε Δ₀ : ℝ} {T : ℕ} (hη : 0 < η) (hηκ : η ≤ κ)
    (hε : 0 < ε) (hT : Nat.ceil ((κ / η) * Real.log (max 1 (Δ₀ / ε))) ≤ T) :
    (1 - η / κ) ^ T * Δ₀ ≤ ε := by
  have hκ : 0 < κ := lt_of_lt_of_le hη hηκ
  have hrate_nn : 0 ≤ 1 - η / κ := sub_nonneg.mpr ((div_le_one hκ).mpr hηκ)
  have hrate_le : 1 - η / κ ≤ 1 := sub_le_self _ (div_nonneg hη.le hκ.le)
  rcases le_or_gt Δ₀ 0 with hΔ₀ | hΔ₀
  · have hpow_nn : 0 ≤ (1 - η / κ) ^ T := pow_nonneg hrate_nn T
    exact (mul_nonpos_of_nonneg_of_nonpos hpow_nn hΔ₀).trans hε.le
  · rcases le_or_gt Δ₀ ε with hΔε | hεΔ
    · have hpow_le : (1 - η / κ) ^ T ≤ 1 := pow_le_one₀ hrate_nn hrate_le
      calc
        (1 - η / κ) ^ T * Δ₀ ≤ 1 * Δ₀ := mul_le_mul_of_nonneg_right hpow_le hΔ₀.le
        _ = Δ₀ := one_mul _
        _ ≤ ε := hΔε
    · have hratio_gt : 1 < Δ₀ / ε := (one_lt_div hε).mpr hεΔ
      have hmax : max 1 (Δ₀ / ε) = Δ₀ / ε := max_eq_right hratio_gt.le
      have hT_real : (κ / η) * Real.log (Δ₀ / ε) ≤ (T : ℝ) := by
        rw [hmax] at hT
        exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
      have hmul_log : Real.log (Δ₀ / ε) ≤ (T : ℝ) * (η / κ) := by
        have h := mul_le_mul_of_nonneg_left hT_real (div_nonneg hη.le hκ.le)
        have hid : (η / κ) * ((κ / η) * Real.log (Δ₀ / ε)) = Real.log (Δ₀ / ε) := by
          field_simp [hη.ne', hκ.ne']
        rw [hid, mul_comm] at h
        exact h
      have hexp_bound : 1 - η / κ ≤ Real.exp (-(η / κ)) := by
        have h := Real.add_one_le_exp (-(η / κ))
        linarith
      have hpow_exp : (1 - η / κ) ^ T ≤ Real.exp (-((T : ℝ) * (η / κ))) := by
        calc
          (1 - η / κ) ^ T ≤ (Real.exp (-(η / κ))) ^ T := pow_le_pow_left₀ hrate_nn hexp_bound T
          _ = Real.exp ((T : ℝ) * (-(η / κ))) := by rw [← Real.exp_natCast_mul]
          _ = Real.exp (-((T : ℝ) * (η / κ))) := by ring_nf
      have hneg_log : -((T : ℝ) * (η / κ)) ≤ Real.log (ε / Δ₀) := by
        rw [Real.log_div hε.ne' hΔ₀.ne', Real.log_div hΔ₀.ne' hε.ne'] at *
        linarith
      have hexp_ratio : Real.exp (-((T : ℝ) * (η / κ))) ≤ ε / Δ₀ := by
        calc
          Real.exp (-((T : ℝ) * (η / κ))) ≤ Real.exp (Real.log (ε / Δ₀)) :=
              Real.exp_le_exp.mpr hneg_log
          _ = ε / Δ₀ := Real.exp_log (div_pos hε hΔ₀)
      calc
        (1 - η / κ) ^ T * Δ₀ ≤ Real.exp (-((T : ℝ) * (η / κ))) * Δ₀ :=
            mul_le_mul_of_nonneg_right hpow_exp hΔ₀.le
        _ ≤ (ε / Δ₀) * Δ₀ := mul_le_mul_of_nonneg_right hexp_ratio hΔ₀.le
        _ = ε := div_mul_cancel₀ ε hΔ₀.ne'

/-- **$\varepsilon$-accuracy guarantee for Bregman iterative refinement**. -/
theorem iterRefinement_seq_eps_le {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} {grad : E → E}
    {h : E → E → ℝ} {xStar : E} (hxStar : xStar ∈ D) {η κ ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hηκ : η ≤ κ) (hε : 0 < ε)
    (hsand : ∀ x ∈ D, ∀ δ, x + δ ∈ D →
      η⁻¹ * h x (η • δ) ≤ f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ∧
      f (x + δ) - f x - ⟪grad x, δ⟫_ℝ ≤ h x δ)
    {xSeq : ℕ → E} (hxSeq : ∀ t : ℕ, xSeq t ∈ D)
    (hsolve : ∀ t : ℕ, ∀ δ, xSeq t + δ ∈ D →
      ⟪grad (xSeq t), xSeq (t + 1) - xSeq t⟫_ℝ + h (xSeq t) (xSeq (t + 1) - xSeq t) ≤
        κ⁻¹ * (⟪grad (xSeq t), δ⟫_ℝ + h (xSeq t) δ))
    {T : ℕ}
    (hT : Nat.ceil ((κ / η) * Real.log (max 1 ((f (xSeq 0) - f xStar) / ε))) ≤ T) :
    f (xSeq T) - f xStar ≤ ε :=
  (iterRefinement_seq_le hD hxStar hη hη1 hηκ hsand hxSeq hsolve T).trans
    (iterRefinement_iter_count_le hη hηκ hε hT)

end BregmanIterativeRefinement

/-! ### 2. $\ell_p$ Bregman divergence sandwich -/

section LpPowerDefinitions

variable {ι : Type*}

/-- Coordinatewise `p`-th power sum `∑ i, |x i| ^ p` on `ι → ℝ`. -/
def lpPowerSum [Fintype ι] (p : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : ι, |x i| ^ p

/-- Definitional formula for `Optimization.lpPowerSum`. -/
theorem lpPowerSum_def [Fintype ι] (p : ℝ) (x : ι → ℝ) :
    lpPowerSum p x = ∑ i : ι, |x i| ^ p := by
  rfl

/-- `Optimization.lpPowerSum` is everywhere nonnegative. -/
theorem lpPowerSum_nonneg [Fintype ι] (p : ℝ) (x : ι → ℝ) : 0 ≤ lpPowerSum p x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp, grind =]
theorem lpPowerSum_zero [Fintype ι] {p : ℝ} (hp : p ≠ 0) :
    lpPowerSum p (0 : ι → ℝ) = 0 := by
  simp [lpPowerSum_def, Real.zero_rpow hp]

@[simp, grind =]
theorem lpPowerSum_neg [Fintype ι] (p : ℝ) (x : ι → ℝ) :
    lpPowerSum p (-x) = lpPowerSum p x := by
  simp [lpPowerSum_def]

/-- Positive/absolute homogeneity of `Optimization.lpPowerSum`. -/
theorem lpPowerSum_smul [Fintype ι] (p c : ℝ) (x : ι → ℝ) :
    lpPowerSum p (c • x) = |c| ^ p * lpPowerSum p x := by
  simp only [lpPowerSum_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))

/-- Bridge between `Optimization.lpPowerSum` and `Convex.lpNorm (ENNReal.ofReal p) x ^ p`. -/
theorem lpPowerSum_eq_lpNorm_rpow {d : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    lpPowerSum p x.ofLp = Convex.lpNorm (ENNReal.ofReal p) x ^ p := by
  rw [lpPowerSum_def, Convex.lpNorm_ofReal_rpow_eq_sum hp x]

/-- Coordinatewise gradient of `x ↦ ∑ i, |x i| ^ p`: `p * |x i| ^ (p - 2) * x i`. -/
def lpPowerGrad (p : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  p * |x i| ^ (p - 2) * x i

/-- Definitional formula for `Optimization.lpPowerGrad`. -/
theorem lpPowerGrad_def (p : ℝ) (x : ι → ℝ) :
    lpPowerGrad p x = fun i ↦ p * |x i| ^ (p - 2) * x i := by
  rfl

@[simp, grind =]
theorem lpPowerGrad_apply (p : ℝ) (x : ι → ℝ) (i : ι) :
    lpPowerGrad p x i = p * |x i| ^ (p - 2) * x i := by
  rfl

@[simp, grind =]
theorem lpPowerGrad_zero (p : ℝ) : lpPowerGrad p (0 : ι → ℝ) = 0 := by
  ext i
  simp

/-- Negation equivariance of `Optimization.lpPowerGrad`. -/
theorem lpPowerGrad_neg (p : ℝ) (x : ι → ℝ) (i : ι) :
    lpPowerGrad p (-x) i = -lpPowerGrad p x i := by
  simp only [lpPowerGrad_apply, Pi.neg_apply, abs_neg]
  ring

/-- Weighted quadratic form `∑ i, |x i| ^ (p - 2) * δ i ^ 2` appearing in the $\ell_p$ Bregman
sandwich. -/
def lpWeightedQuad [Fintype ι] (p : ℝ) (x δ : ι → ℝ) : ℝ :=
  ∑ i : ι, |x i| ^ (p - 2) * δ i ^ 2

/-- Definitional formula for `Optimization.lpWeightedQuad`. -/
theorem lpWeightedQuad_def [Fintype ι] (p : ℝ) (x δ : ι → ℝ) :
    lpWeightedQuad p x δ = ∑ i : ι, |x i| ^ (p - 2) * δ i ^ 2 := by
  rfl

/-- `Optimization.lpWeightedQuad` is everywhere nonnegative. -/
theorem lpWeightedQuad_nonneg [Fintype ι] (p : ℝ) (x δ : ι → ℝ) :
    0 ≤ lpWeightedQuad p x δ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)

@[simp, grind =]
theorem lpWeightedQuad_zero_right [Fintype ι] (p : ℝ) (x : ι → ℝ) :
    lpWeightedQuad p x 0 = 0 := by
  simp [lpWeightedQuad_def]

@[simp, grind =]
theorem lpWeightedQuad_neg_right [Fintype ι] (p : ℝ) (x δ : ι → ℝ) :
    lpWeightedQuad p x (-δ) = lpWeightedQuad p x δ := by
  simp [lpWeightedQuad_def]

@[simp, grind =]
theorem lpWeightedQuad_smul_right [Fintype ι] (p c : ℝ) (x δ : ι → ℝ) :
    lpWeightedQuad p x (c • δ) = c ^ 2 * lpWeightedQuad p x δ := by
  simp only [lpWeightedQuad_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end LpPowerDefinitions

section ScalarSandwichHelpers

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hinv := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 5 / 6) hexp_pos).mp h1
    linarith
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h3]
  have h4 : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hexp_pos.le h2 6
  linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]

private lemma bernoulli_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    1 + r * x ≤ (1 + x) ^ r := by
  let f : ℝ → ℝ := fun s ↦ (1 + s) ^ r - (1 + r * s)
  let f' : ℝ → ℝ := fun s ↦ r * ((1 + s) ^ (r - 1) - 1)
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by dsimp at hs ⊢; linarith [Set.mem_Ici.mp hs])
  have hf_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt f (f' s) (interior (Ici (0 : ℝ))) s := by
    intro s hs
    rw [interior_Ici] at hs
    have h1s : 1 + s ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
    have hd1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := r) (Or.inl h1s)
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 + r * y) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).const_add 1
    refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
    dsimp [f']
    ring
  have hf_nn : ∀ s ∈ interior (Ici (0 : ℝ)), 0 ≤ f' s := by
    intro s hs
    rw [interior_Ici] at hs
    have h1s : 1 ≤ 1 + s := by linarith [Set.mem_Ioi.mp hs]
    have hr1 : 0 ≤ r - 1 := sub_nonneg.mpr hr
    have hpow : 1 ≤ (1 + s) ^ (r - 1) := Real.one_le_rpow h1s hr1
    exact mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hpow)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv hf_nn
  have hf0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, add_zero, Real.one_rpow, mul_zero] at hf0
  linarith

private lemma one_add_inv_pred_rpow_le_four {p : ℝ} (hp : 2 ≤ p) :
    (1 + 1 / (p - 1)) ^ (p - 2) ≤ 4 := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · norm_num
  · have hp1 : 1 < p - 1 := by linarith
    have hbase : 1 ≤ 1 + 1 / (p - 1) := le_add_of_nonneg_right (by positivity)
    have hle1 : (1 + 1 / (p - 1)) ^ (p - 2) ≤ (1 + 1 / (p - 1)) ^ (p - 1) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hexp_step : 1 + 1 / (p - 1) ≤ Real.exp (1 / (p - 1)) := by
      linarith [Real.add_one_le_exp (1 / (p - 1))]
    have hle2 : (1 + 1 / (p - 1)) ^ (p - 1) ≤ (Real.exp (1 / (p - 1))) ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hexp_step (by linarith)
    have hle3 : (Real.exp (1 / (p - 1))) ^ (p - 1) = Real.exp 1 := by
      rw [← Real.exp_mul, one_div_mul_cancel (by linarith)]
    exact hle1.trans (hle2.trans (hle3 ▸ exp_one_lt_three.le.trans (by norm_num)))

private lemma one_sub_inv_rpow_ge_half {p : ℝ} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    1 / 2 ≤ (1 - 1 / p) ^ (p - 2) := by
  have hp_pos : 0 < p := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hp_pos.le)
  have hbase_le : 1 - 1 / p ≤ 1 := sub_le_self _ (by positivity)
  have hpow : 1 - 1 / p ≤ (1 - 1 / p) ^ (p - 2) := by
    calc
      1 - 1 / p = (1 - 1 / p) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 - 1 / p) ^ (p - 2) :=
          Real.rpow_le_rpow_of_exponent_ge' hbase_nn hbase_le (sub_nonneg.mpr hp2) (by linarith)
  have hhalf : 1 / 2 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  exact hhalf.trans hpow

private lemma one_sub_inv_rpow_ge_third {p : ℝ} (hp3 : 3 ≤ p) :
    1 / 3 ≤ (1 - 1 / p) ^ (p - 2) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / p := sub_pos.mpr (div_lt_one hp_pos |>.mpr (by linarith))
  have hinv_eq : (1 - 1 / p)⁻¹ = 1 + 1 / (p - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  have hexp_step : (1 - 1 / p)⁻¹ ≤ Real.exp (1 / (p - 1)) := by
    rw [hinv_eq]
    linarith [Real.add_one_le_exp (1 / (p - 1))]
  have hpow_le : ((1 - 1 / p)⁻¹) ^ (p - 2) ≤ Real.exp ((p - 2) / (p - 1)) := by
    calc
      ((1 - 1 / p)⁻¹) ^ (p - 2) ≤ (Real.exp (1 / (p - 1))) ^ (p - 2) :=
          Real.rpow_le_rpow (inv_nonneg.mpr hbase_pos.le) hexp_step (by linarith)
      _ = Real.exp ((1 / (p - 1)) * (p - 2)) := (Real.exp_mul _ _).symm
      _ = Real.exp ((p - 2) / (p - 1)) := by ring_nf
  have hfrac_le : (p - 2) / (p - 1) ≤ 1 := (div_le_one hp1_pos).mpr (by linarith)
  have hle3 : ((1 - 1 / p) ^ (p - 2))⁻¹ ≤ 3 := by
    rw [← Real.inv_rpow hbase_pos.le]
    exact hpow_le.trans ((Real.exp_le_exp.mpr hfrac_le).trans exp_one_lt_three.le)
  have hrpow_pos : 0 < (1 - 1 / p) ^ (p - 2) := Real.rpow_pos_of_pos hbase_pos _
  rw [one_div, inv_le_comm₀ (by norm_num) hrpow_pos]
  exact hle3

private lemma one_sub_inv_rpow_pred_le_half {p : ℝ} (hp : 2 ≤ p) :
    (1 - 1 / p) ^ (p - 1) ≤ 1 / 2 := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / p := sub_pos.mpr (div_lt_one hp_pos |>.mpr (by linarith))
  have hinv_eq : (1 - 1 / p)⁻¹ = 1 + 1 / (p - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  have hbern : 2 ≤ ((1 - 1 / p)⁻¹) ^ (p - 1) := by
    rw [hinv_eq]
    have h := bernoulli_rpow (one_div_nonneg.mpr hp1_pos.le) (by linarith : 1 ≤ p - 1)
    rwa [mul_one_div_cancel hp1_pos.ne', show (1 + 1 : ℝ) = 2 by norm_num] at h
  rw [Real.inv_rpow hbase_pos.le] at hbern
  have hrpow_pos : 0 < (1 - 1 / p) ^ (p - 1) := Real.rpow_pos_of_pos hbase_pos _
  have hle := (le_inv_comm₀ (by norm_num) hrpow_pos).mp hbern
  rwa [inv_eq_one_div] at hle

private lemma hasDerivAt_sq_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y ^ 2) (2 * c * x) x := by
  refine ((hasDerivAt_pow 2 x).const_mul c).congr_deriv ?_
  ring

private lemma taylor2_le_of_second_deriv_le {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'_deriv : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf'' : ∀ x ∈ Ioo a b, f'' x ≤ M) :
    ∀ t ∈ Icc a b, f t ≤ (M / 2) * t ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ f x - (M / 2) * x ^ 2
  let g' : ℝ → ℝ := fun x ↦ f' x - M * x
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    hf'_cont.sub (continuousOn_const.mul continuousOn_id)
  have hg'_anti : AntitoneOn g' (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ f'' x - M)
      (convex_Icc a b) hg'_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt g' (f'' x - M) x := by
        have hMx : HasDerivAt (fun y : ℝ ↦ M * y) M x := by
          simpa using (hasDerivAt_id x).const_mul M
        exact (hf'_deriv x hx).sub hMx
      exact hd.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonpos.mpr (hf'' x hx)
  intro t ht
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg'0 : g' 0 = 0 := by simp [g', hf'0]
  have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  rcases le_or_gt 0 t with ht0 | ht0
  · have hsub : Icc 0 t ⊆ Icc a b := Icc_subset_Icc ha ht.2
    have hg_anti : AntitoneOn g (Icc 0 t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g')
        (convex_Icc 0 t) (hg_cont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hx_ab : x ∈ Ioo a b := ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 ht.2⟩
        have hsq : HasDerivAt (fun y : ℝ ↦ (M / 2) * y ^ 2) (M * x) x := by
          simpa only [show 2 * (M / 2) * x = M * x by ring] using hasDerivAt_sq_mul (M / 2) x
        exact ((hf_deriv x hx_ab).sub hsq).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_mem : x ∈ Icc a b := hsub (Ioo_subset_Icc_self hx)
        rw [← hg'0]
        exact hg'_anti h0_mem hx_mem hx.1.le
    have hgt : g t ≤ g 0 := hg_anti (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
    rw [hg0] at hgt
    exact sub_nonpos.mp hgt
  · have hsub : Icc t 0 ⊆ Icc a b := Icc_subset_Icc ht.1 hb
    have hg_mono : MonotoneOn g (Icc t 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g')
        (convex_Icc t 0) (hg_cont.mono hsub) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hx_ab : x ∈ Ioo a b := ⟨lt_of_le_of_lt ht.1 hx.1, lt_of_lt_of_le hx.2 hb⟩
        have hsq : HasDerivAt (fun y : ℝ ↦ (M / 2) * y ^ 2) (M * x) x := by
          simpa only [show 2 * (M / 2) * x = M * x by ring] using hasDerivAt_sq_mul (M / 2) x
        exact ((hf_deriv x hx_ab).sub hsq).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_mem : x ∈ Icc a b := hsub (Ioo_subset_Icc_self hx)
        rw [← hg'0]
        exact hg'_anti hx_mem h0_mem hx.2.le
    have hgt : g t ≤ g 0 := hg_mono (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le)
      ht0.le
    rw [hg0] at hgt
    exact sub_nonpos.mp hgt

private lemma taylor2_ge_of_second_deriv_ge {f f' f'' : ℝ → ℝ} {a b m : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf'_deriv : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf'' : ∀ x ∈ Ioo a b, m ≤ f'' x) :
    ∀ t ∈ Icc a b, (m / 2) * t ^ 2 ≤ f t := by
  have hle := taylor2_le_of_second_deriv_le (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    (f'' := fun x ↦ -f'' x) (M := -m) ha hb hf_cont.neg
    (fun x hx ↦ (hf_deriv x hx).neg) hf'_cont.neg (fun x hx ↦ (hf'_deriv x hx).neg)
    (by simp [hf0]) (by simp [hf'0]) (fun x hx ↦ neg_le_neg (hf'' x hx))
  intro t ht
  linarith [hle t ht]

private lemma phi_continuousOn {p a b : ℝ} (ha : -1 < a) :
    ContinuousOn (fun s : ℝ ↦ (1 + s) ^ p - 1 - p * s) (Icc a b) := by
  refine ((ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_).sub
    continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  intro s hs
  exact Or.inl (by dsimp at hs ⊢; linarith [hs.1])

private lemma phi_deriv {p s : ℝ} (hs : -1 < s) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p - 1 - p * y) (p * ((1 + s) ^ (p - 1) - 1)) s := by
  have h1s : 1 + s ≠ 0 := by linarith
  have hd1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := p) (Or.inl h1s)
  have h := (hd1.sub_const 1).sub ((hasDerivAt_id s).const_mul p)
  refine h.congr_deriv ?_
  dsimp
  ring

private lemma phi'_continuousOn {p a b : ℝ} (ha : -1 < a) :
    ContinuousOn (fun s : ℝ ↦ p * ((1 + s) ^ (p - 1) - 1)) (Icc a b) := by
  refine continuousOn_const.mul ((ContinuousOn.rpow_const
    (continuousOn_const.add continuousOn_id) ?_).sub continuousOn_const)
  intro s hs
  exact Or.inl (by dsimp at hs ⊢; linarith [hs.1])

private lemma phi'_deriv {p s : ℝ} (hs : -1 < s) :
    HasDerivAt (fun y : ℝ ↦ p * ((1 + y) ^ (p - 1) - 1))
      (p * (p - 1) * (1 + s) ^ (p - 2)) s := by
  have h1s : 1 + s ≠ 0 := by linarith
  have hd1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := p - 1) (Or.inl h1s)
  have hd := (hd1.sub_const 1).const_mul p
  refine hd.congr_deriv ?_
  dsimp
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

private lemma lpBregmanSandwich_one_var_upper {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    |1 + t| ^ p - 1 - p * t ≤ 2 * p ^ 2 * t ^ 2 + p ^ p * |t| ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h : |1 + t| ^ (2 : ℝ) = (1 + t) ^ 2 := by rw [Real.rpow_two, sq_abs]
    have h2 : |t| ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [h, h2]
    nlinarith [sq_nonneg t]
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hp_sq_nn : 0 ≤ 2 * p ^ 2 * t ^ 2 := by positivity
  have hpp_nn : 0 ≤ p ^ p * |t| ^ p := by positivity
  rcases le_or_gt t (-(1 / p)) with ht_neg | ht_gt
  · rcases le_or_gt (-1) t with ht_ge1 | ht_lt1
    · have ht0 : t ≤ 0 := ht_neg.trans (neg_nonpos.mpr (by positivity))
      have habs : |1 + t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hpow : |1 + t| ^ p ≤ 1 := by
        calc
          |1 + t| ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
          _ = 1 := Real.one_rpow p
      have hpt : -p * t ≤ p ^ 2 * t ^ 2 := by
        have ht_le : 1 / p ≤ -t := by linarith
        have h1 : 1 ≤ p * (-t) := by
          have := mul_le_mul_of_nonneg_left ht_le hp_pos.le
          rwa [mul_one_div_cancel hp_pos.ne'] at this
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ p * (-t))
        nlinarith
      linarith
    · have habs : |1 + t| ≤ |t| := by
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
      have hpow1 : |1 + t| ^ p ≤ |t| ^ p := Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
      have hpow2 : |t| ^ p ≤ p ^ p * |t| ^ p := by
        have h1 : (1 : ℝ) ≤ p ^ p := Real.one_le_rpow (by linarith) hp_pos.le
        simpa using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg t) p)
      have hpt : -p * t ≤ p ^ 2 * t ^ 2 := by
        have hpt1 : 1 ≤ p * (-t) := by nlinarith
        nlinarith
      linarith
  · rcases le_or_gt (1 / (p - 1)) t with ht_large | ht_mid
    · have ht_nn : 0 ≤ t := le_trans (one_div_nonneg.mpr hp1_pos.le) ht_large
      have h1t : 0 ≤ 1 + t := by linarith
      have hle_pt : 1 + t ≤ p * t := by
        have := mul_le_mul_of_nonneg_left ht_large hp1_pos.le
        rw [mul_one_div_cancel hp1_pos.ne'] at this
        linarith
      have hpow : |1 + t| ^ p ≤ p ^ p * |t| ^ p := by
        rw [abs_of_nonneg h1t, abs_of_nonneg ht_nn]
        rw [← Real.mul_rpow hp_pos.le ht_nn]
        exact Real.rpow_le_rpow h1t hle_pt hp_pos.le
      have hpt : -1 - p * t ≤ 0 := by
        have : 0 ≤ p * t := by positivity
        linarith
      linarith
    · have ha : -(1 / p) < t := ht_gt
      have hb : t < 1 / (p - 1) := ht_mid
      have ha1 : -1 < -(1 / p) := by
        have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
        linarith
      have h1t : 0 < 1 + t := by linarith
      have htaylor := taylor2_le_of_second_deriv_le (f := fun s : ℝ ↦ (1 + s) ^ p - 1 - p * s)
        (f' := fun s : ℝ ↦ p * ((1 + s) ^ (p - 1) - 1))
        (f'' := fun s : ℝ ↦ p * (p - 1) * (1 + s) ^ (p - 2))
        (a := -(1 / p)) (b := 1 / (p - 1)) (M := 4 * p ^ 2)
        (neg_nonpos.mpr (one_div_nonneg.mpr hp_pos.le))
        (one_div_nonneg.mpr hp1_pos.le)
        (phi_continuousOn ha1)
        (fun s hs ↦ phi_deriv (p := p) (lt_trans ha1 hs.1))
        (phi'_continuousOn ha1)
        (fun s hs ↦ phi'_deriv (p := p) (lt_trans ha1 hs.1))
        (by simp) (by simp)
        (fun s hs ↦ by
          have hs1 : 0 ≤ 1 + s := by linarith [hs.1]
          have hs_le : 1 + s ≤ 1 + 1 / (p - 1) := by linarith [hs.2]
          have hpow : (1 + s) ^ (p - 2) ≤ (1 + 1 / (p - 1)) ^ (p - 2) :=
            Real.rpow_le_rpow hs1 hs_le (by linarith)
          have h4 := hpow.trans (one_add_inv_pred_rpow_le_four hp)
          have hpp1 : p * (p - 1) ≤ p ^ 2 := by nlinarith
          nlinarith [Real.rpow_nonneg hs1 (p - 2)])
        t ⟨ha.le, hb.le⟩
      rw [abs_of_pos h1t]
      have : (4 * p ^ 2 / 2) * t ^ 2 = 2 * p ^ 2 * t ^ 2 := by ring
      linarith

private lemma two_pow_three_mul_sub_five_ge {p : ℝ} (hp : 2 ≤ p) :
    p ≤ (2 : ℝ) ^ (3 * p - 5) := by
  have h1 : p - 1 ≤ 3 * p - 5 := by linarith
  have h2 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (3 * p - 5) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  have h3 := bernoulli_rpow (x := (1 : ℝ)) (r := p - 1) (by norm_num) (by linarith)
  norm_num at h3
  linarith

private lemma three_mul_four_rpow_ge {p : ℝ} (hp : 2 ≤ p) :
    p ≤ 3 * (4 : ℝ) ^ (p - 2) := by
  rcases le_or_gt p 3 with hp3 | hp3
  · have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (p - 2) := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  · have hbern := bernoulli_rpow (x := (3 : ℝ)) (r := p - 2) (by norm_num) (by linarith)
    norm_num at hbern
    linarith

private lemma lpBregmanSandwich_one_var_lower_nonneg {p : ℝ} (hp2 : 2 < p) {t : ℝ} (ht : 0 ≤ t) :
    (p / 8) * t ^ 2 + (1 / 2 ^ (p + 1)) * t ^ p ≤ (1 + t) ^ p - 1 - p * t := by
  let f : ℝ → ℝ := fun s ↦ ((1 + s) ^ p - 1 - p * s) -
    ((p / 8) * s ^ 2 + (1 / 2 ^ (p + 1)) * s ^ p)
  let f' : ℝ → ℝ := fun s ↦ p * ((1 + s) ^ (p - 1) - 1) -
    ((p / 4) * s + (p / 2 ^ (p + 1)) * s ^ (p - 1))
  let f'' : ℝ → ℝ := fun s ↦ p * (p - 1) * (1 + s) ^ (p - 2) -
    (p / 4 + (p * (p - 1) / 2 ^ (p + 1)) * s ^ (p - 2))
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine (phi_continuousOn (p := p) (by norm_num)).sub ?_
    refine (continuousOn_const.mul (continuousOn_id.pow 2)).add ?_
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun s _ ↦ Or.inr (by linarith))
  have hf'_cont : ContinuousOn f' (Icc 0 t) := by
    refine (phi'_continuousOn (p := p) (by norm_num)).sub ?_
    refine (continuousOn_const.mul continuousOn_id).add ?_
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun s _ ↦ Or.inr (by linarith))
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hd1 := phi_deriv (p := p) (by linarith : -1 < s)
    have hsq : HasDerivAt (fun y : ℝ ↦ (p / 8) * y ^ 2) ((p / 4) * s) s := by
      simpa only [show 2 * (p / 8) * s = (p / 4) * s by ring] using hasDerivAt_sq_mul (p / 8) s
    have hrp : HasDerivAt (fun y : ℝ ↦ (1 / 2 ^ (p + 1)) * y ^ p)
        ((p / 2 ^ (p + 1)) * s ^ (p - 1)) s := by
      have hd := ((hasDerivAt_id s).rpow_const (p := p) (Or.inl hs_pos.ne')).const_mul
        (1 / 2 ^ (p + 1))
      refine hd.congr_deriv ?_
      dsimp
      ring
    exact hd1.sub (hsq.add hrp)
  have hf'_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f' (f'' s) s := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hd1 := phi'_deriv (p := p) (by linarith : -1 < s)
    have hlin : HasDerivAt (fun y : ℝ ↦ (p / 4) * y) (p / 4) s := by
      simpa using (hasDerivAt_id s).const_mul (p / 4)
    have hrp : HasDerivAt (fun y : ℝ ↦ (p / 2 ^ (p + 1)) * y ^ (p - 1))
        ((p * (p - 1) / 2 ^ (p + 1)) * s ^ (p - 2)) s := by
      have hd := ((hasDerivAt_id s).rpow_const (p := p - 1) (Or.inl hs_pos.ne')).const_mul
        (p / 2 ^ (p + 1))
      refine hd.congr_deriv ?_
      dsimp
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    exact hd1.sub (hlin.add hrp)
  have hf'' : ∀ s ∈ Ioo 0 t, 0 ≤ f'' s := by
    intro s hs
    have hs_nn : 0 ≤ s := hs.1.le
    have h1s : 1 ≤ 1 + s := by linarith
    have hpow1 : 1 ≤ (1 + s) ^ (p - 2) := Real.one_le_rpow h1s (by linarith)
    have hpow2 : s ^ (p - 2) ≤ (1 + s) ^ (p - 2) :=
      Real.rpow_le_rpow hs_nn (by linarith) (by linarith)
    have hpp1_nn : 0 ≤ p * (p - 1) := by nlinarith
    have ht1 : p / 4 ≤ (1 / 2) * (p * (p - 1) * (1 + s) ^ (p - 2)) := by
      have hpp : p / 2 ≤ p * (p - 1) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hpow1 hpp1_nn
      linarith
    have ht2 : (p * (p - 1) / 2 ^ (p + 1)) * s ^ (p - 2) ≤
        (1 / 2) * (p * (p - 1) * (1 + s) ^ (p - 2)) := by
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hinv : 1 / (2 : ℝ) ^ (p + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2p
      have hs2_nn : 0 ≤ s ^ (p - 2) := Real.rpow_nonneg hs_nn _
      calc
        (p * (p - 1) / 2 ^ (p + 1)) * s ^ (p - 2)
            = (1 / 2 ^ (p + 1)) * (p * (p - 1) * s ^ (p - 2)) := by ring
        _ ≤ (1 / 2) * (p * (p - 1) * (1 + s) ^ (p - 2)) :=
            mul_le_mul hinv (mul_le_mul_of_nonneg_left hpow2 hpp1_nn)
              (mul_nonneg hpp1_nn hs2_nn) (by norm_num)
    simp only [f'']
    linarith
  have hp_ne : p ≠ 0 := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hge := taylor2_ge_of_second_deriv_ge (a := 0) (b := t) (m := 0) le_rfl ht
    hf_cont hf_deriv hf'_cont hf'_deriv
    (by simp [f, Real.zero_rpow hp_ne])
    (by simp [f', Real.zero_rpow hp1_ne])
    hf'' t ⟨ht, le_rfl⟩
  simp only [f, zero_div, zero_mul] at hge
  linarith

private lemma lpBregmanSandwich_one_var_lower_small_neg {p : ℝ} (hp2 : 2 < p)
    {t : ℝ} (ht1 : -(1 / p) ≤ t) (ht0 : t ≤ 0) :
    (p / 8) * t ^ 2 + (1 / 2 ^ (p + 1)) * |t| ^ p ≤ |1 + t| ^ p - 1 - p * t := by
  have hp_pos : 0 < p := by linarith
  have hpp1_nn : 0 ≤ p * (p - 1) := by nlinarith
  have ha1 : -1 < -(1 / p) := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2.le
    linarith
  have h1t : 0 < 1 + t := by linarith
  have hm : (p + 1) / 4 ≤ p * (p - 1) * (1 - 1 / p) ^ (p - 2) := by
    rcases le_or_gt p 3 with hp3 | hp3
    · have hhalf := one_sub_inv_rpow_ge_half hp2.le hp3
      have h1 : p * (p - 1) * (1 / 2) ≤ p * (p - 1) * (1 - 1 / p) ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hhalf hpp1_nn
      have hquad : p + 1 ≤ 2 * p * (p - 1) := by nlinarith
      linarith
    · have hthird := one_sub_inv_rpow_ge_third hp3.le
      have h1 : p * (p - 1) * (1 / 3) ≤ p * (p - 1) * (1 - 1 / p) ^ (p - 2) :=
        mul_le_mul_of_nonneg_left hthird hpp1_nn
      have hquad : 3 * (p + 1) ≤ 4 * p * (p - 1) := by nlinarith
      linarith
  have htaylor := taylor2_ge_of_second_deriv_ge (f := fun s : ℝ ↦ (1 + s) ^ p - 1 - p * s)
    (f' := fun s : ℝ ↦ p * ((1 + s) ^ (p - 1) - 1))
    (f'' := fun s : ℝ ↦ p * (p - 1) * (1 + s) ^ (p - 2))
    (a := -(1 / p)) (b := 0) (m := (p + 1) / 4)
    (neg_nonpos.mpr (one_div_nonneg.mpr hp_pos.le)) le_rfl
    (phi_continuousOn ha1)
    (fun s hs ↦ phi_deriv (p := p) (lt_trans ha1 hs.1))
    (phi'_continuousOn ha1)
    (fun s hs ↦ phi'_deriv (p := p) (lt_trans ha1 hs.1))
    (by simp) (by simp)
    (fun s hs ↦ by
      have hs1 : 1 - 1 / p ≤ 1 + s := by linarith [hs.1]
      have hpow : (1 - 1 / p) ^ (p - 2) ≤ (1 + s) ^ (p - 2) :=
        Real.rpow_le_rpow (by linarith) hs1 (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hpow hpp1_nn
      exact hm.trans h2)
    t ⟨ht1, ht0⟩
  have habs_le : |t| ≤ 1 := by
    rw [abs_of_nonpos ht0]
    have : 1 / p ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
    linarith
  have hrpow_le : |t| ^ p ≤ t ^ 2 := by
    calc
      |t| ^ p ≤ |t| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) habs_le (by norm_num) hp2.le
      _ = t ^ 2 := by rw [Real.rpow_two, sq_abs]
  have h2p : (8 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hterm : (1 / (2 : ℝ) ^ (p + 1)) * |t| ^ p ≤ (1 / 8) * t ^ 2 :=
    mul_le_mul (one_div_le_one_div_of_le (by norm_num) h2p) hrpow_le
      (Real.rpow_nonneg (abs_nonneg t) p) (by norm_num)
  rw [abs_of_pos h1t]
  linarith

private lemma lpBregmanSandwich_one_var_lower {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    (p / 8) * t ^ 2 + (1 / 2 ^ (p + 1)) * |t| ^ p ≤ |1 + t| ^ p - 1 - p * t := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have h : |1 + t| ^ (2 : ℝ) = (1 + t) ^ 2 := by rw [Real.rpow_two, sq_abs]
    have h2 : |t| ^ (2 : ℝ) = t ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [h, h2]
    nlinarith [sq_nonneg t]
  have hp_pos : 0 < p := by linarith
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonneg ht]
    exact lpBregmanSandwich_one_var_lower_nonneg hp2 ht
  rcases le_or_gt (-(1 / p)) t with ht1 | ht1
  · exact lpBregmanSandwich_one_var_lower_small_neg hp2 ht1 ht.le
  rcases le_or_gt (-1) t with ht_ge1 | ht_lt1
  · let u : ℝ := -t
    have hu_lo : 1 / p ≤ u := by simp only [u]; linarith
    have hu_hi : u ≤ 1 := by simp only [u]; linarith
    let ψ : ℝ → ℝ := fun v ↦ ((1 - v) ^ p - 1 + p * v) -
      ((p / 8) * v ^ 2 + (1 / 2 ^ (p + 1)) * v ^ p)
    let ψ' : ℝ → ℝ := fun v ↦ p * (1 - (1 - v) ^ (p - 1)) -
      ((p / 4) * v + (p / 2 ^ (p + 1)) * v ^ (p - 1))
    have hψ_cont : ContinuousOn ψ (Icc (1 / p) 1) := by
      refine (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        (fun v _ ↦ Or.inr (by linarith))).sub continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)).sub ?_
      refine (continuousOn_const.mul (continuousOn_id.pow 2)).add ?_
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun v _ ↦ Or.inr (by linarith))
    have hψ_deriv : ∀ v ∈ interior (Icc (1 / p) 1),
        HasDerivWithinAt ψ (ψ' v) (interior (Icc (1 / p) 1)) v := by
      intro v hv
      rw [interior_Icc] at hv
      have hv0 : v ≠ 0 := by linarith [hv.1, show 0 < 1 / p by positivity]
      have h1v : 1 - v ≠ 0 := by linarith [hv.2]
      have hd1 := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).rpow_const
        (p := p) (Or.inl h1v)
      have hd2 := (hasDerivAt_id v).const_mul p
      have hsq : HasDerivAt (fun y : ℝ ↦ (p / 8) * y ^ 2) ((p / 4) * v) v := by
        simpa only [show 2 * (p / 8) * v = (p / 4) * v by ring] using hasDerivAt_sq_mul (p / 8) v
      have hrp : HasDerivAt (fun y : ℝ ↦ (1 / 2 ^ (p + 1)) * y ^ p)
          ((p / 2 ^ (p + 1)) * v ^ (p - 1)) v := by
        have hd := ((hasDerivAt_id v).rpow_const (p := p) (Or.inl hv0)).const_mul
          (1 / 2 ^ (p + 1))
        refine hd.congr_deriv ?_
        dsimp
        ring
      have hd := ((hd1.sub_const 1).add hd2).sub (hsq.add hrp)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      dsimp only [ψ']
      dsimp
      ring
    have hψ'_nn : ∀ v ∈ interior (Icc (1 / p) 1), 0 ≤ ψ' v := by
      intro v hv
      rw [interior_Icc] at hv
      have hv_pos : 0 < v := lt_trans (by positivity) hv.1
      have hv_le1 : v ≤ 1 := hv.2.le
      have h1v_le : 1 - v ≤ 1 - 1 / p := by linarith [hv.1]
      have hpow1v : (1 - v) ^ (p - 1) ≤ (1 - 1 / p) ^ (p - 1) :=
        Real.rpow_le_rpow (by linarith [hv.2]) h1v_le (by linarith)
      have hleft : p / 2 ≤ p * (1 - (1 - v) ^ (p - 1)) := by
        have := hpow1v.trans (one_sub_inv_rpow_pred_le_half hp2.le)
        nlinarith
      have hpowv : v ^ (p - 1) ≤ 1 :=
        Real.rpow_le_one hv_pos.le hv_le1 (by linarith)
      have h2p : (8 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hright : (p / 4) * v + (p / 2 ^ (p + 1)) * v ^ (p - 1) ≤ 3 * p / 8 := by
        have h1 : (p / 4) * v ≤ p / 4 := by nlinarith
        have h2 : p / 2 ^ (p + 1) ≤ p / 8 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h2p
        have h3 : (p / 2 ^ (p + 1)) * v ^ (p - 1) ≤ p / 8 :=
          (mul_le_of_le_one_right (by positivity) hpowv).trans h2
        linarith
      simp only [ψ']
      linarith
    have hmono : MonotoneOn ψ (Icc (1 / p) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hψ_cont hψ_deriv hψ'_nn
    have hbase : 0 ≤ ψ (1 / p) := by
      have hsmall := lpBregmanSandwich_one_var_lower_small_neg hp2
        (t := -(1 / p)) le_rfl (neg_nonpos.mpr (one_div_nonneg.mpr hp_pos.le))
      have h1p : 0 ≤ 1 + -(1 / p) := by
        have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2.le
        linarith
      rw [abs_of_nonneg h1p, abs_neg, abs_of_pos (by positivity : 0 < 1 / p)] at hsmall
      simp only [ψ]
      have heq1 : 1 - 1 / p = 1 + -(1 / p) := by ring
      have heq2 : (-(1 / p)) ^ 2 = (1 / p) ^ 2 := by ring
      rw [heq1, ← heq2]
      linarith
    have hge : 0 ≤ ψ u := hbase.trans (hmono ⟨le_rfl, by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2.le
      linarith⟩ ⟨hu_lo, hu_hi⟩ hu_lo)
    have h1t : 0 ≤ 1 + t := by linarith
    have hu_sub : 1 - u = 1 + t := by simp only [u]; ring
    have husq : u ^ 2 = t ^ 2 := by simp only [u]; ring
    dsimp only [ψ] at hge
    rw [hu_sub, husq] at hge
    rw [abs_of_nonneg h1t, abs_of_neg ht]
    change (p / 8) * t ^ 2 + (1 / 2 ^ (p + 1)) * (-t) ^ p ≤ (1 + t) ^ p - 1 - p * t
    have hup : (-t) ^ p = u ^ p := rfl
    linarith [hge]
  · let u : ℝ := -t
    have hu1 : 1 < u := by simp only [u]; linarith
    have habs_1t : |1 + t| = u - 1 := by
      rw [abs_of_neg (by linarith)]
      simp only [u]; ring
    have habs_t : |t| = u := abs_of_neg ht
    rw [habs_1t, habs_t]
    have hsq_eq : t ^ 2 = u ^ 2 := by simp only [u]; ring
    rw [hsq_eq]
    have hpt_eq : -p * t = p * u := by simp only [u]; ring
    have hgoal : (p / 8) * u ^ 2 + (1 / 2 ^ (p + 1)) * u ^ p ≤ (u - 1) ^ p - 1 + p * u := by
      rcases le_or_gt u 2 with hu2 | hu2
      · have hup_le : (1 / 2 ^ (p + 1)) * u ^ p ≤ 1 / 2 := by
          have h1 : u ^ p ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hu2 (by positivity)
          have h2 : (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ p * 2 := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          rw [h2, one_div, inv_mul_le_iff₀ (by positivity)]
          linarith
        have hquad : (p / 8) * u ^ 2 + 1 / 2 ≤ p * u - 1 := by
          have h6 : 6 ≤ 8 - u := by linarith
          have hpu : 2 ≤ p * u := by nlinarith
          have hpu8 : 12 ≤ p * u * (8 - u) := by nlinarith
          linarith
        have hpow_nn : 0 ≤ (u - 1) ^ p := Real.rpow_nonneg (by linarith) p
        linarith
      · rcases le_or_gt u 8 with hu8 | hu8
        · have hu_half : u / 2 ≤ u - 1 := by linarith
          have hpow_half : (1 / 2 ^ p) * u ^ p ≤ (u - 1) ^ p := by
            have h1 : (u / 2) ^ p ≤ (u - 1) ^ p :=
              Real.rpow_le_rpow (by positivity) hu_half (by positivity)
            rwa [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
              Real.inv_rpow (by norm_num), ← one_div, mul_comm] at h1
          have h2p_eq :
              (1 / (2 : ℝ) ^ p) = (1 / (2 : ℝ) ^ (p + 1)) + (1 / (2 : ℝ) ^ (p + 1)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
            ring
          have hrem : 1 ≤ (1 / 2 ^ (p + 1)) * u ^ p + (p * u - (p / 8) * u ^ 2) := by
            rcases le_or_gt u 4 with hu4 | hu4
            · have hq : 2 ≤ p * u - (p / 8) * u ^ 2 := by
                have h4_8 : 4 ≤ 8 - u := by linarith
                have hpu : 4 ≤ p * u := by nlinarith
                have hpu8 : 16 ≤ p * u * (8 - u) := by nlinarith
                linarith
              have hnn : 0 ≤ (1 / 2 ^ (p + 1)) * u ^ p := by positivity
              linarith
            · have hq : 0 ≤ p * u - (p / 8) * u ^ 2 := by
                have h8u : 0 ≤ 8 - u := by linarith
                have hpu8 : 0 ≤ p * u * (8 - u) := by positivity
                linarith
              have h4p : (2 : ℝ) ≤ (1 / 2 ^ (p + 1)) * u ^ p := by
                have h1 : (4 : ℝ) ^ p ≤ u ^ p :=
                  Real.rpow_le_rpow (by norm_num) hu4.le (by positivity)
                have h2 : (2 : ℝ) ^ (p + 2) ≤ (4 : ℝ) ^ p := by
                  have h4eq : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by
                    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
                      ← Real.rpow_mul (by norm_num)]
                  rw [h4eq]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                have h3 : (2 : ℝ) * (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ (p + 2) := by
                  calc
                    (2 : ℝ) * (2 : ℝ) ^ (p + 1)
                        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p + 1) := by rw [Real.rpow_one]
                    _ = (2 : ℝ) ^ (1 + (p + 1)) := (Real.rpow_add (by norm_num) 1 (p + 1)).symm
                    _ = (2 : ℝ) ^ (p + 2) := by ring_nf
                rw [one_div, le_inv_mul_iff₀ (by positivity)]
                linarith
              linarith
          rw [h2p_eq] at hpow_half
          linarith
        · have hu_half : u / 2 ≤ u - 1 := by linarith
          have hpow_half : (1 / 2 ^ (p + 1)) * u ^ p ≤ (1 / 2) * (u - 1) ^ p := by
            have h1 : (u / 2) ^ p ≤ (u - 1) ^ p :=
              Real.rpow_le_rpow (by positivity) hu_half (by positivity)
            have h2 : (u / 2) ^ p = (1 / 2 ^ p) * u ^ p := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
                Real.inv_rpow (by norm_num), ← one_div, mul_comm]
            have h3 : (1 / 2 ^ (p + 1)) * u ^ p = (1 / 2) * ((1 / 2 ^ p) * u ^ p) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]
              ring
            linarith
          have hu_78 : (7 / 8 : ℝ) * u ≤ u - 1 := by linarith
          have hu1_ge4 : (4 : ℝ) ≤ u - 1 := by linarith
          have hpow_quad : (p / 8) * u ^ 2 ≤ (1 / 2) * (u - 1) ^ p := by
            have h1 : (u - 1) ^ 2 * (4 : ℝ) ^ (p - 2) ≤ (u - 1) ^ p := by
              have h_split : (u - 1) ^ p = (u - 1) ^ (2 : ℝ) * (u - 1) ^ (p - 2) := by
                rw [← Real.rpow_add (by linarith)]
                ring_nf
              rw [h_split, Real.rpow_two]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by norm_num) hu1_ge4 (by linarith)) (sq_nonneg _)
            have h2 : (3 / 4 : ℝ) * u ^ 2 ≤ (u - 1) ^ 2 := by
              have : ((7 / 8 : ℝ) * u) ^ 2 ≤ (u - 1) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hu_78 2
              nlinarith
            have h3 : p ≤ 3 * (4 : ℝ) ^ (p - 2) := three_mul_four_rpow_ge hp2.le
            have h4 : (p / 8) * u ^ 2 ≤ (1 / 2) * ((u - 1) ^ 2 * (4 : ℝ) ^ (p - 2)) := by
              calc
                (p / 8) * u ^ 2 ≤ ((3 * (4 : ℝ) ^ (p - 2)) / 8) * u ^ 2 := by
                    gcongr
                _ = (1 / 2) * (((3 / 4 : ℝ) * u ^ 2) * (4 : ℝ) ^ (p - 2)) := by ring
                _ ≤ (1 / 2) * ((u - 1) ^ 2 * (4 : ℝ) ^ (p - 2)) := by
                    gcongr
            exact h4.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
          have hlin_pos : 1 ≤ p * u := by nlinarith
          linarith
    linarith

end ScalarSandwichHelpers

section LpBregmanSandwich

/-- **Scalar $\ell_p$ Bregman divergence sandwich** (`Adil–Peng–Sachdeva 2019, Lemma B.1`):
for `2 ≤ p` and all `x, δ : ℝ`,
`(p / 8) * |x| ^ (p - 2) * δ ^ 2 + (1 / 2 ^ (p + 1)) * |δ| ^ p` and
`2 * p ^ 2 * |x| ^ (p - 2) * δ ^ 2 + p ^ p * |δ| ^ p` bracket
`|x + δ| ^ p - |x| ^ p - p * |x| ^ (p - 2) * x * δ`. -/
theorem lpBregmanSandwich_scalar {p : ℝ} (hp : 2 ≤ p) (x δ : ℝ) :
    (p / 8) * |x| ^ (p - 2) * δ ^ 2 + (1 / 2 ^ (p + 1)) * |δ| ^ p ≤
      |x + δ| ^ p - |x| ^ p - p * |x| ^ (p - 2) * x * δ ∧
    |x + δ| ^ p - |x| ^ p - p * |x| ^ (p - 2) * x * δ ≤
      2 * p ^ 2 * |x| ^ (p - 2) * δ ^ 2 + p ^ p * |δ| ^ p := by
  have hp_pos : 0 < p := by linarith
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_add, abs_zero, Real.zero_rpow hp_pos.ne', sub_zero, mul_zero]
    rcases eq_or_lt_of_le hp with rfl | hp2
    · have h2 : |δ| ^ (2 : ℝ) = δ ^ 2 := by rw [Real.rpow_two, sq_abs]
      rw [h2]
      norm_num
      constructor <;> nlinarith [sq_nonneg δ]
    · have hp2_ne : p - 2 ≠ 0 := sub_ne_zero.mpr hp2.ne'
      simp only [Real.zero_rpow hp2_ne, mul_zero, zero_mul, zero_add]
      have hlow : (1 / (2 : ℝ) ^ (p + 1)) ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (by positivity)
        exact Real.one_le_rpow (by norm_num) (by linarith)
      have hup : (1 : ℝ) ≤ p ^ p := Real.one_le_rpow (by linarith) hp_pos.le
      have hdp : 0 ≤ |δ| ^ p := Real.rpow_nonneg (abs_nonneg δ) p
      exact ⟨by simpa using mul_le_mul_of_nonneg_right hlow hdp,
        by simpa using mul_le_mul_of_nonneg_right hup hdp⟩
  · let t : ℝ := δ / x
    have hδ : δ = t * x := by simp [t, div_mul_cancel₀ _ hx]
    have hxp_pos : 0 < |x| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx) p
    have hmul_sum : |x + δ| ^ p = |x| ^ p * |1 + t| ^ p := by
      have : x + δ = x * (1 + t) := by rw [hδ]; ring
      rw [this, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg (1 + t))]
    have hmul_lin : p * |x| ^ (p - 2) * x * δ = |x| ^ p * (p * t) := by
      have hx2 : x * x = |x| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
      have hxp : |x| ^ (p - 2) * |x| ^ (2 : ℝ) = |x| ^ p := by
        rw [← Real.rpow_add (abs_pos.mpr hx)]
        ring_nf
      calc
        p * |x| ^ (p - 2) * x * δ = p * |x| ^ (p - 2) * (x * x) * t := by rw [hδ]; ring
        _ = (|x| ^ (p - 2) * |x| ^ (2 : ℝ)) * (p * t) := by rw [hx2]; ring
        _ = |x| ^ p * (p * t) := by rw [hxp]
    have hmul_quad : |x| ^ (p - 2) * δ ^ 2 = |x| ^ p * t ^ 2 := by
      have hx2 : x ^ 2 = |x| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
      have hxp : |x| ^ (p - 2) * |x| ^ (2 : ℝ) = |x| ^ p := by
        rw [← Real.rpow_add (abs_pos.mpr hx)]
        ring_nf
      calc
        |x| ^ (p - 2) * δ ^ 2 = (|x| ^ (p - 2) * x ^ 2) * t ^ 2 := by rw [hδ]; ring
        _ = |x| ^ p * t ^ 2 := by rw [hx2, hxp]
    have hmul_pow : |δ| ^ p = |x| ^ p * |t| ^ p := by
      rw [hδ, abs_mul, mul_comm |t| |x|, Real.mul_rpow (abs_nonneg x) (abs_nonneg t)]
    have hmid : |x + δ| ^ p - |x| ^ p - p * |x| ^ (p - 2) * x * δ =
        |x| ^ p * (|1 + t| ^ p - 1 - p * t) := by
      rw [hmul_sum, hmul_lin]
      ring
    have hlow1 : (p / 8) * |x| ^ (p - 2) * δ ^ 2 + (1 / 2 ^ (p + 1)) * |δ| ^ p =
        |x| ^ p * ((p / 8) * t ^ 2 + (1 / 2 ^ (p + 1)) * |t| ^ p) := by
      rw [mul_assoc (p / 8), hmul_quad, hmul_pow]
      ring
    have hup1 : 2 * p ^ 2 * |x| ^ (p - 2) * δ ^ 2 + p ^ p * |δ| ^ p =
        |x| ^ p * (2 * p ^ 2 * t ^ 2 + p ^ p * |t| ^ p) := by
      rw [mul_assoc (2 * p ^ 2), hmul_quad, hmul_pow]
      ring
    rw [hlow1, hmid, hup1]
    exact ⟨mul_le_mul_of_nonneg_left (lpBregmanSandwich_one_var_lower hp t) hxp_pos.le,
      mul_le_mul_of_nonneg_left (lpBregmanSandwich_one_var_upper hp t) hxp_pos.le⟩

/-- **Summed $\ell_p$ Bregman divergence sandwich** over `[Fintype ι]` for `2 ≤ p`. -/
theorem lpBregmanSandwich {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p) (x δ : ι → ℝ) :
    (p / 8) * lpWeightedQuad p x δ + (1 / 2 ^ (p + 1)) * lpPowerSum p δ ≤
      lpPowerSum p (x + δ) - lpPowerSum p x - ∑ i : ι, lpPowerGrad p x i * δ i ∧
    lpPowerSum p (x + δ) - lpPowerSum p x - ∑ i : ι, lpPowerGrad p x i * δ i ≤
      2 * p ^ 2 * lpWeightedQuad p x δ + p ^ p * lpPowerSum p δ := by
  have hsum := fun i : ι ↦ lpBregmanSandwich_scalar hp (x i) (δ i)
  have hlow := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hsum i).1
  have hup := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hsum i).2
  have hlhs : ∑ i : ι, ((p / 8) * |x i| ^ (p - 2) * δ i ^ 2 + (1 / 2 ^ (p + 1)) * |δ i| ^ p) =
      (p / 8) * lpWeightedQuad p x δ + (1 / 2 ^ (p + 1)) * lpPowerSum p δ := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, lpWeightedQuad_def,
      lpPowerSum_def]
  have hmid : ∑ i : ι, (|x i + δ i| ^ p - |x i| ^ p - p * |x i| ^ (p - 2) * x i * δ i) =
      lpPowerSum p (x + δ) - lpPowerSum p x - ∑ i : ι, lpPowerGrad p x i * δ i := by
    simp only [Finset.sum_sub_distrib, lpPowerSum_def, Pi.add_apply, lpPowerGrad_apply]
  have hrhs : ∑ i : ι, (2 * p ^ 2 * |x i| ^ (p - 2) * δ i ^ 2 + p ^ p * |δ i| ^ p) =
      2 * p ^ 2 * lpWeightedQuad p x δ + p ^ p * lpPowerSum p δ := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, lpWeightedQuad_def,
      lpPowerSum_def]
  rw [hlhs, hmid] at hlow
  rw [hmid, hrhs] at hup
  exact ⟨hlow, hup⟩

end LpBregmanSandwich

/-! ### 3. Residual function and iterative-refinement model sandwich -/

section LpResidualAndModel

variable {ι : Type*} [Fintype ι]

/-- $\ell_p$ residual function
`∑ i, |x i| ^ (p - 2) * x i * Δ i - 2 * lpWeightedQuad p x Δ - lpPowerSum p Δ`
of Adil–Peng–Sachdeva (2019). -/
def lpResidual (p : ℝ) (x Δ : ι → ℝ) : ℝ :=
  ∑ i : ι, |x i| ^ (p - 2) * x i * Δ i - 2 * lpWeightedQuad p x Δ - lpPowerSum p Δ

/-- Definitional formula for `Optimization.lpResidual`. -/
theorem lpResidual_def (p : ℝ) (x Δ : ι → ℝ) :
    lpResidual p x Δ =
      ∑ i : ι, |x i| ^ (p - 2) * x i * Δ i - 2 * lpWeightedQuad p x Δ - lpPowerSum p Δ := by
  rfl

@[simp, grind =]
theorem lpResidual_zero_right {p : ℝ} (hp : p ≠ 0) (x : ι → ℝ) :
    lpResidual p x 0 = 0 := by
  simp [lpResidual_def, hp]

/-- Lower decrement bound via the $\ell_p$ residual (`p ≥ 2`):
`lpResidual p x Δ ≤ lpPowerSum p x - lpPowerSum p (x - (1 / p) • Δ)`. -/
theorem lpResidual_le_sub {p : ℝ} (hp : 2 ≤ p) (x Δ : ι → ℝ) :
    lpResidual p x Δ ≤ lpPowerSum p x - lpPowerSum p (x - (1 / p) • Δ) := by
  have hp_pos : 0 < p := by linarith
  have hup := (lpBregmanSandwich hp x (-(1 / p) • Δ)).2
  have hlin : ∑ i : ι, lpPowerGrad p x i * ((-(1 / p) • Δ) i) =
      -(∑ i : ι, |x i| ^ (p - 2) * x i * Δ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lpPowerGrad_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hp_pos.ne']
  have hquad : 2 * p ^ 2 * lpWeightedQuad p x (-(1 / p) • Δ) = 2 * lpWeightedQuad p x Δ := by
    rw [lpWeightedQuad_smul_right]
    field_simp [hp_pos.ne']
  have hpow : p ^ p * lpPowerSum p (-(1 / p) • Δ) = lpPowerSum p Δ := by
    rw [lpPowerSum_smul, abs_neg, abs_of_pos (one_div_pos.mpr hp_pos)]
    rw [← mul_assoc, ← Real.mul_rpow hp_pos.le (one_div_nonneg.mpr hp_pos.le),
      mul_one_div_cancel hp_pos.ne', Real.one_rpow, one_mul]
  have hsub : x + (-(1 / p) • Δ) = x - (1 / p) • Δ := by
    ext i
    simp [sub_eq_add_neg]
  rw [hlin, hquad, hpow, hsub] at hup
  rw [lpResidual_def]
  linarith

/-- Upper decrement bound via the $\ell_p$ residual (`p ≥ 2`):
`lpPowerSum p x - lpPowerSum p (x - (16 : ℝ) • Δ) ≤ (16 * p) * lpResidual p x Δ`. -/
theorem sub_le_mul_lpResidual {p : ℝ} (hp : 2 ≤ p) (x Δ : ι → ℝ) :
    lpPowerSum p x - lpPowerSum p (x - (16 : ℝ) • Δ) ≤ (16 * p) * lpResidual p x Δ := by
  have hp_pos : 0 < p := by linarith
  have hlow := (lpBregmanSandwich hp x (-(16 : ℝ) • Δ)).1
  have hlin : ∑ i : ι, lpPowerGrad p x i * ((-(16 : ℝ) • Δ) i) =
      -(16 * p) * ∑ i : ι, |x i| ^ (p - 2) * x i * Δ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lpPowerGrad_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hquad : (p / 8) * lpWeightedQuad p x (-(16 : ℝ) • Δ) =
      (16 * p) * (2 * lpWeightedQuad p x Δ) := by
    rw [lpWeightedQuad_smul_right]
    ring
  have hpow_coeff : 16 * p ≤ (1 / 2 ^ (p + 1)) * (16 : ℝ) ^ p := by
    have hpow2 : (16 : ℝ) ^ p / (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ (3 * p - 1) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_sub (by norm_num)]
      ring_nf
    have h2 : (16 * p : ℝ) ≤ (2 : ℝ) ^ (3 * p - 1) := by
      have h3 := two_pow_three_mul_sub_five_ge hp
      have h4 : (16 : ℝ) * (2 : ℝ) ^ (3 * p - 5) = (2 : ℝ) ^ (3 * p - 1) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        ring_nf
      nlinarith
    rw [one_div_mul_eq_div, hpow2]
    exact h2
  have hpow : (16 * p) * lpPowerSum p Δ ≤ (1 / 2 ^ (p + 1)) * lpPowerSum p (-(16 : ℝ) • Δ) := by
    rw [lpPowerSum_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow_coeff (lpPowerSum_nonneg p Δ)
  have hsub : x + (-(16 : ℝ) • Δ) = x - (16 : ℝ) • Δ := by
    ext i
    simp [sub_eq_add_neg]
  rw [hlin, hquad, hsub] at hlow
  rw [lpResidual_def]
  linarith

/-- **$\ell_p$ Bregman model sandwich** (`η = 1 / (16 * p)`): for `2 ≤ p`, the quadratic-plus-`p`
model `h x δ := 2 * p ^ 2 * lpWeightedQuad p x δ + p ^ p * lpPowerSum p δ` satisfies the iterative
refinement sandwich inequality at `η = 1 / (16 * p)`. -/
theorem lpBregman_model_sandwich {p : ℝ} (hp : 2 ≤ p) (x δ : ι → ℝ) :
    let η : ℝ := 1 / (16 * p)
    let h : (ι → ℝ) → (ι → ℝ) → ℝ :=
      fun u v ↦ 2 * p ^ 2 * lpWeightedQuad p u v + p ^ p * lpPowerSum p v
    η⁻¹ * h x (η • δ) ≤
      lpPowerSum p (x + δ) - lpPowerSum p x - ∑ i : ι, lpPowerGrad p x i * δ i ∧
    lpPowerSum p (x + δ) - lpPowerSum p x - ∑ i : ι, lpPowerGrad p x i * δ i ≤ h x δ := by
  intro η h
  have hp_pos : 0 < p := by linarith
  have hη_pos : 0 < η := by positivity
  have hsand := lpBregmanSandwich hp x δ
  refine ⟨?_, hsand.2⟩
  have hquad :
      η⁻¹ * (2 * p ^ 2 * lpWeightedQuad p x (η • δ)) = (p / 8) * lpWeightedQuad p x δ := by
    rw [lpWeightedQuad_smul_right]
    simp only [η]
    field_simp [hp_pos.ne']
    ring
  have hpow_coeff : η⁻¹ * (p ^ p * (|η| ^ p)) ≤ 1 / 2 ^ (p + 1) := by
    rw [abs_of_pos hη_pos]
    simp only [η]
    rw [one_div, inv_inv, Real.inv_rpow (by positivity),
      Real.mul_rpow (by norm_num) hp_pos.le]
    have hp_ne : p ^ p ≠ 0 := (Real.rpow_pos_of_pos hp_pos p).ne'
    have h16_ne : (16 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
    have hid : 16 * p * (p ^ p * (16 ^ p * p ^ p)⁻¹) = p / (16 : ℝ) ^ (p - 1) := by
      rw [mul_inv, mul_comm (16 ^ p)⁻¹, ← mul_assoc (p ^ p),
        mul_inv_cancel₀ hp_ne, one_mul]
      rw [show p - 1 = p + (-1 : ℝ) by ring, Real.rpow_add (by norm_num),
        show (16 : ℝ) ^ (-1 : ℝ) = 16⁻¹ by norm_num]
      field_simp [h16_ne]
    rw [hid, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h2 : (16 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (4 * p - 4) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      ring_nf
    have h3 : p * (2 : ℝ) ^ (p + 1) ≤ (2 : ℝ) ^ (4 * p - 4) := by
      have hpow := two_pow_three_mul_sub_five_ge hp
      have hexp : (2 : ℝ) ^ (3 * p - 5) * (2 : ℝ) ^ (p + 1) = (2 : ℝ) ^ (4 * p - 4) := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf
      rw [← hexp]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    linarith
  have hpow : η⁻¹ * (p ^ p * lpPowerSum p (η • δ)) ≤ (1 / 2 ^ (p + 1)) * lpPowerSum p δ := by
    rw [lpPowerSum_smul]
    calc
      η⁻¹ * (p ^ p * (|η| ^ p * lpPowerSum p δ))
          = (η⁻¹ * (p ^ p * |η| ^ p)) * lpPowerSum p δ := by ring
      _ ≤ (1 / 2 ^ (p + 1)) * lpPowerSum p δ :=
          mul_le_mul_of_nonneg_right hpow_coeff (lpPowerSum_nonneg p δ)
  have hsplit : η⁻¹ * h x (η • δ) =
      η⁻¹ * (2 * p ^ 2 * lpWeightedQuad p x (η • δ)) +
        η⁻¹ * (p ^ p * lpPowerSum p (η • δ)) := by
    simp only [h]
    ring
  linarith [hsand.1]

/-- **$\ell_p$ iterative refinement step on `EuclideanSpace ℝ ι`**: applies
`Optimization.iterRefinementStep_le` directly to `f x := lpPowerSum p x.ofLp` with
`η = 1 / (16 * p)`. -/
theorem lpPowerSum_iterRefinementStep_le {D : Set (EuclideanSpace ℝ ι)} (hD : Convex ℝ D)
    {p : ℝ} (hp : 2 ≤ p) {x xStar δSharp : EuclideanSpace ℝ ι} (hx : x ∈ D) (hxStar : xStar ∈ D)
    {κ : ℝ} (hκ : 0 < κ) (hmem : x + δSharp ∈ D)
    (hsolve : ∀ δ : EuclideanSpace ℝ ι, x + δ ∈ D →
      ⟪WithLp.toLp 2 (lpPowerGrad p x.ofLp), δSharp⟫_ℝ +
        (2 * p ^ 2 * lpWeightedQuad p x.ofLp δSharp.ofLp +
          p ^ p * lpPowerSum p δSharp.ofLp) ≤
      κ⁻¹ * (⟪WithLp.toLp 2 (lpPowerGrad p x.ofLp), δ⟫_ℝ +
        (2 * p ^ 2 * lpWeightedQuad p x.ofLp δ.ofLp + p ^ p * lpPowerSum p δ.ofLp))) :
    lpPowerSum p (x + δSharp).ofLp - lpPowerSum p xStar.ofLp ≤
      (1 - (1 / (16 * p)) / κ) * (lpPowerSum p x.ofLp - lpPowerSum p xStar.ofLp) := by
  have hp_pos : 0 < p := by linarith
  have hη : 0 < 1 / (16 * p) := by positivity
  have hη1 : 1 / (16 * p) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hinner : ∀ u v : EuclideanSpace ℝ ι,
      ⟪WithLp.toLp 2 (lpPowerGrad p u.ofLp), v⟫_ℝ =
        ∑ i : ι, lpPowerGrad p u.ofLp i * v.ofLp i := by
    intro u v
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  refine iterRefinementStep_le hD (f := fun z ↦ lpPowerSum p z.ofLp)
    (grad := fun z ↦ WithLp.toLp 2 (lpPowerGrad p z.ofLp))
    (h := fun u v ↦ 2 * p ^ 2 * lpWeightedQuad p u.ofLp v.ofLp + p ^ p * lpPowerSum p v.ofLp)
    hx hxStar hη hη1 hκ ?_ hmem hsolve
  intro δ _
  have hms := lpBregman_model_sandwich hp x.ofLp δ.ofLp
  simpa only [hinner, WithLp.ofLp_add, WithLp.ofLp_smul] using hms

end LpResidualAndModel

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

/-- **Quadratic iterative refinement witness on `EuclideanSpace ℝ (Fin 2)`**: for
`f x = (1 / 2) * ‖x‖ ^ 2`, `x₀ = (4, 2)`, `xStar = 0`, `η = 1`, `κ = 4 / 3`, and
`xSeq t = 2⁻¹ ^ t • x₀`, both the single-step bound (`t = 0` with equality) and the geometric
trajectory bound hold. -/
theorem iterRefinementStep_quadratic_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
    let δSharp : EuclideanSpace ℝ (Fin 2) := -(1 / 2 : ℝ) • x₀
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (2 : ℝ)⁻¹ ^ t • x₀
    f (x₀ + δSharp) - f 0 ≤ (1 - 1 / (4 / 3 : ℝ)) * (f x₀ - f 0) ∧
      ∀ t : ℕ, f (xSeq t) - f 0 ≤ (1 - 1 / (4 / 3 : ℝ)) ^ t * (f (xSeq 0) - f 0) := by
  intro f x₀ δSharp xSeq
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ δ ↦ (1 / 2 : ℝ) * ‖δ‖ ^ 2
  have hsand : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ δ, x + δ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) →
      (1 : ℝ)⁻¹ * h x ((1 : ℝ) • δ) ≤ f (x + δ) - f x - ⟪x, δ⟫_ℝ ∧
      f (x + δ) - f x - ⟪x, δ⟫_ℝ ≤ h x δ := by
    intro x _ δ _
    have hid : f (x + δ) - f x - ⟪x, δ⟫_ℝ = (1 / 2 : ℝ) * ‖δ‖ ^ 2 := by
      simp only [f]
      rw [norm_add_sq_real]
      ring
    simp only [h, inv_one, one_mul, one_smul, hid, le_refl, and_self]
  have hsolve_at : ∀ (x : EuclideanSpace ℝ (Fin 2)) (δ : EuclideanSpace ℝ (Fin 2)),
      ⟪x, -(1 / 2 : ℝ) • x⟫_ℝ + h x (-(1 / 2 : ℝ) • x) ≤
        (4 / 3 : ℝ)⁻¹ * (⟪x, δ⟫_ℝ + h x δ) := by
    intro x δ
    have hleft : ⟪x, -(1 / 2 : ℝ) • x⟫_ℝ + h x (-(1 / 2 : ℝ) • x) = -(3 / 8 : ℝ) * ‖x‖ ^ 2 := by
      simp only [h, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    have hright : -(1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, δ⟫_ℝ + h x δ := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x + δ‖ ^ 2 := by positivity
      simp only [h]
      rw [norm_add_sq_real] at hsq
      linarith
    rw [hleft]
    nlinarith
  have h1 := iterRefinementStep_le convex_univ (f := f) (grad := id) (h := h)
    (Set.mem_univ x₀) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 4 / 3) (hsand x₀ (Set.mem_univ x₀))
    (Set.mem_univ (x₀ + δSharp)) (fun δ _ ↦ hsolve_at x₀ δ)
  have h2 := iterRefinement_seq_le convex_univ (f := f) (grad := id) (h := h)
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) zero_lt_one le_rfl
    (by norm_num : (1 : ℝ) ≤ 4 / 3) hsand (fun _ ↦ Set.mem_univ _)
    (fun t δ _ ↦ by
      have hstep_eq : xSeq (t + 1) - xSeq t = -(1 / 2 : ℝ) • xSeq t := by
        simp only [xSeq, pow_succ']
        rw [smul_smul, ← sub_smul]
        congr 1
        ring
      rw [hstep_eq]
      exact hsolve_at (xSeq t) δ)
  exact ⟨h1, h2⟩

/-- **Scalar $\ell_p$ Bregman sandwich witnesses**: demonstrates both the pure-`|δ|^p` regime at
`x = 0, δ = 1, p = 3` and the interior mixed regime at `x = 1, δ = 1 / 2, p = 4`. -/
theorem lpBregmanSandwich_scalar_witnesses :
    ((1 / 16 : ℝ) ≤ |(0 : ℝ) + 1| ^ (3 : ℝ) - |(0 : ℝ)| ^ (3 : ℝ) -
        3 * |(0 : ℝ)| ^ ((3 : ℝ) - 2) * 0 * 1 ∧
      |(0 : ℝ) + 1| ^ (3 : ℝ) - |(0 : ℝ)| ^ (3 : ℝ) - 3 * |(0 : ℝ)| ^ ((3 : ℝ) - 2) * 0 * 1 ≤
        27) ∧
    ((65 / 512 : ℝ) ≤ |(1 : ℝ) + 1 / 2| ^ (4 : ℝ) - |(1 : ℝ)| ^ (4 : ℝ) -
        4 * |(1 : ℝ)| ^ ((4 : ℝ) - 2) * 1 * (1 / 2) ∧
      |(1 : ℝ) + 1 / 2| ^ (4 : ℝ) - |(1 : ℝ)| ^ (4 : ℝ) -
        4 * |(1 : ℝ)| ^ ((4 : ℝ) - 2) * 1 * (1 / 2) ≤ 24) := by
  have h1 := lpBregmanSandwich_scalar (p := 3) (by norm_num) 0 1
  have h2 := lpBregmanSandwich_scalar (p := 4) (by norm_num) 1 (1 / 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · convert h1.1 using 1; norm_num
  · convert h1.2 using 1; norm_num
  · convert h2.1 using 1; norm_num
  · convert h2.2 using 1; norm_num

/-- **Concrete `Fin 2` $\ell_p$ residual witness** at `p = 3`, `x = ![1, 2]`,
`Δ = ![1 / 4, 1 / 4]`: verifies strict positivity of `lpResidual` together with both
`lpResidual_le_sub` and `sub_le_mul_lpResidual`. -/
theorem lpResidual_fin2_witness :
    let x : Fin 2 → ℝ := ![1, 2]
    let Δ : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    0 < lpResidual 3 x Δ ∧
      lpResidual 3 x Δ ≤ lpPowerSum 3 x - lpPowerSum 3 (x - (1 / 3 : ℝ) • Δ) ∧
      lpPowerSum 3 x - lpPowerSum 3 (x - (16 : ℝ) • Δ) ≤ (16 * 3 : ℝ) * lpResidual 3 x Δ := by
  intro x Δ
  refine ⟨?_, lpResidual_le_sub (by norm_num) x Δ, sub_le_mul_lpResidual (by norm_num) x Δ⟩
  rw [lpResidual_def, lpWeightedQuad_def, lpPowerSum_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  norm_num [x, Δ]

end Witnesses

end Optimization
