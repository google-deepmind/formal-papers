/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import PaperLib.MeasureTheory.OptimalTransport.EntropicBallContraction
import PaperLib.MeasureTheory.OptimalTransport.EntropicSchrodinger
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.MongeAmpere.Transport
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Entropic Zero-Noise Limit to a `C^{1,1}` Brenier Potential

This file proves Caffarelli's contraction theorem in `C^{1,1}` regularity via the Chewi--Pooladian
entropic regularization limit: given smooth Borel probability measures
`μ(dx) = e^{-V(x)} dx` (with `∇² V ≤ α I`, `0 < α`, and finite second moment) and
`ν(dy) = e^{-W(y)} dy` (with `∇² W ≥ β I`, `0 < β`) on a finite-dimensional real inner product
space `E`, there exists a convex `C^1` potential `φ₀ : E → ℝ` whose gradient `∇ φ₀` is
`√(α / β)`-Lipschitz, solves the quadratic Kantorovich optimal transport problem from `μ` to `ν`,
and satisfies the Aleksandrov Monge--Ampère equation
`mongeAmpereMeasure volume φ₀ = volume.withDensity fun x ↦ ENNReal.ofReal (exp (W (∇ φ₀ x) - V x))`.

The proof passes to a diagonal zero-noise, vanishing-damping, expanding-ball limit
`(ε_k, δ_k, R_k) = ((k + 1)⁻¹, (k + 1)⁻¹, k + 1)` of the smooth regularized Schrödinger potentials
from `PaperLib.MeasureTheory.exists_schrodingerPotentials_ball_contraction`, extracting a locally
uniformly convergent `C^1` subsequence via Arzelà--Ascoli and Cantor diagonalization, verifying
the pushforward condition `HasLaw (∇ φ₀) ν μ` through the conditional-variance trace bound, and
applying Brenier optimality and the Aleksandrov Monge--Ampère transport identity.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.MeasureTheory.exists_brenierPotential_c11_lipschitz`: existence of a convex `C^{1,1}`
  Brenier potential with `√(α / β)`-Lipschitz gradient solving the quadratic optimal transport
  problem and the Aleksandrov Monge--Ampère equation between `μ` and `ν`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Gradient InnerProductSpace NNReal

universe u

namespace PaperLib.MeasureTheory

section SymmetricOperatorAndLipschitz

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of a real quadratic `t ↦ a + 2 b t + d t²` with `0 ≤ d` implies `b² ≤ a d`. -/
private lemma sq_le_mul_of_quad_nonneg {a b d : ℝ} (hd : 0 ≤ d)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * d) : b ^ 2 ≤ a * d := by
  rcases hd.eq_or_lt with hd0 | hdpos
  · by_contra hlt
    push Not at hlt
    rw [← hd0, mul_zero] at hlt
    have hb : b ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have h := hq (-(a + 1) / (2 * b))
    rw [← hd0, mul_zero, add_zero] at h
    have hc : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
    linarith
  · have h := mul_nonneg (hq (-b / d)) hdpos.le
    have hd_ne : d ≠ 0 := hdpos.ne'
    have hs : (a + 2 * (-b / d) * b + (-b / d) ^ 2 * d) * d = a * d - b ^ 2 := by
      field_simp [hd_ne]; ring
    linarith

/-- Operator norm bound for a positive semidefinite symmetric continuous linear operator whose
quadratic form is bounded by `L * ‖v‖ ^ 2`. -/
private lemma opNorm_le_of_isSymmetric_quadratic_bounds {A : E →L[ℝ] E} {L : ℝ} (hL : 0 ≤ L)
    (hsym : ∀ v w : E, ⟪A v, w⟫_ℝ = ⟪A w, v⟫_ℝ)
    (hnn : ∀ v : E, 0 ≤ ⟪A v, v⟫_ℝ)
    (hub : ∀ v : E, ⟪A v, v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    ‖A‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound A hL fun v ↦ ?_
  have hcs : ∀ w : E, ⟪A v, w⟫_ℝ ^ 2 ≤ ⟪A v, v⟫_ℝ * ⟪A w, w⟫_ℝ := fun w ↦
    sq_le_mul_of_quad_nonneg (hnn w) fun t ↦ by
      have h := hnn (v + t • w)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h
      rw [hsym w v] at h
      linarith
  have hsq : (‖A v‖ ^ 2) ^ 2 ≤ (L * ‖v‖ * ‖A v‖) ^ 2 := by
    calc (‖A v‖ ^ 2) ^ 2 = ⟪A v, A v⟫_ℝ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ ≤ ⟪A v, v⟫_ℝ * ⟪A (A v), A v⟫_ℝ := hcs (A v)
      _ ≤ (L * ‖v‖ ^ 2) * (L * ‖A v‖ ^ 2) :=
          mul_le_mul (hub v) (hub (A v)) (hnn (A v)) (by positivity)
      _ = (L * ‖v‖ * ‖A v‖) ^ 2 := by ring
  have h1 : ‖A v‖ ^ 2 ≤ L * ‖v‖ * ‖A v‖ :=
    le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hL (norm_nonneg v)) (norm_nonneg (A v)))
  by_cases hAv : ‖A v‖ = 0
  · rw [hAv]; positivity
  · have hpos : 0 < ‖A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAv)
    nlinarith

/-- If `u : E → ℝ` is `C^2` and `0 ≤ ⟪D(∇ u)(x) v, v⟫ ≤ L ‖v‖²` everywhere, then `∇ u` is
`L`-Lipschitz. -/
private lemma norm_gradient_sub_le_of_hessian_bounds [CompleteSpace E] {u : E → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hu : ContDiff ℝ 2 u)
    (hnn : ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ)
    (hub : ∀ x v : E, ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2) :
    ∀ x y : E, ‖∇ u x - ∇ u y‖ ≤ L * ‖x - y‖ := by
  let dualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_eq : ∇ u = fun z ↦ dualInv (fderiv ℝ u z) := by ext z; rfl
  have hdu_cd : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hgrad_diff : Differentiable ℝ (∇ u) := by
    rw [hgrad_eq]
    exact (dualInv.contDiff.comp hdu_cd).differentiable one_ne_zero
  have hsym : ∀ x v w : E, ⟪fderiv ℝ (∇ u) x v, w⟫_ℝ = ⟪fderiv ℝ (∇ u) x w, v⟫_ℝ := fun x v w ↦ by
    have hfd_grad : HasFDerivAt (∇ u) (dualInv.comp (fderiv ℝ (fderiv ℝ u) x)) x := by
      rw [hgrad_eq]
      exact dualInv.hasFDerivAt.comp x (hdu_cd.differentiable one_ne_zero x).hasFDerivAt
    have hEval : ∀ a b : E, ⟪fderiv ℝ (∇ u) x a, b⟫_ℝ = fderiv ℝ (fderiv ℝ u) x a b := fun a b ↦ by
      rw [hfd_grad.fderiv, ContinuousLinearMap.comp_apply]
      change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ u) x a), b⟫_ℝ = _
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hEval v w, hEval w v]
    exact ((hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w
  have hnorm : ∀ x ∈ Set.univ, ‖fderiv ℝ (∇ u) x‖ ≤ L := fun x _ ↦
    opNorm_le_of_isSymmetric_quadratic_bounds hL (hsym x) (hnn x) (hub x)
  intro x y
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hgrad_diff z) hnorm
    (mem_univ y) (mem_univ x)

/-- Derivative along a line `t ↦ u (x + t • h)` for a differentiable function `u : E → ℝ`. -/
private lemma hasDerivAt_comp_line [CompleteSpace E] {u : E → ℝ} {x h : E} {t : ℝ}
    (hu : DifferentiableAt ℝ u (x + t • h)) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • h)) ⟪∇ u (x + t • h), h⟫_ℝ t := by
  have hEq : (fun s : ℝ ↦ x + s • h) = ⇑(AffineMap.lineMap x (x + h) : ℝ →ᵃ[ℝ] E) := by
    ext s
    simp only [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_add]
    abel
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    rw [hEq]
    simpa using (AffineMap.hasDerivAt_lineMap (a := x) (b := x + h) (x := t))
  have h1 := (hu.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h1

end SymmetricOperatorAndLipschitz

section MomentsAndWithDensity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Pointwise Bochner integral against `ρ.withDensity (ENNReal.ofReal ∘ g)`. -/
private lemma integral_withDensity_ofReal' {ρ : Measure E} {g : E → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    ∫ x, f x ∂(ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, g x • f x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nn x)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Pointwise integrability criterion against `ρ.withDensity (ENNReal.ofReal ∘ g)`. -/
private lemma integrable_withDensity_ofReal_iff' {ρ : Measure E} {g : E → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {f : E → ℝ} :
    Integrable f (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) ↔
      Integrable (fun x ↦ g x * f x) ρ := by
  rw [integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  constructor <;> intro h <;> refine h.congr (ae_of_all _ fun x ↦ ?_)
  · dsimp only; rw [ENNReal.toReal_ofReal (hg_nn x), mul_comm]
  · dsimp only; rw [ENNReal.toReal_ofReal (hg_nn x), mul_comm]

/-- `TauCeti.HasFiniteMoment 2 μ` on a finite-dimensional inner product space implies
`MemLp id 2 μ`. -/
private lemma memLp_id_two_of_hasFiniteMoment {μ : Measure E} [IsFiniteMeasure μ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) : MemLp (id : E → E) 2 μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ2
  obtain ⟨x₀, hx₀⟩ := hμ2
  have hsub : MemLp (fun y : E ↦ y - x₀) 2 μ :=
    hx₀.of_eNorm_le_mul (c := 1) (continuous_id.sub continuous_const).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [eNorm_eq_self, edist_comm, eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul])
  have hadd := hsub.add (memLp_const (c := x₀) (p := 2) (μ := μ))
  convert hadd using 1
  ext y
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Quadratic lower bound `W y ≥ W 0 + ⟪∇ W 0, y⟫ + (β / 2) ‖y‖²` for a `C^2` function with
Hessian bounded below by `β I`. -/
private lemma quadratic_lower_bound_of_hessian_ge {W : E → ℝ} {β : ℝ}
    (hW_cd : ContDiff ℝ 2 W)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ) (y : E) :
    W 0 + ⟪∇ W 0, y⟫_ℝ + (β / 2) * ‖y‖ ^ 2 ≤ W y := by
  have hW_diff : Differentiable ℝ W := hW_cd.differentiable (by norm_num)
  have hgradW_diff : Differentiable ℝ (∇ W) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hW_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num))).differentiable one_ne_zero
  let f : ℝ → ℝ := fun t ↦ W (0 + t • y)
  let g : ℝ → ℝ := fun t ↦ ⟪∇ W (0 + t • y), y⟫_ℝ
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (0 : E) + s • y) y t := fun t ↦ by
    have hEq : (fun s : ℝ ↦ (0 : E) + s • y) = ⇑(AffineMap.lineMap (0 : E) y : ℝ →ᵃ[ℝ] E) := by
      ext s; simp [AffineMap.lineMap_apply_module]
    rw [hEq]
    simpa using (AffineMap.hasDerivAt_lineMap (a := (0 : E)) (b := y) (x := t))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦
    hasDerivAt_comp_line (hW_diff (0 + t • y))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪fderiv ℝ (∇ W) (0 + t • y) y, y⟫_ℝ t := fun t ↦ by
    have h1 := HasFDerivAt.comp_hasDerivAt t (innerSL ℝ y).hasFDerivAt
      ((hgradW_diff (0 + t • y)).hasFDerivAt.comp_hasDerivAt t (hline t))
    simpa only [g, Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
  have hg_mono : Monotone (fun t : ℝ ↦ g t - β * ‖y‖ ^ 2 * t) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g s - β * ‖y‖ ^ 2 * s)
        (⟪fderiv ℝ (∇ W) (0 + t • y) y, y⟫_ℝ - β * ‖y‖ ^ 2) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ β * ‖y‖ ^ 2 * s) (β * ‖y‖ ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (β * ‖y‖ ^ 2)
      exact (hg_deriv t).sub hlin
    refine monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) (fun t ↦ ?_)
    rw [(hd t).deriv]
    linarith [hW_hess (0 + t • y) y]
  let h : ℝ → ℝ := fun t ↦ f t - f 0 - g 0 * t - (β / 2) * ‖y‖ ^ 2 * t ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t - g 0 - β * ‖y‖ ^ 2 * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ f s - f 0) (g t) t := by
      simpa using (hf_deriv t).sub_const (f 0)
    have h2 : HasDerivAt (fun s : ℝ ↦ g 0 * s) (g 0) t := by
      simpa using (hasDerivAt_id t).const_mul (g 0)
    have h3 : HasDerivAt (fun s : ℝ ↦ (β / 2) * ‖y‖ ^ 2 * s ^ 2) (β * ‖y‖ ^ 2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hp.const_mul ((β / 2) * ‖y‖ ^ 2) using 1
      ring
    exact ((h1.sub h2).sub h3)
  have hh_mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
    rw [(hh_deriv t).deriv]
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa using ht)
    have hm := hg_mono ht0
    simp only [mul_zero, sub_zero] at hm
    linarith
  have h01 := hh_mono (le_refl (0 : ℝ)) (by simp : (1 : ℝ) ∈ Ici 0) zero_le_one
  simp only [h, f, g, zero_add, zero_smul, one_smul, mul_zero, zero_pow two_ne_zero, sub_self,
    mul_one, one_pow] at h01
  linarith

/-- Strong log-concavity `∇² W ≥ β I` (`0 < β`) gives finite second and first moments of
`ν(dy) = e^{-W(y)} dy`. -/
private lemma nu_moments_of_hessian_ge {W : E → ℝ} {ν : Measure E} {β : ℝ}
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hW_cd : ContDiff ℝ 2 W) (hβ : 0 < β)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ) :
    Integrable (fun y : E ↦ Real.exp (-W y)) volume ∧
    Integrable (fun y : E ↦ ‖y‖) ν ∧
    MemLp (id : E → E) 2 ν := by
  have hW_meas : Measurable (fun y : E ↦ Real.exp (-W y)) :=
    Real.continuous_exp.measurable.comp hW_cd.continuous.neg.measurable
  have hdom : ∀ y : E, Real.exp (-W y) ≤
      Real.exp (-W 0) * Real.exp (‖∇ W 0‖ * ‖y‖ - (β / 2) * ‖y‖ ^ 2) := fun y ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq := quadratic_lower_bound_of_hessian_ge hW_cd hW_hess y
    have hcs : -⟪∇ W 0, y⟫_ℝ ≤ ‖∇ W 0‖ * ‖y‖ := by
      have h1 := neg_abs_le ⟪∇ W 0, y⟫_ℝ
      have h2 := abs_real_inner_le_norm (∇ W 0) y
      linarith
    linarith
  have hint_pow : ∀ n : ℕ, Integrable (fun y : E ↦ ‖y‖ ^ n * Real.exp (-W y)) volume := fun n ↦ by
    have hm : Continuous (fun y : E ↦ ‖y‖ ^ n * Real.exp (-W y)) :=
      (continuous_norm.pow n).mul (Real.continuous_exp.comp hW_cd.continuous.neg)
    refine ((integrable_norm_pow_mul_exp_gaussian hβ ‖∇ W 0‖ n).const_mul
      (Real.exp (-W 0))).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (hdom y) (pow_nonneg (norm_nonneg y) n)
    linarith
  have h0 : Integrable (fun y : E ↦ Real.exp (-W y)) volume := by
    simpa using hint_pow 0
  have h1 : Integrable (fun y : E ↦ ‖y‖) ν := by
    rw [hν, integrable_withDensity_ofReal_iff' hW_meas (fun _ ↦ (Real.exp_pos _).le)]
    simpa [mul_comm] using hint_pow 1
  have h2_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
    rw [hν, integrable_withDensity_ofReal_iff' hW_meas (fun _ ↦ (Real.exp_pos _).le)]
    simpa [mul_comm] using hint_pow 2
  have h2 : MemLp (id : E → E) 2 ν :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr h2_sq
  exact ⟨h0, h1, h2⟩

/-- Normalizing constants `Z_δ k → 1` and `Z_R k → 1` with a uniform positive lower bound. -/
private lemma regularized_norm_constants_tendsto {V W : E → ℝ}
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume)
    (hW_int : Integrable (fun y : E ↦ Real.exp (-W y)) volume)
    (hV_mass : ∫ x : E, Real.exp (-V x) ∂volume = 1)
    (hW_mass : ∫ y : E, Real.exp (-W y) ∂volume = 1)
    {ε R : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hR_eq : ∀ k, R k = (k : ℝ) + 1)
    (hZδ_pos : ∀ k, 0 < ∫ x : E, Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2)) ∂volume)
    (hZR_pos : ∀ k, 0 < ∫ y in Metric.closedBall (0 : E) (R k), Real.exp (-W y) ∂volume) :
    let Z_δ : ℕ → ℝ := fun k ↦ ∫ x : E, Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2)) ∂volume
    let Z_R : ℕ → ℝ := fun k ↦ ∫ y in Metric.closedBall (0 : E) (R k), Real.exp (-W y) ∂volume
    Tendsto Z_δ atTop (𝓝 1) ∧ Tendsto Z_R atTop (𝓝 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ Z_δ k ∧ c ≤ Z_R k := by
  intro Z_δ Z_R
  have hZδ_tend : Tendsto Z_δ atTop (𝓝 1) := by
    rw [← hV_mass]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (-V x))
      (fun k ↦ (Real.continuous_exp.comp ((hV_cd.continuous.add
        (continuous_const.mul (continuous_norm.pow 2))).neg)).aestronglyMeasurable)
      hV_int (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [hε_pos k, sq_nonneg ‖x‖])
    · have h1 : Tendsto (fun k ↦ -(V x + (ε k / 2) * ‖x‖ ^ 2)) atTop (𝓝 (-V x)) := by
        simpa using (tendsto_const_nhds.add ((hε_tend.div_const 2).mul_const (‖x‖ ^ 2))).neg
      exact (Real.continuous_exp.tendsto _).comp h1
  have hZR_tend : Tendsto Z_R atTop (𝓝 1) := by
    have hZR_eq : ∀ k, Z_R k =
        ∫ y : E, (Metric.closedBall (0 : E) (R k)).indicator
          (fun y ↦ Real.exp (-W y)) y ∂volume :=
      fun k ↦ (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    change Tendsto (fun k ↦ Z_R k) atTop (𝓝 1)
    simp_rw [hZR_eq]
    rw [← hW_mass]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ Real.exp (-W y))
      (fun k ↦ ((Real.continuous_exp.comp hW_cd.continuous.neg).measurable.indicator
        Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
      hW_int (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · by_cases hy : y ∈ Metric.closedBall (0 : E) (R k)
      · simp [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.exp_pos _).le]
      · simp [Set.indicator_of_notMem hy, (Real.exp_pos _).le]
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌊‖y‖⌋₊) fun k hk ↦ ?_
      have hy : y ∈ Metric.closedBall (0 : E) (R k) := by
        rw [Metric.mem_closedBall, dist_zero_right, hR_eq k]
        have h1 : ‖y‖ < (⌊‖y‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖y‖
        have h2 : (⌊‖y‖⌋₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact Set.indicator_of_mem hy _
  have hZ_lower : ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ Z_δ k ∧ c ≤ Z_R k := by
    have hev : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ Z_δ k ∧ (1 / 2 : ℝ) ≤ Z_R k :=
      (hZδ_tend.eventually (Ici_mem_nhds (by norm_num))).and
        (hZR_tend.eventually (Ici_mem_nhds (by norm_num)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let s : Finset ℝ := insert (1 / 2 : ℝ)
      ((Finset.range N).image Z_δ ∪ (Finset.range N).image Z_R)
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    let c : ℝ := s.min' hs_ne
    have hc_pos : 0 < c := by
      rw [Finset.lt_min'_iff]
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · norm_num
      · rcases Finset.mem_union.mp ha' with ha₁ | ha₂
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha₁; exact hZδ_pos k
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha₂; exact hZR_pos k
    refine ⟨c, hc_pos, fun k ↦ ?_⟩
    by_cases hk : k < N
    · exact ⟨Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem Z_δ (Finset.mem_range.mpr hk)))),
        Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem Z_R (Finset.mem_range.mpr hk))))⟩
    · have hc_half : c ≤ 1 / 2 := Finset.min'_le s _ (Finset.mem_insert_self _ _)
      have hge := hN k (not_lt.mp hk)
      exact ⟨le_trans hc_half hge.1, le_trans hc_half hge.2⟩
  exact ⟨hZδ_tend, hZR_tend, hZ_lower⟩

end MomentsAndWithDensity

section CompactnessAndC1Limit

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Recursive builder for Cantor diagonal subsequence extraction. -/
private def diagonalBuild {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)]
    (f : ∀ m, ℕ → X m)
    (hcomp : ∀ m (s : ℕ → ℕ), StrictMono s →
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ y : X m, Tendsto (fun n ↦ f m (s (t n))) atTop (𝓝 y)) :
    ∀ m : ℕ, { p : (ℕ → ℕ) × X m //
      StrictMono p.1 ∧ Tendsto (fun n ↦ f m (p.1 n)) atTop (𝓝 p.2) }
  | 0 =>
    let h := hcomp 0 id strictMono_id
    ⟨(h.choose, h.choose_spec.2.choose), h.choose_spec.1, h.choose_spec.2.choose_spec⟩
  | m + 1 =>
    let prev := diagonalBuild f hcomp m
    let h := hcomp (m + 1) prev.val.1 prev.property.1
    ⟨(prev.val.1 ∘ h.choose, h.choose_spec.2.choose),
      prev.property.1.comp h.choose_spec.1, h.choose_spec.2.choose_spec⟩

/-- Cantor diagonal subsequence extraction for a countable family of sequentially compact spaces. -/
private lemma exists_diagonal_subseq {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)]
    (f : ∀ m, ℕ → X m)
    (hcomp : ∀ m (s : ℕ → ℕ), StrictMono s →
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ y : X m, Tendsto (fun n ↦ f m (s (t n))) atTop (𝓝 y)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, ∃ y : X m, Tendsto (fun n ↦ f m (σ n)) atTop (𝓝 y) := by
  let τ : ℕ → ℕ → ℕ := fun m ↦ (diagonalBuild f hcomp m).val.1
  have hτ_mono : ∀ m, StrictMono (τ m) := fun m ↦ (diagonalBuild f hcomp m).property.1
  have hτ_step : ∀ m, ∃ t : ℕ → ℕ, StrictMono t ∧ τ (m + 1) = τ m ∘ t := fun m ↦
    ⟨(hcomp (m + 1) (diagonalBuild f hcomp m).val.1 (diagonalBuild f hcomp m).property.1).choose,
      (hcomp (m + 1) (diagonalBuild f hcomp m).val.1
          (diagonalBuild f hcomp m).property.1).choose_spec.1,
      rfl⟩
  have hτ_factor : ∀ m d k, ∃ j ≥ k, τ (m + d) k = τ m j := fun m d ↦ by
    induction d with
    | zero => intro k; exact ⟨k, le_rfl, rfl⟩
    | succ d ih =>
      intro k
      obtain ⟨t, ht, hEq⟩ := hτ_step (m + d)
      obtain ⟨j, hj, hEq2⟩ := ih (t k)
      refine ⟨j, le_trans (ht.id_le k) hj, ?_⟩
      rw [show m + (d + 1) = (m + d) + 1 by omega, hEq, Function.comp_apply, hEq2]
  let σ : ℕ → ℕ := fun n ↦ τ n n
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨t, ht, hEq⟩ := hτ_step n
    change τ n n < τ (n + 1) (n + 1)
    rw [hEq, Function.comp_apply]
    exact hτ_mono n (lt_of_le_of_lt (ht.id_le n) (ht (Nat.lt_succ_self n)))
  refine ⟨σ, hσ_mono, fun m ↦ ⟨(diagonalBuild f hcomp m).val.2, ?_⟩⟩
  rw [← tendsto_add_atTop_iff_nat m]
  let j : ℕ → ℕ := fun d ↦ (hτ_factor m d (d + m)).choose
  have hj_ge : ∀ d, d + m ≤ j d := fun d ↦ (hτ_factor m d (d + m)).choose_spec.1
  have hj_eq : ∀ d, σ (d + m) = τ m (j d) := fun d ↦ by
    have h1 := (hτ_factor m d (d + m)).choose_spec.2
    change τ (d + m) (d + m) = τ m (j d)
    have hcomm : d + m = m + d := Nat.add_comm d m
    exact (congrFun (congrArg τ hcomm) (d + m)).trans h1
  have hj_top : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun d ↦ le_trans (Nat.le_add_right d m) (hj_ge d)) tendsto_id
  have hlim : Tendsto (fun d ↦ f m (τ m (j d))) atTop (𝓝 (diagonalBuild f hcomp m).val.2) :=
    (diagonalBuild f hcomp m).property.2.comp hj_top
  exact hlim.congr fun d ↦ by rw [hj_eq d]

/-- From a sequence of `C^1` functions `u_n` with `u_n 0 = 0`, uniformly `L`-Lipschitz gradients
`T_n = ∇ u_n`, and bounded `‖T_n 0‖ ≤ C₀`, extract a strictly increasing subsequence converging
uniformly on every closed ball to a `C^1` function `φ₀` with gradient `T₀` (`∇ φ₀ = T₀`). -/
private lemma exists_c1_subseq_limit {u : ℕ → E → ℝ} {L₀ C₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hC₀ : 0 ≤ C₀)
    (hu_cd : ∀ k, ContDiff ℝ 1 (u k))
    (hu_zero : ∀ k, u k 0 = 0)
    (hgrad_lip : ∀ k x y, ‖∇ (u k) x - ∇ (u k) y‖ ≤ L₀ * ‖x - y‖)
    (hgrad_zero : ∀ k, ‖∇ (u k) 0‖ ≤ C₀) :
    ∃ (σ : ℕ → ℕ) (φ₀ : E → ℝ) (T₀ : E → E),
      StrictMono σ ∧
      Continuous φ₀ ∧
      Continuous T₀ ∧
      (∀ x : E, Tendsto (fun n ↦ u (σ n) x) atTop (𝓝 (φ₀ x))) ∧
      (∀ x : E, Tendsto (fun n ↦ ∇ (u (σ n)) x) atTop (𝓝 (T₀ x))) ∧
      (∀ x : E, HasGradientAt φ₀ (T₀ x) x) := by
  let K : ℕ → Set E := fun m ↦ Metric.closedBall (0 : E) (m + 1 : ℝ)
  have hK_comp : ∀ m, CompactSpace (K m) := fun m ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (m + 1 : ℝ))
  have hgrad_bd : ∀ m k (x : E), x ∈ K m → ‖∇ (u k) x‖ ≤ C₀ + L₀ * (m + 1 : ℝ) := fun m k x hx ↦ by
    have hxR : ‖x‖ ≤ (m + 1 : ℝ) := by simpa [K, dist_zero_right] using Metric.mem_closedBall.mp hx
    calc ‖∇ (u k) x‖ = ‖(∇ (u k) x - ∇ (u k) 0) + ∇ (u k) 0‖ := by abel_nf
      _ ≤ ‖∇ (u k) x - ∇ (u k) 0‖ + ‖∇ (u k) 0‖ := norm_add_le _ _
      _ ≤ L₀ * ‖x - 0‖ + C₀ := add_le_add (hgrad_lip k x 0) (hgrad_zero k)
      _ = L₀ * ‖x‖ + C₀ := by rw [sub_zero]
      _ ≤ C₀ + L₀ * (m + 1 : ℝ) := by nlinarith
  have hu_lip_on : ∀ m k (x y : E), x ∈ K m → y ∈ K m →
      ‖u k x - u k y‖ ≤ (C₀ + L₀ * (m + 1 : ℝ)) * ‖x - y‖ := fun m k x y hx hy ↦ by
    have hnorm_fd : ∀ z ∈ K m, ‖fderiv ℝ (u k) z‖ ≤ C₀ + L₀ * (m + 1 : ℝ) := fun z hz ↦ by
      have hfd := ((hu_cd k).differentiable one_ne_zero z).hasGradientAt.hasFDerivAt.fderiv
      rw [hfd, LinearIsometryEquiv.norm_map]
      exact hgrad_bd m k z hz
    exact (convex_closedBall (0 : E) (m + 1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hu_cd k).differentiable one_ne_zero z) hnorm_fd hy hx
  have hu_bd : ∀ m k (x : E), x ∈ K m →
      ‖u k x‖ ≤ (C₀ + L₀ * (m + 1 : ℝ)) * (m + 1 : ℝ) := fun m k x hx ↦ by
    have h0 : (0 : E) ∈ K m := Metric.mem_closedBall_self (by positivity)
    have hxR : ‖x‖ ≤ (m + 1 : ℝ) := by simpa [K, dist_zero_right] using Metric.mem_closedBall.mp hx
    have h1 := hu_lip_on m k x 0 hx h0
    rw [hu_zero k, sub_zero, sub_zero] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hxR (by positivity))
  let F : ∀ m, ℕ → (K m →ᵇ (ℝ × E)) := fun m k ↦
    let _ := hK_comp m
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K m ↦ (u k x.val, ∇ (u k) x.val),
        ((hu_cd k).continuous.comp continuous_subtypeVal).prodMk
          (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hu_cd k).continuous_fderiv one_ne_zero)).comp continuous_subtypeVal)⟩
  have hcomp : ∀ m (s : ℕ → ℕ), StrictMono s →
      ∃ t : ℕ → ℕ, StrictMono t ∧
        ∃ y : K m →ᵇ (ℝ × E), Tendsto (fun n ↦ F m (s (t n))) atTop (𝓝 y) := fun m s _ ↦ by
    have _ := hK_comp m
    let M : ℝ := max ((C₀ + L₀ * (m + 1 : ℝ)) * (m + 1 : ℝ)) (C₀ + L₀ * (m + 1 : ℝ))
    let Lip : ℝ := max (C₀ + L₀ * (m + 1 : ℝ)) L₀
    have hLip_nn : 0 ≤ Lip := le_trans hL₀ (le_max_right _ _)
    let S : Set (K m →ᵇ (ℝ × E)) :=
      {g | (∀ x : K m, g x ∈ Metric.closedBall (0 : ℝ × E) M) ∧
        (∀ x y : K m, dist (g x) (g y) ≤ Lip * dist x y)}
    have heval_cont : ∀ x : K m, Continuous (fun g : K m →ᵇ (ℝ × E) ↦ g x) := fun x ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
        simpa only [NNReal.coe_one, one_mul] using
          BoundedContinuousFunction.dist_coe_le_dist (f := g₁) (g := g₂) x).continuous
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (⋂ x : K m, {g : K m →ᵇ (ℝ × E) |
          g x ∈ Metric.closedBall (0 : ℝ × E) M}) :=
        isClosed_iInter fun x ↦ Metric.isClosed_closedBall.preimage (heval_cont x)
      have h2 : IsClosed (⋂ x : K m, ⋂ y : K m, {g : K m →ᵇ (ℝ × E) |
          dist (g x) (g y) ≤ Lip * dist x y}) :=
        isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_le ((heval_cont x).dist (heval_cont y)) continuous_const
      have hEq : S = (⋂ x : K m, {g : K m →ᵇ (ℝ × E) | g x ∈ Metric.closedBall (0 : ℝ × E) M}) ∩
          (⋂ x : K m, ⋂ y : K m, {g : K m →ᵇ (ℝ × E) | dist (g x) (g y) ≤ Lip * dist x y}) := by
        ext g; simp [S]
      rw [hEq]
      exact h1.inter h2
    have hS_comp : IsCompact S := by
      refine BoundedContinuousFunction.arzela_ascoli₂
        (Metric.closedBall (0 : ℝ × E) M) (isCompact_closedBall _ _) S hS_closed
        (fun g x hg ↦ hg.1 x) (fun x₁ ↦ ?_)
      rw [Metric.equicontinuousAt_iff_right]
      intro η hη
      refine Metric.mem_nhds_iff.mpr ⟨η / (Lip + 1), div_pos hη (by linarith),
        fun x₂ hx₂ ⟨g, hg⟩ ↦ ?_⟩
      rw [Metric.mem_ball] at hx₂
      calc dist (g x₁) (g x₂) ≤ Lip * dist x₁ x₂ := hg.2 x₁ x₂
        _ = Lip * dist x₂ x₁ := by rw [dist_comm]
        _ ≤ Lip * (η / (Lip + 1)) := mul_le_mul_of_nonneg_left hx₂.le hLip_nn
        _ < (Lip + 1) * (η / (Lip + 1)) := by
            have hpos : 0 < η / (Lip + 1) := div_pos hη (by linarith)
            nlinarith
        _ = η := mul_div_cancel₀ η (by linarith)
    have hmem : ∀ n, F m (s n) ∈ S := fun n ↦ by
      refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (le_trans (hu_bd m (s n) x.val x.property) (le_max_left _ _))
          (le_trans (hgrad_bd m (s n) x.val x.property) (le_max_right _ _))
      · rw [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
        exact max_le
          (le_trans (hu_lip_on m (s n) x.val y.val x.property y.property)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (le_trans (hgrad_lip (s n) x.val y.val)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    obtain ⟨y, _, t, ht, hlim⟩ := hS_comp.isSeqCompact hmem
    exact ⟨t, ht, y, hlim⟩
  obtain ⟨σ, hσ_mono, hlim_all⟩ := exists_diagonal_subseq F hcomp
  let G : ∀ m, K m →ᵇ (ℝ × E) := fun m ↦ (hlim_all m).choose
  have hG_lim : ∀ m, Tendsto (fun n ↦ F m (σ n)) atTop (𝓝 (G m)) :=
    fun m ↦ (hlim_all m).choose_spec
  have hG_pt : ∀ m (x : K m), Tendsto (fun n ↦ (u (σ n) x.val, ∇ (u (σ n)) x.val))
      atTop (𝓝 (G m x)) := fun m x ↦ by
    have hev : Continuous (fun g : K m →ᵇ (ℝ × E) ↦ g x) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
        simpa only [NNReal.coe_one, one_mul] using
          BoundedContinuousFunction.dist_coe_le_dist (f := g₁) (g := g₂) x).continuous
    have h1 : Tendsto (fun n ↦ (F m (σ n)) x) atTop (𝓝 (G m x)) :=
      (hev.tendsto (G m)).comp (hG_lim m)
    exact h1
  let mOf : E → ℕ := fun x ↦ ⌊‖x‖⌋₊
  have hmOf : ∀ x : E, x ∈ K (mOf x) := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one ‖x‖).le
  let φ₀ : E → ℝ := fun x ↦ (G (mOf x) ⟨x, hmOf x⟩).1
  let T₀ : E → E := fun x ↦ (G (mOf x) ⟨x, hmOf x⟩).2
  have hG_eq : ∀ m (x : E) (hx : x ∈ K m), G m ⟨x, hx⟩ = (φ₀ x, T₀ x) := fun m x hx ↦
    tendsto_nhds_unique (hG_pt m ⟨x, hx⟩) (hG_pt (mOf x) ⟨x, hmOf x⟩)
  have hu_tend : ∀ x : E, Tendsto (fun n ↦ u (σ n) x) atTop (𝓝 (φ₀ x)) := fun x ↦
    (continuous_fst.tendsto _).comp (hG_pt (mOf x) ⟨x, hmOf x⟩)
  have hT_tend : ∀ x : E, Tendsto (fun n ↦ ∇ (u (σ n)) x) atTop (𝓝 (T₀ x)) := fun x ↦
    (continuous_snd.tendsto _).comp (hG_pt (mOf x) ⟨x, hmOf x⟩)
  have hpair_cont : Continuous (fun x : E ↦ (φ₀ x, T₀ x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    let m : ℕ := ⌊‖x‖⌋₊ + 1
    have hx_ball : Metric.ball (0 : E) (m + 1 : ℝ) ∈ 𝓝 x := by
      refine Metric.isOpen_ball.mem_nhds ?_
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ < (⌊‖x‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      push_cast [m]
      linarith
    have hcont_on : ContinuousOn (fun z : E ↦ (φ₀ z, T₀ z)) (K m) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (K m).domRestrict (fun z : E ↦ (φ₀ z, T₀ z)) = fun z : K m ↦ G m z :=
        funext fun z ↦ (hG_eq m z.val z.property).symm
      exact hEq ▸ (G m).continuous
    exact hcont_on.continuousAt (Filter.mem_of_superset hx_ball Metric.ball_subset_closedBall)
  have hφ₀_cont : Continuous φ₀ := continuous_fst.comp hpair_cont
  have hT₀_cont : Continuous T₀ := continuous_snd.comp hpair_cont
  have hT₀_lip : ∀ x y : E, ‖T₀ x - T₀ y‖ ≤ L₀ * ‖x - y‖ := fun x y ↦
    le_of_tendsto ((hT_tend x).sub (hT_tend y)).norm
      (Eventually.of_forall fun n ↦ hgrad_lip (σ n) x y)
  have hgrad : ∀ x : E, HasGradientAt φ₀ (T₀ x) x := fun x ↦ by
    have hftc : ∀ h : E, φ₀ (x + h) - φ₀ x = ∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h), h⟫_ℝ := fun h ↦ by
      have hftc_n : ∀ n, u (σ n) (x + h) - u (σ n) x =
          ∫ t in (0 : ℝ)..1, ⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ := fun n ↦ by
        have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ u (σ n) (x + s • h)) ⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ t :=
          fun t _ ↦ hasDerivAt_comp_line ((hu_cd (σ n)).differentiable one_ne_zero (x + t • h))
        have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ) volume 0 1 := by
          have hc : Continuous (fun t : ℝ ↦ ⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ) :=
            (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              ((hu_cd (σ n)).continuous_fderiv one_ne_zero)).comp
              (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
          exact hc.intervalIntegrable 0 1
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm
      let m : ℕ := ⌊‖x‖ + ‖h‖⌋₊
      have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ K m := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖x + t • h‖ ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
          _ = ‖x‖ + |t| * ‖h‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = ‖x‖ + t * ‖h‖ := by rw [abs_of_nonneg ht.1]
          _ ≤ ‖x‖ + 1 * ‖h‖ := by gcongr; exact ht.2
          _ = ‖x‖ + ‖h‖ := by rw [one_mul]
          _ ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have hint_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, ⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ)
          atTop (𝓝 (∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h), h⟫_ℝ)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (bound := fun _ ↦ (C₀ + L₀ * (m + 1 : ℝ)) * ‖h‖)
          (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
          intervalIntegrable_const (ae_of_all _ fun t _ ↦ ?_)
        · exact ((((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hu_cd (σ n)).continuous_fderiv one_ne_zero)).comp
            (continuous_const.add (continuous_id.smul continuous_const))).inner
            continuous_const).aestronglyMeasurable
        · refine ae_of_all _ fun t ht ↦ ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          have hmem := hseg_mem t ⟨ht.1.le, ht.2⟩
          rw [Real.norm_eq_abs]
          calc |⟪∇ (u (σ n)) (x + t • h), h⟫_ℝ|
              ≤ ‖∇ (u (σ n)) (x + t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ ≤ (C₀ + L₀ * (m + 1 : ℝ)) * ‖h‖ :=
                mul_le_mul_of_nonneg_right (hgrad_bd m (σ n) _ hmem) (norm_nonneg h)
        · exact (hT_tend (x + t • h)).inner tendsto_const_nhds
      exact tendsto_nhds_unique ((hu_tend (x + h)).sub (hu_tend x))
        (hint_lim.congr fun n ↦ (hftc_n n).symm)
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.mem_nhds_iff.mpr ⟨c / (L₀ + 1), div_pos hc (by linarith), fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    change ‖φ₀ (x + h) - φ₀ x - InnerProductSpace.toDual ℝ E (T₀ x) h‖ ≤ c * ‖h‖
    have hrem : φ₀ (x + h) - φ₀ x - InnerProductSpace.toDual ℝ E (T₀ x) h =
        ∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ := by
      rw [hftc h, InnerProductSpace.toDual_apply_apply]
      have hc1 : IntervalIntegrable (fun t : ℝ ↦ ⟪T₀ (x + t • h), h⟫_ℝ) volume 0 1 :=
        ((hT₀_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
          continuous_const).intervalIntegrable 0 1
      calc (∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h), h⟫_ℝ) - ⟪T₀ x, h⟫_ℝ
          = (∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h), h⟫_ℝ) - ∫ _ in (0 : ℝ)..1, ⟪T₀ x, h⟫_ℝ := by
              simp
        _ = ∫ t in (0 : ℝ)..1, (⟪T₀ (x + t • h), h⟫_ℝ - ⟪T₀ x, h⟫_ℝ) :=
              (intervalIntegral.integral_sub hc1 intervalIntegrable_const).symm
        _ = ∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ := by
              congr 1; ext t; rw [inner_sub_left]
    rw [hrem]
    have hbd : ‖∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ‖ ≤ L₀ * ‖h‖ ^ 2 := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := L₀ * ‖h‖ ^ 2) (f := fun t ↦ ⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ) fun t ht ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs]
          calc |⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ|
              ≤ ‖T₀ (x + t • h) - T₀ x‖ * ‖h‖ := abs_real_inner_le_norm _ _
            _ ≤ (L₀ * ‖(x + t • h) - x‖) * ‖h‖ :=
                mul_le_mul_of_nonneg_right (hT₀_lip _ _) (norm_nonneg h)
            _ = L₀ * (|t| * ‖h‖) * ‖h‖ := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            _ = L₀ * t * ‖h‖ ^ 2 := by rw [abs_of_nonneg ht.1.le]; ring
            _ ≤ L₀ * 1 * ‖h‖ ^ 2 := by gcongr; exact ht.2
            _ = L₀ * ‖h‖ ^ 2 := by ring
      simpa using h1
    calc ‖∫ t in (0 : ℝ)..1, ⟪T₀ (x + t • h) - T₀ x, h⟫_ℝ‖
        ≤ L₀ * ‖h‖ ^ 2 := hbd
      _ = (L₀ * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          have h1 : L₀ * ‖h‖ ≤ (L₀ + 1) * (c / (L₀ + 1)) := by nlinarith [norm_nonneg h]
          rwa [mul_div_cancel₀ c (by linarith)] at h1
  exact ⟨σ, φ₀, T₀, hσ_mono, hφ₀_cont, hT₀_cont, hu_tend, hT_tend, hgrad⟩

end CompactnessAndC1Limit

section PushforwardAndCoupling

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two probability measures on `E` that assign the same integral to every bounded Lipschitz
function are equal. -/
private lemma measure_eq_of_integral_bounded_lipschitz_eq {μ₁ μ₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (heq : ∀ (g : E → ℝ) (B K : ℝ), 0 ≤ B → 0 ≤ K →
      (∀ y, |g y| ≤ B) → (∀ y₁ y₂, |g y₁ - g y₂| ≤ K * ‖y₁ - y₂‖) →
      ∫ y, g y ∂μ₁ = ∫ y, g y ∂μ₂) :
    μ₁ = μ₂ := by
  have hclosed : ∀ F : Set E, IsClosed F → μ₁ F = μ₂ F := fun F hF ↦ by
    by_cases hne : F.Nonempty
    · let g : ℕ → E → ℝ := fun n y ↦ max 0 (1 - (n + 1 : ℝ) * Metric.infDist y F)
      have hg_bd : ∀ n y, |g n y| ≤ 1 := fun n y ↦ by
        have hnn : 0 ≤ g n y := le_max_left _ _
        have hle1 : g n y ≤ 1 := max_le zero_le_one (by
          have : 0 ≤ (n + 1 : ℝ) * Metric.infDist y F :=
            mul_nonneg (by positivity) Metric.infDist_nonneg
          linarith)
        rw [abs_of_nonneg hnn]; exact hle1
      have hg_lip : ∀ n y₁ y₂, |g n y₁ - g n y₂| ≤ (n + 1 : ℝ) * ‖y₁ - y₂‖ := fun n y₁ y₂ ↦ by
        have h1 : |g n y₁ - g n y₂| ≤ |(1 - (n + 1 : ℝ) * Metric.infDist y₁ F) -
            (1 - (n + 1 : ℝ) * Metric.infDist y₂ F)| := by
          dsimp only [g]
          rw [max_comm 0 _, max_comm 0 _]
          exact abs_max_sub_max_le_abs _ _ (0 : ℝ)
        have hinf : |Metric.infDist y₂ F - Metric.infDist y₁ F| ≤ dist y₂ y₁ := by
          refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
          · linarith [Metric.infDist_le_infDist_add_dist (x := y₂) (y := y₁) (s := F)]
          · rw [dist_comm]
            linarith [Metric.infDist_le_infDist_add_dist (x := y₁) (y := y₂) (s := F)]
        calc |g n y₁ - g n y₂|
            ≤ |(1 - (n + 1 : ℝ) * Metric.infDist y₁ F) -
                (1 - (n + 1 : ℝ) * Metric.infDist y₂ F)| := h1
          _ = (n + 1 : ℝ) * |Metric.infDist y₂ F - Metric.infDist y₁ F| := by
              rw [show (1 - (n + 1 : ℝ) * Metric.infDist y₁ F) -
                  (1 - (n + 1 : ℝ) * Metric.infDist y₂ F) =
                  (n + 1 : ℝ) * (Metric.infDist y₂ F - Metric.infDist y₁ F) by ring,
                abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (n + 1 : ℝ) * dist y₂ y₁ := mul_le_mul_of_nonneg_left hinf (by positivity)
          _ = (n + 1 : ℝ) * ‖y₁ - y₂‖ := by rw [dist_comm, dist_eq_norm]
      have hg_cont : ∀ n, Continuous (g n) := fun n ↦
        continuous_const.max (continuous_const.sub
          (continuous_const.mul (Metric.continuous_infDist_pt F)))
      have hg_tend : ∀ y, Tendsto (fun n ↦ g n y) atTop
          (𝓝 (F.indicator (fun _ ↦ (1 : ℝ)) y)) := fun y ↦ by
        by_cases hy : y ∈ F
        · simp only [Set.indicator_of_mem hy, g, Metric.infDist_zero_of_mem hy, mul_zero,
            sub_zero, max_eq_right zero_le_one]
          exact tendsto_const_nhds
        · simp only [Set.indicator_of_notMem hy]
          have hpos : 0 < Metric.infDist y F := (hF.notMem_iff_infDist_pos hne).mp hy
          refine tendsto_atTop_of_eventually_const (i₀ := ⌈(Metric.infDist y F)⁻¹⌉₊) fun n hn ↦ ?_
          dsimp only [g]
          refine max_eq_left ?_
          have h1 : (Metric.infDist y F)⁻¹ ≤ (n : ℝ) := Nat.le_of_ceil_le hn
          have h2 : 1 ≤ (n + 1 : ℝ) * Metric.infDist y F := by
            have := mul_le_mul_of_nonneg_right h1 hpos.le
            rw [inv_mul_cancel₀ hpos.ne'] at this
            nlinarith
          linarith
      have hlim : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ],
          Tendsto (fun n ↦ ∫ y, g n y ∂ρ) atTop (𝓝 (ρ F).toReal) := fun ρ _ ↦ by
        have h1 : Tendsto (fun n ↦ ∫ y, g n y ∂ρ) atTop
            (𝓝 (∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y ∂ρ)) :=
          tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun n ↦ (hg_cont n).aestronglyMeasurable) (integrable_const 1)
            (fun n ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd n y)
            (ae_of_all _ hg_tend)
        have hind : ∫ y, F.indicator (fun _ ↦ (1 : ℝ)) y ∂ρ = (ρ F).toReal := by
          change ∫ y, F.indicator 1 y ∂ρ = (ρ F).toReal
          rw [integral_indicator_one hF.measurableSet, Measure.real_def]
        rwa [hind] at h1
      have htoReal : (μ₁ F).toReal = (μ₂ F).toReal :=
        tendsto_nhds_unique (hlim μ₁)
          ((hlim μ₂).congr fun n ↦ (heq (g n) 1 (n + 1 : ℝ) zero_le_one (by positivity)
            (hg_bd n) (hg_lip n)).symm)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ F) (measure_ne_top μ₂ F)).mp htoReal
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
  exact MeasureTheory.ext_of_generate_finite {s : Set E | IsClosed s}
    (by rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed hclosed (by simp)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Cauchy--Schwarz inequality for `∫ p * f` when `p ≥ 0` has integral `1`. -/
private lemma integral_mul_le_sqrt_integral_mul_sq {ρ : Measure E} {p f : E → ℝ}
    (hp_nn : ∀ y, 0 ≤ p y)
    (hp_int : Integrable p ρ) (hp_one : ∫ y, p y ∂ρ = 1)
    (hpf_int : Integrable (fun y ↦ p y * f y) ρ)
    (hpf2_int : Integrable (fun y ↦ p y * f y ^ 2) ρ) :
    ∫ y, p y * f y ∂ρ ≤ Real.sqrt (∫ y, p y * f y ^ 2 ∂ρ) := by
  have hsq : (∫ y, p y * f y ∂ρ) ^ 2 ≤ 1 * ∫ y, p y * f y ^ 2 ∂ρ :=
    sq_le_mul_of_quad_nonneg (integral_nonneg fun y ↦ mul_nonneg (hp_nn y) (sq_nonneg _)) fun t ↦ by
      have h0 : 0 ≤ ∫ y, p y * (1 + t * f y) ^ 2 ∂ρ :=
        integral_nonneg fun y ↦ mul_nonneg (hp_nn y) (sq_nonneg _)
      have hEq : (fun y ↦ p y * (1 + t * f y) ^ 2) =
          fun y ↦ (p y + 2 * t * (p y * f y)) + t ^ 2 * (p y * f y ^ 2) := by
        ext y; ring
      have hadd : Integrable (fun y ↦ p y + 2 * t * (p y * f y)) ρ :=
        hp_int.add (hpf_int.const_mul (2 * t))
      rw [hEq, integral_add hadd (hpf2_int.const_mul (t ^ 2)),
        integral_add hp_int (hpf_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, hp_one] at h0
      exact h0
  exact Real.le_sqrt_of_sq_le (by simpa using hsq)

omit [BorelSpace E] in
/-- Uniform trace bound on the conditional second moment `∫ p(x, y) ‖y - T x‖² dν_R`
from the directional conditional-variance identity and upper Hessian bound. -/
private lemma cond_second_moment_le_trace {ν_R : Measure E} {u : E → ℝ} {p : E → E → ℝ}
    {ε L : ℝ} (hε : 0 < ε)
    (hp_sq_int : ∀ x v : E, Integrable (fun y : E ↦ p x y * ⟪y - ∇ u x, v⟫_ℝ ^ 2) ν_R)
    (hhess_int : ∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ = ε⁻¹ * ∫ y : E, p x y * ⟪y - ∇ u x, v⟫_ℝ ^ 2 ∂ν_R)
    (hub : ∀ x v : E, ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2) (x : E) :
    ∫ y : E, p x y * ‖y - ∇ u x‖ ^ 2 ∂ν_R ≤ (Module.finrank ℝ E : ℝ) * ε * L := by
  let b := stdOrthonormalBasis ℝ E
  have hnorm_eq : ∀ y : E, ‖y - ∇ u x‖ ^ 2 = ∑ i, ⟪y - ∇ u x, b i⟫_ℝ ^ 2 := fun y ↦ by
    have h := b.sum_sq_norm_inner_right (y - ∇ u x)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  have hfun_eq : (fun y : E ↦ p x y * ‖y - ∇ u x‖ ^ 2) =
      fun y : E ↦ ∑ i, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2 := by
    ext y; rw [hnorm_eq y, Finset.mul_sum]
  have hsum_int : ∀ (s : Finset (Fin (Module.finrank ℝ E))),
      Integrable (fun y : E ↦ ∑ i ∈ s, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2) ν_R ∧
      ∫ y : E, (∑ i ∈ s, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2) ∂ν_R =
        ∑ i ∈ s, ∫ y : E, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2 ∂ν_R := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hp_sq_int x (b a)).add ih.1,
        by rw [integral_add (hp_sq_int x (b a)) ih.1, ih.2]⟩
  rw [hfun_eq, (hsum_int Finset.univ).2]
  have hterm : ∀ i, ∫ y : E, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2 ∂ν_R ≤ ε * L := fun i ↦ by
    have hi := hhess_int x (b i)
    have hmul : ∫ y : E, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2 ∂ν_R =
        ε * ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ := by
      rw [hi, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    rw [hmul]
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    calc ε * ⟪fderiv ℝ (∇ u) x (b i), b i⟫_ℝ
        ≤ ε * (L * ‖b i‖ ^ 2) := mul_le_mul_of_nonneg_left (hub x (b i)) hε.le
      _ = ε * L := by rw [hbi, one_pow, mul_one]
  calc ∑ i, ∫ y : E, p x y * ⟪y - ∇ u x, b i⟫_ℝ ^ 2 ∂ν_R
      ≤ ∑ _i : Fin (Module.finrank ℝ E), (ε * L) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Module.finrank ℝ E : ℝ) * ε * L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Discrepancy bound between `∫ g dν_R` and `∫ g (∇ u x) dμ_δ` for a bounded `K`-Lipschitz test
function `g` under a Schrödinger coupling density `p(x, y)`. -/
private lemma abs_integral_sub_le_of_schrodinger_coupling
    {μ_δ ν_R : Measure E} [IsProbabilityMeasure μ_δ] [IsProbabilityMeasure ν_R]
    {u : E → ℝ} {p : E → E → ℝ} {ε L R : ℝ}
    (hε : 0 < ε)
    (hp_cont : Continuous (Function.uncurry p))
    (hp_pos : ∀ x y, 0 < p x y)
    (hν_supp : ν_R (Metric.closedBall (0 : E) R)ᶜ = 0)
    (hφ_norm : ∀ x, ∫ y, p x y ∂ν_R = 1)
    (hψ_norm : ∀ y, ∫ x, p x y ∂μ_δ = 1)
    (hu_cd : ContDiff ℝ 1 u)
    (hhess_int : ∀ x v : E,
      ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ = ε⁻¹ * ∫ y : E, p x y * ⟪y - ∇ u x, v⟫_ℝ ^ 2 ∂ν_R)
    (hub : ∀ x v : E, ⟪fderiv ℝ (∇ u) x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    {g : E → ℝ} {B K : ℝ} (hK : 0 ≤ K)
    (hg_bd : ∀ y, |g y| ≤ B) (hg_lip : ∀ y₁ y₂, |g y₁ - g y₂| ≤ K * ‖y₁ - y₂‖) :
    |(∫ y, g y ∂ν_R) - ∫ x, g (∇ u x) ∂μ_δ| ≤
      K * Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) := by
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun y₁ y₂ ↦ by
      rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
      exact hg_lip y₁ y₂).continuous
  have hT_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  have hcont_int_ν : ∀ {f : E → ℝ}, Continuous f → Integrable f ν_R := fun {f} hf ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable M ?_
    have hae : ∀ᵐ y ∂ν_R, y ∈ Metric.closedBall (0 : E) R := by
      rw [ae_iff]
      exact hν_supp
    exact hae.mono fun y hy ↦ hM y hy
  have hp_prod_int : Integrable (Function.uncurry p) (μ_δ.prod ν_R) := by
    refine ⟨hp_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hp_cont.measurable.eNorm.aemeasurable]
    have hinner : ∀ x, ∫⁻ y, ‖p x y‖ₑ ∂ν_R = 1 := fun x ↦ by
      have hp_x : Integrable (fun y ↦ p x y) ν_R :=
        hcont_int_ν (hp_cont.comp (continuous_const.prodMk continuous_id))
      have h1 := ofReal_integral_eq_lintegral_ofReal hp_x (ae_of_all _ fun y ↦ (hp_pos x y).le)
      rw [hφ_norm x, ENNReal.ofReal_one] at h1
      simpa only [Real.eNorm_eq_ofReal (hp_pos x _).le] using h1.symm
    simp [hinner]
  have hpg_prod_int : Integrable (fun z : E × E ↦ p z.1 z.2 * g z.2) (μ_δ.prod ν_R) := by
    refine (hp_prod_int.const_mul B).mono'
      (hp_cont.mul (hg_cont.comp continuous_snd)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_pos z.1 z.2).le, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg_bd z.2) (hp_pos z.1 z.2).le
  have hfub : ∫ x, (∫ y, p x y * g y ∂ν_R) ∂μ_δ = ∫ y, g y ∂ν_R := by
    rw [MeasureTheory.integral_integral_swap hpg_prod_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [integral_mul_const, hψ_norm y, one_mul]
  let err : E → ℝ := fun x ↦ (∫ y, p x y * g y ∂ν_R) - g (∇ u x)
  have herr_bd : ∀ x : E, |err x| ≤ K * Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) := fun x ↦ by
    have hp_x_cont : Continuous (fun y ↦ p x y) :=
      hp_cont.comp (continuous_const.prodMk continuous_id)
    have hpx_int : Integrable (fun y ↦ p x y) ν_R := hcont_int_ν hp_x_cont
    have hpxg_int : Integrable (fun y ↦ p x y * g y) ν_R := hcont_int_ν (hp_x_cont.mul hg_cont)
    have hpxd_int : Integrable (fun y ↦ p x y * ‖y - ∇ u x‖) ν_R :=
      hcont_int_ν (hp_x_cont.mul (continuous_id.sub continuous_const).norm)
    have hpxd2_int : Integrable (fun y ↦ p x y * ‖y - ∇ u x‖ ^ 2) ν_R :=
      hcont_int_ν (hp_x_cont.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hdiff_eq : err x = ∫ y, p x y * (g y - g (∇ u x)) ∂ν_R := by
      calc err x
          = (∫ y, p x y * g y ∂ν_R) - ∫ y, p x y * g (∇ u x) ∂ν_R := by
              dsimp only [err]; rw [integral_mul_const, hφ_norm x, one_mul]
        _ = ∫ y, (p x y * g y - p x y * g (∇ u x)) ∂ν_R :=
              (integral_sub hpxg_int (hpx_int.mul_const _)).symm
        _ = ∫ y, p x y * (g y - g (∇ u x)) ∂ν_R := by
              congr 1; ext y; exact (mul_sub (p x y) (g y) (g (∇ u x))).symm
    rw [hdiff_eq]
    have hcs := integral_mul_le_sqrt_integral_mul_sq (fun y ↦ (hp_pos x y).le)
      hpx_int (hφ_norm x) hpxd_int hpxd2_int
    have htr := cond_second_moment_le_trace hε
      (fun x' v ↦ hcont_int_ν ((hp_cont.comp (continuous_const.prodMk continuous_id)).mul
        (((continuous_id.sub continuous_const).inner continuous_const).pow 2)))
      hhess_int hub x
    have hsqrt_le : Real.sqrt (∫ y, p x y * ‖y - ∇ u x‖ ^ 2 ∂ν_R) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) := Real.sqrt_le_sqrt htr
    calc |∫ y, p x y * (g y - g (∇ u x)) ∂ν_R|
        ≤ ∫ y, |p x y * (g y - g (∇ u x))| ∂ν_R := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y ↦ p x y * (g y - g (∇ u x)))
      _ ≤ ∫ y, K * (p x y * ‖y - ∇ u x‖) ∂ν_R := by
            refine integral_mono
              (hcont_int_ν (hp_x_cont.mul (hg_cont.sub continuous_const)).abs)
              (hpxd_int.const_mul K) fun y ↦ ?_
            rw [abs_mul, abs_of_nonneg (hp_pos x y).le]
            have := mul_le_mul_of_nonneg_left (hg_lip y (∇ u x)) (hp_pos x y).le
            linarith
      _ = K * ∫ y, p x y * ‖y - ∇ u x‖ ∂ν_R := integral_const_mul K _
      _ ≤ K * Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) :=
            mul_le_mul_of_nonneg_left (le_trans hcs hsqrt_le) hK
  have hint1 : Integrable (fun x ↦ ∫ y, p x y * g y ∂ν_R) μ_δ := hpg_prod_int.integral_prod_left
  have hint2 : Integrable (fun x ↦ g (∇ u x)) μ_δ :=
    Integrable.of_bound (hg_cont.comp hT_cont).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd (∇ u x))
  have htot : (∫ y, g y ∂ν_R) - ∫ x, g (∇ u x) ∂μ_δ = ∫ x, err x ∂μ_δ := by
    rw [← hfub, ← integral_sub hint1 hint2]
  rw [htot]
  calc |∫ x, err x ∂μ_δ|
      ≤ ∫ x, |err x| ∂μ_δ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm err
    _ ≤ ∫ _x, K * Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) ∂μ_δ :=
          integral_mono (hint1.sub hint2).abs (integrable_const _) herr_bd
    _ = K * Real.sqrt ((Module.finrank ℝ E : ℝ) * ε * L) := by simp

/-- From a convex `C^1` potential `φ₀` whose gradient pushes `μ` to `ν`, deduce quadratic
Kantorovich optimality and the Aleksandrov Monge--Ampère equation. -/
private lemma brenier_and_mongeAmpere_of_c1_convex_hasLaw {V W φ₀ : E → ℝ} {μ ν : Measure E}
    [IsProbabilityMeasure μ]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_meas : Measurable (fun x : E ↦ Real.exp (-V x)))
    (hW_meas : Measurable (fun y : E ↦ Real.exp (-W y)))
    (hμ_memLp : MemLp (id : E → E) 2 μ) (hν_memLp : MemLp (id : E → E) 2 ν)
    (hφ₀_conv : ConvexOn ℝ Set.univ φ₀) (hφ₀_c1 : ContDiff ℝ 1 φ₀)
    (hHasLaw : HasLaw (∇ φ₀) ν μ) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
    TauCeti.mongeAmpereMeasure volume (fun x ↦ (φ₀ x : EReal)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (W (∇ φ₀ x) - V x)) := by
  let u₀ : E → EReal := fun x ↦ (φ₀ x : EReal)
  have hu₀_conv : Convex ℝ {z : E × ℝ | u₀ z.1 ≤ z.2} := by
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, u₀, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    calc φ₀ (a • x₁ + b • x₂)
        ≤ a * φ₀ x₁ + b * φ₀ x₂ := hφ₀_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
          (mul_le_mul_of_nonneg_left h₂ hb)
  have hu₀_bot : ∀ x, u₀ x ≠ ⊥ := fun x ↦ EReal.coe_ne_bot (φ₀ x)
  have hu₀_toReal : (fun x ↦ (u₀ x).toReal) = φ₀ := funext fun x ↦ EReal.toReal_coe (φ₀ x)
  have hφ₀_diff : Differentiable ℝ φ₀ := hφ₀_c1.differentiable one_ne_zero
  have hT₀_meas : Measurable (∇ φ₀) :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hφ₀_c1.continuous_fderiv one_ne_zero)).measurable
  have hopt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) := by
    have h := TauCeti.isKantorovichOptimalTransportMap_gradient hμ_memLp hν_memLp
      hu₀_conv hu₀_bot
      (ae_of_all _ fun x ↦ ⟨EReal.coe_ne_top (φ₀ x), by rw [hu₀_toReal]; exact hφ₀_diff x⟩)
      (by simpa [hu₀_toReal] using hHasLaw)
    simpa [hu₀_toReal] using h
  have hMA : TauCeti.mongeAmpereMeasure volume u₀ =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (W (∇ φ₀ x) - V x)) := by
    have hg_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp (-W y))) :=
      ENNReal.measurable_ofReal.comp hW_meas
    have hD : ∀ᵐ x ∂μ, x ∈ interior {x : E | u₀ x ≠ ⊤} := by
      have hEq : {x : E | u₀ x ≠ ⊤} = Set.univ := by ext x; simp [u₀]
      rw [hEq, interior_univ]
      exact ae_of_all _ fun _ ↦ mem_univ _
    have hsub : ∀ᵐ x ∂μ, ∇ φ₀ x ∈ TauCeti.subdifferential (innerₗ E) u₀ x :=
      ae_of_all _ fun x ↦ by
        have h := TauCeti.gradient_toReal_mem_subdifferential hu₀_conv hu₀_bot
          (EReal.coe_ne_top (φ₀ x)) (by rw [hu₀_toReal]; exact hφ₀_diff x)
        simpa [hu₀_toReal] using h
    have hMA1 := TauCeti.mongeAmpereMeasure_eq_withDensity_inv_of_convex
      hu₀_conv hu₀_bot hg_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
      (hν ▸ hHasLaw) hD hsub convex_univ (by rw [closure_univ]; exact subset_univ _)
      (ae_of_all _ fun y _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    rw [hMA1, hμ, ← withDensity_mul volume
      (f := fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
      (g := fun x ↦ (ENNReal.ofReal (Real.exp (-W (∇ φ₀ x))))⁻¹)
      (ENNReal.measurable_ofReal.comp hV_meas) ((hg_meas.comp hT₀_meas).inv)]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  exact ⟨hopt, hMA⟩

end PushforwardAndCoupling

section MainTheorem

/-- **Entropic zero-noise limit to a `C^{1,1}` Brenier potential**: let `μ(dx) = e^{-V(x)} dx` and
`ν(dy) = e^{-W(y)} dy` be smooth Borel probability measures on a finite-dimensional real inner
product space `E` such that `∇² V ≤ α I` (`0 < α`), `∇² W ≥ β I` (`0 < β`), and `μ` has finite
second moment. Then there exists a convex `C^1` potential `φ₀ : E → ℝ` whose gradient `∇ φ₀` is
`√(α / β)`-Lipschitz, is a quadratic Kantorovich optimal transport map from `μ` to `ν`, and solves
the Aleksandrov Monge--Ampère equation
`mongeAmpereMeasure volume φ₀ =
  volume.withDensity (fun x ↦ ENNReal.ofReal (exp (W (∇ φ₀ x) - V x)))`. -/
theorem exists_brenierPotential_c11_lipschitz {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ₀ : E → ℝ,
      ConvexOn ℝ Set.univ φ₀ ∧
      ContDiff ℝ 1 φ₀ ∧
      (∀ x y : E, ‖∇ φ₀ x - ∇ φ₀ y‖ ≤ Real.sqrt (α / β) * ‖x - y‖) ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν (∇ φ₀) ∧
      TauCeti.mongeAmpereMeasure volume (fun x ↦ (φ₀ x : EReal)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (W (∇ φ₀ x) - V x)) := by
  -- Step 1: Moments and density integrability for `μ` and `ν`.
  have hμ_memLp : MemLp (id : E → E) 2 μ := memLp_id_two_of_hasFiniteMoment hμ2
  have hμ_norm_int : Integrable (fun x : E ↦ ‖x‖) μ := (hμ_memLp.integrable one_le_two).norm
  have hV_meas : Measurable (fun x : E ↦ Real.exp (-V x)) :=
    Real.continuous_exp.measurable.comp hV_cd.continuous.neg.measurable
  have hW_meas : Measurable (fun y : E ↦ Real.exp (-W y)) :=
    Real.continuous_exp.measurable.comp hW_cd.continuous.neg.measurable
  have hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume := by
    have hi : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
    rw [hμ, integrable_withDensity_ofReal_iff' hV_meas (fun _ ↦ (Real.exp_pos _).le)] at hi
    simpa using hi
  have hV_mass : ∫ x : E, Real.exp (-V x) ∂volume = 1 := by
    have h1 : ∫ _ : E, (1 : ℝ) ∂μ = 1 := by simp
    rw [hμ, integral_withDensity_ofReal' hV_meas (fun _ ↦ (Real.exp_pos _).le)] at h1
    simpa using h1
  obtain ⟨hW_int, hν_norm_int, hν_memLp⟩ :=
    nu_moments_of_hessian_ge hν (hW_cd.of_le (by simp)) hβ hW_hess
  have hW_mass : ∫ y : E, Real.exp (-W y) ∂volume = 1 := by
    have h1 : ∫ _ : E, (1 : ℝ) ∂ν = 1 := by simp
    rw [hν, integral_withDensity_ofReal' hW_meas (fun _ ↦ (Real.exp_pos _).le)] at h1
    simpa using h1
  -- Step 2: Diagonal sequence `(ε_k, δ_k, R_k) = ((k + 1)⁻¹, (k + 1)⁻¹, k + 1)`.
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hR_pos : ∀ k, 0 < R k := fun k ↦ by positivity
  have hε_le_one : ∀ k, ε k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Z_δ : ℕ → ℝ := fun k ↦ ∫ x : E, Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2)) ∂volume
  let μ_k : ℕ → Measure E := fun k ↦
    volume.withDensity fun x ↦
      ENNReal.ofReal ((Z_δ k)⁻¹ * Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2)))
  let Z_R : ℕ → ℝ := fun k ↦ ∫ y in Metric.closedBall (0 : E) (R k), Real.exp (-W y) ∂volume
  let ν_k : ℕ → Measure E := fun k ↦
    (volume.restrict (Metric.closedBall (0 : E) (R k))).withDensity fun y ↦
      ENNReal.ofReal ((Z_R k)⁻¹ * Real.exp (-W y))
  have hball := fun k ↦ exists_schrodingerPotentials_ball_contraction hμ hV_cd hW_cd hα hβ
    (hε_pos k) (hε_pos k) (hR_pos k) hV_hess hW_hess
  have hZδ_pos : ∀ k, 0 < Z_δ k := fun k ↦ (hball k).1
  have hZR_pos : ∀ k, 0 < Z_R k := fun k ↦ (hball k).2.1
  have hμk_prob : ∀ k, IsProbabilityMeasure (μ_k k) := fun k ↦ (hball k).2.2.1
  have hνk_prob : ∀ k, IsProbabilityMeasure (ν_k k) := fun k ↦ (hball k).2.2.2.1
  choose φ ψ hφ_cd hψ_cd _ _ hφ_norm hψ_norm hεφ_grad hεφ_hess_int hεφ_nn hεφ_ub using
    fun k ↦ (hball k).2.2.2.2
  let u : ℕ → E → ℝ := fun k x ↦ ε k * φ k x - ε k * φ k 0
  let p : ℕ → E → E → ℝ := fun k x y ↦ Real.exp (⟪x, y⟫_ℝ / ε k - φ k x - ψ k y)
  have hp_cont : ∀ k, Continuous (Function.uncurry (p k)) := fun k ↦
    Real.continuous_exp.comp ((((continuous_fst.inner continuous_snd).div_const (ε k)).sub
      ((hφ_cd k).continuous.comp continuous_fst)).sub ((hψ_cd k).continuous.comp continuous_snd))
  have hνk_supp : ∀ k, (ν_k k) (Metric.closedBall (0 : E) (R k))ᶜ = 0 := fun k ↦ by
    dsimp only [ν_k]
    rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet.compl,
      Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet.compl]
    simp
  have hu_cd : ∀ k, ContDiff ℝ ∞ (u k) := fun k ↦
    ((contDiff_const (c := ε k)).mul (hφ_cd k)).sub contDiff_const
  have hu_grad_eq : ∀ k, ∇ (u k) = ∇ (fun z ↦ ε k * φ k z) := fun k ↦ funext fun x ↦ by
    have h1 : HasGradientAt (u k) (∇ (fun z ↦ ε k * φ k z) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := (((contDiff_const (c := ε k)).mul (hφ_cd k)).differentiable
        (by simp) x).hasGradientAt.hasFDerivAt
      simpa [u] using hd.sub_const (ε k * φ k 0)
    exact h1.gradient
  have hu_conv : ∀ k, ConvexOn ℝ Set.univ (u k) := fun k ↦ by
    have hcd2 : ContDiff ℝ 2 (u k) := (hu_cd k).of_le (by simp)
    have hgrad_diff : Differentiable ℝ (∇ (u k)) :=
      ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
        (hcd2.fderiv_right (m := (1 : ℕ∞)) (by norm_num))).differentiable one_ne_zero
    exact TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun x _ ↦ hcd2.differentiable (by norm_num) x) (fun x _ ↦ (hgrad_diff x).hasFDerivAt)
      (fun x _ v ↦ by rw [hu_grad_eq k]; exact hεφ_nn k x v)
  let L : ℕ → ℝ := fun k ↦ Real.sqrt ((α + ε k) / β)
  let L₀ : ℝ := Real.sqrt ((α + 1) / β)
  have hL_le : ∀ k, L k ≤ L₀ := fun k ↦
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [hε_le_one k]) hβ.le)
  have hL_tend : Tendsto L atTop (𝓝 (Real.sqrt (α / β))) :=
    (Real.continuous_sqrt.tendsto _).comp
      (by simpa using (tendsto_const_nhds.add hε_tend).div_const β)
  have hu_lip : ∀ k x y, ‖∇ (u k) x - ∇ (u k) y‖ ≤ L k * ‖x - y‖ := fun k ↦
    norm_gradient_sub_le_of_hessian_bounds (Real.sqrt_nonneg _) ((hu_cd k).of_le (by simp))
      (fun x v ↦ by rw [hu_grad_eq k]; exact hεφ_nn k x v)
      (fun x v ↦ by rw [hu_grad_eq k]; exact hεφ_ub k x v)
  -- Step 3: `Z_δ k → 1`, `Z_R k → 1`, and uniform lower bound `cZ > 0`.
  obtain ⟨hZδ_tend, hZR_tend, cZ, hcZ_pos, hcZ_le⟩ :=
    regularized_norm_constants_tendsto hV_cd hW_cd hV_int hW_int hV_mass hW_mass
      hε_pos hε_tend (fun _ ↦ rfl) hZδ_pos hZR_pos
  -- Step 4: Uniform first-moment bounds and `‖∇ (u k) 0‖ ≤ C₀`.
  have hμk_norm_le : ∀ k, Integrable (fun x : E ↦ ‖x‖) (μ_k k) ∧
      ∫ x : E, ‖x‖ ∂(μ_k k) ≤ cZ⁻¹ * ∫ x : E, ‖x‖ ∂μ := fun k ↦ by
    have hV_norm_int : Integrable (fun x : E ↦ Real.exp (-V x) * ‖x‖) volume := by
      rwa [hμ, integrable_withDensity_ofReal_iff' hV_meas
        (fun _ ↦ (Real.exp_pos _).le)] at hμ_norm_int
    let w : E → ℝ := fun x ↦ (Z_δ k)⁻¹ * Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2))
    have hw_meas : Measurable w :=
      measurable_const.mul (Real.continuous_exp.measurable.comp
        ((hV_cd.continuous.add (continuous_const.mul (continuous_norm.pow 2))).neg.measurable))
    have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (inv_pos.mpr (hZδ_pos k)).le (Real.exp_pos _).le
    have hdom_k : ∀ x, w x * ‖x‖ ≤ cZ⁻¹ * (Real.exp (-V x) * ‖x‖) := fun x ↦ by
      have h1 : (Z_δ k)⁻¹ ≤ cZ⁻¹ := inv_anti₀ hcZ_pos (hcZ_le k).1
      have h2 : Real.exp (-(V x + (ε k / 2) * ‖x‖ ^ 2)) ≤ Real.exp (-V x) :=
        Real.exp_le_exp.mpr (by nlinarith [hε_pos k, sq_nonneg ‖x‖])
      calc w x * ‖x‖ ≤ cZ⁻¹ * Real.exp (-V x) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (Real.exp_pos _).le (inv_pos.mpr hcZ_pos).le) (norm_nonneg x)
        _ = cZ⁻¹ * (Real.exp (-V x) * ‖x‖) := by ring
    have hint_vol : Integrable (fun x : E ↦ w x * ‖x‖) volume :=
      (hV_norm_int.const_mul cZ⁻¹).mono'
        (hw_meas.mul continuous_norm.measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x) (norm_nonneg x))]; exact hdom_k x)
    refine ⟨(integrable_withDensity_ofReal_iff' (g := w) hw_meas hw_nn).mpr hint_vol, ?_⟩
    rw [integral_withDensity_ofReal' (g := w) hw_meas hw_nn,
      hμ, integral_withDensity_ofReal' hV_meas (fun _ ↦ (Real.exp_pos _).le)]
    simp only [smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_mono hint_vol (hV_norm_int.const_mul cZ⁻¹) hdom_k
  have hνk_norm_le : ∀ k, Integrable (fun y : E ↦ ‖y‖) (ν_k k) ∧
      ∫ y : E, ‖y‖ ∂(ν_k k) ≤ cZ⁻¹ * ∫ y : E, ‖y‖ ∂ν := fun k ↦ by
    have hW_norm_int : Integrable (fun y : E ↦ Real.exp (-W y) * ‖y‖) volume := by
      rwa [hν, integrable_withDensity_ofReal_iff' hW_meas
        (fun _ ↦ (Real.exp_pos _).le)] at hν_norm_int
    let w : E → ℝ := fun y ↦ (Z_R k)⁻¹ * Real.exp (-W y)
    have hw_meas : Measurable w := measurable_const.mul hW_meas
    have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ mul_nonneg (inv_pos.mpr (hZR_pos k)).le (Real.exp_pos _).le
    have hint_res : Integrable (fun y : E ↦ w y * ‖y‖)
        (volume.restrict (Metric.closedBall (0 : E) (R k))) :=
      ((hW_norm_int.const_mul (Z_R k)⁻¹).congr
        (ae_of_all _ fun y ↦ by dsimp only [w]; ring)).restrict
    refine ⟨(integrable_withDensity_ofReal_iff' (g := w) hw_meas hw_nn).mpr hint_res, ?_⟩
    rw [integral_withDensity_ofReal' (g := w) hw_meas hw_nn,
      hν, integral_withDensity_ofReal' hW_meas (fun _ ↦ (Real.exp_pos _).le)]
    simp only [smul_eq_mul]
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, ← integral_const_mul]
    refine integral_mono
      ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hint_res)
      (hW_norm_int.const_mul cZ⁻¹) fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall (0 : E) (R k)
    · rw [Set.indicator_of_mem hy]
      have h1 : (Z_R k)⁻¹ ≤ cZ⁻¹ := inv_anti₀ hcZ_pos (hcZ_le k).2
      calc w y * ‖y‖ = (Z_R k)⁻¹ * (Real.exp (-W y) * ‖y‖) := by dsimp only [w]; ring
        _ ≤ cZ⁻¹ * (Real.exp (-W y) * ‖y‖) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg y))
    · rw [Set.indicator_of_notMem hy]
      exact mul_nonneg (inv_pos.mpr hcZ_pos).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg y))
  let C₀ : ℝ := cZ⁻¹ * (∫ y : E, ‖y‖ ∂ν) + L₀ * (cZ⁻¹ * ∫ x : E, ‖x‖ ∂μ)
  have hC₀_nn : 0 ≤ C₀ := by
    have : 0 ≤ ∫ y : E, ‖y‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ ∫ x : E, ‖x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have : 0 ≤ L₀ := Real.sqrt_nonneg _
    positivity
  have hgrad_zero_bd : ∀ k, ‖∇ (u k) 0‖ ≤ C₀ := fun k ↦ by
    have _ := hμk_prob k
    have _ := hνk_prob k
    have hT_int : Integrable (fun x : E ↦ ‖∇ (u k) x‖) (μ_k k) := by
      refine ((integrable_const ‖∇ (u k) 0‖).add ((hμk_norm_le k).1.const_mul L₀)).mono'
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (((hu_cd k).of_le (by simp) : ContDiff ℝ 1 (u k)).continuous_fderiv
            one_ne_zero)).norm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hlip : ‖∇ (u k) x - ∇ (u k) 0‖ ≤ L₀ * ‖x‖ := by
        simpa only [sub_zero] using le_trans (hu_lip k x 0)
          (mul_le_mul_of_nonneg_right (hL_le k) (norm_nonneg _))
      have htri : ‖∇ (u k) x‖ ≤ ‖∇ (u k) 0‖ + ‖∇ (u k) x - ∇ (u k) 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (∇ (u k) 0) (∇ (u k) x - ∇ (u k) 0)
      change ‖∇ (u k) x‖ ≤ ‖∇ (u k) 0‖ + L₀ * ‖x‖
      linarith
    have hT_avg_le : ∫ x : E, ‖∇ (u k) x‖ ∂(μ_k k) ≤ ∫ y : E, ‖y‖ ∂(ν_k k) := by
      have hlint : ∫⁻ x : E, ENNReal.ofReal ‖∇ (u k) x‖ ∂(μ_k k) ≤
          ∫⁻ y : E, ENNReal.ofReal ‖y‖ ∂(ν_k k) := by
        have hpt : ∀ x : E, ENNReal.ofReal ‖∇ (u k) x‖ ≤
            ∫⁻ y : E, ENNReal.ofReal (p k x y * ‖y‖) ∂(ν_k k) := fun x ↦ by
          have hcont_y : Continuous (fun y : E ↦ p k x y * ‖y‖) :=
            ((hp_cont k).comp (continuous_const.prodMk continuous_id)).mul continuous_norm
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (R k)).exists_bound_of_continuousOn
            hcont_y.continuousOn
          have hint_y : Integrable (fun y : E ↦ p k x y * ‖y‖) (ν_k k) :=
            Integrable.of_bound hcont_y.aestronglyMeasurable M
              ((ae_iff.mpr (hνk_supp k)).mono fun y hy ↦ hM y hy)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_y
            (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg y))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hu_grad_eq k, hεφ_grad k x]
          calc ‖∫ y, p k x y • y ∂(ν_k k)‖
              ≤ ∫ y, ‖p k x y • y‖ ∂(ν_k k) := norm_integral_le_integral_norm _
            _ = ∫ y, p k x y * ‖y‖ ∂(ν_k k) := integral_congr_ae (ae_of_all _ fun y ↦ by
                dsimp only; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le])
        calc ∫⁻ x : E, ENNReal.ofReal ‖∇ (u k) x‖ ∂(μ_k k)
            ≤ ∫⁻ x : E, (∫⁻ y : E, ENNReal.ofReal (p k x y * ‖y‖) ∂(ν_k k)) ∂(μ_k k) :=
              lintegral_mono hpt
          _ = ∫⁻ y : E, (∫⁻ x : E, ENNReal.ofReal (p k x y * ‖y‖) ∂(μ_k k)) ∂(ν_k k) :=
              lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp
                ((hp_cont k).measurable.mul
                  (continuous_norm.measurable.comp measurable_snd))).aemeasurable
          _ = ∫⁻ y : E, ENNReal.ofReal ‖y‖ ∂(ν_k k) := by
              refine lintegral_congr fun y ↦ ?_
              have hEq : (fun x ↦ ENNReal.ofReal (p k x y * ‖y‖)) =
                  fun x ↦ ENNReal.ofReal (p k x y) * ENNReal.ofReal ‖y‖ :=
                funext fun x ↦ ENNReal.ofReal_mul (Real.exp_pos _).le
              have hm_x : Measurable (fun x : E ↦ ENNReal.ofReal (p k x y)) :=
                ENNReal.measurable_ofReal.comp
                  ((hp_cont k).measurable.comp (measurable_id.prodMk measurable_const))
              rw [hEq, lintegral_mul_const (f := fun x ↦ ENNReal.ofReal (p k x y)) _ hm_x]
              have hp_y_int : Integrable (fun x : E ↦ p k x y) (μ_k k) := by
                by_contra hni
                have h1 := hψ_norm k y
                rw [integral_undef hni] at h1
                norm_num at h1
              have hmass := ofReal_integral_eq_lintegral_ofReal hp_y_int
                (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
              rw [hψ_norm k y, ENNReal.ofReal_one] at hmass
              rw [← hmass, one_mul]
      rw [← ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ fun _ ↦ norm_nonneg _),
        ← ofReal_integral_eq_lintegral_ofReal (hνk_norm_le k).1 (ae_of_all _ fun _ ↦ norm_nonneg _)]
        at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlint
    calc ‖∇ (u k) 0‖ = ∫ _x : E, ‖∇ (u k) 0‖ ∂(μ_k k) := by simp
      _ ≤ ∫ x : E, (‖∇ (u k) x‖ + L₀ * ‖x‖) ∂(μ_k k) := by
          refine integral_mono (integrable_const _) (hT_int.add ((hμk_norm_le k).1.const_mul L₀))
            fun x ↦ ?_
          have hlip : ‖∇ (u k) 0 - ∇ (u k) x‖ ≤ L₀ * ‖x‖ := by
            simpa only [zero_sub, norm_neg] using le_trans (hu_lip k 0 x)
              (mul_le_mul_of_nonneg_right (hL_le k) (norm_nonneg _))
          have htri : ‖∇ (u k) 0‖ ≤ ‖∇ (u k) x‖ + ‖∇ (u k) 0 - ∇ (u k) x‖ := by
            simpa [add_sub_cancel] using norm_add_le (∇ (u k) x) (∇ (u k) 0 - ∇ (u k) x)
          linarith
      _ = (∫ x : E, ‖∇ (u k) x‖ ∂(μ_k k)) + L₀ * ∫ x : E, ‖x‖ ∂(μ_k k) := by
          rw [integral_add hT_int ((hμk_norm_le k).1.const_mul L₀), integral_const_mul]
      _ ≤ (∫ y : E, ‖y‖ ∂(ν_k k)) + L₀ * (cZ⁻¹ * ∫ x : E, ‖x‖ ∂μ) :=
          add_le_add hT_avg_le (mul_le_mul_of_nonneg_left (hμk_norm_le k).2 (Real.sqrt_nonneg _))
      _ ≤ C₀ := by dsimp only [C₀]; linarith [(hνk_norm_le k).2]
  -- Step 5: Extract `C^1` limit `(φ₀, T₀)` via Arzelà--Ascoli + Cantor diagonalization.
  obtain ⟨σ, φ₀, T₀, hσ_mono, _, hT₀_cont, hu_tend, hT_tend, hgrad⟩ :=
    exists_c1_subseq_limit (Real.sqrt_nonneg _) hC₀_nn
      (fun k ↦ (hu_cd k).of_le (by simp)) (fun k ↦ by dsimp only [u]; ring)
      (fun k x y ↦ le_trans (hu_lip k x y) (mul_le_mul_of_nonneg_right (hL_le k) (norm_nonneg _)))
      hgrad_zero_bd
  have hgrad_eq : ∇ φ₀ = T₀ := funext fun x ↦ (hgrad x).gradient
  have hφ₀_c1 : ContDiff ℝ 1 φ₀ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hgrad x).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ φ₀ = fun x ↦ InnerProductSpace.toDual ℝ E (T₀ x) :=
      funext fun x ↦ (hgrad x).hasFDerivAt.fderiv
    rw [hfd_eq]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp hT₀_cont
  have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ le_of_tendsto_of_tendsto (hu_tend (a • x + b • y))
      (((hu_tend x).const_mul a).add ((hu_tend y).const_mul b))
      (Eventually.of_forall fun n ↦ (hu_conv (σ n)).2 (mem_univ x) (mem_univ y) ha hb hab)⟩
  have hφ₀_lip : ∀ x y : E, ‖∇ φ₀ x - ∇ φ₀ y‖ ≤ Real.sqrt (α / β) * ‖x - y‖ := fun x y ↦ by
    rw [hgrad_eq]
    exact le_of_tendsto_of_tendsto ((hT_tend x).sub (hT_tend y)).norm
      ((hL_tend.comp hσ_mono.tendsto_atTop).mul_const ‖x - y‖)
      (Eventually.of_forall fun n ↦ hu_lip (σ n) x y)
  -- Step 6: Pushforward `HasLaw (∇ φ₀) ν μ`.
  have hmap_eq : μ.map (∇ φ₀) = ν := by
    have _ : IsProbabilityMeasure (μ.map (∇ φ₀)) :=
      (Measure.isProbabilityMeasure_map_iff (hgrad_eq ▸ hT₀_cont.measurable.aemeasurable)).mpr
        inferInstance
    refine measure_eq_of_integral_bounded_lipschitz_eq fun g B K hB hK hg_bd hg_lip ↦ ?_
    have hg_cont : Continuous g :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun y₁ y₂ ↦ by
        rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]; exact hg_lip y₁ y₂).continuous
    rw [integral_map (hgrad_eq ▸ hT₀_cont.measurable.aemeasurable) hg_cont.aestronglyMeasurable]
    have hν_g_tend : Tendsto (fun n ↦ ∫ y, g y ∂(ν_k (σ n))) atTop (𝓝 (∫ y, g y ∂ν)) := by
      have hrewrite : ∀ n, ∫ y, g y ∂(ν_k (σ n)) = (Z_R (σ n))⁻¹ *
          ∫ y : E, (Metric.closedBall (0 : E) (R (σ n))).indicator
            (fun y ↦ Real.exp (-W y) * g y) y ∂volume := fun n ↦ by
        dsimp only [ν_k]
        rw [integral_withDensity_ofReal' (g := fun y ↦ (Z_R (σ n))⁻¹ * Real.exp (-W y))
          (measurable_const.mul hW_meas)
          (fun _ ↦ mul_nonneg (inv_pos.mpr (hZR_pos _)).le (Real.exp_pos _).le)]
        simp only [smul_eq_mul, mul_assoc]
        rw [integral_const_mul, ← integral_indicator Metric.isClosed_closedBall.measurableSet]
      simp_rw [hrewrite]
      have hint_lim : Tendsto (fun n ↦ ∫ y : E,
          (Metric.closedBall (0 : E) (R (σ n))).indicator
            (fun y ↦ Real.exp (-W y) * g y) y ∂volume)
          atTop (𝓝 (∫ y : E, Real.exp (-W y) * g y ∂volume)) := by
        refine tendsto_integral_of_dominated_convergence (fun y ↦ B * Real.exp (-W y))
          (fun n ↦ (((Real.continuous_exp.comp hW_cd.continuous.neg).mul
            hg_cont).measurable.indicator
            Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
          (hW_int.const_mul B) (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
        · by_cases hy : y ∈ Metric.closedBall (0 : E) (R (σ n))
          · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.exp_pos _).le, mul_comm B]
            exact mul_le_mul_of_nonneg_left (hg_bd y) (Real.exp_pos _).le
          · rw [Set.indicator_of_notMem hy, norm_zero]
            exact mul_nonneg hB (Real.exp_pos _).le
        · refine tendsto_atTop_of_eventually_const (i₀ := ⌊‖y‖⌋₊) fun n hn ↦ ?_
          have hy : y ∈ Metric.closedBall (0 : E) (R (σ n)) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have h1 : ‖y‖ < (⌊‖y‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖y‖
            have h2 : (⌊‖y‖⌋₊ : ℝ) ≤ (σ n : ℝ) :=
              Nat.cast_le.mpr (le_trans hn (hσ_mono.id_le n))
            dsimp only [R]; linarith
          exact Set.indicator_of_mem hy _
      have h1 := ((hZR_tend.comp hσ_mono.tendsto_atTop).inv₀ one_ne_zero).mul hint_lim
      rw [inv_one, one_mul] at h1
      rw [hν, integral_withDensity_ofReal' hW_meas (fun _ ↦ (Real.exp_pos _).le)]
      simpa only [Function.comp_apply, smul_eq_mul] using h1
    have hμ_g_tend : Tendsto (fun n ↦ ∫ x, g (∇ (u (σ n)) x) ∂(μ_k (σ n)))
        atTop (𝓝 (∫ x, g (∇ φ₀ x) ∂μ)) := by
      have hrewrite : ∀ n, ∫ x, g (∇ (u (σ n)) x) ∂(μ_k (σ n)) = (Z_δ (σ n))⁻¹ *
          ∫ x : E, Real.exp (-(V x + (ε (σ n) / 2) * ‖x‖ ^ 2)) *
            g (∇ (u (σ n)) x) ∂volume := fun n ↦ by
        dsimp only [μ_k]
        rw [integral_withDensity_ofReal'
          (g := fun x ↦ (Z_δ (σ n))⁻¹ * Real.exp (-(V x + (ε (σ n) / 2) * ‖x‖ ^ 2)))
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            ((hV_cd.continuous.add (continuous_const.mul (continuous_norm.pow 2))).neg.measurable)))
          (fun _ ↦ mul_nonneg (inv_pos.mpr (hZδ_pos _)).le (Real.exp_pos _).le)]
        simp only [smul_eq_mul, mul_assoc]
        rw [integral_const_mul]
      simp_rw [hrewrite]
      have hint_lim : Tendsto (fun n ↦ ∫ x : E,
          Real.exp (-(V x + (ε (σ n) / 2) * ‖x‖ ^ 2)) * g (∇ (u (σ n)) x) ∂volume)
          atTop (𝓝 (∫ x : E, Real.exp (-V x) * g (∇ φ₀ x) ∂volume)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ B * Real.exp (-V x))
          (fun n ↦ ((Real.continuous_exp.comp ((hV_cd.continuous.add
            (continuous_const.mul (continuous_norm.pow 2))).neg)).mul
            (hg_cont.comp ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              (((hu_cd (σ n)).of_le (by simp) : ContDiff ℝ 1 (u (σ n))).continuous_fderiv
                one_ne_zero)))).aestronglyMeasurable)
          (hV_int.const_mul B) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm B]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hε_pos (σ n), sq_nonneg ‖x‖]))
            (hg_bd _) (abs_nonneg _) (Real.exp_pos _).le
        · have h1 : Tendsto (fun n ↦ Real.exp (-(V x + (ε (σ n) / 2) * ‖x‖ ^ 2)))
              atTop (𝓝 (Real.exp (-V x))) :=
            (Real.continuous_exp.tendsto _).comp (by
              simpa using (tendsto_const_nhds.add
                (((hε_tend.comp hσ_mono.tendsto_atTop).div_const 2).mul_const (‖x‖ ^ 2))).neg)
          exact h1.mul (by rw [hgrad_eq]; exact (hg_cont.tendsto _).comp (hT_tend x))
      have h1 := ((hZδ_tend.comp hσ_mono.tendsto_atTop).inv₀ one_ne_zero).mul hint_lim
      rw [inv_one, one_mul] at h1
      rw [hμ, integral_withDensity_ofReal' hV_meas (fun _ ↦ (Real.exp_pos _).le)]
      simpa only [Function.comp_apply, smul_eq_mul] using h1
    have hdiff_tend : Tendsto (fun n ↦ (∫ y, g y ∂(ν_k (σ n))) -
        ∫ x, g (∇ (u (σ n)) x) ∂(μ_k (σ n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ K * Real.sqrt ((Module.finrank ℝ E : ℝ) *
          ε (σ n) * L (σ n))) (fun n ↦ ?_) ?_
      · have _ := hμk_prob (σ n)
        have _ := hνk_prob (σ n)
        rw [Real.norm_eq_abs]
        exact abs_integral_sub_le_of_schrodinger_coupling (hε_pos (σ n))
          (hp_cont (σ n)) (fun _ _ ↦ Real.exp_pos _) (hνk_supp (σ n))
          (hφ_norm (σ n)) (hψ_norm (σ n)) ((hu_cd (σ n)).of_le (by simp))
          (fun x v ↦ by rw [hu_grad_eq (σ n)]; exact hεφ_hess_int (σ n) x v)
          (fun x v ↦ by rw [hu_grad_eq (σ n)]; exact hεφ_ub (σ n) x v)
          hK hg_bd hg_lip
      · have h1 : Tendsto (fun n ↦ (Module.finrank ℝ E : ℝ) * ε (σ n) * L (σ n))
            atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds.mul (hε_tend.comp hσ_mono.tendsto_atTop)).mul
            (hL_tend.comp hσ_mono.tendsto_atTop))
        simpa using ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul K
    have hsub0 : (∫ y, g y ∂ν) - (∫ x, g (∇ φ₀ x) ∂μ) = 0 :=
      tendsto_nhds_unique (hν_g_tend.sub hμ_g_tend) hdiff_tend
    linarith
  have hHasLaw : HasLaw (∇ φ₀) ν μ :=
    ⟨hgrad_eq ▸ hT₀_cont.measurable.aemeasurable, hmap_eq⟩
  obtain ⟨hopt, hMA⟩ := brenier_and_mongeAmpere_of_c1_convex_hasLaw hμ hν hV_meas hW_meas
    hμ_memLp hν_memLp hφ₀_conv hφ₀_c1 hHasLaw
  exact ⟨φ₀, hφ₀_conv, hφ₀_c1, hφ₀_lip, hopt, hMA⟩

end MainTheorem

end PaperLib.MeasureTheory
