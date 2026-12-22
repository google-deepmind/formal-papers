/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceFactor

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaled Half-Space Poisson Kernel Symbols, Elliptic ODE, and Decay

This module defines the canonical frequency scale `freqScale`, normalized hemisphere directions,
fixed upper-half-plane contour parameters, and scaled Poisson kernel symbols `poissonKernelSymbol`
for constant-coefficient strongly elliptic operators of order `2m`. It proves smoothness and
differentiation under the contour integral in the normal variable `t`, the homogeneous elliptic
ODE, the exact Dirichlet boundary-trace identities at `t = 0`, and exponential decay estimates.
Everything is proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.poissonContourR₀`, `HigherOrderElliptic.poissonContourC₀`,
  `HigherOrderElliptic.poissonContourCenter`, `HigherOrderElliptic.poissonContourRadius`:
  canonical upper-half-plane contour parameters.
* `HigherOrderElliptic.freqScale`, `HigherOrderElliptic.scaledFreqDir`,
  `HigherOrderElliptic.scaledMuDir`: homogeneous frequency scaling to the unit hemisphere.
* `HigherOrderElliptic.poissonKernelSymbol`, `HigherOrderElliptic.contDiff_poissonKernelSymbol_t`,
  `HigherOrderElliptic.iteratedDeriv_poissonKernelSymbol`,
  `HigherOrderElliptic.poissonKernelSymbol_ode`,
  `HigherOrderElliptic.iteratedDeriv_poissonKernelSymbol_zero`,
  `HigherOrderElliptic.norm_iteratedDeriv_poissonKernelSymbol_le`:
  scaled Poisson kernel symbols and their ODE, trace, and exponential-decay properties.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal Real

section ScaledPoissonKernel

private lemma contDiff_circleMap_real (cc : ℂ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleMap cc R) := by
  have heq : circleMap cc R = fun θ : ℝ ↦ cc + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    funext fun θ ↦ by simp [circleMap]
  rw [heq]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hof : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) :=
    Complex.ofRealCLM.contDiff.of_le le_top
  exact contDiff_const.add <| contDiff_const.mul <| hexp.comp <| hof.mul contDiff_const


/-- Canonical radial root bound `R₀` chosen from `exists_halfSpaceSymbolPoly_root_bounds`. -/
noncomputable def poissonContourR₀ {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) : ℝ :=
  (exists_halfSpaceSymbolPoly_root_bounds hm hc).choose

/-- Canonical imaginary-part margin `c₀` chosen from `exists_halfSpaceSymbolPoly_root_bounds`. -/
noncomputable def poissonContourC₀ {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) : ℝ :=
  (exists_halfSpaceSymbolPoly_root_bounds hm hc).choose_spec.choose

/-- Fixed upper-half-plane contour center for the elliptic symbol `c`. -/
noncomputable def poissonContourCenter {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) : ℂ :=
  upperHalfPlaneCircleCenter (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc)

/-- Fixed upper-half-plane contour radius for the elliptic symbol `c`. -/
noncomputable def poissonContourRadius {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) : ℝ :=
  upperHalfPlaneCircleRadius (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc)

theorem poissonContourCenter_def {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    poissonContourCenter hm c hc =
      upperHalfPlaneCircleCenter (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc) := by rfl

theorem poissonContourRadius_def {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    poissonContourRadius hm c hc =
      upperHalfPlaneCircleRadius (poissonContourR₀ hm c hc) (poissonContourC₀ hm c hc) := by rfl

/-- Positivity of the canonical imaginary-part root margin `poissonContourC₀`. -/
theorem poissonContourC₀_pos {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    0 < poissonContourC₀ hm c hc :=
  (exists_halfSpaceSymbolPoly_root_bounds hm hc).choose_spec.choose_spec.1

/-- Positivity of the fixed upper-half-plane contour radius `poissonContourRadius`. -/
theorem poissonContourRadius_pos {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    0 < poissonContourRadius hm c hc :=
  upperHalfPlaneCircleRadius_pos (poissonContourC₀_pos hm hc)

/-- Uniform root bounds witnessed by `poissonContourR₀` and `poissonContourC₀`. -/
theorem poissonContour_root_bounds {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α)) :
    ∀ (η : EuclideanSpace ℝ (Fin d)) (μ : ℝ),
      ‖η‖ ^ 2 + μ ^ 2 = 1 → 0 ≤ μ →
      ∀ τ : ℂ, (halfSpaceSymbolPoly m c η μ).eval τ = 0 →
        ‖τ‖ ≤ poissonContourR₀ hm c hc ∧ poissonContourC₀ hm c hc ≤ |τ.im| :=
  (exists_halfSpaceSymbolPoly_root_bounds hm hc).choose_spec.choose_spec.2.2

/-- Frequency scale `ρ(ξ', μ) = √(‖2π ξ'‖² + μ²)`. -/
noncomputable def freqScale {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  Real.sqrt (‖(2 * Real.pi) • ξ'‖ ^ 2 + μ ^ 2)

theorem freqScale_def {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    freqScale ξ' μ = Real.sqrt (‖(2 * Real.pi) • ξ'‖ ^ 2 + μ ^ 2) := by rfl

/-- Normalized tangential frequency direction `η̂ = ρ(ξ', μ)⁻¹ (2π ξ')`. -/
noncomputable def scaledFreqDir {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (freqScale ξ' μ)⁻¹ • ((2 * Real.pi) • ξ')

theorem scaledFreqDir_def {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    scaledFreqDir ξ' μ = (freqScale ξ' μ)⁻¹ • ((2 * Real.pi) • ξ') := by rfl

/-- Normalized spectral parameter `μ̂ = ρ(ξ', μ)⁻¹ μ`. -/
noncomputable def scaledMuDir {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : ℝ :=
  (freqScale ξ' μ)⁻¹ * μ

theorem scaledMuDir_def {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    scaledMuDir ξ' μ = (freqScale ξ' μ)⁻¹ * μ := by rfl

@[simp]
theorem freqScale_zero_zero {d : ℕ} : freqScale (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  simp [freqScale]

@[simp]
theorem scaledFreqDir_zero {d : ℕ} (μ : ℝ) :
    scaledFreqDir (0 : EuclideanSpace ℝ (Fin d)) μ = 0 := by
  simp [scaledFreqDir]

@[simp]
theorem scaledMuDir_zero {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) :
    scaledMuDir ξ' 0 = 0 := by
  simp [scaledMuDir]

theorem freqScale_pos_of_pos {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) :
    0 < freqScale ξ' μ :=
  Real.sqrt_pos.2 (by positivity)

theorem freqScale_sq {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    (freqScale ξ' μ) ^ 2 = ‖(2 * Real.pi) • ξ'‖ ^ 2 + μ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_sq_scaledFreqDir_add_scaledMuDir_sq {d : ℕ} {ξ' : EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} (hρ : 0 < freqScale ξ' μ) :
    ‖scaledFreqDir ξ' μ‖ ^ 2 + (scaledMuDir ξ' μ) ^ 2 = 1 := by
  rw [scaledFreqDir_def, scaledMuDir_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
    mul_pow, mul_pow, ← mul_add, ← freqScale_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hρ.ne')]

theorem scaledMuDir_nonneg {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ scaledMuDir ξ' μ :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hμ

theorem le_freqScale_of_nonneg {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ≤ freqScale ξ' μ := by
  rw [freqScale_def]
  calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ).symm
    _ ≤ Real.sqrt (‖(2 * Real.pi) • ξ'‖ ^ 2 + μ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem two_pi_mul_norm_le_freqScale {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    2 * Real.pi * ‖ξ'‖ ≤ freqScale ξ' μ := by
  rw [freqScale_def]
  have h1 : ‖(2 * Real.pi) • ξ'‖ = 2 * Real.pi * ‖ξ'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 2 * Real.pi * ‖ξ'‖ = Real.sqrt (‖(2 * Real.pi) • ξ'‖ ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _), h1]
    _ ≤ Real.sqrt (‖(2 * Real.pi) • ξ'‖ ^ 2 + μ ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_le_freqScale {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    ‖ξ'‖ ≤ freqScale ξ' μ :=
  (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.two_le_pi])).trans
    (two_pi_mul_norm_le_freqScale ξ' μ)

/-- Positive homogeneity of `freqScale` under positive radial scaling. -/
theorem freqScale_smul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    freqScale (r • ξ') (r * μ) = r * freqScale ξ' μ := by
  rw [freqScale_def, freqScale_def, smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- Scale invariance of `scaledFreqDir` under positive radial scaling. -/
theorem scaledFreqDir_smul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    scaledFreqDir (r • ξ') (r * μ) = scaledFreqDir ξ' μ := by
  rw [scaledFreqDir_def, scaledFreqDir_def, freqScale_smul hr, mul_inv, smul_comm (2 * Real.pi) r,
    smul_smul, smul_smul, smul_smul]
  congr 1; field_simp [hr.ne']

/-- Scale invariance of `scaledMuDir` under positive radial scaling. -/
theorem scaledMuDir_smul {d : ℕ} {r : ℝ} (hr : 0 < r)
    (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    scaledMuDir (r • ξ') (r * μ) = scaledMuDir ξ' μ := by
  rw [scaledMuDir_def, scaledMuDir_def, freqScale_smul hr, mul_inv]
  field_simp [hr.ne']

/-- Scaled half-space Poisson kernel symbol `P_j(ξ', μ, t)` defined via contour integration around
the upper-half-plane roots of `halfSpaceSymbolPoly`. -/
noncomputable def poissonKernelSymbol {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (j : Fin m) (t : ℝ) : ℂ :=
  let ρ := freqScale ξ' μ
  let η := scaledFreqDir ξ' μ
  let μh := scaledMuDir ξ' μ
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ z in C(poissonContourCenter hm c hc, poissonContourRadius hm c hc),
      Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
        (dualPoly m c η μh j).eval z /
        ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z)

theorem poissonKernelSymbol_def {d m : ℕ} (hm : 1 ≤ m) (c : MultiIndex (d + 1) → ℂ)
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) (μ : ℝ) (j : Fin m) (t : ℝ) :
    poissonKernelSymbol hm c hc ξ' μ j t =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(poissonContourCenter hm c hc, poissonContourRadius hm c hc),
          Complex.exp (Complex.I * ((t * freqScale ξ' μ : ℝ) : ℂ) * z) *
            (dualPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ) j).eval z /
            ((freqScale ξ' μ : ℂ) ^ (j : ℕ) *
              (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).eval z) := by rfl

private lemma plusFactorPoly_eval_ne_zero_on_poissonContour {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {η : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hS : ‖η‖ ^ 2 + μ ^ 2 = 1) (hμ : 0 ≤ μ)
    {z : ℂ} (hz : z ∈ Metric.sphere (poissonContourCenter hm c hc)
      (poissonContourRadius hm c hc)) :
    (plusFactorPoly m c η μ).eval z ≠ 0 := by
  intro h0
  rw [poissonContourCenter, poissonContourRadius] at hz
  have hmem := (Polynomial.mem_roots (plusFactorPoly_monic m c η μ).ne_zero).2 h0
  rw [plusFactorPoly_roots, Multiset.mem_filter] at hmem
  have ⟨hnr, him_abs⟩ := poissonContour_root_bounds hm hc η μ hS hμ z
    ((Polynomial.mem_roots (halfSpaceSymbolPoly_ne_zero hm hc η μ)).1 hmem.1)
  have hball := mem_upperHalfPlaneBall_of_bounds (poissonContourC₀_pos hm hc) hnr
    (by rwa [abs_of_pos hmem.2] at him_abs)
  linarith [Metric.mem_ball.1 hball, Metric.mem_sphere.1 hz]

/-- `t ↦ poissonKernelSymbol hm c hc ξ' μ j t` is smooth (`C^∞`) on `ℝ` for every `μ > 0`. -/
theorem contDiff_poissonKernelSymbol_t {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (j : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (poissonKernelSymbol hm c hc ξ' μ j) := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos (poissonContourC₀_pos hm hc)
  have hρ : 0 < freqScale ξ' μ := freqScale_pos_of_pos ξ' hμ
  set η := scaledFreqDir ξ' μ
  set μh := scaledMuDir ξ' μ
  have hS : ‖η‖ ^ 2 + μh ^ 2 = 1 := norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ
  have hμh : 0 ≤ μh := scaledMuDir_nonneg ξ' hμ.le
  let F : ℝ → ℝ → ℂ := fun t θ ↦
    (circleMap 0 R θ * Complex.I) *
      (Complex.exp (Complex.I * ((t * freqScale ξ' μ : ℝ) : ℂ) * circleMap cc R θ) *
        (dualPoly m c η μh j).eval (circleMap cc R θ) /
        ((freqScale ξ' μ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval (circleMap cc R θ)))
  have heq : poissonKernelSymbol hm c hc ξ' μ j =
      fun t ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F t θ :=
    funext fun t ↦ by simp only [poissonKernelSymbol_def, circleIntegral, F, deriv_circleMap,
      smul_eq_mul, cc, R, η, μh]
  rw [heq]
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    ((contDiff_id : ContDiff ℂ (⊤ : ℕ∞) id).cexp).restrict_scalars ℝ
  have hcm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ circleMap cc R q.2) :=
    (contDiff_circleMap_real cc R).comp contDiff_snd
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z⁻¹) ({(0 : ℂ)}ᶜ : Set ℂ) :=
    ((contDiffOn_id : ContDiffOn ℂ (⊤ : ℕ∞) id ({(0 : ℂ)}ᶜ : Set ℂ)).inv
      fun _ hz ↦ Set.mem_compl_singleton_iff.1 hz).restrict_scalars ℝ
  have hpoly_cd : ∀ Q : Polynomial ℂ,
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ Q.eval (circleMap cc R q.2)) :=
    fun Q ↦ by
      have hQ : (fun q : ℝ × ℝ ↦ Q.eval (circleMap cc R q.2)) =
          fun q ↦ ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r * (circleMap cc R q.2) ^ r :=
        funext fun q ↦ by rw [Polynomial.eval_eq_sum_range]
      rw [hQ]
      exact ContDiff.sum fun r _ ↦ contDiff_const.mul (hcm.pow r)
  have hden_ne : ∀ q : ℝ × ℝ, (freqScale ξ' μ : ℂ) ^ (j : ℕ) *
      (plusFactorPoly m c η μh).eval (circleMap cc R q.2) ≠ 0 := fun q ↦
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne'))
      (plusFactorPoly_eval_ne_zero_on_poissonContour hm hc hS hμh
        (circleMap_mem_sphere cc hR.le q.2))
  have hden_inv : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
      ((freqScale ξ' μ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval (circleMap cc R q.2))⁻¹) :=
    hinv_cd.comp_contDiff (contDiff_const.mul (hpoly_cd _)) fun q ↦
      Set.mem_compl_singleton_iff.2 (hden_ne q)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦
      Complex.I * ((q.1 * freqScale ξ' μ : ℝ) : ℂ) * circleMap cc R q.2) :=
    (contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp
      (contDiff_fst.mul contDiff_const))).mul hcm
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    have hdiv : Function.uncurry F = fun q : ℝ × ℝ ↦
        (circleMap 0 R q.2 * Complex.I) *
          (Complex.exp (Complex.I * ((q.1 * freqScale ξ' μ : ℝ) : ℂ) * circleMap cc R q.2) *
            (dualPoly m c η μh j).eval (circleMap cc R q.2) *
            ((freqScale ξ' μ : ℂ) ^ (j : ℕ) *
              (plusFactorPoly m c η μh).eval (circleMap cc R q.2))⁻¹) :=
      funext fun q ↦ by simp only [Function.uncurry, F, div_eq_mul_inv]
    rw [hdiv]
    exact (((contDiff_circleMap_real 0 R).comp contDiff_snd).mul contDiff_const).mul
      (((hexp.comp harg).mul (hpoly_cd _)).mul hden_inv)
  exact contDiff_const.mul (ContDiff.parametric_intervalIntegral hF_cd)

/-- Differentiating `poissonKernelSymbol` `k` times in `t` brings down `(i ρ z)^k` inside the
contour integral. -/
theorem iteratedDeriv_poissonKernelSymbol {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (poissonKernelSymbol hm c hc ξ' μ j) t =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ z in C(poissonContourCenter hm c hc, poissonContourRadius hm c hc),
          (Complex.I * (freqScale ξ' μ : ℂ) * z) ^ k *
            Complex.exp (Complex.I * ((t * freqScale ξ' μ : ℝ) : ℂ) * z) *
            (dualPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ) j).eval z /
            ((freqScale ξ' μ : ℂ) ^ (j : ℕ) *
              (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).eval z) := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos (poissonContourC₀_pos hm hc)
  set ρ := freqScale ξ' μ
  have hρ : 0 < ρ := freqScale_pos_of_pos ξ' hμ
  set η := scaledFreqDir ξ' μ
  set μh := scaledMuDir ξ' μ
  have hS : ‖η‖ ^ 2 + μh ^ 2 = 1 := norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ
  have hμh : 0 ≤ μh := scaledMuDir_nonneg ξ' hμ.le
  have hnoP : ∀ z ∈ Metric.sphere cc R, (plusFactorPoly m c η μh).eval z ≠ 0 := fun z hz ↦
    plusFactorPoly_eval_ne_zero_on_poissonContour hm hc hS hμh hz
  let base : ℝ → ℂ := fun θ ↦
    (circleMap 0 R θ * Complex.I) * (dualPoly m c η μh j).eval (circleMap cc R θ) /
      ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval (circleMap cc R θ))
  have hbase_cont : Continuous base := by
    refine (((continuous_circleMap 0 R).mul continuous_const).mul
      ((dualPoly m c η μh j).continuous.comp (continuous_circleMap cc R))).div
      (continuous_const.mul ((plusFactorPoly m c η μh).continuous.comp (continuous_circleMap cc R)))
      fun θ ↦ mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne'))
        (hnoP _ (circleMap_mem_sphere cc hR.le θ))
  suffices hgen : ∀ n : ℕ, iteratedDeriv n (poissonKernelSymbol hm c hc ξ' μ j) = fun s : ℝ ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ n *
          Complex.exp (Complex.I * ((s * ρ : ℝ) : ℂ) * circleMap cc R θ) * base θ by
    rw [hgen k]
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, base, cc, R, ρ, η, μh]
    exact congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ·)
      (intervalIntegral.integral_congr fun θ _ ↦ by ring)
  intro n
  induction n with
  | zero =>
    funext s
    rw [iteratedDeriv_zero, poissonKernelSymbol_def]
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, base, pow_zero, one_mul,
      cc, R, ρ, η, μh]
    exact congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ·)
      (intervalIntegral.integral_congr fun θ _ ↦ by ring)
  | succ n ih =>
    funext s
    rw [iteratedDeriv_succ, ih]
    let F : ℝ → ℝ → ℂ := fun u θ ↦
      (Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ n *
        Complex.exp (Complex.I * ((u * ρ : ℝ) : ℂ) * circleMap cc R θ) * base θ
    let F' : ℝ → ℝ → ℂ := fun u θ ↦
      (Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ (n + 1) *
        Complex.exp (Complex.I * ((u * ρ : ℝ) : ℂ) * circleMap cc R θ) * base θ
    have hF_cont : Continuous F.uncurry := by
      have : F.uncurry = fun q : ℝ × ℝ ↦ (Complex.I * (ρ : ℂ) * circleMap cc R q.2) ^ n *
          Complex.exp (Complex.I * ((q.1 * ρ : ℝ) : ℂ) * circleMap cc R q.2) * base q.2 := rfl
      rw [this]; fun_prop
    have hF'_cont : Continuous F'.uncurry := by
      have : F'.uncurry = fun q : ℝ × ℝ ↦ (Complex.I * (ρ : ℂ) * circleMap cc R q.2) ^ (n + 1) *
          Complex.exp (Complex.I * ((q.1 * ρ : ℝ) : ℂ) * circleMap cc R q.2) * base q.2 := rfl
      rw [this]; fun_prop
    obtain ⟨M, hM⟩ := ((isCompact_closedBall s 1).prod isCompact_uIcc).exists_bound_of_continuousOn
      hF'_cont.continuousOn
    have hderiv_int : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F u θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F' s θ) s := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (Metric.ball_mem_nhds s one_pos)
        (Filter.Eventually.of_forall fun u ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ hθ u hu ↦
          hM (u, θ) ⟨Metric.ball_subset_closedBall hu, Set.uIoc_subset_uIcc hθ⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun θ _ u _ ↦ ?_)).2
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((u * ρ : ℝ) : ℂ) * circleMap cc R θ)
          (Complex.I * (ρ : ℂ) * circleMap cc R θ) u := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have h2 := ((h1.mul_const (ρ : ℂ)).const_mul Complex.I).mul_const (circleMap cc R θ)
        simpa [Complex.ofReal_mul] using h2
      have h3 :=
        (hlin.cexp.const_mul ((Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ n)).mul_const (base θ)
      have hder_eq : (Complex.I * (ρ : ℂ) * circleMap cc R θ) ^ n *
          (Complex.exp (Complex.I * ((u * ρ : ℝ) : ℂ) * circleMap cc R θ) *
            (Complex.I * (ρ : ℂ) * circleMap cc R θ)) * base θ = F' u θ := by
        dsimp only [F']; ring
      exact hder_eq ▸ h3
    exact (hderiv_int.const_mul _).deriv

private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {s : Set α} {t : Finset ι} {f : ι → α → β}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegrable_finset_sum {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} {cc : ℂ}
    {R : ℝ} (hf : ∀ i ∈ t, CircleIntegrable (f i) cc R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ t, f i z) cc R := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [CircleIntegrable]
  | insert a t ha ih =>
    have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} {cc : ℂ} {R : ℝ}
    (hf : ∀ i ∈ t, CircleIntegrable (f i) cc R) :
    ∮ z in C(cc, R), ∑ i ∈ t, f i z = ∑ i ∈ t, ∮ z in C(cc, R), f i z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a t ha ih =>
    have hsum := circleIntegrable_finset_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add (hf a (Finset.mem_insert_self a t)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- The scaled Poisson kernel symbol satisfies the constant-coefficient elliptic ODE in `t`. -/
theorem poissonKernelSymbol_ode {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) (j : Fin m) (t : ℝ) :
    (-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
          iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t +
      (μ : ℂ) ^ (2 * m) * poissonKernelSymbol hm c hc ξ' μ j t = 0 := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos (poissonContourC₀_pos hm hc)
  set ρ := freqScale ξ' μ
  have hρ : 0 < ρ := freqScale_pos_of_pos ξ' hμ
  set η := scaledFreqDir ξ' μ
  set μh := scaledMuDir ξ' μ
  have hS : ‖η‖ ^ 2 + μh ^ 2 = 1 := norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ
  have hμh : 0 ≤ μh := scaledMuDir_nonneg ξ' hμ.le
  have hnoP : ∀ z ∈ Metric.sphere cc R, (plusFactorPoly m c η μh).eval z ≠ 0 := fun z hz ↦
    plusFactorPoly_eval_ne_zero_on_poissonContour hm hc hS hμh hz
  let K : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) * (dualPoly m c η μh j).eval z /
      ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z)
  have hK_cont : ContinuousOn K (Metric.sphere cc R) :=
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (dualPoly m c η μh j).continuous).continuousOn.div
      (continuousOn_const.mul (plusFactorPoly m c η μh).continuous.continuousOn)
      fun z hz ↦ mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')) (hnoP z hz)
  have hterm : ∀ α ∈ multiIndicesEq (d + 1) (2 * m),
      (-1 : ℂ) ^ m * (c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
        iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(cc, R),
        (ρ : ℂ) ^ (2 * m) * (c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
          z ^ (α (Fin.last d))) * K z := by
    intro α hα
    have hdeg : (∑ i : Fin d, α i.castSucc) + α (Fin.last d) = 2 * m := by
      have h := mem_multiIndicesEq.1 hα
      simpa only [MultiIndex.degree_def, Fin.sum_univ_castSucc] using h
    rw [iteratedDeriv_poissonKernelSymbol hm hc ξ' hμ j (α (Fin.last d)) t, ← mul_assoc,
      mul_left_comm _ (2 * Real.pi * Complex.I : ℂ)⁻¹]
    congr 1; rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    have hprod_eq : (2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) =
        (ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_pow, ← mul_pow]; congr 1
      have hρc : (freqScale ξ' μ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (freqScale_pos_of_pos ξ' hμ).ne'
      simp only [η, scaledFreqDir_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat, ρ]
      field_simp [hρc]
    have hI_pow : (-1 : ℂ) ^ m * (Complex.I ^ (∑ i : Fin d, α i.castSucc) *
        Complex.I ^ (α (Fin.last d))) = 1 := by
      rw [← pow_add, hdeg, pow_mul, Complex.I_sq, ← mul_pow]; norm_num
    have hρ_pow : (ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (ρ : ℂ) ^ (α (Fin.last d)) =
        (ρ : ℂ) ^ (2 * m) := by rw [← pow_add, hdeg]
    have h1 : (-1 : ℂ) ^ m * (c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
        (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) * (Complex.I * (ρ : ℂ) * z) ^ (α (Fin.last d))) =
        (ρ : ℂ) ^ (2 * m) * (c α * (∏ i : Fin d,
          (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d))) := by
      have hp1 : (2 * Real.pi * Complex.I : ℂ) ^ (∑ i : Fin d, α i.castSucc) =
          (2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
            Complex.I ^ (∑ i : Fin d, α i.castSucc) := mul_pow _ _ _
      have hp2 : (Complex.I * (ρ : ℂ) * z) ^ (α (Fin.last d)) =
          Complex.I ^ (α (Fin.last d)) * (ρ : ℂ) ^ (α (Fin.last d)) * z ^ (α (Fin.last d)) := by
        rw [mul_pow, mul_pow]
      rw [hp1, hp2]
      calc (-1 : ℂ) ^ m * (c α * ((2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
              Complex.I ^ (∑ i : Fin d, α i.castSucc)) * (∏ i : Fin d,
                (ξ' i : ℂ) ^ (α i.castSucc)) *
              (Complex.I ^ (α (Fin.last d)) * (ρ : ℂ) ^ (α (Fin.last d)) * z ^ (α (Fin.last d))))
          = ((-1 : ℂ) ^ m * (Complex.I ^ (∑ i : Fin d,
            α i.castSucc) * Complex.I ^ (α (Fin.last d)))) *
              c α * ((2 * Real.pi : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
                (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))) *
              (ρ : ℂ) ^ (α (Fin.last d)) * z ^ (α (Fin.last d)) := by ring
        _ = 1 * c α * ((ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) *
              (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc))) *
              (ρ : ℂ) ^ (α (Fin.last d)) * z ^ (α (Fin.last d)) := by rw [hI_pow, hprod_eq]
        _ = ((ρ : ℂ) ^ (∑ i : Fin d, α i.castSucc) * (ρ : ℂ) ^ (α (Fin.last d))) *
              (c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d))) := by ring
        _ = _ := by rw [hρ_pow]
    dsimp only [K]
    calc (-1 : ℂ) ^ m * (c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
            (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc))) *
          ((Complex.I * (ρ : ℂ) * z) ^ (α (Fin.last d)) *
            Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) * (dualPoly m c η μh j).eval z /
            ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z))
        = ((-1 : ℂ) ^ m * (c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
            (∏ i : Fin d,
              (ξ' i : ℂ) ^ (α i.castSucc)) * (Complex.I * (ρ : ℂ) * z) ^ (α (Fin.last d)))) *
          (Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) * (dualPoly m c η μh j).eval z /
            ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z)) := by ring
      _ = _ := by rw [h1]
  have hsum_int : (-1 : ℂ) ^ m * ∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (2 * Real.pi * Complex.I) ^ (∑ i : Fin d, α i.castSucc) *
          (∏ i : Fin d, (ξ' i : ℂ) ^ (α i.castSucc)) *
          iteratedDeriv (α (Fin.last d)) (poissonKernelSymbol hm c hc ξ' μ j) t =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(cc, R),
        (ρ : ℂ) ^ (2 * m) * (∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d))) * K z := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hci : ∀ α ∈ multiIndicesEq (d + 1) (2 * m), CircleIntegrable
        (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) * (c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) *
          z ^ (α (Fin.last d))) * K z) cc R := fun α _ ↦
      ContinuousOn.circleIntegrable hR.le <|
        ((continuousOn_const.mul (continuousOn_const.mul (continuous_pow _).continuousOn)).mul
          hK_cont)
    rw [← circleIntegral_finset_sum (multiIndicesEq (d + 1) (2 * m)) hci]
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hmu_int : (μ : ℂ) ^ (2 * m) * poissonKernelSymbol hm c hc ξ' μ j t =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(cc, R),
        (ρ : ℂ) ^ (2 * m) * (μh : ℂ) ^ (2 * m) * K z := by
    rw [poissonKernelSymbol_def, mul_left_comm, ← circleIntegral.integral_const_mul]
    congr 1; refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    have hρc : (freqScale ξ' μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freqScale_pos_of_pos ξ' hμ).ne'
    have hμeq : (μ : ℂ) = (ρ : ℂ) * (μh : ℂ) := by
      simp only [μh, scaledMuDir_def, Complex.ofReal_mul, Complex.ofReal_inv, ρ]
      field_simp [hρc]
    rw [hμeq, mul_pow]
  obtain ⟨Qminus, hQminus⟩ := plusFactorPoly_dvd m c η μh
  rw [hsum_int, hmu_int, ← mul_add]
  have hint1 : CircleIntegrable (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) *
      (∑ α ∈ multiIndicesEq (d + 1) (2 * m),
        c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d))) * K z) cc R :=
    ContinuousOn.circleIntegrable hR.le <|
      ((continuousOn_const.mul (continuousOn_sum_finset fun α _ ↦
        continuousOn_const.mul (continuous_pow _).continuousOn)).mul hK_cont)
  have hint2 : CircleIntegrable
      (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) * (μh : ℂ) ^ (2 * m) * K z) cc R :=
    ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul hK_cont)
  rw [← circleIntegral.integral_add hint1 hint2]
  have hcongr : ∮ z in C(cc, R), ((ρ : ℂ) ^ (2 * m) *
        (∑ α ∈ multiIndicesEq (d + 1) (2 * m),
          c α * (∏ i : Fin d, (η i : ℂ) ^ (α i.castSucc)) * z ^ (α (Fin.last d))) * K z +
      (ρ : ℂ) ^ (2 * m) * (μh : ℂ) ^ (2 * m) * K z) =
      ∮ z in C(cc, R), (ρ : ℂ) ^ (2 * m) / (ρ : ℂ) ^ (j : ℕ) *
        Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
        (dualPoly m c η μh j).eval z * Qminus.eval z := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hfac : (halfSpaceSymbolPoly m c η μh).eval z =
        (plusFactorPoly m c η μh).eval z * Qminus.eval z := by
      rw [hQminus, Polynomial.eval_mul]
    rw [← add_mul, ← mul_add, ← halfSpaceSymbolPoly_eval, hfac]
    dsimp only [K]
    field_simp [pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne'), hnoP z hz]
  rw [hcongr]
  have hentire : Differentiable ℂ (fun z : ℂ ↦ (ρ : ℂ) ^ (2 * m) / (ρ : ℂ) ^ (j : ℕ) *
      Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
      (dualPoly m c η μh j).eval z * Qminus.eval z) :=
    (((differentiable_const _).mul ((differentiable_const _ |>.mul differentiable_id).cexp)).mul
      (Polynomial.differentiable (dualPoly m c η μh j))).mul (Polynomial.differentiable Qminus)
  rw [hentire.differentiableOn.diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

/-- Boundary values at `t = 0`: `∂_t^ℓ P_j(ξ', μ, 0) = δ_{ℓ j}` for all `0 ≤ ℓ < m`. -/
theorem iteratedDeriv_poissonKernelSymbol_zero {d m : ℕ} (hm : 1 ≤ m) {c : MultiIndex (d + 1) → ℂ}
    (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) {ℓ : ℕ} (hℓ : ℓ < m) (j : Fin m) :
    iteratedDeriv ℓ (poissonKernelSymbol hm c hc ξ' μ j) 0 =
      if ℓ = (j : ℕ) then 1 else 0 := by
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos (poissonContourC₀_pos hm hc)
  have hρ : 0 < freqScale ξ' μ := freqScale_pos_of_pos ξ' hμ
  rw [iteratedDeriv_poissonKernelSymbol hm hc ξ' hμ j ℓ 0]
  have hpull : ∮ z in C(cc, R), (Complex.I * (freqScale ξ' μ : ℂ) * z) ^ ℓ *
        Complex.exp (Complex.I * ((0 * freqScale ξ' μ : ℝ) : ℂ) * z) *
        (dualPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ) j).eval z /
        ((freqScale ξ' μ : ℂ) ^ (j : ℕ) *
          (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).eval z) =
      ((freqScale ξ' μ : ℂ) ^ ℓ / (freqScale ξ' μ : ℂ) ^ (j : ℕ)) *
        ∮ z in C(cc, R), (Complex.I * z) ^ ℓ *
          (dualPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ) j).eval z /
          (plusFactorPoly m c (scaledFreqDir ξ' μ) (scaledMuDir ξ' μ)).eval z := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR.le fun z _ ↦ ?_
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [show Complex.I * (freqScale ξ' μ : ℂ) * z = (freqScale ξ' μ : ℂ) * (Complex.I * z) by ring,
      mul_pow]; ring
  rw [hpull, mul_left_comm]
  dsimp only [cc, R, poissonContourCenter, poissonContourRadius]
  rw [circleIntegral_dualPoly_div_plusFactorPoly hm hc
    (poissonContourC₀_pos hm hc) (poissonContour_root_bounds hm hc)
    (norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ) (scaledMuDir_nonneg ξ' hμ.le) hℓ j]
  split_ifs with heq
  · subst heq; rw [div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')), mul_one]
  · simp

/-- Exponential decay estimate for all time derivatives of `poissonKernelSymbol` on `t ≥ 0`. -/
theorem norm_iteratedDeriv_poissonKernelSymbol_le {d m : ℕ} (hm : 1 ≤ m)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    (k : ℕ) :
    ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ (ξ' : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (_hμ : 0 < μ) (j : Fin m) {t : ℝ} (_ht : 0 ≤ t),
        ‖iteratedDeriv k (poissonKernelSymbol hm c hc ξ' μ j) t‖ ≤
          C * (freqScale ξ' μ) ^ ((k : ℤ) - (j : ℤ)) * Real.exp (-c₁ * t * freqScale ξ' μ) := by
  set R₀ := poissonContourR₀ hm c hc
  set c₀ := poissonContourC₀ hm c hc
  have hc₀ : 0 < c₀ := poissonContourC₀_pos hm hc
  set cc := poissonContourCenter hm c hc
  set R := poissonContourRadius hm c hc
  have hR : 0 < R := upperHalfPlaneCircleRadius_pos hc₀
  obtain ⟨U, hU_open, hSU, hU_ne, hU_deg, hU_cd⟩ :=
    exists_open_nhds_hemisphere_contDiffOn_plusFactorPoly_coeff hm hc hc₀
      (poissonContour_root_bounds hm hc)
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 ∧ 0 ≤ p.2}
  have hS_comp : IsCompact S := isCompact_unitHemisphere d
  have hsp_comp : IsCompact (Metric.sphere cc R) := isCompact_sphere cc R
  have hcont_P : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (plusFactorPoly m c q.1.1 q.1.2).eval q.2) (U ×ˢ Set.univ) := by
    have heq : Set.EqOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
        (plusFactorPoly m c q.1.1 q.1.2).eval q.2)
        (fun q ↦ ∑ r ∈ Finset.range (m + 1), (plusFactorPoly m c q.1.1 q.1.2).coeff r * q.2 ^ r)
        (U ×ˢ Set.univ) := fun q hq ↦ by
      dsimp only; rw [Polynomial.eval_eq_sum_range, hU_deg q.1 hq.1]
    exact (continuousOn_sum_finset fun r _ ↦
      ((hU_cd r).continuousOn.comp (continuousOn_fst (s := U ×ˢ Set.univ)) fun _ h ↦ h.1).mul
        ((continuous_pow r).comp continuous_snd).continuousOn).congr heq
  have hcont_Q : ∀ j : Fin m, ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (dualPoly m c q.1.1 q.1.2 j).eval q.2) (U ×ˢ Set.univ) := fun j ↦ by
    have heq : (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
        (dualPoly m c q.1.1 q.1.2 j).eval q.2) =
        fun q ↦ (-Complex.I) ^ (j : ℕ) * ∑ s ∈ Finset.range (m - (j : ℕ)),
          (plusFactorPoly m c q.1.1 q.1.2).coeff ((j : ℕ) + 1 + s) * q.2 ^ s :=
      funext fun q ↦ by
        rw [dualPoly_def, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom,
          map_sum]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp
    rw [heq]
    exact continuousOn_const.mul (continuousOn_sum_finset fun s _ ↦
      ((hU_cd _).continuousOn.comp (continuousOn_fst (s := U ×ˢ Set.univ)) fun _ h ↦ h.1).mul
        ((continuous_pow s).comp continuous_snd).continuousOn)
  have hratio_cont : ∀ j : Fin m, ContinuousOn (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℂ ↦
      (dualPoly m c q.1.1 q.1.2 j).eval q.2 / (plusFactorPoly m c q.1.1 q.1.2).eval q.2)
      (S ×ˢ Metric.sphere cc R) := fun j ↦
    ((hcont_Q j).mono (Set.prod_mono hSU (Set.subset_univ _))).div
      (hcont_P.mono (Set.prod_mono hSU (Set.subset_univ _)))
      fun q hq ↦ (hU_ne q.1 (hSU hq.1) q.2 hq.2).2
  have hM_ex : ∃ M : ℝ, 0 < M ∧ ∀ (j : Fin m) (p : EuclideanSpace ℝ (Fin d) × ℝ), p ∈ S →
      ∀ z ∈ Metric.sphere cc R,
        ‖(dualPoly m c p.1 p.2 j).eval z / (plusFactorPoly m c p.1 p.2).eval z‖ ≤ M := by
    have hMj : ∀ j : Fin m, ∃ Mj : ℝ, ∀ q ∈ S ×ˢ Metric.sphere cc R,
        ‖(dualPoly m c q.1.1 q.1.2 j).eval q.2 / (plusFactorPoly m c q.1.1 q.1.2).eval q.2‖ ≤ Mj :=
      fun j ↦ (hS_comp.prod hsp_comp).exists_bound_of_continuousOn (hratio_cont j)
    choose Mj hMj using hMj
    refine ⟨1 + ∑ j : Fin m, max (Mj j) 0, by positivity, fun j p hp z hz ↦ ?_⟩
    have hle := hMj j (p, z) ⟨hp, hz⟩
    have hsum : max (Mj j) 0 ≤ ∑ j' : Fin m, max (Mj j') 0 :=
      Finset.single_le_sum (fun j' _ ↦ le_max_right _ _) (Finset.mem_univ j)
    linarith [le_max_left (Mj j) 0]
  obtain ⟨M, hM_pos, hM⟩ := hM_ex
  let Y : ℝ := (R₀ ^ 2 + c₀ ^ 2) / c₀
  have hY : 0 < Y := div_pos (by positivity) hc₀
  let C : ℝ := R * (2 * Y) ^ k * M
  refine ⟨C, c₀ / 2, by positivity, by linarith, fun ξ' μ hμ j t ht ↦ ?_⟩
  set ρ := freqScale ξ' μ
  have hρ : 0 < ρ := freqScale_pos_of_pos ξ' hμ
  set η := scaledFreqDir ξ' μ
  set μh := scaledMuDir ξ' μ
  have hpS : (η, μh) ∈ S :=
    ⟨norm_sq_scaledFreqDir_add_scaledMuDir_sq hρ, scaledMuDir_nonneg ξ' hμ.le⟩
  rw [iteratedDeriv_poissonKernelSymbol hm hc ξ' hμ j k t, norm_mul, norm_inv, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  have hpt : ∀ z ∈ Metric.sphere cc R,
      ‖(Complex.I * (ρ : ℂ) * z) ^ k * Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
        (dualPoly m c η μh j).eval z /
        ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z)‖ ≤
      (2 * Y) ^ k * M * ρ ^ ((k : ℤ) - (j : ℤ)) * Real.exp (-(c₀ / 2) * t * ρ) := by
    intro z hz
    have hzn : ‖z‖ ≤ 2 * Y := norm_le_of_mem_upperHalfPlaneSphere hc₀ hz
    have hzim : c₀ / 2 ≤ z.im :=
      im_ge_of_mem_upperHalfPlaneClosedBall (Metric.sphere_subset_closedBall hz)
    have hexp_n : ‖Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z)‖ ≤
        Real.exp (-(c₀ / 2) * t * ρ) := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * ((t * ρ : ℝ) : ℂ) * z).re = -(t * ρ * z.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]; exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht hρ.le])
    have hrewrite : (Complex.I * (ρ : ℂ) * z) ^ k *
        Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
        (dualPoly m c η μh j).eval z / ((ρ : ℂ) ^ (j : ℕ) * (plusFactorPoly m c η μh).eval z) =
        ((ρ : ℂ) ^ k / (ρ : ℂ) ^ (j : ℕ)) * ((Complex.I * z) ^ k *
          Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z) *
          ((dualPoly m c η μh j).eval z / (plusFactorPoly m c η μh).eval z)) := by
      rw [show Complex.I * (ρ : ℂ) * z = (ρ : ℂ) * (Complex.I * z) by ring, mul_pow]; ring
    rw [hrewrite, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ, norm_pow, norm_mul, Complex.norm_I, one_mul]
    have hzpow : ρ ^ k / ρ ^ (j : ℕ) = ρ ^ ((k : ℤ) - (j : ℤ)) := by
      rw [zpow_sub₀ hρ.ne', zpow_natCast, zpow_natCast]
    rw [hzpow]
    have h1 : ‖z‖ ^ k ≤ (2 * Y) ^ k := pow_le_pow_left₀ (norm_nonneg _) hzn k
    have h2 := hM j (η, μh) hpS z hz
    calc ρ ^ ((k : ℤ) - (j : ℤ)) * (‖z‖ ^ k * ‖Complex.exp (Complex.I * ((t * ρ : ℝ) : ℂ) * z)‖ *
            ‖(dualPoly m c η μh j).eval z / (plusFactorPoly m c η μh).eval z‖)
        ≤ ρ ^ ((k : ℤ) - (j : ℤ)) * ((2 * Y) ^ k * Real.exp (-(c₀ / 2) * t * ρ) * M) := by
          gcongr
      _ = (2 * Y) ^ k * M * ρ ^ ((k : ℤ) - (j : ℤ)) * Real.exp (-(c₀ / 2) * t * ρ) := by ring
  have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hR.le hpt
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(cc, R), _‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R *
          ((2 * Y) ^ k * M * ρ ^ ((k : ℤ) - (j : ℤ)) * Real.exp (-(c₀ / 2) * t * ρ))) := by gcongr
    _ = C * ρ ^ ((k : ℤ) - (j : ℤ)) * Real.exp (-(c₀ / 2) * t * ρ) := by
        dsimp only [C]; field_simp [Real.pi_ne_zero]


end ScaledPoissonKernel

end HigherOrderElliptic

end
