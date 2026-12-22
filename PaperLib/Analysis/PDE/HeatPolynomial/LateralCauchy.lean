/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Viscosity
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.PDE.CaloricInterior.Estimate
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Spatial Real-Analyticity of Caloric Functions and 1D Lateral Cauchy Uniqueness

This module establishes two foundational qualitative properties of solutions to the heat equation:

1. **Spatial real-analyticity of caloric functions**: Every continuous viscosity solution of
   $\partial_t u - \Delta u = 0$, and every classical $C^{2,1}$ solution of
   $\partial_t u = a^2 \Delta u$ ($a \ne 0$), on an open cylinder
   $\Omega \times I \subseteq \mathbb{R}^n \times \mathbb{R}$ is real-analytic in the spatial
   variable $x \in \Omega$ at every fixed time $t \in I$. The proof represents $u(\cdot, t)$ locally
   via the derivative-free cutoff Duhamel integral `caloricCutKernel`, extends the spatial variable
   holomorphically to a complex ball in $\mathbb{C}^n$, proves joint continuity of the complexified
   kernel and its $\mathbb{C}$-derivative across the top time slice via `rpowExpNegInv`,
   differentiates under the integral sign, applies
   `DifferentiableOn.analyticAt_of_finiteDimensional`, and restricts back to $\mathbb{R}^n$.
2. **Hill's 1D non-characteristic lateral Cauchy uniqueness on moving domains**: On a moving 1D
   domain $0 < x < s(t)$, $0 < t < T$ with $s \in C([0, T]) \cap \mathrm{Diff}((0, T))$ strictly
   positive on $[0, T]$, any solution $w$ of $\partial_t w = a^2 \partial_{xx} w$ ($a \ne 0$)
   continuous on $0 \le x \le s(t)$, $0 \le t \le T$ with vanishing Dirichlet and left-Neumann
   traces along the lateral curve $x = s(t)$ vanishes identically.

## Main declarations

* `PaperLib.PDE.analyticOnNhd_space_of_isHeatViscositySolutionOn`: spatial real-analyticity of
  continuous heat viscosity solutions of $\partial_t u = \Delta u$ on open cylinders.
* `PaperLib.PDE.analyticOnNhd_space_of_caloric`: classical $C^{2,1}$ corollary for $\partial_t u =
  a^2 \Delta u$ ($a \ne 0$).
* `PaperLib.PDE.movingOpenDomain` and `PaperLib.PDE.movingClosedDomain`: open and closed 1D
  moving-boundary domains, with `movingOpenDomain_dense_in_movingClosedDomain` and
  `closure_movingOpenDomain_eq`.
* `PaperLib.PDE.eqOn_movingClosedDomain_of_lateral_cauchy_zero` and
  `PaperLib.PDE.eqOn_movingClosedDomain_of_lateral_cauchy`: Hill's 1D lateral Cauchy uniqueness
  theorem on moving domains.
* `PaperLib.PDE.exists_lateral_dirichlet_nonzero_without_neumann`: sharpness witness showing that
  omitting the lateral Neumann condition destroys uniqueness.

## References

* P. C. Rosenbloom and D. V. Widder, *Expansions in terms of heat polynomials and associated
  functions*, Trans. Amer. Math. Soc. **92** (1959), no. 2, 220–266,
  `doi:10.1090/s0002-9947-1959-0107118-2`.
* C. D. Hill, *Parabolic equations in one space variable and the non-characteristic Cauchy problem*,
  Comm. Pure Appl. Math. **20** (1967), 619–633.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9781139086967`, ISBN `9780521302432`.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, `doi:10.1007/978-3-642-61497-2`, ISBN `9783540006626`.
* L. C. Evans, *Partial Differential Equations*, Graduate Studies in Mathematics, Amer. Math.
  Soc., 2010, `doi:10.1090/gsm/019`, ISBN `9780821849743`.
* Orazbek Narbek, Samat A. Kassabek, Targyn Nauryz, *A collocation heat polynomials method for
  one-dimensional inverse Stefan problems*, arXiv:2410.19397 (2024) (CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### Section 1: Spatial Real-Analyticity of Caloric Functions -/

section SpatialAnalyticity

variable {n : ℕ}

/-- Coordinatewise real-linear inclusion of `EuclideanSpace ℝ (Fin n)` into `Fin n → ℂ`. -/
private def complexifySpace (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℂ) :=
  (ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
private lemma complexifySpace_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    complexifySpace n x i = (x i : ℂ) := by
  simp [complexifySpace]

/-- Complex quadratic form `∑ i, w i ^ 2` extending the squared Euclidean norm to `Fin n → ℂ`. -/
private def complexSumSq (w : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, w i ^ 2

private lemma complexSumSq_complexifySpace (x : EuclideanSpace ℝ (Fin n)) :
    complexSumSq (complexifySpace n x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [complexSumSq, complexifySpace_apply, EuclideanSpace.real_norm_sq_eq]

private lemma re_complexSumSq (w : Fin n → ℂ) :
    (complexSumSq w).re = (∑ i : Fin n, (w i).re ^ 2) - ∑ i : Fin n, (w i).im ^ 2 := by
  simp only [complexSumSq, Complex.re_sum, sq, Complex.mul_re, Finset.sum_sub_distrib]

/-- Complexified spatial inner product `∑ i, (z i - y i) * v i`. -/
private def complexDotSub (v y : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, (z i - (y i : ℂ)) * (v i : ℂ)

private lemma complexDotSub_complexifySpace (v y x : EuclideanSpace ℝ (Fin n)) :
    complexDotSub v y (complexifySpace n x) = ((⟪x - y, v⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [complexDotSub, complexifySpace_apply, PiLp.sub_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.ofReal_sum, mul_comm]

/-- Complexified Gaussian factor `(4πτ)^(-n/2) exp(-∑ (z_i - y_i)^2 / (4τ))` for `τ : ℝ`. -/
private def complexHeatGauss (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℂ) : ℂ :=
  (((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (((-(1 / (4 * τ)) : ℝ) : ℂ) * complexSumSq (z - complexifySpace n y))

private lemma complexHeatGauss_complexifySpace {τ : ℝ} (y x : EuclideanSpace ℝ (Fin n)) :
    complexHeatGauss τ y (complexifySpace n x) = ((TauCeti.heatKernel τ (x - y) : ℝ) : ℂ) := by
  have hexp_eq : (-(1 / (4 * τ)) : ℝ) * ‖x - y‖ ^ 2 = -‖x - y‖ ^ 2 / (4 * τ) := by ring
  rw [complexHeatGauss, ← map_sub, complexSumSq_complexifySpace, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, Complex.ofReal_mul, ← Complex.ofReal_mul, hexp_eq,
    Complex.ofReal_exp]

private lemma norm_complexHeatGauss {τ : ℝ} (hτ : 0 < τ)
    (y : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℂ) :
    ‖complexHeatGauss τ y z‖ =
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) *
        Real.exp (-(complexSumSq (z - complexifySpace n y)).re / (4 * τ)) := by
  unfold complexHeatGauss
  rw [norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.mul_rpow (by positivity) hτ.le]
  congr 2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Holomorphic extension in `z : Fin n → ℂ` of `caloricCutKernel η θ (x, t) q`. -/
private def complexCaloricCutKernel (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ) (t : ℝ)
    (z : Fin n → ℂ) (q : EuclideanSpace ℝ (Fin n) × ℝ) : ℂ :=
  if t ≤ q.2 then 0
  else
    ((((η q.1 * deriv θ q.2 + θ q.2 * Δ η q.1 : ℝ) : ℂ) +
        (((θ q.2 / (t - q.2) : ℝ) : ℂ) * complexDotSub (∇ η q.1) q.1 z)) *
      complexHeatGauss (t - q.2) q.1 z)

private lemma complexCaloricCutKernel_complexifySpace
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    complexCaloricCutKernel η θ t (complexifySpace n x) q =
      ((caloricCutKernel η θ (x, t) q : ℝ) : ℂ) := by
  by_cases hle : t ≤ q.2
  · simp [complexCaloricCutKernel, hle]
  · have hτ : 0 < t - q.2 := sub_pos.mpr (not_le.mp hle)
    simp only [complexCaloricCutKernel, hle, ↓reduceIte]
    rw [caloricCutKernel_def, heatKernelExt_of_pos hτ, gradHeatKernelExt_of_pos hτ,
      real_inner_smul_left, complexDotSub_complexifySpace, complexHeatGauss_complexifySpace]
    push_cast
    have hne : (t : ℂ) - (q.2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hτ.ne'
    field_simp [hne]
    ring

/-- Explicit `ℂ`-Fréchet derivative of `z ↦ complexHeatGauss τ y z`. -/
private def complexHeatGaussDeriv (τ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ((((-(1 / (2 * τ)) : ℝ) : ℂ) * complexHeatGauss τ y z) •
    ∑ i : Fin n, (z i - (y i : ℂ)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i)

/-- Explicit `ℂ`-Fréchet derivative of `z ↦ complexCaloricCutKernel η θ t z q`. -/
private def complexCaloricCutKernelDeriv (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ) (t : ℝ)
    (z : Fin n → ℂ) (q : EuclideanSpace ℝ (Fin n) × ℝ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  if t ≤ q.2 then 0
  else
    ((((η q.1 * deriv θ q.2 + θ q.2 * Δ η q.1 : ℝ) : ℂ) +
        (((θ q.2 / (t - q.2) : ℝ) : ℂ) * complexDotSub (∇ η q.1) q.1 z)) •
      complexHeatGaussDeriv (t - q.2) q.1 z) +
    ((((θ q.2 / (t - q.2) : ℝ) : ℂ) * complexHeatGauss (t - q.2) q.1 z) •
      ∑ i : Fin n, ((∇ η q.1 i : ℝ) : ℂ) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i)

private lemma hasFDerivAt_complexCaloricCutKernel
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) (z : Fin n → ℂ) :
    HasFDerivAt (fun w ↦ complexCaloricCutKernel η θ t w q)
      (complexCaloricCutKernelDeriv η θ t z q) z := by
  by_cases hle : t ≤ q.2
  · simp only [complexCaloricCutKernel, complexCaloricCutKernelDeriv, hle, ↓reduceIte]
    exact hasFDerivAt_const (0 : ℂ) z
  · simp only [complexCaloricCutKernel, complexCaloricCutKernelDeriv, hle, ↓reduceIte]
    set y := q.1; set τ := t - q.2
    let pr : Fin n → (Fin n → ℂ) →L[ℂ] ℂ :=
      fun i ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
    have hdot : HasFDerivAt (complexDotSub (∇ η y) y)
        (∑ i : Fin n, ((∇ η y i : ℝ) : ℂ) • pr i) z := by
      unfold complexDotSub
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      refine ((((pr i).hasFDerivAt (x := z)).sub_const (y i : ℂ)).mul_const
        ((∇ η y i : ℝ) : ℂ)).congr_fderiv ?_
      ext v; simp [pr, mul_comm]
    have hsq : HasFDerivAt (fun w : Fin n → ℂ ↦ complexSumSq (w - complexifySpace n y))
        (∑ i : Fin n, (2 * (z i - (y i : ℂ))) • pr i) z := by
      have hrew : (fun w : Fin n → ℂ ↦ complexSumSq (w - complexifySpace n y)) =
          fun w ↦ ∑ i : Fin n, (w i - (y i : ℂ)) * (w i - (y i : ℂ)) := by
        ext w; simp [complexSumSq, sq]
      rw [hrew]
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have h1 := ((pr i).hasFDerivAt (x := z)).sub_const (y i : ℂ)
      refine (h1.mul h1).congr_fderiv ?_
      ext v
      simp only [pr, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hexp_arg : HasFDerivAt
        (fun w : Fin n → ℂ ↦ (((-(1 / (4 * τ)) : ℝ) : ℂ) *
          complexSumSq (w - complexifySpace n y)))
        ((((-(1 / (2 * τ)) : ℝ) : ℂ)) • ∑ i : Fin n, (z i - (y i : ℂ)) • pr i) z := by
      refine (hsq.const_mul (((-(1 / (4 * τ)) : ℝ) : ℂ))).congr_fderiv ?_
      ext v
      simp only [pr, smul_apply, sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have hgauss : HasFDerivAt (complexHeatGauss τ y) (complexHeatGaussDeriv τ y z) z := by
      have hg0 : HasFDerivAt
          (fun w ↦ (((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (((-(1 / (4 * τ)) : ℝ) : ℂ) * complexSumSq (w - complexifySpace n y)))
          (complexHeatGaussDeriv τ y z) z := by
        refine (hexp_arg.cexp.const_mul
          ((((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ))).congr_fderiv ?_
        ext v
        simp only [complexHeatGaussDeriv, complexHeatGauss, pr, smul_apply, smul_eq_mul]
        ring
      exact hg0
    have hlin_part : HasFDerivAt
        (fun w ↦ (((η y * deriv θ q.2 + θ q.2 * Δ η y : ℝ) : ℂ) +
          (((θ q.2 / τ : ℝ) : ℂ) * complexDotSub (∇ η y) y w)))
        ((((θ q.2 / τ : ℝ) : ℂ)) • ∑ i : Fin n, ((∇ η y i : ℝ) : ℂ) • pr i) z := by
      simpa using (hdot.const_mul (((θ q.2 / τ : ℝ) : ℂ))).const_add
        (((η y * deriv θ q.2 + θ q.2 * Δ η y : ℝ) : ℂ))
    refine (hlin_part.mul hgauss).congr_fderiv ?_
    ext v; simp only [pr, add_apply, smul_apply, smul_eq_mul]
    ring

/-- Lower bound on `Re (complexSumSq (z - complexifySpace n y))` away from `ball x₀ r₁` when `z`
lies in a small complex ball around `complexifySpace n x₀`. -/
private lemma re_complexSumSq_sub_ge_of_notMem_ball
    {x₀ y : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hy : y ∉ ball x₀ r₁) {z : Fin n → ℂ}
    (hz : z ∈ ball (complexifySpace n x₀) (r₁ / (4 * ((n : ℝ) + 1)))) :
    r₁ ^ 2 / 2 ≤ (complexSumSq (z - complexifySpace n y)).re := by
  set δ : ℝ := r₁ / (4 * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hz_coord : ∀ i : Fin n, ‖z i - (x₀ i : ℂ)‖ < δ := fun i ↦
    (norm_le_pi_norm (z - complexifySpace n x₀) i).trans_lt (mem_ball_iff_norm.mp hz)
  have hnd_sq : (n : ℝ) * δ ^ 2 ≤ (r₁ / 4) ^ 2 := by
    calc (n : ℝ) * δ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
      _ = (r₁ / 4) ^ 2 := by
          dsimp [δ]; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
  let x_re : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (z i).re
  have hx_re_dist : ‖x_re - x₀‖ ≤ r₁ / 4 := by
    have hsq : ‖x_re - x₀‖ ^ 2 ≤ (r₁ / 4) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin n, (x_re - x₀).ofLp i ^ 2
          = ∑ i : Fin n, ((z i).re - x₀.ofLp i) ^ 2 := rfl
        _ ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have hr := (Complex.abs_re_le_norm (z i - (x₀ i : ℂ))).trans (hz_coord i).le
              rw [sq_le_sq, abs_of_pos hδ_pos]; simpa using hr
        _ ≤ (r₁ / 4) ^ 2 := by simpa using hnd_sq
    nlinarith [norm_nonneg (x_re - x₀)]
  have hy_dist : r₁ ≤ ‖y - x₀‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at hy
  have hdiff_ge : 3 * r₁ / 4 ≤ ‖x_re - y‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub y x_re x₀
    rw [norm_sub_rev y x_re] at htri; linarith
  have hre_sum_ge : (3 * r₁ / 4) ^ 2 ≤ ∑ i : Fin n, ((z - complexifySpace n y) i).re ^ 2 := by
    have heq : ∑ i : Fin n, ((z - complexifySpace n y) i).re ^ 2 = ‖x_re - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x_re]
    rw [heq]; nlinarith
  have him_sum_le : ∑ i : Fin n, ((z - complexifySpace n y) i).im ^ 2 ≤ (r₁ / 4) ^ 2 := by
    calc ∑ i : Fin n, ((z - complexifySpace n y) i).im ^ 2
        = ∑ i : Fin n, (z i).im ^ 2 := by simp
      _ ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := (Complex.abs_im_le_norm (z i - (x₀ i : ℂ))).trans (hz_coord i).le
            rw [sq_le_sq, abs_of_pos hδ_pos]; simpa using hi
      _ ≤ (r₁ / 4) ^ 2 := by simpa using hnd_sq
  rw [re_complexSumSq]; linarith

/-- Exponential-power decay bound `τ ^ a * exp (-c / τ) = c ^ a * rpowExpNegInv a (τ / c)`. -/
private lemma rpow_mul_exp_neg_div_eq {a c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    τ ^ a * Real.exp (-c / τ) = c ^ a * rpowExpNegInv a (τ / c) := by
  have hu : 0 < τ / c := div_pos hτ hc
  rw [rpowExpNegInv_of_pos hu, show -(τ / c)⁻¹ = -c / τ by field_simp, ← mul_assoc,
    ← Real.mul_rpow hc.le hu.le, mul_div_cancel₀ _ hc.ne']

/-- Unified bound on `τ⁻¹ ^ k * ‖complexHeatGauss τ y z‖` when `4 * c ≤ Re (complexSumSq)`. -/
private lemma inv_pow_mul_norm_complexHeatGauss_le (k : ℕ) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    {y : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℂ}
    (hre : 4 * c ≤ (complexSumSq (z - complexifySpace n y)).re) :
    (τ⁻¹) ^ k * ‖complexHeatGauss τ y z‖ ≤
      (4 * Real.pi) ^ (-(n : ℝ) / 2) *
        (c ^ (-(n : ℝ) / 2 - (k : ℝ)) * |rpowExpNegInv (-(n : ℝ) / 2 - (k : ℝ)) (τ / c)|) := by
  let c_π : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_π : 0 < c_π := by dsimp [c_π]; positivity
  set E : ℝ := Real.exp (-(complexSumSq (z - complexifySpace n y)).re / (4 * τ))
  have hexp : E ≤ Real.exp (-c / τ) := Real.exp_le_exp.mpr
    ((div_le_div_of_nonneg_right (neg_le_neg hre) (by positivity)).trans_eq
      (by field_simp [hτ.ne']))
  have hrp : (τ⁻¹) ^ k * τ ^ (-(n : ℝ) / 2) = τ ^ (-(n : ℝ) / 2 - (k : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast τ k, ← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]; ring_nf
  rw [norm_complexHeatGauss hτ]
  calc (τ⁻¹) ^ k * (c_π * τ ^ (-(n : ℝ) / 2) * E)
      = c_π * (((τ⁻¹) ^ k * τ ^ (-(n : ℝ) / 2)) * E) := by ring
    _ = c_π * (τ ^ (-(n : ℝ) / 2 - (k : ℝ)) * E) := by rw [hrp]
    _ ≤ c_π * (τ ^ (-(n : ℝ) / 2 - (k : ℝ)) * Real.exp (-c / τ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hτ.le _)) hc_π.le
    _ = c_π * (c ^ (-(n : ℝ) / 2 - (k : ℝ)) *
          rpowExpNegInv (-(n : ℝ) / 2 - (k : ℝ)) (τ / c)) := by
        rw [rpow_mul_exp_neg_div_eq hc hτ]
    _ ≤ c_π * (c ^ (-(n : ℝ) / 2 - (k : ℝ)) *
          |rpowExpNegInv (-(n : ℝ) / 2 - (k : ℝ)) (τ / c)|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hc.le _)) hc_π.le

/-- Shared global continuity of the algebraic pieces entering `complexCaloricCutKernel`. -/
private lemma continuous_complexCut_pieces (x₀ : EuclideanSpace ℝ (Fin n)) (r₁ r₂ a' t₀ : ℝ) :
    let η := spatialRadialCutoff x₀ r₁ r₂
    let θ := temporalTransition a' t₀
    let pr : Fin n → (Fin n → ℂ) →L[ℂ] ℂ :=
      fun i ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
    Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexSumSq (pq.1 - complexifySpace n pq.2.1)) ∧
    Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexDotSub (∇ η pq.2.1) pq.2.1 pq.1) ∧
    Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      ∑ i : Fin n, (pq.1 i - (pq.2.1 i : ℂ)) • pr i) ∧
    Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      ∑ i : Fin n, ((∇ η pq.2.1 i : ℝ) : ℂ) • pr i) ∧
    Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      ((η pq.2.1 * deriv θ pq.2.2 + θ pq.2.2 * Δ η pq.2.1 : ℝ) : ℂ)) := by
  dsimp only
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_spatialRadialCutoff x₀ r₁ r₂
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  have hgradη : Continuous (∇ η) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp (hη.continuous_fderiv (by simp))
  have hΔη : Continuous (Δ η) := (hη.of_le (by simp)).continuous_laplacian
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_fst).sub
        ((continuous_apply i).comp
          ((complexifySpace n).continuous.comp continuous_snd.fst))).pow 2
  · exact continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
          continuous_snd.fst))).mul
        (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj i).continuous.comp (hgradη.comp continuous_snd.fst)))
  · exact continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
          continuous_snd.fst))).smul continuous_const
  · exact continuous_finsetSum _ fun i _ ↦
      (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp (hgradη.comp continuous_snd.fst))).smul
        continuous_const
  · exact Complex.continuous_ofReal.comp
      (((hη.continuous.comp continuous_snd.fst).mul
        ((hθ.iterate_deriv 1).continuous.comp continuous_snd.snd)).add
        ((hθ.continuous.comp continuous_snd.snd).mul (hΔη.comp continuous_snd.fst)))

/-- Top-slice continuity at `(z₀, (y₀, t))` when `y₀ ∉ ball x₀ r₁`. -/
private lemma continuousAt_complexCaloricCutKernel_at_top_outside
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {z₀ : Fin n → ℂ} {r₁ r₂ a' t₀ t : ℝ}
    (hr₁ : 0 < r₁) (hat₀ : a' < t₀) (ht₀t : t₀ < t) (hy₀ : y₀ ∉ ball x₀ r₁)
    (hz₀ : z₀ ∈ ball (complexifySpace n x₀) (r₁ / (4 * ((n : ℝ) + 1)))) :
    ContinuousAt
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)
          t pq.1 pq.2) (z₀, (y₀, t)) ∧
    ContinuousAt
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernelDeriv (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)
          t pq.1 pq.2) (z₀, (y₀, t)) := by
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  let pr : Fin n → (Fin n → ℂ) →L[ℂ] ℂ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  have hΔη : Continuous (Δ η) :=
    ((contDiff_spatialRadialCutoff x₀ r₁ r₂).of_le (by simp)).continuous_laplacian
  obtain ⟨hsum_cont, hdot_cont, hvec1_cont, hvec2_cont, -⟩ :=
    continuous_complexCut_pieces x₀ r₁ r₂ a' t₀
  have ht₀_nhds : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
      t₀ < pq.2.2 := (isOpen_lt continuous_const continuous_snd.snd).mem_nhds ht₀t
  have hre_ge := re_complexSumSq_sub_ge_of_notMem_ball hr₁ hy₀ hz₀
  have hre_nhds : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
      r₁ ^ 2 / 4 < (complexSumSq (pq.1 - complexifySpace n pq.2.1)).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hsum_cont)).mem_nhds
      (by change r₁ ^ 2 / 4 < (complexSumSq (z₀ - complexifySpace n y₀)).re
          linarith [sq_pos_of_pos hr₁])
  have haux_cont : Continuous (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      |θ pq.2.2 * Δ η pq.2.1| + |θ pq.2.2| * ‖complexDotSub (∇ η pq.2.1) pq.2.1 pq.1‖ +
        ‖∑ i : Fin n, (pq.1 i - (pq.2.1 i : ℂ)) • pr i‖ +
        |θ pq.2.2| * ‖∑ i : Fin n, ((∇ η pq.2.1 i : ℝ) : ℂ) • pr i‖ + 1) :=
    (((((((hθ.continuous.comp continuous_snd.snd).mul (hΔη.comp continuous_snd.fst)).abs).add
      ((hθ.continuous.comp continuous_snd.snd).abs.mul hdot_cont.norm)).add
      hvec1_cont.norm).add
      ((hθ.continuous.comp continuous_snd.snd).abs.mul hvec2_cont.norm)).add continuous_const)
  obtain ⟨M_raw, hM_raw⟩ := (isCompact_closedBall (z₀, (y₀, t)) 1).exists_bound_of_continuousOn
    haux_cont.continuousOn
  let M : ℝ := max M_raw 2
  have hM_pos : 0 < M := lt_of_lt_of_le two_pos (le_max_right _ _)
  let c : ℝ := r₁ ^ 2 / 16
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let c_π : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  have hc_π : 0 < c_π := by dsimp [c_π]; positivity
  let a₀ : ℝ := -(n : ℝ) / 2
  let Maj₀ : ((Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ)) → ℝ := fun pq ↦
    M * c_π * (c ^ a₀ * |rpowExpNegInv a₀ ((t - pq.2.2) / c)| +
      c ^ (a₀ - 1) * |rpowExpNegInv (a₀ - 1) ((t - pq.2.2) / c)|)
  let Maj₁ : ((Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ)) → ℝ := fun pq ↦
    M ^ 2 * c_π * (c ^ (a₀ - 1) * |rpowExpNegInv (a₀ - 1) ((t - pq.2.2) / c)| +
      c ^ (a₀ - 2) * |rpowExpNegInv (a₀ - 2) ((t - pq.2.2) / c)|)
  have hMaj₀_lim : Tendsto Maj₀ (𝓝 (z₀, (y₀, t))) (𝓝 0) := by
    have hcont : Continuous Maj₀ :=
      continuous_const.mul (((continuous_const.mul
        ((contDiff_rpowExpNegInv a₀).continuous.comp
          ((continuous_const.sub continuous_snd.snd).div_const c)).abs)).add
        (continuous_const.mul ((contDiff_rpowExpNegInv (a₀ - 1)).continuous.comp
          ((continuous_const.sub continuous_snd.snd).div_const c)).abs))
    simpa [Maj₀, rpowExpNegInv_of_nonpos le_rfl] using
      (hcont.continuousAt (x := (z₀, (y₀, t)))).tendsto
  have hMaj₁_lim : Tendsto Maj₁ (𝓝 (z₀, (y₀, t))) (𝓝 0) := by
    have hcont : Continuous Maj₁ :=
      continuous_const.mul (((continuous_const.mul
        ((contDiff_rpowExpNegInv (a₀ - 1)).continuous.comp
          ((continuous_const.sub continuous_snd.snd).div_const c)).abs)).add
        (continuous_const.mul ((contDiff_rpowExpNegInv (a₀ - 2)).continuous.comp
          ((continuous_const.sub continuous_snd.snd).div_const c)).abs))
    simpa [Maj₁, rpowExpNegInv_of_nonpos le_rfl] using
      (hcont.continuousAt (x := (z₀, (y₀, t)))).tendsto
  have hbound : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
      ‖complexCaloricCutKernel η θ t pq.1 pq.2‖ ≤ Maj₀ pq ∧
      ‖complexCaloricCutKernelDeriv η θ t pq.1 pq.2‖ ≤ Maj₁ pq := by
    filter_upwards [closedBall_mem_nhds (z₀, (y₀, t)) one_pos, ht₀_nhds, hre_nhds]
      with pq hpq_cb hpq_t hpq_re
    by_cases hle : t ≤ pq.2.2
    · have hu_np : (t - pq.2.2) / c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hc_pos.le
      simp only [complexCaloricCutKernel, complexCaloricCutKernelDeriv, hle, ↓reduceIte, norm_zero]
      exact ⟨by simp [Maj₀, rpowExpNegInv_of_nonpos hu_np],
        by simp [Maj₁, rpowExpNegInv_of_nonpos hu_np]⟩
    · set τ := t - pq.2.2
      have hτ : 0 < τ := sub_pos.mpr (not_le.mp hle)
      have hθ1 : θ =ᶠ[𝓝 pq.2.2] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hpq_t) fun r (hr : t₀ < r) ↦
          temporalTransition_eq_one hat₀ hr.le
      have hdθ0 : deriv θ pq.2.2 = 0 := by rw [hθ1.deriv_eq, deriv_const]
      set D₁ := |θ pq.2.2 * Δ η pq.2.1|
      set D₂ := |θ pq.2.2| * ‖complexDotSub (∇ η pq.2.1) pq.2.1 pq.1‖
      set D₃ := ‖∑ i : Fin n, (pq.1 i - (pq.2.1 i : ℂ)) • pr i‖
      set D₄ := |θ pq.2.2| * ‖∑ i : Fin n, ((∇ η pq.2.1 i : ℝ) : ℂ) • pr i‖
      have hM_pq : D₁ + D₂ + D₃ + D₄ + 1 ≤ M := by
        have h := (hM_raw pq hpq_cb).trans (le_max_left M_raw 2)
        rwa [Real.norm_of_nonneg (by positivity)] at h
      have hDnn : 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧ 0 ≤ D₄ :=
        ⟨by positivity, by positivity, by positivity, by positivity⟩
      have hre_4 : 4 * c ≤ (complexSumSq (pq.1 - complexifySpace n pq.2.1)).re := by
        dsimp [c]; linarith [hpq_re]
      have hG0 : ‖complexHeatGauss τ pq.2.1 pq.1‖ ≤
          c_π * (c ^ a₀ * |rpowExpNegInv a₀ (τ / c)|) := by
        simpa [c_π, a₀] using inv_pow_mul_norm_complexHeatGauss_le 0 hc_pos hτ hre_4
      have hG1 : τ⁻¹ * ‖complexHeatGauss τ pq.2.1 pq.1‖ ≤
          c_π * (c ^ (a₀ - 1) * |rpowExpNegInv (a₀ - 1) (τ / c)|) := by
        simpa [c_π, a₀] using inv_pow_mul_norm_complexHeatGauss_le 1 hc_pos hτ hre_4
      have hG2 : (τ⁻¹ * τ⁻¹) * ‖complexHeatGauss τ pq.2.1 pq.1‖ ≤
          c_π * (c ^ (a₀ - 2) * |rpowExpNegInv (a₀ - 2) (τ / c)|) := by
        simpa [c_π, a₀, sq] using inv_pow_mul_norm_complexHeatGauss_le 2 hc_pos hτ hre_4
      have hgd_le : ‖complexHeatGaussDeriv τ pq.2.1 pq.1‖ ≤
          (M / 2) * (τ⁻¹ * ‖complexHeatGauss τ pq.2.1 pq.1‖) := by
        unfold complexHeatGaussDeriv
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity : 0 < 1 / (2 * τ))]
        exact (mul_le_mul_of_nonneg_left (by linarith : D₃ ≤ M) (by positivity)).trans_eq
          (by field_simp [hτ.ne'])
      have hcoef_norm : ‖(((η pq.2.1 * deriv θ pq.2.2 + θ pq.2.2 * Δ η pq.2.1 : ℝ) : ℂ) +
          (((θ pq.2.2 / τ : ℝ) : ℂ) * complexDotSub (∇ η pq.2.1) pq.2.1 pq.1))‖ ≤
          M + M * τ⁻¹ := by
        rw [hdθ0, mul_zero, zero_add]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hτ, div_eq_mul_inv, mul_right_comm]
        exact add_le_add (by linarith : D₁ ≤ M)
          (mul_le_mul_of_nonneg_right (by linarith : D₂ ≤ M) (inv_nonneg.mpr hτ.le))
      refine ⟨?_, ?_⟩
      · simp only [complexCaloricCutKernel, hle, ↓reduceIte]
        rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_right hcoef_norm (norm_nonneg _)).trans_eq (by ring)).trans
          ((add_le_add (mul_le_mul_of_nonneg_left hG0 hM_pos.le)
            (mul_le_mul_of_nonneg_left hG1 hM_pos.le)).trans_eq (by dsimp [Maj₀, τ]; ring))
      · simp only [complexCaloricCutKernelDeriv, hle, ↓reduceIte]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos hτ, div_eq_mul_inv]
        have ht_a : ‖(((η pq.2.1 * deriv θ pq.2.2 + θ pq.2.2 * Δ η pq.2.1 : ℝ) : ℂ) +
              (((θ pq.2.2 / τ : ℝ) : ℂ) * complexDotSub (∇ η pq.2.1) pq.2.1 pq.1))‖ *
            ‖complexHeatGaussDeriv τ pq.2.1 pq.1‖ ≤
            (M ^ 2 / 2) * (c_π * (c ^ (a₀ - 1) * |rpowExpNegInv (a₀ - 1) (τ / c)|)) +
            (M ^ 2 / 2) * (c_π * (c ^ (a₀ - 2) * |rpowExpNegInv (a₀ - 2) (τ / c)|)) := by
          have hring : (M + M * τ⁻¹) * ((M / 2) * (τ⁻¹ * ‖complexHeatGauss τ pq.2.1 pq.1‖)) =
              (M ^ 2 / 2) * (τ⁻¹ * ‖complexHeatGauss τ pq.2.1 pq.1‖) +
                (M ^ 2 / 2) * ((τ⁻¹ * τ⁻¹) * ‖complexHeatGauss τ pq.2.1 pq.1‖) := by ring
          exact ((mul_le_mul hcoef_norm hgd_le (norm_nonneg _) (by positivity)).trans_eq
            hring).trans (add_le_add (mul_le_mul_of_nonneg_left hG1 (by positivity))
              (mul_le_mul_of_nonneg_left hG2 (by positivity)))
        have ht_b : (|θ pq.2.2| * τ⁻¹ * ‖complexHeatGauss τ pq.2.1 pq.1‖) *
            ‖∑ i : Fin n, ((∇ η pq.2.1 i : ℝ) : ℂ) • pr i‖ ≤
            (M ^ 2 / 2) * (c_π * (c ^ (a₀ - 1) * |rpowExpNegInv (a₀ - 1) (τ / c)|)) := by
          have hD4_le : D₄ ≤ M ^ 2 / 2 :=
            (by linarith : D₄ ≤ M).trans (by nlinarith [show (2 : ℝ) ≤ M from le_max_right _ _])
          exact (((by ring : (|θ pq.2.2| * τ⁻¹ * _) * _ = D₄ * (τ⁻¹ * _)).trans_le
            (mul_le_mul_of_nonneg_right hD4_le (by positivity)))).trans
            (mul_le_mul_of_nonneg_left hG1 (by positivity))
        have hnn2 : 0 ≤ c_π * (c ^ (a₀ - 2) * |rpowExpNegInv (a₀ - 2) (τ / c)|) :=
          mul_nonneg hc_π.le (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (abs_nonneg _))
        exact (add_le_add ht_a ht_b).trans (by dsimp [Maj₁, τ]; nlinarith)
  have hval0 : complexCaloricCutKernel η θ t z₀ (y₀, t) = 0 := by simp [complexCaloricCutKernel]
  have hdval0 : complexCaloricCutKernelDeriv η θ t z₀ (y₀, t) = 0 := by
    simp [complexCaloricCutKernelDeriv]
  have hlim0 := squeeze_zero_norm' (hbound.mono fun _ h ↦ h.1) hMaj₀_lim
  have hlim1 := squeeze_zero_norm' (hbound.mono fun _ h ↦ h.2) hMaj₁_lim
  refine ⟨?_, ?_⟩
  · change Tendsto _ _ (𝓝 (complexCaloricCutKernel η θ t z₀ (y₀, t))); rwa [hval0]
  · change Tendsto _ _ (𝓝 (complexCaloricCutKernelDeriv η θ t z₀ (y₀, t))); rwa [hdval0]

/-- Joint continuity of `complexCaloricCutKernel` and `complexCaloricCutKernelDeriv` on
`ball (complexifySpace n x₀) δ' ×ˢ univ`, including across `q.2 = t`. -/
private lemma continuousOn_complexCaloricCutKernel_pair
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ t : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀) (ht₀t : t₀ < t) :
    ContinuousOn
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)
          t pq.1 pq.2)
      (ball (complexifySpace n x₀) (r₁ / (4 * ((n : ℝ) + 1))) ×ˢ univ) ∧
    ContinuousOn
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernelDeriv (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀)
          t pq.1 pq.2)
      (ball (complexifySpace n x₀) (r₁ / (4 * ((n : ℝ) + 1))) ×ˢ univ) := by
  obtain ⟨hsum_cont, hdot_cont, hvec1_cont, hvec2_cont, hA_cont⟩ :=
    continuous_complexCut_pieces x₀ r₁ r₂ a' t₀
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  set δ' : ℝ := r₁ / (4 * ((n : ℝ) + 1))
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_temporalTransition a' t₀
  set S_lt : Set ((Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ)) := {pq | pq.2.2 < t}
  have hS_lt_open : IsOpen S_lt := isOpen_lt continuous_snd.snd continuous_const
  have hgauss_lt : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexHeatGauss (t - pq.2.2) pq.2.1 pq.1) S_lt := by
    have hpow : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        (((4 * Real.pi * (t - pq.2.2)) ^ (-(n : ℝ) / 2) : ℝ) : ℂ)) S_lt :=
      Complex.continuous_ofReal.comp_continuousOn
        (((continuous_const.mul (continuous_const.sub continuous_snd.snd)).continuousOn).rpow_const
          fun _ hq ↦ Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq)).ne')
    have hinv : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        ((-(1 / (4 * (t - pq.2.2))) : ℝ) : ℂ)) S_lt :=
      Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div
        (continuousOn_const.mul (continuous_const.sub continuous_snd.snd).continuousOn)
        fun _ hq ↦ (mul_pos (by norm_num) (sub_pos.mpr hq)).ne').neg)
    exact hpow.mul (Complex.continuous_exp.comp_continuousOn (hinv.mul hsum_cont.continuousOn))
  have hgderiv_lt : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexHeatGaussDeriv (t - pq.2.2) pq.2.1 pq.1) S_lt :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.div
      (continuousOn_const.mul (continuous_const.sub continuous_snd.snd).continuousOn)
      fun _ hq ↦ (mul_pos (by norm_num) (sub_pos.mpr hq)).ne').neg)).mul hgauss_lt).smul
      hvec1_cont.continuousOn
  have hB_lt : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      ((θ pq.2.2 / (t - pq.2.2) : ℝ) : ℂ)) S_lt :=
    Complex.continuous_ofReal.comp_continuousOn
      ((hθ.continuous.comp continuous_snd.snd).continuousOn.div
        (continuous_const.sub continuous_snd.snd).continuousOn fun _ hq ↦ (sub_pos.mpr hq).ne')
  have hK_lt : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexCaloricCutKernel η θ t pq.1 pq.2) S_lt :=
    ((hA_cont.continuousOn.add (hB_lt.mul hdot_cont.continuousOn)).mul hgauss_lt).congr
      fun pq (hpq : pq.2.2 < t) ↦ by simp [complexCaloricCutKernel, not_le.mpr hpq]
  have hK'_lt : ContinuousOn (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      complexCaloricCutKernelDeriv η θ t pq.1 pq.2) S_lt :=
    (((hA_cont.continuousOn.add (hB_lt.mul hdot_cont.continuousOn)).smul hgderiv_lt).add
      ((hB_lt.mul hgauss_lt).smul hvec2_cont.continuousOn)).congr
      fun pq (hpq : pq.2.2 < t) ↦ by simp [complexCaloricCutKernelDeriv, not_le.mpr hpq]
  suffices hpt : ∀ pq₀ ∈ ball (complexifySpace n x₀) δ' ×ˢ univ,
      ContinuousAt (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernel η θ t pq.1 pq.2) pq₀ ∧
      ContinuousAt (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        complexCaloricCutKernelDeriv η θ t pq.1 pq.2) pq₀ from
    ⟨fun pq hpq ↦ (hpt pq hpq).1.continuousWithinAt,
      fun pq hpq ↦ (hpt pq hpq).2.continuousWithinAt⟩
  rintro ⟨z₀, y₀, s₀⟩ ⟨hz₀, -⟩
  rcases lt_trichotomy s₀ t with hs_lt | hs_eq | hs_gt
  · exact ⟨hK_lt.continuousAt (hS_lt_open.mem_nhds hs_lt),
      hK'_lt.continuousAt (hS_lt_open.mem_nhds hs_lt)⟩
  · subst s₀
    by_cases hy₀ : y₀ ∈ ball x₀ r₁
    · have ht₀_nhds : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
          t₀ < pq.2.2 := (isOpen_lt continuous_const continuous_snd.snd).mem_nhds ht₀t
      have hball_nhds : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
          pq.2.1 ∈ ball x₀ r₁ := (isOpen_ball.preimage continuous_snd.fst).mem_nhds hy₀
      have hzero : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, t)),
          complexCaloricCutKernel η θ t pq.1 pq.2 = 0 ∧
            complexCaloricCutKernelDeriv η θ t pq.1 pq.2 = 0 := by
        filter_upwards [ht₀_nhds, hball_nhds] with pq hpq_t hpq_y
        have hθ1 : θ =ᶠ[𝓝 pq.2.2] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset (Ioi_mem_nhds hpq_t) fun r (hr : t₀ < r) ↦
            temporalTransition_eq_one hat₀ hr.le
        have hdθ0 : deriv θ pq.2.2 = 0 := by rw [hθ1.deriv_eq, deriv_const]
        have hη1 : η =ᶠ[𝓝 pq.2.1] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds hpq_y) fun w hw ↦
            spatialRadialCutoff_eq_one hr₁.le hr₁₂ (ball_subset_closedBall hw)
        have hg0 : ∇ η pq.2.1 = 0 := by
          simp only [_root_.gradient, hη1.fderiv_eq, fderiv_const_apply, map_zero]
        have hΔ0 : Δ η pq.2.1 = 0 := by
          rw [(laplacian_congr_nhds hη1).self_of_nhds, laplacian_const, Pi.zero_apply]
        have hdot0 : complexDotSub 0 pq.2.1 pq.1 = 0 := by simp [complexDotSub]
        by_cases hle : t ≤ pq.2.2
        · simp [complexCaloricCutKernel, complexCaloricCutKernelDeriv, hle]
        · refine ⟨?_, ?_⟩
          · simp [complexCaloricCutKernel, hle, hdθ0, hΔ0, hg0, hdot0]
          · ext v
            simp [complexCaloricCutKernelDeriv, hle, hdθ0, hΔ0, hg0, hdot0]
      exact ⟨(continuousAt_const (y := (0 : ℂ))).congr (hzero.mono fun _ h ↦ h.1.symm),
        (continuousAt_const (y := (0 : (Fin n → ℂ) →L[ℂ] ℂ))).congr
          (hzero.mono fun _ h ↦ h.2.symm)⟩
    · exact continuousAt_complexCaloricCutKernel_at_top_outside hr₁ hat₀ ht₀t hy₀ hz₀
  · have hgt_nhds : ∀ᶠ pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) in 𝓝 (z₀, (y₀, s₀)),
        t < pq.2.2 :=
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds hs_gt
    exact ⟨(continuousAt_const (y := (0 : ℂ))).congr
        (hgt_nhds.mono fun _ h ↦ by simp [complexCaloricCutKernel, h.le]),
      (continuousAt_const (y := (0 : (Fin n → ℂ) →L[ℂ] ℂ))).congr
        (hgt_nhds.mono fun _ h ↦ by simp [complexCaloricCutKernelDeriv, h.le])⟩

/-- **Spatial real-analyticity of continuous heat viscosity solutions**:
every continuous viscosity solution `u` of $\partial_t u - \Delta u = 0$ on an open cylinder
`Ω ×ˢ I ⊆ ℝⁿ × ℝ` is real-analytic in space on `Ω` at every fixed time `t ∈ I`. -/
theorem analyticOnNhd_space_of_isHeatViscositySolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hvisc : IsHeatViscositySolutionOn Ω I u) {t : ℝ} (ht : t ∈ I) :
    AnalyticOnNhd ℝ (fun x ↦ u x t) Ω := by
  intro x₀ hx₀
  rcases eq_or_ne n 0 with rfl | _hn
  · exact analyticAt_const.congr
      (Eventually.of_forall fun y ↦ congrArg (fun x ↦ u x t) (Subsingleton.elim x₀ y))
  obtain ⟨r_raw, hr_raw, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨ε_raw, hε_raw, hball_I⟩ := Metric.isOpen_iff.mp hI t ht
  let r₁ : ℝ := r_raw / 4; let r₂ : ℝ := r_raw / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  let a' : ℝ := t - 3 * ε_raw / 4; let t₀ : ℝ := t - ε_raw / 2; let b₁ : ℝ := t + ε_raw / 2
  have hat₀ : a' < t₀ := by dsimp [a', t₀]; linarith
  have ht_in : t ∈ Ioo t₀ b₁ := ⟨by dsimp [t₀]; linarith, by dsimp [b₁]; linarith⟩
  let B : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall x₀ r₂ ×ˢ Icc a' b₁
  have hB_cpt : IsCompact B := (isCompact_closedBall x₀ r₂).prod isCompact_Icc
  have hB_sub : B ⊆ Ω ×ˢ I := fun q hq ↦
    ⟨hball_Ω (mem_ball.mpr ((mem_closedBall.mp hq.1).trans_lt (by dsimp [r₂]; linarith))),
      hball_I (mem_ball.mpr (by
        have hq2 : a' ≤ q.2 ∧ q.2 ≤ b₁ := hq.2
        dsimp only [a', b₁] at hq2
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hq2.1, hε_raw], by linarith [hq2.2, hε_raw]⟩))⟩
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  let δ' : ℝ := r₁ / (4 * ((n : ℝ) + 1))
  let δ : ℝ := δ' / 2
  have hδ : 0 < δ := by dsimp [δ, δ']; positivity
  have hδ_lt : δ < δ' := half_lt_self (by dsimp [δ']; positivity)
  obtain ⟨hK_cont, hK'_cont⟩ :=
    continuousOn_complexCaloricCutKernel_pair (x₀ := x₀) (r₂ := r₂) hr₁ hr₁₂ hat₀ ht_in.1
  have hsub_dom : closedBall (complexifySpace n x₀) δ ×ˢ B ⊆
      ball (complexifySpace n x₀) δ' ×ˢ univ :=
    Set.prod_mono (closedBall_subset_ball hδ_lt) (subset_univ B)
  have hK_cpt : IsCompact (closedBall (complexifySpace n x₀) δ ×ˢ B) :=
    (isCompact_closedBall _ _).prod hB_cpt
  have hu_c_cont : ContinuousOn
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ (u pq.2.1 pq.2.2 : ℂ))
      (closedBall (complexifySpace n x₀) δ ×ˢ B) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((hu.mono hB_sub).comp continuous_snd.continuousOn fun _ hpq ↦ hpq.2)
  have hF0_cont : ContinuousOn
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        (u pq.2.1 pq.2.2 : ℂ) * complexCaloricCutKernel η θ t pq.1 pq.2)
      (closedBall (complexifySpace n x₀) δ ×ˢ B) :=
    hu_c_cont.mul (hK_cont.mono hsub_dom)
  have hF1_cont : ContinuousOn
      (fun pq : (Fin n → ℂ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
        (u pq.2.1 pq.2.2 : ℂ) • complexCaloricCutKernelDeriv η θ t pq.1 pq.2)
      (closedBall (complexifySpace n x₀) δ ×ˢ B) :=
    hu_c_cont.smul (hK'_cont.mono hsub_dom)
  obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn hF1_cont
  let F : (Fin n → ℂ) → ℂ := fun z ↦
    ∫ q in B, (u q.1 q.2 : ℂ) * complexCaloricCutKernel η θ t z q
  have hF_diff : DifferentiableOn ℂ F (ball (complexifySpace n x₀) δ) := by
    intro z₀ hz₀
    have hz₀_cb : z₀ ∈ closedBall (complexifySpace n x₀) δ := ball_subset_closedBall hz₀
    have h_meas : ∀ z ∈ ball (complexifySpace n x₀) δ, AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (u q.1 q.2 : ℂ) * complexCaloricCutKernel η θ t z q) (volume.restrict B) := fun z hz ↦
      (hF0_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq ↦ ⟨ball_subset_closedBall hz, hq⟩).aestronglyMeasurable
        hB_cpt.isClosed.measurableSet
    have h_meas' : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (u q.1 q.2 : ℂ) • complexCaloricCutKernelDeriv η θ t z₀ q) (volume.restrict B) :=
      (hF1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq ↦ ⟨hz₀_cb, hq⟩).aestronglyMeasurable hB_cpt.isClosed.measurableSet
    have h_int : Integrable (fun q ↦ (u q.1 q.2 : ℂ) * complexCaloricCutKernel η θ t z₀ q)
        (volume.restrict B) :=
      (hF0_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun q hq ↦ ⟨hz₀_cb, hq⟩).integrableOn_compact hB_cpt
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z q ↦ (u q.1 q.2 : ℂ) * complexCaloricCutKernel η θ t z q)
      (F' := fun z q ↦ (u q.1 q.2 : ℂ) • complexCaloricCutKernelDeriv η θ t z q)
      (bound := fun _ ↦ M₁) (isOpen_ball.mem_nhds hz₀)
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz₀) h_meas) h_int h_meas' ?_
      (integrableOn_const (hs := hB_cpt.measure_lt_top.ne)) ?_).differentiableAt
      |>.differentiableWithinAt
    · filter_upwards [ae_restrict_mem hB_cpt.isClosed.measurableSet] with q hq z hz
      exact hM₁ (z, q) ⟨ball_subset_closedBall hz, hq⟩
    · exact Eventually.of_forall fun q z _ ↦
        (hasFDerivAt_complexCaloricCutKernel η θ t q z).const_mul (u q.1 q.2 : ℂ)
  have hF_ana : AnalyticAt ℂ F (complexifySpace n x₀) :=
    hF_diff.analyticAt_of_finiteDimensional (ball_mem_nhds _ hδ)
  have hreal_ana : AnalyticAt ℝ (fun x ↦ (F (complexifySpace n x)).re) x₀ :=
    (Complex.reCLM.analyticAt _).comp
      (hF_ana.restrictScalars.comp ((complexifySpace n).analyticAt x₀))
  refine hreal_ana.congr ?_
  filter_upwards [ball_mem_nhds x₀ (lt_min hr₁ hδ)] with x hx
  have hduhamel := caloric_eq_setIntegral_cutKernel_of_isHeatViscositySolutionOn
    hΩ hI hu hvisc hr₁.le hr₁₂ hat₀ hB_sub (ball_subset_ball (min_le_left _ _) hx) ht_in
  have hF_real : F (complexifySpace n x) = ((u x t : ℝ) : ℂ) := by
    dsimp only [F]
    have hcongr : (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (u q.1 q.2 : ℂ) * complexCaloricCutKernel η θ t (complexifySpace n x) q) =
        fun q ↦ ((caloricCutKernel η θ (x, t) q * u q.1 q.2 : ℝ) : ℂ) := by
      ext q; rw [complexCaloricCutKernel_complexifySpace, ← Complex.ofReal_mul, mul_comm]
    rw [hcongr, integral_complex_ofReal, ← hduhamel]
  simp [hF_real]

/-- **Spatial real-analyticity of classical $C^{2,1}$ caloric functions**:
every continuous solution $u$ of $\partial_t u = a^2 \Delta u$ ($a \neq 0$) on an open cylinder
`Ω ×ˢ I ⊆ ℝⁿ × ℝ` that is differentiable in $t$ and $C^2$ in $x$ is real-analytic in space on
`Ω` at every fixed time `t ∈ I`. -/
theorem analyticOnNhd_space_of_caloric
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu_cont : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hu_t : ∀ x ∈ Ω, ∀ s ∈ I, DifferentiableAt ℝ (fun r ↦ u x r) s)
    (hu_x : ∀ x ∈ Ω, ∀ s ∈ I, ContDiffAt ℝ 2 (fun y ↦ u y s) x)
    (hu_pde : ∀ x ∈ Ω, ∀ s ∈ I, deriv (fun r ↦ u x r) s = a ^ 2 * Δ (fun y ↦ u y s) x)
    {t : ℝ} (ht : t ∈ I) :
    AnalyticOnNhd ℝ (fun x ↦ u x t) Ω := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  let I₁ : Set ℝ := (fun τ : ℝ ↦ τ / a ^ 2) ⁻¹' I
  have hI₁ : IsOpen I₁ := hI.preimage (continuous_id.div_const (a ^ 2))
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x τ ↦ u x (τ / a ^ 2)
  have hv_cont : ContinuousOn (Function.uncurry v) (Ω ×ˢ I₁) :=
    hu_cont.comp (continuous_fst.prodMk (continuous_snd.div_const (a ^ 2))).continuousOn
      fun p hp ↦ ⟨hp.1, hp.2⟩
  have hv_t : ∀ x ∈ Ω, ∀ τ ∈ I₁, DifferentiableAt ℝ (fun σ ↦ v x σ) τ := fun x hx τ hτ ↦
    (hu_t x hx (τ / a ^ 2) hτ).comp τ ((differentiableAt_id).div_const (a ^ 2))
  have hv_x : ∀ x ∈ Ω, ∀ τ ∈ I₁, ContDiffAt ℝ 2 (fun y ↦ v y τ) x := fun x hx τ hτ ↦
    hu_x x hx (τ / a ^ 2) hτ
  have hv_pde : ∀ x ∈ Ω, ∀ τ ∈ I₁, deriv (fun σ ↦ v x σ) τ = Δ (fun y ↦ v y τ) x :=
    fun x hx τ hτ ↦ by
      have hd := ((hu_t x hx (τ / a ^ 2) hτ).hasDerivAt.comp τ
        ((hasDerivAt_id' τ).div_const (a ^ 2))).deriv
      dsimp only [v, Function.comp_def] at hd ⊢
      rw [hd, hu_pde x hx (τ / a ^ 2) hτ]
      field_simp [ha2.ne']
  have hvisc : IsHeatViscositySolutionOn Ω I₁ v :=
    isHeatViscositySolutionOn_of_classical hΩ hI₁ hv_t hv_x hv_pde
  have ht₁ : a ^ 2 * t ∈ I₁ := by
    change a ^ 2 * t / a ^ 2 ∈ I
    simpa [mul_div_cancel_left₀ _ ha2.ne'] using ht
  have hv_ana := analyticOnNhd_space_of_isHeatViscositySolutionOn hΩ hI₁ hv_cont hvisc ht₁
  simpa [v, mul_div_cancel_left₀ _ ha2.ne'] using hv_ana

end SpatialAnalyticity

/-! ### Section 2: 1D Moving-Boundary Domains and Topological Closure -/

section MovingDomains

/-- Open 1D moving-boundary domain `{(x, t) | t ∈ (0, T) ∧ x ∈ (0, s(t))}`. -/
def movingOpenDomain (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Ioo 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2)}

/-- Definitional unfolding of `movingOpenDomain`. -/
theorem movingOpenDomain_def (s : ℝ → ℝ) (T : ℝ) :
    movingOpenDomain s T = {p | p.2 ∈ Set.Ioo 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2)} := by
  rw [movingOpenDomain]

@[simp, grind =]
theorem mem_movingOpenDomain {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingOpenDomain s T ↔ p.2 ∈ Set.Ioo 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2) := by
  rw [movingOpenDomain_def]
  rfl

/-- Closed 1D moving-boundary domain `{(x, t) | t ∈ [0, T] ∧ x ∈ [0, s(t)]}`. -/
def movingClosedDomain (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s p.2)}

/-- Definitional unfolding of `movingClosedDomain`. -/
theorem movingClosedDomain_def (s : ℝ → ℝ) (T : ℝ) :
    movingClosedDomain s T = {p | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s p.2)} := by
  rw [movingClosedDomain]

@[simp, grind =]
theorem mem_movingClosedDomain {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingClosedDomain s T ↔ p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s p.2) := by
  rw [movingClosedDomain_def]
  rfl

private lemma movingOpenDomain_subset_movingClosedDomain (s : ℝ → ℝ) (T : ℝ) :
    movingOpenDomain s T ⊆ movingClosedDomain s T := fun _ hp ↦
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

private lemma isClosed_movingClosedDomain {s : ℝ → ℝ} {T : ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T)) :
    IsClosed (movingClosedDomain s T) := by
  refine isClosed_of_closure_subset fun p hp ↦ ?_
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hp
  have hu2_lim : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_lim
  have hu1_lim : Tendsto (fun k ↦ (u k).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_lim
  have hp2 : p.2 ∈ Icc 0 T :=
    isClosed_Icc.mem_of_tendsto hu2_lim (Eventually.of_forall fun k ↦ (hu_mem k).1)
  have hs_lim : Tendsto (fun k ↦ s (u k).2) atTop (𝓝 (s p.2)) :=
    (hs_cont p.2 hp2).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu2_lim, Eventually.of_forall fun k ↦ (hu_mem k).1⟩)
  exact ⟨hp2, ge_of_tendsto' hu1_lim fun k ↦ (hu_mem k).2.1,
    le_of_tendsto_of_tendsto hu1_lim hs_lim (Eventually.of_forall fun k ↦ (hu_mem k).2.2)⟩

/-- For `T > 0` and a positive continuous curve `s` on `[0, T]`, the open moving domain
`movingOpenDomain s T` is dense in `movingClosedDomain s T`. -/
theorem movingOpenDomain_dense_in_movingClosedDomain {s : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t) :
    movingClosedDomain s T ⊆ closure (movingOpenDomain s T) := by
  intro p hp
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by dsimp [θ]; positivity
  have hθ_lt1 : ∀ k : ℕ, θ k < 1 := fun k ↦ by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    simpa [θ] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  let t_seq : ℕ → ℝ := fun k ↦ (1 - θ k) * p.2 + θ k * (T / 2)
  have ht_mem : ∀ k : ℕ, t_seq k ∈ Ioo 0 T := fun k ↦ by
    refine ⟨?_, ?_⟩ <;> dsimp [t_seq] <;> nlinarith [hp.1.1, hp.1.2, hθ_pos k, hθ_lt1 k]
  have ht_lim : Tendsto t_seq atTop (𝓝 p.2) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).mul_const p.2).add
      (hθ_lim.mul_const (T / 2))
    simpa [t_seq] using h
  have hs_lim : Tendsto (fun k ↦ s (t_seq k)) atTop (𝓝 (s p.2)) :=
    (hs_cont p.2 hp.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht_lim, Eventually.of_forall fun k ↦ Ioo_subset_Icc_self (ht_mem k)⟩)
  have hsp_pos : 0 < s p.2 := hs_pos p.2 hp.1
  let x_seq : ℕ → ℝ := fun k ↦ ((1 - θ k) * (p.1 / s p.2) + θ k * (2⁻¹ : ℝ)) * s (t_seq k)
  have hfrac_lo : 0 ≤ p.1 / s p.2 := div_nonneg hp.2.1 hsp_pos.le
  have hfrac_hi : p.1 / s p.2 ≤ 1 := (div_le_one hsp_pos).mpr hp.2.2
  have hx_mem : ∀ k : ℕ, x_seq k ∈ Ioo 0 (s (t_seq k)) := fun k ↦ by
    have hstk : 0 < s (t_seq k) := hs_pos (t_seq k) (Ioo_subset_Icc_self (ht_mem k))
    have hα_lo : 0 < (1 - θ k) * (p.1 / s p.2) + θ k * (2⁻¹ : ℝ) := by
      nlinarith [hθ_pos k, hθ_lt1 k]
    have hα_hi : (1 - θ k) * (p.1 / s p.2) + θ k * (2⁻¹ : ℝ) < 1 := by
      nlinarith [hθ_pos k, hθ_lt1 k]
    exact ⟨mul_pos hα_lo hstk, mul_lt_of_lt_one_left hstk hα_hi⟩
  have hx_lim : Tendsto x_seq atTop (𝓝 p.1) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hθ_lim).mul_const (p.1 / s p.2)).add
      (hθ_lim.mul_const (2⁻¹ : ℝ))).mul hs_lim
    simpa [x_seq, div_mul_cancel₀ _ hsp_pos.ne'] using h
  exact mem_closure_of_tendsto (hx_lim.prodMk_nhds ht_lim)
    (Eventually.of_forall fun k ↦ ⟨ht_mem k, hx_mem k⟩)

/-- For `T > 0` and a positive continuous curve `s` on `[0, T]`, the closure of
`movingOpenDomain s T` equals `movingClosedDomain s T`. -/
theorem closure_movingOpenDomain_eq {s : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t) :
    closure (movingOpenDomain s T) = movingClosedDomain s T :=
  Subset.antisymm
    (closure_minimal (movingOpenDomain_subset_movingClosedDomain s T)
      (isClosed_movingClosedDomain hs_cont))
    (movingOpenDomain_dense_in_movingClosedDomain hT hs_cont hs_pos)

end MovingDomains

/-! ### Section 3: Hill's 1D Lateral Cauchy Uniqueness Theorem on Moving Domains -/

section LateralCauchyUniqueness

/-- Canonical continuous linear equivalence `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
private def fin1CLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

@[simp]
private lemma fin1CLE_apply (y : EuclideanSpace ℝ (Fin 1)) : fin1CLE y = y.ofLp 0 :=
  rfl

@[simp]
private lemma fin1CLE_symm_ofLp_zero (x : ℝ) : (fin1CLE.symm x).ofLp 0 = x :=
  rfl

@[simp]
private lemma fin1CLE_symm_self (y : EuclideanSpace ℝ (Fin 1)) : fin1CLE.symm (y.ofLp 0) = y := by
  apply fin1CLE.injective; simp

private lemma laplacian_comp_fin1CLE (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    Δ (f ∘ fin1CLE) y = iteratedDeriv 2 f (y.ofLp 0) := by
  rw [TauCeti.laplacian_comp_continuousLinearEquiv_right_apply fin1CLE
    (EuclideanSpace.basisFun (Fin 1) ℝ) f y, Fin.sum_univ_one]
  have hb : fin1CLE (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1 := by simp [fin1CLE]
  rw [hb, fin1CLE_apply, iteratedDeriv_eq_iteratedFDeriv]
  congr 1; ext j; fin_cases j <;> rfl

private lemma iteratedDeriv_two_neg (f : ℝ → ℝ) (x₀ : ℝ) :
    iteratedDeriv 2 (fun x ↦ -f x) x₀ = -iteratedDeriv 2 f x₀ := by
  let y₀ := fin1CLE.symm x₀
  have h1 := laplacian_comp_fin1CLE (fun x ↦ -f x) y₀
  have h2 := laplacian_comp_fin1CLE f y₀
  rw [fin1CLE_symm_ofLp_zero] at h1 h2
  rw [← h1, ← h2, show ((fun x ↦ -f x) ∘ fin1CLE) = -(f ∘ fin1CLE) from rfl,
    laplacian_neg, Pi.neg_apply]

private lemma iteratedDeriv_two_sub {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ 2 f x₀) (hg : ContDiffAt ℝ 2 g x₀) :
    iteratedDeriv 2 (fun x ↦ f x - g x) x₀ = iteratedDeriv 2 f x₀ - iteratedDeriv 2 g x₀ := by
  let y₀ := fin1CLE.symm x₀
  have h1 := laplacian_comp_fin1CLE (fun x ↦ f x - g x) y₀
  have h2 := laplacian_comp_fin1CLE f y₀
  have h3 := laplacian_comp_fin1CLE g y₀
  rw [fin1CLE_symm_ofLp_zero] at h1 h2 h3
  have hf' : ContDiffAt ℝ 2 (f ∘ fin1CLE) y₀ :=
    (show ContDiffAt ℝ 2 f (fin1CLE y₀) by simpa [y₀] using hf).comp y₀ fin1CLE.contDiff.contDiffAt
  have hg' : ContDiffAt ℝ 2 (g ∘ fin1CLE) y₀ :=
    (show ContDiffAt ℝ 2 g (fin1CLE y₀) by simpa [y₀] using hg).comp y₀ fin1CLE.contDiff.contDiffAt
  have hfd : fderiv ℝ (fun z ↦ (f ∘ fin1CLE) z - (g ∘ fin1CLE) z) =ᶠ[𝓝 y₀]
      fun z ↦ fderiv ℝ (f ∘ fin1CLE) z - fderiv ℝ (g ∘ fin1CLE) z := by
    filter_upwards [(hf'.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num),
      (hg'.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)] with z h1 h2
    exact fderiv_sub h1 h2
  rw [← h1, ← h2, ← h3, show ((fun x ↦ f x - g x) ∘ fin1CLE) =
      fun z ↦ (f ∘ fin1CLE) z - (g ∘ fin1CLE) z from rfl,
    TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    hfd.fderiv_eq, fderiv_fun_sub ((hf'.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
      ((hg'.fderiv_right (by norm_num)).differentiableAt one_ne_zero), map_sub]

private lemma iteratedDeriv_two_nonpos_of_isLocalMax {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) :
    iteratedDeriv 2 g x₀ ≤ 0 := by
  let y₀ : EuclideanSpace ℝ (Fin 1) := fin1CLE.symm x₀
  have hg' : ContDiffAt ℝ 2 (g ∘ fin1CLE) y₀ :=
    (show ContDiffAt ℝ 2 g (fin1CLE y₀) by simpa [y₀] using hg).comp y₀ fin1CLE.contDiff.contDiffAt
  have hmax' : IsLocalMax (g ∘ fin1CLE) y₀ := by
    have h1 : IsLocalMax g (fin1CLE y₀) := by simpa [y₀] using hmax
    filter_upwards [fin1CLE.continuous.continuousAt.eventually h1] with y hy
    exact hy
  have hΔ := TauCeti.laplacian_nonpos_of_isLocalMax hg' hmax'
  rwa [laplacian_comp_fin1CLE, fin1CLE_symm_ofLp_zero] at hΔ

/-- Right-sided second-order Taylor sign test: if `g ∈ C^2(ℝ)` satisfies `g(x₀) = 0`,
`g'(x₀) = 0`, and `g(x) ≥ 0` for `x > x₀` near `x₀`, then `g''(x₀) ≥ 0`. -/
private lemma iteratedDeriv_two_nonneg_of_right_nonneg {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : g x₀ = 0) (hd0 : deriv g x₀ = 0)
    (hpos : ∀ᶠ x in 𝓝[>] x₀, 0 ≤ g x) :
    0 ≤ iteratedDeriv 2 g x₀ := by
  have h2eq : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2eq]
  by_contra hlt
  push Not at hlt
  have hdd_cont : Continuous (deriv (deriv g)) := by
    rw [← h2eq]; exact hg.continuous_iteratedDeriv' 2
  have hd_cont : Continuous (deriv g) := by
    rw [← iteratedDeriv_one]; exact (hg.of_le one_le_two).continuous_iteratedDeriv' 1
  have hneg : ∀ᶠ x in 𝓝 x₀, deriv (deriv g) x < 0 := (isOpen_Iio.preimage hdd_cont).mem_nhds hlt
  have hcomb : ∀ᶠ x in 𝓝[>] x₀, 0 ≤ g x ∧ deriv (deriv g) x < 0 :=
    hpos.and (hneg.filter_mono nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff] at hcomb
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcomb
  let x₁ : ℝ := x₀ + δ / 2
  have hx₀₁ : x₀ < x₁ := by dsimp [x₁]; linarith
  have hx₁_dist : dist x₁ x₀ < δ := by
    rw [Real.dist_eq, show x₁ - x₀ = δ / 2 by dsimp [x₁]; ring, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have h_anti_d : StrictAntiOn (deriv g) (Icc x₀ x₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x₁) hd_cont.continuousOn ?_
    rw [interior_Icc]
    exact fun y hy ↦ (hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; dsimp [x₁] at hy; linarith [hy.2]) hy.1).2
  have h_anti_g : StrictAntiOn g (Icc x₀ x₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x₁) hg.continuous.continuousOn ?_
    rw [interior_Icc]
    intro y hy
    have hlt_d := h_anti_d ⟨le_rfl, hx₀₁.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
    rwa [hd0] at hlt_d
  have hg_neg : g x₁ < 0 := by
    have h := h_anti_g ⟨le_rfl, hx₀₁.le⟩ ⟨hx₀₁.le, le_rfl⟩ hx₀₁
    rwa [hg0] at h
  linarith [(hδ hx₁_dist hx₀₁).1]

/-- Zero-extension of `w` across the moving boundary `x = s(t)`. -/
private def lateralZeroExt (s : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < s t then w x t else 0

private lemma continuousOn_lateralZeroExt
    {s : ℝ → ℝ} {T R : ℝ} {w : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hw_cont : ContinuousOn (Function.uncurry w) (movingClosedDomain s T))
    (hw_dir : ∀ t ∈ Set.Ioo 0 T, w (s t) t = 0) :
    ContinuousOn (Function.uncurry (lateralZeroExt s w)) (Set.Ioo 0 R ×ˢ Set.Ioo 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hs_at : ContinuousAt s t₀ := hs_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  rcases lt_trichotomy x₀ (s t₀) with hlt | heq | hgt
  · have hopen_mem : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p ∈ movingOpenDomain s T := by
      filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht₀),
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds hx₀.1),
        ((hs_at.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt).eventually
          (Ioi_mem_nhds (sub_pos.mpr hlt))] with p hp1 hp2 hp3
      exact ⟨hp1, hp2, sub_pos.mp hp3⟩
    refine (hw_cont.continuousAt (Filter.mem_of_superset hopen_mem
      (movingOpenDomain_subset_movingClosedDomain s T))).congr (Filter.EventuallyEq.symm ?_)
    filter_upwards [hopen_mem] with p hp
    change lateralZeroExt s w p.1 p.2 = w p.1 p.2
    simp [lateralZeroExt, hp.2.2]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hmem_closed : (x₀, t₀) ∈ movingClosedDomain s T :=
      ⟨Ioo_subset_Icc_self ht₀, hx₀.1.le, heq.le⟩
    have hw0 : w x₀ t₀ = 0 := by rw [heq, hw_dir t₀ ht₀]
    obtain ⟨δ₁, hδ₁, hδ₁_w⟩ :=
      Metric.continuousWithinAt_iff.mp (hw_cont (x₀, t₀) hmem_closed) ε hε
    let δ : ℝ := min δ₁ (min x₀ (min t₀ (T - t₀)))
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hx₀.1 (lt_min ht₀.1 (sub_pos.mpr ht₀.2)))
    refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
    have h0_val : lateralZeroExt s w x₀ t₀ = 0 := by simp [lateralZeroExt, heq]
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, h0_val, Real.dist_eq, sub_zero]
    by_cases hps : p.1 < s p.2
    · simp only [lateralZeroExt, hps, ↓reduceIte]
      have hp_x : |p.1 - x₀| < δ := by
        rw [← Real.dist_eq]; exact (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hp)
      have hp_t : |p.2 - t₀| < δ := by
        rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hp)
      have hd1 : δ ≤ δ₁ := min_le_left _ _
      have hdx : δ ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hdt0 : δ ≤ t₀ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hdtT : δ ≤ T - t₀ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at hp_x hp_t
      have hp_mem : p ∈ movingClosedDomain s T :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hps.le⟩⟩
      have h := hδ₁_w hp_mem (hp.trans_le hd1)
      rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hw0, Real.dist_eq,
        sub_zero] at h
    · simp [lateralZeroExt, hps, hε]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(continuous_fst.continuousAt.sub
      (hs_at.comp continuous_snd.continuousAt)).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))]
      with p hp
    have hgt' : s p.2 < p.1 := sub_pos.mp hp
    have hnot : ¬ p.1 < s p.2 := not_lt.mpr hgt'.le
    simp [Function.uncurry, lateralZeroExt, hnot]

/-- Boundary contact step at `x₀ = s t₀`: if a globally smooth `ψ` touches `lateralZeroExt s w`
from above at `(s t₀, t₀)`, then `∂_t ψ(x₀, t₀) - ∂_{xx} ψ(x₀, t₀) ≤ 0`. -/
private lemma lateralZeroExt_subsolution_boundary
    {s : ℝ → ℝ} {T : ℝ} {w ψ : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (heq : x₀ = s t₀)
    (hs_at : ContinuousAt s t₀) (hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T))
    (hw_dir : ∀ t ∈ Set.Ioo 0 T, w (s t) t = 0)
    (hw_neu : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt (fun x ↦ w x t) 0 (Set.Iic (s t)) (s t))
    (hψ_cd : ContDiff ℝ ⊤ (Function.uncurry ψ))
    (hψ_val : lateralZeroExt s w x₀ t₀ = ψ x₀ t₀)
    (hle_real : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), lateralZeroExt s w p.1 p.2 ≤ ψ p.1 p.2) :
    deriv (fun t ↦ ψ x₀ t) t₀ - iteratedDeriv 2 (fun x ↦ ψ x t₀) x₀ ≤ 0 := by
  have hψ0 : ψ x₀ t₀ = 0 := by simpa [lateralZeroExt, heq] using hψ_val.symm
  have hψx_cd : ContDiff ℝ 2 (fun x ↦ ψ x t₀) :=
    (hψ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hd_left : HasDerivWithinAt (fun x ↦ lateralZeroExt s w x t₀) 0 (Iic (s t₀)) (s t₀) := by
    refine (hw_neu t₀ ht₀).congr (fun x hx ↦ ?_) (by simp [lateralZeroExt, hw_dir t₀ ht₀])
    by_cases hxl : x < s t₀
    · simp [lateralZeroExt, hxl]
    · have hxeq : x = s t₀ := le_antisymm hx (not_lt.mp hxl)
      simp [lateralZeroExt, hxeq, hw_dir t₀ ht₀]
  have hd_right : HasDerivWithinAt (fun x ↦ lateralZeroExt s w x t₀) 0 (Ici (s t₀)) (s t₀) :=
    ((hasDerivAt_const (s t₀) (0 : ℝ)).hasDerivWithinAt).congr
      (fun _ (hx : s t₀ ≤ _) ↦ by simp [lateralZeroExt, not_lt.mpr hx]) (by simp [lateralZeroExt])
  have hd_ext : HasDerivAt (fun x ↦ lateralZeroExt s w x t₀) 0 x₀ := by
    rw [heq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := s t₀)]
    exact hd_left.union hd_right
  have hmax_x : IsLocalMax (fun x ↦ lateralZeroExt s w x t₀ - ψ x t₀) x₀ := by
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
      hle_real] with x hx
    dsimp only [id_eq] at hx; linarith
  have hd_ψx : deriv (fun x ↦ ψ x t₀) x₀ = 0 := by
    have h0 := hmax_x.deriv_eq_zero
    have hsub : deriv (fun x ↦ lateralZeroExt s w x t₀ - ψ x t₀) x₀ =
        0 - deriv (fun x ↦ ψ x t₀) x₀ :=
      (hd_ext.sub (hψx_cd.differentiable (by norm_num) x₀).hasDerivAt).deriv
    linarith
  have hs_diff_at : DifferentiableAt ℝ s t₀ :=
    (hs_diff t₀ ht₀).differentiableAt (isOpen_Ioo.mem_nhds ht₀)
  have hmin_γ : IsLocalMin (fun t ↦ ψ (s t) t) t₀ := by
    have hcurve : Tendsto (fun t : ℝ ↦ (s t, t)) (𝓝 t₀) (𝓝 (x₀, t₀)) := by
      rw [heq]; exact (hs_at.prodMk continuousAt_id).tendsto
    filter_upwards [hcurve.eventually hle_real] with t ht
    change lateralZeroExt s w (s t) t ≤ ψ (s t) t at ht
    have h0 : lateralZeroExt s w (s t) t = 0 := by simp [lateralZeroExt]
    rw [h0] at ht
    linarith [show ψ (s t₀) t₀ = 0 by rw [← heq]; exact hψ0]
  have hψ_fd : HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) (x₀, t₀))
      (x₀, t₀) := (hψ_cd.differentiable (by simp) (x₀, t₀)).hasFDerivAt
  have hx_part : deriv (fun x ↦ ψ x t₀) x₀ = fderiv ℝ (Function.uncurry ψ) (x₀, t₀) (1, 0) := by
    have hdir : HasDerivAt (fun x : ℝ ↦ (x, t₀)) (1, 0) x₀ :=
      HasDerivAt.prodMk (hasDerivAt_id' x₀) (hasDerivAt_const x₀ t₀)
    exact (hψ_fd.comp_hasDerivAt x₀ hdir).deriv
  have ht_part : deriv (fun t ↦ ψ x₀ t) t₀ = fderiv ℝ (Function.uncurry ψ) (x₀, t₀) (0, 1) := by
    have hdir : HasDerivAt (fun t : ℝ ↦ (x₀, t)) (0, 1) t₀ :=
      HasDerivAt.prodMk (hasDerivAt_const t₀ x₀) (hasDerivAt_id' t₀)
    exact (hψ_fd.comp_hasDerivAt t₀ hdir).deriv
  have hγ_hd : HasDerivAt (fun t ↦ ψ (s t) t)
      (fderiv ℝ (Function.uncurry ψ) (x₀, t₀) (deriv s t₀, 1)) t₀ := by
    let γ : ℝ → ℝ × ℝ := fun t ↦ (s t, t)
    have hψ_fd' : HasFDerivAt (Function.uncurry ψ)
        (fderiv ℝ (Function.uncurry ψ) (x₀, t₀)) (γ t₀) := by dsimp [γ]; rwa [← heq]
    have hdir : HasDerivAt γ (deriv s t₀, 1) t₀ :=
      HasDerivAt.prodMk (f₁ := fun t ↦ s t) hs_diff_at.hasDerivAt (hasDerivAt_id' t₀)
    exact hψ_fd'.comp_hasDerivAt t₀ hdir
  have hγ_zero : fderiv ℝ (Function.uncurry ψ) (x₀, t₀) (deriv s t₀, 1) = 0 := by
    rw [← hγ_hd.deriv]; exact hmin_γ.deriv_eq_zero
  have hvec_split : ((deriv s t₀, (1 : ℝ)) : ℝ × ℝ) =
      deriv s t₀ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hd_ψt : deriv (fun t ↦ ψ x₀ t) t₀ = 0 := by
    rw [hvec_split, map_add, map_smul, smul_eq_mul, ← hx_part, ← ht_part, hd_ψx,
      mul_zero, zero_add] at hγ_zero
    exact hγ_zero
  have hright_nn : ∀ᶠ x in 𝓝[>] x₀, 0 ≤ ψ x t₀ := by
    have hslice := ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
      hle_real
    filter_upwards [hslice.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx
      (hx_gt : x₀ < x)
    dsimp only [id_eq] at hx
    have h0 : lateralZeroExt s w x t₀ = 0 := by
      rw [heq] at hx_gt; simp [lateralZeroExt, not_lt.mpr hx_gt.le]
    rwa [h0] at hx
  linarith [iteratedDeriv_two_nonneg_of_right_nonneg hψx_cd hψ0 hd_ψx hright_nn]

/-- Smooth-test viscosity subsolution verification on `(0, R) × (0, T)` for `lateralZeroExt s w`
when `a = 1`. -/
private lemma lateralZeroExt_subsolution_smooth_test
    {s : ℝ → ℝ} {T R : ℝ} {w : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T))
    (hw_t : ∀ p ∈ movingOpenDomain s T, DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2)
    (hw_x : ∀ p ∈ movingOpenDomain s T, ContDiffAt ℝ 2 (fun y ↦ w y p.2) p.1)
    (hw_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ w p.1 τ) p.2 = iteratedDeriv 2 (fun y ↦ w y p.2) p.1)
    (hw_dir : ∀ t ∈ Set.Ioo 0 T, w (s t) t = 0)
    (hw_neu : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt (fun x ↦ w x t) 0 (Set.Iic (s t)) (s t))
    {y₀ : EuclideanSpace ℝ (Fin 1)} {t₀ : ℝ} {φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ))
    (htouch : TouchesSpaceTimeFromAbove {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ∈ Set.Ioo 0 R}
      (Set.Ioo 0 T) (fun y t ↦ lateralZeroExt s w (y.ofLp 0) t) φ y₀ t₀) :
    deriv (fun t ↦ φ y₀ t) t₀ - Δ (fun y ↦ φ y t₀) y₀ ≤ 0 := by
  set Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := {y | y.ofLp 0 ∈ Set.Ioo 0 R}
  have hΩ₁_open : IsOpen Ω₁ := isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  rw [touchesSpaceTimeFromAbove_iff] at htouch
  rcases htouch with ⟨hy₀, ht₀, heq_val, hle_nhdsW⟩
  rw [nhdsWithin_eq_nhds.mpr ((hΩ₁_open.prod isOpen_Ioo).mem_nhds ⟨hy₀, ht₀⟩)] at hle_nhdsW
  set x₀ : ℝ := y₀.ofLp 0
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ φ (fin1CLE.symm x) t
  have hy₀_symm : fin1CLE.symm x₀ = y₀ := fin1CLE_symm_self y₀
  have hψ_cd : ContDiff ℝ ⊤ (Function.uncurry ψ) :=
    hφ.comp ((fin1CLE.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hle_real : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), lateralZeroExt s w p.1 p.2 ≤ ψ p.1 p.2 := by
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (fin1CLE.symm p.1, p.2)) (𝓝 (x₀, t₀)) (𝓝 (y₀, t₀)) := by
      rw [← hy₀_symm]
      exact (fin1CLE.symm.continuous.comp continuous_fst).prodMk continuous_snd |>.continuousAt
    filter_upwards [hmap.eventually hle_nhdsW] with p hp
    simpa [ψ] using hp
  have hψ_val : lateralZeroExt s w x₀ t₀ = ψ x₀ t₀ := by simpa [ψ, hy₀_symm] using heq_val
  have hdt_eq : deriv (fun t ↦ φ y₀ t) t₀ = deriv (fun t ↦ ψ x₀ t) t₀ := by simp [ψ, hy₀_symm]
  have hΔ_eq : Δ (fun y ↦ φ y t₀) y₀ = iteratedDeriv 2 (fun x ↦ ψ x t₀) x₀ := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ y t₀) = (fun x ↦ ψ x t₀) ∘ fin1CLE := by
      ext y; simp [ψ]
    rw [h1, laplacian_comp_fin1CLE]
  rw [hdt_eq, hΔ_eq]
  have hs_at : ContinuousAt s t₀ := hs_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hψt_diff : DifferentiableAt ℝ (fun t ↦ ψ x₀ t) t₀ :=
    (hψ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t₀
  have hψx_cd : ContDiff ℝ 2 (fun x ↦ ψ x t₀) :=
    (hψ_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  rcases lt_trichotomy x₀ (s t₀) with hlt | heq | hgt
  · have hopen_mem : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), p ∈ movingOpenDomain s T := by
      filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht₀),
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds hy₀.1),
        ((hs_at.comp continuous_snd.continuousAt).sub continuous_fst.continuousAt).eventually
          (Ioi_mem_nhds (sub_pos.mpr hlt))] with p hp1 hp2 hp3
      exact ⟨hp1, hp2, sub_pos.mp hp3⟩
    have hp₀_mem : (x₀, t₀) ∈ movingOpenDomain s T := ⟨ht₀, hy₀.1, hlt⟩
    have hw_val : w x₀ t₀ = ψ x₀ t₀ := by simpa [lateralZeroExt, hlt] using hψ_val
    have hw_le : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), w p.1 p.2 ≤ ψ p.1 p.2 := by
      filter_upwards [hle_real, hopen_mem] with p hp hpm
      simpa [lateralZeroExt, hpm.2.2] using hp
    have hmax_t : IsLocalMax (fun t ↦ w x₀ t - ψ x₀ t) t₀ := by
      filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
        hw_le] with t ht
      dsimp only [id_eq] at ht; linarith
    have hd_t : deriv (fun t ↦ w x₀ t) t₀ = deriv (fun t ↦ ψ x₀ t) t₀ := by
      have h0 := hmax_t.deriv_eq_zero
      have hsub : deriv (fun t ↦ w x₀ t - ψ x₀ t) t₀ =
          deriv (fun t ↦ w x₀ t) t₀ - deriv (fun t ↦ ψ x₀ t) t₀ :=
        ((hw_t (x₀, t₀) hp₀_mem).hasDerivAt.sub hψt_diff.hasDerivAt).deriv
      linarith
    have hmax_x : IsLocalMax (fun x ↦ w x t₀ - ψ x t₀) x₀ := by
      filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
        hw_le] with x hx
      dsimp only [id_eq] at hx; linarith
    have hdd_le := iteratedDeriv_two_nonpos_of_isLocalMax
      ((hw_x (x₀, t₀) hp₀_mem).sub hψx_cd.contDiffAt) hmax_x
    rw [iteratedDeriv_two_sub (hw_x (x₀, t₀) hp₀_mem) hψx_cd.contDiffAt] at hdd_le
    linarith [hw_pde (x₀, t₀) hp₀_mem]
  · exact lateralZeroExt_subsolution_boundary ht₀ heq hs_at hs_diff hw_dir hw_neu hψ_cd
      hψ_val hle_real
  · have hψ0 : ψ x₀ t₀ = 0 := by simpa [lateralZeroExt, not_lt.mpr hgt.le] using hψ_val.symm
    have hψ_nn : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, t₀), 0 ≤ ψ p.1 p.2 := by
      filter_upwards [hle_real, (continuous_fst.continuousAt.sub
        (hs_at.comp continuous_snd.continuousAt)).eventually (Ioi_mem_nhds (sub_pos.mpr hgt))]
        with p hp hpg
      have hnot : ¬ p.1 < s p.2 := not_lt.mpr (sub_pos.mp hpg).le
      simpa [lateralZeroExt, hnot] using hp
    have hmin_t : IsLocalMin (fun t ↦ ψ x₀ t) t₀ := by
      filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
        hψ_nn] with t ht
      dsimp only [id_eq] at ht; linarith
    have hmax_neg_x : IsLocalMax (fun x ↦ -ψ x t₀) x₀ := by
      filter_upwards [((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
        hψ_nn] with x hx
      dsimp only [id_eq] at hx; linarith
    have hdd_neg := iteratedDeriv_two_nonpos_of_isLocalMax hψx_cd.neg.contDiffAt hmax_neg_x
    rw [iteratedDeriv_two_neg] at hdd_neg
    linarith [hmin_t.deriv_eq_zero]

/-- Unit-diffusivity (`a = 1`) case of Hill's lateral Cauchy uniqueness theorem. -/
private lemma eqOn_movingClosedDomain_of_lateral_cauchy_zero_unit
    {s : ℝ → ℝ} {T : ℝ} {w : ℝ → ℝ → ℝ}
    (hT : 0 < T)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T))
    (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t)
    (hw_cont : ContinuousOn (Function.uncurry w) (movingClosedDomain s T))
    (hw_t : ∀ p ∈ movingOpenDomain s T, DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2)
    (hw_x : ∀ p ∈ movingOpenDomain s T, ContDiffAt ℝ 2 (fun y ↦ w y p.2) p.1)
    (hw_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ w p.1 τ) p.2 = iteratedDeriv 2 (fun y ↦ w y p.2) p.1)
    (hw_dir : ∀ t ∈ Set.Ioo 0 T, w (s t) t = 0)
    (hw_neu : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt (fun x ↦ w x t) 0 (Set.Iic (s t)) (s t)) :
    ∀ p ∈ movingClosedDomain s T, w p.1 p.2 = 0 := by
  have hs_bdd : BddAbove (s '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hs_cont).bddAbove
  let S_max : ℝ := sSup (s '' Set.Icc 0 T)
  let R : ℝ := S_max + 1
  have hs_le_max : ∀ t ∈ Set.Icc 0 T, s t ≤ S_max := fun t ht ↦
    le_csSup hs_bdd (mem_image_of_mem s ht)
  have hS_max_pos : 0 < S_max :=
    (hs_pos 0 ⟨le_rfl, hT.le⟩).trans_le (hs_le_max 0 ⟨le_rfl, hT.le⟩)
  set Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := {y | y.ofLp 0 ∈ Set.Ioo 0 R}
  have hΩ₁_open : IsOpen Ω₁ := isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y t ↦ lateralZeroExt s w (y.ofLp 0) t
  have hu_cont : ContinuousOn (Function.uncurry u) (Ω₁ ×ˢ Set.Ioo 0 T) :=
    (continuousOn_lateralZeroExt (R := R) hs_cont hw_cont hw_dir).comp
      (((EuclideanSpace.proj 0).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hp.1, hp.2⟩
  have hw_neg_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ -w p.1 τ) p.2 = iteratedDeriv 2 (fun y ↦ -w y p.2) p.1 := fun p hp ↦ by
    rw [show (fun τ ↦ -w p.1 τ) = -(fun τ ↦ w p.1 τ) from rfl, deriv.neg,
      iteratedDeriv_two_neg, hw_pde p hp]
  have hvisc : IsHeatViscositySolutionOn Ω₁ (Set.Ioo 0 T) u := by
    refine isHeatViscositySolutionOn_of_smooth_tests hΩ₁_open isOpen_Ioo hu_cont
      (fun _ _ φ hφ ht ↦
        lateralZeroExt_subsolution_smooth_test hs_cont hs_diff hw_t hw_x hw_pde hw_dir hw_neu
          hφ ht)
      (fun y₀ t₀ φ hφ ht ↦ ?_)
    have ht' : TouchesSpaceTimeFromAbove Ω₁ (Set.Ioo 0 T)
        (fun y t ↦ lateralZeroExt s (fun x τ ↦ -w x τ) (y.ofLp 0) t) φ y₀ t₀ := by
      rw [touchesSpaceTimeFromAbove_iff] at ht ⊢
      have hneg_ext : ∀ x t, lateralZeroExt s (fun x τ ↦ -w x τ) x t =
          -lateralZeroExt s w x t := fun x t ↦ by
        by_cases h : x < s t <;> simp [lateralZeroExt, h]
      refine ⟨ht.1, ht.2.1, (hneg_ext _ _).trans ht.2.2.1, ?_⟩
      filter_upwards [ht.2.2.2] with z hz
      rw [hneg_ext]; exact hz
    exact lateralZeroExt_subsolution_smooth_test hs_cont hs_diff
      (fun p hp ↦ (hw_t p hp).neg) (fun p hp ↦ (hw_x p hp).neg) hw_neg_pde
      (fun t ht ↦ by simp [hw_dir t ht])
      (fun t ht ↦ by have h := (hw_neu t ht).neg; rw [neg_zero] at h; exact h) hφ ht'
  have hopen_zero : ∀ p ∈ movingOpenDomain s T, w p.1 p.2 = 0 := by
    intro p hp
    have hu_ana : AnalyticOnNhd ℝ (fun y ↦ u y p.2) Ω₁ :=
      analyticOnNhd_space_of_isHeatViscositySolutionOn hΩ₁_open isOpen_Ioo hu_cont hvisc hp.1
    have hg_ana : AnalyticOnNhd ℝ (fun x ↦ lateralZeroExt s w x p.2) (Set.Ioo 0 R) := fun x hx ↦
      (hu_ana (fin1CLE.symm x) hx).comp (fin1CLE.symm.toContinuousLinearMap.analyticAt x)
    let x_far : ℝ := S_max + 1 / 2
    have hxfar_mem : x_far ∈ Set.Ioo 0 R :=
      ⟨by dsimp [x_far]; linarith, by dsimp [x_far, R]; linarith⟩
    have hxfar_zero : (fun x ↦ lateralZeroExt s w x p.2) =ᶠ[𝓝 x_far] 0 := by
      have hs_le : s p.2 ≤ S_max := hs_le_max p.2 (Ioo_subset_Icc_self hp.1)
      filter_upwards [Ioo_mem_nhds (by dsimp [x_far]; linarith : S_max < x_far)
        (by dsimp [x_far, R]; linarith : x_far < R)] with x hx
      simp [lateralZeroExt, not_lt.mpr (hs_le.trans hx.1.le)]
    have heq0 := hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ioo hxfar_mem hxfar_zero
    have hp1_mem : p.1 ∈ Set.Ioo 0 R :=
      ⟨hp.2.1, hp.2.2.trans_le ((hs_le_max p.2 (Ioo_subset_Icc_self hp.1)).trans
        (by dsimp [R]; linarith))⟩
    simpa [lateralZeroExt, hp.2.2] using (heq0 hp1_mem : lateralZeroExt s w p.1 p.2 = 0)
  intro p hp
  obtain ⟨q_seq, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp
    (movingOpenDomain_dense_in_movingClosedDomain hT hs_cont hs_pos hp)
  have hw_lim : Tendsto (fun k ↦ Function.uncurry w (q_seq k)) atTop (𝓝 (Function.uncurry w p)) :=
    (hw_cont p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq_lim, Eventually.of_forall fun k ↦
        movingOpenDomain_subset_movingClosedDomain s T (hq_mem k)⟩)
  rw [show (fun k ↦ Function.uncurry w (q_seq k)) = fun _ ↦ (0 : ℝ) from
    funext fun k ↦ hopen_zero (q_seq k) (hq_mem k)] at hw_lim
  exact tendsto_nhds_unique hw_lim tendsto_const_nhds

/-- **Hill's 1D non-characteristic lateral Cauchy uniqueness theorem (homogeneous form)**:
let $T > 0$, $a \ne 0$, and $s : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, T]$, diff.
on $(0, T)$, and strictly positive on $[0, T]$. If $w : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
is continuous on `movingClosedDomain s T`, solves $\partial_t w = a^2 \partial_{xx} w$ on
`movingOpenDomain s T`, and has vanishing lateral Dirichlet and left-Neumann traces on $x = s(t)$
for all $t \in (0, T)$, then $w \equiv 0$ on `movingClosedDomain s T`. -/
theorem eqOn_movingClosedDomain_of_lateral_cauchy_zero
    {s : ℝ → ℝ} {T a : ℝ} {w : ℝ → ℝ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T))
    (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t)
    (hw_cont : ContinuousOn (Function.uncurry w) (movingClosedDomain s T))
    (hw_t : ∀ p ∈ movingOpenDomain s T, DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2)
    (hw_x : ∀ p ∈ movingOpenDomain s T, ContDiffAt ℝ 2 (fun y ↦ w y p.2) p.1)
    (hw_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ w p.1 τ) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ w y p.2) p.1)
    (hw_dir : ∀ t ∈ Set.Ioo 0 T, w (s t) t = 0)
    (hw_neu : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt (fun x ↦ w x t) 0 (Set.Iic (s t)) (s t)) :
    ∀ p ∈ movingClosedDomain s T, w p.1 p.2 = 0 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  let T₁ : ℝ := a ^ 2 * T
  let s₁ : ℝ → ℝ := fun τ ↦ s (τ / a ^ 2)
  let w₁ : ℝ → ℝ → ℝ := fun x τ ↦ w x (τ / a ^ 2)
  have hIcc_map : ∀ {τ : ℝ}, τ ∈ Set.Icc 0 T₁ → τ / a ^ 2 ∈ Set.Icc 0 T := fun hτ ↦
    ⟨div_nonneg hτ.1 ha2.le, (div_le_iff₀' ha2).mpr hτ.2⟩
  have hIoo_map : ∀ {τ : ℝ}, τ ∈ Set.Ioo 0 T₁ → τ / a ^ 2 ∈ Set.Ioo 0 T := fun hτ ↦
    ⟨div_pos hτ.1 ha2, (div_lt_iff₀' ha2).mpr hτ.2⟩
  have hs₁_cont : ContinuousOn s₁ (Set.Icc 0 T₁) :=
    hs_cont.comp (continuous_id.div_const (a ^ 2)).continuousOn fun _ hτ ↦ hIcc_map hτ
  have hs₁_diff : DifferentiableOn ℝ s₁ (Set.Ioo 0 T₁) :=
    hs_diff.comp (differentiable_id.div_const (a ^ 2)).differentiableOn fun _ hτ ↦ hIoo_map hτ
  have hw₁_cont : ContinuousOn (Function.uncurry w₁) (movingClosedDomain s₁ T₁) :=
    hw_cont.comp (continuous_fst.prodMk (continuous_snd.div_const (a ^ 2))).continuousOn
      fun p hp ↦ ⟨hIcc_map hp.1, hp.2⟩
  have hw₁_t : ∀ p ∈ movingOpenDomain s₁ T₁, DifferentiableAt ℝ (fun τ ↦ w₁ p.1 τ) p.2 :=
    fun p hp ↦ (hw_t (p.1, p.2 / a ^ 2) ⟨hIoo_map hp.1, hp.2⟩).comp p.2
      ((differentiableAt_id).div_const (a ^ 2))
  have hw₁_pde : ∀ p ∈ movingOpenDomain s₁ T₁,
      deriv (fun τ ↦ w₁ p.1 τ) p.2 = iteratedDeriv 2 (fun y ↦ w₁ y p.2) p.1 := fun p hp ↦ by
    have hd := ((hw_t (p.1, p.2 / a ^ 2) ⟨hIoo_map hp.1, hp.2⟩).hasDerivAt.comp p.2
      ((hasDerivAt_id' p.2).div_const (a ^ 2))).deriv
    dsimp only [w₁, Function.comp_def] at hd ⊢
    rw [hd, hw_pde (p.1, p.2 / a ^ 2) ⟨hIoo_map hp.1, hp.2⟩]
    field_simp [ha2.ne']
  have hzero := eqOn_movingClosedDomain_of_lateral_cauchy_zero_unit
    (mul_pos ha2 hT) hs₁_cont hs₁_diff (fun _ hτ ↦ hs_pos _ (hIcc_map hτ))
    hw₁_cont hw₁_t (fun p hp ↦ hw_x (p.1, p.2 / a ^ 2) ⟨hIoo_map hp.1, hp.2⟩) hw₁_pde
    (fun _ hτ ↦ hw_dir _ (hIoo_map hτ)) (fun _ hτ ↦ hw_neu _ (hIoo_map hτ))
  intro p hp
  have hp₁ : (p.1, a ^ 2 * p.2) ∈ movingClosedDomain s₁ T₁ := by
    refine ⟨⟨mul_nonneg ha2.le hp.1.1, mul_le_mul_of_nonneg_left hp.1.2 ha2.le⟩, ?_⟩
    simpa [s₁, mul_div_cancel_left₀ _ ha2.ne'] using hp.2
  simpa [w₁, mul_div_cancel_left₀ _ ha2.ne'] using hzero (p.1, a ^ 2 * p.2) hp₁

/-- **Hill's 1D non-characteristic lateral Cauchy uniqueness theorem (two-solution form)**:
two solutions $u_1, u_2$ of $\partial_t u = a^2 \partial_{xx} u$ ($a \ne 0$) on
`movingOpenDomain s T` that are continuous on `movingClosedDomain s T` and share the same lateral
Dirichlet and left-Neumann traces along $x = s(t)$ for $t \in (0, T)$ coincide throughout
`movingClosedDomain s T`. -/
theorem eqOn_movingClosedDomain_of_lateral_cauchy
    {s : ℝ → ℝ} {T a : ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hT : 0 < T) (ha : a ≠ 0)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T))
    (hs_pos : ∀ t ∈ Set.Icc 0 T, 0 < s t)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (movingClosedDomain s T))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (movingClosedDomain s T))
    (hu₁_t : ∀ p ∈ movingOpenDomain s T, DifferentiableAt ℝ (fun τ ↦ u₁ p.1 τ) p.2)
    (hu₂_t : ∀ p ∈ movingOpenDomain s T, DifferentiableAt ℝ (fun τ ↦ u₂ p.1 τ) p.2)
    (hu₁_x : ∀ p ∈ movingOpenDomain s T, ContDiffAt ℝ 2 (fun y ↦ u₁ y p.2) p.1)
    (hu₂_x : ∀ p ∈ movingOpenDomain s T, ContDiffAt ℝ 2 (fun y ↦ u₂ y p.2) p.1)
    (hu₁_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ u₁ p.1 τ) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u₁ y p.2) p.1)
    (hu₂_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ u₂ p.1 τ) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u₂ y p.2) p.1)
    (h_dir : ∀ t ∈ Set.Ioo 0 T, u₁ (s t) t = u₂ (s t) t)
    (h_neu : ∀ t ∈ Set.Ioo 0 T, ∃ g : ℝ,
      HasDerivWithinAt (fun x ↦ u₁ x t) g (Set.Iic (s t)) (s t) ∧
      HasDerivWithinAt (fun x ↦ u₂ x t) g (Set.Iic (s t)) (s t)) :
    ∀ p ∈ movingClosedDomain s T, u₁ p.1 p.2 = u₂ p.1 p.2 := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  have hw_cont : ContinuousOn (Function.uncurry w) (movingClosedDomain s T) :=
    (hu₁_cont.sub hu₂_cont).congr fun _ _ ↦ rfl
  have hw_pde : ∀ p ∈ movingOpenDomain s T,
      deriv (fun τ ↦ w p.1 τ) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ w y p.2) p.1 := fun p hp ↦ by
    have hd_t : deriv (fun τ ↦ u₁ p.1 τ - u₂ p.1 τ) p.2 =
        deriv (fun τ ↦ u₁ p.1 τ) p.2 - deriv (fun τ ↦ u₂ p.1 τ) p.2 :=
      ((hu₁_t p hp).hasDerivAt.sub (hu₂_t p hp).hasDerivAt).deriv
    dsimp only [w]
    rw [hd_t, iteratedDeriv_two_sub (hu₁_x p hp) (hu₂_x p hp), hu₁_pde p hp, hu₂_pde p hp]
    ring
  have hw_zero := eqOn_movingClosedDomain_of_lateral_cauchy_zero hT ha hs_cont hs_diff hs_pos
    hw_cont (fun p hp ↦ (hu₁_t p hp).sub (hu₂_t p hp))
    (fun p hp ↦ (hu₁_x p hp).sub (hu₂_x p hp)) hw_pde
    (fun t ht ↦ sub_eq_zero.mpr (h_dir t ht))
    (fun t ht ↦ by
      obtain ⟨g, hg1, hg2⟩ := h_neu t ht
      have h := hg1.sub hg2; rw [sub_self] at h; exact h)
  exact fun p hp ↦ sub_eq_zero.mp (hw_zero p hp)

/-- **Sharpness of the lateral Neumann hypothesis**:
on the stationary domain `s t = 1` (`T = 1`, `a = 1`), `w x t = 1 - x` satisfies all hypotheses of
`eqOn_movingClosedDomain_of_lateral_cauchy_zero` except lateral Neumann vanishing, yet does not
vanish on `movingClosedDomain s 1` (nor on `movingOpenDomain s 1`). -/
theorem exists_lateral_dirichlet_nonzero_without_neumann :
    ∃ (s : ℝ → ℝ) (w : ℝ → ℝ → ℝ),
      ContinuousOn s (Set.Icc 0 1) ∧
      DifferentiableOn ℝ s (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, 0 < s t) ∧
      ContinuousOn (Function.uncurry w) (movingClosedDomain s 1) ∧
      (∀ p ∈ movingOpenDomain s 1, DifferentiableAt ℝ (fun τ ↦ w p.1 τ) p.2) ∧
      (∀ p ∈ movingOpenDomain s 1, ContDiffAt ℝ 2 (fun y ↦ w y p.2) p.1) ∧
      (∀ p ∈ movingOpenDomain s 1,
        deriv (fun τ ↦ w p.1 τ) p.2 = (1 : ℝ) ^ 2 * iteratedDeriv 2 (fun y ↦ w y p.2) p.1) ∧
      (∀ t ∈ Set.Ioo 0 1, w (s t) t = 0) ∧
      ∃ p ∈ movingOpenDomain s 1, w p.1 p.2 ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun x _ ↦ 1 - x, continuousOn_const, differentiableOn_const 1,
    fun _ _ ↦ one_pos, (continuous_const.sub continuous_fst).continuousOn,
    fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ (contDiff_const.sub contDiff_id).contDiffAt,
    fun p _ ↦ ?_, fun _ _ ↦ sub_self 1, ⟨(1 / 2, 1 / 2), ?_, by norm_num⟩⟩
  · have hd1 : deriv (fun _ : ℝ ↦ 1 - p.1) p.2 = 0 := deriv_const p.2 (1 - p.1)
    have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ 1 - y) p.1 = 0 := by
      have h : deriv (fun y : ℝ ↦ 1 - y) = fun _ ↦ (-1 : ℝ) := funext fun y ↦
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by ring) |>.deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h, deriv_const]
    rw [hd1, hd2, mul_zero]
  · simp only [mem_movingOpenDomain]; norm_num

end LateralCauchyUniqueness

end PaperLib.PDE
