/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Orthonormal Dirichlet Sine Hilbert Basis and Weighted Sobolev Scale on `(0, π)`

On the canonical interval `(0, π)`, the $L^2$-normalized Dirichlet sine eigenfunctions
`dirichletSinePiFun k x = √(2 / π) * sin ((k + 1) * x)` (`k : ℕ`) satisfy homogeneous Dirichlet
boundary conditions at `0` and `π` and solve the eigenvalue equation `-d²/dx² e_k = (k + 1)² e_k`.
Combining the trigonometric orthogonality `TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ`
with the sine completeness theorem `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`, this
module constructs the canonical Hilbert basis `dirichletSinePiHilbertBasis` of `L²((0, π))`,
establishes Parseval's identity and twice-integrated $C^2([0, \pi])$ coefficient decay bounds,
and builds the fractional weighted Sobolev Hilbert scale `DirichletSobolevPiSpace γ` (`γ : ℝ`)
with continuous embeddings, isometric identification at `γ = 0`, continuous `H^{-γ} × H^γ`
duality pairing, and regularity embeddings for $C^2$ Dirichlet functions.

## Main declarations

* `MeasureTheory.dirichletSinePiFun`, `MeasureTheory.dirichletSinePiFun_def`,
  `MeasureTheory.dirichletSinePiFun_apply`, `MeasureTheory.dirichletSinePiFun_zero`,
  `MeasureTheory.dirichletSinePiFun_pi`, `MeasureTheory.contDiff_dirichletSinePiFun`,
  `MeasureTheory.deriv_dirichletSinePiFun`, `MeasureTheory.deriv_deriv_dirichletSinePiFun`:
  normalized Dirichlet sine modes on `(0, π)`, boundary vanishing, smoothness, and second-order
  eigenfunction identity.
* `MeasureTheory.dirichletSinePiLp`, `MeasureTheory.inner_dirichletSinePiLp`,
  `MeasureTheory.orthonormal_dirichletSinePiLp`,
  `MeasureTheory.orthogonal_span_dirichletSinePiLp_eq_bot`,
  `MeasureTheory.dirichletSinePiHilbertBasis`,
  `MeasureTheory.dirichletSinePiHilbertBasis_repr_apply`:
  orthonormal Hilbert basis of `Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))`.
* `MeasureTheory.dirichletSinePiCoeff`, `MeasureTheory.dirichletSinePiCoeff_def`,
  `MeasureTheory.dirichletSinePiHilbertBasis_repr_toLp`,
  `MeasureTheory.hasSum_dirichletSinePiCoeff_sq`, `MeasureTheory.tsum_dirichletSinePiCoeff_sq`,
  `MeasureTheory.hasSum_dirichletSinePiCoeff_mul`, `MeasureTheory.tsum_dirichletSinePiCoeff_mul`,
  `MeasureTheory.dirichletSinePiCoeff_eq_neg_inv_sq_mul`,
  `MeasureTheory.abs_dirichletSinePiCoeff_le`:
  Dirichlet sine coefficients, Parseval identities, twice integration by parts, and sharp
  `O((k + 1)⁻²)` decay bounds on $C^2([0, \pi])$ Dirichlet functions.
* `MeasureTheory.DirichletSobolevPiSpace`, `MeasureTheory.DirichletSobolevPiSpace.coeff`,
  `MeasureTheory.DirichletSobolevPiSpace.ofCoeff`, `MeasureTheory.dirichletSobolevPiIncl`,
  `MeasureTheory.dirichletSobolevPiZeroEquivLp`, `MeasureTheory.dirichletSobolevPiPairing`,
  `MeasureTheory.dirichletSobolevPiPairing_zero_apply`,
  `MeasureTheory.dirichletSobolevPiOneOfContDiff`, `MeasureTheory.dirichletSobolevPiOfContDiff`:
  weighted Sobolev Hilbert scale $H^\gamma_0((0, \pi))$, continuous inclusions, $L^2((0, \pi))$
  isometry at `γ = 0`, duality pairing, and $C^2([0, \pi])$ Dirichlet regularity embeddings.
* `MeasureTheory.dirichletSobolevPiEigenmode`, `MeasureTheory.norm_dirichletSobolevPiEigenmode`,
  `MeasureTheory.not_memℓp_inv_sqrt_nat_add_one`,
  `MeasureTheory.memℓp_inv_nat_add_one`,
  `MeasureTheory.not_memℓp_weighted_one_inv_nat_add_one`:
  concrete positive and negative regularity witnesses.

## References

* B. L. S. Prakasa Rao, *Parametric estimation for stochastic wave equations driven by an
  infinite dimensional fractional Brownian motion*, arXiv:2609.03286 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace Interval

namespace MeasureTheory

/-! ### 1. Dirichlet Sine Eigenfunctions on `(0, π)` -/

section Eigenfunctions

/-- The `k`-th $L^2((0, \pi))$-normalized Dirichlet sine eigenfunction
`e_k(x) = √(2 / π) * sin ((k + 1) * x)`. -/
def dirichletSinePiFun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * x)

/-- Definitional unfolding of `MeasureTheory.dirichletSinePiFun`. -/
theorem dirichletSinePiFun_def (k : ℕ) (x : ℝ) :
    dirichletSinePiFun k x = Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * x) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.dirichletSinePiFun`. -/
@[simp, grind =]
theorem dirichletSinePiFun_apply (k : ℕ) (x : ℝ) :
    dirichletSinePiFun k x = Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * x) := by
  rfl

/-- Homogeneous Dirichlet boundary condition at `x = 0`. -/
@[grind =]
theorem dirichletSinePiFun_zero (k : ℕ) : dirichletSinePiFun k 0 = 0 := by
  simp

/-- Homogeneous Dirichlet boundary condition at `x = π`. -/
@[grind =]
theorem dirichletSinePiFun_pi (k : ℕ) : dirichletSinePiFun k Real.pi = 0 := by
  rw [dirichletSinePiFun_def,
    show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`) of `dirichletSinePiFun k` on `ℝ`. -/
theorem contDiff_dirichletSinePiFun (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (dirichletSinePiFun k) := by
  have hfun : dirichletSinePiFun k =
      fun x : ℝ ↦ Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * x) :=
    funext (dirichletSinePiFun_def k)
  rw [hfun]
  fun_prop

/-- First derivative of `dirichletSinePiFun k` at `x : ℝ`. -/
theorem deriv_dirichletSinePiFun (k : ℕ) (x : ℝ) :
    deriv (dirichletSinePiFun k) x =
      Real.sqrt (2 / Real.pi) * (((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * x)) := by
  have hfun : dirichletSinePiFun k =
      fun t : ℝ ↦ Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * t) :=
    funext (dirichletSinePiFun_def k)
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * t))
      (Real.sqrt (2 / Real.pi) * (Real.cos (((k : ℝ) + 1) * x) * (((k : ℝ) + 1) * 1))) x :=
    (((hasDerivAt_id' x).const_mul ((k : ℝ) + 1)).sin).const_mul (Real.sqrt (2 / Real.pi))
  rw [hd.deriv]
  ring

/-- Second-order Dirichlet Laplacian eigenfunction identity
`-d²/dx² (dirichletSinePiFun k) = (k + 1)² * dirichletSinePiFun k`. -/
theorem deriv_deriv_dirichletSinePiFun (k : ℕ) (x : ℝ) :
    deriv (deriv (dirichletSinePiFun k)) x =
      -(((k : ℝ) + 1) ^ 2) * dirichletSinePiFun k x := by
  have h1 : deriv (dirichletSinePiFun k) =
      fun t : ℝ ↦ Real.sqrt (2 / Real.pi) * (((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * t)) :=
    funext (deriv_dirichletSinePiFun k)
  rw [h1]
  have hd : HasDerivAt
      (fun t : ℝ ↦ Real.sqrt (2 / Real.pi) * (((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * t)))
      (Real.sqrt (2 / Real.pi) *
        (((k : ℝ) + 1) * (-Real.sin (((k : ℝ) + 1) * x) * (((k : ℝ) + 1) * 1)))) x :=
    (((((hasDerivAt_id' x).const_mul ((k : ℝ) + 1)).cos).const_mul
      ((k : ℝ) + 1)).const_mul (Real.sqrt (2 / Real.pi)))
  rw [hd.deriv, dirichletSinePiFun_def]
  ring

end Eigenfunctions

/-! ### 2. Orthonormal Hilbert Basis of `L²((0, π))` -/

section HilbertBasisSection

/-- Any function continuous on `[0, π]` belongs to `L²((0, π))`. -/
theorem memLp_intervalPi_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) Real.pi)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hIcc : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) Real.pi)) :=
    MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Inner product of two `MemLp.toLp` elements in `L²((0, π))` expressed as an interval integral
on `0..π`. -/
theorem inner_toLp_intervalPi {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in (0 : ℝ)..Real.pi, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Each Dirichlet sine eigenfunction `dirichletSinePiFun k` belongs to `L²((0, π))`. -/
theorem memLp_dirichletSinePiFun (k : ℕ) :
    MemLp (dirichletSinePiFun k) 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
  memLp_intervalPi_of_continuousOn (contDiff_dirichletSinePiFun k 0).continuous.continuousOn

/-- The `k`-th Dirichlet sine eigenfunction as an element of `L²((0, π))`. -/
def dirichletSinePiLp (k : ℕ) : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
  (memLp_dirichletSinePiFun k).toLp (dirichletSinePiFun k)

/-- Definitional unfolding of `MeasureTheory.dirichletSinePiLp`. -/
theorem dirichletSinePiLp_def (k : ℕ) :
    dirichletSinePiLp k = (memLp_dirichletSinePiFun k).toLp (dirichletSinePiFun k) := by
  rfl

/-- Exact Kronecker-delta inner products `⟪dirichletSinePiLp j, dirichletSinePiLp k⟫ = δ_{jk}`
deduced from `TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ`. -/
theorem inner_dirichletSinePiLp (j k : ℕ) :
    ⟪dirichletSinePiLp j, dirichletSinePiLp k⟫ = if j = k then 1 else 0 := by
  rw [dirichletSinePiLp_def, dirichletSinePiLp_def, inner_toLp_intervalPi]
  have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) = 2 / Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hfun : (fun x : ℝ ↦ dirichletSinePiFun j x * dirichletSinePiFun k x) =
      fun x : ℝ ↦ (2 / Real.pi) *
        (Real.sin (((j : ℝ) + 1) * x) * Real.sin (((k : ℝ) + 1) * x)) := by
    ext x
    rw [dirichletSinePiFun_def, dirichletSinePiFun_def]
    calc
      Real.sqrt (2 / Real.pi) * Real.sin (((j : ℝ) + 1) * x) *
          (Real.sqrt (2 / Real.pi) * Real.sin (((k : ℝ) + 1) * x)) =
        (Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi)) *
          (Real.sin (((j : ℝ) + 1) * x) * Real.sin (((k : ℝ) + 1) * x)) := by ring
      _ = (2 / Real.pi) *
          (Real.sin (((j : ℝ) + 1) * x) * Real.sin (((k : ℝ) + 1) * x)) := by rw [hsq]
  rw [hfun, intervalIntegral.integral_const_mul]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ j k

/-- Orthonormality of the Dirichlet sine modes `dirichletSinePiLp` in `L²((0, π))`. -/
theorem orthonormal_dirichletSinePiLp : Orthonormal ℝ dirichletSinePiLp :=
  orthonormal_iff_ite.mpr inner_dirichletSinePiLp

/-- Completeness of the Dirichlet sine modes in `L²((0, π))`: the orthogonal complement of their
span is trivial, deduced from `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`. -/
theorem orthogonal_span_dirichletSinePiLp_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSinePiLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hmem : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Lp.memLp u
  have horth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..Real.pi,
        (u : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0)) = 0 := by
    intro k hk
    have h0 : ⟪dirichletSinePiLp (k - 1), u⟫ = 0 :=
      hu _ (Submodule.subset_span ⟨k - 1, rfl⟩)
    rw [L2.inner_def] at h0
    have h1 : ∫ x in (0 : ℝ)..Real.pi, (u : ℝ → ℝ) x * dirichletSinePiFun (k - 1) x = 0 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae ?_).trans h0
      filter_upwards [(memLp_dirichletSinePiFun (k - 1)).coeFn_toLp] with x hx
      rw [dirichletSinePiLp_def, hx, RCLike.inner_apply, conj_trivial]
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfun : (fun x : ℝ ↦ (u : ℝ → ℝ) x * dirichletSinePiFun (k - 1) x) =
        fun x : ℝ ↦ Real.sqrt (2 / Real.pi) *
          ((u : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0))) := by
      ext x
      rw [dirichletSinePiFun_def, hcast, sub_zero, sub_zero]
      have harg : (k : ℝ) * Real.pi * x / Real.pi = (k : ℝ) * x := by
        rw [mul_right_comm, mul_div_cancel_right₀ _ hpi]
      rw [harg]
      ring
    rw [hfun, intervalIntegral.integral_const_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hmem.integrable one_le_two)
    horth
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).symm)

/-- The canonical Dirichlet sine Hilbert basis `{e_k}_{k : ℕ}` of `L²((0, π))`. -/
def dirichletSinePiHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSinePiLp
    orthogonal_span_dirichletSinePiLp_eq_bot

/-- Evaluation of `dirichletSinePiHilbertBasis` at mode index `k : ℕ`. -/
@[simp, grind =]
theorem dirichletSinePiHilbertBasis_apply (k : ℕ) :
    dirichletSinePiHilbertBasis k = dirichletSinePiLp k :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_dirichletSinePiLp
    orthogonal_span_dirichletSinePiLp_eq_bot) k

/-- Coordinate representation of `u ∈ L²((0, π))` in `dirichletSinePiHilbertBasis`. -/
theorem dirichletSinePiHilbertBasis_repr_apply
    (u : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) (k : ℕ) :
    dirichletSinePiHilbertBasis.repr u k = ⟪dirichletSinePiLp k, u⟫ := by
  rw [HilbertBasis.repr_apply_apply, dirichletSinePiHilbertBasis_apply]

end HilbertBasisSection

/-! ### 3. Dirichlet Sine Coefficients, Parseval's Identity, and $C^2$ Decay Bounds -/

section CoefficientsAndDecay

/-- The `k`-th Dirichlet sine Fourier coefficient of `f : ℝ → ℝ` on `(0, π)`:
`c_k(f) = √(2 / π) * ∫ x in 0..π, f x * sin ((k + 1) * x)`. -/
def dirichletSinePiCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((k : ℝ) + 1) * x)

/-- Definitional unfolding of `MeasureTheory.dirichletSinePiCoeff`. -/
theorem dirichletSinePiCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    dirichletSinePiCoeff f k =
      Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((k : ℝ) + 1) * x) := by
  rfl

/-- Expressing `dirichletSinePiCoeff f k` as the integral against `dirichletSinePiFun k`. -/
theorem dirichletSinePiCoeff_eq_integral_mul (f : ℝ → ℝ) (k : ℕ) :
    dirichletSinePiCoeff f k = ∫ x in (0 : ℝ)..Real.pi, f x * dirichletSinePiFun k x := by
  rw [dirichletSinePiCoeff_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [dirichletSinePiFun_def]
  ring

/-- Bridge between `dirichletSinePiHilbertBasis.repr (hf.toLp f) k` and
`dirichletSinePiCoeff f k`. -/
theorem dirichletSinePiHilbertBasis_repr_toLp {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) (k : ℕ) :
    dirichletSinePiHilbertBasis.repr (hf.toLp f) k = dirichletSinePiCoeff f k := by
  rw [dirichletSinePiHilbertBasis_repr_apply, real_inner_comm, dirichletSinePiLp_def,
    inner_toLp_intervalPi hf (memLp_dirichletSinePiFun k), dirichletSinePiCoeff_eq_integral_mul]

/-- Bridge between `dirichletSinePiHilbertBasis.repr u k` and `dirichletSinePiCoeff u k` for any
element `u : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))`. -/
theorem dirichletSinePiHilbertBasis_repr_eq_coeff
    (u : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) (k : ℕ) :
    dirichletSinePiHilbertBasis.repr u k = dirichletSinePiCoeff (u : ℝ → ℝ) k := by
  have hu : (Lp.memLp u).toLp (u : ℝ → ℝ) = u := Lp.toLp_coeFn u (Lp.memLp u)
  calc
    dirichletSinePiHilbertBasis.repr u k =
        dirichletSinePiHilbertBasis.repr ((Lp.memLp u).toLp (u : ℝ → ℝ)) k := by rw [hu]
    _ = dirichletSinePiCoeff (u : ℝ → ℝ) k :=
        dirichletSinePiHilbertBasis_repr_toLp (Lp.memLp u) k

/-- Polarized Parseval identity (`HasSum` form) for two functions in `L²((0, π))`. -/
theorem hasSum_dirichletSinePiCoeff_mul {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :
    HasSum (fun k : ℕ ↦ dirichletSinePiCoeff f k * dirichletSinePiCoeff g k)
      (∫ x in (0 : ℝ)..Real.pi, f x * g x) := by
  have hsum := dirichletSinePiHilbertBasis.hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  have hinner : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x in (0 : ℝ)..Real.pi, f x * g x :=
    inner_toLp_intervalPi hf hg
  rw [hinner] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [real_inner_comm (dirichletSinePiHilbertBasis k) (hf.toLp f),
    ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    dirichletSinePiHilbertBasis_repr_toLp hf k, dirichletSinePiHilbertBasis_repr_toLp hg k]

/-- Polarized Parseval identity (`tsum` form) for two functions in `L²((0, π))`. -/
theorem tsum_dirichletSinePiCoeff_mul {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :
    ∑' k : ℕ, dirichletSinePiCoeff f k * dirichletSinePiCoeff g k =
      ∫ x in (0 : ℝ)..Real.pi, f x * g x :=
  (hasSum_dirichletSinePiCoeff_mul hf hg).tsum_eq

/-- Parseval's identity (`HasSum` form) for `f ∈ L²((0, π))`. -/
theorem hasSum_dirichletSinePiCoeff_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :
    HasSum (fun k : ℕ ↦ (dirichletSinePiCoeff f k) ^ 2)
      (∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2) := by
  simpa only [sq] using hasSum_dirichletSinePiCoeff_mul hf hf

/-- Parseval's identity (`tsum` form) for `f ∈ L²((0, π))`. -/
theorem tsum_dirichletSinePiCoeff_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :
    ∑' k : ℕ, (dirichletSinePiCoeff f k) ^ 2 = ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 :=
  (hasSum_dirichletSinePiCoeff_sq hf).tsum_eq

/-- **Twice integration by parts** for $C^2([0, \pi])$ functions vanishing at `0` and `π`:
`dirichletSinePiCoeff f k = -((k + 1)⁻¹)^2 * dirichletSinePiCoeff (deriv (deriv f)) k`. -/
theorem dirichletSinePiCoeff_eq_neg_inv_sq_mul {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (k : ℕ) :
    dirichletSinePiCoeff f k =
      -(((k : ℝ) + 1)⁻¹ ^ 2) * dirichletSinePiCoeff (deriv (deriv f)) k := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  have hIcc : ([[(0 : ℝ), Real.pi]] : Set ℝ) = Set.Icc 0 Real.pi :=
    Set.uIcc_of_le Real.pi_pos.le
  set f' : ℝ → ℝ := derivWithin f (Set.Icc 0 Real.pi)
  set f'' : ℝ → ℝ := derivWithin f' (Set.Icc 0 Real.pi)
  have hf'_contDiff : ContDiffOn ℝ 1 f' (Set.Icc 0 Real.pi) :=
    hf.derivWithin hud (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf''_cont : ContinuousOn f'' (Set.Icc 0 Real.pi) :=
    hf'_contDiff.continuousOn_derivWithin hud le_rfl
  have hderiv1 : ∀ x ∈ ([[(0 : ℝ), Real.pi]] : Set ℝ),
      HasDerivWithinAt f (f' x) ([[(0 : ℝ), Real.pi]] : Set ℝ) x := by
    intro x hx
    rw [hIcc] at hx ⊢
    exact (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hderiv2 : ∀ x ∈ ([[(0 : ℝ), Real.pi]] : Set ℝ),
      HasDerivWithinAt f' (f'' x) ([[(0 : ℝ), Real.pi]] : Set ℝ) x := by
    intro x hx
    rw [hIcc] at hx ⊢
    exact (hf'_contDiff.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  set m : ℝ := (k : ℝ) + 1
  have hm : m ≠ 0 := by positivity
  have hv1 : ∀ x ∈ ([[(0 : ℝ), Real.pi]] : Set ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ -m⁻¹ * Real.cos (m * t)) (Real.sin (m * x))
        ([[(0 : ℝ), Real.pi]] : Set ℝ) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ -m⁻¹ * Real.cos (m * t))
        (-m⁻¹ * (-Real.sin (m * x) * (m * 1))) x :=
      (((hasDerivAt_id' x).const_mul m).cos).const_mul (-m⁻¹)
    have heq : -m⁻¹ * (-Real.sin (m * x) * (m * 1)) = Real.sin (m * x) := by
      field_simp [hm]
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have hv2 : ∀ x ∈ ([[(0 : ℝ), Real.pi]] : Set ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ m⁻¹ * Real.sin (m * t)) (Real.cos (m * x))
        ([[(0 : ℝ), Real.pi]] : Set ℝ) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ m⁻¹ * Real.sin (m * t))
        (m⁻¹ * (Real.cos (m * x) * (m * 1))) x :=
      (((hasDerivAt_id' x).const_mul m).sin).const_mul m⁻¹
    have heq : m⁻¹ * (Real.cos (m * x) * (m * 1)) = Real.cos (m * x) := by
      field_simp [hm]
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have hint_f' : IntervalIntegrable f' volume 0 Real.pi :=
    hf'_contDiff.continuousOn.intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_f'' : IntervalIntegrable f'' volume 0 Real.pi :=
    hf''_cont.intervalIntegrable_of_Icc Real.pi_pos.le
  have hint_sin : IntervalIntegrable (fun x : ℝ ↦ Real.sin (m * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (m * x)).intervalIntegrable 0 Real.pi
  have hint_cos : IntervalIntegrable (fun x : ℝ ↦ Real.cos (m * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (m * x)).intervalIntegrable 0 Real.pi
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hderiv1 hv1 hint_f' hint_sin
  rw [hf0, hfpi] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hderiv2 hv2 hint_f'' hint_cos
  have hsin_pi : Real.sin (m * Real.pi) = 0 := by
    rw [show m * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp [m]; push_cast; ring]
    exact Real.sin_nat_mul_pi (k + 1)
  have hsin_zero : Real.sin (m * 0) = 0 := by simp
  rw [hsin_pi, hsin_zero] at hibp2
  have hae_f'' : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 Real.pi →
      f'' x * Real.sin (m * x) = deriv (deriv f) x * Real.sin (m * x) := by
    have hne : ∀ᵐ x ∂volume, x ≠ Real.pi := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxne hxIoc
    rw [Set.uIoc_of_le Real.pi_pos.le] at hxIoc
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hxne⟩
    have hnhdsIoo : Set.Ioo (0 : ℝ) Real.pi ∈ nhds x := Ioo_mem_nhds hxIoo.1 hxIoo.2
    have hnhds : Set.Icc (0 : ℝ) Real.pi ∈ nhds x := Icc_mem_nhds hxIoo.1 hxIoo.2
    have hf'_eq : f' =ᶠ[nhds x] deriv f := by
      filter_upwards [hnhdsIoo] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have hf''_eq : f'' x = deriv (deriv f) x := by
      calc
        f'' x = deriv f' x := derivWithin_of_mem_nhds hnhds
        _ = deriv (deriv f) x := hf'_eq.deriv_eq
    rw [hf''_eq]
  have hint_eq : ∫ x in (0 : ℝ)..Real.pi, f'' x * Real.sin (m * x) =
      ∫ x in (0 : ℝ)..Real.pi, deriv (deriv f) x * Real.sin (m * x) :=
    intervalIntegral.integral_congr_ae hae_f''
  have hstep1 : ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (m * x) =
      m⁻¹ * ∫ x in (0 : ℝ)..Real.pi, f' x * Real.cos (m * x) := by
    rw [hibp1]
    simp only [zero_mul, sub_self, zero_sub]
    have hpull : ∫ x in (0 : ℝ)..Real.pi, f' x * (-m⁻¹ * Real.cos (m * x)) =
        (-m⁻¹) * ∫ x in (0 : ℝ)..Real.pi, f' x * Real.cos (m * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hpull]
    ring
  have hstep2 : ∫ x in (0 : ℝ)..Real.pi, f' x * Real.cos (m * x) =
      -m⁻¹ * ∫ x in (0 : ℝ)..Real.pi, f'' x * Real.sin (m * x) := by
    rw [hibp2]
    simp only [mul_zero, sub_self, zero_sub]
    have hpull : ∫ x in (0 : ℝ)..Real.pi, f'' x * (m⁻¹ * Real.sin (m * x)) =
        m⁻¹ * ∫ x in (0 : ℝ)..Real.pi, f'' x * Real.sin (m * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hpull]
    ring
  rw [dirichletSinePiCoeff_def, dirichletSinePiCoeff_def]
  change Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (m * x) =
    -(m⁻¹ ^ 2) * (Real.sqrt (2 / Real.pi) *
      ∫ x in (0 : ℝ)..Real.pi, deriv (deriv f) x * Real.sin (m * x))
  rw [hstep1, hstep2, hint_eq]
  ring

private lemma intervalIntegral_abs_sin_nat_succ_mul_pi :
    ∀ k : ℕ, ∫ u in (0 : ℝ)..(((k : ℝ) + 1) * Real.pi), |Real.sin u| = ((k : ℝ) + 1) * 2
  | 0 => by
    simp only [Nat.cast_zero, zero_add, one_mul]
    have hcongr : ∫ u in (0 : ℝ)..Real.pi, |Real.sin u| = ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hu
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
    rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  | k + 1 => by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := ((k : ℝ) + 1) * Real.pi) (c := (((k + 1 : ℕ) : ℝ) + 1) * Real.pi)
      ((by fun_prop : Continuous fun u : ℝ ↦ |Real.sin u|).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ ↦ |Real.sin u|).intervalIntegrable _ _)).symm
    have hshift : ∫ u in (((k : ℝ) + 1) * Real.pi)..((((k + 1 : ℕ) : ℝ) + 1) * Real.pi),
        |Real.sin u| = ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| := by
      have hcomp := intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ |Real.sin t|)
        (((k : ℝ) + 1) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
      have h0 : ((k : ℝ) + 1) * Real.pi + 0 = ((k : ℝ) + 1) * Real.pi := add_zero _
      have hpi : ((k : ℝ) + 1) * Real.pi + Real.pi = (((k + 1 : ℕ) : ℝ) + 1) * Real.pi := by
        push_cast; ring
      rw [h0, hpi] at hcomp
      refine hcomp.symm.trans (intervalIntegral.integral_congr fun u _ ↦ ?_)
      have hadd : Real.sin (((k : ℝ) + 1) * Real.pi + u) =
          Real.sin (u + ((k + 1 : ℕ) : ℝ) * Real.pi) := by
        congr 1; push_cast; ring
      rw [hadd, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h0 := intervalIntegral_abs_sin_nat_succ_mul_pi 0
    simp only [Nat.cast_zero, zero_add, one_mul] at h0
    rw [hsplit, intervalIntegral_abs_sin_nat_succ_mul_pi k, hshift, h0]
    push_cast
    ring

private lemma intervalIntegral_abs_sin_succ_mul (k : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, |Real.sin (((k : ℝ) + 1) * x)| = 2 := by
  have hm : (k : ℝ) + 1 ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ |Real.sin u|) hm
    (a := (0 : ℝ)) (b := Real.pi)
  rw [mul_zero, intervalIntegral_abs_sin_nat_succ_mul_pi k, smul_eq_mul] at hcomp
  rw [hcomp]
  field_simp [hm]

private lemma bddAbove_abs_deriv_deriv_image {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) :
    BddAbove ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  set f' : ℝ → ℝ := derivWithin f (Set.Icc 0 Real.pi)
  set f'' : ℝ → ℝ := derivWithin f' (Set.Icc 0 Real.pi)
  have hf'_contDiff : ContDiffOn ℝ 1 f' (Set.Icc 0 Real.pi) :=
    hf.derivWithin hud (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf''_cont : ContinuousOn f'' (Set.Icc 0 Real.pi) :=
    hf'_contDiff.continuousOn_derivWithin hud le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
  refine ⟨max C (max |deriv (deriv f) 0| |deriv (deriv f) Real.pi|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · rcases eq_or_lt_of_le hx.2 with rfl | hxpi
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · have hnhdsIoo : Set.Ioo (0 : ℝ) Real.pi ∈ nhds x := Ioo_mem_nhds hx0 hxpi
      have hnhds : Set.Icc (0 : ℝ) Real.pi ∈ nhds x := Icc_mem_nhds hx0 hxpi
      have hf'_eq : f' =ᶠ[nhds x] deriv f := by
        filter_upwards [hnhdsIoo] with y hy
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      have hf''_eq : f'' x = deriv (deriv f) x := by
        calc
          f'' x = deriv f' x := derivWithin_of_mem_nhds hnhds
          _ = deriv (deriv f) x := hf'_eq.deriv_eq
      rw [← hf''_eq]
      exact le_trans (hC x hx) (le_max_left _ _)

/-- **Sharp `O((k + 1)⁻²)` decay bound** for Dirichlet sine coefficients of $C^2([0, \pi])$
functions vanishing at `0` and `π`. -/
theorem abs_dirichletSinePiCoeff_le {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (k : ℕ) :
    |dirichletSinePiCoeff f k| ≤
      Real.sqrt (2 / Real.pi) * 2 * ((k : ℝ) + 1)⁻¹ ^ 2 *
        sSup ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi) := by
  set M : ℝ := sSup ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi)
  have hBdd : BddAbove ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi) :=
    bddAbove_abs_deriv_deriv_image hf
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, left_mem_Icc.mpr Real.pi_pos.le, rfl⟩)
  have hint_sin : IntervalIntegrable (fun x : ℝ ↦ M * |Real.sin (((k : ℝ) + 1) * x)|)
      volume 0 Real.pi :=
    ((by fun_prop : Continuous fun x : ℝ ↦ |Real.sin (((k : ℝ) + 1) * x)|).const_mul
      M).intervalIntegrable 0 Real.pi
  have hdom : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0 : ℝ) Real.pi →
      ‖deriv (deriv f) x * Real.sin (((k : ℝ) + 1) * x)‖ ≤
        M * |Real.sin (((k : ℝ) + 1) * x)| := by
    refine Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hxIcc : x ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioc_subset_Icc_self hx
    have hfx : |deriv (deriv f) x| ≤ M := le_csSup hBdd ⟨x, hxIcc, rfl⟩
    exact mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
  have hint_bound :
      ‖∫ x in (0 : ℝ)..Real.pi, deriv (deriv f) x * Real.sin (((k : ℝ) + 1) * x)‖ ≤
        ∫ x in (0 : ℝ)..Real.pi, M * |Real.sin (((k : ℝ) + 1) * x)| :=
    intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le hdom hint_sin
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    intervalIntegral_abs_sin_succ_mul k] at hint_bound
  rw [dirichletSinePiCoeff_eq_neg_inv_sq_mul hf hf0 hfpi k, dirichletSinePiCoeff_def,
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    ((k : ℝ) + 1)⁻¹ ^ 2 *
        (Real.sqrt (2 / Real.pi) *
          |∫ x in (0 : ℝ)..Real.pi, deriv (deriv f) x * Real.sin (((k : ℝ) + 1) * x)|) ≤
      ((k : ℝ) + 1)⁻¹ ^ 2 * (Real.sqrt (2 / Real.pi) * (M * 2)) := by
        gcongr
    _ = Real.sqrt (2 / Real.pi) * 2 * ((k : ℝ) + 1)⁻¹ ^ 2 * M := by ring

end CoefficientsAndDecay

/-! ### 4. Weighted Sobolev-Type Hilbert Scale `DirichletSobolevPiSpace γ` on `(0, π)` -/

section WeightedSobolevScale

private lemma nat_add_one_pos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity

private lemma one_le_nat_add_one (k : ℕ) : (1 : ℝ) ≤ (k : ℝ) + 1 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma rpow_nat_add_one_pos (γ : ℝ) (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1) ^ γ :=
  Real.rpow_pos_of_pos (nat_add_one_pos k) γ

private lemma rpow_nat_add_one_neg_mul (γ : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-γ) * ((k : ℝ) + 1) ^ γ = 1 := by
  rw [← Real.rpow_add (nat_add_one_pos k), neg_add_cancel, Real.rpow_zero]

private lemma rpow_nat_add_one_mul_neg (γ : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) ^ γ * ((k : ℝ) + 1) ^ (-γ) = 1 := by
  rw [mul_comm, rpow_nat_add_one_neg_mul]

/-- The weighted Sobolev-type Hilbert space $H^\gamma_0((0, \pi))$ of regularity order `γ : ℝ`,
consisting of real Dirichlet sine sequences `(c_k)_{k \in \mathbb{N}}` whose weighted sequence
`k ↦ ((k : ℝ) + 1) ^ γ * c_k` belongs to `ℓ²(ℕ)`. -/
@[ext]
structure DirichletSobolevPiSpace (γ : ℝ) : Type where
  /-- The underlying `ℓ²(ℕ)` sequence `k ↦ ((k : ℝ) + 1) ^ γ * c_k` of weighted Dirichlet sine
  coefficients. -/
  weighted : lp (fun _ : ℕ ↦ ℝ) 2

namespace DirichletSobolevPiSpace

/-- The `k`-th Dirichlet sine coefficient `c_k = ((k + 1) : ℝ) ^ (-γ) * u.weighted k` of
`u : DirichletSobolevPiSpace γ`. -/
def coeff {γ : ℝ} (u : DirichletSobolevPiSpace γ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-γ) * u.weighted k

/-- Definitional unfolding of `DirichletSobolevPiSpace.coeff`. -/
theorem coeff_def {γ : ℝ} (u : DirichletSobolevPiSpace γ) (k : ℕ) :
    u.coeff k = ((k : ℝ) + 1) ^ (-γ) * u.weighted k := by
  rfl

/-- Recovering `u.weighted k` from `u.coeff k`. -/
theorem weighted_apply_eq {γ : ℝ} (u : DirichletSobolevPiSpace γ) (k : ℕ) :
    u.weighted k = ((k : ℝ) + 1) ^ γ * u.coeff k := by
  rw [coeff_def, ← mul_assoc, rpow_nat_add_one_mul_neg, one_mul]

/-- Extensionality of `DirichletSobolevPiSpace γ` in terms of Dirichlet sine coefficients. -/
theorem ext_coeff {γ : ℝ} {u v : DirichletSobolevPiSpace γ} (h : ∀ k : ℕ, u.coeff k = v.coeff k) :
    u = v := by
  ext k
  rw [weighted_apply_eq, weighted_apply_eq, h k]

/-- Construct an element of `DirichletSobolevPiSpace γ` from a sequence `c : ℕ → ℝ` whose
`((k + 1) ^ γ)`-weighted sequence belongs to `ℓ²(ℕ)`. -/
def ofCoeff (γ : ℝ) (c : ℕ → ℝ) (hc : Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * c k) 2) :
    DirichletSobolevPiSpace γ :=
  ⟨⟨_, hc⟩⟩

/-- The `k`-th coefficient of `ofCoeff γ c hc` equals `c k`. -/
@[simp, grind =]
theorem coeff_ofCoeff (γ : ℝ) (c : ℕ → ℝ)
    (hc : Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * c k) 2) (k : ℕ) :
    (ofCoeff γ c hc).coeff k = c k := by
  change ((k : ℝ) + 1) ^ (-γ) * (((k : ℝ) + 1) ^ γ * c k) = c k
  rw [← mul_assoc, rpow_nat_add_one_neg_mul, one_mul]

instance instZero (γ : ℝ) : Zero (DirichletSobolevPiSpace γ) := ⟨⟨0⟩⟩

instance instAdd (γ : ℝ) : Add (DirichletSobolevPiSpace γ) := ⟨fun u v ↦ ⟨u.weighted + v.weighted⟩⟩

instance instNeg (γ : ℝ) : Neg (DirichletSobolevPiSpace γ) := ⟨fun u ↦ ⟨-u.weighted⟩⟩

instance instSub (γ : ℝ) : Sub (DirichletSobolevPiSpace γ) := ⟨fun u v ↦ ⟨u.weighted - v.weighted⟩⟩

instance instSMulReal (γ : ℝ) : SMul ℝ (DirichletSobolevPiSpace γ) :=
  ⟨fun c u ↦ ⟨c • u.weighted⟩⟩

instance instSMulNat (γ : ℝ) : SMul ℕ (DirichletSobolevPiSpace γ) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt (γ : ℝ) : SMul ℤ (DirichletSobolevPiSpace γ) := ⟨fun n u ↦ (n : ℝ) • u⟩

@[simp] theorem weighted_zero (γ : ℝ) : (0 : DirichletSobolevPiSpace γ).weighted = 0 := rfl

@[simp] theorem weighted_add {γ : ℝ} (u v : DirichletSobolevPiSpace γ) :
    (u + v).weighted = u.weighted + v.weighted := rfl

@[simp] theorem weighted_neg {γ : ℝ} (u : DirichletSobolevPiSpace γ) :
    (-u).weighted = -u.weighted := rfl

@[simp] theorem weighted_sub {γ : ℝ} (u v : DirichletSobolevPiSpace γ) :
    (u - v).weighted = u.weighted - v.weighted := rfl

@[simp] theorem weighted_smul {γ : ℝ} (c : ℝ) (u : DirichletSobolevPiSpace γ) :
    (c • u).weighted = c • u.weighted := rfl

@[simp] theorem coeff_zero (γ : ℝ) (k : ℕ) : (0 : DirichletSobolevPiSpace γ).coeff k = 0 := by
  simp [coeff_def]

@[simp] theorem coeff_add {γ : ℝ} (u v : DirichletSobolevPiSpace γ) (k : ℕ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by
  simp only [coeff_def, weighted_add, FunLike.coe_add, Pi.add_apply]
  ring

@[simp] theorem coeff_neg {γ : ℝ} (u : DirichletSobolevPiSpace γ) (k : ℕ) :
    (-u).coeff k = -u.coeff k := by
  simp only [coeff_def, weighted_neg, FunLike.coe_neg, Pi.neg_apply]
  ring

@[simp] theorem coeff_sub {γ : ℝ} (u v : DirichletSobolevPiSpace γ) (k : ℕ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by
  simp only [coeff_def, weighted_sub, FunLike.coe_sub, Pi.sub_apply]
  ring

@[simp] theorem coeff_smul {γ : ℝ} (c : ℝ) (u : DirichletSobolevPiSpace γ) (k : ℕ) :
    (c • u).coeff k = c * u.coeff k := by
  simp only [coeff_def, weighted_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem weighted_injective (γ : ℝ) :
    Function.Injective (weighted : DirichletSobolevPiSpace γ → lp (fun _ : ℕ ↦ ℝ) 2) :=
  fun _ _ h ↦ DirichletSobolevPiSpace.ext h

instance instAddCommGroup (γ : ℝ) : AddCommGroup (DirichletSobolevPiSpace γ) :=
  (weighted_injective γ).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by
      change (n : ℝ) • u.weighted = n • u.weighted
      exact Nat.cast_smul_eq_nsmul ℝ n u.weighted)
    (fun u n ↦ by
      change (n : ℝ) • u.weighted = n • u.weighted
      exact Int.cast_smul_eq_zsmul ℝ n u.weighted)

instance instModuleReal (γ : ℝ) : Module ℝ (DirichletSobolevPiSpace γ) :=
  (weighted_injective γ).module ℝ ⟨⟨weighted, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear projection `u ↦ u.weighted` into `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def weightedLinear (γ : ℝ) : DirichletSobolevPiSpace γ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := weighted
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instNormedAddCommGroup (γ : ℝ) : NormedAddCommGroup (DirichletSobolevPiSpace γ) :=
  NormedAddCommGroup.induced _ _ (weightedLinear γ) (weighted_injective γ)

instance instInnerProductSpace (γ : ℝ) : InnerProductSpace ℝ (DirichletSobolevPiSpace γ) :=
  InnerProductSpace.induced (weightedLinear γ)

/-- Canonical linear isometric isomorphism between `DirichletSobolevPiSpace γ` and
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def toLpEquiv (γ : ℝ) : DirichletSobolevPiSpace γ ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun := weighted
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace (γ : ℝ) : CompleteSpace (DirichletSobolevPiSpace γ) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hwu : CauchySeq fun n : ℕ ↦ (u n).weighted :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hwu
    exact ⟨⟨x⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hx ε hε⟩

/-- Inner product of two elements `u, v : DirichletSobolevPiSpace γ` equals
`⟪u.weighted, v.weighted⟫`. -/
theorem inner_eq_inner_weighted {γ : ℝ} (u v : DirichletSobolevPiSpace γ) :
    ⟪u, v⟫ = ⟪u.weighted, v.weighted⟫ :=
  rfl

/-- Norm of `u : DirichletSobolevPiSpace γ` equals `‖u.weighted‖`. -/
theorem norm_eq_norm_weighted {γ : ℝ} (u : DirichletSobolevPiSpace γ) :
    ‖u‖ = ‖u.weighted‖ :=
  rfl

/-- Parseval series expansion of the inner product on `DirichletSobolevPiSpace γ`. -/
theorem hasSum_inner {γ : ℝ} (u v : DirichletSobolevPiSpace γ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * γ) * (u.coeff k * v.coeff k)) ⟪u, v⟫ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) u.weighted v.weighted
  refine h.congr_fun fun k ↦ ?_
  rw [weighted_apply_eq, weighted_apply_eq, RCLike.inner_apply, conj_trivial, two_mul,
    Real.rpow_add (nat_add_one_pos k)]
  ring

/-- Parseval series expansion of `‖u‖ ^ 2` on `DirichletSobolevPiSpace γ`. -/
theorem hasSum_norm_sq {γ : ℝ} (u : DirichletSobolevPiSpace γ) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * γ) * (u.coeff k) ^ 2) (‖u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [sq] using hasSum_inner u u

end DirichletSobolevPiSpace

/-- Continuous linear inclusion `DirichletSobolevPiSpace γ →L[ℝ] DirichletSobolevPiSpace δ` for
`δ ≤ γ`, preserving every Dirichlet sine coefficient (`‖dirichletSobolevPiIncl hδγ‖ ≤ 1`). -/
def dirichletSobolevPiIncl {γ δ : ℝ} (hδγ : δ ≤ γ) :
    DirichletSobolevPiSpace γ →L[ℝ] DirichletSobolevPiSpace δ :=
  have hmem (u : DirichletSobolevPiSpace γ) :
      Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (δ - γ) * u.weighted k) 2 := by
    have hu2 : Summable fun k : ℕ ↦ ‖u.weighted k‖ ^ (2 : ENNReal).toReal :=
      (lp.memℓp u.weighted).summable (by norm_num)
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hu2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hnorm : ‖((k : ℝ) + 1) ^ (δ - γ) * u.weighted k‖ ≤ ‖u.weighted k‖ := by
      rw [norm_mul, Real.norm_of_nonneg (rpow_nat_add_one_pos (δ - γ) k).le]
      have hw : ((k : ℝ) + 1) ^ (δ - γ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_nat_add_one k) (sub_nonpos.mpr hδγ)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  let f : DirichletSobolevPiSpace γ →ₗ[ℝ] DirichletSobolevPiSpace δ :=
    { toFun := fun u ↦ ⟨⟨fun k : ℕ ↦ ((k : ℝ) + 1) ^ (δ - γ) * u.weighted k, hmem u⟩⟩
      map_add' := fun u v ↦ by
        ext k
        simp only [DirichletSobolevPiSpace.weighted_add, FunLike.coe_add, Pi.add_apply,
          lp.coe_mk]
        ring
      map_smul' := fun c u ↦ by
        ext k
        simp only [DirichletSobolevPiSpace.weighted_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, lp.coe_mk]
        ring }
  LinearMap.mkContinuous f 1 fun u ↦ by
    rw [one_mul]
    have hsq1 := DirichletSobolevPiSpace.hasSum_norm_sq (f u)
    have hsq2 := DirichletSobolevPiSpace.hasSum_norm_sq u
    have hle : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← hsq1.tsum_eq, ← hsq2.tsum_eq]
      refine hsq1.summable.tsum_le_tsum (fun k ↦ ?_) hsq2.summable
      have hcoeff : (f u).coeff k = u.coeff k := by
        change ((k : ℝ) + 1) ^ (-δ) * (((k : ℝ) + 1) ^ (δ - γ) * u.weighted k) =
          ((k : ℝ) + 1) ^ (-γ) * u.weighted k
        rw [← mul_assoc, ← Real.rpow_add (nat_add_one_pos k),
          show -δ + (δ - γ) = -γ by ring]
      rw [hcoeff]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (one_le_nat_add_one k) (by linarith)
    nlinarith [norm_nonneg (f u), norm_nonneg u]

/-- `dirichletSobolevPiIncl hδγ` preserves every Dirichlet sine coefficient. -/
@[simp, grind =]
theorem dirichletSobolevPiIncl_coeff {γ δ : ℝ} (hδγ : δ ≤ γ)
    (u : DirichletSobolevPiSpace γ) (k : ℕ) :
    (dirichletSobolevPiIncl hδγ u).coeff k = u.coeff k := by
  change ((k : ℝ) + 1) ^ (-δ) * (((k : ℝ) + 1) ^ (δ - γ) * u.weighted k) =
    ((k : ℝ) + 1) ^ (-γ) * u.weighted k
  rw [← mul_assoc, ← Real.rpow_add (nat_add_one_pos k), show -δ + (δ - γ) = -γ by ring]

/-- Canonical isometric isomorphism between `DirichletSobolevPiSpace 0` and
`Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))`. -/
def dirichletSobolevPiZeroEquivLp :
    DirichletSobolevPiSpace 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
  (DirichletSobolevPiSpace.toLpEquiv 0).trans dirichletSinePiHilbertBasis.repr.symm

/-- For `u : DirichletSobolevPiSpace 0`, the `k`-th basis coordinate of
`dirichletSobolevPiZeroEquivLp u` equals `u.coeff k`. -/
@[simp, grind =]
theorem dirichletSinePiHilbertBasis_repr_dirichletSobolevPiZeroEquivLp
    (u : DirichletSobolevPiSpace 0) (k : ℕ) :
    dirichletSinePiHilbertBasis.repr (dirichletSobolevPiZeroEquivLp u) k = u.coeff k := by
  rw [dirichletSobolevPiZeroEquivLp, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, DirichletSobolevPiSpace.coeff_def, neg_zero,
    Real.rpow_zero, one_mul]
  rfl

private theorem hasSum_coeff_mul_of_neg {γ : ℝ}
    (u : DirichletSobolevPiSpace (-γ)) (v : DirichletSobolevPiSpace γ) :
    HasSum (fun k : ℕ ↦ u.coeff k * v.coeff k) ⟪u.weighted, v.weighted⟫ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) u.weighted v.weighted
  refine h.congr_fun fun k ↦ ?_
  rw [u.weighted_apply_eq k, v.weighted_apply_eq k, RCLike.inner_apply, conj_trivial]
  linear_combination -(u.coeff k * v.coeff k) * rpow_nat_add_one_mul_neg γ k

/-- Continuous bilinear duality pairing
`dirichletSobolevPiPairing γ : DirichletSobolevPiSpace (-γ) →L[ℝ] DirichletSobolevPiSpace γ →L[ℝ] ℝ`
defined by `⟨u, v⟩ = ∑' k, u.coeff k * v.coeff k`. -/
def dirichletSobolevPiPairing (γ : ℝ) :
    DirichletSobolevPiSpace (-γ) →L[ℝ] DirichletSobolevPiSpace γ →L[ℝ] ℝ :=
  let innerCLM (u : DirichletSobolevPiSpace (-γ)) : DirichletSobolevPiSpace γ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∑' k : ℕ, u.coeff k * v.coeff k
        map_add' := fun v₁ v₂ ↦ by
          have hs₁ := (hasSum_coeff_mul_of_neg u v₁).summable
          have hs₂ := (hasSum_coeff_mul_of_neg u v₂).summable
          simp_rw [DirichletSobolevPiSpace.coeff_add, mul_add]
          exact hs₁.tsum_add hs₂
        map_smul' := fun c v ↦ by
          simp_rw [DirichletSobolevPiSpace.coeff_smul, RingHom.id_apply, smul_eq_mul,
            show ∀ k : ℕ, u.coeff k * (c * v.coeff k) = c * (u.coeff k * v.coeff k) from
              fun _ ↦ by ring,
            tsum_mul_left] }
      ‖u‖
      (fun v ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [(hasSum_coeff_mul_of_neg u v).tsum_eq, Real.norm_eq_abs,
          DirichletSobolevPiSpace.norm_eq_norm_weighted,
          DirichletSobolevPiSpace.norm_eq_norm_weighted]
        exact abs_real_inner_le_norm u.weighted v.weighted)
  let outerLM : DirichletSobolevPiSpace (-γ) →ₗ[ℝ] (DirichletSobolevPiSpace γ →L[ℝ] ℝ) :=
    { toFun := innerCLM
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change ∑' k : ℕ, (u₁ + u₂).coeff k * v.coeff k =
          (∑' k : ℕ, u₁.coeff k * v.coeff k) + ∑' k : ℕ, u₂.coeff k * v.coeff k
        simp_rw [DirichletSobolevPiSpace.coeff_add, add_mul]
        exact (hasSum_coeff_mul_of_neg u₁ v).summable.tsum_add
          (hasSum_coeff_mul_of_neg u₂ v).summable
      map_smul' := fun c u ↦ by
        ext v
        change ∑' k : ℕ, (c • u).coeff k * v.coeff k = c * ∑' k : ℕ, u.coeff k * v.coeff k
        simp_rw [DirichletSobolevPiSpace.coeff_smul,
          show ∀ k : ℕ, c * u.coeff k * v.coeff k = c * (u.coeff k * v.coeff k) from
            fun _ ↦ by ring,
          tsum_mul_left] }
  LinearMap.mkContinuous outerLM 1 fun u ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ by
      change |∑' k : ℕ, u.coeff k * v.coeff k| ≤ ‖u‖ * ‖v‖
      rw [(hasSum_coeff_mul_of_neg u v).tsum_eq, DirichletSobolevPiSpace.norm_eq_norm_weighted,
        DirichletSobolevPiSpace.norm_eq_norm_weighted]
      exact abs_real_inner_le_norm u.weighted v.weighted

/-- Evaluation of `dirichletSobolevPiPairing γ u v` as the convergent series
`∑' k, u.coeff k * v.coeff k`. -/
@[simp, grind =]
theorem dirichletSobolevPiPairing_apply (γ : ℝ)
    (u : DirichletSobolevPiSpace (-γ)) (v : DirichletSobolevPiSpace γ) :
    dirichletSobolevPiPairing γ u v = ∑' k : ℕ, u.coeff k * v.coeff k :=
  rfl

/-- At `γ = 0`, the duality pairing `dirichletSobolevPiPairing 0` agrees with the `L²((0, π))`
inner product under `dirichletSobolevPiZeroEquivLp`. -/
theorem dirichletSobolevPiPairing_zero_apply (u v : DirichletSobolevPiSpace 0) :
    dirichletSobolevPiPairing 0 (dirichletSobolevPiIncl (by norm_num) u) v =
      ⟪dirichletSobolevPiZeroEquivLp u, dirichletSobolevPiZeroEquivLp v⟫ := by
  have hle : (-0 : ℝ) ≤ 0 := by norm_num
  rw [dirichletSobolevPiPairing_apply,
    (hasSum_coeff_mul_of_neg (dirichletSobolevPiIncl hle u) v).tsum_eq]
  have hinner : ⟪(dirichletSobolevPiIncl hle u).weighted, v.weighted⟫ =
      ⟪u.weighted, v.weighted⟫ := by
    rw [← (hasSum_coeff_mul_of_neg (dirichletSobolevPiIncl hle u) v).tsum_eq]
    have h0 : HasSum (fun k : ℕ ↦ u.coeff k * v.coeff k) ⟪u.weighted, v.weighted⟫ := by
      have h := lp.hasSum_inner (𝕜 := ℝ) u.weighted v.weighted
      refine h.congr_fun fun k ↦ ?_
      rw [DirichletSobolevPiSpace.coeff_def, DirichletSobolevPiSpace.coeff_def, neg_zero,
        Real.rpow_zero, one_mul, one_mul, RCLike.inner_apply, conj_trivial, mul_comm]
    refine (tsum_congr fun k ↦ ?_).trans h0.tsum_eq
    rw [dirichletSobolevPiIncl_coeff hle u k]
  rw [hinner, dirichletSobolevPiZeroEquivLp, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.inner_map_map]
  rfl

/-- Square-summability of `((k + 1) ^ γ * dirichletSinePiCoeff f k)` for every `γ < 3 / 2` when
`f ∈ C^2([0, π])` vanishes at `0` and `π`. -/
theorem memℓp_dirichletSinePiCoeff_of_lt_three_halves {γ : ℝ} (hγ : γ < 3 / 2) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0) :
    Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * dirichletSinePiCoeff f k) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  set C : ℝ := Real.sqrt (2 / Real.pi) * 2 *
    sSup ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi)
  have hBdd : BddAbove ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi) :=
    bddAbove_abs_deriv_deriv_image hf
  have hM_nonneg : 0 ≤ sSup ((fun x ↦ |deriv (deriv f) x|) '' Set.Icc 0 Real.pi) :=
    le_trans (abs_nonneg _) (le_csSup hBdd ⟨0, left_mem_Icc.mpr Real.pi_pos.le, rfl⟩)
  have hC_nonneg : 0 ≤ C := by positivity
  have hp : 1 < 4 - 2 * γ := by linarith
  have hsum : Summable fun k : ℕ ↦ C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (4 - 2 * γ))⁻¹ :=
    ((Real.summable_nat_rpow_inv.mpr hp).comp_injective (add_left_injective 1)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hdecay : |dirichletSinePiCoeff f k| ≤ C * ((k : ℝ) + 1)⁻¹ ^ 2 := by
    dsimp only [C]
    linarith [abs_dirichletSinePiCoeff_le hf hf0 hfpi k]
  have hnorm : ‖((k : ℝ) + 1) ^ γ * dirichletSinePiCoeff f k‖ ≤
      C * ((k : ℝ) + 1) ^ (γ - 2) := by
    rw [norm_mul, Real.norm_of_nonneg (rpow_nat_add_one_pos γ k).le, Real.norm_eq_abs]
    have hinv2 : ((k : ℝ) + 1)⁻¹ ^ 2 = ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul (nat_add_one_pos k).le]
      norm_num
    calc
      ((k : ℝ) + 1) ^ γ * |dirichletSinePiCoeff f k| ≤
          ((k : ℝ) + 1) ^ γ * (C * ((k : ℝ) + 1)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hdecay (rpow_nat_add_one_pos γ k).le
      _ = C * (((k : ℝ) + 1) ^ γ * ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
        rw [hinv2]; ring
      _ = C * ((k : ℝ) + 1) ^ (γ - 2) := by
        rw [← Real.rpow_add (nat_add_one_pos k), sub_eq_add_neg]
  calc
    ‖((k : ℝ) + 1) ^ γ * dirichletSinePiCoeff f k‖ ^ 2 ≤
        (C * ((k : ℝ) + 1) ^ (γ - 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = C ^ 2 * (((k + 1 : ℕ) : ℝ) ^ (4 - 2 * γ))⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (γ - 2)) 2,
        ← Real.rpow_mul (nat_add_one_pos k).le, Nat.cast_ofNat,
        show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        show (γ - 2) * 2 = -(4 - 2 * γ) by ring, Real.rpow_neg (Nat.cast_nonneg _)]

/-- Canonical embedding of a $C^2([0, \pi])$ function vanishing at `0` and `π` into
`DirichletSobolevPiSpace 1`. -/
def dirichletSobolevPiOneOfContDiff {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0) :
    DirichletSobolevPiSpace 1 :=
  DirichletSobolevPiSpace.ofCoeff 1 (dirichletSinePiCoeff f)
    (memℓp_dirichletSinePiCoeff_of_lt_three_halves (by norm_num) hf hf0 hfpi)

/-- The Dirichlet sine coefficients of `dirichletSobolevPiOneOfContDiff hf hf0 hfpi` equal
`dirichletSinePiCoeff f`. -/
@[simp, grind =]
theorem dirichletSobolevPiOneOfContDiff_coeff {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (k : ℕ) :
    (dirichletSobolevPiOneOfContDiff hf hf0 hfpi).coeff k = dirichletSinePiCoeff f k :=
  DirichletSobolevPiSpace.coeff_ofCoeff 1 _ _ k

/-- Canonical embedding of a $C^2([0, \pi])$ function vanishing at `0` and `π` into
`DirichletSobolevPiSpace γ` for every `γ ≤ 1`. -/
def dirichletSobolevPiOfContDiff {γ : ℝ} (hγ : γ ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0) :
    DirichletSobolevPiSpace γ :=
  dirichletSobolevPiIncl hγ (dirichletSobolevPiOneOfContDiff hf hf0 hfpi)

/-- The Dirichlet sine coefficients of `dirichletSobolevPiOfContDiff hγ hf hf0 hfpi` equal
`dirichletSinePiCoeff f`. -/
@[simp, grind =]
theorem dirichletSobolevPiOfContDiff_coeff {γ : ℝ} (hγ : γ ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (k : ℕ) :
    (dirichletSobolevPiOfContDiff hγ hf hf0 hfpi).coeff k = dirichletSinePiCoeff f k := by
  rw [dirichletSobolevPiOfContDiff, dirichletSobolevPiIncl_coeff,
    dirichletSobolevPiOneOfContDiff_coeff]

end WeightedSobolevScale

/-! ### 5. Positive and Negative Regularity Witnesses -/

section Witnesses

/-- Exact Dirichlet sine coefficients of the `n`-th eigenfunction `dirichletSinePiFun n`. -/
@[simp, grind =]
theorem dirichletSinePiCoeff_dirichletSinePiFun (n k : ℕ) :
    dirichletSinePiCoeff (dirichletSinePiFun n) k = if k = n then 1 else 0 := by
  rw [← dirichletSinePiHilbertBasis_repr_toLp (memLp_dirichletSinePiFun n) k,
    dirichletSinePiHilbertBasis_repr_apply]
  change ⟪dirichletSinePiLp k, dirichletSinePiLp n⟫ = if k = n then 1 else 0
  exact inner_dirichletSinePiLp k n

/-- **Positive witness**: for every `γ : ℝ` and `n : ℕ` (in particular `n = 0`, corresponding to
`dirichletSinePiFun 0`), the `n`-th Dirichlet sine mode defines an element of
`DirichletSobolevPiSpace γ` with `k`-th coefficient `δ_{kn}` and norm `(n + 1) ^ γ`. -/
def dirichletSobolevPiEigenmode (γ : ℝ) (n : ℕ) : DirichletSobolevPiSpace γ :=
  have hmem :
      Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ γ * dirichletSinePiCoeff (dirichletSinePiFun n) k) 2 := by
    refine memℓp_gen ?_
    have hsupport : ∀ k ∉ ({n} : Finset ℕ),
        ‖((k : ℝ) + 1) ^ γ * dirichletSinePiCoeff (dirichletSinePiFun n) k‖ ^
          (2 : ENNReal).toReal = 0 := by
      intro k hk
      rw [Finset.mem_singleton] at hk
      simp [hk]
    exact summable_of_ne_finset_zero hsupport
  DirichletSobolevPiSpace.ofCoeff γ (dirichletSinePiCoeff (dirichletSinePiFun n)) hmem

/-- Coefficients of `dirichletSobolevPiEigenmode γ n`. -/
@[simp, grind =]
theorem dirichletSobolevPiEigenmode_coeff (γ : ℝ) (n k : ℕ) :
    (dirichletSobolevPiEigenmode γ n).coeff k = if k = n then 1 else 0 := by
  rw [dirichletSobolevPiEigenmode, DirichletSobolevPiSpace.coeff_ofCoeff,
    dirichletSinePiCoeff_dirichletSinePiFun]

/-- Exact Hilbert norm `‖dirichletSobolevPiEigenmode γ n‖ = ((n : ℝ) + 1) ^ γ` (equal to `1` for
the fundamental mode `n = 0`). -/
theorem norm_dirichletSobolevPiEigenmode (γ : ℝ) (n : ℕ) :
    ‖dirichletSobolevPiEigenmode γ n‖ = ((n : ℝ) + 1) ^ γ := by
  have hsq : ‖dirichletSobolevPiEigenmode γ n‖ ^ 2 = (((n : ℝ) + 1) ^ γ) ^ 2 := by
    have hsum := DirichletSobolevPiSpace.hasSum_norm_sq (dirichletSobolevPiEigenmode γ n)
    have hsingle : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * γ) *
        ((dirichletSobolevPiEigenmode γ n).coeff k) ^ 2) (((n : ℝ) + 1) ^ (2 * γ)) := by
      refine (hasSum_ite_eq n (((n : ℝ) + 1) ^ (2 * γ))).congr_fun fun k ↦ ?_
      simp only [dirichletSobolevPiEigenmode_coeff]
      split_ifs with h <;> simp [h]
    rw [hsum.unique hsingle, two_mul, Real.rpow_add (nat_add_one_pos n), sq]
  nlinarith [norm_nonneg (dirichletSobolevPiEigenmode γ n), (rpow_nat_add_one_pos γ n).le]

/-- **Negative witness (failure of `ℓ²` summability at the `H^{1/2}` threshold)**: the sequence
`k ↦ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))` is not in `ℓ²(ℕ)`. -/
theorem not_memℓp_inv_sqrt_nat_add_one :
    ¬ Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) 2 := by
  intro hmem
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hmem
  have hcongr : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹ := by
    refine hmem.congr fun k ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (nat_add_one_pos k).le, Nat.cast_ofNat,
      show -(1 / 2 : ℝ) * 2 = -(1 : ℝ) by norm_num,
      Real.rpow_neg (nat_add_one_pos k).le,
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  have hharm : Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℝ))⁻¹ :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℝ))⁻¹) 1).mp hcongr
  have hgt : (1 : ℝ) < 1 := Real.summable_nat_rpow_inv.mp hharm
  linarith

/-- **Negative witness (strict separation `H¹_0((0, π)) ⊊ L²((0, π))`)**: the sequence
`k ↦ ((k : ℝ) + 1)⁻¹` belongs to `ℓ²(ℕ)` (giving a valid element of
`DirichletSobolevPiSpace 0`), yet its `H¹`-weighted sequence
`k ↦ ((k : ℝ) + 1) ^ 1 * ((k : ℝ) + 1)⁻¹` is not in `ℓ²(ℕ)`. -/
theorem memℓp_inv_nat_add_one :
    Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).comp_injective (add_left_injective 1)
  refine hsum.congr fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  exact (inv_pow ((k + 1 : ℕ) : ℝ) 2).symm

/-- The `H¹`-weighted sequence `k ↦ ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1)⁻¹` does not belong
to `ℓ²(ℕ)`. -/
theorem not_memℓp_weighted_one_inv_nat_add_one :
    ¬ Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1)⁻¹) 2 := by
  intro hmem
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)] at hmem
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine hmem.congr fun k ↦ ?_
    have hk : (k : ℝ) + 1 ≠ 0 := (nat_add_one_pos k).ne'
    simp [hk]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero)

end Witnesses

end MeasureTheory
