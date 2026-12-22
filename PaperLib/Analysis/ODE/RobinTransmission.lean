/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Robin Boundary-Value Transmission ODEs and Stretched-Coordinate PML Symbols

Reusable theory for one-dimensional second-order constant-coefficient Robin
boundary-value and domain-decomposition transmission ODEs in both diffusive (`-u'' + s^2 u = 0`
over `ℝ`) and oscillatory (`u'' + μ^2 u = 0` over `ℂ`) regimes, together with stretched-coordinate
perfectly matched layer (PML) Dirichlet-to-Neumann ODEs and symbols on `[-D, 0]`.

## Main declarations

* Diffusive Robin BVP modes and transmission factors: `ODE.robinDiffusiveLeft`,
  `ODE.robinDiffusiveRight`, `ODE.hasDerivAt_robinDiffusiveLeft`,
  `ODE.hasDerivAt_robinDiffusiveLeft_deriv`, `ODE.hasDerivAt_robinDiffusiveRight`,
  `ODE.hasDerivAt_robinDiffusiveRight_deriv`, `ODE.robinDiffusiveLeft_outer_bc`,
  `ODE.robinDiffusiveRight_outer_bc`, `ODE.robinDiffusiveRho1`, `ODE.robinDiffusiveRho2`,
  `ODE.robinDiffusive_transmission_left_eq`, `ODE.robinDiffusive_transmission_right_eq`,
  `ODE.robinDiffusiveRho1_mul_rho2_transparent`, `ODE.robinDiffusiveDtNRight`,
  `ODE.robinDiffusiveDtNLeft`, `ODE.robinDiffusiveRho1_eq_zero_of_dtN`,
  `ODE.robinDiffusiveRho2_eq_zero_of_dtN`, `ODE.robinDiffusiveDtNRight_eq_neg_deriv_div`,
  `ODE.robinDiffusiveDtNLeft_eq_deriv_div`, `ODE.tendsto_robinDiffusiveDtNRight_div`,
  `ODE.tendsto_robinDiffusiveDtNLeft_div`, `ODE.tendsto_robinDiffusive_dirichlet_limit`,
  `ODE.hasDerivAt_halfLineTransparent`, `ODE.halfLineTransparent_ode`,
  `ODE.tendsto_halfLineTransparent_atBot`, `ODE.halfLineTransparent_bc`.
* Complex oscillatory Robin BVP modes, analytic continuation, and transmission factors:
  `ODE.robinOscillatoryLeft`, `ODE.robinOscillatoryRight`, `ODE.hasDerivAt_robinOscillatoryLeft`,
  `ODE.hasDerivAt_robinOscillatoryLeft_deriv`, `ODE.hasDerivAt_robinOscillatoryRight`,
  `ODE.hasDerivAt_robinOscillatoryRight_deriv`, `ODE.robinOscillatoryLeft_outer_bc`,
  `ODE.robinOscillatoryRight_outer_bc`, `ODE.robinOscillatoryRho1`, `ODE.robinOscillatoryRho2`,
  `ODE.robinOscillatory_transmission_left_eq`, `ODE.robinOscillatory_transmission_right_eq`,
  `ODE.robinOscillatoryLeft_I_mul`, `ODE.robinOscillatoryRight_I_mul`,
  `ODE.robinOscillatoryRho1_I_mul`, `ODE.robinOscillatoryRho2_I_mul`,
  `ODE.robinOscillatoryRho1_mul_rho2_transparent`, `ODE.robinOscillatoryDtNRight`,
  `ODE.robinOscillatoryDtNLeft`, `ODE.robinOscillatoryRho1_eq_zero_of_dtN`,
  `ODE.robinOscillatoryRho2_eq_zero_of_dtN`, `ODE.robinOscillatoryDtNRight_eq_neg_deriv_div`,
  `ODE.robinOscillatoryDtNLeft_eq_deriv_div`.
* Stretched-coordinate 1D PML Dirichlet-to-Neumann ODEs and symbols: `ODE.pmlCoord`,
  `ODE.pmlStretch`, `ODE.pmlMode`, `ODE.pmlDirichletDtNSymbol`, `ODE.pmlNeumannDtNSymbol`,
  `ODE.hasDerivWithinAt_pmlCoord`, `ODE.hasDerivAt_pmlCoord`, `ODE.hasDerivWithinAt_pmlMode`,
  `ODE.hasDerivWithinAt_pmlMode_stretched`, `ODE.hasDerivAt_pmlMode`,
  `ODE.hasDerivAt_pmlMode_stretched`, `ODE.pmlDirichlet_derivWithin_zero`,
  `ODE.pmlNeumann_derivWithin_zero`, `ODE.pmlExp_eq_of_integral`,
  `ODE.pmlDirichletDtNSymbol_reflection`, `ODE.pmlNeumannDtNSymbol_reflection`.
* Concrete positive and negative witnesses: `ODE.robinDiffusive_witness_positive`,
  `ODE.robinDiffusive_witness_negative`, `ODE.robinOscillatory_witness_positive`,
  `ODE.robinOscillatory_witness_negative`, `ODE.pml_witness_positive`, `ODE.pml_witness_negative`.

## References

* Martin J. Gander, Hui Zhang, *Schwarz methods by domain truncation*, arXiv:2207.09791 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ODE

open Filter Set Topology

/-! ### 1. Diffusive Robin BVP Modes and Transmission Factors -/

/-- Left-subdomain diffusive Robin mode solving `-u'' + s^2 u = 0` with `-u'(0) + p_l u(0) = 0`. -/
noncomputable def robinDiffusiveLeft (s p_l x : ℝ) : ℝ :=
  s * Real.cosh (s * x) + p_l * Real.sinh (s * x)

/-- Explicit defining formula for `ODE.robinDiffusiveLeft`. -/
theorem robinDiffusiveLeft_def (s p_l x : ℝ) :
    robinDiffusiveLeft s p_l x = s * Real.cosh (s * x) + p_l * Real.sinh (s * x) := rfl

@[simp, grind =]
theorem robinDiffusiveLeft_zero (s p_l : ℝ) : robinDiffusiveLeft s p_l 0 = s := by
  simp [robinDiffusiveLeft]

/-- Right-subdomain diffusive Robin mode solving `-u'' + s^2 u = 0` with `u'(1) + p_r u(1) = 0`. -/
noncomputable def robinDiffusiveRight (s p_r x : ℝ) : ℝ :=
  s * Real.cosh (s * (1 - x)) + p_r * Real.sinh (s * (1 - x))

/-- Explicit defining formula for `ODE.robinDiffusiveRight`. -/
theorem robinDiffusiveRight_def (s p_r x : ℝ) :
    robinDiffusiveRight s p_r x = s * Real.cosh (s * (1 - x)) + p_r * Real.sinh (s * (1 - x)) :=
  rfl

@[simp, grind =]
theorem robinDiffusiveRight_one (s p_r : ℝ) : robinDiffusiveRight s p_r 1 = s := by
  simp [robinDiffusiveRight]

private lemma hasDerivAt_real_lin_cosh_sinh {a b c d : ℝ} {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ a * Real.cosh (g y) + b * Real.sinh (g y))
      (a * (Real.sinh (g x) * g') + b * (Real.cosh (g x) * g')) x ∧
    HasDerivAt (fun y ↦ c * Real.sinh (g y) + d * Real.cosh (g y))
      (c * (Real.cosh (g x) * g') + d * (Real.sinh (g x) * g')) x :=
  ⟨(((Real.hasDerivAt_cosh (g x)).comp x hg).const_mul a).fun_add
      (((Real.hasDerivAt_sinh (g x)).comp x hg).const_mul b),
   (((Real.hasDerivAt_sinh (g x)).comp x hg).const_mul c).fun_add
      (((Real.hasDerivAt_cosh (g x)).comp x hg).const_mul d)⟩

private lemma hasDerivAt_real_mul (s x : ℝ) : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
  simpa using (hasDerivAt_id x).const_mul s

private lemma hasDerivAt_real_one_sub_mul (s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ s * (1 - y)) (-s) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  simpa [mul_neg_one] using hsub.const_mul s

/-- First derivative of `ODE.robinDiffusiveLeft` at `x : ℝ`. -/
theorem hasDerivAt_robinDiffusiveLeft (s p_l x : ℝ) :
    HasDerivAt (robinDiffusiveLeft s p_l)
      (s ^ 2 * Real.sinh (s * x) + p_l * s * Real.cosh (s * x)) x := by
  have h := (hasDerivAt_real_lin_cosh_sinh (a := s) (b := p_l) (c := 0) (d := 0)
    (hasDerivAt_real_mul s x)).1
  change HasDerivAt (robinDiffusiveLeft s p_l) _ x at h; convert h using 1; ring

/-- Second derivative of `ODE.robinDiffusiveLeft`, verifying `u'' = s^2 * u` everywhere on `ℝ`. -/
theorem hasDerivAt_robinDiffusiveLeft_deriv (s p_l x : ℝ) :
    HasDerivAt (deriv (robinDiffusiveLeft s p_l)) (s ^ 2 * robinDiffusiveLeft s p_l x) x := by
  rw [show deriv (robinDiffusiveLeft s p_l) =
      fun y ↦ s ^ 2 * Real.sinh (s * y) + p_l * s * Real.cosh (s * y) from
    funext fun y ↦ (hasDerivAt_robinDiffusiveLeft s p_l y).deriv]
  convert (hasDerivAt_real_lin_cosh_sinh (a := 0) (b := 0) (c := s ^ 2) (d := p_l * s)
    (hasDerivAt_real_mul s x)).2 using 1
  rw [robinDiffusiveLeft_def]; ring

/-- First derivative of `ODE.robinDiffusiveRight` at `x : ℝ`. -/
theorem hasDerivAt_robinDiffusiveRight (s p_r x : ℝ) :
    HasDerivAt (robinDiffusiveRight s p_r)
      (-s ^ 2 * Real.sinh (s * (1 - x)) - p_r * s * Real.cosh (s * (1 - x))) x := by
  have h := (hasDerivAt_real_lin_cosh_sinh (a := s) (b := p_r) (c := 0) (d := 0)
    (hasDerivAt_real_one_sub_mul s x)).1
  change HasDerivAt (robinDiffusiveRight s p_r) _ x at h; convert h using 1; ring

/-- Second derivative of `ODE.robinDiffusiveRight`, verifying `u'' = s^2 * u` everywhere on `ℝ`. -/
theorem hasDerivAt_robinDiffusiveRight_deriv (s p_r x : ℝ) :
    HasDerivAt (deriv (robinDiffusiveRight s p_r)) (s ^ 2 * robinDiffusiveRight s p_r x) x := by
  rw [show deriv (robinDiffusiveRight s p_r) =
      fun y ↦ -s ^ 2 * Real.sinh (s * (1 - y)) + (-p_r * s) * Real.cosh (s * (1 - y)) by
    ext y; rw [(hasDerivAt_robinDiffusiveRight s p_r y).deriv]; ring]
  convert (hasDerivAt_real_lin_cosh_sinh (a := 0) (b := 0) (c := -s ^ 2) (d := -p_r * s)
    (hasDerivAt_real_one_sub_mul s x)).2 using 1
  rw [robinDiffusiveRight_def]; ring

/-- Outer left Robin boundary condition `-u_1'(0) + p_l u_1(0) = 0`. -/
theorem robinDiffusiveLeft_outer_bc (s p_l : ℝ) :
    -deriv (robinDiffusiveLeft s p_l) 0 + p_l * robinDiffusiveLeft s p_l 0 = 0 := by
  rw [(hasDerivAt_robinDiffusiveLeft s p_l 0).deriv, robinDiffusiveLeft_zero]; simp

/-- Outer right Robin boundary condition `u_2'(1) + p_r u_2(1) = 0`. -/
theorem robinDiffusiveRight_outer_bc (s p_r : ℝ) :
    deriv (robinDiffusiveRight s p_r) 1 + p_r * robinDiffusiveRight s p_r 1 = 0 := by
  rw [(hasDerivAt_robinDiffusiveRight s p_r 1).deriv, robinDiffusiveRight_one]; simp

/-- Left-to-right diffusive subdomain transmission factor `ρ_1`. -/
noncomputable def robinDiffusiveRho1 (s p_l p_r σ1r X1r : ℝ) : ℝ :=
  ((s ^ 2 - σ1r * p_r) * Real.sinh (s * (X1r - 1)) -
      Real.cosh (s * (X1r - 1)) * s * (p_r - σ1r)) /
    ((s ^ 2 + σ1r * p_l) * Real.sinh (s * X1r) + Real.cosh (s * X1r) * s * (p_l + σ1r))

/-- Explicit defining formula for `ODE.robinDiffusiveRho1`. -/
theorem robinDiffusiveRho1_def (s p_l p_r σ1r X1r : ℝ) :
    robinDiffusiveRho1 s p_l p_r σ1r X1r =
      ((s ^ 2 - σ1r * p_r) * Real.sinh (s * (X1r - 1)) -
          Real.cosh (s * (X1r - 1)) * s * (p_r - σ1r)) /
        ((s ^ 2 + σ1r * p_l) * Real.sinh (s * X1r) + Real.cosh (s * X1r) * s * (p_l + σ1r)) := rfl

/-- Right-to-left diffusive subdomain transmission factor `ρ_2`. -/
noncomputable def robinDiffusiveRho2 (s p_l p_r σ2l X2l : ℝ) : ℝ :=
  ((s ^ 2 - σ2l * p_l) * Real.sinh (s * X2l) + Real.cosh (s * X2l) * s * (p_l - σ2l)) /
    ((s ^ 2 + σ2l * p_r) * Real.sinh (s * (X2l - 1)) -
      Real.cosh (s * (X2l - 1)) * s * (p_r + σ2l))

/-- Explicit defining formula for `ODE.robinDiffusiveRho2`. -/
theorem robinDiffusiveRho2_def (s p_l p_r σ2l X2l : ℝ) :
    robinDiffusiveRho2 s p_l p_r σ2l X2l =
      ((s ^ 2 - σ2l * p_l) * Real.sinh (s * X2l) + Real.cosh (s * X2l) * s * (p_l - σ2l)) /
        ((s ^ 2 + σ2l * p_r) * Real.sinh (s * (X2l - 1)) -
          Real.cosh (s * (X2l - 1)) * s * (p_r + σ2l)) := rfl

/-- Right-interface diffusive Robin transmission determines `A1 = robinDiffusiveRho1 * A2`. -/
theorem robinDiffusive_transmission_left_eq {s p_l p_r σ1r X1r A1 A2 : ℝ}
    (htr : deriv (fun x ↦ A1 * robinDiffusiveLeft s p_l x) X1r +
        σ1r * (A1 * robinDiffusiveLeft s p_l X1r) =
      deriv (fun x ↦ A2 * robinDiffusiveRight s p_r x) X1r +
        σ1r * (A2 * robinDiffusiveRight s p_r X1r))
    (hden : (s ^ 2 + σ1r * p_l) * Real.sinh (s * X1r) +
        Real.cosh (s * X1r) * s * (p_l + σ1r) ≠ 0) :
    A1 = robinDiffusiveRho1 s p_l p_r σ1r X1r * A2 := by
  rw [((hasDerivAt_robinDiffusiveLeft s p_l X1r).const_mul A1).deriv,
    ((hasDerivAt_robinDiffusiveRight s p_r X1r).const_mul A2).deriv,
    robinDiffusiveLeft_def, robinDiffusiveRight_def,
    show s * (1 - X1r) = -(s * (X1r - 1)) by ring, Real.sinh_neg, Real.cosh_neg] at htr
  rw [robinDiffusiveRho1_def, div_mul_eq_mul_div, eq_div_iff hden]; linarith

/-- Left-interface diffusive Robin transmission determines `A2 = robinDiffusiveRho2 * A1`. -/
theorem robinDiffusive_transmission_right_eq {s p_l p_r σ2l X2l A1 A2 : ℝ}
    (htr : -deriv (fun x ↦ A2 * robinDiffusiveRight s p_r x) X2l +
        σ2l * (A2 * robinDiffusiveRight s p_r X2l) =
      -deriv (fun x ↦ A1 * robinDiffusiveLeft s p_l x) X2l +
        σ2l * (A1 * robinDiffusiveLeft s p_l X2l))
    (hden : (s ^ 2 + σ2l * p_r) * Real.sinh (s * (X2l - 1)) -
        Real.cosh (s * (X2l - 1)) * s * (p_r + σ2l) ≠ 0) :
    A2 = robinDiffusiveRho2 s p_l p_r σ2l X2l * A1 := by
  rw [((hasDerivAt_robinDiffusiveLeft s p_l X2l).const_mul A1).deriv,
    ((hasDerivAt_robinDiffusiveRight s p_r X2l).const_mul A2).deriv,
    robinDiffusiveLeft_def, robinDiffusiveRight_def,
    show s * (1 - X2l) = -(s * (X2l - 1)) by ring, Real.sinh_neg, Real.cosh_neg] at htr
  rw [robinDiffusiveRho2_def, div_mul_eq_mul_div, eq_div_iff hden]; linarith

/-- Transparent outer boundary specialization (`p_l = p_r = s`): the two-subdomain convergence
factor collapses to the unbounded-domain reflection product times `exp (-2 (X1r - X2l) s)`. -/
theorem robinDiffusiveRho1_mul_rho2_transparent {s σ1r σ2l X1r X2l : ℝ}
    (hs : s ≠ 0) (h1 : s + σ1r ≠ 0) (h2 : s + σ2l ≠ 0) :
    robinDiffusiveRho1 s s s σ1r X1r * robinDiffusiveRho2 s s s σ2l X2l =
      ((s - σ1r) / (s + σ1r)) * ((s - σ2l) / (s + σ2l)) *
        Real.exp (-2 * (X1r - X2l) * s) := by
  rw [robinDiffusiveRho1_def, robinDiffusiveRho2_def,
    show (s ^ 2 - σ1r * s) * Real.sinh (s * (X1r - 1)) -
        Real.cosh (s * (X1r - 1)) * s * (s - σ1r) =
        -s * (s - σ1r) * Real.exp (-(s * (X1r - 1))) by rw [Real.sinh_eq, Real.cosh_eq]; ring,
    show (s ^ 2 + σ1r * s) * Real.sinh (s * X1r) + Real.cosh (s * X1r) * s * (s + σ1r) =
        s * (s + σ1r) * Real.exp (s * X1r) by rw [Real.sinh_eq, Real.cosh_eq]; ring,
    show (s ^ 2 - σ2l * s) * Real.sinh (s * X2l) + Real.cosh (s * X2l) * s * (s - σ2l) =
        s * (s - σ2l) * Real.exp (s * X2l) by rw [Real.sinh_eq, Real.cosh_eq]; ring,
    show (s ^ 2 + σ2l * s) * Real.sinh (s * (X2l - 1)) -
        Real.cosh (s * (X2l - 1)) * s * (s + σ2l) =
        -s * (s + σ2l) * Real.exp (-(s * (X2l - 1))) by rw [Real.sinh_eq, Real.cosh_eq]; ring]
  have he1 := Real.exp_ne_zero (s * X1r); have he2 := Real.exp_ne_zero (-(s * (X2l - 1)))
  have hexp : Real.exp (-(s * (X1r - 1))) * Real.exp (s * X2l) /
      (Real.exp (s * X1r) * Real.exp (-(s * (X2l - 1)))) = Real.exp (-2 * (X1r - X2l) * s) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [← hexp]; field_simp [hs, h1, h2, he1, he2]

/-- Exact bounded-domain diffusive DtN symbol at `X1r` for the right subdomain `(X1r, 1)`. -/
noncomputable def robinDiffusiveDtNRight (s p_r X1r : ℝ) : ℝ :=
  s * (Real.tanh (s * (X1r - 1)) * s - p_r) / (Real.tanh (s * (X1r - 1)) * p_r - s)

/-- Explicit defining formula for `ODE.robinDiffusiveDtNRight`. -/
theorem robinDiffusiveDtNRight_def (s p_r X1r : ℝ) :
    robinDiffusiveDtNRight s p_r X1r =
      s * (Real.tanh (s * (X1r - 1)) * s - p_r) / (Real.tanh (s * (X1r - 1)) * p_r - s) := rfl

@[simp, grind =]
theorem robinDiffusiveDtNRight_one {s p_r : ℝ} (hs : s ≠ 0) :
    robinDiffusiveDtNRight s p_r 1 = p_r := by
  rw [robinDiffusiveDtNRight_def]; simp only [sub_self, mul_zero, Real.tanh_zero, zero_mul,
    zero_sub]; field_simp [hs]

/-- Exact bounded-domain diffusive DtN symbol at `X2l` for the left subdomain `(0, X2l)`. -/
noncomputable def robinDiffusiveDtNLeft (s p_l X2l : ℝ) : ℝ :=
  s * (Real.tanh (s * X2l) * s + p_l) / (Real.tanh (s * X2l) * p_l + s)

/-- Explicit defining formula for `ODE.robinDiffusiveDtNLeft`. -/
theorem robinDiffusiveDtNLeft_def (s p_l X2l : ℝ) :
    robinDiffusiveDtNLeft s p_l X2l =
      s * (Real.tanh (s * X2l) * s + p_l) / (Real.tanh (s * X2l) * p_l + s) := rfl

@[simp, grind =]
theorem robinDiffusiveDtNLeft_zero {s p_l : ℝ} (hs : s ≠ 0) :
    robinDiffusiveDtNLeft s p_l 0 = p_l := by
  rw [robinDiffusiveDtNLeft_def]; simp only [mul_zero, Real.tanh_zero, zero_mul, zero_add]
  field_simp [hs]

/-- Exact vanishing of `ODE.robinDiffusiveRho1` at the bounded-domain right DtN symbol, guarded by
nonvanishing DtN and transmission denominators. -/
theorem robinDiffusiveRho1_eq_zero_of_dtN {s p_l p_r X1r : ℝ}
    (hdtn : Real.tanh (s * (X1r - 1)) * p_r - s ≠ 0)
    (hden : (s ^ 2 + robinDiffusiveDtNRight s p_r X1r * p_l) * Real.sinh (s * X1r) +
      Real.cosh (s * X1r) * s * (p_l + robinDiffusiveDtNRight s p_r X1r) ≠ 0) :
    robinDiffusiveRho1 s p_l p_r (robinDiffusiveDtNRight s p_r X1r) X1r = 0 := by
  rw [robinDiffusiveRho1_def, div_eq_iff hden, zero_mul, robinDiffusiveDtNRight_def]
  have hsh : Real.sinh (s * (X1r - 1)) =
      Real.tanh (s * (X1r - 1)) * Real.cosh (s * (X1r - 1)) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos _))]
  rw [hsh]; field_simp [hdtn]; ring

/-- Exact vanishing of `ODE.robinDiffusiveRho2` at the bounded-domain left DtN symbol, guarded by
nonvanishing DtN and transmission denominators. -/
theorem robinDiffusiveRho2_eq_zero_of_dtN {s p_l p_r X2l : ℝ}
    (hdtn : Real.tanh (s * X2l) * p_l + s ≠ 0)
    (hden : (s ^ 2 + robinDiffusiveDtNLeft s p_l X2l * p_r) * Real.sinh (s * (X2l - 1)) -
      Real.cosh (s * (X2l - 1)) * s * (p_r + robinDiffusiveDtNLeft s p_l X2l) ≠ 0) :
    robinDiffusiveRho2 s p_l p_r (robinDiffusiveDtNLeft s p_l X2l) X2l = 0 := by
  rw [robinDiffusiveRho2_def, div_eq_iff hden, zero_mul, robinDiffusiveDtNLeft_def]
  have hsh : Real.sinh (s * X2l) = Real.tanh (s * X2l) * Real.cosh (s * X2l) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos _))]
  rw [hsh]; field_simp [hdtn]; ring

/-- The bounded-domain symbol `ODE.robinDiffusiveDtNRight` equals `-u_2'(X1r) / u_2(X1r)`. -/
theorem robinDiffusiveDtNRight_eq_neg_deriv_div {s p_r X1r : ℝ}
    (hu : robinDiffusiveRight s p_r X1r ≠ 0) :
    robinDiffusiveDtNRight s p_r X1r =
      -deriv (robinDiffusiveRight s p_r) X1r / robinDiffusiveRight s p_r X1r := by
  rw [robinDiffusiveRight_def] at hu
  rw [robinDiffusiveDtNRight_def, (hasDerivAt_robinDiffusiveRight s p_r X1r).deriv,
    robinDiffusiveRight_def]
  rw [show s * (1 - X1r) = -(s * (X1r - 1)) by ring, Real.cosh_neg, Real.sinh_neg,
    show Real.sinh (s * (X1r - 1)) = Real.tanh (s * (X1r - 1)) * Real.cosh (s * (X1r - 1)) by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos _))]] at hu ⊢
  have hden : Real.tanh (s * (X1r - 1)) * p_r - s ≠ 0 := fun h0 ↦ hu <| by
    linear_combination -Real.cosh (s * (X1r - 1)) * h0
  rw [div_eq_div_iff hden hu]; ring

/-- The bounded-domain symbol `ODE.robinDiffusiveDtNLeft` equals `u_1'(X2l) / u_1(X2l)`. -/
theorem robinDiffusiveDtNLeft_eq_deriv_div {s p_l X2l : ℝ}
    (hu : robinDiffusiveLeft s p_l X2l ≠ 0) :
    robinDiffusiveDtNLeft s p_l X2l =
      deriv (robinDiffusiveLeft s p_l) X2l / robinDiffusiveLeft s p_l X2l := by
  rw [robinDiffusiveLeft_def] at hu
  rw [robinDiffusiveDtNLeft_def, (hasDerivAt_robinDiffusiveLeft s p_l X2l).deriv,
    robinDiffusiveLeft_def]
  rw [show Real.sinh (s * X2l) = Real.tanh (s * X2l) * Real.cosh (s * X2l) by
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (ne_of_gt (Real.cosh_pos _))]] at hu ⊢
  have hden : Real.tanh (s * X2l) * p_l + s ≠ 0 := fun h0 ↦ hu <| by
    linear_combination Real.cosh (s * X2l) * h0
  rw [div_eq_div_iff hden hu]; ring

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hform : ∀ x : ℝ, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    intro x; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [show (Real.exp x - Real.exp (-x)) / 2 * (1 + Real.exp (-2 * x)) =
          (Real.exp x - Real.exp (-x) * Real.exp (-2 * x)) / 2 by
        linear_combination (1 / 2 : ℝ) * hmul,
      show (1 - Real.exp (-2 * x)) * ((Real.exp x + Real.exp (-x)) / 2) =
          (Real.exp x - Real.exp (-x) * Real.exp (-2 * x)) / 2 by
        linear_combination -(1 / 2 : ℝ) * hmul]
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hlim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub hexp0).div (tendsto_const_nhds.add hexp0) (by norm_num)
    simpa only [sub_zero, add_zero, div_one] using h
  exact hlim.congr fun x ↦ (hform x).symm

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) :=
  ((tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg).congr fun x ↦ by simp [Real.tanh_neg]

/-- High-frequency asymptotic limit `robinDiffusiveDtNRight s p_r X1r / s → 1` (`X1r < 1`). -/
theorem tendsto_robinDiffusiveDtNRight_div {p_r X1r : ℝ} (hX : X1r < 1) :
    Tendsto (fun s ↦ robinDiffusiveDtNRight s p_r X1r / s) atTop (𝓝 1) := by
  have ht := tendsto_tanh_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hX))
  have hinv : Tendsto (fun s : ℝ ↦ p_r / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun s : ℝ ↦
      (Real.tanh (s * (X1r - 1)) - p_r / s) / (Real.tanh (s * (X1r - 1)) * (p_r / s) - 1))
      atTop (𝓝 1) := by
    have h : Tendsto (fun s : ℝ ↦
        (Real.tanh (s * (X1r - 1)) - p_r / s) / (Real.tanh (s * (X1r - 1)) * (p_r / s) - 1))
        atTop (𝓝 ((-1 - 0) / (-1 * 0 - 1))) :=
      (ht.sub hinv).div ((ht.mul hinv).sub tendsto_const_nhds) (by norm_num)
    simpa only [show (-1 - 0 : ℝ) / (-1 * 0 - 1) = 1 by norm_num] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [robinDiffusiveDtNRight_def,
    show Real.tanh (s * (X1r - 1)) * p_r - s =
      s * (Real.tanh (s * (X1r - 1)) * (p_r / s) - 1) by field_simp [hs0],
    show Real.tanh (s * (X1r - 1)) * s - p_r =
      s * (Real.tanh (s * (X1r - 1)) - p_r / s) by field_simp [hs0]]
  by_cases h0 : Real.tanh (s * (X1r - 1)) * (p_r / s) - 1 = 0
  · simp [h0]
  · field_simp [hs0, h0]

/-- High-frequency asymptotic limit `robinDiffusiveDtNLeft s p_l X2l / s → 1` (`0 < X2l`). -/
theorem tendsto_robinDiffusiveDtNLeft_div {p_l X2l : ℝ} (hX : 0 < X2l) :
    Tendsto (fun s ↦ robinDiffusiveDtNLeft s p_l X2l / s) atTop (𝓝 1) := by
  have ht := tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hX)
  have hinv : Tendsto (fun s : ℝ ↦ p_l / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun s : ℝ ↦
      (Real.tanh (s * X2l) + p_l / s) / (Real.tanh (s * X2l) * (p_l / s) + 1))
      atTop (𝓝 1) := by
    have h : Tendsto (fun s : ℝ ↦
        (Real.tanh (s * X2l) + p_l / s) / (Real.tanh (s * X2l) * (p_l / s) + 1))
        atTop (𝓝 ((1 + 0) / (1 * 0 + 1))) :=
      (ht.add hinv).div ((ht.mul hinv).add tendsto_const_nhds) (by norm_num)
    simpa only [show (1 + 0 : ℝ) / (1 * 0 + 1) = 1 by norm_num] using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : s ≠ 0 := ne_of_gt hs
  rw [robinDiffusiveDtNLeft_def,
    show Real.tanh (s * X2l) * p_l + s =
      s * (Real.tanh (s * X2l) * (p_l / s) + 1) by field_simp [hs0],
    show Real.tanh (s * X2l) * s + p_l =
      s * (Real.tanh (s * X2l) + p_l / s) by field_simp [hs0]]
  by_cases h0 : Real.tanh (s * X2l) * (p_l / s) + 1 = 0
  · simp [h0]
  · field_simp [hs0, h0]

/-- Classical Dirichlet limit of the symmetric unbounded diffusive Robin convergence factor. -/
theorem tendsto_robinDiffusive_dirichlet_limit (s L : ℝ) :
    Tendsto (fun p : ℝ ↦ ((s - p) / (s + p)) * ((s - p) / (s + p)) * Real.exp (-2 * L * s))
      atTop (𝓝 (Real.exp (-2 * L * s))) := by
  have hinv : Tendsto (fun p : ℝ ↦ s / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hfrac : Tendsto (fun p : ℝ ↦ (s - p) / (s + p)) atTop (𝓝 (-1)) := by
    have hlim : Tendsto (fun p : ℝ ↦ (s / p - 1) / (s / p + 1)) atTop (𝓝 (-1)) := by
      have h : Tendsto (fun p : ℝ ↦ (s / p - 1) / (s / p + 1)) atTop (𝓝 ((0 - 1) / (0 + 1))) :=
        (hinv.sub tendsto_const_nhds).div (hinv.add tendsto_const_nhds) (by norm_num)
      simpa only [show (0 - 1 : ℝ) / (0 + 1) = -1 by norm_num] using h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-s))] with p hp
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hp)
    have hsp : s + p ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) hp]
    field_simp [hp0, hsp]
  simpa using (hfrac.mul hfrac).mul_const (Real.exp (-2 * L * s))

/-- First derivative of the half-line transparent mode `x ↦ g * exp (s * x)`. -/
theorem hasDerivAt_halfLineTransparent (g s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ g * Real.exp (s * y)) (s * (g * Real.exp (s * x))) x := by
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
    ((Real.hasDerivAt_exp (s * x)).comp x (hasDerivAt_real_mul s x)).const_mul g

/-- The half-line transparent mode `e(x) = g * exp (s * x)` solves `-e'' + s^2 e = 0` with
`e(0) = g`. -/
theorem halfLineTransparent_ode (g s x : ℝ) :
    HasDerivAt (deriv (fun y : ℝ ↦ g * Real.exp (s * y)))
      (s ^ 2 * (g * Real.exp (s * x))) x ∧ (g * Real.exp (s * 0) = g) := by
  refine ⟨?_, by simp⟩
  rw [show deriv (fun y : ℝ ↦ g * Real.exp (s * y)) = fun y ↦ s * (g * Real.exp (s * y)) from
    funext fun y ↦ (hasDerivAt_halfLineTransparent g s y).deriv]
  convert (hasDerivAt_halfLineTransparent g s x).const_mul s using 1; ring

/-- Decay at `-∞` of the half-line transparent mode `x ↦ g * exp (s * x)` for `0 < s`. -/
theorem tendsto_halfLineTransparent_atBot (g : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ g * Real.exp (s * x)) atBot (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hs)).const_mul g

/-- Exact transparent Robin identity `-e'(x) + s * e(x) = 0` everywhere on `ℝ`. -/
theorem halfLineTransparent_bc (g s x : ℝ) :
    -deriv (fun y : ℝ ↦ g * Real.exp (s * y)) x + s * (g * Real.exp (s * x)) = 0 := by
  rw [(hasDerivAt_halfLineTransparent g s x).deriv]; ring

/-! ### 2. Complex Oscillatory Robin BVP Modes and Transmission Factors -/

/-- Left-subdomain oscillatory Robin mode solving `u'' + μ^2 u = 0` with `-u'(0) + p_l u(0) = 0`. -/
noncomputable def robinOscillatoryLeft (μ p_l : ℂ) (x : ℝ) : ℂ :=
  μ * Complex.cos (μ * (x : ℂ)) + p_l * Complex.sin (μ * (x : ℂ))

/-- Explicit defining formula for `ODE.robinOscillatoryLeft`. -/
theorem robinOscillatoryLeft_def (μ p_l : ℂ) (x : ℝ) :
    robinOscillatoryLeft μ p_l x =
      μ * Complex.cos (μ * (x : ℂ)) + p_l * Complex.sin (μ * (x : ℂ)) := rfl

@[simp, grind =]
theorem robinOscillatoryLeft_zero (μ p_l : ℂ) : robinOscillatoryLeft μ p_l 0 = μ := by
  simp [robinOscillatoryLeft]

/-- Right-subdomain oscillatory Robin mode solving `u'' + μ^2 u = 0` with `u'(1) + p_r u(1) = 0`. -/
noncomputable def robinOscillatoryRight (μ p_r : ℂ) (x : ℝ) : ℂ :=
  μ * Complex.cos (μ * ((1 - x : ℝ) : ℂ)) + p_r * Complex.sin (μ * ((1 - x : ℝ) : ℂ))

/-- Explicit defining formula for `ODE.robinOscillatoryRight`. -/
theorem robinOscillatoryRight_def (μ p_r : ℂ) (x : ℝ) :
    robinOscillatoryRight μ p_r x =
      μ * Complex.cos (μ * ((1 - x : ℝ) : ℂ)) + p_r * Complex.sin (μ * ((1 - x : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem robinOscillatoryRight_one (μ p_r : ℂ) : robinOscillatoryRight μ p_r 1 = μ := by
  simp [robinOscillatoryRight]

private lemma hasDerivAt_complex_lin_cos_sin {a b c d : ℂ} {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ a * Complex.cos (g y) + b * Complex.sin (g y))
      (a * (-Complex.sin (g x) * g') + b * (Complex.cos (g x) * g')) x ∧
    HasDerivAt (fun y ↦ c * Complex.sin (g y) + d * Complex.cos (g y))
      (c * (Complex.cos (g x) * g') + d * (-Complex.sin (g x) * g')) x :=
  ⟨(((Complex.hasDerivAt_cos (g x)).comp x hg).const_mul a).fun_add
      (((Complex.hasDerivAt_sin (g x)).comp x hg).const_mul b),
   (((Complex.hasDerivAt_sin (g x)).comp x hg).const_mul c).fun_add
      (((Complex.hasDerivAt_cos (g x)).comp x hg).const_mul d)⟩

private lemma hasDerivAt_complex_ofReal_mul (μ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ μ * (y : ℂ)) μ x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul μ

private lemma hasDerivAt_complex_ofReal_one_sub_mul (μ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ μ * ((1 - y : ℝ) : ℂ)) (-μ) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ)) (-1) x := by
    rw [show (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ)) = fun y : ℝ ↦ (1 : ℂ) - (y : ℂ) by ext y; simp]
    simpa using (hasDerivAt_const x (1 : ℂ)).fun_sub (Complex.ofRealCLM.hasDerivAt (x := x))
  simpa [mul_neg_one] using hsub.const_mul μ

/-- First derivative of `ODE.robinOscillatoryLeft` at `x : ℝ`. -/
theorem hasDerivAt_robinOscillatoryLeft (μ p_l : ℂ) (x : ℝ) :
    HasDerivAt (robinOscillatoryLeft μ p_l)
      (-μ ^ 2 * Complex.sin (μ * (x : ℂ)) + p_l * μ * Complex.cos (μ * (x : ℂ))) x := by
  have h := (hasDerivAt_complex_lin_cos_sin (a := μ) (b := p_l) (c := 0) (d := 0)
    (hasDerivAt_complex_ofReal_mul μ x)).1
  change HasDerivAt (robinOscillatoryLeft μ p_l) _ x at h; convert h using 1; ring

/-- Second derivative of `ODE.robinOscillatoryLeft`, verifying `u'' + μ^2 u = 0` on `ℝ`. -/
theorem hasDerivAt_robinOscillatoryLeft_deriv (μ p_l : ℂ) (x : ℝ) :
    HasDerivAt (deriv (robinOscillatoryLeft μ p_l))
      (-(μ ^ 2) * robinOscillatoryLeft μ p_l x) x := by
  rw [show deriv (robinOscillatoryLeft μ p_l) =
      fun y : ℝ ↦ -μ ^ 2 * Complex.sin (μ * (y : ℂ)) + p_l * μ * Complex.cos (μ * (y : ℂ)) from
    funext fun y ↦ (hasDerivAt_robinOscillatoryLeft μ p_l y).deriv]
  convert (hasDerivAt_complex_lin_cos_sin (a := 0) (b := 0) (c := -μ ^ 2) (d := p_l * μ)
    (hasDerivAt_complex_ofReal_mul μ x)).2 using 1
  rw [robinOscillatoryLeft_def]; ring

/-- First derivative of `ODE.robinOscillatoryRight` at `x : ℝ`. -/
theorem hasDerivAt_robinOscillatoryRight (μ p_r : ℂ) (x : ℝ) :
    HasDerivAt (robinOscillatoryRight μ p_r)
      (μ ^ 2 * Complex.sin (μ * ((1 - x : ℝ) : ℂ)) -
        p_r * μ * Complex.cos (μ * ((1 - x : ℝ) : ℂ))) x := by
  have h := (hasDerivAt_complex_lin_cos_sin (a := μ) (b := p_r) (c := 0) (d := 0)
    (hasDerivAt_complex_ofReal_one_sub_mul μ x)).1
  change HasDerivAt (robinOscillatoryRight μ p_r) _ x at h; convert h using 1; ring

/-- Second derivative of `ODE.robinOscillatoryRight`, verifying `u'' + μ^2 u = 0` on `ℝ`. -/
theorem hasDerivAt_robinOscillatoryRight_deriv (μ p_r : ℂ) (x : ℝ) :
    HasDerivAt (deriv (robinOscillatoryRight μ p_r))
      (-(μ ^ 2) * robinOscillatoryRight μ p_r x) x := by
  rw [show deriv (robinOscillatoryRight μ p_r) =
      fun y : ℝ ↦ μ ^ 2 * Complex.sin (μ * ((1 - y : ℝ) : ℂ)) +
        (-p_r * μ) * Complex.cos (μ * ((1 - y : ℝ) : ℂ)) by
    ext y; rw [(hasDerivAt_robinOscillatoryRight μ p_r y).deriv]; ring]
  convert (hasDerivAt_complex_lin_cos_sin (a := 0) (b := 0) (c := μ ^ 2) (d := -p_r * μ)
    (hasDerivAt_complex_ofReal_one_sub_mul μ x)).2 using 1
  rw [robinOscillatoryRight_def]; ring

/-- Outer left Robin boundary condition `-u_1'(0) + p_l u_1(0) = 0` for the oscillatory mode. -/
theorem robinOscillatoryLeft_outer_bc (μ p_l : ℂ) :
    -deriv (robinOscillatoryLeft μ p_l) 0 + p_l * robinOscillatoryLeft μ p_l 0 = 0 := by
  rw [(hasDerivAt_robinOscillatoryLeft μ p_l 0).deriv, robinOscillatoryLeft_zero]; simp

/-- Outer right Robin boundary condition `u_2'(1) + p_r u_2(1) = 0` for the oscillatory mode. -/
theorem robinOscillatoryRight_outer_bc (μ p_r : ℂ) :
    deriv (robinOscillatoryRight μ p_r) 1 + p_r * robinOscillatoryRight μ p_r 1 = 0 := by
  rw [(hasDerivAt_robinOscillatoryRight μ p_r 1).deriv, robinOscillatoryRight_one]; simp

/-- Left-to-right oscillatory subdomain transmission factor `ρ_1`. -/
noncomputable def robinOscillatoryRho1 (μ p_l p_r σ1r : ℂ) (X1r : ℝ) : ℂ :=
  ((-μ ^ 2 - σ1r * p_r) * Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) -
      Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) * μ * (p_r - σ1r)) /
    ((-μ ^ 2 + σ1r * p_l) * Complex.sin (μ * (X1r : ℂ)) +
      Complex.cos (μ * (X1r : ℂ)) * μ * (p_l + σ1r))

/-- Explicit defining formula for `ODE.robinOscillatoryRho1`. -/
theorem robinOscillatoryRho1_def (μ p_l p_r σ1r : ℂ) (X1r : ℝ) :
    robinOscillatoryRho1 μ p_l p_r σ1r X1r =
      ((-μ ^ 2 - σ1r * p_r) * Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) -
          Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) * μ * (p_r - σ1r)) /
        ((-μ ^ 2 + σ1r * p_l) * Complex.sin (μ * (X1r : ℂ)) +
          Complex.cos (μ * (X1r : ℂ)) * μ * (p_l + σ1r)) := rfl

/-- Right-to-left oscillatory subdomain transmission factor `ρ_2`. -/
noncomputable def robinOscillatoryRho2 (μ p_l p_r σ2l : ℂ) (X2l : ℝ) : ℂ :=
  ((-μ ^ 2 - σ2l * p_l) * Complex.sin (μ * (X2l : ℂ)) +
      Complex.cos (μ * (X2l : ℂ)) * μ * (p_l - σ2l)) /
    ((-μ ^ 2 + σ2l * p_r) * Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) -
      Complex.cos (μ * ((X2l - 1 : ℝ) : ℂ)) * μ * (p_r + σ2l))

/-- Explicit defining formula for `ODE.robinOscillatoryRho2`. -/
theorem robinOscillatoryRho2_def (μ p_l p_r σ2l : ℂ) (X2l : ℝ) :
    robinOscillatoryRho2 μ p_l p_r σ2l X2l =
      ((-μ ^ 2 - σ2l * p_l) * Complex.sin (μ * (X2l : ℂ)) +
          Complex.cos (μ * (X2l : ℂ)) * μ * (p_l - σ2l)) /
        ((-μ ^ 2 + σ2l * p_r) * Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) -
          Complex.cos (μ * ((X2l - 1 : ℝ) : ℂ)) * μ * (p_r + σ2l)) := rfl

/-- Right-interface oscillatory Robin transmission determines `A1 = robinOscillatoryRho1 * A2`. -/
theorem robinOscillatory_transmission_left_eq {μ p_l p_r σ1r A1 A2 : ℂ} {X1r : ℝ}
    (htr : deriv (fun x ↦ A1 * robinOscillatoryLeft μ p_l x) X1r +
        σ1r * (A1 * robinOscillatoryLeft μ p_l X1r) =
      deriv (fun x ↦ A2 * robinOscillatoryRight μ p_r x) X1r +
        σ1r * (A2 * robinOscillatoryRight μ p_r X1r))
    (hden : (-μ ^ 2 + σ1r * p_l) * Complex.sin (μ * (X1r : ℂ)) +
        Complex.cos (μ * (X1r : ℂ)) * μ * (p_l + σ1r) ≠ 0) :
    A1 = robinOscillatoryRho1 μ p_l p_r σ1r X1r * A2 := by
  rw [((hasDerivAt_robinOscillatoryLeft μ p_l X1r).const_mul A1).deriv,
    ((hasDerivAt_robinOscillatoryRight μ p_r X1r).const_mul A2).deriv,
    robinOscillatoryLeft_def, robinOscillatoryRight_def,
    show μ * ((1 - X1r : ℝ) : ℂ) = -(μ * ((X1r - 1 : ℝ) : ℂ)) by push_cast; ring,
    Complex.sin_neg, Complex.cos_neg] at htr
  rw [robinOscillatoryRho1_def, div_mul_eq_mul_div, eq_div_iff hden]; linear_combination htr

/-- Left-interface oscillatory Robin transmission determines `A2 = robinOscillatoryRho2 * A1`. -/
theorem robinOscillatory_transmission_right_eq {μ p_l p_r σ2l A1 A2 : ℂ} {X2l : ℝ}
    (htr : -deriv (fun x ↦ A2 * robinOscillatoryRight μ p_r x) X2l +
        σ2l * (A2 * robinOscillatoryRight μ p_r X2l) =
      -deriv (fun x ↦ A1 * robinOscillatoryLeft μ p_l x) X2l +
        σ2l * (A1 * robinOscillatoryLeft μ p_l X2l))
    (hden : (-μ ^ 2 + σ2l * p_r) * Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) -
        Complex.cos (μ * ((X2l - 1 : ℝ) : ℂ)) * μ * (p_r + σ2l) ≠ 0) :
    A2 = robinOscillatoryRho2 μ p_l p_r σ2l X2l * A1 := by
  rw [((hasDerivAt_robinOscillatoryLeft μ p_l X2l).const_mul A1).deriv,
    ((hasDerivAt_robinOscillatoryRight μ p_r X2l).const_mul A2).deriv,
    robinOscillatoryLeft_def, robinOscillatoryRight_def,
    show μ * ((1 - X2l : ℝ) : ℂ) = -(μ * ((X2l - 1 : ℝ) : ℂ)) by push_cast; ring,
    Complex.sin_neg, Complex.cos_neg] at htr
  rw [robinOscillatoryRho2_def, div_mul_eq_mul_div, eq_div_iff hden]; linear_combination -htr

/-- Analytic continuation bridge for the left mode at `μ = I * s`. -/
theorem robinOscillatoryLeft_I_mul (s p_l x : ℝ) :
    robinOscillatoryLeft (Complex.I * (s : ℂ)) (p_l : ℂ) x =
      Complex.I * (robinDiffusiveLeft s p_l x : ℂ) := by
  rw [robinOscillatoryLeft_def, robinDiffusiveLeft_def,
    show Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

/-- Analytic continuation bridge for the right mode at `μ = I * s`. -/
theorem robinOscillatoryRight_I_mul (s p_r x : ℝ) :
    robinOscillatoryRight (Complex.I * (s : ℂ)) (p_r : ℂ) x =
      Complex.I * (robinDiffusiveRight s p_r x : ℂ) := by
  rw [robinOscillatoryRight_def, robinDiffusiveRight_def,
    show Complex.I * (s : ℂ) * ((1 - x : ℝ) : ℂ) =
      ((s * (1 - x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

/-- Analytic continuation bridge for `ρ_1` at `μ = I * s` with real parameters. -/
theorem robinOscillatoryRho1_I_mul (s p_l p_r σ1r X1r : ℝ) :
    robinOscillatoryRho1 (Complex.I * (s : ℂ)) (p_l : ℂ) (p_r : ℂ) (σ1r : ℂ) X1r =
      (robinDiffusiveRho1 s p_l p_r σ1r X1r : ℂ) := by
  rw [robinOscillatoryRho1_def, robinDiffusiveRho1_def,
    show Complex.I * (s : ℂ) * ((X1r - 1 : ℝ) : ℂ) =
      ((s * (X1r - 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (s : ℂ) * (X1r : ℂ) = ((s * X1r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, Complex.cos_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    show -(Complex.I * (s : ℂ)) ^ 2 = (s : ℂ) ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
  rw [show (((s : ℂ) ^ 2 - (σ1r : ℂ) * (p_r : ℂ)) *
        ((Real.sinh (s * (X1r - 1)) : ℂ) * Complex.I) -
      (Real.cosh (s * (X1r - 1)) : ℂ) * (Complex.I * (s : ℂ)) * ((p_r : ℂ) - (σ1r : ℂ))) =
      Complex.I * ((((s ^ 2 - σ1r * p_r) * Real.sinh (s * (X1r - 1)) -
        Real.cosh (s * (X1r - 1)) * s * (p_r - σ1r)) : ℝ) : ℂ) by push_cast; ring,
    show (((s : ℂ) ^ 2 + (σ1r : ℂ) * (p_l : ℂ)) * ((Real.sinh (s * X1r) : ℂ) * Complex.I) +
      (Real.cosh (s * X1r) : ℂ) * (Complex.I * (s : ℂ)) * ((p_l : ℂ) + (σ1r : ℂ))) =
      Complex.I * ((((s ^ 2 + σ1r * p_l) * Real.sinh (s * X1r) +
        Real.cosh (s * X1r) * s * (p_l + σ1r)) : ℝ) : ℂ) by push_cast; ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]
  push_cast; rfl

/-- Analytic continuation bridge for `ρ_2` at `μ = I * s` with real parameters. -/
theorem robinOscillatoryRho2_I_mul (s p_l p_r σ2l X2l : ℝ) :
    robinOscillatoryRho2 (Complex.I * (s : ℂ)) (p_l : ℂ) (p_r : ℂ) (σ2l : ℂ) X2l =
      (robinDiffusiveRho2 s p_l p_r σ2l X2l : ℂ) := by
  rw [robinOscillatoryRho2_def, robinDiffusiveRho2_def,
    show Complex.I * (s : ℂ) * (X2l : ℂ) = ((s * X2l : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show Complex.I * (s : ℂ) * ((X2l - 1 : ℝ) : ℂ) =
      ((s * (X2l - 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_mul_I, Complex.cos_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    show -(Complex.I * (s : ℂ)) ^ 2 = (s : ℂ) ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
  rw [show (((s : ℂ) ^ 2 - (σ2l : ℂ) * (p_l : ℂ)) * ((Real.sinh (s * X2l) : ℂ) * Complex.I) +
      (Real.cosh (s * X2l) : ℂ) * (Complex.I * (s : ℂ)) * ((p_l : ℂ) - (σ2l : ℂ))) =
      Complex.I * ((((s ^ 2 - σ2l * p_l) * Real.sinh (s * X2l) +
        Real.cosh (s * X2l) * s * (p_l - σ2l)) : ℝ) : ℂ) by push_cast; ring,
    show (((s : ℂ) ^ 2 + (σ2l : ℂ) * (p_r : ℂ)) *
        ((Real.sinh (s * (X2l - 1)) : ℂ) * Complex.I) -
      (Real.cosh (s * (X2l - 1)) : ℂ) * (Complex.I * (s : ℂ)) * ((p_r : ℂ) + (σ2l : ℂ))) =
      Complex.I * ((((s ^ 2 + σ2l * p_r) * Real.sinh (s * (X2l - 1)) -
        Real.cosh (s * (X2l - 1)) * s * (p_r + σ2l)) : ℝ) : ℂ) by push_cast; ring,
    mul_div_mul_left _ _ Complex.I_ne_zero]
  push_cast; rfl

private lemma complex_cos_plus_theta_I_sin {ϑ : ℂ} (hϑ : ϑ ^ 2 = 1) (z : ℂ) :
    Complex.cos z + ϑ * Complex.I * Complex.sin z = Complex.exp (ϑ * Complex.I * z) := by
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  rcases sq_eq_one_iff.mp hϑ with rfl | rfl
  · rw [one_mul, Complex.cos, Complex.sin, mul_comm z Complex.I]
    field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
  · rw [neg_mul, one_mul, Complex.cos, Complex.sin, mul_comm z Complex.I]
    field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring

private lemma complex_cos_minus_theta_I_sin {ϑ : ℂ} (hϑ : ϑ ^ 2 = 1) (z : ℂ) :
    Complex.cos z - ϑ * Complex.I * Complex.sin z = Complex.exp (-(ϑ * Complex.I * z)) := by
  simpa [sub_eq_add_neg, neg_mul] using
    complex_cos_plus_theta_I_sin (ϑ := -ϑ) (by simpa using hϑ) z

/-- Transparent outer boundary specialization (`p_l = p_r = ϑ I μ` with `ϑ^2 = 1`): the
oscillatory two-subdomain convergence factor collapses to the unbounded reflection product
times `exp (-2 ϑ I μ (X1r - X2l))`. -/
theorem robinOscillatoryRho1_mul_rho2_transparent {μ ϑ σ1r σ2l : ℂ} {X1r X2l : ℝ}
    (hϑ : ϑ ^ 2 = 1) (hμ : μ ≠ 0)
    (h1 : ϑ * Complex.I * μ + σ1r ≠ 0) (h2 : ϑ * Complex.I * μ + σ2l ≠ 0) :
    robinOscillatoryRho1 μ (ϑ * Complex.I * μ) (ϑ * Complex.I * μ) σ1r X1r *
        robinOscillatoryRho2 μ (ϑ * Complex.I * μ) (ϑ * Complex.I * μ) σ2l X2l =
      ((ϑ * Complex.I * μ - σ1r) / (ϑ * Complex.I * μ + σ1r)) *
        ((ϑ * Complex.I * μ - σ2l) / (ϑ * Complex.I * μ + σ2l)) *
          Complex.exp (-2 * ϑ * Complex.I * μ * ((X1r - X2l : ℝ) : ℂ)) := by
  rw [robinOscillatoryRho1_def, robinOscillatoryRho2_def]
  have hθI : (ϑ * Complex.I) ^ 2 = -1 := by rw [mul_pow, hϑ, Complex.I_sq]; ring
  rw [show (-μ ^ 2 - σ1r * (ϑ * Complex.I * μ)) * Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) -
        Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) * μ * (ϑ * Complex.I * μ - σ1r) =
        -μ * (ϑ * Complex.I * μ - σ1r) *
          Complex.exp (-(ϑ * Complex.I * (μ * ((X1r - 1 : ℝ) : ℂ)))) by
      rw [← complex_cos_minus_theta_I_sin hϑ]
      linear_combination -μ ^ 2 * Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) * hθI,
    show (-μ ^ 2 + σ1r * (ϑ * Complex.I * μ)) * Complex.sin (μ * (X1r : ℂ)) +
        Complex.cos (μ * (X1r : ℂ)) * μ * (ϑ * Complex.I * μ + σ1r) =
        μ * (ϑ * Complex.I * μ + σ1r) * Complex.exp (ϑ * Complex.I * (μ * (X1r : ℂ))) by
      rw [← complex_cos_plus_theta_I_sin hϑ]
      linear_combination -μ ^ 2 * Complex.sin (μ * (X1r : ℂ)) * hθI,
    show (-μ ^ 2 - σ2l * (ϑ * Complex.I * μ)) * Complex.sin (μ * (X2l : ℂ)) +
        Complex.cos (μ * (X2l : ℂ)) * μ * (ϑ * Complex.I * μ - σ2l) =
        μ * (ϑ * Complex.I * μ - σ2l) * Complex.exp (ϑ * Complex.I * (μ * (X2l : ℂ))) by
      rw [← complex_cos_plus_theta_I_sin hϑ]
      linear_combination -μ ^ 2 * Complex.sin (μ * (X2l : ℂ)) * hθI,
    show (-μ ^ 2 + σ2l * (ϑ * Complex.I * μ)) * Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) -
        Complex.cos (μ * ((X2l - 1 : ℝ) : ℂ)) * μ * (ϑ * Complex.I * μ + σ2l) =
        -μ * (ϑ * Complex.I * μ + σ2l) *
          Complex.exp (-(ϑ * Complex.I * (μ * ((X2l - 1 : ℝ) : ℂ)))) by
      rw [← complex_cos_minus_theta_I_sin hϑ]
      linear_combination -μ ^ 2 * Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) * hθI]
  have he1 := Complex.exp_ne_zero (ϑ * Complex.I * (μ * (X1r : ℂ)))
  have he2 := Complex.exp_ne_zero (-(ϑ * Complex.I * (μ * ((X2l - 1 : ℝ) : ℂ))))
  have hexp : Complex.exp (-(ϑ * Complex.I * (μ * ((X1r - 1 : ℝ) : ℂ)))) *
        Complex.exp (ϑ * Complex.I * (μ * (X2l : ℂ))) /
      (Complex.exp (ϑ * Complex.I * (μ * (X1r : ℂ))) *
        Complex.exp (-(ϑ * Complex.I * (μ * ((X2l - 1 : ℝ) : ℂ))))) =
      Complex.exp (-2 * ϑ * Complex.I * μ * ((X1r - X2l : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; push_cast; ring
  rw [← hexp, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hμ h1) he1)
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hμ) h2) he2))
      (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero he1 he2))]; ring

/-- Exact bounded-domain oscillatory DtN symbol at `X1r` for the right subdomain `(X1r, 1)`. -/
noncomputable def robinOscillatoryDtNRight (μ p_r : ℂ) (X1r : ℝ) : ℂ :=
  μ * (-Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * μ - p_r) /
    (Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * p_r - μ)

/-- Explicit defining formula for `ODE.robinOscillatoryDtNRight`. -/
theorem robinOscillatoryDtNRight_def (μ p_r : ℂ) (X1r : ℝ) :
    robinOscillatoryDtNRight μ p_r X1r =
      μ * (-Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * μ - p_r) /
        (Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * p_r - μ) := rfl

@[simp, grind =]
theorem robinOscillatoryDtNRight_one {μ p_r : ℂ} (hμ : μ ≠ 0) :
    robinOscillatoryDtNRight μ p_r 1 = p_r := by
  rw [robinOscillatoryDtNRight_def]; simp only [sub_self, Complex.ofReal_zero, mul_zero,
    Complex.tan_zero, neg_zero, zero_mul, zero_sub]; field_simp [hμ]

/-- Exact bounded-domain oscillatory DtN symbol at `X2l` for the left subdomain `(0, X2l)`. -/
noncomputable def robinOscillatoryDtNLeft (μ p_l : ℂ) (X2l : ℝ) : ℂ :=
  μ * (-Complex.tan (μ * (X2l : ℂ)) * μ + p_l) / (Complex.tan (μ * (X2l : ℂ)) * p_l + μ)

/-- Explicit defining formula for `ODE.robinOscillatoryDtNLeft`. -/
theorem robinOscillatoryDtNLeft_def (μ p_l : ℂ) (X2l : ℝ) :
    robinOscillatoryDtNLeft μ p_l X2l =
      μ * (-Complex.tan (μ * (X2l : ℂ)) * μ + p_l) / (Complex.tan (μ * (X2l : ℂ)) * p_l + μ) := rfl

@[simp, grind =]
theorem robinOscillatoryDtNLeft_zero {μ p_l : ℂ} (hμ : μ ≠ 0) :
    robinOscillatoryDtNLeft μ p_l 0 = p_l := by
  rw [robinOscillatoryDtNLeft_def]; simp only [Complex.ofReal_zero, mul_zero, Complex.tan_zero,
    neg_zero, zero_mul, zero_add]; field_simp [hμ]

/-- Exact vanishing of `ODE.robinOscillatoryRho1` at the bounded-domain right DtN symbol, guarded
by nonvanishing cosine, DtN, and transmission denominators. -/
theorem robinOscillatoryRho1_eq_zero_of_dtN {μ p_l p_r : ℂ} {X1r : ℝ}
    (hcos : Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) ≠ 0)
    (hdtn : Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * p_r - μ ≠ 0)
    (hden : (-μ ^ 2 + robinOscillatoryDtNRight μ p_r X1r * p_l) * Complex.sin (μ * (X1r : ℂ)) +
      Complex.cos (μ * (X1r : ℂ)) * μ * (p_l + robinOscillatoryDtNRight μ p_r X1r) ≠ 0) :
    robinOscillatoryRho1 μ p_l p_r (robinOscillatoryDtNRight μ p_r X1r) X1r = 0 := by
  rw [robinOscillatoryRho1_def, div_eq_iff hden, zero_mul, robinOscillatoryDtNRight_def]
  have hsin : Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) =
      Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) := by
    rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]
  rw [hsin]; field_simp [hdtn]; ring

/-- Exact vanishing of `ODE.robinOscillatoryRho2` at the bounded-domain left DtN symbol, guarded by
nonvanishing cosine, DtN, and transmission denominators. -/
theorem robinOscillatoryRho2_eq_zero_of_dtN {μ p_l p_r : ℂ} {X2l : ℝ}
    (hcos : Complex.cos (μ * (X2l : ℂ)) ≠ 0)
    (hdtn : Complex.tan (μ * (X2l : ℂ)) * p_l + μ ≠ 0)
    (hden : (-μ ^ 2 + robinOscillatoryDtNLeft μ p_l X2l * p_r) *
        Complex.sin (μ * ((X2l - 1 : ℝ) : ℂ)) -
      Complex.cos (μ * ((X2l - 1 : ℝ) : ℂ)) * μ *
        (p_r + robinOscillatoryDtNLeft μ p_l X2l) ≠ 0) :
    robinOscillatoryRho2 μ p_l p_r (robinOscillatoryDtNLeft μ p_l X2l) X2l = 0 := by
  rw [robinOscillatoryRho2_def, div_eq_iff hden, zero_mul, robinOscillatoryDtNLeft_def]
  have hsin : Complex.sin (μ * (X2l : ℂ)) =
      Complex.tan (μ * (X2l : ℂ)) * Complex.cos (μ * (X2l : ℂ)) := by
    rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]
  rw [hsin]; field_simp [hdtn]; ring

/-- The bounded-domain symbol `ODE.robinOscillatoryDtNRight` equals `-u_2'(X1r) / u_2(X1r)`. -/
theorem robinOscillatoryDtNRight_eq_neg_deriv_div {μ p_r : ℂ} {X1r : ℝ}
    (hcos : Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) ≠ 0)
    (hu : robinOscillatoryRight μ p_r X1r ≠ 0) :
    robinOscillatoryDtNRight μ p_r X1r =
      -deriv (robinOscillatoryRight μ p_r) X1r / robinOscillatoryRight μ p_r X1r := by
  rw [robinOscillatoryRight_def] at hu
  rw [robinOscillatoryDtNRight_def, (hasDerivAt_robinOscillatoryRight μ p_r X1r).deriv,
    robinOscillatoryRight_def]
  rw [show μ * ((1 - X1r : ℝ) : ℂ) = -(μ * ((X1r - 1 : ℝ) : ℂ)) by push_cast; ring,
    Complex.cos_neg, Complex.sin_neg,
    show Complex.sin (μ * ((X1r - 1 : ℝ) : ℂ)) =
      Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) by
      rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]] at hu ⊢
  have hden : Complex.tan (μ * ((X1r - 1 : ℝ) : ℂ)) * p_r - μ ≠ 0 := fun h0 ↦ hu <| by
    linear_combination -Complex.cos (μ * ((X1r - 1 : ℝ) : ℂ)) * h0
  rw [div_eq_div_iff hden hu]; ring

/-- The bounded-domain symbol `ODE.robinOscillatoryDtNLeft` equals `u_1'(X2l) / u_1(X2l)`. -/
theorem robinOscillatoryDtNLeft_eq_deriv_div {μ p_l : ℂ} {X2l : ℝ}
    (hcos : Complex.cos (μ * (X2l : ℂ)) ≠ 0)
    (hu : robinOscillatoryLeft μ p_l X2l ≠ 0) :
    robinOscillatoryDtNLeft μ p_l X2l =
      deriv (robinOscillatoryLeft μ p_l) X2l / robinOscillatoryLeft μ p_l X2l := by
  rw [robinOscillatoryLeft_def] at hu
  rw [robinOscillatoryDtNLeft_def, (hasDerivAt_robinOscillatoryLeft μ p_l X2l).deriv,
    robinOscillatoryLeft_def]
  rw [show Complex.sin (μ * (X2l : ℂ)) =
      Complex.tan (μ * (X2l : ℂ)) * Complex.cos (μ * (X2l : ℂ)) by
      rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos]] at hu ⊢
  have hden : Complex.tan (μ * (X2l : ℂ)) * p_l + μ ≠ 0 := fun h0 ↦ hu <| by
    linear_combination Complex.cos (μ * (X2l : ℂ)) * h0
  rw [div_eq_div_iff hden hu]; ring

/-! ### 3. Stretched-Coordinate 1D PML Dirichlet-to-Neumann ODE and Symbols -/

/-- Stretched complex coordinate `x - α ∫_0^{-x} σ_pml(t) dt` on a PML layer `[-D, 0]`. -/
noncomputable def pmlCoord (α : ℂ) (σ_pml : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) - α * ∫ t in (0 : ℝ)..(-x), σ_pml t

/-- Explicit defining formula for `ODE.pmlCoord`. -/
theorem pmlCoord_def (α : ℂ) (σ_pml : ℝ → ℂ) (x : ℝ) :
    pmlCoord α σ_pml x = (x : ℂ) - α * ∫ t in (0 : ℝ)..(-x), σ_pml t := rfl

@[simp, grind =]
theorem pmlCoord_zero (α : ℂ) (σ_pml : ℝ → ℂ) : pmlCoord α σ_pml 0 = 0 := by simp [pmlCoord]

@[simp, grind =]
theorem pmlCoord_neg (α : ℂ) (σ_pml : ℝ → ℂ) (D : ℝ) :
    pmlCoord α σ_pml (-D) = -((D : ℂ) + α * ∫ t in (0 : ℝ)..D, σ_pml t) := by
  rw [pmlCoord_def]; simp only [neg_neg, Complex.ofReal_neg]; ring

/-- Complex PML stretching factor `(1 + α * σ_pml (-x))⁻¹`. -/
noncomputable def pmlStretch (α : ℂ) (σ_pml : ℝ → ℂ) (x : ℝ) : ℂ := (1 + α * σ_pml (-x))⁻¹

/-- Explicit defining formula for `ODE.pmlStretch`. -/
theorem pmlStretch_def (α : ℂ) (σ_pml : ℝ → ℂ) (x : ℝ) :
    pmlStretch α σ_pml x = (1 + α * σ_pml (-x))⁻¹ := rfl

@[simp, grind =]
theorem pmlStretch_zero_of_eq_zero {α : ℂ} {σ_pml : ℝ → ℂ} (h0 : σ_pml 0 = 0) :
    pmlStretch α σ_pml 0 = 1 := by simp [pmlStretch, h0]

@[simp, grind =]
theorem pmlStretch_inv (α : ℂ) (σ_pml : ℝ → ℂ) (x : ℝ) :
    (pmlStretch α σ_pml x)⁻¹ = 1 + α * σ_pml (-x) := by simp [pmlStretch]

/-- General two-wave mode `A * exp (s * z(x)) + B * exp (-s * z(x))` in stretched PML coords. -/
noncomputable def pmlMode (α : ℂ) (σ_pml : ℝ → ℂ) (s A B : ℂ) (x : ℝ) : ℂ :=
  A * Complex.exp (s * pmlCoord α σ_pml x) + B * Complex.exp (-s * pmlCoord α σ_pml x)

/-- Explicit defining formula for `ODE.pmlMode`. -/
theorem pmlMode_def (α : ℂ) (σ_pml : ℝ → ℂ) (s A B : ℂ) (x : ℝ) :
    pmlMode α σ_pml s A B x =
      A * Complex.exp (s * pmlCoord α σ_pml x) + B * Complex.exp (-s * pmlCoord α σ_pml x) := rfl

@[simp, grind =]
theorem pmlMode_zero (α : ℂ) (σ_pml : ℝ → ℂ) (s A B : ℂ) : pmlMode α σ_pml s A B 0 = A + B := by
  simp [pmlMode]

/-- Dirichlet-terminated 1D PML Dirichlet-to-Neumann symbol `s (1 + E) / (1 - E)`. -/
noncomputable def pmlDirichletDtNSymbol (s E : ℂ) : ℂ := s * ((1 + E) / (1 - E))

/-- Explicit defining formula for `ODE.pmlDirichletDtNSymbol`. -/
theorem pmlDirichletDtNSymbol_def (s E : ℂ) :
    pmlDirichletDtNSymbol s E = s * ((1 + E) / (1 - E)) := rfl

@[simp, grind =]
theorem pmlDirichletDtNSymbol_zero (s : ℂ) : pmlDirichletDtNSymbol s 0 = s := by
  simp [pmlDirichletDtNSymbol]

/-- Neumann-terminated 1D PML Dirichlet-to-Neumann symbol `s (1 - E) / (1 + E)`. -/
noncomputable def pmlNeumannDtNSymbol (s E : ℂ) : ℂ := s * ((1 - E) / (1 + E))

/-- Explicit defining formula for `ODE.pmlNeumannDtNSymbol`. -/
theorem pmlNeumannDtNSymbol_def (s E : ℂ) :
    pmlNeumannDtNSymbol s E = s * ((1 - E) / (1 + E)) := rfl

@[simp, grind =]
theorem pmlNeumannDtNSymbol_zero (s : ℂ) : pmlNeumannDtNSymbol s 0 = s := by
  simp [pmlNeumannDtNSymbol]

/-- Within-interval derivative of `ODE.pmlCoord` on `[-D, 0]`:
`(pmlCoord α σ_pml)'(x) = 1 + α * σ_pml (-x)`. -/
theorem hasDerivWithinAt_pmlCoord {D : ℝ} (α : ℂ) {σ_pml : ℝ → ℂ}
    (hcont : ContinuousOn σ_pml (Icc 0 D)) {x : ℝ} (hx : x ∈ Icc (-D) 0) :
    HasDerivWithinAt (pmlCoord α σ_pml) (1 + α * σ_pml (-x)) (Icc (-D) 0) x := by
  have hneg_mem : -x ∈ Icc 0 D := ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩
  have := Fact.mk hneg_mem
  have hftc : HasDerivWithinAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, σ_pml t)
      (σ_pml (-x)) (Icc 0 D) (-x) :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont.mono (Icc_subset_Icc le_rfl hneg_mem.2)).intervalIntegrable_of_Icc hneg_mem.1)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (-x))
      (hcont.continuousWithinAt hneg_mem)
  have hcomp : HasDerivWithinAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..(-y), σ_pml t)
      ((-1 : ℝ) • σ_pml (-x)) (Icc (-D) 0) x :=
    HasDerivWithinAt.scomp x hftc (hasDerivWithinAt_id x (Icc (-D) 0)).neg
      (fun y hy ↦ ⟨neg_nonneg.mpr hy.2, neg_le.mp hy.1⟩)
  have hof : HasDerivWithinAt (fun y : ℝ ↦ (y : ℂ)) 1 (Icc (-D) 0) x :=
    Complex.ofRealCLM.hasDerivWithinAt
  have hsub := hof.fun_sub (hcomp.const_mul α)
  change HasDerivWithinAt (pmlCoord α σ_pml) _ (Icc (-D) 0) x at hsub
  convert hsub using 1; simp only [neg_smul, one_smul]; ring

/-- Interior derivative of `ODE.pmlCoord` on `(-D, 0)`. -/
theorem hasDerivAt_pmlCoord {D : ℝ} (α : ℂ) {σ_pml : ℝ → ℂ}
    (hcont : ContinuousOn σ_pml (Icc 0 D)) {x : ℝ} (hx : x ∈ Ioo (-D) 0) :
    HasDerivAt (pmlCoord α σ_pml) (1 + α * σ_pml (-x)) x :=
  (hasDerivWithinAt_pmlCoord α hcont (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- First within-interval derivative of `ODE.pmlMode` on `[-D, 0]`. -/
theorem hasDerivWithinAt_pmlMode {D : ℝ} (α : ℂ) {σ_pml : ℝ → ℂ} (s A B : ℂ)
    (hcont : ContinuousOn σ_pml (Icc 0 D)) {x : ℝ} (hx : x ∈ Icc (-D) 0) :
    HasDerivWithinAt (pmlMode α σ_pml s A B)
      ((1 + α * σ_pml (-x)) *
        (s * A * Complex.exp (s * pmlCoord α σ_pml x) -
          s * B * Complex.exp (-s * pmlCoord α σ_pml x))) (Icc (-D) 0) x := by
  have hz := hasDerivWithinAt_pmlCoord α hcont hx
  have h := (((Complex.hasDerivAt_exp (s * pmlCoord α σ_pml x)).comp_hasDerivWithinAt x
    (hz.const_mul s)).const_mul A).fun_add
    (((Complex.hasDerivAt_exp (-s * pmlCoord α σ_pml x)).comp_hasDerivWithinAt x
      (hz.const_mul (-s))).const_mul B)
  change HasDerivWithinAt (pmlMode α σ_pml s A B) _ (Icc (-D) 0) x at h
  convert h using 1; ring

/-- Interior first derivative of `ODE.pmlMode` on `(-D, 0)`. -/
theorem hasDerivAt_pmlMode {D : ℝ} (α : ℂ) {σ_pml : ℝ → ℂ} (s A B : ℂ)
    (hcont : ContinuousOn σ_pml (Icc 0 D)) {x : ℝ} (hx : x ∈ Ioo (-D) 0) :
    HasDerivAt (pmlMode α σ_pml s A B)
      ((1 + α * σ_pml (-x)) *
        (s * A * Complex.exp (s * pmlCoord α σ_pml x) -
          s * B * Complex.exp (-s * pmlCoord α σ_pml x))) x :=
  (hasDerivWithinAt_pmlMode α s A B hcont (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Stretched-coordinate PML ODE on `[-D, 0]` (`0 < D`):
`pmlStretch x * d/dx (pmlStretch * v')(x) = s^2 * v(x)`. -/
theorem hasDerivWithinAt_pmlMode_stretched {D : ℝ} {α : ℂ} {σ_pml : ℝ → ℂ} {s A B : ℂ}
    (hD : 0 < D) (hcont : ContinuousOn σ_pml (Icc 0 D))
    (hne : ∀ t ∈ Icc 0 D, 1 + α * σ_pml t ≠ 0) {x : ℝ} (hx : x ∈ Icc (-D) 0) :
    HasDerivWithinAt
      (fun y : ℝ ↦ pmlStretch α σ_pml y * derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) y)
      ((1 + α * σ_pml (-x)) * (s ^ 2 * pmlMode α σ_pml s A B x)) (Icc (-D) 0) x ∧
    pmlStretch α σ_pml x *
      derivWithin
        (fun y : ℝ ↦ pmlStretch α σ_pml y * derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) y)
        (Icc (-D) 0) x = s ^ 2 * pmlMode α σ_pml s A B x := by
  have hud : UniqueDiffOn ℝ (Icc (-D) 0) := uniqueDiffOn_Icc (neg_lt_zero.mpr hD)
  have hflux_eq : EqOn
      (fun y : ℝ ↦ pmlStretch α σ_pml y * derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) y)
      (fun y : ℝ ↦ s * A * Complex.exp (s * pmlCoord α σ_pml y) -
        s * B * Complex.exp (-s * pmlCoord α σ_pml y)) (Icc (-D) 0) := fun y hy ↦ by
    dsimp only
    rw [(hasDerivWithinAt_pmlMode α s A B hcont hy).derivWithin (hud y hy), pmlStretch_def,
      ← mul_assoc, inv_mul_cancel₀ (hne (-y) ⟨neg_nonneg.mpr hy.2, neg_le.mp hy.1⟩), one_mul]
  have hz := hasDerivWithinAt_pmlCoord α hcont hx
  have hderiv : HasDerivWithinAt
      (fun y : ℝ ↦ pmlStretch α σ_pml y * derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) y)
      ((1 + α * σ_pml (-x)) * (s ^ 2 * pmlMode α σ_pml s A B x)) (Icc (-D) 0) x := by
    refine HasDerivWithinAt.congr ?_ hflux_eq (hflux_eq hx)
    have h := (((Complex.hasDerivAt_exp (s * pmlCoord α σ_pml x)).comp_hasDerivWithinAt x
      (hz.const_mul s)).const_mul (s * A)).fun_sub
      (((Complex.hasDerivAt_exp (-s * pmlCoord α σ_pml x)).comp_hasDerivWithinAt x
        (hz.const_mul (-s))).const_mul (s * B))
    change HasDerivWithinAt (fun y : ℝ ↦
      s * A * Complex.exp (s * pmlCoord α σ_pml y) -
        s * B * Complex.exp (-s * pmlCoord α σ_pml y)) _ (Icc (-D) 0) x at h
    convert h using 1; rw [pmlMode_def]; ring
  refine ⟨hderiv, ?_⟩
  rw [hderiv.derivWithin (hud x hx), pmlStretch_def, ← mul_assoc,
    inv_mul_cancel₀ (hne (-x) ⟨neg_nonneg.mpr hx.2, neg_le.mp hx.1⟩), one_mul]

/-- Interior stretched-coordinate PML ODE on `(-D, 0)`:
`pmlStretch x * d/dx (pmlStretch * v')(x) = s^2 * v(x)`. -/
theorem hasDerivAt_pmlMode_stretched {D : ℝ} {α : ℂ} {σ_pml : ℝ → ℂ} {s A B : ℂ}
    (hcont : ContinuousOn σ_pml (Icc 0 D))
    (hne : ∀ t ∈ Icc 0 D, 1 + α * σ_pml t ≠ 0) {x : ℝ} (hx : x ∈ Ioo (-D) 0) :
    HasDerivAt
      (fun y : ℝ ↦ pmlStretch α σ_pml y * deriv (pmlMode α σ_pml s A B) y)
      ((1 + α * σ_pml (-x)) * (s ^ 2 * pmlMode α σ_pml s A B x)) x ∧
    pmlStretch α σ_pml x *
      deriv (fun y : ℝ ↦ pmlStretch α σ_pml y * deriv (pmlMode α σ_pml s A B) y) x =
        s ^ 2 * pmlMode α σ_pml s A B x := by
  have hflux_ev :
      (fun y : ℝ ↦ pmlStretch α σ_pml y * deriv (pmlMode α σ_pml s A B) y) =ᶠ[𝓝 x]
      (fun y : ℝ ↦ s * A * Complex.exp (s * pmlCoord α σ_pml y) -
        s * B * Complex.exp (-s * pmlCoord α σ_pml y)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [(hasDerivAt_pmlMode α s A B hcont hy).deriv, pmlStretch_def, ← mul_assoc,
      inv_mul_cancel₀ (hne (-y) ⟨neg_nonneg.mpr (le_of_lt hy.2), neg_le.mp (le_of_lt hy.1)⟩),
      one_mul]
  have hz := hasDerivAt_pmlCoord α hcont hx
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ pmlStretch α σ_pml y * deriv (pmlMode α σ_pml s A B) y)
      ((1 + α * σ_pml (-x)) * (s ^ 2 * pmlMode α σ_pml s A B x)) x := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hflux_ev
    have h := (((Complex.hasDerivAt_exp (s * pmlCoord α σ_pml x)).comp x
      (hz.const_mul s)).const_mul (s * A)).fun_sub
      (((Complex.hasDerivAt_exp (-s * pmlCoord α σ_pml x)).comp x
        (hz.const_mul (-s))).const_mul (s * B))
    change HasDerivAt (fun y : ℝ ↦
      s * A * Complex.exp (s * pmlCoord α σ_pml y) -
        s * B * Complex.exp (-s * pmlCoord α σ_pml y)) _ x at h
    convert h using 1; rw [pmlMode_def]; ring
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv, pmlStretch_def, ← mul_assoc,
    inv_mul_cancel₀ (hne (-x) ⟨neg_nonneg.mpr (le_of_lt hx.2), neg_le.mp (le_of_lt hx.1)⟩),
    one_mul]

/-- Dirichlet-terminated 1D PML DtN map: if `v(0) = g` and `v(-D) = 0`, then
`v'(0) = pmlDirichletDtNSymbol s E * g` where `E = exp (2 * s * pmlCoord α σ_pml (-D))`. -/
theorem pmlDirichlet_derivWithin_zero {D : ℝ} {α : ℂ} {σ_pml : ℝ → ℂ} {s A B g : ℂ}
    (hD : 0 < D) (hcont : ContinuousOn σ_pml (Icc 0 D)) (hσ0 : σ_pml 0 = 0)
    (hv0 : pmlMode α σ_pml s A B 0 = g) (hvD : pmlMode α σ_pml s A B (-D) = 0)
    (hE : 1 - Complex.exp (2 * s * pmlCoord α σ_pml (-D)) ≠ 0) :
    derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) 0 =
      pmlDirichletDtNSymbol s (Complex.exp (2 * s * pmlCoord α σ_pml (-D))) * g := by
  have hud := (uniqueDiffOn_Icc (neg_lt_zero.mpr hD)) 0 ⟨neg_nonpos.mpr (le_of_lt hD), le_rfl⟩
  rw [(hasDerivWithinAt_pmlMode α s A B hcont
      ⟨neg_nonpos.mpr (le_of_lt hD), le_rfl⟩).derivWithin hud, pmlDirichletDtNSymbol_def]
  simp only [pmlMode_zero, neg_zero, hσ0, mul_zero, add_zero, one_mul, pmlCoord_zero,
    Complex.exp_zero, mul_one] at hv0 ⊢
  rw [pmlMode_def] at hvD
  set z := pmlCoord α σ_pml (-D); set E := Complex.exp (2 * s * z)
  have h1 : Complex.exp (s * z) * Complex.exp (s * z) = E := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (s * z) * Complex.exp (-s * z) = 1 := by rw [← Complex.exp_add]; simp
  have hBE : B = -(A * E) := eq_neg_of_add_eq_zero_right <| by
    calc A * E + B = Complex.exp (s * z) * (A * Complex.exp (s * z) + B * Complex.exp (-s * z)) :=
          by rw [← h1]; linear_combination -B * h2
      _ = 0 := by rw [hvD, mul_zero]
  rw [← hv0, hBE, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hE]; ring

/-- Neumann-terminated 1D PML DtN map: if `v(0) = g` and `v'(-D) = 0`, then
`v'(0) = pmlNeumannDtNSymbol s E * g` where `E = exp (2 * s * pmlCoord α σ_pml (-D))`. -/
theorem pmlNeumann_derivWithin_zero {D : ℝ} {α : ℂ} {σ_pml : ℝ → ℂ} {s A B g : ℂ}
    (hD : 0 < D) (hcont : ContinuousOn σ_pml (Icc 0 D)) (hσ0 : σ_pml 0 = 0)
    (hσD : 1 + α * σ_pml D ≠ 0) (hs : s ≠ 0)
    (hv0 : pmlMode α σ_pml s A B 0 = g)
    (hvD' : derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) (-D) = 0)
    (hE : 1 + Complex.exp (2 * s * pmlCoord α σ_pml (-D)) ≠ 0) :
    derivWithin (pmlMode α σ_pml s A B) (Icc (-D) 0) 0 =
      pmlNeumannDtNSymbol s (Complex.exp (2 * s * pmlCoord α σ_pml (-D))) * g := by
  have hud0 := (uniqueDiffOn_Icc (neg_lt_zero.mpr hD)) 0 ⟨neg_nonpos.mpr (le_of_lt hD), le_rfl⟩
  have hudD := (uniqueDiffOn_Icc (neg_lt_zero.mpr hD)) (-D) ⟨le_rfl, neg_nonpos.mpr (le_of_lt hD)⟩
  rw [(hasDerivWithinAt_pmlMode α s A B hcont
      ⟨neg_nonpos.mpr (le_of_lt hD), le_rfl⟩).derivWithin hud0, pmlNeumannDtNSymbol_def]
  rw [(hasDerivWithinAt_pmlMode α s A B hcont
      ⟨le_rfl, neg_nonpos.mpr (le_of_lt hD)⟩).derivWithin hudD, neg_neg] at hvD'
  simp only [pmlMode_zero, neg_zero, hσ0, mul_zero, add_zero, one_mul, pmlCoord_zero,
    Complex.exp_zero, mul_one] at hv0 ⊢
  set z := pmlCoord α σ_pml (-D); set E := Complex.exp (2 * s * z)
  have hmul : (1 + α * σ_pml D) * s *
      (A * Complex.exp (s * z) - B * Complex.exp (-s * z)) = 0 := by linear_combination hvD'
  have hfac : A * Complex.exp (s * z) - B * Complex.exp (-s * z) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hσD hs)
  have h1 : Complex.exp (s * z) * Complex.exp (s * z) = E := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (s * z) * Complex.exp (-s * z) = 1 := by rw [← Complex.exp_add]; simp
  have hBE : B = A * E := (sub_eq_zero.mp <| by
    calc A * E - B = Complex.exp (s * z) * (A * Complex.exp (s * z) - B * Complex.exp (-s * z)) :=
          by rw [← h1]; linear_combination B * h2
      _ = 0 := by rw [hfac, mul_zero]).symm
  rw [← hv0, hBE, mul_assoc, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hE]; ring

/-- Integrated absorption profile specialization: `∫_0^D σ_pml = D * γ / 2` gives
`exp (2 * s * pmlCoord α σ_pml (-D)) = exp (-(2 + α * γ) * D * s)`. -/
theorem pmlExp_eq_of_integral {D : ℝ} {α γ s : ℂ} {σ_pml : ℝ → ℂ}
    (hint : ∫ t in (0 : ℝ)..D, σ_pml t = (D : ℂ) * γ / 2) :
    Complex.exp (2 * s * pmlCoord α σ_pml (-D)) =
      Complex.exp (-(2 + α * γ) * (D : ℂ) * s) := by
  rw [pmlCoord_neg, hint]; congr 1; ring

/-- Exact reflection coefficient identity `(S_D - s) / (S_D + s) = E`. -/
theorem pmlDirichletDtNSymbol_reflection {s E : ℂ} (hs : s ≠ 0) (hE : 1 - E ≠ 0) :
    (pmlDirichletDtNSymbol s E - s) / (pmlDirichletDtNSymbol s E + s) = E := by
  rw [pmlDirichletDtNSymbol_def]
  have hden : s * ((1 + E) / (1 - E)) + s ≠ 0 := by
    rw [show s * ((1 + E) / (1 - E)) + s = 2 * s / (1 - E) by field_simp [hE]; ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero hs) hE
  field_simp [hE, hden]; ring

/-- Exact reflection coefficient identity `(S_N - s) / (S_N + s) = -E`. -/
theorem pmlNeumannDtNSymbol_reflection {s E : ℂ} (hs : s ≠ 0) (hE : 1 + E ≠ 0) :
    (pmlNeumannDtNSymbol s E - s) / (pmlNeumannDtNSymbol s E + s) = -E := by
  rw [pmlNeumannDtNSymbol_def]
  have hden : s * ((1 - E) / (1 + E)) + s ≠ 0 := by
    rw [show s * ((1 - E) / (1 + E)) + s = 2 * s / (1 + E) by field_simp [hE]; ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero hs) hE
  field_simp [hE, hden]; ring

/-! ### 4. Concrete Positive and Negative Witnesses -/

/-- Concrete positive diffusive witness (`s = 1`, `p_l = p_r = 1`, `X1r = 1/2`): ODE satisfaction,
outer Robin BC, and exact vanishing of `ρ_1` at the right DtN symbol. -/
theorem robinDiffusive_witness_positive :
    (∀ x : ℝ, HasDerivAt (deriv (robinDiffusiveLeft 1 1))
      (1 ^ 2 * robinDiffusiveLeft 1 1 x) x) ∧
    (-deriv (robinDiffusiveLeft 1 1) 0 + 1 * robinDiffusiveLeft 1 1 0 = 0) ∧
    robinDiffusiveRho1 1 1 1 (robinDiffusiveDtNRight 1 1 (1 / 2)) (1 / 2) = 0 := by
  have hlt : Real.tanh (1 * (1 / 2 - 1 : ℝ)) < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have hdtn : Real.tanh (1 * (1 / 2 - 1 : ℝ)) * 1 - 1 ≠ 0 := by linarith
  have hdtN_eq : robinDiffusiveDtNRight 1 1 (1 / 2) = 1 := by
    rw [robinDiffusiveDtNRight_def, one_mul, div_self hdtn]
  refine ⟨fun x ↦ hasDerivAt_robinDiffusiveLeft_deriv 1 1 x,
    robinDiffusiveLeft_outer_bc 1 1, robinDiffusiveRho1_eq_zero_of_dtN hdtn ?_⟩
  rw [hdtN_eq]
  have hsh : 0 < Real.sinh (1 * (1 / 2 : ℝ)) := Real.sinh_pos_iff.mpr (by norm_num)
  have hch : 0 < Real.cosh (1 * (1 / 2 : ℝ)) := Real.cosh_pos _
  linarith

/-- Concrete negative diffusive witness: non-DtN parameter `σ1r = 0` gives `ρ_1 ≠ 0`. -/
theorem robinDiffusive_witness_negative : robinDiffusiveRho1 1 1 1 0 (1 / 2) ≠ 0 := by
  rw [robinDiffusiveRho1_def,
    show ((1 : ℝ) ^ 2 - 0 * 1) * Real.sinh (1 * (1 / 2 - 1)) -
        Real.cosh (1 * (1 / 2 - 1)) * 1 * (1 - 0) = -Real.exp (1 / 2) by
      rw [Real.sinh_eq, Real.cosh_eq, show (1 : ℝ) * (1 / 2 - 1) = -(1 / 2) by norm_num, neg_neg]
      ring,
    show ((1 : ℝ) ^ 2 + 0 * 1) * Real.sinh (1 * (1 / 2)) +
        Real.cosh (1 * (1 / 2)) * 1 * (1 + 0) = Real.exp (1 / 2) by
      rw [Real.sinh_eq, Real.cosh_eq, one_mul]; ring,
    neg_div, div_self (Real.exp_ne_zero _)]
  norm_num

/-- Concrete positive oscillatory witness (`μ = 1`, `p_l = p_r = 0`, `X2l = 0`): ODE satisfaction,
outer Neumann BC, and exact vanishing of `ρ_2` at the left DtN symbol. -/
theorem robinOscillatory_witness_positive :
    (∀ x : ℝ, HasDerivAt (deriv (robinOscillatoryLeft 1 0))
      (-(1 ^ 2) * robinOscillatoryLeft 1 0 x) x) ∧
    (-deriv (robinOscillatoryLeft 1 0) 0 + 0 * robinOscillatoryLeft 1 0 0 = 0) ∧
    robinOscillatoryRho2 1 0 0 (robinOscillatoryDtNLeft 1 0 0) 0 = 0 := by
  refine ⟨fun x ↦ hasDerivAt_robinOscillatoryLeft_deriv 1 0 x, robinOscillatoryLeft_outer_bc 1 0,
    robinOscillatoryRho2_eq_zero_of_dtN (by simp) (by simp) ?_⟩
  rw [robinOscillatoryDtNLeft_zero one_ne_zero]
  simp only [mul_zero, add_zero, one_pow, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    mul_neg, mul_one, Complex.sin_neg, neg_mul, neg_neg, sub_zero, one_mul]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi zero_lt_one
    (by linarith [Real.pi_gt_three])))

/-- Concrete negative oscillatory witness: non-DtN parameter `σ2l = 1` gives `ρ_2 ≠ 0`. -/
theorem robinOscillatory_witness_negative : robinOscillatoryRho2 1 0 0 1 0 ≠ 0 := by
  rw [robinOscillatoryRho2_def,
    show (-(1 : ℂ) ^ 2 - 1 * 0) * Complex.sin (1 * ((0 : ℝ) : ℂ)) +
        Complex.cos (1 * ((0 : ℝ) : ℂ)) * 1 * (0 - 1) = -1 by simp]
  refine div_ne_zero (by norm_num) fun hden ↦ ?_
  have hre : ((-(1 : ℂ) ^ 2 + 1 * 0) * Complex.sin (1 * ((0 - 1 : ℝ) : ℂ)) -
      Complex.cos (1 * ((0 - 1 : ℝ) : ℂ)) * 1 * (0 + 1)).re = 0 := by rw [hden]; rfl
  rw [show (-(1 : ℂ) ^ 2 + 1 * 0) * Complex.sin (1 * ((0 - 1 : ℝ) : ℂ)) -
        Complex.cos (1 * ((0 - 1 : ℝ) : ℂ)) * 1 * (0 + 1) =
        ((Real.sin 1 - Real.cos 1 : ℝ) : ℂ) by
      simp only [one_mul, zero_sub, Complex.ofReal_neg, Complex.ofReal_one, Complex.sin_neg,
        Complex.cos_neg, mul_zero, add_zero, zero_add, one_pow, Complex.ofReal_sub,
        Complex.ofReal_sin, Complex.ofReal_cos]; ring, Complex.ofReal_re] at hre
  have h1 : Real.cos 1 < Real.cos (Real.pi / 4) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_lt_four])
  have h2 : Real.sin (Real.pi / 4) < Real.sin 1 :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      (by linarith [Real.pi_lt_four])
  rw [Real.cos_pi_div_four] at h1; rw [Real.sin_pi_div_four] at h2; linarith

/-- Concrete positive PML witness (linear absorption `σ_pml(t) = t` on `[0, 1]`, `α = s = 1`):
exact integral `1/2`, stretched exponential `exp (-3)`, and Dirichlet reflection identity. -/
theorem pml_witness_positive :
    (∫ t in (0 : ℝ)..1, (t : ℂ)) = (1 : ℂ) * 1 / 2 ∧
    Complex.exp (2 * 1 * pmlCoord 1 (fun t : ℝ ↦ (t : ℂ)) (-1)) = Complex.exp (-3) ∧
    (pmlDirichletDtNSymbol 1 (Complex.exp (-3)) - 1) /
      (pmlDirichletDtNSymbol 1 (Complex.exp (-3)) + 1) = Complex.exp (-3) := by
  have hint : ∫ t in (0 : ℝ)..1, (t : ℂ) = (1 : ℂ) * 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
  refine ⟨hint, ?_, pmlDirichletDtNSymbol_reflection one_ne_zero fun h0 ↦ ?_⟩
  · rw [pmlExp_eq_of_integral (D := (1 : ℝ)) (α := (1 : ℂ)) (γ := (1 : ℂ)) (s := (1 : ℂ)) hint]
    congr 1; norm_num
  · have hre : (Complex.exp (-3 : ℂ)).re = 1 := by rw [(sub_eq_zero.mp h0).symm]; simp
    rw [show (Complex.exp (-3 : ℂ)).re = Real.exp (-3) by
      rw [show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
        Complex.ofReal_re]] at hre
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 : ℝ) < 0)]

/-- Concrete negative PML witness: `E = exp (-3)` makes the Dirichlet PML DtN symbol ≠ `1`. -/
theorem pml_witness_negative : pmlDirichletDtNSymbol 1 (Complex.exp (-3)) ≠ 1 := by
  intro heq
  have href := pml_witness_positive.2.2
  rw [heq, sub_self, zero_div] at href
  exact Complex.exp_ne_zero _ href.symm

end ODE
