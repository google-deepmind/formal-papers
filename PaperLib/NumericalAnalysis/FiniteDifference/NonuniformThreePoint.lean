/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Non-Uniform Three-Point Finite-Difference Approximations

Three-point finite-difference approximations `NumericalAnalysis.FiniteDifference.nonUniformFD1` and
`NumericalAnalysis.FiniteDifference.nonUniformFD2` for the first and second derivatives of a
real-valued function $f : \mathbb{R} \to \mathbb{R}$ at $x_0$ on an arbitrary non-uniform stencil
$(x_0 - h_-, x_0, x_0 + h_+)$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`):

1. **Stencil definitions and uniform-grid specialization**: `nonUniformFD1` and `nonUniformFD2`,
   definitional expansions `nonUniformFD1_def` and `nonUniformFD2_def`, and uniform-grid
   reductions `nonUniformFD1_uniform` and `nonUniformFD2_uniform` to centered differences.
2. **Polynomial exactness and cubic truncation residuals**: exactness `nonUniformFD1_quadratic`
   and `nonUniformFD2_quadratic` on arbitrary quadratics $a x^2 + b x + c$, exact cubic truncation
   identities `nonUniformFD1_cube` ($h_- h_+$) and `nonUniformFD2_cube` ($2(h_+ - h_-)$), and
   `nonUniformFD2_cube_sub_deriv2` on $x^3$.
3. **Quantitative Taylor convergence bounds and cubic sharpness witnesses**: second-order bound
   `nonUniformFD1_error_le` (`(M / 6) * (hMinus * hPlus)`) and first-order bound
   `nonUniformFD2_error_le` (`(M / 3) * max hMinus hPlus`) for $C^3$ functions with
   $|f'''| \le M$, together with explicit cubic sharpness and non-vacuity witnesses
   `nonUniformFD1_cubic_sharp_witness` and `nonUniformFD2_cubic_sharp_witness`.

## Main definitions

* `NumericalAnalysis.FiniteDifference.nonUniformFD1`: non-uniform three-point finite-difference
  approximation of `deriv f x₀` on `(x₀ - hMinus, x₀, x₀ + hPlus)`.
* `NumericalAnalysis.FiniteDifference.nonUniformFD2`: non-uniform three-point finite-difference
  approximation of `deriv (deriv f) x₀` on `(x₀ - hMinus, x₀, x₀ + hPlus)`.

## Main results

* `NumericalAnalysis.FiniteDifference.nonUniformFD1_def`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_def`: definitional formulas for the stencil
  operators.
* `NumericalAnalysis.FiniteDifference.nonUniformFD1_uniform`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_uniform`: specialization to centered
  uniform-grid difference quotients when `hMinus = hPlus = h ≠ 0`.
* `NumericalAnalysis.FiniteDifference.nonUniformFD1_quadratic`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_quadratic`: exact reproduction of first and
  second derivatives on quadratic polynomials.
* `NumericalAnalysis.FiniteDifference.nonUniformFD1_cube`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_cube`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_cube_sub_deriv2`: exact cubic truncation
  identities isolating leading $O(h_- h_+)$ and $O(h_+ - h_-)$ error terms.
* `NumericalAnalysis.FiniteDifference.nonUniformFD1_error_le`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_error_le`: quantitative Taylor truncation bounds
  for $C^3$ functions on `[x₀ - hMinus, x₀ + hPlus]`.
* `NumericalAnalysis.FiniteDifference.nonUniformFD1_cubic_sharp_witness`,
  `NumericalAnalysis.FiniteDifference.nonUniformFD2_cubic_sharp_witness`: explicit cubic
  non-vacuity and sharpness witnesses.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems* (2007), SIAM, Philadelphia, PA, Ch. 1 (§§1.1–1.4),
  ISBN 978-0-89871-629-0.
* B. Fornberg, *Generation of finite difference formulas on arbitrarily spaced grids*,
  Mathematics of Computation 51 (1988), no. 184, 699–706.
* E. Isaacson and H. B. Keller, *Analysis of Numerical Methods* (1994), Dover Publications,
  New York, Ch. 6 (§6.1), ISBN 978-0-486-66029-5.
* Abhisek Ganguly, Santosh Ansumali, Sauro Succi, *Kinetic-based regularization: Learning
  spatial derivatives and PDE applications*, arXiv:2603.06380 (2026) (source licensed under CC
  BY 4.0).

## Tags

finite differences, non-uniform grid, three-point stencil, Taylor truncation error,
numerical differentiation
-/

public section

namespace NumericalAnalysis.FiniteDifference

/-! ### Non-Uniform Stencil Operators and Algebraic Identities -/

section StencilOperators

/-- Non-uniform three-point finite-difference approximation of `deriv f x₀` on
`(x₀ - hMinus, x₀, x₀ + hPlus)`. -/
@[expose] noncomputable def nonUniformFD1 (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) : ℝ :=
  (hMinus ^ 2 * (f (x₀ + hPlus) - f x₀) - hPlus ^ 2 * (f (x₀ - hMinus) - f x₀)) /
    (hMinus * hPlus * (hMinus + hPlus))

/-- Definitional expansion of `nonUniformFD1`. -/
theorem nonUniformFD1_def (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) :
    nonUniformFD1 f x₀ hMinus hPlus =
      (hMinus ^ 2 * (f (x₀ + hPlus) - f x₀) - hPlus ^ 2 * (f (x₀ - hMinus) - f x₀)) /
        (hMinus * hPlus * (hMinus + hPlus)) := rfl

/-- Non-uniform three-point finite-difference approximation of `deriv (deriv f) x₀` on
`(x₀ - hMinus, x₀, x₀ + hPlus)`. -/
@[expose] noncomputable def nonUniformFD2 (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) : ℝ :=
  2 * (hMinus * (f (x₀ + hPlus) - f x₀) + hPlus * (f (x₀ - hMinus) - f x₀)) /
    (hMinus * hPlus * (hMinus + hPlus))

/-- Definitional expansion of `nonUniformFD2`. -/
theorem nonUniformFD2_def (f : ℝ → ℝ) (x₀ hMinus hPlus : ℝ) :
    nonUniformFD2 f x₀ hMinus hPlus =
      2 * (hMinus * (f (x₀ + hPlus) - f x₀) + hPlus * (f (x₀ - hMinus) - f x₀)) /
        (hMinus * hPlus * (hMinus + hPlus)) := rfl

/-- Uniform-grid reduction of `nonUniformFD1` to the centered first difference. -/
theorem nonUniformFD1_uniform (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    nonUniformFD1 f x₀ h h = (f (x₀ + h) - f (x₀ - h)) / (2 * h) := by
  rw [nonUniformFD1_def]
  field_simp [hh]
  ring

/-- Uniform-grid reduction of `nonUniformFD2` to the centered second difference. -/
theorem nonUniformFD2_uniform (f : ℝ → ℝ) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    nonUniformFD2 f x₀ h h = (f (x₀ + h) - 2 * f x₀ + f (x₀ - h)) / h ^ 2 := by
  rw [nonUniformFD2_def]
  field_simp [hh]
  ring

/-- Exactness of `nonUniformFD1` on all quadratic polynomials `a * x ^ 2 + b * x + c`. -/
theorem nonUniformFD1_quadratic (a b c x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD1 (fun x ↦ a * x ^ 2 + b * x + c) x₀ hMinus hPlus = 2 * a * x₀ + b := by
  rw [nonUniformFD1_def]
  field_simp [hm, hp, hsum]
  ring

/-- Exactness of `nonUniformFD2` on all quadratic polynomials `a * x ^ 2 + b * x + c`. -/
theorem nonUniformFD2_quadratic (a b c x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ a * x ^ 2 + b * x + c) x₀ hMinus hPlus = 2 * a := by
  rw [nonUniformFD2_def]
  field_simp [hm, hp, hsum]
  ring

/-- Exact cubic truncation identity for `nonUniformFD1`: value `hMinus * hPlus` on
`fun x ↦ (x - x₀) ^ 3`. -/
theorem nonUniformFD1_cube (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD1 (fun x ↦ (x - x₀) ^ 3) x₀ hMinus hPlus = hMinus * hPlus := by
  rw [nonUniformFD1_def]
  field_simp [hm, hp, hsum]
  ring

/-- Exact cubic asymmetry identity for `nonUniformFD2`: value `2 * (hPlus - hMinus)` on
`fun x ↦ (x - x₀) ^ 3`. -/
theorem nonUniformFD2_cube (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ (x - x₀) ^ 3) x₀ hMinus hPlus = 2 * (hPlus - hMinus) := by
  rw [nonUniformFD2_def]
  field_simp [hm, hp, hsum]
  ring

/-- Exact cubic second-derivative residual `2 * (hPlus - hMinus)` on `fun x : ℝ ↦ x ^ 3` around
`x₀`. -/
theorem nonUniformFD2_cube_sub_deriv2 (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : hMinus ≠ 0) (hp : hPlus ≠ 0) (hsum : hMinus + hPlus ≠ 0) :
    nonUniformFD2 (fun x ↦ x ^ 3) x₀ hMinus hPlus -
      deriv (deriv fun x : ℝ ↦ x ^ 3) x₀ = 2 * (hPlus - hMinus) := by
  have hd1 : (deriv fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 :=
    funext fun x ↦ by rw [(hasDerivAt_pow 3 x).deriv]; norm_num
  have hd2 : deriv (deriv fun x : ℝ ↦ x ^ 3) x₀ = 6 * x₀ := by
    rw [hd1, ((hasDerivAt_pow 2 x₀).const_mul (3 : ℝ)).deriv]
    ring
  rw [nonUniformFD2_def, hd2]
  field_simp [hm, hp, hsum]
  ring

end StencilOperators

/-! ### Quantitative Taylor Truncation Bounds -/

section TaylorBounds

private lemma taylor_cubic_lagrange {f : ℝ → ℝ} {x₀ hMinus hPlus δ : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) (hδ : δ ≠ 0)
    (hmem : x₀ + δ ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus))
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus))) :
    ∃ ξ ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus),
      f (x₀ + δ) - f x₀ = deriv f x₀ * δ + deriv (deriv f) x₀ * δ ^ 2 / 2 +
        iteratedDeriv 3 f ξ * δ ^ 3 / 6 := by
  have hsub : Set.uIcc x₀ (x₀ + δ) ⊆ Set.Icc (x₀ - hMinus) (x₀ + hPlus) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hmem
  have hxne : x₀ ≠ x₀ + δ := fun h ↦ hδ (by linarith)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxne (hf.mono hsub)
  have ha : ContDiffAt ℝ 3 f x₀ := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have htay : taylorWithinEval f 2 (Set.uIcc x₀ (x₀ + δ)) x₀ (x₀ + δ) =
      f x₀ + deriv f x₀ * δ + deriv (deriv f) x₀ * δ ^ 2 / 2 := by
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ hxne (ha.of_le (by norm_num)),
      TauCeti.taylorWithinEval_univ_two]
    simp only [add_sub_cancel_left]
    ring
  refine ⟨ξ, hsub (Set.Ioo_subset_Icc_self hξ_mem), ?_⟩
  have hfact : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [htay, add_sub_cancel_left, hfact] at hξ_eq
  linarith

private lemma taylor_cubic_pair {f : ℝ → ℝ} {x₀ hMinus hPlus : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus))) :
    ∃ ξP ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), ∃ ξM ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus),
      (f (x₀ + hPlus) - f x₀ = deriv f x₀ * hPlus + deriv (deriv f) x₀ * hPlus ^ 2 / 2 +
        iteratedDeriv 3 f ξP * hPlus ^ 3 / 6) ∧
      (f (x₀ - hMinus) - f x₀ = -(deriv f x₀ * hMinus) +
        deriv (deriv f) x₀ * hMinus ^ 2 / 2 - iteratedDeriv 3 f ξM * hMinus ^ 3 / 6) := by
  obtain ⟨ξP, hp_mem, hp_eq⟩ :=
    taylor_cubic_lagrange (δ := hPlus) hm hp hp.ne' ⟨by linarith, le_rfl⟩ hf
  obtain ⟨ξM, hm_mem, hm_eq⟩ :=
    taylor_cubic_lagrange (δ := -hMinus) hm hp (neg_ne_zero.mpr hm.ne')
      ⟨by linarith, by linarith⟩ hf
  exact ⟨ξP, hp_mem, ξM, hm_mem, hp_eq, by linear_combination hm_eq⟩

/-- Second-order convergence bound for `nonUniformFD1`: error at most `(M / 6) * (hMinus * hPlus)`
for `C^3` functions with `|iteratedDeriv 3 f| ≤ M` on `[x₀ - hMinus, x₀ + hPlus]`. -/
theorem nonUniformFD1_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    |nonUniformFD1 f x₀ hMinus hPlus - deriv f x₀| ≤ (M / 6) * (hMinus * hPlus) := by
  obtain ⟨ξP, hξP, ξM, hξM, hp_eq, hm_eq⟩ := taylor_cubic_pair hm hp hf
  have hsum : 0 < hMinus + hPlus := add_pos hm hp
  have herr : nonUniformFD1 f x₀ hMinus hPlus - deriv f x₀ =
      (hMinus * hPlus / (6 * (hMinus + hPlus))) *
        (hPlus * iteratedDeriv 3 f ξP + hMinus * iteratedDeriv 3 f ξM) := by
    rw [nonUniformFD1_def, hp_eq, hm_eq]
    field_simp [hm.ne', hp.ne', hsum.ne']
    ring
  have hfac : 0 ≤ hMinus * hPlus / (6 * (hMinus + hPlus)) := by positivity
  rw [herr, abs_mul, abs_of_nonneg hfac]
  have hcomb : |hPlus * iteratedDeriv 3 f ξP + hMinus * iteratedDeriv 3 f ξM| ≤
      (hMinus + hPlus) * M := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hm]
    nlinarith [hM ξP hξP, hM ξM hξM]
  exact (mul_le_mul_of_nonneg_left hcomb hfac).trans_eq (by field_simp [hsum.ne'])

/-- First-order convergence bound for `nonUniformFD2`: error at most `(M / 3) * max hMinus hPlus`
for `C^3` functions with `|iteratedDeriv 3 f| ≤ M` on `[x₀ - hMinus, x₀ + hPlus]`. -/
theorem nonUniformFD2_error_le {f : ℝ → ℝ} {x₀ hMinus hPlus M : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (x₀ - hMinus) (x₀ + hPlus)))
    (hM : ∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus), |iteratedDeriv 3 f y| ≤ M) :
    |nonUniformFD2 f x₀ hMinus hPlus - deriv (deriv f) x₀| ≤ (M / 3) * max hMinus hPlus := by
  obtain ⟨ξP, hξP, ξM, hξM, hp_eq, hm_eq⟩ := taylor_cubic_pair hm hp hf
  have hsum : 0 < hMinus + hPlus := add_pos hm hp
  have herr : nonUniformFD2 f x₀ hMinus hPlus - deriv (deriv f) x₀ =
      (1 / (3 * (hMinus + hPlus))) *
        (hPlus ^ 2 * iteratedDeriv 3 f ξP - hMinus ^ 2 * iteratedDeriv 3 f ξM) := by
    rw [nonUniformFD2_def, hp_eq, hm_eq]
    field_simp [hm.ne', hp.ne', hsum.ne']
    ring
  have hfac : 0 ≤ 1 / (3 * (hMinus + hPlus)) := by positivity
  rw [herr, abs_mul, abs_of_nonneg hfac]
  have hsq : hPlus ^ 2 + hMinus ^ 2 ≤ (hMinus + hPlus) * max hMinus hPlus := by
    nlinarith [le_max_left hMinus hPlus, le_max_right hMinus hPlus]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ξP hξP)
  have hcomb : |hPlus ^ 2 * iteratedDeriv 3 f ξP - hMinus ^ 2 * iteratedDeriv 3 f ξM| ≤
      (hMinus + hPlus) * max hMinus hPlus * M :=
    (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg hPlus), abs_of_nonneg (sq_nonneg hMinus)]
      have h1 : hPlus ^ 2 * |iteratedDeriv 3 f ξP| + hMinus ^ 2 * |iteratedDeriv 3 f ξM| ≤
          (hPlus ^ 2 + hMinus ^ 2) * M := by
        nlinarith [hM ξP hξP, hM ξM hξM, sq_nonneg hPlus, sq_nonneg hMinus]
      exact h1.trans (mul_le_mul_of_nonneg_right hsq hM0)
  exact (mul_le_mul_of_nonneg_left hcomb hfac).trans_eq (by field_simp [hsum.ne'])

end TaylorBounds

/-! ### Cubic Sharpness and Non-Vacuity Witnesses -/

section CubicWitnesses

private lemma shifted_cube_props (x₀ : ℝ) (s : Set ℝ) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) s ∧
      deriv (fun x : ℝ ↦ (x - x₀) ^ 3) x₀ = 0 ∧
      deriv (deriv fun x : ℝ ↦ (x - x₀) ^ 3) x₀ = 0 ∧
      (∀ y : ℝ, iteratedDeriv 3 (fun x : ℝ ↦ (x - x₀) ^ 3) y = 6) := by
  have h0 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 3) (3 * (x - x₀) ^ 2) x := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ 3) (↑3 * (x - x₀) ^ (3 - 1) * 1) x :=
      ((hasDerivAt_id' x).sub_const x₀).pow 3
    convert h using 1
    ring
  have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 3 * (t - x₀) ^ 2) (6 * (x - x₀)) x := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ 3 * (t - x₀) ^ 2) (3 * (↑2 * (x - x₀) ^ (2 - 1) * 1)) x :=
      (((hasDerivAt_id' x).sub_const x₀).pow 2).const_mul (3 : ℝ)
    convert h using 1
    ring
  have h2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 6 * (t - x₀)) 6 x := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ 6 * (t - x₀)) (6 * 1) x :=
      ((hasDerivAt_id' x).sub_const x₀).const_mul (6 : ℝ)
    convert h using 1
    ring
  have hd1 : (deriv fun x : ℝ ↦ (x - x₀) ^ 3) = fun x : ℝ ↦ 3 * (x - x₀) ^ 2 :=
    funext fun x ↦ (h0 x).deriv
  have hd2 : (deriv fun x : ℝ ↦ 3 * (x - x₀) ^ 2) = fun x : ℝ ↦ 6 * (x - x₀) :=
    funext fun x ↦ (h1 x).deriv
  have hd3 : (deriv fun x : ℝ ↦ 6 * (x - x₀)) = fun _ : ℝ ↦ (6 : ℝ) :=
    funext fun x ↦ (h2 x).deriv
  have hit3 : (iteratedDeriv 3 fun x : ℝ ↦ (x - x₀) ^ 3) = fun _ : ℝ ↦ (6 : ℝ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
  have hcd : ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) s :=
    ((contDiff_id.sub contDiff_const).pow 3).contDiffOn
  refine ⟨hcd, ?_, ?_, ?_⟩
  · rw [hd1]; ring
  · rw [hd1, hd2]; ring
  · intro y; rw [hit3]

/-- Concrete sharpness and non-vacuity witness for `nonUniformFD1_error_le` on
`fun x : ℝ ↦ (x - x₀) ^ 3`: `|iteratedDeriv 3 f y| ≤ 6` on `[x₀ - hMinus, x₀ + hPlus]` and the
truncation bound holds with exact equality `(6 / 6) * (hMinus * hPlus)`. -/
theorem nonUniformFD1_cubic_sharp_witness (x₀ : ℝ) {hMinus hPlus : ℝ}
    (hm : 0 < hMinus) (hp : 0 < hPlus) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) (Set.Icc (x₀ - hMinus) (x₀ + hPlus)) ∧
      (∀ y ∈ Set.Icc (x₀ - hMinus) (x₀ + hPlus),
        |iteratedDeriv 3 (fun x : ℝ ↦ (x - x₀) ^ 3) y| ≤ 6) ∧
      |nonUniformFD1 (fun x : ℝ ↦ (x - x₀) ^ 3) x₀ hMinus hPlus -
        deriv (fun x : ℝ ↦ (x - x₀) ^ 3) x₀| = (6 / 6) * (hMinus * hPlus) := by
  obtain ⟨hcd, hd1, _, hit3⟩ := shifted_cube_props x₀ (Set.Icc (x₀ - hMinus) (x₀ + hPlus))
  refine ⟨hcd, fun y _ ↦ ?_, ?_⟩
  · rw [hit3 y]; norm_num
  · rw [nonUniformFD1_cube x₀ hm.ne' hp.ne' (add_pos hm hp).ne', hd1, sub_zero,
      abs_of_pos (mul_pos hm hp)]
    ring

/-- Concrete non-vacuity and first-order asymmetry witness for `nonUniformFD2_error_le` on
`fun x : ℝ ↦ (x - x₀) ^ 3` at `(hMinus, hPlus) = (1, 2)`: `|iteratedDeriv 3 f y| ≤ 6` on
`[x₀ - 1, x₀ + 2]` and `|nonUniformFD2 f x₀ 1 2 - deriv (deriv f) x₀| = 2`. -/
theorem nonUniformFD2_cubic_sharp_witness (x₀ : ℝ) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ (x - x₀) ^ 3) (Set.Icc (x₀ - 1) (x₀ + 2)) ∧
      (∀ y ∈ Set.Icc (x₀ - 1) (x₀ + 2),
        |iteratedDeriv 3 (fun x : ℝ ↦ (x - x₀) ^ 3) y| ≤ 6) ∧
      |nonUniformFD2 (fun x : ℝ ↦ (x - x₀) ^ 3) x₀ 1 2 -
        deriv (deriv fun x : ℝ ↦ (x - x₀) ^ 3) x₀| = 2 := by
  obtain ⟨hcd, _, hd2, hit3⟩ := shifted_cube_props x₀ (Set.Icc (x₀ - 1) (x₀ + 2))
  refine ⟨hcd, fun y _ ↦ ?_, ?_⟩
  · rw [hit3 y]; norm_num
  · rw [nonUniformFD2_cube x₀ (by norm_num) (by norm_num) (by norm_num), hd2]
    norm_num

end CubicWitnesses

end NumericalAnalysis.FiniteDifference
