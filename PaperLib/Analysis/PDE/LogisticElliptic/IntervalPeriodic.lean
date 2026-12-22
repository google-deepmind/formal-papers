module

public import PaperLib.Analysis.PDE.LogisticElliptic.PiconeUniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# One-Dimensional Interval and Periodic Logistic Uniqueness and Periodic Counterexamples

This module establishes global uniqueness of nontrivial nonnegative ($b > 0$) and nonpositive
($b < 0$) classical solutions to one-dimensional heterogeneous logistic differential equations
$$-d \psi''(x) = m(x)\psi(x) - b\psi(x)^2$$
on compact intervals $[0, \ell]$ and on the periodic circle $\mathbb{R}/T\mathbb{Z}$, together
with explicit autonomous Hamiltonian counterexamples demonstrating non-uniqueness when the sign
constraint is dropped or reversed, proved under standard Lean axioms:

1. **Interior positivity upgrade and 1D uniqueness ($b > 0$)**: Grönwall uniqueness from interior
   minima upgrades nontrivial nonnegative solutions to strictly positive interior solutions
   (`pos_of_nonneg_ne_zero_logistic_1D`), yielding global uniqueness under homogeneous Dirichlet
   (`unique_nonneg_dirichlet_logistic_1D`), Neumann (`unique_nonneg_neumann_logistic_1D`), Robin
   (`unique_nonneg_robin_logistic_1D`), and $T$-periodic (`unique_nonneg_periodic_logistic_1D`)
   boundary conditions.
2. **Negation symmetry ($b < 0$) and constant steady states**: uniqueness of nontrivial
   nonpositive solutions for $b < 0$ (`unique_nonpos_dirichlet_logistic_1D`,
   `unique_nonpos_neumann_logistic_1D`, `unique_nonpos_robin_logistic_1D`,
   `unique_nonpos_periodic_logistic_1D`) and algebraic classification of constant steady states
   (`const_logistic_steady_state_iff`).
3. **Periodic Hamiltonian counterexamples**: global sign-changing minimal-period periodic orbit of
   $-\psi'' = \psi - \psi^2$ generating pairwise-distinct periodic translates as well as
   Dirichlet and Neumann non-uniqueness witnesses
   (`exists_signChanging_periodic_logistic_solution`), and its affine reflection
   $\psi_{\mathrm{pos}} = 1 - \psi > 0$ providing a continuous family of distinct strictly
   positive periodic solutions to $-\psi'' = -\psi + \psi^2$ ($b = -1 < 0$,
   `exists_pos_periodic_superlinear_logistic_solution`).
4. **Concrete interval steady-state witness**: verification on $[0, \pi]$ for
   $-\psi'' = 2\psi - \psi^2$ (`logistic_1d_const_steady_state_witness`).

## Main declarations

* `SemilinearElliptic.pos_of_nonneg_ne_zero_logistic_1D`.
* `SemilinearElliptic.unique_nonneg_dirichlet_logistic_1D`,
  `SemilinearElliptic.unique_nonneg_neumann_logistic_1D`,
  `SemilinearElliptic.unique_nonneg_robin_logistic_1D`,
  `SemilinearElliptic.unique_nonneg_periodic_logistic_1D`.
* `SemilinearElliptic.unique_nonpos_dirichlet_logistic_1D`,
  `SemilinearElliptic.unique_nonpos_neumann_logistic_1D`,
  `SemilinearElliptic.unique_nonpos_robin_logistic_1D`,
  `SemilinearElliptic.unique_nonpos_periodic_logistic_1D`,
  `SemilinearElliptic.const_logistic_steady_state_iff`.
* `SemilinearElliptic.exists_signChanging_periodic_logistic_solution`,
  `SemilinearElliptic.exists_pos_periodic_superlinear_logistic_solution`.
* `SemilinearElliptic.logistic_1d_const_steady_state_witness`.

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace SemilinearElliptic

/-! ### Section 1: One-Dimensional Interval and Periodic Uniqueness & Nonnegativity Upgrade -/

section OneDimUniqueness

private lemma eq_zero_of_second_deriv_bound_1D {y : ℝ → ℝ} {a b x₁ K : ℝ}
    (hy : ContDiff ℝ 2 y) (hx₁ : x₁ ∈ Icc a b) (hy0 : y x₁ = 0) (hy'0 : deriv y x₁ = 0)
    (hbound : ∀ x ∈ Icc a b, |iteratedDeriv 2 y x| ≤ K * |y x|) :
    ∀ x ∈ Icc a b, y x = 0 := by
  let f : ℝ → ℝ × ℝ := fun x ↦ (y x, deriv y x)
  let f' : ℝ → ℝ × ℝ := fun x ↦ (deriv y x, iteratedDeriv 2 y x)
  have hy1 : ContDiff ℝ 1 (deriv y) := hy.deriv'
  have hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x _ ↦ by
    have hd1 : HasDerivAt y (deriv y x) x := (hy.differentiable (by norm_num) x).hasDerivAt
    have hd2 : HasDerivAt (deriv y) (iteratedDeriv 2 y x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hy1.differentiable (by norm_num) x).hasDerivAt
    exact (HasDerivAt.prodMk hd1 hd2).hasDerivWithinAt
  have hinit : ‖f x₁‖ ≤ 0 := by simp [f, Prod.norm_def, hy0, hy'0]
  have hK : ∀ x ∈ Icc a b, ‖f' x‖ ≤ max 1 K * ‖f x‖ + 0 := fun x hx ↦ by
    simp only [f, f', Prod.norm_def, Real.norm_eq_abs, add_zero]
    refine max_le ?_ ?_
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_max_of_le_left (abs_nonneg _)) (le_max_left 1 K))
    · exact (hbound x hx).trans ((mul_le_mul_of_nonneg_right (le_max_right 1 K)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (zero_le_one.trans (le_max_left 1 K))))
  intro x hx
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hx₁ hf' hinit hK x hx
  rw [gronwallBound_ε0_δ0] at hgr
  exact congrArg Prod.fst (norm_le_zero_iff.mp hgr)

/-- **Interior strict positivity for nontrivial nonnegative 1D logistic solutions.** Any
nonnegative $C^2$ solution $\psi$ of $-d\psi'' = m(x)\psi - b\psi^2$ on $[0, \ell]$ ($d > 0$,
$m \in C([0, \ell])$) that is not identically zero on $(0, \ell)$ satisfies $\psi(x) > 0$ for all
$x \in (0, \ell)$. -/
theorem pos_of_nonneg_ne_zero_logistic_1D {ℓ d b : ℝ} (hd : 0 < d)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ)) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ x)
    (hpde : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ x = m x * ψ x - b * ψ x ^ 2)
    (hx₀ : ∃ x₀ ∈ Ioo 0 ℓ, ψ x₀ ≠ 0) :
    ∀ x ∈ Ioo 0 ℓ, 0 < ψ x := by
  intro x₁ hx₁
  have hx₁_cc : x₁ ∈ Icc 0 ℓ := Ioo_subset_Icc_self hx₁
  rcases eq_or_lt_of_le (hψ_nonneg x₁ hx₁_cc) with hzero | hpos
  · exfalso
    have hmin : IsLocalMin ψ x₁ := by
      refine Filter.eventually_of_mem (Icc_mem_nhds hx₁.1 hx₁.2) fun y hy ↦ ?_
      rw [← hzero]
      exact hψ_nonneg y hy
    have hderiv0 : deriv ψ x₁ = 0 := hmin.deriv_eq_zero
    have hcoeff_cont : ContinuousOn (fun x ↦ |b * ψ x - m x| / d) (Icc 0 ℓ) :=
      ((continuousOn_const.mul hψ.continuous.continuousOn).sub hm).abs.div_const d
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcoeff_cont
    have hbound : ∀ x ∈ Icc 0 ℓ, |iteratedDeriv 2 ψ x| ≤ K * |ψ x| := by
      intro x hx
      have hid : iteratedDeriv 2 ψ x = ((b * ψ x - m x) / d) * ψ x := by
        have hp := hpde x hx
        field_simp
        linarith
      rw [hid, abs_mul, abs_div, abs_of_pos hd]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hKx := hK x hx
      rwa [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos hd] at hKx
    obtain ⟨x₀, hx₀_oo, hx₀_ne⟩ := hx₀
    exact hx₀_ne (eq_zero_of_second_deriv_bound_1D hψ hx₁_cc hzero.symm hderiv0 hbound x₀
      (Ioo_subset_Icc_self hx₀_oo))
  · exact hpos

private lemma picone_1D_eps_ineq {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ ε > 0,
      ((ψ₁ ℓ + ε - (ψ₂ ℓ + ε) ^ 2 / (ψ₁ ℓ + ε)) * deriv ψ₁ ℓ +
        (ψ₂ ℓ + ε - (ψ₁ ℓ + ε) ^ 2 / (ψ₂ ℓ + ε)) * deriv ψ₂ ℓ) -
      ((ψ₁ 0 + ε - (ψ₂ 0 + ε) ^ 2 / (ψ₁ 0 + ε)) * deriv ψ₁ 0 +
        (ψ₂ 0 + ε - (ψ₁ 0 + ε) ^ 2 / (ψ₂ 0 + ε)) * deriv ψ₂ 0) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in Ioc 0 ℓ, b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
      (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε))) ≤
    ∫ x in Ioc 0 ℓ, ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
      ((ψ₁ x + ε) * (ψ₂ x + ε))) := by
  have hψ₁' : ContDiff ℝ 1 (deriv ψ₁) := hψ₁.deriv'
  have hψ₂' : ContDiff ℝ 1 (deriv ψ₂) := hψ₂.deriv'
  let u₁ : ℝ → ℝ := fun x ↦ ψ₁ x + ε
  let u₂ : ℝ → ℝ := fun x ↦ ψ₂ x + ε
  let φ₁ : ℝ → ℝ := fun x ↦ u₁ x - u₂ x ^ 2 / u₁ x
  let φ₂ : ℝ → ℝ := fun x ↦ u₂ x - u₁ x ^ 2 / u₂ x
  have hu_pos : ∀ x ∈ Icc 0 ℓ, 0 < u₁ x ∧ 0 < u₂ x := fun x hx ↦
    ⟨by linarith [(hψ_nonneg x hx).1], by linarith [(hψ_nonneg x hx).2]⟩
  have hφ₁_on : ContinuousOn φ₁ (Icc 0 ℓ) :=
    (hψ₁.continuous.continuousOn.add continuousOn_const).sub
      (((hψ₂.continuous.continuousOn.add continuousOn_const).pow 2).div
        (hψ₁.continuous.continuousOn.add continuousOn_const)
        fun x hx ↦ (hu_pos x hx).1.ne')
  have hφ₂_on : ContinuousOn φ₂ (Icc 0 ℓ) :=
    (hψ₂.continuous.continuousOn.add continuousOn_const).sub
      (((hψ₁.continuous.continuousOn.add continuousOn_const).pow 2).div
        (hψ₂.continuous.continuousOn.add continuousOn_const)
        fun x hx ↦ (hu_pos x hx).2.ne')
  have hdφ₁_on : ContinuousOn (deriv φ₁) (Icc 0 ℓ) := by
    have hsub : ContinuousOn (fun x ↦
        deriv ψ₁ x - (2 * u₂ x / u₁ x) * deriv ψ₂ x + (u₂ x ^ 2 / u₁ x ^ 2) * deriv ψ₁ x)
        (Icc 0 ℓ) := by
      refine (hψ₁'.continuous.continuousOn.sub ?_).add ?_
      · exact ((continuousOn_const.mul (hψ₂.continuous.continuousOn.add continuousOn_const)).div
          (hψ₁.continuous.continuousOn.add continuousOn_const)
          fun x hx ↦ (hu_pos x hx).1.ne').mul hψ₂'.continuous.continuousOn
      · exact (((hψ₂.continuous.continuousOn.add continuousOn_const).pow 2).div
          ((hψ₁.continuous.continuousOn.add continuousOn_const).pow 2)
          fun x hx ↦ pow_ne_zero 2 (hu_pos x hx).1.ne').mul hψ₁'.continuous.continuousOn
    refine hsub.congr fun x hx ↦ ?_
    have hg1 : HasGradientAt u₁ (deriv ψ₁ x) x :=
      ((hψ₁.differentiable (by norm_num) x).hasDerivAt.add_const ε).hasGradientAt
    have hg2 : HasGradientAt u₂ (deriv ψ₂ x) x :=
      ((hψ₂.differentiable (by norm_num) x).hasDerivAt.add_const ε).hasGradientAt
    have hgr := (hasGradientAt_sub_sq_div hg1 hg2 (hu_pos x hx).1.ne').gradient
    simpa [φ₁, gradient_eq_deriv', smul_eq_mul] using hgr
  have hdφ₂_on : ContinuousOn (deriv φ₂) (Icc 0 ℓ) := by
    have hsub : ContinuousOn (fun x ↦
        deriv ψ₂ x - (2 * u₁ x / u₂ x) * deriv ψ₁ x + (u₁ x ^ 2 / u₂ x ^ 2) * deriv ψ₂ x)
        (Icc 0 ℓ) := by
      refine (hψ₂'.continuous.continuousOn.sub ?_).add ?_
      · exact ((continuousOn_const.mul (hψ₁.continuous.continuousOn.add continuousOn_const)).div
          (hψ₂.continuous.continuousOn.add continuousOn_const)
          fun x hx ↦ (hu_pos x hx).2.ne').mul hψ₁'.continuous.continuousOn
      · exact (((hψ₁.continuous.continuousOn.add continuousOn_const).pow 2).div
          ((hψ₂.continuous.continuousOn.add continuousOn_const).pow 2)
          fun x hx ↦ pow_ne_zero 2 (hu_pos x hx).2.ne').mul hψ₂'.continuous.continuousOn
    refine hsub.congr fun x hx ↦ ?_
    have hg1 : HasGradientAt u₁ (deriv ψ₁ x) x :=
      ((hψ₁.differentiable (by norm_num) x).hasDerivAt.add_const ε).hasGradientAt
    have hg2 : HasGradientAt u₂ (deriv ψ₂ x) x :=
      ((hψ₂.differentiable (by norm_num) x).hasDerivAt.add_const ε).hasGradientAt
    have hgr := (hasGradientAt_sub_sq_div hg2 hg1 (hu_pos x hx).2.ne').gradient
    simpa [φ₂, gradient_eq_deriv', smul_eq_mul] using hgr
  let F : ℝ → ℝ := fun x ↦ φ₁ x * deriv ψ₁ x + φ₂ x * deriv ψ₂ x
  let F' : ℝ → ℝ := fun x ↦
    (deriv φ₁ x * deriv ψ₁ x + φ₁ x * iteratedDeriv 2 ψ₁ x) +
      (deriv φ₂ x * deriv ψ₂ x + φ₂ x * iteratedDeriv 2 ψ₂ x)
  have hF' : ∀ x ∈ Icc 0 ℓ, HasDerivAt F (F' x) x := by
    intro x hx
    have h1d : DifferentiableAt ℝ φ₁ x := by
      refine DifferentiableAt.sub ((hψ₁.differentiable (by norm_num) x).add_const ε) ?_
      exact ((hψ₂.differentiable (by norm_num) x).add_const ε |>.pow 2).div
        ((hψ₁.differentiable (by norm_num) x).add_const ε) (hu_pos x hx).1.ne'
    have h2d : DifferentiableAt ℝ φ₂ x := by
      refine DifferentiableAt.sub ((hψ₂.differentiable (by norm_num) x).add_const ε) ?_
      exact ((hψ₁.differentiable (by norm_num) x).add_const ε |>.pow 2).div
        ((hψ₂.differentiable (by norm_num) x).add_const ε) (hu_pos x hx).2.ne'
    have hd2_1 : HasDerivAt (deriv ψ₁) (iteratedDeriv 2 ψ₁ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hψ₁'.differentiable (by norm_num) x).hasDerivAt
    have hd2_2 : HasDerivAt (deriv ψ₂) (iteratedDeriv 2 ψ₂ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hψ₂'.differentiable (by norm_num) x).hasDerivAt
    exact (h1d.hasDerivAt.mul hd2_1).add (h2d.hasDerivAt.mul hd2_2)
  have hF'_int : IntervalIntegrable F' volume 0 ℓ := by
    have hc : ContinuousOn F' (Icc 0 ℓ) :=
      ((hdφ₁_on.mul hψ₁'.continuous.continuousOn).add
        (hφ₁_on.mul (hψ₁.continuous_iteratedDeriv 2 (by norm_num)).continuousOn)).add
        ((hdφ₂_on.mul hψ₂'.continuous.continuousOn).add
          (hφ₂_on.mul (hψ₂.continuous_iteratedDeriv 2 (by norm_num)).continuousOn))
    exact hc.intervalIntegrable_of_Icc hℓ.le
  have hftc : ∫ x in (0 : ℝ)..ℓ, F' x = F ℓ - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hF' x (Set.uIcc_of_le hℓ.le ▸ hx)) hF'_int
  have hvol_le : ∫ x in Ioc 0 ℓ, d * F' x ≤ 0 := by
    rw [← intervalIntegral.integral_of_le hℓ.le, intervalIntegral.integral_const_mul, hftc]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (hbc ε hε)
  let lhsFn : ℝ → ℝ := fun x ↦
    b * (u₁ x + u₂ x) * (u₁ x - u₂ x) ^ 2 * (1 - ε ^ 2 / (u₁ x * u₂ x))
  let rhsFn : ℝ → ℝ := fun x ↦
    ε * m x * ((u₁ x + u₂ x) * (u₁ x - u₂ x) ^ 2 / (u₁ x * u₂ x))
  have hlhs_on : ContinuousOn lhsFn (Icc 0 ℓ) :=
    ((continuousOn_const.mul ((hψ₁.continuous.continuousOn.add continuousOn_const).add
      (hψ₂.continuous.continuousOn.add continuousOn_const))).mul
      (((hψ₁.continuous.continuousOn.add continuousOn_const).sub
      (hψ₂.continuous.continuousOn.add continuousOn_const)).pow 2)).mul
      (continuousOn_const.sub (continuousOn_const.div
        ((hψ₁.continuous.continuousOn.add continuousOn_const).mul
          (hψ₂.continuous.continuousOn.add continuousOn_const))
        fun x hx ↦ mul_ne_zero (hu_pos x hx).1.ne' (hu_pos x hx).2.ne'))
  have hrhs_on : ContinuousOn rhsFn (Icc 0 ℓ) :=
    (continuousOn_const.mul hm).mul
      ((((hψ₁.continuous.continuousOn.add continuousOn_const).add
        (hψ₂.continuous.continuousOn.add continuousOn_const)).mul
        (((hψ₁.continuous.continuousOn.add continuousOn_const).sub
        (hψ₂.continuous.continuousOn.add continuousOn_const)).pow 2)).div
        ((hψ₁.continuous.continuousOn.add continuousOn_const).mul
          (hψ₂.continuous.continuousOn.add continuousOn_const))
        fun x hx ↦ mul_ne_zero (hu_pos x hx).1.ne' (hu_pos x hx).2.ne')
  have hlhs_int : IntegrableOn lhsFn (Ioc 0 ℓ) volume :=
    (hlhs_on.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hrhs_int : IntegrableOn rhsFn (Ioc 0 ℓ) volume :=
    (hrhs_on.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hF'_int_oc : IntegrableOn (fun x ↦ d * F' x) (Ioc 0 ℓ) volume :=
    (hF'_int.const_mul d).1
  have hpt_le : ∀ x ∈ Ioc 0 ℓ, lhsFn x - rhsFn x ≤ d * F' x := by
    intro x hx
    have hx_cc : x ∈ Icc 0 ℓ := Ioc_subset_Icc_self hx
    obtain ⟨-, -, hpic⟩ := picone_identity_general hψ₁.contDiffAt hψ₂.contDiffAt ε
      (hu_pos x hx_cc).1.ne' (hu_pos x hx_cc).2.ne'
    have hpic_nn : 0 ≤ deriv φ₁ x * deriv ψ₁ x + deriv φ₂ x * deriv ψ₂ x := by
      have h1 : ⟪∇ ψ₁ x, ∇ φ₁ x⟫_ℝ + ⟪∇ ψ₂ x, ∇ φ₂ x⟫_ℝ =
          deriv φ₁ x * deriv ψ₁ x + deriv φ₂ x * deriv ψ₂ x := by
        simp only [RCLike.inner_apply, conj_trivial, gradient_eq_deriv']
      rw [← h1, hpic]
      positivity
    have hreact : φ₁ x * (-d * iteratedDeriv 2 ψ₁ x) + φ₂ x * (-d * iteratedDeriv 2 ψ₂ x) =
        rhsFn x - lhsFn x := by
      rw [hpde₁ x hx_cc, hpde₂ x hx_cc]
      have halg := picone_reaction_identity (ψ₁ x) (ψ₂ x) ε (m x) b
        (hu_pos x hx_cc).1.ne' (hu_pos x hx_cc).2.ne'
      dsimp only [φ₁, φ₂, u₁, u₂, lhsFn, rhsFn] at halg ⊢
      linarith
    have hd_eq : d * F' x =
        d * (deriv φ₁ x * deriv ψ₁ x + deriv φ₂ x * deriv ψ₂ x) -
          (φ₁ x * (-d * iteratedDeriv 2 ψ₁ x) + φ₂ x * (-d * iteratedDeriv 2 ψ₂ x)) := by
      dsimp [F']
      ring
    rw [hd_eq, hreact]
    nlinarith [mul_nonneg hd.le hpic_nn]
  have hsub_le : (∫ x in Ioc 0 ℓ, lhsFn x) - (∫ x in Ioc 0 ℓ, rhsFn x) ≤ 0 := by
    rw [← integral_sub hlhs_int hrhs_int]
    exact (setIntegral_mono_on (hlhs_int.sub hrhs_int) hF'_int_oc
      measurableSet_Ioc hpt_le).trans hvol_le
  linarith

private lemma unique_pos_logistic_1D_core {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : 0 < b)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hψ_pos : ∀ x ∈ Ioo 0 ℓ, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ ε > 0,
      ((ψ₁ ℓ + ε - (ψ₂ ℓ + ε) ^ 2 / (ψ₁ ℓ + ε)) * deriv ψ₁ ℓ +
        (ψ₂ ℓ + ε - (ψ₁ ℓ + ε) ^ 2 / (ψ₂ ℓ + ε)) * deriv ψ₂ ℓ) -
      ((ψ₁ 0 + ε - (ψ₂ 0 + ε) ^ 2 / (ψ₁ 0 + ε)) * deriv ψ₁ 0 +
        (ψ₂ 0 + ε - (ψ₁ 0 + ε) ^ 2 / (ψ₂ 0 + ε)) * deriv ψ₂ 0) ≤ 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  have h_eps_ineq : ∀ ε > 0,
      ∫ x in Ioc 0 ℓ, b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
        (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε))) ≤
      ∫ x in Ioc 0 ℓ, ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
        ((ψ₁ x + ε) * (ψ₂ x + ε))) :=
    fun _ hε ↦ picone_1D_eps_ineq hℓ hd hm hψ₁ hψ₂ hψ_nonneg hpde₁ hpde₂ hbc hε
  have h_ae_oo : ∀ᵐ x ∂(volume.restrict (Ioc 0 ℓ)), x ∈ Ioo 0 ℓ := by
    have hdiff : Ioc 0 ℓ \ Ioo 0 ℓ = {ℓ} := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hx0, hxℓ⟩, h⟩
        exact le_antisymm hxℓ (not_lt.mp fun hlt ↦ h ⟨hx0, hlt⟩)
      · rintro rfl
        exact ⟨⟨hℓ, le_rfl⟩, fun ⟨_, hlt⟩ ↦ hlt.ne rfl⟩
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {x | x ∉ Ioo 0 ℓ} ∩ Ioc 0 ℓ ⊆ {ℓ} := by
      intro x ⟨hx1, hx2⟩
      rw [← hdiff]
      exact ⟨hx2, hx1⟩
    exact measure_mono_null hsub (@measure_singleton ℝ _ volume _ ℓ)
  have hboundF : Integrable (fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2)
      (volume.restrict (Ioc 0 ℓ)) := by
    have hc : Continuous fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2 :=
      (continuous_const.mul ((hψ₁.continuous.add hψ₂.continuous).add continuous_const)).mul
        ((hψ₁.continuous.sub hψ₂.continuous).pow 2)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hboundG : Integrable (fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2)
      (volume.restrict (Ioc 0 ℓ)) := by
    have hc : ContinuousOn (fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2) (Icc 0 ℓ) :=
      (continuousOn_const.mul hm.norm).mul
        ((hψ₁.continuous.continuousOn.sub hψ₂.continuous.continuousOn).pow 2)
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg_oc_le : ∫ x in Ioc 0 ℓ, (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2 ≤ 0 :=
    picone_dominated_convergence_le_zero (volume.restrict (Ioc 0 ℓ)) hb
      hψ₁.continuous.aestronglyMeasurable hψ₂.continuous.aestronglyMeasurable
      ((hm.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        hψ_nonneg x (Ioc_subset_Icc_self hx))
      (h_ae_oo.mono fun x hx ↦ hψ_pos x hx)
      hboundF hboundG h_eps_ineq
  let g : ℝ → ℝ := fun x ↦ (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2
  have hg_cont : Continuous g :=
    (hψ₁.continuous.add hψ₂.continuous).mul ((hψ₁.continuous.sub hψ₂.continuous).pow 2)
  have hg_int_oc : IntegrableOn g (Ioc 0 ℓ) volume :=
    (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg_oo_le : ∫ x in Ioo 0 ℓ, g x ≤ 0 := by
    have hnn_oc : ∀ x ∈ Ioc 0 ℓ, 0 ≤ g x := fun x hx ↦
      mul_nonneg (by linarith [(hψ_nonneg x (Ioc_subset_Icc_self hx)).1,
        (hψ_nonneg x (Ioc_subset_Icc_self hx)).2]) (sq_nonneg _)
    exact (setIntegral_mono_set hg_int_oc (ae_restrict_of_forall_mem measurableSet_Ioc hnn_oc)
      Ioo_subset_Ioc_self.eventuallySubset).trans hg_oc_le
  have hg_oo_int : IntegrableOn g (Ioo 0 ℓ) volume :=
    hg_int_oc.mono_set Ioo_subset_Ioc_self
  have hg_oo_ge : 0 ≤ ∫ x in Ioo 0 ℓ, g x :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (by linarith [(hψ_pos x hx).1, (hψ_pos x hx).2]) (sq_nonneg _)
  have hg_oo_ae : g =ᵐ[volume.restrict (Ioo 0 ℓ)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (by linarith [(hψ_pos x hx).1, (hψ_pos x hx).2]) (sq_nonneg _))
      hg_oo_int).mp (le_antisymm hg_oo_le hg_oo_ge)
  have hg_oo_zero : ∀ x ∈ Ioo 0 ℓ, g x = 0 :=
    Measure.eqOn_open_of_ae_eq hg_oo_ae isOpen_Ioo hg_cont.continuousOn continuousOn_const
  have heq_oo : EqOn ψ₁ ψ₂ (Ioo 0 ℓ) := by
    intro x hx
    rcases mul_eq_zero.mp (hg_oo_zero x hx) with hsum | hdiff
    · linarith [(hψ_pos x hx).1, (hψ_pos x hx).2]
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have heq_cl : EqOn ψ₁ ψ₂ (closure (Ioo 0 ℓ)) :=
    heq_oo.closure hψ₁.continuous hψ₂.continuous
  rw [closure_Ioo hℓ.ne] at heq_cl
  exact heq_cl

/-- **Uniqueness of nontrivial nonnegative 1D logistic Dirichlet solutions.** On $[0, \ell]$
($\ell > 0$) with $d > 0$, $b > 0$, and $m \in C([0, \ell])$, any two nontrivial nonnegative $C^2$
solutions $\psi_1, \psi_2$ of $-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ with
$\psi_i(0) = \psi_i(\ell) = 0$ coincide on $[0, \ell]$. -/
theorem unique_nonneg_dirichlet_logistic_1D {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : 0 < b)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₁ x) (hψ₂_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₂ x)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : ψ₁ 0 = 0 ∧ ψ₁ ℓ = 0) (hbc₂ : ψ₂ 0 = 0 ∧ ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  have hpos1 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₁ hψ₁_nonneg hpde₁ hψ₁_ne
  have hpos2 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₂ hψ₂_nonneg hpde₂ hψ₂_ne
  refine unique_pos_logistic_1D_core hℓ hd hb hm hψ₁ hψ₂
    (fun x hx ↦ ⟨hψ₁_nonneg x hx, hψ₂_nonneg x hx⟩) (fun x hx ↦ ⟨hpos1 x hx, hpos2 x hx⟩)
    hpde₁ hpde₂ fun ε hε ↦ ?_
  rw [hbc₁.1, hbc₁.2, hbc₂.1, hbc₂.2]
  have h0 : (0 + ε - (0 + ε) ^ 2 / (0 + ε)) = 0 := by field_simp; ring
  rw [h0]
  simp

/-- **Uniqueness of nontrivial nonnegative 1D logistic Neumann solutions.** On $[0, \ell]$
($\ell > 0$) with $d > 0$, $b > 0$, and $m \in C([0, \ell])$, any two nontrivial nonnegative $C^2$
solutions $\psi_1, \psi_2$ of $-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ with
$\psi_i'(0) = \psi_i'(\ell) = 0$ coincide on $[0, \ell]$. -/
theorem unique_nonneg_neumann_logistic_1D {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : 0 < b)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₁ x) (hψ₂_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₂ x)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : deriv ψ₁ 0 = 0 ∧ deriv ψ₁ ℓ = 0) (hbc₂ : deriv ψ₂ 0 = 0 ∧ deriv ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  have hpos1 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₁ hψ₁_nonneg hpde₁ hψ₁_ne
  have hpos2 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₂ hψ₂_nonneg hpde₂ hψ₂_ne
  refine unique_pos_logistic_1D_core hℓ hd hb hm hψ₁ hψ₂
    (fun x hx ↦ ⟨hψ₁_nonneg x hx, hψ₂_nonneg x hx⟩) (fun x hx ↦ ⟨hpos1 x hx, hpos2 x hx⟩)
    hpde₁ hpde₂ fun ε _ ↦ ?_
  rw [hbc₁.1, hbc₁.2, hbc₂.1, hbc₂.2]
  simp

/-- **Uniqueness of nontrivial nonnegative 1D logistic Robin solutions.** On $[0, \ell]$
($\ell > 0$) with $d > 0$, $b > 0$, $\sigma > 0$, and $m \in C([0, \ell])$, any two nontrivial
nonnegative $C^2$ solutions $\psi_1, \psi_2$ of $-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ satisfying
$\psi_i(0) - \sigma\psi_i'(0) = 0$ and $\psi_i(\ell) + \sigma\psi_i'(\ell) = 0$ coincide on
$[0, \ell]$. -/
theorem unique_nonneg_robin_logistic_1D {ℓ d b σ : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : 0 < b)
    (hσ : 0 < σ) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₁ x) (hψ₂_nonneg : ∀ x ∈ Icc 0 ℓ, 0 ≤ ψ₂ x)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : ψ₁ 0 - σ * deriv ψ₁ 0 = 0 ∧ ψ₁ ℓ + σ * deriv ψ₁ ℓ = 0)
    (hbc₂ : ψ₂ 0 - σ * deriv ψ₂ 0 = 0 ∧ ψ₂ ℓ + σ * deriv ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  have hpos1 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₁ hψ₁_nonneg hpde₁ hψ₁_ne
  have hpos2 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₂ hψ₂_nonneg hpde₂ hψ₂_ne
  refine unique_pos_logistic_1D_core hℓ hd hb hm hψ₁ hψ₂
    (fun x hx ↦ ⟨hψ₁_nonneg x hx, hψ₂_nonneg x hx⟩) (fun x hx ↦ ⟨hpos1 x hx, hpos2 x hx⟩)
    hpde₁ hpde₂ fun ε hε ↦ ?_
  have hR : ((ψ₁ ℓ + ε - (ψ₂ ℓ + ε) ^ 2 / (ψ₁ ℓ + ε)) * deriv ψ₁ ℓ +
      (ψ₂ ℓ + ε - (ψ₁ ℓ + ε) ^ 2 / (ψ₂ ℓ + ε)) * deriv ψ₂ ℓ) ≤ 0 :=
    picone_robin_boundary_nonpos (hψ₁_nonneg ℓ (right_mem_Icc.mpr hℓ.le))
      (hψ₂_nonneg ℓ (right_mem_Icc.mpr hℓ.le)) hε hσ hbc₁.2 hbc₂.2
  have hL : -((ψ₁ 0 + ε - (ψ₂ 0 + ε) ^ 2 / (ψ₁ 0 + ε)) * deriv ψ₁ 0 +
      (ψ₂ 0 + ε - (ψ₁ 0 + ε) ^ 2 / (ψ₂ 0 + ε)) * deriv ψ₂ 0) ≤ 0 := by
    have h01 : ψ₁ 0 + σ * (-deriv ψ₁ 0) = 0 := by linarith [hbc₁.1]
    have h02 : ψ₂ 0 + σ * (-deriv ψ₂ 0) = 0 := by linarith [hbc₂.1]
    have hrb := picone_robin_boundary_nonpos (hψ₁_nonneg 0 (left_mem_Icc.mpr hℓ.le))
      (hψ₂_nonneg 0 (left_mem_Icc.mpr hℓ.le)) hε hσ h01 h02
    dsimp only at hrb
    linarith
  linarith

private lemma eq_of_periodic_eqOn_Icc {f₁ f₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf₁ : Function.Periodic f₁ T) (hf₂ : Function.Periodic f₂ T)
    (heq : EqOn f₁ f₂ (Icc 0 T)) : ∀ x : ℝ, f₁ x = f₂ x := fun x ↦ by
  set k : ℤ := ⌊x / T⌋
  have hk1 : (k : ℝ) * T ≤ x := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
  have hk2 : x < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
  have hmem : x - (k : ℝ) * T ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  rw [← hf₁.sub_int_mul_eq k, ← hf₂.sub_int_mul_eq k]
  exact heq hmem

private lemma exists_mem_Ioo_ne_zero_of_periodic {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hψ_cont : Continuous ψ) (hper : Function.Periodic ψ T)
    (hx₀ : ∃ x₀ : ℝ, ψ x₀ ≠ 0) : ∃ x₁ ∈ Ioo 0 T, ψ x₁ ≠ 0 := by
  by_contra! h
  have hIcc : EqOn ψ (fun _ ↦ 0) (Icc 0 T) := by
    rw [← closure_Ioo hT.ne]
    exact EqOn.closure h hψ_cont continuous_const
  obtain ⟨x₀, hx₀_ne⟩ := hx₀
  exact hx₀_ne (eq_of_periodic_eqOn_Icc hT hper (fun _ ↦ rfl) hIcc x₀)

/-- **Uniqueness of nontrivial nonnegative $T$-periodic logistic solutions.** On the periodic
circle $\mathbb{R}/T\mathbb{Z}$ ($T > 0$) with $d > 0$, $b > 0$, and $m \in C([0, T])$, any two
nontrivial nonnegative $C^2$ $T$-periodic solutions $\psi_1, \psi_2$ of
$-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ coincide everywhere on $\mathbb{R}$. -/
theorem unique_nonneg_periodic_logistic_1D {T d b : ℝ} (hT : 0 < T) (hd : 0 < d) (hb : 0 < b)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hper₁ : Function.Periodic ψ₁ T) (hper₂ : Function.Periodic ψ₂ T)
    (hψ₁_nonneg : ∀ x : ℝ, 0 ≤ ψ₁ x) (hψ₂_nonneg : ∀ x : ℝ, 0 ≤ ψ₂ x)
    (hψ₁_ne : ∃ x₀ : ℝ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ : ℝ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x : ℝ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x : ℝ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2) :
    ∀ x : ℝ, ψ₁ x = ψ₂ x := by
  have hne1 := exists_mem_Ioo_ne_zero_of_periodic hT hψ₁.continuous hper₁ hψ₁_ne
  have hne2 := exists_mem_Ioo_ne_zero_of_periodic hT hψ₂.continuous hper₂ hψ₂_ne
  have hpos1 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₁
    (fun x _ ↦ hψ₁_nonneg x) (fun x _ ↦ hpde₁ x) hne1
  have hpos2 := pos_of_nonneg_ne_zero_logistic_1D hd hm hψ₂
    (fun x _ ↦ hψ₂_nonneg x) (fun x _ ↦ hpde₂ x) hne2
  have hIcc : EqOn ψ₁ ψ₂ (Icc 0 T) := by
    refine unique_pos_logistic_1D_core hT hd hb hm hψ₁ hψ₂
      (fun x _ ↦ ⟨hψ₁_nonneg x, hψ₂_nonneg x⟩) (fun x hx ↦ ⟨hpos1 x hx, hpos2 x hx⟩)
      (fun x _ ↦ hpde₁ x) (fun x _ ↦ hpde₂ x) fun ε _ ↦ ?_
    have h1T : ψ₁ T = ψ₁ 0 := hper₁.eq
    have h2T : ψ₂ T = ψ₂ 0 := hper₂.eq
    have hd1T : deriv ψ₁ T = deriv ψ₁ 0 := hper₁.deriv.eq
    have hd2T : deriv ψ₂ T = deriv ψ₂ 0 := hper₂.deriv.eq
    rw [h1T, h2T, hd1T, hd2T, sub_self]
  exact eq_of_periodic_eqOn_Icc hT hper₁ hper₂ hIcc

private lemma neg_logistic_pde_on {s : Set ℝ} {ψ m : ℝ → ℝ} {d b : ℝ}
    (hpde : ∀ x ∈ s, -d * iteratedDeriv 2 ψ x = m x * ψ x - b * ψ x ^ 2) :
    ∀ x ∈ s, -d * iteratedDeriv 2 (-ψ) x = m x * (-ψ) x - (-b) * (-ψ) x ^ 2 := by
  intro x hx
  have h2 : iteratedDeriv 2 (-ψ) x = -iteratedDeriv 2 ψ x := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hd : deriv (-ψ) = -deriv ψ := funext fun _ ↦ deriv.neg
    rw [hd, deriv.neg]
  simp only [Pi.neg_apply, h2]
  linarith [hpde x hx]

/-- **Uniqueness of nontrivial nonpositive 1D logistic Dirichlet solutions ($b < 0$).** By
negation symmetry $\psi \mapsto -\psi$, any two nontrivial nonpositive $C^2$ solutions on
$[0, \ell]$ with $b < 0$ and $\psi_i(0) = \psi_i(\ell) = 0$ coincide on $[0, \ell]$. -/
theorem unique_nonpos_dirichlet_logistic_1D {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : b < 0)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₁ x ≤ 0) (hψ₂_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₂ x ≤ 0)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : ψ₁ 0 = 0 ∧ ψ₁ ℓ = 0) (hbc₂ : ψ₂ 0 = 0 ∧ ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  obtain ⟨x₁, hx₁, hne1⟩ := hψ₁_ne
  obtain ⟨x₂, hx₂, hne2⟩ := hψ₂_ne
  have hneg := unique_nonneg_dirichlet_logistic_1D hℓ hd (neg_pos.mpr hb) hm
    hψ₁.neg hψ₂.neg (fun x hx ↦ neg_nonneg.mpr (hψ₁_nonpos x hx))
    (fun x hx ↦ neg_nonneg.mpr (hψ₂_nonpos x hx))
    ⟨x₁, hx₁, neg_ne_zero.mpr hne1⟩ ⟨x₂, hx₂, neg_ne_zero.mpr hne2⟩
    (neg_logistic_pde_on hpde₁) (neg_logistic_pde_on hpde₂)
    ⟨by simp [hbc₁.1], by simp [hbc₁.2]⟩ ⟨by simp [hbc₂.1], by simp [hbc₂.2]⟩
  intro x hx
  exact neg_inj.mp (hneg x hx)

/-- **Uniqueness of nontrivial nonpositive 1D logistic Neumann solutions ($b < 0$).** On
$[0, \ell]$ ($\ell > 0$) with $d > 0$, $b < 0$, and $m \in C([0, \ell])$, any two nontrivial
nonpositive $C^2$ solutions of $-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ with
$\psi_i'(0) = \psi_i'(\ell) = 0$ coincide on $[0, \ell]$. -/
theorem unique_nonpos_neumann_logistic_1D {ℓ d b : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : b < 0)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₁ x ≤ 0) (hψ₂_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₂ x ≤ 0)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : deriv ψ₁ 0 = 0 ∧ deriv ψ₁ ℓ = 0) (hbc₂ : deriv ψ₂ 0 = 0 ∧ deriv ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  obtain ⟨x₁, hx₁, hne1⟩ := hψ₁_ne
  obtain ⟨x₂, hx₂, hne2⟩ := hψ₂_ne
  have hneg := unique_nonneg_neumann_logistic_1D hℓ hd (neg_pos.mpr hb) hm
    hψ₁.neg hψ₂.neg (fun x hx ↦ neg_nonneg.mpr (hψ₁_nonpos x hx))
    (fun x hx ↦ neg_nonneg.mpr (hψ₂_nonpos x hx))
    ⟨x₁, hx₁, neg_ne_zero.mpr hne1⟩ ⟨x₂, hx₂, neg_ne_zero.mpr hne2⟩
    (neg_logistic_pde_on hpde₁) (neg_logistic_pde_on hpde₂)
    ⟨show deriv (fun x ↦ -ψ₁ x) 0 = 0 by
        change deriv (-ψ₁) 0 = 0; rw [deriv.neg, hbc₁.1, neg_zero],
      show deriv (fun x ↦ -ψ₁ x) ℓ = 0 by
        change deriv (-ψ₁) ℓ = 0; rw [deriv.neg, hbc₁.2, neg_zero]⟩
    ⟨show deriv (fun x ↦ -ψ₂ x) 0 = 0 by
        change deriv (-ψ₂) 0 = 0; rw [deriv.neg, hbc₂.1, neg_zero],
      show deriv (fun x ↦ -ψ₂ x) ℓ = 0 by
        change deriv (-ψ₂) ℓ = 0; rw [deriv.neg, hbc₂.2, neg_zero]⟩
  intro x hx
  exact neg_inj.mp (hneg x hx)

/-- **Uniqueness of nontrivial nonpositive 1D logistic Robin solutions ($b < 0$).** On
$[0, \ell]$ ($\ell > 0$) with $d > 0$, $b < 0$, $\sigma > 0$, and $m \in C([0, \ell])$, any two
nontrivial nonpositive $C^2$ solutions of $-d\psi_i'' = m(x)\psi_i - b\psi_i^2$ satisfying
$\psi_i(0) - \sigma\psi_i'(0) = 0$ and $\psi_i(\ell) + \sigma\psi_i'(\ell) = 0$ coincide on
$[0, \ell]$. -/
theorem unique_nonpos_robin_logistic_1D {ℓ d b σ : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hb : b < 0)
    (hσ : 0 < σ) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 ℓ))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ₁_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₁ x ≤ 0) (hψ₂_nonpos : ∀ x ∈ Icc 0 ℓ, ψ₂ x ≤ 0)
    (hψ₁_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ ∈ Ioo 0 ℓ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ Icc 0 ℓ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc₁ : ψ₁ 0 - σ * deriv ψ₁ 0 = 0 ∧ ψ₁ ℓ + σ * deriv ψ₁ ℓ = 0)
    (hbc₂ : ψ₂ 0 - σ * deriv ψ₂ 0 = 0 ∧ ψ₂ ℓ + σ * deriv ψ₂ ℓ = 0) :
    ∀ x ∈ Icc 0 ℓ, ψ₁ x = ψ₂ x := by
  obtain ⟨x₁, hx₁, hne1⟩ := hψ₁_ne
  obtain ⟨x₂, hx₂, hne2⟩ := hψ₂_ne
  have hneg := unique_nonneg_robin_logistic_1D hℓ hd (neg_pos.mpr hb) hσ hm
    hψ₁.neg hψ₂.neg (fun x hx ↦ neg_nonneg.mpr (hψ₁_nonpos x hx))
    (fun x hx ↦ neg_nonneg.mpr (hψ₂_nonpos x hx))
    ⟨x₁, hx₁, neg_ne_zero.mpr hne1⟩ ⟨x₂, hx₂, neg_ne_zero.mpr hne2⟩
    (neg_logistic_pde_on hpde₁) (neg_logistic_pde_on hpde₂)
    ⟨by change -ψ₁ 0 - σ * deriv (-ψ₁) 0 = 0; rw [deriv.neg]; linarith [hbc₁.1],
      by change -ψ₁ ℓ + σ * deriv (-ψ₁) ℓ = 0; rw [deriv.neg]; linarith [hbc₁.2]⟩
    ⟨by change -ψ₂ 0 - σ * deriv (-ψ₂) 0 = 0; rw [deriv.neg]; linarith [hbc₂.1],
      by change -ψ₂ ℓ + σ * deriv (-ψ₂) ℓ = 0; rw [deriv.neg]; linarith [hbc₂.2]⟩
  intro x hx
  exact neg_inj.mp (hneg x hx)

/-- **Uniqueness of nontrivial nonpositive $T$-periodic logistic solutions ($b < 0$).** On the
periodic circle $\mathbb{R}/T\mathbb{Z}$ ($T > 0$) with $d > 0$, $b < 0$, and $m \in C([0, T])$,
any two nontrivial nonpositive $C^2$ $T$-periodic solutions of $-d\psi_i'' = m(x)\psi_i -
b\psi_i^2$ coincide everywhere on $\mathbb{R}$. -/
theorem unique_nonpos_periodic_logistic_1D {T d b : ℝ} (hT : 0 < T) (hd : 0 < d) (hb : b < 0)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T))
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hper₁ : Function.Periodic ψ₁ T) (hper₂ : Function.Periodic ψ₂ T)
    (hψ₁_nonpos : ∀ x : ℝ, ψ₁ x ≤ 0) (hψ₂_nonpos : ∀ x : ℝ, ψ₂ x ≤ 0)
    (hψ₁_ne : ∃ x₀ : ℝ, ψ₁ x₀ ≠ 0) (hψ₂_ne : ∃ x₀ : ℝ, ψ₂ x₀ ≠ 0)
    (hpde₁ : ∀ x : ℝ, -d * iteratedDeriv 2 ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x : ℝ, -d * iteratedDeriv 2 ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2) :
    ∀ x : ℝ, ψ₁ x = ψ₂ x := by
  obtain ⟨x₁, hne1⟩ := hψ₁_ne
  obtain ⟨x₂, hne2⟩ := hψ₂_ne
  have hneg := unique_nonneg_periodic_logistic_1D hT hd (neg_pos.mpr hb) hm
    hψ₁.neg hψ₂.neg (fun x ↦ by simp [hper₁ x]) (fun x ↦ by simp [hper₂ x])
    (fun x ↦ neg_nonneg.mpr (hψ₁_nonpos x)) (fun x ↦ neg_nonneg.mpr (hψ₂_nonpos x))
    ⟨x₁, neg_ne_zero.mpr hne1⟩ ⟨x₂, neg_ne_zero.mpr hne2⟩
    (fun x ↦ neg_logistic_pde_on (fun y _ ↦ hpde₁ y) x (mem_univ x))
    (fun x ↦ neg_logistic_pde_on (fun y _ ↦ hpde₂ y) x (mem_univ x))
  intro x
  exact neg_inj.mp (hneg x)

/-- **Characterization of constant steady states.** For constant growth rate $m(x) \equiv a$ and
diffusion coefficient $d$, a constant function $x \mapsto C$ solves $-d\psi'' = a\psi - b\psi^2$
if and only if $C = 0$ or $b C = a$. -/
theorem const_logistic_steady_state_iff (d a b C : ℝ) :
    (∀ x : ℝ, -d * iteratedDeriv 2 (fun _ : ℝ ↦ C) x = a * C - b * C ^ 2) ↔
      C = 0 ∨ b * C = a := by
  have hzero : ∀ x : ℝ, iteratedDeriv 2 (fun _ : ℝ ↦ C) x = 0 := fun x ↦ by
    simp [iteratedDeriv_succ]
  simp_rw [hzero, mul_zero]
  constructor
  · intro h
    have hfac : C * (a - b * C) = 0 := by linarith [h 0]
    rcases mul_eq_zero.mp hfac with hC | hab
    · exact Or.inl hC
    · exact Or.inr (sub_eq_zero.mp hab).symm
  · rintro (rfl | rfl) _ <;> ring

end OneDimUniqueness

/-! ### Section 2: Sign-Changing Periodic Solution and Non-Uniqueness for `-ψ'' = ψ - ψ²` -/

section SignChangingPeriodic

private lemma exists_first_nonpos_velocity {ψ v : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hv_cont : Continuous v) (hv0 : v 0 = 1 / 2) (hψ0 : ψ 0 = 0)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (v t) t)
    (hv_deriv : ∀ t : ℝ, HasDerivAt v (ψ t ^ 2 - ψ t) t)
    (hψ_lt : ∀ t : ℝ, ψ t < 5 / 6) :
    ∃ tmax : ℝ, 0 < tmax ∧ v tmax = 0 ∧
      (∀ t ∈ Ico 0 tmax, 0 < v t) ∧ 0 < ψ tmax := by
  have hnot_all : ¬ ∀ t : ℝ, 0 ≤ t → 0 < v t := by
    intro hall
    have hmono : StrictMonoOn ψ (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hψ_cont.continuousOn fun t ht ↦ by
        rw [(hψ_deriv t).deriv]
        exact hall t (interior_subset ht)
    have hψ1_pos : 0 < ψ 1 := by
      rw [← hψ0]
      exact hmono (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1) zero_lt_one
    have hv'_le : ∀ t : ℝ, 1 ≤ t → ψ t ^ 2 - ψ t ≤ -(ψ 1 / 6) := by
      intro t ht
      have hψt_ge : ψ 1 ≤ ψ t :=
        hmono.monotoneOn (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ t) ht
      have hψt_lt : ψ t < 5 / 6 := hψ_lt t
      have h1 : 1 / 6 < 1 - ψ t := by linarith
      nlinarith
    let t_end : ℝ := 1 + 6 * (|v 1| + 1) / ψ 1
    have ht_end_gt : 1 < t_end := by
      have : 0 < 6 * (|v 1| + 1) / ψ 1 := by positivity
      linarith
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope v (fun t ↦ ψ t ^ 2 - ψ t) ht_end_gt
      hv_cont.continuousOn fun t _ ↦ hv_deriv t
    have hvc : ψ c ^ 2 - ψ c ≤ -(ψ 1 / 6) := hv'_le c hc_mem.1.le
    have hv_end_neg : v t_end < 0 := by
      have hslope : v t_end - v 1 = (ψ c ^ 2 - ψ c) * (t_end - 1) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr ht_end_gt.ne')]
      have hprod : (ψ c ^ 2 - ψ c) * (t_end - 1) ≤ -(ψ 1 / 6) * (t_end - 1) :=
        mul_le_mul_of_nonneg_right hvc (by linarith)
      have hcalc : -(ψ 1 / 6) * (t_end - 1) = -(|v 1| + 1) := by
        dsimp [t_end]
        field_simp
        ring
      linarith [le_abs_self (v 1)]
    linarith [hall t_end (by linarith)]
  push Not at hnot_all
  obtain ⟨t_bad, ht_bad_nn, ht_bad_le⟩ := hnot_all
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ v t ≤ 0}
  have hA_ne : A.Nonempty := ⟨t_bad, ht_bad_nn, ht_bad_le⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1⟩
  have hA_closed : IsClosed A := isClosed_Ici.inter (isClosed_Iic.preimage hv_cont)
  set tmax : ℝ := sInf A
  have htmax_mem : tmax ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have htmax_pos : 0 < tmax := by
    refine lt_of_le_of_ne htmax_mem.1 (fun h0 ↦ ?_)
    have hv_le0 := htmax_mem.2
    rw [← h0, hv0] at hv_le0
    norm_num at hv_le0
  have hv_co : ∀ t ∈ Ico 0 tmax, 0 < v t := by
    intro t ht
    by_contra! hle
    exact notMem_of_lt_csInf ht.2 hA_bdd ⟨ht.1, hle⟩
  have hv_zero : v tmax = 0 := by
    refine le_antisymm htmax_mem.2 ?_
    have hne : (𝓝[Ico 0 tmax] tmax).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico htmax_pos.ne]
      exact right_mem_Icc.mpr htmax_pos.le
    have htend : Tendsto v (𝓝[Ico 0 tmax] tmax) (𝓝 (v tmax)) :=
      hv_cont.continuousAt.continuousWithinAt
    exact ge_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hv_co t ht).le)
  have hmono : StrictMonoOn ψ (Icc 0 tmax) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 tmax) hψ_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hψ_deriv t).deriv]
      exact hv_co t ⟨ht.1.le, ht.2⟩
  have hψ_pos : 0 < ψ tmax := by
    rw [← hψ0]
    exact hmono (left_mem_Icc.mpr htmax_pos.le) (right_mem_Icc.mpr htmax_pos.le) htmax_pos
  exact ⟨tmax, htmax_pos, hv_zero, hv_co, hψ_pos⟩

private lemma exists_first_nonneg_velocity_after {ψ v : ℝ → ℝ} {t₁ : ℝ}
    (hψ_cont : Continuous ψ) (hv_cont : Continuous v) (hv1 : v t₁ = -1 / 2) (hψ1 : ψ t₁ = 0)
    (hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (v t) t)
    (hv_deriv : ∀ t : ℝ, HasDerivAt v (ψ t ^ 2 - ψ t) t)
    (hψ_gt : ∀ t : ℝ, -1 / 2 < ψ t) :
    ∃ tmin : ℝ, t₁ < tmin ∧ v tmin = 0 ∧
      (∀ t ∈ Ico t₁ tmin, v t < 0) ∧ ψ tmin < 0 := by
  have hnot_all : ¬ ∀ t : ℝ, t₁ ≤ t → v t < 0 := by
    intro hall
    have hanti : StrictAntiOn ψ (Ici t₁) :=
      strictAntiOn_of_deriv_neg (convex_Ici t₁) hψ_cont.continuousOn fun t ht ↦ by
        rw [(hψ_deriv t).deriv]
        exact hall t (interior_subset ht)
    have hψ_neg : ψ (t₁ + 1) < 0 := by
      rw [← hψ1]
      exact hanti (le_rfl : t₁ ≤ t₁) (by linarith : t₁ ≤ t₁ + 1) (by linarith)
    have hv'_ge : ∀ t : ℝ, t₁ + 1 ≤ t → -ψ (t₁ + 1) ≤ ψ t ^ 2 - ψ t := by
      intro t ht
      have hψt_le : ψ t ≤ ψ (t₁ + 1) :=
        hanti.antitoneOn (by linarith : t₁ ≤ t₁ + 1) (by linarith : t₁ ≤ t) ht
      have hψt_gt : -1 / 2 < ψ t := hψ_gt t
      nlinarith
    set s₁ : ℝ := t₁ + 1
    let t_end : ℝ := s₁ + (|v s₁| + 1) / (-ψ s₁)
    have ht_end_gt : s₁ < t_end := by
      have hden : 0 < -ψ s₁ := neg_pos.mpr hψ_neg
      have hquot : 0 < (|v s₁| + 1) / (-ψ s₁) := by positivity
      dsimp only [t_end]
      linarith
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope v (fun t ↦ ψ t ^ 2 - ψ t) ht_end_gt
      hv_cont.continuousOn fun t _ ↦ hv_deriv t
    have hvc : -ψ s₁ ≤ ψ c ^ 2 - ψ c := hv'_ge c hc_mem.1.le
    have hv_end_pos : 0 < v t_end := by
      have hslope : v t_end - v s₁ = (ψ c ^ 2 - ψ c) * (t_end - s₁) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr ht_end_gt.ne')]
      have hprod : -ψ s₁ * (t_end - s₁) ≤ (ψ c ^ 2 - ψ c) * (t_end - s₁) :=
        mul_le_mul_of_nonneg_right hvc (by linarith)
      have hcalc : -ψ s₁ * (t_end - s₁) = |v s₁| + 1 := by
        dsimp only [t_end]
        rw [add_sub_cancel_left, mul_div_cancel₀ _ (neg_pos.mpr hψ_neg).ne']
      linarith [neg_abs_le (v s₁)]
    linarith [hall t_end (by dsimp only [s₁] at ht_end_gt; linarith)]
  push Not at hnot_all
  obtain ⟨t_bad, ht_bad_ge, ht_bad_ge0⟩ := hnot_all
  let B : Set ℝ := {t : ℝ | t₁ ≤ t ∧ 0 ≤ v t}
  have hB_ne : B.Nonempty := ⟨t_bad, ht_bad_ge, ht_bad_ge0⟩
  have hB_bdd : BddBelow B := ⟨t₁, fun _ ht ↦ ht.1⟩
  have hB_closed : IsClosed B := isClosed_Ici.inter (isClosed_Ici.preimage hv_cont)
  set tmin : ℝ := sInf B
  have htmin_mem : tmin ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  have htmin_gt : t₁ < tmin := by
    refine lt_of_le_of_ne htmin_mem.1 (fun h0 ↦ ?_)
    have hv_ge0 := htmin_mem.2
    rw [← h0, hv1] at hv_ge0
    norm_num at hv_ge0
  have hv_co : ∀ t ∈ Ico t₁ tmin, v t < 0 := by
    intro t ht
    by_contra! hge
    exact notMem_of_lt_csInf ht.2 hB_bdd ⟨ht.1, hge⟩
  have hv_zero : v tmin = 0 := by
    refine le_antisymm ?_ htmin_mem.2
    have hne : (𝓝[Ico t₁ tmin] tmin).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico htmin_gt.ne]
      exact right_mem_Icc.mpr htmin_gt.le
    have htend : Tendsto v (𝓝[Ico t₁ tmin] tmin) (𝓝 (v tmin)) :=
      hv_cont.continuousAt.continuousWithinAt
    exact le_of_tendsto htend
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hv_co t ht).le)
  have hanti : StrictAntiOn ψ (Icc t₁ tmin) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₁ tmin) hψ_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hψ_deriv t).deriv]
      exact hv_co t ⟨ht.1.le, ht.2⟩
  have hψ_neg : ψ tmin < 0 := by
    rw [← hψ1]
    exact hanti (left_mem_Icc.mpr htmin_gt.le) (right_mem_Icc.mpr htmin_gt.le) htmin_gt
  exact ⟨tmin, htmin_gt, hv_zero, hv_co, hψ_neg⟩

private lemma exists_hamiltonian_logistic_orbit :
    ∃ (ψ v : ℝ → ℝ),
      ContDiff ℝ 2 ψ ∧
      Continuous v ∧
      ψ 0 = 0 ∧
      v 0 = 1 / 2 ∧
      (∀ t : ℝ, HasDerivAt ψ (v t) t) ∧
      (∀ t : ℝ, HasDerivAt v (ψ t ^ 2 - ψ t) t) ∧
      (∀ x : ℝ, -iteratedDeriv 2 ψ x = ψ x - ψ x ^ 2) ∧
      (∀ t : ℝ, -1 / 2 < ψ t ∧ ψ t < 5 / 6) ∧
      (∀ tstar : ℝ, v tstar = 0 →
        (∀ t : ℝ, ψ (2 * tstar - t) = ψ t) ∧ (∀ t : ℝ, v (2 * tstar - t) = -v t)) ∧
      (∀ P : ℝ, ψ P = 0 → v P = 1 / 2 → Function.Periodic ψ P) := by
  let K₀ : Set ℝ := Icc (-3 / 4 : ℝ) 1
  let U₀ : Set ℝ := Ioo (-1 : ℝ) (5 / 4)
  have hK₀U₀ : K₀ ⊆ U₀ := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff_eventuallyEq_one isOpen_Ioo hK₀U₀
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (χ p.1 * χ p.2 * p.2, χ p.1 * χ p.2 * (p.1 ^ 2 - p.1))
  have hV_cd : ContDiff ℝ ∞ V :=
    ((hχ_cd.comp contDiff_fst).mul (hχ_cd.comp contDiff_snd) |>.mul contDiff_snd).prodMk
      ((hχ_cd.comp contDiff_fst).mul (hχ_cd.comp contDiff_snd) |>.mul
        ((contDiff_fst.pow 2).sub contDiff_fst))
  have hV_cpt : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (-1 : ℝ) (5 / 4) ×ˢ Icc (-1 : ℝ) (5 / 4)))
      fun p hp ↦ ?_
    rw [Function.mem_support] at hp
    have hχ1 : χ p.1 ≠ 0 := fun h0 ↦ hp (by simp [V, h0])
    have hχ2 : χ p.2 ≠ 0 := fun h0 ↦ hp (by simp [V, h0])
    have hp1 : p.1 ∈ U₀ := hχ_tsupp (subset_tsupport χ hχ1)
    have hp2 : p.2 ∈ U₀ := hχ_tsupp (subset_tsupport χ hχ2)
    exact ⟨⟨hp1.1.le, hp1.2.le⟩, ⟨hp2.1.le, hp2.2.le⟩⟩
  obtain ⟨K_lip, hV_lip⟩ := hV_cd.lipschitzWith_of_hasCompactSupport hV_cpt (by simp)
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution V hV_lip (0, 1 / 2)
  let ψ : ℝ → ℝ := fun t ↦ (γ t).1
  let v : ℝ → ℝ := fun t ↦ (γ t).2
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hV_lip (0, 1 / 2)
  have hψ_cont : Continuous ψ := continuous_fst.comp hγ_cont
  have hv_cont : Continuous v := continuous_snd.comp hγ_cont
  have hψ0 : ψ 0 = 0 := congrArg Prod.fst (ODE.globalSolution_zero V hV_lip (0, 1 / 2))
  have hv0 : v 0 = 1 / 2 := congrArg Prod.snd (ODE.globalSolution_zero V hV_lip (0, 1 / 2))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (V (γ t)) t :=
    ODE.hasDerivAt_globalSolution V hV_lip (0, 1 / 2)
  let H : ℝ × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * p.2 ^ 2 + (1 / 2 : ℝ) * p.1 ^ 2 - (1 / 3 : ℝ) * p.1 ^ 3
  let S₁ : Set ℝ := {t : ℝ | ψ t ∈ K₀ ∧ v t ∈ Icc (-3 / 4 : ℝ) (3 / 4) ∧ H (γ t) = 1 / 8}
  have hS₁_closed : IsClosed S₁ :=
    (isClosed_Icc.preimage hψ_cont).inter
      ((isClosed_Icc.preimage hv_cont).inter
        (isClosed_singleton.preimage (by fun_prop)))
  have hS₁_open : IsOpen S₁ := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    obtain ⟨hψt₀, hvt₀, hHt₀⟩ := ht₀
    have hW_nn : 0 ≤ (1 / 2 : ℝ) * ψ t₀ ^ 2 - (1 / 3 : ℝ) * ψ t₀ ^ 3 := by
      have hle1 : ψ t₀ ≤ 1 := hψt₀.2
      nlinarith [sq_nonneg (ψ t₀)]
    have hv_open : v t₀ ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
      have hv_sq : v t₀ ^ 2 ≤ 1 / 4 := by
        dsimp [H, ψ, v] at hHt₀ hW_nn
        linarith
      constructor <;> nlinarith
    have hψ_open : ψ t₀ ∈ Ioo (-3 / 4 : ℝ) 1 := by
      have hW_le : (1 / 2 : ℝ) * ψ t₀ ^ 2 - (1 / 3 : ℝ) * ψ t₀ ^ 3 ≤ 1 / 8 := by
        dsimp [H, ψ, v] at hHt₀
        nlinarith [sq_nonneg (v t₀)]
      refine ⟨lt_of_le_of_ne hψt₀.1 (fun heq ↦ ?_), lt_of_le_of_ne hψt₀.2 (fun heq ↦ ?_)⟩
      · rw [← heq] at hW_le; norm_num at hW_le
      · rw [heq] at hW_le; norm_num at hW_le
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
      ((isOpen_Ioo.preimage hψ_cont).inter (isOpen_Ioo.preimage hv_cont))
      t₀ ⟨hψ_open, hv_open⟩
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    obtain ⟨hψt_oo, hvt_oo⟩ := hδ_ball ht
    refine ⟨⟨hψt_oo.1.le, hψt_oo.2.le⟩, ⟨hvt_oo.1.le, hvt_oo.2.le⟩, ?_⟩
    have hH_const : ∀ s ∈ ball t₀ δ, HasDerivAt (H ∘ γ) 0 s := by
      intro s hs
      obtain ⟨hψs_oo, hvs_oo⟩ := hδ_ball hs
      have hχ1 : χ (ψ s) = 1 := (hχ_one (ψ s) ⟨hψs_oo.1.le, hψs_oo.2.le⟩).self_of_nhds
      have hχ2 : χ (v s) = 1 :=
        (hχ_one (v s) ⟨hvs_oo.1.le, by linarith [hvs_oo.2]⟩).self_of_nhds
      have hψs_d : HasDerivAt ψ (v s) s := by
        have hd : HasDerivAt ψ (χ (ψ s) * χ (v s) * v s) s :=
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s (hγ_deriv s)
        rwa [hχ1, hχ2, one_mul, one_mul] at hd
      have hvs_d : HasDerivAt v (ψ s ^ 2 - ψ s) s := by
        have hd : HasDerivAt v (χ (ψ s) * χ (v s) * (ψ s ^ 2 - ψ s)) s :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s (hγ_deriv s)
        rwa [hχ1, hχ2, one_mul, one_mul] at hd
      have hHs : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * v r ^ 2 +
          (1 / 2 : ℝ) * ψ r ^ 2 - (1 / 3 : ℝ) * ψ r ^ 3) 0 s := by
        convert (((hvs_d.pow 2).const_mul (1 / 2 : ℝ)).add
          ((hψs_d.pow 2).const_mul (1 / 2 : ℝ))).sub
          ((hψs_d.pow 3).const_mul (1 / 3 : ℝ)) using 1
        ring
      exact hHs
    let a := min t t₀
    let b := max t t₀
    have hsub_ball : Icc a b ⊆ ball t₀ δ :=
      (convex_ball t₀ δ).ordConnected.uIcc_subset ht (mem_ball_self hδ_pos)
    have hH_cont : ContinuousOn (H ∘ γ) (Icc a b) :=
      (by fun_prop : Continuous (H ∘ γ)).continuousOn
    have hmono : MonotoneOn (H ∘ γ) (Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) hH_cont
        (fun s hs ↦
          (hH_const s (hsub_ball (interior_subset hs))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hH_const s (hsub_ball (interior_subset hs))).deriv])
    have hanti : AntitoneOn (H ∘ γ) (Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b) hH_cont
        (fun s hs ↦
          (hH_const s (hsub_ball (interior_subset hs))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by rw [(hH_const s (hsub_ball (interior_subset hs))).deriv])
    have hab : a ≤ b := min_le_max
    have ha_eq_b : (H ∘ γ) a = (H ∘ γ) b :=
      le_antisymm (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
        (hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    have hEq : H (γ t) = H (γ t₀) := by
      rcases le_total t t₀ with hle | hle
      · simpa [a, b, min_eq_left hle, max_eq_right hle] using ha_eq_b
      · simpa [a, b, min_eq_right hle, max_eq_left hle] using ha_eq_b.symm
    exact hEq.trans hHt₀
  have h0_mem : (0 : ℝ) ∈ S₁ := by
    refine ⟨⟨by rw [hψ0]; norm_num, by rw [hψ0]; norm_num⟩,
      ⟨by rw [hv0]; norm_num, by rw [hv0]; norm_num⟩, ?_⟩
    change (1 / 2 : ℝ) * v 0 ^ 2 + (1 / 2 : ℝ) * ψ 0 ^ 2 - (1 / 3 : ℝ) * ψ 0 ^ 3 = 1 / 8
    rw [hψ0, hv0]
    norm_num
  have hS₁_univ : S₁ = univ := IsClopen.eq_univ ⟨hS₁_closed, hS₁_open⟩ ⟨0, h0_mem⟩
  have hinv : ∀ t : ℝ, ψ t ∈ K₀ ∧ v t ∈ Icc (-3 / 4 : ℝ) (3 / 4) ∧ H (γ t) = 1 / 8 := fun t ↦ by
    have ht : t ∈ S₁ := by rw [hS₁_univ]; exact mem_univ t
    exact ht
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (v t) t := by
    intro t
    obtain ⟨hψt, hvt, _⟩ := hinv t
    have hχ1 : χ (ψ t) = 1 := (hχ_one (ψ t) hψt).self_of_nhds
    have hχ2 : χ (v t) = 1 := (hχ_one (v t) ⟨hvt.1, by linarith [hvt.2]⟩).self_of_nhds
    have hd : HasDerivAt ψ (χ (ψ t) * χ (v t) * v t) t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t (hγ_deriv t)
    rwa [hχ1, hχ2, one_mul, one_mul] at hd
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (ψ t ^ 2 - ψ t) t := by
    intro t
    obtain ⟨hψt, hvt, _⟩ := hinv t
    have hχ1 : χ (ψ t) = 1 := (hχ_one (ψ t) hψt).self_of_nhds
    have hχ2 : χ (v t) = 1 := (hχ_one (v t) ⟨hvt.1, by linarith [hvt.2]⟩).self_of_nhds
    have hd : HasDerivAt v (χ (ψ t) * χ (v t) * (ψ t ^ 2 - ψ t)) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t (hγ_deriv t)
    rwa [hχ1, hχ2, one_mul, one_mul] at hd
  have hderiv_ψ : deriv ψ = v := funext fun t ↦ (hψ_deriv t).deriv
  have hderiv_v : deriv v = fun t ↦ ψ t ^ 2 - ψ t := funext fun t ↦ (hv_deriv t).deriv
  have hv_cd1 : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hv_deriv t).differentiableAt,
      hderiv_v ▸ ((hψ_cont.pow 2).sub hψ_cont)⟩
  have hψ_cd2 : ContDiff ℝ 2 ψ := by
    change ContDiff ℝ ((1 : ℕ∞ω) + 1) ψ
    exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hψ_deriv t).differentiableAt,
      by simp, hderiv_ψ ▸ hv_cd1⟩
  have hpde : ∀ x : ℝ, -iteratedDeriv 2 ψ x = ψ x - ψ x ^ 2 := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ψ, (hv_deriv x).deriv]
    ring
  have hbounds : ∀ t : ℝ, -1 / 2 < ψ t ∧ ψ t < 5 / 6 := by
    intro t
    obtain ⟨hψt, _, hHt⟩ := hinv t
    have hW_le : (1 / 2 : ℝ) * ψ t ^ 2 - (1 / 3 : ℝ) * ψ t ^ 3 ≤ 1 / 8 := by
      dsimp [H, ψ, v] at hHt
      nlinarith [sq_nonneg (v t)]
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have hs_nn : 0 ≤ -1 / 2 - ψ t := by linarith
      nlinarith [sq_nonneg (-1 / 2 - ψ t), mul_nonneg (sq_nonneg (-1 / 2 - ψ t)) hs_nn]
    · by_contra! hge
      have hle1 : ψ t ≤ 1 := hψt.2
      have hr_nn : 0 ≤ 1 - ψ t := sub_nonneg.mpr hle1
      nlinarith [sq_nonneg (1 - ψ t), mul_nonneg (sq_nonneg (1 - ψ t)) hr_nn]
  have hreflect : ∀ tstar : ℝ, v tstar = 0 →
      (∀ t : ℝ, ψ (2 * tstar - t) = ψ t) ∧ (∀ t : ℝ, v (2 * tstar - t) = -v t) := by
    intro tstar hvtstar
    let γ_ref : ℝ → ℝ × ℝ := fun t ↦ (ψ (2 * tstar - t), -v (2 * tstar - t))
    have hγ_ref_d : ∀ t : ℝ, HasDerivAt γ_ref (V (γ_ref t)) t := by
      intro t
      set s := 2 * tstar - t
      obtain ⟨hψs, hvs, _⟩ := hinv s
      have hχ1 : χ (ψ s) = 1 := (hχ_one (ψ s) hψs).self_of_nhds
      have hχ2 : χ (-v s) = 1 :=
        (hχ_one (-v s) ⟨by linarith [hvs.2], by linarith [hvs.1]⟩).self_of_nhds
      have h1 : HasDerivAt (fun r : ℝ ↦ ψ (2 * tstar - r)) (-v s) t :=
        (hψ_deriv s).comp_const_sub (2 * tstar) t
      have h2 : HasDerivAt (fun r : ℝ ↦ -v (2 * tstar - r)) (ψ s ^ 2 - ψ s) t :=
        (((hv_deriv s).comp_const_sub (2 * tstar) t).neg).congr_deriv (neg_neg _)
      have hVeq : V (γ_ref t) = (-v s, ψ s ^ 2 - ψ s) := by
        simp [V, γ_ref, s, hχ1, hχ2]
      rw [hVeq]
      exact h1.prodMk h2
    have heq0 : γ_ref tstar = γ tstar := by
      have hts : 2 * tstar - tstar = tstar := by ring
      ext
      · simp [γ_ref, ψ, hts]
      · simp [γ_ref, v, hts, hvtstar]
    have hfun : γ_ref = γ :=
      ODE_solution_unique_univ (v := fun _ y ↦ V y) (s := fun _ ↦ univ) (t₀ := tstar)
        (fun _ ↦ hV_lip.lipschitzOnWith) (fun t ↦ ⟨hγ_ref_d t, mem_univ _⟩)
        (fun t ↦ ⟨hγ_deriv t, mem_univ _⟩) heq0
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hft : (γ_ref t).1 = (γ t).1 := congrArg Prod.fst (congrFun hfun t)
      exact hft
    · have hst : (γ_ref t).2 = (γ t).2 := congrArg Prod.snd (congrFun hfun t)
      exact neg_eq_iff_eq_neg.mp hst
  have hshift_per : ∀ P : ℝ, ψ P = 0 → v P = 1 / 2 → Function.Periodic ψ P := by
    intro P hψP hvP
    let γ_shift : ℝ → ℝ × ℝ := fun t ↦ γ (t + P)
    have hγ_shift_d : ∀ t : ℝ, HasDerivAt γ_shift (V (γ_shift t)) t := fun t ↦
      (hγ_deriv (t + P)).comp_add_const t P
    have heq0 : γ_shift 0 = γ 0 := by
      ext
      · simp [γ_shift, ψ, hψP, hψ0]
      · simp [γ_shift, v, hvP, hv0]
    have hfun : γ_shift = γ :=
      ODE_solution_unique_univ (v := fun _ y ↦ V y) (s := fun _ ↦ univ) (t₀ := 0)
        (fun _ ↦ hV_lip.lipschitzOnWith) (fun t ↦ ⟨hγ_shift_d t, mem_univ _⟩)
        (fun t ↦ ⟨hγ_deriv t, mem_univ _⟩) heq0
    exact fun t ↦ congrArg Prod.fst (congrFun hfun t)
  exact ⟨ψ, v, hψ_cd2, hv_cont, hψ0, hv0, hψ_deriv, hv_deriv, hpde, hbounds, hreflect,
    hshift_per⟩

/-- **Sign-changing periodic solution and non-uniqueness for $-\psi'' = \psi - \psi^2$.**
The autonomous equation $-\psi'' = \psi - \psi^2$ admits a global non-constant $C^2$ periodic
solution $\psi : \mathbb{R} \to \mathbb{R}$ with minimal positive period $P > 0$ such that:
1. $\psi(0) = \psi(P) = 0$ and $\psi$ changes sign on $(0, P)$, yielding a sign-changing
   solution alongside $\psi \equiv 0$ for the homogeneous Dirichlet problem on $[0, P]$;
2. $\psi$ has critical points $0 < t_{\min} < t_{\max}$ with
   $\psi'(t_{\min}) = \psi'(t_{\max}) = 0$ and $\psi(t_{\min}) < 0 < \psi(t_{\max})$, yielding a
   sign-changing solution alongside $\psi \equiv 1$ for the homogeneous Neumann problem on
   $[t_{\min}, t_{\max}]$;
3. the translates $\theta \mapsto \psi(\cdot - \theta)$ form a jointly continuous one-parameter
   family of $P$-periodic solutions that are pairwise distinct for $\theta \in [0, P)$. -/
theorem exists_signChanging_periodic_logistic_solution :
    ∃ (ψ : ℝ → ℝ) (P : ℝ),
      0 < P ∧
      ContDiff ℝ 2 ψ ∧
      (∀ x : ℝ, -iteratedDeriv 2 ψ x = ψ x - ψ x ^ 2) ∧
      Function.Periodic ψ P ∧
      (∀ q : ℝ, 0 < q → Function.Periodic ψ q → P ≤ q) ∧
      (ψ 0 = 0 ∧ ψ P = 0) ∧
      (∃ xp ∈ Ioo 0 P, 0 < ψ xp ∧ deriv ψ xp = 0) ∧
      (∃ xm ∈ Ioo 0 P, ψ xm < 0 ∧ deriv ψ xm = 0) ∧
      (∃ tmin tmax : ℝ, 0 < tmin ∧ tmin < tmax ∧
        deriv ψ tmin = 0 ∧ deriv ψ tmax = 0 ∧ ψ tmin < 0 ∧ 0 < ψ tmax) ∧
      (∀ θ : ℝ, ContDiff ℝ 2 (fun x ↦ ψ (x - θ)) ∧
        Function.Periodic (fun x ↦ ψ (x - θ)) P ∧
        ∀ x : ℝ, -iteratedDeriv 2 (fun y ↦ ψ (y - θ)) x = ψ (x - θ) - ψ (x - θ) ^ 2) ∧
      Continuous (fun p : ℝ × ℝ ↦ ψ (p.2 - p.1)) ∧
      (∀ θ₁ ∈ Ico 0 P, ∀ θ₂ ∈ Ico 0 P, θ₁ ≠ θ₂ →
        (fun x ↦ ψ (x - θ₁)) ≠ (fun x ↦ ψ (x - θ₂))) := by
  obtain ⟨ψ, v, hψ_cd2, hv_cont, hψ0, hv0, hψ_deriv, hv_deriv, hpde, hbounds, hreflect,
    hshift_per⟩ := exists_hamiltonian_logistic_orbit
  have hψ_cont : Continuous ψ := hψ_cd2.continuous
  have hderiv_ψ : deriv ψ = v := funext fun t ↦ (hψ_deriv t).deriv
  obtain ⟨tmax, htmax_pos, hvtmax, hv_pos_co, hψtmax_pos⟩ :=
    exists_first_nonpos_velocity hψ_cont hv_cont hv0 hψ0 hψ_deriv hv_deriv
      (fun t ↦ (hbounds t).2)
  obtain ⟨hψ_ref1, hv_ref1⟩ := hreflect tmax hvtmax
  set t₁ : ℝ := 2 * tmax
  have ht₁_gt : tmax < t₁ := by linarith
  have hψt₁ : ψ t₁ = 0 := by simpa [t₁] using (hψ_ref1 0).trans hψ0
  have hvt₁ : v t₁ = -1 / 2 := by
    have h := hv_ref1 0
    simp only [sub_zero] at h
    rw [h, hv0]
    ring
  have hψ_oo1 : ∀ t ∈ Ioo 0 t₁, 0 < ψ t := by
    intro t ht
    have hmono : StrictMonoOn ψ (Icc 0 tmax) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 tmax) hψ_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv]
        exact hv_pos_co s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt t tmax with hle | hgt
    · rw [← hψ0]
      exact hmono (left_mem_Icc.mpr htmax_pos.le) ⟨ht.1.le, hle⟩ ht.1
    · have hs_oo : 2 * tmax - t ∈ Ioo 0 tmax := ⟨by linarith [ht.2], by linarith⟩
      rw [← hψ_ref1 t, ← hψ0]
      exact hmono (left_mem_Icc.mpr htmax_pos.le) ⟨hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1
  obtain ⟨tmin, htmin_gt, hvtmin, hv_neg_co, hψtmin_neg⟩ :=
    exists_first_nonneg_velocity_after hψ_cont hv_cont hvt₁ hψt₁ hψ_deriv hv_deriv
      (fun t ↦ (hbounds t).1)
  obtain ⟨hψ_ref2, hv_ref2⟩ := hreflect tmin hvtmin
  set P : ℝ := 2 * tmin - t₁
  have hP_gt : tmin < P := by linarith
  have hP_pos : 0 < P := by linarith
  have hψP : ψ P = 0 := (hψ_ref2 t₁).trans hψt₁
  have hvP : v P = 1 / 2 := by
    rw [hv_ref2 t₁, hvt₁]
    ring
  have hψ_oo2 : ∀ t ∈ Ioo t₁ P, ψ t < 0 := by
    intro t ht
    have hanti : StrictAntiOn ψ (Icc t₁ tmin) :=
      strictAntiOn_of_deriv_neg (convex_Icc t₁ tmin) hψ_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv]
        exact hv_neg_co s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt t tmin with hle | hgt
    · rw [← hψt₁]
      exact hanti (left_mem_Icc.mpr htmin_gt.le) ⟨ht.1.le, hle⟩ ht.1
    · have hs_oo : 2 * tmin - t ∈ Ioo t₁ tmin := ⟨by linarith [ht.2], by linarith⟩
      rw [← hψ_ref2 t, ← hψt₁]
      exact hanti (left_mem_Icc.mpr htmin_gt.le) ⟨hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1
  have hper : Function.Periodic ψ P := hshift_per P hψP hvP
  have hmin_per : ∀ q : ℝ, 0 < q → Function.Periodic ψ q → P ≤ q := by
    intro q hq_pos hper_q
    by_contra! hq_lt
    have hψq0 : ψ q = 0 := by simpa using hper_q.eq.trans hψ0
    have hq_eq_t₁ : q = t₁ := by
      rcases lt_trichotomy q t₁ with hlt | rfl | hgt
      · exact absurd hψq0 (hψ_oo1 q ⟨hq_pos, hlt⟩).ne'
      · rfl
      · exact absurd hψq0 (hψ_oo2 q ⟨hgt, hq_lt⟩).ne
    subst hq_eq_t₁
    have hd_eq : deriv ψ t₁ = deriv ψ 0 := by simpa using hper_q.deriv.eq
    rw [hderiv_ψ, hvt₁, hv0] at hd_eq
    norm_num at hd_eq
  refine ⟨ψ, P, hP_pos, hψ_cd2, hpde, hper, hmin_per, ⟨hψ0, hψP⟩,
    ⟨tmax, ⟨htmax_pos, ht₁_gt.trans (htmin_gt.trans hP_gt)⟩, hψtmax_pos,
      by rw [hderiv_ψ, hvtmax]⟩,
    ⟨tmin, ⟨htmax_pos.trans (ht₁_gt.trans htmin_gt), hP_gt⟩, hψtmin_neg,
      by rw [hderiv_ψ, hvtmin]⟩,
    ⟨tmin, tmax + P, htmax_pos.trans (ht₁_gt.trans htmin_gt), by linarith,
      by rw [hderiv_ψ, hvtmin],
      by rw [hper.deriv tmax, hderiv_ψ, hvtmax],
      hψtmin_neg, by simpa using (hper tmax).symm ▸ hψtmax_pos⟩,
    fun θ ↦ ⟨hψ_cd2.comp (contDiff_id.sub contDiff_const), hper.sub_const θ, fun x ↦ ?_⟩,
    hψ_cont.comp (continuous_snd.sub continuous_fst), ?_⟩
  · have hd1 : deriv (fun y ↦ ψ (y - θ)) = fun y ↦ deriv ψ (y - θ) :=
      funext fun y ↦ deriv_comp_sub_const ψ θ y
    have hd2 : iteratedDeriv 2 (fun y ↦ ψ (y - θ)) x = iteratedDeriv 2 ψ (x - θ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_comp_sub_const (deriv ψ) θ x]
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd2]
    exact hpde (x - θ)
  · intro θ₁ hθ₁ θ₂ hθ₂ hne heq
    wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
    · exact this θ₂ hθ₂ θ₁ hθ₁ hne.symm heq.symm (le_of_not_ge hle)
    have hlt : θ₁ < θ₂ := lt_of_le_of_ne hle hne
    have hper_diff : Function.Periodic ψ (θ₂ - θ₁) := by
      intro y
      have h1 := congrFun heq (y + θ₂)
      have h2 : y + θ₂ - θ₁ = y + (θ₂ - θ₁) := by ring
      have h3 : y + θ₂ - θ₂ = y := by ring
      rwa [h2, h3] at h1
    have hP_le := hmin_per (θ₂ - θ₁) (sub_pos.mpr hlt) hper_diff
    linarith [hθ₁.1, hθ₂.2]

/-- **Positive periodic non-uniqueness for superlinear $b = -1 < 0$.** Setting
$\psi_{\mathrm{pos}}(x) = 1 - \psi(x)$ along the Hamiltonian periodic orbit of
$-\psi'' = \psi - \psi^2$ (where $\psi(x) < 5 / 6 < 1$ globally) produces a strictly positive
$C^2$ $P$-periodic solution of $-\psi_{\mathrm{pos}}'' = (-1)\psi_{\mathrm{pos}} -
(-1)\psi_{\mathrm{pos}}^2$ whose translates $\psi_{\mathrm{pos}}(\cdot - \theta)$ for
$\theta \in [0, P)$ are pairwise distinct. -/
theorem exists_pos_periodic_superlinear_logistic_solution :
    ∃ (ψ_pos : ℝ → ℝ) (P : ℝ),
      0 < P ∧
      ContDiff ℝ 2 ψ_pos ∧
      (∀ x : ℝ, 0 < ψ_pos x) ∧
      (∀ x : ℝ, -iteratedDeriv 2 ψ_pos x = (-1) * ψ_pos x - (-1) * ψ_pos x ^ 2) ∧
      Function.Periodic ψ_pos P ∧
      (∀ θ₁ ∈ Ico 0 P, ∀ θ₂ ∈ Ico 0 P, θ₁ ≠ θ₂ →
        (fun x ↦ ψ_pos (x - θ₁)) ≠ (fun x ↦ ψ_pos (x - θ₂))) := by
  obtain ⟨ψ, v, hψ_cd2, hv_cont, hψ0, hv0, hψ_deriv, hv_deriv, hpde, hbounds, hreflect,
    hshift_per⟩ := exists_hamiltonian_logistic_orbit
  have hψ_cont : Continuous ψ := hψ_cd2.continuous
  have hderiv_ψ : deriv ψ = v := funext fun t ↦ (hψ_deriv t).deriv
  obtain ⟨tmax, htmax_pos, hvtmax, hv_pos_co, _⟩ :=
    exists_first_nonpos_velocity hψ_cont hv_cont hv0 hψ0 hψ_deriv hv_deriv
      (fun t ↦ (hbounds t).2)
  obtain ⟨hψ_ref1, hv_ref1⟩ := hreflect tmax hvtmax
  set t₁ : ℝ := 2 * tmax
  have ht₁_gt : tmax < t₁ := by linarith
  have hψt₁ : ψ t₁ = 0 := by simpa [t₁] using (hψ_ref1 0).trans hψ0
  have hvt₁ : v t₁ = -1 / 2 := by
    have h := hv_ref1 0
    simp only [sub_zero] at h
    rw [h, hv0]
    ring
  have hψ_oo1 : ∀ t ∈ Ioo 0 t₁, 0 < ψ t := by
    intro t ht
    have hmono : StrictMonoOn ψ (Icc 0 tmax) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 tmax) hψ_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv]
        exact hv_pos_co s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt t tmax with hle | hgt
    · rw [← hψ0]
      exact hmono (left_mem_Icc.mpr htmax_pos.le) ⟨ht.1.le, hle⟩ ht.1
    · have hs_oo : 2 * tmax - t ∈ Ioo 0 tmax := ⟨by linarith [ht.2], by linarith⟩
      rw [← hψ_ref1 t, ← hψ0]
      exact hmono (left_mem_Icc.mpr htmax_pos.le) ⟨hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1
  obtain ⟨tmin, htmin_gt, hvtmin, hv_neg_co, _⟩ :=
    exists_first_nonneg_velocity_after hψ_cont hv_cont hvt₁ hψt₁ hψ_deriv hv_deriv
      (fun t ↦ (hbounds t).1)
  obtain ⟨hψ_ref2, hv_ref2⟩ := hreflect tmin hvtmin
  set P : ℝ := 2 * tmin - t₁
  have hP_gt : tmin < P := by linarith
  have hP_pos : 0 < P := by linarith
  have hψP : ψ P = 0 := (hψ_ref2 t₁).trans hψt₁
  have hvP : v P = 1 / 2 := by rw [hv_ref2 t₁, hvt₁]; ring
  have hψ_oo2 : ∀ t ∈ Ioo t₁ P, ψ t < 0 := by
    intro t ht
    have hanti : StrictAntiOn ψ (Icc t₁ tmin) :=
      strictAntiOn_of_deriv_neg (convex_Icc t₁ tmin) hψ_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hψ_deriv s).deriv]
        exact hv_neg_co s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt t tmin with hle | hgt
    · rw [← hψt₁]
      exact hanti (left_mem_Icc.mpr htmin_gt.le) ⟨ht.1.le, hle⟩ ht.1
    · have hs_oo : 2 * tmin - t ∈ Ioo t₁ tmin := ⟨by linarith [ht.2], by linarith⟩
      rw [← hψ_ref2 t, ← hψt₁]
      exact hanti (left_mem_Icc.mpr htmin_gt.le) ⟨hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1
  have hper : Function.Periodic ψ P := hshift_per P hψP hvP
  have hmin_per : ∀ q : ℝ, 0 < q → Function.Periodic ψ q → P ≤ q := by
    intro q hq_pos hper_q
    by_contra! hq_lt
    have hψq0 : ψ q = 0 := by simpa using hper_q.eq.trans hψ0
    have hq_eq_t₁ : q = t₁ := by
      rcases lt_trichotomy q t₁ with hlt | rfl | hgt
      · exact absurd hψq0 (hψ_oo1 q ⟨hq_pos, hlt⟩).ne'
      · rfl
      · exact absurd hψq0 (hψ_oo2 q ⟨hgt, hq_lt⟩).ne
    subst hq_eq_t₁
    have hd_eq : deriv ψ t₁ = deriv ψ 0 := by simpa using hper_q.deriv.eq
    rw [hderiv_ψ, hvt₁, hv0] at hd_eq
    norm_num at hd_eq
  let ψ_pos : ℝ → ℝ := fun x ↦ 1 - ψ x
  refine ⟨ψ_pos, P, hP_pos, contDiff_const.sub hψ_cd2,
    fun x ↦ by dsimp [ψ_pos]; linarith [(hbounds x).2],
    fun x ↦ ?_, fun x ↦ by dsimp [ψ_pos]; rw [hper x], ?_⟩
  · have hd1 : deriv ψ_pos = fun y ↦ -v y := funext fun y ↦ by
      have hd : HasDerivAt ψ_pos (0 - v y) y := (hasDerivAt_const y (1 : ℝ)).sub (hψ_deriv y)
      rw [zero_sub] at hd
      exact hd.deriv
    have hid2 : iteratedDeriv 2 ψ_pos x = -(ψ x ^ 2 - ψ x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact (hv_deriv x).neg.deriv
    rw [hid2]
    dsimp [ψ_pos]
    ring
  · intro θ₁ hθ₁ θ₂ hθ₂ hne heq
    wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
    · exact this θ₂ hθ₂ θ₁ hθ₁ hne.symm heq.symm (le_of_not_ge hle)
    have hlt : θ₁ < θ₂ := lt_of_le_of_ne hle hne
    have hper_diff : Function.Periodic ψ (θ₂ - θ₁) := by
      intro y
      have h1 := congrFun heq (y + θ₂)
      dsimp [ψ_pos] at h1
      have h2 : y + θ₂ - θ₁ = y + (θ₂ - θ₁) := by ring
      have h3 : y + θ₂ - θ₂ = y := by ring
      rw [h2, h3] at h1
      linarith
    have hP_le := hmin_per (θ₂ - θ₁) (sub_pos.mpr hlt) hper_diff
    linarith [hθ₁.1, hθ₂.2]

end SignChangingPeriodic

/-! ### Section 3: Concrete 1D Interval Steady-State Witness -/

section Witness

/-- **Concrete 1D interval steady-state witness.** On $[0, \pi]$ with $d = 1$, $m(x) \equiv 2$,
and $b = 1$:
1. the constant function $\psi \equiv 2 = m / b$ is the unique nontrivial nonnegative $C^2$
   solution to the homogeneous Neumann problem $-\psi'' = 2\psi - \psi^2$;
2. the reciprocal ratio $\psi \equiv 1 / 2 = b / m$ fails the steady-state equation. -/
theorem logistic_1d_const_steady_state_witness :
    let ψ₂ : ℝ → ℝ := fun _ ↦ 2
    let ψ_half : ℝ → ℝ := fun _ ↦ 1 / 2
    (ContDiff ℝ 2 ψ₂ ∧
      (∀ x ∈ Icc 0 Real.pi, 0 ≤ ψ₂ x) ∧
      (∀ x ∈ Icc 0 Real.pi, -(1 : ℝ) * iteratedDeriv 2 ψ₂ x = 2 * ψ₂ x - 1 * ψ₂ x ^ 2) ∧
      (deriv ψ₂ 0 = 0 ∧ deriv ψ₂ Real.pi = 0)) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ →
      (∀ x ∈ Icc 0 Real.pi, 0 ≤ ψ x) →
      (∃ x₀ ∈ Ioo 0 Real.pi, ψ x₀ ≠ 0) →
      (∀ x ∈ Icc 0 Real.pi, -(1 : ℝ) * iteratedDeriv 2 ψ x = 2 * ψ x - 1 * ψ x ^ 2) →
      (deriv ψ 0 = 0 ∧ deriv ψ Real.pi = 0) →
      ∀ x ∈ Icc 0 Real.pi, ψ x = 2) ∧
    ¬ (∀ x ∈ Icc 0 Real.pi,
      -(1 : ℝ) * iteratedDeriv 2 ψ_half x = 2 * ψ_half x - 1 * ψ_half x ^ 2) := by
  dsimp only
  have h2_pde : ∀ x : ℝ,
      -(1 : ℝ) * iteratedDeriv 2 (fun _ : ℝ ↦ (2 : ℝ)) x = 2 * 2 - 1 * (2 : ℝ) ^ 2 :=
    (const_logistic_steady_state_iff 1 2 1 2).mpr (Or.inr (by norm_num))
  have h2_bc : deriv (fun _ : ℝ ↦ (2 : ℝ)) 0 = 0 ∧ deriv (fun _ : ℝ ↦ (2 : ℝ)) Real.pi = 0 :=
    ⟨deriv_const 0 2, deriv_const Real.pi 2⟩
  refine ⟨⟨contDiff_const, fun _ _ ↦ by norm_num, fun x _ ↦ h2_pde x, h2_bc⟩, ?_, ?_⟩
  · intro ψ hψ hψ_nn hψ_ne hpde hbc
    exact unique_nonneg_neumann_logistic_1D Real.pi_pos zero_lt_one zero_lt_one
      continuousOn_const hψ contDiff_const hψ_nn (fun _ _ ↦ by norm_num)
      hψ_ne ⟨Real.pi / 2, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩, by norm_num⟩
      hpde (fun x _ ↦ h2_pde x) hbc h2_bc
  · intro h
    have h0 := h 0 (left_mem_Icc.mpr Real.pi_pos.le)
    have hiff := (const_logistic_steady_state_iff 1 2 1 (1 / 2)).mp fun x ↦ by
      simpa [iteratedDeriv_succ] using h0
    norm_num at hiff

end Witness

end SemilinearElliptic

end
