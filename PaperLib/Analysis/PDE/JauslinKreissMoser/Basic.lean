module

public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic and Steady Viscous Burgers Solutions, Uniform Bounds, and Sharpness

Foundational infrastructure (under standard Lean axioms) for the 1-periodic forced viscous
Burgers equation
$$\partial_t u - \varepsilon \partial_{xx} u + u \partial_x u = \partial_x F(x, t)$$
and its steady counterpart $-\bigl(\varepsilon U'' - U U'\bigr) = F_0'$:

1. **Solution predicates and symmetries**: `PDE.IsPeriodicViscousBurgersSol`,
   `PDE.IsSteadyPeriodicViscousBurgersSol`, time-translation invariance when `F` is
   time-independent, steady-to-time-periodic lifting, and period-`L` rescaling.
2. **Viscosity-uniform steady a priori bounds**: `PDE.steadyViscousBurgers_uniform_bounds`,
   establishing `|U x| ≤ M`, `deriv U x ≤ M`, and `∫ x in 0..1, |deriv U x| ≤ M` with `M > 0`
   depending only on `F₀` and the mean `c` (proved via a global maximum of `U'` and Fermat's
   theorem).
3. **Unconditional zero-forcing theory and sharpness**:
   `PDE.periodicViscousBurgers_zero_force`, `PDE.steadyViscousBurgers_zero_force`,
   `PDE.exists_inviscid_periodic_steady_nonunique` ($\varepsilon = 0$ non-uniqueness), and
   `PDE.not_uniform_steady_bound_independent_of_mean`.

## Main declarations

* `PDE.IsPeriodicViscousBurgersSol`, `PDE.isPeriodicViscousBurgersSol_def`,
  `PDE.isPeriodicViscousBurgersSol_iff`.
* `PDE.IsSteadyPeriodicViscousBurgersSol`,
  `PDE.isSteadyPeriodicViscousBurgersSol_def`,
  `PDE.isSteadyPeriodicViscousBurgersSol_iff`.
* `PDE.IsPeriodicViscousBurgersSol.comp_add_time`,
  `PDE.IsSteadyPeriodicViscousBurgersSol.lift`,
  `PDE.isSteadyPeriodicViscousBurgersSol_rescale`.
* `PDE.steadyViscousBurgers_uniform_bounds`.
* `PDE.periodicViscousBurgers_zero_force`, `PDE.steadyViscousBurgers_zero_force`,
  `PDE.exists_inviscid_periodic_steady_nonunique`,
  `PDE.not_uniform_steady_bound_independent_of_mean`.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set Topology TauCeti.PDE
open scoped ContDiff Interval Real

/-! ### Periodic and steady forced viscous Burgers solution predicates -/

section Predicates

/-- A space-time function `u : ℝ → ℝ → ℝ` (with spatial variable first and time second, matching
`TauCeti.PDE.viscousBurgersResidual`) is a classical $\mathbb{Z}^2$-periodic solution of
$\partial_t u - \varepsilon \partial_{xx} u + u \partial_x u = \partial_x F$ with spatial mean `c`
when `0 < ε`, `u` is $1$-periodic in both space and time, `u`, `∂ₓ u`, `∂ₓₓ u`, and `∂ₜ u` are
jointly continuous and pointwise differentiable as required by the PDE, the residual matches
`deriv (fun y ↦ F y t) x` everywhere, and `∫ x in 0..1, u x t = c` for all `t`. -/
def IsPeriodicViscousBurgersSol (ε : ℝ) (F : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧
    (∀ t : ℝ, Function.Periodic (fun y ↦ u y t) 1) ∧
    (∀ x : ℝ, Function.Periodic (fun s ↦ u x s) 1) ∧
    Continuous (Function.uncurry u) ∧
    Continuous (Function.uncurry fun x t ↦ deriv (fun y ↦ u y t) x) ∧
    Continuous (Function.uncurry fun x t ↦ deriv (deriv (fun y ↦ u y t)) x) ∧
    Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) ∧
    (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ x t : ℝ, viscousBurgersResidual ε u x t = deriv (fun y ↦ F y t) x) ∧
    (∀ t : ℝ, ∫ x in (0 : ℝ)..1, u x t = c)

/-- Definitional expansion of `IsPeriodicViscousBurgersSol`. -/
theorem isPeriodicViscousBurgersSol_def (ε : ℝ) (F : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ → ℝ) :
    IsPeriodicViscousBurgersSol ε F c u =
      (0 < ε ∧
        (∀ t : ℝ, Function.Periodic (fun y ↦ u y t) 1) ∧
        (∀ x : ℝ, Function.Periodic (fun s ↦ u x s) 1) ∧
        Continuous (Function.uncurry u) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (fun y ↦ u y t) x) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (deriv (fun y ↦ u y t)) x) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) ∧
        (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ x t : ℝ, viscousBurgersResidual ε u x t = deriv (fun y ↦ F y t) x) ∧
        (∀ t : ℝ, ∫ x in (0 : ℝ)..1, u x t = c)) := by
  rw [IsPeriodicViscousBurgersSol]

/-- Characterization of `IsPeriodicViscousBurgersSol`. -/
@[grind =]
theorem isPeriodicViscousBurgersSol_iff {ε : ℝ} {F : ℝ → ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ → ℝ} :
    IsPeriodicViscousBurgersSol ε F c u ↔
      0 < ε ∧
        (∀ t : ℝ, Function.Periodic (fun y ↦ u y t) 1) ∧
        (∀ x : ℝ, Function.Periodic (fun s ↦ u x s) 1) ∧
        Continuous (Function.uncurry u) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (fun y ↦ u y t) x) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (deriv (fun y ↦ u y t)) x) ∧
        Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) ∧
        (∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ x t : ℝ, viscousBurgersResidual ε u x t = deriv (fun y ↦ F y t) x) ∧
        (∀ t : ℝ, ∫ x in (0 : ℝ)..1, u x t = c) := by
  rw [IsPeriodicViscousBurgersSol]

/-- A profile `U : ℝ → ℝ` is a classical $1$-periodic steady solution of
$\frac{1}{2}(U^2)_x = \varepsilon U_{xx} + (F_0)_x$ (equivalently
`-viscousBurgersSpatialOp ε U x = deriv F₀ x`) with mean `c` when `0 < ε`, `U` is $1$-periodic and
$C^2$, solves `-viscousBurgersSpatialOp ε U x = deriv F₀ x` everywhere, and has unit-interval
integral `c`. -/
def IsSteadyPeriodicViscousBurgersSol (ε : ℝ) (F₀ : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  0 < ε ∧
    Function.Periodic U 1 ∧
    ContDiff ℝ 2 U ∧
    (∀ x : ℝ, -viscousBurgersSpatialOp ε U x = deriv F₀ x) ∧
    (∫ x in (0 : ℝ)..1, U x) = c

/-- Definitional expansion of `IsSteadyPeriodicViscousBurgersSol`. -/
theorem isSteadyPeriodicViscousBurgersSol_def (ε : ℝ) (F₀ : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsSteadyPeriodicViscousBurgersSol ε F₀ c U =
      (0 < ε ∧
        Function.Periodic U 1 ∧
        ContDiff ℝ 2 U ∧
        (∀ x : ℝ, -viscousBurgersSpatialOp ε U x = deriv F₀ x) ∧
        (∫ x in (0 : ℝ)..1, U x) = c) := by
  rw [IsSteadyPeriodicViscousBurgersSol]

/-- Characterization of `PDE.IsSteadyPeriodicViscousBurgersSol`. -/
@[grind =]
theorem isSteadyPeriodicViscousBurgersSol_iff {ε : ℝ} {F₀ : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ} :
    IsSteadyPeriodicViscousBurgersSol ε F₀ c U ↔
      0 < ε ∧
        Function.Periodic U 1 ∧
        ContDiff ℝ 2 U ∧
        (∀ x : ℝ, -viscousBurgersSpatialOp ε U x = deriv F₀ x) ∧
        (∫ x in (0 : ℝ)..1, U x) = c := by
  rw [IsSteadyPeriodicViscousBurgersSol]

section Accessors

variable {ε : ℝ} {F : ℝ → ℝ → ℝ} {F₀ : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ}

/-- Viscosity positivity for a steady periodic viscous Burgers solution. -/
theorem IsSteadyPeriodicViscousBurgersSol.pos (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) :
    0 < ε := h.1

/-- Spatial $1$-periodicity for a steady periodic viscous Burgers solution. -/
theorem IsSteadyPeriodicViscousBurgersSol.periodic
    (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) : Function.Periodic U 1 := h.2.1

/-- $C^2$ regularity for a steady periodic viscous Burgers solution. -/
theorem IsSteadyPeriodicViscousBurgersSol.contDiff
    (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) : ContDiff ℝ 2 U := h.2.2.1

/-- Steady ODE equality for a steady periodic viscous Burgers solution. -/
theorem IsSteadyPeriodicViscousBurgersSol.pde_eq
    (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) (x : ℝ) :
    -viscousBurgersSpatialOp ε U x = deriv F₀ x := h.2.2.2.1 x

/-- Spatial mean value condition for a steady periodic viscous Burgers solution. -/
theorem IsSteadyPeriodicViscousBurgersSol.integral_eq
    (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) :
    (∫ x in (0 : ℝ)..1, U x) = c := h.2.2.2.2

/-- Viscosity positivity for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.pos (h : IsPeriodicViscousBurgersSol ε F c u) : 0 < ε := h.1

/-- Spatial $1$-periodicity of a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.periodic_space
    (h : IsPeriodicViscousBurgersSol ε F c u) (t : ℝ) :
    Function.Periodic (fun y ↦ u y t) 1 := h.2.1 t

/-- Temporal $1$-periodicity of a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.periodic_time
    (h : IsPeriodicViscousBurgersSol ε F c u) (x : ℝ) :
    Function.Periodic (fun s ↦ u x s) 1 := h.2.2.1 x

/-- Joint continuity of `u` for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.continuous_uncurry
    (h : IsPeriodicViscousBurgersSol ε F c u) : Continuous (Function.uncurry u) := h.2.2.2.1

/-- Joint continuity of `∂ₓ u` for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.continuous_deriv_space
    (h : IsPeriodicViscousBurgersSol ε F c u) :
    Continuous (Function.uncurry fun x t ↦ deriv (fun y ↦ u y t) x) := h.2.2.2.2.1

/-- Joint continuity of `∂ₓₓ u` for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.continuous_deriv_deriv_space
    (h : IsPeriodicViscousBurgersSol ε F c u) :
    Continuous (Function.uncurry fun x t ↦ deriv (deriv (fun y ↦ u y t)) x) := h.2.2.2.2.2.1

/-- Joint continuity of `∂ₜ u` for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.continuous_deriv_time
    (h : IsPeriodicViscousBurgersSol ε F c u) :
    Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) := h.2.2.2.2.2.2.1

/-- Pointwise spatial and temporal differentiability for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.differentiableAt
    (h : IsPeriodicViscousBurgersSol ε F c u) (x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t := h.2.2.2.2.2.2.2.1 x t

/-- Forced PDE equality for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.pde_eq (h : IsPeriodicViscousBurgersSol ε F c u) (x t : ℝ) :
    viscousBurgersResidual ε u x t = deriv (fun y ↦ F y t) x := h.2.2.2.2.2.2.2.2.1 x t

/-- Spatial mean value condition for a periodic viscous Burgers solution. -/
theorem IsPeriodicViscousBurgersSol.integral_eq (h : IsPeriodicViscousBurgersSol ε F c u) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, u x t = c := h.2.2.2.2.2.2.2.2.2 t

/-- Time-translation invariance: when forcing `F₀` depends only on space, shifting time by `τ`
preserves `IsPeriodicViscousBurgersSol`. -/
theorem IsPeriodicViscousBurgersSol.comp_add_time
    (h : IsPeriodicViscousBurgersSol ε (fun x _ ↦ F₀ x) c u) (τ : ℝ) :
    IsPeriodicViscousBurgersSol ε (fun x _ ↦ F₀ x) c (fun x t ↦ u x (t + τ)) := by
  refine ⟨h.pos, fun t ↦ h.periodic_space (t + τ), fun x s ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [add_assoc, add_comm 1 τ] using h.periodic_time x (s + τ)
  · exact h.continuous_uncurry.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  · exact h.continuous_deriv_space.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  · exact h.continuous_deriv_deriv_space.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  · have hdt : (Function.uncurry fun x t ↦ deriv (fun s ↦ u x (s + τ)) t) =
        (Function.uncurry fun x t ↦ deriv (fun s ↦ u x s) t) ∘ fun p ↦ (p.1, p.2 + τ) := by
      ext ⟨x, t⟩
      simp [Function.uncurry, deriv_comp_add_const]
    rw [hdt]
    exact h.continuous_deriv_time.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  · intro x t
    have hd := h.differentiableAt x (t + τ)
    refine ⟨hd.1, hd.2.1, ?_⟩
    exact ((hd.2.2.hasDerivAt).comp t ((hasDerivAt_id t).add_const τ)).differentiableAt
  · intro x t
    have hpde := h.pde_eq x (t + τ)
    simp only [viscousBurgersResidual_apply, deriv_comp_add_const] at hpde ⊢
    exact hpde
  · exact fun t ↦ h.integral_eq (t + τ)

private lemma contDiff_two_parts {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have hf' : ContDiff ℝ (1 + 1 : ℕ∞ω) f := hf
  have hd : Differentiable ℝ f := (contDiff_succ_iff_deriv.mp hf').1
  have hcd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf').2.2
  have hd2 : Differentiable ℝ (deriv f) := (contDiff_one_iff_deriv.mp hcd1).1
  have hc2 : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hcd1).2
  exact ⟨hd, hd2, hc2⟩

/-- Lifting a $1$-periodic steady solution `U` to a constant-in-time $\mathbb{Z}^2$-periodic
solution `(x, t) ↦ U x`. -/
theorem IsSteadyPeriodicViscousBurgersSol.lift
    (h : IsSteadyPeriodicViscousBurgersSol ε F₀ c U) :
    IsPeriodicViscousBurgersSol ε (fun x _ ↦ F₀ x) c (fun x _ ↦ U x) := by
  rcases h with ⟨hε, hper, hU_cd, hpde, hint⟩
  obtain ⟨hU_d, hU2_d, hU2_c⟩ := contDiff_two_parts hU_cd
  have hU_c : Continuous U := hU_cd.continuous
  have hU1_c : Continuous (deriv U) := hU_cd.continuous_deriv (by decide)
  have hdt0 : (Function.uncurry fun x t ↦ deriv (fun _ : ℝ ↦ U x) t) = fun _ ↦ 0 := by
    ext ⟨x, t⟩
    simp [Function.uncurry]
  refine ⟨hε, fun _ ↦ hper, fun _ _ ↦ rfl, hU_c.comp continuous_fst,
    hU1_c.comp continuous_fst, hU2_c.comp continuous_fst, ?_,
    fun x _ ↦ ⟨hU_d x, hU2_d x, differentiableAt_const (U x)⟩, fun x _ ↦ ?_, fun _ ↦ hint⟩
  · rw [hdt0]
    exact continuous_const
  · have hpx := hpde x
    rw [viscousBurgersSpatialOp_apply] at hpx
    rw [viscousBurgersResidual_apply, deriv_const]
    exact (by linarith : 0 - ε * deriv (deriv (fun y ↦ U y)) x + U x * deriv (fun y ↦ U y) x =
      deriv (fun y ↦ F₀ y) x)

/-- Rescaling an $L$-periodic steady viscous Burgers solution `V` ($L > 0$) satisfying
`-viscousBurgersSpatialOp ε V x = deriv G₀ x` to the unit-period solution
`U(x) = L * V(L * x)` with viscosity `ε`, potential `F₀(x) = L ^ 2 * G₀(L * x)`, and mean
`∫ x in 0..L, V x`. -/
theorem isSteadyPeriodicViscousBurgersSol_rescale {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {G₀ V : ℝ → ℝ} (hV_per : Function.Periodic V L) (hV_cd : ContDiff ℝ 2 V)
    (hG₀_d : Differentiable ℝ G₀)
    (hpde : ∀ x : ℝ, -viscousBurgersSpatialOp ε V x = deriv G₀ x) :
    IsSteadyPeriodicViscousBurgersSol ε (fun x ↦ L ^ 2 * G₀ (L * x))
      (∫ x in (0 : ℝ)..L, V x) (fun x ↦ L * V (L * x)) := by
  obtain ⟨hV_d, hV'_d, _⟩ := contDiff_two_parts hV_cd
  have hU_cd : ContDiff ℝ 2 (fun x ↦ L * V (L * x)) :=
    contDiff_const.mul (hV_cd.comp (contDiff_const.mul contDiff_id))
  refine ⟨hε, fun x ↦ ?_, hU_cd, fun x ↦ ?_, ?_⟩
  · simp only [mul_add, mul_one, hV_per (L * x)]
  · have hlin (y : ℝ) : HasDerivAt (fun z : ℝ ↦ L * z) L y := by
      simpa using (hasDerivAt_id y).const_mul L
    have hd1 : deriv (fun y ↦ L * V (L * y)) = fun y ↦ L ^ 2 * deriv V (L * y) := funext fun y ↦ by
      have hcomp : HasDerivAt (fun z ↦ L * V (L * z)) (L ^ 2 * deriv V (L * y)) y :=
        (((hV_d (L * y)).hasDerivAt.comp y (hlin y)).const_mul L).congr_deriv (by ring)
      exact hcomp.deriv
    have hd2 : deriv (deriv (fun y ↦ L * V (L * y))) x = L ^ 3 * deriv (deriv V) (L * x) := by
      rw [hd1]
      have hcomp :
          HasDerivAt (fun z ↦ L ^ 2 * deriv V (L * z)) (L ^ 3 * deriv (deriv V) (L * x)) x :=
        (((hV'_d (L * x)).hasDerivAt.comp x (hlin x)).const_mul (L ^ 2)).congr_deriv (by ring)
      exact hcomp.deriv
    have hG_d : deriv (fun y ↦ L ^ 2 * G₀ (L * y)) x = L ^ 3 * deriv G₀ (L * x) := by
      have hcomp : HasDerivAt (fun z ↦ L ^ 2 * G₀ (L * z)) (L ^ 3 * deriv G₀ (L * x)) x :=
        (((hG₀_d (L * x)).hasDerivAt.comp x (hlin x)).const_mul (L ^ 2)).congr_deriv (by ring)
      exact hcomp.deriv
    have hdx1 : deriv (fun y ↦ L * V (L * y)) x = L ^ 2 * deriv V (L * x) :=
      congrFun hd1 x
    have hV_eq := hpde (L * x)
    rw [viscousBurgersSpatialOp_apply] at hV_eq ⊢
    rw [hdx1, hd2, hG_d]
    have hlhs : -(ε * (L ^ 3 * deriv (deriv V) (L * x)) -
          L * V (L * x) * (L ^ 2 * deriv V (L * x))) =
        L ^ 3 * -(ε * deriv (deriv V) (L * x) - V (L * x) * deriv V (L * x)) := by ring
    rw [hlhs, hV_eq]
  · have hcomp := intervalIntegral.integral_comp_mul_left V hL.ne' (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
    rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

end Accessors

end Predicates

/-! ### Viscosity-uniform a priori bounds for steady periodic solutions -/

section UniformBounds

/-- **Viscosity-uniform a priori bounds for steady periodic viscous Burgers solutions.**
For any `F₀ ∈ C²(ℝ)` and fixed spatial mean `c ∈ ℝ`, there exists `M > 0` depending only on `F₀`
and `c` (and completely independent of the viscosity `ε > 0`) such that every $1$-periodic steady
classical solution `U` of `-viscousBurgersSpatialOp ε U x = deriv F₀ x` with mean `c` satisfies
`|U x| ≤ M`, `deriv U x ≤ M`, and `∫ x in 0..1, |deriv U x| ≤ M`. -/
theorem steadyViscousBurgers_uniform_bounds
    (F₀ : ℝ → ℝ) (hF₀ : ContDiff ℝ 2 F₀) (c : ℝ) :
    ∃ M > 0, ∀ {ε : ℝ} {U : ℝ → ℝ},
      IsSteadyPeriodicViscousBurgersSol ε F₀ c U →
      (∀ x : ℝ, |U x| ≤ M) ∧
        (∀ x : ℝ, deriv U x ≤ M) ∧
        (∫ x in (0 : ℝ)..1, |deriv U x|) ≤ M := by
  obtain ⟨_, hF₂, hF₂_cont⟩ := contDiff_two_parts hF₀
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₂_cont.continuousOn
  set K : ℝ := Real.sqrt (max B 0)
  have hK_nonneg : 0 ≤ K := Real.sqrt_nonneg _
  set M : ℝ := |c| + 2 * K + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun {ε U} hU ↦ ?_⟩
  rcases hU with ⟨hε, hper, hU_cd, hpde, hint⟩
  obtain ⟨hU_d, hU'_d, _⟩ := contDiff_two_parts hU_cd
  have hU'_cont : Continuous (deriv U) := hU_cd.continuous_deriv (by decide)
  have hU'_per : Function.Periodic (deriv U) 1 := fun x ↦ by
    have hshift : (fun y ↦ U (y + 1)) = U := funext hper
    simpa [hshift] using (deriv_comp_add_const U 1 x).symm
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hU'_cont.continuousOn
  have hx₀_global : ∀ x : ℝ, deriv U x ≤ deriv U x₀ := fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := hU'_per.exists_mem_Ico₀ zero_lt_one x
    rw [hyx]
    exact hx₀_max (Ico_subset_Icc_self hy)
  have hx₀_loc : IsLocalMax (deriv U) x₀ := Filter.Eventually.of_forall hx₀_global
  have hU''_x₀ : deriv (deriv U) x₀ = 0 := hx₀_loc.deriv_eq_zero
  have hU''_eq : deriv (deriv U) = fun x ↦ ε⁻¹ * (U x * deriv U x - deriv F₀ x) := funext fun x ↦ by
    have hpx := hpde x
    rw [viscousBurgersSpatialOp_apply] at hpx
    have hmul : ε * deriv (deriv U) x = U x * deriv U x - deriv F₀ x := by linarith
    calc deriv (deriv U) x = ε⁻¹ * (ε * deriv (deriv U) x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
      _ = ε⁻¹ * (U x * deriv U x - deriv F₀ x) := by rw [hmul]
  have hU'''_hasDeriv_aux :
      HasDerivAt (fun x ↦ ε⁻¹ * (U x * deriv U x - deriv F₀ x))
        (ε⁻¹ * ((deriv U x₀) ^ 2 + U x₀ * deriv (deriv U) x₀ - deriv (deriv F₀) x₀)) x₀ := by
    have hd1 : HasDerivAt (fun x ↦ U x * deriv U x)
        (deriv U x₀ * deriv U x₀ + U x₀ * deriv (deriv U) x₀) x₀ :=
      (hU_d x₀).hasDerivAt.mul (hU'_d x₀).hasDerivAt
    have hd2 : HasDerivAt (deriv F₀) (deriv (deriv F₀) x₀) x₀ := (hF₂ x₀).hasDerivAt
    exact ((hd1.sub hd2).const_mul ε⁻¹).congr_deriv (by ring)
  have hU'''_hasDeriv :
      HasDerivAt (deriv (deriv U)) (ε⁻¹ * ((deriv U x₀) ^ 2 - deriv (deriv F₀) x₀)) x₀ := by
    rw [hU''_eq]
    simpa [hU''_x₀] using hU'''_hasDeriv_aux
  have hsq_le : (deriv U x₀) ^ 2 ≤ deriv (deriv F₀) x₀ := by
    by_contra hgt
    push Not at hgt
    have hderiv_pos : 0 < ε⁻¹ * ((deriv U x₀) ^ 2 - deriv (deriv F₀) x₀) :=
      mul_pos (inv_pos.mpr hε) (sub_pos.mpr hgt)
    have hgt0 : ∃ δ > 0, ∀ z ∈ Ioo x₀ (x₀ + δ), 0 < deriv (deriv U) z := by
      have hslope : Tendsto (slope (deriv (deriv U)) x₀) (𝓝[>] x₀)
          (𝓝 (ε⁻¹ * ((deriv U x₀) ^ 2 - deriv (deriv F₀) x₀))) :=
        hU'''_hasDeriv.tendsto_slope.mono_left (nhdsWithin_mono x₀ fun _ hz ↦ ne_of_gt hz)
      have hev := hslope.eventually (lt_mem_nhds hderiv_pos)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff_ball.mp hev
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      have hz_ball : z ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2]
      have hz_sl := hmem z hz_ball hz.1
      rw [slope_def_field, hU''_x₀, sub_zero] at hz_sl
      by_contra hle
      push Not at hle
      have hdiv_np : (deriv (deriv U) z) / (z - x₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hz.1).le
      linarith
    obtain ⟨δ, hδ, hpos⟩ := hgt0
    have hhalf : x₀ < x₀ + δ / 2 := by linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv U) (deriv (deriv U)) hhalf
      hU'_cont.continuousOn fun t _ ↦ (hU'_d t).hasDerivAt
    have hξ_pos : 0 < deriv (deriv U) ξ := hpos ξ ⟨hξ.1, hξ.2.trans (by linarith)⟩
    have hdiff_pos : 0 < deriv U (x₀ + δ / 2) - deriv U x₀ := by
      by_contra hle
      push Not at hle
      have hdiv_np : (deriv U (x₀ + δ / 2) - deriv U x₀) / (x₀ + δ / 2 - x₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (by linarith)
      rw [← hslope] at hdiv_np
      linarith
    linarith [hx₀_global (x₀ + δ / 2)]
  have hF''_le : deriv (deriv F₀) x₀ ≤ max B 0 :=
    (le_abs_self _).trans ((hB x₀ hx₀_mem).trans (le_max_left _ _))
  have hU'_le_K : ∀ x : ℝ, deriv U x ≤ K := fun x ↦ by
    have h1 : (deriv U x₀) ^ 2 ≤ K ^ 2 := by
      rw [Real.sq_sqrt (le_max_right B 0)]
      exact hsq_le.trans hF''_le
    have h2 : deriv U x₀ ≤ K := by
      nlinarith [sq_nonneg (deriv U x₀), hK_nonneg]
    exact (hx₀_global x).trans h2
  have hU'_int0 : ∫ x in (0 : ℝ)..1, deriv U x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hU_d x).hasDerivAt)
      (hU'_cont.intervalIntegrable 0 1)]
    have h1 : U 1 = U 0 := by simpa using hper 0
    linarith
  have hpos_part_le : ∀ x : ℝ, |deriv U x| + deriv U x ≤ 2 * K := fun x ↦ by
    rcases le_or_gt (deriv U x) 0 with hx | hx
    · rw [abs_of_nonpos hx, neg_add_cancel]
      positivity
    · rw [abs_of_pos hx]
      linarith [hU'_le_K x]
  have hint_abs_le : ∫ x in (0 : ℝ)..1, |deriv U x| ≤ 2 * K := by
    have hsum : ∫ x in (0 : ℝ)..1, (|deriv U x| + deriv U x) ≤ ∫ _ in (0 : ℝ)..1, (2 * K) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hU'_cont.abs.add hU'_cont).intervalIntegrable 0 1)
        intervalIntegrable_const (fun x _ ↦ hpos_part_le x)
    rw [intervalIntegral.integral_add (hU'_cont.abs.intervalIntegrable 0 1)
      (hU'_cont.intervalIntegrable 0 1), hU'_int0, add_zero] at hsum
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hsum
  have hU_osc : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → |U x - U y| ≤ 2 * K := by
    intro x y hx hy
    have hftc : U x - U y = ∫ s in y..x, deriv U s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hU_d s).hasDerivAt)
        (hU'_cont.intervalIntegrable y x)).symm
    rw [hftc]
    have hle_abs : |∫ s in y..x, deriv U s| ≤ ∫ s in min y x..max y x, |deriv U s| := by
      rcases le_total y x with h | h
      · simpa [min_eq_left h, max_eq_right h] using
          intervalIntegral.abs_integral_le_integral_abs (f := deriv U) h
      · rw [intervalIntegral.integral_symm x y, abs_neg, min_eq_right h, max_eq_left h]
        exact intervalIntegral.abs_integral_le_integral_abs (f := deriv U) h
    have hle2 : ∫ s in min y x..max y x, |deriv U s| ≤ ∫ s in (0 : ℝ)..1, |deriv U s| := by
      rw [intervalIntegral.integral_of_le min_le_max, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set (hU'_cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun s ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioc (le_inf hy.1 hx.1) (sup_le hy.2 hx.2) hs)
    exact hle_abs.trans (hle2.trans hint_abs_le)
  have hU_bound : ∀ x : ℝ, |U x| ≤ M := fun x ↦ by
    obtain ⟨x', hx', hxx'⟩ := hper.exists_mem_Ico₀ zero_lt_one x
    rw [hxx']
    have hx'_icc : x' ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx'
    have hdiff_c : |U x' - c| ≤ 2 * K := by
      have hsub_int : U x' - c = ∫ y in (0 : ℝ)..1, (U x' - U y) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hU_cd.continuous.intervalIntegrable 0 1), intervalIntegral.integral_const,
          smul_eq_mul, hint]
        ring
      rw [hsub_int]
      have h1 : |∫ y in (0 : ℝ)..1, (U x' - U y)| ≤ ∫ y in (0 : ℝ)..1, |U x' - U y| :=
        intervalIntegral.abs_integral_le_integral_abs (f := fun y ↦ U x' - U y) zero_le_one
      have h2 : ∫ y in (0 : ℝ)..1, |U x' - U y| ≤ 2 * K := by
        have h2' : ∫ y in (0 : ℝ)..1, |U x' - U y| ≤ ∫ _ in (0 : ℝ)..1, (2 * K) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.sub hU_cd.continuous).abs.intervalIntegrable 0 1)
            intervalIntegrable_const fun y hy ↦ hU_osc x' y hx'_icc hy
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h2'
      exact h1.trans h2
    calc |U x'| = |(U x' - c) + c| := by ring_nf
      _ ≤ |U x' - c| + |c| := abs_add_le _ _
      _ ≤ 2 * K + |c| := by linarith [hdiff_c]
      _ ≤ M := by dsimp only [M]; linarith
  refine ⟨hU_bound, fun x ↦ (hU'_le_K x).trans ?_, hint_abs_le.trans ?_⟩ <;>
    · dsimp only [M]
      linarith [abs_nonneg c, hK_nonneg]

end UniformBounds

/-! ### Unconditional zero-forcing well-posedness and sharpness witnesses -/

section ZeroForceAndSharpness

private lemma eq_zero_on_Icc_of_continuous_nonneg_integral_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x : ℝ, 0 ≤ f x)
    (hf_int : ∫ x in (0 : ℝ)..1, f x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f x / 2) (by linarith)
  set a' : ℝ := max 0 (x - δ / 2)
  set b' : ℝ := min 1 (x + δ / 2)
  have ha'_lt : a' < b' := by
    have h1 : x - δ / 2 < x + δ / 2 := by linarith
    have h2 : x - δ / 2 < 1 := by linarith [hx.2]
    have h3 : (0 : ℝ) < x + δ / 2 := by linarith [hx.1]
    exact lt_min (max_lt zero_lt_one h2) (max_lt h3 h1)
  have hsub_pos : ∀ y ∈ Ioo a' b', 0 < f y := fun y hy ↦ by
    have hy_ball : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have hyl : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have hyr : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hball hy_ball)
    linarith
  have hpos_sub : 0 < ∫ y in a'..b', f y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf_cont.intervalIntegrable a' b')
      hsub_pos ha'_lt
  have hmono : ∫ y in a'..b', f y ≤ ∫ y in (0 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_of_le ha'_lt.le, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ hf_nn)
      (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _) h)
  linarith

/-- **Unconditional zero-forcing well-posedness (`F = 0`, space-time):**
for every `ε > 0` and `c ∈ ℝ`, the constant field `u(x, t) = c` is the unique
$\mathbb{Z}^2$-periodic classical solution of
$\partial_t u - \varepsilon \partial_{xx} u + u \partial_x u = 0$ with spatial mean `c`
(proved by energy dissipation $E'(t) = -\varepsilon \int_0^1 u_x^2\,dx \le 0$). -/
theorem periodicViscousBurgers_zero_force {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry fun _ _ : ℝ ↦ c) ∧
      IsPeriodicViscousBurgersSol ε (fun _ _ ↦ 0) c (fun _ _ ↦ c) ∧
      ∀ u : ℝ → ℝ → ℝ, IsPeriodicViscousBurgersSol ε (fun _ _ ↦ 0) c u → u = fun _ _ ↦ c := by
  have h0d : (deriv fun _ : ℝ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  have h0d2 : (Function.uncurry fun x (_ : ℝ) ↦ deriv (deriv fun _ : ℝ ↦ c) x) = fun _ ↦ 0 := by
    ext ⟨x, t⟩
    simp [Function.uncurry, h0d]
  have hconst_sol : IsPeriodicViscousBurgersSol ε (fun _ _ ↦ 0) c (fun _ _ ↦ c) := by
    refine ⟨hε, fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuous_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [deriv_const]
      exact (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
    · rw [h0d2]
      exact continuous_const
    · simp only [deriv_const]
      exact (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
    · intro x t
      refine ⟨differentiableAt_const c, ?_, differentiableAt_const c⟩
      rw [h0d]
      exact differentiableAt_const (0 : ℝ)
    · intro x t
      simp
    · intro t
      simp
  refine ⟨contDiff_const, hconst_sol, fun u hu ↦ ?_⟩
  let w : ℝ → ℝ → ℝ := fun x t ↦ u x t - c
  let wx : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
  let wt : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun s ↦ u x s) t
  have hw_x_per : ∀ t : ℝ, Function.Periodic (fun x ↦ w x t) 1 := fun t x ↦ by
    simp [w, hu.periodic_space t x]
  have hwx_eq : ∀ x t : ℝ, deriv (fun y ↦ w y t) x = wx x t := fun x t ↦ by
    change deriv (fun y ↦ u y t - c) x = deriv (fun y ↦ u y t) x
    exact ((hu.differentiableAt x t).1.hasDerivAt.sub_const c).deriv
  have hwt_eq : ∀ x t : ℝ, deriv (fun s ↦ w x s) t = wt x t := fun x t ↦ by
    change deriv (fun s ↦ u x s - c) t = deriv (fun s ↦ u x s) t
    exact ((hu.differentiableAt x t).2.2.hasDerivAt.sub_const c).deriv
  have hw_int : ∀ t : ℝ, ∫ x in (0 : ℝ)..1, w x t = 0 := fun t ↦ by
    have hint : ∫ x in (0 : ℝ)..1, (u x t - c) =
        (∫ x in (0 : ℝ)..1, u x t) - ∫ _ in (0 : ℝ)..1, c :=
      intervalIntegral.integral_sub
        ((hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          0 1)
        intervalIntegrable_const
    dsimp only [w]
    rw [hint, hu.integral_eq t, intervalIntegral.integral_const, smul_eq_mul]
    ring
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, (w x t) ^ 2
  have hE_per : Function.Periodic E 1 := fun t ↦ by
    simp only [E, w, hu.periodic_time _ t]
  have hE_deriv : ∀ t₀ : ℝ, HasDerivAt E (-ε * ∫ x in (0 : ℝ)..1, (wx x t₀) ^ 2) t₀ := by
    intro t₀
    let K : Set ℝ := Metric.closedBall t₀ 1
    have hK_nhds : K ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ zero_lt_one
    have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall t₀ 1)
    have hcont_deriv_integrand :
        Continuous (Function.uncurry fun x t ↦ 2 * w x t * wt x t) :=
      ((continuous_const.mul (hu.continuous_uncurry.sub continuous_const)).mul
        hu.continuous_deriv_time)
    obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont_deriv_integrand.continuousOn
    have hmeas1 : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x ↦ (w x t) ^ 2) (volume.restrict (uIoc (0 : ℝ) 1)) :=
      Eventually.of_forall fun t ↦
        (((hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).sub
          continuous_const).pow 2).aestronglyMeasurable
    have hint1 : IntervalIntegrable (fun x ↦ (w x t₀) ^ 2) volume 0 1 :=
      (((hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).sub
        continuous_const).pow 2).intervalIntegrable 0 1
    have hmeas2 : AEStronglyMeasurable (fun x ↦ 2 * w x t₀ * wt x t₀)
        (volume.restrict (uIoc (0 : ℝ) 1)) :=
      ((continuous_const.mul ((hu.continuous_uncurry.comp (continuous_id.prodMk
        continuous_const)).sub continuous_const)).mul
        (hu.continuous_deriv_time.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        ∀ t ∈ K, ‖2 * w x t * wt x t‖ ≤ max B 0 :=
      ae_of_all _ fun x hx t ht ↦
        (hB (x, t) ⟨by simpa [uIoc_of_le zero_le_one] using Ioc_subset_Icc_self hx, ht⟩).trans
          (le_max_left _ _)
    have hdiff : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        ∀ t ∈ K, HasDerivAt (fun s ↦ (w x s) ^ 2) (2 * w x t * wt x t) t :=
      ae_of_all _ fun x _ t _ ↦ by
        have hws : HasDerivAt (fun s ↦ w x s) (wt x t) t := by
          rw [← hwt_eq x t]
          exact ((hu.differentiableAt x t).2.2.sub_const c).hasDerivAt
        exact (hws.pow 2).congr_deriv (by ring)
    obtain ⟨_, hderiv_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hK_nhds hmeas1 hint1 hmeas2 hbound intervalIntegrable_const hdiff
    have hcalc : (∫ x in (0 : ℝ)..1, 2 * w x t₀ * wt x t₀) =
        -2 * ε * ∫ x in (0 : ℝ)..1, (wx x t₀) ^ 2 := by
      have hpde_pt : ∀ x : ℝ, 2 * w x t₀ * wt x t₀ =
          2 * ε * (w x t₀ * deriv (fun y ↦ wx y t₀) x) - 2 * w x t₀ * u x t₀ * wx x t₀ := by
        intro x
        have hp := hu.pde_eq x t₀
        rw [viscousBurgersResidual_apply, deriv_const] at hp
        have hwt_val : wt x t₀ = ε * deriv (fun y ↦ wx y t₀) x - u x t₀ * wx x t₀ := by
          dsimp only [wt, wx]
          linarith
        rw [hwt_val]
        ring
      have hterm1 : ∫ x in (0 : ℝ)..1, (w x t₀ * deriv (fun y ↦ wx y t₀) x) =
          -(∫ x in (0 : ℝ)..1, (wx x t₀) ^ 2) := by
        have hc1 : Continuous (fun y ↦ w y t₀) :=
          (hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const)).sub
            continuous_const
        have hc2 : Continuous (fun y ↦ wx y t₀) :=
          hu.continuous_deriv_space.comp (continuous_id.prodMk continuous_const)
        have hc3 : Continuous (fun y ↦ deriv (fun z ↦ wx z t₀) y) :=
          hu.continuous_deriv_deriv_space.comp (continuous_id.prodMk continuous_const)
        have hibp : ∫ x in (0 : ℝ)..1, (w x t₀ * deriv (fun y ↦ wx y t₀) x + wx x t₀ * wx x t₀) =
            w 1 t₀ * wx 1 t₀ - w 0 t₀ * wx 0 t₀ := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun y ↦ w y t₀ * wx y t₀)
            (f' := fun y ↦ w y t₀ * deriv (fun z ↦ wx z t₀) y + wx y t₀ * wx y t₀)
            (fun x _ ↦ ?_)
            (((hc1.mul hc3).add (hc2.mul hc2)).intervalIntegrable 0 1)
          have hdw : HasDerivAt (fun y ↦ w y t₀) (wx x t₀) x := by
            rw [← hwx_eq x t₀]
            exact ((hu.differentiableAt x t₀).1.sub_const c).hasDerivAt
          have hdwx : HasDerivAt (fun y ↦ wx y t₀) (deriv (fun z ↦ wx z t₀) x) x :=
            (hu.differentiableAt x t₀).2.1.hasDerivAt
          exact (hdw.mul hdwx).congr_deriv (by ring)
        have hwx_per : wx 1 t₀ = wx 0 t₀ := by
          have hshift : (fun y ↦ u (y + 1) t₀) = fun y ↦ u y t₀ :=
            funext (hu.periodic_space t₀)
          simpa [wx, hshift] using (deriv_comp_add_const (fun y ↦ u y t₀) 1 0).symm
        have hw_per1 : w 1 t₀ = w 0 t₀ := by simpa using hw_x_per t₀ 0
        rw [hw_per1, hwx_per, sub_self] at hibp
        have hadd : ∫ x in (0 : ℝ)..1, (w x t₀ * deriv (fun y ↦ wx y t₀) x + wx x t₀ * wx x t₀) =
            (∫ x in (0 : ℝ)..1, w x t₀ * deriv (fun y ↦ wx y t₀) x) +
              ∫ x in (0 : ℝ)..1, wx x t₀ * wx x t₀ :=
          intervalIntegral.integral_add (μ := volume)
            ((hc1.mul hc3).intervalIntegrable 0 1) ((hc2.mul hc2).intervalIntegrable 0 1)
        have hsq_eq : (∫ x in (0 : ℝ)..1, wx x t₀ * wx x t₀) =
            ∫ x in (0 : ℝ)..1, (wx x t₀) ^ 2 := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          ring
        linarith
      have hterm2 : ∫ x in (0 : ℝ)..1, (2 * w x t₀ * u x t₀ * wx x t₀) = 0 := by
        let G : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * (w x t₀) ^ 3 + c * (w x t₀) ^ 2
        have hG_deriv : ∀ x : ℝ, HasDerivAt G (2 * w x t₀ * u x t₀ * wx x t₀) x := fun x ↦ by
          have hdw : HasDerivAt (fun y ↦ w y t₀) (wx x t₀) x := by
            rw [← hwx_eq x t₀]
            exact ((hu.differentiableAt x t₀).1.sub_const c).hasDerivAt
          have h1 := ((hdw.pow 3).const_mul (2 / 3 : ℝ)).add ((hdw.pow 2).const_mul c)
          have huw : u x t₀ = w x t₀ + c := by dsimp [w]; ring
          exact h1.congr_deriv (by rw [huw]; ring)
        have hcont_t2 : Continuous (fun x ↦ 2 * w x t₀ * u x t₀ * wx x t₀) :=
          (((continuous_const.mul ((hu.continuous_uncurry.comp
            (continuous_id.prodMk continuous_const)).sub continuous_const)).mul
            (hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const))).mul
            (hu.continuous_deriv_space.comp (continuous_id.prodMk continuous_const)))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
          (hcont_t2.intervalIntegrable 0 1)]
        have hw1 : w 1 t₀ = w 0 t₀ := by simpa using hw_x_per t₀ 0
        simp [G, hw1]
      have hfn : (fun x ↦ 2 * w x t₀ * wt x t₀) =
          fun x ↦ 2 * ε * (w x t₀ * deriv (fun y ↦ wx y t₀) x) -
            2 * w x t₀ * u x t₀ * wx x t₀ :=
        funext hpde_pt
      have hc_a : Continuous (fun x ↦ 2 * ε * (w x t₀ * deriv (fun y ↦ wx y t₀) x)) :=
        continuous_const.mul (((hu.continuous_uncurry.comp
          (continuous_id.prodMk continuous_const)).sub continuous_const).mul
          (hu.continuous_deriv_deriv_space.comp (continuous_id.prodMk continuous_const)))
      have hc_b : Continuous (fun x ↦ 2 * w x t₀ * u x t₀ * wx x t₀) :=
        (((continuous_const.mul ((hu.continuous_uncurry.comp
          (continuous_id.prodMk continuous_const)).sub continuous_const)).mul
          (hu.continuous_uncurry.comp (continuous_id.prodMk continuous_const))).mul
          (hu.continuous_deriv_space.comp (continuous_id.prodMk continuous_const)))
      rw [hfn, intervalIntegral.integral_sub (hc_a.intervalIntegrable 0 1)
        (hc_b.intervalIntegrable 0 1), intervalIntegral.integral_const_mul, hterm1, hterm2]
      ring
    exact (hderiv_int.const_mul (1 / 2 : ℝ)).congr_deriv (by rw [hcalc]; ring)
  have hE_anti : Antitone E := antitone_of_hasDerivAt_nonpos hE_deriv fun t ↦ by
    change -ε * ∫ x in (0 : ℝ)..1, (wx x t) ^ 2 ≤ 0
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (wx x t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    nlinarith [hε]
  have hE_const : ∀ t ∈ Icc (0 : ℝ) 1, E t = E 0 := fun t ht ↦ by
    have h1 : E t ≤ E 0 := hE_anti ht.1
    have h2 : E 1 ≤ E t := hE_anti ht.2
    have hper1 : E 1 = E 0 := by simpa using hE_per 0
    linarith
  have hE_deriv_zero : ∀ t ∈ Ioo (0 : ℝ) 1, deriv E t = 0 := fun t ht ↦ by
    have hev : E =ᶠ[𝓝 t] fun _ ↦ E 0 := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun s hs ↦ hE_const s (Ioo_subset_Icc_self hs)
    rw [hev.deriv_eq, deriv_const]
  have hwx_zero_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, wx x t = 0 := by
    intro t ht x hx
    have hdt := (hE_deriv t).deriv
    rw [hE_deriv_zero t ht] at hdt
    have hint0 : ∫ y in (0 : ℝ)..1, (wx y t) ^ 2 = 0 := by
      nlinarith [hε]
    have hc_sq : Continuous (fun y ↦ (wx y t) ^ 2) :=
      (hu.continuous_deriv_space.comp (continuous_id.prodMk continuous_const)).pow 2
    exact sq_eq_zero_iff.mp (eq_zero_on_Icc_of_continuous_nonneg_integral_zero hc_sq
      (fun y ↦ sq_nonneg _) hint0 x hx)
  have hwx_zero_all : ∀ x t : ℝ, wx x t = 0 := fun x t ↦ by
    have hwx_per : Function.Periodic (fun y ↦ wx y t) 1 := fun y ↦ by
      have hshift : (fun z ↦ u (z + 1) t) = fun z ↦ u z t := funext (hu.periodic_space t)
      simpa [wx, hshift] using (deriv_comp_add_const (fun z ↦ u z t) 1 y).symm
    obtain ⟨x', hx', hxx'⟩ := hwx_per.exists_mem_Ico₀ zero_lt_one x
    rw [hxx']
    have hx'_icc : x' ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx'
    have hcont_t : Continuous (fun s ↦ wx x' s) :=
      hu.continuous_deriv_space.comp (continuous_const.prodMk continuous_id)
    have hper_t : Function.Periodic (fun s ↦ wx x' s) 1 := fun s ↦ by
      have hshift : (fun y ↦ u y (s + 1)) = fun y ↦ u y s := funext fun y ↦ hu.periodic_time y s
      simp only [wx, hshift]
    obtain ⟨s', hs', hss'⟩ := hper_t.exists_mem_Ico₀ zero_lt_one t
    rw [hss']
    rcases eq_or_lt_of_le hs'.1 with rfl | hs'_pos
    · have hlim : Tendsto (fun s ↦ wx x' s) (𝓝[>] 0) (𝓝 (wx x' 0)) :=
        hcont_t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), wx x' s = 0 := Filter.eventually_of_mem
        (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hwx_zero_Ioo s hs x' hx'_icc
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun s hs ↦ hs.symm))
    · exact hwx_zero_Ioo s' ⟨hs'_pos, hs'.2⟩ x' hx'_icc
  ext x t
  have hw_const_x : ∀ y : ℝ, w y t = w 0 t := fun y ↦ by
    apply is_const_of_deriv_eq_zero (fun z ↦ (hu.differentiableAt z t).1.sub_const c)
    intro z
    rw [hwx_eq z t]
    exact hwx_zero_all z t
  have hw0 : w 0 t = 0 := by
    have h0 := hw_int t
    simp_rw [hw_const_x] at h0
    simpa [intervalIntegral.integral_const] using h0
  have hwx0 := hw_const_x x
  rw [hw0] at hwx0
  exact sub_eq_zero.mp hwx0

/-- **Unconditional zero-forcing well-posedness (`F₀ = 0`, steady):**
for every `ε > 0` and `c ∈ ℝ`, the constant profile `U(x) = c` is the unique $1$-periodic steady
classical solution of $-\bigl(\varepsilon U'' - U U'\bigr) = 0$ with spatial mean `c`. -/
theorem steadyViscousBurgers_zero_force {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ContDiff ℝ ∞ (fun _ : ℝ ↦ c) ∧
      IsSteadyPeriodicViscousBurgersSol ε (fun _ ↦ 0) c (fun _ ↦ c) ∧
      ∀ U : ℝ → ℝ, IsSteadyPeriodicViscousBurgersSol ε (fun _ ↦ 0) c U → U = fun _ ↦ c := by
  have hsol : IsSteadyPeriodicViscousBurgersSol ε (fun _ ↦ 0) c (fun _ ↦ c) :=
    ⟨hε, fun _ ↦ rfl, contDiff_const, fun x ↦ by simp, by simp⟩
  refine ⟨contDiff_const, hsol, fun U hU ↦ ?_⟩
  have huniq := (periodicViscousBurgers_zero_force hε c).2.2 (fun x _ ↦ U x)
  have heq := huniq (by simpa using hU.lift)
  ext x
  exact congrFun (congrFun heq x) 0

/-- **Viscosity-positivity sharpness witness (`ε = 0` non-uniqueness):**
for the smooth $1$-periodic forcing potential $F_0(x) = \frac{1}{2} \cos^2(2\pi x)$ at zero
viscosity $\varepsilon = 0$, the two distinct $C^\infty$ $1$-periodic zero-mean profiles
$U_\pm(x) = \pm \cos(2\pi x)$ both solve `-viscousBurgersSpatialOp 0 U_± x = deriv F₀ x`
(and lift to $\mathbb{Z}^2$-periodic inviscid Burgers solutions), yet $U_+(0) \ne U_-(0)$. -/
theorem exists_inviscid_periodic_steady_nonunique :
    let F₀ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.cos (2 * π * x)) ^ 2
    let U₁ : ℝ → ℝ := fun x ↦ Real.cos (2 * π * x)
    let U₂ : ℝ → ℝ := fun x ↦ -Real.cos (2 * π * x)
    ContDiff ℝ ∞ F₀ ∧ Function.Periodic F₀ 1 ∧
      ContDiff ℝ ∞ U₁ ∧ Function.Periodic U₁ 1 ∧ (∫ x in (0 : ℝ)..1, U₁ x) = 0 ∧
      ContDiff ℝ ∞ U₂ ∧ Function.Periodic U₂ 1 ∧ (∫ x in (0 : ℝ)..1, U₂ x) = 0 ∧
      (∀ x : ℝ, -viscousBurgersSpatialOp 0 U₁ x = deriv F₀ x) ∧
      (∀ x : ℝ, -viscousBurgersSpatialOp 0 U₂ x = deriv F₀ x) ∧
      (∀ x t : ℝ, viscousBurgersResidual 0 (fun y _ ↦ U₁ y) x t = deriv F₀ x) ∧
      (∀ x t : ℝ, viscousBurgersResidual 0 (fun y _ ↦ U₂ y) x t = deriv F₀ x) ∧
      U₁ 0 ≠ U₂ 0 := by
  intro F₀ U₁ U₂
  have hF_cd : ContDiff ℝ ∞ F₀ :=
    contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow 2)
  have hU₁_cd : ContDiff ℝ ∞ U₁ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hU₂_cd : ContDiff ℝ ∞ U₂ := hU₁_cd.neg
  have hU₁_per : Function.Periodic U₁ 1 := fun x ↦ by
    dsimp only [U₁]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hF_per : Function.Periodic F₀ 1 := fun x ↦ by
    dsimp only [F₀]
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hU₂_per : Function.Periodic U₂ 1 := fun x ↦ by
    dsimp only [U₂]
    have h1 := hU₁_per x
    dsimp only [U₁] at h1
    rw [h1]
  have hint1 : ∫ x in (0 : ℝ)..1, U₁ x = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.sin (2 * π * y) / (2 * π)) (U₁ x) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * π)
      have h0 := (Real.hasDerivAt_sin (2 * π * x)).comp x hlin
      have hne : 2 * π ≠ 0 := by positivity
      exact (h0.div_const (2 * π)).congr_deriv (by dsimp only [U₁]; field_simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      (hU₁_cd.continuous.intervalIntegrable 0 1)]
    simp
  have hint2 : ∫ x in (0 : ℝ)..1, U₂ x = 0 := by
    simp only [U₂, intervalIntegral.integral_neg]
    rw [hint1, neg_zero]
  have hdU₁ : ∀ x : ℝ, deriv U₁ x = -(2 * π) * Real.sin (2 * π * x) := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have h0 : HasDerivAt U₁ (-Real.sin (2 * π * x) * (2 * π)) x :=
      (Real.hasDerivAt_cos (2 * π * x)).comp x hlin
    exact (h0.congr_deriv (by ring)).deriv
  have hdU₂ : ∀ x : ℝ, deriv U₂ x = 2 * π * Real.sin (2 * π * x) := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have h0 : HasDerivAt U₂ (-(-Real.sin (2 * π * x) * (2 * π))) x :=
      ((Real.hasDerivAt_cos (2 * π * x)).comp x hlin).neg
    exact (h0.congr_deriv (by ring)).deriv
  have hdF : ∀ x : ℝ, deriv F₀ x =
      -(2 * π) * Real.cos (2 * π * x) * Real.sin (2 * π * x) := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * π * y) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have h0 : HasDerivAt F₀
        ((1 / 2 : ℝ) * (2 * (Real.cos (2 * π * x)) ^ 1 * (-Real.sin (2 * π * x) * (2 * π)))) x :=
      (((Real.hasDerivAt_cos (2 * π * x)).comp x hlin).pow 2).const_mul (1 / 2 : ℝ)
    exact (h0.congr_deriv (by ring)).deriv
  refine ⟨hF_cd, hF_per, hU₁_cd, hU₁_per, hint1, hU₂_cd, hU₂_per, hint2,
    fun x ↦ ?_, fun x ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, ?_⟩
  · simp [viscousBurgersSpatialOp_apply, U₁, hdU₁ x, hdF x]
    ring
  · simp [viscousBurgersSpatialOp_apply, U₂, hdU₂ x, hdF x]
    ring
  · simp [viscousBurgersResidual_apply, U₁, hdU₁ x, hdF x]
    ring
  · simp [viscousBurgersResidual_apply, U₂, hdU₂ x, hdF x]
    ring
  · simp [U₁, U₂]
    linarith

/-- **Mean-dependence sharpness witness:** no uniform bound `M > 0` for
`IsSteadyPeriodicViscousBurgersSol` can be chosen independently of the spatial mean `c`: for
every `M > 0`, the zero-force constant solution with `c = M + 1` and `ε = 1` exceeds `M`. -/
theorem not_uniform_steady_bound_independent_of_mean :
    ¬ ∃ M > 0, ∀ (c ε : ℝ) (U : ℝ → ℝ),
      IsSteadyPeriodicViscousBurgersSol ε (fun _ ↦ 0) c U → |U 0| ≤ M := by
  rintro ⟨M, hM_pos, hbound⟩
  have hle := hbound (M + 1) 1 (fun _ ↦ M + 1) (steadyViscousBurgers_zero_force one_pos (M + 1)).2.1
  rw [abs_of_pos (by linarith)] at hle
  linarith

end ZeroForceAndSharpness

end PDE
