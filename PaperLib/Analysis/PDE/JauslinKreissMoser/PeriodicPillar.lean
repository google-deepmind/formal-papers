module

public import PaperLib.Analysis.PDE.JauslinKreissMoser.Basic

import PaperLib.Analysis.PDE.JauslinKreissMoser.ColeHopfPropagator
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Jauslin–Kreiss–Moser Periodic Forced Viscous Burgers Pillar

Global existence and uniqueness theorem of Jauslin, Kreiss, and Moser (1999) for
$\mathbb{Z}^2$-periodic solutions of the forced one-dimensional viscous Burgers equation
$\partial_t u - \varepsilon \partial_{xx} u + u \partial_x u = \partial_x F(x, t)$ with prescribed
spatial mean $c \in \mathbb{R}$, together with its time-independent forcing reduction to steady
$1$-periodic solutions satisfying viscosity-uniform bounds and base-case / inviscid sharpness
theorems, all proved under standard Lean axioms.

## Main declarations

* `PDE.jauslinKreissMoser_periodic_viscousBurgers`: global existence, $C^\infty$ smoothness, and
  uniqueness theorem of Jauslin–Kreiss–Moser (1999) for smooth $\mathbb{Z}^2$-periodic forcing
  potentials $F(x, t)$ and positive viscosity $\varepsilon > 0$.
* `PDE.jauslinKreissMoser_steady_viscousBurgers`: reduction to time-independent $1$-periodic
  potentials $F_0 \in C^\infty(\mathbb{R})$, yielding a unique $t$-independent steady $1$-periodic
  solution $U \in C^\infty(\mathbb{R})$ with viscosity-uniform bounds $|U| \le M$, $U' \le M$, and
  $\int_0^1 |U'| \le M$.
* `PDE.jauslinKreissMoser_zeroForce_unconditional`: zero-forcing base-case verification of
  `PDE.jauslinKreissMoser_periodic_viscousBurgers` at $F \equiv 0$.
* `PDE.not_jauslinKreissMoser_periodic_inviscid_unique`: counterexample at $\varepsilon = 0$
  showing why $\varepsilon > 0$ is sharp for uniqueness.

## References

* Quansen Jiu, Yuhan Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
  Constructive Example*, arXiv:2608.05677 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE

open Filter Set Topology TauCeti.PDE
open scoped ContDiff Interval

/-! ### Base-case and inviscid sharpness theorems -/

section Witnesses

/-- Base-case verification (under standard Lean axioms) of the Jauslin–Kreiss–Moser
$\mathbb{Z}^2$-periodic conclusion for zero forcing potential $F \equiv 0$: for any
$\varepsilon > 0$ and $c \in \mathbb{R}$, the constant profile $u \equiv c$ is the unique
$\mathbb{Z}^2$-periodic classical solution with mean $c$. -/
theorem jauslinKreissMoser_zeroForce_unconditional
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      IsPeriodicViscousBurgersSol ε (fun _ _ ↦ 0) c u ∧
      ∀ u' : ℝ → ℝ → ℝ, IsPeriodicViscousBurgersSol ε (fun _ _ ↦ 0) c u' → u' = u :=
  ⟨fun _ _ ↦ c, periodicViscousBurgers_zero_force hε c⟩

/-- Sharpness witness (under standard Lean axioms): dropping $\varepsilon > 0$ in the
Jauslin–Kreiss–Moser theorem destroys uniqueness even for smooth $1$-periodic zero-mean steady
potentials $F_0(x) = \frac{1}{2} \cos^2(2\pi x)$ at $\varepsilon = 0$, where both
$\pm \cos(2\pi x)$ solve the inviscid forced equation with zero spatial mean. -/
theorem not_jauslinKreissMoser_periodic_inviscid_unique :
    ∃ (F₀ U₁ U₂ : ℝ → ℝ),
      ContDiff ℝ ∞ F₀ ∧ Function.Periodic F₀ 1 ∧
      ContDiff ℝ ∞ U₁ ∧ Function.Periodic U₁ 1 ∧ (∫ x in (0 : ℝ)..1, U₁ x) = 0 ∧
      ContDiff ℝ ∞ U₂ ∧ Function.Periodic U₂ 1 ∧ (∫ x in (0 : ℝ)..1, U₂ x) = 0 ∧
      (∀ x t : ℝ, viscousBurgersResidual 0 (fun y _ ↦ U₁ y) x t = deriv F₀ x) ∧
      (∀ x t : ℝ, viscousBurgersResidual 0 (fun y _ ↦ U₂ y) x t = deriv F₀ x) ∧
      U₁ ≠ U₂ := by
  have h := exists_inviscid_periodic_steady_nonunique
  dsimp only at h
  rcases h with ⟨hF_cd, hF_per, hU₁_cd, hU₁_per, hint1, hU₂_cd, hU₂_per, hint2, _, _, hp1, hp2, hne⟩
  exact ⟨_, _, _, hF_cd, hF_per, hU₁_cd, hU₁_per, hint1, hU₂_cd, hU₂_per, hint2, hp1, hp2,
    fun heq ↦ hne (congrFun heq 0)⟩

end Witnesses

/-! ### Jauslin–Kreiss–Moser periodic forced viscous Burgers theorem -/

section PeriodicTheorem

/-- **Jauslin–Kreiss–Moser (1999) global existence and uniqueness of $\mathbb{Z}^2$-periodic
forced viscous Burgers solutions** (H. R. Jauslin, H.-O. Kreiss, and J. Moser, *On the Forced
Burgers Equation with Periodic Boundary Conditions*, Proc. Symp. Pure Math. 65, 1999).
For every positive viscosity $\varepsilon > 0$, every smooth potential
$F \in C^\infty(\mathbb{R}^2)$ of period $1$ in both space and time, and every fixed spatial mean
$c \in \mathbb{R}$, the forced viscous Burgers equation
$\partial_t u - \varepsilon \partial_{xx} u + u \partial_x u = \partial_x F$
admits a unique $\mathbb{Z}^2$-periodic classical solution $u$, and
$u \in C^\infty(\mathbb{R}^2)$. -/
theorem jauslinKreissMoser_periodic_viscousBurgers
    (ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ → ℝ)
    (hF_smooth : ContDiff ℝ ∞ (Function.uncurry F))
    (hFx_per : ∀ t : ℝ, Function.Periodic (fun x ↦ F x t) 1)
    (hFt_per : ∀ x : ℝ, Function.Periodic (fun t ↦ F x t) 1)
    (c : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      IsPeriodicViscousBurgersSol ε F c u ∧
      ∀ u' : ℝ → ℝ → ℝ, IsPeriodicViscousBurgersSol ε F c u' → u' = u :=
  exists_unique_periodic_viscousBurgers_via_coleHopf ε hε F hF_smooth hFx_per hFt_per c

end PeriodicTheorem

/-! ### Steady time-independent forcing corollary -/

section Corollaries

/-- **Jauslin–Kreiss–Moser steady periodic reduction and viscosity-uniform bounds:**
for any smooth $1$-periodic potential $F_0 \in C^\infty(\mathbb{R})$ and fixed mean
$c \in \mathbb{R}$, there exists $M > 0$ independent of $\varepsilon$ such that for every
$\varepsilon > 0$, the unique $\mathbb{Z}^2$-periodic solution $u$ of
`PDE.jauslinKreissMoser_periodic_viscousBurgers` with potential $F(x, t) = F_0(x)$ is independent
of $t$, equals the unique $1$-periodic steady classical solution $U \in C^\infty(\mathbb{R})$ of
$-\bigl(\varepsilon U'' - U U'\bigr) = F_0'$ with mean $c$, and satisfies $|U(x)| \le M$,
$U'(x) \le M$, and $\int_0^1 |U'(x)|\,dx \le M$. -/
theorem jauslinKreissMoser_steady_viscousBurgers
    (F₀ : ℝ → ℝ) (hF₀_smooth : ContDiff ℝ ∞ F₀)
    (hF₀_per : Function.Periodic F₀ 1) (c : ℝ) :
    ∃ M > 0, ∀ (ε : ℝ), 0 < ε →
      ∃ (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ),
        ContDiff ℝ ∞ (Function.uncurry u) ∧
        IsPeriodicViscousBurgersSol ε (fun x _ ↦ F₀ x) c u ∧
        ContDiff ℝ ∞ U ∧
        IsSteadyPeriodicViscousBurgersSol ε F₀ c U ∧
        (∀ x : ℝ, Filter.Tendsto (fun t ↦ u x t) Filter.atTop (𝓝 (U x))) ∧
        (∀ U' : ℝ → ℝ, IsSteadyPeriodicViscousBurgersSol ε F₀ c U' → U' = U) ∧
        (∀ x : ℝ, |U x| ≤ M) ∧
        (∀ x : ℝ, deriv U x ≤ M) ∧
        (∫ x in (0 : ℝ)..1, |deriv U x|) ≤ M := by
  obtain ⟨M, hM_pos, hM_bounds⟩ :=
    steadyViscousBurgers_uniform_bounds F₀ (hF₀_smooth.of_le (by simp)) c
  refine ⟨M, hM_pos, fun ε hε ↦ ?_⟩
  let F : ℝ → ℝ → ℝ := fun x _ ↦ F₀ x
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry F) := hF₀_smooth.comp contDiff_fst
  obtain ⟨u, hu_smooth, hu_sol, hu_uniq⟩ := jauslinKreissMoser_periodic_viscousBurgers
    ε hε F hF_smooth (fun _ ↦ hF₀_per) (fun _ _ ↦ rfl) c
  have hshift : ∀ x t τ : ℝ, u x (t + τ) = u x t := fun x t τ ↦ by
    have heq := hu_uniq (fun y s ↦ u y (s + τ)) (hu_sol.comp_add_time τ)
    exact congrFun (congrFun heq x) t
  have hu_indep : ∀ x t : ℝ, u x t = u x 0 := fun x t ↦ by
    simpa using hshift x 0 t
  let U : ℝ → ℝ := fun x ↦ u x 0
  have hU_smooth : ContDiff ℝ ∞ U := by
    have hcomp : U = (Function.uncurry u) ∘ fun x : ℝ ↦ (x, (0 : ℝ)) := rfl
    rw [hcomp]
    exact hu_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hU_steady : IsSteadyPeriodicViscousBurgersSol ε F₀ c U := by
    rw [isSteadyPeriodicViscousBurgersSol_iff]
    refine ⟨hε, hu_sol.periodic_space 0, hU_smooth.of_le (by simp), fun x ↦ ?_,
      hu_sol.integral_eq 0⟩
    have hpde := hu_sol.pde_eq x 0
    have hconst_t : (fun s ↦ u x s) = fun _ ↦ u x 0 := funext (hu_indep x)
    rw [viscousBurgersResidual_apply, hconst_t, deriv_const, zero_sub] at hpde
    rw [viscousBurgersSpatialOp_apply]
    change -(ε * deriv (deriv (fun y ↦ u y 0)) x - u x 0 * deriv (fun y ↦ u y 0) x) = deriv F₀ x
    linarith
  have hU_uniq : ∀ U' : ℝ → ℝ, IsSteadyPeriodicViscousBurgersSol ε F₀ c U' → U' = U := by
    intro U' hU'
    have heq := hu_uniq (fun x _ ↦ U' x) hU'.lift
    ext x
    exact congrFun (congrFun heq x) 0
  have hlim : ∀ x : ℝ, Filter.Tendsto (fun t ↦ u x t) Filter.atTop (𝓝 (U x)) := fun x ↦ by
    simp_rw [hu_indep x]
    exact tendsto_const_nhds
  obtain ⟨hb1, hb2, hb3⟩ := hM_bounds hU_steady
  exact ⟨u, U, hu_smooth, hu_sol, hU_smooth, hU_steady, hlim, hU_uniq, hb1, hb2, hb3⟩

end Corollaries

end PDE
