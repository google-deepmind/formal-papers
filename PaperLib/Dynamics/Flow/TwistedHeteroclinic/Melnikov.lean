/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fast–Slow Traveling-Wave Systems, Abel Fast Adjoints, and Improper Melnikov Integrals

Building on `PaperLib.Dynamics.Flow.TwistedHeteroclinic.Defs`, this module formalizes
three-dimensional fast–slow traveling-wave vector fields over a generic parameter space `P`,
planar fast subsystems with canonical two-argument nonlinearity $F \colon \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$, Abel's explicit planar fast adjoint variational solution (in both
general integrating-factor and constant-damping forms), the global improper
Fundamental-Theorem-of-Calculus Melnikov splitting identity on $\mathbb{R}$, directional and
slow-variable fast Melnikov integrals and determinants, and singular fast–slow heteroclinic loops.
All declarations in this module are proved strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-dimensional fast–slow and planar fast vector fields
   (`PaperLib.Dynamics.fastSlowVecField`, `PaperLib.Dynamics.planarFastVecField`,
   `PaperLib.Dynamics.planarPhaseCurve`)**: coordinate evaluation lemmas on
   `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` and singular $\varepsilon = 0$
   slow-layer invariance
   (`PaperLib.Dynamics.not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow`: no heteroclinic
   connections between distinct slow layers $x_{-, 2} \neq x_{+, 2}$ at $\varepsilon = 0$).
2. **Abel's planar fast adjoint variational theorem (`PaperLib.Dynamics.dampedFastAdjoint`,
   `PaperLib.Dynamics.abelIntegratingFactor`, `PaperLib.Dynamics.abelFastAdjoint`)**: proof under
   standard Lean axioms that `PaperLib.Dynamics.abelFastAdjoint` and
   `PaperLib.Dynamics.dampedFastAdjoint` solve `Dynamics.IsAdjointVariationalSol` along
   $\xi \mapsto (q(\xi), \dot{q}(\xi))$ with initial value $(\ddot{q}(0), -\dot{q}(0))$
   (`PaperLib.Dynamics.isAdjointVariationalSol_abelFastAdjoint`,
   `PaperLib.Dynamics.isAdjointVariationalSol_dampedFastAdjoint`), together with constant-damping
   equivalence (`PaperLib.Dynamics.dampedFastAdjoint_eq_abelFastAdjoint`) and velocity
   orthogonality (`PaperLib.Dynamics.inner_abelFastAdjoint_velocity_eq_zero`,
   `PaperLib.Dynamics.inner_dampedFastAdjoint_velocity_eq_zero`).
3. **Global improper Melnikov FTC splitting on $\mathbb{R}$
   (`PaperLib.Dynamics.integral_inner_adjoint_inhom_eq_sub_at_zero`)**: if $\psi$ solves
   `Dynamics.IsAdjointVariationalSol` along $L$, $z_u$ solves `Dynamics.IsInhomVariationalSolOn`
   $\dot{z} = L z + h$ on $(-\infty, 0]$ with $\langle \psi(\xi), z_u(\xi) \rangle \to 0$ at
   $-\infty$, $z_s$ solves $\dot{z} = L z + h$ on $[0, +\infty)$ with
   $\langle \psi(\xi), z_s(\xi) \rangle \to 0$ at $+\infty$, and
   $\xi \mapsto \langle \psi(\xi), h(\xi) \rangle$ is Lebesgue integrable on $\mathbb{R}$, then
   $\int_{\mathbb{R}} \langle \psi(\xi), h(\xi) \rangle \, \mathrm{d}\xi =
   \langle \psi(0), z_u(0) - z_s(0) \rangle$.
4. **Directional fast Melnikov integrals and singular fast–slow heteroclinic loops
   (`PaperLib.Dynamics.fastMelnikovIntegral`, `PaperLib.Dynamics.fastMelnikovDir`,
   `PaperLib.Dynamics.fastMelnikovU`, `PaperLib.Dynamics.fastMelnikovDet`,
   `PaperLib.Dynamics.IsFastSlowSingularLoop`)**: scalar evaluation
   (`PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral`), Fréchet-derivative and zero-direction
   identities (`PaperLib.Dynamics.fastMelnikovDir_eq_fderiv`,
   `PaperLib.Dynamics.fastMelnikovDir_zero`), directional determinant antisymmetry
   (`PaperLib.Dynamics.fastMelnikovDet_swap`, `PaperLib.Dynamics.fastMelnikovDet_swap_dirs`),
   and complete singular fast–slow loop predicate (S0)–(S3) with planar heteroclinic connections and
   nonzero Abel adjoints
   (`PaperLib.Dynamics.IsFastSlowSingularLoop.planar_connections_and_adjoints`).

## Main declarations

* `PaperLib.Dynamics.fastSlowVecField`, `PaperLib.Dynamics.planarFastVecField`,
  `PaperLib.Dynamics.planarPhaseCurve`,
  `PaperLib.Dynamics.not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow`.
* `PaperLib.Dynamics.dampedFastAdjoint`, `PaperLib.Dynamics.abelIntegratingFactor`,
  `PaperLib.Dynamics.abelFastAdjoint`, `PaperLib.Dynamics.dampedFastAdjoint_eq_abelFastAdjoint`,
  `PaperLib.Dynamics.inner_abelFastAdjoint_velocity_eq_zero`,
  `PaperLib.Dynamics.inner_dampedFastAdjoint_velocity_eq_zero`,
  `PaperLib.Dynamics.isAdjointVariationalSol_abelFastAdjoint`,
  `PaperLib.Dynamics.isAdjointVariationalSol_dampedFastAdjoint`.
* `PaperLib.Dynamics.integral_Iic_inner_adjoint_inhom_eq_at_zero`,
  `PaperLib.Dynamics.integral_Ioi_inner_adjoint_inhom_eq_neg_at_zero`,
  `PaperLib.Dynamics.integral_inner_adjoint_inhom_eq_sub_at_zero`,
  `PaperLib.Dynamics.integral_inner_adjoint_inhom_global_eq_sub_at_zero`.
* `PaperLib.Dynamics.fastMelnikovIntegral`,
  `PaperLib.Dynamics.fastMelnikovIntegral_eq_neg_integral`,
  `PaperLib.Dynamics.fastMelnikovDir`, `PaperLib.Dynamics.fastMelnikovDir_eq_fderiv`,
  `PaperLib.Dynamics.fastMelnikovDir_zero`, `PaperLib.Dynamics.fastMelnikovU`,
  `PaperLib.Dynamics.fastMelnikovDet`, `PaperLib.Dynamics.fastMelnikovDet_swap`,
  `PaperLib.Dynamics.fastMelnikovDet_swap_dirs`, `PaperLib.Dynamics.IsFastSlowSingularLoop`,
  `PaperLib.Dynamics.IsFastSlowSingularLoop.planar_connections_and_adjoints`.

## References

* C. Kuehn, *Multiple Time Scale Dynamics* (2015), Applied Mathematical Sciences 191, Springer,
  Cham, doi:10.1007/978-3-319-12316-5.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields* (1983), Applied Mathematical Sciences 42, Springer-Verlag, New York,
  doi:10.1007/978-1-4612-1140-2.
* X.-B. Lin, *Using Melnikov's method to solve Silnikov's problems* (1990), Proc. Roy. Soc.
  Edinburgh Sect. A 116, 295–325, doi:10.1017/s0308210500031528.
* B. Deng, *The Bifurcations of Countable Connections from a Twisted Heteroclinic Loop* (1991),
  SIAM J. Math. Anal. 22(3), 653–679, doi:10.1137/0522041.
* B. Sandstede, *Stability of N-fronts bifurcating from a twisted heteroclinic loop and an
  application to the FitzHugh–Nagumo equation* (1998), SIAM J. Math. Anal. 29(1), 183–207,
  doi:10.1137/s0036141096297388.
* Christian Kuehn, Pascal Sedlmeier, *Stability of N-front and N-back solutions in the Barkley
  model*, arXiv:2502.08349 (2025) (source licensed under CC BY 4.0).

## Tags

fast-slow system, Melnikov integral, Abel integrating factor, adjoint variational equation,
heteroclinic loop
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Three-dimensional fast–slow and planar fast vector fields -/

section FastSlowVectorFields

/-- Three-dimensional fast–slow traveling-wave vector field
$\mathcal{V}_{\Phi, \Psi}(p, \varepsilon)(q, s, u) =
(s, \Phi(q, s, u, p), \varepsilon \Psi(q, u, p))$ on `EuclideanSpace ℝ (Fin 3)` for a generic
parameter $p \in P$. -/
@[expose] noncomputable def fastSlowVecField
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1, Φ (x 0) (x 1) (x 2) p, ε * Ψ (x 0) (x 2) p]

/-- Definitional equality for `PaperLib.Dynamics.fastSlowVecField`. -/
lemma fastSlowVecField_def
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fastSlowVecField Φ Ψ p ε x =
      !₂[x 1, Φ (x 0) (x 1) (x 2) p, ε * Ψ (x 0) (x 2) p] := rfl

@[simp, grind =]
theorem fastSlowVecField_apply_zero
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fastSlowVecField Φ Ψ p ε x 0 = x 1 := rfl

@[simp, grind =]
theorem fastSlowVecField_apply_one
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fastSlowVecField Φ Ψ p ε x 1 = Φ (x 0) (x 1) (x 2) p := rfl

@[simp, grind =]
theorem fastSlowVecField_apply_two
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fastSlowVecField Φ Ψ p ε x 2 = ε * Ψ (x 0) (x 2) p := rfl

/-- Planar fast vector field $\mathcal{V}^{\mathrm{fast}}_F(q, s) = (s, F(q, s))$ on
`EuclideanSpace ℝ (Fin 2)` associated with $F \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def planarFastVecField
    (F : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 1, F (p 0) (p 1)]

/-- Definitional equality for `PaperLib.Dynamics.planarFastVecField`. -/
lemma planarFastVecField_def
    (F : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarFastVecField F p = !₂[p 1, F (p 0) (p 1)] := rfl

@[simp, grind =]
theorem planarFastVecField_apply_zero
    (F : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarFastVecField F p 0 = p 1 := rfl

@[simp, grind =]
theorem planarFastVecField_apply_one
    (F : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarFastVecField F p 1 = F (p 0) (p 1) := rfl

/-- Planar phase-space lift $\xi \mapsto (q(\xi), \dot{q}(\xi))$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarPhaseCurve (q : ℝ → ℝ) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q ξ, deriv q ξ]

@[simp, grind =]
theorem planarPhaseCurve_apply_zero (q : ℝ → ℝ) (ξ : ℝ) :
    planarPhaseCurve q ξ 0 = q ξ := rfl

@[simp, grind =]
theorem planarPhaseCurve_apply_one (q : ℝ → ℝ) (ξ : ℝ) :
    planarPhaseCurve q ξ 1 = deriv q ξ := rfl

/-- **Singular Layer Disconnection at $\varepsilon = 0$**: for any $\Phi, \Psi$, parameter $p \in
P$, domain $\Omega$, and any two states $x_-, x_+ \in \mathbb{R}^3$ with distinct slow coordinates
$x_{-, 2} \neq x_{+, 2}$, the $\varepsilon = 0$ fast–slow vector field admits *no* heteroclinic
connection from $x_-$ to $x_+$. -/
theorem not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (p : P) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {xMinus xPlus : EuclideanSpace ℝ (Fin 3)} (hne : xMinus 2 ≠ xPlus 2)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsHeteroclinicConnectionOn (fastSlowVecField Φ Ψ p 0) Ω xMinus xPlus γ := by
  intro hγ
  let proj₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hd0 : ∀ ξ : ℝ, HasDerivAt (fun t ↦ γ t 2) 0 ξ := fun ξ ↦ by
    have hd : HasDerivAt (proj₂ ∘ γ) (proj₂ (fastSlowVecField Φ Ψ p 0 (γ ξ))) ξ :=
      proj₂.hasFDerivAt.comp_hasDerivAt ξ (hγ.isODEIntegralCurveOn.2 ξ)
    simpa [Function.comp_def, proj₂] using hd
  have hconst : ∀ ξ : ℝ, γ ξ 2 = γ 0 2 := fun ξ ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hd0 t).differentiableAt)
      (fun t ↦ (hd0 t).deriv) ξ 0
  have hM : Tendsto (fun ξ ↦ γ ξ 2) atBot (𝓝 (xMinus 2)) :=
    (proj₂.continuous.tendsto xMinus).comp hγ.2.2.2.2.1
  have hP : Tendsto (fun ξ ↦ γ ξ 2) atTop (𝓝 (xPlus 2)) :=
    (proj₂.continuous.tendsto xPlus).comp hγ.2.2.2.2.2
  have hxM : γ 0 2 = xMinus 2 := tendsto_nhds_unique tendsto_const_nhds (hM.congr hconst)
  have hxP : γ 0 2 = xPlus 2 := tendsto_nhds_unique tendsto_const_nhds (hP.congr hconst)
  exact hne (hxM.symm.trans hxP)

end FastSlowVectorFields

/-! ### Abel's planar fast adjoint variational solution -/

section AbelFastAdjoint

/-- Constant-damping planar fast adjoint profile
$\psi^0_{\mathrm{damp}}(c_{\mathrm{damp}}, q)(\xi) = e^{-c_{\mathrm{damp}} \xi}
(\ddot{q}(\xi), -\dot{q}(\xi))$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def dampedFastAdjoint
    (cDamp : ℝ) (q : ℝ → ℝ) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-cDamp * ξ) • !₂[deriv (deriv q) ξ, -deriv q ξ]

/-- Definitional equality for `PaperLib.Dynamics.dampedFastAdjoint`. -/
lemma dampedFastAdjoint_def (cDamp : ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    dampedFastAdjoint cDamp q ξ =
      Real.exp (-cDamp * ξ) • !₂[deriv (deriv q) ξ, -deriv q ξ] := rfl

@[simp, grind =]
theorem dampedFastAdjoint_apply_zero (cDamp : ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    dampedFastAdjoint cDamp q ξ 0 = Real.exp (-cDamp * ξ) * deriv (deriv q) ξ := rfl

@[simp, grind =]
theorem dampedFastAdjoint_apply_one (cDamp : ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    dampedFastAdjoint cDamp q ξ 1 = Real.exp (-cDamp * ξ) * (-deriv q ξ) := rfl

/-- Initial value $\psi^0_{\mathrm{damp}}(c_{\mathrm{damp}}, q)(0) = (\ddot{q}(0), -\dot{q}(0))$. -/
@[simp, grind =]
theorem dampedFastAdjoint_zero (cDamp : ℝ) (q : ℝ → ℝ) :
    dampedFastAdjoint cDamp q 0 = !₂[deriv (deriv q) 0, -deriv q 0] := by
  simp [dampedFastAdjoint_def]

/-- Abel's planar fast integrating factor
$E_F(q)(\xi) = \exp(-\int_0^\xi \partial_s F(q(\tau), \dot{q}(\tau)) \, \mathrm{d}\tau)$. -/
@[expose] noncomputable def abelIntegratingFactor
    (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (-∫ τ in (0 : ℝ)..ξ, deriv (fun s ↦ F (q τ) s) (deriv q τ))

/-- Definitional equality for `PaperLib.Dynamics.abelIntegratingFactor`. -/
lemma abelIntegratingFactor_def (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    abelIntegratingFactor F q ξ =
      Real.exp (-∫ τ in (0 : ℝ)..ξ, deriv (fun s ↦ F (q τ) s) (deriv q τ)) := rfl

@[simp, grind =]
theorem abelIntegratingFactor_zero (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) :
    abelIntegratingFactor F q 0 = 1 := by
  simp [abelIntegratingFactor_def]

/-- Positivity $0 < E_F(q)(\xi)$ of `PaperLib.Dynamics.abelIntegratingFactor`. -/
theorem abelIntegratingFactor_pos (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    0 < abelIntegratingFactor F q ξ :=
  Real.exp_pos _

/-- Abel's general planar fast adjoint profile
$\psi^0_F(q)(\xi) = E_F(q)(\xi) (\ddot{q}(\xi), -\dot{q}(\xi))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def abelFastAdjoint
    (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  abelIntegratingFactor F q ξ • !₂[deriv (deriv q) ξ, -deriv q ξ]

/-- Definitional equality for `PaperLib.Dynamics.abelFastAdjoint`. -/
lemma abelFastAdjoint_def (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    abelFastAdjoint F q ξ =
      abelIntegratingFactor F q ξ • !₂[deriv (deriv q) ξ, -deriv q ξ] := rfl

@[simp, grind =]
theorem abelFastAdjoint_apply_zero (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    abelFastAdjoint F q ξ 0 = abelIntegratingFactor F q ξ * deriv (deriv q) ξ := rfl

@[simp, grind =]
theorem abelFastAdjoint_apply_one (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    abelFastAdjoint F q ξ 1 = abelIntegratingFactor F q ξ * (-deriv q ξ) := rfl

/-- Initial value $\psi^0_F(q)(0) = (\ddot{q}(0), -\dot{q}(0))$. -/
@[simp, grind =]
theorem abelFastAdjoint_zero (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) :
    abelFastAdjoint F q 0 = !₂[deriv (deriv q) 0, -deriv q 0] := by
  simp [abelFastAdjoint_def]

/-- When $F(q_0, s_0) = c_{\mathrm{damp}} s_0 - h(q_0)$, `PaperLib.Dynamics.abelFastAdjoint`
reduces identically to `PaperLib.Dynamics.dampedFastAdjoint cDamp q`. -/
theorem dampedFastAdjoint_eq_abelFastAdjoint
    {F : ℝ → ℝ → ℝ} {cDamp : ℝ} {h : ℝ → ℝ}
    (hF : ∀ q₀ s₀, F q₀ s₀ = cDamp * s₀ - h q₀) (q : ℝ → ℝ) :
    dampedFastAdjoint cDamp q = abelFastAdjoint F q := by
  ext ξ i
  have hpart : ∀ τ : ℝ, deriv (fun s ↦ F (q τ) s) (deriv q τ) = cDamp := fun τ ↦ by
    have heq : (fun s ↦ F (q τ) s) = fun s ↦ cDamp * s - h (q τ) :=
      funext (hF (q τ))
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ cDamp * s - h (q τ)) cDamp (deriv q τ) := by
      simpa using ((hasDerivAt_id (deriv q τ)).const_mul cDamp).sub_const (h (q τ))
    exact hd.deriv
  have hint : -∫ τ in (0 : ℝ)..ξ, deriv (fun s ↦ F (q τ) s) (deriv q τ) = -cDamp * ξ := by
    simp only [hpart, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp only [dampedFastAdjoint_def, abelFastAdjoint_def, abelIntegratingFactor_def, hint]

/-- Pointwise orthogonality $\langle \psi^0_F(\xi), (\dot{q}(\xi), \ddot{q}(\xi)) \rangle = 0$
between Abel's planar fast adjoint and the fast phase velocity. -/
theorem inner_abelFastAdjoint_velocity_eq_zero
    (F : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    ⟪abelFastAdjoint F q ξ, !₂[deriv q ξ, deriv (deriv q) ξ]⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, star_trivial, abelFastAdjoint_apply_zero,
    abelFastAdjoint_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Pointwise orthogonality $\langle \psi^0_{\mathrm{damp}}(\xi), (\dot{q}(\xi), \ddot{q}(\xi))
\rangle = 0$. -/
theorem inner_dampedFastAdjoint_velocity_eq_zero
    (cDamp : ℝ) (q : ℝ → ℝ) (ξ : ℝ) :
    ⟪dampedFastAdjoint cDamp q ξ, !₂[deriv q ξ, deriv (deriv q) ξ]⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, star_trivial, dampedFastAdjoint_apply_zero,
    dampedFastAdjoint_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma hasFDerivAt_toLp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {f₀' f₁' : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ f₀' x) (h₁ : HasFDerivAt f₁ f₁' x) :
    HasFDerivAt (fun y : E ↦ (!₂[f₀ y, f₁ y] : EuclideanSpace ℝ (Fin 2)))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![f₀', f₁'])) x := by
  have hpi : HasFDerivAt (fun y : E ↦ (![f₀ y, f₁ y] : Fin 2 → ℝ))
      (ContinuousLinearMap.pi ![f₀', f₁']) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi

private lemma hasDerivAt_toLp_two {g₀ g₁ : ℝ → ℝ} {g₀' g₁' ξ : ℝ}
    (h₀ : HasDerivAt g₀ g₀' ξ) (h₁ : HasDerivAt g₁ g₁' ξ) :
    HasDerivAt (fun t : ℝ ↦ (!₂[g₀ t, g₁ t] : EuclideanSpace ℝ (Fin 2)))
      !₂[g₀', g₁'] ξ := by
  have hf := hasFDerivAt_toLp_two h₀.hasFDerivAt h₁.hasFDerivAt
  have hd := hf.hasDerivAt
  refine hd.congr_deriv ?_
  ext i
  fin_cases i <;> simp

private lemma fderiv_planarFastVecField_apply
    {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ F r.1 r.2))
    (p w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (planarFastVecField F) p w =
      !₂[w 1, deriv (fun q₀ ↦ F q₀ (p 1)) (p 0) * w 0 +
        deriv (fun s₀ ↦ F (p 0) s₀) (p 1) * w 1] := by
  let Lpair : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  have hdiff_F : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1) :=
    hF.differentiable one_ne_zero (p 0, p 1)
  have hcomp_F : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F (y 0) (y 1))
      ((fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1)).comp Lpair) p := by
    have hc := hdiff_F.hasFDerivAt.comp p Lpair.hasFDerivAt
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h₀ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) proj₁ p :=
    proj₁.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hDF : fderiv ℝ (planarFastVecField F) p =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![proj₁, (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1)).comp Lpair])) :=
    ((hasFDerivAt_toLp_two h₀ hcomp_F).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).fderiv
  rw [hDF]
  have hpart0 : HasDerivAt (fun q₀ : ℝ ↦ F q₀ (p 1))
      (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1) (1, 0)) (p 0) := by
    have hp0 : HasDerivAt (fun q₀ : ℝ ↦ (q₀, p 1)) (1, 0) (p 0) :=
      (hasDerivAt_id (p 0)).prodMk (hasDerivAt_const (p 0) (p 1))
    exact hdiff_F.hasFDerivAt.comp_hasDerivAt (p 0) hp0
  have hpart1 : HasDerivAt (fun s₀ : ℝ ↦ F (p 0) s₀)
      (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1) (0, 1)) (p 1) := by
    have hp1 : HasDerivAt (fun s₀ : ℝ ↦ (p 0, s₀)) (0, 1) (p 1) :=
      (hasDerivAt_const (p 1) (p 0)).prodMk (hasDerivAt_id (p 1))
    exact hdiff_F.hasFDerivAt.comp_hasDerivAt (p 1) hp1
  have hdecomp : Lpair w = w 0 • ((1 : ℝ), (0 : ℝ)) + w 1 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [Lpair]
  ext i
  fin_cases i
  · simp [proj₁]
  · change (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (p 0, p 1)) (Lpair w) =
      deriv (fun q₀ ↦ F q₀ (p 1)) (p 0) * w 0 +
        deriv (fun s₀ ↦ F (p 0) s₀) (p 1) * w 1
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hpart0.deriv, hpart1.deriv]
    ring

/-- **Abel's Planar Fast Adjoint Theorem (General Form)**: if $(q_0, s_0) \mapsto F(q_0, s_0)$ is
$C^1$ on $\mathbb{R} \times \mathbb{R}$ and $q \colon \mathbb{R} \to \mathbb{R}$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}\xi} q(\xi) = \dot{q}(\xi)$ and
$\frac{\mathrm{d}}{\mathrm{d}\xi} \dot{q}(\xi) = F(q(\xi), \dot{q}(\xi))$ for all
$\xi \in \mathbb{R}$, then `PaperLib.Dynamics.abelFastAdjoint F q` solves
`Dynamics.IsAdjointVariationalSol` along
$\xi \mapsto \mathrm{d}(\mathcal{V}^{\mathrm{fast}}_F)_{(q(\xi), \dot{q}(\xi))}$ with initial
value $(\ddot{q}(0), -\dot{q}(0))$. -/
theorem isAdjointVariationalSol_abelFastAdjoint
    {F : ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ F r.1 r.2))
    (hq₁ : ∀ ξ : ℝ, HasDerivAt q (deriv q ξ) ξ)
    (hq₂ : ∀ ξ : ℝ, HasDerivAt (deriv q) (F (q ξ) (deriv q ξ)) ξ) :
    IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ (planarFastVecField F) (planarPhaseCurve q ξ))
        (abelFastAdjoint F q) ∧
      abelFastAdjoint F q 0 = !₂[deriv (deriv q) 0, -deriv q 0] := by
  refine ⟨?_, abelFastAdjoint_zero F q⟩
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun ξ ↦ (hq₁ ξ).continuousAt
  have hdq_cont : Continuous (deriv q) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hq₂ ξ).continuousAt
  have hddq_eq : ∀ ξ : ℝ, deriv (deriv q) ξ = F (q ξ) (deriv q ξ) :=
    fun ξ ↦ (hq₂ ξ).deriv
  let a : ℝ → ℝ := fun ξ ↦ deriv (fun q₀ ↦ F q₀ (deriv q ξ)) (q ξ)
  let b : ℝ → ℝ := fun ξ ↦ deriv (fun s₀ ↦ F (q ξ) s₀) (deriv q ξ)
  have hb_eq : ∀ ξ : ℝ, b ξ =
      fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (q ξ, deriv q ξ) (0, 1) := fun ξ ↦ by
    have hdiff := hF.differentiable one_ne_zero (q ξ, deriv q ξ)
    have hp1 : HasDerivAt (fun s₀ : ℝ ↦ (q ξ, s₀)) (0, 1) (deriv q ξ) :=
      (hasDerivAt_const (deriv q ξ) (q ξ)).prodMk (hasDerivAt_id (deriv q ξ))
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (deriv q ξ) hp1).deriv
  have ha_eq : ∀ ξ : ℝ, a ξ =
      fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (q ξ, deriv q ξ) (1, 0) := fun ξ ↦ by
    have hdiff := hF.differentiable one_ne_zero (q ξ, deriv q ξ)
    have hp0 : HasDerivAt (fun q₀ : ℝ ↦ (q₀, deriv q ξ)) (1, 0) (q ξ) :=
      (hasDerivAt_id (q ξ)).prodMk (hasDerivAt_const (q ξ) (deriv q ξ))
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (q ξ) hp0).deriv
  have hb_cont : Continuous b := by
    have heq : b = fun ξ ↦
        (fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (q ξ, deriv q ξ)) (0, 1) := funext hb_eq
    rw [heq]
    exact ((hF.continuous_fderiv one_ne_zero).comp (hq_cont.prodMk hdq_cont)).clm_apply
      continuous_const
  have hE_deriv : ∀ ξ : ℝ, HasDerivAt (abelIntegratingFactor F q)
      (-b ξ * abelIntegratingFactor F q ξ) ξ := fun ξ ↦ by
    have hint_deriv : HasDerivAt (fun t ↦ ∫ τ in (0 : ℝ)..t, b τ) (b ξ) ξ :=
      intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 ξ)
        (hb_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hb_cont.continuousAt
    have hexp := hint_deriv.neg.exp
    refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ rfl)).congr_deriv ?_
    change Real.exp (-(∫ τ in (0 : ℝ)..ξ, b τ)) * (-b ξ) =
      -b ξ * abelIntegratingFactor F q ξ
    rw [abelIntegratingFactor_def]
    ring
  have hq₃ : ∀ ξ : ℝ, HasDerivAt (deriv (deriv q))
      (a ξ * deriv q ξ + b ξ * deriv (deriv q) ξ) ξ := fun ξ ↦ by
    have hdiff := hF.differentiable one_ne_zero (q ξ, deriv q ξ)
    have hq₂' : HasDerivAt (deriv q) (deriv (deriv q) ξ) ξ := by
      rw [hddq_eq ξ]; exact hq₂ ξ
    have hpair : HasDerivAt (fun t ↦ (q t, deriv q t)) (deriv q ξ, deriv (deriv q) ξ) ξ :=
      (hq₁ ξ).prodMk hq₂'
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt ξ hpair
    have hlin : (deriv q ξ, deriv (deriv q) ξ) =
        deriv q ξ • ((1 : ℝ), (0 : ℝ)) + deriv (deriv q) ξ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hval : fderiv ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (q ξ, deriv q ξ)
        (deriv q ξ, deriv (deriv q) ξ) = a ξ * deriv q ξ + b ξ * deriv (deriv q) ξ := by
      rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← ha_eq ξ, ← hb_eq ξ]
      ring
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall hddq_eq)
  let E := abelIntegratingFactor F q
  let ψ := abelFastAdjoint F q
  refine ⟨fun ξ ↦ !₂[a ξ * E ξ * deriv q ξ,
    b ξ * E ξ * deriv q ξ - E ξ * deriv (deriv q) ξ], fun ξ ↦ ?_, fun ξ w ↦ ?_⟩
  · have hc0 : HasDerivAt (fun t ↦ E t * deriv (deriv q) t)
        (a ξ * E ξ * deriv q ξ) ξ := by
      have hm := (hE_deriv ξ).mul (hq₃ ξ)
      refine hm.congr_deriv ?_
      change -b ξ * E ξ * deriv (deriv q) ξ +
        E ξ * (a ξ * deriv q ξ + b ξ * deriv (deriv q) ξ) = a ξ * E ξ * deriv q ξ
      ring
    have hc1 : HasDerivAt (fun t ↦ E t * (-deriv q t))
        (b ξ * E ξ * deriv q ξ - E ξ * deriv (deriv q) ξ) ξ := by
      have hneg_dq : HasDerivAt (fun t ↦ -deriv q t) (-deriv (deriv q) ξ) ξ := by
        rw [hddq_eq ξ]; exact (hq₂ ξ).neg
      have hm := (hE_deriv ξ).mul hneg_dq
      refine hm.congr_deriv ?_
      change -b ξ * E ξ * (-deriv q ξ) + E ξ * (-deriv (deriv q) ξ) =
        b ξ * E ξ * deriv q ξ - E ξ * deriv (deriv q) ξ
      ring
    have hvec := hasDerivAt_toLp_two hc0 hc1
    refine hvec.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    ext i
    fin_cases i <;> simp [abelFastAdjoint_def, E]
  · rw [fderiv_planarFastVecField_apply hF (planarPhaseCurve q ξ) w]
    simp only [planarPhaseCurve_apply_zero, planarPhaseCurve_apply_one]
    change ⟪!₂[a ξ * E ξ * deriv q ξ, b ξ * E ξ * deriv q ξ - E ξ * deriv (deriv q) ξ], w⟫ =
      -⟪ψ ξ, !₂[w 1, a ξ * w 0 + b ξ * w 1]⟫
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ, abelFastAdjoint_apply_zero, abelFastAdjoint_apply_one, E, Fin.sum_univ_two,
      dotProduct, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Abel's Planar Fast Adjoint Theorem (Constant-Damping Form)**: when
$F(q_0, s_0) = c_{\mathrm{damp}} s_0 - h(q_0)$ with $h \colon \mathbb{R} \to \mathbb{R}$ of class
$C^1$, and $q \colon \mathbb{R} \to \mathbb{R}$ solves
$\ddot{q}(\xi) = F(q(\xi), \dot{q}(\xi))$, `PaperLib.Dynamics.dampedFastAdjoint cDamp q` solves
`Dynamics.IsAdjointVariationalSol` along $\xi \mapsto (q(\xi), \dot{q}(\xi))$ with initial value
$(\ddot{q}(0), -\dot{q}(0))$. -/
theorem isAdjointVariationalSol_dampedFastAdjoint
    {F : ℝ → ℝ → ℝ} {cDamp : ℝ} {h : ℝ → ℝ} {q : ℝ → ℝ}
    (hF : ∀ q₀ s₀, F q₀ s₀ = cDamp * s₀ - h q₀)
    (hh : ContDiff ℝ 1 h)
    (hq₁ : ∀ ξ : ℝ, HasDerivAt q (deriv q ξ) ξ)
    (hq₂ : ∀ ξ : ℝ, HasDerivAt (deriv q) (F (q ξ) (deriv q ξ)) ξ) :
    IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ (planarFastVecField F) (planarPhaseCurve q ξ))
        (dampedFastAdjoint cDamp q) ∧
      dampedFastAdjoint cDamp q 0 = !₂[deriv (deriv q) 0, -deriv q 0] := by
  have hF_cd : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ F r.1 r.2) := by
    have heq : (fun r : ℝ × ℝ ↦ F r.1 r.2) = fun r : ℝ × ℝ ↦ cDamp * r.2 - h r.1 :=
      funext fun r ↦ hF r.1 r.2
    rw [heq]
    exact (contDiff_const.mul contDiff_snd).sub (hh.comp contDiff_fst)
  rw [dampedFastAdjoint_eq_abelFastAdjoint hF q]
  exact isAdjointVariationalSol_abelFastAdjoint hF_cd hq₁ hq₂

end AbelFastAdjoint

/-! ### Global improper FTC Melnikov splitting on $\mathbb{R}$ -/

section ImproperMelnikovSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left half-line improper Melnikov pairing: if $\psi$ solves `Dynamics.IsAdjointVariationalSol`
along $L$, $z_u$ solves `Dynamics.IsInhomVariationalSolOn` $\dot{z} = L z + h$ within
$(-\infty, 0]$ with $\lim_{\xi \to -\infty} \langle \psi(\xi), z_u(\xi) \rangle = 0$, and
$\xi \mapsto \langle \psi(\xi), h(\xi) \rangle$ is integrable on $(-\infty, 0]$, then
$\int_{(-\infty, 0]} \langle \psi(\xi), h(\xi) \rangle \, \mathrm{d}\xi =
\langle \psi(0), z_u(0) \rangle$. -/
theorem integral_Iic_inner_adjoint_inhom_eq_at_zero
    {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {ψ zU : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ)
    (hzU : IsInhomVariationalSolOn L h (Iic 0) zU)
    (hlimU : Tendsto (fun ξ ↦ ⟪ψ ξ, zU ξ⟫) atBot (𝓝 0))
    (hint : IntegrableOn (fun ξ ↦ ⟪ψ ξ, h ξ⟫) (Iic 0)) :
    ∫ ξ in Iic (0 : ℝ), ⟪ψ ξ, h ξ⟫ = ⟪ψ 0, zU 0⟫ := by
  have hcont : ContinuousWithinAt (fun ξ ↦ ⟪ψ ξ, zU ξ⟫) (Iic 0) 0 :=
    (hasDerivWithinAt_inner_adjoint_inhom hψ hzU self_mem_Iic).continuousWithinAt
  have hderiv : ∀ ξ ∈ Iio (0 : ℝ), HasDerivAt (fun t ↦ ⟪ψ t, zU t⟫) ⟪ψ ξ, h ξ⟫ ξ := fun ξ hξ ↦
    (hasDerivWithinAt_inner_adjoint_inhom hψ hzU (le_of_lt hξ)).hasDerivAt
      (Iic_mem_nhds hξ)
  simpa using integral_Iic_of_hasDerivAt_of_tendsto hcont hderiv hint hlimU

/-- Right half-line improper Melnikov pairing: if $\psi$ solves `Dynamics.IsAdjointVariationalSol`
along $L$, $z_s$ solves `Dynamics.IsInhomVariationalSolOn` $\dot{z} = L z + h$ within
$[0, +\infty)$ with $\lim_{\xi \to +\infty} \langle \psi(\xi), z_s(\xi) \rangle = 0$, and
$\xi \mapsto \langle \psi(\xi), h(\xi) \rangle$ is integrable on $(0, +\infty)$, then
$\int_{(0, +\infty)} \langle \psi(\xi), h(\xi) \rangle \, \mathrm{d}\xi =
-\langle \psi(0), z_s(0) \rangle$. -/
theorem integral_Ioi_inner_adjoint_inhom_eq_neg_at_zero
    {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {ψ zS : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ)
    (hzS : IsInhomVariationalSolOn L h (Ici 0) zS)
    (hlimS : Tendsto (fun ξ ↦ ⟪ψ ξ, zS ξ⟫) atTop (𝓝 0))
    (hint : IntegrableOn (fun ξ ↦ ⟪ψ ξ, h ξ⟫) (Ioi 0)) :
    ∫ ξ in Ioi (0 : ℝ), ⟪ψ ξ, h ξ⟫ = -⟪ψ 0, zS 0⟫ := by
  have hcont : ContinuousWithinAt (fun ξ ↦ ⟪ψ ξ, zS ξ⟫) (Ici 0) 0 :=
    (hasDerivWithinAt_inner_adjoint_inhom hψ hzS self_mem_Ici).continuousWithinAt
  have hderiv : ∀ ξ ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ ⟪ψ t, zS t⟫) ⟪ψ ξ, h ξ⟫ ξ := fun ξ hξ ↦
    (hasDerivWithinAt_inner_adjoint_inhom hψ hzS (le_of_lt hξ)).hasDerivAt
      (Ici_mem_nhds hξ)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlimS

/-- **Global Improper FTC Melnikov Splitting Identity on $\mathbb{R}$**: if $\psi$ solves
`Dynamics.IsAdjointVariationalSol` along $L$, $z_u$ solves `Dynamics.IsInhomVariationalSolOn`
$\dot{z} = L z + h$ within $(-\infty, 0]$ with $\langle \psi(\xi), z_u(\xi) \rangle \to 0$ as
$\xi \to -\infty$, $z_s$ solves $\dot{z} = L z + h$ within $[0, +\infty)$ with
$\langle \psi(\xi), z_s(\xi) \rangle \to 0$ as $\xi \to +\infty$, and
$\xi \mapsto \langle \psi(\xi), h(\xi) \rangle$ is Lebesgue integrable on $\mathbb{R}$, then
$\int_{\mathbb{R}} \langle \psi(\xi), h(\xi) \rangle \, \mathrm{d}\xi =
\langle \psi(0), z_u(0) - z_s(0) \rangle$. -/
theorem integral_inner_adjoint_inhom_eq_sub_at_zero
    {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {ψ zU zS : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ)
    (hzU : IsInhomVariationalSolOn L h (Iic 0) zU)
    (hlimU : Tendsto (fun ξ ↦ ⟪ψ ξ, zU ξ⟫) atBot (𝓝 0))
    (hzS : IsInhomVariationalSolOn L h (Ici 0) zS)
    (hlimS : Tendsto (fun ξ ↦ ⟪ψ ξ, zS ξ⟫) atTop (𝓝 0))
    (hint : Integrable (fun ξ ↦ ⟪ψ ξ, h ξ⟫)) :
    ∫ ξ : ℝ, ⟪ψ ξ, h ξ⟫ = ⟪ψ 0, zU 0 - zS 0⟫ := by
  have hsplit : ∫ ξ : ℝ, ⟪ψ ξ, h ξ⟫ =
      (∫ ξ in Iic (0 : ℝ), ⟪ψ ξ, h ξ⟫) + ∫ ξ in Ioi (0 : ℝ), ⟪ψ ξ, h ξ⟫ := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
  rw [hsplit,
    integral_Iic_inner_adjoint_inhom_eq_at_zero hψ hzU hlimU hint.integrableOn,
    integral_Ioi_inner_adjoint_inhom_eq_neg_at_zero hψ hzS hlimS hint.integrableOn,
    inner_sub_right]
  ring

/-- Global two-sided variant of `PaperLib.Dynamics.integral_inner_adjoint_inhom_eq_sub_at_zero`
when $z_u$ and $z_s$ solve $\dot{z}(\xi) = L(\xi) z(\xi) + h(\xi)$ globally on $\mathbb{R}$. -/
theorem integral_inner_adjoint_inhom_global_eq_sub_at_zero
    {L : ℝ → E →L[ℝ] E} {h : ℝ → E} {ψ zU zS : ℝ → E}
    (hψ : IsAdjointVariationalSol L ψ)
    (hzU : ∀ ξ : ℝ, HasDerivAt zU (L ξ (zU ξ) + h ξ) ξ)
    (hlimU : Tendsto (fun ξ ↦ ⟪ψ ξ, zU ξ⟫) atBot (𝓝 0))
    (hzS : ∀ ξ : ℝ, HasDerivAt zS (L ξ (zS ξ) + h ξ) ξ)
    (hlimS : Tendsto (fun ξ ↦ ⟪ψ ξ, zS ξ⟫) atTop (𝓝 0))
    (hint : Integrable (fun ξ ↦ ⟪ψ ξ, h ξ⟫)) :
    ∫ ξ : ℝ, ⟪ψ ξ, h ξ⟫ = ⟪ψ 0, zU 0 - zS 0⟫ :=
  integral_inner_adjoint_inhom_eq_sub_at_zero hψ
    (fun ξ _ ↦ (hzU ξ).hasDerivWithinAt) hlimU
    (fun ξ _ ↦ (hzS ξ).hasDerivWithinAt) hlimS hint

end ImproperMelnikovSplitting

/-! ### Fast Melnikov integrals and singular fast–slow heteroclinic loops -/

section FastMelnikovAndSingularLoop

/-- Fast Melnikov integral
$\mathcal{I}_F(q, G) = \int_{\mathbb{R}} \langle \psi^0_F(q)(\xi), (0, G(\xi)) \rangle
\, \mathrm{d}\xi$ along a planar fast profile $q \colon \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def fastMelnikovIntegral
    (F : ℝ → ℝ → ℝ) (q G : ℝ → ℝ) : ℝ :=
  ∫ ξ : ℝ, ⟪abelFastAdjoint F q ξ, !₂[0, G ξ]⟫

/-- Definitional equality for `PaperLib.Dynamics.fastMelnikovIntegral`. -/
lemma fastMelnikovIntegral_def
    (F : ℝ → ℝ → ℝ) (q G : ℝ → ℝ) :
    fastMelnikovIntegral F q G =
      ∫ ξ : ℝ, ⟪abelFastAdjoint F q ξ, !₂[0, G ξ]⟫ := rfl

/-- Explicit scalar formula
$\mathcal{I}_F(q, G) = -\int_{\mathbb{R}} E_F(q)(\xi) \dot{q}(\xi) G(\xi) \, \mathrm{d}\xi$. -/
theorem fastMelnikovIntegral_eq_neg_integral
    (F : ℝ → ℝ → ℝ) (q G : ℝ → ℝ) :
    fastMelnikovIntegral F q G =
      -∫ ξ : ℝ, abelIntegratingFactor F q ξ * deriv q ξ * G ξ := by
  have hpt : (fun ξ : ℝ ↦ ⟪abelFastAdjoint F q ξ, !₂[0, G ξ]⟫) =
      fun ξ : ℝ ↦ -(abelIntegratingFactor F q ξ * deriv q ξ * G ξ) := by
    ext ξ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, abelFastAdjoint_apply_zero,
      abelFastAdjoint_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [fastMelnikovIntegral_def, hpt, integral_neg]

/-- Directional fast Melnikov integral
$M_\Phi^{\mathrm{dir}}(u, p, v, q) = \mathcal{I}_{\Phi(\cdot, \cdot, u, p)}\bigl(q, \xi \mapsto
\frac{\mathrm{d}}{\mathrm{d}t}\Phi(q(\xi), \dot{q}(\xi), u, p + t v)\big|_{t=0}\bigr)$
at parameter $p \in P$ along perturbation direction $v \in P$. -/
@[expose] noncomputable def fastMelnikovDir
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u : ℝ) (p v : P) (q : ℝ → ℝ) : ℝ :=
  fastMelnikovIntegral (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q
    (fun ξ ↦ deriv (fun t : ℝ ↦ Φ (q ξ) (deriv q ξ) u (p + t • v)) 0)

/-- Definitional equality for `PaperLib.Dynamics.fastMelnikovDir`. -/
lemma fastMelnikovDir_def
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u : ℝ) (p v : P) (q : ℝ → ℝ) :
    fastMelnikovDir Φ u p v q =
      fastMelnikovIntegral (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q
        (fun ξ ↦ deriv (fun t : ℝ ↦ Φ (q ξ) (deriv q ξ) u (p + t • v)) 0) := rfl

/-- When $p' \mapsto \Phi(q(\xi), \dot{q}(\xi), u, p')$ is differentiable at $p$ for every $\xi$,
`PaperLib.Dynamics.fastMelnikovDir Φ u p v q` equals the fast Melnikov integral evaluated against
the Fréchet derivative $\mathrm{d}_p \Phi(q(\xi), \dot{q}(\xi), u, p)(v)$. -/
theorem fastMelnikovDir_eq_fderiv
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → ℝ → ℝ → P → ℝ} {u : ℝ} {p v : P} {q : ℝ → ℝ}
    (hΦ : ∀ ξ : ℝ, DifferentiableAt ℝ (fun p' ↦ Φ (q ξ) (deriv q ξ) u p') p) :
    fastMelnikovDir Φ u p v q =
      fastMelnikovIntegral (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q
        (fun ξ ↦ fderiv ℝ (fun p' ↦ Φ (q ξ) (deriv q ξ) u p') p v) := by
  have hG : (fun ξ : ℝ ↦ deriv (fun t : ℝ ↦ Φ (q ξ) (deriv q ξ) u (p + t • v)) 0) =
      fun ξ : ℝ ↦ fderiv ℝ (fun p' ↦ Φ (q ξ) (deriv q ξ) u p') p v := by
    ext ξ
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ p + t • v) (0 + (1 : ℝ) • v) 0 :=
        (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa only [zero_add, one_smul] using h1
    have hf : HasFDerivAt (fun p' ↦ Φ (q ξ) (deriv q ξ) u p')
        (fderiv ℝ (fun p' ↦ Φ (q ξ) (deriv q ξ) u p') p) (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hΦ ξ).hasFDerivAt
    exact (hf.comp_hasDerivAt (0 : ℝ) hline).deriv
  rw [fastMelnikovDir_def, hG]

/-- Vanishing `PaperLib.Dynamics.fastMelnikovDir Φ u p 0 q = 0` along the zero parameter
direction $v = 0$. -/
@[simp, grind =]
theorem fastMelnikovDir_zero
    {P : Type*} [AddCommGroup P] [Module ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u : ℝ) (p : P) (q : ℝ → ℝ) :
    fastMelnikovDir Φ u p 0 q = 0 := by
  have hzero : ∀ ξ : ℝ,
      ⟪abelFastAdjoint (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q ξ,
        !₂[0, deriv (fun t : ℝ ↦ Φ (q ξ) (deriv q ξ) u (p + t • (0 : P))) 0]⟫ = 0 := by
    intro ξ
    have hd : deriv (fun t : ℝ ↦ Φ (q ξ) (deriv q ξ) u (p + t • (0 : P))) 0 = 0 := by
      simp only [smul_zero, add_zero, deriv_const]
    rw [hd]
    have hv : (!₂[(0 : ℝ), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> rfl
    rw [hv, inner_zero_right]
  rw [fastMelnikovDir_def, fastMelnikovIntegral_def]
  simp_rw [hzero]
  exact integral_zero ℝ ℝ

/-- Fast Melnikov integral $M_\Phi^u(u, p, q)$ with respect to the slow variable $u$. -/
@[expose] noncomputable def fastMelnikovU
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (u : ℝ) (p : P) (q : ℝ → ℝ) : ℝ :=
  fastMelnikovIntegral (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q
    (fun ξ ↦ deriv (fun u' ↦ Φ (q ξ) (deriv q ξ) u' p) u)

/-- Definitional equality for `PaperLib.Dynamics.fastMelnikovU`. -/
lemma fastMelnikovU_def
    {P : Type*} (Φ : ℝ → ℝ → ℝ → P → ℝ) (u : ℝ) (p : P) (q : ℝ → ℝ) :
    fastMelnikovU Φ u p q =
      fastMelnikovIntegral (fun q₀ s₀ ↦ Φ q₀ s₀ u p) q
        (fun ξ ↦ deriv (fun u' ↦ Φ (q ξ) (deriv q ξ) u' p) u) := rfl

/-- Directional two-parameter fast Melnikov Jacobian determinant
$\Delta_\Phi^{\mathrm{Mel}}(u_1, u_2, p_0, v_1, v_2, q_f, q_b) =
M_\Phi^{\mathrm{dir}}(u_1, p_0, v_1, q_f) M_\Phi^{\mathrm{dir}}(u_2, p_0, v_2, q_b) -
M_\Phi^{\mathrm{dir}}(u_1, p_0, v_2, q_f) M_\Phi^{\mathrm{dir}}(u_2, p_0, v_1, q_b)$. -/
@[expose] noncomputable def fastMelnikovDet
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u₁ u₂ : ℝ) (p₀ v₁ v₂ : P) (qf qb : ℝ → ℝ) : ℝ :=
  twoByTwoDet
    (fastMelnikovDir Φ u₁ p₀ v₁ qf, fastMelnikovDir Φ u₁ p₀ v₂ qf)
    (fastMelnikovDir Φ u₂ p₀ v₁ qb, fastMelnikovDir Φ u₂ p₀ v₂ qb)

/-- Definitional equality for `PaperLib.Dynamics.fastMelnikovDet`. -/
lemma fastMelnikovDet_def
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u₁ u₂ : ℝ) (p₀ v₁ v₂ : P) (qf qb : ℝ → ℝ) :
    fastMelnikovDet Φ u₁ u₂ p₀ v₁ v₂ qf qb =
      fastMelnikovDir Φ u₁ p₀ v₁ qf * fastMelnikovDir Φ u₂ p₀ v₂ qb -
        fastMelnikovDir Φ u₁ p₀ v₂ qf * fastMelnikovDir Φ u₂ p₀ v₁ qb := rfl

/-- Antisymmetry of `PaperLib.Dynamics.fastMelnikovDet` under swapping
$(u_1, q_f) \leftrightarrow (u_2, q_b)$. -/
theorem fastMelnikovDet_swap
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u₁ u₂ : ℝ) (p₀ v₁ v₂ : P) (qf qb : ℝ → ℝ) :
    fastMelnikovDet Φ u₂ u₁ p₀ v₁ v₂ qb qf = -fastMelnikovDet Φ u₁ u₂ p₀ v₁ v₂ qf qb :=
  twoByTwoDet_swap _ _

/-- Antisymmetry of `PaperLib.Dynamics.fastMelnikovDet` under swapping the parameter perturbation
directions $v_1 \leftrightarrow v_2$. -/
theorem fastMelnikovDet_swap_dirs
    {P : Type*} [Add P] [SMul ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (u₁ u₂ : ℝ) (p₀ v₁ v₂ : P) (qf qb : ℝ → ℝ) :
    fastMelnikovDet Φ u₁ u₂ p₀ v₂ v₁ qf qb = -fastMelnikovDet Φ u₁ u₂ p₀ v₁ v₂ qf qb := by
  simp only [fastMelnikovDet_def]
  ring

/-- **Singular Fast–Slow Heteroclinic Loop Predicate (S0)–(S3)**:
* `(S0)` open domains $U_{\mathrm{dom}} \subseteq \mathbb{R}$ and $W \subseteq P$ in a real
  normed space $P$ with $p_0 \in W$, $C^\infty$ smoothness of $\Phi$ and $\Psi$ on their product
  domains, $u_2 < u_1$, and compact slow intervals $[a_k, b_k] \subseteq U_{\mathrm{dom}}$
  strictly containing $[u_2, u_1]$ ($a_k < u_2$ and $u_1 < b_k$);
* `(S1)` $C^\infty$ critical branches $\kappa_1, \kappa_2$ on $U_{\mathrm{dom}}$ with
  $\kappa_1(u) < \kappa_2(u)$ on $[u_2, u_1]$ and normal saddle hyperbolicity
  $\Phi(\kappa_k(u), 0, u, p_0) = 0$ and $\partial_q \Phi(\kappa_k(u), 0, u, p_0) > 0$ on
  $[a_k, b_k]$;
* `(S2)` persistent full-system equilibria $(\kappa_1(u_1), 0, u_1)$ and $(\kappa_2(u_2), 0, u_2)$
  for all $p \in W$, attracting slow sinks $g_1'(u_1) < 0$ and $g_2'(u_2) < 0$, and
  sign-definite reduced slow drifts $g_1(u) > 0$ on $[u_2, u_1)$ and $g_2(u) < 0$ on $(u_2, u_1]$;
* `(S3)` smooth monotone fast front $q_f$ ($\dot{q}_f > 0$) in layer $u_1$ from
  $(\kappa_1(u_1), 0)$ to $(\kappa_2(u_1), 0)$ and fast back $q_b$ ($\dot{q}_b < 0$) in layer
  $u_2$ from $(\kappa_2(u_2), 0)$ to $(\kappa_1(u_2), 0)$. -/
@[expose] def IsFastSlowSingularLoop
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (Udom : Set ℝ) (W : Set P) (p₀ : P)
    (u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ) : Prop :=
  IsOpen Udom ∧ IsOpen W ∧ p₀ ∈ W ∧
    ContDiffOn ℝ ⊤
      (fun r : ℝ × ℝ × ℝ × P ↦ Φ r.1 r.2.1 r.2.2.1 r.2.2.2)
      (Set.univ ×ˢ (Set.univ ×ˢ (Udom ×ˢ W))) ∧
    ContDiffOn ℝ ⊤
      (fun r : ℝ × ℝ × P ↦ Ψ r.1 r.2.1 r.2.2)
      (Set.univ ×ˢ (Udom ×ˢ W)) ∧
    u₂ < u₁ ∧
    a₁ < u₂ ∧ u₁ < b₁ ∧ Icc a₁ b₁ ⊆ Udom ∧
    a₂ < u₂ ∧ u₁ < b₂ ∧ Icc a₂ b₂ ⊆ Udom ∧
    ContDiffOn ℝ ⊤ κ₁ Udom ∧ ContDiffOn ℝ ⊤ κ₂ Udom ∧
    (∀ u ∈ Icc u₂ u₁, κ₁ u < κ₂ u) ∧
    (∀ u ∈ Icc a₁ b₁, Φ (κ₁ u) 0 u p₀ = 0 ∧
      0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₁ u)) ∧
    (∀ u ∈ Icc a₂ b₂, Φ (κ₂ u) 0 u p₀ = 0 ∧
      0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₂ u)) ∧
    (∀ p ∈ W,
      Φ (κ₁ u₁) 0 u₁ p = 0 ∧ Ψ (κ₁ u₁) u₁ p = 0 ∧
      Φ (κ₂ u₂) 0 u₂ p = 0 ∧ Ψ (κ₂ u₂) u₂ p = 0) ∧
    deriv (fun u ↦ Ψ (κ₁ u) u p₀) u₁ < 0 ∧
    deriv (fun u ↦ Ψ (κ₂ u) u p₀) u₂ < 0 ∧
    (∀ u ∈ Ico u₂ u₁, 0 < Ψ (κ₁ u) u p₀) ∧
    (∀ u ∈ Ioc u₂ u₁, Ψ (κ₂ u) u p₀ < 0) ∧
    ContDiff ℝ ⊤ qf ∧ ContDiff ℝ ⊤ qb ∧
    (∀ ξ : ℝ, 0 < deriv qf ξ) ∧
    (∀ ξ : ℝ, deriv qb ξ < 0) ∧
    (∀ ξ : ℝ, deriv (deriv qf) ξ = Φ (qf ξ) (deriv qf ξ) u₁ p₀) ∧
    (∀ ξ : ℝ, deriv (deriv qb) ξ = Φ (qb ξ) (deriv qb ξ) u₂ p₀) ∧
    Tendsto qf atBot (𝓝 (κ₁ u₁)) ∧ Tendsto (deriv qf) atBot (𝓝 0) ∧
    Tendsto qf atTop (𝓝 (κ₂ u₁)) ∧ Tendsto (deriv qf) atTop (𝓝 0) ∧
    Tendsto qb atBot (𝓝 (κ₂ u₂)) ∧ Tendsto (deriv qb) atBot (𝓝 0) ∧
    Tendsto qb atTop (𝓝 (κ₁ u₂)) ∧ Tendsto (deriv qb) atTop (𝓝 0)

/-- Characterization of `PaperLib.Dynamics.IsFastSlowSingularLoop`. -/
@[grind =]
theorem isFastSlowSingularLoop_iff
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → ℝ → ℝ → P → ℝ} {Ψ : ℝ → ℝ → P → ℝ}
    {Udom : Set ℝ} {W : Set P} {p₀ : P}
    {u₁ u₂ a₁ b₁ a₂ b₂ : ℝ}
    {κ₁ κ₂ qf qb : ℝ → ℝ} :
    IsFastSlowSingularLoop Φ Ψ Udom W p₀ u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb ↔
      IsOpen Udom ∧ IsOpen W ∧ p₀ ∈ W ∧
        ContDiffOn ℝ ⊤
          (fun r : ℝ × ℝ × ℝ × P ↦ Φ r.1 r.2.1 r.2.2.1 r.2.2.2)
          (Set.univ ×ˢ (Set.univ ×ˢ (Udom ×ˢ W))) ∧
        ContDiffOn ℝ ⊤
          (fun r : ℝ × ℝ × P ↦ Ψ r.1 r.2.1 r.2.2)
          (Set.univ ×ˢ (Udom ×ˢ W)) ∧
        u₂ < u₁ ∧
        a₁ < u₂ ∧ u₁ < b₁ ∧ Icc a₁ b₁ ⊆ Udom ∧
        a₂ < u₂ ∧ u₁ < b₂ ∧ Icc a₂ b₂ ⊆ Udom ∧
        ContDiffOn ℝ ⊤ κ₁ Udom ∧ ContDiffOn ℝ ⊤ κ₂ Udom ∧
        (∀ u ∈ Icc u₂ u₁, κ₁ u < κ₂ u) ∧
        (∀ u ∈ Icc a₁ b₁, Φ (κ₁ u) 0 u p₀ = 0 ∧
          0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₁ u)) ∧
        (∀ u ∈ Icc a₂ b₂, Φ (κ₂ u) 0 u p₀ = 0 ∧
          0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₂ u)) ∧
        (∀ p ∈ W,
          Φ (κ₁ u₁) 0 u₁ p = 0 ∧ Ψ (κ₁ u₁) u₁ p = 0 ∧
          Φ (κ₂ u₂) 0 u₂ p = 0 ∧ Ψ (κ₂ u₂) u₂ p = 0) ∧
        deriv (fun u ↦ Ψ (κ₁ u) u p₀) u₁ < 0 ∧
        deriv (fun u ↦ Ψ (κ₂ u) u p₀) u₂ < 0 ∧
        (∀ u ∈ Ico u₂ u₁, 0 < Ψ (κ₁ u) u p₀) ∧
        (∀ u ∈ Ioc u₂ u₁, Ψ (κ₂ u) u p₀ < 0) ∧
        ContDiff ℝ ⊤ qf ∧ ContDiff ℝ ⊤ qb ∧
        (∀ ξ : ℝ, 0 < deriv qf ξ) ∧
        (∀ ξ : ℝ, deriv qb ξ < 0) ∧
        (∀ ξ : ℝ, deriv (deriv qf) ξ = Φ (qf ξ) (deriv qf ξ) u₁ p₀) ∧
        (∀ ξ : ℝ, deriv (deriv qb) ξ = Φ (qb ξ) (deriv qb ξ) u₂ p₀) ∧
        Tendsto qf atBot (𝓝 (κ₁ u₁)) ∧ Tendsto (deriv qf) atBot (𝓝 0) ∧
        Tendsto qf atTop (𝓝 (κ₂ u₁)) ∧ Tendsto (deriv qf) atTop (𝓝 0) ∧
        Tendsto qb atBot (𝓝 (κ₂ u₂)) ∧ Tendsto (deriv qb) atBot (𝓝 0) ∧
        Tendsto qb atTop (𝓝 (κ₁ u₂)) ∧ Tendsto (deriv qb) atTop (𝓝 0) :=
  Iff.rfl

/-- Definitional equality for `PaperLib.Dynamics.IsFastSlowSingularLoop`. -/
lemma isFastSlowSingularLoop_def
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℝ → ℝ → ℝ → P → ℝ) (Ψ : ℝ → ℝ → P → ℝ)
    (Udom : Set ℝ) (W : Set P) (p₀ : P)
    (u₁ u₂ a₁ b₁ a₂ b₂ : ℝ)
    (κ₁ κ₂ qf qb : ℝ → ℝ) :
    IsFastSlowSingularLoop Φ Ψ Udom W p₀ u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb =
      (IsOpen Udom ∧ IsOpen W ∧ p₀ ∈ W ∧
        ContDiffOn ℝ ⊤
          (fun r : ℝ × ℝ × ℝ × P ↦ Φ r.1 r.2.1 r.2.2.1 r.2.2.2)
          (Set.univ ×ˢ (Set.univ ×ˢ (Udom ×ˢ W))) ∧
        ContDiffOn ℝ ⊤
          (fun r : ℝ × ℝ × P ↦ Ψ r.1 r.2.1 r.2.2)
          (Set.univ ×ˢ (Udom ×ˢ W)) ∧
        u₂ < u₁ ∧
        a₁ < u₂ ∧ u₁ < b₁ ∧ Icc a₁ b₁ ⊆ Udom ∧
        a₂ < u₂ ∧ u₁ < b₂ ∧ Icc a₂ b₂ ⊆ Udom ∧
        ContDiffOn ℝ ⊤ κ₁ Udom ∧ ContDiffOn ℝ ⊤ κ₂ Udom ∧
        (∀ u ∈ Icc u₂ u₁, κ₁ u < κ₂ u) ∧
        (∀ u ∈ Icc a₁ b₁, Φ (κ₁ u) 0 u p₀ = 0 ∧
          0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₁ u)) ∧
        (∀ u ∈ Icc a₂ b₂, Φ (κ₂ u) 0 u p₀ = 0 ∧
          0 < deriv (fun q ↦ Φ q 0 u p₀) (κ₂ u)) ∧
        (∀ p ∈ W,
          Φ (κ₁ u₁) 0 u₁ p = 0 ∧ Ψ (κ₁ u₁) u₁ p = 0 ∧
          Φ (κ₂ u₂) 0 u₂ p = 0 ∧ Ψ (κ₂ u₂) u₂ p = 0) ∧
        deriv (fun u ↦ Ψ (κ₁ u) u p₀) u₁ < 0 ∧
        deriv (fun u ↦ Ψ (κ₂ u) u p₀) u₂ < 0 ∧
        (∀ u ∈ Ico u₂ u₁, 0 < Ψ (κ₁ u) u p₀) ∧
        (∀ u ∈ Ioc u₂ u₁, Ψ (κ₂ u) u p₀ < 0) ∧
        ContDiff ℝ ⊤ qf ∧ ContDiff ℝ ⊤ qb ∧
        (∀ ξ : ℝ, 0 < deriv qf ξ) ∧
        (∀ ξ : ℝ, deriv qb ξ < 0) ∧
        (∀ ξ : ℝ, deriv (deriv qf) ξ = Φ (qf ξ) (deriv qf ξ) u₁ p₀) ∧
        (∀ ξ : ℝ, deriv (deriv qb) ξ = Φ (qb ξ) (deriv qb ξ) u₂ p₀) ∧
        Tendsto qf atBot (𝓝 (κ₁ u₁)) ∧ Tendsto (deriv qf) atBot (𝓝 0) ∧
        Tendsto qf atTop (𝓝 (κ₂ u₁)) ∧ Tendsto (deriv qf) atTop (𝓝 0) ∧
        Tendsto qb atBot (𝓝 (κ₂ u₂)) ∧ Tendsto (deriv qb) atBot (𝓝 0) ∧
        Tendsto qb atTop (𝓝 (κ₁ u₂)) ∧ Tendsto (deriv qb) atTop (𝓝 0)) := rfl

private lemma tendsto_toLp_two {l : Filter ℝ} {g₀ g₁ : ℝ → ℝ} {c₀ c₁ : ℝ}
    (h₀ : Tendsto g₀ l (𝓝 c₀)) (h₁ : Tendsto g₁ l (𝓝 c₁)) :
    Tendsto (fun ξ : ℝ ↦ (!₂[g₀ ξ, g₁ ξ] : EuclideanSpace ℝ (Fin 2))) l (𝓝 !₂[c₀, c₁]) := by
  have hpi : Tendsto (fun ξ : ℝ ↦ (![g₀ ξ, g₁ ξ] : Fin 2 → ℝ)) l (𝓝 ![c₀, c₁]) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using h₀
    · simpa using h₁
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _ |>.comp hpi

/-- Every singular fast–slow heteroclinic loop yields genuine planar heteroclinic connections
$\xi \mapsto (q_f(\xi), \dot{q}_f(\xi))$ in layer $u_1$ and $\xi \mapsto (q_b(\xi),
\dot{q}_b(\xi))$ in layer $u_2$, together with nonzero Abel fast adjoints solving the planar
adjoint variational equations. -/
theorem IsFastSlowSingularLoop.planar_connections_and_adjoints
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℝ → ℝ → ℝ → P → ℝ} {Ψ : ℝ → ℝ → P → ℝ}
    {Udom : Set ℝ} {W : Set P} {p₀ : P}
    {u₁ u₂ a₁ b₁ a₂ b₂ : ℝ}
    {κ₁ κ₂ qf qb : ℝ → ℝ}
    (h : IsFastSlowSingularLoop Φ Ψ Udom W p₀ u₁ u₂ a₁ b₁ a₂ b₂ κ₁ κ₂ qf qb) :
    IsHeteroclinicConnectionOn (planarFastVecField (fun q s ↦ Φ q s u₁ p₀)) Set.univ
        !₂[κ₁ u₁, 0] !₂[κ₂ u₁, 0] (planarPhaseCurve qf) ∧
      IsHeteroclinicConnectionOn (planarFastVecField (fun q s ↦ Φ q s u₂ p₀)) Set.univ
        !₂[κ₂ u₂, 0] !₂[κ₁ u₂, 0] (planarPhaseCurve qb) ∧
      IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ (planarFastVecField (fun q s ↦ Φ q s u₁ p₀))
          (planarPhaseCurve qf ξ))
        (abelFastAdjoint (fun q s ↦ Φ q s u₁ p₀) qf) ∧
      abelFastAdjoint (fun q s ↦ Φ q s u₁ p₀) qf ≠ 0 ∧
      IsAdjointVariationalSol
        (fun ξ ↦ fderiv ℝ (planarFastVecField (fun q s ↦ Φ q s u₂ p₀))
          (planarPhaseCurve qb ξ))
        (abelFastAdjoint (fun q s ↦ Φ q s u₂ p₀) qb) ∧
      abelFastAdjoint (fun q s ↦ Φ q s u₂ p₀) qb ≠ 0 := by
  rcases h with ⟨_, _, hp₀, hΦ_smooth, _, hu₂₁, ha₁, hb₁, hsub₁, ha₂, hb₂, hsub₂,
    _, _, hκ_lt, _, _, _, _, _, _, _,
    hqf_cd, hqb_cd, hqf_pos, hqb_neg, hqf_ode, hqb_ode,
    hqf_bot, hdqf_bot, hqf_top, hdqf_top, hqb_bot, hdqb_bot, hqb_top, hdqb_top⟩
  have hu₁_mem : u₁ ∈ Udom := hsub₁ ⟨by linarith, hb₁.le⟩
  have hu₂_mem : u₂ ∈ Udom := hsub₂ ⟨ha₂.le, by linarith⟩
  have hΦ_u₁ : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Φ r.1 r.2 u₁ p₀) := by
    have h1 := hΦ_smooth.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
    have hmap : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ (r.1, (r.2, (u₁, p₀)))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact h1.comp_contDiff hmap (fun r ↦ ⟨trivial, trivial, hu₁_mem, hp₀⟩)
  have hΦ_u₂ : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Φ r.1 r.2 u₂ p₀) := by
    have h1 := hΦ_smooth.of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)
    have hmap : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ (r.1, (r.2, (u₂, p₀)))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact h1.comp_contDiff hmap (fun r ↦ ⟨trivial, trivial, hu₂_mem, hp₀⟩)
  have hqf_cd2 : ContDiff ℝ (1 + 1) qf := hqf_cd.of_le (by simp)
  have hqb_cd2 : ContDiff ℝ (1 + 1) qb := hqb_cd.of_le (by simp)
  have hdqf_cd1 : ContDiff ℝ 1 (deriv qf) := (contDiff_succ_iff_deriv.mp hqf_cd2).2.2
  have hdqb_cd1 : ContDiff ℝ 1 (deriv qb) := (contDiff_succ_iff_deriv.mp hqb_cd2).2.2
  have hqf₁ : ∀ ξ : ℝ, HasDerivAt qf (deriv qf ξ) ξ :=
    fun ξ ↦ (hqf_cd2.differentiable (by norm_num) ξ).hasDerivAt
  have hqf₂ : ∀ ξ : ℝ, HasDerivAt (deriv qf) (Φ (qf ξ) (deriv qf ξ) u₁ p₀) ξ := fun ξ ↦ by
    rw [← hqf_ode ξ]
    exact (hdqf_cd1.differentiable one_ne_zero ξ).hasDerivAt
  have hqb₁ : ∀ ξ : ℝ, HasDerivAt qb (deriv qb ξ) ξ :=
    fun ξ ↦ (hqb_cd2.differentiable (by norm_num) ξ).hasDerivAt
  have hqb₂ : ∀ ξ : ℝ, HasDerivAt (deriv qb) (Φ (qb ξ) (deriv qb ξ) u₂ p₀) ξ := fun ξ ↦ by
    rw [← hqb_ode ξ]
    exact (hdqb_cd1.differentiable one_ne_zero ξ).hasDerivAt
  have hlt_u₁ : κ₁ u₁ < κ₂ u₁ := hκ_lt u₁ ⟨hu₂₁.le, le_rfl⟩
  have hlt_u₂ : κ₁ u₂ < κ₂ u₂ := hκ_lt u₂ ⟨le_rfl, hu₂₁.le⟩
  have hconn_f : IsHeteroclinicConnectionOn (planarFastVecField (fun q s ↦ Φ q s u₁ p₀))
      Set.univ !₂[κ₁ u₁, 0] !₂[κ₂ u₁, 0] (planarPhaseCurve qf) := by
    refine ⟨trivial, trivial, ?_,
      ⟨fun _ ↦ trivial, fun ξ ↦ hasDerivAt_toLp_two (hqf₁ ξ) (hqf₂ ξ)⟩,
      tendsto_toLp_two hqf_bot hdqf_bot, tendsto_toLp_two hqf_top hdqf_top⟩
    intro heq
    exact hlt_u₁.ne (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq)
  have hconn_b : IsHeteroclinicConnectionOn (planarFastVecField (fun q s ↦ Φ q s u₂ p₀))
      Set.univ !₂[κ₂ u₂, 0] !₂[κ₁ u₂, 0] (planarPhaseCurve qb) := by
    refine ⟨trivial, trivial, ?_,
      ⟨fun _ ↦ trivial, fun ξ ↦ hasDerivAt_toLp_two (hqb₁ ξ) (hqb₂ ξ)⟩,
      tendsto_toLp_two hqb_bot hdqb_bot, tendsto_toLp_two hqb_top hdqb_top⟩
    intro heq
    exact hlt_u₂.ne' (congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq)
  have hadj_f :=
    (isAdjointVariationalSol_abelFastAdjoint (F := fun q s ↦ Φ q s u₁ p₀) hΦ_u₁ hqf₁ hqf₂).1
  have hadj_b :=
    (isAdjointVariationalSol_abelFastAdjoint (F := fun q s ↦ Φ q s u₂ p₀) hΦ_u₂ hqb₁ hqb₂).1
  have hψf_ne : abelFastAdjoint (fun q s ↦ Φ q s u₁ p₀) qf ≠ 0 := by
    intro h0
    have hval : abelFastAdjoint (fun q s ↦ Φ q s u₁ p₀) qf 0 1 = 0 := by
      have hfun := congr_fun h0 0
      simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hfun
    simp only [abelFastAdjoint_apply_one, abelIntegratingFactor_zero, one_mul, neg_eq_zero] at hval
    exact (hqf_pos 0).ne' hval
  have hψb_ne : abelFastAdjoint (fun q s ↦ Φ q s u₂ p₀) qb ≠ 0 := by
    intro h0
    have hval : abelFastAdjoint (fun q s ↦ Φ q s u₂ p₀) qb 0 1 = 0 := by
      have hfun := congr_fun h0 0
      simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hfun
    simp only [abelFastAdjoint_apply_one, abelIntegratingFactor_zero, one_mul, neg_eq_zero] at hval
    exact (hqb_neg 0).ne hval
  exact ⟨hconn_f, hconn_b, hadj_f, hψf_ne, hadj_b, hψb_ne⟩

end FastMelnikovAndSingularLoop

end PaperLib.Dynamics
