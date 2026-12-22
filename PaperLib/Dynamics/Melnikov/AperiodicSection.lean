module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Aperiodic Melnikov Cross Sections, Hyperbolic Saddles, and Orbit Gluing

This module develops the geometric and analytic primitives for planar aperiodic Melnikov theory:
the Euclidean norm on `ℝ × ℝ`, planar hyperbolic saddles, unperturbed homoclinic orbits, the
time-shifted improper aperiodic Melnikov integral and its Hamiltonian gradient identity, the unit
normal Poincaré cross-section direction, persistence of hyperbolic saddles as bounded perturbed
trajectories, primary unstable and stable cross-section crossings, and gluing of matching
crossings into global perturbed homoclinic orbits.

## Main declarations

* `Dynamics.euclidNorm2D`: Euclidean norm on `ℝ × ℝ`.
* `Dynamics.IsPlanarHyperbolicSaddle`: planar equilibrium whose Jacobian is conjugate to a
  hyperbolic diagonal matrix `diag(lam₁, lam₂)` with `lam₁ < 0 < lam₂`.
* `Dynamics.IsHomoclinicOrbit`: global integral curve approaching `p₀` in both time directions
  with `u_h 0 ≠ p₀`.
* `Dynamics.aperiodicMelnikov`, `Dynamics.aperiodicMelnikov_eq_wedge`,
  `Dynamics.aperiodicMelnikov_eq_fderiv_hamiltonian`: aperiodic Melnikov integral along `u_h`.
* `Dynamics.normalCrossSectionDir`, `Dynamics.fderiv_hamiltonian_normalCrossSectionDir`:
  unit orthogonal cross-section vector at `u_h 0`.
* `Dynamics.IsPerturbedHyperbolicSaddle`, `Dynamics.IsPrimaryUnstableCrossing`,
  `Dynamics.IsPrimaryStableCrossing`, `Dynamics.exists_perturbedHomoclinic_of_crossing_eq`:
  perturbed saddle trajectories, one-sided primary manifold crossings, and global orbit gluing.

## References

* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*, 2nd ed., Springer,
  2003, Ch. 28.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace Dynamics

section EuclidNorm2D

/-- Euclidean norm `√(v.1² + v.2²)` on `ℝ × ℝ`. -/
noncomputable def euclidNorm2D (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- Definitional expansion of `Dynamics.euclidNorm2D`. -/
theorem euclidNorm2D_def (v : ℝ × ℝ) :
    euclidNorm2D v = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := (rfl)

/-- Coordinate evaluation of `Dynamics.euclidNorm2D`. -/
@[simp]
theorem euclidNorm2D_apply (x y : ℝ) :
    euclidNorm2D (x, y) = Real.sqrt (x ^ 2 + y ^ 2) := (rfl)

/-- Nonnegativity of `Dynamics.euclidNorm2D`. -/
theorem euclidNorm2D_nonneg (v : ℝ × ℝ) : 0 ≤ euclidNorm2D v :=
  Real.sqrt_nonneg _

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
@[simp, grind =]
theorem euclidNorm2D_sq (v : ℝ × ℝ) : euclidNorm2D v ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `euclidNorm2D v` is strictly positive if and only if `v ≠ 0`. -/
@[simp]
theorem euclidNorm2D_pos_iff (v : ℝ × ℝ) : 0 < euclidNorm2D v ↔ v ≠ 0 := by
  rw [euclidNorm2D_def, Real.sqrt_pos]
  constructor
  · intro h h0
    subst h0
    simp at h
  · intro hne
    rcases eq_or_ne v.1 0 with hv1 | hv1
    · have hv2 : v.2 ≠ 0 := fun hv2 ↦ hne (Prod.ext hv1 hv2)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv2)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg _)

/-- `euclidNorm2D v = 0` if and only if `v = 0`. -/
@[simp]
theorem euclidNorm2D_eq_zero_iff (v : ℝ × ℝ) : euclidNorm2D v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos := (euclidNorm2D_pos_iff v).2 hne
    linarith
  · rintro rfl
    simp [euclidNorm2D_def]

/-- `euclidNorm2D v ≠ 0` if and only if `v ≠ 0`. -/
theorem euclidNorm2D_ne_zero_iff (v : ℝ × ℝ) : euclidNorm2D v ≠ 0 ↔ v ≠ 0 :=
  not_congr (euclidNorm2D_eq_zero_iff v)

/-- `euclidNorm2D` vanishes at `0`. -/
@[simp]
theorem euclidNorm2D_zero : euclidNorm2D 0 = 0 := by
  simp [euclidNorm2D_def]

/-- Scaling homogeneity of `Dynamics.euclidNorm2D`. -/
theorem euclidNorm2D_smul (c : ℝ) (v : ℝ × ℝ) :
    euclidNorm2D (c • v) = |c| * euclidNorm2D v := by
  rw [euclidNorm2D_def, euclidNorm2D_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `Dynamics.euclidNorm2D`. -/
theorem euclidNorm2D_neg (v : ℝ × ℝ) : euclidNorm2D (-v) = euclidNorm2D v := by
  rw [← neg_one_smul ℝ v, euclidNorm2D_smul, abs_neg, abs_one, one_mul]

end EuclidNorm2D

section PlanarHyperbolicSaddle

/-- A planar vector field `f : ℝ × ℝ → ℝ × ℝ` has a hyperbolic saddle at `p₀` if `f p₀ = 0`,
`f` is differentiable at `p₀`, and `fderiv ℝ f p₀` is conjugate via a linear homeomorphism to a
diagonal matrix `diag(lam₁, lam₂)` with `lam₁ < 0 < lam₂`. -/
def IsPlanarHyperbolicSaddle (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) : Prop :=
  f p₀ = 0 ∧ DifferentiableAt ℝ f p₀ ∧
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (lam₁ lam₂ : ℝ),
      lam₁ < 0 ∧ 0 < lam₂ ∧ ∀ v : ℝ × ℝ, fderiv ℝ f p₀ (e v) = e (lam₁ * v.1, lam₂ * v.2)

/-- Definitional expansion of `Dynamics.IsPlanarHyperbolicSaddle`. -/
theorem isPlanarHyperbolicSaddle_def (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) :
    IsPlanarHyperbolicSaddle f p₀ =
      (f p₀ = 0 ∧ DifferentiableAt ℝ f p₀ ∧
        ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (lam₁ lam₂ : ℝ),
          lam₁ < 0 ∧ 0 < lam₂ ∧
            ∀ v : ℝ × ℝ, fderiv ℝ f p₀ (e v) = e (lam₁ * v.1, lam₂ * v.2)) := (rfl)

/-- Characterization of `Dynamics.IsPlanarHyperbolicSaddle`. -/
@[simp, grind =]
theorem isPlanarHyperbolicSaddle_iff (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) :
    IsPlanarHyperbolicSaddle f p₀ ↔
      f p₀ = 0 ∧ DifferentiableAt ℝ f p₀ ∧
        ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (lam₁ lam₂ : ℝ),
          lam₁ < 0 ∧ 0 < lam₂ ∧
            ∀ v : ℝ × ℝ, fderiv ℝ f p₀ (e v) = e (lam₁ * v.1, lam₂ * v.2) := (Iff.rfl)

/-- A hyperbolic saddle point is an equilibrium of the vector field. -/
theorem IsPlanarHyperbolicSaddle.eq_zero {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f p₀) : f p₀ = 0 :=
  h.1

/-- The vector field is differentiable at a hyperbolic saddle point. -/
theorem IsPlanarHyperbolicSaddle.differentiableAt {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (h : IsPlanarHyperbolicSaddle f p₀) : DifferentiableAt ℝ f p₀ :=
  h.2.1

end PlanarHyperbolicSaddle

section HomoclinicOrbit

/-- A trajectory `u_h : ℝ → ℝ × ℝ` is an unperturbed homoclinic orbit to `p₀` for `f` if it is
an integral curve of `f` on `ℝ`, approaches `p₀` as `t → ±∞`, and satisfies `u_h 0 ≠ p₀`. -/
def IsHomoclinicOrbit (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt u_h (f (u_h t)) t) ∧
    Tendsto u_h atTop (𝓝 p₀) ∧
    Tendsto u_h atBot (𝓝 p₀) ∧
    u_h 0 ≠ p₀

/-- Definitional expansion of `Dynamics.IsHomoclinicOrbit`. -/
theorem isHomoclinicOrbit_def (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) :
    IsHomoclinicOrbit f p₀ u_h =
      ((∀ t : ℝ, HasDerivAt u_h (f (u_h t)) t) ∧
        Tendsto u_h atTop (𝓝 p₀) ∧
        Tendsto u_h atBot (𝓝 p₀) ∧
        u_h 0 ≠ p₀) := (rfl)

/-- Characterization of `Dynamics.IsHomoclinicOrbit`. -/
@[simp, grind =]
theorem isHomoclinicOrbit_iff (f : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) :
    IsHomoclinicOrbit f p₀ u_h ↔
      (∀ t : ℝ, HasDerivAt u_h (f (u_h t)) t) ∧
        Tendsto u_h atTop (𝓝 p₀) ∧
        Tendsto u_h atBot (𝓝 p₀) ∧
        u_h 0 ≠ p₀ := (Iff.rfl)

/-- An unperturbed homoclinic orbit satisfies the differential equation at every time `t`. -/
theorem IsHomoclinicOrbit.hasDerivAt {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    (h : IsHomoclinicOrbit f p₀ u_h) (t : ℝ) : HasDerivAt u_h (f (u_h t)) t :=
  h.1 t

/-- Forward asymptotic limit of an unperturbed homoclinic orbit. -/
theorem IsHomoclinicOrbit.tendsto_atTop {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    (h : IsHomoclinicOrbit f p₀ u_h) : Tendsto u_h atTop (𝓝 p₀) :=
  h.2.1

/-- Backward asymptotic limit of an unperturbed homoclinic orbit. -/
theorem IsHomoclinicOrbit.tendsto_atBot {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    (h : IsHomoclinicOrbit f p₀ u_h) : Tendsto u_h atBot (𝓝 p₀) :=
  h.2.2.1

/-- Non-degeneracy of an unperturbed homoclinic orbit at `t = 0`. -/
theorem IsHomoclinicOrbit.at_zero_ne {f : ℝ × ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    (h : IsHomoclinicOrbit f p₀ u_h) : u_h 0 ≠ p₀ :=
  h.2.2.2

end HomoclinicOrbit

section HamiltonianHelper

open scoped InnerProductSpace

private lemma fderiv_eq_coprod_innerSL (H : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fderiv ℝ H x =
      (innerSL ℝ (fderiv ℝ H x (1, 0))).coprod (innerSL ℝ (fderiv ℝ H x (0, 1))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  calc fderiv ℝ H x v
      = fderiv ℝ H x (v.1 • (1, 0) + v.2 • (0, 1)) := by rw [← hv]
    _ = v.1 * fderiv ℝ H x (1, 0) + v.2 * fderiv ℝ H x (0, 1) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = ((innerSL ℝ (fderiv ℝ H x (1, 0))).coprod
          (innerSL ℝ (fderiv ℝ H x (0, 1)))) v := by
        simp [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, RCLike.inner_apply]

private lemma stdSymplecticForm_hamiltonianVectorField_eq {H : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hH : DifferentiableAt ℝ H x) :
    TauCeti.stdSymplecticForm.hamiltonianVectorField H x =
      (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0)) := by
  have hfd : HasFDerivAt H
      ((innerSL ℝ (fderiv ℝ H x (1, 0))).coprod (innerSL ℝ (fderiv ℝ H x (0, 1)))) x := by
    rw [← fderiv_eq_coprod_innerSL H x]
    exact hH.hasFDerivAt
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField hfd

end HamiltonianHelper

section AperiodicMelnikovIntegral

/-- Time-shifted improper aperiodic Melnikov integral along `u_h` with perturbation `g`. -/
noncomputable def aperiodicMelnikov (u_h : ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (t₀ : ℝ) : ℝ :=
  ∫ t : ℝ, deriv (fun s ↦ (u_h s).1) t * (g (t + t₀) (u_h t)).2 -
    deriv (fun s ↦ (u_h s).2) t * (g (t + t₀) (u_h t)).1

/-- Definitional expansion of `Dynamics.aperiodicMelnikov`. -/
theorem aperiodicMelnikov_def (u_h : ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (t₀ : ℝ) :
    aperiodicMelnikov u_h g t₀ =
      ∫ t : ℝ, deriv (fun s ↦ (u_h s).1) t * (g (t + t₀) (u_h t)).2 -
        deriv (fun s ↦ (u_h s).2) t * (g (t + t₀) (u_h t)).1 := (rfl)

/-- Wedge-product expression for `Dynamics.aperiodicMelnikov` along a differentiable curve `u_h`
with derivative `v`. -/
theorem aperiodicMelnikov_eq_wedge {u_h v : ℝ → ℝ × ℝ}
    (hu : ∀ t : ℝ, HasDerivAt u_h (v t) t) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (t₀ : ℝ) :
    aperiodicMelnikov u_h g t₀ =
      ∫ t : ℝ, (v t).1 * (g (t + t₀) (u_h t)).2 - (v t).2 * (g (t + t₀) (u_h t)).1 := by
  rw [aperiodicMelnikov_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have h1 : HasDerivAt (fun s ↦ (u_h s).1) (v t).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  have h2 : HasDerivAt (fun s ↦ (u_h s).2) (v t).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)
  dsimp only
  rw [h1.deriv, h2.deriv]

/-- For an integral curve of the standard Hamiltonian vector field `X_H`, `aperiodicMelnikov`
equals the integral of `dH(u_h t)(g (t + t₀) (u_h t))`. -/
theorem aperiodicMelnikov_eq_fderiv_hamiltonian {H : ℝ × ℝ → ℝ} {u_h : ℝ → ℝ × ℝ}
    (hu : ∀ t : ℝ,
      HasDerivAt u_h (TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h t)) t)
    (hH : ∀ t : ℝ, DifferentiableAt ℝ H (u_h t))
    (g : ℝ → (ℝ × ℝ) → ℝ × ℝ) (t₀ : ℝ) :
    aperiodicMelnikov u_h g t₀ =
      ∫ t : ℝ, fderiv ℝ H (u_h t) (g (t + t₀) (u_h t)) := by
  rw [aperiodicMelnikov_eq_wedge hu g t₀]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  have hX := stdSymplecticForm_hamiltonianVectorField_eq (hH t)
  dsimp only
  rw [hX]
  let w := g (t + t₀) (u_h t)
  have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
  calc fderiv ℝ H (u_h t) (0, 1) * w.2 - (-fderiv ℝ H (u_h t) (1, 0)) * w.1
      = w.1 * fderiv ℝ H (u_h t) (1, 0) + w.2 * fderiv ℝ H (u_h t) (0, 1) := by ring
    _ = fderiv ℝ H (u_h t) (w.1 • (1, 0) + w.2 • (0, 1)) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = fderiv ℝ H (u_h t) w := by rw [← hw]

end AperiodicMelnikovIntegral

section CrossSection

/-- Unit normal cross-section direction orthogonal to `f (u_h 0)` at the basepoint `u_h 0`. -/
noncomputable def normalCrossSectionDir (f : ℝ × ℝ → ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) : ℝ × ℝ :=
  let v₀ := f (u_h 0)
  (1 / euclidNorm2D v₀) • (-v₀.2, v₀.1)

/-- Definitional expansion of `Dynamics.normalCrossSectionDir`. -/
theorem normalCrossSectionDir_def (f : ℝ × ℝ → ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) :
    normalCrossSectionDir f u_h =
      (1 / euclidNorm2D (f (u_h 0))) • (-(f (u_h 0)).2, (f (u_h 0)).1) := (rfl)

/-- `normalCrossSectionDir f u_h` is Euclidean-orthogonal to `f (u_h 0)`. -/
theorem normalCrossSectionDir_dot_zero (f : ℝ × ℝ → ℝ × ℝ) (u_h : ℝ → ℝ × ℝ) :
    (f (u_h 0)).1 * (normalCrossSectionDir f u_h).1 +
      (f (u_h 0)).2 * (normalCrossSectionDir f u_h).2 = 0 := by
  rw [normalCrossSectionDir_def]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `normalCrossSectionDir f u_h` has unit Euclidean norm whenever `f (u_h 0) ≠ 0`. -/
theorem euclidNorm2D_normalCrossSectionDir {f : ℝ × ℝ → ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    (hne : f (u_h 0) ≠ 0) :
    euclidNorm2D (normalCrossSectionDir f u_h) = 1 := by
  rw [normalCrossSectionDir_def, euclidNorm2D_smul]
  have hpos : 0 < euclidNorm2D (f (u_h 0)) := (euclidNorm2D_pos_iff _).2 hne
  have hrot : euclidNorm2D (-(f (u_h 0)).2, (f (u_h 0)).1) = euclidNorm2D (f (u_h 0)) := by
    rw [euclidNorm2D_apply, euclidNorm2D_def]
    congr 1
    ring
  rw [hrot, abs_of_pos (one_div_pos.2 hpos), one_div_mul_cancel hpos.ne']

/-- Evaluating `fderiv ℝ H (u_h 0)` on the normal cross-section direction yields the Euclidean
speed `euclidNorm2D (X_H (u_h 0))`. -/
theorem fderiv_hamiltonian_normalCrossSectionDir {H : ℝ × ℝ → ℝ} {u_h : ℝ → ℝ × ℝ}
    (hH : DifferentiableAt ℝ H (u_h 0))
    (hne : TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0) ≠ 0) :
    fderiv ℝ H (u_h 0)
        (normalCrossSectionDir (TauCeti.stdSymplecticForm.hamiltonianVectorField H) u_h) =
      euclidNorm2D (TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0)) := by
  set v₀ := TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h 0)
  have hX : v₀ = (fderiv ℝ H (u_h 0) (0, 1), -fderiv ℝ H (u_h 0) (1, 0)) :=
    stdSymplecticForm_hamiltonianVectorField_eq hH
  have hrot : (-v₀.2, v₀.1) =
      fderiv ℝ H (u_h 0) (1, 0) • (1, 0) + fderiv ℝ H (u_h 0) (0, 1) • (0, 1) := by
    rw [hX]
    ext <;> simp
  have hpos : 0 < euclidNorm2D v₀ := (euclidNorm2D_pos_iff v₀).2 hne
  rw [normalCrossSectionDir_def]
  change fderiv ℝ H (u_h 0) ((1 / euclidNorm2D v₀) • (-v₀.2, v₀.1)) = euclidNorm2D v₀
  rw [map_smul, hrot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsq : fderiv ℝ H (u_h 0) (1, 0) * fderiv ℝ H (u_h 0) (1, 0) +
      fderiv ℝ H (u_h 0) (0, 1) * fderiv ℝ H (u_h 0) (0, 1) = euclidNorm2D v₀ ^ 2 := by
    rw [euclidNorm2D_sq, hX]
    dsimp
    ring
  rw [hsq, one_div_mul_eq_div, sq, mul_div_cancel_right₀ _ hpos.ne']

end CrossSection

section PerturbedSaddleAndCrossings

/-- Persistence of a planar hyperbolic saddle under nonautonomous perturbation `ε • g t`:
`γ` is a global integral curve of `f + ε • g t` staying within `O(ε)` and `r₀` of `p₀`, and is
the unique global solution confined to `closedBall p₀ r₀`. -/
def IsPerturbedHyperbolicSaddle (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (p₀ : ℝ × ℝ) (r₀ C ε : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt γ (f (γ t) + ε • g t (γ t)) t) ∧
    (∀ t : ℝ, ‖γ t - p₀‖ ≤ C * ε) ∧
    (∀ t : ℝ, ‖γ t - p₀‖ ≤ r₀) ∧
    (∀ ψ : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t) →
      (∀ t : ℝ, ‖ψ t - p₀‖ ≤ r₀) → ψ = γ)

/-- Definitional expansion of `Dynamics.IsPerturbedHyperbolicSaddle`. -/
theorem isPerturbedHyperbolicSaddle_def (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (p₀ : ℝ × ℝ) (r₀ C ε : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ =
      ((∀ t : ℝ, HasDerivAt γ (f (γ t) + ε • g t (γ t)) t) ∧
        (∀ t : ℝ, ‖γ t - p₀‖ ≤ C * ε) ∧
        (∀ t : ℝ, ‖γ t - p₀‖ ≤ r₀) ∧
        (∀ ψ : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t) →
          (∀ t : ℝ, ‖ψ t - p₀‖ ≤ r₀) → ψ = γ)) := (rfl)

/-- Characterization of `Dynamics.IsPerturbedHyperbolicSaddle`. -/
@[simp, grind =]
theorem isPerturbedHyperbolicSaddle_iff (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (p₀ : ℝ × ℝ) (r₀ C ε : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ ↔
      (∀ t : ℝ, HasDerivAt γ (f (γ t) + ε • g t (γ t)) t) ∧
        (∀ t : ℝ, ‖γ t - p₀‖ ≤ C * ε) ∧
        (∀ t : ℝ, ‖γ t - p₀‖ ≤ r₀) ∧
        (∀ ψ : ℝ → ℝ × ℝ,
          (∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t) →
          (∀ t : ℝ, ‖ψ t - p₀‖ ≤ r₀) → ψ = γ) := (Iff.rfl)

/-- A perturbed hyperbolic saddle trajectory satisfies the perturbed ODE at all times. -/
theorem IsPerturbedHyperbolicSaddle.hasDerivAt {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {p₀ : ℝ × ℝ} {r₀ C ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ) (t : ℝ) :
    HasDerivAt γ (f (γ t) + ε • g t (γ t)) t :=
  h.1 t

/-- A perturbed hyperbolic saddle trajectory stays within `C * ε` of `p₀`. -/
theorem IsPerturbedHyperbolicSaddle.norm_sub_le {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {p₀ : ℝ × ℝ} {r₀ C ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ) (t : ℝ) :
    ‖γ t - p₀‖ ≤ C * ε :=
  h.2.1 t

/-- A perturbed hyperbolic saddle trajectory stays within `r₀` of `p₀`. -/
theorem IsPerturbedHyperbolicSaddle.norm_sub_le_radius {f : ℝ × ℝ → ℝ × ℝ}
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {p₀ : ℝ × ℝ} {r₀ C ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ) (t : ℝ) :
    ‖γ t - p₀‖ ≤ r₀ :=
  h.2.2.1 t

/-- Tube uniqueness for a perturbed hyperbolic saddle trajectory. -/
theorem IsPerturbedHyperbolicSaddle.unique {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {p₀ : ℝ × ℝ} {r₀ C ε : ℝ} {γ : ℝ → ℝ × ℝ}
    (h : IsPerturbedHyperbolicSaddle f g p₀ r₀ C ε γ) {ψ : ℝ → ℝ × ℝ}
    (hψ_sol : ∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t)
    (hψ_bd : ∀ t : ℝ, ‖ψ t - p₀‖ ≤ r₀) : ψ = γ :=
  h.2.2.2 ψ hψ_sol hψ_bd

/-- A primary unstable crossing at time `t₀` and signed normal offset `d` is a backward
solution `ψ` on `(-∞, t₀]` passing through `u_h 0 + d • n₀` at `t₀`, remaining within `r₀` of
the time-shifted homoclinic orbit `u_h (t - t₀)`, and decaying exponentially to `γ t` at rate
`α` as `t → -∞`. -/
def IsPrimaryUnstableCrossing (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ × ℝ,
    (∀ t ≤ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Iic t₀) t) ∧
    ψ t₀ = u_h 0 + d • n₀ ∧
    (∀ t ≤ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
    (∀ t ≤ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (α * (t - t₀)))

/-- Definitional expansion of `Dynamics.IsPrimaryUnstableCrossing`. -/
theorem isPrimaryUnstableCrossing_def (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) :
    IsPrimaryUnstableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d =
      (∃ ψ : ℝ → ℝ × ℝ,
        (∀ t ≤ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Iic t₀) t) ∧
        ψ t₀ = u_h 0 + d • n₀ ∧
        (∀ t ≤ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
        (∀ t ≤ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (α * (t - t₀)))) := (rfl)

/-- Characterization of `Dynamics.IsPrimaryUnstableCrossing`. -/
@[simp, grind =]
theorem isPrimaryUnstableCrossing_iff (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) :
    IsPrimaryUnstableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d ↔
      ∃ ψ : ℝ → ℝ × ℝ,
        (∀ t ≤ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Iic t₀) t) ∧
        ψ t₀ = u_h 0 + d • n₀ ∧
        (∀ t ≤ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
        (∀ t ≤ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (α * (t - t₀))) := (Iff.rfl)

/-- A primary stable crossing at time `t₀` and signed normal offset `d` is a forward solution
`ψ` on `[t₀, +∞)` passing through `u_h 0 + d • n₀` at `t₀`, remaining within `r₀` of the
time-shifted homoclinic orbit `u_h (t - t₀)`, and decaying exponentially to `γ t` at rate `α` as
`t → +∞`. -/
def IsPrimaryStableCrossing (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ × ℝ,
    (∀ t ≥ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Ici t₀) t) ∧
    ψ t₀ = u_h 0 + d • n₀ ∧
    (∀ t ≥ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
    (∀ t ≥ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (-α * (t - t₀)))

/-- Definitional expansion of `Dynamics.IsPrimaryStableCrossing`. -/
theorem isPrimaryStableCrossing_def (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) :
    IsPrimaryStableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d =
      (∃ ψ : ℝ → ℝ × ℝ,
        (∀ t ≥ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Ici t₀) t) ∧
        ψ t₀ = u_h 0 + d • n₀ ∧
        (∀ t ≥ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
        (∀ t ≥ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (-α * (t - t₀)))) := (rfl)

/-- Characterization of `Dynamics.IsPrimaryStableCrossing`. -/
@[simp, grind =]
theorem isPrimaryStableCrossing_iff (f : ℝ × ℝ → ℝ × ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (u_h : ℝ → ℝ × ℝ) (n₀ : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (r₀ C_dec α ε t₀ d : ℝ) :
    IsPrimaryStableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d ↔
      ∃ ψ : ℝ → ℝ × ℝ,
        (∀ t ≥ t₀, HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Set.Ici t₀) t) ∧
        ψ t₀ = u_h 0 + d • n₀ ∧
        (∀ t ≥ t₀, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
        (∀ t ≥ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (-α * (t - t₀))) := (Iff.rfl)

/-- Gluing a matching primary unstable branch on `(-∞, t₀]` and primary stable branch on
`[t₀, +∞)` yields a global perturbed homoclinic trajectory asymptotic to `γ` in both time
directions. -/
theorem exists_perturbedHomoclinic_of_crossing_eq
    {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    {u_h : ℝ → ℝ × ℝ} {n₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {r₀ C_dec α ε t₀ d : ℝ}
    (hu : IsPrimaryUnstableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d)
    (hs : IsPrimaryStableCrossing f g u_h n₀ γ r₀ C_dec α ε t₀ d) :
    ∃ ψ : ℝ → ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t) ∧
      ψ t₀ = u_h 0 + d • n₀ ∧
      (∀ t : ℝ, ‖ψ t - u_h (t - t₀)‖ ≤ r₀) ∧
      (∀ t ≤ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (α * (t - t₀))) ∧
      (∀ t ≥ t₀, ‖ψ t - γ t‖ ≤ C_dec * Real.exp (-α * (t - t₀))) := by
  classical
  obtain ⟨ψ_u, hu_sol, hu_t₀, hu_tube, hu_dec⟩ := hu
  obtain ⟨ψ_s, hs_sol, hs_t₀, hs_tube, hs_dec⟩ := hs
  let ψ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₀ then ψ_u t else ψ_s t
  have h_eq_Iic : ∀ t ∈ Iic t₀, ψ t = ψ_u t := fun t ht ↦ by
    simp only [ψ, mem_Iic.1 ht, ↓reduceIte]
  have h_eq_Ici : ∀ t ∈ Ici t₀, ψ t = ψ_s t := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | hlt
    · simp only [ψ, le_rfl, ↓reduceIte, hu_t₀, hs_t₀]
    · simp only [ψ, not_le.2 hlt, ↓reduceIte]
  refine ⟨ψ, fun t ↦ ?_, by simp [ψ, hu_t₀], fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · have hcongr : ψ =ᶠ[𝓝 t] ψ_u :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs_lt ↦ h_eq_Iic s (le_of_lt hs_lt)
      have hd := (hu_sol t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
      exact (hd.congr_of_eventuallyEq hcongr).congr_deriv (by rw [h_eq_Iic t hlt.le])
    · have hd_u : HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Iic t) t := by
        simpa [h_eq_Iic t le_rfl] using
          (hu_sol t le_rfl).congr (fun s hs_mem ↦ h_eq_Iic s hs_mem) (h_eq_Iic t le_rfl)
      have hd_s : HasDerivWithinAt ψ (f (ψ t) + ε • g t (ψ t)) (Ici t) t := by
        simpa [h_eq_Ici t le_rfl] using
          (hs_sol t le_rfl).congr (fun s hs_mem ↦ h_eq_Ici s hs_mem) (h_eq_Ici t le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hd_u.union hd_s
    · have hcongr : ψ =ᶠ[𝓝 t] ψ_s :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs_gt ↦ h_eq_Ici s (le_of_lt hs_gt)
      have hd := (hs_sol t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
      exact (hd.congr_of_eventuallyEq hcongr).congr_deriv (by rw [h_eq_Ici t hgt.le])
  · rcases le_total t t₀ with ht | ht
    · rw [h_eq_Iic t ht]; exact hu_tube t ht
    · rw [h_eq_Ici t ht]; exact hs_tube t ht
  · rw [h_eq_Iic t ht]; exact hu_dec t ht
  · rw [h_eq_Ici t ht]; exact hs_dec t ht

end PerturbedSaddleAndCrossings

end Dynamics
