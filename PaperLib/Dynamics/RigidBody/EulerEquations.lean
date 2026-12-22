module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Dynamics.RigidBody.InertiaTensor

import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Independence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval

/-!
# Euler's Rigid-Body Equations, First Integrals, Closed-Form Integration, and Mode Independence

Coordinate-exact theory of Euler's rigid-body rotational equations on $\mathbb{R}^3$, connecting
general matrix inertia systems, principal-axis systems, moving frames on $\mathrm{SO}(3)$,
real-analytic uniqueness, explicit integration across all regimes (isotropic, axisymmetric,
asymmetric equilibria, extended Jacobi elliptic orbits, and hyperbolic separatrices), and
functional linear independence of nonlinear Euler modes.

## Main declarations

- **Definitions & API**: `Dynamics.IsMatrixEulerSolution`, `Dynamics.isMatrixEulerSolution_def`,
  `Dynamics.isMatrixEulerSolution_iff`, `Dynamics.eulerField`, `Dynamics.eulerField_def`,
  `Dynamics.eulerField_apply_zero`, `Dynamics.eulerField_apply_one`,
  `Dynamics.eulerField_apply_two`, `Dynamics.IsPrincipalEulerSolution`,
  `Dynamics.isPrincipalEulerSolution_def`, `Dynamics.isPrincipalEulerSolution_iff`,
  `Dynamics.rotKineticEnergyTwo`, `Dynamics.rotKineticEnergyTwo_def`,
  `Dynamics.rotKineticEnergyTwo_apply`,
  `Dynamics.rotKineticEnergyTwo_eq_dotProduct_diagonal_mulVec`, `Dynamics.angularMomentumNormSq`,
  `Dynamics.angularMomentumNormSq_def`, `Dynamics.angularMomentumNormSq_apply`,
  `Dynamics.angularMomentumNormSq_eq_dotProduct_self`.
- **First integrals & analyticity**: `Dynamics.isMatrixEulerSolution_iff_hasDerivAt`,
  `Dynamics.isPrincipalEulerSolution_iff_coords`, `Dynamics.IsPrincipalEulerSolution.comp_add`,
  `Dynamics.IsMatrixEulerSolution.dotProduct_mulVec_self_const`,
  `Dynamics.IsMatrixEulerSolution.dotProduct_deriv_mulVec_eq_zero`,
  `Dynamics.IsMatrixEulerSolution.dotProduct_mulVec_const`,
  `Dynamics.hasDerivAt_mulVec_frame_inertia_iff`,
  `Dynamics.isMatrixEulerSolution_iff_spatialAngularMomentum_const`,
  `Dynamics.hasDerivAt_inertiaTensor_mulVec_iff`, `Dynamics.isMatrixEulerSolution_diagonal_iff`,
  `Dynamics.IsPrincipalEulerSolution.rotKineticEnergyTwo_const`,
  `Dynamics.IsPrincipalEulerSolution.angularMomentumNormSq_const`, `Dynamics.analyticAt_eulerField`,
  `Dynamics.eq_of_isPrincipalEulerSolution_eq_at`,
  `Dynamics.const_of_isPrincipalEulerSolution_isotropic`,
  `Dynamics.const_of_isMatrixEulerSolution_diagonal_isotropic`.
- **Closed-form integration**: `Dynamics.eq_trig_of_isPrincipalEulerSolution_axisymmetric`,
  `Dynamics.exists_polar_of_isPrincipalEulerSolution_axisymmetric`,
  `Dynamics.eq_const_zero_of_normSq_eq_mul_zero`, `Dynamics.eq_const_two_of_normSq_eq_mul_two`,
  `Dynamics.eq_const_one_of_kineticEnergy_eq_mid`, `Dynamics.mid_sq_ne_rotKineticEnergyTwo_of_ne`,
  `Dynamics.mid_sq_ne_rotKineticEnergyTwo_of_normSq_ne_mul_one`, `Dynamics.ellipticModulusSq`,
  `Dynamics.ellipticModulusSq_def`, `Dynamics.ellipticModulusSq_apply`, `Dynamics.ellipticModulus`,
  `Dynamics.ellipticModulus_def`, `Dynamics.ellipticModulus_apply`, `Dynamics.eulerRate`,
  `Dynamics.eulerRate_def`, `Dynamics.eulerRate_apply`, `Dynamics.eulerAmp₀`,
  `Dynamics.eulerAmp₀_def`, `Dynamics.eulerAmp₀_apply`, `Dynamics.eulerAmp₁`,
  `Dynamics.eulerAmp₁_def`, `Dynamics.eulerAmp₁_apply`, `Dynamics.eulerAmp₂`,
  `Dynamics.eulerAmp₂_def`, `Dynamics.eulerAmp₂_apply`, `Dynamics.eulerJacobiCurve`,
  `Dynamics.eulerJacobiCurve_def`, `Dynamics.eulerJacobiCurve_apply_zero`,
  `Dynamics.eulerJacobiCurve_apply_one`, `Dynamics.eulerJacobiCurve_apply_two`,
  `Dynamics.ellipticModulusSq_pos`, `Dynamics.ellipticModulus_sq`, `Dynamics.ellipticModulus_pos`,
  `Dynamics.one_sub_ellipticModulusSq`, `Dynamics.ellipticModulusSq_lt_one_iff`,
  `Dynamics.ellipticModulusSq_eq_one_iff`, `Dynamics.one_lt_ellipticModulusSq_iff`,
  `Dynamics.eulerRate_pos`, `Dynamics.eulerAmp₀_pos`, `Dynamics.eulerAmp₁_pos`,
  `Dynamics.eulerAmp₂_pos`, `Dynamics.isPrincipalEulerSolution_eulerJacobiCurve`,
  `Dynamics.rotKineticEnergyTwo_eulerJacobiCurve`,
  `Dynamics.angularMomentumNormSq_eulerJacobiCurve`, `Dynamics.eulerJacobiCurve_separatrix`,
  `Dynamics.exists_separatrix_of_isPrincipalEulerSolution`,
  `Dynamics.exists_eulerJacobiCurve_eq_of_isPrincipalEulerSolution`.
- **Linear independence & separatrix matrix**:
  `Dynamics.linearIndependent_axisymmetric_euler_modes`,
  `Dynamics.linearIndependent_asymmetric_euler_modes`,
  `Dynamics.linearIndependent_separatrix_euler_modes`, `Dynamics.eulerSeparatrixAlpha`,
  `Dynamics.eulerSeparatrixAlpha_def`, `Dynamics.eulerSeparatrixAlpha_apply`,
  `Dynamics.separatrix_mul_zero_one`, `Dynamics.separatrix_mul_two_zero`,
  `Dynamics.eulerSeparatrixMatrix`, `Dynamics.eulerSeparatrixMatrix_def`,
  `Dynamics.eulerSeparatrixMatrix_apply`, `Dynamics.det_eulerSeparatrixMatrix`,
  `Dynamics.det_eulerSeparatrixMatrix_pos`, `Dynamics.det_eulerSeparatrixMatrix_ne_zero`,
  `Dynamics.eq_zero_of_eulerSeparatrixMatrix_mulVec_eq_zero`.
- **Witnesses**: `Dynamics.isPrincipalEulerSolution_axisymmetric_witness`,
  `Dynamics.not_isPrincipalEulerSolution_witness`,
  `Dynamics.isPrincipalEulerSolution_stationary_witness`,
  `Dynamics.isPrincipalEulerSolution_nonseparatrix_witness`,
  `Dynamics.isPrincipalEulerSolution_separatrix_witness`,
  `Dynamics.det_eulerSeparatrixMatrix_witness`.

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Dynamics

namespace Dynamics

open Matrix
open scoped Matrix

/-! ### 1. Matrix and principal-axis Euler equations -/

section Definitions

/-- Predicate asserting that `Ω : ℝ → Fin 3 → ℝ` solves $(I\Omega)'(t) = -\Omega(t) \times
(I\Omega(t))$ for all $t \in \mathbb{R}$. -/
def IsMatrixEulerSolution (I : Matrix (Fin 3) (Fin 3) ℝ) (Ω : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun s ↦ I *ᵥ Ω s) (-(Ω t ⨯₃ (I *ᵥ Ω t))) t

/-- Definitional expansion of `Dynamics.IsMatrixEulerSolution`. -/
theorem isMatrixEulerSolution_def (I : Matrix (Fin 3) (Fin 3) ℝ) (Ω : ℝ → Fin 3 → ℝ) :
    IsMatrixEulerSolution I Ω =
      ∀ t : ℝ, HasDerivAt (fun s ↦ I *ᵥ Ω s) (-(Ω t ⨯₃ (I *ᵥ Ω t))) t := rfl

/-- Characterization of `Dynamics.IsMatrixEulerSolution`. -/
@[simp, grind =] theorem isMatrixEulerSolution_iff {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : ℝ → Fin 3 → ℝ} : IsMatrixEulerSolution I Ω ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ I *ᵥ Ω s) (-(Ω t ⨯₃ (I *ᵥ Ω t))) t := Iff.rfl

/-- Principal-axis Euler vector field. -/
noncomputable def eulerField (I Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((I 1 - I 2) / I 0) * (Ω 1 * Ω 2), ((I 2 - I 0) / I 1) * (Ω 2 * Ω 0),
    ((I 0 - I 1) / I 2) * (Ω 0 * Ω 1)]

/-- Definitional expansion of `Dynamics.eulerField`. -/
theorem eulerField_def (I Ω : Fin 3 → ℝ) : eulerField I Ω =
    ![((I 1 - I 2) / I 0) * (Ω 1 * Ω 2), ((I 2 - I 0) / I 1) * (Ω 2 * Ω 0),
      ((I 0 - I 1) / I 2) * (Ω 0 * Ω 1)] := rfl

/-- `0`-th coordinate of `Dynamics.eulerField`. -/
@[simp, grind =] theorem eulerField_apply_zero (I Ω : Fin 3 → ℝ) :
    eulerField I Ω 0 = ((I 1 - I 2) / I 0) * (Ω 1 * Ω 2) := rfl

/-- `1`-st coordinate of `Dynamics.eulerField`. -/
@[simp, grind =] theorem eulerField_apply_one (I Ω : Fin 3 → ℝ) :
    eulerField I Ω 1 = ((I 2 - I 0) / I 1) * (Ω 2 * Ω 0) := rfl

/-- `2`-nd coordinate of `Dynamics.eulerField`. -/
@[simp, grind =] theorem eulerField_apply_two (I Ω : Fin 3 → ℝ) :
    eulerField I Ω 2 = ((I 0 - I 1) / I 2) * (Ω 0 * Ω 1) := rfl

/-- Predicate asserting that `Ω : ℝ → Fin 3 → ℝ` solves $\dot{\Omega}(t) = F_I(\Omega(t))$. -/
def IsPrincipalEulerSolution (I : Fin 3 → ℝ) (Ω : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt Ω (eulerField I (Ω t)) t

/-- Definitional expansion of `Dynamics.IsPrincipalEulerSolution`. -/
theorem isPrincipalEulerSolution_def (I : Fin 3 → ℝ) (Ω : ℝ → Fin 3 → ℝ) :
    IsPrincipalEulerSolution I Ω = ∀ t : ℝ, HasDerivAt Ω (eulerField I (Ω t)) t := rfl

/-- Characterization of `Dynamics.IsPrincipalEulerSolution`. -/
@[simp, grind =] theorem isPrincipalEulerSolution_iff {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ} :
    IsPrincipalEulerSolution I Ω ↔ ∀ t : ℝ, HasDerivAt Ω (eulerField I (Ω t)) t := Iff.rfl

/-- Twice the rotational kinetic energy $2K(\Omega) = I_0\Omega_0^2 + I_1\Omega_1^2 +
I_2\Omega_2^2$. -/
noncomputable def rotKineticEnergyTwo (I Ω : Fin 3 → ℝ) : ℝ :=
  I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2

/-- Definitional expansion of `Dynamics.rotKineticEnergyTwo`. -/
theorem rotKineticEnergyTwo_def (I Ω : Fin 3 → ℝ) :
    rotKineticEnergyTwo I Ω = I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2 := rfl

/-- Evaluation of `Dynamics.rotKineticEnergyTwo`. -/
@[simp, grind =] theorem rotKineticEnergyTwo_apply (I Ω : Fin 3 → ℝ) :
    rotKineticEnergyTwo I Ω = I 0 * Ω 0 ^ 2 + I 1 * Ω 1 ^ 2 + I 2 * Ω 2 ^ 2 := rfl

/-- `Dynamics.rotKineticEnergyTwo I Ω` equals $\Omega \cdot (\mathrm{diag}(I)\Omega)$. -/
theorem rotKineticEnergyTwo_eq_dotProduct_diagonal_mulVec (I Ω : Fin 3 → ℝ) :
    rotKineticEnergyTwo I Ω = Ω ⬝ᵥ (Matrix.diagonal I *ᵥ Ω) :=
  (dotProduct_diagonal_mulVec I Ω).symm

/-- Squared angular momentum norm $|C(\Omega)|^2 = I_0^2\Omega_0^2 + I_1^2\Omega_1^2 +
I_2^2\Omega_2^2$. -/
noncomputable def angularMomentumNormSq (I Ω : Fin 3 → ℝ) : ℝ :=
  I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2

/-- Definitional expansion of `Dynamics.angularMomentumNormSq`. -/
theorem angularMomentumNormSq_def (I Ω : Fin 3 → ℝ) :
    angularMomentumNormSq I Ω = I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 := rfl

/-- Evaluation of `Dynamics.angularMomentumNormSq`. -/
@[simp, grind =] theorem angularMomentumNormSq_apply (I Ω : Fin 3 → ℝ) :
    angularMomentumNormSq I Ω = I 0 ^ 2 * Ω 0 ^ 2 + I 1 ^ 2 * Ω 1 ^ 2 + I 2 ^ 2 * Ω 2 ^ 2 := rfl

/-- `Dynamics.angularMomentumNormSq I Ω` equals $|\mathrm{diag}(I)\Omega|^2$. -/
theorem angularMomentumNormSq_eq_dotProduct_self (I Ω : Fin 3 → ℝ) :
    angularMomentumNormSq I Ω = (Matrix.diagonal I *ᵥ Ω) ⬝ᵥ (Matrix.diagonal I *ᵥ Ω) :=
  (diagonal_mulVec_dotProduct_self I Ω).symm

end Definitions

/-! ### 2. First integrals, moving-frame equivalence, analyticity, and isotropic rigidity -/

section FirstIntegralsAndUniqueness

private lemma eq_const_of_hasDerivAt_real_zero (f : ℝ → ℝ) (hf : ∀ t, HasDerivAt f 0 t)
    (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun t ↦ (by simpa using hf t : HasDerivAt f 0 t).differentiableAt)
    (fun t ↦ (by simpa using hf t : HasDerivAt f 0 t).deriv) t₁ t₂

/-- For a curve `Ω` with derivative `Ω'`, `IsMatrixEulerSolution I Ω` is equivalent to
$I\dot{\Omega}(t) = -\Omega(t) \times (I\Omega(t))$. -/
theorem isMatrixEulerSolution_iff_hasDerivAt {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω Ω' : ℝ → Fin 3 → ℝ} (hΩ : ∀ t, HasDerivAt Ω (Ω' t) t) :
    IsMatrixEulerSolution I Ω ↔ ∀ t, I *ᵥ Ω' t = -(Ω t ⨯₃ (I *ᵥ Ω t)) :=
  ⟨fun h t ↦ (hasDerivAt_const_mulVec I (hΩ t)).unique (h t),
    fun h t ↦ (hasDerivAt_const_mulVec I (hΩ t)).congr_deriv (h t)⟩

/-- Componentwise characterization of `Dynamics.IsPrincipalEulerSolution`. -/
theorem isPrincipalEulerSolution_iff_coords {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ} :
    IsPrincipalEulerSolution I Ω ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ Ω s 0) (((I 1 - I 2) / I 0) * (Ω t 1 * Ω t 2)) t ∧
        HasDerivAt (fun s ↦ Ω s 1) (((I 2 - I 0) / I 1) * (Ω t 2 * Ω t 0)) t ∧
        HasDerivAt (fun s ↦ Ω s 2) (((I 0 - I 1) / I 2) * (Ω t 0 * Ω t 1)) t := by
  simp only [isPrincipalEulerSolution_iff, hasDerivAt_pi]
  refine ⟨fun h t ↦ ⟨h t 0, h t 1, h t 2⟩, fun h t i ↦ ?_⟩
  fin_cases i <;> [exact (h t).1; exact (h t).2.1; exact (h t).2.2]

/-- Time-translation invariance of `Dynamics.IsPrincipalEulerSolution`. -/
theorem IsPrincipalEulerSolution.comp_add {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (t₀ : ℝ) :
    IsPrincipalEulerSolution I (fun s ↦ Ω (t₀ + s)) := fun s ↦ by
  rw [hasDerivAt_pi]; intro i
  convert ((hasDerivAt_pi.mp (hsol (t₀ + s))) i).comp s ((hasDerivAt_id s).const_add t₀) using 1
  · rfl
  · exact (mul_one _).symm

/-- Along any matrix Euler solution, $|I\Omega(t)|^2$ is globally constant in time. -/
theorem IsMatrixEulerSolution.dotProduct_mulVec_self_const {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hsol : IsMatrixEulerSolution I Ω) (t₁ t₂ : ℝ) :
    (I *ᵥ Ω t₁) ⬝ᵥ (I *ᵥ Ω t₁) = (I *ᵥ Ω t₂) ⬝ᵥ (I *ᵥ Ω t₂) :=
  eq_const_of_hasDerivAt_real_zero (fun t ↦ (I *ᵥ Ω t) ⬝ᵥ (I *ᵥ Ω t)) (fun t ↦
    (hasDerivAt_dotProduct (hsol t) (hsol t)).congr_deriv (by
      rw [dotProduct_comm (-(Ω t ⨯₃ (I *ᵥ Ω t))), dotProduct_neg, dot_cross_self, neg_zero,
        add_zero])) t₁ t₂

/-- If $I^\top = I$ and `HasDerivAt Ω Ω' t` along a matrix Euler solution, then
$\dot{\Omega}(t) \cdot (I\Omega(t)) = 0$. -/
theorem IsMatrixEulerSolution.dotProduct_deriv_mulVec_eq_zero {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : ℝ → Fin 3 → ℝ} {Ω' : Fin 3 → ℝ} {t : ℝ} (hsol : IsMatrixEulerSolution I Ω)
    (hI : Iᵀ = I) (hΩ : HasDerivAt Ω Ω' t) : Ω' ⬝ᵥ (I *ᵥ Ω t) = 0 := by
  have hmul : I *ᵥ Ω' = -(Ω t ⨯₃ (I *ᵥ Ω t)) := (hasDerivAt_const_mulVec I hΩ).unique (hsol t)
  calc Ω' ⬝ᵥ (I *ᵥ Ω t) = (Iᵀ *ᵥ Ω') ⬝ᵥ Ω t := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = -((Ω t ⨯₃ (I *ᵥ Ω t)) ⬝ᵥ Ω t) := by rw [hI, hmul, neg_dotProduct]
    _ = 0 := by rw [dotProduct_comm, dot_self_cross, neg_zero]

/-- If $I^\top = I$ and `Ω` is globally differentiable along a matrix Euler solution, then
$\Omega(t) \cdot (I\Omega(t))$ is globally constant in time. -/
theorem IsMatrixEulerSolution.dotProduct_mulVec_const {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hsol : IsMatrixEulerSolution I Ω) (hI : Iᵀ = I)
    (hΩ : Differentiable ℝ Ω) (t₁ t₂ : ℝ) :
    Ω t₁ ⬝ᵥ (I *ᵥ Ω t₁) = Ω t₂ ⬝ᵥ (I *ᵥ Ω t₂) :=
  eq_const_of_hasDerivAt_real_zero (fun t ↦ Ω t ⬝ᵥ (I *ᵥ Ω t)) (fun t ↦ by
    have hΩt := (hΩ t).hasDerivAt
    refine (hasDerivAt_dotProduct hΩt (hsol t)).congr_deriv ?_
    rw [hsol.dotProduct_deriv_mulVec_eq_zero hI hΩt, dotProduct_neg, dot_self_cross, neg_zero,
      zero_add]) t₁ t₂

/-- **Moving-frame angular-momentum equivalence** (pointwise): for a locally orthogonal curve
$R(s) \in \mathrm{O}(3)$ differentiable at $t$ with $\Omega(t) = \mathrm{bodyAngularVel}(R(t), R')$,
$\frac{\mathrm{d}}{\mathrm{d}t}(R(t) I \Omega(t)) = 0$ holds iff
$\frac{\mathrm{d}}{\mathrm{d}t}(I \Omega(t)) = -\Omega(t) \times (I \Omega(t))$. -/
theorem hasDerivAt_mulVec_frame_inertia_iff {I : Matrix (Fin 3) (Fin 3) ℝ}
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {R' : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ᶠ s in nhds t, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ i j, HasDerivAt (fun s ↦ R s i j) (R' i j) t)
    (hΩ : Ω t = bodyAngularVel (R t) R') :
    HasDerivAt (fun s ↦ R s *ᵥ (I *ᵥ Ω s)) 0 t ↔
      HasDerivAt (fun s ↦ I *ᵥ Ω s) (-(Ω t ⨯₃ (I *ᵥ Ω t))) t := by
  constructor
  · intro hL
    have hev : (fun s ↦ I *ᵥ Ω s) =ᶠ[nhds t] fun s ↦ (R s)ᵀ *ᵥ (R s *ᵥ (I *ᵥ Ω s)) :=
      hO.mono fun s hs ↦ by
        change I *ᵥ Ω s = (R s)ᵀ *ᵥ (R s *ᵥ (I *ᵥ Ω s))
        rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hs, Matrix.one_mulVec]
    have hprod :
        HasDerivAt (fun s ↦ (R s)ᵀ *ᵥ (R s *ᵥ (I *ᵥ Ω s))) (R'ᵀ *ᵥ (R t *ᵥ (I *ᵥ Ω t))) t := by
      refine (hasDerivAt_mulVec_frame (fun i j ↦ hR j i) hL).congr_deriv ?_
      change (R t)ᵀ *ᵥ 0 + R'ᵀ *ᵥ (R t *ᵥ (I *ᵥ Ω t)) = _
      rw [Matrix.mulVec_zero, zero_add]
    have hIΩ_y := hprod.congr_of_eventuallyEq hev
    have hRprod := hasDerivAt_mulVec_of_bodyAngularVel hO hR hIΩ_y
    rw [← hΩ] at hRprod
    have hz := congrArg (fun v ↦ (R t)ᵀ *ᵥ v) (hRprod.unique hL)
    have hcancel : R'ᵀ *ᵥ (R t *ᵥ (I *ᵥ Ω t)) + Ω t ⨯₃ (I *ᵥ Ω t) = 0 := by
      simpa only [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hO.self_of_nhds,
        Matrix.one_mulVec, Matrix.mulVec_zero] using hz
    exact hIΩ_y.congr_deriv (eq_neg_of_add_eq_zero_left hcancel)
  · intro hIΩ
    refine (hasDerivAt_mulVec_of_bodyAngularVel hO hR hIΩ).congr_deriv ?_
    rw [← hΩ, neg_add_cancel, Matrix.mulVec_zero]

/-- **Moving-frame angular-momentum equivalence** (global): if $R(t) \in \mathrm{O}(3)$ is
everywhere differentiable with derivative $R'(t)$ and body angular velocity $\Omega(t)$, then
$R(t) I \Omega(t)$ has zero derivative everywhere iff `IsMatrixEulerSolution I Ω`. -/
theorem isMatrixEulerSolution_iff_spatialAngularMomentum_const {I : Matrix (Fin 3) (Fin 3) ℝ}
    {R R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hO : ∀ t, R t ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ t i j, HasDerivAt (fun s ↦ R s i j) (R' t i j) t)
    (hΩ : ∀ t, Ω t = bodyAngularVel (R t) (R' t)) :
    (∀ t, HasDerivAt (fun s ↦ R s *ᵥ (I *ᵥ Ω s)) 0 t) ↔ IsMatrixEulerSolution I Ω :=
  forall_congr' fun t ↦
    hasDerivAt_mulVec_frame_inertia_iff (Filter.Eventually.of_forall hO) (hR t) (hΩ t)

/-- **Newton–Euler particle-sum equivalence**: for $I = I(m, Q)$ and `HasDerivAt Ω Ω' t`, the
matrix Euler equation at $t$ holds iff the body-frame particle-torque balance vanishes. -/
theorem hasDerivAt_inertiaTensor_mulVec_iff {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (Q : ι → Fin 3 → ℝ) {Ω : ℝ → Fin 3 → ℝ} {Ω' : Fin 3 → ℝ} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) :
    (HasDerivAt (fun s ↦ inertiaTensor m Q *ᵥ Ω s)
        (-(Ω t ⨯₃ (inertiaTensor m Q *ᵥ Ω t))) t ↔
      ∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) = 0) ∧
      (∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) =
        ∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i)))) := by
  have hsum_eq : inertiaTensor m Q *ᵥ Ω' + Ω t ⨯₃ (inertiaTensor m Q *ᵥ Ω t) =
      ∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) := by
    rw [inertiaTensor_mulVec, inertiaTensor_mulVec, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_add]
  have hjac : ∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i) + Ω t ⨯₃ (Q i ⨯₃ (Ω t ⨯₃ Q i))) =
      ∑ i : ι, m i • (Q i ⨯₃ (Ω' ⨯₃ Q i + Ω t ⨯₃ (Ω t ⨯₃ Q i))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← cross_cross_cross_eq_cross_cross (Q i) (Ω t), ← map_add]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, hjac⟩
  · have heq := (hasDerivAt_const_mulVec (inertiaTensor m Q) hΩ).unique h
    rw [← hsum_eq, heq, neg_add_cancel]
  · refine (hasDerivAt_const_mulVec (inertiaTensor m Q) hΩ).congr_deriv ?_
    rw [← hsum_eq] at h; exact eq_neg_of_add_eq_zero_left h

/-- **Diagonal equivalence**: when $I_0, I_1, I_2 \neq 0$,
`IsMatrixEulerSolution (Matrix.diagonal I) Ω` holds iff `IsPrincipalEulerSolution I Ω`. -/
theorem isMatrixEulerSolution_diagonal_iff {I : Fin 3 → ℝ} (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0)
    (h2 : I 2 ≠ 0) (Ω : ℝ → Fin 3 → ℝ) :
    IsMatrixEulerSolution (Matrix.diagonal I) Ω ↔ IsPrincipalEulerSolution I Ω := by
  let D := Matrix.diagonal I; let Dinv := Matrix.diagonal fun k ↦ (I k)⁻¹
  have hDDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext a b; fin_cases a <;> fin_cases b <;> simp [h0, h1, h2]
  have hfield : ∀ v : Fin 3 → ℝ, Dinv *ᵥ (-(v ⨯₃ (D *ᵥ v))) = eulerField I v := fun v ↦ by
    ext k; fin_cases k <;>
      simp [D, Dinv, Matrix.mulVec_diagonal, crossProduct_apply_zero, crossProduct_apply_one,
        crossProduct_apply_two, div_eq_inv_mul] <;> ring
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hmul := hasDerivAt_const_mulVec Dinv (h t)
    have hfun : (fun s ↦ Dinv *ᵥ (D *ᵥ Ω s)) = Ω := funext fun s ↦ by
      rw [Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
    rwa [hfun, hfield (Ω t)] at hmul
  · refine (hasDerivAt_const_mulVec D (h t)).congr_deriv ?_
    ext k; fin_cases k <;> simp [D, Matrix.mulVec_diagonal, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two] <;> field_simp [h0, h1, h2]

/-- Conservation of rotational kinetic energy $2K(\Omega(t))$ along principal-axis Euler
solutions with nonzero principal moments $I_0, I_1, I_2 \neq 0$. -/
theorem IsPrincipalEulerSolution.rotKineticEnergyTwo_const {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0) (h2 : I 2 ≠ 0)
    (t₁ t₂ : ℝ) : rotKineticEnergyTwo I (Ω t₁) = rotKineticEnergyTwo I (Ω t₂) := by
  have hm := (isMatrixEulerSolution_diagonal_iff h0 h1 h2 Ω).mpr hsol
  rw [rotKineticEnergyTwo_eq_dotProduct_diagonal_mulVec,
    rotKineticEnergyTwo_eq_dotProduct_diagonal_mulVec]
  exact hm.dotProduct_mulVec_const (Matrix.diagonal_transpose I)
    (fun t ↦ (hsol t).differentiableAt) t₁ t₂

/-- Conservation of squared angular momentum $|C(\Omega(t))|^2$ along principal-axis Euler
solutions with nonzero principal moments $I_0, I_1, I_2 \neq 0$. -/
theorem IsPrincipalEulerSolution.angularMomentumNormSq_const {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : I 0 ≠ 0) (h1 : I 1 ≠ 0) (h2 : I 2 ≠ 0)
    (t₁ t₂ : ℝ) : angularMomentumNormSq I (Ω t₁) = angularMomentumNormSq I (Ω t₂) := by
  have hm := (isMatrixEulerSolution_diagonal_iff h0 h1 h2 Ω).mpr hsol
  rw [angularMomentumNormSq_eq_dotProduct_self, angularMomentumNormSq_eq_dotProduct_self]
  exact hm.dotProduct_mulVec_self_const t₁ t₂

/-- The principal-axis Euler vector field `Dynamics.eulerField I` is real-analytic everywhere. -/
theorem analyticAt_eulerField (I Ω : Fin 3 → ℝ) : AnalyticAt ℝ (eulerField I) Ω := by
  have hcoord : ∀ i : Fin 3, AnalyticAt ℝ (fun w : Fin 3 → ℝ ↦ w i) Ω := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt Ω
  rw [analyticAt_pi_iff]; intro i; fin_cases i
  · exact ((analyticAt_const (v := (I 1 - I 2) / I 0)).mul ((hcoord 1).mul (hcoord 2))).congr
      (Filter.Eventually.of_forall fun w ↦ by simp)
  · exact ((analyticAt_const (v := (I 2 - I 0) / I 1)).mul ((hcoord 2).mul (hcoord 0))).congr
      (Filter.Eventually.of_forall fun w ↦ by simp)
  · exact ((analyticAt_const (v := (I 0 - I 1) / I 2)).mul ((hcoord 0).mul (hcoord 1))).congr
      (Filter.Eventually.of_forall fun w ↦ by simp)

/-- **Global Cauchy uniqueness for principal-axis Euler solutions**. -/
theorem eq_of_isPrincipalEulerSolution_eq_at {I : Fin 3 → ℝ} {Ω₁ Ω₂ : ℝ → Fin 3 → ℝ}
    (h₁ : IsPrincipalEulerSolution I Ω₁) (h₂ : IsPrincipalEulerSolution I Ω₂) {t₀ : ℝ}
    (heq : Ω₁ t₀ = Ω₂ t₀) (t : ℝ) : Ω₁ t = Ω₂ t :=
  ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
    (a := min t₀ t) (b := max t₀ t) ⟨min_le_left t₀ t, le_max_left t₀ t⟩ heq
    (fun s _ ↦ (h₁ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (h₂ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (h₁ s).hasDerivWithinAt) (fun s _ ↦ (h₂ s).hasDerivWithinAt)
    (fun s _ ↦ analyticAt_eulerField I (Ω₁ s)) ⟨min_le_right t₀ t, le_max_right t₀ t⟩

/-- **Isotropic rigidity**: when $I_0 = I_1 = I_2$, every principal-axis Euler solution is
constant in time. -/
theorem const_of_isPrincipalEulerSolution_isotropic {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h01 : I 0 = I 1) (h12 : I 1 = I 2) (t : ℝ) :
    Ω t = Ω 0 := by
  have hfield0 : ∀ v : Fin 3 → ℝ, eulerField I v = 0 := fun v ↦ by
    ext k; fin_cases k <;> simp [h01, h12]
  ext i
  exact eq_const_of_hasDerivAt_real_zero (fun s ↦ Ω s i)
    (fun s ↦ (hasDerivAt_pi.mp (hfield0 (Ω s) ▸ hsol s)) i) t 0

/-- **Isotropic rigidity for diagonal matrix ODEs**: when $I_0 = I_1 = I_2$ and $I_0 \neq 0$,
every solution of `IsMatrixEulerSolution (Matrix.diagonal I) Ω` is constant in time. -/
theorem const_of_isMatrixEulerSolution_diagonal_isotropic {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsMatrixEulerSolution (Matrix.diagonal I) Ω) (h01 : I 0 = I 1) (h12 : I 1 = I 2)
    (h0 : I 0 ≠ 0) (t : ℝ) : Ω t = Ω 0 :=
  const_of_isPrincipalEulerSolution_isotropic
    ((isMatrixEulerSolution_diagonal_iff h0 (h01 ▸ h0) (h12 ▸ h01 ▸ h0) Ω).mp hsol) h01 h12 t

end FirstIntegralsAndUniqueness

/-! ### 3. Closed-form integration across all Euler regimes -/

section ClosedFormIntegration

/-- **Axisymmetric precession ($I_0 = I_1$)**: along any principal-axis Euler solution with
$I_0 = I_1$, $\Omega_2(t) = \Omega_2(0)$ and $(\Omega_0(t), \Omega_1(t))$ rotates with
frequency $k = \frac{I_2 - I_0}{I_0}\Omega_2(0)$. -/
theorem eq_trig_of_isPrincipalEulerSolution_axisymmetric {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h01 : I 0 = I 1) (t : ℝ) :
    let k : ℝ := ((I 2 - I 0) / I 0) * Ω 0 2
    Ω t = ![Ω 0 0 * Real.cos (k * t) - Ω 0 1 * Real.sin (k * t),
      Ω 0 0 * Real.sin (k * t) + Ω 0 1 * Real.cos (k * t), Ω 0 2] := by
  intro k
  let Ω₀ : ℝ → Fin 3 → ℝ := fun s ↦
    ![Ω 0 0 * Real.cos (k * s) - Ω 0 1 * Real.sin (k * s),
      Ω 0 0 * Real.sin (k * s) + Ω 0 1 * Real.cos (k * s), Ω 0 2]
  have hΩ₀_sol : IsPrincipalEulerSolution I Ω₀ := by
    rw [isPrincipalEulerSolution_iff_coords]; intro s
    have hmul : HasDerivAt (fun u : ℝ ↦ k * u) k s := by simpa using (hasDerivAt_id s).const_mul k
    have hcos := (Real.hasDerivAt_cos (k * s)).comp s hmul
    have hsin := (Real.hasDerivAt_sin (k * s)).comp s hmul
    refine ⟨((hcos.const_mul (Ω 0 0)).fun_sub (hsin.const_mul (Ω 0 1))).congr_deriv ?_,
      ((hsin.const_mul (Ω 0 0)).fun_add (hcos.const_mul (Ω 0 1))).congr_deriv ?_,
      by simpa [Ω₀, h01] using hasDerivAt_const s (Ω 0 2)⟩
    · change _ = ((I 1 - I 2) / I 0) * ((Ω 0 0 * Real.sin (k * s) + Ω 0 1 * Real.cos (k * s)) *
        Ω 0 2); simp only [k, ← h01]; ring
    · change _ = ((I 2 - I 0) / I 1) * (Ω 0 2 * (Ω 0 0 * Real.cos (k * s) -
        Ω 0 1 * Real.sin (k * s))); simp only [k, ← h01]; ring
  exact eq_of_isPrincipalEulerSolution_eq_at hsol hΩ₀_sol (t₀ := 0)
    (by ext i; fin_cases i <;> simp [Ω₀]) t

/-- **Polar-coordinate axisymmetric precession**: under $I_0 = I_1$, there exist amplitude
$a \ge 0$ (vanishing iff $\Omega_0(0) = \Omega_1(0) = 0$) and phase $\theta_0 \in \mathbb{R}$
giving $(a\cos(k t + \theta_0), a\sin(k t + \theta_0), \Omega_2(0))^\top$. -/
theorem exists_polar_of_isPrincipalEulerSolution_axisymmetric {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h01 : I 0 = I 1) :
    let k : ℝ := ((I 2 - I 0) / I 0) * Ω 0 2
    ∃ a θ₀ : ℝ, 0 ≤ a ∧ (a = 0 ↔ Ω 0 0 = 0 ∧ Ω 0 1 = 0) ∧
      ∀ t : ℝ, Ω t = ![a * Real.cos (k * t + θ₀), a * Real.sin (k * t + θ₀), Ω 0 2] := by
  intro k
  by_cases hzero : Ω 0 0 = 0 ∧ Ω 0 1 = 0
  · refine ⟨0, 0, le_rfl, ⟨fun _ ↦ hzero, fun _ ↦ rfl⟩, fun t ↦ ?_⟩
    rw [eq_trig_of_isPrincipalEulerSolution_axisymmetric hsol h01 t]; simp [hzero.1, hzero.2]
  · have hpos_sq : 0 < Ω 0 0 ^ 2 + Ω 0 1 ^ 2 := by
      rcases not_and_or.mp hzero with h | h <;> nlinarith [sq_pos_iff.mpr h]
    let a := Real.sqrt (Ω 0 0 ^ 2 + Ω 0 1 ^ 2)
    have ha_pos := Real.sqrt_pos.mpr hpos_sq
    have hunit : (Ω 0 0 / a) ^ 2 + (Ω 0 1 / a) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos_sq.le, div_self hpos_sq.ne']
    obtain ⟨u, hcos, hsin⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq hunit
    refine ⟨a, 2 * Real.pi * u, ha_pos.le, ⟨fun ha0 ↦ absurd ha0 ha_pos.ne',
        fun h ↦ absurd h hzero⟩, fun t ↦ ?_⟩
    have ha_cos : a * Real.cos (2 * Real.pi * u) = Ω 0 0 := by
      rw [hcos, mul_div_cancel₀ _ ha_pos.ne']
    have ha_sin : a * Real.sin (2 * Real.pi * u) = Ω 0 1 := by
      rw [hsin, mul_div_cancel₀ _ ha_pos.ne']
    rw [eq_trig_of_isPrincipalEulerSolution_axisymmetric hsol h01 t]
    ext i; fin_cases i
    · change Ω 0 0 * Real.cos (k * t) - Ω 0 1 * Real.sin (k * t) =
        a * Real.cos (k * t + 2 * Real.pi * u)
      rw [Real.cos_add, mul_sub, mul_left_comm _ (Real.cos (k * t)),
        mul_left_comm _ (Real.sin (k * t)), ha_cos, ha_sin]; ring
    · change Ω 0 0 * Real.sin (k * t) + Ω 0 1 * Real.cos (k * t) =
        a * Real.sin (k * t + 2 * Real.pi * u)
      rw [Real.sin_add, mul_add, mul_left_comm _ (Real.sin (k * t)),
        mul_left_comm _ (Real.cos (k * t)), ha_cos, ha_sin]; ring
    · simp

private theorem eq_const_of_isPrincipalEulerSolution_eulerField_zero {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hsol : IsPrincipalEulerSolution I Ω) (hf : eulerField I (Ω 0) = 0)
    (t : ℝ) : Ω t = Ω 0 := by
  have hc : IsPrincipalEulerSolution I (fun _ ↦ Ω 0) := fun s ↦ by
    dsimp only; rw [hf]; exact hasDerivAt_const s (Ω 0)
  exact eq_of_isPrincipalEulerSolution_eq_at hsol hc (t₀ := 0) rfl t

/-- **Lower-endpoint stationary equilibrium**: for $0 < I_0 < I_1 < I_2$, if
$|C(\Omega(0))|^2 = I_0 (2K(\Omega(0)))$, then $\Omega(t) = (\Omega_0(0), 0, 0)^\top$. -/
theorem eq_const_zero_of_normSq_eq_mul_zero {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : angularMomentumNormSq I (Ω 0) = I 0 * rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    Ω t = ![Ω 0 0, 0, 0] := by
  obtain ⟨h1, h2⟩ := eq_zero_of_normSq_angularMomentum_eq_mul_zero h0 h01 h12 heq
  rw [eq_const_of_isPrincipalEulerSolution_eulerField_zero hsol
    (by ext i; fin_cases i <;> simp [h1, h2]) t]; ext i; fin_cases i <;> simp [h1, h2]

/-- **Upper-endpoint stationary equilibrium**: for $0 < I_0 < I_1 < I_2$, if
$|C(\Omega(0))|^2 = I_2 (2K(\Omega(0)))$, then $\Omega(t) = (0, 0, \Omega_2(0))^\top$. -/
theorem eq_const_two_of_normSq_eq_mul_two {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heq : angularMomentumNormSq I (Ω 0) = I 2 * rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    Ω t = ![0, 0, Ω 0 2] := by
  obtain ⟨h0', h1'⟩ := eq_zero_of_normSq_angularMomentum_eq_mul_two h0 h01 h12 heq
  rw [eq_const_of_isPrincipalEulerSolution_eulerField_zero hsol
    (by ext i; fin_cases i <;> simp [h0', h1']) t]; ext i; fin_cases i <;> simp [h0', h1']

/-- **Middle-axis stationary equilibrium**: for $0 < I_0 < I_1 < I_2$, if
$2K(\Omega(0)) = I_1 \Omega_1(0)^2$, then $\Omega(t) = (0, \Omega_1(0), 0)^\top$. -/
theorem eq_const_one_of_kineticEnergy_eq_mid {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqK : rotKineticEnergyTwo I (Ω 0) = I 1 * Ω 0 1 ^ 2) (t : ℝ) :
    Ω t = ![0, Ω 0 1, 0] := by
  obtain ⟨h0', h2'⟩ := eq_zero_of_kineticEnergy_eq_mid h0 (h0.trans (h01.trans h12)) heqK
  rw [eq_const_of_isPrincipalEulerSolution_eulerField_zero hsol
    (by ext i; fin_cases i <;> simp [h0', h2']) t]; ext i; fin_cases i <;> simp [h0', h2']

/-- **Non-degeneracy preservation**: for $0 < I_0 < I_1 < I_2$, if
$I_1 \Omega_1(0)^2 \neq 2K(\Omega(0))$, then $I_1 \Omega_1(t)^2 \neq 2K(\Omega(t))$ for all $t$. -/
theorem mid_sq_ne_rotKineticEnergyTwo_of_ne {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    I 1 * Ω t 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω t) := by
  intro heq
  have hshift := eq_const_one_of_kineticEnergy_eq_mid (hsol.comp_add t) h0 h01 h12
    (by simpa using heq.symm) (-t)
  have h0eq : Ω 0 = ![0, Ω t 1, 0] := by simpa [add_neg_cancel] using hshift
  apply hne; rw [h0eq]; simp

/-- If $|C(v)|^2 \neq I_1 (2K(v))$ for positive $I_0 < I_1 < I_2$, then
$I_1 v_1^2 \neq 2K(v)$. -/
theorem mid_sq_ne_rotKineticEnergyTwo_of_normSq_ne_mul_one {I v : Fin 3 → ℝ}
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hneC : angularMomentumNormSq I v ≠ I 1 * rotKineticEnergyTwo I v) :
    I 1 * v 1 ^ 2 ≠ rotKineticEnergyTwo I v := by
  intro heqK
  obtain ⟨hv0, hv2⟩ := eq_zero_of_kineticEnergy_eq_mid h0 (h0.trans (h01.trans h12)) heqK.symm
  apply hneC; simp only [angularMomentumNormSq_apply, rotKineticEnergyTwo_apply, hv0, hv2]; ring

/-- Squared elliptic modulus $k^2 = \frac{(I_1 - I_0)(I_2 \cdot 2K - |C|^2)}
{(I_2 - I_1)(|C|^2 - I_0 \cdot 2K)}$. -/
noncomputable def ellipticModulusSq (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  ((I 1 - I 0) * (I 2 * twoK - normSqC)) / ((I 2 - I 1) * (normSqC - I 0 * twoK))

/-- Definitional expansion of `Dynamics.ellipticModulusSq`. -/
theorem ellipticModulusSq_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ellipticModulusSq I twoK
    normSqC = ((I 1 - I 0) * (I 2 * twoK - normSqC)) / ((I 2 - I 1) * (normSqC - I 0 * twoK)) :=
  rfl

/-- Evaluation of `Dynamics.ellipticModulusSq`. -/
@[simp, grind =] theorem ellipticModulusSq_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) :
    ellipticModulusSq I twoK normSqC =
      ((I 1 - I 0) * (I 2 * twoK - normSqC)) / ((I 2 - I 1) * (normSqC - I 0 * twoK)) := rfl

/-- Elliptic modulus $k = \sqrt{k^2}$. -/
noncomputable def ellipticModulus (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  Real.sqrt (ellipticModulusSq I twoK normSqC)

/-- Definitional expansion of `Dynamics.ellipticModulus`. -/
theorem ellipticModulus_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) :
    ellipticModulus I twoK normSqC = Real.sqrt (ellipticModulusSq I twoK normSqC) := rfl

/-- Evaluation of `Dynamics.ellipticModulus`. -/
@[simp, grind =] theorem ellipticModulus_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) :
    ellipticModulus I twoK normSqC = Real.sqrt (ellipticModulusSq I twoK normSqC) := rfl

/-- Characteristic rate
$\alpha_0 = \sqrt{\frac{(I_2 - I_1)(|C|^2 - I_0 \cdot 2K)}{I_0 I_1 I_2}}$. -/
noncomputable def eulerRate (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  Real.sqrt (((I 2 - I 1) * (normSqC - I 0 * twoK)) / (I 0 * I 1 * I 2))

/-- Definitional expansion of `Dynamics.eulerRate`. -/
theorem eulerRate_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerRate I twoK normSqC =
    Real.sqrt (((I 2 - I 1) * (normSqC - I 0 * twoK)) / (I 0 * I 1 * I 2)) := rfl

/-- Evaluation of `Dynamics.eulerRate`. -/
@[simp, grind =] theorem eulerRate_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerRate I twoK
    normSqC = Real.sqrt (((I 2 - I 1) * (normSqC - I 0 * twoK)) / (I 0 * I 1 * I 2)) := rfl

/-- Principal `0`-axis amplitude $A_0 = \sqrt{\frac{I_2 \cdot 2K - |C|^2}{I_0(I_2 - I_0)}}$. -/
noncomputable def eulerAmp₀ (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  Real.sqrt ((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0)))

/-- Definitional expansion of `Dynamics.eulerAmp₀`. -/
theorem eulerAmp₀_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₀ I twoK normSqC =
    Real.sqrt ((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) := rfl

/-- Evaluation of `Dynamics.eulerAmp₀`. -/
@[simp, grind =] theorem eulerAmp₀_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₀ I twoK
    normSqC = Real.sqrt ((I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0))) := rfl

/-- Principal `1`-axis amplitude $A_1 = \sqrt{\frac{I_2 \cdot 2K - |C|^2}{I_1(I_2 - I_1)}}$. -/
noncomputable def eulerAmp₁ (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  Real.sqrt ((I 2 * twoK - normSqC) / (I 1 * (I 2 - I 1)))

/-- Definitional expansion of `Dynamics.eulerAmp₁`. -/
theorem eulerAmp₁_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₁ I twoK normSqC =
    Real.sqrt ((I 2 * twoK - normSqC) / (I 1 * (I 2 - I 1))) := rfl

/-- Evaluation of `Dynamics.eulerAmp₁`. -/
@[simp, grind =] theorem eulerAmp₁_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₁ I twoK
    normSqC = Real.sqrt ((I 2 * twoK - normSqC) / (I 1 * (I 2 - I 1))) := rfl

/-- Principal `2`-axis amplitude $A_2 = \sqrt{\frac{|C|^2 - I_0 \cdot 2K}{I_2(I_2 - I_0)}}$. -/
noncomputable def eulerAmp₂ (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : ℝ :=
  Real.sqrt ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)))

/-- Definitional expansion of `Dynamics.eulerAmp₂`. -/
theorem eulerAmp₂_def (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₂ I twoK normSqC =
    Real.sqrt ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0))) := rfl

/-- Evaluation of `Dynamics.eulerAmp₂`. -/
@[simp, grind =] theorem eulerAmp₂_apply (I : Fin 3 → ℝ) (twoK normSqC : ℝ) : eulerAmp₂ I twoK
    normSqC = Real.sqrt ((normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0))) := rfl

/-- Unified extended Jacobi elliptic Euler solution curve
$\Omega_{\mathrm{ext}}(t) = (s_x A_0\mathrm{cn}(u, k), A_1\mathrm{sn}(u, k),
s_z A_2\mathrm{dn}(u, k))^\top$ with $u = s_x s_z \alpha_0 t + u_0$. -/
noncomputable def eulerJacobiCurve (I : Fin 3 → ℝ) (twoK normSqC sx sz u₀ t : ℝ) : Fin 3 → ℝ :=
  ![sx * eulerAmp₀ I twoK normSqC * TauCeti.Real.jacobiCnExt (ellipticModulus I twoK normSqC)
      (sx * sz * eulerRate I twoK normSqC * t + u₀),
    eulerAmp₁ I twoK normSqC * TauCeti.Real.jacobiSnExt (ellipticModulus I twoK normSqC)
      (sx * sz * eulerRate I twoK normSqC * t + u₀),
    sz * eulerAmp₂ I twoK normSqC * TauCeti.Real.jacobiDnExt (ellipticModulus I twoK normSqC)
      (sx * sz * eulerRate I twoK normSqC * t + u₀)]

/-- Definitional expansion of `Dynamics.eulerJacobiCurve`. -/
theorem eulerJacobiCurve_def (I : Fin 3 → ℝ) (twoK normSqC sx sz u₀ t : ℝ) :
    eulerJacobiCurve I twoK normSqC sx sz u₀ t = ![sx * eulerAmp₀ I twoK normSqC *
        TauCeti.Real.jacobiCnExt (ellipticModulus I twoK normSqC)
          (sx * sz * eulerRate I twoK normSqC * t + u₀),
      eulerAmp₁ I twoK normSqC * TauCeti.Real.jacobiSnExt (ellipticModulus I twoK normSqC)
        (sx * sz * eulerRate I twoK normSqC * t + u₀),
      sz * eulerAmp₂ I twoK normSqC * TauCeti.Real.jacobiDnExt (ellipticModulus I twoK normSqC)
        (sx * sz * eulerRate I twoK normSqC * t + u₀)] := rfl

/-- `0`-th coordinate of `Dynamics.eulerJacobiCurve`. -/
@[simp, grind =] theorem eulerJacobiCurve_apply_zero (I : Fin 3 → ℝ) (twoK normSqC sx sz u₀ t : ℝ) :
    eulerJacobiCurve I twoK normSqC sx sz u₀ t 0 = sx * eulerAmp₀ I twoK normSqC *
      TauCeti.Real.jacobiCnExt (ellipticModulus I twoK normSqC)
        (sx * sz * eulerRate I twoK normSqC * t + u₀) := rfl

/-- `1`-st coordinate of `Dynamics.eulerJacobiCurve`. -/
@[simp, grind =] theorem eulerJacobiCurve_apply_one (I : Fin 3 → ℝ) (twoK normSqC sx sz u₀ t : ℝ) :
    eulerJacobiCurve I twoK normSqC sx sz u₀ t 1 = eulerAmp₁ I twoK normSqC *
      TauCeti.Real.jacobiSnExt (ellipticModulus I twoK normSqC)
        (sx * sz * eulerRate I twoK normSqC * t + u₀) := rfl

/-- `2`-nd coordinate of `Dynamics.eulerJacobiCurve`. -/
@[simp, grind =] theorem eulerJacobiCurve_apply_two (I : Fin 3 → ℝ) (twoK normSqC sx sz u₀ t : ℝ) :
    eulerJacobiCurve I twoK normSqC sx sz u₀ t 2 = sz * eulerAmp₂ I twoK normSqC *
      TauCeti.Real.jacobiDnExt (ellipticModulus I twoK normSqC)
        (sx * sz * eulerRate I twoK normSqC * t + u₀) := rfl

section AsymmetricInterior

variable {I : Fin 3 → ℝ} {twoK normSqC : ℝ}

/-- Strict positivity of `Dynamics.ellipticModulusSq` in the interior asymmetric regime. -/
theorem ellipticModulusSq_pos (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK) :
    0 < ellipticModulusSq I twoK normSqC :=
  div_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr hhigh))
    (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow))

/-- Squared value of `Dynamics.ellipticModulus` in the interior asymmetric regime. -/
theorem ellipticModulus_sq (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK) :
    ellipticModulus I twoK normSqC ^ 2 = ellipticModulusSq I twoK normSqC :=
  Real.sq_sqrt (ellipticModulusSq_pos h01 h12 hlow hhigh).le

/-- Strict positivity of `Dynamics.ellipticModulus` in the interior asymmetric regime. -/
theorem ellipticModulus_pos (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK) :
    0 < ellipticModulus I twoK normSqC :=
  Real.sqrt_pos.mpr (ellipticModulusSq_pos h01 h12 hlow hhigh)

/-- Exact identity for `1 - ellipticModulusSq I twoK normSqC`. -/
theorem one_sub_ellipticModulusSq (h12 : I 1 < I 2) (hlow : I 0 * twoK < normSqC) :
    1 - ellipticModulusSq I twoK normSqC =
      ((I 2 - I 0) * (normSqC - I 1 * twoK)) / ((I 2 - I 1) * (normSqC - I 0 * twoK)) := by
  have hden := (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow)).ne'
  rw [ellipticModulusSq_def]; field_simp [hden]; ring

/-- Characterization of `k^2 < 1` via `I 1 * twoK < normSqC`. -/
theorem ellipticModulusSq_lt_one_iff (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) :
    ellipticModulusSq I twoK normSqC < 1 ↔ I 1 * twoK < normSqC := by
  have hden := mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow)
  rw [← sub_pos, one_sub_ellipticModulusSq h12 hlow, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left (sub_pos.mpr (h01.trans h12)), sub_pos]

/-- Characterization of `k^2 = 1` via `normSqC = I 1 * twoK`. -/
theorem ellipticModulusSq_eq_one_iff (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) :
    ellipticModulusSq I twoK normSqC = 1 ↔ normSqC = I 1 * twoK := by
  have hden := (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow)).ne'
  have h02 := (sub_pos.mpr (h01.trans h12)).ne'
  rw [eq_comm, ← sub_eq_zero, one_sub_ellipticModulusSq h12 hlow, div_eq_zero_iff,
    or_iff_left hden, mul_eq_zero, or_iff_right h02, sub_eq_zero]

/-- Characterization of `1 < k^2` via `normSqC < I 1 * twoK`. -/
theorem one_lt_ellipticModulusSq_iff (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) :
    1 < ellipticModulusSq I twoK normSqC ↔ normSqC < I 1 * twoK := by
  have hden := mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow)
  have hsub : ellipticModulusSq I twoK normSqC - 1 =
      ((I 2 - I 0) * (I 1 * twoK - normSqC)) / ((I 2 - I 1) * (normSqC - I 0 * twoK)) := by
    rw [show ellipticModulusSq I twoK normSqC - 1 = -(1 - ellipticModulusSq I twoK normSqC) by
        ring, one_sub_ellipticModulusSq h12 hlow]; ring
  rw [← sub_pos, hsub, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left (sub_pos.mpr (h01.trans h12)), sub_pos]

/-- Strict positivity of `Dynamics.eulerRate` in the interior asymmetric regime. -/
theorem eulerRate_pos (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) : 0 < eulerRate I twoK normSqC :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hlow))
    (mul_pos (mul_pos h0 (h0.trans h01)) (h0.trans (h01.trans h12))))

/-- Strict positivity of `Dynamics.eulerAmp₀` in the interior asymmetric regime. -/
theorem eulerAmp₀_pos (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hhigh : normSqC < I 2 * twoK) : 0 < eulerAmp₀ I twoK normSqC :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hhigh) (mul_pos h0 (sub_pos.mpr (h01.trans h12))))

/-- Strict positivity of `Dynamics.eulerAmp₁` in the interior asymmetric regime. -/
theorem eulerAmp₁_pos (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hhigh : normSqC < I 2 * twoK) : 0 < eulerAmp₁ I twoK normSqC :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hhigh) (mul_pos (h0.trans h01) (sub_pos.mpr h12)))

/-- Strict positivity of `Dynamics.eulerAmp₂` in the interior asymmetric regime. -/
theorem eulerAmp₂_pos (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) : 0 < eulerAmp₂ I twoK normSqC :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hlow)
    (mul_pos (h0.trans (h01.trans h12)) (sub_pos.mpr (h01.trans h12))))

private lemma eulerRate_sq_eq (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) : eulerRate I twoK normSqC ^ 2 =
      ((I 2 - I 1) * (normSqC - I 0 * twoK)) / (I 0 * I 1 * I 2) := by
  have := sub_pos.mpr h12; have := sub_pos.mpr hlow; have := h0.trans h01; have := this.trans h12
  rw [eulerRate_apply, Real.sq_sqrt]; positivity

private lemma eulerAmp₀_sq_eq (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hhigh : normSqC < I 2 * twoK) : eulerAmp₀ I twoK normSqC ^ 2 =
      (I 2 * twoK - normSqC) / (I 0 * (I 2 - I 0)) := by
  have := sub_pos.mpr hhigh; have := sub_pos.mpr (h01.trans h12)
  rw [eulerAmp₀_apply, Real.sq_sqrt]; positivity

private lemma eulerAmp₁_sq_eq (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hhigh : normSqC < I 2 * twoK) : eulerAmp₁ I twoK normSqC ^ 2 =
      (I 2 * twoK - normSqC) / (I 1 * (I 2 - I 1)) := by
  have := sub_pos.mpr hhigh; have := h0.trans h01; have := sub_pos.mpr h12
  rw [eulerAmp₁_apply, Real.sq_sqrt]; positivity

private lemma eulerAmp₂_sq_eq (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) : eulerAmp₂ I twoK normSqC ^ 2 =
      (normSqC - I 0 * twoK) / (I 2 * (I 2 - I 0)) := by
  have := sub_pos.mpr hlow; have := h0.trans (h01.trans h12); have := sub_pos.mpr (h01.trans h12)
  rw [eulerAmp₂_apply, Real.sq_sqrt]; positivity

private lemma euler_amp_rate_products (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK) :
    eulerAmp₀ I twoK normSqC * eulerRate I twoK normSqC =
        ((I 2 - I 1) / I 0) * (eulerAmp₁ I twoK normSqC * eulerAmp₂ I twoK normSqC) ∧
      eulerAmp₁ I twoK normSqC * eulerRate I twoK normSqC =
        ((I 2 - I 0) / I 1) * (eulerAmp₀ I twoK normSqC * eulerAmp₂ I twoK normSqC) ∧
      eulerAmp₂ I twoK normSqC * eulerRate I twoK normSqC * ellipticModulus I twoK normSqC ^ 2 =
        ((I 1 - I 0) / I 2) * (eulerAmp₀ I twoK normSqC * eulerAmp₁ I twoK normSqC) := by
  have h1 := h0.trans h01; have h2 := h1.trans h12
  have hA0 := eulerAmp₀_pos h0 h01 h12 hhigh; have hA1 := eulerAmp₁_pos h0 h01 h12 hhigh
  have hA2 := eulerAmp₂_pos h0 h01 h12 hlow; have hα := eulerRate_pos h0 h01 h12 hlow
  have hne12 := (sub_pos.mpr h12).ne'; have hne02 := (sub_pos.mpr (h01.trans h12)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (mul_pos hA0 hα).le (mul_nonneg (div_pos (sub_pos.mpr h12) h0).le
        (mul_pos hA1 hA2).le), mul_pow, mul_pow, div_pow, mul_pow,
      eulerAmp₀_sq_eq h0 h01 h12 hhigh, eulerRate_sq_eq h0 h01 h12 hlow,
      eulerAmp₁_sq_eq h0 h01 h12 hhigh, eulerAmp₂_sq_eq h0 h01 h12 hlow]
    field_simp [h0.ne', h1.ne', h2.ne', hne12, hne02]
  · rw [← sq_eq_sq₀ (mul_pos hA1 hα).le (mul_nonneg (div_pos (sub_pos.mpr (h01.trans h12)) h1).le
        (mul_pos hA0 hA2).le), mul_pow, mul_pow, div_pow, mul_pow,
      eulerAmp₁_sq_eq h0 h01 h12 hhigh, eulerRate_sq_eq h0 h01 h12 hlow,
      eulerAmp₀_sq_eq h0 h01 h12 hhigh, eulerAmp₂_sq_eq h0 h01 h12 hlow]
    field_simp [h0.ne', h1.ne', h2.ne', hne12, hne02]
  · rw [← sq_eq_sq₀ (mul_nonneg (mul_pos hA2 hα).le (sq_nonneg _))
        (mul_nonneg (div_pos (sub_pos.mpr h01) h2).le (mul_pos hA0 hA1).le),
      mul_pow, mul_pow, mul_pow, div_pow, mul_pow, eulerAmp₂_sq_eq h0 h01 h12 hlow,
      eulerRate_sq_eq h0 h01 h12 hlow, ellipticModulus_sq h01 h12 hlow hhigh, ellipticModulusSq_def,
      eulerAmp₀_sq_eq h0 h01 h12 hhigh, eulerAmp₁_sq_eq h0 h01 h12 hhigh]
    field_simp [h0.ne', h1.ne', h2.ne', hne12, hne02, (sub_pos.mpr hlow).ne']

/-- **Universal Jacobi solution verification**: `Dynamics.eulerJacobiCurve` solves
`IsPrincipalEulerSolution I` for all $0 < I_0 < I_1 < I_2$, $I_0 \cdot 2K < |C|^2 < I_2 \cdot 2K$,
$s_x^2 = s_z^2 = 1$, and $u_0 \in \mathbb{R}$. -/
theorem isPrincipalEulerSolution_eulerJacobiCurve (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK)
    {sx sz : ℝ} (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) (u₀ : ℝ) :
    IsPrincipalEulerSolution I (eulerJacobiCurve I twoK normSqC sx sz u₀) := by
  rw [isPrincipalEulerSolution_iff_coords]; intro t
  let k := ellipticModulus I twoK normSqC; let α₀ := eulerRate I twoK normSqC
  let A₀ := eulerAmp₀ I twoK normSqC; let A₁ := eulerAmp₁ I twoK normSqC
  let A₂ := eulerAmp₂ I twoK normSqC
  let u : ℝ → ℝ := fun s ↦ sx * sz * α₀ * s + u₀
  have hu : HasDerivAt u (sx * sz * α₀) t := by
    simpa [u] using ((hasDerivAt_id t).const_mul (sx * sz * α₀)).add_const u₀
  have hsn := (TauCeti.Real.hasDerivAt_jacobiSnExt k (u t)).comp t hu
  have hcn := (TauCeti.Real.hasDerivAt_jacobiCnExt k (u t)).comp t hu
  have hdn := (TauCeti.Real.hasDerivAt_jacobiDnExt k (u t)).comp t hu
  obtain ⟨hp0, hp1, hp2⟩ := euler_amp_rate_products h0 h01 h12 hlow hhigh
  refine ⟨(hcn.const_mul (sx * A₀)).congr_deriv ?_, (hsn.const_mul A₁).congr_deriv ?_,
    (hdn.const_mul (sz * A₂)).congr_deriv ?_⟩
  · simp only [eulerJacobiCurve_apply_one, eulerJacobiCurve_apply_two]
    calc _ = -sz * sx ^ 2 * (A₀ * α₀) *
          (TauCeti.Real.jacobiSnExt k (u t) * TauCeti.Real.jacobiDnExt k (u t)) := by ring
      _ = _ := by rw [hsx, hp0]; ring
  · simp only [eulerJacobiCurve_apply_two, eulerJacobiCurve_apply_zero]
    calc _ = sx * sz * (A₁ * α₀) *
          (TauCeti.Real.jacobiDnExt k (u t) * TauCeti.Real.jacobiCnExt k (u t)) := by ring
      _ = _ := by rw [hp1]; ring
  · simp only [eulerJacobiCurve_apply_zero, eulerJacobiCurve_apply_one]
    calc _ = -sx * sz ^ 2 * (A₂ * α₀ * k ^ 2) *
          (TauCeti.Real.jacobiCnExt k (u t) * TauCeti.Real.jacobiSnExt k (u t)) := by ring
      _ = _ := by rw [hsz, hp2]; ring

private lemma eulerJacobiCurve_invariants (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK)
    {sx sz : ℝ} (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) (u₀ t : ℝ) :
    rotKineticEnergyTwo I (eulerJacobiCurve I twoK normSqC sx sz u₀ t) = twoK ∧
      angularMomentumNormSq I (eulerJacobiCurve I twoK normSqC sx sz u₀ t) = normSqC := by
  let k := ellipticModulus I twoK normSqC; let u := sx * sz * eulerRate I twoK normSqC * t + u₀
  have hcn : TauCeti.Real.jacobiCnExt k u ^ 2 = 1 - TauCeti.Real.jacobiSnExt k u ^ 2 := by
    linarith [TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k u]
  have hdn : TauCeti.Real.jacobiDnExt k u ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSnExt k u ^ 2 := by
    linarith [TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u]
  have h1 := h0.trans h01; have h2 := h1.trans h12
  let A₀ := eulerAmp₀ I twoK normSqC; let A₁ := eulerAmp₁ I twoK normSqC
  let A₂ := eulerAmp₂ I twoK normSqC
  let c := TauCeti.Real.jacobiCnExt k u; let s := TauCeti.Real.jacobiSnExt k u
  let d := TauCeti.Real.jacobiDnExt k u
  have hA₀ := eulerAmp₀_sq_eq h0 h01 h12 hhigh; have hA₁ := eulerAmp₁_sq_eq h0 h01 h12 hhigh
  have hA₂ := eulerAmp₂_sq_eq h0 h01 h12 hlow
  have hk2 := (ellipticModulus_sq h01 h12 hlow hhigh).trans (ellipticModulusSq_def _ _ _)
  have h12ne := (sub_pos.mpr h12).ne'; have h02ne := (sub_pos.mpr (h01.trans h12)).ne'
  have hlowne := (sub_pos.mpr hlow).ne'
  constructor
  · rw [rotKineticEnergyTwo_apply, eulerJacobiCurve_apply_zero, eulerJacobiCurve_apply_one,
      eulerJacobiCurve_apply_two, show I 0 * (sx * A₀ * c) ^ 2 + I 1 * (A₁ * s) ^ 2 +
        I 2 * (sz * A₂ * d) ^ 2 = I 0 * sx ^ 2 * A₀ ^ 2 * c ^ 2 + I 1 * A₁ ^ 2 * s ^ 2 +
        I 2 * sz ^ 2 * A₂ ^ 2 * d ^ 2 by ring, hsx, hsz, hcn, hdn, hA₀, hA₁, hA₂, hk2]
    field_simp [h0.ne', h1.ne', h2.ne', h12ne, h02ne, hlowne]; ring
  · rw [angularMomentumNormSq_apply, eulerJacobiCurve_apply_zero, eulerJacobiCurve_apply_one,
      eulerJacobiCurve_apply_two, show I 0 ^ 2 * (sx * A₀ * c) ^ 2 + I 1 ^ 2 * (A₁ * s) ^ 2 +
        I 2 ^ 2 * (sz * A₂ * d) ^ 2 = I 0 ^ 2 * sx ^ 2 * A₀ ^ 2 * c ^ 2 +
        I 1 ^ 2 * A₁ ^ 2 * s ^ 2 + I 2 ^ 2 * sz ^ 2 * A₂ ^ 2 * d ^ 2 by ring,
      hsx, hsz, hcn, hdn, hA₀, hA₁, hA₂, hk2]
    field_simp [h0.ne', h1.ne', h2.ne', h12ne, h02ne, hlowne]; ring

/-- Value of $2K$ along `Dynamics.eulerJacobiCurve`. -/
theorem rotKineticEnergyTwo_eulerJacobiCurve (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK)
    {sx sz : ℝ} (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) (u₀ t : ℝ) :
    rotKineticEnergyTwo I (eulerJacobiCurve I twoK normSqC sx sz u₀ t) = twoK :=
  (eulerJacobiCurve_invariants h0 h01 h12 hlow hhigh hsx hsz u₀ t).1

/-- Value of $|C|^2$ along `Dynamics.eulerJacobiCurve`. -/
theorem angularMomentumNormSq_eulerJacobiCurve (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK)
    {sx sz : ℝ} (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) (u₀ t : ℝ) :
    angularMomentumNormSq I (eulerJacobiCurve I twoK normSqC sx sz u₀ t) = normSqC :=
  (eulerJacobiCurve_invariants h0 h01 h12 hlow hhigh hsx hsz u₀ t).2

private lemma sign_sq_eq_one (x : ℝ) : (if 0 ≤ x then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

private lemma sign_mul_eq_of_pos_sq {p x : ℝ} (hp : 0 < p) (hsq : p ^ 2 = x ^ 2) :
    (if 0 ≤ x then (1 : ℝ) else -1) * p = x := by
  rw [← Real.sqrt_sq hp.le, hsq, Real.sqrt_sq_eq_abs]
  split_ifs with hx
  · rw [abs_of_nonneg hx, one_mul]
  · rw [abs_of_neg (not_le.mp hx)]; ring

private lemma sign_mul_sign_eq_mul (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (if 0 ≤ x then (1 : ℝ) else -1) * (if 0 ≤ y then (1 : ℝ) else -1) =
      if 0 ≤ x * y then 1 else -1 := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [not_le.mpr hx', not_le.mpr hy', (mul_pos_of_neg_of_neg hx' hy').le]
  · simp [not_le.mpr hx', hy'.le, not_le.mpr (mul_neg_of_neg_of_pos hx' hy')]
  · simp [hx'.le, not_le.mpr hy', not_le.mpr (mul_neg_of_pos_of_neg hx' hy')]
  · simp [hx'.le, hy'.le, (mul_pos hx' hy').le]

private lemma mul_eq_of_sq_add_sign {A f g x : ℝ} (hA : A ≠ 0) (hf : 0 < A * f)
    (h1 : f ^ 2 + g ^ 2 = 1) (h2 : g ^ 2 + (x / A) ^ 2 = 1) :
    (if 0 ≤ x then (1 : ℝ) else -1) * A * f = x := by
  rw [mul_assoc]; exact sign_mul_eq_of_pos_sq hf (by
    rw [mul_pow, show f ^ 2 = (x / A) ^ 2 by linarith, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hA)])

/-- **Separatrix specialization**: when $|C|^2 = I_1 \cdot 2K$ and $0 < 2K$ for
$I_0 < I_1 < I_2$, `Dynamics.eulerJacobiCurve` reduces to the $\mathrm{sech}$/$\tanh$
hyperbolic separatrix. -/
theorem eulerJacobiCurve_separatrix (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hK : 0 < twoK) (sx sz u₀ t : ℝ) :
    eulerJacobiCurve I twoK (I 1 * twoK) sx sz u₀ t =
      ![sx * eulerAmp₀ I twoK (I 1 * twoK) *
          (Real.cosh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀))⁻¹,
        eulerAmp₁ I twoK (I 1 * twoK) *
          Real.tanh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀),
        sz * eulerAmp₂ I twoK (I 1 * twoK) *
          (Real.cosh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀))⁻¹] := by
  have hlow := mul_lt_mul_of_pos_right h01 hK
  have hksq : ellipticModulus I twoK (I 1 * twoK) ^ 2 = 1 := by
    rw [ellipticModulus_sq h01 h12 hlow (mul_lt_mul_of_pos_right h12 hK),
      ellipticModulusSq_eq_one_iff h01 h12 hlow]
  rw [eulerJacobiCurve_def, TauCeti.Real.jacobiCnExt_of_sq_eq_one hksq,
    TauCeti.Real.jacobiSnExt_of_sq_eq_one hksq, TauCeti.Real.jacobiDnExt_of_sq_eq_one hksq]

private lemma init_level_relations {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ} {twoK normSqC : ℝ}
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hK : rotKineticEnergyTwo I (Ω 0) = twoK) (hC : angularMomentumNormSq I (Ω 0) = normSqC)
    (hlow : I 0 * twoK < normSqC) (hhigh : normSqC < I 2 * twoK) :
    (Ω 0 1 / eulerAmp₁ I twoK normSqC) ^ 2 + (Ω 0 0 / eulerAmp₀ I twoK normSqC) ^ 2 = 1 ∧
      (Ω 0 2 / eulerAmp₂ I twoK normSqC) ^ 2 +
        ellipticModulus I twoK normSqC ^ 2 * (Ω 0 1 / eulerAmp₁ I twoK normSqC) ^ 2 = 1 := by
  have h1 := h0.trans h01; have h2 := h1.trans h12
  have hsq0 := sq_zero_eq_of_energy_angularMomentum I (Ω 0)
  have hsq2 := sq_two_eq_of_energy_angularMomentum I (Ω 0)
  change _ at hsq0 hsq2
  rw [← rotKineticEnergyTwo_apply, ← angularMomentumNormSq_apply, hK, hC] at hsq0 hsq2
  rw [div_pow, div_pow, div_pow, eulerAmp₀_sq_eq h0 h01 h12 hhigh,
    eulerAmp₁_sq_eq h0 h01 h12 hhigh, eulerAmp₂_sq_eq h0 h01 h12 hlow,
    ellipticModulus_sq h01 h12 hlow hhigh, ellipticModulusSq_def]
  have hne12 := (sub_pos.mpr h12).ne'; have hne02 := (sub_pos.mpr (h01.trans h12)).ne'
  have hne_high : twoK * I 2 - normSqC ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [h0.ne', h1.ne', hne12, hne02, (sub_pos.mpr hhigh).ne']; linarith
  · field_simp [h1.ne', h2.ne', hne12, hne02, (sub_pos.mpr hlow).ne', hne_high]; linarith

private lemma fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := funext fun i ↦ by fin_cases i <;> assumption

private lemma rotKineticEnergyTwo_pos_of_ne_mid {I v : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) (hne : I 1 * v 1 ^ 2 ≠ rotKineticEnergyTwo I v) :
    0 < rotKineticEnergyTwo I v := by
  have h1 := h0.trans h01; have h2 := h1.trans h12
  have hnn : 0 ≤ rotKineticEnergyTwo I v := by
    rw [rotKineticEnergyTwo_apply]; positivity
  refine lt_of_le_of_ne hnn fun hK0 ↦ hne ?_
  linarith [hK0, mul_nonneg h0.le (sq_nonneg (v 0)), mul_nonneg h1.le (sq_nonneg (v 1)),
    mul_nonneg h2.le (sq_nonneg (v 2)), show rotKineticEnergyTwo I v =
      I 0 * v 0 ^ 2 + I 1 * v 1 ^ 2 + I 2 * v 2 ^ 2 by rfl]

/-- **Explicit separatrix representation**: on $|C(\Omega(0))|^2 = I_1 (2K(\Omega(0)))$ with
$I_1 \Omega_1(0)^2 \neq 2K(\Omega(0))$, $\Omega$ coincides everywhere with the hyperbolic
separatrix with $s_x = \mathrm{sgn}(\Omega_0(0))$ and $s_z = \mathrm{sgn}(\Omega_2(0))$. -/
theorem exists_separatrix_of_isPrincipalEulerSolution {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) :
    let twoK := rotKineticEnergyTwo I (Ω 0)
    let sx : ℝ := if 0 ≤ Ω 0 0 then 1 else -1; let sz : ℝ := if 0 ≤ Ω 0 2 then 1 else -1
    0 < twoK ∧ Ω 0 0 ≠ 0 ∧ Ω 0 2 ≠ 0 ∧ sx ^ 2 = 1 ∧ sz ^ 2 = 1 ∧ ∃ u₀ : ℝ, ∀ t : ℝ, Ω t =
      ![sx * eulerAmp₀ I twoK (I 1 * twoK) *
          (Real.cosh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀))⁻¹,
        eulerAmp₁ I twoK (I 1 * twoK) *
          Real.tanh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀),
        sz * eulerAmp₂ I twoK (I 1 * twoK) *
          (Real.cosh (sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀))⁻¹] := by
  intro twoK sx sz
  have hK_pos := rotKineticEnergyTwo_pos_of_ne_mid h0 h01 h12 hne
  have hlow := mul_lt_mul_of_pos_right h01 hK_pos; have hhigh := mul_lt_mul_of_pos_right h12 hK_pos
  have h1 := h0.trans h01; have h2 := h1.trans h12
  have hsq0 := sq_zero_eq_of_energy_angularMomentum I (Ω 0)
  have hsq2 := sq_two_eq_of_energy_angularMomentum I (Ω 0); change _ at hsq0 hsq2
  rw [← rotKineticEnergyTwo_apply, ← angularMomentumNormSq_apply, heqC] at hsq0 hsq2
  have hltK : I 1 * Ω 0 1 ^ 2 < twoK := lt_of_le_of_ne (by
    change I 1 * Ω 0 1 ^ 2 ≤ I 0 * Ω 0 0 ^ 2 + I 1 * Ω 0 1 ^ 2 + I 2 * Ω 0 2 ^ 2
    linarith [mul_nonneg h0.le (sq_nonneg (Ω 0 0)), mul_nonneg h2.le (sq_nonneg (Ω 0 2))]) hne
  have hΩ00_ne : Ω 0 0 ≠ 0 := fun hz ↦ by
    have : I 0 * (I 2 - I 0) * Ω 0 0 ^ 2 = 0 := by rw [hz]; ring
    rcases mul_eq_zero.mp (show (I 2 - I 1) * (twoK - I 1 * Ω 0 1 ^ 2) = 0 by linarith) with
      h | h <;> linarith
  have hΩ02_ne : Ω 0 2 ≠ 0 := fun hz ↦ by
    have : I 2 * (I 2 - I 0) * Ω 0 2 ^ 2 = 0 := by rw [hz]; ring
    rcases mul_eq_zero.mp (show (I 1 - I 0) * (twoK - I 1 * Ω 0 1 ^ 2) = 0 by linarith) with
      h | h <;> linarith
  let A₀ := eulerAmp₀ I twoK (I 1 * twoK); let A₁ := eulerAmp₁ I twoK (I 1 * twoK)
  let A₂ := eulerAmp₂ I twoK (I 1 * twoK)
  have hA₀ := eulerAmp₀_pos h0 h01 h12 hhigh; have hA₁ := eulerAmp₁_pos h0 h01 h12 hhigh
  have hA₂ := eulerAmp₂_pos h0 h01 h12 hlow
  have hA₁_sq : A₁ ^ 2 = twoK / I 1 := by
    rw [eulerAmp₁_sq_eq h0 h01 h12 hhigh]; field_simp [h1.ne', (sub_pos.mpr h12).ne']; ring
  have hs_sq : (Ω 0 1 / A₁) ^ 2 < 1 := by
    rw [div_pow, hA₁_sq, div_lt_one (div_pos hK_pos h1), lt_div_iff₀' h1]; exact hltK
  let u₀ := Real.artanh (Ω 0 1 / A₁)
  have htanh := Real.tanh_artanh (⟨by nlinarith, by nlinarith⟩ : Ω 0 1 / A₁ ∈ Set.Ioo (-1 : ℝ) 1)
  have hsech_id : (Real.cosh u₀)⁻¹ ^ 2 + (Ω 0 1 / A₁) ^ 2 = 1 := by
    have h := Real.one_sub_tanh_sq u₀; rw [htanh, one_div, ← inv_pow] at h; linarith
  obtain ⟨hlv1, hlv2⟩ := init_level_relations h0 h01 h12 rfl heqC hlow hhigh
  have hksq : ellipticModulus I twoK (I 1 * twoK) ^ 2 = 1 := by
    rw [ellipticModulus_sq h01 h12 hlow hhigh, ellipticModulusSq_eq_one_iff h01 h12 hlow]
  rw [hksq, one_mul] at hlv2
  change (Ω 0 1 / A₁) ^ 2 + (Ω 0 0 / A₀) ^ 2 = 1 at hlv1
  change (Ω 0 2 / A₂) ^ 2 + (Ω 0 1 / A₁) ^ 2 = 1 at hlv2
  have hcn_pos := mul_pos hA₀ (inv_pos.mpr (Real.cosh_pos u₀))
  have hdn_pos := mul_pos hA₂ (inv_pos.mpr (Real.cosh_pos u₀))
  have hcurve_sol := isPrincipalEulerSolution_eulerJacobiCurve h0 h01 h12 hlow hhigh
    (sx := sx) (sz := sz) (sign_sq_eq_one _) (sign_sq_eq_one _) u₀
  refine ⟨hK_pos, hΩ00_ne, hΩ02_ne, sign_sq_eq_one _, sign_sq_eq_one _, u₀, fun t ↦ ?_⟩
  rw [← eulerJacobiCurve_separatrix h01 h12 hK_pos sx sz u₀ t]
  refine eq_of_isPrincipalEulerSolution_eq_at hsol hcurve_sol (t₀ := 0) ?_ t
  rw [eulerJacobiCurve_separatrix h01 h12 hK_pos sx sz u₀ 0]; simp only [mul_zero, zero_add]
  refine fin3_ext ?_ ?_ ?_
  · exact (mul_eq_of_sq_add_sign hA₀.ne' hcn_pos hsech_id hlv1).symm
  · change Ω 0 1 = A₁ * Real.tanh u₀; rw [htanh, mul_div_cancel₀ _ hA₁.ne']
  · exact (mul_eq_of_sq_add_sign hA₂.ne' hdn_pos hsech_id (by rw [add_comm]; exact hlv2)).symm

/-- **Global classification of interior asymmetric solutions**: for $0 < I_0 < I_1 < I_2$,
if $I_0 \cdot 2K < |C|^2 < I_2 \cdot 2K$ and $I_1 \Omega_1(0)^2 \neq 2K$, then $\Omega$ coincides
everywhere with `Dynamics.eulerJacobiCurve` for suitable $s_x, s_z \in \{-1, 1\}$ and $u_0$. -/
theorem exists_eulerJacobiCurve_eq_of_isPrincipalEulerSolution {I : Fin 3 → ℝ}
    {Ω : ℝ → Fin 3 → ℝ} (hsol : IsPrincipalEulerSolution I Ω)
    (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * rotKineticEnergyTwo I (Ω 0) < angularMomentumNormSq I (Ω 0))
    (hhigh : angularMomentumNormSq I (Ω 0) < I 2 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) :
    ∃ sx sz u₀ : ℝ, sx ^ 2 = 1 ∧ sz ^ 2 = 1 ∧
      ∀ t : ℝ, Ω t =
        eulerJacobiCurve I (rotKineticEnergyTwo I (Ω 0)) (angularMomentumNormSq I (Ω 0))
          sx sz u₀ t := by
  let twoK := rotKineticEnergyTwo I (Ω 0); let normSqC := angularMomentumNormSq I (Ω 0)
  let k := ellipticModulus I twoK normSqC; let A₀ := eulerAmp₀ I twoK normSqC
  let A₁ := eulerAmp₁ I twoK normSqC; let A₂ := eulerAmp₂ I twoK normSqC
  have hA₀ := eulerAmp₀_pos h0 h01 h12 hhigh; have hA₁ := eulerAmp₁_pos h0 h01 h12 hhigh
  have hA₂ := eulerAmp₂_pos h0 h01 h12 hlow
  obtain ⟨hlv1, hlv2⟩ := init_level_relations h0 h01 h12 rfl rfl hlow hhigh
  have hmatch : ∀ (sx sz u₀ : ℝ), sx ^ 2 = 1 → sz ^ 2 = 1 →
      sx * A₀ * TauCeti.Real.jacobiCnExt k u₀ = Ω 0 0 →
      A₁ * TauCeti.Real.jacobiSnExt k u₀ = Ω 0 1 →
      sz * A₂ * TauCeti.Real.jacobiDnExt k u₀ = Ω 0 2 →
      ∃ sx' sz' u₀' : ℝ, sx' ^ 2 = 1 ∧ sz' ^ 2 = 1 ∧
        ∀ t : ℝ, Ω t = eulerJacobiCurve I twoK normSqC sx' sz' u₀' t := by
    intro sx sz u₀ hsx hsz h0m h1m h2m
    refine ⟨sx, sz, u₀, hsx, hsz, fun t ↦ eq_of_isPrincipalEulerSolution_eq_at hsol
      (isPrincipalEulerSolution_eulerJacobiCurve h0 h01 h12 hlow hhigh hsx hsz u₀) (t₀ := 0)
      (fin3_ext ?_ ?_ ?_) t⟩
    · rw [eulerJacobiCurve_apply_zero, mul_zero, zero_add]; exact h0m.symm
    · rw [eulerJacobiCurve_apply_one, mul_zero, zero_add]; exact h1m.symm
    · rw [eulerJacobiCurve_apply_two, mul_zero, zero_add]; exact h2m.symm
  rcases lt_trichotomy (k ^ 2) 1 with hk | hk | hk
  · obtain ⟨u₀, hsn, hcn⟩ := TauCeti.Real.exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hk hlv1
    have hdn_pos := mul_pos hA₂ (TauCeti.Real.jacobiDnExt_pos_of_sq_le_one hk.le u₀)
    have hdn_sq : (A₂ * TauCeti.Real.jacobiDnExt k u₀) ^ 2 = Ω 0 2 ^ 2 := by
      have hid := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k u₀; rw [hsn] at hid
      rw [mul_pow, show TauCeti.Real.jacobiDnExt k u₀ ^ 2 = (Ω 0 2 / A₂) ^ 2 by linarith,
        div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hA₂.ne')]
    exact hmatch 1 (if 0 ≤ Ω 0 2 then 1 else -1) u₀ (one_pow 2) (sign_sq_eq_one _)
      (by rw [one_mul, hcn, mul_div_cancel₀ _ hA₀.ne']) (by rw [hsn, mul_div_cancel₀ _ hA₁.ne'])
      (by rw [mul_assoc, sign_mul_eq_of_pos_sq hdn_pos hdn_sq])
  · have hnorm_eq : normSqC = I 1 * twoK :=
      (ellipticModulusSq_eq_one_iff h01 h12 hlow).mp
        ((ellipticModulus_sq h01 h12 hlow hhigh).symm.trans hk)
    obtain ⟨hK_pos, _, _, hsx, hsz, u₀, hΩ⟩ :=
      exists_separatrix_of_isPrincipalEulerSolution hsol h0 h01 h12 hnorm_eq hne
    refine ⟨if 0 ≤ Ω 0 0 then 1 else -1, if 0 ≤ Ω 0 2 then 1 else -1, u₀, hsx, hsz, fun t ↦ ?_⟩
    rw [hΩ t]; change _ = eulerJacobiCurve I twoK normSqC _ _ u₀ t
    rw [hnorm_eq, eulerJacobiCurve_separatrix h01 h12 hK_pos]
  · obtain ⟨u₀, hsn, hdn⟩ := TauCeti.Real.exists_jacobiSnExt_dnExt_eq_of_one_lt_sq hk hlv2
    have hcn_pos := mul_pos hA₀ (TauCeti.Real.jacobiCnExt_pos_of_one_le_sq hk.le u₀)
    have hcn_eq := mul_eq_of_sq_add_sign hA₀.ne' hcn_pos
      (by rw [add_comm]; exact TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq k u₀)
      (by rw [hsn]; exact hlv1)
    exact hmatch (if 0 ≤ Ω 0 0 then 1 else -1) 1 u₀ (sign_sq_eq_one _) (one_pow 2)
      hcn_eq (by rw [hsn, mul_div_cancel₀ _ hA₁.ne'])
      (by rw [one_mul, hdn, mul_div_cancel₀ _ hA₂.ne'])

end AsymmetricInterior

end ClosedFormIntegration

/-! ### 4. Functional linear independence and separatrix coefficient matrix -/

section ModeLinearIndependence

/-- **Axisymmetric mode independence**: if $I_0 = I_1$ and $\Omega$ is non-constant, then
$\Omega_0, \Omega_1, \Omega_0\Omega_1, \Omega_1^2 - \Omega_0^2, 1$ are linearly independent on
$[t_a, t_b]$ for any $t_a < t_b$. -/
theorem linearIndependent_axisymmetric_euler_modes {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h01 : I 0 = I 1) (hnc : ¬ ∀ t : ℝ, Ω t = Ω 0)
    {t_a t_b : ℝ} (hab : t_a < t_b) {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t ∈ Set.Icc t_a t_b,
      c₁ * Ω t 0 + c₂ * Ω t 1 + c₃ * (Ω t 0 * Ω t 1) + c₄ * (Ω t 1 ^ 2 - Ω t 0 ^ 2) + c₅ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  obtain ⟨a, θ₀, _, ha0, hΩ⟩ := exists_polar_of_isPrincipalEulerSolution_axisymmetric hsol h01
  set k : ℝ := ((I 2 - I 0) / I 0) * Ω 0 2
  have ha_ne : a ≠ 0 := fun ha ↦ hnc fun t ↦ by
    have h00 := ha0.mp ha; rw [hΩ t, ha, zero_mul, zero_mul]
    ext i; fin_cases i <;> simp [h00.1, h00.2]
  have hk_ne : k ≠ 0 := fun hk ↦ hnc fun t ↦ by
    have h0 := hΩ 0; rw [hk, mul_zero, zero_add] at h0
    rw [hΩ t, hk, zero_mul, zero_add]; exact h0.symm
  have htrig : ∀ t ∈ Set.Icc t_a t_b,
      (c₁ * a) * Real.cos (k * t + θ₀) + (c₂ * a) * Real.sin (k * t + θ₀) +
        (c₃ * a ^ 2) * (Real.cos (k * t + θ₀) * Real.sin (k * t + θ₀)) +
        (c₄ * a ^ 2) * (Real.sin (k * t + θ₀) ^ 2 - Real.cos (k * t + θ₀) ^ 2) + c₅ = 0 := by
    intro t ht; have ht' := h t ht; rw [hΩ t] at ht'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht'; linarith
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := TauCeti.Real.linearIndependent_trigBasis hk_ne hab htrig
  have ha2_ne := pow_ne_zero 2 ha_ne
  exact ⟨(mul_eq_zero.mp hc1).resolve_right ha_ne, (mul_eq_zero.mp hc2).resolve_right ha_ne,
    (mul_eq_zero.mp hc3).resolve_right ha2_ne, (mul_eq_zero.mp hc4).resolve_right ha2_ne, hc5⟩

/-- **Asymmetric non-separatrix mode independence**: if $0 < I_0 < I_1 < I_2$,
$I_0 \cdot 2K < |C|^2 < I_2 \cdot 2K$, and $|C|^2 \neq I_1 \cdot 2K$, then
$\Omega_0\Omega_1, \Omega_1\Omega_2, \Omega_2\Omega_0, \Omega_1^2, 1$ are linearly independent on
$[t_a, t_b]$ for any $t_a < t_b$. -/
theorem linearIndependent_asymmetric_euler_modes {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (hlow : I 0 * rotKineticEnergyTwo I (Ω 0) < angularMomentumNormSq I (Ω 0))
    (hhigh : angularMomentumNormSq I (Ω 0) < I 2 * rotKineticEnergyTwo I (Ω 0))
    (hneC : angularMomentumNormSq I (Ω 0) ≠ I 1 * rotKineticEnergyTwo I (Ω 0))
    {t_a t_b : ℝ} (hab : t_a < t_b) {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t ∈ Set.Icc t_a t_b,
      c₁ * (Ω t 0 * Ω t 1) + c₂ * (Ω t 1 * Ω t 2) + c₃ * (Ω t 2 * Ω t 0) +
        c₄ * Ω t 1 ^ 2 + c₅ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  let twoK := rotKineticEnergyTwo I (Ω 0); let normSqC := angularMomentumNormSq I (Ω 0)
  obtain ⟨sx, sz, u₀, hsx, hsz, hΩ⟩ := exists_eulerJacobiCurve_eq_of_isPrincipalEulerSolution hsol
    h0 h01 h12 hlow hhigh (mid_sq_ne_rotKineticEnergyTwo_of_normSq_ne_mul_one h0 h01 h12 hneC)
  let k := ellipticModulus I twoK normSqC; let α₀ := eulerRate I twoK normSqC
  let A₀ := eulerAmp₀ I twoK normSqC; let A₁ := eulerAmp₁ I twoK normSqC
  let A₂ := eulerAmp₂ I twoK normSqC
  have hk2_ne : k ^ 2 ≠ 1 := by
    rw [ellipticModulus_sq h01 h12 hlow hhigh]
    exact mt (ellipticModulusSq_eq_one_iff h01 h12 hlow).mp hneC
  have hsx_ne : sx ≠ 0 := fun h0' ↦ by rw [h0', zero_pow two_ne_zero] at hsx; norm_num at hsx
  have hsz_ne : sz ≠ 0 := fun h0' ↦ by rw [h0', zero_pow two_ne_zero] at hsz; norm_num at hsz
  have hα_ne := mul_ne_zero (mul_ne_zero hsx_ne hsz_ne) (eulerRate_pos h0 h01 h12 hlow).ne'
  have hA₀_ne := (eulerAmp₀_pos h0 h01 h12 hhigh).ne'
  have hA₁_ne := (eulerAmp₁_pos h0 h01 h12 hhigh).ne'
  have hA₂_ne := (eulerAmp₂_pos h0 h01 h12 hlow).ne'
  let u : ℝ → ℝ := fun t ↦ sx * sz * α₀ * t + u₀
  have hjac : ∀ t ∈ Set.Icc t_a t_b,
      (c₁ * (sx * A₀ * A₁)) * (TauCeti.Real.jacobiCnExt k (u t) *
          TauCeti.Real.jacobiSnExt k (u t)) +
        (c₂ * (sz * A₁ * A₂)) * (TauCeti.Real.jacobiSnExt k (u t) *
          TauCeti.Real.jacobiDnExt k (u t)) +
        (c₃ * (sx * sz * A₂ * A₀)) * (TauCeti.Real.jacobiDnExt k (u t) *
          TauCeti.Real.jacobiCnExt k (u t)) +
        (c₄ * A₁ ^ 2) * TauCeti.Real.jacobiSnExt k (u t) ^ 2 + c₅ = 0 := by
    intro t ht; have ht' := h t ht
    rw [hΩ t, eulerJacobiCurve_apply_zero, eulerJacobiCurve_apply_one, eulerJacobiCurve_apply_two]
      at ht'; linarith
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
    TauCeti.Real.linearIndependent_jacobiProducts_of_sq_ne_one hk2_ne hα_ne hab hjac
  exact ⟨(mul_eq_zero.mp hc1).resolve_right (mul_ne_zero (mul_ne_zero hsx_ne hA₀_ne) hA₁_ne),
    (mul_eq_zero.mp hc2).resolve_right (mul_ne_zero (mul_ne_zero hsz_ne hA₁_ne) hA₂_ne),
    (mul_eq_zero.mp hc3).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hsx_ne hsz_ne) hA₂_ne) hA₀_ne),
    (mul_eq_zero.mp hc4).resolve_right (pow_ne_zero 2 hA₁_ne), hc5⟩

/-- **Asymmetric separatrix mode independence**: if $0 < I_0 < I_1 < I_2$,
$|C(\Omega(0))|^2 = I_1 \cdot 2K(\Omega(0))$, and $I_1 \Omega_1(0)^2 \neq 2K(\Omega(0))$, then
$\Omega_1\Omega_2, \Omega_1^2, 1$ are linearly independent on $[t_a, t_b]$ for any $t_a < t_b$. -/
theorem linearIndependent_separatrix_euler_modes {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0))
    {t_a t_b : ℝ} (hab : t_a < t_b) {c₁ c₂ c₃ : ℝ}
    (h : ∀ t ∈ Set.Icc t_a t_b, c₁ * (Ω t 1 * Ω t 2) + c₂ * Ω t 1 ^ 2 + c₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let twoK := rotKineticEnergyTwo I (Ω 0)
  let sx : ℝ := if 0 ≤ Ω 0 0 then 1 else -1; let sz : ℝ := if 0 ≤ Ω 0 2 then 1 else -1
  obtain ⟨hK_pos, _, _, _, _, u₀, hΩ⟩ :=
    exists_separatrix_of_isPrincipalEulerSolution hsol h0 h01 h12 heqC hne
  have hlow := mul_lt_mul_of_pos_right h01 hK_pos; have hhigh := mul_lt_mul_of_pos_right h12 hK_pos
  let α₀ := eulerRate I twoK (I 1 * twoK); let A₁ := eulerAmp₁ I twoK (I 1 * twoK)
  let A₂ := eulerAmp₂ I twoK (I 1 * twoK)
  have hsx_ne : sx ≠ 0 := by dsimp [sx]; split_ifs <;> norm_num
  have hsz_ne : sz ≠ 0 := by dsimp [sz]; split_ifs <;> norm_num
  have hα_ne := mul_ne_zero (mul_ne_zero hsx_ne hsz_ne) (eulerRate_pos h0 h01 h12 hlow).ne'
  have hA₁_ne := (eulerAmp₁_pos h0 h01 h12 hhigh).ne'
  have hA₂_ne := (eulerAmp₂_pos h0 h01 h12 hlow).ne'
  have hhyp : ∀ t ∈ Set.Icc t_a t_b, (c₁ * (sz * A₁ * A₂)) *
        (Real.tanh (sx * sz * α₀ * t + u₀) / Real.cosh (sx * sz * α₀ * t + u₀)) +
      (c₂ * A₁ ^ 2) * Real.tanh (sx * sz * α₀ * t + u₀) ^ 2 + c₃ = 0 := by
    intro t ht; have ht' := h t ht; rw [hΩ t] at ht'
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero] at ht'
    change c₁ * (sz * A₁ * A₂) * (Real.tanh (sx * sz * α₀ * t + u₀) *
      (Real.cosh (sx * sz * α₀ * t + u₀))⁻¹) + c₂ * A₁ ^ 2 *
      Real.tanh (sx * sz * α₀ * t + u₀) ^ 2 + c₃ = 0; linarith
  obtain ⟨hc1, hc2, hc3⟩ := TauCeti.Real.linearIndependent_hyperbolicSeparatrix hα_ne hab hhyp
  exact ⟨(mul_eq_zero.mp hc1).resolve_right (mul_ne_zero (mul_ne_zero hsz_ne hA₁_ne) hA₂_ne),
    (mul_eq_zero.mp hc2).resolve_right (pow_ne_zero 2 hA₁_ne), hc3⟩

/-- Characteristic square-root factor $\alpha = \sqrt{\frac{(I_2 - I_1)(I_1 - I_0)}{I_0 I_2}}$. -/
noncomputable def eulerSeparatrixAlpha (I : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (((I 2 - I 1) * (I 1 - I 0)) / (I 0 * I 2))

/-- Definitional expansion of `Dynamics.eulerSeparatrixAlpha`. -/
theorem eulerSeparatrixAlpha_def (I : Fin 3 → ℝ) :
    eulerSeparatrixAlpha I = Real.sqrt (((I 2 - I 1) * (I 1 - I 0)) / (I 0 * I 2)) := rfl

/-- Evaluation of `Dynamics.eulerSeparatrixAlpha`. -/
@[simp, grind =] theorem eulerSeparatrixAlpha_apply (I : Fin 3 → ℝ) :
    eulerSeparatrixAlpha I = Real.sqrt (((I 2 - I 1) * (I 1 - I 0)) / (I 0 * I 2)) := rfl

private lemma eulerSeparatrixAlpha_sq {I : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) :
    eulerSeparatrixAlpha I ^ 2 = ((I 2 - I 1) * (I 1 - I 0)) / (I 0 * I 2) :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (sub_pos.mpr h12).le (sub_pos.mpr h01).le)
    (mul_nonneg h0.le (h0.trans (h01.trans h12)).le))

private lemma separatrix_sqrt_div_eq {I : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) :
    Real.sqrt (((I 1 - I 0) * (I 2 - I 1)) / (I 2 * I 0 * (I 2 - I 0) ^ 2)) =
      eulerSeparatrixAlpha I / (I 2 - I 0) := by
  have h2 := h0.trans (h01.trans h12); have h02 := sub_pos.mpr (h01.trans h12)
  have hα : 0 < eulerSeparatrixAlpha I :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr h01)) (mul_pos h0 h2))
  rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hα h02).le, div_pow,
    Real.sq_sqrt (div_nonneg (mul_nonneg (sub_pos.mpr h01).le (sub_pos.mpr h12).le)
      (mul_nonneg (mul_nonneg h2.le h0.le) (sq_nonneg _))),
    eulerSeparatrixAlpha_sq h0 h01 h12]
  field_simp [h0.ne', h2.ne', h02.ne']

private lemma separatrix_products {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    let σ : ℝ := if 0 ≤ Ω 0 0 * Ω 0 2 then 1 else -1
    σ ^ 2 = 1 ∧
      Ω t 0 * Ω t 1 =
        σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * (Ω t 1 * Ω t 2) ∧
      Ω t 2 * Ω t 0 =
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) *
          (rotKineticEnergyTwo I (Ω 0) - I 1 * Ω t 1 ^ 2) := by
  intro σ
  let twoK := rotKineticEnergyTwo I (Ω 0)
  let sx : ℝ := if 0 ≤ Ω 0 0 then 1 else -1; let sz : ℝ := if 0 ≤ Ω 0 2 then 1 else -1
  obtain ⟨hK_pos, h0ne, h2ne, _, _, u₀, hΩ⟩ :=
    exists_separatrix_of_isPrincipalEulerSolution hsol h0 h01 h12 heqC hne
  have hσ_eq : sx * sz = σ := sign_mul_sign_eq_mul (Ω 0 0) (Ω 0 2) h0ne h2ne
  have hlow := mul_lt_mul_of_pos_right h01 hK_pos; have hhigh := mul_lt_mul_of_pos_right h12 hK_pos
  let A₀ := eulerAmp₀ I twoK (I 1 * twoK); let A₁ := eulerAmp₁ I twoK (I 1 * twoK)
  let A₂ := eulerAmp₂ I twoK (I 1 * twoK)
  have hA₀ := eulerAmp₀_pos h0 h01 h12 hhigh; have hA₂ := eulerAmp₂_pos h0 h01 h12 hlow
  have h1 := h0.trans h01; have h2 := h1.trans h12; have h02 := sub_pos.mpr (h01.trans h12)
  have hα_pos : 0 < eulerSeparatrixAlpha I :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr h01)) (mul_pos h0 h2))
  have hratio : A₀ = Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * A₂ := by
    have hr :=
      Real.sqrt_pos.mpr (div_pos (mul_pos h2 (sub_pos.mpr h12)) (mul_pos h0 (sub_pos.mpr h01)))
    rw [← sq_eq_sq₀ hA₀.le (mul_pos hr hA₂).le, mul_pow,
      Real.sq_sqrt (div_pos (mul_pos h2 (sub_pos.mpr h12)) (mul_pos h0 (sub_pos.mpr h01))).le,
      eulerAmp₀_sq_eq h0 h01 h12 hhigh, eulerAmp₂_sq_eq h0 h01 h12 hlow]
    field_simp [h0.ne', h2.ne', (sub_pos.mpr h01).ne', h02.ne']
  have hprod : A₂ * A₀ = (eulerSeparatrixAlpha I / (I 2 - I 0)) * twoK := by
    rw [← sq_eq_sq₀ (mul_pos hA₂ hA₀).le (mul_pos (div_pos hα_pos h02) hK_pos).le, mul_pow,
      mul_pow, div_pow, eulerAmp₂_sq_eq h0 h01 h12 hlow, eulerAmp₀_sq_eq h0 h01 h12 hhigh,
      eulerSeparatrixAlpha_sq h0 h01 h12]
    field_simp [h0.ne', h2.ne', h02.ne']
  have hA₁_sq : I 1 * A₁ ^ 2 = twoK := by
    rw [eulerAmp₁_sq_eq h0 h01 h12 hhigh]; field_simp [h1.ne', (sub_pos.mpr h12).ne']; rfl
  have hsech2 : ∀ x : ℝ, (Real.cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := fun x ↦ by
    have h := Real.one_sub_tanh_sq x; rw [one_div, ← inv_pow] at h; linarith
  have hsz_sq : sz ^ 2 = 1 := sign_sq_eq_one _
  let u := sx * sz * eulerRate I twoK (I 1 * twoK) * t + u₀
  have hu_eq : u = σ * eulerRate I twoK (I 1 * twoK) * t + u₀ := by dsimp [u]; rw [hσ_eq]
  refine ⟨sign_sq_eq_one _, ?_, ?_⟩
  · rw [hΩ t]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have hs2 : sx * A₀ = (sx * sz) * sz * A₀ := by
      rw [show (sx * sz) * sz * A₀ = sx * sz ^ 2 * A₀ by ring, hsz_sq, mul_one]
    change sx * A₀ * (Real.cosh u)⁻¹ * (A₁ * Real.tanh u) = _
    rw [hs2, hσ_eq, hratio, hu_eq]; ring
  · rw [hΩ t]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    change sz * A₂ * (Real.cosh u)⁻¹ * (sx * A₀ * (Real.cosh u)⁻¹) = _
    rw [show sz * A₂ * (Real.cosh u)⁻¹ * (sx * A₀ * (Real.cosh u)⁻¹) =
        (sx * sz) * (A₂ * A₀) * (Real.cosh u)⁻¹ ^ 2 by ring, hσ_eq, hprod, hsech2 u, hu_eq]
    have hrhs : twoK - I 1 * (A₁ * Real.tanh (σ * eulerRate I twoK (I 1 * twoK) * t + u₀)) ^ 2 =
        twoK * (1 - Real.tanh (σ * eulerRate I twoK (I 1 * twoK) * t + u₀) ^ 2) := by
      rw [mul_pow, ← mul_assoc, hA₁_sq]; ring
    change _ = σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) * _; rw [hrhs]; ring

/-- **First separatrix product identity**: on $|C|^2 = I_1 \cdot 2K$ with
$I_1 \Omega_1(0)^2 \neq 2K$, $\Omega_0(t)\Omega_1(t) =
\sigma \sqrt{\frac{I_2(I_2 - I_1)}{I_0(I_1 - I_0)}}\,\Omega_1(t)\Omega_2(t)$. -/
theorem separatrix_mul_zero_one {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    let σ : ℝ := if 0 ≤ Ω 0 0 * Ω 0 2 then 1 else -1
    σ ^ 2 = 1 ∧ Ω t 0 * Ω t 1 =
      σ * Real.sqrt ((I 2 * (I 2 - I 1)) / (I 0 * (I 1 - I 0))) * (Ω t 1 * Ω t 2) :=
  let h := separatrix_products hsol h0 h01 h12 heqC hne t; ⟨h.1, h.2.1⟩

/-- **Second separatrix product identity**: on $|C|^2 = I_1 \cdot 2K$ with
$I_1 \Omega_1(0)^2 \neq 2K$, $\Omega_2(t)\Omega_0(t) =
\sigma \sqrt{\frac{(I_1 - I_0)(I_2 - I_1)}{I_2 I_0 (I_2 - I_0)^2}}\,(2K - I_1 \Omega_1(t)^2) =
\frac{\sigma\,\alpha}{I_2 - I_0}(2K - I_1 \Omega_1(t)^2)$. -/
theorem separatrix_mul_two_zero {I : Fin 3 → ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hsol : IsPrincipalEulerSolution I Ω) (h0 : 0 < I 0) (h01 : I 0 < I 1) (h12 : I 1 < I 2)
    (heqC : angularMomentumNormSq I (Ω 0) = I 1 * rotKineticEnergyTwo I (Ω 0))
    (hne : I 1 * Ω 0 1 ^ 2 ≠ rotKineticEnergyTwo I (Ω 0)) (t : ℝ) :
    let σ : ℝ := if 0 ≤ Ω 0 0 * Ω 0 2 then 1 else -1
    Ω t 2 * Ω t 0 =
      σ * Real.sqrt (((I 1 - I 0) * (I 2 - I 1)) / (I 2 * I 0 * (I 2 - I 0) ^ 2)) *
        (rotKineticEnergyTwo I (Ω 0) - I 1 * Ω t 1 ^ 2) ∧
      Ω t 2 * Ω t 0 =
        σ * (eulerSeparatrixAlpha I / (I 2 - I 0)) *
          (rotKineticEnergyTwo I (Ω 0) - I 1 * Ω t 1 ^ 2) :=
  let h := (separatrix_products hsol h0 h01 h12 heqC hne t).2.2
  ⟨by rw [separatrix_sqrt_div_eq h0 h01 h12]; exact h, h⟩

/-- The $2 \times 2$ separatrix coefficient matrix $M(I, \sigma)$. -/
noncomputable def eulerSeparatrixMatrix (I : Fin 3 → ℝ) (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => σ * eulerSeparatrixAlpha I * (I 0 + I 1 - I 2)
    | 0, 1 => (I 2 - I 0) + I 1 * (I 1 - I 0) / I 2
    | 1, 0 => (I 0 - I 2) + I 1 * (I 1 - I 2) / I 0
    | 1, 1 => σ * eulerSeparatrixAlpha I * (I 0 - I 1 - I 2)

/-- Definitional expansion of `Dynamics.eulerSeparatrixMatrix`. -/
theorem eulerSeparatrixMatrix_def (I : Fin 3 → ℝ) (σ : ℝ) :
    eulerSeparatrixMatrix I σ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => σ * eulerSeparatrixAlpha I * (I 0 + I 1 - I 2)
      | 0, 1 => (I 2 - I 0) + I 1 * (I 1 - I 0) / I 2
      | 1, 0 => (I 0 - I 2) + I 1 * (I 1 - I 2) / I 0
      | 1, 1 => σ * eulerSeparatrixAlpha I * (I 0 - I 1 - I 2) := rfl

/-- Entry `(i, j)` of `Dynamics.eulerSeparatrixMatrix I σ`. -/
@[simp, grind =] theorem eulerSeparatrixMatrix_apply (I : Fin 3 → ℝ) (σ : ℝ) (i j : Fin 2) :
    eulerSeparatrixMatrix I σ i j = match i, j with
      | 0, 0 => σ * eulerSeparatrixAlpha I * (I 0 + I 1 - I 2)
      | 0, 1 => (I 2 - I 0) + I 1 * (I 1 - I 0) / I 2
      | 1, 0 => (I 0 - I 2) + I 1 * (I 1 - I 2) / I 0
      | 1, 1 => σ * eulerSeparatrixAlpha I * (I 0 - I 1 - I 2) := rfl

/-- Exact determinant formula for `Dynamics.eulerSeparatrixMatrix`: for $0 < I_0 < I_1 < I_2$ and
$\sigma^2 = 1$, $\det M(I, \sigma) = \frac{2 I_1 (I_0 - I_2)^2 (I_0 - I_1 + I_2)}{I_0 I_2}$. -/
theorem det_eulerSeparatrixMatrix {I : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) {σ : ℝ} (hσ : σ ^ 2 = 1) : (eulerSeparatrixMatrix I σ).det =
      2 * I 1 * (I 0 - I 2) ^ 2 * (I 0 - I 1 + I 2) / (I 0 * I 2) := by
  have h2 := h0.trans (h01.trans h12)
  rw [Matrix.det_fin_two]; simp only [eulerSeparatrixMatrix_apply]
  rw [show σ * eulerSeparatrixAlpha I * (I 0 + I 1 - I 2) *
        (σ * eulerSeparatrixAlpha I * (I 0 - I 1 - I 2)) -
      (I 2 - I 0 + I 1 * (I 1 - I 0) / I 2) * (I 0 - I 2 + I 1 * (I 1 - I 2) / I 0) =
      σ ^ 2 * eulerSeparatrixAlpha I ^ 2 * ((I 0 + I 1 - I 2) * (I 0 - I 1 - I 2)) -
      (I 2 - I 0 + I 1 * (I 1 - I 0) / I 2) * (I 0 - I 2 + I 1 * (I 1 - I 2) / I 0) by ring,
    hσ, one_mul, eulerSeparatrixAlpha_sq h0 h01 h12]
  field_simp [h0.ne', h2.ne']; ring

/-- Strict positivity of `det (Dynamics.eulerSeparatrixMatrix I σ)`. -/
theorem det_eulerSeparatrixMatrix_pos {I : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) {σ : ℝ} (hσ : σ ^ 2 = 1) : 0 < (eulerSeparatrixMatrix I σ).det := by
  rw [det_eulerSeparatrixMatrix h0 h01 h12 hσ]
  exact div_pos (mul_pos (mul_pos (mul_pos two_pos (h0.trans h01))
    (sq_pos_iff.mpr (sub_neg.mpr (h01.trans h12)).ne)) (by linarith))
    (mul_pos h0 (h0.trans (h01.trans h12)))

/-- Nonvanishing of `det (Dynamics.eulerSeparatrixMatrix I σ)`. -/
theorem det_eulerSeparatrixMatrix_ne_zero {I : Fin 3 → ℝ} (h0 : 0 < I 0) (h01 : I 0 < I 1)
    (h12 : I 1 < I 2) {σ : ℝ} (hσ : σ ^ 2 = 1) : (eulerSeparatrixMatrix I σ).det ≠ 0 :=
  (det_eulerSeparatrixMatrix_pos h0 h01 h12 hσ).ne'

/-- Trivial kernel of `Dynamics.eulerSeparatrixMatrix I σ`. -/
theorem eq_zero_of_eulerSeparatrixMatrix_mulVec_eq_zero {I : Fin 3 → ℝ} (h0 : 0 < I 0)
    (h01 : I 0 < I 1) (h12 : I 1 < I 2) {σ : ℝ} (hσ : σ ^ 2 = 1) {v : Fin 2 → ℝ}
    (hv : eulerSeparatrixMatrix I σ *ᵥ v = 0) : v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (det_eulerSeparatrixMatrix_ne_zero h0 h01 h12 hσ) hv

end ModeLinearIndependence

/-! ### 5. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Active positive witness: axisymmetric precession `t ↦ ![cos t, sin t, 1]`, `I = ![1, 1, 2]`. -/
theorem isPrincipalEulerSolution_axisymmetric_witness :
    let Ω : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.cos t, Real.sin t, 1]
    IsPrincipalEulerSolution ![1, 1, 2] Ω ∧
      IsMatrixEulerSolution (Matrix.diagonal ![1, 1, 2]) Ω ∧ Ω Real.pi ≠ Ω 0 := by
  intro Ω
  have hsol : IsPrincipalEulerSolution ![1, 1, 2] Ω := by
    rw [isPrincipalEulerSolution_iff_coords]; intro t
    exact ⟨(Real.hasDerivAt_cos t).congr_deriv (by simp [Ω]; ring),
      (Real.hasDerivAt_sin t).congr_deriv (by simp [Ω]; ring),
      by simpa [Ω] using hasDerivAt_const t (1 : ℝ)⟩
  refine ⟨hsol, (isMatrixEulerSolution_diagonal_iff one_ne_zero one_ne_zero two_ne_zero Ω).mpr
    hsol, fun h ↦ ?_⟩
  have h0 := congrFun h 0; simp [Ω] at h0; linarith

/-- Negative witness: constant `![1, 1, 1]` fails both Euler predicates for `I = ![1, 2, 3]`. -/
theorem not_isPrincipalEulerSolution_witness :
    ¬ IsPrincipalEulerSolution ![1, 2, 3] (fun _ : ℝ ↦ ![1, 1, 1]) ∧
      ¬ IsMatrixEulerSolution (Matrix.diagonal ![1, 2, 3]) (fun _ : ℝ ↦ ![1, 1, 1]) := by
  have hnot : ¬ IsPrincipalEulerSolution ![1, 2, 3] (fun _ : ℝ ↦ ![1, 1, 1]) := fun h ↦ by
    have h0 := congrFun ((hasDerivAt_const (0 : ℝ) (![1, 1, 1] : Fin 3 → ℝ)).unique (h 0)) 0
    simp [eulerField_apply_zero] at h0; norm_num at h0
  exact ⟨hnot, fun hm ↦ hnot ((isMatrixEulerSolution_diagonal_iff one_ne_zero two_ne_zero
    (by norm_num) _).mp hm)⟩

/-- Active stationary asymmetric witness for `I = ![5, 10, 13]` at $|C|^2 = 5 \cdot (2K)$. -/
theorem isPrincipalEulerSolution_stationary_witness :
    IsPrincipalEulerSolution ![5, 10, 13] (fun _ : ℝ ↦ ![1, 0, 0]) ∧
      angularMomentumNormSq ![5, 10, 13] ![1, 0, 0] =
        5 * rotKineticEnergyTwo ![5, 10, 13] ![1, 0, 0] := by
  refine ⟨fun t ↦ ?_, by norm_num [angularMomentumNormSq_apply, rotKineticEnergyTwo_apply]⟩
  have hf : eulerField ![5, 10, 13] ![1, 0, 0] = 0 := by ext i; fin_cases i <;> simp
  rw [hf]; exact hasDerivAt_const t _

/-- Active asymmetric non-separatrix (`k^2 = 25/39`) witness for `I = ![5, 10, 13]`. -/
theorem isPrincipalEulerSolution_nonseparatrix_witness :
    let I : Fin 3 → ℝ := ![5, 10, 13]; let Ω := eulerJacobiCurve I 18 194 1 1 0
    IsPrincipalEulerSolution I Ω ∧ ellipticModulusSq I 18 194 = 25 / 39 ∧
      rotKineticEnergyTwo I (Ω 0) = 18 ∧ angularMomentumNormSq I (Ω 0) = 194 := by
  intro I Ω
  refine ⟨isPrincipalEulerSolution_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0,
    by norm_num [I, ellipticModulusSq_apply],
    rotKineticEnergyTwo_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0 0,
    angularMomentumNormSq_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0 0⟩ <;>
    norm_num [I]

/-- Active asymmetric separatrix (`k^2 = 1`) witness for `I = ![1, 2, 3]`, `2K = 2`, `|C|^2 = 4`. -/
theorem isPrincipalEulerSolution_separatrix_witness :
    let I : Fin 3 → ℝ := ![1, 2, 3]; let Ω := eulerJacobiCurve I 2 4 1 1 0
    IsPrincipalEulerSolution I Ω ∧ ellipticModulus I 2 4 = 1 ∧
      rotKineticEnergyTwo I (Ω 0) = 2 ∧ angularMomentumNormSq I (Ω 0) = 4 ∧
      I 1 * Ω 0 1 ^ 2 ≠ 2 ∧ ∀ t : ℝ, Ω t = ![ (Real.cosh (Real.sqrt (1 / 3) * t))⁻¹,
        Real.tanh (Real.sqrt (1 / 3) * t),
        Real.sqrt (1 / 3) * (Real.cosh (Real.sqrt (1 / 3) * t))⁻¹ ] := by
  intro I Ω
  have hsep : ∀ t : ℝ, Ω t = ![ (Real.cosh (Real.sqrt (1 / 3) * t))⁻¹,
      Real.tanh (Real.sqrt (1 / 3) * t),
      Real.sqrt (1 / 3) * (Real.cosh (Real.sqrt (1 / 3) * t))⁻¹ ] := fun t ↦ by
    have h4 : (4 : ℝ) = I 1 * 2 := by norm_num [I]
    have hsub := eulerJacobiCurve_separatrix (I := I) (by norm_num [I]) (by norm_num [I])
      two_pos 1 1 0 t
    rw [← h4] at hsub
    have hA0 : eulerAmp₀ I 2 4 = 1 := by norm_num [I, eulerAmp₀_apply]
    have hA1 : eulerAmp₁ I 2 4 = 1 := by norm_num [I, eulerAmp₁_apply]
    have hA2 : eulerAmp₂ I 2 4 = Real.sqrt (1 / 3) := by rw [eulerAmp₂_apply]; norm_num [I]
    have hrate : eulerRate I 2 4 = Real.sqrt (1 / 3) := by rw [eulerRate_apply]; norm_num [I]
    simpa only [Ω, hA0, hA1, hA2, hrate, one_mul, add_zero] using hsub
  refine ⟨isPrincipalEulerSolution_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0,
    by norm_num [I, ellipticModulus_apply, ellipticModulusSq_apply],
    rotKineticEnergyTwo_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0 0,
    angularMomentumNormSq_eulerJacobiCurve ?_ ?_ ?_ ?_ ?_ (one_pow 2) (one_pow 2) 0 0,
    by rw [hsep 0]; norm_num [I], hsep⟩ <;> norm_num [I]

/-- Concrete determinant witness for `Dynamics.eulerSeparatrixMatrix` ($\det M(I, 1) = 32 / 3$). -/
theorem det_eulerSeparatrixMatrix_witness :
    (eulerSeparatrixMatrix ![1, 2, 3] 1).det = 32 / 3 ∧
      0 < (eulerSeparatrixMatrix ![1, 2, 3] 1).det := by
  have hdet := det_eulerSeparatrixMatrix (I := ![1, 2, 3]) one_pos (by norm_num) (by norm_num)
    (one_pow 2)
  norm_num at hdet; exact ⟨hdet, by rw [hdet]; norm_num⟩

end Witnesses

end Dynamics
