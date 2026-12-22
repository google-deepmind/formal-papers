module

public import PaperLib.NumericalAnalysis.FiniteVolume.LatticeBoltzmann.Stencil
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# LBM and LKS Equilibria, Spatial Operators, and Macroscopic Moment Identities

Reusable equilibrium distributions, macroscopic moments, Fréchet coordinate differential operators
on `EuclideanSpace ℝ (Fin d)`, and LKS transport-coefficient relations for Lattice Boltzmann
methods (LBM) and the Lattice Kinetic Scheme (LKS).

## Main definitions

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroDensity`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroPressure`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroVelocity`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroTemp`: discrete macroscopic moments of particle
  distributions `f, g : Fin Q → ℝ`.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.coordPartial`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.HasCoordPartialsAt`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.symVelGrad`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.spatialDiv`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.spatialGrad`: Fréchet-based coordinate partial
  derivatives, differentiability regularity guard, symmetric velocity-gradient tensor, divergence,
  and gradient on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.lbmHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lbmThermalEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksThermalEq`: standard LBM and gradient-augmented
  LKS hydrodynamic and thermal local equilibrium distributions.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksKinematicViscosity`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksThermalDiffusivity`: LKS kinematic viscosity and
  thermal diffusivity functions.

## Main results

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_lbmHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_lbmHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_vel_mul_lbmHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_lbmThermalEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_lbmThermalEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_lksHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_lksHydroEq_eq_of_trace_eq_zero`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_lksHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_vel_mul_lksHydroEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_lksThermalEq`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.sum_vel_mul_lksThermalEq`: full LBM and LKS
  equilibrium moment theorems for every fourth-order isotropic lattice stencil.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksKinematicViscosity_pos_iff`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksThermalDiffusivity_pos_iff`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksKinematicViscosity_eq_iff`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.lksThermalDiffusivity_eq_iff`: positivity
  characterizations and unique parameter inversions for LKS viscosity and thermal diffusivity.

## References

* Y. H. Qian, D. d'Humières, and P. Lallemand,
  *Lattice BGK Models for Navier-Stokes Equation*, Europhysics Letters 17 (1992), 479–484,
  doi:10.1209/0295-5075/17/6/001.
* S. Succi, *The Lattice Boltzmann Equation for Fluid Dynamics and Beyond*,
  Oxford University Press, 2001, doi:10.1093/oso/9780198503989.001.0001.
* T. Inamuro, *A lattice kinetic scheme for incompressible viscous flows with heat transfer*,
  Phil. Trans. R. Soc. Lond. A 360 (2002), 477–484, doi:10.1098/rsta.2001.0942.
* Yuta Tanabe, Kentaro Yaji, Kuniharu Ushijima, *Adjoint lattice kinetic scheme for topology
  optimization in fluid problems*, arXiv:2411.03090 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.LatticeBoltzmann

open scoped InnerProductSpace

/-! ### 1. Macroscopic Moments and Euclidean Coordinate Operators -/

section MacroMoments

/-- Discrete macroscopic fluid density `ρ(f) = ∑ i, f_i`. -/
@[expose]
def macroDensity {Q : ℕ} (f : Fin Q → ℝ) : ℝ := ∑ i : Fin Q, f i

theorem macroDensity_def {Q : ℕ} (f : Fin Q → ℝ) :
    macroDensity f = ∑ i : Fin Q, f i := rfl

@[simp]
theorem macroDensity_zero {Q : ℕ} : macroDensity (0 : Fin Q → ℝ) = 0 := by
  simp [macroDensity]

theorem macroDensity_add {Q : ℕ} (f₁ f₂ : Fin Q → ℝ) :
    macroDensity (f₁ + f₂) = macroDensity f₁ + macroDensity f₂ := by
  simp [macroDensity, Finset.sum_add_distrib]

theorem macroDensity_smul {Q : ℕ} (c : ℝ) (f : Fin Q → ℝ) :
    macroDensity (c • f) = c * macroDensity f := by
  simp [macroDensity, ← Finset.mul_sum]

/-- Discrete macroscopic fluid pressure `p(f) = ρ(f) / 3` at sound speed squared `c_s² = 1 / 3`. -/
@[expose]
noncomputable def macroPressure {Q : ℕ} (f : Fin Q → ℝ) : ℝ := macroDensity f / 3

theorem macroPressure_def {Q : ℕ} (f : Fin Q → ℝ) :
    macroPressure f = macroDensity f / 3 := rfl

@[simp]
theorem macroPressure_zero {Q : ℕ} : macroPressure (0 : Fin Q → ℝ) = 0 := by
  simp [macroPressure]

/-- Discrete macroscopic momentum/velocity vector `u(f) = ∑ i, c_i f_i ∈ EuclideanSpace ℝ (Fin d)`.
-/
@[expose]
def macroVelocity {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.vel i α * f i)

theorem macroVelocity_def {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) :
    macroVelocity S f = WithLp.toLp 2 (fun α ↦ ∑ i : Fin Q, S.vel i α * f i) := rfl

@[simp]
theorem macroVelocity_apply {d Q : ℕ} (S : LatticeStencil d Q) (f : Fin Q → ℝ) (α : Fin d) :
    macroVelocity S f α = ∑ i : Fin Q, S.vel i α * f i := rfl

@[simp]
theorem macroVelocity_zero {d Q : ℕ} (S : LatticeStencil d Q) :
    macroVelocity S (0 : Fin Q → ℝ) = 0 := by
  ext α
  simp

theorem macroVelocity_add {d Q : ℕ} (S : LatticeStencil d Q) (f₁ f₂ : Fin Q → ℝ) :
    macroVelocity S (f₁ + f₂) = macroVelocity S f₁ + macroVelocity S f₂ := by
  ext α
  simp [mul_add, Finset.sum_add_distrib]

theorem macroVelocity_smul {d Q : ℕ} (S : LatticeStencil d Q) (c : ℝ) (f : Fin Q → ℝ) :
    macroVelocity S (c • f) = c • macroVelocity S f := by
  ext α
  simp [mul_left_comm, ← Finset.mul_sum]

/-- Discrete macroscopic temperature `T(g) = ∑ i, g_i`. -/
@[expose]
def macroTemp {Q : ℕ} (g : Fin Q → ℝ) : ℝ := ∑ i : Fin Q, g i

theorem macroTemp_def {Q : ℕ} (g : Fin Q → ℝ) : macroTemp g = ∑ i : Fin Q, g i := rfl

@[simp]
theorem macroTemp_zero {Q : ℕ} : macroTemp (0 : Fin Q → ℝ) = 0 := by
  simp [macroTemp]

theorem macroTemp_add {Q : ℕ} (g₁ g₂ : Fin Q → ℝ) :
    macroTemp (g₁ + g₂) = macroTemp g₁ + macroTemp g₂ := by
  simp [macroTemp, Finset.sum_add_distrib]

theorem macroTemp_smul {Q : ℕ} (c : ℝ) (g : Fin Q → ℝ) :
    macroTemp (c • g) = c * macroTemp g := by
  simp [macroTemp, ← Finset.mul_sum]

end MacroMoments

section SpatialOperators

variable {d : ℕ}

/-- First-order coordinate partial derivative `∂_α φ(x) = D φ(x)(e_α)` along
`EuclideanSpace.single α 1`. -/
@[expose]
noncomputable def coordPartial (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single α 1)

theorem coordPartial_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial φ α x = fderiv ℝ φ x (EuclideanSpace.single α 1) := rfl

@[simp]
theorem coordPartial_const (c : ℝ) (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ ↦ c) α x = 0 := by
  simp [coordPartial]

@[simp]
theorem coordPartial_zero (α : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (0 : EuclideanSpace ℝ (Fin d) → ℝ) α x = 0 := by
  simp [coordPartial]

theorem coordPartial_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ -φ y) α x = -coordPartial φ α x := by
  simp [coordPartial, fderiv_fun_neg]

theorem coordPartial_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y + ψ y) α x = coordPartial φ α x + coordPartial ψ α x := by
  simp [coordPartial, fderiv_fun_add hφ hψ]

theorem coordPartial_sub {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y - ψ y) α x = coordPartial φ α x - coordPartial ψ α x := by
  simp [coordPartial, fderiv_fun_sub hφ hψ]

theorem coordPartial_const_mul (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    coordPartial (fun y ↦ c * φ y) α x = c * coordPartial φ α x := by
  simp [coordPartial, fderiv_const_mul hφ]

theorem coordPartial_mul {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial (fun y ↦ φ y * ψ y) α x =
      coordPartial φ α x * ψ x + φ x * coordPartial ψ α x := by
  simp only [coordPartial, fderiv_fun_mul hφ hψ, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) :
    coordPartial (fun y ↦ ∑ i ∈ s, φ i y) α x = ∑ i ∈ s, coordPartial (φ i) α x := by
  simp [coordPartial, fderiv_fun_sum hφ]

theorem coordPartial_coord (α β : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ y β) α x = if α = β then 1 else 0 := by
  have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ y β) =
      ⇑(EuclideanSpace.proj β : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    funext fun y ↦ (PiLp.proj_apply 2 (fun _ : Fin d ↦ ℝ) β y).symm
  rw [coordPartial, h, ContinuousLinearMap.fderiv]
  simp [PiLp.single_apply, eq_comm]

/-- Regularity guard ensuring every coordinate component `y ↦ u y α` of a Euclidean vector field
`u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is Fréchet differentiable at `x`,
preventing totalized `fderiv = 0` values. -/
@[expose]
def HasCoordPartialsAt (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ u y α) x

theorem hasCoordPartialsAt_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasCoordPartialsAt u x ↔ ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ u y α) x := Iff.rfl

@[grind =]
theorem hasCoordPartialsAt_iff (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasCoordPartialsAt u x ↔ ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ u y α) x := Iff.rfl

theorem HasCoordPartialsAt.differentiableAt
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) (α : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y α) x := hu α

theorem HasCoordPartialsAt.of_differentiableAt
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    HasCoordPartialsAt u x := fun α ↦
  (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hu

theorem HasCoordPartialsAt.add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) (hv : HasCoordPartialsAt v x) :
    HasCoordPartialsAt (u + v) x := fun α ↦ (hu α).add (hv α)

theorem HasCoordPartialsAt.sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) (hv : HasCoordPartialsAt v x) :
    HasCoordPartialsAt (u - v) x := fun α ↦ (hu α).sub (hv α)

theorem HasCoordPartialsAt.smul (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) :
    HasCoordPartialsAt (c • u) x := fun α ↦ (hu α).const_mul c

/-- Symmetric velocity-gradient (doubled strain-rate) tensor
`S_{αβ}(u, x) = ∂_β u_α(x) + ∂_α u_β(x)`. -/
@[expose]
noncomputable def symVelGrad (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) : ℝ :=
  coordPartial (fun y ↦ u y α) β x + coordPartial (fun y ↦ u y β) α x

theorem symVelGrad_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    symVelGrad u x α β =
      coordPartial (fun y ↦ u y α) β x + coordPartial (fun y ↦ u y β) α x := rfl

theorem symVelGrad_symm (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    symVelGrad u x α β = symVelGrad u x β α := add_comm _ _

@[simp]
theorem symVelGrad_const (c x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    symVelGrad (fun _ ↦ c) x α β = 0 := by
  simp [symVelGrad]

/-- Spatial divergence `(∇ · u)(x) = ∑ α, ∂_α u_α(x)`. -/
@[expose]
noncomputable def spatialDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin d, coordPartial (fun y ↦ u y α) α x

theorem spatialDiv_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u x = ∑ α : Fin d, coordPartial (fun y ↦ u y α) α x := rfl

@[simp]
theorem spatialDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [spatialDiv]

@[simp]
theorem spatialDiv_const (c x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ ↦ c) x = 0 := by
  simp [spatialDiv]

theorem spatialDiv_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) (hv : HasCoordPartialsAt v x) :
    spatialDiv (u + v) x = spatialDiv u x + spatialDiv v x := by
  simp only [spatialDiv, Pi.add_apply, PiLp.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ coordPartial_add α (hu α) (hv α)

theorem spatialDiv_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : HasCoordPartialsAt u x) :
    spatialDiv (c • u) x = c * spatialDiv u x := by
  simp only [spatialDiv, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ coordPartial_const_mul c α (hu α)

theorem sum_symVelGrad_diag (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ α : Fin d, symVelGrad u x α α = 2 * spatialDiv u x := by
  simp only [symVelGrad, spatialDiv, ← two_mul, ← Finset.mul_sum]

/-- Spatial gradient vector `(∇φ)(x) = (∂_α φ(x))_α ∈ EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def spatialGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α ↦ coordPartial φ α x)

theorem spatialGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad φ x = WithLp.toLp 2 (fun α ↦ coordPartial φ α x) := rfl

@[simp]
theorem spatialGrad_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    spatialGrad φ x α = coordPartial φ α x := rfl

@[simp]
theorem spatialGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ ↦ c) x = 0 := by
  ext α
  simp

@[simp]
theorem spatialGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  ext α
  simp

end SpatialOperators

/-! ### 2. LBM/LKS Equilibria and Transport Parameters -/

section EquilibriaDefs

/-- Standard LBM hydrodynamic local equilibrium distribution
`f_i^{eq,LBM}(ρ, u) = w_i (ρ + 3 ⟨c_i, u⟩ + (9 / 2) ⟨c_i, u⟩² - (3 / 2) ‖u‖²)`. -/
@[expose]
noncomputable def lbmHydroEq {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  S.weight i * (ρ + 3 * ⟪S.vel i, u⟫_ℝ + (9 / 2) * ⟪S.vel i, u⟫_ℝ ^ 2 - (3 / 2) * ‖u‖ ^ 2)

theorem lbmHydroEq_def {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmHydroEq S ρ u i =
      S.weight i *
        (ρ + 3 * ⟪S.vel i, u⟫_ℝ + (9 / 2) * ⟪S.vel i, u⟫_ℝ ^ 2 - (3 / 2) * ‖u‖ ^ 2) := rfl

@[simp]
theorem lbmHydroEq_zero_vel {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ) (i : Fin Q) :
    lbmHydroEq S ρ 0 i = S.weight i * ρ := by
  simp [lbmHydroEq]

/-- Standard LBM thermal local equilibrium distribution
`g_i^{eq,LBM}(T, u) = w_i T (1 + 3 ⟨c_i, u⟩)`. -/
@[expose]
noncomputable def lbmThermalEq {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ)

theorem lbmThermalEq_def {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmThermalEq S T u i = S.weight i * T * (1 + 3 * ⟪S.vel i, u⟫_ℝ) := rfl

@[simp]
theorem lbmThermalEq_zero_temp {d Q : ℕ} (S : LatticeStencil d Q)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    lbmThermalEq S 0 u i = 0 := by
  simp [lbmThermalEq]

@[simp]
theorem lbmThermalEq_zero_vel {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ) (i : Fin Q) :
    lbmThermalEq S T 0 i = S.weight i * T := by
  simp [lbmThermalEq]

/-- LKS hydrodynamic local equilibrium distribution
`f_i^{eq,LKS}(ρ, u, gradSym, Δx, A) = f_i^{eq,LBM}(ρ, u) + w_i Δx A ∑_{α,β} S_{αβ} c_{iα} c_{iβ}`.
-/
@[expose]
noncomputable def lksHydroEq {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradSym : Fin d → Fin d → ℝ) (dx A : ℝ) (i : Fin Q) : ℝ :=
  lbmHydroEq S ρ u i +
    S.weight i * dx * A * ∑ α : Fin d, ∑ β : Fin d, gradSym α β * S.vel i α * S.vel i β

theorem lksHydroEq_def {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradSym : Fin d → Fin d → ℝ) (dx A : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u gradSym dx A i =
      lbmHydroEq S ρ u i +
        S.weight i * dx * A *
          ∑ α : Fin d, ∑ β : Fin d, gradSym α β * S.vel i α * S.vel i β := rfl

@[simp]
theorem lksHydroEq_zero_grad {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dx A : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u 0 dx A i = lbmHydroEq S ρ u i := by
  simp [lksHydroEq]

@[simp]
theorem lksHydroEq_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradSym : Fin d → Fin d → ℝ) (A : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u gradSym 0 A i = lbmHydroEq S ρ u i := by
  simp [lksHydroEq]

@[simp]
theorem lksHydroEq_zero_param {d Q : ℕ} (S : LatticeStencil d Q) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (gradSym : Fin d → Fin d → ℝ) (dx : ℝ) (i : Fin Q) :
    lksHydroEq S ρ u gradSym dx 0 i = lbmHydroEq S ρ u i := by
  simp [lksHydroEq]

/-- LKS thermal local equilibrium distribution
`g_i^{eq,LKS}(T, u, ∇T, Δx, B) = w_i (T (1 + 3 ⟨c_i, u⟩) + Δx B ⟨c_i, ∇T⟩)`. Note that the
diffusive correction `Δx B ⟨c_i, ∇T⟩` is additive rather than multiplied by `T`, yielding linear
thermal diffusivity. -/
@[expose]
noncomputable def lksThermalEq {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) : ℝ :=
  lbmThermalEq S T u i + S.weight i * dx * B * ⟪S.vel i, gradT⟫_ℝ

theorem lksThermalEq_def {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    lksThermalEq S T u gradT dx B i =
      lbmThermalEq S T u i + S.weight i * dx * B * ⟪S.vel i, gradT⟫_ℝ := rfl

@[simp]
theorem lksThermalEq_zero_grad {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) (i : Fin Q) :
    lksThermalEq S T u 0 dx B i = lbmThermalEq S T u i := by
  simp [lksThermalEq]

@[simp]
theorem lksThermalEq_zero_dx {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (B : ℝ) (i : Fin Q) :
    lksThermalEq S T u gradT 0 B i = lbmThermalEq S T u i := by
  simp [lksThermalEq]

@[simp]
theorem lksThermalEq_zero_param {d Q : ℕ} (S : LatticeStencil d Q) (T : ℝ)
    (u gradT : EuclideanSpace ℝ (Fin d)) (dx : ℝ) (i : Fin Q) :
    lksThermalEq S T u gradT dx 0 i = lbmThermalEq S T u i := by
  simp [lksThermalEq]

/-- LKS kinematic viscosity `ν(Δx, A) = (1 / 6 - 2 / 9 * A) * Δx`. -/
@[expose]
noncomputable def lksKinematicViscosity (dx A : ℝ) : ℝ := (1 / 6 - 2 / 9 * A) * dx

theorem lksKinematicViscosity_def (dx A : ℝ) :
    lksKinematicViscosity dx A = (1 / 6 - 2 / 9 * A) * dx := rfl

@[simp]
theorem lksKinematicViscosity_zero_dx (A : ℝ) : lksKinematicViscosity 0 A = 0 := by
  simp [lksKinematicViscosity]

@[simp]
theorem lksKinematicViscosity_zero_param (dx : ℝ) :
    lksKinematicViscosity dx 0 = (1 / 6) * dx := by
  simp [lksKinematicViscosity]

/-- LKS thermal diffusivity `K(Δx, B) = (1 / 6 - 1 / 3 * B) * Δx`. -/
@[expose]
noncomputable def lksThermalDiffusivity (dx B : ℝ) : ℝ := (1 / 6 - 1 / 3 * B) * dx

theorem lksThermalDiffusivity_def (dx B : ℝ) :
    lksThermalDiffusivity dx B = (1 / 6 - 1 / 3 * B) * dx := rfl

@[simp]
theorem lksThermalDiffusivity_zero_dx (B : ℝ) : lksThermalDiffusivity 0 B = 0 := by
  simp [lksThermalDiffusivity]

@[simp]
theorem lksThermalDiffusivity_zero_param (dx : ℝ) :
    lksThermalDiffusivity dx 0 = (1 / 6) * dx := by
  simp [lksThermalDiffusivity]

end EquilibriaDefs

/-! ### 3. Isotropic Equilibrium Moment Identities and Transport Parameter Relations -/

section MomentIdentities

private lemma inner_eq_sum {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    ⟪v, u⟫_ℝ = ∑ α : Fin d, v α * u α := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_eq_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ α : Fin d, u α * u α := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

section Helpers

variable {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]

private lemma sum_weight_mul_inner (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ = 0 := by
  simp_rw [inner_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul]

private lemma sum_weight_mul_inner_sq (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2 = (1 / 3) * ‖u‖ ^ 2 := by
  have hexp : ∀ i : Fin Q, S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2 =
      ∑ α : Fin d, ∑ β : Fin d, (S.weight i * S.vel i α * S.vel i β) * (u α * u β) := by
    intro i
    rw [sq, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ α : Fin d, (∑ i : Fin Q, ∑ β : Fin d,
      (S.weight i * S.vel i α * S.vel i β) * (u α * u β)) =
      ∑ β : Fin d, (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β) * (u α * u β) := fun α ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hswap, sum_weight_mul_vel_mul_vel]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, norm_sq_eq_sum]

private lemma sum_weight_mul_vel_mul_inner (α : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ = (1 / 3) * u α := by
  simp_rw [inner_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel]
  simp

private lemma sum_weight_mul_vel_mul_inner_sq (α : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ ^ 2 = 0 := by
  have hexp : ∀ i : Fin Q, S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ ^ 2 =
      ∑ γ : Fin d, ∑ η : Fin d,
        (S.weight i * S.vel i α * S.vel i γ * S.vel i η) * (u γ * u η) := by
    intro i
    rw [sq, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun η _ ↦ ?_
  rw [← Finset.sum_mul, sum_weight_mul_vel_three, zero_mul]

private lemma sum_weight_mul_vel_mul_vel_mul_inner (α β : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * ⟪S.vel i, u⟫_ℝ = 0 := by
  simp_rw [inner_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel_three, zero_mul]

private lemma sum_fourth_iso_contraction {M : Fin d → Fin d → ℝ}
    (hM : ∀ γ η : Fin d, M γ η = M η γ) (α β : Fin d) :
    (∑ γ : Fin d, ∑ η : Fin d,
      (((if α = β ∧ γ = η then (1 : ℝ) else 0) + (if α = γ ∧ β = η then 1 else 0) +
          (if α = η ∧ β = γ then 1 else 0)) / 9) * M γ η) =
      ((if α = β then ∑ γ : Fin d, M γ γ else 0) + 2 * M α β) / 9 := by
  have hsplit : ∀ γ η : Fin d,
      (((if α = β ∧ γ = η then (1 : ℝ) else 0) + (if α = γ ∧ β = η then 1 else 0) +
          (if α = η ∧ β = γ then 1 else 0)) / 9) * M γ η =
        ((if α = β ∧ γ = η then (1 : ℝ) else 0) / 9) * M γ η +
        ((if α = γ ∧ β = η then (1 : ℝ) else 0) / 9) * M γ η +
        ((if α = η ∧ β = γ then (1 : ℝ) else 0) / 9) * M γ η := by
    intro γ η; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ γ : Fin d, ∑ η : Fin d,
      ((if α = β ∧ γ = η then (1 : ℝ) else 0) / 9) * M γ η) =
      (if α = β then ∑ γ : Fin d, M γ γ else 0) / 9 := by
    by_cases hab : α = β
    · simp only [hab, true_and, ↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl fun γ _ ↦ by simp [div_eq_mul_inv, mul_comm]
    · simp [hab]
  have h2 : (∑ γ : Fin d, ∑ η : Fin d,
      ((if α = γ ∧ β = η then (1 : ℝ) else 0) / 9) * M γ η) = M α β / 9 := by
    rw [Finset.sum_eq_single α (fun γ _ hne ↦ by simp [hne.symm]) (by simp),
      Finset.sum_eq_single β (fun η _ hne ↦ by simp [hne.symm]) (by simp)]
    simp only [and_self, ↓reduceIte, one_mul, div_eq_mul_inv, mul_comm]
  have h3 : (∑ γ : Fin d, ∑ η : Fin d,
      ((if α = η ∧ β = γ then (1 : ℝ) else 0) / 9) * M γ η) = M α β / 9 := by
    rw [Finset.sum_eq_single β (fun γ _ hne ↦ by simp [hne.symm]) (by simp),
      Finset.sum_eq_single α (fun η _ hne ↦ by simp [hne.symm]) (by simp)]
    simp only [and_self, ↓reduceIte, one_mul, hM β α, div_eq_mul_inv, mul_comm]
  rw [h1, h2, h3]
  ring

private lemma sum_weight_mul_vel_mul_vel_mul_inner_sq (α β : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * ⟪S.vel i, u⟫_ℝ ^ 2 =
      (if α = β then (1 / 9) * ‖u‖ ^ 2 else 0) + (2 / 9) * (u α * u β) := by
  have hexp : ∀ i : Fin Q, S.weight i * S.vel i α * S.vel i β * ⟪S.vel i, u⟫_ℝ ^ 2 =
      ∑ η : Fin d, ∑ ζ : Fin d,
        (S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ) * (u η * u ζ) := by
    intro i
    rw [sq, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ η : Fin d, (∑ i : Fin Q, ∑ ζ : Fin d,
      (S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ) * (u η * u ζ)) =
      ∑ ζ : Fin d,
        (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i η * S.vel i ζ) *
          (u η * u ζ) := fun η ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hswap, sum_weight_mul_vel_four]
  rw [sum_fourth_iso_contraction (fun η ζ ↦ mul_comm (u η) (u ζ)) α β, ← norm_sq_eq_sum]
  by_cases hab : α = β <;> simp [hab] <;> ring

end Helpers

section LBMAndLKSMoments

variable {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]

/-- Zeroth moment of the standard LBM hydrodynamic equilibrium recovers `ρ`. -/
@[simp]
theorem sum_lbmHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, lbmHydroEq S ρ u i = ρ := by
  have hexp : ∀ i : Fin Q, lbmHydroEq S ρ u i =
      S.weight i * ρ + 3 * (S.weight i * ⟪S.vel i, u⟫_ℝ) +
        (9 / 2) * (S.weight i * ⟪S.vel i, u⟫_ℝ ^ 2) -
        ((3 / 2) * ‖u‖ ^ 2) * S.weight i := fun i ↦ by
    rw [lbmHydroEq_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_weight, sum_weight_mul_inner, sum_weight_mul_inner_sq]
  ring

/-- `macroDensity` of the LBM hydrodynamic equilibrium equals `ρ`. -/
@[simp]
theorem macroDensity_lbmHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    macroDensity (lbmHydroEq S ρ u) = ρ :=
  sum_lbmHydroEq S ρ u

/-- First moment of the standard LBM hydrodynamic equilibrium recovers `u_α`. -/
@[simp]
theorem sum_vel_mul_lbmHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * lbmHydroEq S ρ u i = u α := by
  have hexp : ∀ i : Fin Q, S.vel i α * lbmHydroEq S ρ u i =
      (S.weight i * S.vel i α) * (ρ - (3 / 2) * ‖u‖ ^ 2) +
        3 * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ) +
        (9 / 2) * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ ^ 2) := fun i ↦ by
    rw [lbmHydroEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_weight_mul_vel, sum_weight_mul_vel_mul_inner, sum_weight_mul_vel_mul_inner_sq]
  ring

/-- `macroVelocity` of the LBM hydrodynamic equilibrium equals `u`. -/
@[simp]
theorem macroVelocity_lbmHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    macroVelocity S (lbmHydroEq S ρ u) = u := by
  ext α
  simp

/-- Second moment tensor of the standard LBM hydrodynamic equilibrium equals
`(ρ / 3) δ_{αβ} + u_α u_β`. -/
@[simp]
theorem sum_vel_mul_vel_mul_lbmHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ i : Fin Q, S.vel i α * S.vel i β * lbmHydroEq S ρ u i =
      (if α = β then ρ / 3 else 0) + u α * u β := by
  have hexp : ∀ i : Fin Q, S.vel i α * S.vel i β * lbmHydroEq S ρ u i =
      (S.weight i * S.vel i α * S.vel i β) * (ρ - (3 / 2) * ‖u‖ ^ 2) +
        3 * (S.weight i * S.vel i α * S.vel i β * ⟪S.vel i, u⟫_ℝ) +
        (9 / 2) * (S.weight i * S.vel i α * S.vel i β * ⟪S.vel i, u⟫_ℝ ^ 2) := fun i ↦ by
    rw [lbmHydroEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_weight_mul_vel_mul_vel, sum_weight_mul_vel_mul_vel_mul_inner,
    sum_weight_mul_vel_mul_vel_mul_inner_sq]
  by_cases h : α = β <;> simp [h] <;> ring

/-- Zeroth moment of the standard LBM thermal equilibrium recovers `T`. -/
@[simp]
theorem sum_lbmThermalEq (T : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, lbmThermalEq S T u i = T := by
  have hexp : ∀ i : Fin Q, lbmThermalEq S T u i =
      S.weight i * T + 3 * T * (S.weight i * ⟪S.vel i, u⟫_ℝ) := fun i ↦ by
    rw [lbmThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_weight,
    sum_weight_mul_inner]
  ring

/-- `macroTemp` of the LBM thermal equilibrium equals `T`. -/
@[simp]
theorem macroTemp_lbmThermalEq (T : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    macroTemp (lbmThermalEq S T u) = T :=
  sum_lbmThermalEq S T u

/-- First moment of the standard LBM thermal equilibrium equals `T * u_α`. -/
@[simp]
theorem sum_vel_mul_lbmThermalEq (T : ℝ) (u : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * lbmThermalEq S T u i = T * u α := by
  have hexp : ∀ i : Fin Q, S.vel i α * lbmThermalEq S T u i =
      (S.weight i * S.vel i α) * T + 3 * T * (S.weight i * S.vel i α * ⟪S.vel i, u⟫_ℝ) :=
    fun i ↦ by rw [lbmThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_weight_mul_vel, sum_weight_mul_vel_mul_inner]
  ring

/-- Zeroth moment of the LKS hydrodynamic equilibrium equals
`ρ + (1 / 3) * Δx * A * tr(gradSym)`. -/
@[simp]
theorem sum_lksHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradSym : Fin d → Fin d → ℝ) (dx A : ℝ) :
    ∑ i : Fin Q, lksHydroEq S ρ u gradSym dx A i =
      ρ + (1 / 3) * dx * A * ∑ α : Fin d, gradSym α α := by
  have hexp : ∀ i : Fin Q, lksHydroEq S ρ u gradSym dx A i =
      lbmHydroEq S ρ u i +
        dx * A * ∑ α : Fin d, ∑ β : Fin d,
          (S.weight i * S.vel i α * S.vel i β) * gradSym α β := fun i ↦ by
    rw [lksHydroEq_def]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, sum_lbmHydroEq, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hswap : ∀ α : Fin d, (∑ i : Fin Q, ∑ β : Fin d,
      (S.weight i * S.vel i α * S.vel i β) * gradSym α β) =
      ∑ β : Fin d, (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β) * gradSym α β :=
    fun α ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_mul]
  simp_rw [hswap, sum_weight_mul_vel_mul_vel]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- For a trace-free gradient tensor `∑ α, gradSym α α = 0` (in particular
`gradSym = symVelGrad u x` when `spatialDiv u x = 0`), the zeroth LKS hydrodynamic moment equals
`ρ`. -/
theorem sum_lksHydroEq_eq_of_trace_eq_zero {ρ : ℝ} (u : EuclideanSpace ℝ (Fin d))
    {gradSym : Fin d → Fin d → ℝ} (htr : ∑ α : Fin d, gradSym α α = 0) (dx A : ℝ) :
    ∑ i : Fin Q, lksHydroEq S ρ u gradSym dx A i = ρ := by
  simp [htr]

/-- For a divergence-free velocity field `spatialDiv u x = 0`, the zeroth LKS hydrodynamic moment
with `symVelGrad u x` equals `ρ`. -/
theorem sum_lksHydroEq_symVelGrad_eq_of_spatialDiv_eq_zero (ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hdiv : spatialDiv u x = 0) (dx A : ℝ) :
    ∑ i : Fin Q, lksHydroEq S ρ (u x) (symVelGrad u x) dx A i = ρ :=
  sum_lksHydroEq_eq_of_trace_eq_zero S (u x)
    (by rw [sum_symVelGrad_diag, hdiv, mul_zero]) dx A

/-- First moment of the LKS hydrodynamic equilibrium recovers `u_α` independently of `gradSym`,
`Δx`, and `A`. -/
@[simp]
theorem sum_vel_mul_lksHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradSym : Fin d → Fin d → ℝ) (dx A : ℝ) (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * lksHydroEq S ρ u gradSym dx A i = u α := by
  have hexp : ∀ i : Fin Q, S.vel i α * lksHydroEq S ρ u gradSym dx A i =
      S.vel i α * lbmHydroEq S ρ u i +
        dx * A * ∑ γ : Fin d, ∑ η : Fin d,
          (S.weight i * S.vel i α * S.vel i γ * S.vel i η) * gradSym γ η := fun i ↦ by
    rw [lksHydroEq_def, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, sum_vel_mul_lbmHydroEq, ← Finset.mul_sum]
  have hzero : (∑ i : Fin Q, ∑ γ : Fin d, ∑ η : Fin d,
      (S.weight i * S.vel i α * S.vel i γ * S.vel i η) * gradSym γ η) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [← Finset.sum_mul, sum_weight_mul_vel_three, zero_mul]
  rw [hzero, mul_zero, add_zero]

/-- `macroVelocity` of the LKS hydrodynamic equilibrium equals `u`. -/
@[simp]
theorem macroVelocity_lksHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (gradSym : Fin d → Fin d → ℝ) (dx A : ℝ) :
    macroVelocity S (lksHydroEq S ρ u gradSym dx A) = u := by
  ext α
  simp

/-- Second moment tensor of the LKS hydrodynamic equilibrium for a symmetric tensor `gradSym`
equals `(ρ / 3) δ_{αβ} + u_α u_β + (1 / 9) Δx A (tr(gradSym) δ_{αβ} + 2 gradSym_{αβ})`. -/
theorem sum_vel_mul_vel_mul_lksHydroEq (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {gradSym : Fin d → Fin d → ℝ} (hSym : ∀ γ η : Fin d, gradSym γ η = gradSym η γ)
    (dx A : ℝ) (α β : Fin d) :
    ∑ i : Fin Q, S.vel i α * S.vel i β * lksHydroEq S ρ u gradSym dx A i =
      (if α = β then ρ / 3 else 0) + u α * u β +
        (1 / 9) * dx * A * ((if α = β then ∑ γ : Fin d, gradSym γ γ else 0) + 2 * gradSym α β) := by
  have hexp : ∀ i : Fin Q, S.vel i α * S.vel i β * lksHydroEq S ρ u gradSym dx A i =
      S.vel i α * S.vel i β * lbmHydroEq S ρ u i +
        dx * A * ∑ γ : Fin d, ∑ η : Fin d,
          (S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η) * gradSym γ η := by
    intro i
    rw [lksHydroEq_def, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, sum_vel_mul_vel_mul_lbmHydroEq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ γ : Fin d, (∑ i : Fin Q, ∑ η : Fin d,
      (S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η) * gradSym γ η) =
      ∑ η : Fin d,
        (∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β * S.vel i γ * S.vel i η) *
          gradSym γ η := fun γ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_mul]
  simp_rw [hswap, sum_weight_mul_vel_four]
  rw [sum_fourth_iso_contraction hSym α β]
  ring

/-- Zeroth moment of the LKS thermal equilibrium recovers `T`. -/
@[simp]
theorem sum_lksThermalEq (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) :
    ∑ i : Fin Q, lksThermalEq S T u gradT dx B i = T := by
  have hexp : ∀ i : Fin Q, lksThermalEq S T u gradT dx B i =
      lbmThermalEq S T u i + dx * B * (S.weight i * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [lksThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lbmThermalEq,
    sum_weight_mul_inner]
  ring

/-- `macroTemp` of the LKS thermal equilibrium equals `T`. -/
@[simp]
theorem macroTemp_lksThermalEq (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ) :
    macroTemp (lksThermalEq S T u gradT dx B) = T :=
  sum_lksThermalEq S T u gradT dx B

/-- First moment of the LKS thermal equilibrium equals `T * u_α + (1 / 3) * Δx * B * gradT_α`. -/
@[simp]
theorem sum_vel_mul_lksThermalEq (T : ℝ) (u gradT : EuclideanSpace ℝ (Fin d)) (dx B : ℝ)
    (α : Fin d) :
    ∑ i : Fin Q, S.vel i α * lksThermalEq S T u gradT dx B i =
      T * u α + (1 / 3) * dx * B * gradT α := by
  have hexp : ∀ i : Fin Q, S.vel i α * lksThermalEq S T u gradT dx B i =
      S.vel i α * lbmThermalEq S T u i +
        dx * B * (S.weight i * S.vel i α * ⟪S.vel i, gradT⟫_ℝ) := fun i ↦ by
    rw [lksThermalEq_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vel_mul_lbmThermalEq,
    sum_weight_mul_vel_mul_inner]
  ring

end LBMAndLKSMoments

end MomentIdentities

section TransportParams

/-- For positive lattice spacing `0 < Δx`, the LKS kinematic viscosity `ν(Δx, A)` is strictly
positive if and only if `A < 3 / 4`. -/
theorem lksKinematicViscosity_pos_iff {dx : ℝ} (hdx : 0 < dx) (A : ℝ) :
    0 < lksKinematicViscosity dx A ↔ A < 3 / 4 := by
  rw [lksKinematicViscosity_def, mul_pos_iff_of_pos_right hdx]
  constructor <;> intro h <;> linarith

/-- For positive lattice spacing `0 < Δx`, the LKS thermal diffusivity `K(Δx, B)` is strictly
positive if and only if `B < 1 / 2`. -/
theorem lksThermalDiffusivity_pos_iff {dx : ℝ} (hdx : 0 < dx) (B : ℝ) :
    0 < lksThermalDiffusivity dx B ↔ B < 1 / 2 := by
  rw [lksThermalDiffusivity_def, mul_pos_iff_of_pos_right hdx]
  constructor <;> intro h <;> linarith

/-- For nonzero lattice spacing `Δx ≠ 0`, `ν = (1 / 6 - 2 / 9 * A) * Δx` uniquely inverts as
`A = 3 / 4 - 9 * ν / (2 * Δx)`. -/
theorem lksKinematicViscosity_eq_iff {dx : ℝ} (hdx : dx ≠ 0) (A ν : ℝ) :
    lksKinematicViscosity dx A = ν ↔ A = 3 / 4 - 9 * ν / (2 * dx) := by
  rw [lksKinematicViscosity_def]
  constructor <;> intro h
  · field_simp [hdx]
    linarith
  · rw [h]
    field_simp [hdx]
    ring

/-- For nonzero lattice spacing `Δx ≠ 0`, `K = (1 / 6 - 1 / 3 * B) * Δx` uniquely inverts as
`B = 1 / 2 - 3 * K / Δx`. -/
theorem lksThermalDiffusivity_eq_iff {dx : ℝ} (hdx : dx ≠ 0) (B K : ℝ) :
    lksThermalDiffusivity dx B = K ↔ B = 1 / 2 - 3 * K / dx := by
  rw [lksThermalDiffusivity_def]
  constructor <;> intro h
  · field_simp [hdx]
    linarith
  · rw [h]
    field_simp [hdx]
    ring

end TransportParams

end PaperLib.NumericalAnalysis.LatticeBoltzmann

end
