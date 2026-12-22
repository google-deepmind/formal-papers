module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Incompressible Fluid Equations, Leray–Helmholtz Orthogonality, and Weak–Strong Stability

This module develops coordinate-free differential operators, classical incompressibility predicates,
convective trilinear skew-symmetry, Leray–Helmholtz $L^2$ orthogonality, Serrin–Leray
relative-energy Grönwall stability, and stationary planar shear-flow solutions and non-solenoidal
witnesses for the incompressible Euler and Navier–Stokes equations on real inner product spaces,
building on `TauCeti.IsSolenoidalOn`.

## Main declarations

* `TauCeti.PDE.pointwiseDiv`: pointwise divergence $\mathrm{div}\,u(x) = \mathrm{tr}(D u(x))$ of a
  vector field on a real inner product space.
* `TauCeti.PDE.directionalConvection`: directional convection $(u \cdot \nabla) v(x) = D v(x)(u(x))$
  of a vector field $v$ along $u$.
* `TauCeti.PDE.IsClassicalDivergenceFreeOn`: differentiability and vanishing pointwise divergence on
  a subset $\Omega \subseteq E$.
* `TauCeti.PDE.convectiveTrilinear`: the convective trilinear form
  $b_\Omega(u, v, w) = \int_\Omega \langle (u \cdot \nabla) v(x), w(x) \rangle \, d\mu(x)$.
* `TauCeti.PDE.IsClassicalNavierStokesOn`: classical solutions $(u, p)$ of the incompressible
  Navier–Stokes (or Euler when $\nu = 0$) equations on $I \times \Omega$.
* `TauCeti.PDE.IsClassicalDivergenceFreeOn.isSolenoidalOn`: classical–weak solenoidal
  compatibility for $C^1$ vector fields against additive Haar measures.
* `TauCeti.IsSolenoidalOn.setIntegral_inner_gradient_eq_zero`,
  `TauCeti.IsSolenoidalOn.setIntegral_norm_add_gradient_sq`: Leray–Helmholtz $L^2$
  orthogonality and Pythagorean norm-square decomposition on $\Omega$.
* `TauCeti.IsSolenoidalOn.convectiveTrilinear_add_swap_eq_zero`,
  `TauCeti.IsSolenoidalOn.convectiveTrilinear_self_eq_zero`: skew-symmetry and
  alternating vanishing of the convective trilinear form on smooth compactly supported fields.
* `TauCeti.IsSolenoidalOn.convectiveTrilinear_add_right_self`,
  `TauCeti.PDE.abs_convectiveTrilinear_self_le_of_isOpen`: convective difference cancellation and
  operator-norm strain bound for weak–strong energy estimates.
* `TauCeti.PDE.relative_energy_le_mul_exp_of_gronwall`,
  `TauCeti.PDE.relative_energy_eq_zero_of_gronwall`: Serrin–Leray relative-energy Grönwall
  stability and weak–strong uniqueness.
* `TauCeti.PDE.planarShearVelocity`: stationary planar shear velocity $(x_0, x_1) \mapsto
  (\psi(x_1), 0)$ on $\mathbb{R}^2$, solving stationary Euler for every smooth profile $\psi$ and
  stationary Navier–Stokes for Couette shear $\psi = \mathrm{id}$, contrasted with the
  non-solenoidal radial dilation $\mathrm{id}_{\mathbb{R}^2}$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace Laplacian _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### Differential operators, solenoidal vector fields, and classical fluid systems -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise divergence $\mathrm{div}\,u(x) = \mathrm{tr}(D u(x))$ of a vector field $u : E \to E$
at $x \in E$. -/
def pointwiseDiv (u : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E)

/-- Evaluation formula for the pointwise divergence $\mathrm{div}\,u(x) = \mathrm{tr}(D u(x))$. -/
@[simp, grind =]
theorem pointwiseDiv_apply (u : E → E) (x : E) :
    pointwiseDiv u x = LinearMap.trace ℝ E (fderiv ℝ u x : E →ₗ[ℝ] E) := rfl

/-- Compatibility alias for `pointwiseDiv_apply`. -/
alias pointwiseDiv_def := pointwiseDiv_apply

/-- The zero vector field has vanishing pointwise divergence at every point $x \in E$. -/
theorem pointwiseDiv_zero (x : E) : pointwiseDiv (0 : E → E) x = 0 := by
  simp

/-- Every constant vector field has vanishing pointwise divergence at every point $x \in E$. -/
theorem pointwiseDiv_const (c x : E) : pointwiseDiv (fun _ : E ↦ c) x = 0 := by
  simp

/-- Directional convection $(u \cdot \nabla) v(x) = D v(x)(u(x))$ of a vector field $v : E \to E$
along $u : E \to E$ at $x \in E$. -/
def directionalConvection (u v : E → E) (x : E) : E :=
  fderiv ℝ v x (u x)

/-- Evaluation formula for the directional convection $(u \cdot \nabla) v(x) = D v(x)(u(x))$. -/
@[simp, grind =]
theorem directionalConvection_apply (u v : E → E) (x : E) :
    directionalConvection u v x = fderiv ℝ v x (u x) := rfl

/-- Directional convection along the zero vector field vanishes identically. -/
theorem directionalConvection_zero_left (v : E → E) (x : E) :
    directionalConvection 0 v x = 0 := by
  simp

/-- Directional convection of the zero vector field vanishes identically. -/
theorem directionalConvection_zero_right (u : E → E) (x : E) :
    directionalConvection u 0 x = 0 := by
  simp

/-- Directional convection of a constant vector field vanishes identically. -/
theorem directionalConvection_const_right (u : E → E) (c x : E) :
    directionalConvection u (fun _ : E ↦ c) x = 0 := by
  simp

/-- A vector field $u : E \to E$ is classically divergence-free on $\Omega \subseteq E$ if $u$ is
Fréchet differentiable on $\Omega$ and its pointwise divergence vanishes at every $x \in \Omega$. -/
def IsClassicalDivergenceFreeOn (Ω : Set E) (u : E → E) : Prop :=
  DifferentiableOn ℝ u Ω ∧ ∀ x ∈ Ω, pointwiseDiv u x = 0

/-- Characterization of classical divergence-freeness on $\Omega \subseteq E$ as Fréchet
differentiability together with vanishing pointwise divergence on $\Omega$. -/
@[grind =]
theorem isClassicalDivergenceFreeOn_iff {Ω : Set E} {u : E → E} :
    IsClassicalDivergenceFreeOn Ω u ↔
      DifferentiableOn ℝ u Ω ∧ ∀ x ∈ Ω, pointwiseDiv u x = 0 := Iff.rfl

/-- A classically divergence-free vector field on $\Omega$ is Fréchet differentiable on
$\Omega$. -/
theorem IsClassicalDivergenceFreeOn.differentiableOn {Ω : Set E} {u : E → E}
    (hu : IsClassicalDivergenceFreeOn Ω u) : DifferentiableOn ℝ u Ω := hu.1

/-- A classically divergence-free vector field on $\Omega$ has vanishing pointwise divergence at
every $x \in \Omega$. -/
theorem IsClassicalDivergenceFreeOn.pointwiseDiv_eq_zero {Ω : Set E} {u : E → E}
    (hu : IsClassicalDivergenceFreeOn Ω u) {x : E} (hx : x ∈ Ω) :
    pointwiseDiv u x = 0 := hu.2 x hx

/-- Domain monotonicity for classically divergence-free vector fields. -/
theorem IsClassicalDivergenceFreeOn.mono {Ω₁ Ω₂ : Set E} {u : E → E}
    (hu : IsClassicalDivergenceFreeOn Ω₂ u) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalDivergenceFreeOn Ω₁ u :=
  ⟨hu.1.mono hsub, fun x hx ↦ hu.2 x (hsub hx)⟩

/-- The zero vector field is classically divergence-free on any subset $\Omega \subseteq E$. -/
theorem isClassicalDivergenceFreeOn_zero (Ω : Set E) :
    IsClassicalDivergenceFreeOn Ω (0 : E → E) :=
  ⟨differentiableOn_const 0, fun x _ ↦ pointwiseDiv_zero x⟩

/-- Every constant vector field is classically divergence-free on any set $\Omega \subseteq E$. -/
theorem isClassicalDivergenceFreeOn_const (Ω : Set E) (c : E) :
    IsClassicalDivergenceFreeOn Ω (fun _ : E ↦ c) :=
  ⟨differentiableOn_const c, fun x _ ↦ pointwiseDiv_const c x⟩

/-- The convective trilinear form
$b_\Omega(u, v, w) = \int_\Omega \langle (u \cdot \nabla) v(x), w(x) \rangle \, d\mu(x)$ on a set
$\Omega \subseteq E$. -/
def convectiveTrilinear [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (u v w : E → E) : ℝ :=
  ∫ x in Ω, ⟪directionalConvection u v x, w x⟫_ℝ ∂μ

/-- Evaluation formula for the convective trilinear form
$b_\Omega(u, v, w) = \int_\Omega \langle (u \cdot \nabla) v(x), w(x) \rangle \, d\mu(x)$. -/
@[simp, grind =]
theorem convectiveTrilinear_apply [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (u v w : E → E) :
    convectiveTrilinear μ Ω u v w = ∫ x in Ω, ⟪directionalConvection u v x, w x⟫_ℝ ∂μ := rfl

/-- The convective trilinear form vanishes when its first argument is the zero vector field. -/
theorem convectiveTrilinear_zero_left [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (v w : E → E) :
    convectiveTrilinear μ Ω 0 v w = 0 := by
  simp

/-- The convective trilinear form vanishes when its second argument is the zero vector field. -/
theorem convectiveTrilinear_zero_middle [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (u w : E → E) :
    convectiveTrilinear μ Ω u 0 w = 0 := by
  simp

/-- The convective trilinear form vanishes when its third argument is the zero vector field. -/
theorem convectiveTrilinear_zero_right [MeasurableSpace E]
    (μ : Measure E) (Ω : Set E) (u v : E → E) :
    convectiveTrilinear μ Ω u v 0 = 0 := by
  simp

/-- Classical solutions $(u, p)$ of the incompressible Navier–Stokes equations (and incompressible
Euler equations when $\nu = 0$) with viscosity $\nu \in \mathbb{R}$ and body force
$f : \mathbb{R} \times E \to E$ on $I \times \Omega \subseteq \mathbb{R} \times E$. -/
def IsClassicalNavierStokesOn [FiniteDimensional ℝ E]
    (ν : ℝ) (f : ℝ × E → E) (I : Set ℝ) (Ω : Set E) (u : ℝ × E → E) (p : ℝ × E → ℝ) : Prop :=
  ∀ t ∈ I,
    ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
    IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
    DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
    ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
      deriv (fun s ↦ u (s, x)) t +
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
        ν • Δ (fun y ↦ u (t, y)) x +
        ∇ (fun y ↦ p (t, y)) x = f (t, x)

/-- Unfolding characterization of classical incompressible Navier–Stokes (or Euler) solutions on
$I \times \Omega \subseteq \mathbb{R} \times E$. -/
@[grind =]
theorem isClassicalNavierStokesOn_iff [FiniteDimensional ℝ E]
    {ν : ℝ} {f : ℝ × E → E} {I : Set ℝ} {Ω : Set E} {u : ℝ × E → E} {p : ℝ × E → ℝ} :
    IsClassicalNavierStokesOn ν f I Ω u p ↔
      ∀ t ∈ I,
        ContDiffOn ℝ 2 (fun x ↦ u (t, x)) Ω ∧
        IsClassicalDivergenceFreeOn Ω (fun x ↦ u (t, x)) ∧
        DifferentiableOn ℝ (fun x ↦ p (t, x)) Ω ∧
        ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ u (s, x)) t ∧
          deriv (fun s ↦ u (s, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            ν • Δ (fun y ↦ u (t, y)) x +
            ∇ (fun y ↦ p (t, y)) x = f (t, x) := Iff.rfl

end Operators

/-! ### Classical–weak compatibility, Leray–Helmholtz orthogonality, and convective skew-symmetry -/

section HelmholtzAndConvection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Every vector field of class $C^1$ on an open set $\Omega$ that is classically divergence-free
on $\Omega$ is weakly solenoidal on $\Omega$ with respect to any additive Haar measure. -/
theorem IsClassicalDivergenceFreeOn.isSolenoidalOn [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → E}
    (hu : ContDiffOn ℝ 1 u Ω) (hdiv : IsClassicalDivergenceFreeOn Ω u) :
    TauCeti.IsSolenoidalOn μ Ω u :=
  hu.isSolenoidalOn_iff.mpr fun _ hx ↦ hdiv.pointwiseDiv_eq_zero hx

/-- **Leray–Helmholtz orthogonality on $\Omega$.** A weakly solenoidal vector field on $\Omega$
is $L^2(\Omega, \mu)$-orthogonal to the gradient of every scalar test function
$\varphi \in \mathcal{D}(\Omega, \mathbb{R})$. -/
theorem _root_.TauCeti.IsSolenoidalOn.setIntegral_inner_gradient_eq_zero
    {μ : Measure E} {Ω : Opens E} {u : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient u φ.tsupport_subset]
  exact (TauCeti.isSolenoidalOn_iff.mp hdiv).2 φ

/-- **Leray–Helmholtz Pythagorean identity on $\Omega$.** If $u$ is weakly solenoidal and
square-integrable on $\Omega$ against a measure $\mu$ finite on compacts, then for every scalar test
function $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$ the squared norms $\|u\|^2$,
$\|\nabla \varphi\|^2$, and $\|u + \nabla \varphi\|^2$ are integrable on $\Omega$ and
$\int_\Omega \|u + \nabla \varphi\|^2 \, d\mu = \int_\Omega \|u\|^2 \, d\mu +
\int_\Omega \|\nabla \varphi\|^2 \, d\mu$. -/
theorem _root_.TauCeti.IsSolenoidalOn.integrableOn_norm_sq_and_pythagorean
    [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E}
    {u : E → E} (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (hu : MemLp u 2 (μ.restrict Ω))
    (φ : 𝓓(Ω, ℝ)) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω μ ∧
    IntegrableOn (fun x ↦ ‖∇ (φ : E → ℝ) x‖ ^ 2) Ω μ ∧
    IntegrableOn (fun x ↦ ‖u x + ∇ (φ : E → ℝ) x‖ ^ 2) Ω μ ∧
    ∫ x in (Ω : Set E), ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 ∧
    ∫ x in (Ω : Set E), ‖u x + ∇ (φ : E → ℝ) x‖ ^ 2 ∂μ =
      (∫ x in (Ω : Set E), ‖u x‖ ^ 2 ∂μ) + ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ := by
  have hgrad_lp : MemLp (fun x ↦ ∇ (φ : E → ℝ) x) 2 (μ.restrict Ω) :=
    (φ.hasCompactSupport.memLp_gradient (φ.contDiff.of_le (by simp))).restrict Ω
  have hu_sq : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω μ := hu.integrable_norm_pow (by norm_num)
  have hgrad_sq : IntegrableOn (fun x ↦ ‖∇ (φ : E → ℝ) x‖ ^ 2) Ω μ :=
    hgrad_lp.integrable_norm_pow (by norm_num)
  have hsum_sq : IntegrableOn (fun x ↦ ‖u x + ∇ (φ : E → ℝ) x‖ ^ 2) Ω μ :=
    (hu.add hgrad_lp).integrable_norm_pow (by norm_num)
  have hinner_int : IntegrableOn (fun x ↦ ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ) Ω μ :=
    hu.integrable_inner hgrad_lp
  have horth : ∫ x in (Ω : Set E), ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 :=
    hdiv.setIntegral_inner_gradient_eq_zero φ
  refine ⟨hu_sq, hgrad_sq, hsum_sq, horth, ?_⟩
  have h1 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2 + 2 * ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ) Ω μ :=
    hu_sq.add (hinner_int.const_mul 2)
  calc ∫ x in (Ω : Set E), ‖u x + ∇ (φ : E → ℝ) x‖ ^ 2 ∂μ
      = ∫ x in (Ω : Set E),
          (‖u x‖ ^ 2 + 2 * ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ) + ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ := by
        simp_rw [norm_add_sq_real]
    _ = (∫ x in (Ω : Set E), ‖u x‖ ^ 2 + 2 * ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
          ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ :=
        integral_add h1 hgrad_sq
    _ = (∫ x in (Ω : Set E), ‖u x‖ ^ 2 ∂μ) +
          2 * (∫ x in (Ω : Set E), ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) +
          ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ := by
        rw [integral_add hu_sq (hinner_int.const_mul 2), integral_const_mul]
    _ = (∫ x in (Ω : Set E), ‖u x‖ ^ 2 ∂μ) + ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ := by
        rw [horth, mul_zero, add_zero]

/-- **Leray–Helmholtz Pythagorean identity** (direct equation form). -/
theorem _root_.TauCeti.IsSolenoidalOn.setIntegral_norm_add_gradient_sq [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {u : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (hu : MemLp u 2 (μ.restrict Ω)) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), ‖u x + ∇ (φ : E → ℝ) x‖ ^ 2 ∂μ =
      (∫ x in (Ω : Set E), ‖u x‖ ^ 2 ∂μ) + ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂μ :=
  (hdiv.integrableOn_norm_sq_and_pythagorean hu φ).2.2.2.2

/-- If $u$ is locally integrable on $\Omega$, $v$ is of class $C^1$ on $\Omega$, and
$w \in \mathcal{D}(\Omega, E)$ is a test vector field, then the convective integrand
$x \mapsto \langle (u \cdot \nabla) v(x), w(x) \rangle$ is integrable on $\Omega$. -/
theorem integrableOn_inner_directionalConvection_of_locallyIntegrableOn [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u v : E → E}
    (hu : LocallyIntegrableOn u Ω μ) (hv : ContDiffOn ℝ 1 v Ω) (w : 𝓓(Ω, E)) :
    IntegrableOn (fun x ↦ ⟪directionalConvection u v x, w x⟫_ℝ) Ω μ := by
  set b := stdOrthonormalBasis ℝ E
  set K := tsupport (w : E → E)
  have hK : IsCompact K := w.hasCompactSupport.isCompact
  have hKΩ : K ⊆ Ω := w.tsupport_subset
  have hDv_cont : ContinuousOn (fderiv ℝ v) Ω := hv.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have huK : IntegrableOn u K μ := (hu.mono_set hKΩ).integrableOn_isCompact hK
  have hterm : ∀ i, IntegrableOn (fun x ↦ ⟪b i, u x⟫_ℝ * ⟪fderiv ℝ v x (b i), w x⟫_ℝ) K μ := by
    intro i
    have hc : ContinuousOn (fun x ↦ ⟪fderiv ℝ v x (b i), w x⟫_ℝ) K :=
      ((hDv_cont.mono hKΩ).clm_apply continuousOn_const).inner (w.continuous.continuousOn.mono hKΩ)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    have hui : IntegrableOn (fun x ↦ ⟪b i, u x⟫_ℝ) K μ := (innerSL ℝ (b i)).integrable_comp huK
    refine Integrable.mono' (hui.norm.const_mul C)
      (hui.aestronglyMeasurable.mul (hc.aestronglyMeasurable hK.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  have honK : IntegrableOn (fun x ↦ ⟪directionalConvection u v x, w x⟫_ℝ) K μ := by
    refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦ hterm i)
      (fun x _ ↦ ?_) hK.measurableSet
    rw [directionalConvection_apply]
    conv_rhs => rw [← b.sum_repr (u x), map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [b.repr_apply_apply, map_smul, real_inner_smul_left, real_inner_comm (u x)]
  have hsupp : Function.support (fun x ↦ ⟪directionalConvection u v x, w x⟫_ℝ) ⊆ K := by
    intro x hx
    by_contra hxK
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK])
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp honK).integrableOn

/-- Integrability of the convective integrand $\langle (u \cdot \nabla) v, w \rangle$ for a weakly
solenoidal field $u$, a $C^1$ vector field $v$ on $\Omega$, and a test vector field
$w \in \mathcal{D}(\Omega, E)$. -/
theorem _root_.TauCeti.IsSolenoidalOn.integrableOn_inner_directionalConvection
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u v : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (hv : ContDiffOn ℝ 1 v Ω) (w : 𝓓(Ω, E)) :
    IntegrableOn (fun x ↦ ⟪directionalConvection u v x, w x⟫_ℝ) Ω μ :=
  integrableOn_inner_directionalConvection_of_locallyIntegrableOn
    (TauCeti.isSolenoidalOn_iff.mp hdiv).1 hv w

/-- Integrability of the convective integrand $\langle (u \cdot \nabla) v, w \rangle$ for a weakly
solenoidal field $u$ and test vector fields $v, w \in \mathcal{D}(\Omega, E)$. -/
theorem _root_.TauCeti.IsSolenoidalOn.integrableOn_inner_directionalConvection_testFunction
    [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} {u : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (v w : 𝓓(Ω, E)) :
    IntegrableOn (fun x ↦ ⟪directionalConvection u v x, w x⟫_ℝ) Ω μ :=
  hdiv.integrableOn_inner_directionalConvection ((v.contDiff.of_le (by simp)).contDiffOn) w

/-- **Convective trilinear skew-symmetry.** If $u$ is weakly solenoidal on $\Omega$, then
$b_\Omega(u, v, w) + b_\Omega(u, w, v) = 0$ for all smooth compactly supported vector fields
$v, w \in \mathcal{D}(\Omega, E)$. -/
theorem _root_.TauCeti.IsSolenoidalOn.convectiveTrilinear_add_swap_eq_zero [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (v w : 𝓓(Ω, E)) :
    convectiveTrilinear μ Ω u v w + convectiveTrilinear μ Ω u w v = 0 := by
  have hint1 := hdiv.integrableOn_inner_directionalConvection_testFunction v w
  have hint2 := hdiv.integrableOn_inner_directionalConvection_testFunction w v
  have hψ_cd : ContDiff ℝ ∞ (fun x ↦ ⟪(v : E → E) x, (w : E → E) x⟫_ℝ) :=
    v.contDiff.inner ℝ w.contDiff
  have hψ_supp :
      Function.support (fun x ↦ ⟪(v : E → E) x, (w : E → E) x⟫_ℝ) ⊆ tsupport (v : E → E) := by
    intro x hx
    by_contra hxv
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hxv])
  have hψ_cs : HasCompactSupport (fun x ↦ ⟪(v : E → E) x, (w : E → E) x⟫_ℝ) :=
    HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport.isCompact hψ_supp
  have hψ_tsupp : tsupport (fun x ↦ ⟪(v : E → E) x, (w : E → E) x⟫_ℝ) ⊆ Ω :=
    (closure_minimal hψ_supp (isClosed_tsupport _)).trans v.tsupport_subset
  let ψ : 𝓓(Ω, ℝ) := ⟨fun x ↦ ⟪(v : E → E) x, (w : E → E) x⟫_ℝ, hψ_cd, hψ_cs, hψ_tsupp⟩
  have hgrad_eq : ∀ x, ⟪u x, ∇ (ψ : E → ℝ) x⟫_ℝ =
      ⟪directionalConvection u v x, w x⟫_ℝ + ⟪directionalConvection u w x, v x⟫_ℝ := by
    intro x
    have hvx : DifferentiableAt ℝ (v : E → E) x := v.contDiff.differentiable (by simp) x
    have hwx : DifferentiableAt ℝ (w : E → E) x := w.contDiff.differentiable (by simp) x
    rw [real_inner_comm, inner_gradient_left]
    change fderiv ℝ (fun y ↦ ⟪(v : E → E) y, (w : E → E) y⟫_ℝ) x (u x) = _
    rw [fderiv_inner_apply ℝ hvx hwx, real_inner_comm (v x), add_comm, directionalConvection_apply,
      directionalConvection_apply]
  rw [convectiveTrilinear_apply, convectiveTrilinear_apply, ← integral_add hint1 hint2]
  have hset_sum : ∫ x in (Ω : Set E),
      (⟪directionalConvection u v x, w x⟫_ℝ + ⟪directionalConvection u w x, v x⟫_ℝ) ∂μ =
      ∫ x, ⟪u x, ∇ (ψ : E → ℝ) x⟫_ℝ ∂μ := by
    simp_rw [← hgrad_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hgrad_eq, w.zero_on_compl hx, v.zero_on_compl hx]
    simp
  rw [hset_sum]
  exact (TauCeti.isSolenoidalOn_iff.mp hdiv).2 ψ

/-- **Self-advection vanishing.** If $u$ is weakly solenoidal on $\Omega$, then
$b_\Omega(u, v, v) = 0$ for every test vector field $v \in \mathcal{D}(\Omega, E)$. -/
theorem _root_.TauCeti.IsSolenoidalOn.convectiveTrilinear_self_eq_zero [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (v : 𝓓(Ω, E)) :
    convectiveTrilinear μ Ω u v v = 0 := by
  have h := hdiv.convectiveTrilinear_add_swap_eq_zero v v
  linarith

end HelmholtzAndConvection

/-! ### Convective difference, strain bound, Serrin–Leray Grönwall stability, and shear flows -/

section StabilityAndWitnesses

/-- **Convective difference cancellation.** If $u$ is weakly solenoidal on $\Omega$, $v$ is of
class $C^1$ on $\Omega$, and $w \in \mathcal{D}(\Omega, E)$, then
$b_\Omega(u, v + w, w) = b_\Omega(u, v, w)$. -/
theorem _root_.TauCeti.IsSolenoidalOn.convectiveTrilinear_add_right_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} {u v : E → E}
    (hdiv : TauCeti.IsSolenoidalOn μ Ω u) (hv : ContDiffOn ℝ 1 v Ω) (w : 𝓓(Ω, E)) :
    convectiveTrilinear μ Ω u (fun x ↦ v x + w x) w = convectiveTrilinear μ Ω u v w := by
  have hint_v := hdiv.integrableOn_inner_directionalConvection hv w
  have hint_w := hdiv.integrableOn_inner_directionalConvection_testFunction w w
  have hself : ∫ x in (Ω : Set E), ⟪directionalConvection u (w : E → E) x, w x⟫_ℝ ∂μ = 0 := by
    simpa [convectiveTrilinear_apply] using hdiv.convectiveTrilinear_self_eq_zero w
  rw [convectiveTrilinear_apply, convectiveTrilinear_apply]
  have hcongr : ∫ x in (Ω : Set E), ⟪directionalConvection u (fun y ↦ v y + w y) x, w x⟫_ℝ ∂μ =
      ∫ x in (Ω : Set E),
        (⟪directionalConvection u v x, w x⟫_ℝ + ⟪directionalConvection u w x, w x⟫_ℝ) ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hvx : DifferentiableAt ℝ v x :=
      (hv.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hwx : DifferentiableAt ℝ (w : E → E) x := w.contDiff.differentiable (by simp) x
    simp only [directionalConvection_apply]
    rw [fderiv_fun_add hvx hwx, add_apply, inner_add_left]
  rw [hcongr, integral_add hint_v hint_w, hself, add_zero]

/-- **Convective strain bound on a measurable set.** If $\|D v(x)\| \le M$ on $\Omega$ and
$w \in L^2(\Omega, \mu)$, then $|b_\Omega(w, v, w)| \le M \int_\Omega \|w(x)\|^2 \, d\mu(x)$. -/
theorem abs_convectiveTrilinear_self_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω) {v w : E → E} {M : ℝ}
    (hDv : ∀ x ∈ Ω, ‖fderiv ℝ v x‖ ≤ M) (hw : MemLp w 2 (μ.restrict Ω)) :
    |convectiveTrilinear μ Ω w v w| ≤ M * ∫ x in Ω, ‖w x‖ ^ 2 ∂μ := by
  have hw_sq : IntegrableOn (fun x ↦ ‖w x‖ ^ 2) Ω μ := hw.integrable_norm_pow (by norm_num)
  rw [convectiveTrilinear_apply, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw_sq.const_mul M) ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [Real.norm_eq_abs, directionalConvection_apply]
  calc |⟪fderiv ℝ v x (w x), w x⟫_ℝ|
      ≤ ‖fderiv ℝ v x (w x)‖ * ‖w x‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖fderiv ℝ v x‖ * ‖w x‖) * ‖w x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ v x‖ * ‖w x‖ ^ 2 := by ring
    _ ≤ M * ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right (hDv x hx) (sq_nonneg _)

/-- **Convective strain bound on an open domain (via `fderivWithin`).** For an open set
$\Omega \subseteq E$, a vector field $v$ with $\|D_{\Omega} v(x)\| \le M$ on $\Omega$, and
$w \in L^2(\Omega, \mu)$, one has $|b_\Omega(w, v, w)| \le M \int_\Omega \|w(x)\|^2 \, d\mu(x)$. -/
theorem abs_convectiveTrilinear_self_le_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Set E} (hΩ : IsOpen Ω) {v w : E → E} {M : ℝ}
    (hDv : ∀ x ∈ Ω, ‖fderivWithin ℝ v Ω x‖ ≤ M)
    (hw : MemLp w 2 (μ.restrict Ω)) :
    |convectiveTrilinear μ Ω w v w| ≤ M * ∫ x in Ω, ‖w x‖ ^ 2 ∂μ :=
  abs_convectiveTrilinear_self_le hΩ.measurableSet
    (fun x hx ↦ by rw [← fderivWithin_of_isOpen hΩ hx]; exact hDv x hx) hw

/-- **Convective strain bound for a field with bounded `HasFDerivWithinAt` on an open domain.**
If $\Omega \subseteq E$ is open, $v$ has Fréchet derivative $V(x)$ within $\Omega$ with
$\|V(x)\| \le M$ at every $x \in \Omega$, and $w \in L^2(\Omega, \mu)$, then
$|b_\Omega(w, v, w)| \le M \int_\Omega \|w(x)\|^2 \, d\mu(x)$. -/
theorem abs_convectiveTrilinear_self_le_of_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {Ω : Set E} (hΩ : IsOpen Ω) {v w : E → E} {V : E → E →L[ℝ] E} {M : ℝ}
    (hv : ∀ x ∈ Ω, HasFDerivWithinAt v (V x) Ω x) (hV : ∀ x ∈ Ω, ‖V x‖ ≤ M)
    (hw : MemLp w 2 (μ.restrict Ω)) :
    |convectiveTrilinear μ Ω w v w| ≤ M * ∫ x in Ω, ‖w x‖ ^ 2 ∂μ :=
  abs_convectiveTrilinear_self_le hΩ.measurableSet
    (fun x hx ↦ by rw [((hv x hx).hasFDerivAt (hΩ.mem_nhds hx)).fderiv]; exact hV x hx) hw

/-- **Serrin–Leray relative-energy Grönwall stability.** Suppose $0 \le T$, $0 \le \nu$, $0 \le M$,
$\mathcal{E} : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, T]$,
$\int_0^t \mathcal{D}(s) \, ds \ge 0$ on $[0, T]$, and
$\mathcal{E}(t) + \nu \int_0^t \mathcal{D}(s) \, ds \le \mathcal{E}(0) +
2 M \int_0^t \mathcal{E}(s) \, ds$ for every $t \in [0, T]$. Then
$\mathcal{E}(t) \le \mathcal{E}(0) e^{2 M t}$ for all $t \in [0, T]$. -/
theorem relative_energy_le_mul_exp_of_gronwall
    {T ν M : ℝ} {E_rel D_rel : ℝ → ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hcont : ContinuousOn E_rel (Icc 0 T))
    (hD_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..t, D_rel s)
    (hineq : ∀ t ∈ Icc 0 T,
      E_rel t + ν * ∫ s in (0 : ℝ)..t, D_rel s ≤
        E_rel 0 + 2 * M * ∫ s in (0 : ℝ)..t, E_rel s) :
    ∀ t ∈ Icc 0 T, E_rel t ≤ E_rel 0 * Real.exp (2 * M * t) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ E_rel (max 0 (min T s))
  have hg_mem : ∀ s, max 0 (min T s) ∈ Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hg_eq : ∀ s ∈ Icc 0 T, g s = E_rel s := fun s hs ↦ by
    simp [g, min_eq_right hs.2, max_eq_right hs.1]
  have hg_cont : Continuous g :=
    hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hg_mem
  let F : ℝ → ℝ := fun s ↦ E_rel 0 + 2 * M * ∫ r in (0 : ℝ)..s, g r
  have hF_eq : ∀ s ∈ Icc 0 T, F s = E_rel 0 + 2 * M * ∫ r in (0 : ℝ)..s, E_rel r := by
    intro s hs
    have hint_eq : ∫ r in (0 : ℝ)..s, g r = ∫ r in (0 : ℝ)..s, E_rel r := by
      refine intervalIntegral.integral_congr fun r hr ↦ hg_eq r ?_
      rw [uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans hs.2⟩
    simp [F, hint_eq]
  have hstep : ∀ s ∈ Icc 0 T, E_rel s ≤ F s := by
    intro s hs
    rw [hF_eq s hs]
    have hDs : 0 ≤ ν * ∫ r in (0 : ℝ)..s, D_rel r := mul_nonneg hν (hD_nonneg s hs)
    linarith [hineq s hs]
  have hF_deriv : ∀ s, HasDerivAt F (2 * M * g s) s := fun s ↦ by
    have hp : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    exact (hp.const_mul (2 * M)).const_add (E_rel 0)
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hF_deriv s).continuousAt).continuousOn
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (δ := E_rel 0) (K := 2 * M) (ε := 0)
    hF_cont
    (fun s _ r hr ↦ ((hF_deriv s).hasDerivWithinAt (s := Ici s)).liminf_right_slope_le hr)
    (by simp [F])
    (fun s hs ↦ by
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      rw [hg_eq s hs_icc]
      calc 2 * M * E_rel s ≤ 2 * M * F s :=
            mul_le_mul_of_nonneg_left (hstep s hs_icc) (by positivity)
        _ = (2 * M) * F s + 0 := by ring)
    t ht
  rw [sub_zero, gronwallBound_ε0] at hgron
  exact (hstep t ht).trans hgron

/-- **Serrin–Leray weak–strong uniqueness corollary.** Under the hypotheses of
`relative_energy_le_mul_exp_of_gronwall` together with $\mathcal{E}(t) \ge 0$ on $[0, T]$ and
$\mathcal{E}(0) = 0$, the relative energy vanishes identically on $[0, T]$. -/
theorem relative_energy_eq_zero_of_gronwall
    {T ν M : ℝ} {E_rel D_rel : ℝ → ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hM : 0 ≤ M)
    (hcont : ContinuousOn E_rel (Icc 0 T))
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E_rel t)
    (hD_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..t, D_rel s)
    (hineq : ∀ t ∈ Icc 0 T,
      E_rel t + ν * ∫ s in (0 : ℝ)..t, D_rel s ≤
        E_rel 0 + 2 * M * ∫ s in (0 : ℝ)..t, E_rel s)
    (hinit : E_rel 0 = 0) :
    ∀ t ∈ Icc 0 T, E_rel t = 0 := by
  intro t ht
  have hle := relative_energy_le_mul_exp_of_gronwall hT hν hM hcont hD_nonneg hineq t ht
  rw [hinit, zero_mul] at hle
  exact le_antisymm hle (hE_nonneg t ht)

/-! ### Stationary planar shear-flow solutions and non-solenoidal witness on $\mathbb{R}^2$ -/

/-- Stationary planar shear velocity field $(x_0, x_1) \mapsto (\psi(x_1), 0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarShearVelocity (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ψ (x 1) • EuclideanSpace.single 0 1

/-- Definitional formula for the stationary planar shear velocity field on $\mathbb{R}^2$. -/
theorem planarShearVelocity_def (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearVelocity ψ x = ψ (x 1) • EuclideanSpace.single 0 1 := rfl

/-- First coordinate evaluation of the planar shear velocity field:
$u_\psi(x)_0 = \psi(x_1)$. -/
@[simp, grind =]
theorem planarShearVelocity_apply_zero (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearVelocity ψ x 0 = ψ (x 1) := by
  simp [planarShearVelocity_def]

/-- Second coordinate evaluation of the planar shear velocity field: $u_\psi(x)_1 = 0$. -/
@[simp, grind =]
theorem planarShearVelocity_apply_one (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearVelocity ψ x 1 = 0 := by
  simp [planarShearVelocity_def]

/-- Smoothness of the planar shear velocity field for a $C^n$ profile $\psi : \mathbb{R} \to
\mathbb{R}$. -/
theorem contDiff_planarShearVelocity {n : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) :
    ContDiff ℝ n (planarShearVelocity ψ) :=
  (hψ.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).smul contDiff_const

/-- Fréchet derivative of the planar shear velocity field at $x \in \mathbb{R}^2$. -/
theorem fderiv_planarShearVelocity {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : DifferentiableAt ℝ ψ (x 1)) :
    fderiv ℝ (planarShearVelocity ψ) x =
      (deriv ψ (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
        (EuclideanSpace.single 0 1) := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (y 1))
      (deriv ψ (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  exact (hd.smul_const (EuclideanSpace.single 0 1)).fderiv

/-- Every differentiable profile $\psi : \mathbb{R} \to \mathbb{R}$ induces a planar shear velocity
field with identically zero pointwise divergence. -/
theorem pointwiseDiv_planarShearVelocity {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : DifferentiableAt ℝ ψ (x 1)) :
    pointwiseDiv (planarShearVelocity ψ) x = 0 := by
  rw [pointwiseDiv_apply, fderiv_planarShearVelocity hψ,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]
  simp

/-- Every smooth profile $\psi \in C^\infty(\mathbb{R})$ yields a classically divergence-free planar
shear velocity field on any $\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_planarShearVelocity {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsClassicalDivergenceFreeOn Ω (planarShearVelocity ψ) :=
  ⟨((contDiff_planarShearVelocity hψ).differentiable (by simp)).differentiableOn,
    fun x _ ↦ pointwiseDiv_planarShearVelocity (hψ.differentiable (by simp) (x 1))⟩

/-- Every smooth profile $\psi \in C^\infty(\mathbb{R})$ yields a weakly solenoidal planar
shear velocity field on any open $\Omega \subseteq \mathbb{R}^2$ against any additive Haar
measure. -/
theorem isSolenoidalOn_planarShearVelocity
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.IsSolenoidalOn μ Ω (planarShearVelocity ψ) :=
  (isClassicalDivergenceFreeOn_planarShearVelocity hψ Ω).isSolenoidalOn
    ((contDiff_planarShearVelocity hψ).of_le (by simp)).contDiffOn

/-- Self-convection $(u_\psi \cdot \nabla) u_\psi$ vanishes identically on $\mathbb{R}^2$ for every
differentiable shear profile $\psi$. -/
theorem directionalConvection_planarShearVelocity_self {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hψ : DifferentiableAt ℝ ψ (x 1)) :
    directionalConvection (planarShearVelocity ψ) (planarShearVelocity ψ) x = 0 := by
  rw [directionalConvection_apply, fderiv_planarShearVelocity hψ]
  simp [planarShearVelocity_def]

/-- For every smooth profile $\psi \in C^\infty(\mathbb{R})$, the stationary planar shear flow
$(t, x) \mapsto u_\psi(x)$ with zero pressure solves the stationary incompressible Euler equations
($\nu = 0$, $f = 0$) on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isClassicalNavierStokesOn_zero_planarShearVelocity {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    IsClassicalNavierStokesOn 0 0 univ univ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarShearVelocity ψ q.2) 0 := by
  intro t _
  refine ⟨((contDiff_planarShearVelocity hψ).of_le (by simp)).contDiffOn,
    isClassicalDivergenceFreeOn_planarShearVelocity hψ univ,
    differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const (planarShearVelocity ψ x), ?_⟩⟩
  have hconv := directionalConvection_planarShearVelocity_self (x := x)
    (hψ.differentiable (by simp) (x 1))
  have hdt : deriv (fun _ : ℝ ↦ planarShearVelocity ψ x) t = 0 :=
    deriv_const t (planarShearVelocity ψ x)
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ planarShearVelocity ψ x) t +
      directionalConvection (planarShearVelocity ψ) (planarShearVelocity ψ) x -
      (0 : ℝ) • Δ (planarShearVelocity ψ) x +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0
  rw [hdt, hconv, zero_smul, hgp]
  simp

/-- The affine Couette shear profile $\psi = \mathrm{id}$ has harmonic velocity field
$\Delta u_{\mathrm{id}} = 0$ on $\mathbb{R}^2$. -/
theorem laplacian_planarShearVelocity_id (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (planarShearVelocity id) x = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1)
  have hclm : planarShearVelocity id = ⇑L := by
    ext y i
    fin_cases i <;> simp [planarShearVelocity_def, L]
  have hf1 : fderiv ℝ (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [hclm, TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]

/-- For the affine Couette profile $\psi(s) = s$, the stationary planar shear flow
$(t, x) \mapsto (x_1, 0)$ with zero pressure solves the stationary incompressible Navier–Stokes
equations on $\mathbb{R} \times \mathbb{R}^2$ for every viscosity $\nu \in \mathbb{R}$ with zero
forcing. -/
theorem isClassicalNavierStokesOn_planarShearVelocity_id (ν : ℝ) :
    IsClassicalNavierStokesOn ν 0 univ univ
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarShearVelocity id q.2) 0 := by
  intro t _
  refine ⟨((contDiff_planarShearVelocity (n := ∞) contDiff_id).of_le (by simp)).contDiffOn,
    isClassicalDivergenceFreeOn_planarShearVelocity contDiff_id univ,
    differentiableOn_const 0, fun x _ ↦ ⟨differentiableAt_const (planarShearVelocity id x), ?_⟩⟩
  have hconv := directionalConvection_planarShearVelocity_self (x := x) differentiableAt_id
  have hdt : deriv (fun _ : ℝ ↦ planarShearVelocity id x) t = 0 :=
    deriv_const t (planarShearVelocity id x)
  have hgp : ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0 := by simp [gradient]
  change deriv (fun _ : ℝ ↦ planarShearVelocity id x) t +
      directionalConvection (planarShearVelocity id) (planarShearVelocity id) x -
      ν • Δ (planarShearVelocity id) x +
      ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0
  rw [hdt, hconv, laplacian_planarShearVelocity_id, smul_zero, hgp]
  simp

/-- The radial dilation field $\mathrm{id}_{\mathbb{R}^2}$ has constant pointwise divergence $2$ on
$\mathbb{R}^2$. -/
theorem pointwiseDiv_id_euclideanFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 2 := by
  rw [pointwiseDiv_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2
  rw [fderiv_fun_id]
  simp [LinearMap.trace_id]

/-- The radial dilation field $\mathrm{id}_{\mathbb{R}^2}$ is not classically divergence-free on any
nonempty subset $\Omega \subseteq \mathbb{R}^2$. -/
theorem not_isClassicalDivergenceFreeOn_id_euclideanFinTwo
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hne : Ω.Nonempty) :
    ¬ IsClassicalDivergenceFreeOn Ω (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have h0 := h.pointwiseDiv_eq_zero hx
  rw [pointwiseDiv_id_euclideanFinTwo] at h0
  norm_num at h0

/-- The radial dilation field $\mathrm{id}_{\mathbb{R}^2}$ is not weakly solenoidal (with
respect to Lebesgue volume, or any additive Haar measure) on any nonempty open set
$\Omega \subseteq \mathbb{R}^2$. -/
theorem not_isSolenoidalOn_id_euclideanFinTwo
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    ¬ TauCeti.IsSolenoidalOn μ Ω
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  rw [(contDiff_id (𝕜 := ℝ) (n := 1)).contDiffOn.isSolenoidalOn_iff]
  intro h
  obtain ⟨x, hx⟩ := hne
  have h0 := h x hx
  have h2 := pointwiseDiv_id_euclideanFinTwo x
  rw [pointwiseDiv_apply] at h2
  linarith

end StabilityAndWitnesses

end TauCeti.PDE

end
