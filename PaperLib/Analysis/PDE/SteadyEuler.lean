module

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic

import PaperLib.Analysis.PDE.LinearizedConvection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Steady Incompressible Euler Flows, Pressure Modulation, and Virial Rigidity

Coordinate-free classical steady incompressible Euler flows on real inner product spaces, pressure
modulation and Bernoulli profile factorization, three-dimensional Arnold isobaric tangency of
streamlines and vortex lines on `IncompressibleNavierStokes.Vec3`, the global 3D virial identity,
and unconditional sublevel-volume linearity $V(c) = C c$ from virial modulation orthogonality.

## Main declarations

* `IsSteadyEulerFlowOn`, `IsSteadyEulerFlow`, `IsSmoothCompactSupportSteadyEulerFlow`,
  `IsPressureOrthogonalOn`, `bernoulliFunction`, `IsGeneralizedBeltramiOn`, `IsGeneralizedBeltrami`
* `modulatedVelocity`, `modulatedPressure`, `pressurePrimitive`, `pointwiseDiv_modulatedVelocity`,
  `directionalConvection_modulatedVelocity`, `isSteadyEulerFlowOn_modulated`,
  `isSmoothCompactSupportSteadyEulerFlow_indicator_modulated`,
  `isGeneralizedBeltramiOn_modulated_of_injOn`, `isGeneralizedBeltramiOn_modulated_global`
* `spatialConvection_eq_directionalConvection`, `vecCurl_smul_fun`,
  `gradient_bernoulliFunction_eq_euclideanCrossProduct`,
  `isPressureOrthogonal_and_vorticity_orthogonal_of_bernoulli_comp`
* `virialField`, `pointwiseDiv_virialField`, `integral_pointwiseDiv_eq_zero`,
  `integral_norm_sq_add_three_mul_pressure_eq_zero`
* `sublevelVolumeOn`, `sublevelVolume`, `continuousWithinAt_Ici_sublevelVolumeOn`,
  `setIntegral_virial_modulation_eq`, `sublevelVolumeOn_linear_of_virial_modulation`
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open EuclideanSpace IncompressibleNavierStokes InnerProductSpace MeasureTheory
  PaperLib.Analysis.PDE PaperLib.PDE Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Steady Euler flows, Bernoulli functions, and generalized Beltrami flows -/

section BernoulliAndBeltrami
variable {E : Type*} [Norm E]

/-- Bernoulli function $B(x) = p(x) + \frac{1}{2} \|u(x)\|^2$ of a velocity–pressure pair. -/
def bernoulliFunction (u : E → E) (p : E → ℝ) (x : E) : ℝ := p x + (1 / 2 : ℝ) * ‖u x‖ ^ 2

theorem bernoulliFunction_def (u : E → E) (p : E → ℝ) (x : E) :
    bernoulliFunction u p x = p x + (1 / 2 : ℝ) * ‖u x‖ ^ 2 := rfl

@[simp, grind =] theorem bernoulliFunction_apply (u : E → E) (p : E → ℝ) (x : E) :
    bernoulliFunction u p x = p x + (1 / 2 : ℝ) * ‖u x‖ ^ 2 := rfl

/-- Generalized Beltrami property on $\Omega \subseteq E$: $B(x) = \Phi(p(x))$ on $\Omega$. -/
def IsGeneralizedBeltramiOn (Ω : Set E) (u : E → E) (p : E → ℝ) : Prop :=
  ∃ Φ : ℝ → ℝ, ∀ x ∈ Ω, bernoulliFunction u p x = Φ (p x)

theorem isGeneralizedBeltramiOn_def (Ω : Set E) (u : E → E) (p : E → ℝ) :
    IsGeneralizedBeltramiOn Ω u p =
      (∃ Φ : ℝ → ℝ, ∀ x ∈ Ω, bernoulliFunction u p x = Φ (p x)) := rfl

@[grind =] theorem isGeneralizedBeltramiOn_iff {Ω : Set E} {u : E → E} {p : E → ℝ} :
    IsGeneralizedBeltramiOn Ω u p ↔
      ∃ Φ : ℝ → ℝ, ∀ x ∈ Ω, bernoulliFunction u p x = Φ (p x) := Iff.rfl

/-- Domain monotonicity for `IsGeneralizedBeltramiOn`. -/
theorem IsGeneralizedBeltramiOn.mono {Ω₁ Ω₂ : Set E} {u : E → E} {p : E → ℝ}
    (h : IsGeneralizedBeltramiOn Ω₂ u p) (hsub : Ω₁ ⊆ Ω₂) : IsGeneralizedBeltramiOn Ω₁ u p :=
  let ⟨Φ, hΦ⟩ := h; ⟨Φ, fun x hx ↦ hΦ x (hsub hx)⟩

/-- Global generalized Beltrami property on $E$. -/
def IsGeneralizedBeltrami (u : E → E) (p : E → ℝ) : Prop := IsGeneralizedBeltramiOn Set.univ u p

theorem isGeneralizedBeltrami_def (u : E → E) (p : E → ℝ) :
    IsGeneralizedBeltrami u p = IsGeneralizedBeltramiOn Set.univ u p := rfl

@[grind =] theorem isGeneralizedBeltrami_iff {u : E → E} {p : E → ℝ} :
    IsGeneralizedBeltrami u p ↔ ∃ Φ : ℝ → ℝ, ∀ x, bernoulliFunction u p x = Φ (p x) := by
  simp [IsGeneralizedBeltrami, IsGeneralizedBeltramiOn]
end BernoulliAndBeltrami

section SteadyEulerCore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical steady incompressible Euler flow $(u, p)$ on $\Omega \subseteq E$. -/
def IsSteadyEulerFlowOn (Ω : Set E) (u : E → E) (p : E → ℝ) : Prop :=
  DifferentiableOn ℝ u Ω ∧ DifferentiableOn ℝ p Ω ∧ IsClassicalDivergenceFreeOn Ω u ∧
    ∀ x ∈ Ω, directionalConvection u u x = -∇ p x

theorem isSteadyEulerFlowOn_def (Ω : Set E) (u : E → E) (p : E → ℝ) :
    IsSteadyEulerFlowOn Ω u p = (DifferentiableOn ℝ u Ω ∧ DifferentiableOn ℝ p Ω ∧
      IsClassicalDivergenceFreeOn Ω u ∧ ∀ x ∈ Ω, directionalConvection u u x = -∇ p x) := rfl

@[grind =] theorem isSteadyEulerFlowOn_iff {Ω : Set E} {u : E → E} {p : E → ℝ} :
    IsSteadyEulerFlowOn Ω u p ↔ DifferentiableOn ℝ u Ω ∧ DifferentiableOn ℝ p Ω ∧
      IsClassicalDivergenceFreeOn Ω u ∧ ∀ x ∈ Ω, directionalConvection u u x = -∇ p x := Iff.rfl

/-- Velocity differentiability on $\Omega$ from `IsSteadyEulerFlowOn`. -/
theorem IsSteadyEulerFlowOn.differentiableOn_vel {Ω : Set E} {u : E → E} {p : E → ℝ}
    (h : IsSteadyEulerFlowOn Ω u p) : DifferentiableOn ℝ u Ω := h.1

/-- Pressure differentiability on $\Omega$ from `IsSteadyEulerFlowOn`. -/
theorem IsSteadyEulerFlowOn.differentiableOn_pressure {Ω : Set E} {u : E → E} {p : E → ℝ}
    (h : IsSteadyEulerFlowOn Ω u p) : DifferentiableOn ℝ p Ω := h.2.1

/-- Classical divergence-freeness on $\Omega$ from `IsSteadyEulerFlowOn`. -/
theorem IsSteadyEulerFlowOn.isClassicalDivergenceFreeOn {Ω : Set E} {u : E → E} {p : E → ℝ}
    (h : IsSteadyEulerFlowOn Ω u p) : IsClassicalDivergenceFreeOn Ω u := h.2.2.1

/-- Pointwise steady Euler momentum balance $(u \cdot \nabla) u(x) = -\nabla p(x)$ on $\Omega$. -/
theorem IsSteadyEulerFlowOn.momentum {Ω : Set E} {u : E → E} {p : E → ℝ}
    (h : IsSteadyEulerFlowOn Ω u p) {x : E} (hx : x ∈ Ω) :
    directionalConvection u u x = -∇ p x := h.2.2.2 x hx

/-- Domain monotonicity for `IsSteadyEulerFlowOn`. -/
theorem IsSteadyEulerFlowOn.mono {Ω₁ Ω₂ : Set E} {u : E → E} {p : E → ℝ}
    (h : IsSteadyEulerFlowOn Ω₂ u p) (hsub : Ω₁ ⊆ Ω₂) : IsSteadyEulerFlowOn Ω₁ u p :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2.1.mono hsub, fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- Congruence of `IsSteadyEulerFlowOn` under pointwise equality on an open domain $\Omega$. -/
theorem IsSteadyEulerFlowOn.congr_of_eqOn {Ω : Set E} {u u' : E → E} {p p' : E → ℝ}
    (hΩ : IsOpen Ω) (h : IsSteadyEulerFlowOn Ω u p) (hu : EqOn u u' Ω) (hp : EqOn p p' Ω) :
    IsSteadyEulerFlowOn Ω u' p' := by
  have hev_u : ∀ x ∈ Ω, u' =ᶠ[𝓝 x] u :=
    fun x hx ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hu.symm⟩
  have hev_p : ∀ x ∈ Ω, p' =ᶠ[𝓝 x] p :=
    fun x hx ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hx, hp.symm⟩
  have hdu' : DifferentiableOn ℝ u' Ω := fun x hx ↦
    ((h.1.differentiableAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq
      (hev_u x hx)).differentiableWithinAt
  have hdp' : DifferentiableOn ℝ p' Ω := fun x hx ↦
    ((h.2.1.differentiableAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq
      (hev_p x hx)).differentiableWithinAt
  refine ⟨hdu', hdp', isClassicalDivergenceFreeOn_iff.mpr ⟨hdu', fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [pointwiseDiv_apply, (hev_u x hx).fderiv_eq]; exact h.2.2.1.pointwiseDiv_eq_zero hx
  · rw [directionalConvection_apply, (hev_u x hx).fderiv_eq, ← hu hx, gradient,
      (hev_p x hx).fderiv_eq]; exact h.2.2.2 x hx

/-- Global classical steady incompressible Euler flow on $E$. -/
def IsSteadyEulerFlow (u : E → E) (p : E → ℝ) : Prop := IsSteadyEulerFlowOn Set.univ u p

theorem isSteadyEulerFlow_def (u : E → E) (p : E → ℝ) :
    IsSteadyEulerFlow u p = IsSteadyEulerFlowOn Set.univ u p := rfl

@[grind =] theorem isSteadyEulerFlow_iff {u : E → E} {p : E → ℝ} :
    IsSteadyEulerFlow u p ↔ Differentiable ℝ u ∧ Differentiable ℝ p ∧
      (∀ x, pointwiseDiv u x = 0) ∧ ∀ x, directionalConvection u u x = -∇ p x := by
  rw [isSteadyEulerFlow_def, isSteadyEulerFlowOn_iff, isClassicalDivergenceFreeOn_iff]
  simp only [differentiableOn_univ, mem_univ, forall_true_left]
  exact ⟨fun ⟨hu, hp, ⟨_, hdiv⟩, hmom⟩ ↦ ⟨hu, hp, hdiv, hmom⟩,
    fun ⟨hu, hp, hdiv, hmom⟩ ↦ ⟨hu, hp, ⟨hu, hdiv⟩, hmom⟩⟩

/-- Smooth compactly supported classical steady incompressible Euler flow on $E$: both the
velocity $u$ and pressure $p$ belong to $C_c^\infty(E)$ and satisfy the steady Euler equations. -/
def IsSmoothCompactSupportSteadyEulerFlow (u : E → E) (p : E → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧ HasCompactSupport u ∧ HasCompactSupport p ∧
    IsSteadyEulerFlow u p

theorem isSmoothCompactSupportSteadyEulerFlow_def (u : E → E) (p : E → ℝ) :
    IsSmoothCompactSupportSteadyEulerFlow u p =
      (ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧ HasCompactSupport u ∧ HasCompactSupport p ∧
        IsSteadyEulerFlow u p) := rfl

@[grind =] theorem isSmoothCompactSupportSteadyEulerFlow_iff {u : E → E} {p : E → ℝ} :
    IsSmoothCompactSupportSteadyEulerFlow u p ↔
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧ HasCompactSupport u ∧ HasCompactSupport p ∧
        IsSteadyEulerFlow u p := Iff.rfl

/-- Pressure orthogonality (isobaric streamline tangency): $\langle u, \nabla p \rangle = 0$. -/
def IsPressureOrthogonalOn (Ω : Set E) (u : E → E) (p : E → ℝ) : Prop := ∀ x ∈ Ω, ⟪u x, ∇ p x⟫_ℝ = 0

theorem isPressureOrthogonalOn_def (Ω : Set E) (u : E → E) (p : E → ℝ) :
    IsPressureOrthogonalOn Ω u p = (∀ x ∈ Ω, ⟪u x, ∇ p x⟫_ℝ = 0) := rfl

@[grind =] theorem isPressureOrthogonalOn_iff {Ω : Set E} {u : E → E} {p : E → ℝ} :
    IsPressureOrthogonalOn Ω u p ↔ ∀ x ∈ Ω, ⟪u x, ∇ p x⟫_ℝ = 0 := Iff.rfl

/-- Domain monotonicity for `IsPressureOrthogonalOn`. -/
theorem IsPressureOrthogonalOn.mono {Ω₁ Ω₂ : Set E} {u : E → E} {p : E → ℝ}
    (h : IsPressureOrthogonalOn Ω₂ u p) (hsub : Ω₁ ⊆ Ω₂) : IsPressureOrthogonalOn Ω₁ u p :=
  fun x hx ↦ h x (hsub hx)
end SteadyEulerCore

section WitnessesVec3
/-- Positive witness on `Vec3`: `(0, 0)` is smooth, compactly supported, and steady Euler. -/
theorem isSmoothCompactSupportSteadyEulerFlow_zero_vec3 :
    IsSmoothCompactSupportSteadyEulerFlow (0 : Vec3 → Vec3) (0 : Vec3 → ℝ) :=
  ⟨contDiff_const, contDiff_const, HasCompactSupport.zero, HasCompactSupport.zero,
    isSteadyEulerFlow_iff.mpr
      ⟨differentiable_const 0, differentiable_const 0, fun x ↦ pointwiseDiv_zero x,
        fun x ↦ by simp [gradient]⟩⟩

/-- Positive nontrivial witness on `Vec3`: any constant velocity and pressure solve steady Euler. -/
theorem isSteadyEulerFlow_const_vec3 (c : Vec3) (p₀ : ℝ) :
    IsSteadyEulerFlow (fun _ : Vec3 ↦ c) (fun _ : Vec3 ↦ p₀) :=
  isSteadyEulerFlow_iff.mpr ⟨differentiable_const c, differentiable_const p₀,
    fun x ↦ pointwiseDiv_const c x, fun x ↦ by simp [gradient]⟩

/-- Negative witness on `Vec3`: radial dilation `id` has divergence `3 ≠ 0`. -/
theorem not_isSteadyEulerFlow_id_vec3 (p : Vec3 → ℝ) : ¬ IsSteadyEulerFlow (id : Vec3 → Vec3) p :=
  fun h ↦ by
    have hdiv := (isSteadyEulerFlow_iff.mp h).2.2.1 0
    have h3 : pointwiseDiv (id : Vec3 → Vec3) 0 = 3 := by
      rw [pointwiseDiv_apply]
      change LinearMap.trace ℝ Vec3 (fderiv ℝ (fun y : Vec3 ↦ y) 0 : Vec3 →ₗ[ℝ] Vec3) = 3
      rw [fderiv_fun_id]; simp [LinearMap.trace_id]
    linarith

/-- Negative witness for `IsSmoothCompactSupportSteadyEulerFlow` on `Vec3`. -/
theorem not_isSmoothCompactSupportSteadyEulerFlow_id_vec3 (p : Vec3 → ℝ) :
    ¬ IsSmoothCompactSupportSteadyEulerFlow (id : Vec3 → Vec3) p :=
  fun h ↦ not_isSteadyEulerFlow_id_vec3 p h.2.2.2.2

/-- Negative witness on `Vec3`: `(0, 1)` fails `IsSmoothCompactSupportSteadyEulerFlow` because the
constant pressure `1` does not have compact support. -/
theorem not_isSmoothCompactSupportSteadyEulerFlow_const_pressure_vec3 :
    ¬ IsSmoothCompactSupportSteadyEulerFlow (0 : Vec3 → Vec3) (fun _ : Vec3 ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨R, hR⟩ := h.2.2.2.1.isBounded.subset_closedBall (0 : Vec3)
  have hmem : ((|R| + 1) • single (0 : Fin 3) (1 : ℝ)) ∈
      tsupport (fun _ : Vec3 ↦ (1 : ℝ)) :=
    subset_tsupport _ (by simp)
  have hle : ‖(|R| + 1) • single (0 : Fin 3) (1 : ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hnorm : ‖(|R| + 1) • single (0 : Fin 3) (1 : ℝ)‖ = |R| + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; simp
  linarith [le_abs_self R]

/-- Positive `[Nontrivial]` witness for `IsGeneralizedBeltrami` on `Vec3`. -/
theorem isGeneralizedBeltrami_witness_vec3 :
    IsGeneralizedBeltrami (fun _ : Vec3 ↦ single (0 : Fin 3) (1 : ℝ)) (fun x : Vec3 ↦ x 0) :=
  isGeneralizedBeltrami_iff.mpr ⟨fun t ↦ t + 1 / 2, fun x ↦ by simp [bernoulliFunction_apply]⟩

/-- Negative `[Nontrivial]` witness for `IsGeneralizedBeltrami` on `Vec3`. -/
theorem not_isGeneralizedBeltrami_witness_vec3 :
    ¬ IsGeneralizedBeltrami (id : Vec3 → Vec3) (0 : Vec3 → ℝ) := by
  rw [isGeneralizedBeltrami_iff]; rintro ⟨Φ, hΦ⟩
  have h0 := hΦ 0; have h1 := hΦ (single (0 : Fin 3) (1 : ℝ))
  simp [bernoulliFunction_apply] at h0 h1; linarith
end WitnessesVec3

/-! ### 2. Pressure modulation theorem and Bernoulli profile factorization -/

section PressureModulation
variable {E : Type*}

/-- Pressure-modulated velocity field $\tilde{u}(x) = w(p(x))\, u(x)$. -/
def modulatedVelocity [SMul ℝ E] (w : ℝ → ℝ) (p : E → ℝ) (u : E → E) (x : E) : E := w (p x) • u x

theorem modulatedVelocity_def [SMul ℝ E] (w : ℝ → ℝ) (p : E → ℝ) (u : E → E) (x : E) :
    modulatedVelocity w p u x = w (p x) • u x := rfl

@[simp, grind =] theorem modulatedVelocity_apply [SMul ℝ E] (w : ℝ → ℝ) (p : E → ℝ)
    (u : E → E) (x : E) : modulatedVelocity w p u x = w (p x) • u x := rfl

/-- Pressure-modulated pressure field $\tilde{p}(x) = P(p(x))$. -/
def modulatedPressure (P : ℝ → ℝ) (p : E → ℝ) (x : E) : ℝ := P (p x)

theorem modulatedPressure_def (P : ℝ → ℝ) (p : E → ℝ) (x : E) :
    modulatedPressure P p x = P (p x) := rfl

@[simp, grind =] theorem modulatedPressure_apply (P : ℝ → ℝ) (p : E → ℝ) (x : E) :
    modulatedPressure P p x = P (p x) := rfl

/-- Canonical modulated pressure primitive $P_{w, b}(t) = -\int_t^b w(s)^2\,ds$. -/
def pressurePrimitive (w : ℝ → ℝ) (b : ℝ) (t : ℝ) : ℝ := -∫ s in t..b, (w s) ^ 2

theorem pressurePrimitive_def (w : ℝ → ℝ) (b : ℝ) (t : ℝ) :
    pressurePrimitive w b t = -∫ s in t..b, (w s) ^ 2 := rfl

@[simp, grind =] theorem pressurePrimitive_apply (w : ℝ → ℝ) (b : ℝ) (t : ℝ) :
    pressurePrimitive w b t = -∫ s in t..b, (w s) ^ 2 := rfl

/-- Derivative of `pressurePrimitive`: $\frac{d}{dt} P_{w, b}(t) = w(t)^2$ for continuous $w$. -/
theorem hasDerivAt_pressurePrimitive {w : ℝ → ℝ} (hw : Continuous w) (b t : ℝ) :
    HasDerivAt (pressurePrimitive w b) ((w t) ^ 2) t := by
  have hsq : Continuous fun r ↦ (w r) ^ 2 := hw.pow 2
  rw [show pressurePrimitive w b = fun s ↦ ∫ r in b..s, (w r) ^ 2 from funext fun s ↦ by
    rw [pressurePrimitive_apply, intervalIntegral.integral_symm, neg_neg]]
  exact intervalIntegral.integral_hasDerivAt_right (hsq.intervalIntegrable b t)
    hsq.aestronglyMeasurable.stronglyMeasurableAtFilter hsq.continuousAt

/-- If $w$ vanishes on $[b, \infty)$, then `pressurePrimitive w b t = 0` for all $t \ge b$. -/
theorem pressurePrimitive_eq_zero_of_le {w : ℝ → ℝ} {b t : ℝ}
    (hw : ∀ s, b ≤ s → w s = 0) (hbt : b ≤ t) : pressurePrimitive w b t = 0 := by
  rw [pressurePrimitive_apply, intervalIntegral.integral_symm, neg_neg]
  exact (intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hbt] at hs; simp [hw s hs.1]).trans intervalIntegral.integral_zero

/-- If $w$ is continuous and vanishes on $(-\infty, a]$, then `pressurePrimitive w b` is constant
on $(-\infty, a]$. -/
theorem pressurePrimitive_eq_const_of_le {w : ℝ → ℝ} (hw_cont : Continuous w) {a b t : ℝ}
    (hw : ∀ s, s ≤ a → w s = 0) (hta : t ≤ a) :
    pressurePrimitive w b t = pressurePrimitive w b a := by
  have hsq : Continuous fun s ↦ (w s) ^ 2 := hw_cont.pow 2
  rw [pressurePrimitive_apply, pressurePrimitive_apply, neg_inj]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hsq.intervalIntegrable (μ := volume) t a) (hsq.intervalIntegrable (μ := volume) a b)
  have hzero : ∫ s in t..a, (w s) ^ 2 = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hta] at hs; simp [hw s hs.2]).trans intervalIntegral.integral_zero
  linarith

/-- Smoothness preservation: $w \in C^\infty(\mathbb{R})$ implies `pressurePrimitive w b` is
$C^\infty(\mathbb{R})$. -/
theorem contDiff_pressurePrimitive {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (b : ℝ) :
    ContDiff ℝ ∞ (pressurePrimitive w b) := by
  have hderiv : deriv (pressurePrimitive w b) = fun t ↦ (w t) ^ 2 :=
    funext fun t ↦ (hasDerivAt_pressurePrimitive hw.continuous b t).deriv
  have hdiff : Differentiable ℝ (pressurePrimitive w b) :=
    fun t ↦ (hasDerivAt_pressurePrimitive hw.continuous b t).differentiableAt
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff, by simp, by rw [hderiv]; exact (hw.pow 2).of_le (by simp)⟩
end PressureModulation

section PressureModulationFactorization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Modulated kinetic energy identity when $\|u(x)\|^2 = 3 p(x)$. -/
theorem norm_sq_modulatedVelocity_of_eq_three_mul {u : E → E} {p : E → ℝ} {w : ℝ → ℝ} {x : E}
    (h : ‖u x‖ ^ 2 = 3 * p x) : ‖modulatedVelocity w p u x‖ ^ 2 = 3 * p x * (w (p x)) ^ 2 := by
  rw [modulatedVelocity_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h]; ring

/-- Modulated Bernoulli function formula when $\|u(x)\|^2 = 3 p(x)$. -/
theorem bernoulliFunction_modulated_of_eq_three_mul {u : E → E} {p : E → ℝ} {w P : ℝ → ℝ} {x : E}
    (h : ‖u x‖ ^ 2 = 3 * p x) :
    bernoulliFunction (modulatedVelocity w p u) (modulatedPressure P p) x =
      P (p x) + (3 / 2 : ℝ) * p x * (w (p x)) ^ 2 := by
  rw [bernoulliFunction_apply, modulatedPressure_apply, norm_sq_modulatedVelocity_of_eq_three_mul h]
  ring

/-- `InjOn` factorization: if $\|u\|^2 = 3 p$ on $\Omega$ and $P$ is injective on $p(\Omega)$, then
the modulated flow is generalized Beltrami on $\Omega$. -/
theorem isGeneralizedBeltramiOn_modulated_of_injOn {Ω : Set E} {u : E → E} {p : E → ℝ}
    {w P : ℝ → ℝ} (h : ∀ x ∈ Ω, ‖u x‖ ^ 2 = 3 * p x) (hinj : InjOn P (p '' Ω)) :
    IsGeneralizedBeltramiOn Ω (modulatedVelocity w p u) (modulatedPressure P p) := by
  classical
  refine ⟨fun q ↦ if hq : ∃ t ∈ p '' Ω, P t = q then
      q + (3 / 2 : ℝ) * Classical.choose hq * (w (Classical.choose hq)) ^ 2 else 0, fun x hx ↦ ?_⟩
  rw [bernoulliFunction_modulated_of_eq_three_mul (h x hx), modulatedPressure_apply]
  have hex : ∃ t ∈ p '' Ω, P t = P (p x) := ⟨p x, mem_image_of_mem p hx, rfl⟩
  simp only [hex, ↓reduceDIte]
  rw [hinj (Classical.choose_spec hex).1 (mem_image_of_mem p hx) (Classical.choose_spec hex).2]

/-- Global factorization on $\mathbb{R}$ when $w$ is continuous, vanishes outside $(a, b)$, and is
nonvanishing on $(a, b)$ with $P' = w^2$. -/
theorem exists_factor_through_modulatedPressure_global {a b : ℝ} (hab : a < b) {w P : ℝ → ℝ}
    (hw_cont : Continuous w) (hP : ∀ t, HasDerivAt P ((w t) ^ 2) t)
    (hw_out : ∀ t ∉ Ioo a b, w t = 0) (hw_in : ∀ t ∈ Ioo a b, w t ≠ 0) :
    (∃ Ψ : ℝ → ℝ, ∀ t : ℝ, 3 * t * (w t) ^ 2 = Ψ (P t)) ∧
      (∃ Φ : ℝ → ℝ, ∀ t : ℝ, P t + (3 / 2 : ℝ) * t * (w t) ^ 2 = Φ (P t)) := by
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hP_left : ∀ t ≤ a, P t = P a := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hP s) ((hw_cont.pow 2).intervalIntegrable (μ := volume) t a)
    have hzero : ∫ s in t..a, (w s) ^ 2 = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [hw_out s (fun h ↦ not_lt_of_ge hs.2 h.1)]).trans
      intervalIntegral.integral_zero
    linarith
  have hP_right : ∀ t ≥ b, P t = P b := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hP s) ((hw_cont.pow 2).intervalIntegrable (μ := volume) b t)
    have hzero : ∫ s in b..t, (w s) ^ 2 = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [hw_out s (fun h ↦ not_lt_of_ge hs.1 h.2)]).trans
      intervalIntegral.integral_zero
    linarith
  have hP_strict : StrictMonoOn P (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hP_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hP s).deriv]; exact sq_pos_of_ne_zero (hw_in s hs)
  have hnot_eq : ∀ t₁ ∈ Ioo a b, ∀ t₂ ∉ Ioo a b, P t₁ ≠ P t₂ := fun t₁ h1 t₂ h2 hEq ↦ by
    rcases le_or_gt t₂ a with hle | hgt
    · linarith [hP_strict ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self h1) h1.1, hP_left t₂ hle]
    · linarith [hP_strict (Ioo_subset_Icc_self h1) ⟨hab.le, le_rfl⟩ h1.2,
        hP_right t₂ (le_of_not_gt fun hlt ↦ h2 ⟨hgt, hlt⟩)]
  have hsame : ∀ t₁ t₂ : ℝ, P t₁ = P t₂ → 3 * t₁ * (w t₁) ^ 2 = 3 * t₂ * (w t₂) ^ 2 :=
    fun t₁ t₂ hEq ↦ by
      by_cases h1 : t₁ ∈ Ioo a b <;> by_cases h2 : t₂ ∈ Ioo a b
      · rw [hP_strict.injOn (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hEq]
      · exact absurd hEq (hnot_eq t₁ h1 t₂ h2)
      · exact absurd hEq.symm (hnot_eq t₂ h2 t₁ h1)
      · simp [hw_out t₁ h1, hw_out t₂ h2]
  classical
  refine ⟨⟨fun q ↦ if hq : ∃ t : ℝ, P t = q then
      3 * Classical.choose hq * (w (Classical.choose hq)) ^ 2 else 0, fun t ↦ ?_⟩,
    ⟨fun q ↦ if hq : ∃ t : ℝ, P t = q then
      q + (3 / 2 : ℝ) * Classical.choose hq * (w (Classical.choose hq)) ^ 2 else 0, fun t ↦ ?_⟩⟩
  · have hex : ∃ s : ℝ, P s = P t := ⟨t, rfl⟩
    simp only [hex, ↓reduceDIte]; exact (hsame _ t (Classical.choose_spec hex)).symm
  · have hex : ∃ s : ℝ, P s = P t := ⟨t, rfl⟩
    simp only [hex, ↓reduceDIte]; linarith [hsame _ t (Classical.choose_spec hex)]

/-- Global generalized-Beltrami factorization for a modulated flow with $\|u\|^2 = 3 p$ on $\Omega$
and $w$ nonvanishing precisely on $(a, b)$. -/
theorem isGeneralizedBeltramiOn_modulated_global {Ω : Set E} {a b : ℝ} (hab : a < b)
    {u : E → E} {p : E → ℝ} {w P : ℝ → ℝ} (h : ∀ x ∈ Ω, ‖u x‖ ^ 2 = 3 * p x)
    (hw_cont : Continuous w) (hP : ∀ t, HasDerivAt P ((w t) ^ 2) t)
    (hw_out : ∀ t ∉ Ioo a b, w t = 0) (hw_in : ∀ t ∈ Ioo a b, w t ≠ 0) :
    IsGeneralizedBeltramiOn Ω (modulatedVelocity w p u) (modulatedPressure P p) :=
  let ⟨_, Φ, hΦ⟩ := exists_factor_through_modulatedPressure_global hab hw_cont hP hw_out hw_in
  ⟨Φ, fun x hx ↦ (bernoulliFunction_modulated_of_eq_three_mul (h x hx)).trans (hΦ (p x))⟩
end PressureModulationFactorization

section PressureModulationConvection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma hasFDerivAt_modulatedVelocity {w : ℝ → ℝ} {p : E → ℝ} {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x) (hw : DifferentiableAt ℝ w (p x)) :
    HasFDerivAt (modulatedVelocity w p u)
      ((deriv w (p x) • fderiv ℝ p x).smulRight (u x) + w (p x) • fderiv ℝ u x) x := by
  have h := (hw.hasDerivAt.comp_hasFDerivAt x hp.hasFDerivAt).smul hu.hasFDerivAt
  rw [add_comm] at h
  exact h
end PressureModulationConvection

section PressureModulationHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Self-convection of a pressure-modulated velocity field. -/
theorem directionalConvection_modulatedVelocity {w : ℝ → ℝ} {p : E → ℝ} {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x) (hw : DifferentiableAt ℝ w (p x)) :
    directionalConvection (modulatedVelocity w p u) (modulatedVelocity w p u) x =
      (w (p x) ^ 2) • directionalConvection u u x +
        (w (p x) * deriv w (p x) * ⟪u x, ∇ p x⟫_ℝ) • u x := by
  rw [directionalConvection_apply, (hasFDerivAt_modulatedVelocity hu hp hw).fderiv]
  simp only [modulatedVelocity_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    map_smul, smul_eq_mul, directionalConvection_apply, smul_add, smul_smul]
  rw [← inner_gradient_left, real_inner_comm, add_comm]; congr 1 <;> (congr 1; ring)
end PressureModulationHilbert

section PressureModulationFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise divergence of a pressure-modulated velocity field. -/
theorem pointwiseDiv_modulatedVelocity {w : ℝ → ℝ} {p : E → ℝ} {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x) (hw : DifferentiableAt ℝ w (p x)) :
    pointwiseDiv (modulatedVelocity w p u) x =
      w (p x) * pointwiseDiv u x + deriv w (p x) * ⟪u x, ∇ p x⟫_ℝ := by
  rw [pointwiseDiv_apply, (hasFDerivAt_modulatedVelocity hu hp hw).fderiv]
  change LinearMap.trace ℝ E (((deriv w (p x) • fderiv ℝ p x).smulRight (u x) : E →ₗ[ℝ] E) +
      w (p x) • (fderiv ℝ u x : E →ₗ[ℝ] E)) = _
  rw [map_add, map_smul, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul, smul_eq_mul, ← inner_gradient_left,
    real_inner_comm, pointwiseDiv_apply, add_comm]

/-- **Pressure Modulation Theorem.** On an open $\Omega \subseteq E$, pressure modulation by
differentiable $w$ with $P' = w^2$ preserves `IsSteadyEulerFlowOn` and `IsPressureOrthogonalOn`. -/
theorem isSteadyEulerFlowOn_modulated {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → E} {p : E → ℝ} {w P : ℝ → ℝ} (heuler : IsSteadyEulerFlowOn Ω u p)
    (horth : IsPressureOrthogonalOn Ω u p) (hw : Differentiable ℝ w)
    (hP : ∀ t, HasDerivAt P ((w t) ^ 2) t) :
    IsSteadyEulerFlowOn Ω (modulatedVelocity w p u) (modulatedPressure P p) ∧
      IsPressureOrthogonalOn Ω (modulatedVelocity w p u) (modulatedPressure P p) := by
  have huAt : ∀ x ∈ Ω, DifferentiableAt ℝ u x :=
    fun x hx ↦ heuler.differentiableOn_vel.differentiableAt (hΩ.mem_nhds hx)
  have hpAt : ∀ x ∈ Ω, DifferentiableAt ℝ p x :=
    fun x hx ↦ heuler.differentiableOn_pressure.differentiableAt (hΩ.mem_nhds hx)
  have hdu : DifferentiableOn ℝ (modulatedVelocity w p u) Ω := fun x hx ↦
    (hasFDerivAt_modulatedVelocity (huAt x hx) (hpAt x hx)
      (hw (p x))).differentiableAt.differentiableWithinAt
  have hdp : DifferentiableOn ℝ (modulatedPressure P p) Ω := fun x hx ↦
    ((hP (p x)).differentiableAt.comp x (hpAt x hx)).differentiableWithinAt
  have hgradP : ∀ x ∈ Ω, ∇ (modulatedPressure P p) x = ((w (p x)) ^ 2) • ∇ p x :=
    fun x hx ↦ ((hP (p x)).comp_hasGradientAt (hpAt x hx).hasGradientAt).gradient
  refine ⟨⟨hdu, hdp, isClassicalDivergenceFreeOn_iff.mpr ⟨hdu, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · rw [pointwiseDiv_modulatedVelocity (huAt x hx) (hpAt x hx) (hw (p x)),
      heuler.isClassicalDivergenceFreeOn.pointwiseDiv_eq_zero hx, horth x hx]; ring
  · rw [directionalConvection_modulatedVelocity (huAt x hx) (hpAt x hx) (hw (p x)),
      heuler.momentum hx, horth x hx, hgradP x hx]; simp
  · rw [modulatedVelocity_apply, hgradP x hx, real_inner_smul_left, real_inner_smul_right,
      horth x hx, mul_zero, mul_zero]

/-- **Smooth compactly supported pressure-modulated extension.** Let $(u, p)$ be a $C^\infty$
pressure-orthogonal steady incompressible Euler flow on an open domain $\Omega \subseteq E$, and
let $w \in C^\infty(\mathbb{R})$ vanish on $[b, \infty)$ for some $b \le c$. If the sublevel set
$\{x \in \Omega : p(x) \le b\}$ is contained in a compact set $K \subseteq \Omega$, then extending
$(w(p)\,u, P_{w, c}(p))$ by zero outside $\Omega$ yields a globally $C_c^\infty$ steady
incompressible Euler flow on $E$ whose velocity and pressure supports both lie in $K$. -/
theorem isSmoothCompactSupportSteadyEulerFlow_indicator_modulated {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hK_sub : K ⊆ Ω) {u : E → E} {p : E → ℝ} {w : ℝ → ℝ} {b c : ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) (hp : ContDiffOn ℝ ∞ p Ω) (heuler : IsSteadyEulerFlowOn Ω u p)
    (horth : IsPressureOrthogonalOn Ω u p) (hw : ContDiff ℝ ∞ w) (hbc : b ≤ c)
    (hw_ge : ∀ t : ℝ, b ≤ t → w t = 0) (hsub : {x | x ∈ Ω ∧ p x ≤ b} ⊆ K) :
    IsSmoothCompactSupportSteadyEulerFlow
      (Ω.indicator (modulatedVelocity w p u))
      (Ω.indicator (modulatedPressure (pressurePrimitive w c) p)) ∧
    tsupport (Ω.indicator (modulatedVelocity w p u)) ⊆ K ∧
    tsupport (Ω.indicator (modulatedPressure (pressurePrimitive w c) p)) ⊆ K := by
  let P : ℝ → ℝ := pressurePrimitive w c
  let u_ext : E → E := Ω.indicator (modulatedVelocity w p u)
  let p_ext : E → ℝ := Ω.indicator (modulatedPressure P p)
  have hP_cd : ContDiff ℝ ∞ P := contDiff_pressurePrimitive hw c
  have hP_zero : ∀ t : ℝ, b ≤ t → P t = 0 := fun t ht ↦ by
    rw [show P t = -∫ s in t..c, (w s) ^ 2 from pressurePrimitive_apply w c t]
    have h0 : ∫ s in t..c, (w s) ^ 2 = 0 := (intervalIntegral.integral_congr fun s hs ↦ by
      have hge : b ≤ s := le_trans (le_min ht hbc) hs.1
      simp [hw_ge s hge]).trans intervalIntegral.integral_zero
    rw [h0, neg_zero]
  have hzero_off_K : ∀ x ∉ K, u_ext x = 0 ∧ p_ext x = 0 := fun x hxK ↦ by
    by_cases hxΩ : x ∈ Ω
    · have hgt : b < p x := lt_of_not_ge fun hle ↦ hxK (hsub ⟨hxΩ, hle⟩)
      simp [u_ext, p_ext, Set.indicator_of_mem hxΩ, modulatedVelocity_apply,
        modulatedPressure_apply, hw_ge (p x) hgt.le, hP_zero (p x) hgt.le]
    · simp [u_ext, p_ext, Set.indicator_of_notMem hxΩ]
  have htsupp_u : tsupport u_ext ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hzero_off_K x hxK).1) hK.isClosed
  have htsupp_p : tsupport p_ext ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hzero_off_K x hxK).2) hK.isClosed
  have hu_cs : HasCompactSupport u_ext := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx ↦ by_contra fun hxK ↦ hx (hzero_off_K x hxK).1)
  have hp_cs : HasCompactSupport p_ext := HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx ↦ by_contra fun hxK ↦ hx (hzero_off_K x hxK).2)
  have hu_cd_on : ContDiffOn ℝ ∞ (modulatedVelocity w p u) Ω := (hw.comp_contDiffOn hp).smul hu
  have hp_cd_on : ContDiffOn ℝ ∞ (modulatedPressure P p) Ω := hP_cd.comp_contDiffOn hp
  have hu_cd : ContDiff ℝ ∞ u_ext := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ K
    · exact (hu_cd_on.contDiffAt (hΩ.mem_nhds (hK_sub hx))).congr_of_eventuallyEq
        (Filter.Eventually.mono (hΩ.mem_nhds (hK_sub hx)) fun y hy ↦ Set.indicator_of_mem hy _)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
          fun y hy ↦ (hzero_off_K y hy).1)
  have hp_cd : ContDiff ℝ ∞ p_ext := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ K
    · exact (hp_cd_on.contDiffAt (hΩ.mem_nhds (hK_sub hx))).congr_of_eventuallyEq
        (Filter.Eventually.mono (hΩ.mem_nhds (hK_sub hx)) fun y hy ↦ Set.indicator_of_mem hy _)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
          fun y hy ↦ (hzero_off_K y hy).2)
  have hmod := (isSteadyEulerFlowOn_modulated hΩ heuler horth
    (fun t ↦ (hw.differentiable (by simp)).differentiableAt)
    (fun t ↦ hasDerivAt_pressurePrimitive hw.continuous c t)).1
  have heuler_ext : IsSteadyEulerFlow u_ext p_ext := by
    rw [isSteadyEulerFlow_iff]
    refine ⟨hu_cd.differentiable (by simp), hp_cd.differentiable (by simp), fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x ∈ K
      · have hev : u_ext =ᶠ[𝓝 x] modulatedVelocity w p u :=
          Filter.Eventually.mono (hΩ.mem_nhds (hK_sub hx)) fun y hy ↦ Set.indicator_of_mem hy _
        rw [pointwiseDiv_apply, hev.fderiv_eq, ← pointwiseDiv_apply]
        exact hmod.isClassicalDivergenceFreeOn.pointwiseDiv_eq_zero (hK_sub hx)
      · have hev : u_ext =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
            fun y hy ↦ (hzero_off_K y hy).1
        rw [pointwiseDiv_apply, hev.fderiv_eq]; simp
    · by_cases hx : x ∈ K
      · have hev_u : u_ext =ᶠ[𝓝 x] modulatedVelocity w p u :=
          Filter.Eventually.mono (hΩ.mem_nhds (hK_sub hx)) fun y hy ↦ Set.indicator_of_mem hy _
        have hev_p : p_ext =ᶠ[𝓝 x] modulatedPressure P p :=
          Filter.Eventually.mono (hΩ.mem_nhds (hK_sub hx)) fun y hy ↦ Set.indicator_of_mem hy _
        rw [directionalConvection_apply, hev_u.eq_of_nhds, hev_u.fderiv_eq, gradient,
          hev_p.fderiv_eq, ← gradient, ← directionalConvection_apply]
        exact hmod.momentum (hK_sub hx)
      · have hev_u : u_ext =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
            fun y hy ↦ (hzero_off_K y hy).1
        have hev_p : p_ext =ᶠ[𝓝 x] 0 :=
          Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hx)
            fun y hy ↦ (hzero_off_K y hy).2
        rw [directionalConvection_apply, hev_u.eq_of_nhds, hev_u.fderiv_eq, gradient,
          hev_p.fderiv_eq]; simp
  exact ⟨⟨hu_cd, hp_cd, hu_cs, hp_cs, heuler_ext⟩, htsupp_u, htsupp_p⟩
end PressureModulationFiniteDim

/-! ### 3. Three-dimensional bridges and Arnold isobaric tangency on `Vec3` -/

section ArnoldTangency3D
private lemma grad_apply_eq_fderiv_single {f : Vec3 → ℝ} (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  have h : ∇ f x i = ⟪∇ f x, single i 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma fderiv_coord_eq {w : Vec3 → Vec3} {x : Vec3} (hw : DifferentiableAt ℝ w x)
    (i : Fin 3) (v : Vec3) : fderiv ℝ (fun y ↦ w y i) x v = (fderiv ℝ w x v) i := by
  rw [show (fun y ↦ w y i) = (proj i : Vec3 →L[ℝ] ℝ) ∘ w from rfl,
    fderiv_comp x (proj i : Vec3 →L[ℝ] ℝ).differentiableAt hw, (proj i : Vec3 →L[ℝ] ℝ).fderiv]; rfl

/-- Bridge on `Vec3`: `spatialConvection` equals `directionalConvection` where $v$ is
differentiable. -/
theorem spatialConvection_eq_directionalConvection {u v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) : spatialConvection u v x = directionalConvection u v x := by
  ext i; rw [spatialConvection_apply, directionalConvection_apply, real_inner_comm,
    inner_gradient_left, fderiv_coord_eq hv]

/-- Product rule for the 3D curl:
$\nabla \times (f u)(x) = f(x) (\nabla \times u)(x) + \nabla f(x) \times u(x)$. -/
theorem vecCurl_smul_fun {f : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    vecCurl (fun y ↦ f y • u y) x = f x • vecCurl u x + euclideanCrossProduct (∇ f x) (u x) := by
  have hmul : ∀ k i : Fin 3, fderiv ℝ (fun y ↦ f y * u y k) x (single i 1) =
      f x * fderiv ℝ (fun y ↦ u y k) x (single i 1) + ∇ f x i * u x k := fun k i ↦ by
    have huk : DifferentiableAt ℝ (fun y ↦ u y k) x :=
      (proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hu
    rw [fderiv_fun_mul hf huk, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, grad_apply_eq_fderiv_single,
      mul_comm (u x k)]
  ext m; simp only [vecCurl_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hmul (curlIndexPair m).2 (curlIndexPair m).1, hmul (curlIndexPair m).1 (curlIndexPair m).2]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlIndexPair_zero,
    curlIndexPair_one, curlIndexPair_two, euclideanCrossProduct_apply_zero,
    euclideanCrossProduct_apply_one, euclideanCrossProduct_apply_two] <;> ring

/-- **Bernoulli gradient equals Lamb vector.** For a steady 3D Euler flow on an open set $\Omega$,
$\nabla B(x) = u(x) \times (\nabla \times u)(x)$. -/
theorem gradient_bernoulliFunction_eq_euclideanCrossProduct {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → Vec3} {p : Vec3 → ℝ} (heuler : IsSteadyEulerFlowOn Ω u p) {x : Vec3} (hx : x ∈ Ω) :
    ∇ (bernoulliFunction u p) x = euclideanCrossProduct (u x) (vecCurl u x) := by
  have hu : DifferentiableAt ℝ u x := heuler.differentiableOn_vel.differentiableAt (hΩ.mem_nhds hx)
  have hp : DifferentiableAt ℝ p x :=
    heuler.differentiableOn_pressure.differentiableAt (hΩ.mem_nhds hx)
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ 2) x := by
    rw [show (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ ⟪u y, u y⟫_ℝ from
      funext fun y ↦ (real_inner_self_eq_norm_sq (u y)).symm]; exact hu.inner ℝ hu
  have hgradB : ∇ (bernoulliFunction u p) x = ∇ p x + (1 / 2 : ℝ) • ∇ (fun y ↦ ‖u y‖ ^ 2) x := by
    rw [show bernoulliFunction u p = p + (1 / 2 : ℝ) • (fun y ↦ ‖u y‖ ^ 2) from
      funext fun y ↦ by simp [bernoulliFunction_apply],
      TauCeti.gradient_add hp (hnorm_diff.const_smul (1 / 2 : ℝ)), TauCeti.gradient_const_smul]
    simp
  have hlamb := spatialConvection_self_eq_half_gradient_norm_sq_sub_cross_of_differentiableAt hu
  rw [spatialConvection_eq_directionalConvection hu, heuler.momentum hx] at hlamb
  rw [hgradB]; ext i; have hi := congr_arg (fun v : Vec3 ↦ v i) hlamb
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Streamlines of a steady 3D Euler flow are orthogonal to $\nabla B$. -/
theorem inner_vel_gradient_bernoulliFunction_eq_zero {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → Vec3} {p : Vec3 → ℝ} (heuler : IsSteadyEulerFlowOn Ω u p) {x : Vec3} (hx : x ∈ Ω) :
    ⟪u x, ∇ (bernoulliFunction u p) x⟫_ℝ = 0 := by
  rw [gradient_bernoulliFunction_eq_euclideanCrossProduct hΩ heuler hx,
    inner_self_euclideanCrossProduct]

/-- Vortex lines of a steady 3D Euler flow are orthogonal to $\nabla B$. -/
theorem inner_vecCurl_gradient_bernoulliFunction_eq_zero {Ω : Set Vec3} (hΩ : IsOpen Ω)
    {u : Vec3 → Vec3} {p : Vec3 → ℝ} (heuler : IsSteadyEulerFlowOn Ω u p) {x : Vec3} (hx : x ∈ Ω) :
    ⟪vecCurl u x, ∇ (bernoulliFunction u p) x⟫_ℝ = 0 := by
  rw [gradient_bernoulliFunction_eq_euclideanCrossProduct hΩ heuler hx,
    inner_euclideanCrossProduct_self]

/-- **Arnold Isobaric Tangency Theorem.** If a steady 3D Euler flow $(u, p)$ satisfies
$B = \Phi \circ p$ near $x \in \Omega$ with $\Phi'(p(x)) = c \ne 0$, then both $u(x)$ and
$(\nabla \times u)(x)$ are orthogonal to $\nabla p(x)$. -/
theorem isPressureOrthogonal_and_vorticity_orthogonal_of_bernoulli_comp {Ω : Set Vec3}
    (hΩ : IsOpen Ω) {u : Vec3 → Vec3} {p : Vec3 → ℝ} {Φ : ℝ → ℝ} {c : ℝ}
    (heuler : IsSteadyEulerFlowOn Ω u p) {x : Vec3} (hx : x ∈ Ω)
    (hB : bernoulliFunction u p =ᶠ[𝓝 x] Φ ∘ p) (hΦ : HasDerivAt Φ c (p x)) (hc : c ≠ 0) :
    ⟪u x, ∇ p x⟫_ℝ = 0 ∧ ⟪vecCurl u x, ∇ p x⟫_ℝ = 0 := by
  have hp : DifferentiableAt ℝ p x :=
    heuler.differentiableOn_pressure.differentiableAt (hΩ.mem_nhds hx)
  have hgradB : ∇ (bernoulliFunction u p) x = c • ∇ p x := by
    rw [gradient, hB.fderiv_eq, ← gradient]; exact (hΦ.comp_hasGradientAt hp.hasGradientAt).gradient
  have hu0 := inner_vel_gradient_bernoulliFunction_eq_zero hΩ heuler hx
  have hcurl0 := inner_vecCurl_gradient_bernoulliFunction_eq_zero hΩ heuler hx
  rw [hgradB, real_inner_smul_right] at hu0 hcurl0
  exact ⟨(mul_eq_zero.mp hu0).resolve_left hc, (mul_eq_zero.mp hcurl0).resolve_left hc⟩

/-- Pressure modulation preserves isobaric tangency of vortex lines with respect to $\nabla p$. -/
theorem inner_vecCurl_modulatedVelocity_gradient_pressure_eq_zero {w : ℝ → ℝ} {u : Vec3 → Vec3}
    {p : Vec3 → ℝ} {x : Vec3} (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x)
    (hw : DifferentiableAt ℝ w (p x)) (hcurl : ⟪vecCurl u x, ∇ p x⟫_ℝ = 0) :
    ⟪vecCurl (modulatedVelocity w p u) x, ∇ p x⟫_ℝ = 0 := by
  have hcross_smul : euclideanCrossProduct (deriv w (p x) • ∇ p x) (u x) =
      deriv w (p x) • euclideanCrossProduct (∇ p x) (u x) := by
    rw [map_smul, LinearMap.smul_apply]
  have hwp : DifferentiableAt ℝ (fun y ↦ w (p y)) x := hw.comp x hp
  have hgrad_wp : ∇ (fun y ↦ w (p y)) x = deriv w (p x) • ∇ p x :=
    (hw.hasDerivAt.comp_hasGradientAt hp.hasGradientAt).gradient
  rw [show modulatedVelocity w p u = fun y ↦ w (p y) • u y from rfl,
    vecCurl_smul_fun hwp hu, hgrad_wp, hcross_smul, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, hcurl, mul_zero, zero_add,
    real_inner_comm (∇ p x) (euclideanCrossProduct (∇ p x) (u x)),
    inner_self_euclideanCrossProduct, mul_zero]

/-- Pressure modulation preserves isobaric tangency of vortex lines with respect to
$\nabla (P \circ p)$. -/
theorem inner_vecCurl_modulatedVelocity_gradient_modulatedPressure_eq_zero {w P : ℝ → ℝ}
    {u : Vec3 → Vec3} {p : Vec3 → ℝ} {x : Vec3} {c : ℝ} (hu : DifferentiableAt ℝ u x)
    (hp : DifferentiableAt ℝ p x) (hw : DifferentiableAt ℝ w (p x)) (hP : HasDerivAt P c (p x))
    (hcurl : ⟪vecCurl u x, ∇ p x⟫_ℝ = 0) :
    ⟪vecCurl (modulatedVelocity w p u) x, ∇ (modulatedPressure P p) x⟫_ℝ = 0 := by
  rw [show modulatedPressure P p = P ∘ p from rfl,
    (hP.comp_hasGradientAt hp.hasGradientAt).gradient, real_inner_smul_right,
    inner_vecCurl_modulatedVelocity_gradient_pressure_eq_zero hu hp hw hcurl, mul_zero]
end ArnoldTangency3D

/-! ### 4. Global three-dimensional virial identity -/

section VirialIdentity3D
/-- 3D virial flux vector field $F(x) = \langle x, u(x) \rangle\, u(x) + p(x)\, x$ on `Vec3`. -/
def virialField (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) : Vec3 := ⟪x, u x⟫_ℝ • u x + p x • x

theorem virialField_def (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) :
    virialField u p x = ⟪x, u x⟫_ℝ • u x + p x • x := rfl

@[simp, grind =] theorem virialField_apply (u : Vec3 → Vec3) (p : Vec3 → ℝ) (x : Vec3) :
    virialField u p x = ⟪x, u x⟫_ℝ • u x + p x • x := rfl

/-- Pointwise divergence of `virialField` for a steady incompressible Euler solution at $x$:
$\mathrm{div}(\langle x, u \rangle u + p x)(x) = \|u(x)\|^2 + 3 p(x)$. -/
theorem pointwiseDiv_virialField {u : Vec3 → Vec3} {p : Vec3 → ℝ} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : pointwiseDiv u x = 0) (hmom : directionalConvection u u x = -∇ p x) :
    pointwiseDiv (virialField u p) x = ‖u x‖ ^ 2 + 3 * p x := by
  have hinner : HasFDerivAt (fun y : Vec3 ↦ ⟪y, u y⟫_ℝ)
      ((innerSL ℝ (u x)) + (innerSL ℝ x).comp (fderiv ℝ u x)) x :=
    ((hasFDerivAt_id x).inner ℝ hu.hasFDerivAt).congr_fderiv (by
      ext v; simp [real_inner_comm, add_comm])
  have hsum : HasFDerivAt (virialField u p)
      ((⟪x, u x⟫_ℝ • fderiv ℝ u x +
          ((innerSL ℝ (u x)) + (innerSL ℝ x).comp (fderiv ℝ u x)).smulRight (u x)) +
        (p x • ContinuousLinearMap.id ℝ Vec3 + (fderiv ℝ p x).smulRight x)) x :=
    (hinner.smul hu.hasFDerivAt).add (hp.hasFDerivAt.smul (hasFDerivAt_id x))
  rw [pointwiseDiv_apply, hsum.fderiv]
  change LinearMap.trace ℝ Vec3
      ((⟪x, u x⟫_ℝ • (fderiv ℝ u x : Vec3 →ₗ[ℝ] Vec3) +
          (((innerSL ℝ (u x)) + (innerSL ℝ x).comp (fderiv ℝ u x)).smulRight (u x) :
            Vec3 →ₗ[ℝ] Vec3)) +
        (p x • (LinearMap.id : Vec3 →ₗ[ℝ] Vec3) +
          ((fderiv ℝ p x).smulRight x : Vec3 →ₗ[ℝ] Vec3))) = _
  rw [map_add, map_add, map_add, map_smul, map_smul, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
    LinearMap.trace_id]
  simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, ← pointwiseDiv_apply, hdiv, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, ← directionalConvection_apply, hmom, inner_neg_right,
    ← inner_gradient_left, real_inner_comm (∇ p x) x, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  ring

/-- Global divergence theorem on `Vec3`: every $C^1$ compactly supported vector field has
integrable divergence with zero integral. -/
theorem integral_pointwiseDiv_eq_zero {F : Vec3 → Vec3} (hF : ContDiff ℝ 1 F)
    (hF_cs : HasCompactSupport F) :
    Integrable (pointwiseDiv F) volume ∧ ∫ x : Vec3, pointwiseDiv F x = 0 := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] Vec3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ e.symm (F (e y))
  have hdivG := MeasureTheory.integral_divergence_eq_zero (n := 2) (F := ℝ)
    (e.symm.contDiff.comp (hF.comp e.contDiff))
    ((hF_cs.comp_homeomorph e.toHomeomorph).comp_left (map_zero e.symm))
  have hdiv_eq : ∀ y : Fin 3 → ℝ,
      (∑ i : Fin 3, fderiv ℝ G y (Pi.single i 1) i) = pointwiseDiv F (e y) := fun y ↦ by
    have hFy : DifferentiableAt ℝ F (e y) := hF.differentiable one_ne_zero (e y)
    rw [← spatialDiv_eq_pointwiseDiv hFy, PaperLib.Analysis.PDE.spatialDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : HasFDerivAt G (e.symm.toContinuousLinearMap.comp
        ((fderiv ℝ F (e y)).comp e.toContinuousLinearMap)) y :=
      (e.symm.hasFDerivAt.comp (e y) hFy.hasFDerivAt).comp y e.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      partialDeriv_apply, fderiv_coord_eq hFy]
    have hei : e (Pi.single i (1 : ℝ)) = single i (1 : ℝ) := by ext j; simp [e]
    change (e.symm (fderiv ℝ F (e y) (e (Pi.single i 1)))) i = _; rw [hei]; rfl
  have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨(he_mp.integrable_comp_emb he_emb).mp
    (hdivG.1.congr (Filter.Eventually.of_forall hdiv_eq)), ?_⟩
  rw [← he_mp.integral_comp he_emb (pointwiseDiv F)]
  exact (integral_congr_ae (Filter.Eventually.of_forall hdiv_eq)).symm.trans hdivG.2

/-- **Global 3D Virial Identity.** Every globally $C^1$, compactly supported classical steady
incompressible Euler flow $(u, p)$ on $\mathbb{R}^3$ satisfies
$\int_{\mathbb{R}^3} (\|u(x)\|^2 + 3 p(x))\,dx = 0$. -/
theorem integral_norm_sq_add_three_mul_pressure_eq_zero {u : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p) (hu_cs : HasCompactSupport u)
    (hp_cs : HasCompactSupport p) (heuler : IsSteadyEulerFlow u p) :
    ∫ x : Vec3, (‖u x‖ ^ 2 + 3 * p x) = 0 := by
  have hF_cd : ContDiff ℝ 1 (virialField u p) := by
    change ContDiff ℝ 1 (fun x : Vec3 ↦ ⟪x, u x⟫_ℝ • u x + p x • x)
    exact ((contDiff_id.inner ℝ hu).smul hu).add (hp.smul contDiff_id)
  have hF_cs : HasCompactSupport (virialField u p) := by
    change HasCompactSupport (fun x : Vec3 ↦ ⟪x, u x⟫_ℝ • u x + p x • x)
    exact (hu_cs.mono' fun x hx ↦
        by_contra fun h ↦ hx (by simp [image_eq_zero_of_notMem_tsupport h])).add
      (hp_cs.mono' fun x hx ↦
        by_contra fun h ↦ hx (by simp [image_eq_zero_of_notMem_tsupport h]))
  rw [show (fun x : Vec3 ↦ ‖u x‖ ^ 2 + 3 * p x) = pointwiseDiv (virialField u p) from
    funext fun x ↦ (pointwiseDiv_virialField (hu.differentiable one_ne_zero x)
      (hp.differentiable one_ne_zero x) ((isSteadyEulerFlow_iff.mp heuler).2.2.1 x)
      ((isSteadyEulerFlow_iff.mp heuler).2.2.2 x)).symm]
  exact (integral_pointwiseDiv_eq_zero hF_cd hF_cs).2
end VirialIdentity3D

/-! ### 5. Sublevel-volume right-continuity, Fubini identity, and unconditional linearity -/

section SublevelVolumeRigidity
/-- Sublevel-set Lebesgue volume $V_\Omega(c) = \mathrm{vol}(\{x \in \Omega \mid p(x) \le c\})$. -/
def sublevelVolumeOn (Ω : Set Vec3) (p : Vec3 → ℝ) (c : ℝ) : ℝ := volume.real {x ∈ Ω | p x ≤ c}

theorem sublevelVolumeOn_def (Ω : Set Vec3) (p : Vec3 → ℝ) (c : ℝ) :
    sublevelVolumeOn Ω p c = volume.real {x ∈ Ω | p x ≤ c} := rfl

/-- Global sublevel-set volume $V(c) = \mathrm{vol}(\{x \in \mathbb{R}^3 \mid p(x) \le c\})$. -/
def sublevelVolume (p : Vec3 → ℝ) (c : ℝ) : ℝ := volume.real {x : Vec3 | p x ≤ c}

theorem sublevelVolume_def (p : Vec3 → ℝ) (c : ℝ) :
    sublevelVolume p c = volume.real {x : Vec3 | p x ≤ c} := rfl

@[simp, grind =] theorem sublevelVolumeOn_univ (p : Vec3 → ℝ) (c : ℝ) :
    sublevelVolumeOn Set.univ p c = sublevelVolume p c := by simp [sublevelVolumeOn, sublevelVolume]

/-- Nonnegativity of `sublevelVolumeOn`. -/
theorem sublevelVolumeOn_nonneg (Ω : Set Vec3) (p : Vec3 → ℝ) (c : ℝ) :
    0 ≤ sublevelVolumeOn Ω p c := ENNReal.toReal_nonneg

/-- Monotonicity of `sublevelVolumeOn` when $\Omega$ has finite volume. -/
theorem sublevelVolumeOn_mono {Ω : Set Vec3} (hΩ : volume Ω < ⊤) (p : Vec3 → ℝ) :
    Monotone (sublevelVolumeOn Ω p) := fun _ _ hc ↦
  measureReal_mono (fun _ hx ↦ ⟨hx.1, hx.2.trans hc⟩)
    (ne_of_lt ((measure_mono (sep_subset Ω _)).trans_lt hΩ))

/-- Upper bound `sublevelVolumeOn Ω p c ≤ volume.real Ω` when `volume Ω < ⊤`. -/
theorem sublevelVolumeOn_le {Ω : Set Vec3} (hΩ : volume Ω < ⊤) (p : Vec3 → ℝ) (c : ℝ) :
    sublevelVolumeOn Ω p c ≤ volume.real Ω := measureReal_mono (sep_subset Ω _) (ne_of_lt hΩ)

/-- Right-continuity of `sublevelVolumeOn Ω p` at every $c \in \mathbb{R}$. -/
theorem continuousWithinAt_Ici_sublevelVolumeOn {Ω : Set Vec3} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ⊤) {p : Vec3 → ℝ} (hp_meas : Measurable p) (c : ℝ) :
    ContinuousWithinAt (sublevelVolumeOn Ω p) (Ici c) c := by
  let A : ℕ → Set Vec3 := fun n ↦ {x ∈ Ω | p x ≤ c + 1 / ((n : ℝ) + 1)}
  have hA_iInter : ⋂ n : ℕ, A n = {x ∈ Ω | p x ≤ c} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, A]
    refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
      fun ⟨hxΩ, hpx⟩ n ↦ ⟨hxΩ, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε; exact (h n).2.trans (by linarith)
  have hfin_c : volume {x ∈ Ω | p x ≤ c} ≠ ⊤ :=
    ne_of_lt ((measure_mono (sep_subset Ω _)).trans_lt hΩ_fin)
  have htend_enn : Tendsto (fun n : ℕ ↦ volume (A n)) atTop (𝓝 (volume {x ∈ Ω | p x ≤ c})) := by
    rw [← hA_iInter]; exact tendsto_measure_iInter_atTop
      (fun _ ↦ (hΩ_meas.inter (measurableSet_le hp_meas measurable_const)).nullMeasurableSet)
      (fun _ _ _ _ hx ↦ ⟨hx.1, hx.2.trans (by gcongr)⟩)
      ⟨0, ne_of_lt ((measure_mono (sep_subset Ω _)).trans_lt hΩ_fin)⟩
  have htend := (ENNReal.continuousAt_toReal hfin_c).tendsto.comp htend_enn
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hdist ↦ ?_⟩
  have hy_lt : y < c + 1 / ((N : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hdist; linarith
  have hmono := sublevelVolumeOn_mono hΩ_fin p; have hN0 := hN N le_rfl
  change dist (sublevelVolumeOn Ω p (c + 1 / ((N : ℝ) + 1))) (sublevelVolumeOn Ω p c) < ε at hN0
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (le_add_of_nonneg_right (by positivity))))]
    at hN0
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hy))]; linarith [hmono hy_lt.le]

/-- **Fubini–Tonelli modulation identity.** For measurable $\Omega \subseteq \mathbb{R}^3$ of finite
volume, measurable $p \ge 0$ on $\Omega$, $c_{\max} > 0$, and smooth $w$ supported inside
$[a, b] \subset (0, c_{\max})$,
$\int_\Omega (p\,w(p)^2 + P_{w, c_{\max}}(p)) =
-\int_0^{c_{\max}} (s (w^2)'(s) + 2 w(s)^2) V_\Omega(s)\,ds$. -/
theorem setIntegral_virial_modulation_eq {Ω : Set Vec3} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ⊤) {p : Vec3 → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x ∈ Ω, 0 ≤ p x) {c_max : ℝ} (hc_max : 0 < c_max) {w : ℝ → ℝ}
    (hw_cd : ContDiff ℝ ∞ w)
    (hw_supp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, w t = 0) :
    ∫ x in Ω, (p x * (w (p x)) ^ 2 + pressurePrimitive w c_max (p x)) =
      -∫ s in (0 : ℝ)..c_max,
        (s * deriv (fun t ↦ (w t) ^ 2) s + 2 * (w s) ^ 2) * sublevelVolumeOn Ω p s := by
  obtain ⟨_, b, _, _, hbc, hw0⟩ := hw_supp
  let g : ℝ → ℝ := fun t ↦ t * (w t) ^ 2 + pressurePrimitive w c_max t
  let g' : ℝ → ℝ := fun s ↦ s * deriv (fun t ↦ (w t) ^ 2) s + 2 * (w s) ^ 2
  have hw_sq_cd : ContDiff ℝ ∞ (fun t ↦ (w t) ^ 2) := hw_cd.pow 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h := ((hasDerivAt_id' s).fun_mul
        ((hw_sq_cd.differentiable (by simp) s).hasDerivAt)).fun_add
      (hasDerivAt_pressurePrimitive hw_cd.continuous c_max s)
    convert h using 1
    dsimp only [g']; ring
  have hg'_cont : Continuous g' :=
    (continuous_id.mul (hw_sq_cd.continuous_deriv (by simp))).add
      (continuous_const.mul (hw_cd.continuous.pow 2))
  have hw_ge_cmax : ∀ s, c_max ≤ s → w s = 0 :=
    fun s hs ↦ hw0 s (fun h ↦ not_lt_of_ge hs (h.2.trans_lt hbc))
  have hg_ge_cmax : ∀ t, c_max ≤ t → g t = 0 := fun t ht ↦ by
    simp only [g, hw_ge_cmax t ht, pressurePrimitive_eq_zero_of_le hw_ge_cmax ht]; ring
  have hg_rep : ∀ t : ℝ, 0 ≤ t → g t = -∫ s in Ioc 0 c_max, (if t ≤ s then g' s else 0) := by
    intro t ht; by_cases htc : t ≤ c_max
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hg_deriv s) (hg'_cont.intervalIntegrable t c_max)
      rw [hg_ge_cmax c_max le_rfl, zero_sub] at hftc
      have hint_eq : ∫ s in t..c_max, g' s = ∫ s in Ioc 0 c_max, (if t ≤ s then g' s else 0) := by
        rw [intervalIntegral.integral_of_le htc,
          show (fun s ↦ if t ≤ s then g' s else 0) = (Ici t).indicator g' by
            ext s; simp [Set.indicator, mem_Ici], setIntegral_indicator measurableSet_Ici]
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · rw [inter_eq_left.mpr (fun (_ : ℝ) (hs : _ ∈ Ioc 0 c_max) ↦ hs.1.le)]
        · rw [show Ioc 0 c_max ∩ Ici t = Icc t c_max by
            ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
            exact ⟨fun ⟨⟨_, hc⟩, hts⟩ ↦ ⟨hts, hc⟩,
              fun ⟨hts, hc⟩ ↦ ⟨⟨ht_pos.trans_le hts, hc⟩, hts⟩⟩, integral_Icc_eq_integral_Ioc]
      linarith
    · push Not at htc; rw [hg_ge_cmax t htc.le, setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        ite_eq_right_iff.mpr fun hts ↦ absurd (hts.trans hs.2) htc.not_ge, neg_zero]
  let μ : Measure Vec3 := volume.restrict Ω; let ν : Measure ℝ := volume.restrict (Ioc 0 c_max)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let K : Vec3 → ℝ → ℝ := fun x s ↦ if p x ≤ s then g' s else 0
  have hK_int : Integrable (Function.uncurry K) (μ.prod ν) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg'_cont.continuousOn (s := Icc 0 c_max))
    refine Integrable.mono' (integrable_const (max M 0))
      (Measurable.ite (measurableSet_le (hp_meas.comp measurable_fst) measurable_snd)
        (hg'_cont.measurable.comp measurable_snd) measurable_const).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioc : ∀ᵐ s ∂ν, s ∈ Ioc 0 c_max)] with ⟨_, s⟩ hs
    simp only [Function.uncurry_apply_pair, K]; split_ifs
    · exact (hM s ⟨hs.1.le, hs.2⟩).trans (le_max_left M 0)
    · simp
  have hlhs : ∫ x in Ω, g (p x) = -∫ x, (∫ s, K x s ∂ν) ∂μ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ_meas fun x hx ↦ hg_rep (p x) (hp_nonneg x hx)
  rw [show (fun x ↦ p x * (w (p x)) ^ 2 + pressurePrimitive w c_max (p x)) =
        fun x ↦ g (p x) from rfl,
    hlhs, MeasureTheory.integral_integral_swap hK_int, intervalIntegral.integral_of_le hc_max.le]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hset : {x : Vec3 | p x ≤ s} ∩ Ω = {x ∈ Ω | p x ≤ s} := by ext x; simp [and_comm]
  rw [show (fun x ↦ K x s) = ({x : Vec3 | p x ≤ s}).indicator (fun _ ↦ g' s) by
      ext x; simp [K, Set.indicator],
    integral_indicator_const _ (measurableSet_le hp_meas measurable_const), smul_eq_mul, mul_comm,
    Measure.real_def, Measure.restrict_apply (measurableSet_le hp_meas measurable_const),
    hset, sublevelVolumeOn_def, Measure.real_def]

private lemma deriv_smoothTransition_nonneg (u : ℝ) : 0 ≤ deriv Real.smoothTransition u := by
  refine ge_of_tendsto (((Real.smoothTransition.contDiff (n := 1)).differentiable
    one_ne_zero u).hasDerivAt).tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith)))

private lemma integral_deriv_smoothTransition :
    ∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u = 1 := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (hcd.differentiable one_ne_zero u).hasDerivAt)
    ((hcd.continuous_deriv le_rfl).intervalIntegrable 0 1)

private lemma smooth_bump_on_Icc {a b c_max : ℝ} (ha : 0 < a) (hbc : b < c_max) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ t ∈ Icc a b, χ t = 1) ∧ (∀ t ∉ Icc (a / 2) ((b + c_max) / 2), χ t = 0) := by
  let a' := a / 2; let b' := (b + c_max) / 2
  have ha'a : 0 < a - a' := by simp only [a']; linarith
  have hbb' : 0 < b' - b := by simp only [b']; linarith
  refine ⟨fun t ↦ Real.smoothTransition ((t - a') / (a - a')) *
      Real.smoothTransition ((b' - t) / (b' - b)),
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha'a).mpr (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hbb').mpr (by linarith [ht.2])), mul_one]
  · dsimp only; by_cases hle : t ≤ a'
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'a.le), zero_mul]
    · push Not at hle
      have hge : b' ≤ t := le_of_not_gt fun hlt ↦ ht ⟨hle.le, hlt.le⟩
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hbb'.le), mul_zero]

private lemma integral_deriv_mul_div_eq_zero_of_virial {c_max : ℝ} (hc_max : 0 < c_max)
    {V : ℝ → ℝ} (hV_mono : Monotone V) (hV_nonneg : ∀ s, 0 ≤ V s)
    (hvirial : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, w t = 0) →
      ∫ s in (0 : ℝ)..c_max, (s * deriv (fun t ↦ (w t) ^ 2) s + 2 * (w s) ^ 2) * V s = 0)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_supp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, ψ t = 0) :
    ∫ s in (0 : ℝ)..c_max, deriv ψ s * (V s / s) = 0 := by
  obtain ⟨a, b, ha, hab, hbc, hψ0⟩ := hψ_supp
  obtain ⟨χ, hχ_cd, hχ_one, hχ_out⟩ := smooth_bump_on_Icc ha hbc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ_cd.continuous.continuousOn (s := Icc a b))
  let M : ℝ := 2 * max B 0 / a ^ 2 + 1; have hM_pos : 0 < M := by positivity
  let r : ℝ → ℝ := fun s ↦ ψ s / (M * s ^ 2)
  have hr_out : ∀ s ∉ Icc a b, r s = 0 := fun s hs ↦ by simp [r, hψ0 s hs]
  have hr_cd : ContDiff ℝ ∞ r := contDiff_iff_contDiffAt.mpr fun s ↦ by
    by_cases hs : s < a
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((gt_mem_nhds hs).mono fun t ht ↦ hr_out t fun h ↦ not_lt_of_ge h.1 ht)
    · push Not at hs; have hs_pos : 0 < s := ha.trans_le hs
      exact hψ_cd.contDiffAt.div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by positivity)
  have hr_pos : ∀ s : ℝ, 0 < 1 + r s := fun s ↦ by
    by_cases hs : s ∈ Icc a b
    · have hs_pos : 0 < s := ha.trans_le hs.1
      have hψ_le : |ψ s| ≤ max B 0 := (hB s hs).trans (le_max_left B 0)
      have hden : 2 * max B 0 < M * s ^ 2 := by
        have h1 : 2 * max B 0 + a ^ 2 = M * a ^ 2 := by simp only [M]; field_simp [ha.ne']
        have hsq : a ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [hs.1, ha]) hs.1
        linarith [mul_le_mul_of_nonneg_left hsq hM_pos.le, sq_pos_of_pos ha]
      have habs : |r s| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < M * s ^ 2), div_lt_iff₀ (by positivity)]
        linarith
      linarith [(abs_lt.mp habs).1]
    · rw [hr_out s hs, add_zero]; exact zero_lt_one
  let w₁ : ℝ → ℝ := fun s ↦ χ s * Real.sqrt (1 + r s); let w₂ : ℝ → ℝ := χ
  have hw₁_cd : ContDiff ℝ ∞ w₁ := hχ_cd.mul (contDiff_iff_contDiffAt.mpr fun s ↦
    (contDiffAt_const.add hr_cd.contDiffAt).sqrt (hr_pos s).ne')
  have h1 := hvirial w₁ hw₁_cd ⟨a / 2, (b + c_max) / 2, by linarith, by linarith, by linarith,
    fun t ht ↦ by simp [w₁, hχ_out t ht]⟩
  have h2 := hvirial w₂ hχ_cd
    ⟨a / 2, (b + c_max) / 2, by linarith, by linarith, by linarith, hχ_out⟩
  have hV_int : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun s ↦ f s * V s) volume 0 c_max := fun f hf ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc 0 c_max))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc_max.le]
    refine Integrable.mono' (integrableOn_const (C := max C 0 * V c_max)
      (hs := measure_Ioc_lt_top.ne)) (hf.measurable.mul hV_mono.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV_nonneg s)]
    exact mul_le_mul ((hC s ⟨hs.1.le, hs.2⟩).trans (le_max_left C 0))
      (hV_mono hs.2) (hV_nonneg s) (le_max_right C 0)
  have hcont_op : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      Continuous (fun s ↦ s * deriv (fun t ↦ (w t) ^ 2) s + 2 * (w s) ^ 2) := fun w hw ↦
    (continuous_id.mul ((hw.pow 2).continuous_deriv (by simp))).add
      (continuous_const.mul (hw.continuous.pow 2))
  have hsub : (∫ s in (0 : ℝ)..c_max,
      ((s * deriv (fun t ↦ (w₁ t) ^ 2) s + 2 * (w₁ s) ^ 2) * V s -
        (s * deriv (fun t ↦ (w₂ t) ^ 2) s + 2 * (w₂ s) ^ 2) * V s)) = 0 := by
    rw [intervalIntegral.integral_sub (hV_int _ (hcont_op w₁ hw₁_cd))
      (hV_int _ (hcont_op w₂ hχ_cd)), h1, h2, sub_self]
  have hsq_diff : ∀ t : ℝ, (w₁ t) ^ 2 - (w₂ t) ^ 2 = r t := fun t ↦ by
    simp only [w₁, w₂, mul_pow, Real.sq_sqrt (hr_pos t).le]
    by_cases ht : t ∈ Icc a b; · rw [hχ_one t ht]; ring
    · rw [hr_out t ht]; ring
  have hpoint : ∀ s ∈ Ioc 0 c_max,
      ((s * deriv (fun t ↦ (w₁ t) ^ 2) s + 2 * (w₁ s) ^ 2) * V s -
        (s * deriv (fun t ↦ (w₂ t) ^ 2) s + 2 * (w₂ s) ^ 2) * V s) =
      (1 / M) * (deriv ψ s * (V s / s)) := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hd1 : HasDerivAt (fun t ↦ t ^ 2 * (w₁ t) ^ 2)
        (s * (s * deriv (fun t ↦ (w₁ t) ^ 2) s + 2 * (w₁ s) ^ 2)) s := by
      convert hpow.fun_mul ((hw₁_cd.pow 2).differentiable (by simp) s).hasDerivAt using 1; ring
    have hd2 : HasDerivAt (fun t ↦ t ^ 2 * (w₂ t) ^ 2)
        (s * (s * deriv (fun t ↦ (w₂ t) ^ 2) s + 2 * (w₂ s) ^ 2)) s := by
      convert hpow.fun_mul ((hχ_cd.pow 2).differentiable (by simp) s).hasDerivAt using 1; ring
    have hev : (fun t ↦ t ^ 2 * (w₁ t) ^ 2 - t ^ 2 * (w₂ t) ^ 2) =ᶠ[𝓝 s] fun t ↦ (1 / M) * ψ t :=
      (lt_mem_nhds hs_pos).mono fun t (ht : 0 < t) ↦ by
        dsimp only; rw [← mul_sub, hsq_diff t]; simp only [r]; field_simp [ht.ne', hM_pos.ne']
    have heq_d := ((hd1.fun_sub hd2).congr_of_eventuallyEq hev.symm).unique
      ((hψ_cd.differentiable (by simp) s).hasDerivAt.const_mul (1 / M))
    have hfactor : (s * deriv (fun t ↦ (w₁ t) ^ 2) s + 2 * (w₁ s) ^ 2) -
        (s * deriv (fun t ↦ (w₂ t) ^ 2) s + 2 * (w₂ s) ^ 2) = (1 / M) * deriv ψ s / s := by
      rw [eq_div_iff hs_pos.ne']; linarith
    rw [← sub_mul, hfactor]; ring
  rw [intervalIntegral.integral_of_le hc_max.le, setIntegral_congr_fun measurableSet_Ioc hpoint,
    integral_const_mul, ← intervalIntegral.integral_of_le hc_max.le] at hsub
  exact (mul_eq_zero.mp hsub).resolve_left (by positivity)

private lemma integral_smoothTransition_avg_eq {c_max : ℝ} (hc_max : 0 < c_max)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ a b, 0 < a → a ≤ b → b < c_max → ∃ M, ∀ s ∈ Icc a b, |g s| ≤ M)
    (hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, ψ t = 0) →
      ∫ s in (0 : ℝ)..c_max, deriv ψ s * g s = 0)
    {s₁ s₂ ε : ℝ} (hs₁ : s₁ ∈ Ioo 0 c_max) (hs₂ : s₂ ∈ Ioo 0 c_max)
    (hε : 0 < ε) (hε1 : s₁ + ε < s₂) (hε2 : s₂ + ε < c_max) :
    ∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₁ + ε * u) =
      ∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + ε * u) := by
  let φ := Real.smoothTransition
  have hφ_cd : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ_dcont : Continuous (deriv φ) := hφ_cd.continuous_deriv (by simp)
  let ψ : ℝ → ℝ := fun t ↦ φ ((t - s₁) / ε) * (1 - φ ((t - s₂) / ε))
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (hφ_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)).mul
      (contDiff_const.sub (hφ_cd.comp ((contDiff_id.sub contDiff_const).div_const ε)))
  have hψ_out : ∀ t ∉ Icc s₁ (s₂ + ε), ψ t = 0 := fun t ht ↦ by
    by_cases hle : t ≤ s₁
    · have h1 : (t - s₁) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      simp [ψ, φ, Real.smoothTransition.zero_of_nonpos h1]
    · push Not at hle; have hge : s₂ + ε ≤ t := le_of_not_gt fun hlt ↦ ht ⟨hle.le, hlt.le⟩
      have h2 : 1 ≤ (t - s₂) / ε := (one_le_div hε).mpr (by linarith)
      simp [ψ, φ, Real.smoothTransition.one_of_one_le h2]
  have hψ_d_eq : ∀ t : ℝ, deriv ψ t =
      (if t ∈ Ioo s₁ (s₁ + ε) then (1 / ε) * deriv φ ((t - s₁) / ε) else 0) -
      (if t ∈ Ioo s₂ (s₂ + ε) then (1 / ε) * deriv φ ((t - s₂) / ε) else 0) := fun t ↦ by
    have hd_shift : ∀ s₀ : ℝ, HasDerivAt (fun x ↦ φ ((x - s₀) / ε))
        ((1 / ε) * deriv φ ((t - s₀) / ε)) t := fun s₀ ↦ by
      simpa only [Function.comp_def, id_eq, mul_comm (deriv φ ((t - s₀) / ε))] using
        ((hφ_cd.differentiable (by simp) ((t - s₀) / ε)).hasDerivAt).comp t
          (((hasDerivAt_id t).sub_const s₀).div_const ε)
    have hd2 : HasDerivAt (fun x ↦ 1 - φ ((x - s₂) / ε))
        (-((1 / ε) * deriv φ ((t - s₂) / ε))) t := by
      simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hd_shift s₂)
    have hzero_φ : ∀ s₀ x : ℝ, x ∉ Ioo s₀ (s₀ + ε) → deriv φ ((x - s₀) / ε) = 0 := fun s₀ x hx ↦ by
      rcases le_or_gt x s₀ with hle | hgt
      · rcases lt_or_eq_of_le hle with hlt | rfl
        · have hneg : (x - s₀) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
          have hev : φ =ᶠ[𝓝 ((x - s₀) / ε)] 0 :=
            (gt_mem_nhds hneg).mono fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
          rw [hev.deriv_eq]; simp
        · rw [sub_self, zero_div]; exact IsLocalMin.deriv_eq_zero <|
            Filter.Eventually.of_forall fun y ↦ by simpa [φ] using Real.smoothTransition.nonneg y
      · have hge : s₀ + ε ≤ x := le_of_not_gt fun hlt ↦ hx ⟨hgt, hlt⟩
        rcases lt_or_eq_of_le hge with hlt | rfl
        · have hgt1 : 1 < (x - s₀) / ε := (one_lt_div hε).mpr (by linarith)
          have hev : φ =ᶠ[𝓝 ((x - s₀) / ε)] fun _ ↦ 1 :=
            (lt_mem_nhds hgt1).mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le
          rw [hev.deriv_eq]; simp
        · rw [add_sub_cancel_left, div_self hε.ne']; exact IsLocalMax.deriv_eq_zero <|
            Filter.Eventually.of_forall fun y ↦ by simpa [φ] using Real.smoothTransition.le_one y
    have hprod : HasDerivAt ψ (((1 / ε) * deriv φ ((t - s₁) / ε)) * (1 - φ ((t - s₂) / ε)) +
        φ ((t - s₁) / ε) * (-((1 / ε) * deriv φ ((t - s₂) / ε)))) t := (hd_shift s₁).mul hd2
    rw [hprod.deriv]; by_cases h1 : t ∈ Ioo s₁ (s₁ + ε)
    · have h2 : t ∉ Ioo s₂ (s₂ + ε) := fun h ↦ by linarith [h1.2, h.1]
      have hφ2 : φ ((t - s₂) / ε) = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [h1.2]) hε.le)
      simp only [h1, h2, ↓reduceIte, hzero_φ s₂ t h2, hφ2]; ring
    · by_cases h2 : t ∈ Ioo s₂ (s₂ + ε)
      · have hφ1 : φ ((t - s₁) / ε) = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith [h2.1]))
        simp only [h1, h2, ↓reduceIte, hzero_φ s₁ t h1, hφ1]; ring
      · simp only [h1, h2, ↓reduceIte, hzero_φ s₁ t h1, hzero_φ s₂ t h2]; ring
  have hint_part : ∀ s₀ : ℝ, s₀ ∈ Ioo 0 c_max → s₀ + ε < c_max →
      IntegrableOn (fun t ↦
          (if t ∈ Ioo s₀ (s₀ + ε) then (1 / ε) * deriv φ ((t - s₀) / ε) else 0) * g t)
        (Ioc 0 c_max) volume ∧
      ∫ t in Ioc 0 c_max,
        (if t ∈ Ioo s₀ (s₀ + ε) then (1 / ε) * deriv φ ((t - s₀) / ε) else 0) * g t =
        ∫ u in (0 : ℝ)..1, deriv φ u * g (s₀ + ε * u) := fun s₀ hs₀ hs₀ε ↦ by
    obtain ⟨Mg, hMg⟩ := hg_bdd s₀ (s₀ + ε) hs₀.1 (by linarith) hs₀ε
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_dcont.continuousOn (s := Icc 0 1))
    have hsub_oo : Ioo s₀ (s₀ + ε) ⊆ Ioc 0 c_max :=
      fun t ht ↦ ⟨hs₀.1.trans ht.1, ht.2.le.trans hs₀ε.le⟩
    refine ⟨Integrable.mono' (integrableOn_const (C := (1 / ε) * max Md 0 * max Mg 0)
        (hs := measure_Ioc_lt_top.ne))
        ((Measurable.ite measurableSet_Ioo (measurable_const.mul (hφ_dcont.measurable.comp
          ((measurable_id.sub measurable_const).div_const ε))) measurable_const).mul
          hg_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_), ?_⟩
    · by_cases ht : t ∈ Ioo s₀ (s₀ + ε)
      · simp only [ht, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / ε)]
        have hu : (t - s₀) / ε ∈ Icc 0 1 :=
          ⟨div_nonneg (by linarith [ht.1]) hε.le, (div_le_one hε).mpr (by linarith [ht.2])⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hMd _ hu).trans (le_max_left Md 0))
          (by positivity)) ((hMg t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left Mg 0))
          (abs_nonneg _) (by positivity)
      · simp only [ht, ↓reduceIte, zero_mul, norm_zero]; positivity
    · rw [show (fun t ↦ (if t ∈ Ioo s₀ (s₀ + ε) then (1 / ε) * deriv φ ((t - s₀) / ε) else 0) *
            g t) = (Ioo s₀ (s₀ + ε)).indicator (fun t ↦ (1 / ε) * deriv φ ((t - s₀) / ε) * g t) by
          ext t; by_cases ht : t ∈ Ioo s₀ (s₀ + ε) <;> simp [ht],
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_oo,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hchg := intervalIntegral.integral_comp_mul_add
        (f := fun t ↦ (1 / ε) * deriv φ ((t - s₀) / ε) * g t) (a := (0 : ℝ)) (b := 1) hε.ne' s₀
      simp only [mul_zero, zero_add, mul_one, add_comm ε s₀, smul_eq_mul] at hchg
      rw [show (fun u ↦ (1 / ε) * deriv φ ((ε * u + s₀ - s₀) / ε) * g (ε * u + s₀)) =
          fun u ↦ (1 / ε) * (deriv φ u * g (s₀ + ε * u)) from funext fun u ↦ by
        rw [add_sub_cancel_right, mul_div_cancel_left₀ u hε.ne', add_comm (ε * u) s₀]; ring,
        intervalIntegral.integral_const_mul] at hchg
      simp only [one_div] at hchg ⊢; exact mul_left_cancel₀ (inv_ne_zero hε.ne') hchg.symm
  have hψ_zero := hzero ψ hψ_cd ⟨s₁, s₂ + ε, hs₁.1, by linarith, hε2, hψ_out⟩
  have hp1 := hint_part s₁ hs₁ (hε1.trans hs₂.2); have hp2 := hint_part s₂ hs₂ hε2
  rw [intervalIntegral.integral_of_le hc_max.le,
    show ∫ t in Ioc 0 c_max, deriv ψ t * g t = _ - _ from
      (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [hψ_d_eq t, sub_mul]).trans
        (integral_sub hp1.1 hp2.1), hp1.2, hp2.2] at hψ_zero
  linarith

private lemma abs_integral_smoothTransition_avg_sub_le {g : ℝ → ℝ} (hg_meas : Measurable g)
    {s₀ η : ℝ} (hg_rc : ContinuousWithinAt g (Ici s₀) s₀) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      |(∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₀ + ε * u)) - g s₀| ≤ η := by
  let φ := Real.smoothTransition
  have hφ_dcont : Continuous (deriv φ) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨ε₀, hε₀, hrc⟩ := Metric.continuousWithinAt_iff.mp hg_rc η hη
  refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, |g (s₀ + ε * u) - g s₀| ≤ η := fun u hu ↦ by
    have hmem : s₀ + ε * u ∈ Ici s₀ := by simp only [mem_Ici]; linarith [mul_nonneg hε.le hu.1]
    have hdist : dist (s₀ + ε * u) s₀ < ε₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hε.le hu.1)]
      exact (mul_le_of_le_one_right hε.le hu.2).trans_lt hε_lt
    exact (hrc hmem hdist).le
  have hint1 : IntervalIntegrable (fun u ↦ deriv φ u * g (s₀ + ε * u)) volume 0 1 := by
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hφ_dcont.continuousOn (s := Icc 0 1))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := max Md 0 * (|g s₀| + η))
      (hs := measure_Ioc_lt_top.ne)) (hφ_dcont.measurable.mul (hg_meas.comp
        (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    have hgu : |g (s₀ + ε * u)| ≤ |g s₀| + η := by
      linarith [hbound u ⟨hu.1.le, hu.2⟩, abs_sub_abs_le_abs_sub (g (s₀ + ε * u)) (g s₀)]
    exact mul_le_mul ((hMd u ⟨hu.1.le, hu.2⟩).trans (le_max_left Md 0)) hgu
      (abs_nonneg _) (le_max_right Md 0)
  have hint2 : IntervalIntegrable (fun u ↦ deriv φ u * g s₀) volume 0 1 :=
    (hφ_dcont.mul continuous_const).intervalIntegrable 0 1
  rw [show g s₀ = ∫ u in (0 : ℝ)..1, deriv φ u * g s₀ by
      rw [intervalIntegral.integral_mul_const, integral_deriv_smoothTransition, one_mul],
    ← intervalIntegral.integral_sub hint1 hint2]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  calc ∫ u in (0 : ℝ)..1, |deriv φ u * g (s₀ + ε * u) - deriv φ u * g s₀|
      ≤ ∫ u in (0 : ℝ)..1, deriv φ u * η :=
        intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2).abs
          ((hφ_dcont.mul continuous_const).intervalIntegrable 0 1) fun u hu ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (deriv_smoothTransition_nonneg u)]
            exact mul_le_mul_of_nonneg_left (hbound u hu) (deriv_smoothTransition_nonneg u)
    _ = η := by rw [intervalIntegral.integral_mul_const, integral_deriv_smoothTransition, one_mul]

private lemma eq_of_integral_deriv_mul_eq_zero {c_max : ℝ} (hc_max : 0 < c_max)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ a b, 0 < a → a ≤ b → b < c_max → ∃ M, ∀ s ∈ Icc a b, |g s| ≤ M)
    (hg_rc : ∀ s ∈ Ioo 0 c_max, ContinuousWithinAt g (Ici s) s)
    (hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, ψ t = 0) →
      ∫ s in (0 : ℝ)..c_max, deriv ψ s * g s = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo 0 c_max) (hs₂ : s₂ ∈ Ioo 0 c_max) (h12 : s₁ < s₂) :
    g s₁ = g s₂ := by
  by_contra hne
  have hpos : 0 < |g s₁ - g s₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ε₁, hε₁, hc1⟩ := abs_integral_smoothTransition_avg_sub_le hg_meas (hg_rc s₁ hs₁)
    (show 0 < |g s₁ - g s₂| / 3 by positivity)
  obtain ⟨ε₂, hε₂, hc2⟩ := abs_integral_smoothTransition_avg_sub_le hg_meas (hg_rc s₂ hs₂)
    (show 0 < |g s₁ - g s₂| / 3 by positivity)
  set δ := min ((s₂ - s₁) / 2) ((c_max - s₂) / 2)
  set m := min δ (min ε₁ ε₂)
  have hm : 0 < m := lt_min (lt_min (by linarith) (by linarith [hs₂.2])) (lt_min hε₁ hε₂)
  have hε : 0 < m / 2 := by positivity
  have hε_δ : m / 2 < δ := by linarith [min_le_left δ (min ε₁ ε₂)]
  have h1 := hc1 (m / 2) hε (by linarith [(min_le_right δ (min ε₁ ε₂)).trans (min_le_left ε₁ ε₂)])
  have h2 := hc2 (m / 2) hε (by linarith [(min_le_right δ (min ε₁ ε₂)).trans (min_le_right ε₁ ε₂)])
  have heq := integral_smoothTransition_avg_eq hc_max hg_meas hg_bdd hzero hs₁ hs₂ hε
    (by linarith [hε_δ.trans_le (min_le_left ((s₂ - s₁) / 2) _)])
    (by linarith [hε_δ.trans_le (min_le_right ((s₂ - s₁) / 2) _)])
  have htri : |g s₁ - g s₂| ≤
      |(∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₁ + (m / 2) * u)) - g s₁| +
      |(∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + (m / 2) * u)) - g s₂| := by
    rw [heq, show g s₁ - g s₂ =
        ((∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + (m / 2) * u)) - g s₂) -
        ((∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + (m / 2) * u)) - g s₁) by ring]
    linarith [abs_sub
      ((∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + (m / 2) * u)) - g s₂)
      ((∫ u in (0 : ℝ)..1, deriv Real.smoothTransition u * g (s₂ + (m / 2) * u)) - g s₁)]
  linarith

/-- **Unconditional Sublevel-Volume Linearity Theorem.** For measurable $\Omega \subseteq
\mathbb{R}^3$ with finite volume, measurable $p \ge 0$ on $\Omega$ with $V_\Omega(0) = 0$, and
$c_{\max} > 0$, if $\int_\Omega (p\,w(p)^2 + P_{w, c_{\max}}(p))\,dx = 0$ for every
$w \in C_c^\infty(0, c_{\max})$, then unconditionally there exists $C \ge 0$ such that
$V_\Omega(c) = C c$ on $[0, c_{\max})$. -/
theorem sublevelVolumeOn_linear_of_virial_modulation {Ω : Set Vec3} (hΩ_meas : MeasurableSet Ω)
    (hΩ_fin : volume Ω < ⊤) {p : Vec3 → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x ∈ Ω, 0 ≤ p x) (hV0 : sublevelVolumeOn Ω p 0 = 0) {c_max : ℝ}
    (hc_max : 0 < c_max) (hvirial : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, w t = 0) →
      ∫ x in Ω, (p x * (w (p x)) ^ 2 + pressurePrimitive w c_max (p x)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Ico 0 c_max, sublevelVolumeOn Ω p c = C * c := by
  let V := sublevelVolumeOn Ω p; have hV_mono : Monotone V := sublevelVolumeOn_mono hΩ_fin p
  have hV_nonneg : ∀ s, 0 ≤ V s := sublevelVolumeOn_nonneg Ω p
  have hvirial_int : ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, w t = 0) →
      ∫ s in (0 : ℝ)..c_max, (s * deriv (fun t ↦ (w t) ^ 2) s + 2 * (w s) ^ 2) * V s = 0 :=
    fun w hw hsupp ↦ by
      have h := setIntegral_virial_modulation_eq hΩ_meas hΩ_fin hp_meas hp_nonneg hc_max hw hsupp
      rw [hvirial w hw hsupp] at h; linarith
  let g : ℝ → ℝ := fun s ↦ V s / s
  have hg_meas : Measurable g := hV_mono.measurable.div measurable_id
  have hg_bdd : ∀ a b, 0 < a → a ≤ b → b < c_max → ∃ M, ∀ s ∈ Icc a b, |g s| ≤ M :=
    fun a b ha _ _ ↦ ⟨volume.real Ω / a, fun s hs ↦ by
      have hs_pos : 0 < s := ha.trans_le hs.1
      rw [abs_of_nonneg (div_nonneg (hV_nonneg s) hs_pos.le)]
      exact (div_le_div_of_nonneg_right (sublevelVolumeOn_le hΩ_fin p s) hs_pos.le).trans
        (div_le_div_of_nonneg_left ENNReal.toReal_nonneg ha hs.1)⟩
  have hg_rc : ∀ s ∈ Ioo 0 c_max, ContinuousWithinAt g (Ici s) s := fun s hs ↦
    (continuousWithinAt_Ici_sublevelVolumeOn hΩ_meas hΩ_fin hp_meas s).div
      continuousWithinAt_id hs.1.ne'
  let c₀ : ℝ := c_max / 2
  have hc₀ : c₀ ∈ Ioo 0 c_max := ⟨by positivity, by simp only [c₀]; linarith⟩
  refine ⟨g c₀, div_nonneg (hV_nonneg c₀) hc₀.1.le, fun c hc ↦ ?_⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · simp [hV0]
  · have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
        (∃ a b, 0 < a ∧ a ≤ b ∧ b < c_max ∧ ∀ t ∉ Icc a b, ψ t = 0) →
        ∫ s in (0 : ℝ)..c_max, deriv ψ s * g s = 0 := fun ψ hψ hs ↦
      integral_deriv_mul_div_eq_zero_of_virial hc_max hV_mono hV_nonneg hvirial_int hψ hs
    have hgc : g c = g c₀ := by
      rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      · exact eq_of_integral_deriv_mul_eq_zero hc_max hg_meas hg_bdd hg_rc hzero
          ⟨hc_pos, hc.2⟩ hc₀ hlt
      · rfl
      · exact (eq_of_integral_deriv_mul_eq_zero hc_max hg_meas hg_bdd hg_rc hzero
          hc₀ ⟨hc_pos, hc.2⟩ hgt).symm
    simpa only [g, div_mul_cancel₀ _ hc_pos.ne'] using congr_arg (· * c) hgc
end SublevelVolumeRigidity

end TauCeti.PDE
