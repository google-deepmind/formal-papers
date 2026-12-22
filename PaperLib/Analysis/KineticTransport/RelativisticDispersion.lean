module

public import PaperLib.Analysis.KineticTransport.DispersiveMoment
public import PaperLib.Analysis.KineticTransport.KernelInterpolation
public import PaperLib.Analysis.KineticTransport.RelativisticVelocity
public import PaperLib.Analysis.NonlinearKineticDecoupling.VelocityDispersion
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Relativistic Free-Flow Dispersion, Velocity-Ball Change of Variables, and Boundary $C^1$ Extension

In Lean with standard axioms, reusable phase-space shear bridges, $L^1$ conservation,
arbitrary-dimension $(1 + t)^{-d}$ dispersive decay, velocity-range change of variables, and
boundary $C^1$ extension estimates on general real normed/inner product spaces `E` for the
relativistic and interpolated Vlasov free flow $x - t v_{c,\theta}(p)$:

1. **Interpolated free-flow operator and kinetic-flow shear bridges**: definition of
   `KineticTransport.interpFreeFlowIntegral` over an arbitrary measure $\mu$ on $E$, bridge
   lemmas identifying `MeasureTheory.kineticFlow (interpVelocity ...)` with
   `KineticTransport.freeTransportEquiv` ($c = \infty$) and
   `MeasureTheory.kineticFlow MeasureTheory.relativisticVelocity` ($c = 1, \theta = 1$),
   and $L^1$ conservation / integral invariance via `MeasureTheory.measurePreserving_kineticFlow`.
2. **Uniform-in-$(c, \theta)$ $(1 + t)^{-d}$ dispersive $L^\infty_x$ decay**: on any
   finite-dimensional real inner product space $E$ ($d = \dim_{\mathbb{R}} E$) with Haar measure
   $\mu$, $1 \le c$, $\theta \in [0, 1]$, $s > d$, and $t \ge 0$,
   $\|T_c^\theta[h](t, x)\| \le 2^d \max(\int \langle p \rangle^{-(d+2)},
   \int \langle y \rangle^{-s}) (1 + t)^{-d} M$ under
   $\langle x \rangle^s \langle p \rangle^{d+2} \|h(x, p)\| \le M$, plus the 3D specialization.
3. **Velocity-ball change of variables and boundary $C^1$ extension**: exact change of variables
   $z = x - t v_c(p)$ ($t > 0$, $1 \le c$, $\dim_{\mathbb{R}} E > 0$) onto $x - t B_c(0)$ with
   weight $(1 - c^{-2}\|q\|^2)^{-(d+2)/2}$, and global $C^1$ extension on an arbitrary real
   normed space $E$ across $\partial B_c(0)$ under $(1 - c^{-2}\|q\|^2)^{3/2}$ value decay and
   $(1 - c^{-2}\|q\|^2)$ derivative decay.
4. **Non-vacuity and sharpness witnesses**: exact Gaussian free-flow formula, 3D weighted dispersive
   bounds for Gaussian and rational-decay profiles, and logarithmic divergence at $s = 3$.

## Main declarations

* `KineticTransport.interpFreeFlowIntegral`, `KineticTransport.interpFreeFlowIntegral_def`,
  `KineticTransport.interpFreeFlowIntegral_apply`, `KineticTransport.interpFreeFlowIntegral_zero`,
  `KineticTransport.interpFreeFlowIntegral_zero_fun`,
  `KineticTransport.interpFreeFlowIntegral_top`,
  `KineticTransport.interpFreeFlowIntegral_zero_param`.
* `KineticTransport.kineticFlow_interpVelocity_top_eq_freeTransportEquiv`,
  `KineticTransport.kineticFlow_interpVelocity_one_eq_relativisticVelocity`,
  `KineticTransport.integrable_interpFreeFlowIntegral`,
  `KineticTransport.integrable_interpFreeFlowIntegral_volume`,
  `KineticTransport.integral_norm_interpFreeFlowIntegral_le`,
  `KineticTransport.integral_norm_interpFreeFlowIntegral_volume_le`,
  `KineticTransport.integral_interpFreeFlowIntegral_eq`,
  `KineticTransport.integral_interpFreeFlowIntegral_volume_eq`.
* `KineticTransport.integrable_uncurry_of_japaneseBracket_bound`,
  `KineticTransport.norm_interpFreeFlowIntegral_le_of_pos`,
  `KineticTransport.norm_interpFreeFlowIntegral_le`,
  `KineticTransport.norm_interpFreeFlowIntegral_three_le`.
* `KineticTransport.integral_freeFlow_eq_velocityRange_integral`,
  `KineticTransport.hasFDerivAt_zeroExtend_velocityRange`,
  `KineticTransport.fderiv_zeroExtend_velocityRange_of_notMem`,
  `KineticTransport.contDiff_zeroExtend_velocityRange`.
* `KineticTransport.interpFreeFlowIntegral_gaussian_eq`,
  `KineticTransport.norm_interpFreeFlowIntegral_gaussian_le`,
  `KineticTransport.interpFreeFlowIntegral_rational_witness`,
  `KineticTransport.interpFreeFlowIntegral_critical_weight_lower_bound`.

## References

* Younghun Hong, Stephen Pankavich, *The non-relativistic limit of scattering states for the
  Vlasov equation with short-range interaction potentials*, arXiv:2509.08072 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Interpolated Free-Flow Operator and Kinetic-Flow Shear Bridges -/

section FreeFlowAndShear

/-- Interpolated relativistic free-flow momentum integral
$T_c^\theta[h](t, x) = \int_E h(x - t v_{c,\theta}(p), p)\,d\mu(p)$ on an arbitrary real inner
product space `E` with measure `μ`. -/
def interpFreeFlowIntegral {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (θ t : ℝ) (h : E → E → F) (μ : Measure E) (x : E) : F :=
  ∫ p : E, h (x - t • interpVelocity c θ p) p ∂μ

lemma interpFreeFlowIntegral_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (θ t : ℝ) (h : E → E → F) (μ : Measure E) :
    interpFreeFlowIntegral c θ t h μ =
      fun x : E ↦ ∫ p : E, h (x - t • interpVelocity c θ p) p ∂μ := rfl

@[simp, grind =]
lemma interpFreeFlowIntegral_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (θ t : ℝ) (h : E → E → F) (μ : Measure E) (x : E) :
    interpFreeFlowIntegral c θ t h μ x = ∫ p : E, h (x - t • interpVelocity c θ p) p ∂μ := rfl

lemma interpFreeFlowIntegral_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (θ : ℝ) (h : E → E → F) (μ : Measure E) (x : E) :
    interpFreeFlowIntegral c θ 0 h μ x = ∫ p : E, h x p ∂μ := by
  simp [interpFreeFlowIntegral_apply]

@[grind =]
lemma interpFreeFlowIntegral_zero_fun {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (θ t : ℝ) (μ : Measure E) (x : E) :
    interpFreeFlowIntegral c θ t (fun _ _ ↦ (0 : F)) μ x = 0 := by
  simp [interpFreeFlowIntegral_apply]

@[grind =]
lemma interpFreeFlowIntegral_top {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (θ t : ℝ) (h : E → E → F) (μ : Measure E) (x : E) :
    interpFreeFlowIntegral ⊤ θ t h μ x = ∫ p : E, h (x - t • p) p ∂μ := by
  simp [interpFreeFlowIntegral_apply]

@[grind =]
lemma interpFreeFlowIntegral_zero_param {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]
    (c : WithTop ℝ) (t : ℝ) (h : E → E → F) (μ : Measure E) (x : E) :
    interpFreeFlowIntegral c 0 t h μ x = ∫ p : E, h (x - t • p) p ∂μ := by
  simp [interpFreeFlowIntegral_apply]

/-- Bridge in the Newtonian limit $c = \infty$ between `MeasureTheory.kineticFlow` along
`interpVelocity ⊤ θ` and `KineticTransport.freeTransportEquiv` on $\mathbb{R}^d \times
\mathbb{R}^d$. -/
@[simp, grind =]
theorem kineticFlow_interpVelocity_top_eq_freeTransportEquiv (d : ℕ) (θ τ : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.kineticFlow
        (interpVelocity (E := EuclideanSpace ℝ (Fin d)) ⊤ θ) τ q =
      freeTransportEquiv d τ q := by
  cases q; simp

/-- Bridge at $c = 1$, $\theta = 1$ between `MeasureTheory.kineticFlow` along `interpVelocity 1 1`
and `MeasureTheory.kineticFlow` along `MeasureTheory.relativisticVelocity`. -/
@[simp, grind =]
theorem kineticFlow_interpVelocity_one_eq_relativisticVelocity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (τ : ℝ) (q : E × E) :
    MeasureTheory.kineticFlow (interpVelocity (E := E) (1 : WithTop ℝ) 1) τ q =
      MeasureTheory.kineticFlow (MeasureTheory.relativisticVelocity (E := E)) τ q := by
  cases q
  rw [MeasureTheory.kineticFlow_apply, MeasureTheory.kineticFlow_apply, interpVelocity_one,
    relativisticVelocity_one_eq_measureTheory]

private lemma measurePreserving_interpFlowShear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] (c : WithTop ℝ) (θ t : ℝ) :
    MeasurePreserving (MeasureTheory.kineticFlowMeasurableEquiv
      (contDiff_interpVelocity (E := E) c θ).continuous.measurable (-t)) (μ.prod μ) (μ.prod μ) :=
  MeasureTheory.measurePreserving_kineticFlow
    (contDiff_interpVelocity (E := E) c θ).continuous.measurable (-t)

private lemma interpFlowShear_comp_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : WithTop ℝ) (θ t : ℝ) (h : E → E → F) :
    (fun q : E × E ↦ h (q.1 - t • interpVelocity c θ q.2) q.2) =
      (Function.uncurry h) ∘ MeasureTheory.kineticFlow (interpVelocity (E := E) c θ) (-t) := by
  ext ⟨x, p⟩
  change h (x - t • interpVelocity c θ p) p = h (x + (-t) • interpVelocity c θ p) p
  rw [sub_eq_add_neg, neg_smul]

private lemma integrable_interpFlowShear_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] [NormedAddCommGroup F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) (μ.prod μ)) :
    Integrable (fun q : E × E ↦ h (q.1 - t • interpVelocity c θ q.2) q.2) (μ.prod μ) := by
  let S := MeasureTheory.kineticFlowMeasurableEquiv
    (contDiff_interpVelocity (E := E) c θ).continuous.measurable (-t)
  rw [interpFlowShear_comp_eq c θ t h]
  exact ((measurePreserving_interpFlowShear (μ := μ) c θ t).integrable_comp_emb
    S.measurableEmbedding).mpr hh_int

private lemma integral_interpFlowShear_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) (h : E → E → F) :
    ∫ q : E × E, h (q.1 - t • interpVelocity c θ q.2) q.2 ∂(μ.prod μ) =
      ∫ q : E × E, h q.1 q.2 ∂(μ.prod μ) := by
  rw [interpFlowShear_comp_eq c θ t h]
  exact (measurePreserving_interpFlowShear (μ := μ) c θ t).integral_comp' (Function.uncurry h)

/-- Spatial integrability of `interpFreeFlowIntegral c θ t h μ` for
$h \in L^1(\mu \otimes \mu; F)$. -/
theorem integrable_interpFreeFlowIntegral {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) (μ.prod μ)) :
    Integrable (interpFreeFlowIntegral c θ t h μ) μ :=
  (integrable_interpFlowShear_comp c θ t hh_int).integral_prod_left

/-- Product-volume convenience form of `integrable_interpFreeFlowIntegral`. -/
theorem integrable_interpFreeFlowIntegral_volume {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [(volume : Measure E).IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) volume) :
    Integrable (interpFreeFlowIntegral c θ t h volume) volume := by
  rw [Measure.volume_eq_prod] at hh_int
  exact integrable_interpFreeFlowIntegral c θ t hh_int

/-- $L^1_x$ conservation bound: for $h \in L^1(\mu \otimes \mu; F)$,
$\int_E \|T_c^\theta[h](t, x)\|\,d\mu(x) \le
\iint_{E \times E} \|h(x, p)\|\,d(\mu \otimes \mu)(x, p)$. -/
theorem integral_norm_interpFreeFlowIntegral_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) (μ.prod μ)) :
    ∫ x : E, ‖interpFreeFlowIntegral c θ t h μ x‖ ∂μ ≤ ∫ q : E × E, ‖h q.1 q.2‖ ∂(μ.prod μ) := by
  have hcomp_norm := (integrable_interpFlowShear_comp c θ t hh_int).norm
  calc ∫ x : E, ‖interpFreeFlowIntegral c θ t h μ x‖ ∂μ
      ≤ ∫ x : E, ∫ p : E, ‖h (x - t • interpVelocity c θ p) p‖ ∂μ ∂μ :=
        integral_mono (integrable_interpFreeFlowIntegral c θ t hh_int).norm
          hcomp_norm.integral_prod_left fun x ↦
          norm_integral_le_integral_norm (fun p : E ↦ h (x - t • interpVelocity c θ p) p)
    _ = ∫ q : E × E, ‖h (q.1 - t • interpVelocity c θ q.2) q.2‖ ∂(μ.prod μ) :=
        (integral_prod _ hcomp_norm).symm
    _ = ∫ q : E × E, ‖h q.1 q.2‖ ∂(μ.prod μ) :=
        integral_interpFlowShear_comp c θ t (fun y p ↦ ‖h y p‖)

/-- Product-volume convenience form of `integral_norm_interpFreeFlowIntegral_le`. -/
theorem integral_norm_interpFreeFlowIntegral_volume_le
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [(volume : Measure E).IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) volume) :
    ∫ x : E, ‖interpFreeFlowIntegral c θ t h volume x‖ ≤ ∫ q : E × E, ‖h q.1 q.2‖ := by
  rw [Measure.volume_eq_prod] at hh_int ⊢
  exact integral_norm_interpFreeFlowIntegral_le c θ t hh_int

/-- Exact phase-space integral conservation for $h \in L^1(\mu \otimes \mu; F)$. -/
theorem integral_interpFreeFlowIntegral_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) (μ.prod μ)) :
    ∫ x : E, interpFreeFlowIntegral c θ t h μ x ∂μ = ∫ q : E × E, h q.1 q.2 ∂(μ.prod μ) := by
  rw [show (∫ x : E, interpFreeFlowIntegral c θ t h μ x ∂μ) =
      ∫ q : E × E, h (q.1 - t • interpVelocity c θ q.2) q.2 ∂(μ.prod μ) from
    (integral_prod _ (integrable_interpFlowShear_comp c θ t hh_int)).symm]
  exact integral_interpFlowShear_comp c θ t h

/-- Product-volume convenience form of `integral_interpFreeFlowIntegral_eq`. -/
theorem integral_interpFreeFlowIntegral_volume_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [SFinite (volume : Measure E)] [(volume : Measure E).IsAddLeftInvariant]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : WithTop ℝ) (θ t : ℝ) {h : E → E → F}
    (hh_int : Integrable (Function.uncurry h) volume) :
    ∫ x : E, interpFreeFlowIntegral c θ t h volume x = ∫ q : E × E, h q.1 q.2 := by
  rw [Measure.volume_eq_prod] at hh_int ⊢
  exact integral_interpFreeFlowIntegral_eq c θ t hh_int

end FreeFlowAndShear

/-! ### 2. Uniform-in-$(c, \theta)$ Dispersive $(1 + t)^{-d}$ Decay Estimate -/

section DispersiveBounds

private lemma norm_le_japaneseBracket_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s M : ℝ} {n : ℕ} {h : E → E → F}
    (hh_bound : ∀ x p : E,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ n * ‖h x p‖ ≤ M)
    (x p : E) :
    ‖h x p‖ ≤
      M * TauCeti.PDE.japaneseBracket x ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-(n : ℝ)) := by
  have hx_pos := TauCeti.PDE.japaneseBracket_pos x
  have hp_pos := TauCeti.PDE.japaneseBracket_pos p
  have hxs := Real.rpow_pos_of_pos hx_pos s
  have hpn := pow_pos hp_pos n
  rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
  calc ‖h x p‖
      = (TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ n * ‖h x p‖) *
          (TauCeti.PDE.japaneseBracket x ^ s)⁻¹ * (TauCeti.PDE.japaneseBracket p ^ n)⁻¹ := by
        field_simp [hxs.ne', hpn.ne']
    _ ≤ M * (TauCeti.PDE.japaneseBracket x ^ s)⁻¹ * (TauCeti.PDE.japaneseBracket p ^ n)⁻¹ := by
        have h0 := hh_bound x p; gcongr

/-- Phase-space $L^1(\mu \otimes \mu)$ integrability from a pointwise
$\langle x \rangle^s \langle p \rangle^{d + 2}$ weight bound with $s > d = \dim_{\mathbb{R}} E$.
-/
theorem integrable_uncurry_of_japaneseBracket_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] {s M : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s)
    {h : E → E → F} (hh_meas : AEStronglyMeasurable (Function.uncurry h) (μ.prod μ))
    (hh_bound : ∀ x p : E,
      TauCeti.PDE.japaneseBracket x ^ s *
        TauCeti.PDE.japaneseBracket p ^ (Module.finrank ℝ E + 2) * ‖h x p‖ ≤ M) :
    Integrable (Function.uncurry h) (μ.prod μ) := by
  have hx_int := integrable_japaneseBracket_neg_rpow (E := E) (μ := μ) (s := s) hs
  have hp_int := integrable_japaneseBracket_neg_rpow (E := E) (μ := μ)
    (s := ((Module.finrank ℝ E + 2 : ℕ) : ℝ)) (by push_cast; linarith)
  have hprod : Integrable (fun q : E × E ↦
      M * (TauCeti.PDE.japaneseBracket q.1 ^ (-s) *
        TauCeti.PDE.japaneseBracket q.2 ^ (-((Module.finrank ℝ E + 2 : ℕ) : ℝ))))
      (μ.prod μ) :=
    (hx_int.mul_prod hp_int).const_mul M
  refine hprod.mono' hh_meas (ae_of_all _ fun q ↦ ?_)
  simpa [Function.uncurry, mul_assoc] using norm_le_japaneseBracket_bound hh_bound q.1 q.2

private lemma abs_det_sub_smul_interpVelocity_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℝ} (ht : 0 < t) (p : E) :
    t ^ Module.finrank ℝ E * (TauCeti.PDE.japaneseBracket p)⁻¹ ^ (Module.finrank ℝ E + 2) ≤
      |LinearMap.det ((((-t) • interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E))| := by
  have hdet_eq :
      LinearMap.det ((((-t) • interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E)) =
        (-t) ^ Module.finrank ℝ E *
          LinearMap.det ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    change LinearMap.det ((-t) • ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_smul]
  have hdet_low := inv_lorentzFactor_pow_le_det_interpVelocityDeriv c hθ0 hθ1 p
  have hγ_pos := lorentzFactor_pos c p
  have hpow_le : (TauCeti.PDE.japaneseBracket p)⁻¹ ^ (Module.finrank ℝ E + 2) ≤
      (lorentzFactor c p)⁻¹ ^ (Module.finrank ℝ E + 2) :=
    pow_le_pow_left₀ (inv_nonneg.mpr (TauCeti.PDE.japaneseBracket_pos p).le)
      (inv_anti₀ hγ_pos (lorentzFactor_le_japaneseBracket hc p)) _
  have hdet_pos : 0 < LinearMap.det ((interpVelocityDeriv c θ p : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    (pow_pos (inv_pos.mpr hγ_pos) _).trans_le hdet_low
  rw [hdet_eq, abs_mul, abs_pow, abs_neg, abs_of_pos ht, abs_of_pos hdet_pos]
  exact mul_le_mul_of_nonneg_left (hpow_le.trans hdet_low) (by positivity)

/-- Positive-time general-$d$ dispersive $t^{-d}$ bound for `interpFreeFlowIntegral`: for
$1 \le c$, $\theta \in [0, 1]$, $s > d = \dim_{\mathbb{R}} E$, and $t > 0$,
$\|T_c^\theta[h](t, x)\| \le t^{-d} M \int_E \langle y \rangle^{-s}\,d\mu(y)$. -/
theorem norm_interpFreeFlowIntegral_le_of_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s t M : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) (ht : 0 < t) (hM : 0 ≤ M)
    (h : E → E → F)
    (hh_bound : ∀ x p : E,
      TauCeti.PDE.japaneseBracket x ^ s *
        TauCeti.PDE.japaneseBracket p ^ (Module.finrank ℝ E + 2) * ‖h x p‖ ≤ M)
    (x : E) :
    ‖interpFreeFlowIntegral c θ t h μ x‖ ≤
      t⁻¹ ^ Module.finrank ℝ E * M * ∫ y : E, TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ := by
  rw [interpFreeFlowIntegral_apply]
  have hI_int := integrable_japaneseBracket_neg_rpow (E := E) (μ := μ) (s := s) hs
  have hI_nn : 0 ≤ ∫ y : E, TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _
  set d := Module.finrank ℝ E
  set φ : E → F := fun p ↦ h (x - t • interpVelocity c θ p) p
  by_cases hφ_meas : AEStronglyMeasurable φ μ
  swap
  · rw [integral_undef (fun hi ↦ hφ_meas hi.aestronglyMeasurable), norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hM) hI_nn
  set Ψ : E → E := fun p ↦ x - t • interpVelocity c θ p
  set DΨ : E → E →L[ℝ] E := fun p ↦ (-t) • interpVelocityDeriv c θ p
  have hΨ_inj : Function.Injective Ψ := fun p₁ p₂ hp ↦
    injective_interpVelocity c hθ0 hθ1 (smul_right_injective E ht.ne'
      (by simpa [Ψ, sub_sub_cancel] using congrArg (fun z : E ↦ x - z) hp))
  have hΨ_deriv : ∀ p ∈ (Set.univ : Set E), HasFDerivWithinAt Ψ (DΨ p) Set.univ p := fun p _ ↦
    (((hasFDerivAt_interpVelocity c θ p).const_smul t).const_sub x |>.congr_fderiv
      (by ext v; simp [DΨ, neg_smul])).hasFDerivWithinAt
  have hdet_ge := abs_det_sub_smul_interpVelocity_ge (E := E) hc hθ0 hθ1 ht
  have hdet_pos : ∀ p : E, 0 < |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| :=
    fun p ↦ (mul_pos (pow_pos ht d)
      (pow_pos (inv_pos.mpr (TauCeti.PDE.japaneseBracket_pos p)) _)).trans_le (hdet_ge p)
  have hdom_int := hI_int.const_mul (t⁻¹ ^ d * M)
  have hφ_int : Integrable φ μ := by
    refine ⟨hφ_meas, ?_⟩; rw [HasFiniteIntegral]
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ MeasurableSet.univ
      hΨ_deriv hΨ_inj.injOn
      (fun y : E ↦ ENNReal.ofReal (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s)))
    calc (∫⁻ p : E, ‖φ p‖ₑ ∂μ)
        ≤ ∫⁻ p in (Set.univ : Set E),
            ENNReal.ofReal |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| *
              ENNReal.ofReal (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s)) ∂μ := by
          rw [setLIntegral_univ]; refine lintegral_mono fun p ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hjb_pos := TauCeti.PDE.japaneseBracket_pos p
          calc ‖φ p‖
              ≤ M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s) *
                  TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) :=
                norm_le_japaneseBracket_bound hh_bound (Ψ p) p
            _ = (t ^ d * (TauCeti.PDE.japaneseBracket p)⁻¹ ^ (d + 2)) *
                  (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s)) := by
                rw [Real.rpow_neg hjb_pos.le, Real.rpow_natCast, inv_pow, inv_pow]
                field_simp [ht.ne', hjb_pos.ne']
            _ ≤ |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| *
                  (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s)) := by
                refine mul_le_mul_of_nonneg_right (hdet_ge p)
                  (mul_nonneg (mul_nonneg (by positivity) hM)
                    (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _))
      _ = ∫⁻ y in Ψ '' Set.univ,
            ENNReal.ofReal (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s)) ∂μ := hcov.symm
      _ ≤ ∫⁻ y : E, ENNReal.ofReal (t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s)) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ y : E, ‖t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s)‖ₑ ∂μ := by
          refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hy_nn : 0 ≤ t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s) :=
            mul_nonneg (mul_nonneg (by positivity) hM)
              (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _)
          dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy_nn]
      _ < ⊤ := hdom_int.2
  classical
  let g : E → ℝ := fun y ↦ if hy : y ∈ Set.range Ψ then ‖h y (Classical.choose hy)‖ *
    |LinearMap.det ((DΨ (Classical.choose hy) : E →L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹ else 0
  have hg_comp : ∀ p : E,
      |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| • g (Ψ p) = ‖φ p‖ := by
    intro p; dsimp only [g]; split_ifs with hy
    · rw [hΨ_inj (Classical.choose_spec hy), smul_eq_mul, mul_comm ‖h (Ψ p) p‖, ← mul_assoc,
        mul_inv_cancel₀ (hdet_pos p).ne', one_mul]
    · exact False.elim (hy ⟨p, rfl⟩)
  have hg_int : IntegrableOn g (Ψ '' Set.univ) μ := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ
      hΨ_deriv hΨ_inj.injOn g]
    exact hφ_int.norm.integrableOn.congr_fun (fun p _ ↦ (hg_comp p).symm) MeasurableSet.univ
  have hg_bound : ∀ y ∈ Ψ '' Set.univ,
      g y ≤ t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s) := by
    rintro y ⟨p, _, rfl⟩; dsimp only [g]; split_ifs with hy
    · rw [hΨ_inj (Classical.choose_spec hy)]
      have hjb_pos := TauCeti.PDE.japaneseBracket_pos p
      have h1 := norm_le_japaneseBracket_bound hh_bound (Ψ p) p
      have h2 : |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹ ≤
          t⁻¹ ^ d * TauCeti.PDE.japaneseBracket p ^ (d + 2) :=
        (inv_anti₀ (mul_pos (pow_pos ht d) (pow_pos (inv_pos.mpr hjb_pos) _))
          (hdet_ge p)).trans_eq (by rw [mul_inv, inv_pow, inv_pow, inv_inv])
      calc ‖h (Ψ p) p‖ * |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)|⁻¹
          ≤ (M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s) *
              TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ))) *
              (t⁻¹ ^ d * TauCeti.PDE.japaneseBracket p ^ (d + 2)) :=
            mul_le_mul h1 h2 (inv_nonneg.mpr (abs_nonneg _))
              (mul_nonneg (mul_nonneg hM
                (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _))
                (Real.rpow_nonneg hjb_pos.le _))
        _ = t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket (Ψ p) ^ (-s) := by
            rw [Real.rpow_neg hjb_pos.le, Real.rpow_natCast]
            field_simp [hjb_pos.ne']
    · exact False.elim (hy ⟨p, rfl⟩)
  calc ‖∫ p : E, φ p ∂μ‖
      ≤ ∫ p : E, ‖φ p‖ ∂μ := norm_integral_le_integral_norm φ
    _ = ∫ p in (Set.univ : Set E),
          |LinearMap.det ((DΨ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| • g (Ψ p) ∂μ := by
        rw [setIntegral_univ]; exact integral_congr_ae (ae_of_all _ fun p ↦ (hg_comp p).symm)
    _ = ∫ y in Ψ '' Set.univ, g y ∂μ :=
        (integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
          hΨ_deriv hΨ_inj.injOn g).symm
    _ ≤ ∫ y in Ψ '' Set.univ, t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ :=
        setIntegral_mono_on hg_int hdom_int.integrableOn
          (measurable_image_of_fderivWithin MeasurableSet.univ hΨ_deriv hΨ_inj.injOn) hg_bound
    _ ≤ ∫ y : E, t⁻¹ ^ d * M * TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ :=
        setIntegral_le_integral hdom_int (ae_of_all _ fun y ↦
          mul_nonneg (mul_nonneg (by positivity) hM)
            (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _))
    _ = t⁻¹ ^ d * M * ∫ y : E, TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ := integral_const_mul _ _

/-- Global uniform-in-$(c, \theta)$ general-$d$ dispersive $(1 + t)^{-d}$ bound for
`interpFreeFlowIntegral`: for $1 \le c$, $\theta \in [0, 1]$, $s > d = \dim_{\mathbb{R}} E$,
$t \ge 0$, and $M \ge 0$, $\|T_c^\theta[h](t, x)\| \le
2^d \max(\int \langle p \rangle^{-(d+2)}, \int \langle y \rangle^{-s}) (1 + t)^{-d} M$. -/
theorem norm_interpFreeFlowIntegral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s t M : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (h : E → E → F)
    (hh_bound : ∀ x p : E,
      TauCeti.PDE.japaneseBracket x ^ s *
        TauCeti.PDE.japaneseBracket p ^ (Module.finrank ℝ E + 2) * ‖h x p‖ ≤ M) :
    ∀ x : E,
      ‖interpFreeFlowIntegral c θ t h μ x‖ ≤
        (2 : ℝ) ^ Module.finrank ℝ E *
          max (∫ p : E,
            TauCeti.PDE.japaneseBracket p ^ (-((Module.finrank ℝ E + 2 : ℕ) : ℝ)) ∂μ)
            (∫ y : E, TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ) *
          (1 + t)⁻¹ ^ Module.finrank ℝ E * M := by
  intro x
  set d := Module.finrank ℝ E
  set J_d : ℝ := ∫ p : E, TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) ∂μ
  set I_s : ℝ := ∫ y : E, TauCeti.PDE.japaneseBracket y ^ (-s) ∂μ
  have hJ_nn : 0 ≤ J_d :=
    integral_nonneg fun p ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
  have hI_nn : 0 ≤ I_s :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos y).le _
  have hmax_nn : 0 ≤ max J_d I_s := le_trans hJ_nn (le_max_left J_d I_s)
  have h1t_pos : 0 < 1 + t := by linarith
  rcases le_total t 1 with ht1 | ht1
  · have hJ_int := integrable_japaneseBracket_neg_rpow (E := E) (μ := μ)
      (s := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith)
    have hpt : ∀ p : E, ‖h (x - t • interpVelocity c θ p) p‖ ≤
        M * TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) := by
      intro p
      have hx_le : TauCeti.PDE.japaneseBracket (x - t • interpVelocity c θ p) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket _) (by linarith)
      have hp_nn : 0 ≤ TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) :=
        Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos p).le _
      calc ‖h (x - t • interpVelocity c θ p) p‖
          ≤ M * TauCeti.PDE.japaneseBracket (x - t • interpVelocity c θ p) ^ (-s) *
              TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) :=
            norm_le_japaneseBracket_bound hh_bound _ p
        _ ≤ M * 1 * TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) := by gcongr
        _ = M * TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) := by rw [mul_one]
    have h_small : ‖interpFreeFlowIntegral c θ t h μ x‖ ≤ M * J_d := by
      rw [interpFreeFlowIntegral_apply]
      set φ : E → F := fun p ↦ h (x - t • interpVelocity c θ p) p
      by_cases hφ_meas : AEStronglyMeasurable φ μ
      swap
      · rw [integral_undef (fun hi ↦ hφ_meas hi.aestronglyMeasurable), norm_zero]
        exact mul_nonneg hM hJ_nn
      calc ‖∫ p : E, φ p ∂μ‖ ≤ ∫ p : E, ‖φ p‖ ∂μ := norm_integral_le_integral_norm φ
        _ ≤ ∫ p : E, M * TauCeti.PDE.japaneseBracket p ^ (-((d + 2 : ℕ) : ℝ)) ∂μ :=
            integral_mono ((hJ_int.const_mul M).mono' hφ_meas (ae_of_all _ hpt)).norm
              (hJ_int.const_mul M) hpt
        _ = M * J_d := integral_const_mul M _
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d * (1 + t)⁻¹ ^ d := by
      have hhd : (1 + t) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ h1t_pos.le (by linarith) d
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos h1t_pos d)]; exact hhd
    calc ‖interpFreeFlowIntegral c θ t h μ x‖ ≤ 1 * J_d * M := by linarith
      _ ≤ ((2 : ℝ) ^ d * (1 + t)⁻¹ ^ d) * max J_d I_s * M := by gcongr; exact le_max_left J_d I_s
      _ = (2 : ℝ) ^ d * max J_d I_s * (1 + t)⁻¹ ^ d * M := by ring
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have h_large :=
      norm_interpFreeFlowIntegral_le_of_pos (μ := μ) hc hθ0 hθ1 hs ht_pos hM h hh_bound x
    have hpow : t⁻¹ ^ d ≤ (2 : ℝ) ^ d * (1 + t)⁻¹ ^ d := by
      have hhd : (1 + t) ^ d ≤ (2 * t) ^ d := pow_le_pow_left₀ h1t_pos.le (by linarith) d
      rw [mul_pow] at hhd
      rw [inv_pow, inv_pow, ← one_div, ← one_div, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (pow_pos ht_pos d) (pow_pos h1t_pos d), one_mul]
      exact hhd
    calc ‖interpFreeFlowIntegral c θ t h μ x‖ ≤ t⁻¹ ^ d * M * I_s := h_large
      _ ≤ ((2 : ℝ) ^ d * (1 + t)⁻¹ ^ d) * M * max J_d I_s := by gcongr; exact le_max_right J_d I_s
      _ = (2 : ℝ) ^ d * max J_d I_s * (1 + t)⁻¹ ^ d * M := by ring

/-- Three-dimensional specialization of `norm_interpFreeFlowIntegral_le` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_interpFreeFlowIntegral_three_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s t M : ℝ} (hs : 3 < s) (ht : 0 ≤ t) (hM : 0 ≤ M) (h : E3 → E3 → F)
    (hh_bound : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ s * TauCeti.PDE.japaneseBracket p ^ 5 * ‖h x p‖ ≤ M) :
    ∀ x : E3,
      ‖interpFreeFlowIntegral c θ t h volume x‖ ≤
        8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
          (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-s)) *
          (1 + t)⁻¹ ^ 3 * M := by
  have hs3 : (Module.finrank ℝ E3 : ℝ) < s := by
    rw [finrank_euclideanSpace_fin]; norm_num; exact hs
  have hh3 : ∀ x p : E3, TauCeti.PDE.japaneseBracket x ^ s *
      TauCeti.PDE.japaneseBracket p ^ (Module.finrank ℝ E3 + 2) * ‖h x p‖ ≤ M := by
    rw [finrank_euclideanSpace_fin]; exact hh_bound
  have hgen := norm_interpFreeFlowIntegral_le (μ := (volume : Measure E3))
    hc hθ0 hθ1 hs3 ht hM h hh3
  simpa [finrank_euclideanSpace_fin, show (2 : ℝ) ^ 3 = 8 by norm_num] using hgen

end DispersiveBounds

/-! ### 3. Velocity-Ball Change of Variables and Boundary $C^1$ Extension -/

section VelocityBallChangeOfVariables

/-- General-$d$ change of variables $z = x - t v_c(p)$ ($t > 0$, $1 \le c$,
$d = \dim_{\mathbb{R}} E > 0$) mapping `E` onto the shifted velocity ball $x - t B_c(0)$. -/
theorem integral_freeFlow_eq_velocityRange_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : 0 < Module.finrank ℝ E) {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {t : ℝ} (ht : 0 < t) (g : E → E → F) (x : E) :
    ∫ p : E, g (x - t • relativisticVelocity c p) p ∂μ =
      t⁻¹ ^ Module.finrank ℝ E • ∫ z : E, (velocityRange c).indicator
        (fun q ↦ (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ (Module.finrank ℝ E + 2) •
          g (x - t • q) (relativisticVelocityInv c q)) (t⁻¹ • (x - z)) ∂μ := by
  set d := Module.finrank ℝ E
  set Φ : E → E := fun p ↦ x - t • relativisticVelocity c p
  set DΦ : E → E →L[ℝ] E := fun p ↦ (-t) • relativisticJacobian c p
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ hp
    have h1 : t • relativisticVelocity c p₁ = t • relativisticVelocity c p₂ := by
      have hsub := congrArg (fun z : E ↦ x - z) hp
      dsimp only [Φ] at hsub; rwa [sub_sub_cancel, sub_sub_cancel] at hsub
    have h2 : interpVelocity c 1 p₁ = interpVelocity c 1 p₂ := by
      simp only [interpVelocity_one]; exact smul_right_injective E ht.ne' h1
    exact injective_interpVelocity c zero_le_one le_rfl h2
  have hΦ_deriv : ∀ p ∈ (Set.univ : Set E), HasFDerivWithinAt Φ (DΦ p) Set.univ p := fun p _ ↦
    (((hasFDerivAt_relativisticVelocity c p).const_smul t).const_sub x |>.congr_fderiv
      (by ext v; simp [DΦ, neg_smul])).hasFDerivWithinAt
  have hdet_eq : ∀ p : E,
      |LinearMap.det ((DΦ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| =
        t ^ d * (lorentzFactor c p)⁻¹ ^ (d + 2) := by
    intro p
    have h1 : LinearMap.det ((DΦ p : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (-t) ^ d *
          LinearMap.det ((interpVelocityDeriv c 1 p : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      change LinearMap.det ((-t) • ((relativisticJacobian c p : E →L[ℝ] E) : E →ₗ[ℝ] E)) = _
      rw [LinearMap.det_smul, ← interpVelocityDeriv_one c p]
    rw [det_interpVelocityDeriv_eq_of_finrank_pos hd] at h1
    simp only [one_div, sub_self, add_zero] at h1
    have hexp : d + 2 = (d - 1) + 3 := by omega
    rw [h1, hexp, pow_add, ← inv_pow,
      abs_mul, abs_pow, abs_neg, abs_of_pos ht,
      abs_of_pos (mul_pos (pow_pos (inv_pos.mpr (lorentzFactor_pos c p)) _)
        (pow_pos (inv_pos.mpr (lorentzFactor_pos c p)) 3))]
  let H : E → F := fun z ↦ (velocityRange c).indicator
    (fun q ↦ (Real.sqrt (1 - invSpeedSq c * ‖q‖ ^ 2))⁻¹ ^ (d + 2) •
      g (x - t • q) (relativisticVelocityInv c q)) (t⁻¹ • (x - z))
  have hH_comp : ∀ p : E,
      |LinearMap.det ((DΦ p : E →L[ℝ] E) : E →ₗ[ℝ] E)| • H (Φ p) =
        t ^ d • g (x - t • relativisticVelocity c p) p := by
    intro p
    have harg : t⁻¹ • (x - Φ p) = relativisticVelocity c p := by
      dsimp only [Φ]; rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hmem := relativisticVelocity_mem_velocityRange hc p
    set γ := lorentzFactor c p
    have hγ := lorentzFactor_pos c p
    have hinvsq : invSpeedSq c * ‖p‖ ^ 2 = γ ^ 2 - 1 := by linarith [lorentzFactor_sq c p]
    have hrad : Real.sqrt (1 - invSpeedSq c * ‖relativisticVelocity c p‖ ^ 2) = γ⁻¹ := by
      rw [relativisticVelocity_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le),
        mul_pow,
        show invSpeedSq c * (γ⁻¹ ^ 2 * ‖p‖ ^ 2) = γ⁻¹ ^ 2 * (invSpeedSq c * ‖p‖ ^ 2) by ring,
        hinvsq, show 1 - γ⁻¹ ^ 2 * (γ ^ 2 - 1) = γ⁻¹ ^ 2 by
          rw [mul_sub, mul_one, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hγ.ne')]; ring,
        Real.sqrt_sq (inv_nonneg.mpr hγ.le)]
    dsimp only [H]
    rw [harg, Set.indicator_of_mem hmem, hrad, inv_inv,
      relativisticVelocityInv_relativisticVelocity, hdet_eq p, smul_smul]
    congr 1; rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow, mul_one]
  have hH_compl : ∀ z ∉ Φ '' Set.univ, H z = 0 := by
    intro z hz
    by_cases hmem : t⁻¹ • (x - z) ∈ velocityRange c
    · exfalso; apply hz
      refine ⟨relativisticVelocityInv c (t⁻¹ • (x - z)), Set.mem_univ _, ?_⟩
      dsimp only [Φ]
      rw [relativisticVelocity_relativisticVelocityInv hmem, smul_smul,
        mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
    · exact Set.indicator_of_notMem hmem _
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    hΦ_deriv hΦ_inj.injOn H
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hH_compl, setIntegral_univ] at hcov
  have hcov' : ∫ z : E, H z ∂μ = t ^ d • ∫ p : E, g (x - t • relativisticVelocity c p) p ∂μ := by
    rw [hcov]; simp_rw [hH_comp]; exact integral_smul (t ^ d) _
  change _ = t⁻¹ ^ d • ∫ z : E, H z ∂μ
  rw [hcov', smul_smul, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_smul]

private lemma one_sub_invSpeedSq_mul_norm_sq_le_of_norm_eq
    {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {q q' : E} (hq : ‖q‖ = r) (hq' : ‖q'‖ < r) :
    0 < 1 - invSpeedSq (r : WithTop ℝ) * ‖q'‖ ^ 2 ∧
      1 - invSpeedSq (r : WithTop ℝ) * ‖q'‖ ^ 2 ≤ 2 * r⁻¹ * ‖q' - q‖ := by
  have hpos : 0 < 1 - invSpeedSq (r : WithTop ℝ) * ‖q'‖ ^ 2 := by
    rw [invSpeedSq_coe]
    have hlt : r⁻¹ * ‖q'‖ < 1 := by rwa [inv_mul_lt_iff₀ hr, mul_one]
    have h1 : (r⁻¹ * ‖q'‖) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    linarith
  refine ⟨hpos, ?_⟩
  have hdiff : ‖q‖ - ‖q'‖ ≤ ‖q' - q‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le q q'
  have hsum : ‖q‖ + ‖q'‖ ≤ 2 * r := by linarith
  have hprod : (‖q‖ - ‖q'‖) * (‖q‖ + ‖q'‖) ≤ ‖q' - q‖ * (2 * r) :=
    mul_le_mul hdiff hsum (by positivity) (norm_nonneg _)
  rw [invSpeedSq_coe]
  calc 1 - r⁻¹ ^ 2 * ‖q'‖ ^ 2
      = r⁻¹ ^ 2 * ((‖q‖ - ‖q'‖) * (‖q‖ + ‖q'‖)) := by rw [hq]; field_simp [hr.ne']; ring
    _ ≤ r⁻¹ ^ 2 * (‖q' - q‖ * (2 * r)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * r⁻¹ * ‖q' - q‖ := by field_simp [hr.ne']

private lemma norm_eq_of_mem_closure_diff_velocityRange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} {q : E}
    (hcl : q ∈ closure (velocityRange (E := E) (r : WithTop ℝ)))
    (hq : q ∉ velocityRange (E := E) (r : WithTop ℝ)) :
    0 < r ∧ ‖q‖ = r := by
  rcases le_or_gt r 0 with hr | hr
  · exfalso; rw [velocityRange_coe, Metric.ball_eq_empty.mpr hr, closure_empty] at hcl; exact hcl
  · refine ⟨hr, ?_⟩
    rw [velocityRange_coe, closure_ball 0 hr.ne', Metric.mem_closedBall, dist_zero_right] at hcl
    rw [velocityRange_coe, Metric.mem_ball, dist_zero_right, not_lt] at hq
    exact le_antisymm hcl hq

/-- Boundary differentiability outside `velocityRange c`: on any real normed space `E`, if $F$
vanishes outside `velocityRange c` and decays like $(1 - c^{-2}\|q\|^2)^{3/2}$ near
$\partial B_c(0)$, then `HasFDerivAt F 0 q` for every $q \notin B_c(0)$. -/
theorem hasFDerivAt_zeroExtend_velocityRange
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : WithTop ℝ} {C₀ : ℝ} {F : E → V}
    (hF_zero : ∀ q ∉ velocityRange c, F q = 0)
    (hF_bound : ∀ q ∈ velocityRange c,
      ‖F q‖ ≤ C₀ * (1 - invSpeedSq c * ‖q‖ ^ 2) ^ (3 / 2 : ℝ))
    {q : E} (hq : q ∉ velocityRange c) :
    HasFDerivAt F (0 : E →L[ℝ] V) q := by
  by_cases hcl : q ∈ closure (velocityRange c)
  · cases c with
    | top => exfalso; exact hq (Set.mem_univ q)
    | coe r =>
      obtain ⟨hr, hq_norm⟩ := norm_eq_of_mem_closure_diff_velocityRange hcl hq
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, ← Asymptotics.isLittleO_norm_left,
        ← Asymptotics.isLittleO_norm_right]
      have hF0 : F q = 0 := hF_zero q hq
      have hbound : ∀ y : E,
          ‖F (q + y) - F q - (0 : E →L[ℝ] V) y‖ ≤
            (max C₀ 0 * (2 * r⁻¹) * Real.sqrt (2 * r⁻¹ * ‖y‖)) * ‖y‖ := by
        intro y; simp only [hF0, zero_apply, sub_zero]
        by_cases hy : q + y ∈ velocityRange (r : WithTop ℝ)
        · have hy' : ‖q + y‖ < r := by
            simpa [velocityRange_coe, Metric.mem_ball, dist_zero_right] using hy
          obtain ⟨hu_pos, hu_le⟩ :=
            one_sub_invSpeedSq_mul_norm_sq_le_of_norm_eq hr hq_norm hy'
          set u := 1 - invSpeedSq (r : WithTop ℝ) * ‖q + y‖ ^ 2
          rw [add_sub_cancel_left] at hu_le
          have hsqrt : Real.sqrt u ≤ Real.sqrt (2 * r⁻¹ * ‖y‖) := Real.sqrt_le_sqrt hu_le
          have hrpow_le : u ^ (3 / 2 : ℝ) ≤ (2 * r⁻¹ * ‖y‖) * Real.sqrt (2 * r⁻¹ * ‖y‖) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu_pos,
              Real.rpow_one, ← Real.sqrt_eq_rpow]
            exact mul_le_mul hu_le hsqrt (Real.sqrt_nonneg u) (by positivity)
          calc ‖F (q + y)‖ ≤ C₀ * u ^ (3 / 2 : ℝ) := hF_bound (q + y) hy
            _ ≤ max C₀ 0 * u ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hu_pos.le _)
            _ ≤ max C₀ 0 * ((2 * r⁻¹ * ‖y‖) * Real.sqrt (2 * r⁻¹ * ‖y‖)) :=
                mul_le_mul_of_nonneg_left hrpow_le (le_max_right C₀ 0)
            _ = (max C₀ 0 * (2 * r⁻¹) * Real.sqrt (2 * r⁻¹ * ‖y‖)) * ‖y‖ := by ring
        · rw [hF_zero (q + y) hy, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (le_max_right C₀ 0) (by positivity))
            (Real.sqrt_nonneg _)) (norm_nonneg y)
      refine Asymptotics.isLittleO_of_tendsto'
        (by filter_upwards with y hy0; simp [norm_eq_zero.mp hy0, hF0]) ?_
      have htend : Tendsto (fun y : E ↦ max C₀ 0 * (2 * r⁻¹) * Real.sqrt (2 * r⁻¹ * ‖y‖))
          (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun y : E ↦
            max C₀ 0 * (2 * r⁻¹) * Real.sqrt (2 * r⁻¹ * ‖y‖)) := by fun_prop
        simpa using hcont.tendsto 0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun y ↦ by positivity) (fun y ↦ ?_)
      by_cases hy0 : ‖y‖ = 0
      · simp [norm_eq_zero.mp hy0, hF0]
      · rw [div_le_iff₀ (norm_pos_iff.mpr (norm_ne_zero_iff.mp hy0))]; exact hbound y
  · have hopen : IsOpen (closure (velocityRange (E := E) c))ᶜ := isClosed_closure.isOpen_compl
    have hzero_nhds : F =ᶠ[𝓝 q] (fun _ : E ↦ (0 : V)) :=
      Eventually.mono (hopen.mem_nhds hcl) fun y hy ↦ hF_zero y fun hm ↦ hy (subset_closure hm)
    exact (hasFDerivAt_const (0 : V) q).congr_of_eventuallyEq hzero_nhds

/-- Exterior derivative vanishing outside `velocityRange c` on any real normed space `E`. -/
theorem fderiv_zeroExtend_velocityRange_of_notMem
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : WithTop ℝ} {C₀ : ℝ} {F : E → V}
    (hF_zero : ∀ q ∉ velocityRange c, F q = 0)
    (hF_bound : ∀ q ∈ velocityRange c,
      ‖F q‖ ≤ C₀ * (1 - invSpeedSq c * ‖q‖ ^ 2) ^ (3 / 2 : ℝ))
    {q : E} (hq : q ∉ velocityRange c) :
    fderiv ℝ F q = 0 :=
  (hasFDerivAt_zeroExtend_velocityRange hF_zero hF_bound hq).fderiv

/-- Global $C^1$ extension across $\partial B_c(0)$ on an arbitrary real normed space `E`: if
$F : E \to V$ is $C^1$ on `velocityRange c`, vanishes outside `velocityRange c`, and satisfies
$\|F(q)\| \le C_0 (1 - c^{-2}\|q\|^2)^{3/2}$ and $\|DF(q)\| \le C_1 (1 - c^{-2}\|q\|^2)$ on
`velocityRange c`, then $F$ is $C^1$ on all of `E`. -/
theorem contDiff_zeroExtend_velocityRange
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : WithTop ℝ} {C₀ C₁ : ℝ} {F : E → V}
    (hF_cd : ContDiffOn ℝ 1 F (velocityRange c))
    (hF_zero : ∀ q ∉ velocityRange c, F q = 0)
    (hF_bound : ∀ q ∈ velocityRange c,
      ‖F q‖ ≤ C₀ * (1 - invSpeedSq c * ‖q‖ ^ 2) ^ (3 / 2 : ℝ))
    (hF'_bound : ∀ q ∈ velocityRange c,
      ‖fderiv ℝ F q‖ ≤ C₁ * (1 - invSpeedSq c * ‖q‖ ^ 2)) :
    ContDiff ℝ 1 F := by
  rw [contDiff_one_iff_fderiv]
  have hdiff : Differentiable ℝ F := fun q ↦ by
    by_cases hq : q ∈ velocityRange c
    · exact ((hF_cd.differentiableOn one_ne_zero) q hq).differentiableAt
        ((isOpen_velocityRange c).mem_nhds hq)
    · exact (hasFDerivAt_zeroExtend_velocityRange hF_zero hF_bound hq).differentiableAt
  refine ⟨hdiff, continuous_iff_continuousAt.mpr fun q ↦ ?_⟩
  by_cases hq : q ∈ velocityRange c
  · exact (hF_cd.continuousOn_fderiv_of_isOpen (isOpen_velocityRange c) le_rfl).continuousAt
      ((isOpen_velocityRange c).mem_nhds hq)
  · have hfd0 := fderiv_zeroExtend_velocityRange_of_notMem hF_zero hF_bound hq
    by_cases hcl : q ∈ closure (velocityRange c)
    · cases c with
      | top => exfalso; exact hq (Set.mem_univ q)
      | coe r =>
        obtain ⟨hr, hq_norm⟩ := norm_eq_of_mem_closure_diff_velocityRange hcl hq
        rw [ContinuousAt, hfd0, tendsto_zero_iff_norm_tendsto_zero]
        have hbound : ∀ q' : E, ‖fderiv ℝ F q'‖ ≤ max C₁ 0 * (2 * r⁻¹) * ‖q' - q‖ := by
          intro q'
          by_cases hq' : q' ∈ velocityRange (r : WithTop ℝ)
          · have hq'_norm : ‖q'‖ < r := by
              simpa [velocityRange_coe, Metric.mem_ball, dist_zero_right] using hq'
            obtain ⟨hu_pos, hu_le⟩ :=
              one_sub_invSpeedSq_mul_norm_sq_le_of_norm_eq hr hq_norm hq'_norm
            calc ‖fderiv ℝ F q'‖ ≤ C₁ * (1 - invSpeedSq (r : WithTop ℝ) * ‖q'‖ ^ 2) :=
                  hF'_bound q' hq'
              _ ≤ max C₁ 0 * (1 - invSpeedSq (r : WithTop ℝ) * ‖q'‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hu_pos.le
              _ ≤ max C₁ 0 * (2 * r⁻¹ * ‖q' - q‖) :=
                  mul_le_mul_of_nonneg_left hu_le (le_max_right C₁ 0)
              _ = max C₁ 0 * (2 * r⁻¹) * ‖q' - q‖ := by ring
          · rw [fderiv_zeroExtend_velocityRange_of_notMem hF_zero hF_bound hq', norm_zero]
            exact mul_nonneg (mul_nonneg (le_max_right C₁ 0) (by positivity)) (norm_nonneg _)
        have htend : Tendsto (fun q' : E ↦ max C₁ 0 * (2 * r⁻¹) * ‖q' - q‖) (𝓝 q) (𝓝 0) := by
          have hcont : Continuous (fun q' : E ↦ max C₁ 0 * (2 * r⁻¹) * ‖q' - q‖) := by fun_prop
          simpa using hcont.tendsto q
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
          (fun q' ↦ norm_nonneg _) hbound
    · have hopen : IsOpen (closure (velocityRange (E := E) c))ᶜ := isClosed_closure.isOpen_compl
      have hfd_nhds : fderiv ℝ F =ᶠ[𝓝 q] (fun _ : E ↦ (0 : E →L[ℝ] V)) :=
        Eventually.mono (hopen.mem_nhds hcl) fun y hy ↦
          fderiv_zeroExtend_velocityRange_of_notMem hF_zero hF_bound fun hm ↦ hy (subset_closure hm)
      exact (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : E →L[ℝ] V)) q).congr
        hfd_nhds.symm

end VelocityBallChangeOfVariables

/-! ### 4. Concrete Gaussian, Rational, and Critical-Weight Witnesses -/

section Witnesses

/-- Exact general-$d$ Gaussian free-flow identity at $\theta = 0$:
$\int_E e^{-\|x - t p\|^2 - \|p\|^2}\,d\mu(p) =
(\pi / (1 + t^2))^{d/2} e^{-\|x\|^2 / (1 + t^2)}$ for any finite-dimensional real inner
product space `E` equipped with its canonical Haar measure. -/
theorem interpFreeFlowIntegral_gaussian_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : WithTop ℝ) (t : ℝ) (x : E) :
    interpFreeFlowIntegral c 0 t (fun y p : E ↦ Real.exp (-‖y‖ ^ 2 - ‖p‖ ^ 2)) volume x =
      (Real.pi / (1 + t ^ 2)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (1 + t ^ 2)) := by
  rw [interpFreeFlowIntegral_zero_param]
  have hb : 0 < 1 + t ^ 2 := by positivity
  set w : E := (t / (1 + t ^ 2)) • x
  have hcomp : ∀ p : E,
      Real.exp (-‖x - t • p‖ ^ 2 - ‖p‖ ^ 2) =
        Real.exp (-‖x‖ ^ 2 / (1 + t ^ 2)) * Real.exp (-(1 + t ^ 2) * ‖p - w‖ ^ 2) := by
    intro p; rw [← Real.exp_add]; congr 1
    have hnorm1 : ‖x - t • p‖ ^ 2 = ‖x‖ ^ 2 - 2 * t * ⟪x, p⟫ + t ^ 2 * ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hnorm2 : ‖p - w‖ ^ 2 =
        ‖p‖ ^ 2 - 2 * (t / (1 + t ^ 2)) * ⟪x, p⟫ + (t / (1 + t ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm p x]
      ring
    rw [hnorm1, hnorm2]; field_simp [hb.ne']; ring
  simp_rw [hcomp, integral_const_mul]
  rw [integral_sub_right_eq_self (fun p : E ↦ Real.exp (-(1 + t ^ 2) * ‖p‖ ^ 2)) w,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, mul_comm]

private lemma japaneseBracket_pow_four_mul_five_exp_le (x p : E3) :
    TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 5 *
      ‖Real.exp (-‖x‖ ^ 2 - ‖p‖ ^ 2)‖ ≤ 729 := by
  have hpoly : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ 3 ≤ 27 * Real.exp r := by
    intro r _
    have h1 : 1 + r / 3 ≤ Real.exp (r / 3) := by linarith [Real.add_one_le_exp (r / 3)]
    have h2 : (1 + r / 3) ^ 3 ≤ Real.exp r :=
      (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by rw [← Real.exp_natCast_mul]; ring_nf)
    calc (1 + r) ^ 3 ≤ (3 + r) ^ 3 := by gcongr; linarith
      _ = 27 * (1 + r / 3) ^ 3 := by ring
      _ ≤ 27 * Real.exp r := by gcongr
  have hx_le : TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) ≤ 27 * Real.exp (‖x‖ ^ 2) := by
    have h1x : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    rw [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have h4 : (1 + ‖x‖ ^ 2) ^ (1 / 2 * (4 : ℝ)) ≤ (1 + ‖x‖ ^ 2) ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    rw [Real.rpow_natCast] at h4; exact h4.trans (hpoly (‖x‖ ^ 2) (sq_nonneg _))
  have hp_le : TauCeti.PDE.japaneseBracket p ^ 5 ≤ 27 * Real.exp (‖p‖ ^ 2) := by
    have h1p : 1 ≤ 1 + ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p‖]
    rw [← Real.rpow_natCast (TauCeti.PDE.japaneseBracket p) 5, TauCeti.PDE.japaneseBracket_apply,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have h5 : (1 + ‖p‖ ^ 2) ^ (1 / 2 * (5 : ℝ)) ≤ (1 + ‖p‖ ^ 2) ^ ((3 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1p (by norm_num)
    rw [Real.rpow_natCast] at h5; exact h5.trans (hpoly (‖p‖ ^ 2) (sq_nonneg _))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hp_nn : 0 ≤ TauCeti.PDE.japaneseBracket p ^ 5 :=
    pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 5
  calc TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 5 *
        Real.exp (-‖x‖ ^ 2 - ‖p‖ ^ 2)
      ≤ (27 * Real.exp (‖x‖ ^ 2)) * (27 * Real.exp (‖p‖ ^ 2)) *
          Real.exp (-‖x‖ ^ 2 - ‖p‖ ^ 2) := by gcongr
    _ = 729 * (Real.exp (‖x‖ ^ 2) * Real.exp (‖p‖ ^ 2) * Real.exp (-‖x‖ ^ 2 - ‖p‖ ^ 2)) := by
        ring
    _ = 729 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show ‖x‖ ^ 2 + ‖p‖ ^ 2 + (-‖x‖ ^ 2 - ‖p‖ ^ 2) = 0 by ring, Real.exp_zero, mul_one]

/-- Non-vacuity witness instantiating `norm_interpFreeFlowIntegral_three_le` on the 3D phase-space
Gaussian $h(x, p) = e^{-\|x\|^2 - \|p\|^2}$ for all $1 \le c$, $\theta \in [0, 1]$, and
$t \ge 0$. -/
theorem norm_interpFreeFlowIntegral_gaussian_le
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : E3) :
    ‖interpFreeFlowIntegral c θ t (fun y p ↦ Real.exp (-‖y‖ ^ 2 - ‖p‖ ^ 2)) volume x‖ ≤
      8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
        (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-4 : ℝ)) *
        (1 + t)⁻¹ ^ 3 * 729 :=
  norm_interpFreeFlowIntegral_three_le hc hθ0 hθ1 (by norm_num) ht (by norm_num) _
    japaneseBracket_pow_four_mul_five_exp_le x

private lemma japaneseBracket_prod_weight_eq (a b : ℝ) (x p : E3) :
    TauCeti.PDE.japaneseBracket x ^ a * TauCeti.PDE.japaneseBracket p ^ 5 *
      ‖TauCeti.PDE.japaneseBracket x ^ (-a) * TauCeti.PDE.japaneseBracket p ^ (-b)‖ =
      TauCeti.PDE.japaneseBracket p ^ (5 - b) := by
  have hx_pos := TauCeti.PDE.japaneseBracket_pos x
  have hp_pos := TauCeti.PDE.japaneseBracket_pos p
  have hnn : 0 ≤ TauCeti.PDE.japaneseBracket x ^ (-a) * TauCeti.PDE.japaneseBracket p ^ (-b) :=
    mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hp_pos.le _)
  rw [Real.norm_of_nonneg hnn, ← Real.rpow_natCast (TauCeti.PDE.japaneseBracket p) 5,
    show ((5 : ℕ) : ℝ) = 5 from rfl, Real.rpow_neg hx_pos.le, Real.rpow_neg hp_pos.le]
  rw [show TauCeti.PDE.japaneseBracket x ^ a * TauCeti.PDE.japaneseBracket p ^ (5 : ℝ) *
      ((TauCeti.PDE.japaneseBracket x ^ a)⁻¹ * (TauCeti.PDE.japaneseBracket p ^ b)⁻¹) =
      (TauCeti.PDE.japaneseBracket x ^ a * (TauCeti.PDE.japaneseBracket x ^ a)⁻¹) *
        (TauCeti.PDE.japaneseBracket p ^ (5 : ℝ) * (TauCeti.PDE.japaneseBracket p ^ b)⁻¹) by ring,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hx_pos a).ne', one_mul,
    ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos, sub_eq_add_neg]

private lemma aestronglyMeasurable_japaneseBracket_prod (a b : ℝ) :
    AEStronglyMeasurable
      (fun q : E3 × E3 ↦
        TauCeti.PDE.japaneseBracket q.1 ^ a * TauCeti.PDE.japaneseBracket q.2 ^ b)
      volume := by
  have hcont : Continuous (fun q : E3 × E3 ↦
      (1 + ‖q.1‖ ^ 2) ^ (a / 2) * (1 + ‖q.2‖ ^ 2) ^ (b / 2)) :=
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have heq : (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ a * TauCeti.PDE.japaneseBracket q.2 ^ b) =
      fun q : E3 × E3 ↦ (1 + ‖q.1‖ ^ 2) ^ (a / 2) * (1 + ‖q.2‖ ^ 2) ^ (b / 2) := by
    ext ⟨x, p⟩; simp only [TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      one_div_mul_eq_div]
  rw [heq]; exact hcont.aestronglyMeasurable

/-- Non-vacuity witness instantiating both $L^1$ conservation and $(1 + t)^{-3}$ $L^\infty$
dispersive decay on the rational-power profile
$h(x, p) = \langle x \rangle^{-4} \langle p \rangle^{-5}$. -/
theorem interpFreeFlowIntegral_rational_witness
    {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let h : E3 → E3 → ℝ :=
      fun x p ↦
        TauCeti.PDE.japaneseBracket x ^ (-4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
    Integrable (Function.uncurry h) volume ∧
      (∫ x : E3, ‖interpFreeFlowIntegral c θ t h volume x‖ ≤ ∫ q : E3 × E3, ‖h q.1 q.2‖) ∧
      ∀ x : E3,
        ‖interpFreeFlowIntegral c θ t h volume x‖ ≤
          8 * max (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ))
            (∫ y : E3, TauCeti.PDE.japaneseBracket y ^ (-4 : ℝ)) *
            (1 + t)⁻¹ ^ 3 * 1 := by
  intro h
  have hmeas : AEStronglyMeasurable (Function.uncurry h) volume :=
    aestronglyMeasurable_japaneseBracket_prod (-4) (-5)
  have hbound : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
        TauCeti.PDE.japaneseBracket p ^ 5 * ‖h x p‖ ≤ 1 := by
    intro x p; dsimp only [h]
    rw [japaneseBracket_prod_weight_eq 4 5 x p, sub_self, Real.rpow_zero]
  have hbound_dim : ∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) *
        TauCeti.PDE.japaneseBracket p ^ (Module.finrank ℝ E3 + 2) * ‖h x p‖ ≤ 1 := by
    rw [finrank_euclideanSpace_fin]; exact hbound
  have hmeas_prod : AEStronglyMeasurable (Function.uncurry h) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hint : Integrable (Function.uncurry h) volume := by
    rw [Measure.volume_eq_prod]
    exact integrable_uncurry_of_japaneseBracket_bound
      (by rw [finrank_euclideanSpace_fin]; norm_num) hmeas_prod hbound_dim
  exact ⟨hint, integral_norm_interpFreeFlowIntegral_volume_le c θ t hint,
    norm_interpFreeFlowIntegral_three_le hc hθ0 hθ1 (by norm_num) ht zero_le_one h hbound⟩

/-- Sharpness of $s > 3$: at the critical exponent $s = 3$, the profile
$h_3(x, p) = \langle x \rangle^{-3} \langle p \rangle^{-5}$ satisfies
$\langle x \rangle^3 \langle p \rangle^5 |h_3(x, p)| = 1$ everywhere on $\mathbb{R}^6$, yet at
$\theta = 0$, $x = 0$, and $t \ge 2$,
$T_c^0[h_3](t, 0) \ge \frac{3\,\mathrm{vol}(B_1(0))}{16}\,\frac{\ln t}{t^3}$. -/
theorem interpFreeFlowIntegral_critical_weight_lower_bound
    (c : WithTop ℝ) {t : ℝ} (ht : 2 ≤ t) :
    let h₃ : E3 → E3 → ℝ :=
      fun x p ↦
        TauCeti.PDE.japaneseBracket x ^ (-3 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
    (∀ x p : E3,
      TauCeti.PDE.japaneseBracket x ^ (3 : ℝ) * TauCeti.PDE.japaneseBracket p ^ 5 *
        ‖h₃ x p‖ = 1) ∧
      (3 * volume.real (Metric.ball (0 : E3) 1) / 16) * (Real.log t / t ^ 3) ≤
        interpFreeFlowIntegral c 0 t h₃ volume 0 := by
  intro h₃
  refine ⟨fun x p ↦ ?_, ?_⟩
  · dsimp only [h₃]
    rw [japaneseBracket_prod_weight_eq 3 5 x p, sub_self, Real.rpow_zero]
  · rw [interpFreeFlowIntegral_zero_param]
    have ht_pos : 0 < t := by linarith
    have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    let f : ℝ → ℝ := fun r ↦ if t⁻¹ ≤ r ∧ r ≤ 1 then r ^ (-3 : ℝ) else 0
    have hlow : ∀ p : E3, ((1 / 16 : ℝ) * t⁻¹ ^ 3) * f ‖p‖ ≤ h₃ (0 - t • p) p := by
      intro p; dsimp only [f]
      split_ifs with hp
      · simp only [h₃, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le,
          TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow]
        have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (inv_pos.mpr ht_pos) hp.1
        have htp_ge : 1 ≤ t * ‖p‖ := by
          have h := hp.1; rwa [inv_eq_one_div, div_le_iff₀ ht_pos, mul_comm] at h
        have h1 : 1 + (t * ‖p‖) ^ 2 ≤ 2 * (t * ‖p‖) ^ 2 := by nlinarith [sq_nonneg (t * ‖p‖ - 1)]
        have h2 : 1 + ‖p‖ ^ 2 ≤ 2 := by nlinarith [hp.2, norm_nonneg p]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show 1 / 2 * (-3 : ℝ) = -3 / 2 by norm_num, show 1 / 2 * (-5 : ℝ) = -5 / 2 by norm_num]
        have hr1 : (2 * (t * ‖p‖) ^ 2) ^ (-3 / 2 : ℝ) ≤
            (1 + (t * ‖p‖) ^ 2) ^ (-3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
        have hr2 : (2 : ℝ) ^ (-5 / 2 : ℝ) ≤ (1 + ‖p‖ ^ 2) ^ (-5 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
        have hr1_eq : (2 * (t * ‖p‖) ^ 2) ^ (-3 / 2 : ℝ) =
            (2 : ℝ) ^ (-3 / 2 : ℝ) * t⁻¹ ^ 3 * ‖p‖ ^ (-3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (t * ‖p‖) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -3 by norm_num,
            Real.mul_rpow ht_pos.le hp_pos.le, Real.rpow_neg ht_pos.le,
            show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast]
          ring
        have h16 : (2 : ℝ) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (-5 / 2 : ℝ) = (1 / 16 : ℝ) := by
          rw [← Real.rpow_add two_pos,
            show (-3 / 2 : ℝ) + (-5 / 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg two_pos.le, Real.rpow_natCast]
          norm_num
        calc ((1 / 16 : ℝ) * t⁻¹ ^ 3) * ‖p‖ ^ (-3 : ℝ)
            = ((2 : ℝ) ^ (-3 / 2 : ℝ) * t⁻¹ ^ 3 * ‖p‖ ^ (-3 : ℝ)) *
                (2 : ℝ) ^ (-5 / 2 : ℝ) := by rw [← h16]; ring
          _ = (2 * (t * ‖p‖) ^ 2) ^ (-3 / 2 : ℝ) * (2 : ℝ) ^ (-5 / 2 : ℝ) := by rw [hr1_eq]
          _ ≤ (1 + (t * ‖p‖) ^ 2) ^ (-3 / 2 : ℝ) * (1 + ‖p‖ ^ 2) ^ (-5 / 2 : ℝ) := by gcongr
      · rw [mul_zero]
        exact mul_nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)
    have hf_eq_ind : (fun p : E3 ↦ f ‖p‖) =
        (Metric.closedBall (0 : E3) 1 \ Metric.ball (0 : E3) t⁻¹).indicator
          (fun p : E3 ↦ ‖p‖ ^ (-3 : ℝ)) := by
      ext p
      simp only [f, Set.indicator, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt]
      split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 ⟨h1.2, h1.1⟩);
        exact False.elim (h1 ⟨h2.2, h2.1⟩); rfl]
    have hf_int : Integrable (fun p : E3 ↦ f ‖p‖) volume := by
      rw [hf_eq_ind]
      have hs_meas : MeasurableSet (Metric.closedBall (0 : E3) 1 \ Metric.ball (0 : E3) t⁻¹) :=
        isClosed_closedBall.measurableSet.diff measurableSet_ball
      rw [integrable_indicator_iff hs_meas]
      have hdom : IntegrableOn (fun _ : E3 ↦ t ^ 3)
          (Metric.closedBall (0 : E3) 1 \ Metric.ball (0 : E3) t⁻¹) volume :=
        integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
      refine hdom.mono'
        (continuous_norm.measurable.pow_const (-3 : ℝ)).aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem hs_meas fun p hp ↦ ?_)
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt] at hp
      have hp_pos : 0 < ‖p‖ := lt_of_lt_of_le (inv_pos.mpr ht_pos) hp.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hp_pos.le _), Real.rpow_neg hp_pos.le,
        show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast]
      exact (inv_anti₀ (pow_pos (inv_pos.mpr ht_pos) 3)
        (pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hp.2 3)).trans_eq (by rw [inv_pow, inv_inv])
    have hp5_int := integrable_japaneseBracket_neg_rpow (E := E3) (μ := volume) (s := 5)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    have hh_int : Integrable (fun p : E3 ↦ h₃ (0 - t • p) p) volume := by
      have hae : AEStronglyMeasurable (fun p : E3 ↦ h₃ (0 - t • p) p) volume := by
        have hcont : Continuous (fun p : E3 ↦
            (1 + ‖0 - t • p‖ ^ 2) ^ ((-3 : ℝ) / 2) * (1 + ‖p‖ ^ 2) ^ ((-5 : ℝ) / 2)) :=
          (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)).mul
            (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
        have heq : (fun p : E3 ↦ h₃ (0 - t • p) p) = fun p : E3 ↦
            (1 + ‖0 - t • p‖ ^ 2) ^ ((-3 : ℝ) / 2) * (1 + ‖p‖ ^ 2) ^ ((-5 : ℝ) / 2) := by
          ext p; simp only [h₃, TauCeti.PDE.japaneseBracket_apply, Real.sqrt_eq_rpow]
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]; ring_nf
        rw [heq]; exact hcont.aestronglyMeasurable
      refine hp5_int.mono' hae (ae_of_all _ fun p ↦ ?_)
      have hx_le : TauCeti.PDE.japaneseBracket (0 - t • p) ^ (-3 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket _) (by norm_num)
      have hp_pos := TauCeti.PDE.japaneseBracket_pos p
      rw [Real.norm_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)
        (Real.rpow_nonneg hp_pos.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) hx_le
    have hrad : ∫ p : E3, f ‖p‖ = 3 * volume.real (Metric.ball (0 : E3) 1) * Real.log t := by
      rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
      simp only [Nat.cast_ofNat]
      rw [mul_assoc]
      congr 1
      have hae_Ioi : (fun r : ℝ ↦ r ^ (3 - 1) • f r) =ᵐ[volume.restrict (Set.Ioi 0)]
          ((Set.Ioc t⁻¹ 1).indicator (fun r : ℝ ↦ r⁻¹)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t⁻¹))] with r hr hne
        by_cases h1 : t⁻¹ < r ∧ r ≤ 1
        · have hf_eq : f r = r ^ (-3 : ℝ) := by simp [f, h1.1.le, h1.2]
          rw [smul_eq_mul, hf_eq, Set.indicator_of_mem (show r ∈ Set.Ioc t⁻¹ 1 from h1),
            show (3 - 1 : ℕ) = 2 by rfl, ← Real.rpow_natCast r 2, ← Real.rpow_add hr,
            show ((2 : ℕ) : ℝ) + (-3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        · have hnot : ¬ (t⁻¹ ≤ r ∧ r ≤ 1) := fun ⟨hle, hr1⟩ ↦
            h1 ⟨lt_of_le_of_ne hle (Ne.symm hne), hr1⟩
          have hf_eq : f r = 0 := by simp [f, hnot]
          rw [smul_eq_mul, hf_eq, mul_zero,
            Set.indicator_of_notMem (show r ∉ Set.Ioc t⁻¹ 1 from h1)]
      rw [integral_congr_ae hae_Ioi, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (by rintro r ⟨hr1, _⟩; exact lt_trans (inv_pos.mpr ht_pos) hr1),
        ← intervalIntegral.integral_of_le ht_inv_lt.le,
        integral_inv_of_pos (inv_pos.mpr ht_pos) zero_lt_one,
        one_div, inv_inv]
    calc (3 * volume.real (Metric.ball (0 : E3) 1) / 16) * (Real.log t / t ^ 3)
        = ((1 / 16 : ℝ) * t⁻¹ ^ 3) * (3 * volume.real (Metric.ball (0 : E3) 1) * Real.log t) := by
          rw [inv_pow]; ring
      _ = ((1 / 16 : ℝ) * t⁻¹ ^ 3) * ∫ p : E3, f ‖p‖ := by rw [hrad]
      _ = ∫ p : E3, ((1 / 16 : ℝ) * t⁻¹ ^ 3) * f ‖p‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ p : E3, h₃ (0 - t • p) p := integral_mono (hf_int.const_mul _) hh_int hlow

end Witnesses

end KineticTransport
