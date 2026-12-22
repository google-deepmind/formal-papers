/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.IdentityPerturbation
public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Eulerian Shape Derivatives, Boundary Shape Gradients, and Reynolds Domain Variation

This module develops general-space Eulerian shape calculus and $d$-dimensional Sokolowski--Zolésio
domain-variation formulas under localized $C^1$ perturbations of the identity:

1. **Deformed domains, Eulerian velocity, and Eulerian shape derivatives**:
   `PaperLib.Calculus.deformedDomain` ($\Omega_t = T_t(\Omega)$),
   `PaperLib.Calculus.eulerianVelocity` ($V(t, x) = \partial_t T(t, T_t^{-1}(x))$),
   `PaperLib.Calculus.HasEulerianShapeDeriv` and `PaperLib.Calculus.eulerianShapeDeriv`,
   equivalence with `HasDerivWithinAt` on $[0, \infty)$, congruence, and algebraic calculus rules.
2. **Hadamard--Zolésio boundary shape gradients and $L^2(\Gamma)$ steepest descent**:
   `PaperLib.Calculus.HasShapeGradient`, linearity, tangential invariance, normal steepest descent
   along $\langle V_0, n\rangle = -\delta J$, and $L^2(\Gamma)$ Cauchy--Schwarz optimality.
3. **Localized bump-diffeomorphism invariance and Reynolds transport in $\mathbb{R}^d$**:
   local $C^1$ topological invariance (`PaperLib.Calculus.eventually_identityPerturb_bounded_set`),
   compact-interior containment
   (`PaperLib.Calculus.eventually_identityPerturb_subset_of_closure_subset_interior`),
   Sokolowski--Zolésio Reynolds transport
   (`PaperLib.Calculus.hasDerivAt_setIntegral_identityPerturb_zero`), and both De Giorgi
   finite-perimeter and Gauss--Green boundary-integral Hadamard formulas, verified on $B(x_0, R)$.

## Main declarations

* `PaperLib.Calculus.deformedDomain`, `PaperLib.Calculus.eulerianVelocity`,
  `PaperLib.Calculus.HasEulerianShapeDeriv`, `PaperLib.Calculus.eulerianShapeDeriv`,
  `PaperLib.Calculus.HasShapeGradient`,
  `PaperLib.Calculus.neg_setIntegral_sq_le_setIntegral_mul_inner`.
* `PaperLib.Calculus.eventually_identityPerturb_bounded_set`,
  `PaperLib.Calculus.eventually_identityPerturb_subset_of_closure_subset_interior`,
  `PaperLib.Calculus.hasDerivAt_setIntegral_identityPerturb_zero`.
* `PaperLib.Calculus.hasEulerianShapeDeriv_domainIntegral_of_finitePerimeter`,
  `PaperLib.Calculus.hasShapeGradient_domainIntegral_of_finitePerimeter`,
  `PaperLib.Calculus.hasEulerianShapeDeriv_domainIntegral_of_gaussGreen`,
  `PaperLib.Calculus.hasShapeGradient_domainIntegral_of_gaussGreen`,
  `PaperLib.Calculus.exists_ball_shapeDeriv_benchmarks`.

## References

* Shafeequdheen P, Jyotiranjan Nayak, Vijayakrishna Rowthu, *Shape Gradient Based Non-Parametric
  Mumford-Shah Segmentation Without Level Sets*, arXiv:2505.01791 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bornology Calculus Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.Calculus

open PaperLib.Geometry.MeasureTheory

/-! ### Section 1: Deformed domains, Eulerian velocity, and Eulerian shape derivatives -/

section DeformedDomain

variable {E : Type*}

/-- Deformed domain $\Omega_t = T_t(\Omega)$ under $T : \mathbb{R} \to E \to E$. -/
def deformedDomain (T : ℝ → E → E) (t : ℝ) (Ω : Set E) : Set E := T t '' Ω

/-- Function-level unfolding of `PaperLib.Calculus.deformedDomain`. -/
lemma deformedDomain_def (T : ℝ → E → E) : deformedDomain T = fun t Ω ↦ T t '' Ω := by rfl

@[simp, grind =] lemma deformedDomain_apply (T : ℝ → E → E) (t : ℝ) (Ω : Set E) :
    deformedDomain T t Ω = T t '' Ω := by rfl

/-- Membership in `PaperLib.Calculus.deformedDomain`: $x \in \Omega_t \iff \exists y \in \Omega,\;
T_t(y) = x$. -/
theorem mem_deformedDomain {T : ℝ → E → E} {t : ℝ} {Ω : Set E} {x : E} :
    x ∈ deformedDomain T t Ω ↔ ∃ y ∈ Ω, T t y = x := by
  exact Set.mem_image (T t) Ω x

/-- Deforming $\Omega$ by the identity transformation family leaves $\Omega$ unchanged. -/
theorem deformedDomain_id (t : ℝ) (Ω : Set E) : deformedDomain (fun _ x ↦ x) t Ω = Ω := by
  exact Set.image_id Ω

/-- At $t = 0$, `Calculus.identityPerturb V₀` fixes every domain $\Omega$. -/
theorem deformedDomain_identityPerturb_zero [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : E → E) (Ω : Set E) : deformedDomain (identityPerturb V₀) 0 Ω = Ω := by
  rw [deformedDomain_apply]; simp

end DeformedDomain

section EulerianVelocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Non-autonomous **Eulerian velocity field** $V(t, x) = \partial_s|_{s=t} T_s(T_t^{-1}(x))$
associated to $T : \mathbb{R} \to E \to E$, defined via `Function.invFun (T t)`. -/
def eulerianVelocity (T : ℝ → E → E) (t : ℝ) (x : E) : E :=
  deriv (fun s : ℝ ↦ T s (Function.invFun (T t) x)) t

/-- Definitional formula for `PaperLib.Calculus.eulerianVelocity`. -/
lemma eulerianVelocity_def (T : ℝ → E → E) (t : ℝ) (x : E) :
    eulerianVelocity T t x = deriv (fun s : ℝ ↦ T s (Function.invFun (T t) x)) t := by rfl

/-- When $T_0 = \mathrm{id}_E$, $V(0, x)$ reduces to $\partial_s|_{s=0} T_s(x)$. -/
theorem eulerianVelocity_zero_of_id {T : ℝ → E → E} (hT : ∀ x : E, T 0 x = x) (x : E) :
    eulerianVelocity T 0 x = deriv (fun s : ℝ ↦ T s x) 0 := by
  have hinv : Function.invFun (T 0) x = x := by
    rw [show T 0 = id from funext hT]
    exact Function.leftInverse_invFun Function.injective_id x
  rw [eulerianVelocity_def, hinv]

/-- Initial Eulerian velocity of `Calculus.identityPerturb V₀` at $t = 0$ equals $V_0(x)$. -/
@[simp, grind =] theorem eulerianVelocity_identityPerturb_zero (V₀ : E → E) (x : E) :
    eulerianVelocity (identityPerturb V₀) 0 x = V₀ x := by
  rw [eulerianVelocity_zero_of_id (identityPerturb_zero V₀) x]
  exact (hasDerivAt_identityPerturb_zero V₀ x).deriv

/-- For a globally $M$-Lipschitz vector field $V_0$ on a complete real normed space and $|t| M < 1$,
the Eulerian velocity of `Calculus.identityPerturb V₀` at $(t, x)$ equals
$V_0((I + t V_0)^{-1}(x))$. -/
theorem eulerianVelocity_identityPerturb_of_lipschitz [CompleteSpace E]
    {V₀ : E → E} {M : ℝ} (hM : 0 ≤ M) (hlip : ∀ x y : E, ‖V₀ x - V₀ y‖ ≤ M * ‖x - y‖)
    {t : ℝ} (ht : |t| * M < 1) (x : E) :
    eulerianVelocity (identityPerturb V₀) t x =
      V₀ ((identityPerturbEquiv hM hlip ht).symm x) := by
  let e := identityPerturbEquiv hM hlip ht
  have hinj := injective_identityPerturb hM hlip ht
  have hinv : Function.invFun (identityPerturb V₀ t) x = e.symm x :=
    hinj ((Function.invFun_eq ⟨e.symm x, e.apply_symm_apply x⟩).trans (e.apply_symm_apply x).symm)
  have hd : HasDerivAt (fun s : ℝ ↦ identityPerturb V₀ s (e.symm x)) (V₀ (e.symm x)) t := by
    simp_rw [identityPerturb_def]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (V₀ (e.symm x))).const_add (e.symm x)
  rw [eulerianVelocity_def, hinv, hd.deriv]

end EulerianVelocity

section EulerianShapeDeriv

variable {E : Type*}

/-- Predicate asserting that $J : \mathrm{Set}\,E \to \mathbb{R}$ has right-sided **Eulerian shape
derivative** $d \in \mathbb{R}$ at $\Omega$ along $T : \mathbb{R} \to E \to E$:
$\lim_{t \to 0^+} t^{-1}(J(T_t(\Omega)) - J(\Omega)) = d$. -/
def HasEulerianShapeDeriv (J : Set E → ℝ) (Ω : Set E) (T : ℝ → E → E) (d : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ * (J (T t '' Ω) - J Ω)) (𝓝[>] 0) (𝓝 d)

/-- Value of the right-sided **Eulerian shape derivative**
$dJ(\Omega; T) = \lim_{t \to 0^+} t^{-1}(J(T_t(\Omega)) - J(\Omega))$. -/
def eulerianShapeDeriv (J : Set E → ℝ) (Ω : Set E) (T : ℝ → E → E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * (J (T t '' Ω) - J Ω))

/-- Definitional equality for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
lemma hasEulerianShapeDeriv_def (J : Set E → ℝ) (Ω : Set E) (T : ℝ → E → E) (d : ℝ) :
    HasEulerianShapeDeriv J Ω T d =
      Tendsto (fun t : ℝ ↦ t⁻¹ * (J (T t '' Ω) - J Ω)) (𝓝[>] 0) (𝓝 d) := by rfl

@[simp, grind =] lemma hasEulerianShapeDeriv_iff {J : Set E → ℝ} {Ω : Set E}
    {T : ℝ → E → E} {d : ℝ} :
    HasEulerianShapeDeriv J Ω T d ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ * (J (T t '' Ω) - J Ω)) (𝓝[>] 0) (𝓝 d) := by exact Iff.rfl

/-- Definitional formula for `PaperLib.Calculus.eulerianShapeDeriv`. -/
lemma eulerianShapeDeriv_def (J : Set E → ℝ) (Ω : Set E) (T : ℝ → E → E) :
    eulerianShapeDeriv J Ω T =
      limUnder (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ t⁻¹ * (J (T t '' Ω) - J Ω)) := by rfl

variable {J J₁ J₂ : Set E → ℝ} {Ω : Set E} {T T₁ T₂ : ℝ → E → E} {d d₁ d₂ : ℝ}

/-- Uniqueness of the Eulerian shape derivative along a transformation family. -/
theorem HasEulerianShapeDeriv.unique (h₁ : HasEulerianShapeDeriv J Ω T d₁)
    (h₂ : HasEulerianShapeDeriv J Ω T d₂) : d₁ = d₂ := by exact tendsto_nhds_unique h₁ h₂

/-- Evaluation of `PaperLib.Calculus.eulerianShapeDeriv` from
`PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem HasEulerianShapeDeriv.eulerianShapeDeriv_eq (h : HasEulerianShapeDeriv J Ω T d) :
    eulerianShapeDeriv J Ω T = d := by exact h.limUnder_eq

/-- Whenever $T_0(\Omega) = \Omega$, `HasEulerianShapeDeriv` is equivalent to `HasDerivWithinAt` on
$[0, \infty)$ at $0$. -/
theorem hasEulerianShapeDeriv_iff_hasDerivWithinAt (h0 : T 0 '' Ω = Ω) :
    HasEulerianShapeDeriv J Ω T d ↔ HasDerivWithinAt (fun t : ℝ ↦ J (T t '' Ω)) d (Ici 0) 0 := by
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasEulerianShapeDeriv_def, hasDerivWithinAt_iff_tendsto_slope, hdiff]
  exact tendsto_congr fun t ↦ by simp [slope, h0]

/-- Bridge from `HasDerivAt` at $0$ to `PaperLib.Calculus.HasEulerianShapeDeriv` when
$T_0(\Omega) = \Omega$. -/
theorem HasEulerianShapeDeriv.of_hasDerivAt (h0 : T 0 '' Ω = Ω)
    (hd : HasDerivAt (fun t : ℝ ↦ J (T t '' Ω)) d 0) : HasEulerianShapeDeriv J Ω T d :=
  (hasEulerianShapeDeriv_iff_hasDerivWithinAt h0).mpr hd.hasDerivWithinAt

/-- Congruence of `PaperLib.Calculus.HasEulerianShapeDeriv` under eventual equality on
$\mathcal{N}_{>0}(0)$. -/
theorem HasEulerianShapeDeriv.congr_of_eventuallyEq (h : HasEulerianShapeDeriv J₁ Ω T₁ d)
    (h0 : J₁ Ω = J₂ Ω)
    (hev : (fun t : ℝ ↦ J₁ (T₁ t '' Ω)) =ᶠ[𝓝[>] 0] (fun t : ℝ ↦ J₂ (T₂ t '' Ω))) :
    HasEulerianShapeDeriv J₂ Ω T₂ d := by
  rw [hasEulerianShapeDeriv_def] at h ⊢
  refine h.congr' (hev.mono fun t ht ↦ ?_); dsimp only at ht ⊢; rw [ht, h0]

/-- Constant shape functionals have zero Eulerian shape derivative. -/
theorem hasEulerianShapeDeriv_const (c : ℝ) (Ω : Set E) (T : ℝ → E → E) :
    HasEulerianShapeDeriv (fun _ ↦ c) Ω T 0 := by simp

/-- Sum rule for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem HasEulerianShapeDeriv.add (h₁ : HasEulerianShapeDeriv J₁ Ω T d₁)
    (h₂ : HasEulerianShapeDeriv J₂ Ω T d₂) :
    HasEulerianShapeDeriv (fun S ↦ J₁ S + J₂ S) Ω T (d₁ + d₂) := by
  rw [hasEulerianShapeDeriv_def] at h₁ h₂ ⊢; exact (h₁.add h₂).congr fun t ↦ by ring

/-- Difference rule for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem HasEulerianShapeDeriv.sub (h₁ : HasEulerianShapeDeriv J₁ Ω T d₁)
    (h₂ : HasEulerianShapeDeriv J₂ Ω T d₂) :
    HasEulerianShapeDeriv (fun S ↦ J₁ S - J₂ S) Ω T (d₁ - d₂) := by
  rw [hasEulerianShapeDeriv_def] at h₁ h₂ ⊢; exact (h₁.sub h₂).congr fun t ↦ by ring

/-- Negation rule for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem HasEulerianShapeDeriv.neg (h : HasEulerianShapeDeriv J Ω T d) :
    HasEulerianShapeDeriv (fun S ↦ -J S) Ω T (-d) := by
  rw [hasEulerianShapeDeriv_def] at h ⊢; exact h.neg.congr fun t ↦ by ring

/-- Constant scalar multiplication rule for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem HasEulerianShapeDeriv.const_mul (c : ℝ) (h : HasEulerianShapeDeriv J Ω T d) :
    HasEulerianShapeDeriv (fun S ↦ c * J S) Ω T (c * d) := by
  rw [hasEulerianShapeDeriv_def] at h ⊢; exact (h.const_mul c).congr fun t ↦ by ring

/-- Finite-sum linearity rule for `PaperLib.Calculus.HasEulerianShapeDeriv`. -/
theorem hasEulerianShapeDeriv_finset_sum {ι : Type*} (s : Finset ι) {J : ι → Set E → ℝ}
    {d : ι → ℝ} (h : ∀ i ∈ s, HasEulerianShapeDeriv (J i) Ω T (d i)) :
    HasEulerianShapeDeriv (fun S ↦ ∑ i ∈ s, J i S) Ω T (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    simpa only [Finset.sum_insert hat] using
      (h a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Product (Leibniz) rule for `PaperLib.Calculus.HasEulerianShapeDeriv` when
$T_0(\Omega) = \Omega$. -/
theorem HasEulerianShapeDeriv.mul (h₁ : HasEulerianShapeDeriv J₁ Ω T d₁)
    (h₂ : HasEulerianShapeDeriv J₂ Ω T d₂) (h0 : T 0 '' Ω = Ω) :
    HasEulerianShapeDeriv (fun S ↦ J₁ S * J₂ S) Ω T (d₁ * J₂ Ω + J₁ Ω * d₂) := by
  rw [hasEulerianShapeDeriv_iff_hasDerivWithinAt h0] at h₁ h₂ ⊢
  have hm := h₁.mul h₂; rwa [h0] at hm

/-- Square chain rule for `PaperLib.Calculus.HasEulerianShapeDeriv` when $T_0(\Omega) = \Omega$. -/
theorem HasEulerianShapeDeriv.pow_two (h : HasEulerianShapeDeriv J Ω T d) (h0 : T 0 '' Ω = Ω) :
    HasEulerianShapeDeriv (fun S ↦ J S ^ 2) Ω T (2 * J Ω * d) := by
  rw [hasEulerianShapeDeriv_iff_hasDerivWithinAt h0] at h ⊢
  have hp := h.pow 2; rw [h0] at hp; exact hp.congr_deriv (by ring)

/-- Quotient rule for `PaperLib.Calculus.HasEulerianShapeDeriv` when $T_0(\Omega) = \Omega$ and
$J_2(\Omega) \ne 0$. -/
theorem HasEulerianShapeDeriv.div (h₁ : HasEulerianShapeDeriv J₁ Ω T d₁)
    (h₂ : HasEulerianShapeDeriv J₂ Ω T d₂) (h0 : T 0 '' Ω = Ω) (hne : J₂ Ω ≠ 0) :
    HasEulerianShapeDeriv (fun S ↦ J₁ S / J₂ S) Ω T ((d₁ * J₂ Ω - J₁ Ω * d₂) / J₂ Ω ^ 2) := by
  rw [hasEulerianShapeDeriv_iff_hasDerivWithinAt h0] at h₁ h₂ ⊢
  have hd := h₁.div h₂ (by rwa [h0]); rwa [h0] at hd

end EulerianShapeDeriv

section ShapeGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Hadamard--Zolésio **boundary shape-gradient representation** for $J : \mathrm{Set}\,E \to
\mathbb{R}$ at $\Omega$ over boundary $\Gamma$ with measure $\mu_\Gamma$ and outward normal $n$. -/
def HasShapeGradient (J : Set E → ℝ) (Ω Γ : Set E) (μΓ : Measure E)
    (nField : E → E) (δJ : E → ℝ) : Prop :=
  IntegrableOn δJ Γ μΓ ∧ ∀ V₀ : E → E, ContDiff ℝ 1 V₀ →
    HasEulerianShapeDeriv J Ω (identityPerturb V₀) (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ)

/-- Definitional equality for `PaperLib.Calculus.HasShapeGradient`. -/
lemma hasShapeGradient_def (J : Set E → ℝ) (Ω Γ : Set E) (μΓ : Measure E)
    (nField : E → E) (δJ : E → ℝ) :
    HasShapeGradient J Ω Γ μΓ nField δJ = (IntegrableOn δJ Γ μΓ ∧ ∀ V₀ : E → E, ContDiff ℝ 1 V₀ →
      HasEulerianShapeDeriv J Ω (identityPerturb V₀)
        (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ)) := by rfl

@[grind =] lemma hasShapeGradient_iff {J : Set E → ℝ} {Ω Γ : Set E} {μΓ : Measure E}
    {nField : E → E} {δJ : E → ℝ} :
    HasShapeGradient J Ω Γ μΓ nField δJ ↔ IntegrableOn δJ Γ μΓ ∧ ∀ V₀ : E → E, ContDiff ℝ 1 V₀ →
      HasEulerianShapeDeriv J Ω (identityPerturb V₀)
        (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) := by exact Iff.rfl

variable {J J₁ J₂ : Set E → ℝ} {Ω Γ : Set E} {μΓ : Measure E} {nField : E → E}
  {δJ δJ₁ δJ₂ : E → ℝ}

/-- Boundary $L^1$ integrability projection from `PaperLib.Calculus.HasShapeGradient`. -/
theorem HasShapeGradient.integrableOn (h : HasShapeGradient J Ω Γ μΓ nField δJ) :
    IntegrableOn δJ Γ μΓ := by exact h.1

/-- Eulerian shape derivative evaluation along any $C^1$ perturbation field. -/
theorem HasShapeGradient.hasEulerianShapeDeriv (h : HasShapeGradient J Ω Γ μΓ nField δJ)
    {V₀ : E → E} (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv J Ω (identityPerturb V₀)
      (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) := by exact h.2 V₀ hV₀

/-- Constant functionals have boundary shape gradient identically equal to $0$. -/
theorem hasShapeGradient_const (c : ℝ) (Ω Γ : Set E) (μΓ : Measure E) (nField : E → E) :
    HasShapeGradient (fun _ ↦ c) Ω Γ μΓ nField (fun _ ↦ 0) := by
  exact ⟨integrableOn_zero, fun _ _ ↦ by simp⟩

/-- Scalar multiplication of `PaperLib.Calculus.HasShapeGradient`. -/
theorem HasShapeGradient.const_mul (c : ℝ) (h : HasShapeGradient J Ω Γ μΓ nField δJ) :
    HasShapeGradient (fun S ↦ c * J S) Ω Γ μΓ nField (fun x ↦ c * δJ x) := by
  refine ⟨h.1.const_mul c, fun V₀ hV₀ ↦ ?_⟩
  have hint_eq : (∫ x in Γ, c * δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) =
      c * ∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ := by
    simp_rw [mul_assoc]; exact integral_const_mul c _
  exact hint_eq ▸ (h.2 V₀ hV₀).const_mul c

/-- Negation rule for `PaperLib.Calculus.HasShapeGradient`. -/
theorem HasShapeGradient.neg (h : HasShapeGradient J Ω Γ μΓ nField δJ) :
    HasShapeGradient (fun S ↦ -J S) Ω Γ μΓ nField (fun x ↦ -δJ x) := by
  refine ⟨h.1.neg, fun V₀ hV₀ ↦ ?_⟩
  have hint_eq : (∫ x in Γ, -δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) =
      -(∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) := by simp_rw [neg_mul]; exact integral_neg _
  exact hint_eq ▸ (h.2 V₀ hV₀).neg

private lemma integrableOn_mul_inner_of_compact_closure [OpensMeasurableSpace E]
    {V₀ : E → E} (hΓ_meas : MeasurableSet Γ) (hΓ_comp : IsCompact (closure Γ))
    (hn_meas : AEStronglyMeasurable nField (μΓ.restrict Γ))
    (hn_bdd : ∃ C : ℝ, ∀ x ∈ Γ, ‖nField x‖ ≤ C) (hδ : IntegrableOn δJ Γ μΓ) (hV₀ : Continuous V₀) :
    IntegrableOn (fun x ↦ δJ x * ⟪V₀ x, nField x⟫_ℝ) Γ μΓ := by
  obtain ⟨C, hC⟩ := hn_bdd
  obtain ⟨M, hM⟩ := hΓ_comp.exists_bound_of_continuousOn hV₀.continuousOn
  have hV_meas : AEStronglyMeasurable V₀ (μΓ.restrict Γ) :=
    hV₀.continuousOn.aestronglyMeasurable_of_subset_isCompact hΓ_comp hΓ_meas subset_closure
  rw [IntegrableOn]
  simpa only [mul_comm (δJ _)] using hδ.bdd_mul (c := max M 0 * max C 0) (hV_meas.inner hn_meas) (by
    filter_upwards [ae_restrict_mem hΓ_meas] with x hx
    calc ‖⟪V₀ x, nField x⟫_ℝ‖ ≤ ‖V₀ x‖ * ‖nField x‖ := norm_inner_le_norm _ _
      _ ≤ max M 0 * max C 0 := mul_le_mul ((hM x (subset_closure hx)).trans (le_max_left M 0))
          ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right M 0))

/-- Addition rule for `PaperLib.Calculus.HasShapeGradient`. -/
theorem HasShapeGradient.add [OpensMeasurableSpace E]
    (hΓ_meas : MeasurableSet Γ) (hΓ_comp : IsCompact (closure Γ))
    (hn_meas : AEStronglyMeasurable nField (μΓ.restrict Γ))
    (hn_bdd : ∃ C : ℝ, ∀ x ∈ Γ, ‖nField x‖ ≤ C)
    (h₁ : HasShapeGradient J₁ Ω Γ μΓ nField δJ₁) (h₂ : HasShapeGradient J₂ Ω Γ μΓ nField δJ₂) :
    HasShapeGradient (fun S ↦ J₁ S + J₂ S) Ω Γ μΓ nField (fun x ↦ δJ₁ x + δJ₂ x) := by
  refine ⟨h₁.1.add h₂.1, fun V₀ hV₀ ↦ ?_⟩
  have hi₁ := integrableOn_mul_inner_of_compact_closure hΓ_meas hΓ_comp hn_meas hn_bdd
    h₁.1 hV₀.continuous
  have hi₂ := integrableOn_mul_inner_of_compact_closure hΓ_meas hΓ_comp hn_meas hn_bdd
    h₂.1 hV₀.continuous
  have hint_eq : (∫ x in Γ, (δJ₁ x + δJ₂ x) * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) =
      (∫ x in Γ, δJ₁ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) + ∫ x in Γ, δJ₂ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ := by
    simp_rw [add_mul]; exact integral_add hi₁ hi₂
  exact hint_eq ▸ (h₁.2 V₀ hV₀).add (h₂.2 V₀ hV₀)

/-- Subtraction rule for `PaperLib.Calculus.HasShapeGradient`. -/
theorem HasShapeGradient.sub [OpensMeasurableSpace E]
    (hΓ_meas : MeasurableSet Γ) (hΓ_comp : IsCompact (closure Γ))
    (hn_meas : AEStronglyMeasurable nField (μΓ.restrict Γ))
    (hn_bdd : ∃ C : ℝ, ∀ x ∈ Γ, ‖nField x‖ ≤ C)
    (h₁ : HasShapeGradient J₁ Ω Γ μΓ nField δJ₁) (h₂ : HasShapeGradient J₂ Ω Γ μΓ nField δJ₂) :
    HasShapeGradient (fun S ↦ J₁ S - J₂ S) Ω Γ μΓ nField (fun x ↦ δJ₁ x - δJ₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add hΓ_meas hΓ_comp hn_meas hn_bdd h₂.neg

/-- Finite-sum linearity rule for `PaperLib.Calculus.HasShapeGradient`. -/
theorem hasShapeGradient_finset_sum [OpensMeasurableSpace E] {ι : Type*} (s : Finset ι)
    {J : ι → Set E → ℝ} {δJ : ι → E → ℝ} (hΓ_meas : MeasurableSet Γ)
    (hΓ_comp : IsCompact (closure Γ)) (hn_meas : AEStronglyMeasurable nField (μΓ.restrict Γ))
    (hn_bdd : ∃ C : ℝ, ∀ x ∈ Γ, ‖nField x‖ ≤ C)
    (h : ∀ i ∈ s, HasShapeGradient (J i) Ω Γ μΓ nField (δJ i)) :
    HasShapeGradient (fun S ↦ ∑ i ∈ s, J i S) Ω Γ μΓ nField (fun x ↦ ∑ i ∈ s, δJ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasShapeGradient_iff]
  | @insert a t hat ih =>
    simpa only [Finset.sum_insert hat] using (h a (Finset.mem_insert_self a t)).add
      hΓ_meas hΓ_comp hn_meas hn_bdd (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Tangential invariance of Eulerian shape derivatives**. -/
theorem HasShapeGradient.hasEulerianShapeDeriv_congr_normal
    (h : HasShapeGradient J Ω Γ μΓ nField δJ) (hΓ : MeasurableSet Γ) {V₀ W₀ : E → E}
    (hV₀ : ContDiff ℝ 1 V₀) (hnorm_eq : ∀ x ∈ Γ, ⟪V₀ x, nField x⟫_ℝ = ⟪W₀ x, nField x⟫_ℝ) :
    HasEulerianShapeDeriv J Ω (identityPerturb V₀)
      (∫ x in Γ, δJ x * ⟪W₀ x, nField x⟫_ℝ ∂μΓ) := by
  have hcongr : (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) =
      ∫ x in Γ, δJ x * ⟪W₀ x, nField x⟫_ℝ ∂μΓ :=
    setIntegral_congr_fun hΓ fun x hx ↦ by simp only [hnorm_eq x hx]
  exact hcongr ▸ h.2 V₀ hV₀

/-- Equality of `Calculus.eulerianShapeDeriv` values for fields with equal normal trace. -/
theorem HasShapeGradient.eulerianShapeDeriv_eq_of_inner_eq
    (h : HasShapeGradient J Ω Γ μΓ nField δJ) (hΓ : MeasurableSet Γ) {V₀ W₀ : E → E}
    (hV₀ : ContDiff ℝ 1 V₀) (hW₀ : ContDiff ℝ 1 W₀)
    (hnorm_eq : ∀ x ∈ Γ, ⟪V₀ x, nField x⟫_ℝ = ⟪W₀ x, nField x⟫_ℝ) :
    eulerianShapeDeriv J Ω (identityPerturb V₀) = eulerianShapeDeriv J Ω (identityPerturb W₀) := by
  rw [(h.hasEulerianShapeDeriv_congr_normal hΓ hV₀ hnorm_eq).eulerianShapeDeriv_eq,
    (h.2 W₀ hW₀).eulerianShapeDeriv_eq]

/-- Purely tangential $C^1$ velocity fields ($\langle V_0, n\rangle = 0$ on $\Gamma$) produce zero
Eulerian shape derivative. -/
theorem HasShapeGradient.hasEulerianShapeDeriv_zero_of_tangential
    (h : HasShapeGradient J Ω Γ μΓ nField δJ) (hΓ : MeasurableSet Γ) {V₀ : E → E}
    (hV₀ : ContDiff ℝ 1 V₀) (htan : ∀ x ∈ Γ, ⟪V₀ x, nField x⟫_ℝ = 0) :
    HasEulerianShapeDeriv J Ω (identityPerturb V₀) 0 := by
  have hz : (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) = 0 := by
    rw [setIntegral_congr_fun hΓ (g := fun _ ↦ 0) fun x hx ↦ by simp [htan x hx], integral_zero]
  exact hz ▸ h.2 V₀ hV₀

/-- **$L^2(\Gamma)$ steepest-descent variation** along $\langle V_0, n\rangle = -\delta J$. -/
theorem HasShapeGradient.hasEulerianShapeDeriv_steepestDescent
    (h : HasShapeGradient J Ω Γ μΓ nField δJ) (hΓ : MeasurableSet Γ)
    (hL2 : MemLp δJ 2 (μΓ.restrict Γ)) {V₀ : E → E} (hV₀ : ContDiff ℝ 1 V₀)
    (hV : ∀ x ∈ Γ, ⟪V₀ x, nField x⟫_ℝ = -δJ x) :
    IntegrableOn (fun x ↦ (δJ x) ^ 2) Γ μΓ ∧
      HasEulerianShapeDeriv J Ω (identityPerturb V₀) (-∫ x in Γ, (δJ x) ^ 2 ∂μΓ) ∧
      -∫ x in Γ, (δJ x) ^ 2 ∂μΓ ≤ 0 := by
  have hcongr : (∫ x in Γ, δJ x * ⟪V₀ x, nField x⟫_ℝ ∂μΓ) = -∫ x in Γ, (δJ x) ^ 2 ∂μΓ := by
    rw [setIntegral_congr_fun hΓ fun x hx ↦
      show δJ x * ⟪V₀ x, nField x⟫_ℝ = -((δJ x) ^ 2) by rw [hV x hx]; ring]
    exact integral_neg (μ := μΓ.restrict Γ) (fun x ↦ (δJ x) ^ 2)
  exact ⟨hL2.integrable_sq, hcongr ▸ h.2 V₀ hV₀,
    neg_nonpos.mpr (integral_nonneg fun x ↦ sq_nonneg (δJ x))⟩

/-- Normal-field steepest descent when $\|n(x)\| = 1$ and $V_0(x) = -\delta J(x)\,n(x)$ on $\Gamma$.
-/
theorem HasShapeGradient.hasEulerianShapeDeriv_neg_smul_normal
    (h : HasShapeGradient J Ω Γ μΓ nField δJ) (hΓ : MeasurableSet Γ)
    (hL2 : MemLp δJ 2 (μΓ.restrict Γ)) (hn : ∀ x ∈ Γ, ‖nField x‖ = 1) {V₀ : E → E}
    (hV₀ : ContDiff ℝ 1 V₀) (hV : ∀ x ∈ Γ, V₀ x = -δJ x • nField x) :
    IntegrableOn (fun x ↦ (δJ x) ^ 2) Γ μΓ ∧
      HasEulerianShapeDeriv J Ω (identityPerturb V₀) (-∫ x in Γ, (δJ x) ^ 2 ∂μΓ) ∧
      -∫ x in Γ, (δJ x) ^ 2 ∂μΓ ≤ 0 := by
  refine h.hasEulerianShapeDeriv_steepestDescent hΓ hL2 hV₀ fun x hx ↦ ?_
  rw [hV x hx, real_inner_smul_left, real_inner_self_eq_norm_sq, hn x hx]; ring

/-- **$L^2(\Gamma)$ Cauchy--Schwarz steepest-descent optimality**. -/
theorem neg_setIntegral_sq_le_setIntegral_mul_inner {W₀ : E → E}
    (hδ : MemLp δJ 2 (μΓ.restrict Γ)) (hW : MemLp (fun x ↦ ⟪W₀ x, nField x⟫_ℝ) 2 (μΓ.restrict Γ))
    (hnorm : ∫ x in Γ, ⟪W₀ x, nField x⟫_ℝ ^ 2 ∂μΓ ≤ ∫ x in Γ, (δJ x) ^ 2 ∂μΓ) :
    -∫ x in Γ, (δJ x) ^ 2 ∂μΓ ≤ ∫ x in Γ, δJ x * ⟪W₀ x, nField x⟫_ℝ ∂μΓ := by
  have hf2 : Integrable (fun x ↦ δJ x ^ 2) (μΓ.restrict Γ) := hδ.integrable_sq
  have hg2 : Integrable (fun x ↦ ⟪W₀ x, nField x⟫_ℝ ^ 2) (μΓ.restrict Γ) := hW.integrable_sq
  have hfg : Integrable (fun x ↦ δJ x * ⟪W₀ x, nField x⟫_ℝ) (μΓ.restrict Γ) :=
    hδ.integrable_mul hW
  have hsum : Integrable (fun x ↦ -(δJ x ^ 2 + ⟪W₀ x, nField x⟫_ℝ ^ 2)) (μΓ.restrict Γ) :=
    (hf2.add hg2).fun_neg
  have hint_le := integral_mono hsum (hfg.const_mul 2) fun x ↦ by
    dsimp only; nlinarith [sq_nonneg (δJ x + ⟪W₀ x, nField x⟫_ℝ)]
  have hlhs : (∫ x in Γ, -(δJ x ^ 2 + ⟪W₀ x, nField x⟫_ℝ ^ 2) ∂μΓ) =
      -((∫ x in Γ, δJ x ^ 2 ∂μΓ) + ∫ x in Γ, ⟪W₀ x, nField x⟫_ℝ ^ 2 ∂μΓ) :=
    (integral_neg _).trans (congrArg Neg.neg (integral_add hf2 hg2))
  have hrhs : (∫ x in Γ, 2 * (δJ x * ⟪W₀ x, nField x⟫_ℝ) ∂μΓ) =
      2 * ∫ x in Γ, δJ x * ⟪W₀ x, nField x⟫_ℝ ∂μΓ := integral_const_mul 2 _
  linarith

end ShapeGradient

/-! ### Section 3: Localized bump diffeomorphisms and Reynolds transport in $\mathbb{R}^d$ -/

section EuclideanReynolds

variable {d : ℕ}

private lemma exists_compactSupport_lip_eqOn_nhds
    {K W : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV₀ : ContDiffOn ℝ 1 V₀ W) :
    ∃ (W₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (M : ℝ)
      (U : Set (EuclideanSpace ℝ (Fin d))),
      ContDiff ℝ 1 W₀ ∧ HasCompactSupport W₀ ∧ tsupport W₀ ⊆ W ∧
      0 < M ∧ (∀ x, ‖fderiv ℝ W₀ x‖ ≤ M) ∧ (∀ x y, ‖W₀ x - W₀ y‖ ≤ M * ‖x - y‖) ∧
      IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧ EqOn W₀ V₀ U := by
  obtain ⟨W₀, hW₀_cd, hW₀_cs, hW₀_ts, U, hU_open, hKU, hUW, hW₀_eq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 1) hK hW hKW hV₀
  have hdf_cs : HasCompactSupport (fderiv ℝ W₀) := by
    refine HasCompactSupport.of_support_subset_isCompact hW₀_cs.isCompact fun x hx ↦ ?_
    by_contra hx_not
    have hev : W₀ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
    exact hx (by simp [hev.fderiv_eq])
  obtain ⟨M₀, hM₀⟩ := hdf_cs.exists_bound_of_continuous (hW₀_cd.continuous_fderiv one_ne_zero)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hM_bound : ∀ x, ‖fderiv ℝ W₀ x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 1)
  exact ⟨W₀, M, U, hW₀_cd, hW₀_cs, hW₀_ts, hM_pos, hM_bound,
    norm_sub_le_of_norm_fderiv_le hM_pos.le (hW₀_cd.differentiable one_ne_zero) hM_bound,
    hU_open, hKU, hUW, hW₀_eq⟩

/-- **Localized bump-diffeomorphism invariance on bounded Euclidean sets**: for *any* bounded set
$\Omega \subseteq \mathbb{R}^d$ and *any* $V_0 \in C^1(\mathbb{R}^d, \mathbb{R}^d)$ (without global
Lipschitz assumptions on $V_0$), for all $t$ near $0$, $I + t V_0$ is injective on
$\overline{\Omega}$ with positive Jacobian determinant on $\overline{\Omega}$, commutes with
`frontier` and `closure`, and preserves openness. -/
theorem eventually_identityPerturb_bounded_set
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded Ω)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      InjOn (identityPerturb V₀ t) (closure Ω) ∧
      (∀ x ∈ closure Ω, 0 < (fderiv ℝ (identityPerturb V₀ t) x).det) ∧
      frontier (identityPerturb V₀ t '' Ω) = identityPerturb V₀ t '' frontier Ω ∧
      closure (identityPerturb V₀ t '' Ω) = identityPerturb V₀ t '' closure Ω ∧
      (IsOpen Ω → IsOpen (identityPerturb V₀ t '' Ω)) := by
  obtain ⟨W₀, M, U, hW₀_cd, -, -, hM_pos, hM_bound, hlip, hU_open, hKU, -, hW₀_eq⟩ :=
    exists_compactSupport_lip_eqOn_nhds hΩ.isCompact_closure isOpen_univ (subset_univ _)
      hV₀.contDiffOn
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr hM_pos)) (inv_pos.mpr hM_pos)]
    with t ht_mem
  have ht : |t| * M < 1 := by
    simpa only [inv_mul_cancel₀ hM_pos.ne'] using
      mul_lt_mul_of_pos_right (abs_lt.mpr ht_mem) hM_pos
  let H := identityPerturbHomeomorph hM_pos.le hlip ht
  have heq_U : ∀ x ∈ U, identityPerturb V₀ t x = H x := fun x hx ↦ by
    rw [identityPerturbHomeomorph_apply, identityPerturb_def, identityPerturb_def, hW₀_eq hx]
  have himg_Ω : identityPerturb V₀ t '' Ω = H '' Ω :=
    image_congr fun x hx ↦ heq_U x (hKU (subset_closure hx))
  have himg_cl : identityPerturb V₀ t '' closure Ω = H '' closure Ω :=
    image_congr fun x hx ↦ heq_U x (hKU hx)
  have himg_fr : identityPerturb V₀ t '' frontier Ω = H '' frontier Ω :=
    image_congr fun x hx ↦ heq_U x (hKU (frontier_subset_closure hx))
  refine ⟨fun x hx y hy hxy ↦ H.injective (by rwa [← heq_U x (hKU hx), ← heq_U y (hKU hy)]),
    fun x hx ↦ ?_, by rw [himg_Ω, himg_fr, H.image_frontier Ω],
    by rw [himg_Ω, himg_cl, H.image_closure Ω], fun hΩ_open ↦ himg_Ω ▸ H.isOpenMap Ω hΩ_open⟩
  have hev : identityPerturb V₀ t =ᶠ[𝓝 x] identityPerturb W₀ t := by
    filter_upwards [hU_open.mem_nhds (hKU hx)] with z hz
    rw [identityPerturb_def, identityPerturb_def, hW₀_eq hz]
  rw [hev.fderiv_eq]
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr ht) d)
    (det_fderiv_identityPerturb_ge_pow (hW₀_cd.differentiable one_ne_zero x) (hM_bound x) ht)

/-- **Compact-interior containment and measurability preservation**: if $\Omega \subseteq
\mathbb{R}^d$ is bounded with $\overline{\Omega} \subseteq \mathrm{int}(D)$ and
$V_0 \in C^1(\mathbb{R}^d, \mathbb{R}^d)$, then for all $t$ near $0$, $(I + t V_0)(\Omega)
\subseteq D$ and measurability of $\Omega$ is preserved. -/
theorem eventually_identityPerturb_subset_of_closure_subset_interior
    {Ω D : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBounded Ω) (hsub : closure Ω ⊆ interior D)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    ∀ᶠ t in 𝓝 (0 : ℝ), identityPerturb V₀ t '' Ω ⊆ D ∧
      (MeasurableSet Ω → MeasurableSet (identityPerturb V₀ t '' Ω)) := by
  obtain ⟨W₀, M, U, -, -, hW₀_ts, hM_pos, -, hlip, -, hKU, hUW, hW₀_eq⟩ :=
    exists_compactSupport_lip_eqOn_nhds hΩ.isCompact_closure isOpen_interior hsub hV₀.contDiffOn
  have hcompl : ∀ x ∈ (interior D)ᶜ, W₀ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hW₀_ts hm)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr hM_pos)) (inv_pos.mpr hM_pos)]
    with t ht_mem
  have ht : |t| * M < 1 := by
    simpa only [inv_mul_cancel₀ hM_pos.ne'] using
      mul_lt_mul_of_pos_right (abs_lt.mpr ht_mem) hM_pos
  let H := identityPerturbHomeomorph hM_pos.le hlip ht
  have himg_Ω : identityPerturb V₀ t '' Ω = H '' Ω := image_congr fun x hx ↦ by
    rw [identityPerturbHomeomorph_apply, identityPerturb_def, identityPerturb_def,
      hW₀_eq (hKU (subset_closure hx))]
  refine ⟨?_, fun hΩ_meas ↦ himg_Ω ▸ H.measurableEmbedding.measurableSet_image.mpr hΩ_meas⟩
  have hpres := identityPerturb_image_eq_of_eqOn_compl hM_pos.le hlip ht hcompl
  rintro y ⟨x, hx, rfl⟩
  have hmem : identityPerturb W₀ t x ∈ interior D :=
    hpres ▸ mem_image_of_mem (identityPerturb W₀ t) (hUW (hKU (subset_closure hx)))
  rw [identityPerturb_def, ← hW₀_eq (hKU (subset_closure hx)), ← identityPerturb_def]
  exact interior_subset hmem

/-- Product rule for `MeasureTheory.fderivDivergence` of a scalar-multiplied vector field. -/
theorem fderivDivergence_smul_eq_inner_gradient_add
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hY : DifferentiableAt ℝ Y x) (hV₀ : DifferentiableAt ℝ V₀ x) :
    MeasureTheory.fderivDivergence (fun z ↦ Y z • V₀ z) x =
      ⟪∇ Y x, V₀ x⟫_ℝ + Y x * MeasureTheory.fderivDivergence V₀ x := by
  have hcoord : ∀ j : Fin d, fderiv ℝ (fun z ↦ (Y z • V₀ z) j) x (EuclideanSpace.single j 1) =
      fderiv ℝ Y x (EuclideanSpace.single j 1) * V₀ x j +
        Y x * fderiv ℝ (fun z ↦ V₀ z j) x (EuclideanSpace.single j 1) := fun j ↦ by
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hmul := hY.hasFDerivAt.fun_mul (pj.differentiableAt.comp x hV₀).hasFDerivAt
    have heq : (fun z ↦ (Y z • V₀ z) j) = fun z ↦ Y z * (pj ∘ V₀) z := by ext z; simp [pj]
    have hveq : (fun z ↦ V₀ z j) = pj ∘ V₀ := rfl
    rw [heq, hveq, hmul.fderiv]; simp [pj]; ring
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [inner_gradient_left]
  conv_rhs => rw [show V₀ x = ∑ j : Fin d, V₀ x j • EuclideanSpace.single j (1 : ℝ) by
    ext k; simp [Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- **Sokolowski--Zolésio Reynolds transport theorem** in $\mathbb{R}^d$. -/
theorem hasDerivAt_setIntegral_identityPerturb_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} (hY : ContDiff ℝ 1 Y)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasDerivAt (fun t : ℝ ↦ ∫ y in identityPerturb V₀ t '' Ω, Y y)
      (∫ x in Ω, MeasureTheory.fderivDivergence (fun z ↦ Y z • V₀ z) x) 0 := by
  have hV_diff : Differentiable ℝ V₀ := hV₀.differentiable one_ne_zero
  have hY_diff : Differentiable ℝ Y := hY.differentiable one_ne_zero
  let detFn : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) → ℝ :=
    ContinuousLinearMap.det
  have hdet_cd : ContDiff ℝ ∞ detFn :=
    ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (r := ∞)
  let L : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun t x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + t • fderiv ℝ V₀ x
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ detFn (L t x) * Y (identityPerturb V₀ t x)
  let Φ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    fderiv ℝ detFn (L t x) (fderiv ℝ V₀ x) * Y (identityPerturb V₀ t x) +
      detFn (L t x) * fderiv ℝ Y (identityPerturb V₀ t x) (V₀ x)
  have hL_cont : Continuous (Function.uncurry L) :=
    continuous_const.add (continuous_fst.smul
      ((hV₀.continuous_fderiv one_ne_zero).comp continuous_snd))
  have hpert_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      identityPerturb V₀ p.1 p.2) :=
    continuous_snd.add (continuous_fst.smul (hV₀.continuous.comp continuous_snd))
  have hΦ_cont : ∀ t : ℝ, Continuous (Φ t) := fun t ↦
    (hdet_cd.continuous.comp (hL_cont.comp (continuous_const.prodMk continuous_id))).mul
      (hY.continuous.comp (continuous_identityPerturb hV₀.continuous t))
  have hΦ'_cont : Continuous (Function.uncurry Φ') :=
    (((hdet_cd.continuous_fderiv (by simp)).comp hL_cont).clm_apply
        ((hV₀.continuous_fderiv one_ne_zero).comp continuous_snd) |>.mul
        (hY.continuous.comp hpert_cont)).add
      ((hdet_cd.continuous.comp hL_cont).mul
        (((hY.continuous_fderiv one_ne_zero).comp hpert_cont).clm_apply
          (hV₀.continuous.comp continuous_snd)))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hΩ_bdd.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ closure Ω) hΦ'_cont.continuousOn
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hΦ_deriv : ∀ x : EuclideanSpace ℝ (Fin d), ∀ t : ℝ,
      HasDerivAt (fun s ↦ Φ s x) (Φ' t x) t := fun x t ↦ by
    have hL_d : HasDerivAt (fun s : ℝ ↦ L s x) (fderiv ℝ V₀ x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (fderiv ℝ V₀ x)).const_add
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    have hp_d : HasDerivAt (fun s : ℝ ↦ identityPerturb V₀ s x) (V₀ x) t := by
      simp_rw [identityPerturb_def]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (V₀ x)).const_add x
    have hd1 : HasDerivAt (detFn ∘ fun s ↦ L s x)
        (fderiv ℝ detFn (L t x) (fderiv ℝ V₀ x)) t :=
      (hdet_cd.differentiable (by simp) (L t x)).hasFDerivAt.comp_hasDerivAt t hL_d
    have hd2 : HasDerivAt (Y ∘ fun s ↦ identityPerturb V₀ s x)
        (fderiv ℝ Y (identityPerturb V₀ t x) (V₀ x)) t :=
      (hY_diff (identityPerturb V₀ t x)).hasFDerivAt.comp_hasDerivAt t hp_d
    exact hd1.mul hd2
  have hΦ0_int : Integrable (Φ 0) ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
    obtain ⟨CY, hCY⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
      hY.continuous.continuousOn
    refine Integrable.mono' (integrable_const (max CY 0)) (hΦ_cont 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    have hΦ0x : Φ 0 x = Y x := by simp [Φ, L, detFn, ContinuousLinearMap.det]
    exact hΦ0x ▸ (hCY x (subset_closure hx)).trans (le_max_left CY 0)
  obtain ⟨-, hdom_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
    (F := Φ) (F' := Φ') (bound := fun _ ↦ B)
    (s := Icc (-1 : ℝ) 1) (x₀ := 0) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t ↦ (hΦ_cont t).aestronglyMeasurable) hΦ0_int
    (hΦ'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hΩ_meas] with x hx t ht
      exact hB (t, x) ⟨ht, subset_closure hx⟩)
    (integrable_const B) (Eventually.of_forall fun x t _ ↦ hΦ_deriv x t)
  have hΦ'0_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      Φ' 0 x = MeasureTheory.fderivDivergence (fun z ↦ Y z • V₀ z) x := fun x ↦ by
    have hdet0 : HasDerivAt (detFn ∘ fun s ↦ L s x)
        (MeasureTheory.fderivDivergence V₀ x) 0 :=
      (hasDerivAt_det_fderiv_identityPerturb_zero (hV_diff x)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (congrArg detFn (fderiv_identityPerturb (hV_diff x) s)).symm)
    have hL_d0 : HasDerivAt (fun s : ℝ ↦ L s x) (fderiv ℝ V₀ x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (fderiv ℝ V₀ x)).const_add
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    have hdet0' : HasDerivAt (detFn ∘ fun s ↦ L s x)
        (fderiv ℝ detFn (L 0 x) (fderiv ℝ V₀ x)) 0 :=
      (hdet_cd.differentiable (by simp) (L 0 x)).hasFDerivAt.comp_hasDerivAt 0 hL_d0
    have htr_eq : fderiv ℝ detFn (L 0 x) (fderiv ℝ V₀ x) = MeasureTheory.fderivDivergence V₀ x :=
      hdet0'.unique hdet0
    have hdet_one : detFn (L 0 x) = 1 := by simp [L, detFn, ContinuousLinearMap.det]
    dsimp only [Φ']
    rw [htr_eq, identityPerturb_zero, hdet_one, one_mul, ← inner_gradient_left,
      fderivDivergence_smul_eq_inner_gradient_add (hY_diff x) (hV_diff x)]; ring
  simp_rw [hΦ'0_eq] at hdom_deriv
  refine hdom_deriv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_identityPerturb_bounded_set hΩ_bdd hV₀] with t ht
  obtain ⟨hinj, hdet_pos, -, -, -⟩ := ht
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hΩ_meas
    (fun x _ ↦ (hasFDerivAt_identityPerturb (hV_diff x).hasFDerivAt t).congr_fderiv
      (fderiv_identityPerturb (hV_diff x) t).symm |>.hasFDerivWithinAt)
    (hinj.mono subset_closure) Y]
  refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
  dsimp only [Φ, L, detFn]
  rw [abs_of_pos (hdet_pos x (subset_closure hx)), smul_eq_mul,
    fderiv_identityPerturb (hV_diff x) t]

/-- Operator trace of `fderiv ℝ F x` on `EuclideanSpace ℝ (Fin d)` equals
`MeasureTheory.fderivDivergence F x`. -/
theorem trace_fderiv_eq_fderivDivergence
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      MeasureTheory.fderivDivergence F x := by
  let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ F x)
  have hFA : fderiv ℝ F x = Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _).symm
  rw [hFA, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  exact trace_toEuclideanCLM_symm_fderiv_eq_fderivDivergence hF

end EuclideanReynolds

section BoundaryShapeDerivatives

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {B : GaussGreenBundle d}
  {Y : EuclideanSpace ℝ (Fin d) → ℝ} {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma setIntegral_fderivDivergence_eq_reducedBoundary
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    (hper : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    ∫ x in Ω, MeasureTheory.fderivDivergence F x =
      ∫ y in TauCeti.reducedBoundary volume ⊤ Ω,
        ⟪F y, TauCeti.outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] := by
  obtain ⟨φ, hφ_cd, hφ_cs, -, V, hV_open, hKV, -, hφ_eq⟩ :=
    PaperLib.MeasureTheory.exists_contDiff_eqOn_nhds_of_isCompact (k := 1) hΩ_bdd.isCompact_closure
      isOpen_univ (subset_univ _) hF.contDiffOn
  have hdg := hper.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_cd hφ_cs (subset_univ _)
  rw [finrank_euclideanSpace_fin] at hdg
  have hlhs : (∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      ∫ x in Ω, MeasureTheory.fderivDivergence F x :=
    setIntegral_congr_fun hΩ_meas fun x hx ↦ by
      have hev : φ =ᶠ[𝓝 x] F :=
        eventually_of_mem (hV_open.mem_nhds (hKV (subset_closure hx))) hφ_eq
      simp only [hev.fderiv_eq, trace_fderiv_eq_fderivDivergence (hF.differentiable one_ne_zero x)]
  have hrhs : (∫ y in TauCeti.reducedBoundary volume ⊤ Ω,
        ⟪φ y, TauCeti.outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1]) =
      ∫ y in TauCeti.reducedBoundary volume ⊤ Ω,
        ⟪F y, TauCeti.outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] :=
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      simp only [hφ_eq (hKV (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy)))]
  exact hlhs.symm.trans (hdg.trans hrhs)

/-- **De Giorgi finite-perimeter Hadamard formula for domain integrals**. -/
theorem hasEulerianShapeDeriv_domainIntegral_of_finitePerimeter
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    (hper : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hY : ContDiff ℝ 1 Y) (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv (fun S ↦ ∫ x in S, Y x) Ω (identityPerturb V₀)
      (∫ x in TauCeti.reducedBoundary volume ⊤ Ω,
        Y x * ⟪V₀ x, TauCeti.outerNormal volume ⊤ Ω x⟫_ℝ ∂μHE[d - 1]) := by
  have hd := hasDerivAt_setIntegral_identityPerturb_zero hΩ_meas hΩ_bdd hY hV₀
  rw [setIntegral_fderivDivergence_eq_reducedBoundary hΩ_meas hΩ_bdd hper (hY.fun_smul hV₀),
    setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability
      (fun x _ ↦ real_inner_smul_left _ _ _)] at hd
  exact HasEulerianShapeDeriv.of_hasDerivAt (deformedDomain_identityPerturb_zero V₀ Ω) hd

/-- **De Giorgi finite-perimeter Hadamard formula for Lebesgue volume**. -/
theorem hasEulerianShapeDeriv_volume_of_finitePerimeter
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    (hper : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv (fun S ↦ volume.real S) Ω (identityPerturb V₀)
      (∫ x in TauCeti.reducedBoundary volume ⊤ Ω,
        ⟪V₀ x, TauCeti.outerNormal volume ⊤ Ω x⟫_ℝ ∂μHE[d - 1]) := by
  have h1 := hasEulerianShapeDeriv_domainIntegral_of_finitePerimeter hΩ_meas hΩ_bdd hper
    (contDiff_const (c := (1 : ℝ))) hV₀
  simp only [one_mul] at h1
  have hvol : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (∫ _x in S, (1 : ℝ)) = volume.real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  exact h1.congr_of_eventuallyEq (hvol Ω) (Eventually.of_forall fun t ↦ hvol _)

/-- **De Giorgi finite-perimeter `HasShapeGradient` for domain integrals**. -/
theorem hasShapeGradient_domainIntegral_of_finitePerimeter
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    (hper : HasLocallyFinitePerimeterOn volume ⊤ Ω) (hY : ContDiff ℝ 1 Y) :
    HasShapeGradient (fun S ↦ ∫ x in S, Y x) Ω
      (TauCeti.reducedBoundary volume ⊤ Ω) μHE[d - 1]
      (TauCeti.outerNormal volume ⊤ Ω) Y := by
  let R := TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
  have hR_sub : R ⊆ closure Ω :=
    TauCeti.reducedBoundary_subset_frontier.trans frontier_subset_closure
  have hR_fin : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) R < ⊤ := by
    have hlt := TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := ⊤) Ω
      hΩ_bdd.isCompact_closure (subset_univ _)
    rwa [finrank_euclideanSpace_fin, inter_eq_left.mpr hR_sub] at hlt
  have : IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict R) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hR_fin⟩
  obtain ⟨CY, hCY⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    hY.continuous.continuousOn
  refine ⟨Integrable.mono' (integrable_const (max CY 0)) hY.continuous.aestronglyMeasurable ?_,
    fun V₀ hV₀ ↦
      hasEulerianShapeDeriv_domainIntegral_of_finitePerimeter hΩ_meas hΩ_bdd hper hY hV₀⟩
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with x hx
  exact (hCY x (hR_sub hx)).trans (le_max_left CY 0)

/-- **De Giorgi finite-perimeter `HasShapeGradient` for Lebesgue volume**. -/
theorem hasShapeGradient_volume_of_finitePerimeter
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω)
    (hper : HasLocallyFinitePerimeterOn volume ⊤ Ω) :
    HasShapeGradient (fun S ↦ volume.real S) Ω (TauCeti.reducedBoundary volume ⊤ Ω) μHE[d - 1]
      (TauCeti.outerNormal volume ⊤ Ω) (fun _ ↦ 1) := by
  obtain ⟨hint, _⟩ := hasShapeGradient_domainIntegral_of_finitePerimeter hΩ_meas hΩ_bdd hper
    (contDiff_const (c := (1 : ℝ)))
  exact ⟨hint, fun V₀ hV₀ ↦ by
    simpa only [one_mul] using
      hasEulerianShapeDeriv_volume_of_finitePerimeter hΩ_meas hΩ_bdd hper hV₀⟩

/-- **Gauss--Green domain Hadamard formula for domain integrals**. -/
theorem hasEulerianShapeDeriv_domainIntegral_of_gaussGreen
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω) (hB : IsGaussGreenBoundaryDomain Ω B)
    (hY : ContDiff ℝ 1 Y) (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv (fun S ↦ ∫ x in S, Y x) Ω (identityPerturb V₀)
      (∫ x in frontier Ω, Y x * ⟪V₀ x, B.outwardNormal x⟫_ℝ ∂B.boundaryMeasure) := by
  have hd := hasDerivAt_setIntegral_identityPerturb_zero hΩ_meas hΩ_bdd hY hV₀
  rw [((isGaussGreenBoundaryDomain_iff.mp hB).2.2.2.2.2.2.2
      (fun z ↦ Y z • V₀ z) (hY.fun_smul hV₀)).2.2,
    setIntegral_congr_fun isClosed_frontier.measurableSet
      (fun x _ ↦ real_inner_smul_left _ _ _)] at hd
  exact HasEulerianShapeDeriv.of_hasDerivAt (deformedDomain_identityPerturb_zero V₀ Ω) hd

/-- **Gauss--Green domain Hadamard formula for Lebesgue volume**. -/
theorem hasEulerianShapeDeriv_volume_of_gaussGreen
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω) (hB : IsGaussGreenBoundaryDomain Ω B)
    (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv (fun S ↦ volume.real S) Ω (identityPerturb V₀)
      (∫ x in frontier Ω, ⟪V₀ x, B.outwardNormal x⟫_ℝ ∂B.boundaryMeasure) := by
  have h1 := hasEulerianShapeDeriv_domainIntegral_of_gaussGreen hΩ_meas hΩ_bdd hB
    (contDiff_const (c := (1 : ℝ))) hV₀
  simp only [one_mul] at h1
  have hvol : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (∫ _x in S, (1 : ℝ)) = volume.real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  exact h1.congr_of_eventuallyEq (hvol Ω) (Eventually.of_forall fun t ↦ hvol _)

/-- **Gauss--Green domain `HasShapeGradient` for domain integrals**. -/
theorem hasShapeGradient_domainIntegral_of_gaussGreen
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω) (hB : IsGaussGreenBoundaryDomain Ω B)
    (hY : ContDiff ℝ 1 Y) :
    HasShapeGradient (fun S ↦ ∫ x in S, Y x) Ω (frontier Ω)
      B.boundaryMeasure B.outwardNormal Y := by
  have : IsFiniteMeasure B.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hB).2.2.2.1
  obtain ⟨CY, hCY⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    hY.continuous.continuousOn
  refine ⟨Integrable.mono' (integrable_const (max CY 0)) hY.continuous.aestronglyMeasurable ?_,
    fun V₀ hV₀ ↦ hasEulerianShapeDeriv_domainIntegral_of_gaussGreen hΩ_meas hΩ_bdd hB hY hV₀⟩
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact (hCY x (frontier_subset_closure hx)).trans (le_max_left CY 0)

/-- **Gauss--Green domain `HasShapeGradient` for Lebesgue volume**. -/
theorem hasShapeGradient_volume_of_gaussGreen
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : IsBounded Ω) (hB : IsGaussGreenBoundaryDomain Ω B) :
    HasShapeGradient (fun S ↦ volume.real S) Ω (frontier Ω) B.boundaryMeasure
      B.outwardNormal (fun _ ↦ 1) := by
  obtain ⟨hint, _⟩ := hasShapeGradient_domainIntegral_of_gaussGreen hΩ_meas hΩ_bdd hB
    (contDiff_const (c := (1 : ℝ)))
  exact ⟨hint, fun V₀ hV₀ ↦ by
    simpa only [one_mul] using hasEulerianShapeDeriv_volume_of_gaussGreen hΩ_meas hΩ_bdd hB hV₀⟩

end BoundaryShapeDerivatives

/-! ### Section 5: Euclidean ball specializations and non-vacuity benchmarks -/

section BallBenchmarks

variable {d : ℕ}

/-- Explicit Hadamard boundary-integral shape derivative on $B(x_0, R) \subset \mathbb{R}^d$
($d \ge 1$, $R > 0$). -/
theorem hasEulerianShapeDeriv_domainIntegral_ball
    (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} (hY : ContDiff ℝ 1 Y)
    {V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV₀ : ContDiff ℝ 1 V₀) :
    HasEulerianShapeDeriv (fun S ↦ ∫ x in S, Y x) (ball x₀ R) (identityPerturb V₀)
      (∫ x in sphere x₀ R, Y x * ⟪V₀ x, ‖x - x₀‖⁻¹ • (x - x₀)⟫_ℝ ∂μHE[d - 1]) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hgg := hasEulerianShapeDeriv_domainIntegral_of_gaussGreen
    measurableSet_ball isBounded_ball
    (PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball hd x₀ hR) hY hV₀
  rwa [PaperLib.MeasureTheory.ballGaussGreenBundle_boundaryMeasure,
    Measure.restrict_restrict_of_subset subset_rfl, frontier_ball x₀ hR.ne',
    PaperLib.MeasureTheory.ballGaussGreenBundle_outwardNormal] at hgg

/-- **Radial dilation benchmark on $B(x_0, R) \subset \mathbb{R}^d$** ($d \ge 1$, $R > 0$). -/
theorem hasEulerianShapeDeriv_volume_ball_radial
    (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasEulerianShapeDeriv (fun S ↦ volume.real S) (ball x₀ R) (identityPerturb (fun x ↦ x - x₀))
      ((d : ℝ) * volume.real (ball x₀ R)) ∧ 0 < (d : ℝ) * volume.real (ball x₀ R) := by
  let V₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x - x₀
  have hV₀ : ContDiff ℝ 1 V₀ := contDiff_id.sub contDiff_const
  have hrey := hasDerivAt_setIntegral_identityPerturb_zero (Ω := ball x₀ R) measurableSet_ball
    isBounded_ball (contDiff_const (c := (1 : ℝ))) hV₀
  have hdiv : ∀ x, MeasureTheory.fderivDivergence (fun z ↦ (1 : ℝ) • V₀ z) x = (d : ℝ) :=
    fun x ↦ by
      simp only [one_smul, V₀]
      rw [← trace_fderiv_eq_fderivDivergence (differentiableAt_fun_id.sub_const x₀),
        fderiv_sub_const, fderiv_fun_id]; simp
  have hrhs : (∫ x in ball x₀ R, MeasureTheory.fderivDivergence (fun z ↦ (1 : ℝ) • V₀ z) x) =
      (d : ℝ) * volume.real (ball x₀ R) := by
    simp_rw [hdiv]; rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hrhs] at hrey
  have heul := HasEulerianShapeDeriv.of_hasDerivAt
    (J := fun S ↦ ∫ _x in S, (1 : ℝ)) (deformedDomain_identityPerturb_zero V₀ _) hrey
  have hvol_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (∫ _x in S, (1 : ℝ)) = volume.real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  refine ⟨heul.congr_of_eventuallyEq (hvol_eq _)
      (Eventually.of_forall fun t ↦ hvol_eq (identityPerturb V₀ t '' ball x₀ R)),
    mul_pos (by exact_mod_cast hd)
      (ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne)⟩

/-- **Joint intended-domain non-vacuity and benchmark witness on $B(x_0, R) \subset
\mathbb{R}^d$** ($d \ge 1$, $R > 0$). -/
theorem exists_ball_shapeDeriv_benchmarks
    (hd : 1 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasLocallyFinitePerimeterOn volume ⊤ (ball x₀ R) ∧
    IsGaussGreenBoundaryDomain (ball x₀ R) (PaperLib.MeasureTheory.ballGaussGreenBundle d x₀ R) ∧
    (∃ V_rad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 V_rad ∧
      0 < eulerianShapeDeriv (fun S ↦ volume.real S) (ball x₀ R) (identityPerturb V_rad)) ∧
    (∃ (V_trans : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
       (Y_mom : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ 1 V_trans ∧ ContDiff ℝ 1 Y_mom ∧
      HasEulerianShapeDeriv (fun S ↦ volume.real S) (ball x₀ R) (identityPerturb V_trans) 0 ∧
      0 < eulerianShapeDeriv (fun S ↦ ∫ x in S, Y_mom x) (ball x₀ R)
        (identityPerturb V_trans)) := by
  have hper : HasLocallyFinitePerimeterOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (ball x₀ R) :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <|
      by rw [TauCeti.perimeter_ball hR]; exact ENNReal.mul_ne_top
          (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
  obtain ⟨hrad, hrad_pos⟩ := hasEulerianShapeDeriv_volume_ball_radial hd x₀ hR
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let V_trans : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ e₀
  let Y_mom : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ e₀
  have hVt_cd : ContDiff ℝ 1 V_trans := contDiff_const
  have hYm_cd : ContDiff ℝ 1 (Y_mom : EuclideanSpace ℝ (Fin d) → ℝ) := Y_mom.contDiff
  have hdiv_zero : ∀ x, MeasureTheory.fderivDivergence V_trans x = 0 := fun x ↦ by
    rw [MeasureTheory.fderivDivergence_apply]; simp [V_trans]
  have hvol_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (∫ _x in S, (1 : ℝ)) = volume.real S :=
    fun S ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hvol_trans : HasEulerianShapeDeriv (fun S ↦ volume.real S)
      (ball x₀ R) (identityPerturb V_trans) 0 := by
    have h1 := hasDerivAt_setIntegral_identityPerturb_zero (Ω := ball x₀ R)
      measurableSet_ball isBounded_ball (contDiff_const (c := (1 : ℝ))) hVt_cd
    simp only [one_smul, hdiv_zero, integral_zero] at h1
    exact (HasEulerianShapeDeriv.of_hasDerivAt (J := fun S ↦ ∫ _x in S, (1 : ℝ))
      (deformedDomain_identityPerturb_zero V_trans _) h1).congr_of_eventuallyEq
      (hvol_eq _) (Eventually.of_forall fun t ↦ hvol_eq (identityPerturb V_trans t '' ball x₀ R))
  have hmom_deriv : HasEulerianShapeDeriv (fun S ↦ ∫ x in S, Y_mom x)
      (ball x₀ R) (identityPerturb V_trans) (volume.real (ball x₀ R)) := by
    have h1 := hasDerivAt_setIntegral_identityPerturb_zero (Ω := ball x₀ R)
      measurableSet_ball isBounded_ball hYm_cd hVt_cd
    have hdiv_mom : ∀ x, MeasureTheory.fderivDivergence (fun z ↦ Y_mom z • V_trans z) x = 1 :=
      fun x ↦ by
        rw [fderivDivergence_smul_eq_inner_gradient_add Y_mom.differentiableAt
          (hVt_cd.differentiable one_ne_zero x),
          hdiv_zero x, mul_zero, add_zero, inner_gradient_left, Y_mom.fderiv,
          innerSL_apply_apply, real_inner_self_eq_norm_sq, PiLp.norm_single]; norm_num
    simp_rw [hdiv_mom, setIntegral_const, smul_eq_mul, mul_one] at h1
    exact HasEulerianShapeDeriv.of_hasDerivAt (deformedDomain_identityPerturb_zero V_trans _) h1
  exact ⟨hper, PaperLib.MeasureTheory.isGaussGreenBoundaryDomain_ball hd x₀ hR,
    ⟨fun x ↦ x - x₀, contDiff_id.sub contDiff_const, hrad.eulerianShapeDeriv_eq ▸ hrad_pos⟩,
    ⟨V_trans, Y_mom, hVt_cd, hYm_cd, hvol_trans, hmom_deriv.eulerianShapeDeriv_eq ▸
      ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne⟩⟩

end BallBenchmarks

end PaperLib.Calculus

end
