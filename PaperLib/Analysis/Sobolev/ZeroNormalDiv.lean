module

public import PaperLib.Analysis.Sobolev.PeriodicHDiv
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# The Hilbert Space $H_0(\mathrm{div}; \Omega)$ of Vector Fields with Vanishing Normal Trace

This module constructs the closed Hilbert graph space $H_0(\mathrm{div}; \Omega)$ on an arbitrary
open subset $\Omega$ of a finite-dimensional real inner product space $E$ equipped with an
additive Haar measure $\mu$, under standard Lean axioms. Following Girault and Raviart (1986,
Chapter I, §2) and Monk (2003, §3.5.2), $H_0(\mathrm{div}; \Omega)$ is realized without boundary
regularity hypotheses as the intersection of the kernels of the weak Green functionals tested
against all $W^{1,2}(\Omega)$ scalar functions: a pair $(v, g) \in L^2(\Omega; E) \times
L^2(\Omega; \mathbb{R})$ belongs to $H_0(\mathrm{div}; \Omega)$ if and only if
$$\langle v, \nabla \varphi \rangle_{L^2(\Omega)} + \langle g, \varphi \rangle_{L^2(\Omega)} = 0
\qquad \text{for all } \varphi \in W^{1,2}(\Omega).$$
Testing against $\varphi \in W^{1,2}_0(\Omega)$ identifies $g$ uniquely as the distributional
divergence $\mathrm{div}\,v$, while testing against arbitrary $\varphi \in W^{1,2}(\Omega)$
enforces the homogeneous normal boundary condition $v \cdot n = 0$ on $\partial\Omega$ in the
weak Green sense.

## Main declarations

* `SobolevH0Div.JetLp`: ambient `L²` value-divergence Hilbert jet space on `Ω`.
* `SobolevH0Div.w1pGreenFunctional` (compat alias `SobolevH0Div.greenFunctional`): continuous linear
  Green pairing against `φ : TauCeti.W1p μ Ω 2`.
* `SobolevH0Div.closedSubmodule`, `SobolevH0Div.Space`: the closed Hilbert subspace
  $H_0(\mathrm{div}; \Omega)$ and its complete inner-product space structure.
* `SobolevH0Div.valueL`, `SobolevH0Div.value`, `SobolevH0Div.divL`, `SobolevH0Div.div`,
  `SobolevH0Div.mk`: continuous linear projections to the vector field and weak divergence, and
  canonical constructor from the Green identity.
* `SobolevH0Div.inner_value_gradient_add_inner_div_value`,
  `SobolevH0Div.setIntegral_inner_gradient_add_div_mul_value_eq_zero`: `L²` inner-product and
  integral Green identities against all `W^{1,2}(Ω)` test functions.
* `SobolevH0Div.div_eq_zero_of_value_eq_zero`, `SobolevH0Div.div_eq_of_value_eq`,
  `SobolevH0Div.ext_value`, `SobolevH0Div.value_injective`: uniqueness of the weak divergence and
  extensionality by the vector-field value component.
* `SobolevH0Div.inner_eq`, `SobolevH0Div.inner_eq_setIntegral`, `SobolevH0Div.norm_sq_eq`,
  `SobolevH0Div.norm_sq_eq_setIntegral`, `SobolevH0Div.norm_value_le`,
  `SobolevH0Div.norm_div_le`: Hilbert inner-product and graph-norm identities and bounds.
* `SobolevH0Div.ofTestFunction`, `SobolevH0Div.ofTestFunctionₗ`,
  `SobolevH0Div.ofTestFunction_injective`: linear embedding of compactly supported smooth vector
  fields `𝓓(Ω, E)` into `H₀(div; Ω)`.
* `SobolevH0Div.exists_ne_zero_and_div_ne_zero`, `SobolevH0Div.nontrivial_of_nonempty`:
  non-vacuity and existence of elements with nonvanishing weak divergence on any nonempty open
  domain in a nontrivial space.
* `SobolevH0Div.pullbackPeriodicTest`, `SobolevH0Div.w1pGreenFunctional_pullbackPeriodicTest`:
  pullback of smooth periodic scalar test functions from `PeriodicHDiv.RectTorus d L` to
  `TauCeti.W1p μ Ω 2` on bounded open Euclidean domains and compatibility with
  `PeriodicHDiv.periodicGrad`.

## References

* Linwan Feng, David Shirokoff, Wooyoung Choi, *Preconditioning and Linearly Implicit Time
  Integration for the Serre-Green-Naghdi Equations*, arXiv:2506.16045 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SobolevH0Div

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Ambient `L²` value-divergence jet space and Green functional -/

section JetAndSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The ambient Hilbert `L²` jet space of vector-field values in `L²(Ω; E)` and candidate scalar
divergences in `L²(Ω; ℝ)`, equipped with the Euclidean product norm. -/
abbrev JetLp (μ : Measure E) (Ω : Opens E) :=
  WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω))

/-- The continuous linear Green functional on `JetLp μ Ω` associated with a scalar Sobolev test
function `φ : TauCeti.W1p μ Ω 2`, mapping a pair `(v, g)` to `⟪v, ∇φ⟫_ℝ + ⟪g, φ⟫_ℝ`
(distinct from `PeriodicHDiv.greenFunctional` on the torus `PeriodicHDiv.RectTorus d L`). -/
def w1pGreenFunctional (φ : TauCeti.W1p μ Ω 2) : JetLp μ Ω →L[ℝ] ℝ :=
  ((innerSL ℝ (TauCeti.W1p.gradient φ)).comp
      (WithLp.fstL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω)))) +
    ((innerSL ℝ (TauCeti.W1p.value φ)).comp
      (WithLp.sndL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))))

/-- Unapplied function-level formula for `SobolevH0Div.w1pGreenFunctional`. -/
theorem w1pGreenFunctional_def (φ : TauCeti.W1p μ Ω 2) :
    (w1pGreenFunctional φ : JetLp μ Ω → ℝ) = fun J ↦
      ⟪WithLp.fst J, TauCeti.W1p.gradient φ⟫_ℝ + ⟪WithLp.snd J, TauCeti.W1p.value φ⟫_ℝ := by
  ext J
  change ⟪TauCeti.W1p.gradient φ, WithLp.fst J⟫_ℝ + ⟪TauCeti.W1p.value φ, WithLp.snd J⟫_ℝ = _
  rw [real_inner_comm (TauCeti.W1p.gradient φ), real_inner_comm (TauCeti.W1p.value φ)]

/-- Evaluation of `SobolevH0Div.w1pGreenFunctional` on an ambient `L²` value-divergence jet. -/
@[simp]
theorem w1pGreenFunctional_apply (φ : TauCeti.W1p μ Ω 2) (J : JetLp μ Ω) :
    w1pGreenFunctional φ J =
      ⟪WithLp.fst J, TauCeti.W1p.gradient φ⟫_ℝ + ⟪WithLp.snd J, TauCeti.W1p.value φ⟫_ℝ := by
  rw [w1pGreenFunctional_def]

/-- Integral representation of `SobolevH0Div.w1pGreenFunctional` over the open set `Ω`. -/
theorem w1pGreenFunctional_apply_eq_setIntegral (φ : TauCeti.W1p μ Ω 2) (J : JetLp μ Ω) :
    w1pGreenFunctional φ J =
      ∫ x in Ω, (⟪(WithLp.fst J : Lp E 2 (μ.restrict Ω)) x, TauCeti.W1p.gradient φ x⟫_ℝ +
        (WithLp.snd J : Lp ℝ 2 (μ.restrict Ω)) x * TauCeti.W1p.value φ x) ∂μ := by
  rw [w1pGreenFunctional_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (WithLp.fst J) (TauCeti.W1p.gradient φ))
      (L2.integrable_inner (WithLp.snd J) (TauCeti.W1p.value φ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SobolevH0Div.w1pGreenFunctional`. -/
abbrev greenFunctional (φ : TauCeti.W1p μ Ω 2) : JetLp μ Ω →L[ℝ] ℝ :=
  w1pGreenFunctional φ

/-- Compatibility alias for `SobolevH0Div.w1pGreenFunctional_def`. -/
theorem greenFunctional_def (φ : TauCeti.W1p μ Ω 2) :
    (greenFunctional φ : JetLp μ Ω → ℝ) = fun J ↦
      ⟪WithLp.fst J, TauCeti.W1p.gradient φ⟫_ℝ + ⟪WithLp.snd J, TauCeti.W1p.value φ⟫_ℝ :=
  w1pGreenFunctional_def φ

/-- Compatibility alias for `SobolevH0Div.w1pGreenFunctional_apply`. -/
theorem greenFunctional_apply (φ : TauCeti.W1p μ Ω 2) (J : JetLp μ Ω) :
    greenFunctional φ J =
      ⟪WithLp.fst J, TauCeti.W1p.gradient φ⟫_ℝ + ⟪WithLp.snd J, TauCeti.W1p.value φ⟫_ℝ :=
  w1pGreenFunctional_apply φ J

/-- Compatibility alias for `SobolevH0Div.w1pGreenFunctional_apply_eq_setIntegral`. -/
theorem greenFunctional_apply_eq_setIntegral (φ : TauCeti.W1p μ Ω 2) (J : JetLp μ Ω) :
    greenFunctional φ J =
      ∫ x in Ω, (⟪(WithLp.fst J : Lp E 2 (μ.restrict Ω)) x, TauCeti.W1p.gradient φ x⟫_ℝ +
        (WithLp.snd J : Lp ℝ 2 (μ.restrict Ω)) x * TauCeti.W1p.value φ x) ∂μ :=
  w1pGreenFunctional_apply_eq_setIntegral φ J

/-! ### Closed Hilbert subspace $H_0(\mathrm{div}; \Omega)$ -/

/-- The closed submodule of `JetLp μ Ω` cut out as the intersection of the kernels of
`w1pGreenFunctional φ` over all `φ : TauCeti.W1p μ Ω 2`. -/
def closedSubmodule (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    ClosedSubmodule ℝ (JetLp μ Ω) where
  toSubmodule := ⨅ φ : TauCeti.W1p μ Ω 2, LinearMap.ker (w1pGreenFunctional φ).toLinearMap
  isClosed' := by
    change IsClosed
      ((⨅ φ : TauCeti.W1p μ Ω 2, LinearMap.ker (w1pGreenFunctional φ).toLinearMap :
        Submodule ℝ (JetLp μ Ω)) : Set (JetLp μ Ω))
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun φ ↦ (w1pGreenFunctional φ).isClosed_ker

/-- The underlying submodule of `SobolevH0Div.closedSubmodule` is the infimum of the kernels of
all `W^{1,2}(Ω)` Green functionals. -/
theorem closedSubmodule_toSubmodule :
    (closedSubmodule μ Ω).toSubmodule =
      ⨅ φ : TauCeti.W1p μ Ω 2, LinearMap.ker (w1pGreenFunctional φ).toLinearMap := by
  rfl

/-- An ambient jet belongs to `SobolevH0Div.closedSubmodule` if and only if it annihilates
`w1pGreenFunctional φ` for every `φ : TauCeti.W1p μ Ω 2`. -/
@[simp]
theorem mem_closedSubmodule_iff (J : JetLp μ Ω) :
    J ∈ closedSubmodule μ Ω ↔ ∀ φ : TauCeti.W1p μ Ω 2, w1pGreenFunctional φ J = 0 := by
  change J ∈ (closedSubmodule μ Ω).toSubmodule ↔ _
  simp [closedSubmodule_toSubmodule]

/-- The Hilbert space $H_0(\mathrm{div}; \Omega)$ of `L²` vector fields on `Ω` with `L²` weak
divergence and vanishing weak normal trace against all `W^{1,2}(Ω)` functions. -/
abbrev Space (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :=
  (closedSubmodule μ Ω).toSubmodule

/-- `SobolevH0Div.Space μ Ω` is a complete Hilbert space whenever `E` is complete (in particular
for every finite-dimensional real inner product space `E`). -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (Space μ Ω) :=
  (closedSubmodule μ Ω).isClosed.completeSpace_coe

/-! ### Projections, constructor, and Green identities -/

/-- Continuous linear projection from `SobolevH0Div.Space μ Ω` to the `L²(Ω; E)` vector-field
value component. -/
def valueL : Space μ Ω →L[ℝ] Lp E 2 (μ.restrict Ω) :=
  (WithLp.fstL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
    (closedSubmodule μ Ω).toSubmodule.subtypeL

/-- Definitional formula for `SobolevH0Div.valueL` as restriction of the first jet coordinate. -/
theorem valueL_def :
    valueL (μ := μ) (Ω := Ω) =
      (WithLp.fstL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
        (closedSubmodule μ Ω).toSubmodule.subtypeL := by
  rfl

/-- The `L²(Ω; E)` vector-field component of an element of $H_0(\mathrm{div}; \Omega)$. -/
def value (u : Space μ Ω) : Lp E 2 (μ.restrict Ω) :=
  valueL u

/-- Unapplied function-level formula for `SobolevH0Div.value`. -/
theorem value_def : (value : Space μ Ω → Lp E 2 (μ.restrict Ω)) = fun u ↦ valueL u := by
  rfl

/-- Applying the continuous linear projection `valueL` yields `value`. -/
@[simp]
theorem valueL_apply (u : Space μ Ω) : valueL u = value u := by
  rfl

/-- `SobolevH0Div.value` is the first component of the underlying ambient `L²` jet. -/
theorem value_coe (u : Space μ Ω) : value u = WithLp.fst (u : JetLp μ Ω) := by
  rfl

/-- The vector-field value of the zero element of $H_0(\mathrm{div}; \Omega)$ is zero. -/
@[simp]
theorem value_zero : value (0 : Space μ Ω) = 0 :=
  map_zero valueL

/-- `SobolevH0Div.value` preserves addition. -/
@[simp]
theorem value_add (u v : Space μ Ω) : value (u + v) = value u + value v :=
  map_add valueL u v

/-- `SobolevH0Div.value` commutes with negation. -/
@[simp]
theorem value_neg (u : Space μ Ω) : value (-u) = -value u :=
  map_neg valueL u

/-- `SobolevH0Div.value` preserves subtraction. -/
@[simp]
theorem value_sub (u v : Space μ Ω) : value (u - v) = value u - value v :=
  map_sub valueL u v

/-- `SobolevH0Div.value` commutes with real scalar multiplication. -/
@[simp]
theorem value_smul (c : ℝ) (u : Space μ Ω) : value (c • u) = c • value u :=
  map_smul valueL c u

/-- Continuous linear projection from `SobolevH0Div.Space μ Ω` to the `L²(Ω; ℝ)` weak-divergence
component. -/
def divL : Space μ Ω →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  (WithLp.sndL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
    (closedSubmodule μ Ω).toSubmodule.subtypeL

/-- Definitional formula for `SobolevH0Div.divL` as restriction of the second jet coordinate. -/
theorem divL_def :
    divL (μ := μ) (Ω := Ω) =
      (WithLp.sndL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
        (closedSubmodule μ Ω).toSubmodule.subtypeL := by
  rfl

/-- The `L²(Ω; ℝ)` weak divergence of an element of $H_0(\mathrm{div}; \Omega)$. -/
def div (u : Space μ Ω) : Lp ℝ 2 (μ.restrict Ω) :=
  divL u

/-- Unapplied function-level formula for `SobolevH0Div.div`. -/
theorem div_def : (div : Space μ Ω → Lp ℝ 2 (μ.restrict Ω)) = fun u ↦ divL u := by
  rfl

/-- Applying the continuous linear projection `divL` yields `div`. -/
@[simp]
theorem divL_apply (u : Space μ Ω) : divL u = div u := by
  rfl

/-- `SobolevH0Div.div` is the second component of the underlying ambient `L²` jet. -/
theorem div_coe (u : Space μ Ω) : div u = WithLp.snd (u : JetLp μ Ω) := by
  rfl

/-- The weak divergence of the zero element of $H_0(\mathrm{div}; \Omega)$ is zero. -/
@[simp]
theorem div_zero : div (0 : Space μ Ω) = 0 :=
  map_zero divL

/-- `SobolevH0Div.div` preserves addition. -/
@[simp]
theorem div_add (u v : Space μ Ω) : div (u + v) = div u + div v :=
  map_add divL u v

/-- `SobolevH0Div.div` commutes with negation. -/
@[simp]
theorem div_neg (u : Space μ Ω) : div (-u) = -div u :=
  map_neg divL u

/-- `SobolevH0Div.div` preserves subtraction. -/
@[simp]
theorem div_sub (u v : Space μ Ω) : div (u - v) = div u - div v :=
  map_sub divL u v

/-- `SobolevH0Div.div` commutes with real scalar multiplication. -/
@[simp]
theorem div_smul (c : ℝ) (u : Space μ Ω) : div (c • u) = c • div u :=
  map_smul divL c u

/-- Constructs an element of $H_0(\mathrm{div}; \Omega)$ from a vector field
`v : Lp E 2 (μ.restrict Ω)` and a scalar function `g : Lp ℝ 2 (μ.restrict Ω)` satisfying the
weak Green identity against every `φ : TauCeti.W1p μ Ω 2`. -/
def mk (v : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : ∀ φ : TauCeti.W1p μ Ω 2,
      ⟪v, TauCeti.W1p.gradient φ⟫_ℝ + ⟪g, TauCeti.W1p.value φ⟫_ℝ = 0) :
    Space μ Ω :=
  ⟨WithLp.toLp 2 (v, g), by
    change WithLp.toLp 2 (v, g) ∈ closedSubmodule μ Ω
    rw [mem_closedSubmodule_iff]
    intro φ
    simpa [w1pGreenFunctional_apply] using h φ⟩

/-- Coercing `SobolevH0Div.mk v g h` to the ambient jet space recovers `WithLp.toLp 2 (v, g)`. -/
theorem coe_mk (v : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : ∀ φ : TauCeti.W1p μ Ω 2,
      ⟪v, TauCeti.W1p.gradient φ⟫_ℝ + ⟪g, TauCeti.W1p.value φ⟫_ℝ = 0) :
    ((mk v g h : Space μ Ω) : JetLp μ Ω) = WithLp.toLp 2 (v, g) := by
  rfl

/-- The vector-field value component of `SobolevH0Div.mk v g h` is `v`. -/
@[simp]
theorem value_mk (v : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : ∀ φ : TauCeti.W1p μ Ω 2,
      ⟪v, TauCeti.W1p.gradient φ⟫_ℝ + ⟪g, TauCeti.W1p.value φ⟫_ℝ = 0) :
    value (mk v g h) = v := by
  rfl

/-- The weak-divergence component of `SobolevH0Div.mk v g h` is `g`. -/
@[simp]
theorem div_mk (v : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : ∀ φ : TauCeti.W1p μ Ω 2,
      ⟪v, TauCeti.W1p.gradient φ⟫_ℝ + ⟪g, TauCeti.W1p.value φ⟫_ℝ = 0) :
    div (mk v g h) = g := by
  rfl

/-- **Weak Green identity in `L²` inner-product form**: for every `u : Space μ Ω` and every
`φ : TauCeti.W1p μ Ω 2`, `⟪value u, ∇φ⟫ + ⟪div u, φ⟫ = 0`. -/
theorem inner_value_gradient_add_inner_div_value (u : Space μ Ω) (φ : TauCeti.W1p μ Ω 2) :
    ⟪value u, TauCeti.W1p.gradient φ⟫_ℝ + ⟪div u, TauCeti.W1p.value φ⟫_ℝ = 0 := by
  have h := (mem_closedSubmodule_iff (u : JetLp μ Ω)).mp u.property φ
  rwa [w1pGreenFunctional_apply, ← value_coe, ← div_coe] at h

/-- Integration-by-parts form of the `L²` Green identity on `SobolevH0Div.Space μ Ω`. -/
theorem inner_value_gradient_eq_neg_inner_div_value (u : Space μ Ω) (φ : TauCeti.W1p μ Ω 2) :
    ⟪value u, TauCeti.W1p.gradient φ⟫_ℝ = -⟪div u, TauCeti.W1p.value φ⟫_ℝ :=
  eq_neg_of_add_eq_zero_left (inner_value_gradient_add_inner_div_value u φ)

/-- **Weak Green identity in set-integral form**: for every `u : Space μ Ω` and every
`φ : TauCeti.W1p μ Ω 2`, the integral of `⟪value u x, ∇φ x⟫ + div u x * φ x` over `Ω` vanishes. -/
theorem setIntegral_inner_gradient_add_div_mul_value_eq_zero
    (u : Space μ Ω) (φ : TauCeti.W1p μ Ω 2) :
    ∫ x in Ω, (⟪value u x, TauCeti.W1p.gradient φ x⟫_ℝ +
      div u x * TauCeti.W1p.value φ x) ∂μ = 0 := by
  have h := (mem_closedSubmodule_iff (u : JetLp μ Ω)).mp u.property φ
  rwa [w1pGreenFunctional_apply_eq_setIntegral, ← value_coe, ← div_coe] at h

/-- Set-integral integration-by-parts identity pairing `value u` with `∇φ` against `div u * φ`. -/
theorem setIntegral_inner_gradient_eq_neg_setIntegral_div_mul_value
    (u : Space μ Ω) (φ : TauCeti.W1p μ Ω 2) :
    ∫ x in Ω, ⟪value u x, TauCeti.W1p.gradient φ x⟫_ℝ ∂μ =
      -∫ x in Ω, div u x * TauCeti.W1p.value φ x ∂μ := by
  have hsum := setIntegral_inner_gradient_add_div_mul_value_eq_zero u φ
  have h1 : Integrable (fun x ↦ ⟪value u x, TauCeti.W1p.gradient φ x⟫_ℝ) (μ.restrict Ω) :=
    L2.integrable_inner (value u) (TauCeti.W1p.gradient φ)
  have h2 : Integrable (fun x ↦ div u x * TauCeti.W1p.value φ x) (μ.restrict Ω) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (div u) (TauCeti.W1p.value φ)
  rw [integral_add h1 h2] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-! ### Hilbert inner product and graph-norm identities -/

/-- The inner product on `SobolevH0Div.Space μ Ω` is the sum of the `L²` inner products of the
vector-field values and weak divergences. -/
theorem inner_eq (u v : Space μ Ω) :
    ⟪u, v⟫_ℝ = ⟪value u, value v⟫_ℝ + ⟪div u, div v⟫_ℝ := by
  change ⟪(u : JetLp μ Ω), (v : JetLp μ Ω)⟫_ℝ = _
  rw [WithLp.prod_inner_apply, value_coe, value_coe, div_coe, div_coe]
  rfl

/-- Set-integral representation of the Hilbert inner product on `SobolevH0Div.Space μ Ω`. -/
theorem inner_eq_setIntegral (u v : Space μ Ω) :
    ⟪u, v⟫_ℝ = ∫ x in Ω, (⟪value u x, value v x⟫_ℝ + div u x * div v x) ∂μ := by
  rw [inner_eq, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (value u) (value v))
      (L2.integrable_inner (div u) (div v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The squared graph norm on `SobolevH0Div.Space μ Ω` is `‖value u‖² + ‖div u‖²`. -/
theorem norm_sq_eq (u : Space μ Ω) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖div u‖ ^ 2 := by
  change ‖(u : JetLp μ Ω)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, value_coe, div_coe]

/-- Set-integral formula for the squared graph norm on `SobolevH0Div.Space μ Ω`. -/
theorem norm_sq_eq_setIntegral (u : Space μ Ω) :
    ‖u‖ ^ 2 = ∫ x in Ω, (‖value u x‖ ^ 2 + (div u x) ^ 2) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [real_inner_self_eq_norm_sq, sq]

/-- The `L²` norm of the vector-field component is bounded by the $H_0(\mathrm{div}; \Omega)$
graph norm. -/
theorem norm_value_le (u : Space μ Ω) : ‖value u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖div u‖, norm_nonneg (value u), norm_nonneg u]

/-- The `L²` norm of the weak divergence is bounded by the $H_0(\mathrm{div}; \Omega)$ graph
norm. -/
theorem norm_div_le (u : Space μ Ω) : ‖div u‖ ≤ ‖u‖ := by
  nlinarith [norm_sq_eq u, sq_nonneg ‖value u‖, norm_nonneg (div u), norm_nonneg u]

private theorem memLp_vectorTestFunction (Φ : 𝓓(Ω, E)) :
    MemLp (Φ : E → E) 2 (μ.restrict Ω) :=
  Φ.continuous.memLp_of_hasCompactSupport Φ.hasCompactSupport

private def vectorTestFunctionLp (Φ : 𝓓(Ω, E)) : Lp E 2 (μ.restrict Ω) :=
  (memLp_vectorTestFunction (μ := μ) Φ).toLp Φ

private theorem vectorTestFunctionLp_apply_ae (Φ : 𝓓(Ω, E)) :
    ∀ᵐ x ∂μ.restrict Ω, vectorTestFunctionLp (μ := μ) Φ x = Φ x :=
  (memLp_vectorTestFunction (μ := μ) Φ).coeFn_toLp

end JetAndSpace

/-! ### Uniqueness of weak divergence, test-field embedding, and nontriviality -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- If the vector-field component of `u : Space μ Ω` vanishes in `L²(Ω; E)`, then its weak
divergence also vanishes in `L²(Ω; ℝ)`. -/
theorem div_eq_zero_of_value_eq_zero {u : Space μ Ω} (hu : value u = 0) : div u = 0 := by
  have horth : ∀ ψ : TauCeti.W1p0 μ Ω 2,
      (innerSL ℝ (div u)) (TauCeti.W1p0.valueL ψ) = 0 := by
    intro ψ
    have hgreen := inner_value_gradient_add_inner_div_value u (ψ : TauCeti.W1p μ Ω 2)
    rw [hu, inner_zero_left, zero_add] at hgreen
    rw [innerSL_apply_apply, TauCeti.W1p0.valueL_apply]
    exact hgreen
  have hclm : innerSL ℝ (div u) = 0 := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    exact DenseRange.induction_on
      (TauCeti.W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω)) f
      (isClosed_eq (innerSL ℝ (div u)).continuous continuous_zero) horth
  have hself : ⟪div u, div u⟫_ℝ = 0 := by
    simpa only [innerSL_apply_apply, zero_apply] using
      DFunLike.congr_fun hclm (div u)
  exact inner_self_eq_zero.mp hself

/-- Two elements of $H_0(\mathrm{div}; \Omega)$ with equal vector-field components have equal weak
divergences. -/
theorem div_eq_of_value_eq {u v : Space μ Ω} (h : value u = value v) : div u = div v := by
  apply sub_eq_zero.mp
  rw [← div_sub]
  exact div_eq_zero_of_value_eq_zero (by rw [value_sub, h, sub_self])

/-- Two elements of $H_0(\mathrm{div}; \Omega)$ are equal if and only if their `L²` vector-field
components are equal: the weak divergence is uniquely determined by the vector field. -/
@[ext]
theorem ext_value {u v : Space μ Ω} (h : value u = value v) : u = v := by
  have hdiv : div u = div v := div_eq_of_value_eq h
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).injective
  exact Prod.ext h hdiv

/-- The vector-field projection `SobolevH0Div.value` is injective on `Space μ Ω`. -/
theorem value_injective : Function.Injective (value (μ := μ) (Ω := Ω)) :=
  fun _ _ ↦ ext_value

private theorem green_identity_of_testFunction (Φ : 𝓓(Ω, E)) (φ : TauCeti.W1p μ Ω 2) :
    ⟪vectorTestFunctionLp (μ := μ) Φ, TauCeti.W1p.gradient φ⟫_ℝ +
      ⟪TauCeti.testFunctionLp (mu := μ) 2 (TestFunction.divergenceCLM Φ),
        TauCeti.W1p.value φ⟫_ℝ = 0 := by
  have hibp :=
    (TauCeti.W1p.hasWeakFDerivOn φ).integral_divergenceCLM_smul_eq_neg_integral Φ
  have hfst :
      ⟪vectorTestFunctionLp (μ := μ) Φ, TauCeti.W1p.gradient φ⟫_ℝ =
        ∫ x, (innerSL ℝ (TauCeti.W1p.gradient φ x)) (Φ x) ∂μ := by
    rw [L2.inner_def]
    have hae :
        (∫ x in Ω, ⟪vectorTestFunctionLp (μ := μ) Φ x, TauCeti.W1p.gradient φ x⟫_ℝ ∂μ) =
          ∫ x in Ω, (innerSL ℝ (TauCeti.W1p.gradient φ x)) (Φ x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [vectorTestFunctionLp_apply_ae (μ := μ) Φ] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm]
    rw [hae]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
      have hΦ0 : Φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hxsupp ↦ hxΩ (Φ.tsupport_subset hxsupp)
      simp [hΦ0]
  have hsnd :
      ⟪TauCeti.testFunctionLp (mu := μ) 2 (TestFunction.divergenceCLM Φ),
        TauCeti.W1p.value φ⟫_ℝ =
        ∫ x, TestFunction.divergenceCLM Φ x • TauCeti.W1p.value φ x ∂μ := by
    rw [L2.inner_def, ← TauCeti.setIntegral_smul_eq_integral_smul (TestFunction.divergenceCLM Φ)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) 2 (TestFunction.divergenceCLM Φ)]
      with x hx
    simp [hx, mul_comm]
  rw [hfst, hsnd, hibp, add_neg_cancel]

/-- Canonical embedding of a smooth compactly supported vector field `Φ : 𝓓(Ω, E)` into
$H_0(\mathrm{div}; \Omega)$, with weak divergence represented by
`TestFunction.divergenceCLM Φ`. -/
def ofTestFunction (Φ : 𝓓(Ω, E)) : Space μ Ω :=
  mk (vectorTestFunctionLp (μ := μ) Φ)
    (TauCeti.testFunctionLp (mu := μ) 2 (TestFunction.divergenceCLM Φ))
    (green_identity_of_testFunction Φ)

/-- The vector-field value of `ofTestFunction Φ` agrees almost everywhere on `Ω` with `Φ`. -/
theorem value_ofTestFunction_ae (Φ : 𝓓(Ω, E)) :
    ∀ᵐ x ∂μ.restrict Ω, value (ofTestFunction (μ := μ) Φ) x = Φ x := by
  rw [ofTestFunction, value_mk]
  exact vectorTestFunctionLp_apply_ae (μ := μ) Φ

/-- The weak divergence of `ofTestFunction Φ` is the `L²` class of
`TestFunction.divergenceCLM Φ`. -/
@[simp]
theorem div_ofTestFunction (Φ : 𝓓(Ω, E)) :
    div (ofTestFunction (μ := μ) Φ) =
      TauCeti.testFunctionLp (mu := μ) 2 (TestFunction.divergenceCLM Φ) := by
  rfl

/-- The weak divergence of `ofTestFunction Φ` agrees almost everywhere on `Ω` with the classical
divergence `TestFunction.divergenceCLM Φ`. -/
theorem div_ofTestFunction_ae (Φ : 𝓓(Ω, E)) :
    ∀ᵐ x ∂μ.restrict Ω, div (ofTestFunction (μ := μ) Φ) x = TestFunction.divergenceCLM Φ x := by
  rw [div_ofTestFunction]
  exact TauCeti.testFunctionLp_apply_ae (mu := μ) 2 (TestFunction.divergenceCLM Φ)

/-- `SobolevH0Div.ofTestFunction` bundled as an `ℝ`-linear map `𝓓(Ω, E) →ₗ[ℝ] Space μ Ω`. -/
def ofTestFunctionₗ (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    𝓓(Ω, E) →ₗ[ℝ] Space μ Ω where
  toFun := ofTestFunction (μ := μ)
  map_add' Φ Ψ := by
    ext : 1
    rw [value_add]
    apply Lp.ext
    filter_upwards [value_ofTestFunction_ae (μ := μ) (Φ + Ψ),
      Lp.coeFn_add (value (ofTestFunction (μ := μ) Φ)) (value (ofTestFunction (μ := μ) Ψ)),
      value_ofTestFunction_ae (μ := μ) Φ, value_ofTestFunction_ae (μ := μ) Ψ]
      with x hsum hadd hΦ hΨ
    rw [hsum, hadd, Pi.add_apply, hΦ, hΨ]
    rfl
  map_smul' c Φ := by
    ext : 1
    rw [value_smul, RingHom.id_apply]
    apply Lp.ext
    filter_upwards [value_ofTestFunction_ae (μ := μ) (c • Φ),
      Lp.coeFn_smul c (value (ofTestFunction (μ := μ) Φ)),
      value_ofTestFunction_ae (μ := μ) Φ] with x hcΦ hsmul hΦ
    rw [hcΦ, hsmul, Pi.smul_apply, hΦ]
    rfl

/-- Applying `SobolevH0Div.ofTestFunctionₗ` gives `SobolevH0Div.ofTestFunction`. -/
@[simp]
theorem ofTestFunctionₗ_apply (Φ : 𝓓(Ω, E)) :
    ofTestFunctionₗ μ Ω Φ = ofTestFunction (μ := μ) Φ := by
  rfl

/-- Embedding smooth compactly supported vector fields into $H_0(\mathrm{div}; \Omega)$ is
injective. -/
theorem ofTestFunction_injective :
    Function.Injective (ofTestFunction (μ := μ) (Ω := Ω)) := by
  intro Φ Ψ h
  have hval : value (ofTestFunction (μ := μ) Φ) = value (ofTestFunction (μ := μ) Ψ) :=
    congrArg value h
  have hae : (Φ : E → E) =ᵐ[μ.restrict Ω] (Ψ : E → E) := by
    filter_upwards [value_ofTestFunction_ae (μ := μ) Φ, value_ofTestFunction_ae (μ := μ) Ψ]
      with x hΦ hΨ
    rw [← hΦ, ← hΨ, hval]
  have heqOn : EqOn (Φ : E → E) (Ψ : E → E) (Ω : Set E) :=
    Measure.eqOn_open_of_ae_eq hae Ω.isOpen Φ.continuous.continuousOn Ψ.continuous.continuousOn
  ext x
  by_cases hx : x ∈ (Ω : Set E)
  · exact heqOn hx
  · have hΦ0 : Φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hsupp ↦ hx (Φ.tsupport_subset hsupp)
    have hΨ0 : Ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hsupp ↦ hx (Ψ.tsupport_subset hsupp)
    rw [hΦ0, hΨ0]

/-- On any nonempty open set `Ω` in a nontrivial real inner product space `E`, there exists an
element `u : Space μ Ω` with both `u ≠ 0` and `div u ≠ 0`. -/
theorem exists_ne_zero_and_div_ne_zero [Nontrivial E] (hΩ : (Ω : Set E).Nonempty) :
    ∃ u : Space μ Ω, u ≠ 0 ∧ div u ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  obtain ⟨χ, hχs, hχc, hχ, _, hχx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let φ : 𝓓(Ω, ℝ) := ⟨χ, by simpa using hχ, hχc, hχs⟩
  let Φ : 𝓓(Ω, E) := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ e₀) φ
  refine ⟨ofTestFunction (μ := μ) Φ, ?_, ?_⟩
  · intro hu0
    have hzeroOfTest : ofTestFunction (μ := μ) (0 : 𝓓(Ω, E)) = 0 := by
      rw [← ofTestFunctionₗ_apply]
      exact map_zero (ofTestFunctionₗ μ Ω)
    have hΦ0 : Φ = 0 := ofTestFunction_injective (hu0.trans hzeroOfTest.symm)
    have hx := congrArg (fun Ψ : 𝓓(Ω, E) ↦ Ψ x₀) hΦ0
    have h1 : (1 : ℝ) • e₀ = 0 := by
      simpa [Φ, φ, hχx₀] using hx
    exact he₀ (by simpa using h1)
  · intro hdiv0
    have hzeroTest : TauCeti.testFunctionLp (mu := μ) (Omega := Ω) 2 (0 : 𝓓(Ω, ℝ)) = 0 := by
      rw [← TauCeti.testFunctionLpₗ_apply]
      exact map_zero (TauCeti.testFunctionLpₗ μ Ω 2)
    have hdivΦ : TestFunction.divergenceCLM Φ = 0 :=
      TauCeti.testFunctionLp_injective 2 ((div_ofTestFunction (μ := μ) Φ).symm.trans
        (hdiv0.trans hzeroTest.symm))
    rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton] at hdivΦ
    let γ : ℝ → ℝ := χ ∘ fun t : ℝ ↦ x₀ + t • e₀
    have hγ_diff : Differentiable ℝ γ :=
      (hχ.differentiable (by simp)).comp ((differentiable_id.smul_const e₀).const_add x₀)
    have hγ_deriv : ∀ t : ℝ, deriv γ t = 0 := by
      intro t
      have hpath : HasDerivAt (fun s : ℝ ↦ x₀ + s • e₀) e₀ t := by
        simpa using ((hasDerivAt_id t).smul_const e₀).const_add x₀
      have hχ_diff : DifferentiableAt ℝ χ (x₀ + t • e₀) :=
        hχ.differentiable (by simp) (x₀ + t • e₀)
      have hcomp := (hχ_diff.hasFDerivAt.comp_hasDerivAt t hpath).deriv
      have hd0 : fderiv ℝ χ (x₀ + t • e₀) e₀ = 0 := by
        have hpt : (LineDeriv.lineDerivOp e₀ φ) (x₀ + t • e₀) = 0 :=
          congrArg (fun ψ : 𝓓(Ω, ℝ) ↦ ψ (x₀ + t • e₀)) hdivΦ
        rwa [TestFunction.lineDerivOp_apply_eq_fderiv] at hpt
      exact hcomp.trans hd0
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_ball x₀
    have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
    let T : ℝ := (|R| + 1) / ‖e₀‖
    have hγ_const : γ T = γ 0 := is_const_of_deriv_eq_zero hγ_diff hγ_deriv T 0
    have hnotmem : x₀ + T • e₀ ∉ tsupport χ := by
      intro hmem
      have hball : dist (x₀ + T • e₀) x₀ < R := Metric.mem_ball.mp (hR hmem)
      have hT_nonneg : 0 ≤ T := by positivity
      have hdist : dist (x₀ + T • e₀) x₀ = |R| + 1 := by
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hT_nonneg,
          div_mul_cancel₀ _ he₀_pos.ne']
      linarith [le_abs_self R]
    have hγT : γ T = 0 := image_eq_zero_of_notMem_tsupport (f := χ) hnotmem
    have hγ0 : γ 0 = 1 := by simp [γ, hχx₀]
    linarith [hγ_const]

/-- On any nonempty open set `Ω` in a nontrivial real inner product space `E`, the Hilbert space
$H_0(\mathrm{div}; \Omega)$ is nontrivial. -/
theorem nontrivial_of_nonempty [Nontrivial E] (hΩ : (Ω : Set E).Nonempty) :
    Nontrivial (Space μ Ω) := by
  obtain ⟨u, hu, _⟩ := exists_ne_zero_and_div_ne_zero (μ := μ) hΩ
  exact ⟨⟨u, 0, hu⟩⟩

end FiniteDimensional

/-! ### Comparison with periodic Green pairings from `PeriodicHDiv` -/

section PeriodicComparison

private lemma exists_periodicTest_w1p {d : ℕ} {L : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : {φ : PeriodicHDiv.RectTorus d L → ℝ // PeriodicHDiv.IsSmoothPeriodic L φ}) :
    ∃ ψ : TauCeti.W1p μ Ω 2,
      TauCeti.W1p.value ψ =ᵐ[μ.restrict Ω] (φ.val ∘ PeriodicHDiv.toRectTorus L) ∧
      TauCeti.W1p.gradient ψ =ᵐ[μ.restrict Ω]
        (fun x ↦ PeriodicHDiv.periodicGrad L φ.val (PeriodicHDiv.toRectTorus L x)) := by
  have hcont : ContDiff ℝ 1 (φ.val ∘ PeriodicHDiv.toRectTorus L) :=
    (PeriodicHDiv.isSmoothPeriodic_iff.mp φ.property).of_le (by simp)
  obtain ⟨ψ, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := μ) (Omega := Ω)
      (p := 2) isOpen_univ hcont.contDiffOn hΩ.isCompact_closure subset_closure
      (Set.subset_univ _)
  refine ⟨ψ, hval, ?_⟩
  filter_upwards [hgrad] with x hx
  rw [hx, PeriodicHDiv.periodicGrad_toRectTorus]

/-- Pull back a smooth periodic scalar test function `φ` on `PeriodicHDiv.RectTorus d L` along
`PeriodicHDiv.toRectTorus L` to an element of `TauCeti.W1p μ Ω 2` on a bounded open domain
`Ω ⊆ ℝ^d`. -/
def pullbackPeriodicTest {d : ℕ} {L : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : {φ : PeriodicHDiv.RectTorus d L → ℝ // PeriodicHDiv.IsSmoothPeriodic L φ}) :
    TauCeti.W1p μ Ω 2 :=
  (exists_periodicTest_w1p hΩ φ).choose

/-- The `L²` value of `pullbackPeriodicTest hΩ φ` agrees `μ`-a.e. on `Ω` with the pullback
`φ.1 ∘ PeriodicHDiv.toRectTorus L`. -/
theorem value_pullbackPeriodicTest_ae {d : ℕ} {L : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : {φ : PeriodicHDiv.RectTorus d L → ℝ // PeriodicHDiv.IsSmoothPeriodic L φ}) :
    (TauCeti.W1p.value (pullbackPeriodicTest (μ := μ) hΩ φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Ω]
      (φ.val ∘ PeriodicHDiv.toRectTorus L) :=
  (exists_periodicTest_w1p (μ := μ) hΩ φ).choose_spec.1

/-- The weak gradient of `pullbackPeriodicTest hΩ φ` agrees `μ`-a.e. on `Ω` with the pulled-back
periodic gradient `PeriodicHDiv.periodicGrad L φ.1 ∘ PeriodicHDiv.toRectTorus L`. -/
theorem gradient_pullbackPeriodicTest_ae {d : ℕ} {L : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : {φ : PeriodicHDiv.RectTorus d L → ℝ // PeriodicHDiv.IsSmoothPeriodic L φ}) :
    (TauCeti.W1p.gradient (pullbackPeriodicTest (μ := μ) hΩ φ) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ.restrict Ω]
      (fun x ↦ PeriodicHDiv.periodicGrad L φ.val (PeriodicHDiv.toRectTorus L x)) :=
  (exists_periodicTest_w1p (μ := μ) hΩ φ).choose_spec.2

/-- On a bounded open set `Ω ⊆ ℝ^d`, evaluating `w1pGreenFunctional` on the pulled-back smooth
periodic test function `pullbackPeriodicTest hΩ φ` pairs the jet's vector field against
`PeriodicHDiv.periodicGrad L φ.1 ∘ PeriodicHDiv.toRectTorus L` and its scalar component against
`φ.1 ∘ PeriodicHDiv.toRectTorus L`. -/
theorem w1pGreenFunctional_pullbackPeriodicTest {d : ℕ} {L : Fin d → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : {φ : PeriodicHDiv.RectTorus d L → ℝ // PeriodicHDiv.IsSmoothPeriodic L φ})
    (J : JetLp μ Ω) :
    w1pGreenFunctional (pullbackPeriodicTest hΩ φ) J =
      ∫ x in Ω, (⟪(WithLp.fst J : Lp (EuclideanSpace ℝ (Fin d)) 2 (μ.restrict Ω)) x,
        PeriodicHDiv.periodicGrad L φ.val (PeriodicHDiv.toRectTorus L x)⟫_ℝ +
        (WithLp.snd J : Lp ℝ 2 (μ.restrict Ω)) x * φ.val (PeriodicHDiv.toRectTorus L x)) ∂μ := by
  rw [w1pGreenFunctional_apply_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [value_pullbackPeriodicTest_ae (μ := μ) hΩ φ,
    gradient_pullbackPeriodicTest_ae (μ := μ) hΩ φ] with x hxval hxgrad
  dsimp only [Function.comp_apply] at hxval
  rw [hxval, hxgrad]

end PeriodicComparison

end SobolevH0Div
