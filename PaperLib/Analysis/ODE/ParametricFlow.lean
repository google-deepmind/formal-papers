/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Parametric Ordinary Differential Equation Flows on Open Domains

Reusable parametric ODE flow theory on open domains `Ω ⊆ E × P` in arbitrary real Banach spaces
`E` (state) and `P` (parameter), with smooth fixed-step Euler and classical RK4 one-step maps:

1. **Augmented vector field and parametric flow**: lifting `F : E × P → E` on open `Ω ⊆ E × P` to
   `(x, p) ↦ (F (x, p), 0)` on `TopologicalSpace.Opens.mk Ω hΩ` via `TauCeti.flowOf` and
   `TauCeti.flowDomain` (`ODE.parametricAugField`, `ODE.parametricFlowDomain`,
   `ODE.parametricTimeDomain`, `ODE.parametricFlow`).
2. **Openness and `C^r` smooth dependence (`r : ℕ∞`, `1 ≤ r`)**: `ODE.isOpen_parametricFlowDomain`,
   `ODE.isOpen_parametricTimeDomain`, `ODE.contDiffOn_parametricFlow`,
   `ODE.contDiffOn_parametricFlow_eval`, and `ODE.contDiffOn_parametricFlow_eval_subset`.
3. **ODE solution, uniqueness, and domain characterization**:
   `ODE.mem_domain_of_mem_parametricFlowDomain`, `ODE.hasDerivAt_parametricFlow`,
   `ODE.parametricFlow_add`, `ODE.eq_parametricFlow_of_hasDerivWithinAt`,
   `ODE.mem_parametricTimeDomain_iff_exists_sol`, and the global state-Lipschitz specialization
   (`ODE.parametricTimeDomain_eq_univ_of_lipschitz`,
   `ODE.contDiff_parametricFlow_eval_of_lipschitz`).
4. **Euler and RK4 one-step maps**: `ODE.eulerStep`, `ODE.rk4Domain`, `ODE.rk4Step`,
   `ODE.isOpen_rk4Domain`, and `ODE.contDiffOn_rk4Step`.
5. **Concrete examples**: global linear ODE `F (x, u) = a * x + u` (`ODE.linearParamField`) and
   finite-time-escape Riccati ODE `F (x, u) = x ^ 2` (`ODE.sqParamField`).

## Main declarations

- `ODE.parametricAugField`, `ODE.parametricFlowDomain`, `ODE.parametricTimeDomain`,
  `ODE.parametricFlow`, `ODE.parametricFlowDomain_def`, `ODE.parametricTimeDomain_def`,
  `ODE.parametricFlow_def`, `ODE.parametricFlow_zero`, `ODE.mem_parametricTimeDomain_iff`,
  `ODE.mem_parametricFlowDomain_zero`.
- `ODE.isOpen_parametricFlowDomain`, `ODE.isOpen_parametricTimeDomain`,
  `ODE.contDiffOn_parametricFlow`, `ODE.contDiffOn_parametricFlow_eval`,
  `ODE.contDiffOn_parametricFlow_eval_subset`.
- `ODE.mem_domain_of_mem_parametricFlowDomain`, `ODE.hasDerivAt_parametricFlow`,
  `ODE.parametricFlow_add`, `ODE.eq_parametricFlow_of_hasDerivWithinAt`,
  `ODE.mem_parametricTimeDomain_iff_exists_sol`, `ODE.parametricTimeDomain_eq_univ_of_lipschitz`,
  `ODE.contDiff_parametricFlow_of_lipschitz`, `ODE.contDiff_parametricFlow_eval_of_lipschitz`.
- `ODE.eulerStep`, `ODE.rk4Domain`, `ODE.rk4Step`, `ODE.isOpen_rk4Domain`,
  `ODE.contDiffOn_rk4Step`.
- `ODE.linearParamField`, `ODE.parametricTimeDomain_linearParamField`,
  `ODE.parametricFlow_linearParamField_of_ne_zero`, `ODE.sqParamField`,
  `ODE.mem_parametricTimeDomain_sqParamField_one_iff`,
  `ODE.notMem_parametricTimeDomain_sqParamField_one`.

## References

* Arda Bayer, *Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control*,
  arXiv:2609.19079 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Metric Real Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

namespace ODE

/-! ### 1. Augmented Vector Field and Parametric Flow Definitions -/

section ParametricFlowDefs

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The augmented autonomous vector field `(x, p) ↦ (F (x, p), 0)` on the open submanifold
`TopologicalSpace.Opens.mk Ω hΩ` of `E × P`. -/
@[expose]
def parametricAugField (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) :
    (z : Opens.mk Ω hΩ) → TangentSpace 𝓘(ℝ, E × P) z :=
  fun z ↦ (F z.val, (0 : P))

/-- Defining equality for `ODE.parametricAugField`. -/
theorem parametricAugField_def (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) :
    parametricAugField F hΩ = fun z : Opens.mk Ω hΩ ↦
      ((F z.val, (0 : P)) : TangentSpace 𝓘(ℝ, E × P) z) := rfl

/-- Pointwise evaluation of `ODE.parametricAugField`. -/
@[simp, grind =]
theorem parametricAugField_apply (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (z : Opens.mk Ω hΩ) :
    parametricAugField F hΩ z = ((F z.val, (0 : P)) : TangentSpace 𝓘(ℝ, E × P) z) := rfl

/-- Joint flow domain `(t, x, p) ∈ ℝ × E × P` of the maximal parametric flow associated to
`F : E × P → E` on the open set `Ω ⊆ E × P`. -/
@[expose]
def parametricFlowDomain (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) :
    Set (ℝ × E × P) :=
  {q | ∃ h : q.2 ∈ Ω,
    (q.1, (⟨q.2, h⟩ : Opens.mk Ω hΩ)) ∈
      TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ)}

/-- Defining equality for `ODE.parametricFlowDomain`. -/
theorem parametricFlowDomain_def (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) :
    parametricFlowDomain F hΩ = {q | ∃ h : q.2 ∈ Ω,
      (q.1, (⟨q.2, h⟩ : Opens.mk Ω hΩ)) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ)} := rfl

/-- Membership characterization for `ODE.parametricFlowDomain`. -/
theorem mem_parametricFlowDomain_iff {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {q : ℝ × E × P} :
    q ∈ parametricFlowDomain F hΩ ↔
      ∃ h : q.2 ∈ Ω,
        (q.1, (⟨q.2, h⟩ : Opens.mk Ω hΩ)) ∈
          TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) :=
  Iff.rfl

/-- Every point `(t, z)` in `ODE.parametricFlowDomain` has `z ∈ Ω`. -/
theorem mem_of_mem_parametricFlowDomain {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {z : E × P} (ht : (t, z) ∈ parametricFlowDomain F hΩ) : z ∈ Ω :=
  ht.1

/-- Time zero lies in `ODE.parametricFlowDomain` as soon as some time does. -/
theorem mem_parametricFlowDomain_zero_of_mem {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {z : E × P} (ht : (t, z) ∈ parametricFlowDomain F hΩ) :
    ((0 : ℝ), z) ∈ parametricFlowDomain F hΩ :=
  ⟨ht.1, TauCeti.mem_flowDomain_zero_of_mem (I := 𝓘(ℝ, E × P)) ht.2⟩

/-- Fixed-time slice `{z ∈ E × P | (t, z) ∈ ODE.parametricFlowDomain F hΩ}` at time `t`. -/
@[expose]
def parametricTimeDomain (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) (t : ℝ) :
    Set (E × P) :=
  {z | (t, z) ∈ parametricFlowDomain F hΩ}

/-- Defining equality for `ODE.parametricTimeDomain`. -/
theorem parametricTimeDomain_def (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) (t : ℝ) :
    parametricTimeDomain F hΩ t = {z | (t, z) ∈ parametricFlowDomain F hΩ} := rfl

/-- Membership characterization for `ODE.parametricTimeDomain`. -/
@[simp, grind =]
theorem mem_parametricTimeDomain_iff {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {z : E × P} :
    z ∈ parametricTimeDomain F hΩ t ↔ (t, z) ∈ parametricFlowDomain F hΩ :=
  Iff.rfl

/-- The maximal parametric ODE flow of `x' = F (x, p)` on the open domain `Ω ⊆ E × P`, built via
`TauCeti.flowOf` of `ODE.parametricAugField F hΩ` on `Opens.mk Ω hΩ` (and returning `x` outside
`Ω`). -/
@[expose]
def parametricFlow (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (t : ℝ) (x : E) (p : P) : E :=
  let _ := Classical.propDecidable ((x, p) ∈ Ω)
  if h : (x, p) ∈ Ω then
    (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) t
      (⟨(x, p), h⟩ : Opens.mk Ω hΩ)).val.1
  else x

/-- Defining equality for `ODE.parametricFlow`. -/
theorem parametricFlow_def (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω) :
    parametricFlow F hΩ = fun t x p ↦
      let _ := Classical.propDecidable ((x, p) ∈ Ω)
      if h : (x, p) ∈ Ω then
        (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) t
          (⟨(x, p), h⟩ : Opens.mk Ω hΩ)).val.1
      else x := rfl

/-- Evaluation of `ODE.parametricFlow` when `(x, p) ∈ Ω`. -/
theorem parametricFlow_of_mem (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (t : ℝ) {x : E} {p : P} (h : (x, p) ∈ Ω) :
    parametricFlow F hΩ t x p =
      (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) t
        (⟨(x, p), h⟩ : Opens.mk Ω hΩ)).val.1 := by
  dsimp only [parametricFlow]; rw [dite_eq_left h]

/-- Evaluation of `ODE.parametricFlow` when `(x, p) ∉ Ω`. -/
theorem parametricFlow_of_notMem (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (t : ℝ) {x : E} {p : P} (h : (x, p) ∉ Ω) :
    parametricFlow F hΩ t x p = x := by
  dsimp only [parametricFlow]; rw [dite_eq_right h]

/-- At time `t = 0`, `ODE.parametricFlow` fixes every initial state `x`. -/
@[simp, grind =]
theorem parametricFlow_zero (F : E × P → E) {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (x : E) (p : P) :
    parametricFlow F hΩ 0 x p = x := by
  by_cases h : (x, p) ∈ Ω
  · rw [parametricFlow_of_mem F hΩ 0 h, TauCeti.flowOf_zero]
  · exact parametricFlow_of_notMem F hΩ 0 h

end ParametricFlowDefs

/-! ### 2. Open Submanifold Lifting and Augmented Vector Field Calculus -/

section OpenSubmanifoldHelpers

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem contMDiff_openSubmanifold_augField {r : ℕ∞ω} {F : E × P → E}
    {Ω : Set (E × P)} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ r F Ω) :
    ContMDiff 𝓘(ℝ, E × P) 𝓘(ℝ, E × P).tangent r (fun z : Opens.mk Ω hΩ ↦
      (⟨z, parametricAugField F hΩ z⟩ : TangentBundle 𝓘(ℝ, E × P) (Opens.mk Ω hΩ))) := by
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  have haug : ContDiffOn ℝ r (fun z : E × P ↦ (F z, (0 : P))) Ω :=
    hF.prodMk contDiffOn_const
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have haug_at : ContDiffAt ℝ r (fun z : E × P ↦ (F z, (0 : P))) (x : E × P) :=
    haug.contDiffAt (hΩ.mem_nhds x.property)
  have hcoord :
      (fun y : M ↦
        (trivializationAt (E × P) (TangentSpace 𝓘(ℝ, E × P) : M → Type _) x
          ⟨y, parametricAugField F hΩ y⟩).2) =ᶠ[𝓝 x]
      (fun y : M ↦ (F y.val, (0 : P))) := by
    have htriv_open :
        (trivializationAt (E × P) (TangentSpace 𝓘(ℝ, E × P) : M → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt (E × P) (TangentSpace 𝓘(ℝ, E × P) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt (E × P) _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E × P)) (U := M) x] with y hy hsymm
    let trM := trivializationAt (E × P) (TangentSpace 𝓘(ℝ, E × P) : M → Type _) x
    have hproj : (trM ⟨y, parametricAugField F hΩ y⟩).2 =
        trM.continuousLinearMapAt ℝ y (parametricAugField F hΩ y) :=
      (trM.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (parametricAugField F hΩ y)).symm
    rw [hproj]
    let z : E × P := trM.continuousLinearMapAt ℝ y (parametricAugField F hΩ y)
    have hz1 : trM.symmL ℝ y z = parametricAugField F hΩ y :=
      trM.symmL_continuousLinearMapAt hy (parametricAugField F hΩ y)
    have hz2 := hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt (E × P) (TangentSpace 𝓘(ℝ, E × P) : E × P → Type _)
          (x : E × P)).symmL ℝ (y : E × P) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E × P))
        (x : E × P) (y : E × P) (y : E × P)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply, parametricAugField_apply] at hz2
    exact hz2.symm
  have haug_mdiff :
      ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E × P) r (fun y : M ↦ (F y.val, (0 : P))) x :=
    haug_at.contMDiffAt.comp x (contMDiff_subtypeVal (I := 𝓘(ℝ, E × P)) (U := M) x)
  exact haug_mdiff.congr_of_eventuallyEq hcoord

private theorem hasDerivWithinAt_val_of_isMIntegralCurveOn_augField
    {F : E × P → E} {Ω : Set (E × P)} (hΩ : IsOpen Ω) {s : Set ℝ}
    {γM : ℝ → (Opens.mk Ω hΩ)}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E × P)) γM (parametricAugField F hΩ) s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (γM r : E × P)) (F (γM t : E × P), (0 : P)) s t := by
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, E × P)) (Subtype.val ∘ γM)
      (fun z : E × P ↦ ((F z, (0 : P)) : TangentSpace 𝓘(ℝ, E × P) z)) s :=
    hγ.map_of_mfderiv_eq (f := (Subtype.val : M → E × P))
      (fun _ _ ↦ (contMDiff_subtypeVal (I := 𝓘(ℝ, E × P)) (U := M)).mdifferentiableAt one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E × P)) (γM r)
          (parametricAugField F hΩ (γM r)))
  exact (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht

private theorem isMIntegralCurveOn_lift_augField {F : E × P → E} {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    {s : Set ℝ} {γ : ℝ → E} {p : P} (hmem : ∀ t ∈ s, (γ t, p) ∈ Ω)
    (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (F (γ t, p)) s t) {x₀ : E} (hx₀ : (x₀, p) ∈ Ω)
    [DecidablePred (· ∈ Ω)] :
    let M : Opens (E × P) := ⟨Ω, hΩ⟩
    let γM : ℝ → M := fun t ↦ if h : (γ t, p) ∈ Ω then ⟨(γ t, p), h⟩ else ⟨(x₀, p), hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E × P)) γM (parametricAugField F hΩ) s := by
  intro M γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : E × P) = (γ r, p) := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : E × P) = (γ t, p) := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : E × P)) s t :=
    ((hderiv t ht).prodMk (hasDerivWithinAt_const t s p)).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq :
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × P) t γM =ᶠ[𝓝[s] t] (fun r ↦ (γ r, p)) := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt (E × P) (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds (E × P) (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × P) t γM t = (γ t, p) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt (fun r ↦ (γ r, p))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (parametricAugField F hΩ (γM t))) s t := by
    rw [parametricAugField_apply, hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact ((hderiv t ht).prodMk (hasDerivWithinAt_const t s p)).hasFDerivWithinAt
  have hderiv_chart := (hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

private lemma snd_flowOf_augField {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {x : E} {p : P} (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ) (parametricAugField F hΩ) t
      ⟨(x, p), ht.1⟩).val.2 = p := by
  obtain ⟨γM, a, b, hγM, hγM0, h0ab, htab, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (I := 𝓘(ℝ, E × P))
      (TauCeti.mem_flowDomain.mp ht.2)
  have hderiv_snd : ∀ r ∈ Ioo a b, HasDerivAt (fun s ↦ (γM s : E × P).2) 0 r := fun r hr ↦
    (ContinuousLinearMap.snd ℝ E P).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivWithinAt_val_of_isMIntegralCurveOn_augField hΩ hγM hr).hasDerivAt
        (Ioo_mem_nhds hr.1 hr.2))
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hderiv_snd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hderiv_snd r hr).deriv) htab h0ab
  rw [TauCeti.flowOf_apply, heq, hconst]
  simpa using congrArg (fun z : Opens.mk Ω hΩ ↦ (z : E × P).2) hγM0

private lemma val_flowOf_augField {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {x : E} {p : P} (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ) (parametricAugField F hΩ) t
      ⟨(x, p), ht.1⟩ : E × P) = (parametricFlow F hΩ t x p, p) :=
  Prod.ext (parametricFlow_of_mem F hΩ t ht.1).symm (snd_flowOf_augField ht)

end OpenSubmanifoldHelpers

/-! ### 3. Domain Invariance, ODE Solution, and Cocycle Laws -/

section ParametricFlowProperties

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Every `(t, x, p)` in `ODE.parametricFlowDomain` satisfies
`(parametricFlow F hΩ t x p, p) ∈ Ω`. -/
theorem mem_domain_of_mem_parametricFlowDomain {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {t : ℝ} {x : E} {p : P} (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    (parametricFlow F hΩ t x p, p) ∈ Ω := by
  rw [← val_flowOf_augField ht]
  exact (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ)
    (parametricAugField F hΩ) t ⟨(x, p), ht.1⟩).property

/-- For fixed `(x, p)`, `{t | (t, x, p) ∈ ODE.parametricFlowDomain F hΩ}` is order-connected. -/
theorem ordConnected_parametricFlowDomain_time (F : E × P → E) {Ω : Set (E × P)}
    (hΩ : IsOpen Ω) (x : E) (p : P) :
    {t : ℝ | (t, x, p) ∈ parametricFlowDomain F hΩ}.OrdConnected := by
  refine ⟨fun s hs t ht u hu ↦ ⟨hs.1, TauCeti.mem_flowDomain.mpr ?_⟩⟩
  exact ordConnected_maximalIntegralCurveInterval.out
    (TauCeti.mem_flowDomain.mp hs.2) (TauCeti.mem_flowDomain.mp ht.2) hu

/-- If `(Δ, x, p) ∈ ODE.parametricFlowDomain F hΩ` with `0 ≤ Δ`, then `(s, x, p)` lies in
`ODE.parametricFlowDomain F hΩ` for every `s ∈ Set.Icc 0 Δ`. -/
theorem mem_parametricFlowDomain_of_mem_Icc {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {Δ s : ℝ} {x : E} {p : P} (hΔ : (Δ, x, p) ∈ parametricFlowDomain F hΩ)
    (hs : s ∈ Icc 0 Δ) :
    (s, x, p) ∈ parametricFlowDomain F hΩ :=
  (ordConnected_parametricFlowDomain_time F hΩ x p).out
    (mem_parametricFlowDomain_zero_of_mem hΔ) hΔ hs

/-- **ODE solution property**: for a `C¹` field `F` on `Ω`, at every `(t, x, p)` in
`ODE.parametricFlowDomain F hΩ`, `s ↦ parametricFlow F hΩ s x p` has derivative
`F (parametricFlow F hΩ t x p, p)` at `t`. -/
theorem hasDerivAt_parametricFlow {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {t : ℝ} {x : E} {p : P}
    (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    HasDerivAt (fun s ↦ parametricFlow F hΩ s x p) (F (parametricFlow F hΩ t x p, p)) t := by
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  let z₀ : M := ⟨(x, p), ht.1⟩
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  have hcurve := TauCeti.isMIntegralCurveOn_flowOf (I := 𝓘(ℝ, E × P)) hvM z₀
  have hdom : {s | (s, z₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ)} ∈
      𝓝 t := by
    have heq :
        {s | (s, z₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ)} =
        maximalIntegralCurveInterval (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) z₀ := by
      ext s; exact TauCeti.mem_flowDomain
    rw [heq]
    exact isOpen_maximalIntegralCurveInterval.mem_nhds (TauCeti.mem_flowDomain.mp ht.2)
  have hd_prod :
      HasDerivAt (fun s ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) s z₀ : E × P))
        (F (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M) (parametricAugField F hΩ) t z₀ : E × P),
          (0 : P)) t :=
    (hasDerivWithinAt_val_of_isMIntegralCurveOn_augField hΩ hcurve ht.2).hasDerivAt hdom
  have hd_fst :
      HasDerivAt (fun s ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) s z₀ : E × P).1)
        (F (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) t z₀ : E × P)) t :=
    (ContinuousLinearMap.fst ℝ E P).hasFDerivAt.comp_hasDerivAt t hd_prod
  rw [val_flowOf_augField ht] at hd_fst
  exact hd_fst.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ parametricFlow_of_mem F hΩ s ht.1)

/-- **Domain-aware flow cocycle law**: if `(s, x, p)` and `(t, parametricFlow F hΩ s x p, p)`
belong to `ODE.parametricFlowDomain F hΩ`, then `(s + t, x, p)` does too and
`parametricFlow F hΩ t (parametricFlow F hΩ s x p) p = parametricFlow F hΩ (s + t) x p`. -/
theorem parametricFlow_add {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {s t : ℝ} {x : E} {p : P}
    (hs : (s, x, p) ∈ parametricFlowDomain F hΩ)
    (ht : (t, parametricFlow F hΩ s x p, p) ∈ parametricFlowDomain F hΩ) :
    (s + t, x, p) ∈ parametricFlowDomain F hΩ ∧
      parametricFlow F hΩ t (parametricFlow F hΩ s x p) p = parametricFlow F hΩ (s + t) x p := by
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  have hval : (⟨(parametricFlow F hΩ s x p, p), ht.1⟩ : Opens.mk Ω hΩ) =
      TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ) (parametricAugField F hΩ) s
        ⟨(x, p), hs.1⟩ :=
    Subtype.ext (val_flowOf_augField hs).symm
  have ht' :
      (t, TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ) (parametricAugField F hΩ) s
        ⟨(x, p), hs.1⟩) ∈
        TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) := by
    rw [← hval]; exact ht.2
  obtain ⟨hmem, heq⟩ := TauCeti.flowOf_add (I := 𝓘(ℝ, E × P)) hvM hs.2 ht'
  refine ⟨⟨hs.1, hmem⟩, ?_⟩
  rw [parametricFlow_of_mem F hΩ t ht.1, parametricFlow_of_mem F hΩ (s + t) hs.1, hval, heq]

/-- If `(t, x, p) ∈ ODE.parametricFlowDomain F hΩ`, then
`(-t, parametricFlow F hΩ t x p, p) ∈ ODE.parametricFlowDomain F hΩ`. -/
theorem neg_mem_parametricFlowDomain_parametricFlow {F : E × P → E} {Ω : Set (E × P)}
    {hΩ : IsOpen Ω} (hF : ContDiffOn ℝ 1 F Ω) {t : ℝ} {x : E} {p : P}
    (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    (-t, parametricFlow F hΩ t x p, p) ∈ parametricFlowDomain F hΩ := by
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  have hneg := TauCeti.neg_mem_flowDomain_flowOf (I := 𝓘(ℝ, E × P)) hvM ht.2
  have hmem : (parametricFlow F hΩ t x p, p) ∈ Ω := mem_domain_of_mem_parametricFlowDomain ht
  have hval : (⟨(parametricFlow F hΩ t x p, p), hmem⟩ : Opens.mk Ω hΩ) =
      TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := Opens.mk Ω hΩ) (parametricAugField F hΩ) t
        ⟨(x, p), ht.1⟩ :=
    Subtype.ext (val_flowOf_augField ht).symm
  exact ⟨hmem, by rwa [hval]⟩

/-- Flowing backwards by `-t` undoes flowing forwards by `t`. -/
theorem parametricFlow_neg_parametricFlow {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {t : ℝ} {x : E} {p : P}
    (ht : (t, x, p) ∈ parametricFlowDomain F hΩ) :
    parametricFlow F hΩ (-t) (parametricFlow F hΩ t x p) p = x := by
  have h := (parametricFlow_add hF ht (neg_mem_parametricFlowDomain_parametricFlow hF ht)).2
  simpa only [add_neg_cancel, parametricFlow_zero] using h

end ParametricFlowProperties

/-! ### 4. Openness, `C^r` Regularity, Uniqueness, and Domain Characterization -/

section ParametricFlowSmoothAndUnique

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace E] [CompleteSpace P]

/-- For a `C¹` field `F` on `Ω`, time zero belongs to `ODE.parametricFlowDomain F hΩ` whenever
`z ∈ Ω`. -/
theorem mem_parametricFlowDomain_zero {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {z : E × P} (hz : z ∈ Ω) :
    ((0 : ℝ), z) ∈ parametricFlowDomain F hΩ := by
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  exact ⟨hz, TauCeti.mem_flowDomain_zero (I := 𝓘(ℝ, E × P)) (hvM (⟨z, hz⟩ : Opens.mk Ω hΩ))⟩

/-- Time-zero membership characterization in `ODE.parametricFlowDomain` for `C¹` fields. -/
theorem mem_parametricFlowDomain_zero_iff {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {z : E × P} :
    ((0 : ℝ), z) ∈ parametricFlowDomain F hΩ ↔ z ∈ Ω :=
  ⟨fun hz ↦ hz.1, fun hz ↦ mem_parametricFlowDomain_zero hF hz⟩

/-- **Joint openness of `ODE.parametricFlowDomain`**: when `F` is `C¹` on open `Ω ⊆ E × P`,
`ODE.parametricFlowDomain F hΩ` is open in `ℝ × E × P`. -/
theorem isOpen_parametricFlowDomain {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) :
    IsOpen (parametricFlowDomain F hΩ) := by
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  have hflow_open := TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, E × P)) hvM
  have himg :
      (Prod.map (id : ℝ → ℝ) (Subtype.val : M → E × P)) ''
        TauCeti.flowDomain (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) =
        parametricFlowDomain F hΩ := by
    ext q
    simp only [mem_image, Prod.exists, Prod.map_apply, id_eq, mem_parametricFlowDomain_iff]
    constructor
    · rintro ⟨t, z, hz, hq⟩
      have hqt : t = q.1 := congrArg Prod.fst hq
      have hqz : (z : E × P) = q.2 := congrArg Prod.snd hq
      have hzeq : z = ⟨q.2, hqz ▸ z.property⟩ := Subtype.ext hqz
      exact ⟨hqz ▸ z.property, by rw [← hqt, ← hzeq]; exact hz⟩
    · rintro ⟨hq2, hq⟩
      exact ⟨q.1, ⟨q.2, hq2⟩, hq, rfl⟩
  rw [← himg]
  exact (IsOpenMap.id.prodMap hΩ.isOpenMap_subtypeVal) _ hflow_open

/-- **Fixed-time openness**: for a `C¹` field `F` on open `Ω ⊆ E × P` and fixed `t : ℝ`,
`ODE.parametricTimeDomain F hΩ t` is open in `E × P`. -/
theorem isOpen_parametricTimeDomain {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) (t : ℝ) :
    IsOpen (parametricTimeDomain F hΩ t) :=
  (isOpen_parametricFlowDomain hF).preimage (continuous_const.prodMk continuous_id)

/-- **Joint `C^r` smooth dependence**: if `1 ≤ r` (`r : ℕ∞`) and `ContDiffOn ℝ r F Ω`, then
`(t, x, p) ↦ ODE.parametricFlow F hΩ t x p` is `C^r` on `ODE.parametricFlowDomain F hΩ`. -/
theorem contDiffOn_parametricFlow {r : ℕ∞} (hr : 1 ≤ r) {F : E × P → E}
    {Ω : Set (E × P)} {hΩ : IsOpen Ω} (hF : ContDiffOn ℝ r F Ω) :
    ContDiffOn ℝ r (fun q : ℝ × E × P ↦ parametricFlow F hΩ q.1 q.2.1 q.2.2)
      (parametricFlowDomain F hΩ) := by
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  have hF₁ : ContDiffOn ℝ 1 F Ω := hF.of_le (by exact_mod_cast hr)
  have hvM := contMDiff_openSubmanifold_augField hΩ hF
  have hflow_mdiff := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, E × P)) hr hvM
  have hflow_open := TauCeti.isOpen_flowDomain (I := 𝓘(ℝ, E × P))
    (contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF₁))
  intro q₀ hq₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hflow_at := hflow_mdiff.contMDiffAt (hflow_open.mem_nhds hq₀.2)
  have hfst_at :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × P)) 𝓘(ℝ, E) r
        (fun p : ℝ × M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) p.1 p.2).val.1)
        (q₀.1, (⟨q₀.2, hq₀.1⟩ : M)) :=
    (ContinuousLinearMap.fst ℝ E P).contMDiffAt.comp (q₀.1, (⟨q₀.2, hq₀.1⟩ : M))
      (contMDiff_subtypeVal.contMDiffAt.comp (q₀.1, (⟨q₀.2, hq₀.1⟩ : M)) hflow_at)
  classical
  let θ₂ : E × P → M := fun z ↦ if h : z ∈ Ω then ⟨z, h⟩ else ⟨q₀.2, hq₀.1⟩
  let θ : ℝ × E × P → ℝ × M := fun q ↦ (q.1, θ₂ q.2)
  have hθ₂_val : (Subtype.val ∘ θ₂) =ᶠ[𝓝 q₀.2] id := by
    filter_upwards [hΩ.mem_nhds hq₀.1] with z hz
    dsimp only [Function.comp_apply, θ₂, id_eq]
    rw [dite_eq_left hz]
  have hθ₂ : ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E × P) ∞ θ₂ q₀.2 := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff M θ₂ q₀.2]
    exact contMDiffAt_id.congr_of_eventuallyEq hθ₂_val
  have hθ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × P)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × P)) ∞ θ q₀ :=
    contMDiffAt_fst.prodMk (hθ₂.comp q₀ contMDiffAt_snd)
  have hθ₀ : θ q₀ = (q₀.1, (⟨q₀.2, hq₀.1⟩ : M)) := by
    dsimp only [θ, θ₂]
    rw [dite_eq_left hq₀.1]
  have hcomp_prod :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × P)) 𝓘(ℝ, E) r
        ((fun p : ℝ × M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) p.1 p.2).val.1) ∘ θ) q₀ :=
    hfst_at.comp_of_eq (hθ.of_le (WithTop.coe_le_coe.mpr le_top : (r : ℕ∞ω) ≤ ∞)) hθ₀
  have hev :
      (fun q : ℝ × E × P ↦ parametricFlow F hΩ q.1 q.2.1 q.2.2) =ᶠ[𝓝 q₀]
        ((fun p : ℝ × M ↦ (TauCeti.flowOf (I := 𝓘(ℝ, E × P)) (M := M)
          (parametricAugField F hΩ) p.1 p.2).val.1) ∘ θ) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hΩ.mem_nhds hq₀.1)] with q (hq : q.2 ∈ Ω)
    dsimp only [Function.comp_apply, θ, θ₂]
    rw [dite_eq_left hq]
    exact parametricFlow_of_mem F hΩ q.1 hq
  have hcomp_amb :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E × P)) 𝓘(ℝ, E) r
        (fun q : ℝ × E × P ↦ parametricFlow F hΩ q.1 q.2.1 q.2.2) q₀ :=
    hcomp_prod.congr_of_eventuallyEq hev
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp_amb
  exact contMDiffAt_iff_contDiffAt.mp hcomp_amb

/-- **Fixed-time `C^r` smooth dependence**: for fixed `t : ℝ`, `1 ≤ r`, and `ContDiffOn ℝ r F Ω`,
`z ↦ ODE.parametricFlow F hΩ t z.1 z.2` is `C^r` on `ODE.parametricTimeDomain F hΩ t`. -/
theorem contDiffOn_parametricFlow_eval {r : ℕ∞} (hr : 1 ≤ r) {F : E × P → E}
    {Ω : Set (E × P)} {hΩ : IsOpen Ω} (hF : ContDiffOn ℝ r F Ω) (t : ℝ) :
    ContDiffOn ℝ r (fun z : E × P ↦ parametricFlow F hΩ t z.1 z.2)
      (parametricTimeDomain F hΩ t) :=
  (contDiffOn_parametricFlow hr hF).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ hz

/-- **Subset `C^r` smooth dependence**: on any `U ⊆ ODE.parametricTimeDomain F hΩ t`,
`z ↦ ODE.parametricFlow F hΩ t z.1 z.2` is `C^r` on `U`. -/
theorem contDiffOn_parametricFlow_eval_subset {r : ℕ∞} (hr : 1 ≤ r) {F : E × P → E}
    {Ω : Set (E × P)} {hΩ : IsOpen Ω} (hF : ContDiffOn ℝ r F Ω) {t : ℝ} {U : Set (E × P)}
    (hU : U ⊆ parametricTimeDomain F hΩ t) :
    ContDiffOn ℝ r (fun z : E × P ↦ parametricFlow F hΩ t z.1 z.2) U :=
  (contDiffOn_parametricFlow_eval hr hF t).mono hU

/-- **Uniqueness and domain inclusion from a `HasDerivWithinAt` solution on `[0, Δ]`**: if
`0 ≤ Δ`, `F` is `C¹` on `Ω`, `γ 0 = x`, and for all `s ∈ [0, Δ]`, `(γ s, p) ∈ Ω` and
`HasDerivWithinAt γ (F (γ s, p)) (Icc 0 Δ) s`, then `(Δ, x, p) ∈ ODE.parametricFlowDomain F hΩ`
and `γ s = ODE.parametricFlow F hΩ s x p` for all `s ∈ [0, Δ]`. -/
theorem eq_parametricFlow_of_hasDerivWithinAt {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {Δ : ℝ} (hΔ : 0 ≤ Δ) {x : E} {p : P} {γ : ℝ → E}
    (hγ0 : γ 0 = x)
    (hγ : ∀ s ∈ Icc 0 Δ, (γ s, p) ∈ Ω ∧ HasDerivWithinAt γ (F (γ s, p)) (Icc 0 Δ) s) :
    (Δ, x, p) ∈ parametricFlowDomain F hΩ ∧
      ∀ s ∈ Icc 0 Δ, γ s = parametricFlow F hΩ s x p := by
  classical
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  have hxΩ : (x, p) ∈ Ω := by simpa [hγ0] using (hγ 0 ⟨le_rfl, hΔ⟩).1
  let x₀M : M := ⟨(x, p), hxΩ⟩
  let J : Set ℝ := maximalIntegralCurveInterval (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) x₀M
  let γmax : ℝ → M := maximalIntegralCurve (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) x₀M
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hγmax0 : γmax 0 = x₀M := maximalIntegralCurve_zero
  have hγmax_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E × P)) γmax (parametricAugField F hΩ) J :=
    isMIntegralCurveOn_maximalIntegralCurve (I := 𝓘(ℝ, E × P)) hvM (x := x₀M)
  let γM : ℝ → M := fun s ↦ if h : (γ s, p) ∈ Ω then ⟨(γ s, p), h⟩ else x₀M
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E × P)) γM (parametricAugField F hΩ) (Icc 0 Δ) :=
    isMIntegralCurveOn_lift_augField hΩ (fun s hs ↦ (hγ s hs).1)
      (fun s hs ↦ (hγ s hs).2) hxΩ
  have hγM0 : γM 0 = x₀M := by
    apply Subtype.ext
    dsimp only [γM, x₀M]
    rw [dite_eq_left (by rwa [hγ0])]
    exact Prod.ext hγ0 rfl
  have hagree : EqOn γM γmax (J ∩ Icc 0 Δ) :=
    (hγM_ic.mono inter_subset_right).eqOn_of_isPreconnected
      (hγmax_ic.mono inter_subset_left) (hJ_ord.inter ordConnected_Icc).isPreconnected
      ⟨h0J, ⟨le_rfl, hΔ⟩⟩
      (fun _ _ ↦ hvM.contMDiffAt) (hγM0.trans hγmax0.symm)
  have hΔJ : Δ ∈ J := by
    by_contra hΔ_not
    have hbdd : BddAbove J := by
      by_contra hunb
      obtain ⟨s, hs, hΔs⟩ := not_bddAbove_iff.mp hunb Δ
      exact hΔ_not (hJ_ord.out h0J hs ⟨hΔ, hΔs.le⟩)
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨a, ha, hb0, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    have hbΔ : sSup J ≤ Δ := by
      by_contra hgt
      obtain ⟨s, hs, hΔs, -⟩ := hlub.exists_between (not_le.mp hgt)
      exact hΔ_not (hJ_ord.out h0J hs ⟨hΔ, hΔs.le⟩)
    have hcont_γM : Tendsto γM (𝓝[<] (sSup J)) (𝓝 (γM (sSup J))) :=
      (hγM_ic.continuousWithinAt ⟨hb0.le, hbΔ⟩).mono_left <| nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hb0) fun r hr ↦ ⟨hr.1.le, hr.2.le.trans hbΔ⟩)
    have hev : γmax =ᶠ[𝓝[<] (sSup J)] γM := by
      filter_upwards [Ioo_mem_nhdsLT (max_lt (ha.trans hb0) hb0)] with r hr
      exact (hagree ⟨hIoo ⟨(le_max_left a 0).trans_lt hr.1, hr.2⟩,
        ⟨(le_max_right a 0).trans hr.1.le, hr.2.le.trans hbΔ⟩⟩).symm
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hvM hlub (γM (sSup J))
      (hcont_γM.congr' hev.symm).mapClusterPt
  have hIcc_sub : Icc 0 Δ ⊆ J := fun _ hs ↦ hJ_ord.out h0J hΔJ hs
  refine ⟨⟨hxΩ, TauCeti.mem_flowDomain.mpr hΔJ⟩, fun s hs ↦ ?_⟩
  have hval := congrArg (fun z : M ↦ (z : E × P).1) (hagree ⟨hIcc_sub hs, hs⟩)
  dsimp only [γM] at hval
  rw [dite_eq_left (hγ s hs).1] at hval
  rw [parametricFlow_of_mem F hΩ s hxΩ, TauCeti.flowOf_apply]
  exact hval

/-- **Exact solvability characterization of `ODE.parametricTimeDomain`**: for `0 ≤ Δ` and a `C¹`
field `F` on `Ω`, `(x, p) ∈ ODE.parametricTimeDomain F hΩ Δ` iff there exists `γ : ℝ → E` with
`γ 0 = x` staying in `Ω` and solving `γ'(s) = F (γ s, p)` within `[0, Δ]`. -/
theorem mem_parametricTimeDomain_iff_exists_sol {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    (hF : ContDiffOn ℝ 1 F Ω) {Δ : ℝ} (hΔ : 0 ≤ Δ) {x : E} {p : P} :
    (x, p) ∈ parametricTimeDomain F hΩ Δ ↔
      ∃ γ : ℝ → E, γ 0 = x ∧
        ∀ s ∈ Icc 0 Δ, (γ s, p) ∈ Ω ∧ HasDerivWithinAt γ (F (γ s, p)) (Icc 0 Δ) s := by
  constructor
  · intro hmem
    refine ⟨fun s ↦ parametricFlow F hΩ s x p, parametricFlow_zero F hΩ x p, fun s hs ↦ ?_⟩
    have hs_dom := mem_parametricFlowDomain_of_mem_Icc (mem_parametricTimeDomain_iff.mp hmem) hs
    exact ⟨mem_domain_of_mem_parametricFlowDomain hs_dom,
      (hasDerivAt_parametricFlow hF hs_dom).hasDerivWithinAt⟩
  · rintro ⟨γ, hγ0, hγ⟩
    exact mem_parametricTimeDomain_iff.mpr
      (eq_parametricFlow_of_hasDerivWithinAt hF hΔ hγ0 hγ).1

end ParametricFlowSmoothAndUnique

/-! ### 5. Global-in-Time Curves and Globally Lipschitz Specialization -/

section GlobalLipschitz

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A global solution `γ : ℝ → E` of `γ'(s) = F (γ s, p)` staying in `Ω` puts all `t : ℝ` into
`ODE.parametricFlowDomain F hΩ`, and equals `ODE.parametricFlow F hΩ t x p` when `F` is `C¹`. -/
theorem parametricFlow_eq_of_hasDerivAt_univ {F : E × P → E} {Ω : Set (E × P)} {hΩ : IsOpen Ω}
    {x : E} {p : P} {γ : ℝ → E} (hγ0 : γ 0 = x)
    (hγ : ∀ s : ℝ, (γ s, p) ∈ Ω ∧ HasDerivAt γ (F (γ s, p)) s) :
    (∀ t : ℝ, (t, x, p) ∈ parametricFlowDomain F hΩ) ∧
      (ContDiffOn ℝ 1 F Ω → ∀ t : ℝ, parametricFlow F hΩ t x p = γ t) := by
  classical
  have hxΩ : (x, p) ∈ Ω := by simpa [hγ0] using (hγ 0).1
  let M : Opens (E × P) := ⟨Ω, hΩ⟩
  let γM : ℝ → M := fun s ↦ if h : (γ s, p) ∈ Ω then ⟨(γ s, p), h⟩ else ⟨(x, p), hxΩ⟩
  have hγM_ic : IsMIntegralCurve (I := 𝓘(ℝ, E × P)) γM (parametricAugField F hΩ) := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    exact isMIntegralCurveOn_lift_augField hΩ (fun s _ ↦ (hγ s).1)
      (fun s _ ↦ (hγ s).2.hasDerivWithinAt) hxΩ
  have hγM0 : γM 0 = ⟨(x, p), hxΩ⟩ := by
    apply Subtype.ext
    dsimp only [γM]
    rw [dite_eq_left (by rwa [hγ0])]
    exact Prod.ext hγ0 rfl
  have hinter :
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E × P)) (parametricAugField F hΩ) ⟨(x, p), hxΩ⟩ =
        univ :=
    hγM_ic.maximalIntegralCurveInterval_eq_univ hγM0
  refine ⟨fun t ↦ ⟨hxΩ, TauCeti.mem_flowDomain.mpr (hinter ▸ mem_univ t)⟩, fun hF t ↦ ?_⟩
  have hvM := contMDiff_openSubmanifold_augField hΩ (by exact_mod_cast hF)
  rw [parametricFlow_of_mem F hΩ t hxΩ, ← hγM0,
    TauCeti.flowOf_eq_of_isMIntegralCurve (I := 𝓘(ℝ, E × P)) hvM hγM_ic t]
  dsimp only [γM]
  rw [dite_eq_left (hγ t).1]

/-- **Global-in-time parametric flow domain under parameterwise state-Lipschitzness**. -/
theorem parametricFlowDomain_eq_univ_of_lipschitz [CompleteSpace E] {F : E × P → E}
    (hlip : ∀ p : P, ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F (x, p))) :
    parametricFlowDomain F isOpen_univ = Set.univ := by
  refine eq_univ_of_forall fun ⟨t, x, p⟩ ↦ ?_
  obtain ⟨K, hK⟩ := hlip p
  exact (parametricFlow_eq_of_hasDerivAt_univ (Ω := univ) (hΩ := isOpen_univ)
    (globalSolution_zero (fun y ↦ F (y, p)) hK x)
    (fun s ↦ ⟨mem_univ _, hasDerivAt_globalSolution (fun y ↦ F (y, p)) hK x s⟩)).1 t

/-- **Global-in-time slice domain under parameterwise state-Lipschitzness**. -/
theorem parametricTimeDomain_eq_univ_of_lipschitz [CompleteSpace E] {F : E × P → E}
    (hlip : ∀ p : P, ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F (x, p))) (t : ℝ) :
    parametricTimeDomain F isOpen_univ t = Set.univ := by
  ext z; simp [parametricFlowDomain_eq_univ_of_lipschitz hlip]

/-- **Global joint `C^r` smoothness** (`1 ≤ r`) for globally state-Lipschitz `C^r` fields. -/
theorem contDiff_parametricFlow_of_lipschitz [CompleteSpace E] [CompleteSpace P] {r : ℕ∞}
    (hr : 1 ≤ r) {F : E × P → E} (hF : ContDiff ℝ r F)
    (hlip : ∀ p : P, ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F (x, p))) :
    ContDiff ℝ r (fun q : ℝ × E × P ↦ parametricFlow F isOpen_univ q.1 q.2.1 q.2.2) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_parametricFlow hr hF.contDiffOn).mono
    (by rw [parametricFlowDomain_eq_univ_of_lipschitz hlip])

/-- **Global fixed-time `C^r` smoothness** (`1 ≤ r`) for globally state-Lipschitz `C^r` fields. -/
theorem contDiff_parametricFlow_eval_of_lipschitz [CompleteSpace E] [CompleteSpace P] {r : ℕ∞}
    (hr : 1 ≤ r) {F : E × P → E} (hF : ContDiff ℝ r F)
    (hlip : ∀ p : P, ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ F (x, p))) (t : ℝ) :
    ContDiff ℝ r (fun z : E × P ↦ parametricFlow F isOpen_univ t z.1 z.2) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_parametricFlow_eval_subset hr hF.contDiffOn
    (by rw [parametricTimeDomain_eq_univ_of_lipschitz hlip t])

end GlobalLipschitz

/-! ### 6. Fixed-Step Numerical One-Step Maps (Euler and Classical RK4) -/

section OneStepMaps

section AlgebraicOneStep

variable {E P : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of the explicit Euler method for `x' = F (x, p)` with step size `h`. -/
@[expose]
def eulerStep (F : E × P → E) (h : ℝ) (z : E × P) : E :=
  z.1 + h • F z

/-- Defining equality for `ODE.eulerStep`. -/
theorem eulerStep_def (F : E × P → E) (h : ℝ) :
    eulerStep F h = fun z ↦ z.1 + h • F z := rfl

/-- Pointwise evaluation of `ODE.eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply (F : E × P → E) (h : ℝ) (z : E × P) :
    eulerStep F h z = z.1 + h • F z := rfl

/-- At step size `h = 0`, `ODE.eulerStep` returns the state coordinate `z.1`. -/
@[grind =]
theorem eulerStep_zero (F : E × P → E) (z : E × P) :
    eulerStep F 0 z = z.1 := by
  simp [eulerStep_apply]

private def rk4Pt2 (F : E × P → E) (h : ℝ) (z : E × P) : E × P :=
  (z.1 + (h / 2) • F z, z.2)

private def rk4Pt3 (F : E × P → E) (h : ℝ) (z : E × P) : E × P :=
  (z.1 + (h / 2) • F (rk4Pt2 F h z), z.2)

private def rk4Pt4 (F : E × P → E) (h : ℝ) (z : E × P) : E × P :=
  (z.1 + h • F (rk4Pt3 F h z), z.2)

/-- Domain of definition of the classical 4-stage Runge–Kutta step `ODE.rk4Step F h` on `Ω`:
points `z = (x, p) ∈ Ω` for which all four stage evaluation points lie in `Ω`. -/
@[expose]
def rk4Domain (F : E × P → E) (Ω : Set (E × P)) (h : ℝ) : Set (E × P) :=
  {z | z ∈ Ω ∧
    (z.1 + (h / 2) • F z, z.2) ∈ Ω ∧
    (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2) ∈ Ω ∧
    (z.1 + h • F (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2), z.2) ∈ Ω}

/-- Defining equality for `ODE.rk4Domain`. -/
theorem rk4Domain_def (F : E × P → E) (Ω : Set (E × P)) (h : ℝ) :
    rk4Domain F Ω h = {z | z ∈ Ω ∧
      (z.1 + (h / 2) • F z, z.2) ∈ Ω ∧
      (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2) ∈ Ω ∧
      (z.1 + h • F (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2), z.2) ∈ Ω} := rfl

/-- Membership characterization for `ODE.rk4Domain`. -/
@[simp, grind =]
theorem mem_rk4Domain_iff {F : E × P → E} {Ω : Set (E × P)} {h : ℝ} {z : E × P} :
    z ∈ rk4Domain F Ω h ↔ z ∈ Ω ∧
      (z.1 + (h / 2) • F z, z.2) ∈ Ω ∧
      (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2) ∈ Ω ∧
      (z.1 + h • F (z.1 + (h / 2) • F (z.1 + (h / 2) • F z, z.2), z.2), z.2) ∈ Ω :=
  Iff.rfl

/-- `ODE.rk4Domain F Ω h` is always a subset of `Ω`. -/
theorem rk4Domain_subset (F : E × P → E) (Ω : Set (E × P)) (h : ℝ) :
    rk4Domain F Ω h ⊆ Ω := fun _ hz ↦ hz.1

/-- On `Set.univ`, `ODE.rk4Domain F Set.univ h = Set.univ`. -/
@[simp]
theorem rk4Domain_univ (F : E × P → E) (h : ℝ) :
    rk4Domain F univ h = univ := by
  ext z; simp

/-- At step size `h = 0`, `ODE.rk4Domain F Ω 0 = Ω`. -/
@[simp]
theorem rk4Domain_zero (F : E × P → E) (Ω : Set (E × P)) :
    rk4Domain F Ω 0 = Ω := by
  ext z; simp [zero_div, zero_smul, add_zero]

/-- One step of the classical 4-stage Runge–Kutta method (RK4) for `x' = F (x, p)` with step
size `h` at `z = (x, p)`. -/
@[expose]
def rk4Step (F : E × P → E) (h : ℝ) (z : E × P) : E :=
  let k₁ := F z
  let k₂ := F (z.1 + (h / 2) • k₁, z.2)
  let k₃ := F (z.1 + (h / 2) • k₂, z.2)
  let k₄ := F (z.1 + h • k₃, z.2)
  z.1 + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- Defining equality for `ODE.rk4Step`. -/
theorem rk4Step_def (F : E × P → E) (h : ℝ) :
    rk4Step F h = fun z ↦
      let k₁ := F z
      let k₂ := F (z.1 + (h / 2) • k₁, z.2)
      let k₃ := F (z.1 + (h / 2) • k₂, z.2)
      let k₄ := F (z.1 + h • k₃, z.2)
      z.1 + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := rfl

/-- Pointwise evaluation of `ODE.rk4Step`. -/
@[simp, grind =]
theorem rk4Step_apply (F : E × P → E) (h : ℝ) (z : E × P) :
    rk4Step F h z =
      let k₁ := F z
      let k₂ := F (z.1 + (h / 2) • k₁, z.2)
      let k₃ := F (z.1 + (h / 2) • k₂, z.2)
      let k₄ := F (z.1 + h • k₃, z.2)
      z.1 + (h / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := rfl

/-- At step size `h = 0`, `ODE.rk4Step` leaves the state coordinate `z.1` unchanged. -/
@[grind =]
theorem rk4Step_zero (F : E × P → E) (z : E × P) :
    rk4Step F 0 z = z.1 := by
  simp [rk4Step_apply]

/-- At an equilibrium `F z = 0`, `ODE.rk4Step` leaves the state coordinate `z.1` unchanged. -/
theorem rk4Step_eq_self_of_zero {F : E × P → E} {z : E × P} (hz : F z = 0) (h : ℝ) :
    rk4Step F h z = z.1 := by
  simp [rk4Step_apply, hz]

end AlgebraicOneStep

section TopologicalOneStep

variable {E P : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [TopologicalSpace P]

/-- Continuity of `ODE.eulerStep F h` on any set where `F` is continuous. -/
theorem continuousOn_eulerStep {F : E × P → E} {Ω : Set (E × P)}
    (hF : ContinuousOn F Ω) (h : ℝ) :
    ContinuousOn (eulerStep F h) Ω :=
  continuousOn_fst.add (continuousOn_const.smul hF)

/-- **Openness of the RK4 domain**: if `Ω ⊆ E × P` is open and `F` is continuous on `Ω`, then
`ODE.rk4Domain F Ω h` is open. -/
theorem isOpen_rk4Domain {F : E × P → E} {Ω : Set (E × P)} (hΩ : IsOpen Ω)
    (hF : ContinuousOn F Ω) (h : ℝ) :
    IsOpen (rk4Domain F Ω h) := by
  let S₂ : Set (E × P) := Ω ∩ (rk4Pt2 F h) ⁻¹' Ω
  let S₃ : Set (E × P) := S₂ ∩ (rk4Pt3 F h) ⁻¹' Ω
  let S₄ : Set (E × P) := S₃ ∩ (rk4Pt4 F h) ⁻¹' Ω
  have hS₄_eq : S₄ = rk4Domain F Ω h := by
    ext z; simp [S₄, S₃, S₂, rk4Pt2, rk4Pt3, rk4Pt4, and_assoc]
  have hg₂ : ContinuousOn (rk4Pt2 F h) Ω :=
    (continuousOn_fst.add (continuousOn_const.smul hF)).prodMk continuousOn_snd
  have hS₂_open : IsOpen S₂ := hg₂.isOpen_inter_preimage hΩ hΩ
  have hF₂ : ContinuousOn (fun z ↦ F (rk4Pt2 F h z)) S₂ :=
    hF.comp (hg₂.mono inter_subset_left) fun _ hz ↦ hz.2
  have hg₃ : ContinuousOn (rk4Pt3 F h) S₂ :=
    (continuousOn_fst.add (continuousOn_const.smul hF₂)).prodMk continuousOn_snd
  have hS₃_open : IsOpen S₃ := hg₃.isOpen_inter_preimage hS₂_open hΩ
  have hF₃ : ContinuousOn (fun z ↦ F (rk4Pt3 F h z)) S₃ :=
    hF.comp (hg₃.mono inter_subset_left) fun _ hz ↦ hz.2
  have hg₄ : ContinuousOn (rk4Pt4 F h) S₃ :=
    (continuousOn_fst.add (continuousOn_const.smul hF₃)).prodMk continuousOn_snd
  rw [← hS₄_eq]
  exact hg₄.isOpen_inter_preimage hS₃_open hΩ

end TopologicalOneStep

section SmoothOneStep

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `C^r` smoothness of `ODE.eulerStep F h` on any set where `F` is `C^r`. -/
theorem contDiffOn_eulerStep {r : ℕ∞ω} {F : E × P → E} {Ω : Set (E × P)}
    (hF : ContDiffOn ℝ r F Ω) (h : ℝ) :
    ContDiffOn ℝ r (eulerStep F h) Ω :=
  contDiffOn_fst.add (contDiffOn_const.smul hF)

/-- **`C^r` smoothness of the classical RK4 step**: if `ContDiffOn ℝ r F Ω`, then
`ODE.rk4Step F h` is `C^r` on `ODE.rk4Domain F Ω h`. -/
theorem contDiffOn_rk4Step {r : ℕ∞ω} {F : E × P → E} {Ω : Set (E × P)}
    (hF : ContDiffOn ℝ r F Ω) (h : ℝ) :
    ContDiffOn ℝ r (rk4Step F h) (rk4Domain F Ω h) := by
  let S := rk4Domain F Ω h
  have hk₁ : ContDiffOn ℝ r F S := hF.mono (rk4Domain_subset F Ω h)
  have hg₂ : ContDiffOn ℝ r (rk4Pt2 F h) S :=
    (contDiffOn_fst.add (contDiffOn_const.smul hk₁)).prodMk contDiffOn_snd
  have hk₂ : ContDiffOn ℝ r (fun z ↦ F (rk4Pt2 F h z)) S := hF.comp hg₂ fun _ hz ↦ hz.2.1
  have hg₃ : ContDiffOn ℝ r (rk4Pt3 F h) S :=
    (contDiffOn_fst.add (contDiffOn_const.smul hk₂)).prodMk contDiffOn_snd
  have hk₃ : ContDiffOn ℝ r (fun z ↦ F (rk4Pt3 F h z)) S := hF.comp hg₃ fun _ hz ↦ hz.2.2.1
  have hg₄ : ContDiffOn ℝ r (rk4Pt4 F h) S :=
    (contDiffOn_fst.add (contDiffOn_const.smul hk₃)).prodMk contDiffOn_snd
  have hk₄ : ContDiffOn ℝ r (fun z ↦ F (rk4Pt4 F h z)) S := hF.comp hg₄ fun _ hz ↦ hz.2.2.2
  exact contDiffOn_fst.add
    (contDiffOn_const.smul (((hk₁.add (contDiffOn_const.smul hk₂)).add
      (contDiffOn_const.smul hk₃)).add hk₄))

end SmoothOneStep

end OneStepMaps

/-! ### 7. Concrete Examples -/

section Witnesses

/-- Linear scalar parametric vector field `F (x, u) = a * x + u` on `ℝ × ℝ`. -/
@[expose]
def linearParamField (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  a * z.1 + z.2

/-- Defining equality for `ODE.linearParamField`. -/
theorem linearParamField_def (a : ℝ) :
    linearParamField a = fun z : ℝ × ℝ ↦ a * z.1 + z.2 := rfl

/-- Pointwise evaluation of `ODE.linearParamField`. -/
@[simp, grind =]
theorem linearParamField_apply (a : ℝ) (z : ℝ × ℝ) :
    linearParamField a z = a * z.1 + z.2 := rfl

private lemma lipschitzWith_linearParamField (a u : ℝ) :
    LipschitzWith ‖a‖₊ (fun x : ℝ ↦ linearParamField a (x, u)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [linearParamField_apply, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
  exact le_of_eq (by rw [show a * x + u - (a * y + u) = a * (x - y) by ring, abs_mul])

private lemma contDiff_linearParamField (a : ℝ) :
    ContDiff ℝ ∞ (linearParamField a) :=
  (contDiff_const.mul contDiff_fst).add contDiff_snd

/-- For `F (x, u) = a * x + u` on `ℝ × ℝ`, the fixed-time domain
`ODE.parametricTimeDomain (linearParamField a) isOpen_univ t` equals `Set.univ` for all `t`. -/
theorem parametricTimeDomain_linearParamField (a t : ℝ) :
    parametricTimeDomain (linearParamField a) isOpen_univ t = Set.univ :=
  parametricTimeDomain_eq_univ_of_lipschitz (fun u ↦ ⟨‖a‖₊, lipschitzWith_linearParamField a u⟩) t

/-- For `F (x, u) = a * x + u`, the time-`t` flow map is `C^∞` on all of `ℝ × ℝ`. -/
theorem contDiff_parametricFlow_linearParamField (a t : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
      parametricFlow (linearParamField a) isOpen_univ t z.1 z.2) :=
  contDiff_parametricFlow_eval_of_lipschitz le_top (contDiff_linearParamField a)
    (fun u ↦ ⟨‖a‖₊, lipschitzWith_linearParamField a u⟩) t

/-- Closed-form parametric flow for `x' = a * x + u` when `a ≠ 0`:
`x * exp (a * t) + (u / a) * (exp (a * t) - 1)`. -/
theorem parametricFlow_linearParamField_of_ne_zero {a : ℝ} (ha : a ≠ 0) (t x u : ℝ) :
    parametricFlow (linearParamField a) isOpen_univ t x u =
      x * Real.exp (a * t) + (u / a) * (Real.exp (a * t) - 1) := by
  let γ : ℝ → ℝ := fun s ↦ x * Real.exp (a * s) + (u / a) * (Real.exp (a * s) - 1)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (linearParamField a (γ s, u)) s := fun s ↦ by
    have he : HasDerivAt (fun τ ↦ Real.exp (a * τ)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    have hd : HasDerivAt γ (x * (Real.exp (a * s) * a) + (u / a) * (Real.exp (a * s) * a)) s :=
      (he.const_mul x).add ((he.sub_const 1).const_mul (u / a))
    refine hd.congr_deriv ?_
    simp only [γ, linearParamField_apply]
    field_simp
    ring
  exact (parametricFlow_eq_of_hasDerivAt_univ hγ0
    (fun s ↦ ⟨mem_univ _, hγ_deriv s⟩)).2
    (((contDiff_linearParamField a).of_le (by simp)).contDiffOn) t

/-- Closed-form parametric flow for `x' = u` (`a = 0`): `x + t * u`. -/
theorem parametricFlow_linearParamField_zero (t x u : ℝ) :
    parametricFlow (linearParamField 0) isOpen_univ t x u = x + t * u := by
  let γ : ℝ → ℝ := fun s ↦ x + s * u
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (linearParamField 0 (γ s, u)) s := fun s ↦ by
    have hd : HasDerivAt γ u s := by
      have h1 := ((hasDerivAt_id' s).mul_const u).const_add x
      simpa only [one_mul] using h1
    refine hd.congr_deriv ?_
    simp [γ]
  exact (parametricFlow_eq_of_hasDerivAt_univ hγ0
    (fun s ↦ ⟨mem_univ _, hγ_deriv s⟩)).2
    (((contDiff_linearParamField 0).of_le (by simp)).contDiffOn) t

/-- Quadratic scalar parametric vector field `F (x, u) = x ^ 2` on `ℝ × ℝ`. -/
@[expose]
def sqParamField (z : ℝ × ℝ) : ℝ := z.1 ^ 2

/-- Defining equality for `ODE.sqParamField`. -/
theorem sqParamField_def : sqParamField = fun z : ℝ × ℝ ↦ z.1 ^ 2 := rfl

/-- Pointwise evaluation of `ODE.sqParamField`. -/
@[simp, grind =]
theorem sqParamField_apply (z : ℝ × ℝ) : sqParamField z = z.1 ^ 2 := rfl

private lemma contDiff_sqParamField : ContDiff ℝ 1 sqParamField := contDiff_fst.pow 2

private lemma parametricFlow_sqParamField_of_mul_lt_one {T x u : ℝ} (hT : 0 ≤ T)
    (hxT : T * x < 1) :
    (T, x, u) ∈ parametricFlowDomain sqParamField isOpen_univ ∧
      ∀ s ∈ Icc 0 T, parametricFlow sqParamField isOpen_univ s x u = x / (1 - s * x) := by
  let γ : ℝ → ℝ := fun s ↦ x / (1 - s * x)
  have hden_pos : ∀ s ∈ Icc 0 T, 0 < 1 - s * x := fun s hs ↦ by
    rcases le_or_gt x 0 with hx0 | hx0
    · linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hx0]
    · linarith [mul_le_mul_of_nonneg_right hs.2 hx0.le]
  have hγ_sol : ∀ s ∈ Icc 0 T,
      (γ s, u) ∈ (univ : Set (ℝ × ℝ)) ∧
        HasDerivWithinAt γ (sqParamField (γ s, u)) (Icc 0 T) s := by
    intro s hs
    have hne : 1 - s * x ≠ 0 := (hden_pos s hs).ne'
    have hden_d : HasDerivAt (fun τ ↦ 1 - τ * x) (-x) s := by
      simpa using ((hasDerivAt_id' s).mul_const x).const_sub 1
    have hγ_d' : HasDerivAt (fun τ ↦ x * (1 - τ * x)⁻¹) (x * (-(-x) / (1 - s * x) ^ 2)) s :=
      (hden_d.inv hne).const_mul x
    have hγ_d : HasDerivAt γ (x * (-(-x) / (1 - s * x) ^ 2)) s := by
      simpa only [γ, div_eq_mul_inv] using hγ_d'
    refine ⟨mem_univ _, (hγ_d.congr_deriv ?_).hasDerivWithinAt⟩
    simp only [γ, sqParamField_apply]
    field_simp [hne]
  have hγ0 : γ 0 = x := by simp [γ]
  obtain ⟨hmem, heq⟩ := eq_parametricFlow_of_hasDerivWithinAt (x := x)
    contDiff_sqParamField.contDiffOn hT hγ0 hγ_sol
  exact ⟨hmem, fun s hs ↦ (heq s hs).symm⟩

/-- Finite-time escape for `F (x, u) = x ^ 2` on `ℝ × ℝ`:
`(x, u) ∈ ODE.parametricTimeDomain sqParamField isOpen_univ 1 ↔ x < 1`. -/
theorem mem_parametricTimeDomain_sqParamField_one_iff (x u : ℝ) :
    (x, u) ∈ parametricTimeDomain sqParamField isOpen_univ 1 ↔ x < 1 := by
  constructor
  · intro hx_mem
    by_contra hnot
    have hx_ge : 1 ≤ x := not_lt.mp hnot
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge
    let t₀ : ℝ := 1 / x
    have ht₀_pos : 0 < t₀ := one_div_pos.mpr hx_pos
    have ht₀_dom : (t₀, x, u) ∈ parametricFlowDomain sqParamField isOpen_univ :=
      mem_parametricFlowDomain_of_mem_Icc (mem_parametricTimeDomain_iff.mp hx_mem)
        ⟨ht₀_pos.le, div_le_one hx_pos |>.mpr hx_ge⟩
    have hcont : Tendsto (fun τ ↦ parametricFlow sqParamField isOpen_univ τ x u)
        (𝓝[<] t₀) (𝓝 (parametricFlow sqParamField isOpen_univ t₀ x u)) :=
      (hasDerivAt_parametricFlow contDiff_sqParamField.contDiffOn
        ht₀_dom).continuousAt.continuousWithinAt
    have hmul_lt : ∀ {τ : ℝ}, τ < t₀ → τ * x < 1 := fun {τ} hτ ↦ by
      calc τ * x < t₀ * x := mul_lt_mul_of_pos_right hτ hx_pos
        _ = 1 := one_div_mul_cancel hx_pos.ne'
    have hev : (fun τ ↦ parametricFlow sqParamField isOpen_univ τ x u) =ᶠ[𝓝[<] t₀]
        (fun τ ↦ x / (1 - τ * x)) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ
      exact (parametricFlow_sqParamField_of_mul_lt_one hτ.1.le (hmul_lt hτ.2)).2 τ
        ⟨hτ.1.le, le_rfl⟩
    have hten_den : Tendsto (fun τ ↦ 1 - τ * x) (𝓝[<] t₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hsub : Tendsto (fun τ : ℝ ↦ 1 - τ * x) (𝓝[<] t₀) (𝓝 (1 - t₀ * x)) :=
          tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const x)
        have hval : 1 - t₀ * x = 0 := by
          dsimp [t₀]
          rw [one_div_mul_cancel hx_pos.ne', sub_self]
        rwa [hval] at hsub
      · filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < t₀)
        exact sub_pos.mpr (hmul_lt hτ)
    have hten_flow : Tendsto (fun τ ↦ parametricFlow sqParamField isOpen_univ τ x u)
        (𝓝[<] t₀) atTop := by
      refine (Filter.Tendsto.const_mul_atTop hx_pos
        (tendsto_inv_nhdsGT_zero.comp hten_den)).congr' ?_
      filter_upwards [hev] with τ hτ
      simp only [Function.comp_apply, hτ, div_eq_mul_inv]
    exact not_tendsto_nhds_of_tendsto_atTop hten_flow _ hcont
  · intro hx_lt
    exact mem_parametricTimeDomain_iff.mpr
      (parametricFlow_sqParamField_of_mul_lt_one zero_le_one (by simpa using hx_lt)).1

/-- **Finite-time escape witness (non-membership at `(1, 0)`)**:
`(1, 0) ∉ ODE.parametricTimeDomain sqParamField isOpen_univ 1`. -/
theorem notMem_parametricTimeDomain_sqParamField_one :
    ((1 : ℝ), (0 : ℝ)) ∉ parametricTimeDomain sqParamField isOpen_univ 1 := by
  rw [mem_parametricTimeDomain_sqParamField_one_iff]
  exact lt_irrefl 1

/-- **Finite-time escape witness (membership at `(0, 0)`)**:
`(0, 0) ∈ ODE.parametricTimeDomain sqParamField isOpen_univ 1`. -/
theorem mem_parametricTimeDomain_sqParamField_zero :
    ((0 : ℝ), (0 : ℝ)) ∈ parametricTimeDomain sqParamField isOpen_univ 1 := by
  rw [mem_parametricTimeDomain_sqParamField_one_iff]
  exact zero_lt_one

/-- Closed-form evaluation of `ODE.parametricFlow sqParamField isOpen_univ 1 x u` for `x < 1`. -/
theorem parametricFlow_sqParamField_one {x : ℝ} (hx : x < 1) (u : ℝ) :
    parametricFlow sqParamField isOpen_univ 1 x u = x / (1 - x) := by
  simpa using (parametricFlow_sqParamField_of_mul_lt_one zero_le_one
    (by simpa using hx)).2 1 ⟨zero_le_one, le_rfl⟩

/-- The origin `x = 0` is an equilibrium of `ODE.sqParamField` for all `u` and `t`. -/
theorem parametricFlow_sqParamField_zero (t u : ℝ) :
    parametricFlow sqParamField isOpen_univ t 0 u = 0 :=
  (parametricFlow_eq_of_hasDerivAt_univ (Ω := univ) (hΩ := isOpen_univ) (γ := fun _ ↦ 0) rfl
    (fun s ↦ ⟨mem_univ _, by simpa using hasDerivAt_const s (0 : ℝ)⟩)).2
      contDiff_sqParamField.contDiffOn t

end Witnesses

end ODE
