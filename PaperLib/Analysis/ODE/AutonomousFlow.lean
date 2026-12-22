module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Autonomous ODE Flows, Compact Trapping, Local Exponential Stability, and Global Peano Continuation

This module develops reusable autonomous ordinary differential equation theory on real Banach,
inner-product, and proper normed spaces:

1. **Open-domain `C¹` maximal solutions, uniqueness, and compact trapping**: bridging a `C¹`
   vector field `v : E → E` on an open set `U ⊆ E` to a `C¹` tangent vector field on the
   boundaryless open submanifold `TopologicalSpace.Opens.mk U hU` and reusing `TauCeti`'s
   `maximalIntegralCurve` and `IsMIntegralCurveOn.eqOn_of_isPreconnected` APIs, we prove
   maximal existence with uniqueness and finite-endpoint compact escape
   (`ODE.exists_maximalSolutionOn_open`), forward uniqueness on `[0, ∞)`
   (`ODE.eqOn_Ici_of_contDiffOn_open`), global forward existence and uniqueness under a priori
   compact trapping (`ODE.existsUnique_globalForward_of_compactTrapping`), and the Lyapunov
   sublevel-set trapping corollary (`ODE.existsUnique_globalForward_of_lyapunov_compactSublevel`).
2. **Local exponential stability near an equilibrium**: on a real inner product space `H`, if
   `v x̄ = 0`, `HasFDerivAt v A x̄`, and `⟪A h, h⟫_ℝ ≤ -c * ‖h‖ ^ 2` (`c > 0`) on a subspace
   `V : Submodule ℝ H`, then every forward solution remaining in `x̄ + V` and starting
   sufficiently close to `x̄` decays exponentially with rate `c / 2`
   (`ODE.expConv_of_hasFDerivAt_negDef_of_solution`), even when `v` is only continuous away from
   `x̄`. Combining this with compact trapping yields local existence, uniqueness, and exponential
   convergence for `C¹` vector fields tangent to a closed subspace `V`
   (`ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef`).
3. **Global Peano forward continuation for continuous (`C⁰`) vector fields**: on a proper real
   normed space `E`, if `v : E → E` is continuous, `W : E → ℝ` is a Fréchet-differentiable
   Lyapunov function (`W' x (v x) ≤ 0`), `φ : E →L[ℝ] ℝ` is a conserved linear functional
   (`φ (v x) = 0`), and the sublevel slice `{x | φ x = φ x₀ ∧ W x ≤ W x₀}` is compact, then
   iterated Cauchy–Peano local existence and gluing produce a global forward solution on `[0, ∞)`
   (`ODE.exists_globalForward_of_continuous_lyapunov`).
4. **Scalar ODE barrier comparison**: nonstrict and strict barrier comparison lemmas on `[0, T)`
   and `[0, ∞)` (`ODE.le_of_hasDerivWithinAt_nonpos_of_gt`,
   `ODE.lt_of_hasDerivWithinAt_neg_of_ge`, `ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici`,
   `ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici`).
5. **Nontrivial active and sharpness witnesses**: global exponential contraction for `v(x) = -x`
   on `ℝ` (`ODE.exists_globalForward_neg_id_witness`) and finite-time blowup for `v(x) = x ^ 2`
   at `x₀ = 1` (`ODE.not_exists_globalForward_sq_one_witness`), showing compact trapping is
   essential.

## Main declarations

- `ODE.exists_maximalSolutionOn_open`: maximal open-interval solution of a `C¹` autonomous ODE on
  an open subset of a real Banach space, with uniqueness and compact escape at finite right
  endpoints.
- `ODE.eqOn_Ici_of_contDiffOn_open`: forward uniqueness on `[0, ∞)` for `C¹` autonomous ODEs on
  an open subset of a real normed space.
- `ODE.existsUnique_globalForward_of_compactTrapping`: global forward existence and uniqueness on
  `[0, ∞)` from a priori confinement to a compact subset `K ⊆ U`.
- `ODE.existsUnique_globalForward_of_lyapunov_compactSublevel`: global forward existence and
  uniqueness from a Fréchet-differentiable Lyapunov function and invariant linear constraint with
  compact sublevel slice.
- `ODE.expConv_of_hasFDerivAt_negDef_of_solution`: local exponential convergence toward a
  linearly dissipative equilibrium along any forward solution in an invariant subspace.
- `ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef`: local existence, uniqueness,
  and exponential convergence near an equilibrium of a `C¹` vector field tangent to a closed
  subspace.
- `ODE.exists_globalForward_of_continuous_lyapunov`: global forward Peano existence on `[0, ∞)`
  for a continuous vector field on a proper normed space with a compact Lyapunov sublevel slice.
- `ODE.le_of_hasDerivWithinAt_nonpos_of_gt`, `ODE.lt_of_hasDerivWithinAt_neg_of_ge`,
  `ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici`, `ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici`:
  scalar right-derivative barrier comparison lemmas.
- `ODE.exists_globalForward_neg_id_witness`, `ODE.not_exists_globalForward_sq_one_witness`:
  nontrivial positive and blowup sharpness witnesses on `ℝ`.

## References

* Prashant Bansode, Aniket Deshpande, Navdeep Singh, *A Graph-Theoretic Analysis of Distributed
  Replicator Dynamic*, arXiv:1806.07369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Manifold Metric Real Set TopologicalSpace
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Open-Domain `C¹` Maximal Solutions, Uniqueness, and Compact Trapping -/

section OpenDomainMaximal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open subset `U ⊆ E` regarded as an open submanifold `M = ⟨U, hU⟩`, a `C¹` vector field
`v : E → E` on `U` restricts to a `C¹` manifold vector field on `M`. -/
private theorem contMDiff_openSubmanifold_vectorField {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) :
    let M : Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
    CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro M vM x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hv_at : ContDiffAt ℝ 1 v (x : E) := hv.contDiffAt (hU.mem_nhds x.property)
  have hcoord :
      (fun y : M ↦
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, vM y⟩).2) =ᶠ[𝓝 x]
      (fun y : M ↦ v (y : E)) := by
    have htriv_open :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, E)) (U := M) x] with y hy hsymm
    have hproj :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x ⟨y, vM y⟩).2 =
          (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt
            ℝ y (vM y) :=
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy (vM y)).symm
    rw [hproj]
    let z : E :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt ℝ y (vM y)
    have hz1 :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z = vM y :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL_continuousLinearMapAt
        hy (vM y)
    have hz2 :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z :=
      hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hv_mdiff : CMDiffAt 1 (fun y : M ↦ v (y : E)) x :=
    hv_at.contMDiffAt.comp x (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := M) x)
  exact hv_mdiff.congr_of_eventuallyEq hcoord

/-- An integral curve on the open submanifold `M = ⟨U, hU⟩` pushes forward via `Subtype.val` to an
ordinary solution of `γ' = v ∘ γ` in `E`. -/
private theorem hasDerivWithinAt_val_of_isMIntegralCurveOn {U : Set E} (hU : IsOpen U) {v : E → E}
    {s : Set ℝ} {γM : ℝ → (⟨U, hU⟩ : Opens E)}
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM
      (fun x : (⟨U, hU⟩ : Opens E) ↦ (v x.val : TangentSpace 𝓘(ℝ, E) x)) s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ (γM r : E)) (v (γM t : E)) s t := by
  let M : Opens E := ⟨U, hU⟩
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (Subtype.val ∘ γM)
      (fun x : E ↦ (v x : TangentSpace 𝓘(ℝ, E) x)) s :=
    hγ.map_of_mfderiv_eq (f := (Subtype.val : M → E))
      (fun r _ ↦ (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := M)).mdifferentiableAt one_ne_zero)
      (fun r _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, E)) (γM r) (v (γM r : E)))
  exact (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) t ht

/-- A curve `γ : ℝ → E` staying in an open set `U` and solving `HasDerivWithinAt γ (v (γ t)) s t`
lifts to a manifold integral curve on the open submanifold `M = ⟨U, hU⟩`. -/
private theorem isMIntegralCurveOn_lift_of_hasDerivWithinAt {U : Set E} (hU : IsOpen U)
    {v : E → E} {s : Set ℝ} {γ : ℝ → E} (hmem : ∀ t ∈ s, γ t ∈ U)
    (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (v (γ t)) s t) {x₀ : E} (hx₀ : x₀ ∈ U)
    [DecidablePred (· ∈ U)] :
    let M : Opens E := ⟨U, hU⟩
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM
      (fun x : M ↦ (v x.val : TangentSpace 𝓘(ℝ, E) x)) s := by
  intro M γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : E) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : E) = γ t := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : E)) s t :=
    (hderiv t ht).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq :
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM =ᶠ[𝓝[s] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt E (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds E (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r hr hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγt
  have hderiv_self :
      HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : E))) s t := by
    rw [hγt, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
    exact (hderiv t ht).hasFDerivWithinAt
  have hderiv_chart :
      HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γM t : E))) s t :=
    hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

/-- **Forward uniqueness for `C¹` autonomous ODEs on an open set**: two curves `γ₁, γ₂ : ℝ → E`
staying in an open set `U` on `[0, ∞)` with `γ₁ 0 = γ₂ 0` and solving
`HasDerivWithinAt γᵢ (v (γᵢ t)) (Set.Ici 0) t` for all `t ≥ 0` agree on `[0, ∞)`. -/
theorem eqOn_Ici_of_contDiffOn_open {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {γ₁ γ₂ : ℝ → E}
    (hγ₁ : ∀ t ∈ Ici (0 : ℝ), γ₁ t ∈ U ∧ HasDerivWithinAt γ₁ (v (γ₁ t)) (Ici 0) t)
    (hγ₂ : ∀ t ∈ Ici (0 : ℝ), γ₂ t ∈ U ∧ HasDerivWithinAt γ₂ (v (γ₂ t)) (Ici 0) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) := by
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  let M : Opens E := ⟨U, hU⟩
  let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
  have hvM : CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_vectorField hU hv
  have hx₀ : γ₁ 0 ∈ U := (hγ₁ 0 le_rfl).1
  let γ₁M : ℝ → M := fun t ↦ if h : γ₁ t ∈ U then ⟨γ₁ t, h⟩ else ⟨γ₁ 0, hx₀⟩
  let γ₂M : ℝ → M := fun t ↦ if h : γ₂ t ∈ U then ⟨γ₂ t, h⟩ else ⟨γ₁ 0, hx₀⟩
  have h1 : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ₁M vM (Ici 0) :=
    isMIntegralCurveOn_lift_of_hasDerivWithinAt hU (fun t ht ↦ (hγ₁ t ht).1)
      (fun t ht ↦ (hγ₁ t ht).2) hx₀
  have h2 : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ₂M vM (Ici 0) :=
    isMIntegralCurveOn_lift_of_hasDerivWithinAt hU (fun t ht ↦ (hγ₂ t ht).1)
      (fun t ht ↦ (hγ₂ t ht).2) hx₀
  have h0M : γ₁M 0 = γ₂M 0 := by
    apply Subtype.ext
    dsimp only [γ₁M, γ₂M]
    rw [dite_eq_left hx₀, dite_eq_left (h0 ▸ hx₀)]
    exact h0
  have heqM : EqOn γ₁M γ₂M (Ici 0) :=
    h1.eqOn_of_isPreconnected h2 isPreconnected_Ici le_rfl (fun _ _ ↦ hvM.contMDiffAt) h0M
  intro t ht
  have hval := congrArg Subtype.val (heqM ht)
  dsimp only [γ₁M, γ₂M] at hval
  rwa [dite_eq_left (hγ₁ t ht).1, dite_eq_left (hγ₂ t ht).1] at hval

private lemma subset_maximalIntegralCurveInterval_of_open_ordConnected
    {U : Set E} (hU : IsOpen U) {v : E → E} {x₀ : E} (hx₀ : x₀ ∈ U)
    {I : Set ℝ} {δ : ℝ → E} (hI_open : IsOpen I) (hI_ord : I.OrdConnected)
    (h0I : (0 : ℝ) ∈ I) (hδ0 : δ 0 = x₀)
    (hδ : ∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (v (δ t)) t) :
    let M : Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
    I ⊆ maximalIntegralCurveInterval vM ⟨x₀, hx₀⟩ := by
  classical
  intro M vM t ht
  let x₀M : M := ⟨x₀, hx₀⟩
  let δM : ℝ → M := fun s ↦ if h : δ s ∈ U then ⟨δ s, h⟩ else x₀M
  have hδM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δM vM I :=
    isMIntegralCurveOn_lift_of_hasDerivWithinAt hU (fun s hs ↦ (hδ s hs).1)
      (fun s hs ↦ (hδ s hs).2.hasDerivWithinAt) hx₀
  have hδM0 : δM 0 = x₀M := by
    apply Subtype.ext; dsimp only [δM, x₀M]; rw [dite_eq_left (hδ0 ▸ hx₀)]; exact hδ0
  rcases Metric.isOpen_iff.mp hI_open 0 h0I with ⟨ε₀, hε₀, hball₀⟩
  rcases Metric.isOpen_iff.mp hI_open t ht with ⟨ε₁, hε₁, hball₁⟩
  let a : ℝ := min 0 t - min ε₀ ε₁ / 2
  let b : ℝ := max 0 t + min ε₀ ε₁ / 2
  have hε : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  have ha_mem : a ∈ I := by
    rcases le_total 0 t with h0t | ht0
    · apply hball₀
      rw [Metric.mem_ball, Real.dist_eq]
      have ha_eq : a - 0 = -(min ε₀ ε₁ / 2) := by dsimp only [a]; rw [min_eq_left h0t]; ring
      rw [ha_eq, abs_neg, abs_of_pos (half_pos hε)]; linarith [min_le_left ε₀ ε₁]
    · apply hball₁
      rw [Metric.mem_ball, Real.dist_eq]
      have ha_eq : a - t = -(min ε₀ ε₁ / 2) := by dsimp only [a]; rw [min_eq_right ht0]; ring
      rw [ha_eq, abs_neg, abs_of_pos (half_pos hε)]; linarith [min_le_right ε₀ ε₁]
  have hb_mem : b ∈ I := by
    rcases le_total 0 t with h0t | ht0
    · apply hball₁
      rw [Metric.mem_ball, Real.dist_eq]
      have hb_eq : b - t = min ε₀ ε₁ / 2 := by dsimp only [b]; rw [max_eq_right h0t]; ring
      rw [hb_eq, abs_of_pos (half_pos hε)]; linarith [min_le_right ε₀ ε₁]
    · apply hball₀
      rw [Metric.mem_ball, Real.dist_eq]
      have hb_eq : b - 0 = min ε₀ ε₁ / 2 := by dsimp only [b]; rw [max_eq_left ht0]; ring
      rw [hb_eq, abs_of_pos (half_pos hε)]; linarith [min_le_left ε₀ ε₁]
  have hIoo_sub : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (hI_ord.out ha_mem hb_mem)
  exact (hδM_ic.mono hIoo_sub).subset_maximalIntegralCurveInterval
    ⟨by dsimp only [a]; linarith [min_le_left 0 t], by dsimp only [b]; linarith [le_max_left 0 t]⟩
    hδM0
    ⟨by dsimp only [a]; linarith [min_le_right 0 t], by dsimp only [b]; linarith [le_max_right 0 t]⟩

private lemma Ico_subset_and_eqOn_maximalIntegralCurve [CompleteSpace E] {U : Set E} (hU : IsOpen U)
    {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) {T : ℝ} {δ : ℝ → E}
    (hT : 0 < T) (hδ0 : δ 0 = x₀)
    (hδ : ∀ t ∈ Ico 0 T, δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Ici 0) t) :
    let M : Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
    Ico 0 T ⊆ maximalIntegralCurveInterval vM ⟨x₀, hx₀⟩ ∧
      EqOn δ (fun t ↦ Subtype.val (maximalIntegralCurve vM (⟨x₀, hx₀⟩ : M) t)) (Ico 0 T) := by
  classical
  intro M vM
  let x₀M : M := ⟨x₀, hx₀⟩
  let J : Set ℝ := maximalIntegralCurveInterval vM x₀M
  let γM : ℝ → M := maximalIntegralCurve vM x₀M
  have hvM : CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_vectorField hU hv
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hγM0 : γM 0 = x₀M := maximalIntegralCurve_zero
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  let δM : ℝ → M := fun t ↦ if h : δ t ∈ U then ⟨δ t, h⟩ else x₀M
  have hδM_Ico : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δM vM (Ico 0 T) :=
    isMIntegralCurveOn_lift_of_hasDerivWithinAt hU (fun t ht ↦ (hδ t ht).1)
      (fun t ht ↦ (hδ t ht).2.mono Ico_subset_Ici_self) hx₀
  have hδM0 : δM 0 = x₀M := by
    apply Subtype.ext; dsimp only [δM, x₀M]; rw [dite_eq_left (hδ0 ▸ hx₀)]; exact hδ0
  have hagree_on_inter : EqOn δM γM (J ∩ Ico 0 T) := by
    have hpre : IsPreconnected (J ∩ Ico 0 T) := (hJ_ord.inter ordConnected_Ico).isPreconnected
    exact (hδM_Ico.mono inter_subset_right).eqOn_of_isPreconnected
      (hγM_ic.mono inter_subset_left) hpre ⟨h0J, ⟨le_rfl, hT⟩⟩
      (fun _ _ ↦ hvM.contMDiffAt) (hδM0.trans hγM0.symm)
  have hsub : Ico 0 T ⊆ J := by
    by_contra hnot
    have hbdd : BddAbove J := by
      by_contra hunb
      apply hnot
      intro t ht
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    have hb_lt_T : sSup J < T := by
      by_contra hTle
      apply hnot
      intro t ht
      have htlt : t < sSup J := lt_of_lt_of_le ht.2 (not_lt.mp hTle)
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between htlt
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    obtain ⟨a, ha, hb0, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    have hclust : MapClusterPt (δM (sSup J)) (𝓝[<] (sSup J)) γM := by
      have hcont_δ : Tendsto δM (𝓝[<] (sSup J)) (𝓝 (δM (sSup J))) := by
        have hmem_Ico : sSup J ∈ Ico 0 T := ⟨hb0.le, hb_lt_T⟩
        exact (hδM_Ico.continuousWithinAt hmem_Ico).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hb0)
            fun r hr ↦ ⟨hr.1.le, hr.2.trans hb_lt_T⟩))
      have heq_ev : γM =ᶠ[𝓝[<] (sSup J)] δM := by
        filter_upwards [Ioo_mem_nhdsLT hb0] with r hr
        exact (hagree_on_inter ⟨hIoo ⟨ha.trans hr.1, hr.2⟩, ⟨hr.1.le, hr.2.trans hb_lt_T⟩⟩).symm
      exact (hcont_δ.congr' heq_ev.symm).mapClusterPt
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hvM hlub (δM (sSup J)) hclust
  refine ⟨hsub, fun t ht ↦ ?_⟩
  have hval := congrArg Subtype.val (hagree_on_inter ⟨hsub ht, ht⟩)
  dsimp only [δM] at hval ⊢
  rwa [dite_eq_left (hδ t ht).1] at hval

/-- **Maximal open-interval solution for a `C¹` autonomous ODE on an open subset of a Banach
space**: given open `U ⊆ E`, `ContDiffOn ℝ 1 v U`, and `x₀ ∈ U`, there exist an open interval
`J ∋ 0` and a curve `γ : ℝ → E` with `γ 0 = x₀`, staying in `U` on `J`, solving
`HasDerivAt γ (v (γ t)) t` for all `t ∈ J`, such that:
1. every solution `δ` on any open interval `I ∋ 0` staying in `U` with `δ 0 = x₀` satisfies
   `EqOn δ γ I` and `I ⊆ J`;
2. every forward solution `δ` on `[0, T)` (`T > 0`) staying in `U` with `δ 0 = x₀` satisfies
   `Ico 0 T ⊆ J` and `EqOn δ γ (Ico 0 T)`;
3. if `BddAbove J`, then for every compact `K ⊆ U`, `γ t ∉ K` eventually as `t → (sSup J)⁻`. -/
theorem exists_maximalSolutionOn_open [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ (J : Set ℝ) (γ : ℝ → E),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ γ 0 = x₀ ∧
      (∀ t ∈ J, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t) ∧
      (∀ (I : Set ℝ) (δ : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I) ∧
      (∀ (T : ℝ) (δ : ℝ → E), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T)) ∧
      (BddAbove J → ∀ K : Set E, IsCompact K → K ⊆ U → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K) := by
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  let M : Opens E := ⟨U, hU⟩
  let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
  let x₀M : M := ⟨x₀, hx₀⟩
  have hvM : CMDiff 1 (fun x : M ↦ (⟨x, vM x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_vectorField hU hv
  let J : Set ℝ := maximalIntegralCurveInterval vM x₀M
  let γM : ℝ → M := maximalIntegralCurve vM x₀M
  let γ : ℝ → E := fun t ↦ (γM t : E)
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hγM0 : γM 0 = x₀M := maximalIntegralCurve_zero
  have hγ0 : γ 0 = x₀ := congrArg Subtype.val hγM0
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  have hγ_sol : ∀ t ∈ J, γ t ∈ U ∧ HasDerivAt γ (v (γ t)) t := fun t ht ↦
    ⟨(γM t).property, (hasDerivWithinAt_val_of_isMIntegralCurveOn hU hγM_ic ht).hasDerivAt
      (hJ_open.mem_nhds ht)⟩
  have huniq_open :
      ∀ (I : Set ℝ) (δ : ℝ → E), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → δ 0 = x₀ →
        (∀ t ∈ I, δ t ∈ U ∧ HasDerivAt δ (v (δ t)) t) → I ⊆ J ∧ EqOn δ γ I := by
    intro I δ hI_open hI_ord h0I hδ0 hδ
    let δM : ℝ → M := fun t ↦ if h : δ t ∈ U then ⟨δ t, h⟩ else x₀M
    have hδM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δM vM I :=
      isMIntegralCurveOn_lift_of_hasDerivWithinAt hU (fun t ht ↦ (hδ t ht).1)
        (fun t ht ↦ (hδ t ht).2.hasDerivWithinAt) hx₀
    have hδM0 : δM 0 = x₀M := by
      apply Subtype.ext; dsimp only [δM, x₀M]; rw [dite_eq_left (hδ0 ▸ hx₀)]; exact hδ0
    have hsub : I ⊆ J :=
      subset_maximalIntegralCurveInterval_of_open_ordConnected hU hx₀ hI_open hI_ord h0I hδ0 hδ
    have heqM : EqOn δM γM I :=
      hδM_ic.eqOn_of_isPreconnected (hγM_ic.mono hsub) hI_ord.isPreconnected h0I
        (fun _ _ ↦ hvM.contMDiffAt) (hδM0.trans hγM0.symm)
    refine ⟨hsub, fun t ht ↦ ?_⟩
    have hval := congrArg Subtype.val (heqM ht)
    dsimp only [δM, γ] at hval ⊢
    rwa [dite_eq_left (hδ t ht).1] at hval
  have huniq_Ico :
      ∀ (T : ℝ) (δ : ℝ → E), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        Ico 0 T ⊆ J ∧ EqOn δ γ (Ico 0 T) :=
    fun _ _ hT hδ0 hδ ↦ Ico_subset_and_eqOn_maximalIntegralCurve hU hv hx₀ hT hδ0 hδ
  have hescape :
      BddAbove J → ∀ K : Set E, IsCompact K → K ⊆ U → ∀ᶠ t in 𝓝[<] (sSup J), γ t ∉ K := by
    intro hbdd K hK hKU
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    let KM : Set M := (Subtype.val : M → E) ⁻¹' K
    have hKM : IsCompact KM := by
      have himg : (Subtype.val : M → E) '' KM = K := by
        ext x
        simp only [KM, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hKU hx, hx⟩⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hK)
    filter_upwards [eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub hKM] with t ht
    simpa [KM, γ] using ht
  exact ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq_open, huniq_Ico, hescape⟩

/-- **Global forward existence and uniqueness under a priori compact trapping**: if `v : E → E` is
`C¹` on an open subset `U` of a real Banach space `E`, `x₀ ∈ U`, `K ⊆ U` is compact, and every
forward solution on `[0, T)` (`T > 0`) starting at `x₀` and staying in `U` stays in `K`, then
there exists a unique (on `[0, ∞)`) global forward solution `γ : ℝ → E` with `γ 0 = x₀` such
that for every `t ≥ 0`, `γ t ∈ U`, `γ t ∈ K`, and `HasDerivAt γ (v (γ t)) t`. -/
theorem existsUnique_globalForward_of_compactTrapping [CompleteSpace E] {U K : Set E}
    (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K) :
    ∃ γ : ℝ → E,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ U ∧ γ t ∈ K ∧ HasDerivAt γ (v (γ t)) t) ∧
      ∀ δ : ℝ → E, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    exists_maximalSolutionOn_open hU hv hx₀
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hγ_trap : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K :=
        htrap (sSup J) γ hb_pos hγ0 fun t ht ↦
          ⟨(hγ_sol t (hIco_sub ht)).1, (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) (hescape hbdd K hK hKU)).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · have hmem := hIci_sub ht
    have hK_t : γ t ∈ K :=
      htrap (t + 1) γ (by linarith [show 0 ≤ t from ht]) hγ0
        (fun s hs ↦ ⟨(hγ_sol s (hIci_sub hs.1)).1, (hγ_sol s (hIci_sub hs.1)).2.hasDerivWithinAt⟩)
        t ⟨ht, by linarith⟩
    exact ⟨(hγ_sol t hmem).1, hK_t, (hγ_sol t hmem).2⟩
  · exact eqOn_Ici_of_contDiffOn_open hU hv hδ
      (fun t ht ↦ ⟨(hγ_sol t (hIci_sub ht)).1, (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
      (hδ0.trans hγ0.symm)

/-- **Lyapunov compact-sublevel global forward continuation**: if `v : E → E` is `C¹` on open
`U ⊆ E`, `W : E → ℝ` is Fréchet differentiable on `U` with `W' x (v x) ≤ 0`, `φ : E →L[ℝ] ℝ` is
annihilated by `v` on `U` (`φ (v x) = 0`), and the constrained sublevel slice
`K := {x ∈ U | φ x = φ x₀ ∧ W x ≤ W x₀}` is compact, then there exists a unique global forward
solution `γ` on `[0, ∞)` through `x₀ ∈ U`, staying in `K` for all `t ≥ 0`. -/
theorem existsUnique_globalForward_of_lyapunov_compactSublevel [CompleteSpace E] {U : Set E}
    (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) {W : E → ℝ} {W' : E → E →L[ℝ] ℝ}
    (hW : ∀ x ∈ U, HasFDerivAt W (W' x) x) (hWv : ∀ x ∈ U, W' x (v x) ≤ 0)
    (φ : E →L[ℝ] ℝ) (hφv : ∀ x ∈ U, φ (v x) = 0) {x₀ : E} (hx₀ : x₀ ∈ U)
    (hK : IsCompact {x ∈ U | φ x = φ x₀ ∧ W x ≤ W x₀}) :
    ∃ γ : ℝ → E,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), γ t ∈ U ∧ φ (γ t) = φ x₀ ∧ W (γ t) ≤ W x₀ ∧
        HasDerivAt γ (v (γ t)) t) ∧
      ∀ δ : ℝ → E, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let K : Set E := {x ∈ U | φ x = φ x₀ ∧ W x ≤ W x₀}
  have htrap : ∀ (T : ℝ) (γ : ℝ → E), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hφ_eq : φ (γ t) = φ x₀ := by
      rcases eq_or_lt_of_le ht.1 with h0t | h0t
      · rw [← h0t, hγ0]
      · have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (f := fun s ↦ φ (γ s))
          (fun s hs ↦
            (φ.hasFDerivAt.comp_hasDerivWithinAt s
              ((hγ s (hsub hs)).2.mono
                (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))).differentiableWithinAt)
          (fun s hs ↦ by
            have hd : HasDerivWithinAt (fun r ↦ φ (γ r)) 0 (Icc 0 t) s := by
              have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt s
                ((hγ s (hsub hs)).2.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
              rw [hφv (γ s) (hγ s (hsub hs)).1] at h1
              exact h1
            have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
            simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
          ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
        simpa only [hγ0] using hconst
    have hW_le : W (γ t) ≤ W x₀ := by
      have hW_anti : AntitoneOn (fun s ↦ W (γ s)) (Icc 0 t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (f' := fun s ↦ W' (γ s) (v (γ s))) ?_ ?_ ?_
        · exact fun s hs ↦
            ((hW (γ s) (hγ s (hsub hs)).1).comp_hasDerivWithinAt s
              ((hγ s (hsub hs)).2.mono Icc_subset_Ici_self)).continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_mem : s ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hs)
          exact ((hW (γ s) (hγ s hs_mem).1).comp_hasDerivAt s
            ((hγ s hs_mem).2.hasDerivAt (Ici_mem_nhds hs.1))).hasDerivWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact hWv (γ s) (hγ s (hsub (Ioo_subset_Icc_self hs))).1
      simpa only [hγ0] using hW_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    exact ⟨(hγ t ht).1, hφ_eq, hW_le⟩
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    existsUnique_globalForward_of_compactTrapping hU hv hx₀ hK (fun _ hx ↦ hx.1) htrap
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).1, (hγ t ht).2.1.2.1, (hγ t ht).2.1.2.2, (hγ t ht).2.2⟩,
    huniq⟩

end OpenDomainMaximal

/-! ### 2. Local Exponential Stability near an Equilibrium -/

section LocalExpStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Local exponential stability along any forward solution**: on a real inner product space `H`,
if `v x̄ = 0`, `HasFDerivAt v A x̄`, and `⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2` (`c > 0`) for all `h` in a
subspace `V : Submodule ℝ H`, then there exists `δ > 0` such that any forward solution `γ` on
`[0, ∞)` staying in `x̄ + V` with `‖γ 0 - x̄‖ < δ` satisfies
`‖γ t - x̄‖ ≤ ‖γ 0 - x̄‖ * Real.exp (-(c / 2) * t)` for all `t ≥ 0`.
No regularity of `v` away from `x̄` is required. -/
theorem expConv_of_hasFDerivAt_negDef_of_solution {v : H → H} {xbar : H} {A : H →L[ℝ] H}
    {V : Submodule ℝ H} {c : ℝ} (hc : 0 < c) (hxbar : v xbar = 0) (hvA : HasFDerivAt v A xbar)
    (hneg : ∀ h ∈ V, ⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2) :
    ∃ δ > 0, ∀ γ : ℝ → H,
      γ 0 - xbar ∈ V → ‖γ 0 - xbar‖ < δ →
      (∀ t ∈ Ici (0 : ℝ), γ t - xbar ∈ V) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), ‖γ t - xbar‖ ≤ ‖γ 0 - xbar‖ * Real.exp (-(c / 2) * t) := by
  have ho := hvA.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (ho (show 0 < c / 2 by positivity))
  refine ⟨δ, hδ, fun γ _ hγ0_lt hγV hγd t ht ↦ ?_⟩
  let u : ℝ → H := fun s ↦ γ s - xbar
  let W : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * ⟪u s, v (γ s)⟫
  have hu_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (v (γ s)) (Ici s) s := fun s hs ↦
    ((hγd s hs).sub_const xbar).mono (Ici_subset_Ici.mpr hs)
  have hγ_cont : ContinuousOn γ (Ici 0) := fun s hs ↦ (hγd s hs).continuousWithinAt
  have hW_cont : ContinuousOn W (Ici 0) := (hγ_cont.sub continuousOn_const).norm.pow 2
  have hW_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_norm_sq (hu_d s hs)
  let B : ℝ := (‖γ 0 - xbar‖ + δ) ^ 2 / 4
  have hB_pos : 0 < B := by
    have : 0 < ‖γ 0 - xbar‖ + δ := by linarith [norm_nonneg (γ 0 - xbar)]
    positivity
  have hW0_le : W 0 ≤ B := by
    dsimp [W, u, B]
    nlinarith [norm_nonneg (γ 0 - xbar)]
  have hdec : ∀ s ∈ Ici (0 : ℝ), W s ≤ B → W' s ≤ -c * W s := by
    intro s hs hWs
    have hnorm_lt : ‖u s‖ < δ := by
      have hB_lt : B < δ ^ 2 := by dsimp [B]; nlinarith [norm_nonneg (γ 0 - xbar)]
      nlinarith [norm_nonneg (u s), hWs.trans_lt hB_lt]
    have hrem : ‖v (γ s) - A (u s)‖ ≤ (c / 2) * ‖u s‖ := by
      have h1 := hball (y := γ s) (by rwa [dist_eq_norm])
      simpa only [hxbar, sub_zero, u] using h1
    have hinner_rem : ⟪u s, v (γ s) - A (u s)⟫ ≤ (c / 2) * ‖u s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hrem (norm_nonneg _)).trans_eq (by ring))
    have hinner_A : ⟪u s, A (u s)⟫ ≤ -c * ‖u s‖ ^ 2 := by
      rw [real_inner_comm]
      exact hneg (u s) (hγV s hs)
    have hsplit : ⟪u s, v (γ s)⟫ = ⟪u s, A (u s)⟫ + ⟪u s, v (γ s) - A (u s)⟫ := by
      rw [inner_sub_right]; ring
    dsimp [W', W]
    linarith
  have hbound := (le_of_hasDerivWithinAt_le_neg_below_barrier hc hB_pos hW_cont hW_d hW0_le hdec
    ht).2
  rw [sub_zero] at hbound
  refine le_of_sq_le_sq ?_ (by positivity)
  have hexp_sq : (Real.exp (-(c / 2) * t)) ^ 2 = Real.exp (-c * t) := by
    rw [← exp_natCast_mul]; congr 1; ring
  calc ‖γ t - xbar‖ ^ 2 ≤ ‖γ 0 - xbar‖ ^ 2 * Real.exp (-c * t) := hbound
    _ = (‖γ 0 - xbar‖ * Real.exp (-(c / 2) * t)) ^ 2 := by rw [mul_pow, hexp_sq]

private lemma sub_mem_of_tangent_closedSubspace [CompleteSpace H] {U : Set H} {v : H → H}
    {xbar x₀ : H} {V : Submodule ℝ H} (hV_closed : IsClosed (V : Set H))
    (hvV : ∀ x ∈ U, v x ∈ V) (hx₀V : x₀ - xbar ∈ V) {T : ℝ} {γ : ℝ → H} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    γ t - xbar ∈ V := by
  have : CompleteSpace V := hV_closed.completeSpace_coe
  rcases eq_or_lt_of_le ht.1 with h0t | h0t
  · rw [← h0t, hγ0]; exact hx₀V
  · have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    let q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - V.subtypeL.comp V.orthogonalProjectionOnto
    have hq_mem : ∀ w : H, q w = 0 ↔ w ∈ V := fun w ↦ by
      change w - (V.orthogonalProjectionOnto w : H) = 0 ↔ w ∈ V
      rw [sub_eq_zero]
      exact ⟨fun h ↦ h ▸ (V.orthogonalProjectionOnto w).property,
        fun hw ↦ (congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩)).symm⟩
    have hq_const := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ q (γ s - xbar))
      (fun s hs ↦ (q.hasFDerivAt.comp_hasDerivWithinAt s
        (((hγ s (hsub hs)).2.sub_const xbar).mono
          (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (fun τ ↦ q (γ τ - xbar)) 0 (Icc 0 t) s := by
          have h1 := q.hasFDerivAt.comp_hasDerivWithinAt s
            (((hγ s (hsub hs)).2.sub_const xbar).mono
              (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0))
          rw [(hq_mem (v (γ s))).mpr (hvV (γ s) (hγ s (hsub hs)).1)] at h1
          exact h1
        have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ⟨ht.1, le_rfl⟩ ⟨le_rfl, ht.1⟩
    rw [hγ0, (hq_mem (x₀ - xbar)).mpr hx₀V] at hq_const
    exact (hq_mem _).mp hq_const

private lemma mem_closedBall_of_negDef_on_Ico {U : Set H} {v : H → H} {xbar x₀ : H}
    {A : H →L[ℝ] H} {V : Submodule ℝ H} {c r : ℝ} (hc : 0 < c)
    (hrem_ball : ∀ y, dist y xbar ≤ r → ‖v y - A (y - xbar)‖ ≤ (c / 2) * ‖y - xbar‖)
    (hneg : ∀ h ∈ V, ⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2) (hx₀_lt : ‖x₀ - xbar‖ < r) {T : ℝ} {γ : ℝ → H}
    (hγ0 : γ 0 = x₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t)
    (hstay_V : ∀ t ∈ Ico 0 T, γ t - xbar ∈ V)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    γ t ∈ closedBall xbar r := by
  by_contra hnot
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let W : ℝ → ℝ := fun s ↦ ‖γ s - xbar‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * ⟪γ s - xbar, v (γ s)⟫
  have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
    ((hγ s (hsub hs)).2.continuousWithinAt).mono Icc_subset_Ici_self
  have hW_cont : ContinuousOn W (Icc 0 t) := (hγ_cont.sub continuousOn_const).norm.pow 2
  have hW_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_norm_sq (((hγ s (hsub (Ico_subset_Icc_self hs))).2.sub_const xbar).mono
      (Ici_subset_Ici.mpr hs.1))
  have hW0_lt : W 0 < r ^ 2 := by
    dsimp [W]; rw [hγ0]; exact sq_lt_sq' (by linarith [norm_nonneg (x₀ - xbar)]) hx₀_lt
  have hWt_gt : r ^ 2 < W t := by
    have hgt : r < ‖γ t - xbar‖ := by simpa [mem_closedBall, dist_eq_norm] using hnot
    exact sq_lt_sq' (by linarith [norm_nonneg (x₀ - xbar)]) hgt
  let S : Set ℝ := {s ∈ Icc 0 t | r ^ 2 ≤ W s}
  have hS_closed : IsClosed S := hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hWt_gt.le⟩
    ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hlt_before : ∀ s ∈ Ico 0 tstar, W s < r ^ 2 := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hW_le : W tstar ≤ W 0 := by
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hW_cont.mono (Icc_subset_Icc_right hmem.1.2))
      (fun s hs ↦ hW_d s ⟨hs.1, lt_of_lt_of_le hs.2 hmem.1.2⟩)
      (fun s hs ↦ by
        have hs_Ico : s ∈ Ico 0 T := ⟨hs.1, lt_trans (lt_of_lt_of_le hs.2 hmem.1.2) ht.2⟩
        have hnorm_lt : ‖γ s - xbar‖ < r := by
          have hsq : ‖γ s - xbar‖ ^ 2 < r ^ 2 := hlt_before s hs
          have hr_pos : 0 < r := (norm_nonneg (x₀ - xbar)).trans_lt hx₀_lt
          nlinarith [norm_nonneg (γ s - xbar)]
        have hrem : ‖v (γ s) - A (γ s - xbar)‖ ≤ (c / 2) * ‖γ s - xbar‖ :=
          hrem_ball (γ s) (by rw [dist_eq_norm]; exact hnorm_lt.le)
        have hinner_rem : ⟪γ s - xbar, v (γ s) - A (γ s - xbar)⟫ ≤ (c / 2) * ‖γ s - xbar‖ ^ 2 :=
          (real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hrem (norm_nonneg _)).trans_eq (by ring))
        have hinner_A : ⟪γ s - xbar, A (γ s - xbar)⟫ ≤ -c * ‖γ s - xbar‖ ^ 2 := by
          rw [real_inner_comm]; exact hneg (γ s - xbar) (hstay_V s hs_Ico)
        have hsplit : ⟪γ s - xbar, v (γ s)⟫ =
            ⟪γ s - xbar, A (γ s - xbar)⟫ + ⟪γ s - xbar, v (γ s) - A (γ s - xbar)⟫ := by
          rw [inner_sub_right]; ring
        simp only [W', neg_zero, zero_mul]
        nlinarith [sq_nonneg ‖γ s - xbar‖])
      ⟨hlt0.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using hle
  linarith [hmem.2]

/-- **Local existence, uniqueness, and exponential stability near an equilibrium of a `C¹` vector
field**: on a finite-dimensional real inner product space `H` (or any proper real inner product
space with a closed subspace `V`), if `v` is `C¹` on an open neighborhood `U` of `x̄`, `v x̄ = 0`,
`HasFDerivAt v A x̄`, `v` is tangent to `V` on `U` (`∀ x ∈ U, v x ∈ V`), and
`⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2` (`c > 0`) for all `h ∈ V`, then there exists `δ > 0` such that for
every `x₀` with `x₀ - x̄ ∈ V` and `‖x₀ - x̄‖ < δ`, there is a unique global forward solution `γ`
on `[0, ∞)` staying in `U`, satisfying `HasDerivAt γ (v (γ t)) t`, and converging exponentially:
`‖γ t - x̄‖ ≤ ‖x₀ - x̄‖ * Real.exp (-(c / 2) * t)` for all `t ≥ 0`. -/
theorem existsUnique_globalForward_expConv_of_hasFDerivAt_negDef [ProperSpace H]
    {U : Set H} (hU : IsOpen U) {v : H → H} (hv : ContDiffOn ℝ 1 v U) {xbar : H} (hxbarU : xbar ∈ U)
    (hxbar : v xbar = 0) {A : H →L[ℝ] H} (hvA : HasFDerivAt v A xbar) {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) (hvV : ∀ x ∈ U, v x ∈ V) {c : ℝ} (hc : 0 < c)
    (hneg : ∀ h ∈ V, ⟪A h, h⟫ ≤ -c * ‖h‖ ^ 2) :
    ∃ δ > 0, ∀ x₀ : H, x₀ - xbar ∈ V → ‖x₀ - xbar‖ < δ →
      ∃ γ : ℝ → H,
        γ 0 = x₀ ∧
        (∀ t ∈ Ici (0 : ℝ), γ t ∈ U ∧ γ t - xbar ∈ V ∧ HasDerivAt γ (v (γ t)) t ∧
          ‖γ t - xbar‖ ≤ ‖x₀ - xbar‖ * Real.exp (-(c / 2) * t)) ∧
        ∀ δγ : ℝ → H, δγ 0 = x₀ →
          (∀ t ∈ Ici (0 : ℝ), δγ t ∈ U ∧ HasDerivWithinAt δγ (v (δγ t)) (Ici 0) t) →
          EqOn δγ γ (Ici 0) := by
  have ho := hvA.isLittleO
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (ho (show 0 < c / 2 by positivity))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hU xbar hxbarU
  let r : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hr : 0 < r := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hclosed_sub_U : closedBall xbar r ⊆ U := fun x hx ↦
    hball₂ ((mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
  have hclosed_sub_δ₁ : ∀ x ∈ closedBall xbar r, dist x xbar < δ₁ := fun x hx ↦
    (mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
  have hrem_ball : ∀ y, dist y xbar ≤ r → ‖v y - A (y - xbar)‖ ≤ (c / 2) * ‖y - xbar‖ := by
    intro y hy
    simpa only [hxbar, sub_zero] using hball₁ (y := y) (hclosed_sub_δ₁ y (mem_closedBall.mpr hy))
  refine ⟨r, hr, fun x₀ hx₀V hx₀_lt ↦ ?_⟩
  have hx₀U : x₀ ∈ U := hclosed_sub_U (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx₀_lt.le))
  have htrap : ∀ (T : ℝ) (γ : ℝ → H), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall xbar r :=
    fun _ _ _ hγ0 hγ _ ht ↦
      mem_closedBall_of_negDef_on_Ico hc hrem_ball hneg hx₀_lt hγ0 hγ
        (fun _ hs ↦ sub_mem_of_tangent_closedSubspace hV_closed hvV hx₀V hγ0 hγ hs) ht
  obtain ⟨γ, hγ0, hγ, huniq⟩ :=
    existsUnique_globalForward_of_compactTrapping hU hv hx₀U (isCompact_closedBall xbar r)
      hclosed_sub_U htrap
  have hγV : ∀ t ∈ Ici (0 : ℝ), γ t - xbar ∈ V := fun t ht ↦
    sub_mem_of_tangent_closedSubspace hV_closed hvV hx₀V hγ0
      (fun s hs ↦ ⟨(hγ s hs.1).1, (hγ s hs.1).2.2.hasDerivWithinAt⟩) ⟨ht, lt_add_one t⟩
  have hγ_exp : ∀ t ∈ Ici (0 : ℝ), ‖γ t - xbar‖ ≤ ‖x₀ - xbar‖ * Real.exp (-(c / 2) * t) := by
    intro t ht
    let W : ℝ → ℝ := fun s ↦ ‖γ s - xbar‖ ^ 2
    let W' : ℝ → ℝ := fun s ↦ 2 * ⟪γ s - xbar, v (γ s)⟫
    have hγ_cont : ContinuousOn γ (Ici 0) :=
      fun s hs ↦ (hγ s hs).2.2.continuousAt.continuousWithinAt
    have hW_cont : ContinuousOn W (Ici 0) := (hγ_cont.sub continuousOn_const).norm.pow 2
    have hW_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
      hasDerivWithinAt_norm_sq ((hγ s hs).2.2.sub_const xbar).hasDerivWithinAt
    have hdec : ∀ s ∈ Ici (0 : ℝ), W' s ≤ -c * W s := fun s hs ↦ by
      have hrem : ‖v (γ s) - A (γ s - xbar)‖ ≤ (c / 2) * ‖γ s - xbar‖ :=
        hrem_ball (γ s) (mem_closedBall.mp (hγ s hs).2.1)
      have hinner_rem : ⟪γ s - xbar, v (γ s) - A (γ s - xbar)⟫ ≤ (c / 2) * ‖γ s - xbar‖ ^ 2 :=
        (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hrem (norm_nonneg _)).trans_eq (by ring))
      have hinner_A : ⟪γ s - xbar, A (γ s - xbar)⟫ ≤ -c * ‖γ s - xbar‖ ^ 2 := by
        rw [real_inner_comm]; exact hneg (γ s - xbar) (hγV s hs)
      have hsplit : ⟪γ s - xbar, v (γ s)⟫ =
          ⟪γ s - xbar, A (γ s - xbar)⟫ + ⟪γ s - xbar, v (γ s) - A (γ s - xbar)⟫ := by
        rw [inner_sub_right]; ring
      dsimp [W', W]; linarith
    have hbound := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_d hdec ht
    rw [sub_zero, ← neg_mul] at hbound
    refine le_of_sq_le_sq ?_ (by positivity)
    have hexp_sq : (Real.exp (-(c / 2) * t)) ^ 2 = Real.exp (-c * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ‖γ t - xbar‖ ^ 2 ≤ ‖x₀ - xbar‖ ^ 2 * Real.exp (-c * t) := by
          simpa only [W, hγ0] using hbound
      _ = (‖x₀ - xbar‖ * Real.exp (-(c / 2) * t)) ^ 2 := by rw [mul_pow, hexp_sq]
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).1, hγV t ht, (hγ t ht).2.2, hγ_exp t ht⟩, huniq⟩

end LocalExpStability

/-! ### 3. Global Peano Forward Continuation for Continuous (`C⁰`) Vector Fields -/

section PeanoGlobalLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local Peano segment on `[a, b]` with `a < b` preserves `φ` and decreases `W`. -/
private lemma mem_lyapunovSlice_of_hasDerivWithinAt_Icc {v : E → E} {W : E → ℝ}
    {W' : E → E →L[ℝ] ℝ} (hW : ∀ x, HasFDerivAt W (W' x) x) (hWv : ∀ x, W' x (v x) ≤ 0)
    (φ : E →L[ℝ] ℝ) (hφv : ∀ x, φ (v x) = 0) {a b : ℝ} (hab : a < b) {x₀ : E} {α : ℝ → E}
    (hαa : α a = x₀) (hαd : ∀ t ∈ Icc a b, HasDerivWithinAt α (v (α t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    φ (α t) = φ x₀ ∧ W (α t) ≤ W x₀ := by
  have hφ_eq : φ (α t) = φ x₀ := by
    have hconst := (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ φ (α s))
      (fun s hs ↦ (φ.hasFDerivAt.comp_hasDerivWithinAt s (hαd s hs)).differentiableWithinAt)
      (fun s hs ↦ by
        have hd : HasDerivWithinAt (fun r ↦ φ (α r)) 0 (Icc a b) s := by
          have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt s (hαd s hs)
          rw [hφv (α s)] at h1
          exact h1
        have hf := hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)
        simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf)
      ht ⟨le_rfl, hab.le⟩
    simpa only [hαa] using hconst
  have hW_anti : AntitoneOn (fun s ↦ W (α s)) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (f' := fun s ↦ W' (α s) (v (α s))) ?_ ?_ ?_
    · exact fun s hs ↦ ((hW (α s)).comp_hasDerivWithinAt s (hαd s hs)).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hW (α s)).comp_hasDerivAt s
        ((hαd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).hasDerivWithinAt
    · intro s _
      exact hWv (α s)
  exact ⟨hφ_eq, by simpa only [hαa] using hW_anti ⟨le_rfl, hab.le⟩ ht ht.1⟩

private lemma glue_peanoSegments {v : E → E} {K : Set E} {δ : ℝ} (hδ_pos : 0 < δ)
    (seg : ℕ → ℝ → E) (hseg_glue : ∀ n, seg (n + 1) 0 = seg n δ)
    (hseg_K : ∀ n, ∀ s ∈ Icc 0 δ, seg n s ∈ K)
    (hseg_deriv : ∀ n, ∀ s ∈ Icc 0 δ, HasDerivWithinAt (seg n) (v (seg n s)) (Icc 0 δ) s) :
    ∃ γ : ℝ → E,
      γ 0 = seg 0 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        γ t ∈ K ∧
        HasDerivWithinAt γ (v (γ t)) (Ici 0) t ∧
        (0 < t → HasDerivAt γ (v (γ t)) t) := by
  let γ : ℝ → E := fun t ↦ seg ⌊t / δ⌋₊ (t - (⌊t / δ⌋₊ : ℝ) * δ)
  have hγ_on_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      γ t = seg n (t - (n : ℝ) * δ) := by
    intro n t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hdiv : (((n + 1 : ℕ) : ℝ) * δ) / δ = ((n + 1 : ℕ) : ℝ) :=
        mul_div_cancel_right₀ _ hδ_pos.ne'
      have hfl : ⌊(((n + 1 : ℕ) : ℝ) * δ) / δ⌋₊ = n + 1 := by
        rw [hdiv]; exact Nat.floor_natCast (n + 1)
      have hsub : (((n + 1 : ℕ) : ℝ) * δ) - (n : ℝ) * δ = δ := by push_cast; ring
      simp only [γ, hfl, sub_self, hseg_glue, hsub]
    · have hdiv_lo : (n : ℝ) ≤ t / δ := (le_div_iff₀ hδ_pos).mpr ht.1
      have hdiv_hi : t / δ < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hδ_pos).mpr hlt
      have hfl : ⌊t / δ⌋₊ = n := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hdiv_lo)]
        exact ⟨hdiv_lo, by simpa using hdiv_hi⟩
      simp only [γ, hfl]
  have hγ_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt γ (v (γ t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t ht
    have hs : t - (n : ℝ) * δ ∈ Icc 0 δ :=
      ⟨by linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩
    have hshift : HasDerivWithinAt (fun r ↦ r - (n : ℝ) * δ) 1
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t :=
      ((hasDerivAt_id' t).sub_const ((n : ℝ) * δ)).hasDerivWithinAt
    have hmaps : MapsTo (fun r ↦ r - (n : ℝ) * δ)
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) (Icc 0 δ) :=
      fun r hr ↦ ⟨by linarith [hr.1], by push_cast at hr; linarith [hr.2]⟩
    have hcomp : HasDerivWithinAt (fun r ↦ seg n (r - (n : ℝ) * δ)) (v (seg n (t - (n : ℝ) * δ)))
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
      have h1 := (hseg_deriv n (t - (n : ℝ) * δ) hs).scomp t hshift hmaps
      simpa only [Function.comp_def, one_smul] using h1
    rw [hγ_on_Icc n t ht]
    exact hcomp.congr (fun r hr ↦ hγ_on_Icc n r hr) (hγ_on_Icc n t ht)
  have hγ0 : γ 0 = seg 0 0 := by
    have h := hγ_on_Icc 0 0 ⟨by simp, by simp [hδ_pos.le]⟩
    simpa using h
  refine ⟨γ, hγ0, fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t / δ⌋₊
  have ht_Icc : t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := by
    have hnn : 0 ≤ t / δ := div_nonneg ht hδ_pos.le
    refine ⟨(le_div_iff₀ hδ_pos).mp (Nat.floor_le hnn), ?_⟩
    exact ((div_lt_iff₀ hδ_pos).mp (by simpa using Nat.lt_floor_add_one (t / δ))).le
  have ht_K : γ t ∈ K := by
    rw [hγ_on_Icc n t ht_Icc]
    exact hseg_K n (t - (n : ℝ) * δ)
      ⟨by linarith [ht_Icc.1], by push_cast at ht_Icc; linarith [ht_Icc.2]⟩
  have ht_lt_hi : t < (((n + 1 : ℕ) : ℝ) * δ) :=
    (div_lt_iff₀ hδ_pos).mp (by simpa using Nat.lt_floor_add_one (t / δ))
  have hderiv_at_pos : 0 < t → HasDerivAt γ (v (γ t)) t := fun ht_pos ↦ by
    rcases eq_or_lt_of_le ht_Icc.1 with hEq | hgt
    · have hn_pos : 0 < n := by
        by_contra hn0
        have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
        rw [hn_eq, Nat.cast_zero, zero_mul] at hEq
        linarith
      let m : ℕ := n - 1
      have hm_succ : m + 1 = n := Nat.sub_add_cancel hn_pos
      have hleft : HasDerivWithinAt γ (v (γ t)) (Iic t) t := by
        have ht_m : t ∈ Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) := by
          rw [hm_succ]; exact ⟨by nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le n 1)], hEq.ge⟩
        have hmlt : (m : ℝ) * δ < t := by
          rw [← hEq]
          exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hδ_pos
        have hmem_nhds : Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) ∈ 𝓝[Iic t] t := by
          rw [hm_succ, hEq]
          exact mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hmlt))
            fun r hr ↦ ⟨hr.2.le, hr.1⟩
        exact (hγ_deriv_Icc m t ht_m).mono_of_mem_nhdsWithin hmem_nhds
      have hright : HasDerivWithinAt γ (v (γ t)) (Ici t) t := by
        have hmem_nhds : Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) ∈ 𝓝[Ici t] t :=
          mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht_lt_hi))
            fun r hr ↦ ⟨ht_Icc.1.trans hr.1, hr.2.le⟩
        exact (hγ_deriv_Icc n t ht_Icc).mono_of_mem_nhdsWithin hmem_nhds
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · exact (hγ_deriv_Icc n t ht_Icc).hasDerivAt (Icc_mem_nhds hgt ht_lt_hi)
  have hderiv_Ici : HasDerivWithinAt γ (v (γ t)) (Ici 0) t := by
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) := by
        simp [hδ_pos.le]
      have hnhds : Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) ∈ 𝓝[Ici (0 : ℝ)] 0 := by
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ_pos))
          fun r hr ↦ ⟨hr.1, hr.2.le⟩
      exact (hγ_deriv_Icc 0 0 h0_mem).mono_of_mem_nhdsWithin hnhds
    · exact (hderiv_at_pos ht_pos).hasDerivWithinAt
  exact ⟨ht_K, hderiv_Ici, hderiv_at_pos⟩

/-- **Global Peano forward continuation under compact Lyapunov trapping**: on a proper real normed
space `E`, if `v : E → E` is continuous, `W : E → ℝ` is Fréchet differentiable with
`W' x (v x) ≤ 0`, `φ : E →L[ℝ] ℝ` satisfies `φ (v x) = 0`, and the constrained sublevel slice
`K := {x | φ x = φ x₀ ∧ W x ≤ W x₀}` is compact, then there exists a global forward solution
`γ : ℝ → E` with `γ 0 = x₀` such that for all `t ≥ 0`:
- `γ t ∈ K`,
- `HasDerivWithinAt γ (v (γ t)) (Set.Ici 0) t`, and
- `0 < t → HasDerivAt γ (v (γ t)) t`. -/
theorem exists_globalForward_of_continuous_lyapunov [ProperSpace E] {v : E → E}
    (hv : Continuous v) {W : E → ℝ} {W' : E → E →L[ℝ] ℝ} (hW : ∀ x, HasFDerivAt W (W' x) x)
    (hWv : ∀ x, W' x (v x) ≤ 0) (φ : E →L[ℝ] ℝ) (hφv : ∀ x, φ (v x) = 0) {x₀ : E}
    (hK : IsCompact {x : E | φ x = φ x₀ ∧ W x ≤ W x₀}) :
    ∃ γ : ℝ → E,
      γ 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ),
        φ (γ t) = φ x₀ ∧ W (γ t) ≤ W x₀ ∧
        HasDerivWithinAt γ (v (γ t)) (Ici 0) t ∧
        (0 < t → HasDerivAt γ (v (γ t)) t) := by
  classical
  let K : Set E := {x : E | φ x = φ x₀ ∧ W x ≤ W x₀}
  have hx₀K : x₀ ∈ K := ⟨rfl, le_rfl⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hK_ball : K ⊆ closedBall (0 : E) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn
    hv.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hv_bound : ∀ x ∈ closedBall (0 : E) (R + 1), ‖v x‖ ≤ M := fun x hx ↦
    (hM₀ x hx).trans (le_max_left _ _)
  let δ : ℝ := 1 / (M + 1)
  have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
  have hMδ : M * δ ≤ 1 := by
    dsimp [δ]
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have hstep : ∀ y ∈ K, ∃ α : ℝ → E,
      Continuous α ∧ α 0 = y ∧
      (∀ s ∈ Icc 0 δ, α s ∈ K) ∧
      (∀ s ∈ Icc 0 δ, HasDerivWithinAt α (v (α s)) (Icc 0 δ) s) := by
    intro y hy
    have hball_sub : closedBall y 1 ⊆ closedBall (0 : E) (R + 1) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢
      have hyR : dist y 0 ≤ R := mem_closedBall.mp (hK_ball hy)
      calc dist z 0 ≤ dist z y + dist y 0 := dist_triangle z y 0
        _ ≤ 1 + R := add_le_add hz hyR
        _ = R + 1 := add_comm _ _
    obtain ⟨α, hα_cont, hα0, _, hα_deriv⟩ :=
      exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn (f := fun _ x ↦ v x)
        (tmin := 0) (tmax := δ) (t₀ := 0) (a := 1) (L := M) ⟨le_rfl, hδ_pos.le⟩ zero_le_one hM
        (by rw [sub_zero, sub_self, max_eq_left hδ_pos.le]; exact hMδ)
        (hv.comp continuous_snd).continuousOn
        (fun _ _ x hx ↦ hv_bound x (hball_sub hx))
    refine ⟨α, hα_cont, hα0, fun s hs ↦ ?_, hα_deriv⟩
    have hmem := mem_lyapunovSlice_of_hasDerivWithinAt_Icc hW hWv φ hφv hδ_pos hα0 hα_deriv hs
    exact ⟨hmem.1.trans hy.1, hmem.2.trans hy.2⟩
  let nextPair : {y : E // y ∈ K} → {y : E // y ∈ K} × (ℝ → E) := fun y ↦
    let h := hstep y.val y.property
    let α := h.choose
    (⟨α δ, h.choose_spec.2.2.1 δ ⟨hδ_pos.le, le_rfl⟩⟩, α)
  let stateSeq : ℕ → {y : E // y ∈ K} := Nat.rec ⟨x₀, hx₀K⟩ (fun _ y ↦ (nextPair y).1)
  let seg : ℕ → ℝ → E := fun n ↦ (nextPair (stateSeq n)).2
  have hseg_0 : ∀ n, seg n 0 = (stateSeq n).val :=
      fun n ↦ (hstep _ (stateSeq n).property).choose_spec.2.1
  have hseg_δ : ∀ n, seg n δ = (stateSeq (n + 1)).val := fun _ ↦ rfl
  have hseg_K : ∀ n, ∀ s ∈ Icc 0 δ, seg n s ∈ K := fun n ↦
    (hstep _ (stateSeq n).property).choose_spec.2.2.1
  have hseg_deriv : ∀ n, ∀ s ∈ Icc 0 δ, HasDerivWithinAt (seg n) (v (seg n s)) (Icc 0 δ) s :=
    fun n ↦ (hstep _ (stateSeq n).property).choose_spec.2.2.2
  obtain ⟨γ, hγ0, hγ⟩ :=
    glue_peanoSegments hδ_pos seg (fun n ↦ (hseg_0 (n + 1)).trans (hseg_δ n).symm) hseg_K hseg_deriv
  exact ⟨γ, hγ0.trans (hseg_0 0), fun t ht ↦
    ⟨(hγ t ht).1.1, (hγ t ht).1.2, (hγ t ht).2.1, (hγ t ht).2.2⟩⟩

end PeanoGlobalLyapunov

/-! ### 4. Scalar ODE Barrier Comparison Lemmas -/

section ScalarBarrier

/-- **Nonstrict scalar barrier comparison on `[0, T)`**: if `y` is continuous on `Ico 0 T`,
`y 0 ≤ B`, and `y s > B → y' s ≤ 0` along right derivatives on `Ico 0 T`, then `y t ≤ B` for all
`t ∈ Ico 0 T`. -/
theorem le_of_hasDerivWithinAt_nonpos_of_gt {y y' : ℝ → ℝ} {T B : ℝ}
    (hy : ContinuousOn y (Ico 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Ico 0 T, y t ≤ B := by
  intro t ht
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ B}
  have hS_closed : IsClosed S :=
    (hy.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, hy0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 (fun h ↦ by linarith [h ▸ hmem.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, B < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hle_c : ∀ c ∈ Ioo tstar t, y t ≤ y c := fun c hc ↦ by
    have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      (hy.mono (fun _ hr ↦ ⟨hmem.1.1.trans (hc.1.le.trans hr.1), hr.2.trans_lt ht.2⟩))
      (fun s hs ↦ hyd s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩)
      (fun s hs ↦ by
        simp only [neg_zero, zero_mul]
        exact hdec s ⟨hmem.1.1.trans (hc.1.le.trans hs.1), lt_trans hs.2 ht.2⟩
          (hgt_after s ⟨hc.1.trans_le hs.1, hs.2.le⟩))
      ⟨hc.2.le, le_rfl⟩
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have htend : Tendsto y (𝓝[>] tstar) (𝓝 (y tstar)) :=
    (hy tstar (hsub hmem.1)).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt)
        fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, lt_trans hs.2 ht.2⟩))
  have hyt_le : y t ≤ y tstar :=
    ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hlt) hle_c)
  linarith [hmem.2]

/-- **Strict scalar barrier comparison on `[0, T)`**: if `y` is differentiable within `[0, T)`
with `y 0 < B` and `B ≤ y s → y' s < 0` on `[0, T)`, then `y t < B` for all `t ∈ [0, T)`.
(Two-sided differentiability at interior points `s ∈ (0, T)` is needed so `y` cannot touch `B`
from below at a corner with zero left derivative and negative right derivative.) -/
theorem lt_of_hasDerivWithinAt_neg_of_ge {y y' : ℝ → ℝ} {T B : ℝ}
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ico 0 T) s)
    (hy0 : y 0 < B) (hdec : ∀ s ∈ Ico 0 T, B ≤ y s → y' s < 0) :
    ∀ t ∈ Ico 0 T, y t < B := by
  have hy : ContinuousOn y (Ico 0 T) := fun s hs ↦ (hyd s hs).continuousWithinAt
  have hyd_r : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s := fun s hs ↦
    (hyd s hs).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
      fun r hr ↦ ⟨hs.1.trans hr.1, hr.2⟩)
  have hle : ∀ t ∈ Ico 0 T, y t ≤ B :=
    le_of_hasDerivWithinAt_nonpos_of_gt hy hyd_r hy0.le (fun s hs hgt ↦ (hdec s hs hgt.le).le)
  intro t ht
  rcases (hle t ht).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ by linarith [h ▸ heq])
    have hd_at : HasDerivAt y (y' t) t := (hyd t ht).hasDerivAt (Ico_mem_nhds ht_pos ht.2)
    have hslope : Tendsto (slope y t) (𝓝[<] t) (𝓝 (y' t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
        (nhdsWithin_mono t (fun _ (hr : _ < t) ↦ ne_of_lt hr))
    have hneg : y' t < 0 := hdec t ht heq.ge
    obtain ⟨s, hs_lt, hs_Ioo⟩ :=
      ((hslope.eventually (Iio_mem_nhds hneg)).and (Ioo_mem_nhdsLT ht_pos)).exists
    have hys_le : y s ≤ B := hle s ⟨hs_Ioo.1.le, hs_Ioo.2.trans ht.2⟩
    have hslope_nn : 0 ≤ slope y t s := by
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hs_Ioo.2.le)
    linarith

/-- **Nonstrict scalar barrier comparison on `[0, ∞)`**: if `y` is continuous on `Ici 0`,
`y 0 ≤ B`, and `y s > B → y' s ≤ 0` along right derivatives on `Ici 0`, then `y t ≤ B` for all
`t ≥ 0`. -/
theorem le_of_hasDerivWithinAt_nonpos_of_gt_Ici {y y' : ℝ → ℝ} {B : ℝ}
    (hy : ContinuousOn y (Ici 0))
    (hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ici (0 : ℝ), B < y s → y' s ≤ 0) :
    ∀ t ∈ Ici (0 : ℝ), y t ≤ B := fun t ht ↦
  le_of_hasDerivWithinAt_nonpos_of_gt (T := t + 1) (hy.mono Ico_subset_Ici_self)
    (fun s hs ↦ hyd s hs.1) hy0 (fun s hs hgt ↦ hdec s hs.1 hgt) t ⟨ht, by linarith⟩

/-- **Strict scalar barrier comparison on `[0, ∞)`**: if `y` is differentiable within `Ici 0`
with `y 0 < B` and `B ≤ y s → y' s < 0` on `Ici 0`, then `y t < B` for all `t ≥ 0`. -/
theorem lt_of_hasDerivWithinAt_neg_of_ge_Ici {y y' : ℝ → ℝ} {B : ℝ}
    (hyd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici 0) s)
    (hy0 : y 0 < B) (hdec : ∀ s ∈ Ici (0 : ℝ), B ≤ y s → y' s < 0) :
    ∀ t ∈ Ici (0 : ℝ), y t < B := fun t ht ↦
  lt_of_hasDerivWithinAt_neg_of_ge (T := t + 1)
    (fun s hs ↦ (hyd s hs.1).mono Ico_subset_Ici_self) hy0 (fun s hs hge ↦ hdec s hs.1 hge)
    t ⟨ht, by linarith⟩

end ScalarBarrier

/-! ### 5. Concrete `[Nontrivial]` Active and Sharpness Witnesses -/

section Witnesses

/-- **Active witness**: the linear contraction `v x = -x` on `ℝ` admits the unique global forward
solution `γ t = x₀ * exp (-t)` satisfying the exponential decay bound from
`ODE.existsUnique_globalForward_expConv_of_hasFDerivAt_negDef`. -/
theorem exists_globalForward_neg_id_witness (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (-γ t) t ∧ |γ t| ≤ |x₀| * Real.exp (-t)) ∧
      ∀ δ : ℝ → ℝ, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (-δ t) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-s)) (-(x₀ * Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp (-s)) (x₀ * (Real.exp (-t) * (-1))) t :=
      h1.exp.const_mul x₀
    exact h2.congr_deriv (by ring)
  refine ⟨fun t ↦ x₀ * Real.exp (-t), by simp, fun t _ ↦ ⟨hderiv t, ?_⟩, fun δ hδ0 hδ ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
  · exact eqOn_Ici_of_contDiffOn_open isOpen_univ contDiff_neg.contDiffOn
      (fun t ht ↦ ⟨mem_univ _, hδ t ht⟩)
      (fun t _ ↦ ⟨mem_univ _, (hderiv t).hasDerivWithinAt⟩)
      (by simp [hδ0])

/-- **Blowup sharpness witness**: without compact trapping, the smooth autonomous ODE `y' = y ^ 2`
with initial condition `y 0 = 1` admits no global forward solution on `[0, ∞)` (any local forward
solution must coincide with `(1 - t)⁻¹` on `[0, 1)`, contradicting continuity at `t = 1`). -/
theorem not_exists_globalForward_sq_one_witness :
    ¬ ∃ γ : ℝ → ℝ, γ 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (γ t ^ 2) (Ici 0) t := by
  rintro ⟨γ, hγ0, hγ⟩
  have hsol_inv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ (1 - s)⁻¹) (((1 - t)⁻¹) ^ 2) (Ici 0) t := by
    intro t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id' t).const_sub 1).inv hne
    exact (hd.congr_deriv (by field_simp [hne])).hasDerivWithinAt
  have hv_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x ^ 2) univ :=
    (contDiff_id.pow 2).contDiffOn
  have heq : EqOn γ (fun s : ℝ ↦ (1 - s)⁻¹) (Ico 0 1) := by
    obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
      exists_maximalSolutionOn_open (U := univ) isOpen_univ hv_c1 (mem_univ (1 : ℝ))
    have h1 := (huniq_Ico 1 γ zero_lt_one hγ0 (fun t ht ↦ ⟨mem_univ _, hγ t ht.1⟩)).2
    have h2 := (huniq_Ico 1 (fun s : ℝ ↦ (1 - s)⁻¹) zero_lt_one (by norm_num)
      (fun t ht ↦ ⟨mem_univ _, hsol_inv t ht⟩)).2
    exact h1.trans h2.symm
  have hcont : Tendsto γ (𝓝[<] 1) (𝓝 (γ 1)) :=
    ((hγ 1 zero_le_one).continuousWithinAt).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦ hr.1.le))
  have hten_inv : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hsub : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [sub_self] using hsub
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact sub_pos.mpr hs
  have hev : γ =ᶠ[𝓝[<] 1] (fun s : ℝ ↦ (1 - s)⁻¹) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ heq ⟨hs.1.le, hs.2⟩
  have htop : Tendsto γ (𝓝[<] 1) atTop := hten_inv.congr' hev.symm
  exact not_tendsto_nhds_of_tendsto_atTop htop (γ 1) hcont

end Witnesses

end ODE
