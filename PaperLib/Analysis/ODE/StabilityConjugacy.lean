module

public import PaperLib.Analysis.ODE.DomainStability
public import TauCeti.Dynamics.Flow.Conjugacy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Topological, Diffeomorphic, and Flow Conjugacy for ODE Stability

Conjugacy theorems transporting domain-restricted Lyapunov and asymptotic stability
(`ODE.IsDomainLyapunovStable`, `ODE.IsDomainAsymptoticallyStable`) across
`OpenPartialHomeomorph`s, pointwise Fréchet-differentiable open-domain diffeomorphisms,
global `Homeomorph`s, and `TauCeti` `Flow` semiconjugacies.

## Main declarations

- **Open-domain topological & differentiable conjugacy**:
  `ODE.isDomainLyapunovStable_of_openPartialHomeomorph`,
  `ODE.isDomainLyapunovStable_iff_openPartialHomeomorph`,
  `ODE.isDomainAsymptoticallyStable_iff_openPartialHomeomorph`,
  `ODE.isDomainLyapunovStable_iff_diffeomorph`,
  `ODE.isDomainAsymptoticallyStable_iff_diffeomorph`,
  `ODE.isDomainLyapunovStable_iff_open_diffeomorph`,
  `ODE.isDomainAsymptoticallyStable_iff_open_diffeomorph`,
  `ODE.isDomainLyapunovStable_iff_homeomorph`,
  `ODE.isDomainAsymptoticallyStable_iff_homeomorph`.
- **Flow stability & `TauCeti` `Flow` conjugacy bridge**:
  `ODE.IsFlowLyapunovStable`, `ODE.not_isFlowLyapunovStable_of_not_fixed`,
  `ODE.IsFlowAsymptoticallyStable`,
  `ODE.isFlowLyapunovStable_iff_of_isSemiconjugacy`,
  `ODE.isFlowAsymptoticallyStable_iff_of_isSemiconjugacy`,
  `ODE.isFlowLyapunovStable_flowOfLipschitz_iff`,
  `ODE.isFlowAsymptoticallyStable_flowOfLipschitz_iff`.
- **Example**: `ODE.isDomainAsymptoticallyStable_neg_mul_log`.

## References

* Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis, Georgios Piliouras, *Solving
  Min-Max Optimization with Hidden Structure via Gradient Descent Ascent*, arXiv:2101.05248
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Open-Domain Topological and Diffeomorphic Conjugacy -/

section OpenPartialHomeomorphConjugacy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transfer of `IsDomainLyapunovStable` backwards across an `OpenPartialHomeomorph` matching
global forward ODE solutions between `e.source` and `e.target`. -/
theorem isDomainLyapunovStable_of_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, IsGlobalForwardODESol v₁ e.source y γ →
      IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, IsGlobalForwardODESol v₂ e.target z η →
      IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η))
    (hstab : IsDomainLyapunovStable v₂ e.target (e x₀)) :
    IsDomainLyapunovStable v₁ e.source x₀ := by
  rw [isDomainLyapunovStable_iff_nhds e.open_source hx₀]
  rw [isDomainLyapunovStable_iff_nhds e.open_target (e.map_source hx₀)] at hstab
  obtain ⟨hfix₂, hstab_nhds⟩ := hstab
  have hfix₁ : IsFixedPoint v₁ x₀ := by
    have hconst₂ : IsGlobalForwardODESol v₂ e.target (e x₀) (fun _ ↦ e x₀) :=
      isGlobalForwardODESol_const_of_isFixedPoint (e.map_source hx₀) hfix₂
    have hconst₁ := hbwd (e x₀) (e.map_source hx₀) (fun _ ↦ e x₀) hconst₂
    have hfun : (e.symm ∘ fun _ : ℝ ↦ e x₀) = fun _ : ℝ ↦ x₀ := by
      ext _; exact e.left_inv hx₀
    have hd1 : HasDerivWithinAt (fun _ : ℝ ↦ x₀) (v₁ x₀) (Ici 0) 0 := by
      have hd := hconst₁.hasDerivWithinAt le_rfl
      rw [hfun] at hd
      exact hd
    have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ x₀) 0 (Ici 0) 0 := hasDerivWithinAt_const 0 (Ici 0) x₀
    exact isFixedPoint_iff.mpr
      ((hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hd0.derivWithin (uniqueDiffWithinAt_Ici 0)))
  refine ⟨hfix₁, fun U hU ↦ ?_⟩
  have hpre : e.symm ⁻¹' U ∩ e.target ∈ 𝓝 (e x₀) := by
    have hcont : ContinuousAt e.symm (e x₀) := e.continuousAt_symm (e.map_source hx₀)
    refine inter_mem (hcont.preimage_mem_nhds ?_) (e.open_target.mem_nhds (e.map_source hx₀))
    rwa [e.left_inv hx₀]
  obtain ⟨V₂, hV₂_nhds, hV₂_sub, hex₂, hstab₂⟩ := hstab_nhds (e.symm ⁻¹' U ∩ e.target) hpre
  have hV₁_nhds : e ⁻¹' V₂ ∩ e.source ∈ 𝓝 x₀ :=
    inter_mem ((e.continuousAt hx₀).preimage_mem_nhds hV₂_nhds) (e.open_source.mem_nhds hx₀)
  refine ⟨e ⁻¹' V₂ ∩ e.source, hV₁_nhds, inter_subset_right, fun y hy ↦ ?_,
    fun y hy γ hγ t ht ↦ ?_⟩
  · obtain ⟨η, hη⟩ := hex₂ (e y) hy.1
    refine ⟨e.symm ∘ η, ?_⟩
    simpa only [e.left_inv hy.2] using hbwd (e y) (hV₂_sub hy.1) η hη
  · have hmem := hstab₂ (e y) hy.1 (e ∘ γ) (hfwd y hy.2 γ hγ) t ht
    have h1 : e.symm (e (γ t)) ∈ U := hmem.1
    rwa [e.left_inv (hγ.mem_domain ht)] at h1

/-- Equivalence of `IsDomainLyapunovStable` across an `OpenPartialHomeomorph` matching global
forward ODE solutions between `e.source` and `e.target`. -/
theorem isDomainLyapunovStable_iff_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, IsGlobalForwardODESol v₁ e.source y γ →
      IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, IsGlobalForwardODESol v₂ e.target z η →
      IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η)) :
    IsDomainLyapunovStable v₁ e.source x₀ ↔ IsDomainLyapunovStable v₂ e.target (e x₀) := by
  refine ⟨fun h ↦ ?_, isDomainLyapunovStable_of_openPartialHomeomorph e hx₀ hfwd hbwd⟩
  have h' : IsDomainLyapunovStable v₁ e.symm.target (e.symm (e x₀)) := by
    simpa only [e.symm_target, e.left_inv hx₀] using h
  exact isDomainLyapunovStable_of_openPartialHomeomorph e.symm (e.map_source hx₀)
    (fun z hz η hη ↦ by simpa only [e.symm_source, e.symm_target] using hbwd z hz η hη)
    (fun y hy γ hγ ↦ by
      simpa only [e.symm_source, e.symm_target, e.symm_symm] using hfwd y hy γ hγ) h'

/-- Equivalence of `IsDomainAsymptoticallyStable` across an `OpenPartialHomeomorph` matching
global forward ODE solutions between `e.source` and `e.target`. -/
theorem isDomainAsymptoticallyStable_iff_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, IsGlobalForwardODESol v₁ e.source y γ →
      IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, IsGlobalForwardODESol v₂ e.target z η →
      IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η)) :
    IsDomainAsymptoticallyStable v₁ e.source x₀ ↔
      IsDomainAsymptoticallyStable v₂ e.target (e x₀) := by
  have hlyap := isDomainLyapunovStable_iff_openPartialHomeomorph e hx₀ hfwd hbwd
  constructor
  · intro h
    obtain ⟨V₁, hV₁_nhds, _, hV₁_conv⟩ :=
      (isDomainAsymptoticallyStable_iff_nhds e.open_source hx₀).mp h |>.2
    rw [isDomainAsymptoticallyStable_iff_nhds e.open_target (e.map_source hx₀)]
    refine ⟨hlyap.mp h.isDomainLyapunovStable, e.symm ⁻¹' V₁ ∩ e.target,
      inter_mem ((e.continuousAt_symm (e.map_source hx₀)).preimage_mem_nhds
        (by rwa [e.left_inv hx₀])) (e.open_target.mem_nhds (e.map_source hx₀)),
      inter_subset_right, fun z hz η hη ↦ ?_⟩
    have hconv := hV₁_conv (e.symm z) hz.1 (e.symm ∘ η) (hbwd z hz.2 η hη)
    have hlim : Tendsto (fun t ↦ e (e.symm (η t))) atTop (𝓝 (e x₀)) :=
      (e.continuousAt hx₀).tendsto.comp hconv
    refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    exact e.right_inv (hη.mem_domain ht)
  · intro h
    obtain ⟨V₂, hV₂_nhds, _, hV₂_conv⟩ :=
      (isDomainAsymptoticallyStable_iff_nhds e.open_target (e.map_source hx₀)).mp h |>.2
    rw [isDomainAsymptoticallyStable_iff_nhds e.open_source hx₀]
    refine ⟨hlyap.mpr h.isDomainLyapunovStable, e ⁻¹' V₂ ∩ e.source,
      inter_mem ((e.continuousAt hx₀).preimage_mem_nhds hV₂_nhds) (e.open_source.mem_nhds hx₀),
      inter_subset_right, fun y hy γ hγ ↦ ?_⟩
    have hconv := hV₂_conv (e y) hy.1 (e ∘ γ) (hfwd y hy.2 γ hγ)
    have hlim : Tendsto (fun t ↦ e.symm (e (γ t))) atTop (𝓝 (e.symm (e x₀))) :=
      (e.continuousAt_symm (e.map_source hx₀)).tendsto.comp hconv
    rw [e.left_inv hx₀] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    exact e.left_inv (hγ.mem_domain ht)

private lemma isGlobalForwardODESol_comp_of_hasFDerivAt {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x))
    {y : E} {γ : ℝ → E} (hγ : IsGlobalForwardODESol v₁ e.source y γ) :
    IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ) := by
  refine isGlobalForwardODESol_iff.mpr
    ⟨congrArg e hγ.apply_zero, fun t ht ↦ e.map_source (hγ.mem_domain ht), fun t ht ↦ ?_⟩
  have hcomp := (hDe (γ t) (hγ.mem_domain ht)).comp_hasDerivWithinAt t (hγ.hasDerivWithinAt ht)
  simpa only [Function.comp_apply, hvec (γ t) (hγ.mem_domain ht)] using hcomp

private lemma isGlobalForwardODESol_symm_comp_of_hasFDerivAt {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hDe_inv : ∀ y ∈ e.target, HasFDerivAt e.symm (De_inv y) y)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x))
    {z : F} {η : ℝ → F} (hη : IsGlobalForwardODESol v₂ e.target z η) :
    IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η) := by
  refine isGlobalForwardODESol_iff.mpr
    ⟨congrArg e.symm hη.apply_zero, fun t ht ↦ e.map_target (hη.mem_domain ht), fun t ht ↦ ?_⟩
  have hηt : η t ∈ e.target := hη.mem_domain ht
  let x : E := e.symm (η t)
  have hx : x ∈ e.source := e.map_target hηt
  have hid : HasFDerivAt (e.symm ∘ e) (De_inv (e x) ∘L De x) x :=
    (hDe_inv (e x) (e.map_source hx)).comp x (hDe x hx)
  have heq_id : e.symm ∘ e =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds hx) fun _ hu ↦ e.left_inv hu
  have hid' : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq heq_id
  have hcomp_id : De_inv (e x) ∘L De x = ContinuousLinearMap.id ℝ E := hid.unique hid'
  have hvec_symm : De_inv (η t) (v₂ (η t)) = v₁ (e.symm (η t)) := by
    change De_inv (η t) (v₂ (η t)) = v₁ x
    rw [← e.right_inv hηt, ← hvec x hx]
    exact DFunLike.congr_fun hcomp_id (v₁ x)
  have hcomp := (hDe_inv (η t) hηt).comp_hasDerivWithinAt t (hη.hasDerivWithinAt ht)
  simpa only [Function.comp_apply, hvec_symm] using hcomp

/-- **Open-domain differentiable conjugacy for domain Lyapunov stability**: if `e` is an
`OpenPartialHomeomorph E F` that is pointwise Fréchet differentiable on `e.source` with pointwise
Fréchet differentiable inverse on `e.target` (no `C¹` continuity is required) pushing `v₁` to `v₂`
(`De x (v₁ x) = v₂ (e x)`), then `x₀ ∈ e.source` is domain-Lyapunov-stable for `(v₁, e.source)` iff
`e x₀` is domain-Lyapunov-stable for `(v₂, e.target)`. -/
theorem isDomainLyapunovStable_iff_diffeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hDe_inv : ∀ y ∈ e.target, HasFDerivAt e.symm (De_inv y) y)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x)) {x₀ : E} (hx₀ : x₀ ∈ e.source) :
    IsDomainLyapunovStable v₁ e.source x₀ ↔ IsDomainLyapunovStable v₂ e.target (e x₀) :=
  isDomainLyapunovStable_iff_openPartialHomeomorph e hx₀
    (fun _ _ _ hγ ↦ isGlobalForwardODESol_comp_of_hasFDerivAt e hDe hvec hγ)
    (fun _ _ _ hη ↦ isGlobalForwardODESol_symm_comp_of_hasFDerivAt e hDe hDe_inv hvec hη)

/-- **Open-domain differentiable conjugacy for domain asymptotic stability** (requiring only
pointwise Fréchet differentiability of `e` on `e.source` and `e.symm` on `e.target`). -/
theorem isDomainAsymptoticallyStable_iff_diffeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hDe_inv : ∀ y ∈ e.target, HasFDerivAt e.symm (De_inv y) y)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x)) {x₀ : E} (hx₀ : x₀ ∈ e.source) :
    IsDomainAsymptoticallyStable v₁ e.source x₀ ↔
      IsDomainAsymptoticallyStable v₂ e.target (e x₀) :=
  isDomainAsymptoticallyStable_iff_openPartialHomeomorph e hx₀
    (fun _ _ _ hγ ↦ isGlobalForwardODESol_comp_of_hasFDerivAt e hDe hvec hγ)
    (fun _ _ _ hη ↦ isGlobalForwardODESol_symm_comp_of_hasFDerivAt e hDe hDe_inv hvec hη)

private def openPartialHomeomorphOfDiffeo {Φ : E → F} {Ψ : F → E} {D₁ : Set E} {D₂ : Set F}
    {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hΦ_maps : MapsTo Φ D₁ D₂) (hΨ_maps : MapsTo Ψ D₂ D₁)
    (hleft : LeftInvOn Ψ Φ D₁) (hright : RightInvOn Ψ Φ D₂)
    (hDe : ∀ x ∈ D₁, HasFDerivAt Φ (De x) x) (hDe_inv : ∀ y ∈ D₂, HasFDerivAt Ψ (De_inv y) y) :
    OpenPartialHomeomorph E F where
  toFun := Φ
  invFun := Ψ
  source := D₁
  target := D₂
  map_source' := hΦ_maps
  map_target' := hΨ_maps
  left_inv' := hleft
  right_inv' := hright
  open_source := hD₁
  open_target := hD₂
  continuousOn_toFun := fun x hx ↦ (hDe x hx).continuousAt.continuousWithinAt
  continuousOn_invFun := fun y hy ↦ (hDe_inv y hy).continuousAt.continuousWithinAt

/-- Unpacked open-domain diffeomorphic conjugacy for `IsDomainLyapunovStable`. -/
theorem isDomainLyapunovStable_iff_open_diffeomorph {v₁ : E → E} {v₂ : F → F}
    {Φ : E → F} {Ψ : F → E} {D₁ : Set E} {D₂ : Set F}
    {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hΦ_maps : MapsTo Φ D₁ D₂) (hΨ_maps : MapsTo Ψ D₂ D₁)
    (hleft : LeftInvOn Ψ Φ D₁) (hright : RightInvOn Ψ Φ D₂)
    (hDe : ∀ x ∈ D₁, HasFDerivAt Φ (De x) x) (hDe_inv : ∀ y ∈ D₂, HasFDerivAt Ψ (De_inv y) y)
    (hvec : ∀ x ∈ D₁, De x (v₁ x) = v₂ (Φ x)) {x₀ : E} (hx₀ : x₀ ∈ D₁) :
    IsDomainLyapunovStable v₁ D₁ x₀ ↔ IsDomainLyapunovStable v₂ D₂ (Φ x₀) :=
  isDomainLyapunovStable_iff_diffeomorph
    (openPartialHomeomorphOfDiffeo hD₁ hD₂ hΦ_maps hΨ_maps hleft hright hDe hDe_inv)
    hDe hDe_inv hvec hx₀

/-- Unpacked open-domain diffeomorphic conjugacy for `IsDomainAsymptoticallyStable`. -/
theorem isDomainAsymptoticallyStable_iff_open_diffeomorph {v₁ : E → E} {v₂ : F → F}
    {Φ : E → F} {Ψ : F → E} {D₁ : Set E} {D₂ : Set F}
    {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hΦ_maps : MapsTo Φ D₁ D₂) (hΨ_maps : MapsTo Ψ D₂ D₁)
    (hleft : LeftInvOn Ψ Φ D₁) (hright : RightInvOn Ψ Φ D₂)
    (hDe : ∀ x ∈ D₁, HasFDerivAt Φ (De x) x) (hDe_inv : ∀ y ∈ D₂, HasFDerivAt Ψ (De_inv y) y)
    (hvec : ∀ x ∈ D₁, De x (v₁ x) = v₂ (Φ x)) {x₀ : E} (hx₀ : x₀ ∈ D₁) :
    IsDomainAsymptoticallyStable v₁ D₁ x₀ ↔ IsDomainAsymptoticallyStable v₂ D₂ (Φ x₀) :=
  isDomainAsymptoticallyStable_iff_diffeomorph
    (openPartialHomeomorphOfDiffeo hD₁ hD₂ hΦ_maps hΨ_maps hleft hright hDe hDe_inv)
    hDe hDe_inv hvec hx₀

/-- Global `Homeomorph` conjugacy for `IsDomainLyapunovStable` on `Set.univ`. -/
theorem isDomainLyapunovStable_iff_homeomorph {v₁ : E → E} {v₂ : F → F} (e : E ≃ₜ F) {x₀ : E}
    (hfwd : ∀ y : E, ∀ γ : ℝ → E, IsGlobalForwardODESol v₁ univ y γ →
      IsGlobalForwardODESol v₂ univ (e y) (e ∘ γ))
    (hbwd : ∀ z : F, ∀ η : ℝ → F, IsGlobalForwardODESol v₂ univ z η →
      IsGlobalForwardODESol v₁ univ (e.symm z) (e.symm ∘ η)) :
    IsDomainLyapunovStable v₁ univ x₀ ↔ IsDomainLyapunovStable v₂ univ (e x₀) :=
  isDomainLyapunovStable_iff_openPartialHomeomorph e.toOpenPartialHomeomorph (mem_univ x₀)
    (fun y _ γ hγ ↦ hfwd y γ hγ) (fun z _ η hη ↦ hbwd z η hη)

/-- Global `Homeomorph` conjugacy for `IsDomainAsymptoticallyStable` on `Set.univ`. -/
theorem isDomainAsymptoticallyStable_iff_homeomorph {v₁ : E → E} {v₂ : F → F} (e : E ≃ₜ F) {x₀ : E}
    (hfwd : ∀ y : E, ∀ γ : ℝ → E, IsGlobalForwardODESol v₁ univ y γ →
      IsGlobalForwardODESol v₂ univ (e y) (e ∘ γ))
    (hbwd : ∀ z : F, ∀ η : ℝ → F, IsGlobalForwardODESol v₂ univ z η →
      IsGlobalForwardODESol v₁ univ (e.symm z) (e.symm ∘ η)) :
    IsDomainAsymptoticallyStable v₁ univ x₀ ↔ IsDomainAsymptoticallyStable v₂ univ (e x₀) :=
  isDomainAsymptoticallyStable_iff_openPartialHomeomorph e.toOpenPartialHomeomorph (mem_univ x₀)
    (fun y _ γ hγ ↦ hfwd y γ hγ) (fun z _ η hη ↦ hbwd z η hη)

end OpenPartialHomeomorphConjugacy

/-! ### 2. Flow Stability and `TauCeti` `Flow` Conjugacy -/

section FlowConjugacy

/-- **Flow Lyapunov stability** of an equilibrium `x₀` for a `Flow ℝ E`: `x₀` is fixed by the flow
(`∀ t, φ t x₀ = x₀`) and for every `ε > 0` there exists `δ > 0` such that orbits starting in
`ball x₀ δ` stay in `ball x₀ ε` for all `t ≥ 0`. -/
def IsFlowLyapunovStable {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E) (x₀ : E) :
    Prop :=
  (∀ t : ℝ, φ t x₀ = x₀) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, ∀ t ≥ 0, dist (φ t y) x₀ < ε

/-- Definitional equality for `IsFlowLyapunovStable`. -/
theorem isFlowLyapunovStable_def {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E)
    (x₀ : E) :
    IsFlowLyapunovStable φ x₀ =
      ((∀ t : ℝ, φ t x₀ = x₀) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, ∀ t ≥ 0, dist (φ t y) x₀ < ε) := by
  rfl

/-- Characterization of `IsFlowLyapunovStable`. -/
theorem isFlowLyapunovStable_iff {E : Type*} [PseudoMetricSpace E] {φ : _root_.Flow ℝ E}
    {x₀ : E} :
    IsFlowLyapunovStable φ x₀ ↔
      (∀ t : ℝ, φ t x₀ = x₀) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, ∀ t ≥ 0, dist (φ t y) x₀ < ε := by
  rfl

/-- A point not fixed by `φ` is never flow-Lyapunov-stable. -/
theorem not_isFlowLyapunovStable_of_not_fixed {E : Type*} [PseudoMetricSpace E]
    {φ : _root_.Flow ℝ E} {x₀ : E} {t : ℝ} (hne : φ t x₀ ≠ x₀) :
    ¬ IsFlowLyapunovStable φ x₀ :=
  fun h ↦ hne (h.1 t)

/-- **Flow asymptotic stability** of `x₀` for a `Flow ℝ E`. -/
def IsFlowAsymptoticallyStable {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E) (x₀ : E) :
    Prop :=
  IsFlowLyapunovStable φ x₀ ∧
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, Tendsto (fun t ↦ φ t y) atTop (𝓝 x₀)

/-- Definitional equality for `IsFlowAsymptoticallyStable`. -/
theorem isFlowAsymptoticallyStable_def {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E)
    (x₀ : E) :
    IsFlowAsymptoticallyStable φ x₀ =
      (IsFlowLyapunovStable φ x₀ ∧
        ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, Tendsto (fun t ↦ φ t y) atTop (𝓝 x₀)) := by
  rfl

/-- Characterization of `IsFlowAsymptoticallyStable`. -/
theorem isFlowAsymptoticallyStable_iff {E : Type*} [PseudoMetricSpace E] {φ : _root_.Flow ℝ E}
    {x₀ : E} :
    IsFlowAsymptoticallyStable φ x₀ ↔
      IsFlowLyapunovStable φ x₀ ∧
        ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, Tendsto (fun t ↦ φ t y) atTop (𝓝 x₀) := by
  rfl

private lemma isFlowLyapunovStable_of_isSemiconjugacy {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {α : _root_.Flow ℝ A} {β : _root_.Flow ℝ B} (g : A ≃ₜ B)
    (hg : _root_.Flow.IsSemiconjugacy g α β) (a₀ : A) (hstab : IsFlowLyapunovStable β (g a₀)) :
    IsFlowLyapunovStable α a₀ := by
  refine ⟨fun t ↦ ?_, fun ε hε ↦ ?_⟩
  · have heq : α t a₀ = g.symm (β t (g a₀)) := by
      rw [g.map_flow_symm hg t (g a₀), g.symm_apply_apply]
    rw [heq, hstab.1 t, g.symm_apply_apply]
  · obtain ⟨ε', hε', hball_ε⟩ :=
      Metric.mem_nhds_iff.mp ((g.symm.continuous.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds a₀ hε)) :
          g.symm ⁻¹' Metric.ball a₀ ε ∈ 𝓝 (g a₀))
    obtain ⟨δ', hδ', hβ⟩ := hstab.2 ε' hε'
    obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp
      (g.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g a₀) hδ'))
    refine ⟨δ, hδ, fun y hy t ht ↦ ?_⟩
    have hlt := hβ (g y) (hball_δ hy) t ht
    have heq : α t y = g.symm (β t (g y)) := by
      rw [g.map_flow_symm hg t (g y), g.symm_apply_apply]
    rw [heq]
    exact hball_ε hlt

/-- A homeomorphic semiconjugacy `_root_.Flow.IsSemiconjugacy e φ ψ` transports flow Lyapunov
stability in both directions. -/
theorem isFlowLyapunovStable_iff_of_isSemiconjugacy {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {φ : _root_.Flow ℝ E} {ψ : _root_.Flow ℝ F} (e : E ≃ₜ F)
    (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x₀ : E) :
    IsFlowLyapunovStable φ x₀ ↔ IsFlowLyapunovStable ψ (e x₀) := by
  refine ⟨fun h ↦ ?_, isFlowLyapunovStable_of_isSemiconjugacy e hconj x₀⟩
  have hconj_symm : _root_.Flow.IsSemiconjugacy e.symm ψ φ :=
    ⟨e.symm.continuous, e.symm.surjective, fun t z ↦ e.map_flow_symm hconj t z⟩
  have h' : IsFlowLyapunovStable φ (e.symm (e x₀)) := by
    simpa only [e.symm_apply_apply] using h
  exact isFlowLyapunovStable_of_isSemiconjugacy e.symm hconj_symm (e x₀) h'

/-- A homeomorphic semiconjugacy transports flow asymptotic stability in both directions, linking
`TauCeti`'s `Homeomorph.tendsto_flow_iff`. -/
theorem isFlowAsymptoticallyStable_iff_of_isSemiconjugacy {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {φ : _root_.Flow ℝ E} {ψ : _root_.Flow ℝ F} (e : E ≃ₜ F)
    (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x₀ : E) :
    IsFlowAsymptoticallyStable φ x₀ ↔ IsFlowAsymptoticallyStable ψ (e x₀) := by
  have hlyap := isFlowLyapunovStable_iff_of_isSemiconjugacy e hconj x₀
  refine and_congr hlyap ⟨fun ⟨δ, hδ, hconv⟩ ↦ ?_, fun ⟨δ, hδ, hconv⟩ ↦ ?_⟩
  · obtain ⟨δ', hδ', hball⟩ :=
      Metric.mem_nhds_iff.mp (e.symm.continuous.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds x₀ hδ) :
          e.symm ⁻¹' Metric.ball x₀ δ ∈ 𝓝 (e x₀))
    refine ⟨δ', hδ', fun z hz ↦ ?_⟩
    have hlim := (e.tendsto_flow_iff hconj (l := atTop) (x := x₀) (y := e.symm z)).mpr
      (hconv (e.symm z) (hball hz))
    simpa only [e.apply_symm_apply] using hlim
  · obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.mp
      (e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (e x₀) hδ))
    refine ⟨δ', hδ', fun y hy ↦ ?_⟩
    exact (e.tendsto_flow_iff hconj (l := atTop) (x := x₀) (y := y)).mp (hconv (e y) (hball hy))

/-- For a globally Lipschitz vector field `v` on a Banach space, flow Lyapunov stability of
`TauCeti.flowOfLipschitz v hv` coincides with `IsDomainLyapunovStable v Set.univ`. -/
theorem isFlowLyapunovStable_flowOfLipschitz_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) :
    IsFlowLyapunovStable (TauCeti.flowOfLipschitz v hv) x₀ ↔
      IsDomainLyapunovStable v univ x₀ := by
  have hsol : ∀ y : E,
      IsGlobalForwardODESol v univ y (fun t ↦ TauCeti.flowOfLipschitz v hv t y) :=
    fun y ↦ isGlobalForwardODESol_iff.mpr ⟨by simp, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv y t).hasDerivWithinAt⟩
  have huniq : ∀ y : E, ∀ γ : ℝ → E, IsGlobalForwardODESol v univ y γ →
      ∀ t ≥ 0, γ t = TauCeti.flowOfLipschitz v hv t y := fun y γ hγ t ht ↦
    eqOn_Ici_of_locallyLipschitzOn hv.locallyLipschitz.locallyLipschitzOn hγ (hsol y) ht
  constructor
  · intro ⟨hfix_flow, hbound_flow⟩
    have hfix : IsFixedPoint v x₀ := by
      have hd1 : HasDerivAt (fun t ↦ TauCeti.flowOfLipschitz v hv t x₀) (v x₀) 0 := by
        simpa using TauCeti.hasDerivAt_flowOfLipschitz hv x₀ 0
      have hd0 : HasDerivAt (fun t ↦ TauCeti.flowOfLipschitz v hv t x₀) 0 0 :=
        (hasDerivAt_const 0 x₀).congr_of_eventuallyEq (Filter.Eventually.of_forall hfix_flow)
      exact isFixedPoint_iff.mpr (hd1.unique hd0)
    refine isDomainLyapunovStable_iff.mpr ⟨mem_univ x₀, hfix, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hbound⟩ := hbound_flow ε hε
    refine ⟨δ, hδ, fun y _ ↦ ⟨_, hsol y⟩, fun y hy γ hγ t ht ↦ ?_⟩
    rw [huniq y γ hγ t ht]
    exact hbound y hy.1 t ht
  · intro h
    obtain ⟨_, hfix, hbound_ode⟩ := isDomainLyapunovStable_iff.mp h
    have hconst : IsGlobalForwardODESol v univ x₀ (fun _ ↦ x₀) :=
      isGlobalForwardODESol_const_of_isFixedPoint (mem_univ x₀) hfix
    have hfix_nonneg : ∀ t ≥ 0, TauCeti.flowOfLipschitz v hv t x₀ = x₀ := fun t ht ↦
      (huniq x₀ (fun _ ↦ x₀) hconst t ht).symm
    refine isFlowLyapunovStable_iff.mpr ⟨fun t ↦ ?_, fun ε hε ↦ ?_⟩
    · rcases le_total 0 t with ht | ht
      · exact hfix_nonneg t ht
      · have hneg : TauCeti.flowOfLipschitz v hv (-t) x₀ = x₀ :=
          hfix_nonneg (-t) (neg_nonneg.mpr ht)
        calc TauCeti.flowOfLipschitz v hv t x₀
            = TauCeti.flowOfLipschitz v hv t (TauCeti.flowOfLipschitz v hv (-t) x₀) := by
              rw [hneg]
          _ = TauCeti.flowOfLipschitz v hv (t + -t) x₀ :=
              ((TauCeti.flowOfLipschitz v hv).map_add t (-t) x₀).symm
          _ = x₀ := by simp
    · obtain ⟨δ, hδ, _, hbound⟩ := hbound_ode ε hε
      exact ⟨δ, hδ, fun y hy t ht ↦ hbound y ⟨hy, mem_univ _⟩ _ (hsol y) t ht⟩

/-- For a globally Lipschitz vector field `v` on a Banach space, flow asymptotic stability of
`TauCeti.flowOfLipschitz v hv` coincides with `IsDomainAsymptoticallyStable v Set.univ`. -/
theorem isFlowAsymptoticallyStable_flowOfLipschitz_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) :
    IsFlowAsymptoticallyStable (TauCeti.flowOfLipschitz v hv) x₀ ↔
      IsDomainAsymptoticallyStable v univ x₀ := by
  have hsol : ∀ y : E,
      IsGlobalForwardODESol v univ y (fun t ↦ TauCeti.flowOfLipschitz v hv t y) :=
    fun y ↦ isGlobalForwardODESol_iff.mpr ⟨by simp, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv y t).hasDerivWithinAt⟩
  have huniq : ∀ y : E, ∀ γ : ℝ → E, IsGlobalForwardODESol v univ y γ →
      ∀ t ≥ 0, γ t = TauCeti.flowOfLipschitz v hv t y := fun y γ hγ t ht ↦
    eqOn_Ici_of_locallyLipschitzOn hv.locallyLipschitz.locallyLipschitzOn hγ (hsol y) ht
  rw [isFlowAsymptoticallyStable_iff, isDomainAsymptoticallyStable_iff]
  refine and_congr (isFlowLyapunovStable_flowOfLipschitz_iff hv x₀) ⟨fun ⟨δ, hδ, h⟩ ↦ ?_,
    fun ⟨δ, hδ, h⟩ ↦ ?_⟩
  · refine ⟨δ, hδ, fun y hy γ hγ ↦ ?_⟩
    exact (h y hy.1).congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (huniq y γ hγ t ht).symm⟩)
  · exact ⟨δ, hδ, fun y hy ↦ h y ⟨hy, mem_univ _⟩ _ (hsol y)⟩

end FlowConjugacy

/-! ### 3. Example -/

section Examples

/-- Conjugating `x' = -x` on `ℝ` through `exp : ℝ → (0, ∞)` (with inverse `log`) establishes
domain asymptotic stability of the equilibrium `1` for the nonlinear ODE `y' = -y log y` on
`(0, ∞)`. -/
theorem isDomainAsymptoticallyStable_neg_mul_log :
    IsDomainAsymptoticallyStable (fun y : ℝ ↦ -(y * Real.log y)) (Ioi (0 : ℝ)) 1 := by
  have hconj :=
    (isDomainAsymptoticallyStable_iff_open_diffeomorph
      (v₁ := fun x : ℝ ↦ -x) (v₂ := fun y : ℝ ↦ -(y * Real.log y))
      (Φ := Real.exp) (Ψ := Real.log) (D₁ := univ) (D₂ := Ioi (0 : ℝ))
      (De := fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.exp x))
      (De_inv := fun y : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ y⁻¹)
      isOpen_univ isOpen_Ioi
      (fun x _ ↦ Real.exp_pos x) (fun _ _ ↦ mem_univ _)
      (fun x _ ↦ Real.log_exp x) (fun y hy ↦ Real.exp_log hy)
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasFDerivAt)
      (fun y hy ↦ (Real.hasDerivAt_log (ne_of_gt hy)).hasFDerivAt)
      (fun x _ ↦ by
        simp [ContinuousLinearMap.toSpanSingleton_apply, Real.log_exp, mul_comm])
      (mem_univ (0 : ℝ))).mp isDomainAsymptoticallyStable_neg_id
  simpa only [Real.exp_zero] using hconj

end Examples

end ODE
