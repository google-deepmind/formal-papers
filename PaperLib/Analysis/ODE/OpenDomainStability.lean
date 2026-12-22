/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Local Stability, Chetaev Instability, and Basins of Attraction on Open Domains

Domain-restricted autonomous ODE stability, Chetaev instability, and open-domain basin theory
for vector fields `v : E → E` on an open subset `Ω ⊆ E` of a real normed or Banach space `E`:

1. **Open-domain stability predicates & basin of attraction**:
   - `ODE.IsLocalLyapunovStableOn v Ω x₀`, `ODE.IsLocalAsympStableOn v Ω x₀`,
     `ODE.IsLocalUnstableOn v Ω x₀`, and `ODE.stableBasinOn v Ω p`
     (`{x₀ ∈ Ω | ∃ x, ODE.IsGlobalForwardODESol v Ω x₀ x ∧ Filter.Tendsto x Filter.atTop (𝓝 p)}`),
     with `_def`/`_iff` APIs, equivalence transfer under `e : E ≃L[ℝ] F`, isometric reflection
     invariance, and bridge lemmas to `ODE.IsLyapunovStable` / `ODE.IsLocallyAsymptoticallyStable`.
2. **Chetaev's instability theorem (`ODE.isLocalUnstableOn_of_chetaev`)**:
   on any proper real Banach space `E`, if `v` is locally Lipschitz near `x₀ ∈ Ω`, `V : E → ℝ` is
   Fréchet differentiable on `Metric.ball x₀ r ⊆ Ω`,
   `x₀ ∈ closure {z ∈ Metric.ball x₀ r | 0 < V z}`,
   and `c * V z ≤ fderiv ℝ V z (v z)` (`0 < c`) throughout `Metric.ball x₀ r`, then `x₀` is
   locally unstable (`ODE.IsLocalUnstableOn v Ω x₀`, and hence not Lyapunov stable).
3. **Open-domain linearization & openness of basins**:
   - `ODE.isLocalAsympStableOn_of_hasFDerivAt_hurwitz`: planar Hurwitz stability on open `Ω ∋ x₀`;
   - `ODE.isLocalUnstableOn_of_hasFDerivAt_det_neg`: planar negative-determinant saddle instability
     on open `Ω ∋ x₀`;
   - `ODE.isOpen_stableBasinOn`: open-domain continuous dependence via `TauCeti`'s open-submanifold
     maximal flow proves `IsOpen (ODE.stableBasinOn v Ω p)` when `v` is `C¹` on open `Ω` and `p`
     is locally asymptotically stable on `Ω`.

## Main declarations

* `ODE.IsLocalLyapunovStableOn`, `ODE.IsLocalAsympStableOn`, `ODE.IsLocalUnstableOn`,
  `ODE.stableBasinOn`.
* `ODE.isLocalLyapunovStableOn_conj_iff`, `ODE.isLocalAsympStableOn_conj_iff`,
  `ODE.isLocalUnstableOn_conj_iff`, `ODE.isLocalUnstableOn_of_isometry`.
* `ODE.isLocalUnstableOn_of_chetaev`, `ODE.not_isLocalLyapunovStableOn_of_isLocalUnstableOn`.
* `ODE.isLocalAsympStableOn_of_hasFDerivAt_hurwitz`, `ODE.isLocalUnstableOn_of_hasFDerivAt_det_neg`,
  `ODE.isOpen_stableBasinOn`.

## References

* Eduardo D. Sontag, *A note on bistability of a two-gene competitive system*, arXiv:2609.27270
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Manifold Metric Set Topology
open scoped ContDiff NNReal Topology

noncomputable section

namespace ODE

/-! ### 1. Open-Domain Stability Predicates, Equivariance, and Basin of Attraction -/

section OpenStabilityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equilibrium `x₀ ∈ Ω` (`v x₀ = 0`) of `v : E → E` is **Lyapunov stable on `Ω`** if for every
`ε > 0` there exists `δ > 0` such that every local forward ODE solution on `[0, T]` (`T ≥ 0`)
inside `Ω` starting within `δ` of `x₀` stays within `ε` of `x₀` on `[0, T]`. -/
@[expose]
def IsLocalLyapunovStableOn (v : E → E) (Ω : Set E) (x₀ : E) : Prop :=
  x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
    IsLocalForwardODESol v Ω (x 0) T x → ‖x 0 - x₀‖ < δ → ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε

theorem isLocalLyapunovStableOn_def (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalLyapunovStableOn v Ω x₀ =
      (x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
        IsLocalForwardODESol v Ω (x 0) T x → ‖x 0 - x₀‖ < δ →
        ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε) := rfl

theorem isLocalLyapunovStableOn_iff {v : E → E} {Ω : Set E} {x₀ : E} :
    IsLocalLyapunovStableOn v Ω x₀ ↔
      x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E,
        IsLocalForwardODESol v Ω (x 0) T x → ‖x 0 - x₀‖ < δ →
        ∀ t ∈ Icc 0 T, ‖x t - x₀‖ < ε := Iff.rfl

/-- An equilibrium `x₀ ∈ Ω` is **locally asymptotically stable on `Ω`** if it is Lyapunov stable on
`Ω` and there exists `δ > 0` such that every global forward ODE solution inside `Ω` starting within
`δ` of `x₀` converges to `x₀` as `t → +∞`. -/
@[expose]
def IsLocalAsympStableOn (v : E → E) (Ω : Set E) (x₀ : E) : Prop :=
  IsLocalLyapunovStableOn v Ω x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
    IsGlobalForwardODESol v Ω (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀)

theorem isLocalAsympStableOn_def (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalAsympStableOn v Ω x₀ =
      (IsLocalLyapunovStableOn v Ω x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
        IsGlobalForwardODESol v Ω (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀)) := rfl

theorem isLocalAsympStableOn_iff {v : E → E} {Ω : Set E} {x₀ : E} :
    IsLocalAsympStableOn v Ω x₀ ↔
      IsLocalLyapunovStableOn v Ω x₀ ∧ ∃ δ > 0, ∀ x : ℝ → E,
        IsGlobalForwardODESol v Ω (x 0) x → ‖x 0 - x₀‖ < δ → Tendsto x atTop (𝓝 x₀) := Iff.rfl

/-- An equilibrium `x₀ ∈ Ω` (`v x₀ = 0`) is **unstable on `Ω`** if there exists `ε > 0` such that
for every `δ > 0` there exist `T ≥ 0` and a local forward ODE solution `x` on `[0, T]` inside `Ω`
with `‖x 0 - x₀‖ < δ` and `ε ≤ ‖x T - x₀‖`. -/
@[expose]
def IsLocalUnstableOn (v : E → E) (Ω : Set E) (x₀ : E) : Prop :=
  x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∃ ε > 0, ∀ δ > 0, ∃ T ≥ 0, ∃ x : ℝ → E,
    IsLocalForwardODESol v Ω (x 0) T x ∧ ‖x 0 - x₀‖ < δ ∧ ε ≤ ‖x T - x₀‖

theorem isLocalUnstableOn_def (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalUnstableOn v Ω x₀ =
      (x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∃ ε > 0, ∀ δ > 0, ∃ T ≥ 0, ∃ x : ℝ → E,
        IsLocalForwardODESol v Ω (x 0) T x ∧ ‖x 0 - x₀‖ < δ ∧ ε ≤ ‖x T - x₀‖) := rfl

theorem isLocalUnstableOn_iff {v : E → E} {Ω : Set E} {x₀ : E} :
    IsLocalUnstableOn v Ω x₀ ↔
      x₀ ∈ Ω ∧ v x₀ = 0 ∧ ∃ ε > 0, ∀ δ > 0, ∃ T ≥ 0, ∃ x : ℝ → E,
        IsLocalForwardODESol v Ω (x 0) T x ∧ ‖x 0 - x₀‖ < δ ∧ ε ≤ ‖x T - x₀‖ := Iff.rfl

/-- Instability on `Ω` rules out Lyapunov stability on `Ω`. -/
theorem not_isLocalLyapunovStableOn_of_isLocalUnstableOn {v : E → E} {Ω : Set E} {x₀ : E}
    (h : IsLocalUnstableOn v Ω x₀) : ¬ IsLocalLyapunovStableOn v Ω x₀ := by
  intro hstab
  obtain ⟨_, _, ε, hε, hinst⟩ := h
  obtain ⟨δ, hδ, hstab'⟩ := hstab.2.2 ε hε
  obtain ⟨T, hT, x, hx, h0, hTge⟩ := hinst δ hδ
  exact absurd (hstab' T hT x hx h0 T ⟨hT, le_rfl⟩) (not_lt.mpr hTge)

/-- Enlarging the domain preserves `ODE.IsLocalUnstableOn`. -/
theorem IsLocalUnstableOn.mono_domain {v : E → E} {Ω Ω' : Set E} {x₀ : E}
    (h : IsLocalUnstableOn v Ω x₀) (hsub : Ω ⊆ Ω') : IsLocalUnstableOn v Ω' x₀ :=
  let ⟨hx₀, hv0, ε, hε, hinst⟩ := h
  ⟨hsub hx₀, hv0, ε, hε, fun δ hδ ↦
    let ⟨T, hT, x, hx, h0, hTge⟩ := hinst δ hδ
    ⟨T, hT, x, hx.mono_domain hsub, h0, hTge⟩⟩

/-- Shrinking the domain preserves `ODE.IsLocalLyapunovStableOn`. -/
theorem IsLocalLyapunovStableOn.mono_domain {v : E → E} {Ω Ω' : Set E} {x₀ : E}
    (h : IsLocalLyapunovStableOn v Ω' x₀) (hsub : Ω ⊆ Ω') (hx₀ : x₀ ∈ Ω) :
    IsLocalLyapunovStableOn v Ω x₀ :=
  ⟨hx₀, h.2.1, fun ε hε ↦ let ⟨δ, hδ, hs⟩ := h.2.2 ε hε; ⟨δ, hδ, fun T hT x hx h0 t ht ↦
    hs T hT x (hx.mono_domain hsub) h0 t ht⟩⟩

/-- The **stable basin of attraction** of `p` in `Ω`: the set of initial states `x₀ ∈ Ω` admitting
a global forward solution `x` on `[0, ∞)` inside `Ω` converging to `p` as `t → +∞`. -/
@[expose]
def stableBasinOn (v : E → E) (Ω : Set E) (p : E) : Set E :=
  {x₀ ∈ Ω | ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ Tendsto x atTop (𝓝 p)}

theorem stableBasinOn_def (v : E → E) (Ω : Set E) (p : E) :
    stableBasinOn v Ω p =
      {x₀ ∈ Ω | ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ Tendsto x atTop (𝓝 p)} := rfl

theorem mem_stableBasinOn_iff {v : E → E} {Ω : Set E} {p x₀ : E} :
    x₀ ∈ stableBasinOn v Ω p ↔
      x₀ ∈ Ω ∧ ∃ x : ℝ → E, IsGlobalForwardODESol v Ω x₀ x ∧ Tendsto x atTop (𝓝 p) := Iff.rfl

/-- An equilibrium `p ∈ Ω` always belongs to its own stable basin `ODE.stableBasinOn v Ω p`. -/
theorem mem_stableBasinOn_self {v : E → E} {Ω : Set E} {p : E} (hpΩ : p ∈ Ω) (hp0 : v p = 0) :
    p ∈ stableBasinOn v Ω p :=
  ⟨hpΩ, fun _ ↦ p, ⟨rfl, fun _ _ ↦ hpΩ, fun t _ ↦ by
    simpa [hp0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) p⟩, tendsto_const_nhds⟩

/-- Monotonicity of `ODE.stableBasinOn` under domain inclusion `Ω₁ ⊆ Ω₂`. -/
theorem stableBasinOn_mono {v : E → E} {Ω₁ Ω₂ : Set E} {p : E} (hsub : Ω₁ ⊆ Ω₂) :
    stableBasinOn v Ω₁ p ⊆ stableBasinOn v Ω₂ p := fun _ ⟨hx₀, x, hx, hlim⟩ ↦
  ⟨hsub hx₀, x, hx.mono_domain hsub, hlim⟩

/-- Transfer between `ODE.IsLyapunovStable` on `Set.univ` and `ODE.IsLocalLyapunovStableOn` on an
open neighborhood `Ω` of `x₀`. -/
theorem isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen {v : E → E} {Ω : Set E} {x₀ : E}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) :
    IsLocalLyapunovStableOn v Ω x₀ ↔ IsLyapunovStable v x₀ := by
  refine ⟨fun h ↦ ⟨h.2.1, fun ε hε ↦ ?_⟩,
    fun h ↦ ⟨hx₀, h.1, fun ε hε ↦ let ⟨δ, hδ, hs⟩ := h.2 ε hε; ⟨δ, hδ, fun T hT x hx h0 t ht ↦
      hs T hT x (hx.mono_domain (subset_univ _)) h0 t ht⟩⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r' : ℝ := min ε (r / 2)
  have hr' : 0 < r' := lt_min hε (half_pos hr)
  obtain ⟨δ, hδ, hs⟩ := h.2.2 r' hr'
  refine ⟨min δ r', lt_min hδ hr', fun T hT x hx h0 t ht ↦ ?_⟩
  have hmem_half : ∀ s ∈ Icc 0 T, ‖x s - x₀‖ < r' := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, ht₁_ge⟩ := hnot
    let S : Set ℝ := {s ∈ Icc 0 T | r' ≤ ‖x s - x₀‖}
    have hS_cl : IsClosed S :=
      ((hx.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_cl.csInf_mem ⟨t₁, ht₁, ht₁_ge⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0τ ↦ by
      linarith [h0.trans_le (min_le_right _ _), h0τ ▸ hτ_mem.2]
    have hτ_lt_r : ∀ s ∈ Icc 0 τ, x s ∈ Ω := fun s hs' ↦ by
      have hs_le : ‖x s - x₀‖ ≤ r' := by
        by_cases heq : s = τ
        · subst heq
          have hcont_at : ContinuousWithinAt (fun u ↦ ‖x u - x₀‖) (Ioo 0 τ) τ :=
            ((hx.continuousOn τ hτ_mem.1).sub continuousWithinAt_const).norm.mono
              (fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hτ_mem.1.2⟩)
          have hne_nb : (𝓝[Ioo 0 τ] τ).NeBot := by
            rw [nhdsWithin_Ioo_eq_nhdsLT hτ_pos]; infer_instance
          have hbefore_lt : ∀ u ∈ Ioo 0 τ, ‖x u - x₀‖ < r' := fun u hu ↦ by
            by_contra hge; push Not at hge
            exact absurd (csInf_le ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
              ⟨⟨hu.1.le, hu.2.le.trans hτ_mem.1.2⟩, hge⟩) (not_le_of_gt hu.2)
          exact le_of_tendsto hcont_at
            (eventually_nhdsWithin_of_forall fun u hu ↦ (hbefore_lt u hu).le)
        · have hs_lt : ‖x s - x₀‖ < r' := by
            by_contra hge; push Not at hge
            exact absurd (csInf_le ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
              ⟨⟨hs'.1, hs'.2.trans hτ_mem.1.2⟩, hge⟩)
              (not_le_of_gt (lt_of_le_of_ne hs'.2 heq))
          exact hs_lt.le
      exact hball (by rw [Metric.mem_ball, dist_eq_norm]
                      exact hs_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))
    have hxτ : IsLocalForwardODESol v Ω (x 0) τ x :=
      ⟨hτ_pos.le, rfl, hτ_lt_r, fun u hu ↦
        (hx.hasDerivWithinAt ⟨hu.1, hu.2.trans hτ_mem.1.2⟩).mono
          (Icc_subset_Icc_right hτ_mem.1.2)⟩
    have hlt_tau := hs τ hτ_pos.le x hxτ (h0.trans_le (min_le_left _ _)) τ ⟨hτ_pos.le, le_rfl⟩
    linarith [hτ_mem.2]
  exact (hmem_half t ht).trans_le (min_le_left _ _)

/-- Transfer between `ODE.IsLocallyAsymptoticallyStable` on `Set.univ` and
`ODE.IsLocalAsympStableOn` on an open neighborhood `Ω` of `x₀`. -/
theorem isLocalAsympStableOn_iff_isLocallyAsymptoticallyStable_of_isOpen {v : E → E} {Ω : Set E}
    {x₀ : E} (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) :
    IsLocalAsympStableOn v Ω x₀ ↔ IsLocallyAsymptoticallyStable v x₀ := by
  refine ⟨fun ⟨hlyap, δ, hδ, hattr⟩ ↦
      ⟨(isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀).mp hlyap, ?_⟩,
    fun ⟨hlyap, δ, hδ, hattr⟩ ↦
      ⟨(isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀).mpr hlyap, δ, hδ,
        fun x hx h0 ↦ hattr x (hx.mono_domain (subset_univ _)) h0⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨δ₁, hδ₁, hstay⟩ :=
    ((isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀).mp hlyap).norm_lt_of_global hr
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun x hx h0 ↦ ?_⟩
  refine hattr x ⟨rfl, fun t ht ↦ hball ?_, fun t ht ↦ hx.hasDerivWithinAt ht⟩
    (h0.trans_le (min_le_left _ _))
  rw [Metric.mem_ball, dist_eq_norm]
  exact hstay x hx (h0.trans_le (min_le_right _ _)) t ht

end OpenStabilityDefs

section OpenStabilityEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_cle_sub_lt (e : E ≃L[ℝ] F) {u v : E} {r : ℝ}
    (h : ‖u - v‖ < r / (‖(e : E →L[ℝ] F)‖ + 1)) : ‖e u - e v‖ < r := by
  have he : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  calc ‖e u - e v‖ = ‖(e : E →L[ℝ] F) (u - v)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖u - v‖ :=
        ((e : E →L[ℝ] F).le_opNorm _).trans (by nlinarith [norm_nonneg (u - v)])
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (r / (‖(e : E →L[ℝ] F)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r he.ne'

private lemma isLocalForwardODESol_conj (e : E ≃L[ℝ] F) {v : E → E} {Ω : Set E} {T : ℝ}
    {y : ℝ → F} (hy : IsLocalForwardODESol (fun z ↦ e (v (e.symm z))) (e '' Ω) (y 0) T y) :
    IsLocalForwardODESol v Ω (e.symm (y 0)) T (fun s ↦ e.symm (y s)) :=
  ⟨hy.nonneg, rfl, fun t ht ↦ by
    obtain ⟨w, hw, hweq⟩ := hy.mem_domain ht
    simpa [← hweq] using hw,
  fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩

private lemma isGlobalForwardODESol_conj (e : E ≃L[ℝ] F) {v : E → E} {Ω : Set E}
    {y : ℝ → F} (hy : IsGlobalForwardODESol (fun z ↦ e (v (e.symm z))) (e '' Ω) (y 0) y) :
    IsGlobalForwardODESol v Ω (e.symm (y 0)) (fun s ↦ e.symm (y s)) :=
  ⟨rfl, fun t ht ↦ by
    obtain ⟨w, hw, hweq⟩ := hy.mem_domain ht
    simpa [← hweq] using hw,
  fun s hs ↦ by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩

private lemma isLocalLyapunovStableOn_conj_of (e : E ≃L[ℝ] F) {v : E → E} {Ω : Set E} {x₀ : E}
    (hv : IsLocalLyapunovStableOn v Ω x₀) :
    IsLocalLyapunovStableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) := by
  refine ⟨⟨x₀, hv.1, rfl⟩, by dsimp only; rw [e.symm_apply_apply, hv.2.1, map_zero],
    fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := hv.2.2 (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity),
    fun T hT y hy h0 t ht ↦ ?_⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using norm_cle_sub_lt e
    (hstab T hT (fun s ↦ e.symm (y s)) (isLocalForwardODESol_conj e hy)
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt e.symm h0) t ht)

/-- Conjugation by a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
`ODE.IsLocalLyapunovStableOn`. -/
theorem isLocalLyapunovStableOn_conj_iff (e : E ≃L[ℝ] F) (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalLyapunovStableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) ↔
      IsLocalLyapunovStableOn v Ω x₀ := by
  refine ⟨fun h ↦ ?_, isLocalLyapunovStableOn_conj_of e⟩
  have h' := isLocalLyapunovStableOn_conj_of e.symm h
  simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply, Set.image_image, Set.image_id'] using h'

private lemma isLocalAsympStableOn_conj_of (e : E ≃L[ℝ] F) {v : E → E} {Ω : Set E} {x₀ : E}
    (hv : IsLocalAsympStableOn v Ω x₀) :
    IsLocalAsympStableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) := by
  refine ⟨isLocalLyapunovStableOn_conj_of e hv.1, ?_⟩
  obtain ⟨δ, hδ, hattr⟩ := hv.2
  refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity), fun y hy h0 ↦ ?_⟩
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (e.continuous.tendsto x₀).comp (hattr (fun s ↦ e.symm (y s)) (isGlobalForwardODESol_conj e hy)
      (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using norm_cle_sub_lt e.symm h0))

/-- Conjugation by a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
`ODE.IsLocalAsympStableOn`. -/
theorem isLocalAsympStableOn_conj_iff (e : E ≃L[ℝ] F) (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalAsympStableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) ↔
      IsLocalAsympStableOn v Ω x₀ := by
  refine ⟨fun h ↦ ?_, isLocalAsympStableOn_conj_of e⟩
  have h' := isLocalAsympStableOn_conj_of e.symm h
  simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply, Set.image_image, Set.image_id'] using h'

private lemma isLocalUnstableOn_conj_of (e : E ≃L[ℝ] F) {v : E → E} {Ω : Set E} {x₀ : E}
    (hv : IsLocalUnstableOn v Ω x₀) :
    IsLocalUnstableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) := by
  obtain ⟨hx₀, hv0, ε, hε, hinst⟩ := hv
  refine ⟨⟨x₀, hx₀, rfl⟩, by dsimp only; rw [e.symm_apply_apply, hv0, map_zero],
    ε / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hε (by positivity), fun δ hδ ↦ ?_⟩
  obtain ⟨T, hT, x, hx, h0, hTge⟩ :=
    hinst (δ / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hδ (by positivity))
  refine ⟨T, hT, fun s ↦ e (x s), ⟨hx.nonneg, rfl, fun t ht ↦ ⟨x t, hx.mem_domain ht, rfl⟩,
    fun t ht ↦ by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using
        e.hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)⟩,
    norm_cle_sub_lt e h0, ?_⟩
  by_contra hlt; push Not at hlt
  have hle : ‖e.symm (e (x T)) - e.symm (e x₀)‖ < ε := norm_cle_sub_lt e.symm hlt
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hle
  linarith

/-- Conjugation by a continuous linear equivalence `e : E ≃L[ℝ] F` preserves
`ODE.IsLocalUnstableOn`. This transfers exact-norm instability seamlessly between `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)` via `EuclideanSpace.equiv (Fin 2) ℝ`. -/
theorem isLocalUnstableOn_conj_iff (e : E ≃L[ℝ] F) (v : E → E) (Ω : Set E) (x₀ : E) :
    IsLocalUnstableOn (fun y ↦ e (v (e.symm y))) (e '' Ω) (e x₀) ↔
      IsLocalUnstableOn v Ω x₀ := by
  refine ⟨fun h ↦ ?_, isLocalUnstableOn_conj_of e⟩
  have h' := isLocalUnstableOn_conj_of e.symm h
  simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply, Set.image_image, Set.image_id'] using h'

/-- Any isometric affine map `ρ : E → E` with derivative `L : E ≃L[ℝ] E` intertwining `v`
(`∀ p, v (ρ p) = L (v p)` and `ρ '' Ω ⊆ Ω'`) preserves local instability from `x₀` to `ρ x₀`. -/
theorem isLocalUnstableOn_of_isometry {v : E → E} {Ω Ω' : Set E} {x₀ : E}
    (ρ : E → E) (L : E ≃L[ℝ] E) (hρ_isom : Isometry ρ)
    (hρ_deriv : ∀ p, HasFDerivAt ρ (L : E →L[ℝ] E) p)
    (hρ_v : ∀ p, v (ρ p) = L (v p)) (hρ_Ω : ρ '' Ω ⊆ Ω')
    (hinst : IsLocalUnstableOn v Ω x₀) :
    IsLocalUnstableOn v Ω' (ρ x₀) := by
  obtain ⟨hx₀, hv0, ε, hε, hinst'⟩ := hinst
  refine ⟨hρ_Ω ⟨x₀, hx₀, rfl⟩, by rw [hρ_v, hv0, map_zero], ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨T, hT, x, hx, h0, hTge⟩ := hinst' δ hδ
  refine ⟨T, hT, fun t ↦ ρ (x t), ⟨hT, rfl, fun t ht ↦ hρ_Ω ⟨x t, hx.mem_domain ht, rfl⟩,
    fun t ht ↦ by
      rw [hρ_v (x t)]
      exact (hρ_deriv (x t)).comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)⟩, ?_, ?_⟩
  · simpa only [← dist_eq_norm, hρ_isom.dist_eq] using h0
  · simpa only [← dist_eq_norm, hρ_isom.dist_eq] using hTge

end OpenStabilityEquiv

/-! ### 2. Chetaev's Instability Theorem -/

section ChetaevInstability

/-- **Chetaev's instability theorem**:
on a proper real Banach space `E` (in particular any finite-dimensional real normed space such as
`ℝ × ℝ` or `EuclideanSpace ℝ (Fin 2)`), let `x₀ ∈ Ω` be an equilibrium (`v x₀ = 0`) where `v` is
locally Lipschitz on `Ω`. If `V : E → ℝ` is differentiable on `Metric.ball x₀ r ⊆ Ω` (`r > 0`),
`x₀` lies in the closure of `{z ∈ Metric.ball x₀ r | 0 < V z}`, and `c * V z ≤ fderiv ℝ V z (v z)`
(`c > 0`) on `{z ∈ Metric.ball x₀ r | 0 < V z}` (or all of `Metric.ball x₀ r`), then `x₀` is
unstable on `Ω` (`ODE.IsLocalUnstableOn v Ω x₀`). -/
theorem isLocalUnstableOn_of_chetaev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {v : E → E} {Ω : Set E} {x₀ : E} {V : E → ℝ} {r c : ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hv0 : v x₀ = 0) (hlip : LocallyLipschitzOn Ω v)
    (hr : 0 < r) (hball_sub : Metric.ball x₀ r ⊆ Ω)
    (hV_cont : ContinuousOn V (Metric.closedBall x₀ (r / 2)))
    (hV_diff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ V z)
    (hc : 0 < c)
    (hV_dot : ∀ z ∈ Metric.ball x₀ r, 0 < V z → c * V z ≤ fderiv ℝ V z (v z))
    (hV_pos_near : x₀ ∈ closure {z ∈ Metric.ball x₀ r | 0 < V z}) :
    IsLocalUnstableOn v Ω x₀ := by
  classical
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hr'_lt : r' < r := half_lt_self hr
  have hcball_sub : Metric.closedBall x₀ r' ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball hr'_lt
  have hK_comp : IsCompact (Metric.closedBall x₀ r') := isCompact_closedBall x₀ r'
  obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image hV_cont
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV_le_M : ∀ z ∈ Metric.closedBall x₀ r', V z ≤ M := fun z hz ↦
    (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  refine ⟨hx₀, hv0, r', hr', fun δ hδ ↦ ?_⟩
  let δ' : ℝ := min δ r'
  have hδ' : 0 < δ' := lt_min hδ hr'
  obtain ⟨z₀, ⟨hz₀_ball, hz₀_Vpos⟩, hz₀_near⟩ :=
    Metric.mem_closure_iff.mp hV_pos_near δ' hδ'
  have hz₀_dist : ‖z₀ - x₀‖ < δ' := by
    simpa only [dist_eq_norm, norm_sub_rev] using hz₀_near
  have hz₀_r' : z₀ ∈ Metric.ball x₀ r' := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz₀_dist.trans_le (min_le_right _ _)
  by_contra hstay; push Not at hstay
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → E, IsLocalForwardODESol v Ω z₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ Metric.closedBall x₀ r' := fun T hT x hx t ht ↦ by
    have hlt := hstay t ht.1 x (hx.apply_zero ▸ hx.restrict_Icc ht.1 ht.2) (by
      rw [hx.apply_zero]; exact hz₀_dist.trans_le (min_le_left _ _))
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hlt.le
  obtain ⟨x, hx_sol, hx_K⟩ := exists_globalForwardODESol_of_compact_trap hΩ hlip hK_comp
    (hcball_sub.trans hball_sub) (Metric.ball_subset_closedBall hz₀_r') htrap
  have hx_ball : ∀ t ≥ 0, x t ∈ Metric.ball x₀ r := fun t ht ↦ hcball_sub (hx_K t ht)
  let w : ℝ → ℝ := fun t ↦ V (x t)
  have hw_cont : ContinuousOn w (Ici 0) :=
    hV_cont.comp hx_sol.continuousOn fun t ht ↦ hx_K t ht
  have hw_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt w (fderiv ℝ V (x t) (v (x t))) (Ici t) t := fun t ht ↦
    (hV_diff (x t) (hx_ball t ht)).hasFDerivAt.comp_hasDerivWithinAt t
      (hx_sol.hasDerivWithinAt_Ici ht)
  have hw_pos : ∀ t ≥ 0, 0 < w t := by
    intro t ht
    by_contra hle; push Not at hle
    let S : Set ℝ := {s ∈ Icc 0 t | w s ≤ 0}
    have hS_cl : IsClosed S :=
      (hw_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := hS_cl.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hle⟩ ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0τ ↦ by
      have hw0 : 0 < w 0 := by simpa [w, hx_sol.apply_zero] using hz₀_Vpos
      linarith [h0τ.symm ▸ hτ_mem.2]
    have hbefore : ∀ s ∈ Ico 0 τ, 0 < w s := fun s hs' ↦ by
      by_contra hs_le; push Not at hs_le
      exact absurd (csInf_le ⟨0, fun _ (h : _ ∈ S) ↦ h.1.1⟩
        ⟨⟨hs'.1, hs'.2.le.trans hτ_mem.1.2⟩, hs_le⟩)
        (not_le_of_gt hs'.2)
    have hgt_ge : 0 ≤ w τ := by
      have hne : (𝓝[Ioo 0 τ] τ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hτ_pos]; infer_instance
      exact ge_of_tendsto ((hw_cont τ hτ_mem.1.1).mono fun (s : ℝ) (hs' : s ∈ Ioo 0 τ) ↦ hs'.1.le)
        (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs' : s ∈ Ioo 0 τ) ↦
          (hbefore s ⟨hs'.1.le, hs'.2⟩).le)
    have hw_tau0 : w τ = 0 := le_antisymm hτ_mem.2 hgt_ge
    let g : ℝ → ℝ := fun s ↦ -w s
    have hg_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := g)
      (V' := fun s ↦ -(fderiv ℝ V (x s) (v (x s)))) (a := 0) (b := τ) (lam := -c)
      (hw_cont.mono Icc_subset_Ici_self).neg
      (fun s hs' ↦ (hw_deriv s hs'.1).neg)
      (fun s hs' ↦ by
        have hpos := hbefore s hs'
        have hdot := hV_dot (x s) (hx_ball s hs'.1) hpos
        change -fderiv ℝ V (x s) (v (x s)) ≤ -(-c) * (-w s)
        linarith)
      ⟨hτ_pos.le, le_rfl⟩
    have hw0_pos : 0 < w 0 := by simpa [w, hx_sol.apply_zero] using hz₀_Vpos
    have hpos_mul : 0 < w 0 * Real.exp (-(-c * (τ - 0))) := mul_pos hw0_pos (Real.exp_pos _)
    dsimp [g] at hg_le
    linarith [hw_tau0]
  have hneg_le : ∀ t ≥ 0, -w t ≤ -w 0 * Real.exp (-(-c * (t - 0))) := fun t ht ↦
    TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (g := fun s ↦ -w s)
      (g' := fun s ↦ -(fderiv ℝ V (x s) (v (x s)))) (T := 0) (lam := -c)
      hw_cont.neg (fun s hs' ↦ (hw_deriv s hs').neg)
      (fun s hs' ↦ by
        have hdot := hV_dot (x s) (hx_ball s hs') (hw_pos s hs')
        change -fderiv ℝ V (x s) (v (x s)) ≤ -(-c) * (-w s)
        linarith)
      ht
  have hw0_pos : 0 < w 0 := by simpa [w, hx_sol.apply_zero] using hz₀_Vpos
  let T : ℝ := (Real.log (M / w 0) + 1) / c
  have hT_pos : 0 < T := by
    have hw0_le_M : w 0 ≤ M := by
      simpa [w, hx_sol.apply_zero] using hV_le_M z₀ (Metric.ball_subset_closedBall hz₀_r')
    have hlog_nn : 0 ≤ Real.log (M / w 0) :=
      Real.log_nonneg ((one_le_div hw0_pos).mpr hw0_le_M)
    positivity
  have hT_le := hneg_le T hT_pos.le
  have hT_M : w T ≤ M := hV_le_M (x T) (hx_K T hT_pos.le)
  have h_exp : Real.exp (c * T) = (M / w 0) * Real.exp 1 := by
    rw [show c * T = Real.log (M / w 0) + 1 by dsimp [T]; field_simp [hc.ne']]
    rw [Real.exp_add, Real.exp_log (div_pos hM_pos hw0_pos)]
  have hT_big : M * Real.exp 1 ≤ w T := by
    have hpos_mul : w 0 * Real.exp (c * T) ≤ w T := by
      simpa only [sub_zero, neg_neg, neg_mul, neg_le_neg_iff] using hT_le
    rw [h_exp] at hpos_mul
    have h1 : w 0 * (M / w 0 * Real.exp 1) = M * Real.exp 1 := by
      field_simp [hw0_pos.ne']
    linarith
  have h_gt : M < M * Real.exp 1 :=
    lt_mul_of_one_lt_right hM_pos (Real.one_lt_exp_iff.mpr zero_lt_one)
  linarith

/-- Chetaev instability theorem specialized with global `0 ≤ V_dot - c * V` assumption on the
ball (no positivity guard `0 < V z` required). -/
theorem isLocalUnstableOn_of_chetaev' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {v : E → E} {Ω : Set E} {x₀ : E} {V : E → ℝ} {r c : ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hv0 : v x₀ = 0) (hlip : LocallyLipschitzOn Ω v)
    (hr : 0 < r) (hball_sub : Metric.ball x₀ r ⊆ Ω)
    (hV_cont : ContinuousOn V (Metric.closedBall x₀ (r / 2)))
    (hV_diff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ V z)
    (hc : 0 < c) (hV_dot : ∀ z ∈ Metric.ball x₀ r, c * V z ≤ fderiv ℝ V z (v z))
    (hV_pos_near : x₀ ∈ closure {z ∈ Metric.ball x₀ r | 0 < V z}) :
    IsLocalUnstableOn v Ω x₀ :=
  isLocalUnstableOn_of_chetaev hΩ hx₀ hv0 hlip hr hball_sub hV_cont hV_diff hc
    (fun z hz _ ↦ hV_dot z hz) hV_pos_near

end ChetaevInstability

/-! ### 3. Open-Domain Linearization and Openness of Basins of Attraction -/

section LinearizationAndOpenBasin

private lemma contMDiff_openSubmanifold_field_stab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U) :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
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
      ((trivializationAt E
        (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hy (vM y)).symm
    rw [hproj]
    let z : E := (trivializationAt E
      (TangentSpace 𝓘(ℝ, E) : M → Type _) x).continuousLinearMapAt ℝ y (vM y)
    have hz1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z =
        vM y :=
      (trivializationAt E
        (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL_continuousLinearMapAt hy (vM y)
    have hz2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x).symmL ℝ y z) =
        (trivializationAt E
          (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z :=
      hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt E
          (TangentSpace 𝓘(ℝ, E) : E → Type _) (x : E)).symmL ℝ (y : E) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      have hc := tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, E)) (x : E) (y : E) (y : E)
      exact DFunLike.congr_fun hc z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hv_mdiff : CMDiffAt 1 (fun y : M ↦ v (y : E)) x :=
    hv_at.contMDiffAt.comp x (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := M) x)
  exact hv_mdiff.congr_of_eventuallyEq hcoord

private lemma isMIntegralCurveOn_lift_open_stab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {v : E → E} {s : Set ℝ} {γ : ℝ → E}
    (hmem : ∀ t ∈ s, γ t ∈ U) (hderiv : ∀ t ∈ s, HasDerivWithinAt γ (v (γ t)) s t)
    {x₀ : E} (hx₀ : x₀ ∈ U) [DecidablePred (· ∈ U)] :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ v x.val
    let γM : ℝ → M := fun t ↦ if h : γ t ∈ U then ⟨γ t, h⟩ else ⟨x₀, hx₀⟩
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM s := by
  intro M vM γM t ht
  have hγM_val : ∀ r ∈ s, (γM r : E) = γ r := fun r hr ↦ by
    dsimp only [γM]; rw [dite_eq_left (hmem r hr)]
  have hγt : (γM t : E) = γ t := hγM_val t ht
  have hcont_val : ContinuousWithinAt (fun r ↦ (γM r : E)) s t :=
    (hderiv t ht).continuousWithinAt.congr hγM_val hγt
  have hcont : ContinuousWithinAt γM s t := tendsto_subtype_rng.mpr hcont_val
  refine ⟨hcont, ?_⟩
  have hchart_eq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM =ᶠ[𝓝[s] t] γ := by
    have hsrc : ∀ᶠ r in 𝓝[s] t, γM r ∈ (chartAt E (γM t)).source :=
      hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds E (γM t))
    filter_upwards [hsrc, self_mem_nhdsWithin] with r _ hrs
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hγM_val r hrs
  have hchart_at : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) t γM t = γ t := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rw [extChartAt_coe, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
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

private lemma maximalCurve_open_eqOn_Ici_stab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) {x : ℝ → E} (hx : IsGlobalForwardODESol v U (x 0) x) :
    let M : TopologicalSpace.Opens E := ⟨U, hU⟩
    let vM : (z : M) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ v z.val
    let x₀M : M := ⟨x 0, hx.mem_domain le_rfl⟩
    Ici (0 : ℝ) ⊆ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM x₀M ∧
      EqOn (fun t ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM x₀M t : M) : E))
        x (Ici 0) := by
  classical
  intro M vM x₀M
  have hvM : CMDiff 1 (fun z : M ↦ (⟨z, vM z⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field_stab hU hv
  let γM : ℝ → M := maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM x₀M
  let J : Set ℝ := maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM x₀M
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_maximalIntegralCurveInterval (M := M)
    (I := 𝓘(ℝ, E)) (v := vM) (x := x₀M)) 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  let b : ℝ := δ / 2
  have hb_pos : 0 < b := half_pos hδ_pos
  have hbJ : b ∈ J := hball ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  let xM : ℝ → M := fun t ↦ if h : x t ∈ U then ⟨x t, h⟩ else x₀M
  have hxM_val : ∀ t ∈ Ici (0 : ℝ), (xM t : E) = x t := fun t ht ↦ by
    dsimp only [xM]; rw [dite_eq_left (hx.mem_domain ht)]
  have hxM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) xM vM (Ici 0) :=
    isMIntegralCurveOn_lift_open_stab hU (fun t ht ↦ hx.mem_domain ht)
      (fun t ht ↦ hx.hasDerivWithinAt ht) (hx.mem_domain le_rfl)
  have hx0M : xM 0 = x₀M := by apply Subtype.ext; exact hxM_val 0 le_rfl
  have hγM_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γM vM J :=
    isMIntegralCurveOn_maximalIntegralCurve hvM
  have hIcc_sub : Icc 0 b ⊆ J := fun t ht ↦
    hball ⟨by linarith [ht.1], by dsimp [b] at ht; linarith [ht.2]⟩
  have heq_Icc : EqOn γM xM (Icc 0 b) :=
    IsMIntegralCurveOn.eqOn_of_isPreconnected (hγM_ic.mono hIcc_sub)
      (hxM_ic.mono Icc_subset_Ici_self) isPreconnected_Icc ⟨le_rfl, hb_pos.le⟩
      (fun _ _ ↦ hvM.contMDiffAt) (maximalIntegralCurve_zero.trans hx0M.symm)
  have hγb : γM b = xM b := heq_Icc ⟨hb_pos.le, le_rfl⟩
  have hIoi_sub : Ioi (-b) ⊆ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM (xM b) := by
    simpa [zero_sub] using hxM_ic.Ioi_subset_maximalIntegralCurveInterval_of_Ici hb_pos
  have heq_Ioi : EqOn (maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM (xM b)) (xM ∘ (· + b))
      (Ioi (-b)) := fun t ht ↦
    hxM_ic.eqOn_maximalIntegralCurve_Ici hvM hb_pos (by simpa [zero_sub] using ht)
  have hsub_Ici : Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    rcases le_or_gt t b with htb | hbt
    · exact hIcc_sub ⟨ht, htb⟩
    · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
      have htb_int : t - b ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM (γM b) :=
        hγb ▸ hIoi_sub htb_mem
      have hadd :=
        (TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hvM hbJ).mp htb_int
      rwa [add_sub_cancel] at hadd
  refine ⟨hsub_Ici, fun t ht ↦ ?_⟩
  rcases le_or_gt t b with htb | hbt
  · change (γM t : E) = x t; rw [heq_Icc ⟨ht, htb⟩, hxM_val t ht]
  · have htb_mem : t - b ∈ Ioi (-b) := by simp only [mem_Ioi]; linarith [show 0 ≤ t from ht]
    have hadd_eq : γM t = maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM (γM b) (t - b) := by
      have h := TauCeti.maximalIntegralCurve_add (v := vM) (x := x₀M) (t := b) (s := t - b) hvM hbJ
        (by simpa [add_sub_cancel] using hsub_Ici ht)
      simpa [add_sub_cancel, γM] using h
    change (γM t : E) = x t
    rw [hadd_eq, hγb, heq_Ioi htb_mem, Function.comp_apply, sub_add_cancel, hxM_val t ht]

/-- **Planar Hurwitz local asymptotic stability on open domains**: if `Ω ⊆ ℝ × ℝ` is open,
`x₀ ∈ Ω`, `v x₀ = 0`, `HasFDerivAt v (prodMatrixCLM M) x₀` with `M.trace < 0` and `0 < M.det`, then
`x₀` is locally asymptotically stable on `Ω` (`ODE.IsLocalAsympStableOn v Ω x₀`). -/
theorem isLocalAsympStableOn_of_hasFDerivAt_hurwitz {v : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hv0 : v x₀ = 0)
    (hf' : HasFDerivAt v (prodMatrixCLM M) x₀) (htr : M.trace < 0) (hdet : 0 < M.det) :
    IsLocalAsympStableOn v Ω x₀ :=
  (isLocalAsympStableOn_iff_isLocallyAsymptoticallyStable_of_isOpen hΩ hx₀).mpr
    (isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hv0 hf' htr hdet)

/-- **Planar negative-determinant saddle instability on open domains**: if `Ω ⊆ ℝ × ℝ` is open,
`x₀ ∈ Ω`, `v x₀ = 0`, `ContDiffAt ℝ 1 v x₀`, and `HasFDerivAt v (prodMatrixCLM M) x₀` with
`M.det < 0`, then `x₀` is locally unstable on `Ω` (`ODE.IsLocalUnstableOn v Ω x₀`). -/
theorem isLocalUnstableOn_of_hasFDerivAt_det_neg {v : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {x₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hv0 : v x₀ = 0)
    (hv_c1 : ContDiffAt ℝ 1 v x₀) (hf' : HasFDerivAt v (prodMatrixCLM M) x₀) (hdet : M.det < 0) :
    IsLocalUnstableOn v Ω x₀ := by
  have hnot_stab : ¬ IsLocalLyapunovStableOn v Ω x₀ := by
    rw [isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀]
    exact not_isLyapunovStable_of_contDiffAt_det_neg hv0 hv_c1 hf' hdet
  simp only [isLocalLyapunovStableOn_iff, not_and, not_forall, not_exists, not_lt] at hnot_stab
  obtain ⟨ε, hε, hex⟩ := hnot_stab hx₀ hv0
  refine ⟨hx₀, hv0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨T, hT, x, hx, h0, t, ht, ht_ge⟩ := hex δ hδ
  exact ⟨t, ht.1, x, hx.restrict_Icc ht.1 ht.2, h0, ht_ge⟩

/-- **Openness of the stable basin of attraction on open domains**:
if `v : E → E` is `C¹` on an open subset `Ω ⊆ E` of a real Banach space `E`, every point of `Ω`
admits a global forward ODE solution inside `Ω`, and `p ∈ Ω` is locally asymptotically stable on `Ω`
(`ODE.IsLocalAsympStableOn v Ω p`), then `ODE.stableBasinOn v Ω p` is an open subset of `E`. -/
theorem isOpen_stableBasinOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : E → E} {Ω : Set E} {p : E} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hglobal : ∀ y₀ ∈ Ω, ∃ x : ℝ → E, IsGlobalForwardODESol v Ω y₀ x)
    (hp : IsLocalAsympStableOn v Ω p) :
    IsOpen (stableBasinOn v Ω p) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨hx₀Ω, x, hx_sol, hx_tend⟩ := hx₀
  obtain ⟨hlyap, δ₁, hδ₁, hattr⟩ := hp
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hΩ p hlyap.1
  obtain ⟨δ₂, hδ₂, hstay⟩ := hlyap.2.2 r hr
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_tend (δ / 2) (half_pos hδ)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_ball : dist (x T) p < δ / 2 := hT₀ T (le_max_left _ _)
  let M : TopologicalSpace.Opens E := ⟨Ω, hΩ⟩
  let vM : (w : M) → TangentSpace 𝓘(ℝ, E) w := fun w ↦ v w.val
  have hvM : CMDiff 1 (fun w : M ↦ (⟨w, vM w⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    contMDiff_openSubmanifold_field_stab hΩ hv
  obtain ⟨hIci, hEq⟩ := maximalCurve_open_eqOn_Ici_stab hΩ hv (hx_sol.apply_zero ▸ hx_sol)
  have hx0M_eq : (⟨x 0, (hx_sol.apply_zero ▸ hx_sol).mem_domain le_rfl⟩ : M) = ⟨x₀, hx₀Ω⟩ :=
    Subtype.ext hx_sol.apply_zero
  rw [hx0M_eq] at hIci hEq
  have hT_mem_int : T ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM ⟨x₀, hx₀Ω⟩ :=
    hIci hT_pos.le
  have hopen_dom : IsOpen (TauCeti.maximalIntegralCurveFlowDomain vM) :=
    TauCeti.isOpen_maximalIntegralCurveFlowDomain hvM
  have hcontM : ContinuousAt
      (fun q : M × ℝ ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM q.1 q.2 : M) : E))
      (⟨x₀, hx₀Ω⟩, T) :=
    continuous_subtypeVal.continuousAt.comp
      (TauCeti.continuousAt_maximalIntegralCurve (I := 𝓘(ℝ, E)) hvM
        (p := (⟨x₀, hx₀Ω⟩, T)) hT_mem_int)
  have hcont_at_T : ContinuousAt
      (fun y : M ↦ ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM y T : M) : E))
      ⟨x₀, hx₀Ω⟩ :=
    hcontM.comp (f := fun y : M ↦ (y, T)) (continuousAt_id.prodMk continuousAt_const)
  have hdom_nhds : ∀ᶠ y : M in 𝓝 ⟨x₀, hx₀Ω⟩,
      T ∈ maximalIntegralCurveInterval (M := M) (I := 𝓘(ℝ, E)) vM y :=
    ((continuousAt_id.prodMk continuousAt_const).eventually
      (hopen_dom.mem_nhds (TauCeti.mem_maximalIntegralCurveFlowDomain.mpr hT_mem_int))).mono
      fun _ hy ↦ TauCeti.mem_maximalIntegralCurveFlowDomain.mp hy
  have hnear_M : ∀ᶠ y : M in 𝓝 ⟨x₀, hx₀Ω⟩,
      dist ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM y T : M) : E) p < δ := by
    have hxT_eq : ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨x₀, hx₀Ω⟩ T : M) : E) =
        x T := hEq hT_pos.le
    have hxT_dist : dist (x T) p < δ / 2 := by
      simpa only [dist_eq_norm] using hT_ball
    have hball_nhds : Metric.ball (x T) (δ / 2) ∈
        𝓝 ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM ⟨x₀, hx₀Ω⟩ T : M) : E) := by
      rw [hxT_eq]; exact Metric.ball_mem_nhds (x T) (half_pos hδ)
    exact hcont_at_T.eventually <|
      Filter.eventually_of_mem hball_nhds fun z hz ↦
        lt_of_le_of_lt (dist_triangle z (x T) p) (by linarith [Metric.mem_ball.mp hz])
  obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀U₀⟩ := _root_.mem_nhds_iff.mp (hdom_nhds.and hnear_M)
  have hU_open : IsOpen (Subtype.val '' U₀) := hΩ.isOpenMap_subtypeVal U₀ hU₀_open
  refine Filter.mem_of_superset (hU_open.mem_nhds ⟨⟨x₀, hx₀Ω⟩, hx₀U₀, rfl⟩) ?_
  rintro y ⟨yM, hyM_U₀, rfl⟩
  have hy_mem : (yM : E) ∈ Ω := yM.property
  obtain ⟨γ, hγ_sol⟩ := hglobal (yM : E) hy_mem
  have hγ_sol' : IsGlobalForwardODESol v Ω (γ 0) γ := hγ_sol.apply_zero ▸ hγ_sol
  obtain ⟨hγ_Ici, hγ_Eq⟩ := maximalCurve_open_eqOn_Ici_stab hΩ hv hγ_sol'
  have hyM_eq : (⟨γ 0, hγ_sol'.mem_domain le_rfl⟩ : M) = yM := Subtype.ext hγ_sol.apply_zero
  have hγT_eq : γ T =
      ((maximalIntegralCurve (M := M) (I := 𝓘(ℝ, E)) vM yM T : M) : E) := by
    rw [← hyM_eq]
    exact (hγ_Eq hT_pos.le).symm
  have hγT_dist : ‖γ T - p‖ < δ := by
    rw [← dist_eq_norm, hγT_eq]
    exact (hU₀_sub hyM_U₀).2
  have hγ_shift : IsGlobalForwardODESol v Ω (γ (0 + T)) (fun t ↦ γ (t + T)) := by
    simpa only [zero_add] using hγ_sol.shift hT_pos.le
  have hγ_tend_shift : Tendsto (fun t ↦ γ (t + T)) atTop (𝓝 p) :=
    hattr (fun t ↦ γ (t + T)) hγ_shift <| by
      simpa only [zero_add] using hγT_dist.trans_le
        ((min_le_left _ _).trans (half_lt_self hδ₁).le)
  have hγ_tend : Tendsto γ atTop (𝓝 p) := by
    have hcomp := hγ_tend_shift.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_add_cancel_right] using hcomp
  exact ⟨hy_mem, γ, hγ_sol, hγ_tend⟩

end LinearizationAndOpenBasin

/-! ### 4. Active and Sharpness Witnesses -/

section Witnesses

/-- **Active Chetaev instability & open-basin witnesses on `ℝ × ℝ`**:
1. The degenerate equilibrium `(0, 0)` of `v (x, y) = (x ^ 2, -y)` has zero linearization
   determinant (`0`), yet Chetaev's theorem with `V (x, y) = if 0 < x then Real.exp (-1 / x) else 0`
   proves `ODE.IsLocalUnstableOn v Set.univ (0, 0)` (hence not Lyapunov stable).
2. The linear sink `w (x, y) = (-x, -y)` has
   `ODE.IsLocalAsympStableOn w (Ioi (-1) ×ˢ Ioi (-1)) (0, 0)` with open basin containing
   `(0, 0)`. -/
theorem exists_openDomainStability_witnesses :
    (let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 ^ 2, -p.2)
     IsLocalUnstableOn v univ (0, 0) ∧ ¬ IsLocalLyapunovStableOn v univ (0, 0)) ∧
    (let w : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
     let Ω : Set (ℝ × ℝ) := Ioi (-1) ×ˢ Ioi (-1)
     IsLocalAsympStableOn w Ω (0, 0) ∧ IsOpen (stableBasinOn w Ω (0, 0)) ∧
       (0, 0) ∈ stableBasinOn w Ω (0, 0)) := by
  refine ⟨?_, ?_⟩
  · intro v
    have hV_inst : IsLocalUnstableOn v univ (0, 0) := by
      let ψ : ℝ → ℝ := fun u ↦ if 0 < u then Real.exp (-1 / u) else 0
      have hψ_deriv_pos : ∀ u > 0, HasDerivAt ψ (ψ u / u ^ 2) u := fun u hu ↦ by
        have heq : ψ =ᶠ[𝓝 u] fun s ↦ Real.exp (-1 / s) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun s (hs : 0 < s) ↦ by
            simp [ψ, hs]
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 / s)) (Real.exp (-1 / u) / u ^ 2) u := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) / s) (1 / u ^ 2) u :=
            ((hasDerivAt_const u (-1 : ℝ)).fun_div (hasDerivAt_id' u) hu.ne').congr_deriv
              (by ring)
          simpa [div_eq_mul_inv, mul_comm] using h1.exp
        exact (hd.congr_of_eventuallyEq heq).congr_deriv (by simp [ψ, hu])
      have hψ_deriv_nonpos : ∀ u < 0, HasDerivAt ψ 0 u := fun u hu ↦ by
        have heq : ψ =ᶠ[𝓝 u] fun _ ↦ 0 :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu) fun s (hs : s < 0) ↦ by
            simp [ψ, not_lt.mpr hs.le]
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
      have hψ_deriv_zero : HasDerivAt ψ 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Metric.ball_mem_nhds (0 : ℝ) (lt_min (by norm_num : (0 : ℝ) < 1 / 6) hε))] with t ht
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        by_cases h0 : t = 0
        · simp [h0, hε]
        · by_cases htpos : 0 < t
          · have ht1 : 0 < 1 / t := one_div_pos.mpr htpos
            have hexp : (1 / t) ^ 3 / 6 < Real.exp (1 / t) := by
              have hex := Real.sum_le_exp_of_nonneg ht1.le 4
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one, pow_zero, pow_one] at hex
              have h1 : 0 < 1 + 1 / t + (1 / t) ^ 2 / 2 := by positivity
              nlinarith
            have hinv_exp : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
              rw [neg_div, Real.exp_neg]
            have ht_lt_six : t < 1 / 6 := (abs_lt.mp (ht.trans_le (min_le_left _ _))).2
            have ht_lt_eps : t < ε := (abs_lt.mp (ht.trans_le (min_le_right _ _))).2
            have hbound : ψ t / t < ε := by
              have hψeq : ψ t = Real.exp (-1 / t) := by simp [ψ, htpos]
              rw [hψeq, hinv_exp, div_eq_mul_inv]
              have hlt1 : (Real.exp (1 / t))⁻¹ < 6 * t ^ 3 := by
                have hinv := (inv_lt_inv₀ (by positivity) (by positivity)).mpr hexp
                have h6 : ((1 / t) ^ 3 / 6)⁻¹ = 6 * t ^ 3 := by field_simp [htpos.ne']
                linarith
              have hlt2 : (Real.exp (1 / t))⁻¹ * t⁻¹ < 6 * t ^ 3 * t⁻¹ :=
                mul_lt_mul_of_pos_right hlt1 (inv_pos.mpr htpos)
              have hlt3 : 6 * t ^ 3 * t⁻¹ = 6 * t ^ 2 := by field_simp [htpos.ne']
              have h6t : 6 * t ^ 2 < t := by nlinarith
              linarith
            have hnn : 0 ≤ t⁻¹ * ψ t := by
              have hψeq : ψ t = Real.exp (-1 / t) := by simp [ψ, htpos]
              have hψ_nn : 0 ≤ ψ t := hψeq ▸ (Real.exp_pos _).le
              exact mul_nonneg (inv_pos.mpr htpos).le hψ_nn
            have hbound_abs : |t⁻¹ * ψ t| < ε := by
              rw [abs_of_nonneg hnn]
              simpa [div_eq_mul_inv, mul_comm] using hbound
            have hψ0 : ψ 0 = 0 := by simp [ψ]
            simpa only [Real.dist_eq, sub_zero, zero_add, hψ0, smul_eq_mul] using hbound_abs
          · have hψt : ψ t = 0 := by simp [ψ, htpos]
            have hψ0 : ψ 0 = 0 := by simp [ψ]
            simpa [hψt, hψ0] using hε
      have hψ_diff : ∀ u : ℝ, DifferentiableAt ℝ ψ u := fun u ↦ by
        rcases lt_trichotomy u 0 with hu | rfl | hu
        · exact (hψ_deriv_nonpos u hu).differentiableAt
        · exact hψ_deriv_zero.differentiableAt
        · exact (hψ_deriv_pos u hu).differentiableAt
      let V : ℝ × ℝ → ℝ := fun p ↦ ψ p.1
      have hv_cd : ContDiff ℝ 1 v :=
        (contDiff_fst.pow 2).prodMk contDiff_snd.neg
      have hlip : LocallyLipschitzOn univ v := fun z _ ↦
        let ⟨K, U, hU, hK⟩ := hv_cd.contDiffAt.exists_lipschitzOnWith
        ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
      have hV_diff : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) 1, DifferentiableAt ℝ V z := fun z _ ↦
        (hψ_diff z.1).comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
      have hV_cont : Continuous V :=
        (continuous_iff_continuousAt.mpr fun u ↦ (hψ_diff u).continuousAt).comp continuous_fst
      have hV_dot : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) 1, 0 < V z →
          1 * V z ≤ fderiv ℝ V z (v z) := fun z _ hVz ↦ by
        have hz1_pos : 0 < z.1 := by
          by_contra hle
          have : V z = 0 := by simp [V, ψ, hle]
          linarith
        have hd : HasFDerivAt V ((ψ z.1 / z.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
          have h1 : HasFDerivAt V
              ((ContinuousLinearMap.toSpanSingleton ℝ (ψ z.1 / z.1 ^ 2)).comp
                (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
            (hψ_deriv_pos z.1 hz1_pos).hasFDerivAt.comp z
              (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
          convert h1 using 1
          exact ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul, mul_comm]
        rw [hd.fderiv]
        simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, v]
        have hsq : z.1 ^ 2 ≠ 0 := pow_ne_zero 2 hz1_pos.ne'
        rw [div_mul_cancel₀ _ hsq, one_mul]
      have hV_near : (0, 0) ∈ closure {z ∈ Metric.ball (0 : ℝ × ℝ) 1 | 0 < V z} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(min (ε / 2) (1 / 2), 0), ⟨⟨?_, ?_⟩, ?_⟩⟩
        · rw [Metric.mem_ball, dist_zero_right]
          change max |min (ε / 2) (1 / 2)| |(0 : ℝ)| < 1
          rw [abs_zero, max_eq_left (abs_nonneg _), abs_of_pos (lt_min (half_pos hε) one_half_pos)]
          linarith [min_le_right (ε / 2) (1 / 2)]
        · change 0 < ψ (min (ε / 2) (1 / 2))
          simp [ψ, Real.exp_pos, hε]
        · rw [dist_eq_norm]
          change max |0 - min (ε / 2) (1 / 2)| |(0 : ℝ) - 0| < ε
          rw [zero_sub, abs_neg, sub_zero, abs_zero, max_eq_left (abs_nonneg _),
            abs_of_pos (lt_min (half_pos hε) one_half_pos)]
          linarith [min_le_left (ε / 2) (1 / 2)]
      exact isLocalUnstableOn_of_chetaev isOpen_univ (mem_univ _) (by simp [v]) hlip zero_lt_one
        (subset_univ _) hV_cont.continuousOn hV_diff zero_lt_one hV_dot hV_near
    exact ⟨hV_inst, not_isLocalLyapunovStableOn_of_isLocalUnstableOn hV_inst⟩
  · intro w Ω
    let M : Matrix (Fin 2) (Fin 2) ℝ := -1
    have hΩ_open : IsOpen Ω := isOpen_Ioi.prod isOpen_Ioi
    have h0Ω : (0, 0) ∈ Ω := ⟨by norm_num, by norm_num⟩
    have hw_cd : ContDiffOn ℝ 1 w Ω :=
      (contDiff_fst.neg.prodMk contDiff_snd.neg).contDiffOn
    have hw' : HasFDerivAt w (prodMatrixCLM M) (0, 0) := by
      have hclm : prodMatrixCLM M = -ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        ext <;> simp [M]
      rw [hclm]
      exact (ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.neg
    have hMtr : M.trace < 0 := by simp [M]
    have hMdet : 0 < M.det := by simp [M, Matrix.det_fin_two]
    have hasymp : IsLocalAsympStableOn w Ω (0, 0) :=
      isLocalAsympStableOn_of_hasFDerivAt_hurwitz hΩ_open h0Ω (by simp [w]) hw' hMtr hMdet
    have hglobal : ∀ y₀ ∈ Ω, ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol w Ω y₀ x := by
      intro y₀ hy₀
      have hy1 : -1 < y₀.1 := hy₀.1
      have hy2 : -1 < y₀.2 := hy₀.2
      refine ⟨fun t ↦ (Real.exp (-t) * y₀.1, Real.exp (-t) * y₀.2),
        Prod.ext (by simp) (by simp), fun t ht ↦ ?_, fun t _ ↦ ?_⟩
      · have he_gt0 : 0 < Real.exp (-t) := Real.exp_pos _
        have he_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
        exact ⟨show -1 < Real.exp (-t) * y₀.1 by
            nlinarith [mul_pos he_gt0 (show 0 < y₀.1 + 1 by linarith), he_le1],
          show -1 < Real.exp (-t) * y₀.2 by
            nlinarith [mul_pos he_gt0 (show 0 < y₀.2 + 1 by linarith), he_le1]⟩
      · have hd1 : HasDerivAt (fun s ↦ Real.exp (-s) * y₀.1) (-Real.exp (-t) * y₀.1) t := by
          have h := ((hasDerivAt_id' t).neg.exp.mul_const y₀.1)
          refine h.congr_deriv ?_
          change Real.exp (-t) * (-1) * y₀.1 = -Real.exp (-t) * y₀.1; ring
        have hd2 : HasDerivAt (fun s ↦ Real.exp (-s) * y₀.2) (-Real.exp (-t) * y₀.2) t := by
          have h := ((hasDerivAt_id' t).neg.exp.mul_const y₀.2)
          refine h.congr_deriv ?_
          change Real.exp (-t) * (-1) * y₀.2 = -Real.exp (-t) * y₀.2; ring
        have hp : HasDerivAt (fun s ↦ (Real.exp (-s) * y₀.1, Real.exp (-s) * y₀.2))
            (-Real.exp (-t) * y₀.1, -Real.exp (-t) * y₀.2) t := hd1.prodMk hd2
        simpa [w, neg_mul] using hp.hasDerivWithinAt
    exact ⟨hasymp, isOpen_stableBasinOn hΩ_open hw_cd hglobal hasymp,
      mem_stableBasinOn_self h0Ω (by simp [w])⟩

end Witnesses

end ODE

end
