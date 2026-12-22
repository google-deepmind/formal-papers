/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Embedded-Submanifold Riemannian Gradients, Retraction Bounds, and Descent

First-order Riemannian optimization primitives on smooth submanifolds $\mathcal{M}$ embedded in a
finite-dimensional real Euclidean space $E$ with the induced Euclidean metric:

1. **Embedded tangent subspace and Riemannian gradient**: `Optimization.embeddedTangentSubspace`
   transports `Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M x` into `Submodule ℝ E`, and
   `Optimization.embeddedRGrad M f x` is the orthogonal projection of the ambient Euclidean
   gradient $\nabla f(x)$ onto $\mathrm{T}_x\mathcal{M}$.
2. **Compact tangent-ball bundle**: `Optimization.tangentBallBundle M Ω ϱ` is the bundle
   $\{(x, v) \in \Omega \times E \mid v \in \mathrm{T}_x\mathcal{M},\, \|v\| \le \varrho\}$, proved
   compact whenever $\mathcal{M}$ is a $C^r$ ($r \ge 1$) embedded submanifold and $\Omega \subseteq
   \mathcal{M}$ is compact (`Optimization.isCompact_tangentBallBundle`).
3. **Retraction boundedness (Boumal–Absil–Cartis, Appendix B)**:
   `Optimization.IsEmbeddedRetractionOn` formalizes a $C^2$ retraction defined on a neighborhood of
   $\mathcal{V} = \{(x, v) \mid x \in \Omega,\, v \in \mathrm{T}_x\mathcal{M},\,
   \|v\| \le \varrho\}$.
   We prove existence of uniform positive constants $\alpha_1, \alpha_2 > 0$ such that
   $\|\mathrm{R}_x(v) - x\| \le \alpha_1 \|v\|$ and $\|\mathrm{R}_x(v) - x - v\| \le
   \alpha_2 \|v\|^2$ on $\mathcal{V}$
   (`Optimization.IsEmbeddedRetractionOn.exists_retraction_bounds`), and deduce the
   Euclidean-to-Riemannian descent transfer
   (`Optimization.riemannian_descent_le_of_retraction_bounds`).
4. **Canonical curved-manifold witness**: the unit sphere $\mathbb{S}^{n-1} \subset E$ with
   normalized retraction $\mathrm{R}_x(v) = \|x + v\|^{-1}(x + v)$ is proved to be a smooth
   embedded submanifold with tangent space $\{v \mid \langle x, v \rangle = 0\}$ and globally valid
   retraction on every tangent ball bundle (`Optimization.isEmbeddedSubmanifold_unitSphere`,
   `Optimization.embeddedTangentSubspace_unitSphere`,
   `Optimization.isEmbeddedRetractionOn_sphereNormalizeRetraction`,
   `Optimization.exists_nontrivial_embeddedRetraction_witness`).

## Main declarations

* `Optimization.embeddedTangentSubspace`, `Optimization.embeddedTangentSubspace_def`,
  `Optimization.mem_embeddedTangentSubspace_iff`,
  `Optimization.mem_embeddedTangentSubspace_iff_ker_snd_fderiv`.
* `Optimization.embeddedRGrad`, `Optimization.embeddedRGrad_def`,
  `Optimization.embeddedRGrad_mem`, `Optimization.inner_embeddedRGrad`,
  `Optimization.inner_embeddedRGrad_right`, `Optimization.norm_embeddedRGrad_le`,
  `Optimization.embeddedRGrad_eq_starProjection_of_hasGradientAt`,
  `Optimization.embeddedRGrad_add`, `Optimization.embeddedRGrad_add_const`.
* `Optimization.tangentBallBundle`, `Optimization.tangentBallBundle_def`,
  `Optimization.mem_tangentBallBundle_iff`, `Optimization.zero_mem_tangentBallBundle`,
  `Optimization.smul_mem_tangentBallBundle`, `Optimization.isCompact_tangentBallBundle`.
* `Optimization.IsEmbeddedRetractionOn`, `Optimization.isEmbeddedRetractionOn_def`,
  `Optimization.isEmbeddedRetractionOn_iff`,
  `Optimization.IsEmbeddedRetractionOn.exists_retraction_bounds`,
  `Optimization.riemannian_descent_le_of_retraction_bounds`.
* `Optimization.isEmbeddedSubmanifold_unitSphere`,
  `Optimization.embeddedTangentSubspace_unitSphere`,
  `Optimization.sphereNormalizeRetraction`, `Optimization.sphereNormalizeRetraction_def`,
  `Optimization.isEmbeddedRetractionOn_sphereNormalizeRetraction`,
  `Optimization.exists_nontrivial_embeddedRetraction_witness`.

## References

* Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony Man-Cho So, *A Riemannian Alternating Descent Ascent
  Algorithmic Framework for Nonconvex-Linear Minimax Problems on Riemannian Manifolds*,
  arXiv:2409.19588 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Optimization

/-! ### 1. Embedded tangent subspace and Riemannian gradient -/

section EmbeddedTangentAndGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intrinsic tangent subspace of a subset `M ⊆ E` at `x : E`, viewed directly as a linear
subspace of the ambient Euclidean space `E` via `NormedSpace.fromTangentSpace`. -/
def embeddedTangentSubspace (M : Set E) (x : E) : Submodule ℝ E :=
  (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M x).map
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).toLinearMap

/-- Definitional unfolding of `Optimization.embeddedTangentSubspace`. -/
theorem embeddedTangentSubspace_def (M : Set E) (x : E) :
    embeddedTangentSubspace M x =
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M x).map
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).toLinearMap := rfl

/-- Membership in `embeddedTangentSubspace M x` coincides with membership in
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M x`. -/
@[grind =]
theorem mem_embeddedTangentSubspace_iff {M : Set E} {x v : E} :
    v ∈ embeddedTangentSubspace M x ↔
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).symm v ∈
        Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) M x := by
  rw [embeddedTangentSubspace_def, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x w) ∈ _
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  · intro hv
    exact ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).symm v, hv,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).apply_symm_apply v⟩

/-- Monotonicity of `embeddedTangentSubspace` with respect to set inclusion. -/
theorem embeddedTangentSubspace_mono {M₁ M₂ : Set E} (h : M₁ ⊆ M₂) (x : E) :
    embeddedTangentSubspace M₁ x ≤ embeddedTangentSubspace M₂ x :=
  Submodule.map_mono (Manifold.submanifoldTangentSubspace_mono h x)

/-- In a `C^r` (`1 ≤ r`) ambient slice chart `e : OpenPartialHomeomorph E (F × G)` flattening `M`
to `Set.univ ×ˢ {0}`, a vector `v : E` lies in `embeddedTangentSubspace M x` for `x ∈ M ∩ e.source`
iff `(fderiv ℝ e x v).2 = 0`. -/
theorem mem_embeddedTangentSubspace_iff_ker_snd_fderiv
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {x : E} {e : OpenPartialHomeomorph E (F × G)}
    (hx : x ∈ e.source) (hxM : x ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) {v : E} :
    v ∈ embeddedTangentSubspace M x ↔ (fderiv ℝ e x v).2 = 0 := by
  rw [mem_embeddedTangentSubspace_iff,
    Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hx hxM hslice he hesymm]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv]
  rfl

variable [FiniteDimensional ℝ E]

/-- The **Riemannian gradient** of an ambient function `f : E → ℝ` on an embedded submanifold
`M ⊆ E` at `x : E`, defined as the orthogonal projection of the Euclidean gradient `gradient f x`
onto `embeddedTangentSubspace M x`. -/
def embeddedRGrad (M : Set E) (f : E → ℝ) (x : E) : E :=
  (embeddedTangentSubspace M x).starProjection (gradient f x)

/-- Definitional unfolding of `Optimization.embeddedRGrad`. -/
theorem embeddedRGrad_def (M : Set E) (f : E → ℝ) (x : E) :
    embeddedRGrad M f x = (embeddedTangentSubspace M x).starProjection (gradient f x) := rfl

/-- The Riemannian gradient `embeddedRGrad M f x` lies in `embeddedTangentSubspace M x`. -/
@[simp]
theorem embeddedRGrad_mem (M : Set E) (f : E → ℝ) (x : E) :
    embeddedRGrad M f x ∈ embeddedTangentSubspace M x :=
  Submodule.starProjection_apply_mem (embeddedTangentSubspace M x) (gradient f x)

/-- Inner product of `embeddedRGrad M f x` with any tangent vector `v ∈ T_x M` equals the inner
product with the Euclidean gradient `gradient f x`. -/
theorem inner_embeddedRGrad {M : Set E} {f : E → ℝ} {x v : E}
    (hv : v ∈ embeddedTangentSubspace M x) :
    ⟪embeddedRGrad M f x, v⟫_ℝ = ⟪gradient f x, v⟫_ℝ := by
  rw [embeddedRGrad_def, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv]

/-- Symmetric inner-product pairing of any tangent vector `v ∈ T_x M` with `embeddedRGrad M f x`. -/
theorem inner_embeddedRGrad_right {M : Set E} {f : E → ℝ} {x v : E}
    (hv : v ∈ embeddedTangentSubspace M x) :
    ⟪v, embeddedRGrad M f x⟫_ℝ = ⟪v, gradient f x⟫_ℝ := by
  rw [real_inner_comm, inner_embeddedRGrad hv, real_inner_comm]

/-- The norm of the Riemannian gradient is bounded above by the norm of the Euclidean gradient. -/
theorem norm_embeddedRGrad_le (M : Set E) (f : E → ℝ) (x : E) :
    ‖embeddedRGrad M f x‖ ≤ ‖gradient f x‖ := by
  rw [embeddedRGrad_def]
  exact Submodule.norm_starProjection_apply_le (embeddedTangentSubspace M x) (gradient f x)

/-- If `f` has Euclidean gradient `g` at `x`, then `embeddedRGrad M f x` is the orthogonal
projection of `g` onto `embeddedTangentSubspace M x`. -/
theorem embeddedRGrad_eq_starProjection_of_hasGradientAt (M : Set E) {f : E → ℝ} {g x : E}
    (hf : HasGradientAt f g x) :
    embeddedRGrad M f x = (embeddedTangentSubspace M x).starProjection g := by
  rw [embeddedRGrad_def, hf.gradient]

/-- Additivity of `embeddedRGrad` for differentiable ambient functions. -/
theorem embeddedRGrad_add (M : Set E) {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    embeddedRGrad M (fun y ↦ f₁ y + f₂ y) x = embeddedRGrad M f₁ x + embeddedRGrad M f₂ x := by
  have hg : gradient (fun y ↦ f₁ y + f₂ y) x = gradient f₁ x + gradient f₂ x := by
    simp only [gradient, fderiv_fun_add hf₁ hf₂, map_add]
  rw [embeddedRGrad_def, embeddedRGrad_def, embeddedRGrad_def, hg, map_add]

/-- Adding a constant to `f` does not change `embeddedRGrad`. -/
theorem embeddedRGrad_add_const (M : Set E) {f : E → ℝ} {x : E} (c : ℝ) :
    embeddedRGrad M (fun y ↦ f y + c) x = embeddedRGrad M f x := by
  have hfg : gradient (fun y ↦ f y + c) x = gradient f x := by
    simp only [gradient, fderiv_add_const]
  rw [embeddedRGrad_def, embeddedRGrad_def, hfg]

end EmbeddedTangentAndGrad

/-! ### 2. Tangent ball bundle and compactness -/

section TangentBallBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **tangent ball bundle** $\mathcal{V} = \{(x, v) \in \Omega \times E \mid
v \in \mathrm{T}_x\mathcal{M},\, \|v\| \le \varrho\}$ over a subset $\Omega \subseteq \mathcal{M}$
of an embedded submanifold $\mathcal{M} \subseteq E$. -/
def tangentBallBundle (M Ω : Set E) (ϱ : ℝ) : Set (E × E) :=
  {p : E × E | p.1 ∈ Ω ∧ p.2 ∈ embeddedTangentSubspace M p.1 ∧ ‖p.2‖ ≤ ϱ}

/-- Definitional unfolding of `Optimization.tangentBallBundle`. -/
theorem tangentBallBundle_def (M Ω : Set E) (ϱ : ℝ) :
    tangentBallBundle M Ω ϱ =
      {p : E × E | p.1 ∈ Ω ∧ p.2 ∈ embeddedTangentSubspace M p.1 ∧ ‖p.2‖ ≤ ϱ} := rfl

/-- Pointwise membership characterization of `Optimization.tangentBallBundle`. -/
@[simp, grind =]
theorem mem_tangentBallBundle_iff {M Ω : Set E} {ϱ : ℝ} {p : E × E} :
    p ∈ tangentBallBundle M Ω ϱ ↔
      p.1 ∈ Ω ∧ p.2 ∈ embeddedTangentSubspace M p.1 ∧ ‖p.2‖ ≤ ϱ := Iff.rfl

/-- Every point of the zero section over `Ω` lies in `tangentBallBundle M Ω ϱ` when `0 ≤ ϱ`. -/
theorem zero_mem_tangentBallBundle {M Ω : Set E} {ϱ : ℝ} {x : E} (hx : x ∈ Ω) (hϱ : 0 ≤ ϱ) :
    (x, (0 : E)) ∈ tangentBallBundle M Ω ϱ :=
  ⟨hx, Submodule.zero_mem _, by simp [hϱ]⟩

/-- Radial scaling by `t ∈ [0, 1]` preserves `tangentBallBundle M Ω ϱ`. -/
theorem smul_mem_tangentBallBundle {M Ω : Set E} {ϱ : ℝ} {x v : E}
    (hp : (x, v) ∈ tangentBallBundle M Ω ϱ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (x, t • v) ∈ tangentBallBundle M Ω ϱ := by
  refine ⟨hp.1, Submodule.smul_mem _ t hp.2.1, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)
    _ = ‖v‖ := one_mul _
    _ ≤ ϱ := hp.2.2

/-- **Compactness of the tangent ball bundle.** If `M ⊆ E` is a `C^r` (`1 ≤ r`) embedded
submanifold of a finite-dimensional Euclidean space `E` and `Ω ⊆ M` is compact, then
`tangentBallBundle M Ω ϱ` is compact in `E × E`. -/
theorem isCompact_tangentBallBundle [FiniteDimensional ℝ E] {r : ℕ∞ω} {d : ℕ}
    {M Ω : Set E} (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M)
    (hΩM : Ω ⊆ M) (hΩ : IsCompact Ω) (ϱ : ℝ) :
    IsCompact (tangentBallBundle M Ω ϱ) := by
  have hbox : IsCompact (Ω ×ˢ Metric.closedBall (0 : E) ϱ) :=
    hΩ.prod (isCompact_closedBall (0 : E) ϱ)
  have hsub : tangentBallBundle M Ω ϱ ⊆ Ω ×ˢ Metric.closedBall (0 : E) ϱ := fun p hp ↦
    ⟨hp.1, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hp.2.2)⟩
  refine hbox.of_isClosed_subset ?_ hsub
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hp_box : p ∈ Ω ×ˢ Metric.closedBall (0 : E) ϱ :=
    hbox.isClosed.closure_subset_iff.mpr hsub hp
  have hxΩ : p.1 ∈ Ω := hp_box.1
  have hv_norm : ‖p.2‖ ≤ ϱ := by simpa [Metric.mem_closedBall, dist_zero_right] using hp_box.2
  refine ⟨hxΩ, ?_, hv_norm⟩
  obtain ⟨e, hxsrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).mp hM).2 p.1 (hΩM hxΩ)
  rw [mem_embeddedTangentSubspace_iff_ker_snd_fderiv hr hxsrc (hΩM hxΩ) hslice he hesymm]
  have he_cd : ContDiffOn ℝ 1 e e.source := (contMDiffOn_iff_contDiffOn.mp he).of_le hr
  have hcont_fderiv : ContinuousOn (fderiv ℝ e) e.source :=
    (he_cd.continuousOn_fderivWithin e.open_source.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen e.open_source hz).symm
  let Φ : E × E → (Fin (Module.finrank ℝ E - d) → ℝ) := fun q ↦ (fderiv ℝ e q.1 q.2).2
  have hΦ_cont : ContinuousAt Φ p := by
    have h1 : ContinuousAt (fderiv ℝ e) p.1 :=
      hcont_fderiv.continuousAt (e.open_source.mem_nhds hxsrc)
    have h2 : ContinuousAt (fun q : E × E ↦ fderiv ℝ e q.1 q.2) p :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp
        ((h1.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
    exact continuous_snd.continuousAt.comp h2
  have hnhds : e.source ×ˢ (Set.univ : Set E) ∈ 𝓝 p :=
    (e.open_source.prod isOpen_univ).mem_nhds ⟨hxsrc, mem_univ p.2⟩
  have hzero_on : ∀ q ∈ tangentBallBundle M Ω ϱ ∩ (e.source ×ˢ Set.univ), Φ q = 0 := by
    rintro q ⟨hqV, hqsrc, -⟩
    exact (mem_embeddedTangentSubspace_iff_ker_snd_fderiv hr hqsrc (hΩM hqV.1) hslice he hesymm).mp
      hqV.2.1
  have hcl : p ∈ closure (tangentBallBundle M Ω ϱ ∩ (e.source ×ˢ Set.univ)) := by
    rw [mem_closure_iff_nhds] at hp ⊢
    intro t ht
    obtain ⟨q, hqt, hqV⟩ := hp (t ∩ (e.source ×ˢ Set.univ)) (Filter.inter_mem ht hnhds)
    exact ⟨q, hqt.1, hqV, hqt.2⟩
  have : (𝓝[tangentBallBundle M Ω ϱ ∩ (e.source ×ˢ Set.univ)] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto Φ (𝓝[tangentBallBundle M Ω ϱ ∩ (e.source ×ˢ Set.univ)] p) (𝓝 (Φ p)) :=
    hΦ_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hmem_zero : Φ p ∈ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ)) := by
    refine isClosed_singleton.mem_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hzero_on q hq
  exact hmem_zero

end TangentBallBundle

/-! ### 3. Embedded retractions, Boumal Appendix B bounds, and Riemannian descent -/

section EmbeddedRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **$C^2$ retraction** `R : E → E → E` on an embedded submanifold `M ⊆ E` over the tangent ball
bundle `tangentBallBundle M Ω ϱ` (`Ω ⊆ M`): `R x v ∈ M` on `tangentBallBundle M Ω ϱ`,
`R x 0 = x`, $\left.\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{R}_x(t v)\right|_{t=0} = v$ for all
`x ∈ Ω` and `v ∈ T_x M`, and `(x, v) ↦ R x v` is $C^2$ on an open neighborhood of
`tangentBallBundle M Ω ϱ` in `E × E`. -/
structure IsEmbeddedRetractionOn (M Ω : Set E) (ϱ : ℝ) (R : E → E → E) : Prop where
  /-- The retraction maps the tangent ball bundle back into the submanifold `M`. -/
  mem_manifold : ∀ ⦃x v : E⦄, (x, v) ∈ tangentBallBundle M Ω ϱ → R x v ∈ M
  /-- Centering property: `R_x(0) = x` for every `x ∈ Ω`. -/
  retr_zero : ∀ ⦃x : E⦄, x ∈ Ω → R x 0 = x
  /-- Local rigidity (first-order tangency): `(d/dt) R_x(t • v)|_{t=0} = v` for `v ∈ T_x M`. -/
  hasDerivAt_zero : ∀ ⦃x v : E⦄, x ∈ Ω → v ∈ embeddedTangentSubspace M x →
    HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0
  /-- Joint `C^2` smoothness on an open neighborhood of `tangentBallBundle M Ω ϱ`. -/
  exists_open_contDiff : ∃ W : Set (E × E), IsOpen W ∧ tangentBallBundle M Ω ϱ ⊆ W ∧
    ContDiffOn ℝ 2 (Function.uncurry R) W

/-- Definitional unfolding of `Optimization.IsEmbeddedRetractionOn`. -/
theorem isEmbeddedRetractionOn_def (M Ω : Set E) (ϱ : ℝ) (R : E → E → E) :
    IsEmbeddedRetractionOn M Ω ϱ R ↔
      (∀ ⦃x v : E⦄, (x, v) ∈ tangentBallBundle M Ω ϱ → R x v ∈ M) ∧
      (∀ ⦃x : E⦄, x ∈ Ω → R x 0 = x) ∧
      (∀ ⦃x v : E⦄, x ∈ Ω → v ∈ embeddedTangentSubspace M x →
        HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0) ∧
      (∃ W : Set (E × E), IsOpen W ∧ tangentBallBundle M Ω ϱ ⊆ W ∧
        ContDiffOn ℝ 2 (Function.uncurry R) W) :=
  ⟨fun h ↦ ⟨h.mem_manifold, h.retr_zero, h.hasDerivAt_zero, h.exists_open_contDiff⟩, fun ⟨h1, h2,
      h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Logical equivalence characterizing `Optimization.IsEmbeddedRetractionOn`. -/
@[simp, grind =]
theorem isEmbeddedRetractionOn_iff {M Ω : Set E} {ϱ : ℝ} {R : E → E → E} :
    IsEmbeddedRetractionOn M Ω ϱ R ↔
      (∀ ⦃x v : E⦄, (x, v) ∈ tangentBallBundle M Ω ϱ → R x v ∈ M) ∧
      (∀ ⦃x : E⦄, x ∈ Ω → R x 0 = x) ∧
      (∀ ⦃x v : E⦄, x ∈ Ω → v ∈ embeddedTangentSubspace M x →
        HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0) ∧
      (∃ W : Set (E × E), IsOpen W ∧ tangentBallBundle M Ω ϱ ⊆ W ∧
        ContDiffOn ℝ 2 (Function.uncurry R) W) :=
  isEmbeddedRetractionOn_def M Ω ϱ R

/-- **First- and second-order retraction bounds (Boumal–Absil–Cartis, Appendix B).**
If `M ⊆ E` is a `C^r` (`1 ≤ r`) embedded submanifold of a finite-dimensional Euclidean space `E`,
`Ω ⊆ M` is compact, and `R` is a `C^2` retraction on `tangentBallBundle M Ω ϱ`, then there exist
constants `α₁, α₂ > 0` such that `‖R x v - x‖ ≤ α₁ * ‖v‖` and `‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2`
for all `(x, v) ∈ tangentBallBundle M Ω ϱ`. -/
theorem IsEmbeddedRetractionOn.exists_retraction_bounds [FiniteDimensional ℝ E]
    {r : ℕ∞ω} {d : ℕ} {M Ω : Set E} {ϱ : ℝ} {R : E → E → E}
    (hr : 1 ≤ r) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M)
    (hΩM : Ω ⊆ M) (hΩ : IsCompact Ω) (hR : IsEmbeddedRetractionOn M Ω ϱ R) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      ∀ ⦃x v : E⦄, (x, v) ∈ tangentBallBundle M Ω ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2 := by
  let V : Set (E × E) := tangentBallBundle M Ω ϱ
  have hV_comp : IsCompact V := isCompact_tangentBallBundle hr hM hΩM hΩ ϱ
  obtain ⟨W, hW_open, hVW, hF_cd2⟩ := hR.exists_open_contDiff
  let F : E × E → E := Function.uncurry R
  have hF_cd1 : ContDiffOn ℝ 1 (fderiv ℝ F) W := by
    have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ F W) W :=
      hF_cd2.fderivWithin hW_open.uniqueDiffOn (by norm_num)
    exact h1.congr fun p hp ↦ (fderivWithin_of_isOpen hW_open hp).symm
  have hDF_cont : ContinuousOn (fderiv ℝ F) W := hF_cd1.continuousOn
  have hD2F_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) W :=
    (hF_cd1.continuousOn_fderivWithin hW_open.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen hW_open hp).symm
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ p ∈ V, ‖fderiv ℝ F p‖ ≤ M₁ := by
    rcases V.eq_empty_or_nonempty with hV_emp | hV_ne
    · exact ⟨0, fun p hp ↦ by simp [hV_emp] at hp⟩
    · obtain ⟨p₀, -, hp₀⟩ := hV_comp.exists_isMaxOn hV_ne (hDF_cont.norm.mono hVW)
      exact ⟨‖fderiv ℝ F p₀‖, fun p hp ↦ hp₀ hp⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, ∀ p ∈ V, ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ M₂ := by
    rcases V.eq_empty_or_nonempty with hV_emp | hV_ne
    · exact ⟨0, fun p hp ↦ by simp [hV_emp] at hp⟩
    · obtain ⟨p₀, -, hp₀⟩ := hV_comp.exists_isMaxOn hV_ne (hD2F_cont.norm.mono hVW)
      exact ⟨‖fderiv ℝ (fderiv ℝ F) p₀‖, fun p hp ↦ hp₀ hp⟩
  refine ⟨max M₁ 1, max M₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {x v} hxv ↦ ?_⟩
  let γ : ℝ → E × E := fun t ↦ (x, t • v)
  let c : ℝ → E := fun t ↦ R x (t • v)
  let c' : ℝ → E := fun t ↦ fderiv ℝ F (x, t • v) (0, v)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦
    smul_mem_tangentBallBundle hxv ht.1 ht.2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (0, v) t := fun t ↦
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).smul_const v |>.congr_deriv (one_smul ℝ v))
  have hnorm_0v : ‖((0 : E), v)‖ = ‖v‖ := by simp [Prod.norm_def]
  have hc_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (c' t) t := fun t ht ↦ by
    have hFt : DifferentiableAt ℝ F (γ t) :=
      ((hF_cd2.of_le (by norm_num)).differentiableOn one_ne_zero (γ t)
        (hVW (hγ_mem t ht))).differentiableAt (hW_open.mem_nhds (hVW (hγ_mem t ht)))
    exact hFt.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hc0 : c 0 = x := by simp [c, hR.retr_zero hxv.1]
  have hc1 : c 1 = R x v := by simp [c]
  have hbound1 : ‖R x v - x‖ ≤ max M₁ 1 * ‖v‖ := by
    have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖c' t‖ ≤ max M₁ 1 * ‖v‖ := fun t ht ↦ by
      calc ‖c' t‖ ≤ ‖fderiv ℝ F (γ t)‖ * ‖((0 : E), v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M₁ 1 * ‖v‖ := by
            rw [hnorm_0v]
            exact mul_le_mul_of_nonneg_right ((hM₁ _ (hγ_mem t ht)).trans (le_max_left _ _))
              (norm_nonneg v)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hc_deriv t ht).hasDerivWithinAt) hderiv_le (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa [hc0, hc1] using hmvt
  have hc'0 : c' 0 = v :=
    (hc_deriv 0 (left_mem_Icc.mpr zero_le_one)).unique (hR.hasDerivAt_zero hxv.1 hxv.2.1)
  have hc'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt c' ((fderiv ℝ (fderiv ℝ F) (γ t) (0, v)) (0, v)) t := fun t ht ↦ by
    have hDFt : DifferentiableAt ℝ (fderiv ℝ F) (γ t) :=
      (hF_cd1.differentiableOn one_ne_zero (γ t) (hVW (hγ_mem t ht))).differentiableAt
        (hW_open.mem_nhds (hVW (hγ_mem t ht)))
    have heval : HasFDerivAt (fun L : (E × E) →L[ℝ] E ↦ L (0, v))
        (ContinuousLinearMap.apply ℝ E ((0 : E), v)) (fderiv ℝ F (γ t)) :=
      (ContinuousLinearMap.apply ℝ E ((0 : E), v)).hasFDerivAt
    exact (heval.comp (γ t) hDFt.hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
  have hc'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖c' t - v‖ ≤ max M₂ 1 * ‖v‖ ^ 2 := fun t ht ↦ by
    have h2_le : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ (fderiv ℝ F) (γ s) (0, v)) (0, v)‖ ≤ max M₂ 1 * ‖v‖ ^ 2 := fun s hs ↦ by
      calc ‖(fderiv ℝ (fderiv ℝ F) (γ s) (0, v)) (0, v)‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) (γ s) (0, v)‖ * ‖((0 : E), v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ F) (γ s)‖ * ‖((0 : E), v)‖) * ‖((0 : E), v)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ F) (γ s)‖ * ‖v‖ ^ 2 := by rw [hnorm_0v]; ring
        _ ≤ max M₂ 1 * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ((hM₂ _ (hγ_mem s hs)).trans (le_max_left _ _))
              (sq_nonneg _)
    have hmvt2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hc'_deriv s hs).hasDerivWithinAt) h2_le (left_mem_Icc.mpr zero_le_one) ht
    rw [hc'0, sub_zero, Real.norm_of_nonneg ht.1] at hmvt2
    calc ‖c' t - v‖ ≤ max M₂ 1 * ‖v‖ ^ 2 * t := hmvt2
      _ ≤ max M₂ 1 * ‖v‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
            (sq_nonneg _))
      _ = max M₂ 1 * ‖v‖ ^ 2 := mul_one _
  let g : ℝ → E := fun t ↦ c t - x - t • v
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (c' t - v) t := fun t ht ↦
    ((hc_deriv t ht).sub_const x).fun_sub
      (((hasDerivAt_id t).smul_const v).congr_deriv (one_smul ℝ v))
  have hbound2 : ‖R x v - x - v‖ ≤ max M₂ 1 * ‖v‖ ^ 2 := by
    have hmvt3 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hc'_bound (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    have hg0 : g 0 = 0 := by simp [g, hc0]
    have hg1 : g 1 = R x v - x - v := by simp [g, hc1]
    simpa [hg0, hg1] using hmvt3
  exact ⟨hbound1, hbound2⟩

/-- **Euclidean-to-Riemannian descent transfer on an embedded submanifold (Boumal–Absil–Cartis,
Appendix B).** If `φ : E → ℝ` has Euclidean gradient `g` at `x` with `‖g‖ ≤ G` and satisfies
the Euclidean quadratic upper bound with constant `ℓ ≥ 0`, and `R x v ∈ M` satisfies the first- and
second-order retraction bounds with constants `α₁, α₂` for `v ∈ T_x M`, then
`φ (R x v) ≤ φ x + ⟪embeddedRGrad M φ x, v⟫ + ((ℓ * α₁ ^ 2 + 2 * G * α₂) / 2) * ‖v‖ ^ 2`. -/
theorem riemannian_descent_le_of_retraction_bounds [FiniteDimensional ℝ E]
    {M : Set E} {φ : E → ℝ} {g x v : E} {ℓ G α₁ α₂ : ℝ} {R : E → E → E}
    (hℓ : 0 ≤ ℓ) (hG : ‖g‖ ≤ G) (hgrad : HasGradientAt φ g x)
    (hv : v ∈ embeddedTangentSubspace M x)
    (hdesc : φ (R x v) ≤ φ x + ⟪g, R x v - x⟫_ℝ + (ℓ / 2) * ‖R x v - x‖ ^ 2)
    (hR1 : ‖R x v - x‖ ≤ α₁ * ‖v‖) (hR2 : ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) :
    φ (R x v) ≤ φ x + ⟪embeddedRGrad M φ x, v⟫_ℝ +
      ((ℓ * α₁ ^ 2 + 2 * G * α₂) / 2) * ‖v‖ ^ 2 := by
  have hG0 : 0 ≤ G := (norm_nonneg g).trans hG
  have hinner_split : ⟪g, R x v - x⟫_ℝ = ⟪embeddedRGrad M φ x, v⟫_ℝ + ⟪g, R x v - x - v⟫_ℝ := by
    calc ⟪g, R x v - x⟫_ℝ = ⟪g, v + (R x v - x - v)⟫_ℝ := by congr 1; abel
      _ = ⟪g, v⟫_ℝ + ⟪g, R x v - x - v⟫_ℝ := inner_add_right _ _ _
      _ = ⟪embeddedRGrad M φ x, v⟫_ℝ + ⟪g, R x v - x - v⟫_ℝ := by
          rw [inner_embeddedRGrad hv, hgrad.gradient]
  have hinner_rem : ⟪g, R x v - x - v⟫_ℝ ≤ G * (α₂ * ‖v‖ ^ 2) := by
    calc ⟪g, R x v - x - v⟫_ℝ ≤ ‖g‖ * ‖R x v - x - v‖ := real_inner_le_norm _ _
      _ ≤ G * (α₂ * ‖v‖ ^ 2) := mul_le_mul hG hR2 (norm_nonneg _) hG0
  have hsq : ‖R x v - x‖ ^ 2 ≤ α₁ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hR1 2
    simpa only [mul_pow] using h1
  have hquad : (ℓ / 2) * ‖R x v - x‖ ^ 2 ≤ (ℓ / 2) * (α₁ ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

end EmbeddedRetraction

/-! ### 4. Canonical unit-sphere embedded submanifold and normalization retraction witness -/

section UnitSphereWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial normalization retraction on the unit sphere: `R_x(v) = ‖x + v‖⁻¹ • (x + v)`. -/
def sphereNormalizeRetraction (x v : E) : E :=
  ‖x + v‖⁻¹ • (x + v)

/-- Definitional unfolding of `Optimization.sphereNormalizeRetraction`. -/
theorem sphereNormalizeRetraction_def (x v : E) :
    sphereNormalizeRetraction x v = ‖x + v‖⁻¹ • (x + v) := rfl

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma normSq_contDiff_and_regularValue :
    ContDiff ℝ ⊤ (fun x : E ↦ ‖x‖ ^ 2) ∧
      (fun x : E ↦ ‖x‖ ^ 2) ⁻¹' {(1 : ℝ)} = Metric.sphere (0 : E) 1 ∧
      TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x‖ ^ 2) 1 := by
  have hcd : ContDiff ℝ ⊤ (fun x : E ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hpre : (fun x : E ↦ ‖x‖ ^ 2) ⁻¹' {(1 : ℝ)} = Metric.sphere (0 : E) 1 := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by rw [h, one_pow]⟩
  refine ⟨hcd, hpre, TauCeti.isRegularValue_iff.mpr fun x hx ↦ ?_⟩
  have hxn : ‖x‖ = 1 := by
    have hx' : x ∈ Metric.sphere (0 : E) 1 := hpre ▸ hx
    simpa [Metric.mem_sphere, dist_zero_right] using hx'
  have hf : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [TauCeti.isRegularPoint_iff, mfderiv_eq_fderiv, hf.fderiv]
  intro r
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) x).symm
    (((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (‖x‖ ^ 2) r) / 2) • x), ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hxn, one_pow,
    mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : (2 : ℝ) * (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (‖x‖ ^ 2) r / 2) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (‖x‖ ^ 2) r := by ring
  rw [h2, ContinuousLinearEquiv.symm_apply_apply]

/-- The unit sphere `Metric.sphere (0 : E) 1` in any finite-dimensional real inner product space of
dimension `≥ 1` is a `C^∞` embedded submanifold of dimension `finrank ℝ E - 1`. -/
theorem isEmbeddedSubmanifold_unitSphere (hdim : 1 ≤ Module.finrank ℝ E) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ⊤ (Module.finrank ℝ E - 1)
      (Metric.sphere (0 : E) 1) := by
  obtain ⟨hcd, hpre, hreg⟩ := normSq_contDiff_and_regularValue (E := E)
  rw [← hpre]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ))
    (r := ⊤) le_top hcd.contMDiff (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (1 : ℝ)))
    hreg (by simpa only [Module.finrank_self] using hdim)
  simpa only [Module.finrank_self] using hsub

/-- At every point `x ∈ Metric.sphere (0 : E) 1`, `embeddedTangentSubspace (Metric.sphere 0 1) x`
consists precisely of the vectors orthogonal to `x`. -/
theorem embeddedTangentSubspace_unitSphere {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) (v : E) :
    v ∈ embeddedTangentSubspace (Metric.sphere (0 : E) 1) x ↔ ⟪x, v⟫_ℝ = 0 := by
  obtain ⟨hcd, hpre, hreg⟩ := normSq_contDiff_and_regularValue (E := E)
  rw [mem_embeddedTangentSubspace_iff, ← hpre,
    Manifold.submanifoldTangentSubspace_preimage_regularValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ))
      (r := ⊤) le_top hcd.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := (1 : ℝ))) hreg (by rwa [hpre])]
  have hf : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv, hf.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, smul_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (‖x‖ ^ 2)).symm.injective]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]

/-- The normalization map `sphereNormalizeRetraction` is a smooth (`C^2`) embedded retraction on
`Metric.sphere (0 : E) 1` over `tangentBallBundle (Metric.sphere 0 1) (Metric.sphere 0 1) ϱ` for
every radius `ϱ : ℝ`. -/
theorem isEmbeddedRetractionOn_sphereNormalizeRetraction (ϱ : ℝ) :
    IsEmbeddedRetractionOn (Metric.sphere (0 : E) 1) (Metric.sphere (0 : E) 1) ϱ
      sphereNormalizeRetraction := by
  have hadd_ne : ∀ {x v : E}, x ∈ Metric.sphere (0 : E) 1 →
      v ∈ embeddedTangentSubspace (Metric.sphere (0 : E) 1) x → x + v ≠ 0 := by
    intro x v hx hv h0
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have horth : ⟪x, v⟫_ℝ = 0 := (embeddedTangentSubspace_unitSphere hx v).mp hv
    have hsq : ‖x + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, hx1, one_pow, horth]; ring
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith [sq_nonneg ‖v‖]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v hxv
    have hne := hadd_ne hxv.1 hxv.2.1
    rw [Metric.mem_sphere, dist_zero_right, sphereNormalizeRetraction_def, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp [sphereNormalizeRetraction_def, hx1]
  · intro x v hx hv
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have horth : ⟪x, v⟫_ℝ = 0 := (embeddedTangentSubspace_unitSphere hx v).mp hv
    have hnorm_sq : ∀ t : ℝ, ‖x + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, hx1, one_pow, real_inner_smul_right, horth, mul_zero,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have hinv_norm : HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖⁻¹) 0 0 := by
      have heq : (fun t : ℝ ↦ ‖x + t • v‖⁻¹) = fun t ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ := by
        funext t
        rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖v‖ ^ 2) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ))
        simpa using (hsq.mul_const (‖v‖ ^ 2)).const_add 1
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2)) 0 0 := by
        simpa using hpoly.sqrt (by norm_num)
      have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹)
          (-(0 : ℝ) / (Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v‖ ^ 2)) ^ 2) 0 :=
        HasDerivAt.inv hsqrt (by norm_num)
      simpa using hinv
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hsmul := hinv_norm.fun_smul hline
    simpa [sphereNormalizeRetraction_def, hx1] using hsmul
  · refine ⟨{p : E × E | p.1 + p.2 ≠ 0}, isOpen_ne.preimage (continuous_fst.add continuous_snd),
      fun p hp ↦ hadd_ne hp.1 hp.2.1, ?_⟩
    have hsum : ContDiffOn ℝ 2 (fun p : E × E ↦ p.1 + p.2) {p : E × E | p.1 + p.2 ≠ 0} :=
      (contDiff_fst.add contDiff_snd).contDiffOn
    have hnorm_on : ContDiffOn ℝ 2 (fun z : E ↦ ‖z‖) {z : E | z ≠ 0} := fun z hz ↦
      (contDiffAt_norm ℝ hz).contDiffWithinAt
    have hnorm : ContDiffOn ℝ 2 (fun p : E × E ↦ ‖p.1 + p.2‖) {p : E × E | p.1 + p.2 ≠ 0} :=
      hnorm_on.comp hsum fun _ h ↦ h
    have hinv : ContDiffOn ℝ 2 (fun p : E × E ↦ ‖p.1 + p.2‖⁻¹) {p : E × E | p.1 + p.2 ≠ 0} :=
      hnorm.inv fun p hp ↦ norm_ne_zero_iff.mpr hp
    exact hinv.smul hsum

/-- Concrete non-flat witness on the round unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$:
`Metric.sphere 0 1` is a 2-dimensional smooth embedded submanifold on which
`sphereNormalizeRetraction` satisfies `IsEmbeddedRetractionOn` and Boumal's retraction bounds,
while the constant map `(x, _) ↦ x` is not an embedded retraction. -/
theorem exists_nontrivial_embeddedRetraction_witness :
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ 2 S2 ∧
      IsEmbeddedRetractionOn S2 S2 1 sphereNormalizeRetraction ∧
      (∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
        ∀ ⦃x v : EuclideanSpace ℝ (Fin 3)⦄, (x, v) ∈ tangentBallBundle S2 S2 1 →
          ‖sphereNormalizeRetraction x v - x‖ ≤ α₁ * ‖v‖ ∧
            ‖sphereNormalizeRetraction x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2) ∧
      ¬ IsEmbeddedRetractionOn S2 S2 1 (fun x _ ↦ x) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hdim1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by omega
  have hS2 : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ 2
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simpa [hdim] using isEmbeddedSubmanifold_unitSphere (E := EuclideanSpace ℝ (Fin 3)) hdim1
  have hR := isEmbeddedRetractionOn_sphereNormalizeRetraction (E := EuclideanSpace ℝ (Fin 3)) 1
  refine ⟨hS2, hR,
    hR.exists_retraction_bounds le_top hS2 Subset.rfl (isCompact_sphere 0 1), ?_⟩
  intro hconst
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp [e₀]
  have he₁_tan : e₁ ∈ embeddedTangentSubspace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) e₀ := by
    rw [embeddedTangentSubspace_unitSphere he₀]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hd := hconst.hasDerivAt_zero he₀ he₁_tan
  have heq : e₁ = 0 := hd.unique (hasDerivAt_const (0 : ℝ) e₀)
  have hne : e₁ ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [e₁] at h1
  exact hne heq

end UnitSphereWitness

end Optimization

end
