module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Graph
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Graphs, Diffeomorphism Transport, and Induced Parametrizations of Embedded Submanifolds

This module develops transport invariance, graph submanifolds, induced submanifold diffeomorphisms,
and concrete witnesses for `C^r` embedded submanifolds (`Manifold.IsEmbeddedSubmanifold`):

1. **Diffeomorphism and `ContinuousLinearEquiv` transport**:
   `Manifold.IsEmbeddedSubmanifold.image_diffeomorph`,
   `Manifold.IsEmbeddedSubmanifold.preimage_diffeomorph`, their `_iff` forms, tangent-subspace
   transport `Manifold.submanifoldTangentSubspace_image_diffeomorph` (`1 ≤ r`, boundaryless
   manifolds), and `ContinuousLinearEquiv` transport
   (`Manifold.IsEmbeddedSubmanifold.image_continuousLinearEquiv`,
   `Manifold.submanifoldTangentSubspace_image_continuousLinearEquiv`).
2. **Graphs of `C^r` maps on open sets**:
   `Manifold.graphOn` (`{p | p.1 ∈ U ∧ p.2 = g p.1}`), its basic API (`Manifold.graphOn_def`,
   `Manifold.mem_graphOn`, `Manifold.graphOn_eq_image`, `Manifold.graphOn_univ`), the embedded
   submanifold theorem `Manifold.isEmbeddedSubmanifold_graphOn` via the global shear chart
   `(u, w) ↦ (u, w - g u)` on `U ×ˢ Set.univ`, the explicit tangent subspace
   `Manifold.submanifoldTangentSubspace_graphOn` and
   `Manifold.mem_submanifoldTangentSubspace_graphOn_iff`, and the smooth embedding
   `Manifold.isSmoothEmbedding_graphOn`.
3. **Induced submanifold diffeomorphisms**:
   `Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse` (recognizing a `C^r` diffeomorphism onto an
   embedded submanifold equipped with a smooth-embedding structure via a `C^r` left inverse on an
   open neighborhood), `Manifold.diffeomorphGraphOn`, and
   `Manifold.exists_inducedManifold_diffeomorph_graphOn`.
4. **Concrete witnesses**:
   the parabola `graphOn (fun x : ℝ ↦ x ^ 2) Set.univ` is a `1`-dimensional `C^∞` embedded
   submanifold of `ℝ × ℝ` with tangent space `v.2 = 2 * x * v.1` at `(x, x ^ 2)`
   (`Manifold.isEmbeddedSubmanifold_parabola`,
   `Manifold.mem_submanifoldTangentSubspace_parabola_iff`), while the closed half-parabola
   `graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0)` is not a `d`-dimensional `C^r` embedded submanifold of
   `ℝ × ℝ` for any `r : ℕ∞ω` and `d : ℕ` (`Manifold.not_isEmbeddedSubmanifold_halfParabola`).

## Main declarations

- `Manifold.IsEmbeddedSubmanifold.image_diffeomorph`,
  `Manifold.IsEmbeddedSubmanifold.preimage_diffeomorph`,
  `Manifold.isEmbeddedSubmanifold_image_diffeomorph_iff`,
  `Manifold.isEmbeddedSubmanifold_preimage_diffeomorph_iff`,
  `Manifold.submanifoldTangentSubspace_image_diffeomorph`,
  `Manifold.IsEmbeddedSubmanifold.image_continuousLinearEquiv`,
  `Manifold.submanifoldTangentSubspace_image_continuousLinearEquiv`.
- `Manifold.graphOn`, `Manifold.graphOn_def`, `Manifold.mem_graphOn`, `Manifold.graphOn_eq_image`,
  `Manifold.graphOn_univ`, `Manifold.isEmbeddedSubmanifold_graphOn`,
  `Manifold.submanifoldTangentSubspace_graphOn`,
  `Manifold.mem_submanifoldTangentSubspace_graphOn_iff`, `Manifold.isSmoothEmbedding_graphOn`.
- `Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse`,
  `Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse_apply`,
  `Manifold.diffeomorphOfIsSmoothEmbeddingLeftInverse_symm_apply`,
  `Manifold.diffeomorphGraphOn`, `Manifold.diffeomorphGraphOn_apply`,
  `Manifold.diffeomorphGraphOn_symm_apply`, `Manifold.exists_inducedManifold_diffeomorph_graphOn`.
- `Manifold.isEmbeddedSubmanifold_parabola`, `Manifold.mem_submanifoldTangentSubspace_parabola_iff`,
  `Manifold.not_isEmbeddedSubmanifold_halfParabola`.

## References

* Arda Bayer, *Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control*,
  arXiv:2609.19079 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Module Topology
open Set hiding graphOn mem_graphOn
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Diffeomorphism and `ContinuousLinearEquiv` transport -/

section DiffeomorphTransport

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]

/-- Transporting a `d`-dimensional `C^r` embedded submanifold along a `C^r` diffeomorphism between
manifolds of equal model dimension preserves being a `d`-dimensional `C^r` embedded submanifold. -/
theorem IsEmbeddedSubmanifold.image_diffeomorph {r : ℕ∞ω} {d : ℕ} {Z : Set M}
    (Φ : M ≃ₘ^r⟮I, J⟯ N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hZ : IsEmbeddedSubmanifold I r d Z) :
    IsEmbeddedSubmanifold J r d (Φ '' Z) := by
  have hd : d ≤ Module.finrank ℝ E := ((isEmbeddedSubmanifold_def I r d Z).1 hZ).1
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := Fin d → ℝ) (G := Fin (Module.finrank ℝ E - d) → ℝ)
    (by simp) (by simp only [Module.finrank_fin_fun]; omega) ?_
  rintro _ ⟨y, hyZ, rfl⟩
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := ((isEmbeddedSubmanifold_def I r d Z).1 hZ).2 y hyZ
  let e' : OpenPartialHomeomorph N ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    Φ.symm.toHomeomorph.transOpenPartialHomeomorph e
  have hsrc : e'.source = Φ.symm ⁻¹' e.source := rfl
  have htgt : e'.target = e.target := rfl
  have he'_apply : (⇑e' : N → _) = e ∘ Φ.symm := rfl
  have he'_symm_apply : (⇑e'.symm : _ → N) = Φ ∘ e.symm := rfl
  refine ⟨e', (by rw [hsrc, mem_preimage, Φ.symm_apply_apply]; exact hysrc), ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [hsrc, mem_preimage] at hz
    have hmem : z ∈ Φ '' Z ↔ Φ.symm z ∈ Z := by
      rw [Φ.image_eq_preimage_symm, mem_preimage]
    rw [hmem, he'_apply, Function.comp_apply]
    exact hslice.mem_iff hz
  · rw [he'_apply, hsrc]
    exact he.comp Φ.symm.contMDiff.contMDiffOn fun _ hz ↦ hz
  · rw [he'_symm_apply, htgt]
    exact Φ.contMDiff.comp_contMDiffOn hesymm

/-- Pulling back a `d`-dimensional `C^r` embedded submanifold along a `C^r` diffeomorphism between
manifolds of equal model dimension preserves being a `d`-dimensional `C^r` embedded submanifold. -/
theorem IsEmbeddedSubmanifold.preimage_diffeomorph {r : ℕ∞ω} {d : ℕ} {W : Set N}
    (Φ : M ≃ₘ^r⟮I, J⟯ N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hW : IsEmbeddedSubmanifold J r d W) :
    IsEmbeddedSubmanifold I r d (Φ ⁻¹' W) := by
  rw [← Φ.symm_image_eq_preimage]
  exact hW.image_diffeomorph Φ.symm hdim.symm

/-- A `C^r` diffeomorphism between manifolds of equal model dimension preserves and reflects
`d`-dimensional `C^r` embedded submanifolds under taking images. -/
theorem isEmbeddedSubmanifold_image_diffeomorph_iff {r : ℕ∞ω} {d : ℕ} {Z : Set M}
    (Φ : M ≃ₘ^r⟮I, J⟯ N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsEmbeddedSubmanifold J r d (Φ '' Z) ↔ IsEmbeddedSubmanifold I r d Z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_diffeomorph Φ hdim⟩
  have h' := h.image_diffeomorph Φ.symm hdim.symm
  rwa [Φ.symm_image_image] at h'

/-- A `C^r` diffeomorphism between manifolds of equal model dimension preserves and reflects
`d`-dimensional `C^r` embedded submanifolds under taking preimages. -/
theorem isEmbeddedSubmanifold_preimage_diffeomorph_iff {r : ℕ∞ω} {d : ℕ} {W : Set N}
    (Φ : M ≃ₘ^r⟮I, J⟯ N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    IsEmbeddedSubmanifold I r d (Φ ⁻¹' W) ↔ IsEmbeddedSubmanifold J r d W := by
  rw [← Φ.symm_image_eq_preimage]
  exact isEmbeddedSubmanifold_image_diffeomorph_iff Φ.symm hdim.symm

/-- Pushing forward a subset along a `C^r` diffeomorphism (`1 ≤ r`) between boundaryless `C^r`
manifolds pushes forward its intrinsic tangent subspace by the differential of the
diffeomorphism. -/
theorem submanifoldTangentSubspace_image_diffeomorph
    [I.Boundaryless] [J.Boundaryless] {r : ℕ∞ω}
    (hr : 1 ≤ r) (Φ : M ≃ₘ^r⟮I, J⟯ N) (Z : Set M) (y : M) :
    submanifoldTangentSubspace J (Φ '' Z) (Φ y) =
      Submodule.map (mfderiv I J Φ y).toLinearMap (submanifoldTangentSubspace I Z y) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let φM : OpenPartialHomeomorph M E := (chartAt H y).transHomeomorph I.toHomeomorph
  let φN : OpenPartialHomeomorph N F := (chartAt G (Φ y)).transHomeomorph J.toHomeomorph
  let e : OpenPartialHomeomorph E F :=
    (φM.symm.trans Φ.toHomeomorph.toOpenPartialHomeomorph).trans φN
  have hφM_tgt : φM.target = (extChartAt I y).target := by
    ext w
    simp only [φM, OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      ModelWithCorners.toHomeomorph_symm_apply, extChartAt_target, I.range_eq_univ, mem_inter_iff,
      mem_univ, and_true]
  have hφN_src : φN.source = (extChartAt J (Φ y)).source := by
    simp [φN]
  have he_src_p₀ : extChartAt I y y ∈ e.source := by
    refine ⟨⟨hφM_tgt ▸ mem_extChartAt_target (I := I) y, trivial⟩, ?_⟩
    have hinv : φM.symm (extChartAt I y y) = y :=
      (extChartAt I y).left_inv (mem_extChartAt_source y)
    change Φ (φM.symm (extChartAt I y y)) ∈ φN.source
    rw [hinv, hφN_src]
    exact mem_extChartAt_source (Φ y)
  have he_coe : (⇑e : E → F) = writtenInExtChartAt I J y Φ := rfl
  have he_p₀ : e (extChartAt I y y) = extChartAt J (Φ y) (Φ y) := by
    rw [he_coe, writtenInExtChartAt]
    dsimp only [Function.comp_apply]
    rw [(extChartAt I y).left_inv (mem_extChartAt_source y)]
  let A : E ≃L[ℝ] F :=
    (tangentSpaceCastModel I y).symm.trans
      ((Φ.mfderivToContinuousLinearEquiv hr0 y).trans (tangentSpaceCastModel J (Φ y)))
  have hA_eq : (A : E →L[ℝ] F) =
      (tangentSpaceCastModel J (Φ y)).toContinuousLinearMap.comp
        ((mfderiv I J Φ y).comp (tangentSpaceCastModel I y).symm.toContinuousLinearMap) := by
    ext v
    have hcoe := congrArg
      (fun T : TangentSpace I y →L[ℝ] TangentSpace J (Φ y) ↦
        tangentSpaceCastModel J (Φ y) (T ((tangentSpaceCastModel I y).symm v)))
      (Φ.mfderivToContinuousLinearEquiv_coe hr0 (x := y))
    exact hcoe
  have hA : HasFDerivAt e (A : E →L[ℝ] F) (extChartAt I y y) := by
    have hmd := (Φ.mdifferentiable hr0 y).hasMFDerivAt.2
    rw [I.range_eq_univ, hasFDerivWithinAt_univ, ← he_coe, ← hA_eq] at hmd
    exact hmd
  have hcone := TauCeti.image_tangentConeAt_eq_tangentConeAt_preimage_symm
    (S := (extChartAt I y).symm ⁻¹' Z) he_src_p₀ hA
  have hpre : e.symm ⁻¹' ((extChartAt I y).symm ⁻¹' Z) ∩ e.target =
      (extChartAt J (Φ y)).symm ⁻¹' (Φ '' Z) ∩ e.target := by
    ext w
    refine and_congr_left fun hw ↦ ?_
    have hΦ_srcM : Φ.symm (φN.symm w) ∈ φM.source := hw.2.2
    have hφN_symm : φN.symm w = (extChartAt J (Φ y)).symm w := rfl
    rw [hφN_symm] at hΦ_srcM
    have hsrcM : Φ.symm ((extChartAt J (Φ y)).symm w) ∈ (extChartAt I y).source := by
      simpa only [φM, OpenPartialHomeomorph.transHomeomorph_source, extChartAt_source] using
        hΦ_srcM
    have hsymm_eq : (extChartAt I y).symm (e.symm w) =
        Φ.symm ((extChartAt J (Φ y)).symm w) := by
      change (extChartAt I y).symm (extChartAt I y (Φ.symm ((extChartAt J (Φ y)).symm w))) = _
      exact (extChartAt I y).left_inv hsrcM
    rw [mem_preimage, mem_preimage, hsymm_eq, Φ.image_eq_preimage_symm]
    rfl
  have hcone' : A '' tangentConeAt ℝ ((extChartAt I y).symm ⁻¹' Z) (extChartAt I y y) =
      tangentConeAt ℝ ((extChartAt J (Φ y)).symm ⁻¹' (Φ '' Z)) (extChartAt J (Φ y) (Φ y)) := by
    rw [hcone, he_p₀,
      ← tangentConeAt_inter_nhds (he_p₀ ▸ e.open_target.mem_nhds (e.map_source he_src_p₀)),
      hpre, tangentConeAt_inter_nhds (he_p₀ ▸ e.open_target.mem_nhds (e.map_source he_src_p₀))]
  ext w
  have hL_eq :
      (w ∈ submanifoldTangentSubspace J (Φ '' Z) (Φ y)) =
        (tangentSpaceCastModel J (Φ y) w ∈
          Submodule.span ℝ
            (tangentConeAt ℝ ((extChartAt J (Φ y)).symm ⁻¹' (Φ '' Z))
              (extChartAt J (Φ y) (Φ y)))) := by
    rw [submanifoldTangentSubspace_eq_span_mtangentConeAt, TauCeti.mtangentConeAt_def,
      J.range_eq_univ, inter_univ]
    rfl
  have hR_eq (u : TangentSpace I y) :
      (u ∈ submanifoldTangentSubspace I Z y) =
        (tangentSpaceCastModel I y u ∈
          Submodule.span ℝ
            (tangentConeAt ℝ ((extChartAt I y).symm ⁻¹' Z) (extChartAt I y y))) := by
    rw [submanifoldTangentSubspace_eq_span_mtangentConeAt, TauCeti.mtangentConeAt_def,
      I.range_eq_univ, inter_univ]
    rfl
  have hcone'' : (A : E →ₗ[ℝ] F) '' tangentConeAt ℝ ((extChartAt I y).symm ⁻¹' Z)
      (extChartAt I y y) =
      tangentConeAt ℝ ((extChartAt J (Φ y)).symm ⁻¹' (Φ '' Z)) (extChartAt J (Φ y) (Φ y)) :=
    hcone'
  have hmem_span :
      tangentSpaceCastModel J (Φ y) w ∈
          Submodule.span ℝ
            (tangentConeAt ℝ ((extChartAt J (Φ y)).symm ⁻¹' (Φ '' Z))
              (extChartAt J (Φ y) (Φ y))) ↔
        tangentSpaceCastModel J (Φ y) w ∈
          Submodule.map (A : E →ₗ[ℝ] F)
            (Submodule.span ℝ
              (tangentConeAt ℝ ((extChartAt I y).symm ⁻¹' Z) (extChartAt I y y))) := by
    rw [← Submodule.span_image, hcone'']
  rw [hL_eq, hmem_span, Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, huw⟩
    refine ⟨(tangentSpaceCastModel I y).symm u, ?_, ?_⟩
    · rw [hR_eq]
      simpa using hu
    · have huw' : tangentSpaceCastModel J (Φ y)
          (mfderiv I J Φ y ((tangentSpaceCastModel I y).symm u)) =
          tangentSpaceCastModel J (Φ y) w :=
        (congrArg (fun T : E →L[ℝ] F ↦ T u) hA_eq).symm.trans huw
      exact (tangentSpaceCastModel J (Φ y)).injective huw'
  · rintro ⟨u, hu, rfl⟩
    rw [hR_eq] at hu
    refine ⟨tangentSpaceCastModel I y u, hu, ?_⟩
    exact (congrArg (fun T : E →L[ℝ] F ↦ T (tangentSpaceCastModel I y u)) hA_eq).trans (by simp)

/-- Transporting a `d`-dimensional `C^r` embedded submanifold in a normed space along a
continuous linear equivalence `L : E ≃L[ℝ] F` preserves being a `d`-dimensional `C^r` embedded
submanifold. -/
theorem IsEmbeddedSubmanifold.image_continuousLinearEquiv {r : ℕ∞ω} {d : ℕ} {Z : Set E}
    (L : E ≃L[ℝ] F) (hZ : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z) :
    IsEmbeddedSubmanifold 𝓘(ℝ, F) r d (L '' Z) := by
  let Φ : E ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F :=
    { toEquiv := L.toLinearEquiv.toEquiv
      contMDiff_toFun := L.contDiff.contMDiff
      contMDiff_invFun := L.symm.contDiff.contMDiff }
  exact hZ.image_diffeomorph Φ L.toLinearEquiv.finrank_eq

/-- Pushing forward a subset of a normed space `E` along a continuous linear equivalence
`L : E ≃L[ℝ] F` pushes forward its intrinsic tangent subspace by `L`. -/
theorem submanifoldTangentSubspace_image_continuousLinearEquiv
    (L : E ≃L[ℝ] F) (Z : Set E) (y : E) :
    submanifoldTangentSubspace 𝓘(ℝ, F) (L '' Z) (L y) =
      Submodule.map (L : E →ₗ[ℝ] F) (submanifoldTangentSubspace 𝓘(ℝ, E) Z y) := by
  let Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F :=
    { toEquiv := L.toLinearEquiv.toEquiv
      contMDiff_toFun := L.contDiff.contMDiff
      contMDiff_invFun := L.symm.contDiff.contMDiff }
  have h := submanifoldTangentSubspace_image_diffeomorph (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F))
    le_rfl Φ Z y
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ y =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ y)).symm.toContinuousLinearMap.comp
        ((L : E →L[ℝ] F).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap) := by
    have hfd : HasFDerivAt Φ (L : E →L[ℝ] F) y := L.hasFDerivAt
    rw [mfderiv_eq_fderiv, hfd.fderiv]
  ext w
  have hmem : w ∈ submanifoldTangentSubspace 𝓘(ℝ, F) (Φ '' Z) (Φ y) ↔
      w ∈ Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ y).toLinearMap
        (submanifoldTangentSubspace 𝓘(ℝ, E) Z y) := by
    rw [h]
  change w ∈ submanifoldTangentSubspace 𝓘(ℝ, F) (L '' Z) (L y) ↔
    w ∈ Submodule.map (L : E →ₗ[ℝ] F) (submanifoldTangentSubspace 𝓘(ℝ, E) Z y)
  rw [show (L '' Z) = Φ '' Z from rfl, show L y = Φ y from rfl, hmem, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [hmf]
    rfl
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [hmf]
    rfl

end DiffeomorphTransport

/-! ### Graphs of `C^r` maps on open sets -/

section GraphOn

/-- The graph `{p : E₁ × E₂ | p.1 ∈ U ∧ p.2 = g p.1}` of a map `g : E₁ → E₂` restricted to a
subset `U ⊆ E₁`. -/
def graphOn {E₁ E₂ : Type*} (g : E₁ → E₂) (U : Set E₁) : Set (E₁ × E₂) :=
  {p | p.1 ∈ U ∧ p.2 = g p.1}

/-- Unfolding formula for `Manifold.graphOn`. -/
theorem graphOn_def {E₁ E₂ : Type*} (g : E₁ → E₂) (U : Set E₁) :
    graphOn g U = {p | p.1 ∈ U ∧ p.2 = g p.1} := by
  rfl

/-- Membership characterization for `Manifold.graphOn`. -/
@[simp, grind =]
theorem mem_graphOn {E₁ E₂ : Type*} {g : E₁ → E₂} {U : Set E₁} {p : E₁ × E₂} :
    p ∈ graphOn g U ↔ p.1 ∈ U ∧ p.2 = g p.1 :=
  Iff.rfl

/-- `Manifold.graphOn g U` equals the image of `U` under the graph map `x ↦ (x, g x)`. -/
theorem graphOn_eq_image {E₁ E₂ : Type*} (g : E₁ → E₂) (U : Set E₁) :
    graphOn g U = (fun x ↦ (x, g x)) '' U := by
  ext ⟨x, y⟩
  simp only [mem_graphOn, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩
  · rintro ⟨x', hx', rfl, rfl⟩
    exact ⟨hx', rfl⟩

/-- `Manifold.graphOn g Set.univ` equals `Set.range (fun x ↦ (x, g x))`. -/
theorem graphOn_univ {E₁ E₂ : Type*} (g : E₁ → E₂) :
    graphOn g Set.univ = Set.range (fun x ↦ (x, g x)) := by
  rw [graphOn_eq_image, Set.image_univ]

section GraphShear

variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [AddCommGroup E₂]
  [IsTopologicalAddGroup E₂]

/-- Global shear chart `(u, w) ↦ (u, w - g u)` on `U ×ˢ Set.univ` straightening `graphOn g U`
onto `Set.univ ×ˢ {0}`. -/
private def graphShearChart {U : Set E₁} (hU : IsOpen U) (g : E₁ → E₂)
    (hg : ContinuousOn g U) : OpenPartialHomeomorph (E₁ × E₂) (E₁ × E₂) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  source := U ×ˢ Set.univ
  target := U ×ˢ Set.univ
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p _ := by simp
  right_inv' p _ := by simp
  open_source := hU.prod isOpen_univ
  open_target := hU.prod isOpen_univ
  continuousOn_toFun :=
    continuousOn_fst.prodMk (continuousOn_snd.sub (hg.comp continuousOn_fst fun _ h ↦ h.1))
  continuousOn_invFun :=
    continuousOn_fst.prodMk (continuousOn_snd.add (hg.comp continuousOn_fst fun _ h ↦ h.1))

private theorem graphShearChart_isSliceChart {U : Set E₁} (hU : IsOpen U) (g : E₁ → E₂)
    (hg : ContinuousOn g U) :
    TauCeti.IsSliceChart (graphShearChart hU g hg) (Set.univ ×ˢ ({0} : Set E₂)) (graphOn g U) := by
  refine TauCeti.isSliceChart_iff.2 fun p hp ↦ ?_
  have hpU : p.1 ∈ U := hp.1
  change p ∈ graphOn g U ↔ (p.1, p.2 - g p.1) ∈ Set.univ ×ˢ ({0} : Set E₂)
  simp only [mem_graphOn, hpU, true_and, mem_prod, mem_univ, mem_singleton_iff, sub_eq_zero]

end GraphShear

section GraphSubmanifold

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private theorem graphShearChart_contMDiffOn {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω}
    (hg : ContDiffOn ℝ r g U) :
    ContMDiffOn 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) r (graphShearChart hU g hg.continuousOn)
      (graphShearChart hU g hg.continuousOn).source := by
  rw [contMDiffOn_iff_contDiffOn]
  exact contDiffOn_fst.prodMk (contDiffOn_snd.sub (hg.comp contDiffOn_fst fun _ h ↦ h.1))

private theorem graphShearChart_symm_contMDiffOn {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂}
    {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U) :
    ContMDiffOn 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) r (graphShearChart hU g hg.continuousOn).symm
      (graphShearChart hU g hg.continuousOn).target := by
  rw [contMDiffOn_iff_contDiffOn]
  exact contDiffOn_fst.prodMk (contDiffOn_snd.add (hg.comp contDiffOn_fst fun _ h ↦ h.1))

/-- The graph `graphOn g U` of a `C^r` map `g : E₁ → E₂` on an open set `U ⊆ E₁` between
finite-dimensional real normed spaces is a `(finrank ℝ E₁)`-dimensional `C^r` embedded submanifold
of `E₁ × E₂`. -/
theorem isEmbeddedSubmanifold_graphOn [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E₁ × E₂) r (Module.finrank ℝ E₁) (graphOn g U) := by
  refine isEmbeddedSubmanifold_of_sliceCharts (F := E₁) (G := E₂) rfl Module.finrank_prod.symm
    fun y hy ↦ ?_
  refine ⟨graphShearChart hU g hg.continuousOn, ⟨(mem_graphOn.1 hy).1, mem_univ _⟩,
    graphShearChart_isSliceChart hU g hg.continuousOn,
    graphShearChart_contMDiffOn hU hg, graphShearChart_symm_contMDiffOn hU hg⟩

/-- Membership characterization for the intrinsic tangent subspace of `graphOn g U` at `(x, g x)`
when `g` is `C¹` on `U` and `x ∈ U`: a tangent vector `v = (v₁, v₂)` is tangent to the graph if and
only if `v₂ = fderiv ℝ g x v₁`. -/
@[simp, grind =]
theorem mem_submanifoldTangentSubspace_graphOn_iff
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} (hg : ContDiffOn ℝ 1 g U) {x : E₁} (hx : x ∈ U)
    (v : E₁ × E₂) :
    v ∈ submanifoldTangentSubspace 𝓘(ℝ, E₁ × E₂) (graphOn g U) (x, g x) ↔
      v.2 = fderiv ℝ g x v.1 := by
  let e := graphShearChart hU g hg.continuousOn
  have hy_src : (x, g x) ∈ e.source := ⟨hx, mem_univ _⟩
  have hy_mem : (x, g x) ∈ graphOn g U := mem_graphOn.2 ⟨hx, rfl⟩
  have hker := submanifoldTangentSubspace_eq_ker_snd_mfderiv (r := (1 : ℕ∞ω)) le_rfl hy_src hy_mem
    (graphShearChart_isSliceChart hU g hg.continuousOn) (graphShearChart_contMDiffOn hU hg)
    (graphShearChart_symm_contMDiffOn hU hg)
  have hg_diff : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  let L : (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
    (ContinuousLinearMap.fst ℝ E₁ E₂).prod
      (ContinuousLinearMap.snd ℝ E₁ E₂ - (fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ E₁ E₂))
  have he_fderiv : HasFDerivAt e L (x, g x) := by
    have h1 : HasFDerivAt (fun p : E₁ × E₂ ↦ p.1) (ContinuousLinearMap.fst ℝ E₁ E₂) (x, g x) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : E₁ × E₂ ↦ p.2 - g p.1)
        (ContinuousLinearMap.snd ℝ E₁ E₂ - (fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ E₁ E₂))
        (x, g x) :=
      hasFDerivAt_snd.sub (hg_diff.hasFDerivAt.comp (x, g x) hasFDerivAt_fst)
    exact h1.prodMk h2
  have hmf : ∀ w : E₁ × E₂,
      (mfderiv 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) e (x, g x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x, g x)).symm w) : E₁ × E₂) = L w := by
    intro w
    rw [mfderiv_eq_fderiv, he_fderiv.fderiv]
    rfl
  have hmem_ker : v ∈ submanifoldTangentSubspace 𝓘(ℝ, E₁ × E₂) (graphOn g U) (x, g x) ↔
      ((mfderiv 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁ × E₂) e (x, g x))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x, g x)).symm v) : E₁ × E₂).2 = 0 := by
    have hv := congrArg (((NormedSpace.fromTangentSpace (𝕜 := ℝ) (x, g x)).symm v) ∈ ·) hker
    exact hv.to_iff
  rw [hmem_ker, hmf v]
  change v.2 - fderiv ℝ g x v.1 = 0 ↔ v.2 = fderiv ℝ g x v.1
  exact sub_eq_zero

/-- For a `C^r` map `g : E₁ → E₂` on an open set `U` (`1 ≤ r`), the intrinsic tangent subspace of
`graphOn g U` at `(x, g x)` (`x ∈ U`) is the graph of `fderiv ℝ g x`, i.e.,
`range (id.prod (fderiv ℝ g x))`. -/
theorem submanifoldTangentSubspace_graphOn
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hr : 1 ≤ r)
    (hg : ContDiffOn ℝ r g U) {x : E₁} (hx : x ∈ U) :
    submanifoldTangentSubspace 𝓘(ℝ, E₁ × E₂) (graphOn g U) (x, g x) =
      LinearMap.range ((ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ g x)).toLinearMap := by
  ext v
  let w : E₁ × E₂ := v
  have hiff := mem_submanifoldTangentSubspace_graphOn_iff hU (hg.of_le hr) hx w
  change w ∈ submanifoldTangentSubspace 𝓘(ℝ, E₁ × E₂) (graphOn g U) (x, g x) ↔
    w ∈ LinearMap.range ((ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ g x)).toLinearMap
  rw [hiff, LinearMap.mem_range]
  constructor
  · intro hv
    exact ⟨w.1, Prod.ext rfl hv.symm⟩
  · rintro ⟨u, rfl⟩
    rfl

/-- The graph parametrization `x ↦ (x.1, g x.1)` from the open submanifold `Opens.mk U hU` into
`E₁ × E₂` is a `C^r` smooth embedding for every `r : ℕ∞ω`. -/
theorem isSmoothEmbedding_graphOn {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω}
    (hg : ContDiffOn ℝ r g U) :
    IsSmoothEmbedding 𝓘(ℝ, E₁) 𝓘(ℝ, E₁ × E₂) r
      (fun x : TopologicalSpace.Opens.mk U hU ↦ (x.val, g x.val)) := by
  have himm : IsImmersion 𝓘(ℝ, E₁) 𝓘(ℝ, E₁ × E₂) r
      (fun x : TopologicalSpace.Opens.mk U hU ↦ (x.val, g x.val)) := by
    refine IsImmersionOfComplement.isImmersion (F := E₂) fun x ↦ ?_
    exact TauCeti.isImmersionAtOfComplement_comp_isLocalDiffeomorphAt
      (TauCeti.isLocalDiffeomorph_subtype_val x)
      (hg.isImmersionAtOfComplement_graph hU x.property)
  have hemb : IsEmbedding (fun x : TopologicalSpace.Opens.mk U hU ↦ (x.val, g x.val)) := by
    have hcont : Continuous (fun x : TopologicalSpace.Opens.mk U hU ↦ (x.val, g x.val)) :=
      continuous_subtypeVal.prodMk (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
    exact IsEmbedding.of_comp hcont continuous_fst IsEmbedding.subtypeVal
  exact ⟨himm, hemb⟩

end GraphSubmanifold

end GraphOn

/-! ### Induced submanifold diffeomorphisms -/

section InducedDiffeomorph

/-- **Diffeomorphism onto an embedded submanifold via a smooth left inverse.** Given a smooth
embedding `Subtype.val : Z → M` for a charted structure on `Z`, a `C^r` map `Φ : N → M` with
`Set.range Φ = Z`, and a map `Ψ : M → N` that is `C^r` on a set `W ⊇ Z` and satisfies
`Ψ (Φ x) = x`, `x ↦ ⟨Φ x, ...⟩` is a `C^r` diffeomorphism `N ≃ₘ^r⟮J, I_Z⟯ Z`. -/
@[expose]
def diffeomorphOfIsSmoothEmbeddingLeftInverse
    {E H M F G N E_Z H_Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
    {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {r : ℕ∞ω} {Z : Set M} [ChartedSpace H_Z Z]
    (hEmb : IsSmoothEmbedding I_Z I r (Subtype.val : Z → M))
    (Φ : N → M) (hΦ : ContMDiff J I r Φ) (hΦ_range : Set.range Φ = Z)
    (Ψ : M → N) {W : Set M} (hZW : Z ⊆ W) (hΨ : ContMDiffOn I J r Ψ W)
    (hΨΦ : ∀ x : N, Ψ (Φ x) = x) :
    N ≃ₘ^r⟮J, I_Z⟯ Z where
  toFun x := ⟨Φ x, hΦ_range ▸ Set.mem_range_self x⟩
  invFun z := Ψ z.val
  left_inv x := hΨΦ x
  right_inv z := by
    have hz : z.val ∈ Set.range Φ := hΦ_range ▸ z.property
    obtain ⟨x, hx⟩ := hz
    apply Subtype.ext
    change Φ (Ψ z.val) = z.val
    rw [← hx, hΨΦ x]
  contMDiff_toFun :=
    (ContMDiff.iff_comp_isImmersion hEmb.isImmersion).2
      ⟨hEmb.isEmbedding.continuous_iff.2 hΦ.continuous, hΦ⟩
  contMDiff_invFun := hΨ.comp_contMDiff hEmb.contMDiff fun z ↦ hZW z.property

@[simp]
theorem diffeomorphOfIsSmoothEmbeddingLeftInverse_apply
    {E H M F G N E_Z H_Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
    {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {r : ℕ∞ω} {Z : Set M} [ChartedSpace H_Z Z]
    (hEmb : IsSmoothEmbedding I_Z I r (Subtype.val : Z → M))
    (Φ : N → M) (hΦ : ContMDiff J I r Φ) (hΦ_range : Set.range Φ = Z)
    (Ψ : M → N) {W : Set M} (hZW : Z ⊆ W) (hΨ : ContMDiffOn I J r Ψ W)
    (hΨΦ : ∀ x : N, Ψ (Φ x) = x) (x : N) :
    diffeomorphOfIsSmoothEmbeddingLeftInverse hEmb Φ hΦ hΦ_range Ψ hZW hΨ hΨΦ x =
      ⟨Φ x, hΦ_range ▸ Set.mem_range_self x⟩ :=
  rfl

@[simp]
theorem diffeomorphOfIsSmoothEmbeddingLeftInverse_symm_apply
    {E H M F G N E_Z H_Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
    {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {r : ℕ∞ω} {Z : Set M} [ChartedSpace H_Z Z]
    (hEmb : IsSmoothEmbedding I_Z I r (Subtype.val : Z → M))
    (Φ : N → M) (hΦ : ContMDiff J I r Φ) (hΦ_range : Set.range Φ = Z)
    (Ψ : M → N) {W : Set M} (hZW : Z ⊆ W) (hΨ : ContMDiffOn I J r Ψ W)
    (hΨΦ : ∀ x : N, Ψ (Φ x) = x) (z : Z) :
    (diffeomorphOfIsSmoothEmbeddingLeftInverse hEmb Φ hΦ hΦ_range Ψ hZW hΨ hΨΦ).symm z =
      Ψ z.val :=
  rfl

/-- Canonical `C^r` diffeomorphism between an open domain `Opens.mk U hU` and the graph
`graphOn g U` equipped with any `C^r` smooth-embedding manifold structure. -/
noncomputable def diffeomorphGraphOn
    {E₁ E₂ E_Z H_Z : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U)
    [ChartedSpace H_Z (graphOn g U)]
    (hEmb : IsSmoothEmbedding I_Z 𝓘(ℝ, E₁ × E₂) r (Subtype.val : graphOn g U → E₁ × E₂)) :
    (TopologicalSpace.Opens.mk U hU) ≃ₘ^r⟮𝓘(ℝ, E₁), I_Z⟯ (graphOn g U) := by
  classical
  refine if hne : Nonempty (TopologicalSpace.Opens.mk U hU) then ?_ else ?_
  · let u₀ : TopologicalSpace.Opens.mk U hU := Classical.arbitrary _
    let Φ : TopologicalSpace.Opens.mk U hU → E₁ × E₂ := fun x ↦ (x.val, g x.val)
    let Ψ : E₁ × E₂ → TopologicalSpace.Opens.mk U hU :=
      fun p ↦ if hp : p.1 ∈ U then ⟨p.1, hp⟩ else u₀
    have hΦ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁ × E₂) r Φ :=
      contMDiff_subtypeVal.prodMk_space
        (hg.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
    have hΦ_range : Set.range Φ = graphOn g U := by
      ext ⟨x, y⟩
      simp only [Φ, mem_range, Subtype.exists, TopologicalSpace.Opens.mem_mk, Prod.mk.injEq,
        mem_graphOn]
      constructor
      · rintro ⟨x', hx', rfl, rfl⟩
        exact ⟨hx', rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨x, hx, rfl, rfl⟩
    let W : Set (E₁ × E₂) := U ×ˢ Set.univ
    have hZW : graphOn g U ⊆ W := fun _ hp ↦ ⟨(mem_graphOn.1 hp).1, mem_univ _⟩
    have hfst : ContMDiff 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁) r (Prod.fst : E₁ × E₂ → E₁) :=
      (ContinuousLinearMap.fst ℝ E₁ E₂).contDiff.contMDiff
    have hPsi : ContMDiffOn 𝓘(ℝ, E₁ × E₂) 𝓘(ℝ, E₁) r Ψ W := by
      rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff (TopologicalSpace.Opens.mk U hU) Ψ W]
      have hcongr : EqOn (Subtype.val ∘ Ψ) Prod.fst W := fun p hp ↦ by
        simp only [Function.comp_apply, Ψ]
        rw [dite_eq_left hp.1]
      exact hfst.contMDiffOn.congr hcongr
    exact diffeomorphOfIsSmoothEmbeddingLeftInverse hEmb Φ hΦ hΦ_range Ψ hZW hPsi fun x ↦ by
      simp only [Ψ, Φ]
      exact dite_eq_left x.property
  · have : IsEmpty (TopologicalSpace.Opens.mk U hU) := not_nonempty_iff.1 hne
    have : IsEmpty (graphOn g U) :=
      ⟨fun z ↦ hne ⟨⟨z.val.1, (mem_graphOn.1 z.property).1⟩⟩⟩
    exact
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := isEmptyElim
        contMDiff_invFun := isEmptyElim }

@[simp]
theorem diffeomorphGraphOn_apply
    {E₁ E₂ E_Z H_Z : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U)
    [ChartedSpace H_Z (graphOn g U)]
    (hEmb : IsSmoothEmbedding I_Z 𝓘(ℝ, E₁ × E₂) r (Subtype.val : graphOn g U → E₁ × E₂))
    (x : TopologicalSpace.Opens.mk U hU) :
    diffeomorphGraphOn hU hg hEmb x = ⟨(x.val, g x.val), mem_graphOn.2 ⟨x.property, rfl⟩⟩ := by
  classical
  have hne : Nonempty (TopologicalSpace.Opens.mk U hU) := ⟨x⟩
  dsimp only [diffeomorphGraphOn]
  rw [dite_eq_left hne]
  rfl

@[simp]
theorem diffeomorphGraphOn_symm_apply
    {E₁ E₂ E_Z H_Z : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z]
    [TopologicalSpace H_Z] {I_Z : ModelWithCorners ℝ E_Z H_Z}
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U)
    [ChartedSpace H_Z (graphOn g U)]
    (hEmb : IsSmoothEmbedding I_Z 𝓘(ℝ, E₁ × E₂) r (Subtype.val : graphOn g U → E₁ × E₂))
    (z : graphOn g U) :
    (diffeomorphGraphOn hU hg hEmb).symm z = ⟨z.val.1, (mem_graphOn.1 z.property).1⟩ := by
  classical
  have hne : Nonempty (TopologicalSpace.Opens.mk U hU) := ⟨⟨z.val.1, (mem_graphOn.1 z.property).1⟩⟩
  dsimp only [diffeomorphGraphOn]
  rw [dite_eq_left hne]
  exact dite_eq_left (mem_graphOn.1 z.property).1

/-- **Induced manifold structure and graph diffeomorphism.** For any `C^r` map `g : E₁ → E₂` on an
open subset `U ⊆ E₁` between finite-dimensional real normed spaces, the graph `graphOn g U` carries
an induced `C^r` manifold structure modeled on `Fin (finrank ℝ E₁) → ℝ` for which `Subtype.val` is
a `C^r` smooth embedding and `Opens.mk U hU` is `C^r`-diffeomorphic to `graphOn g U` via
`x ↦ (x.1, g x.1)`. -/
theorem exists_inducedManifold_diffeomorph_graphOn
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {U : Set E₁} (hU : IsOpen U) {g : E₁ → E₂} {r : ℕ∞ω} (hg : ContDiffOn ℝ r g U) :
    ∃ C : ChartedSpace (Fin (Module.finrank ℝ E₁) → ℝ) (graphOn g U),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E₁) → ℝ) r (graphOn g U) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E₁) → ℝ) 𝓘(ℝ, E₁ × E₂) r
        (Subtype.val : graphOn g U → E₁ × E₂) ∧
      ∃ Φ : TopologicalSpace.Opens.mk U hU ≃ₘ^r⟮𝓘(ℝ, E₁),
          𝓘(ℝ, Fin (Module.finrank ℝ E₁) → ℝ)⟯ (graphOn g U),
        (∀ x : TopologicalSpace.Opens.mk U hU,
          Φ x = ⟨(x.val, g x.val), mem_graphOn.2 ⟨x.property, rfl⟩⟩) ∧
        (∀ z : graphOn g U, Φ.symm z = ⟨z.val.1, (mem_graphOn.1 z.property).1⟩) := by
  obtain ⟨C, hman, hEmb⟩ :=
    (isEmbeddedSubmanifold_graphOn hU hg).exists_inducedManifold_smoothEmbedding
  refine ⟨C, hman, hEmb, diffeomorphGraphOn hU hg hEmb, ?_, ?_⟩
  · intro x
    exact diffeomorphGraphOn_apply hU hg hEmb x
  · intro z
    exact diffeomorphGraphOn_symm_apply hU hg hEmb z

end InducedDiffeomorph

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness: the parabola `{(x, x ^ 2) | x ∈ ℝ}` is a `1`-dimensional `C^∞` embedded
submanifold of `ℝ × ℝ`. -/
theorem isEmbeddedSubmanifold_parabola :
    IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) ∞ 1 (graphOn (fun x : ℝ ↦ x ^ 2) Set.univ) := by
  have hg : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ 2) Set.univ := by fun_prop
  simpa only [Module.finrank_self] using isEmbeddedSubmanifold_graphOn isOpen_univ hg

/-- Explicit tangent space witness for the parabola: a vector `v = (v₁, v₂)` is tangent to the
parabola at `(x, x ^ 2)` if and only if `v₂ = 2 * x * v₁`. -/
theorem mem_submanifoldTangentSubspace_parabola_iff (x : ℝ) (v : ℝ × ℝ) :
    v ∈ submanifoldTangentSubspace 𝓘(ℝ, ℝ × ℝ) (graphOn (fun t : ℝ ↦ t ^ 2) Set.univ)
        (x, x ^ 2) ↔
      v.2 = 2 * x * v.1 := by
  have hg : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ 2) Set.univ := by fun_prop
  rw [mem_submanifoldTangentSubspace_graphOn_iff isOpen_univ hg (mem_univ x) v]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 x
  have hfd : fderiv ℝ (fun t : ℝ ↦ t ^ 2) x v.1 = 2 * x * v.1 := by
    rw [hd.hasFDerivAt.fderiv]
    change v.1 • (2 * x) = 2 * x * v.1
    rw [smul_eq_mul, mul_comm]
  rw [hfd]

/-- Negative witness: the closed half-parabola `{(x, x ^ 2) | 0 ≤ x}` is not a `d`-dimensional
`C^r` embedded submanifold of `ℝ × ℝ` for any regularity `r : ℕ∞ω` and any dimension `d : ℕ`. -/
theorem not_isEmbeddedSubmanifold_halfParabola (r : ℕ∞ω) (d : ℕ) :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × ℝ) r d (graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0)) := by
  intro h
  have hd : d ≤ 2 := by
    simpa only [Module.finrank_prod, Module.finrank_self] using
      ((isEmbeddedSubmanifold_def _ _ _ _).1 h).1
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) :=
    mem_graphOn.2 ⟨le_rfl, by norm_num⟩
  obtain ⟨e, h0src, hslice, -, -⟩ := ((isEmbeddedSubmanifold_def _ _ _ _).1 h).2 _ h0_mem
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source (0, 0) h0src
    obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε / 2 :=
      ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (by linarith),
        (min_le_left _ _).trans_lt (by norm_num),
        (min_le_right _ _).trans_lt (by linarith)⟩
    have hδ_src : (δ, δ ^ 2) ∈ e.source := hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos hδpos, abs_of_pos (sq_pos_of_pos hδpos)]
      have hsq : δ ^ 2 ≤ δ := by nlinarith
      exact max_lt (by linarith) (by linarith)
    have hδ_mem : (δ, δ ^ 2) ∈ graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) :=
      mem_graphOn.2 ⟨hδpos.le, rfl⟩
    have he0 : e (0, 0) = 0 := by
      have hm := (hslice.mem_iff h0src).1 h0_mem
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at hm
      exact Prod.ext (Subsingleton.elim _ _) hm
    have heδ : e (δ, δ ^ 2) = 0 := by
      have hm := (hslice.mem_iff hδ_src).1 hδ_mem
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at hm
      exact Prod.ext (Subsingleton.elim _ _) hm
    have hEq := e.injOn hδ_src h0src (heδ.trans he0.symm)
    have hδ0 : δ = 0 := congrArg Prod.fst hEq
    linarith
  · have he0_tgt : e (0, 0) ∈ e.target := e.map_source h0src
    have he0_snd : (e (0, 0)).2 = 0 := by
      have hm := (hslice.mem_iff h0src).1 h0_mem
      simp only [mem_prod, mem_univ, mem_singleton_iff, true_and] at hm
      exact hm
    let a : ℝ := (e (0, 0)).1 0
    have he0_eq : e (0, 0) = (fun _ ↦ a, 0) :=
      Prod.ext (funext fun i ↦ by fin_cases i; rfl) he0_snd
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.1 e.open_target (e (0, 0)) he0_tgt
    let f : ℝ → ℝ := fun s ↦ (e.symm (fun _ ↦ s, 0)).1
    have hf_tgt : ∀ s ∈ Set.Ioo (a - δ) (a + δ),
        ((fun _ : Fin 1 ↦ s), (0 : Fin _ → ℝ)) ∈ e.target := fun s hs ↦ hball <| by
      rw [he0_eq, Metric.mem_ball, Prod.dist_eq, dist_self]
      have h1 : dist (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ a) < δ := by
        rw [dist_pi_lt_iff hδpos]
        intro i
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact max_lt h1 hδpos
    have hf_mem : ∀ s ∈ Set.Ioo (a - δ) (a + δ),
        e.symm (fun _ ↦ s, 0) ∈ graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) := fun s hs ↦ by
      have ht := hf_tgt s hs
      exact (hslice.mem_iff (e.map_target ht)).2 (by rw [e.right_inv ht]; exact ⟨mem_univ _, rfl⟩)
    have hf_nonneg : ∀ s ∈ Set.Ioo (a - δ) (a + δ), 0 ≤ f s := fun s hs ↦
      (mem_graphOn.1 (hf_mem s hs)).1
    have hf_inj : Set.InjOn f (Set.Ioo (a - δ) (a + δ)) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hm₁ := mem_graphOn.1 (hf_mem s₁ hs₁)
      have hm₂ := mem_graphOn.1 (hf_mem s₂ hs₂)
      have hEq' : (e.symm (fun _ ↦ s₁, 0)).1 = (e.symm (fun _ ↦ s₂, 0)).1 := hEq
      have hpair : e.symm (fun _ ↦ s₁, 0) = e.symm (fun _ ↦ s₂, 0) :=
        Prod.ext hEq' (by rw [hm₁.2, hm₂.2, hEq'])
      have harg := e.symm.injOn (hf_tgt s₁ hs₁) (hf_tgt s₂ hs₂) hpair
      exact congrFun (congrArg Prod.fst harg) 0
    have hfa : f a = 0 := by
      change (e.symm (fun _ ↦ a, 0)).1 = 0
      rw [← he0_eq, e.left_inv h0src]
    have hf_cont : ContinuousOn f (Set.Ioo (a - δ) (a + δ)) := by
      have hmk : Continuous
          (fun s : ℝ ↦ ((fun _ : Fin 1 ↦ s), (0 : Fin (Module.finrank ℝ (ℝ × ℝ) - 1) → ℝ))) :=
        (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
      exact continuous_fst.continuousOn.comp
        (e.continuousOn_symm.comp hmk.continuousOn fun s hs ↦ hf_tgt s hs) (mapsTo_univ _ _)
    let s₁ := a - δ / 2
    let s₂ := a + δ / 2
    have hs₁_eq : s₁ = a - δ / 2 := rfl
    have hs₂_eq : s₂ = a + δ / 2 := rfl
    have hs₁ : s₁ ∈ Set.Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
    have hs₂ : s₂ ∈ Set.Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
    have ha_mem : a ∈ Set.Ioo (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
    have hfs₁_pos : 0 < f s₁ := lt_of_le_of_ne (hf_nonneg s₁ hs₁) fun h0 ↦ by
      have := hf_inj hs₁ ha_mem (h0.symm.trans hfa.symm)
      linarith
    have hfs₂_pos : 0 < f s₂ := lt_of_le_of_ne (hf_nonneg s₂ hs₂) fun h0 ↦ by
      have := hf_inj hs₂ ha_mem (h0.symm.trans hfa.symm)
      linarith
    let m : ℝ := min (f s₁) (f s₂) / 2
    have hm_pos : 0 < m := by positivity
    have hm_lt₁ : m < f s₁ := by
      have hm_le : min (f s₁) (f s₂) ≤ f s₁ := min_le_left _ _
      change min (f s₁) (f s₂) / 2 < f s₁
      linarith
    have hm_lt₂ : m < f s₂ := by
      have hm_le : min (f s₁) (f s₂) ≤ f s₂ := min_le_right _ _
      change min (f s₁) (f s₂) / 2 < f s₂
      linarith
    have hIcc₁ : Set.Icc s₁ a ⊆ Set.Ioo (a - δ) (a + δ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hIcc₂ : Set.Icc a s₂ ⊆ Set.Ioo (a - δ) (a + δ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc' (by linarith : s₁ ≤ a)
      (hf_cont.mono hIcc₁) ⟨by rw [hfa]; exact hm_pos.le, hm_lt₁.le⟩
    obtain ⟨t₂, ht₂, hft₂⟩ := intermediate_value_Icc (by linarith : a ≤ s₂)
      (hf_cont.mono hIcc₂) ⟨by rw [hfa]; exact hm_pos.le, hm_lt₂.le⟩
    have ht₁_lt : t₁ < a := lt_of_le_of_ne ht₁.2 fun hEq ↦ by
      rw [hEq, hfa] at hft₁
      linarith
    have ht₂_gt : a < t₂ := lt_of_le_of_ne ht₂.1 fun hEq ↦ by
      rw [← hEq, hfa] at hft₂
      linarith
    have ht_eq := hf_inj (hIcc₁ ht₁) (hIcc₂ ht₂) (hft₁.trans hft₂.symm)
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source (0, 0) h0src
    have hp_src : (0, ε / 2) ∈ e.source := hball <| by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hε)]
      exact max_lt hε (half_lt_self hε)
    have hp_mem : (0, ε / 2) ∈ graphOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) := by
      rw [hslice.mem_iff hp_src]
      refine ⟨mem_univ _, funext fun i ↦ ?_⟩
      have h0 : Module.finrank ℝ (ℝ × ℝ) - 2 = 0 := by simp
      exact Fin.elim0 (h0 ▸ i)
    have hp_eq := (mem_graphOn.1 hp_mem).2
    norm_num at hp_eq
    linarith

end Witnesses

end Manifold
